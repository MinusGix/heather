// Drive the built WebAssembly module (web/dist/heather.wasm) through the
// same JavaScript the page uses, in Node: every world level's reference
// solution solves it and its starter shows a goal, a broken buffer reports
// a located error, and a body that escapes its statement is refused.
//
//   scripts/web-build --wasm-only && node web/test/smoke.mjs
//
// The Rust side of the same claims is tested natively
// (crates/web/tests/worlds.rs); this is the check that they survive the
// trip through WebAssembly and web/src/{wasi,heather}.js.

import assert from 'node:assert/strict';
import { readFile, readdir } from 'node:fs/promises';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

import { HeatherHost } from '../src/heather.js';

const here = dirname(fileURLToPath(import.meta.url));
const wasmPath = process.argv[2] ?? join(here, '../dist/heather.wasm');

const ms = (start) => `${(performance.now() - start).toFixed(0)} ms`;

let t = performance.now();
const module = await WebAssembly.compile(await readFile(wasmPath));
console.log(`compile: ${ms(t)}`);
t = performance.now();
const host = await HeatherHost.create(module, { onOutput: (fd, text) => process.stderr.write(text) });
console.log(`instantiate: ${ms(t)}; ${JSON.stringify(host.version())}`);

// A located error, in UTF-16 units.
t = performance.now();
const broken = await host.checkText('main', '// λ\nfn f() → Nat { nope }\n');
console.log(`broken buffer: ${ms(t)}`);
assert.equal(broken.ok, false);
const error = broken.diagnostics.find((d) => d.severity === 'error');
assert.match(error.message, /nope/);
assert.equal(error.start.line, 2);

// Imports among session modules.
host.setFile('two', 'inductive Two { A, B }\n');
const imported = await host.checkText('main', 'import two;\ntheorem a_eq(): A = A { refl }\n');
assert.equal(imported.ok, true, JSON.stringify(imported));
assert.deepEqual(imported.modules, ['two', 'main']);

// The SAT solver is absent from this build and says so.
assert.equal(host.version().sat, false);

// Every world is a module of the session, as the page gives a world the
// worlds it imports.
const worldsDir = join(here, '../worlds');
const worldFiles = (await readdir(worldsDir)).filter((f) => f.endsWith('.hthr')).sort();
for (const file of worldFiles) host.setFile(file.replace(/\.hthr$/, ''), await readFile(join(worldsDir, file), 'utf8'));
for (const file of worldFiles) {
  const src = await readFile(join(worldsDir, file), 'utf8');
  t = performance.now();
  const whole = await host.checkText('world', src);
  console.log(`${file} whole: ${ms(t)}`);
  assert.equal(whole.ok, true, JSON.stringify(whole.diagnostics, null, 1));

  const world = host.loadWorld(src);
  assert.ok(!world.error, world.error);
  for (const [i, level] of world.levels.entries()) {
    t = performance.now();
    const solved = await host.checkLevel(i, level.solution);
    const solvedMs = ms(t);
    assert.equal(solved.solved, true, `${file} ${level.name}: ${JSON.stringify(solved.diagnostics, null, 1)}`);
    const start = await host.checkLevel(i, level.starter);
    assert.equal(start.solved, false, `${file} ${level.name}: the starter solves it`);
    if (level.starter.includes('?')) {
      const goals = start.diagnostics.flatMap((d) => d.goals);
      assert.ok(goals.length > 0, `${file} ${level.name}: no goal shown`);
      assert.ok(goals[0].start.utf16 >= start.body_at.utf16, `${file} ${level.name}: goal outside the body`);
      // The info tree has a goal at the start of the body: the hole's own,
      // when the starter is a bare hole (`λ p => ?goal` starts at the `λ`).
      const here = await host.goalAt(start.body_at.utf16);
      assert.ok(here, `${file} ${level.name}: no goal at the body's start`);
      if (/^\?\w+$/.test(level.starter.trim())) assert.equal(here.statement, goals[0].statement, `${file} ${level.name}`);
    }
    // A word the level holds back is refused where the body writes it.
    for (const { word } of level.forbidden.slice(0, 1)) {
      const refused = await host.checkLevel(i, word);
      assert.equal(refused.solved, false, `${file} ${level.name}: \`${word}\` is accepted`);
      const at = refused.diagnostics.find((d) => d.message.startsWith(`\`${word}\` is not`));
      assert.ok(at, `${file} ${level.name}: no refusal of \`${word}\`: ${JSON.stringify(refused.diagnostics, null, 1)}`);
      assert.equal(at.start.utf16, refused.body_at.utf16, `${file} ${level.name}: the refusal is not at the word`);
    }
    console.log(`  ${level.name}: solved in ${solvedMs}`);
  }

  // A body that closes its statement to add an axiom is not a solution.
  const last = world.levels.length - 1;
  const cheat = await host.checkLevel(last, 'cheat()\n}\naxiom cheat(): Zero = Zero;\nfn pad() → Nat {\n    Zero');
  assert.equal(cheat.solved, false);
}

// The goal after a rewrite statement, and the type under a name.
{
  const src = 'theorem s(x: Nat, y: Nat, h: x = y): Succ(x) = Succ(y) {\n    rewrite h;\n}\n';
  const report = await host.checkText('main', src);
  assert.equal(report.ok, true, JSON.stringify(report.diagnostics, null, 1));
  const after = await host.goalAt(src.indexOf(';') + 1);
  assert.equal(after.statement, 'Succ(y) = Succ(y)');
  assert.deepEqual(after.context.map(([n]) => n), ['x', 'y', 'h']);
  const h = await host.typeAt(src.indexOf('h;'));
  assert.equal(h.inferred, 'x = y');
}

// The interrupt: a check asked to stop answers early, partial and marked so,
// and the next check, not asked, is whole. (The page's flag is a
// SharedArrayBuffer another thread sets; a counting function stands in.)
{
  let asked = 0;
  let stopAfter = Infinity;
  const stoppable = await HeatherHost.create(module, { interrupt: () => (++asked > stopAfter ? 1 : 0) });
  const src = Array.from({ length: 20 }, (_, i) => `theorem t${i}(x: Nat, y: Nat, h: x = y): Succ(x) = Succ(y) {\n    rewrite h;\n}\n`).join('');
  const whole = await stoppable.checkText('main', src);
  assert.equal(whole.ok, true, JSON.stringify(whole.diagnostics, null, 1));
  assert.equal(whole.interrupted, false);
  assert.ok(asked > 20, `the interrupt was asked only ${asked} times`);
  const perCheck = asked;
  asked = 0;
  stopAfter = Math.floor(perCheck / 2);
  const stopped = await stoppable.checkText('main', src);
  assert.equal(stopped.interrupted, true);
  assert.equal(stopped.ok, false);
  assert.ok(asked < perCheck, `asked ${asked} times of ${perCheck}: it did not stop early`);
  stopAfter = Infinity;
  const again = await stoppable.checkText('main', src);
  assert.equal(again.ok, true);
  assert.equal((await stoppable.goalAt(src.indexOf(';') + 1)).statement, 'Succ(y) = Succ(y)');
}

// The bundled library (`scripts/web-build --library …`), when there is one:
// only its manifest is read at start; a check fetches the modules its
// closure needs (a buffer with no imports, the common prelude's), every one
// is replayed from its image, none elaborated, and the buffer checks over
// it. HEATHER_SMOKE_SOURCE=1 also times the same closure elaborated from
// source, for comparison.
const libraryDir = join(here, '../dist/library/');
const reads = [];
const readLocal = async (path, binary) => {
  reads.push(path);
  const bytes = await readFile(join(libraryDir, path.replace(/^library\//, '')));
  return binary ? new Uint8Array(bytes) : bytes.toString('utf8');
};
{
  const library = await HeatherHost.create(module, { onOutput: (fd, text) => process.stderr.write(text) });
  const count = await library.loadLibrary(readLocal);
  if (count === 0) {
    console.log('library: none bundled (scripts/web-build --library …)');
  } else {
    assert.deepEqual(reads, ['library/library.json'], 'only the manifest is read at start');
    const manifest = JSON.parse(await readLocal('library.json', false)).modules;
    const root = manifest[manifest.length - 1].name;

    // No imports: the common prelude's closure, which every buffer imports.
    t = performance.now();
    assert.equal((await library.checkText('main', 'theorem s(): Zero = Zero { refl }\n')).ok, true);
    const prelude = library.fetches;
    console.log(`library: a buffer with no imports fetches ${prelude} of ${count} modules and replays them in ${ms(t)}`);
    assert.ok(prelude > 0 && prelude < count, `fetched ${prelude} of ${count}`);

    const buffer = `import ${root};\ntheorem t(): Zero = Zero { refl }\n`;
    t = performance.now();
    const report = await library.checkText('main', buffer);
    const firstMs = ms(t);
    assert.equal(report.ok, true, JSON.stringify(report.diagnostics.slice(0, 3), null, 1));
    // The root's closure, by the manifest's imports, is what was fetched.
    const closure = new Set();
    const visit = (name) => {
      if (closure.has(name)) return;
      closure.add(name);
      for (const i of manifest.find((m) => m.name === name).imports) visit(i);
    };
    visit(root);
    visit('common');
    assert.equal(library.fetches, closure.size, 'the fetched modules are the closure');
    const loads = library.loads();
    const refused = loads.filter((l) => !l.replayed);
    assert.deepEqual(refused, [], 'every import replayed from its image');
    t = performance.now();
    assert.equal((await library.checkText('main', buffer + '\ntheorem u(): Zero = Zero { refl }\n')).ok, true);
    console.log(`library: \`import ${root};\` fetches ${closure.size - prelude} more and replays all ${loads.length} images in ${firstMs}, then checks in ${ms(t)}`);
    // Where a replay's time goes: decoding the images, moving them into
    // this world, and replaying them (the kernel's re-check).
    const phase = (key) => `${Math.round(loads.reduce((n, l) => n + l.micros[key], 0) / 1000)} ms`;
    console.log(`library: of which decoding ${phase('decode')}, moving ${phase('move')}, replaying (kernel re-check) ${phase('replay')}`);

    // The page's fast answer: images replayed without the kernel's
    // re-check, then verified by a second instance.
    const fast = await HeatherHost.create(module);
    await fast.loadLibrary(readLocal);
    fast.setTrustImages(true);
    t = performance.now();
    const trusted = await fast.checkText('main', buffer);
    const trustedMs = ms(t);
    assert.equal(trusted.ok, true);
    assert.deepEqual(trusted.trusted, trusted.modules.slice(0, -1), 'every import trusted');
    const verifier = await HeatherHost.create(module);
    await verifier.loadLibrary(readLocal);
    t = performance.now();
    const verification = await verifier.verify(trusted.modules.slice(0, -1));
    assert.equal(verification.verified, true, JSON.stringify(verification.loads.filter((l) => !l.replayed)));
    console.log(`library: trusting its images, \`import ${root};\` answers in ${trustedMs}; a second instance verifies them in ${ms(t)}`);

    if (process.env.HEATHER_SMOKE_SOURCE) {
      const plain = await HeatherHost.create(module);
      for (const m of manifest) {
        plain.setFile(m.name, await readLocal(m.source, false));
        plain.setImports(m.name, m.imports);
      }
      t = performance.now();
      assert.equal((await plain.checkText('main', buffer)).ok, true);
      console.log(`library: the same closure elaborated from source: ${ms(t)}`);
    }
  }
}

console.log('smoke: ok');
