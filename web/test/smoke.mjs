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

const worldsDir = join(here, '../worlds');
for (const file of (await readdir(worldsDir)).filter((f) => f.endsWith('.hthr')).sort()) {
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
    }
    console.log(`  ${level.name}: solved in ${solvedMs}`);
  }

  // A body that closes its statement to add an axiom is not a solution.
  const last = world.levels.length - 1;
  const cheat = await host.checkLevel(last, 'cheat()\n}\naxiom cheat(): Zero = Zero;\nfn pad() → Nat {\n    Zero');
  assert.equal(cheat.solved, false);
}

console.log('smoke: ok');
