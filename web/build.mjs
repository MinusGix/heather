// Bundle the page into web/dist: the app and its worker (esbuild), the
// static files, and the tutorial worlds with an index of them. The module
// itself, web/dist/heather.wasm, is `scripts/web-build`'s to put there, and
// must be there first: the index is the module's reading of the worlds.

import { existsSync } from 'node:fs';
import { copyFile, mkdir, readFile, readdir, writeFile } from 'node:fs/promises';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

import * as esbuild from 'esbuild';

import { HeatherHost } from './src/heather.js';
import { GATINGS } from './src/progress.js';

const here = dirname(fileURLToPath(import.meta.url));
const dist = join(here, 'dist');
await mkdir(join(dist, 'worlds'), { recursive: true });

await esbuild.build({
  entryPoints: { app: join(here, 'src/app.js'), worker: join(here, 'src/worker.js') },
  bundle: true,
  format: 'esm',
  target: 'es2022',
  outdir: dist,
  minify: true,
  sourcemap: true,
  logLevel: 'warning',
});

for (const file of ['index.html', 'src/style.css']) {
  await copyFile(join(here, file), join(dist, file.replace(/^src\//, '')));
}

// The worlds, and an index of them: each world's title, the worlds it
// builds on (its imports of other worlds), and its levels' names, titles
// and statements, which the map, the progress counts and the inventory read
// before a world is opened. The worlds are read by the module itself, so the
// index is what the checker parses: it needs web/dist/heather.wasm, which
// `scripts/web-build` puts there first.
const wasmPath = join(dist, 'heather.wasm');
if (!existsSync(wasmPath)) throw new Error(`${wasmPath} is missing: build it first (scripts/web-build --wasm-only)`);
const host = await HeatherHost.create(await WebAssembly.compile(await readFile(wasmPath)));

// In worlds/order.txt's order, then alphabetically; a world must come after
// the worlds it builds on.
const order = (await readFile(join(here, 'worlds/order.txt'), 'utf8').catch(() => ''))
  .split('\n')
  .map((line) => line.trim())
  .filter((line) => line && !line.startsWith('#'));
const rank = (id) => {
  const at = order.indexOf(id);
  return at < 0 ? order.length : at;
};
const ids = (await readdir(join(here, 'worlds')))
  .filter((f) => f.endsWith('.hthr'))
  .map((f) => f.replace(/\.hthr$/, ''))
  .sort()
  .sort((a, b) => rank(a) - rank(b));
const worlds = [];
for (const id of ids) {
  const file = `worlds/${id}.hthr`;
  const src = await readFile(join(here, file), 'utf8');
  const world = host.loadWorld(src);
  if (world.error) throw new Error(`${file}: ${world.error}`);
  const requires = world.imports.filter((m) => ids.includes(m));
  for (const r of requires) {
    if (!worlds.some((w) => w.id === r)) throw new Error(`${file} imports the world \`${r}\`, which worlds/order.txt lists after it`);
  }
  worlds.push({
    id,
    file,
    title: world.title,
    requires,
    levels: world.levels.map((l) => ({ name: l.name, title: l.title, header: l.header })),
  });
  await copyFile(join(here, file), join(dist, file));
}
// The game's settings: `gating`, the rules a player starts with
// (web/src/progress.js), which they may change on the map.
const game = JSON.parse(await readFile(join(here, 'worlds/game.json'), 'utf8').catch(() => '{}'));
const gating = game.gating ?? 'relaxed';
if (!GATINGS.includes(gating)) throw new Error(`worlds/game.json: gating is one of ${GATINGS.join(', ')}, not ${JSON.stringify(gating)}`);
await writeFile(join(dist, 'worlds/index.json'), JSON.stringify({ gating, worlds }, null, 2));

console.log(`web/dist: app, worker, ${worlds.length} world(s), ${worlds.reduce((n, w) => n + w.levels.length, 0)} levels, ${gating} gating`);
