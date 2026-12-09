// Bundle the page into web/dist: the app and its worker (esbuild), the
// static files, and the tutorial worlds with an index of them. The module
// itself, web/dist/heather.wasm, is `scripts/web-build`'s to put there.

import { copyFile, mkdir, readFile, readdir, writeFile } from 'node:fs/promises';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

import * as esbuild from 'esbuild';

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

// The worlds, and an index of them by title (the `//! # ` line).
const worlds = [];
for (const file of (await readdir(join(here, 'worlds'))).filter((f) => f.endsWith('.hthr')).sort()) {
  const src = await readFile(join(here, 'worlds', file), 'utf8');
  const title = src.match(/^\/\/! # (.*)$/m)?.[1] ?? file;
  worlds.push({ id: file.replace(/\.hthr$/, ''), file: `worlds/${file}`, title });
  await copyFile(join(here, 'worlds', file), join(dist, 'worlds', file));
}
await writeFile(join(dist, 'worlds/index.json'), JSON.stringify(worlds, null, 2));

console.log(`web/dist: app, worker, ${worlds.length} world(s)`);
