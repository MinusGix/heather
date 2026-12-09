// The page, end to end, in headless Chromium: the playground shows its
// goal, a level shows its starting goal, a partial proof shows the goal at
// its hole with the hypotheses there, an error is located and underlined,
// the reference solution solves the level, and nothing logs an error.
//
//   scripts/web-build && node web/test/browser.mjs [screenshot-dir]
//
// Serves web/dist itself. Playwright is taken from web/node_modules if it
// is installed there, else from the global install (the cloud image has one).

import assert from 'node:assert/strict';
import { createReadStream, existsSync } from 'node:fs';
import { createServer } from 'node:http';
import { createRequire } from 'node:module';
import { execSync } from 'node:child_process';
import { dirname, extname, join, normalize } from 'node:path';
import { fileURLToPath } from 'node:url';

const here = dirname(fileURLToPath(import.meta.url));
const dist = join(here, '../dist');
const shots = process.argv[2];

function playwright() {
  for (const root of [join(here, '../node_modules/'), `${execSync('npm root -g').toString().trim()}/`]) {
    try {
      return createRequire(root)('playwright');
    } catch {}
  }
  throw new Error('playwright is not installed (npm i -D playwright, or a global install)');
}

const types = { '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css', '.json': 'application/json', '.wasm': 'application/wasm', '.map': 'application/json' };
const server = createServer((req, res) => {
  const path = normalize(decodeURIComponent(new URL(req.url, 'http://x').pathname)).replace(/^(\.\.[/\\])+/, '');
  const file = join(dist, path === '/' ? 'index.html' : path);
  if (!file.startsWith(dist) || !existsSync(file)) {
    res.writeHead(404).end();
    return;
  }
  res.writeHead(200, { 'content-type': types[extname(file)] ?? 'application/octet-stream' });
  createReadStream(file).pipe(res);
});
await new Promise((ok) => server.listen(0, '127.0.0.1', ok));
const base = `http://127.0.0.1:${server.address().port}/`;

const { chromium } = playwright();
const browser = await chromium.launch();
const page = await browser.newPage({ viewport: { width: 1400, height: 860 } });
const errors = [];
page.on('console', (m) => m.type() === 'error' && errors.push(m.text()));
page.on('pageerror', (e) => errors.push(String(e)));
page.on('dialog', (d) => d.accept());

const text = (selector) => page.locator(selector).innerText();
const until = (fn, arg) => page.waitForFunction(fn, arg, { timeout: 60_000 });
const checked = () => until(() => /checked in/.test(document.querySelector('#status').textContent));
const shot = (name) => shots && page.screenshot({ path: join(shots, `${name}.png`) });

try {
  // The playground's sample ends in a hole.
  await page.goto(`${base}#playground`);
  await checked();
  assert.match(await text('#goals'), /⊢ double\(Succ\(n\)\) = Succ\(Succ\(double\(n\)\)\)/);
  await shot('playground');

  // A level opens on its goal.
  await page.goto(`${base}#world=natural_numbers&level=5`);
  await until(() => document.querySelector('#statement').textContent.includes('zero_add'));
  await checked();
  assert.match(await text('#goals'), /n : MyNat\s+⊢ add\(Z, n\) = n/);

  // Typing: indentation follows braces; the hole shows its own context.
  await page.locator('.cm-content').click();
  await page.keyboard.press('Control+A');
  await page.keyboard.type('match n {\nZ => refl,\nS(k) => ?step,');
  assert.equal(await text('.cm-content'), 'match n {\n    Z => refl,\n    S(k) => ?step,\n}');
  await until(() => document.querySelector('#goals').textContent.includes('?step'));
  assert.match(await text('#goals'), /\?step\s+n : MyNat\s+k : MyNat\s+⊢ add\(Z, S\(k\)\) = S\(k\)/);
  await shot('level-partial');

  // An error is located in the editor's own lines and underlined.
  await page.keyboard.press('Control+A');
  await page.keyboard.type('nonsense_name');
  await until(() => document.querySelector('#messages').textContent.includes('nonsense_name'));
  assert.match(await text('#messages'), /^line 1: unbound name `nonsense_name`/);
  assert.equal(await page.locator('.cm-lintRange-error').count(), 1);

  // The reference solution solves it, and the level list says so.
  await page.click('#solution');
  await until(() => document.querySelector('#banner').textContent.includes('solved'));
  assert.equal(await page.locator('#levels li.solved').count(), 1);
  await page.click('#hint');
  assert.match(await text('#hints'), /The Z case computes/);
  await shot('level-solved');

  assert.deepEqual(errors, []);
  console.log('browser: ok');
} finally {
  await browser.close();
  server.close();
}
