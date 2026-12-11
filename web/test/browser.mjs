// The page, end to end, in headless Chromium: the playground shows its
// goal and round-trips through a share link, a level shows its starting
// goal, a partial proof shows the goal at its hole with the hypotheses
// there, the goal at the cursor follows a rewrite, hover shows a type, an
// error is located and underlined, the reference solution solves the level,
// the world map shows the worlds and what each builds on, and nothing logs
// an error. With a library bundled (`scripts/web-build
// --library …`), the first check fetches only the modules it needs, and a
// reload reads them from the worker's Cache Storage, not the server.
//
//   scripts/web-build && node web/test/browser.mjs [screenshot-dir]
//
// Serves web/dist itself. Playwright is taken from web/node_modules if it
// is installed there, else from the global install (the cloud image has one).

import assert from 'node:assert/strict';
import { existsSync, readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

import { mapEdges } from '../src/progress.js';
import { playwright, serve } from './serve.mjs';

const here = dirname(fileURLToPath(import.meta.url));
const dist = join(here, '../dist');
const shots = process.argv[2];

const served = [];
const { server, base } = await serve(dist, served);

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
  // The sections up to the strict one play by relaxed rules, whatever the
  // game's default.
  await page.evaluate(() => localStorage.setItem('heather:gating', 'relaxed'));
  await checked();
  assert.equal(await page.evaluate(() => crossOriginIsolated), true, 'served isolated, the checker has its interrupt');
  assert.match(await text('#goals'), /⊢ double\(Succ\(n\)\) = Succ\(Succ\(double\(n\)\)\)/);
  await shot('playground');

  // The bundled library: the playground imports nothing, so its first check
  // fetched the common prelude's closure, which every buffer imports, and
  // nothing else; a reload asks the server for the manifest alone.
  const manifest = join(dist, 'library/library.json');
  if (existsSync(manifest)) {
    const count = JSON.parse(readFileSync(manifest, 'utf8')).modules.length;
    const files = () => served.filter((path) => /^\/library\/(sources|images)\//.test(path));
    const modules = new Set(files().map((path) => path.split('/')[3].split('.')[0]));
    assert.ok(modules.size > 0 && modules.size < count, `fetched ${modules.size} of ${count} modules`);
    // Its images were trusted for the first answer and verified after it,
    // in a second worker.
    await until(() => /library verified/.test(document.querySelector('#status').textContent));
    const first = await text('#status');
    served.length = 0;
    await page.reload();
    await checked();
    await until(() => /library verified/.test(document.querySelector('#status').textContent));
    const again = await text('#status');
    assert.deepEqual(files(), [], 'the library files come from Cache Storage');
    assert.ok(served.includes('/library/library.json'));
    console.log(`browser: the playground fetched ${modules.size} of ${count} library modules (${first}), and none again on reload (${again})`);
  }

  // A share link carries the playground's text and opens to it, without
  // replacing what another visitor's playground saved.
  const sample = await text('.cm-content');
  await page.click('#share');
  await until(() => location.hash.startsWith('#code='));
  const link = page.url();
  const other = await browser.newPage();
  await other.goto(`${base}#playground`);
  await other.waitForFunction(() => /checked in/.test(document.querySelector('#status').textContent), null, { timeout: 60_000 });
  await other.locator('.cm-content').click();
  await other.keyboard.press('Control+A');
  await other.keyboard.type('// my own work');
  await other.waitForFunction(() => localStorage.getItem('heather:playground') === '// my own work', null, { timeout: 60_000 });
  await other.goto(link);
  await other.waitForFunction((want) => document.querySelector('.cm-content').innerText === want, sample, { timeout: 60_000 });
  assert.equal(await other.evaluate(() => localStorage.getItem('heather:playground')), '// my own work');
  await other.close();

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

  // The goal at the cursor follows the proof as it is typed: a level on
  // rewriting shows the goal before the rewrite, then the one after it.
  await page.goto(`${base}#world=natural_numbers&level=4`);
  await until(() => document.querySelector('#statement').textContent.includes('succ_eq'));
  await checked();
  await page.locator('.cm-content').click();
  await page.keyboard.press('Control+A');
  await page.keyboard.type('rewrite h;');
  await checked();
  await until(() => /At the cursor/.test(document.querySelector('#goals').textContent) && /⊢ S\(y\) = S\(y\)/.test(document.querySelector('#goals').textContent));
  assert.match(await text('#goals'), /At the cursor\s+x : MyNat\s+y : MyNat\s+h : x = y\s+⊢ S\(y\) = S\(y\)/);
  await page.keyboard.press('Home');
  await until(() => /⊢ S\(x\) = S\(y\)/.test(document.querySelector('#goals').textContent));
  await shot('level-cursor-goal');

  // Hovering a name shows its type.
  const box = await page.evaluate(() => {
    const walker = document.createTreeWalker(document.querySelector('.cm-content'), NodeFilter.SHOW_TEXT);
    for (let node; (node = walker.nextNode()); ) {
      const at = node.textContent.indexOf('h;');
      if (at < 0) continue;
      const range = document.createRange();
      range.setStart(node, at);
      range.setEnd(node, at + 1);
      const { x, y, width, height } = range.getBoundingClientRect();
      return { x, y, width, height };
    }
    return null;
  });
  await page.mouse.move(box.x + box.width / 2, box.y + box.height / 2);
  await until(() => document.querySelector('.type-tooltip')?.textContent === 'x = y');
  await page.mouse.move(0, 0);

  // An error is located in the editor's own lines and underlined.
  await page.goto(`${base}#world=natural_numbers&level=5`);
  await until(() => document.querySelector('#statement').textContent.includes('zero_add'));
  await checked();
  await page.locator('.cm-content').click();
  await page.keyboard.press('Control+A');
  await page.keyboard.type('nonsense_name');
  await until(() => document.querySelector('#messages').textContent.includes('nonsense_name'));
  assert.match(await text('#messages'), /^line 1: unbound name `nonsense_name`/);
  assert.equal(await page.locator('.cm-lintRange-error').count(), 1);

  // The reference solution solves it, and the level list says so.
  await page.click('#solution');
  await until(() => document.querySelector('#banner').textContent.includes('solved'));
  // Level 4 (solved above by the rewrite) and this one.
  assert.equal(await page.locator('#levels li.solved').count(), 2);
  await page.click('#hint');
  assert.match(await text('#hints'), /The Z case computes/);
  await shot('level-solved');

  // The map, the front page: a node a world, an arrow for each import of a
  // world by another that no other arrow already implies. Multiplication builds on the natural numbers, not
  // finished, so it is marked and says so but opens, and its levels rewrite
  // with the addition lemmas, which the session holds as that world's module.
  await page.goto(base);
  await until(() => document.querySelectorAll('#map .world').length > 0);
  const { worlds } = JSON.parse(readFileSync(join(dist, 'worlds/index.json'), 'utf8'));
  assert.equal(await page.locator('#map .world').count(), worlds.length);
  assert.equal(await page.locator('#map svg > path').count(), mapEdges(worlds).length);
  assert.match(await text('#map .world[data-world="natural_numbers"]'), /2 of 9 levels/);
  assert.equal(await page.locator('#map a.world.waiting[data-world="multiplication"]').count(), 1);
  await shot('map');
  await page.click('#map .world[data-world="multiplication"]');
  await until(() => document.querySelector('#statement').textContent.includes('mul_zero'));
  assert.match(await text('#notice'), /builds on The natural numbers, from nothing \(2 of 9 solved\)/);
  // The natural numbers' lemmas are in the inventory, the two the player
  // proved ticked.
  assert.match(await text('#inventory'), /From The natural numbers[^]*add_comm\(a: MyNat, b: MyNat\): add\(a, b\) = add\(b, a\)/);
  assert.deepEqual(await page.locator('#inventory li.mine').allInnerTexts(), [
    'succ_eq(x: MyNat, y: MyNat, h: x = y): S(x) = S(y)',
    'zero_add(n: MyNat): add(Z, n) = n',
  ]);
  await page.goto(`${base}#world=multiplication&level=4`);
  await until(() => document.querySelector('#statement').textContent.includes('mul_one'));
  await checked();
  await page.click('#solution');
  await until(() => document.querySelector('#banner').textContent.includes('solved'));

  // Strict rules, chosen on the map. Lists does not open until the natural
  // numbers are finished, neither from the map nor by its address;
  // multiplication, where a level was solved above, reopens.
  // In the natural numbers a level opens once the levels before it are
  // solved, and no reference solution is offered.
  await page.goto(base);
  await until(() => document.querySelectorAll('#map .world').length > 0);
  await page.selectOption('#gating', 'strict');
  assert.equal(await page.evaluate(() => localStorage.getItem('heather:gating')), 'strict');
  assert.equal(await page.locator('#map div.world.closed[data-world="lists"]').count(), 1);
  assert.equal(await page.locator('#map a.world[data-world="multiplication"]').count(), 1);
  await shot('map-strict');
  await page.goto(`${base}#world=lists&level=2`);
  await until(() => document.querySelector('#map-notice')?.textContent.includes('Lists opens once you finish The natural numbers'));
  assert.equal(new URL(page.url()).hash, '#map');
  // Levels 4 and 5 were solved above and level 1 was not: asking for level
  // 7 shows level 1, and says why. The solved levels reopen; the others
  // after level 1 do not.
  await page.goto(`${base}#world=natural_numbers&level=7`);
  await until(() => document.querySelector('#statement').textContent.includes('add_zero'));
  assert.equal(new URL(page.url()).hash, '#world=natural_numbers&level=1');
  assert.match(await text('#notice'), /Level 7 opens once you have solved the levels before it/);
  assert.equal(await page.locator('#solution').isVisible(), false);
  assert.equal(await page.locator('#next').isDisabled(), true);
  assert.equal(await page.locator('#levels li.closed').count(), 6);
  await page.locator('.cm-content').click();
  await page.keyboard.press('Control+A');
  await page.keyboard.type('refl');
  await until(() => document.querySelector('#banner').textContent.includes('solved'));
  assert.equal(await page.locator('#next').isDisabled(), false);
  assert.equal(await page.locator('#levels li.closed').count(), 5);
  await shot('level-strict');

  assert.deepEqual(errors, []);
  console.log('browser: ok');
} finally {
  await browser.close();
  server.close();
}
