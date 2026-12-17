// node scripts/issue-web.test.mjs with Playwright installed as for web/test.
// Set CHROME_BIN to exercise a system browser. Routes stay inside the test.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { playwright } from '../web/test/serve.mjs';

const html = readFileSync(new URL('./issue-web.html', import.meta.url));
const issue = {slug:'sample', title:'Check a new client', status:'open', labels:[], links:[],
  blockedBy:[], milestones:['demo'], updated:'2026-10-01', body:'## Log\n- 2026-10-01: Worked.'};
const base = {id:'base', title:'Foundation', lane:'done', reviewed:'2026-10-01', flags:[],
  milestones:[], issues:[], needs:[], newer:[], waiting:[], sections:{Evidence:'Verified.'}};
const client = {...base, id:'client', title:'Caller', lane:'now', needs:['base'],
  flags:['Decision'], issues:['sample'], sections:{Decision:'See [[sample]].'}};
const data = {stamp:'test', today:'2026-10-01', issues:[issue], queue:[client,base]};
// A system Chrome only needs playwright-core, with no browser downloads.
const driver = process.env.CHROME_BIN ? createRequire(import.meta.url)('playwright-core') : playwright();
const browser = await driver.chromium.launch({
  executablePath:process.env.CHROME_BIN, chromiumSandbox:true,
});
try {
  const page = await browser.newPage();
  page.setDefaultTimeout(5000);
  const errors = [];
  page.on('pageerror', e => errors.push(e));
  const root = 'https://viewer.test/subdir/';
  await page.route('**/*', route => {
    const url = route.request().url();
    if (url === root) return route.fulfill({body:html, contentType:'text/html'});
    if (url === root+'api/issues') return route.fulfill({json:data});
    if (url === root+'api/stamp') return route.fulfill({body:data.stamp});
    return route.abort();
  });
  await page.goto(root);
  await page.click('[data-mode=review]');
  assert.equal(await page.locator('.lane .stream').count(), 1);
  await page.click('[data-v=paths]');
  await page.selectOption('#target','client');
  assert.equal(await page.locator('.tree button').count(), 2);
  await page.check('#pending');
  assert.equal(await page.locator('.tree button').count(), 1);
  await page.setViewportSize({width:360, height:760});
  await page.click('#handoff [data-slug=sample]');
  assert.match(await page.innerText('.latest'), /Worked/);
  assert.equal(await page.isVisible('#side'), false);
  assert.equal(await page.isVisible('#detail'), true);
  await page.click('#detail [data-work=client]');
  await page.waitForSelector('#handoff');
  await page.goto(root+'#sel=sample');
  await page.waitForSelector('h1.dtitle');
  assert.deepEqual(errors, []);
} finally {
  await browser.close();
}
