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
  flags:['Decision'], issues:['sample'], sections:{Decision:'Use the new scanner?', Resume:'Technical instructions. See [[sample]].', Handoff:'Check the assembly.'}};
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
  await page.waitForSelector('#handoff');
  assert.equal(await page.isVisible('#handoff .technical .block'), false);
  assert.match(await page.innerText('#handoff'), /new scanner/);
  await page.click('#handoff summary');
  assert.match(await page.innerText('#handoff'), /Technical instructions/);
  assert.match(await page.innerText('#handoff'), /Check the assembly/);
  await page.click('.lane [data-work=client]');
  assert.equal(await page.isVisible('#handoff .technical .block'), true);
  for (const width of [360, 760, 1200]) {
    await page.setViewportSize({width, height:780});
    for (const name of ['base','client']) {
      const button = page.locator('.lane [data-work='+name+']');
      await button.scrollIntoViewIfNeeded();
      const y = (await button.boundingBox()).y;
      await button.click();
      assert.equal((await button.boundingBox()).y, y, 'selection stays in place');
      assert.equal(await page.locator('#plan').evaluate(el => el.scrollTop), 0);
      assert.equal(await page.isVisible('#handoff .technical .block'), false);
      assert.equal(await page.locator('#handoff').getAttribute('data-id'), name);
    }
  }
  await page.click('[data-mode=review]');
  assert.equal(await page.locator('.lane .stream').count(), 1);
  await page.click('[data-v=paths]');
  await page.selectOption('#target','client');
  assert.equal(await page.locator('.tree button').count(), 2);
  await page.check('#pending');
  assert.equal(await page.locator('.tree button').count(), 1);
  await page.setViewportSize({width:360, height:760});
  await page.click('#handoff summary');
  await page.click('#handoff [data-slug=sample]');
  assert.match(await page.innerText('.latest'), /Worked/);
  assert.equal(await page.isVisible('#side'), false);
  assert.equal(await page.isVisible('#detail'), true);
  await page.click('#detail [data-work=client]');
  await page.waitForSelector('#handoff');
  await page.goto(root+'#sel=sample');
  await page.waitForSelector('h1.dtitle');

  data.queue = [
    {...client, lane:'inbox', inboxArea:'First release'},
    {...base, lane:'inbox', inboxArea:'Tools & libraries'},
    {...base, id:'editor', lane:'inbox', inboxArea:'Tools & libraries', title:'Editor'},
  ];
  await page.goto(root+'#v=queue');
  await page.reload();
  await page.waitForSelector('.inbox-area');
  const openAreas = page.locator('.inbox-area[open]');
  assert.equal(await openAreas.count(), 1);
  assert.match(await openAreas.locator('summary').innerText(), /First release\s*1/);
  const tools = page.locator('.inbox-area').last();
  assert.match(await tools.locator('summary').innerText(), /Tools & libraries\s*2/);
  await tools.locator('summary').click();
  await tools.locator('[data-work=editor]').click();
  assert.equal(await openAreas.count(), 2);
  await page.locator('.inbox-area summary').first().click();
  await tools.locator('[data-work=base]').click();
  assert.equal(await openAreas.count(), 1);
  await page.click('[data-mode=review]');
  assert.equal(await page.locator('.inbox-area').count(), 1);
  assert.equal(await page.isVisible('.inbox-area [data-work=client]'), true);
  await page.click('[data-mode=all]');
  await tools.locator('summary').click();
  await page.click('#handoff [data-work=base]');
  assert.equal(await page.isVisible('.inbox-area [data-work=base]'), true);
  await page.reload();
  await page.waitForSelector('.inbox-area [data-work=base]');
  assert.equal(await openAreas.count(), 1);
  assert.deepEqual(errors, []);
} finally {
  await browser.close();
}
