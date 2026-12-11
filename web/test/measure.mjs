// How long the page's first check takes in a browser, by buffer: the
// numbers issues/wasm-library-site-bundle.md asks for.
//
//   scripts/web-build --site && node web/test/measure.mjs
//
// For each buffer, a fresh browser profile opens the page on it (a share
// link, or a level)
// and reports the first check as the page shows it, then when the second
// worker has verified the library images the check trusted (the page's
// status says how much later): the check in the
// worker (fetching and replaying the library modules it needs, then the
// buffer) and the round trip from the page (adding the module's compile
// and instantiation on a first check). Then it reloads, so the library
// comes from the worker's Cache Storage and the module from the HTTP cache,
// and reports that check too. The server is local: network time is not in
// these numbers, and neither is a slow phone: DevTools' CPU throttling
// slows the page's own thread, not the worker that checks (measured: 4×
// throttling left these numbers within noise), so it is no stand-in.

import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { deflateRawSync } from 'node:zlib';

import { playwright, serve } from './serve.mjs';

const here = dirname(fileURLToPath(import.meta.url));

const share = (text) => `#code=${deflateRawSync(Buffer.from(text)).toString('base64url')}`;
const buffers = [
  ['level (prelude only)', '#world=natural_numbers&level=5'],
  ['no imports (common)', share('theorem t(): Zero = Zero { refl }\n')],
  ['import omega', share('import omega;\n\ntheorem t(a: Nat, b: Nat, h: a < b): a + 1 <= b { omega(h) }\n')],
  ['import grind', share('import grind;\n\ntheorem t(): Zero = Zero { refl }\n')],
];

const { server, base } = await serve(join(here, '../dist'));
const { chromium } = playwright();
const browser = await chromium.launch();
const status = async (page) => {
  await page.waitForFunction(() => /checked in|stopped/.test(document.querySelector('#status').textContent), null, { timeout: 300_000 });
  const first = await page.locator('#status').innerText();
  await page.waitForFunction(() => !/verifying/.test(document.querySelector('#status').textContent), null, { timeout: 300_000 });
  const settled = await page.locator('#status').innerText();
  return first === settled ? first : settled.replace(' · library verified', ', library verified');
};
try {
  console.log('buffer\tfirst visit\treload');
  for (const [name, hash] of buffers) {
    const context = await browser.newContext();
    const page = await context.newPage();
    await page.goto(base + hash);
    const first = await status(page);
    await page.reload();
    const again = await status(page);
    console.log(`${name}\t${first}\t${again}`);
    await context.close();
  }
} finally {
  await browser.close();
  server.close();
}
