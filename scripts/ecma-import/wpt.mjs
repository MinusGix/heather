// Run the Window variant of the pinned Web Platform Tests in a fresh
// document per file. The full upstream harness supplies all assertions.
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { createServer } from "node:http";
import { createRequire } from "node:module";
import { resolve } from "node:path";

const revision = "268d47fe0e5c674060fc32e088cf956d754715b0";
const urlPins = {
  "url/urlsearchparams-append.any.js": "b3fdef26237562dee586c7768af5b484b3ff9d372595d8a8e59b7ebd1099c19b",
  "url/urlsearchparams-delete.any.js": "946cf6e91d89a4d40ca848430ec8298e2de6fbbd3a9d1efd7b47425ce90a55c1",
  "url/urlsearchparams-foreach.any.js": "10b7a4576bf9c743eb056c3526bd7d072237ee43817d5a3e7af28d172ad0fe5c",
  "url/urlsearchparams-get.any.js": "0bfd999026f963ffc3f021cf509d1e8f3300cddd52c21ebffcd392d8d43bca34",
  "url/urlsearchparams-getall.any.js": "f6501e719a9ab88c648d1bff0da30b2efda7aaa16d9e4220e95a952fdc17be8c",
  "url/urlsearchparams-has.any.js": "568dcc6cb4b4ff7c9fbf59482bcde7b38c1c9da4247dd121894e1fedb8ddf352",
  "url/urlsearchparams-set.any.js": "41771dec1616c4715c33a2a77b3125483c4bce24998e344222e9b8d1f49d68de",
  "url/urlsearchparams-size.any.js": "cc17292db2bc179bd2629be9867ded0b413de399a6ce1fbf8943d012894cac94",
  "url/urlsearchparams-sort.any.js": "cdfc1ef89cfcefa5fae94ebdeaa2a869c47b47b47d08aba4c7db0b6e44b31fca"
};

const urlCounts = {
  "url/urlsearchparams-append.any.js": 4,
  "url/urlsearchparams-delete.any.js": 8,
  "url/urlsearchparams-foreach.any.js": 8,
  "url/urlsearchparams-get.any.js": 2,
  "url/urlsearchparams-getall.any.js": 2,
  "url/urlsearchparams-has.any.js": 4,
  "url/urlsearchparams-set.any.js": 2,
  "url/urlsearchparams-size.any.js": 4,
  "url/urlsearchparams-sort.any.js": 17,
};

const indexedDB = process.argv[2] === "--indexeddb";
const [checkout, engine, executable] = process.argv.slice(indexedDB ? 3 : 2);
const versionEvent = "IndexedDB/idbversionchangeevent.any.js";
const support = "IndexedDB/resources/support.js";
const pins = indexedDB ? {
  [versionEvent]: "2f8450eaddec13a820feefba0710bca5a5e66f3f296d17b55898e622d43c300b",
  [support]: "3bbc4fa7b1a4e2354a05322b4fd4e3ac1afad6ad065af746d9fc377ee28ef1a7",
} : urlPins;
pins["resources/testharness.js"] = "7a108d7cfa98ac413ddb38f82fd509fb2037dfcc25ccf466567520cbb6bdf1fa";
const counts = indexedDB ? { [versionEvent]: 1 } : urlCounts;
if (!checkout || !(engine === "--verify" || (executable && ["chrome", "firefox"].includes(engine)))) {
  throw new Error("Usage: node wpt.mjs [--indexeddb] CHECKOUT --verify | CHECKOUT chrome|firefox EXECUTABLE");
}

function script(file) {
  const source = readFileSync(resolve(checkout, file));
  if (createHash("sha256").update(source).digest("hex") !== pins[file]) {
    throw new Error(file + " does not match web-platform-tests/wpt@" + revision);
  }
  return '<script src="data:text/javascript;charset=utf-8;base64,' + source.toString("base64") + '"></script>';
}

const harness = script("resources/testharness.js");
const files = Object.keys(pins).filter(file => file.endsWith(".any.js"));
const sources = files.map(file => [file, (file === versionEvent ? script(support) : "") + script(file)]);

if (Object.keys(counts).length !== files.length || !files.every(file => counts[file] > 0)) {
  throw new Error("Missing WPT test counts");
}
if (engine === "--verify") {
  console.log("Verified", Object.keys(pins).length, "sources at web-platform-tests/wpt@" + revision);
  process.exit(0);
}

// An opaque about:blank origin cannot use IndexedDB. Serve only an
// empty document on an ephemeral loopback port, then close the listener.
// Run the pinned scripts offline in Puppeteer's temporary profile.
async function giveTestOrigin(page) {
  const server = createServer((_, response) => {
    response.writeHead(200, { "Content-Type": "text/html" });
    response.end("<!doctype html><title>WPT</title>");
  });
  await new Promise((resolve, reject) => {
    server.once("error", reject);
    server.listen(0, "127.0.0.1", resolve);
  });
  try {
    await page.goto("http://127.0.0.1:" + server.address().port + "/");
  } finally {
    server.close();
  }
}

async function run(browser, file, source) {
  const page = await browser.newPage();
  try {
    if (file === versionEvent) await giveTestOrigin(page);
    await page.setOfflineMode(true);
    const errors = [];
    page.on("pageerror", e => errors.push(String(e)));
    await page.setContent(`<!doctype html><meta charset="utf-8"><title>${file}</title>
      ${harness}
      <script>
        setup({output: false});
        add_completion_callback((tests, status) => {
          window.summary = {
            status: status.status,
            message: status.message,
            count: tests.length,
            failures: tests.filter(t => t.status !== t.PASS).map(t => [t.name, t.status, t.message])
          };
        });
      </script>
      ${source}
      <body></body>`);
    await page.waitForFunction(() => window.summary !== undefined);
    const result = await page.evaluate(() => window.summary);
    if (errors.length || result.status !== 0 || result.count !== counts[file]) {
      throw new Error(file + ": " + JSON.stringify({errors, result}));
    }
    console.log(file, result.count - result.failures.length, "/", result.count);
    for (const [name, status, message] of result.failures) {
      console.log("  FAIL", name, status, message);
    }
    return result;
  } finally {
    await page.close();
  }
}

const { default: puppeteer } = createRequire(resolve("target/ecma/browser/package.json"))("puppeteer-core");
const browser = await puppeteer.launch({ browser: engine, executablePath: resolve(executable), headless: true });
try {
  console.log(await browser.version(), "web-platform-tests/wpt@" + revision);
  let count = 0, failed = 0;
  for (const [file, source] of sources) {
    const result = await run(browser, file, source);
    count += result.count;
    failed += result.failures.length;
  }
  console.log(count - failed, "/", count, "WPT Window tests passed");
  if (failed) process.exitCode = 1;
} finally {
  await browser.close();
}
