// The checker's thread: one `HeatherHost` over the WebAssembly module, asked
// by the page with `{ id, op, args }` and answering `{ id, result, ms }`.
// Checking is synchronous inside the module, so it runs here and never on
// the page's thread. Where the page can share memory with this worker
// (`crossOriginIsolated`), its first message is `{ type: 'interrupt', flag }`,
// an `Int32Array` it sets to stop a check a newer edit supersedes; the page
// still restarts this worker if a check runs too long.

import { HeatherHost } from './heather.js';

async function compile() {
  const response = fetch('heather.wasm');
  try {
    return await WebAssembly.compileStreaming(response);
  } catch {
    // A server that does not say `application/wasm`.
    return WebAssembly.compile(await (await fetch('heather.wasm')).arrayBuffer());
  }
}

const compiled = compile();
let interrupt;
let ready = null;
// The library the build bundled beside the page (`scripts/web-build
// --library`): its manifest at start, a module's files when a check first
// needs them (`HeatherHost.loadLibrary`). Those files' names change with
// their bytes, so they are kept in Cache Storage across visits and read
// from there before the network; a server's own caching rules for them
// (GitHub Pages allows ten minutes) then matter only for the first visit.
const library = 'heather-library';
const store = typeof caches === 'undefined' ? Promise.resolve(null) : caches.open(library).catch(() => null);

async function read(path, binary, { immutable = false } = {}) {
  const url = new URL(path, self.location.href).href;
  const cache = immutable ? await store : null;
  let response = cache ? await cache.match(url).catch(() => undefined) : undefined;
  if (!response) {
    // The manifest is asked of the server every time (a stale one would
    // name files a new build removed); the rest never change.
    response = await fetch(url, immutable ? {} : { cache: 'no-cache' });
    if (!response.ok) throw new Error(`${path}: ${response.status}`);
    if (cache) await cache.put(url, response.clone()).catch(() => {});
  }
  return binary ? new Uint8Array(await response.arrayBuffer()) : response.text();
}

// Drop kept files the current manifest no longer names (an older build's).
async function prune(paths) {
  const cache = await store;
  if (!cache) return;
  const keep = new Set(paths.map((path) => new URL(path, self.location.href).href));
  for (const request of await cache.keys()) {
    if (!keep.has(request.url)) await cache.delete(request);
  }
}

function host() {
  ready ??= compiled.then(async (module) => {
    const checker = await HeatherHost.create(module, { interrupt, onOutput: (fd, text) => postMessage({ type: 'output', fd, text }) });
    const modules = await checker.loadLibrary(read);
    if (modules) {
      postMessage({ type: 'library', modules });
      prune(checker.libraryPaths()).catch(() => {});
    }
    return checker;
  });
  return ready;
}

onmessage = async ({ data }) => {
  if (data.type === 'interrupt') {
    interrupt = data.flag;
    return;
  }
  const { id, op, args } = data;
  try {
    const checker = await host();
    const started = performance.now();
    const result = await checker[op](...args);
    postMessage({ id, result, ms: performance.now() - started });
  } catch (error) {
    postMessage({ id, error: String(error?.stack ?? error) });
  }
};
