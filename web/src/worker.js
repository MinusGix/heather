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
function host() {
  ready ??= compiled.then((module) =>
    HeatherHost.create(module, { interrupt, onOutput: (fd, text) => postMessage({ type: 'output', fd, text }) }),
  );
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
