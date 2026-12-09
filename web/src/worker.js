// The checker's thread: one `HeatherHost` over the WebAssembly module, asked
// by the page with `{ id, op, args }` and answering `{ id, result, ms }`.
// Checking is synchronous inside the module, so it runs here and never on
// the page's thread; the page restarts this worker if a check runs too long.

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

const ready = compile().then((module) =>
  HeatherHost.create(module, { onOutput: (fd, text) => postMessage({ type: 'output', fd, text }) }),
);

onmessage = async ({ data }) => {
  const { id, op, args } = data;
  try {
    const host = await ready;
    const started = performance.now();
    const result = await host[op](...args);
    postMessage({ id, result, ms: performance.now() - started });
  } catch (error) {
    postMessage({ id, error: String(error?.stack ?? error) });
  }
};
