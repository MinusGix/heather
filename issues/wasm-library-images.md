---
title: Semantic module images in the browser instead of elaborating the library from source
status: open
labels: [wasm,web,cache,images]
area: infrastructure
created: 2026-12-09
updated: 2026-12-09
---

In the browser every check of a buffer that imports the library elaborates
its closure from source on first use ([[wasm-library-bundle]]). For a
`sums.hthr`-sized closure that is seconds; for `import tactics;` it is most
of the library. The CLI avoids exactly this with semantic module images
(`docs/infrastructure/semantic-module-images-design.md`): the elaborated
world, written once and replayed, with kernel re-checking or a vouching
cache.

## What it would take

- **Ship images**: `scripts/web-build` writes the images of the library
  modules the page offers, built by the native CLI (the format is the
  same on both; check that nothing in it is pointer-width or endianness
  dependent, since wasm32 is 32-bit little-endian).
- **Replay without threads**: image decode runs on dedicated big-stack
  threads (`crates/elab/src/module_image.rs`, `run_on_decode_stack`,
  `DECODE_THREAD_STACK`), and WASI preview 1 has no threads. Decode on the
  calling thread inside the module's 16 MiB stack, or raise the stack for
  that, and measure what depth decode needs.
- **Trust**: replay re-checks bindings in the kernel, which is the property
  the page needs (a downloaded image is untrusted input). Keep it; the
  vouching declaration cache has no place in a browser.
- **Fetch lazily**: an image per module, fetched when an import needs it,
  cached by the browser (HTTP cache or IndexedDB keyed by the image's hash).

## What it assumes from elsewhere

- **[[wasm-build]]** owns the session. Assumed here: only that the session
  can start from an elaborator other than a fresh prelude one.
