---
title: The web module's size and start-up: optimisation, compression and caching
status: closed
labels: [wasm,web,performance]
area: infrastructure
created: 2026-12-09
updated: 2026-12-23
---

The release WebAssembly module ([[wasm-build]]) is about 15 MB
uncompressed, built without `wasm-opt`. Node compiles it in tens of
milliseconds (lazily, tier-up later); a browser on a slow connection pays
the download first. Nothing is measured in a browser yet.

## Levers, cheapest first

- **Compression**: a static host serving brotli or gzip. Measured
  2026-12-09 on the release module: 15.2 MB raw, 4.2 MB gzip -9, 2.9 MB
  brotli at quality 11. This alone may be enough for a first public page.
- **`wasm-opt -Oz` or `-O2`**: `scripts/web-build` runs it when it is on
  `PATH` (binaryen is not installed in the cloud image).
- **Profile settings for the web build**: `opt-level = "s"`, `lto`,
  `codegen-units = 1`, `panic = "abort"` (already the target's default)
  in a dedicated Cargo profile, so native profiles are untouched. Check the
  speed cost against the size gain: checking is the module's whole job.
- **Caching the compiled module**: `WebAssembly.compileStreaming` plus the
  HTTP cache is usually enough; IndexedDB storage of a compiled `Module` is
  no longer supported in most browsers.
- **What the module contains**: the elaborator links code the session never
  runs (native compilation drivers reachable through the host, x86
  certificate generation). A size profile (`twiggy` or similar) says
  whether any of it is worth gating.

Also open: measuring check times in browsers (V8, SpiderMonkey,
JavaScriptCore) against Node and native, and recording the shape in
`docs/infrastructure/web-build-design.md` §5.

## Log

- 2026-12-11: Measured `wasm-opt` with binaryen 132 (its npm build; nothing on PATH
  here). `-O2` takes 15.5 MB to 11.7 MB raw, but only 2.90 to 2.80 MB as
  brotli and 4.28 to 3.97 MB as gzip. `-Oz` is about the same. Neither
  moved check or replay times beyond noise, and the JS build takes 3–5
  minutes, so `scripts/web-build` still runs it only when it is on PATH.
  `heather.wasm` keeps its name: as one file it revalidates with a single
  304 after the host's cache lifetime. That is unlike the library's dozens
  of files, which are content-named and kept in Cache Storage
  ([[wasm-library-lazy-fetch]]). Chromium numbers are in
  `docs/infrastructure/web-build-design.md` §5, from `web/test/measure.mjs`.
  Still to measure: Firefox, Safari and a phone. DevTools throttling is no
  stand-in, because it does not slow the worker.
- 2026-12-23: Closed: merged into [[wasm-build]]. Part of bringing the page back
