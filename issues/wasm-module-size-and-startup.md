---
title: The web module's size and start-up: optimisation, compression and caching
status: open
labels: [wasm,web,performance]
area: infrastructure
created: 2026-12-09
updated: 2026-12-09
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
