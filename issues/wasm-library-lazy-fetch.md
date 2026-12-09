---
title: Fetch the page's library modules by import, and cache them across visits
status: open
labels: [wasm,web,library]
area: infrastructure
created: 2026-12-09
updated: 2026-12-09
---

The page ships its library as `heather web-bundle` writes it
(`scripts/web-build --library …`, [[wasm-library-images]]): sources,
resolved imports and semantic images, which the worker fetches **whole** at
start and hands to the session. For `sorting`'s 22-module closure that is
7.4 MB of images (about 0.8 MB gzipped) and 0.7 MB of sources, fetched
before the first check. A whole-`lib/std` bundle would be much larger.

## What to build

- **Fetch by import.** Fetch a module only when a check's closure needs
  it. Either the session answers "these modules are missing" and the page
  fetches them and retries, or the worker walks the manifest's `imports`
  lists itself, since they are already the loader's resolution. The second
  needs no new protocol; the first keeps resolution in Rust.
- **Cache across visits.** Images are content-addressed by their key, so
  name the files by key (or a content hash) and serve them with long
  `Cache-Control` lifetimes. IndexedDB is an option if the HTTP cache
  proves unreliable.
- **Choose the site's bundle.** Which roots formaliz.ing ships, and whether
  the curriculum worlds import any of them. Every buffer implicitly imports
  `common` once the bundle holds it, as the CLI does: in the module, the
  first check of any buffer replays `common`'s 20-module closure in about
  0.9 s, then about 1 ms per check.
- **Measure in browsers.** The 1.1 s replay of `sorting`'s closure is
  Node's. Measure in Chromium and Firefox, and on a phone.
