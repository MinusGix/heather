---
title: Fetch the page's library modules by import, and cache them across visits
status: closed
labels: [wasm,web,library]
area: infrastructure
created: 2026-12-09
updated: 2026-12-10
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

Choosing the site's bundle and measuring it in browsers moved to
[[wasm-library-site-bundle]].

## Log

- 2026-12-10: Done, keeping resolution in Rust. The worker reads only `library.json` at
  start, and `set_imports` tells the session every module by name. A check
  whose closure reaches modules with no source answers `Report::missing`:
  all of them, in dependency order, walked through the manifest's imports.
  `HeatherHost` fetches those modules and checks again. `heather web-bundle`
  names files by 64 bits of their SHA-256, and the worker keeps them in
  Cache Storage, revalidates only the manifest, and drops files no manifest
  names. A buffer with no imports now fetches `common`'s 20 modules of
  `sorting`'s 22. In headless Chromium the e2e shows a reload fetching no
  library file. Tests: `crates/web/tests/session.rs`, `crates/cli/tests/web_bundle.rs`
  (the closure listed missing, names that change only with a module's bytes),
  `web/test/smoke.mjs` and `web/test/browser.mjs`.
