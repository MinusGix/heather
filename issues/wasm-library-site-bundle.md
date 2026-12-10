---
title: Choose the site's library bundle and measure its replay in browsers
status: open
labels: [wasm,web,library]
area: infrastructure
created: 2026-12-10
updated: 2026-12-10
---

The page ships a library bundle (`scripts/web-build --library <roots>`,
[[wasm-library-images]]) and fetches its modules by import, keeping them in
the worker's Cache Storage across visits ([[wasm-library-lazy-fetch]]).
What remains is choosing what formaliz.ing ships and measuring it where
people will run it.

## What to decide and measure

- **Choose the site's bundle.** Which roots formaliz.ing ships, and
  whether the curriculum worlds ([[web-tutorial-worlds]]) import any of
  them. A larger bundle now costs only its manifest up front. But every
  buffer implicitly imports `common` once the bundle holds it, as on the
  command line, so a page whose worlds need nothing past the prelude may
  prefer a bundle without `common` (or worlds that state what they use).
- **Measure in browsers.** Replaying `common`'s 20-module closure, with
  its kernel recheck, takes about 0.7 s in Node and 0.9 s in headless
  Chromium (local server, so fetching is negligible), on the first check
  of every visit: Cache Storage saves the download, not the replay.
  Measure Firefox and Safari, and a phone, over a real network.
- **If the replay is too slow on phones**, the levers are a smaller
  `common` closure for the page, or keeping a replayed prefix across visits
  (the session's elaborator state is not serializable today). The recheck
  itself stays: an image is downloaded input and the page has no verdict
  store.
