---
title: Choose the site's library bundle and measure its replay in browsers
status: closed
labels: [wasm,web,library]
area: infrastructure
created: 2026-12-10
updated: 2026-12-11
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

## Log

- 2026-12-11: Bundle chosen, replay made fast, Chromium measured; Firefox, Safari and
  phones stay with [[wasm-module-size-and-startup]].

  - **The bundle** is `web/library-roots.txt`: `omega`, `ring`, `linarith`,
    `simp`, `grind` and `sorting`. That is 41 modules, 16 MB of images
    (about 2.3 MB gzipped), fetched only as imported.
    `scripts/web-build --site` builds it. `rat` and the `tactics` facade
    are left out while they fail from source at master.
  - **`common`:** a level imports only what its world writes
    (`Session::check_level`), so worlds skip `common`'s replay and
    `common`'s automation. Playground buffers keep the CLI's implicit
    `common`.
  - **Where a replay's time goes:** `loads()` now reports each phase. For
    `sorting`'s 22 images: decode about 80 ms, move about 10 ms, kernel
    re-check about 740–1030 ms, so about 90% is the re-check.
  - **Trusted first, verified after:** the checker replays images without
    the re-check and lists them as `trusted`. A second worker `verify`s
    them with it, and the page calls nothing checked or solved until it
    agrees. If an image fails, the page stops trusting and checks again.
    In Chromium, first answers dropped from 1.2 s to 0.33 s (no imports)
    and from 2.6 s to 0.5 s (`import grind`). Verification follows 1.0 s
    and 2.4 s later.
  - **Measuring:** `web/test/measure.mjs` prints the table, and CI puts it
    in each run's summary. DevTools' CPU throttling does not reach the
    worker, so a phone needs a phone.

- 2026-12-11: After merging master, the same six roots close over 50
  modules (was 41): 27 MB of images, about 3.4 MB gzipped (was 16 MB and
  2.3 MB). A buffer with no imports still fetches 20 of them. `rat` and
  `tactics` stay out: [[library-fails-from-source-bitvec-signed-omega]] is
  still open.
