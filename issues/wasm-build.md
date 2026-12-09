---
title: Heather in the browser: the WebAssembly build, web editor and tutorial worlds
status: open
labels: [wasm,web,tooling,editor]
area: infrastructure
created: 2026-12-09
updated: 2026-12-09
---

Umbrella for running Heather in a browser, the way Lean runs in
lean4web and the Natural Number Game: the checker compiled to WebAssembly,
an editor with an infoview, and tutorial *worlds*. No WebAssembly *code
generation* is involved (that is [[wasm-codegen-backend]]); this is the
compiler itself running in a page.

Design and current state: `docs/infrastructure/web-build-design.md`.

## What landed (2026-12-09)

- The elaborator, kernel and evaluator compile for `wasm32-unknown-unknown`
  and `wasm32-wasip1`; `scripts/test` `cargo check`s `heather-web` for
  `wasm32-wasip1` whenever that target is installed, so the build cannot rot
  silently.
- What a WebAssembly build leaves out, each gated on `target_family = "wasm"`
  in one place: CaDiCaL ([[wasm-sat-solver]]), mimalloc, the threaded
  untrusted machine for tactic trees ([[wasm-threads]]), and 64-bit-only
  layout assertions (design doc §3.3).
- `crates/web`: a checking session over in-memory modules, the world format,
  and a raw export ABI; tested natively (`crates/web/tests`).
- `web/`: a static page (CodeMirror 6, infoview, worlds), a first-party WASI
  shim, a worker with a watchdog and trap recovery, and
  `web/worlds/natural_numbers.hthr`, a nine-level Nat-game-style world.
  `scripts/web-build` builds it; `node web/test/smoke.mjs` drives the built
  module through the page's JavaScript.

Measured: the module checks `examples/readme/sums.hthr` with its 19-module
library closure from source in about the native CLI's single-thread CPU time,
and re-checks an edited buffer in under 10 ms (cached import prefix).

## Directions

In rough order of value for a public playground and tutorials:

1. [[web-infoview-goals-at-cursor]] (closed, the info tree): goals at the
   cursor, hover types; next, [[info-tree-definitions]] and
   [[info-tree-lazy-spelling]].
2. [[wasm-library-bundle]]: give the page the library, so a world or the
   playground can `import nat;` and friends.
3. [[wasm-library-images]]: load precomputed semantic images instead of
   elaborating the library from source in the browser.
4. [[wasm-check-cancellation]]: stop a running check without losing the
   session, instead of killing the worker.
5. [[web-tutorial-worlds]]: what the world format and page need next
   (per-level tactic restrictions, world graph, unlock inventory).
6. [[wasm-module-size-and-startup]]: 15 MB module; optimisation,
   compression, caching the compiled module.
7. [[wasm-sat-solver]] and [[wasm-threads]]: close the two capability gaps
   of the WebAssembly build.
8. [[wasm-codegen-backend]]: compile Heather programs *to* WebAssembly, so
   the playground can run them.

## Not decided here

- Hosting (GitHub Pages or other) and whether the page is published at all.
- Whether `web/` joins CI beyond the native world gate and the wasm
  `cargo check` (the smoke test needs `scripts/web-build`, about five CPU
  minutes for a release module).
