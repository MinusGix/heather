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
2. [[wasm-library-bundle]], [[wasm-library-images]] and
   [[wasm-library-lazy-fetch]] (closed): the page ships a library
   (`scripts/web-build --library <roots>`) as sources, resolved imports
   and semantic images. It fetches a module when a check first needs it,
   keeps the files across visits, and replays and re-checks the images in
   the kernel. The site's bundle is `web/library-roots.txt`; images are
   trusted for the first answer and verified in a second worker
   ([[wasm-library-site-bundle]]).
3. [[wasm-check-cancellation]]: an edit stops the check it supersedes
   through a shared flag (the page, when cross-origin isolated, and the
   LSP); left, the kernel and a per-check budget.
4. [[web-tutorial-worlds]]: what the world format and page need next
   (per-level tactic restrictions, world graph, unlock inventory).
5. [[wasm-module-size-and-startup]]: 15 MB module; optimisation,
   compression, caching the compiled module.
6. [[wasm-sat-solver]] and [[wasm-threads]]: close the two capability gaps
   of the WebAssembly build.
7. [[wasm-codegen-backend]]: compile Heather programs *to* WebAssembly, so
   the playground can run them.

## Not decided here

- Hosting: the page is meant for formaliz.ing; what it needs from a host is
  `docs/infrastructure/web-build-design.md` §6.
- CI is decided: `.github/workflows/web.yml` builds the site's page on
  master and keeps `web/dist` as an artifact
  (`docs/infrastructure/web-build-design.md` §6). Branches stay on the
  native world gate and the wasm `cargo check`.
