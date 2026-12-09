---
title: Give the web page the standard library's sources
status: closed
labels: [wasm,web,library]
area: infrastructure
created: 2026-12-09
updated: 2026-12-09
---

The web session holds modules by name in memory and resolves imports among
them ([[wasm-build]]; `crates/web/src/lib.rs`). The page loads only the
world it plays, so a world or a playground buffer that writes `import nat;`
gets "no module `nat` in this session".

The module itself handles the library: in Node, setting all of `lib/`'s
modules into one session (559 modules, keyed by stem, `lib/std` first as the
LSP's search order has it) and checking `examples/readme/sums.hthr` works;
its 19-module closure elaborates from source in about the native CLI's
single-thread CPU time.

## What to build

- `scripts/web-build` writes the library's sources into `web/dist/lib/`
  with an index from module name to path (the loader's resolution order,
  `crates/cli/src/loader.rs`, so the page and the CLI agree on which `nat`).
- The page fetches a module when an import names it: either the session
  asks back (an "unresolved imports" answer listing names, the page fetches
  and retries), or the page reads `leading_imports` itself. The first keeps
  resolution in Rust; prefer it.
- Duplicate stems across directories: the CLI picks by search order; record
  the same choice in the index rather than re-deriving it in JavaScript.

Cold elaboration of a large closure stays slow in a browser (`tactics`
pulls in most of the library); [[wasm-library-images]] is the answer to
that, and this issue is its prerequisite only for the names and layout.

## Log

- 2026-12-09: Done by [[wasm-library-images]]'s bundle. `heather web-bundle` writes the
  sources with the loader's own resolution of each module's imports. That
  covers duplicate stems by search order, qualified-path modules and the
  implicit `common`, so the page never re-derives it. `scripts/web-build
  --library <roots>` ships it, and the worker loads it whole at start.
  Fetching by import is [[wasm-library-lazy-fetch]].
