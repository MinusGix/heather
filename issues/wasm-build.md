---
title: Heather in the browser again
status: open
labels: [wasm, web, tooling, editor, lost-in-cutover]
area: infrastructure
created: 2026-12-09
updated: 2026-12-23
milestone: [none]
---

The old toolchain ran in a web page: an editor with goals, messages and a tutorial, with
nothing on a server. `crates/web` and `heather web-bundle` went with the old
crates, so `scripts/web-build` can't run. The page itself is still in `web/`, and the plan
for it in `docs/infrastructure/web-build-design.md`.

A visitor could try this without installing anything, and see the goal at the cursor:

```heather
theorem same(n: Nat, h: n = 3): n = 3 { ?goal }
```

## Work

1. Build the new checker for `wasm32-wasip1`. `crates/sat` holds C++ (CaDiCaL), and
   checking uses threads (`crates/k1-modules/src/schedule.rs` takes at least two), so both
   need a way without them.
2. A session that keeps modules in memory and answers with errors and goals. The language
   server needs the same ([[lsp-from-the-meta-layer]]), so build it once.
   Reusable: `git show legacy-final-2026-12:crates/web/src/lib.rs` and `host.rs`.
3. Ship the library as sources and checked modules, and fetch a module when it is needed.
4. Build it again in `.github/workflows/web.yml`, whose job `page` waits for `crates/web/Cargo.toml` and is always skipped.
   All six files named in `web/library-roots.txt` have moved or are gone, and `web/src/app.js` still writes `refl`.

The tutorial is [[web-tutorial-worlds]]. Compiling Heather programs to WebAssembly is
[[wasm-codegen-backend]]. The page is meant for formaliz.ing.

Learned the first time:
- `wasm32-unknown-unknown` has no clock and `Instant::now()` panics there. WASI needs a
  shim of about 200 lines, `web/src/wasi.js`.
- An edit rechecked in under 10 ms once the imports were loaded.

## Done when

The page on a static host shows the goal of the example, and a proof with `omega` checks.

The text before the move to K1: `git show legacy-final-2026-12:issues/wasm-build.md`.

## From merged issues

- [[wasm-check-cancellation]]: Stopping a check: the page set a flag in a SharedArrayBuffer, and the checker asked for it at every expression and before each declaration. That needs a cross-origin isolated page. Without it only ending the worker works, which loses the loaded imports. The kernel never asked for the flag, and a time limit per check was still missing.
- [[wasm-module-size-and-startup]]: Size of the old module: 15.2 MB, 4.2 MB with gzip, 2.9 MB with brotli. wasm-opt -O2 made it 11.7 MB, but only 2.8 MB with brotli, and didn't change the speed, so compressing on the host is what matters. Firefox, Safari and phones were never measured.
- [[wasm-sat-solver]]: The SAT solver, for bv_decide: either compile CaDiCaL with wasi-sdk (it uses no threads; exceptions need care), or use a solver in Rust that writes LRAT. wasi-sdk is the smaller step. The kernel checks the refutation, so a missing solver only means that such goals are refused.
- [[wasm-threads]]: Threads in a browser need wasm32-wasip1-threads, a SharedArrayBuffer and COOP/COEP headers from the host. Levels of the tutorial checked in milliseconds on one thread, so this can wait.
