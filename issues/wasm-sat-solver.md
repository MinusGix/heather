---
title: SAT-decided goals in the WebAssembly build
status: closed
labels: [wasm,web,sat,bv_decide]
area: infrastructure
created: 2026-12-09
updated: 2026-12-23
---

The WebAssembly build has no SAT solver: CaDiCaL (`vendor/cadical`) is C++,
`wasm32-*` has no C library to build it against, so `crates/sat` answers
`SatError::Unavailable` there and the `Sat` host request refuses with a
message naming the build ([[wasm-build]]). The solver is an untrusted
oracle whose LRAT refutations the kernel checks, so the gap is capability
(`bv_decide` and whatever else asks `Sat`), never soundness.

## Options

- **wasi-sdk**: compile CaDiCaL and the shim (`crates/sat/src/shim.cpp`)
  for `wasm32-wasip1` with wasi-sdk's clang, libc and libc++. CaDiCaL uses
  no threads; exceptions may need `-fno-exceptions` or wasi-sdk's
  exception support. The gate in `crates/sat/build.rs` and `src/lib.rs`
  narrows from `target_family = "wasm"` to "no wasi-sdk found". Cost: a
  build-time toolchain dependency for the web build only.
- **A solver in Rust**: no C toolchain at all, but it has to emit LRAT (or
  a proof format the existing trimming converts), which rules out most
  crates as they are.

wasi-sdk is the smaller step and keeps one solver.

## Log

- 2026-12-23: Closed: merged into [[wasm-build]]. Part of bringing the page back
