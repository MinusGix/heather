---
title: Compile without C, and remove the C path once nothing needs it
status: open
labels: [k1,native]
area: heather-in-heather
created: 2026-12-23
updated: 2026-12-23
---

Minus, 2026-12-23: "We do not want C-based compilation at all, we're trying to sidestep the old regime." Today
`heather build` and `heather run` write C and call `cc`, and `crates/k1-owned` compiles sixteen fixed kernels through GCC
14.2.0 and compares the bytes with templates. The new compiler in `lib/native` proves its own bytes
([the design](../docs/native/compiler-design.md)).

Nothing new should build on the C path. It goes in this order:

- [ ] `heather build` makes object files with the new compiler for every function that it can compile.
- [ ] The sixteen kernels of `crates/k1-owned` compile with the new compiler, or are written down as programs that it can't
      compile yet. Then `crates/k1-owned`, `heather build --owned` and `heather verify-cert` are deleted. Seven of their
      tests are ignored since 2026-12-23, because they fail with any other GCC ([[k1-owned-kernels-gcc-pin]]).
- [ ] `heather build` and `heather run` stop writing C, and `crates/k1-codegen` is deleted.

A C compiler is still useful in tests, as a caller of our object files and to compare speed.

## From merged issues

- [[c-backend-multiplication-and-memory]]: Until heather run stops using C, a first project meets two limits: a function that uses * is refused (tested in crates/k1-cli/tests/projects.rs), and a built object has 4096 slots, so a recursive triangle(80) stops with SIGILL. What replaces heather run has to do both.
- [[k1-owned-kernels-gcc-pin]]: With GCC 16.2.0 only sum compiles and the other 15 kernels fail with 'unsupported .text encoding'. With 15.3.0 only sum and find_zero compile (crates/k1-owned/README.md). Ubuntu's GCC 14.2.0 failed on all, because it puts endbr64 at the start of each function; since 2026-12-23 they are compiled with -fcf-protection=none.
