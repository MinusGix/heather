---
title: Compile without C, and remove the C path once nothing needs it
status: open
labels: [k1,native]
area: heather-in-heather
created: 2026-12-23
updated: 2026-12-24
---

Minus, 2026-12-23: "We do not want C-based compilation at all, we're trying to sidestep the old regime." Then
`heather build` and `heather run` wrote C and called `cc`, and `crates/k1-owned` compiles sixteen fixed kernels through GCC
14.2.0 and compares the bytes with templates. The new compiler in `lib/native` proves its own bytes
([the design](../docs/native/compiler-design.md)).

Nothing new should build on the C path. It goes in this order:

- [x] `heather build` makes object files with the new compiler for every function that it can compile. C is left for functions on `Nat`, which the new compiler
      doesn't know, and the output says so. The project that `heather new` makes exports one, so it has to change first (question 20 of the design).
- [ ] The sixteen kernels of `crates/k1-owned` compile with the new compiler, or are written down as programs that it can't
      compile yet. Then `crates/k1-owned`, `heather build --owned` and `heather verify-cert` are deleted. Seven of their
      tests are ignored since 2026-12-23, because they fail with any other GCC ([[k1-owned-kernels-gcc-pin]]).
- [ ] `heather build` and `heather run` stop writing C, and `crates/k1-codegen` is deleted.

A C compiler is still useful in tests, as a caller of our object files and to compare speed.
