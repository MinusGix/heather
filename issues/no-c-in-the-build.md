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

## What each kind of function needs

These are the functions that only the way through C takes today. It takes `Nat` as a `uint64_t` and stops the program on an overflow.

| Function | Example | What it needs |
| --- | --- | --- |
| counts and indexes | `fn count(xs: List<u8>) → Nat` | nothing, if its author writes `u64`. Otherwise the compiler has to know that the number fits, from ranges ([§5 of the design](../docs/native/compiler-design.md)) |
| a list of small numbers | `sum(xs: List<Nat>) → Nat` | the same: `List<u64>`, and a sum of words. This is what `heather new` writes, with a theorem that has to be said for words |
| numbers of any size | `fn factorial(n: Nat) → Nat` | large numbers in memory, so an allocator and ownership. C doesn't compute these either: it stops |
| gives back a new list | `fn doubled(xs: List<Nat>) → List<Nat>` | a buffer that the caller lends, which works today for words, or an allocator |
| recursion on a list | `match xs { Cons(x, _) with (ih) => x + ih }` | the reader has to make a loop of it, or a call. Calls and recursion are on `claude/machine-code` |
| builds data on its way | a list of pairs that a later step takes apart | nothing if it never has to be stored. Otherwise an allocator |

And around the functions:

- **A new project.** `heather new` has to write a function on words. Its first build then checks `lib/native`, about a minute, unless the library comes with a cache.
- **`heather run`** compiles a function on `Nat` and a C program that calls it and prints. With the new compiler it can do the same for words. Without a C compiler on the machine it needs a static program
  that prints, or the kernel's evaluator.
- **Tables of constants** need a second section in the object file, and code that finds it. The first is part of object files and depends on nobody else, the second is in `lib/native/machine`.
- **Several routines that call each other** need one object file for a whole program, once calls are on `master`.

Functions on words have two gaps of their own: [[native-reader-long-functions]] and [[spec-fn-in-compiled-code]].

The order: calls in object files, tables, the new project and `heather run` on words. Then C goes, and functions on `Nat` are refused with the advice to use words, until ranges are there.

## From merged issues

- [[c-backend-multiplication-and-memory]]: Until heather run stops using C, a first project meets two limits: a function that uses * is refused (tested in crates/k1-cli/tests/projects.rs), and a built object has 4096 slots, so a recursive triangle(80) stops with SIGILL. What replaces heather run has to do both.
- [[k1-owned-kernels-gcc-pin]]: With GCC 16.2.0 only sum compiles and the other 15 kernels fail with 'unsupported .text encoding'. With 15.3.0 only sum and find_zero compile (crates/k1-owned/README.md). Ubuntu's GCC 14.2.0 failed on all, because it puts endbr64 at the start of each function; since 2026-12-23 they are compiled with -fcf-protection=none.
