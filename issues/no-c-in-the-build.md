---
title: Compile without C, and remove the C path once nothing needs it
status: closed
labels: [k1,native]
area: heather-in-heather
created: 2026-12-23
updated: 2026-12-24
---

Minus, 2026-12-23: "We do not want C-based compilation at all, we're trying to sidestep the old regime." Then
`heather build` and `heather run` wrote C and called `cc`, and `crates/k1-owned` compiles sixteen fixed kernels through GCC
14.2.0 and compares the bytes with templates. The new compiler in `lib/native` proves its own bytes
([the design](../docs/native/compiler-design.md)).

Minus, 2026-12-24: "We want to nuke C from orbit and escape from its grasp." So it went without waiting for `Nat`. `crates/k1-codegen`, `crates/k1-owned`, the options `--emit-c`,
`--opt`, `--target` and `--owned`, and `heather verify-cert` are deleted. `heather build` and `heather run` have one compiler, and `run` needs neither a C compiler nor a linker.
A function on `Nat` is refused, with the advice to use a word.

C is still in tests, as a caller of our object files and to compare speed. Linking a program still takes an outside linker: [[executables-without-a-linker]].

## The sixteen kernels

`crates/k1-owned` had these, and compared what GCC made with a template. They are good programs to try on the new compiler: `sum`, `count_zero`, `find_zero`, `fill_u64`, `add_inplace`, `copy_slice`, `reverse_inplace`,
`axpy_inplace`, `clamp_inplace`, `scale_inplace`, `square_inplace`, `zero_u64`, `cap_inplace`, `floor_inplace`, `dot_product`, `memcmp_u64`. Today `sum` and `memcmp` compile, in
[`examples`](../lib/native/examples). Nobody has tried the others.

## What each kind of function needs

These are the functions that only the way through C took. It had `Nat` as a `uint64_t` and stopped the program on an overflow.

| Function | Example | What it needs |
| --- | --- | --- |
| counts and indexes | `fn count(xs: List<u8>) → Nat` | nothing, if its author writes `u64`. Otherwise the compiler has to know that the number fits, from ranges ([§5 of the design](../docs/native/compiler-design.md)) |
| a list of small numbers | `sum(xs: List<Nat>) → Nat` | the same: `List<u64>`, and a sum of words. This is what `heather new` writes, with a theorem that has to be said for words |
| numbers of any size | `fn factorial(n: Nat) → Nat` | large numbers in memory, so an allocator and ownership. C doesn't compute these either: it stops |
| gives back a new list | `fn doubled(xs: List<Nat>) → List<Nat>` | a buffer that the caller lends, which works today for words, or an allocator |
| recursion on a list | `match xs { Cons(x, _) with (ih) => x + ih }` | the reader has to make a loop of it, or a call. Calls and recursion are on `claude/machine-code` |
| builds data on its way | a list of pairs that a later step takes apart | nothing if it never has to be stored. Otherwise an allocator |

Functions on words have two gaps of their own: [[native-reader-long-functions]] and [[spec-fn-in-compiled-code]].

## From merged issues

- [[c-backend-multiplication-and-memory]]: a function that uses `*` was refused, and a built object had 4096 slots. `heather new` and `heather run` use words now, where neither happens.
- [[k1-owned-kernels-gcc-pin]]: the sixteen kernels compiled only with some versions of GCC. They are deleted.
