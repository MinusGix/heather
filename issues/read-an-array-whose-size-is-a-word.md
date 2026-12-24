---
title: read doesn't find an array whose size is written as n.toNat()
status: open
labels: [compiler,ergonomics]
area: heather-in-heather
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

An array whose size is written with a word doesn't compile, also where the word is known:

```heather
import std::word;
import std::data::vec::array;
import native::native;
import native::forms;
import native::native::{ Native };

fn first({ n: u64 }, a: [u32; n.toNat()], some: 0 < n.toNat()) → u32 { a[(0: u64)] }

fn first_of_four(a: [u32; 4]) → u32 { first(n := 4, a, by omega) }

fn code → Native(first_of_four) { by read }
```

> `read` can't make code for `a.value`: this is not there at run time (in `Array::at`, used by `first`, used by `first_of_four`)

With `first(n: ℕ, a: [u32; n], …)` and `first(4, a, …)` it does. Both types are the same, since `(4: u64).toNat()` computes to 4. `read` seems to look for `a` with exactly the type that the argument of `first_of_four` has.

A program whose sizes are only known at run time has to be written with words, so the first form is what such a program looks like: `mul_into({ m, n, p: u64 }, to: Matrix<K, m.toNat(), p.toNat()>, …)`. `Matrix::mul_into` in
`lib/std/linear/program.hthr` has `m, n, p: ℕ` and counts with `BitVec::ofNat(m)`, which compiles where the sizes are written down, as in `matmul_32`. For sizes at run time, `BitVec::ofNat(m)` with `m = w.toNat()` would have to
become `w`.

Done when `first_of_four` compiles, and `Matrix::mul_into` for sizes that are arguments.
