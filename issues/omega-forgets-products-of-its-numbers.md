---
title: omega finds a wrong counterexample when two of its numbers multiply
status: open
labels: [bug,tactics,omega]
area: tactics
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

`omega` calls something false that is true, and names numbers for which it holds:

```heather
import std::word;

theorem place(i: u64, low: i < 32): (i * 32).toNat() = i.toNat() * 32 { by omega }
```

    omega: counterexample to (i * 32).toNat() == i.toNat() * 32 [(i * 32).toNat() = 0, i.toNat() = 16]

16 · 32 is 512, and that fits in 64 bits. With `i < 16` it is proved, with `i < 17` not. The same with `<<`, and with `i < 1000` and `i * 8`.

This is the place of an entry in a matrix that is kept row after row, `a[i * 32 + k]`, so each proof about such a program needs it. The bound of `a[i * 32 + k]` itself is found, since that
needs only `(i * 32).toNat() <= i.toNat() * 32`.

**Cause.** `2 ^ 64` is an unknown for `omega`, and `with_assumptions` in `crates/elab-v2-arena/src/tactics/facts.rs` says how large it is at least: `1 << j`, with `j` from the largest number that
occurs, times 8. Here the largest is 32, so all it says is `256 <= 2 ^ 64`. The comment there says that the numbers "add up to" less. But a factor multiplies: from `i < 32` and `32 * i` one gets 992.

**What would do.** Take the product of the two largest numbers instead of the largest, or the largest factor times the largest bound, as long as it stays below `LARGE`.

**Workaround**, used in `bench/programs/matmul/matmul.hthr`: a fact with a larger number, `have small: i.toNat() * 32 <= 992 := by omega;`, and then `by omega`.

## Done when

`place` is proved, and `place_32` in `matmul.hthr` is `by omega`.
