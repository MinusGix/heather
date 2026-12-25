---
title: `omega` knows nothing about a word if its type is written next to it
status: closed
labels: [tactics,bitvec,ergonomics]
area: language
created: 2026-12-24
updated: 2026-12-25
---

`omega` knows nothing about a word if its type is written next to it:

```heather
import std::word;

theorem plain(x, y: u64, h: x < y): (y - x).toNat() <= y.toNat() { by omega }
theorem typed(x, y: u64, h: x < y): ((y - x): u64).toNat() <= y.toNat() { by omega }
```

The first one checks. The second one is refused:

```
error: omega: counterexample to (y - x: u64).toNat() <= y.toNat() [(y - x: u64).toNat() = 2, y.toNat() = 1, x.toNat() = 0]
```

It is worst for `(BitVec::ofNat(n): u64).toNat() = n`, where the type can't be left out. With `let x: u64 := BitVec::ofNat(n);` before it, or as `BitVec::toNat(BitVec::ofNat(n, n := 64))`, it works.

## Cause

What a fact is about is compared as it is written (`Match::matches` in `crates/elab-v2-arena/src/tactics/facts.rs`), and `(e: T)` leaves something in the term that isn't `e`. The kernel takes the
two for the same: `have e: BitVec::toNat(BitVec::ofNat(k, n := 64)) = k := by omega; e` proves the other one.

[[fits-in-a-word]] had this as a gap of `fits`. It has nothing to do with it.

## Done when

`typed` checks.

## Log

- 2026-12-25: Done, for every tactic. `(e: T)` stays in the term as a function that gives back `e`. The pass over the goal and the hypotheses that runs before a tactic (`with_first_proofs` in
  `crates/elab-v2-arena/src/bars.rs`) now takes `e` in its place. The example is in `crates/k1-cli/tests/words.hthr`. It also stood in the way in [the sketch of `Index(xs)`](../docs/library/index-design.md), where
  `(i.follow(): Index(ys)).at` and `j.at` with `j = i.follow()` were two numbers for `omega`.
