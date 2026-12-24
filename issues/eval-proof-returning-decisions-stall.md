---
title: nat_le_dec counts up to its numbers when the answer is no
status: open
labels: [eval, perf, floating-point, stdlib]
area: kernel
milestone: [none]
created: 2026-12-11
updated: 2026-12-24
---

A decision that returns a proof counts up to its numbers when the answer is "no". A decision that returns a `Bool` doesn't.

```heather
import std::core;
import std::num;
fn no(a, b: Nat) → Bool { match nat_le_dec(a, b) { Inl(_) => true, Inr(_) => false } }
theorem small(): no(10001, 10000) = false { Refl() }       // checks
theorem large(): no(1000001, 1000000) = false { Refl() }   // the kernel ran out of steps
```

`leb(1000001, 1000000) = false` checks at once at any size, and so does `even_dec` of 2^52. A program or a tactic that decides `a <= b` for 64-bit numbers through `nat_le_dec` meets this at its first "no".

`nat_le_dec` (`lib/std/num/nat.hthr`) recurses on both numbers and builds a refutation at each step. `eq_dec` beside it doesn't: it computes the `Bool` first and gets its proof from a theorem about `same`. `leb_reflects` is there for `<=`, so `nat_le_dec` can do the same.

Look for the same shape in `lib/std/core/world.hthr` (`le_dec`), in the decisions of `Int`, `Rat` and words, and in the rounding of floats, which first showed it.

## Done when

`large` checks at 2^64, and no decision on numbers in `lib/std` recurses on the number when it says "no".

The text before the move to K1: `git show legacy-final-2026-12:issues/eval-proof-returning-decisions-stall.md`.
