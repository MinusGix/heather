---
title: A word type that is found from the goal ends in a type mismatch
status: closed
labels: [elaborator,proofs,ergonomics]
area: language
milestone: [lang-proof-modularity]
created: 2026-12-24
updated: 2026-12-24
---

If a type parameter is only found by comparing the result with the goal, and the type is a word, the proof is refused:

```heather
import std::word;
import std::algebra::ring::naturals;
import std::data::bitvec::ring;

theorem same<A: Setoid>({ x: A }): x ≈ x { A.refl(x) }

theorem number(x: ℕ): x = x { same() }              // checks
theorem word(x: u32): x = x { same() }              // error: type mismatch
theorem said(x: u32): x = x { same<u32>() }         // checks
theorem given(x: u32): x = x { same(x = x) }        // checks
```

The error is at the whole theorem and says nothing about the two types. It is the same with `BitVec(8)`, and with `x ≈ x` as the goal.

**The cause** has nothing to do with words. `?x ≈ ?y` against `x = x` waited for the instance of `Setoid<?A>`. Nothing said what `?A` is, so the search took any instance, and that was the one of `ℕ`. The theorem about a number checked by luck.

## Where it was met

The facts about sums in a loop ([sum_loop.hthr](../lib/std/data/list/sum_loop.hthr), [lanes/sum.hthr](../lib/std/data/lanes/sum.hthr)) take everything from the goal and from `so_far`. For `u32` one has to write `List::sum_next<u32>(so_far, step)`, as in [checksum.hthr](../bench/programs/checksum/checksum.hthr).

## Done

2026-12-24. An equation that waits for such an instance says which type it is: that of the two sides of `=`. `types_from_equations` in `solve.rs` reads it there, as soon as nothing around the call can still say it.
