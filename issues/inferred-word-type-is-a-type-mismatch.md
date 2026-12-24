---
title: A word type that is found from the goal ends in a type mismatch
status: open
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

I haven't looked for the cause. What is different for a word: its equality comes from the ring (`BitVec::comm_ring`, through the parents of `CommRing`), where `ℕ` has an instance of its own. So perhaps `≈` is compared with `=` while the instance is still a hole, and the hole gets something that isn't the instance that the search finds later.

## Where it was met

The facts about sums in a loop ([sum_loop.hthr](../lib/std/data/list/sum_loop.hthr), [lanes/sum.hthr](../lib/std/data/lanes/sum.hthr)) take everything from the goal and from `so_far`. For `u32` one has to write `List::sum_next<u32>(so_far, step)`, as in [checksum.hthr](../bench/programs/checksum/checksum.hthr).
