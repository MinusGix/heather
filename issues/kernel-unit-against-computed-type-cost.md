---
title: Triv against a type that computes reaches less far than Refl
status: open
labels: [kernel, performance, conversion]
area: kernel
created: 2026-11-02
updated: 2026-12-24
---

A check that computes to `true` can be used in two ways, and one of them reaches far less:

```heather
import std::core;
import std::num;
fn heavy(n: Nat) → Bool { match n { Zero => true, Succ(m) with (ih) => match leb(m, m + 1) { true => ih, false => false } } }
fn IsTrue(b: Bool) → Sort { match b { true => Unit, false => Empty } }
theorem as_equation(): heavy(100000) = true { Refl() }   // checks
theorem as_type(): IsTrue(heavy(10000)) { Triv }         // elaboration exceeded its limit (fuel)
```

The second passes at 1,000 and fails at 10,000. For `Refl()` the elaborator hands the comparison to the fast kernel. For `Triv` against a type that has to be computed, it seems to compute the type by itself, with its own smaller budget. The message tells the user to split the declaration, but the way out is to state it as an equation.

In the old toolchain both forms took the same number of steps.

## Done when

`as_type` checks at the sizes where `as_equation` does. That should hold for every place that computes a type down to its first constructor, such as a `match` on a proof of `IsTrue(…)`.

The text before the move to K1: `git show legacy-final-2026-12:issues/kernel-unit-against-computed-type-cost.md`.
