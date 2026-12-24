---
title: `xs[i]` and `xs[j]` stay different after `rw(i = j)`, because each carries its own proof
status: closed
labels: [elaborator,lists]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`xs[i]` carries the proof of `i < len(xs)` that was found for it. Two of them with different proofs are different terms, also when the positions are the same.

```heather
import std::core;
import std::num;
import std::data::list::list;

theorem same<A>(xs: List<A>, i, j: ℕ, hi: i < len(xs), hj: j < len(xs), e: i = j): xs[i] = xs[j] { rw(e); Refl() }
```

    error: `Refl()` proves an equality only when both sides compute to the same value

The goal is then `at(xs, j, …hi…) = at(xs, j, …hj…)`. It is worse where both print as `xs[i]`: a lemma `∀ i j, i <= j → le(xs[i], xs[j])` over a sorted list can't be used
for a claim about `xs[i]` in another statement, and the message shows two proofs of ten lines each.

`at_of_nth_eq(xs, xs, i, j, _, _, cong(nth(xs), i, j, e))` proves it. The first proof about binary search said "the element at place `i`" as `nth(xs, i) = Some(x)`
instead, which has no proof in it. [Today's](../lib/std/cost/lower_bound.hthr) says `xs[i]`: its theorems take the proof that `i` is inside as an argument, so they are about any such proof (`Sorted::places`).

## Done when

`same` checks as written, or `rw(e)` closes it. Two ways: `at` finds its element without looking at the proof, so that both sides compute to the same value, or `rw` and `Refl()` know that
the element doesn't depend on the proof.

## Log

- 2026-12-24: The search in [eytzinger.hthr](../lib/std/data/tree/eytzinger.hthr) says `at(xs, i, inside)`, and its proof takes the element from `read_index` and rewrites with `at_of_nth(xs, i, _, item, here)`. `nth(xs, i) = Some(xs[i])` isn't provable from `(read_index(xs, i, inside)).found`.
- 2026-12-24: Closed by [[any-two-proofs-in-bars]]. `at` takes its proof in bars, so `same` checks as written, and
  `(read_index(xs, i, inside)).found` proves `nth(xs, i) = Some(xs[i])`. Test: `moved_in_a_list` in
  `crates/k1-cli/tests/bars.hthr`.
