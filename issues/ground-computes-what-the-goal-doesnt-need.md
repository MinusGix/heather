---
title: `by ground` doesn't end if a fraction with a denominator above 2⁶⁴ is in the goal, though `Refl()` is instant
status: open
labels: [tactics,performance]
area: tactics
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::num::rat::field;
import std::data::list::list;
import std::tactic::ground;

theorem one: len([(100000000000000000039 / 200000000000000000003: Rat)]) = 1 { by ground }
```

This doesn't end in twenty seconds. With `Refl()` it is checked at once, and with numbers below 2⁶⁴ `by ground` is as fast. So it computes the fraction, which the length doesn't need, and in doing so it
seems to count from a large number downwards. `by simp` says "exhausted its rewrite or kernel budget", also for smaller numbers.

Large fractions are quickly there: the entries of the 50th power of a 2 × 2 matrix of tenths have 36 digits. `Matrix::of([[a / b, …], …])` finds the proof that its rows are equally long
`by ground`, so writing such a matrix down doesn't end. **Workaround**: `Matrix::of(rows, Refl())`.

A default can't be `Refl()`: "K1 rejected default", since it has to hold where the function is declared. There is no tactic for "it computes".

**Done when** the example is instant. Two ways, and both are worth having:

1. A tactic for a proof that computes, say `by refl`. Then `Matrix::of` says `equal: … := by refl`.
2. `ground` tries `Refl()` before it computes parts, and a large number isn't counted down.

## Log

- 2026-12-24: Matrices don't meet this any more: how many rows `[[a / b, …], …]` has is counted, and `ground` isn't asked.
