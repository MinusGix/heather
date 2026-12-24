---
title: "Notation for finite sets: `∈`, `∪`, `∩`, `⊆` and `∑ x ∈ s`"
status: open
labels: [notation,sets]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`lib/std/finite` has finite sets, multisets and finite maps. The lexer has none of `∈ ∉ ∪ ∩ ⊆ ∅`, and `∑` only
ranges over numbers, `∑ i < n, f(i)`. What one writes today, and what one would like to write:

| Today | Wanted |
|---|---|
| `s.has(a) = true` | `a ∈ s` |
| `s \| t`, `s & t`, `s - t` | `s ∪ t`, `s ∩ t`, `s ∖ t` |
| `s <= t` | `s ⊆ t` |
| `s.sum(λ x => f(x))` | `∑ x ∈ s, f(x)` |
| `FinSet::of([1, 2])` | `{1, 2}` |

The operators can be fields of `Operator` classes, as `|` is in `Operator::Bits`. `∈` needs two types, like
`Operator::Index`. `a ∈ s` should unfold to `s.has(a) = true`, so that `ground` decides membership as it does now.
`∑ x ∈ s, f(x)` needs what [[big-operator-semantics]] says about bound variables, with a set in place of a bound.

Question 200 in [questions.md](../docs/questions.md) is about this.

## Done when

The files in `lib/std/finite` and `lib/std/graph` use the notation, and `docs/proof-guide.md` lists it.
