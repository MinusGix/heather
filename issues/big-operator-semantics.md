---
title: What a sum, a product or an integral ranges over
status: open
labels: [stdlib,mathematics,notation,research,design]
area: mathematics
created: 2026-08-20
updated: 2026-12-23
---

Sums, products, unions, suprema and integrals all have the form "an operator, a
variable, a range, a body". The question here is what such a notation means
and who decides it.

Today `lib/std/algebra/big_operator.hthr` has `MonoidRel::range`-style folds over
`0, …, n - 1`, and `finite_fold.hthr` has folds over a finite type (`over_fin`,
`over_reindex`, `over_swap`). Bringing back `∑ i < n, f(i)` for these is
[[k1-math-notation]]. This issue is about what comes after.

## Decided so far

The finite case is a generic fold, compared with `≈`. An integral is defined
later as a limit of finite sums (`docs/library/analysis-foundations-design.md`
§4 and §12).

## Open

- What may stand after `∑`: a range, a finite type, a finite set, a list with
  repeats. How does the checker know that it is finite?
- Is a finite sum also an integral over the counting measure? If the library
  states that, it is a theorem and not a second meaning of `∑`.
- `∏`, `⨆` and `⨅` in the same form, and what each needs from the type: `⨆`
  over an empty range needs a smallest element.
- An import must never change what a sum in a file means. It may only add
  theorems about it.

## Done when

A short design note answers these, with examples that check for a range, a
finite type and a finite set.

The text before the move to K1: `git show legacy-final-2026-12:issues/big-operator-semantics.md`.
