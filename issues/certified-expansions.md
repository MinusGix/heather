---
title: Expansions in a scale with a certified remainder
status: open
labels: [stdlib,mathematics,analysis,reals,design]
area: mathematics
milestone: [math-reals]
created: 2026-10-27
updated: 2026-12-24
---

Layer D of `docs/library/analysis-foundations-design.md` (§7): an expansion in a
scale with a certified remainder, read either uniformly on a neighbourhood or
asymptotically, and the derivative defined as a uniform first-order expansion.

Scope:

- the `Expansion` record (coefficients, remainder constant and neighbourhood,
  the bound) and its asymptotic projection to `O(φ_N)`;
- operations as pairs: jet arithmetic for the coefficients and a closure lemma
  for the remainder; the jet map is a ring homomorphism into `Jet(F, N)` and
  sends composition to composition;
- the `asymp` tactic shape (normalise `O`-terms, certificate = closure lemmas),
  designed here, built when the lemmas exist.

This issue owns the record and its algebra.
The derivative exists already, on its own (`Deriv`,
`lib/std/analysis/calculus/derivative.hthr`); relate the two.
[[taylor-model-enclosures]] owns the uniform reading over interval domains.

## What it assumes from elsewhere
- **[[asymptotic-relations]]**: approaches and the `O`/`o` algebra.
- **[[formal-power-series]]**: jets.

The text before the move to K1: `git show legacy-final-2026-12:issues/certified-expansions.md`.
