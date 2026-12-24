---
title: Compare real presentations by explicit structure-preserving maps
status: open
labels: [stdlib,mathematics,reals,setoids,axioms]
area: mathematics
milestone: [math-reals]
created: 2026-09-02
updated: 2026-12-24
---

The library has two forms of the real line: regular Cauchy sequences of rationals (`CReal`,
`lib/std/num/creal.hthr`) and the line as a space without points
(`lib/std/topology/locale/real_locale.hthr`). Dedekind cuts ([[located-dedekind-reals]]) and
lower reals ([[lower-real-numbers]]) are planned. Someone who proves a theorem in one form
wants to know which theorems carry over to another, and what that costs.

Build maps between them, and say for each which structure it keeps. Prove that two are
inverse only under the principles that this needs, and keep one-way results where a full
equivalence isn't available. Don't introduce one nominal `Real` that hides differences which
matter constructively.

There is one map today: `CReal::formal_point` sends a Cauchy real to a point of the line. The
converse is [[localic-real-points-are-cauchy]], and it is the first acceptance: a map, one
theorem carried across it, and the list of assumptions.

At the end, write down the recommendation that the first design asked for: which form is the
core, which API is constructive, and where classical principles are imported by name.

The text before the move to K1: `git show legacy-final-2026-12:issues/real-presentation-comparison.md`.

## From merged issues

- [[real-number-foundation]]: The recommendation should say, for each form: which equality it has, which completeness needs choice or excluded middle, and whether classical reasoning can stay in a layer above a constructive core. It should also say how finite sums, series, measures and integrals rest on it ([[big-operator-semantics]]).
