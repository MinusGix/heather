---
title: Dominance relations, convergence, and one Newton lemma
status: open
labels: [stdlib,mathematics,analysis,design]
area: mathematics
milestone: [math-reals]
created: 2026-10-27
updated: 2026-12-24
---

Axis 2 of `docs/library/analysis-foundations-design.md` (§3.2): smallness as a
dominance relation `≼` with axioms (no totality, leading monomials as data),
convergence for it, and Newton's lemma proved once as a contraction with a
rate.

Scope:

- the dominance interface: preorder, `f ≼ 0 → f ≈ 0`, sums under a common
  bound, multiplicativity, and `≺` with its witness; a witnessed leading
  term where one is needed;
- first round's two instances (§3.7): Landau `O` at an approach (archimedean,
  from [[asymptotic-relations]]) and the `ε`-adic order on series
  (non-archimedean, from [[formal-power-series]]);
- Cauchy convergence for the relation, with rates; `CReal` regularity and
  `ε`-adic stabilisation as instances;
- a fixed-point theorem with rates in a complete structure (`Contraction::fixed_point` in
  `lib/std/analysis/sequence.hthr` is for a contraction of the whole field; Newton's lemma
  needs one on a domain that is closed under limits), and from it
  Hensel's lemma (`v(f(a)) > 2·v(f'(a))`) and Newton–Kantorovich at `CReal`;
- state convergence and the Newton lemma for modules over the ring (vectors
  of series, `Fin n → CReal`), not only for the ring itself, so that
  systems of equations and the finite-dimensional Kantorovich theorem are
  instances; the first customer is a two-equation perturbation;
- two definitions of `≼` that agree classically: a bounded ratio
  (`|f| <= C|g|`) and a bounded quotient (`f ≈ g·h` with `h ≼ 1`).
  Constructively they differ wherever `g` may vanish. Decide which one the
  interface asks for, and prove that the instances agree where they should;
- `ℚ_p` as a probe instance only if it costs little.

## What it assumes from elsewhere
- **[[asymptotic-relations]]**: approaches and the Landau closure lemmas.
- **[[formal-power-series]]**: the `ε`-adic instance.
- **[[finite-linear-algebra]]**: vectors and matrices for the module form.

The text before the move to K1: `git show legacy-final-2026-12:issues/valued-rings-and-newton.md`.

## Log

- 2026-11-06: 2026-11-06: The contraction mapping theorem over a Cauchy-complete ordered field landed (`Contraction::fixed_point`, `fixed_unique` in lib/std/analysis/sequence.hthr; docs/library/sequences-and-completeness.md). It is stated for a contraction of the whole field. The local form that Newton's lemma needs is a contraction on a domain closed under limits. Its rate (`cⁿ·D/(1-c)` past step n, `Contraction::close`) is already explicit.
