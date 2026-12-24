---
title: "Monotone maps, Galois connections, closure operators, and fixed points a predicative library can state"
status: open
labels: [stdlib,mathematics,lattice,order]
area: mathematics
milestone: [math-order-fixpoints]
created: 2026-11-10
updated: 2026-12-24
---

The theory of monotone maps and fixed points is in the library:
`lib/std/order/fixpoint.hthr` (a checked `f(x) ≤ x` bounds everything that iteration
reaches, and iteration from below finds the least fixed point, always on a
finite type) and `lib/std/order/galois.hthr` (a pair of maps between two orders,
the closure they give, and the theorem that an analysis is sound when each step
is).

## What is left

- **Structures.** Monotone maps with composition and the pointwise order, and
  closure operators with their fixed points. `Nucleus` in
  `lib/std/topology/locale/nucleus.hthr` is a closure operator on a frame and proves its
  laws for itself. It should be a case of the general one.
- **A first user.** Nothing uses the two modules yet. The planned one is
  the analysis of loops in the compiler ([[dataflow-checked-fixpoints]]).

The general principle stays: whoever searches for a fixed point is not trusted,
and only the check `f(x) ≤ x` counts.

## Done when

`nucleus.hthr` has no private laws about closures, and a second file uses
`fixpoint.hthr`.

Related: [[order-hierarchy-across-universes]].

The text before the move to K1: `git show legacy-final-2026-12:issues/galois-connections-and-checked-fixpoints.md`.
