---
title: Make the reals an instance of the algebra and completeness classes
status: open
labels: [stdlib, mathematics, reals, analysis, design, lost-in-cutover]
area: mathematics
milestone: [math-reals]
created: 2026-09-02
updated: 2026-12-24
---

Someone who proves something about real numbers wants to write `x + y < z`, use
`ring` and `linarith`, and cite the calculus library. None of that works at `CReal`
today, though the calculus itself is there for every ordered field:

```
import std::num::creal;
theorem t(x, y: CReal): x + y ≈ y + x { by ring }
// error: `+` has no meaning on `CReal`. Give it one with an instance of `Operator::Add` …
```

`CReal` (`lib/std/num/creal.hthr`) has its operations and laws only as separate
functions and theorems: `cadd`, `cmul`, `cinv`, `csqrt`, `csame_trans`, `cLt`. It is an
instance of no class. So the intermediate value theorem, suprema, fixed points of
contractions, integrals and derivatives in `lib/std/analysis` can't be used at the reals.
The classes `CauchyComplete` (`lib/std/analysis/sequence.hthr`) and `OrderComplete`
(`lib/std/analysis/supremum.hthr`) have no instance at all.

The previous library had all of this at `CReal`.

## What to do

1. `instance OrderedField<CReal>`, `Archimedean<CReal>` and `Max<CReal>`, from the laws
   that `creal.hthr` already proves. Then the operators, `ring` and `linarith` work. This
   is also an open box in [[one-algebra-hierarchy]].
2. `instance CauchyComplete<CReal>`, from the theorem `CReal::cauchy_complete` in
   `lib/std/analysis/real/complete.hthr`.
3. Suprema. The old library proved that a located, bounded set has a supremum in every
   Cauchy complete field (`CauchyComplete::located_sup`), and used it at the reals
   (`CReal::located_sup`). Today `OrderComplete` is a class with an assumption, and
   nothing shows that the reals have it.
4. The small limit theorems that went with it: `Converges::squeeze`,
   `Converges::eventually_bounded`, `converges_of_cluster`, `Converges::mul` (the limit of a
   product; `SeqConverges::scale` has only a constant factor) and `Contraction::affine`
   (`c * x + d` is a contraction when `0 <= c < 1`). They hold in every ordered field.
5. Numbers that don't grow. The rational approximations of a real get longer with
   every product. `x.compress()` was the same real with the `n`-th term
   rounded to `n + 1` bits, and `CReal::rounded` made such a real from a sequence (`…:lib/std/num/creal.hthr`,
   lines 232 to 340). Neither is here. They matter when a proof evaluates a real.

`Dyadic` (`lib/std/float/dyadic.hthr`), the exact values of floats, lost its ring and order
instances in the same way. Give them back with the others.

Check the cost early: a proof by `ring` at `CReal` must not open the definition of the
product.

Old files: `git show legacy-final-2026-12:lib/std/analysis/real/real_complete.hthr`,
`…:lib/std/analysis/supremum.hthr`, and the instances at the end of
`…:lib/std/num/creal.hthr`.

Done when `t` above checks, `Contraction::fixed_point` and `UnifCont::ivt` are used once
at `CReal`, and a located set of reals has its supremum.
The supremum of a continuous function is [[supremum-of-a-continuous-function]].

The text before the move to K1: `git show legacy-final-2026-12:issues/real-completeness-interfaces.md`.
