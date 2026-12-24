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
`ring` and `linarith`, and cite the calculus library. This works now:

```heather
import std::analysis::real::field;
theorem t(x, y: CReal): x + y ≈ y + x { by ring }
```

`CReal` is an `OrderedField`, `Archimedean` and has `Max`
([num/creal/field](../lib/std/num/creal/field.hthr), [num/creal/approx](../lib/std/num/creal/approx.hthr)),
and it is `CauchyComplete` ([analysis/real/field](../lib/std/analysis/real/field.hthr)). So limits, fixed
points, the intermediate value theorem, integrals and derivatives hold for it, and
[the functions](../lib/std/analysis/functions/README.md) are built on them.

The instance comes out of a theorem, `CReal::operations`, which says that an ordered field with
these operations exists. So no proof can open the definition of a product, and
`CReal::add_eq`, `CReal::mul_eq` and `CReal::lt_iff` say what the operations are.

## What is missing

1. Suprema. The old library proved that a located, bounded set has a supremum in every
   Cauchy complete field (`CauchyComplete::located_sup`), and used it at the reals
   (`CReal::located_sup`). Today `OrderComplete` is a class with an assumption, and
   nothing shows that the reals have it.
2. The small limit theorems that went with it: `Converges::squeeze`,
   `Converges::eventually_bounded`, `converges_of_cluster`, `Converges::mul` (the limit of a
   product; `SeqConverges::scale` has only a constant factor) and `Contraction::affine`
   (`c * x + d` is a contraction when `0 <= c < 1`). They hold in every ordered field.
3. Numbers that don't grow. The rational approximations of a real get longer with
   every product. `x.compress()` was the same real with the `n`-th term
   rounded to `n + 1` bits, and `CReal::rounded` made such a real from a sequence (`…:lib/std/num/creal.hthr`,
   lines 232 to 340). For a number with
   known digits, `Approx::short` ([approx](../lib/std/analysis/functions/approx.hthr)) does it now.

`Dyadic` (`lib/std/float/dyadic.hthr`), the exact values of floats, lost its ring and order
instances in the same way. Give them back with the others.

Old files: `git show legacy-final-2026-12:lib/std/analysis/real/real_complete.hthr`,
`…:lib/std/analysis/supremum.hthr`, and the instances at the end of
`…:lib/std/num/creal.hthr`.

Done when a located set of reals has its supremum, and the limit theorems are there.
The supremum of a continuous function is [[supremum-of-a-continuous-function]].

The text before the move to K1: `git show legacy-final-2026-12:issues/real-completeness-interfaces.md`.
