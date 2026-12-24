---
title: "A continuous function on [a, b] is bounded and has a supremum"
status: open
labels: [stdlib, mathematics, analysis, lost-in-cutover]
area: mathematics
milestone: [math-reals]
created: 2026-12-24
updated: 2026-12-24
---

A function that is uniformly continuous on `[a, b]` is bounded there and has a supremum. Someone who
optimises a loss over an interval, or defines the largest error on it, needs that sentence. Today they
have to bring half of the proof themselves:

```heather
import std::analysis;
theorem has_sup<K: OrderedField + Archimedean + CauchyComplete + OrderComplete>({ a, b: K }, { f: K → K },
    ab: a <= b, hf: UnifCont(Interval(a, b), f)): ∃ s: K, IsSup(Image(Interval(a, b), f), s)
```

`Image::sup` (`lib/std/analysis/closed_interval.hthr`) has this conclusion, but it wants two more
arguments: a bound of `f`, and `UpperLocated(Image(…))`, which says that for any two numbers the lower one is passed or
the upper one is a bound. Nothing in the library proves either from continuity.

## What the previous library proved and today's doesn't

| Old theorem | What it says |
| --- | --- |
| `UnifContOn::bounded` | A uniformly continuous function on `[a, b]` has a bound. |
| `UnifContOn::located` | Its values are upper located. |
| `UnifContOn::sup` | So it has a supremum, from continuity alone. |
| `UnifContOn::ivt_approx` | If `f(a) <= 0 <= f(b)`, then for each `e > 0` some `x` has `|f(x)| <= e`. |

The last one needs no completeness, so it holds at `Rat`, and it doesn't ask that `f` is nowhere constant.
`UnifCont::ivt_nonconst` and `UnifCont::ivt` today ask for both.

The proofs walk along `[a, b]` in steps from the modulus of continuity, and take the
largest of finitely many values. `UnifCont`, `Interval`, `Image` and `Archimedean` are there to state them. `half(e)` and
`K.small_factor` in `lib/std/algebra/field.hthr` replace the old divisions.

Old file: `git show legacy-final-2026-12:lib/std/analysis/closed_interval.hthr`, lines 125 to 340 and from 680 on.

## Done when

`has_sup` above is a theorem, and `ivt_approx` is one over any `OrderedField + Archimedean`. Using them at real numbers is
[[real-completeness-interfaces]].
