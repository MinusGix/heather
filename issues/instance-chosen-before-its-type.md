---
title: An instance is chosen before its type is known, and kept when the type is another one
status: open
labels: [elaboration,typeclasses,diagnostics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::num::rat::field;
import std::num::creal::field;
import std::algebra::bound;

theorem bounded<K: OrderedField>({ a, u: K }, ha: a ≈ 0): |a * u| <= 0 { by linarith((by ring(ha): a * u ≈ 0)) }

theorem works(u: Rat): |(0: Rat) * u| <= 0 { bounded(u = u, same_refl(_)) }

theorem fails(u: Rat): |(0: Rat) * u| <= 0 { bounded(same_refl(_)) }
// error: type mismatch
```

The error covers the whole theorem, so it comes from the kernel: the finished term is
wrong. Without the second import, which brings `OrderedField<CReal>`, both are fine. So the
instance of the real numbers seems to be chosen while `K` is still a hole, and stays when `K`
becomes `Rat`. Naming any one argument gives `K` early enough.

It also makes the result depend on files that aren't imported. When a check starts over with
all imports ([[wrong-error-from-an-import]]), `lib/std/num/rat/round.hthr` failed this way,
though it doesn't import the real numbers.

Wish: a hole for an instance waits until the type it is for is known, or the choice is undone.

In the library, `lib/std/num/rat/round.hthr` and
`lib/std/analysis/functions/rounded_series.hthr` name an argument for this reason.
