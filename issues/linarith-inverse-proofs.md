---
title: linarith sees one unknown in `x⁻¹`, whatever proof it carries
status: open
labels: [tactics,arith]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

`x⁻¹` carries a proof that `x` isn't zero. `ring` treats two inverses of the same number as
one, whatever their proofs are. `linarith` doesn't:

```heather
import std::algebra::field;

theorem a<K: OrderedField>(x: K, h: 0 < x, g: 0 < x): K.inv(x, Inr(h)) ≈ K.inv(x, Inr(g)) { by ring }

// linarith failed: no sum of these gives x⁻¹ <= x⁻¹
theorem b<K: OrderedField>(x: K, h: 0 < x, g: 0 < x): K.inv(x, Inr(h)) <= K.inv(x, Inr(g)) { by linarith }
```

It is hard to see from the message, since both sides print the same. It happens as soon as a
lemma about `y / x` meets a goal with `y / x`, because `positivity` finds one proof inside the
lemma and another one outside.

Wanted: `linarith` numbers its unknowns like `ring` does, so that `x⁻¹` is one unknown.

Found in the derivative of `log` (`lib/std/analysis/functions/log.hthr`, `log::deriv`), where
two steps `K.le_congr(sub_le(px, py), K.refl(_), by ring)` could go.
