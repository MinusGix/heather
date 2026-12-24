---
title: Go from `test = true` to what the test says without spelling out its parts
status: open
labels: [tactics,proofs]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Found while writing [lib/std/number](../lib/std/number.hthr).

```heather
theorem cond(a, b: ℕ, h: (a <= b && b = 1) = true): b = 1 { by omega }
// omega: counterexample to b == 1 [b = 2]
```

A proof today names how each part is decided: `Condition::yes(Condition::and(Nat::le_decide, Nat::eq_decide), h)`, and `decide_bit_of(Condition::and(Nat::le_decide, Nat::eq_decide), both)` the other way. `Condition::yes(_, h)` can't find it. The elaborator does find it for `if a <= b && b = 1`, so it could here.

See [[omega-reads-bool-guards]] for the part about `omega`.

## Done when

`Condition::yes(h)` gives `a <= b ∧ b = 1`, and `is_prime`'s theorem in `lib/std/number/prime.hthr` uses it.
