---
title: `omega` and `linarith` on `Int`: equations, whole numbers and other rings
status: open
labels: [tactics]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Found while writing [lib/std/number](../lib/std/number.hthr).

Four small goals that need a step by hand:

```heather
theorem a(a, b: Int, h: a <= b): a <= b + 1 { by omega }
// Int order: Unsupported
theorem b(a, b: Int, h: b = 0): a <= a + b { by linarith }
// nothing here says anything about this order
theorem c(a, b: Int, h: a < b): a + 1 <= b { by linarith }
// no sum of these gives it: `Int` is only an ordered ring here
theorem d(a, b, c: Int, h: a <= b, g: 0 <= c): c * a <= c * b { linarith(OrderedRing::mul_le(h, g)) }
// the type of `mul_le` is guessed wrong. `mul_le::<Int>` works
```

`linarith(h)` on a type that is only a ring, such as `x - z = y` in `Mod(n)`, says "linarith endpoint mismatch, expected Nat, got Mod(n)", which should name `ring`.

## Done when

`omega` proves the first three, and the fourth checks as it is.
