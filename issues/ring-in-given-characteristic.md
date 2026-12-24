---
title: `ring` in `Mod(5)` doesn't know that `5 = 0`
status: open
labels: [tactics,ring]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Found while writing [lib/std/number](../lib/std/number.hthr).

```heather
theorem zero(x: Mod(5)): 5 * x = 0 { by ring }
// the two sides differ by 5 * x
```

`by ring(h)` with `have h: (5: Mod(5)) = 0 := Refl();` works, so the tactic needs only that fact. A type could register it, as in `register ring Mod::modulus;` with `theorem Mod::modulus(n: ℕ): (Mod::of_nat(n): Mod(n)) = 0`, and coefficients that are numerals could be reduced.

## Done when

`zero` checks.
