---
title: Take implicit arguments of an operator's operands from the other operand or the other side of `=`
status: open
labels: [elaborator]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Found while writing [lib/std/number](../lib/std/number.hthr).

```heather
theorem one(n, a: ℕ): (Mod::of_nat(a): Mod(n)) = Mod::of_nat(a) * 1 { by ring }
// type mismatch at `* 1`. expected: Mod(?1), found: Nat
theorem two(n, a, b: ℕ): (Mod::of_nat(a + b): Mod(n)) = Mod::of_nat(a) + Mod::of_nat(b) { … }
// `+` has no meaning on `Mod(?1)`
```

`Mod::of_nat({ n: ℕ }, k: ℕ)` has its modulus from the expected type, and that isn't known yet when `+` looks for its instance. If the instance is chosen by the type's name, as here, `?1` could stay open until the other side says it. The same happens after `=`: only the first side can have the type written on it, so many statements in `lib/std/number` are turned around, or say `(…: Mod(n))` twice.

## Done when

Both statements are accepted.
