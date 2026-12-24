---
title: linarith takes 1 / x for two numbers if it has two proofs
status: open
labels: [tactics,arith,classes]
area: tactics
milestone: [tac-arith]
created: 2026-12-24
updated: 2026-12-24
---

The proof that `x` isn't zero is a part of `x⁻¹` (`docs/language/division-design.md`, "Which proof"). `ring` knows that two proofs give the same
number. `linarith` doesn't:

```heather
import std::core; import std::num; import std::num::facts; import std::algebra; import std::algebra::field;

theorem same<K: OrderedField>(x: K, h, g: 0 < x): K.inv(x, Inr(h)) ≈ K.inv(x, Inr(g)) { by ring }           // checks
theorem least<K: OrderedField>(x: K, h, g: 0 < x): K.inv(x, Inr(h)) <= K.inv(x, Inr(g)) { by linarith }
```

    error: linarith failed: no sum of these gives x⁻¹ <= x⁻¹

Nobody writes two proofs on purpose. `positivity` finds them, since a function is checked for any `i` and its use for a certain one:

```heather
namespace OrderedField<K: OrderedField> {
    fn h(i: ℕ) → K { 1 / K.of_nat(Succ(i)) }
    theorem one(k: ℕ): K.h(k) <= 1 / K.of_nat(Succ(k)) { by linarith }                          // checks
    theorem two(k, n: ℕ): K.h(k + n) <= 1 / K.of_nat(Succ(k + n)) { by linarith }
    theorem three(k: ℕ): K.h(Succ(k)) <= 1 / K.of_nat(Succ(Succ(k))) { by linarith }
}
```

    error: linarith failed: nothing here says anything about this order

The message is worse here, because the goal looks trivial. The same comes from the last term of `∑ i < Succ(k + n), 1 / K.of_nat(Succ(i))`. `by ring` proves
`two` with `≈`.

`lib/std/cost/sums.hthr` therefore has a function `one_over(i)` for `1 / K.of_nat(Succ(i))`, so that `linarith` meets a name and not an inverse.

## Done when

All of them check, and `one_over` in `sums.hthr` can go. `linarith` could read an inverse the way `ring` does (`inv_congr`).
