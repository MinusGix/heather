---
title: Unfold a function once and take the branch that the hypotheses choose
status: open
labels: [tactics,proofs]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Found while writing [lib/std/number](../lib/std/number.hthr).

```heather
fn f(n: ℕ) → ℕ { if n = 0 { 1 } else { 2 } }

theorem split(n: ℕ, h: ¬(n = 0)): f(n) = 2 { by omega }
// omega: counterexample to f(n) == 2 [f(n) = 3]
```

The proof is `Condition::skipped(h)`. For a function with `decreases` it is `chain(f_eq(n), Condition::skipped(h))`, and with a test in a test `chain(f_eq(n), chain(Condition::skipped(h), Condition::taken(g)))`. In `lib/std/number` ten theorems do nothing else: `factor_from_stop`, `factor_from_found`, `factor_from_next`, `prime_factors_none`, `prime_factors_step`, `sieve_from_nil`, `sieve_from_stop`, `sieve_from_next`, `gcd_step`, `bezout_step`.

A tactic, `by unfold(f)` say, would rewrite `f(n)` with its equation, decide each test from the hypotheses with `omega`, and go on until none can be decided. `if h: n = 0 { … } else { … }` in a proof could do that for the goal too.

[[definition-branch-equations]] has the same aim for the previous toolchain, with an equation for each branch.

## Done when

Those ten theorems are gone.
