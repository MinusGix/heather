---
title: Allow omega and bv_omega to close arbitrary goals by contradiction
status: open
labels: [tactics,omega,ergonomics,proofs]
area: tactics
created: 2026-12-08
updated: 2026-12-08
---

When local arithmetic hypotheses are contradictory, `linarith` already treats any non-arithmetic goal as `Goal::Absurd` (`crates/elab/src/linarith.rs:505`) and closes it by refuting the hypotheses and applying `false_elim`.

`omega` (`crates/elab/src/omega_cert.rs:5588`) and `bv_omega` (`crates/elab/src/bv_omega.rs`) instead refuse any goal that is not `False`, `True`, a propositional connective over arithmetic, or an affine `Int`/`Nat` relation:

```text
Omega currently expects `False` or an affine `Int`/`Nat` relation goal, got `…`
```

As a result, proofs across `lib/` wrap `omega` and `bv_omega` in `false_elim(…)` **163 times across 51 files** (`155` `false_elim(omega…)` in 49 files, `8` `false_elim(bv_omega…)` in 2 files, versus `0` `false_elim(linarith…)`), for example:

```heather
Zero => λ from b below => false_elim(omega(below)),       // lib/native/function_ir/function_ir_lend.hthr:62
Inr(lt) => false_elim(bv_omega),                          // lib/_tests/lang/ownership/owned_union_find_tests.hthr
```

Worse, because authors learn the reflex `false_elim(omega(…))`, it also leaks onto goals that are already `False` or arithmetic relations (e.g. `lib/std/num/float/eft.hthr:147,155`, `lib/std/num/float/round.hthr:169`, `lib/native/native_compile_bytes.hthr:88,90`), where `omega` already works directly.

## Proposal

1. In `crates/elab/src/omega_cert.rs::reconstruct`, when `expected` is neither `False` nor a recognized arithmetic/propositional/guard goal, attempt to refute the local hypotheses (as for a `False` goal) and, if refutation succeeds, wrap the resulting certificate in `false_elim(…)`.
2. If the hypotheses are *not* contradictory, keep the clear refusal message explaining that `omega` expects `False` or an affine `Int`/`Nat` relation goal (and that the hypotheses are satisfiable / did not yield a contradiction).
3. Apply the same fallback to `bv_omega` when `expected` is a non-bitvec/non-arithmetic goal.
4. Once `omega` and `bv_omega` close arbitrary goals by contradiction, extend `Lint::RedundantFalseElim` to cover `false_elim(omega…)` and `false_elim(bv_omega…)` (with an exact `LintFix` stripping `false_elim(…)`).

## Acceptance

- `omega`, `omega(h1, …)`, and `bv_omega` close arbitrary goals (including data types, equalities on non-numeric types, and user predicates) when local hypotheses are arithmetically contradictory.
- When hypotheses are consistent and the goal is non-arithmetic, the error message remains clear (does not silently accept or emit a confusing certificate error).
- `false_elim(omega…)` and `false_elim(bv_omega…)` across `lib/` can be mechanically simplified to `omega…` / `bv_omega…`.
