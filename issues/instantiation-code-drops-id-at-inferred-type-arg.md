---
title: A field's expected type loses an equation when the callee's type argument is inferred
status: closed
labels: [elaboration,defect,records]
area: language
created: 2026-12-01
updated: 2026-12-01
---

A constructor checked at a callee's parameter type whose type argument is
still being inferred gets the wrong expected type for a field. Found
rewriting `DerivOn::mul` as a chain of matches
([[nested-exists-match-cost]]), which rebuilds `Exists(w, p)` at
`DerivOn::mul_close`'s parameters.

```heather
import logic; import nat;
record Ex2<A>(P: A → Type) { w: A, pf: P(w) }
theorem u4<A>(a: A, al: Ex2(λ (d: A) => Pair<Nat, d = d>)): Nat { 0 }
// error: this has type `Pair<Nat, w = w>`, but `Pair<Nat, w>` is expected here
theorem v4(w: Nat, p: Pair<Nat, w = w>): Nat { u4(0, Ex2(w, p)) }
// fine: the type argument written
theorem v5(w: Nat, p: Pair<Nat, w = w>): Nat { u4<Nat>(0, Ex2(w, p)) }
```

The same with `Exists` and `∧` (`u4<A>(a: A, al: ∃ d: A, a = d ∧ d = d)`
called as `u4(0, Exists(w, p))` expects `And<0 = w, w>`), and with the second
argument of any two-argument type application in the predicate. A bare
`d = d`, an arrow, or a single conjunct is fine. In a section over
`K: OrderedField(…)` (`lib/std/analysis/real/real_fn.hthr`) the
elaborator **accepts** the call and the kernel refuses the declaration
(`NotConvertible`, the type `And<unit < w, w>`), so a wrong term reached the
gate.

What was seen: the expected type `build_ctor` receives for `v4`'s
argument is `Σ tag. Σ Nat. El(app(app(u@642; Nat); x0)). Unit`: the
predicate is spelled through a per-instantiation type code applied to
`(Nat, d)`, and the code's body prints as `Pair<Nat, d>`. So the code minted
for `Pair<Nat, d = d>` while `A` was a hole, or the arguments §4.1's
hole-match recovered for it, lost the equation: the term-level `Id` whose
type slot is the unsolved `A` was taken for its own argument
(docs/inductives/per-instantiation-type-codes-design.md §4.1,
`crates/elab/src/gendefs.rs` `Holes`).

Done when `v4` checks, the `real_fn` variant is not refused by the kernel,
and a test pins both (an inferred type argument under a two-argument type
application inside a dependent field), with a negative control that a
genuinely different second argument is still refused.

## Log

- 2026-12-01: Fixed. The per-instantiation code was innocent: it was minted
  correctly for a *wrongly inferred* predicate. `u4(0, Ex2(w, p))` defers
  the numeral `0` (it waits on a later argument for its carrier), so `?A`
  is still open when `Ex2(w, p)` comes, and the argument is inferred blind
  (`Inductives::infer_ctor_values`). That reads the field `pf: P(w)` against
  `p`'s type `Pair<Nat, w = w>` with the unifier, and the aligned spine's
  higher-kinded guess took `?P := Pair<Nat>`, pairing `w` with the equation.
  `infer_ctor_values` passed no slot types (`&[]`), so `SolutionCheck`
  never held the guess to `P`'s declared `A → Type` — a `Type → Type`
  solution went through, and `build_ctor` was handed `Ex2<Nat>(Pair<Nat>)`,
  whose field is `Pair<Nat, w>`. Now the value telescope's declared types
  are passed (in the same scratch world, earlier parameters as their slots);
  the guess is refused, the constructor reports `P` uninferable, the call
  re-plans the argument as deferred, the numeral falls back to `Nat`, and
  `Ex2(w, p)` is checked at the solved domain. Standalone `Ex2(w, p)` with
  nothing to check it against is now "cannot infer the value argument `P`"
  instead of a mismatch against `Pair<Nat, w>`. Tests:
  `lib/_tests/lang/constructor_value_inference_tests.hthr` (the repro, the
  `∃`/`∧` form, the ordered-field section form, and negative controls with a
  genuinely different second argument).
