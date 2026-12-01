---
title: A field's expected type loses an equation when the callee's type argument is inferred
status: open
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
