---
title: induct_grind: nested recursive calls in a step's goal are not refolded
status: closed
labels: [tactics]
area: tactics
created: 2026-12-04
updated: 2026-12-04
---

## Problem

`induct_grind` closes a step whose goal holds one recursive call on a
constructor (`Neg(e).copy() = Neg(e)` from `ih: e.copy() = e`), but not one
that nests two (`Neg(e).mirror().mirror() = Neg(e)` from
`ih: e.mirror().mirror() = e`), on `List`-like user inductives too:

```
inductive Ex { Lit(n: Nat), Neg(e: Ex), Add(a: Ex, b: Ex) }
fn Ex::mirror(e: Ex) → Ex { … Neg(x) => Neg(x.mirror()), … }

theorem t(e: Ex): e.mirror().mirror() = e { by induct_grind() }
// branch 2: grind: the two sides are not in one class
//   at `mirror(mirror(Neg(e_)))`
```

The outer call's argument is a constructor only once the inner call has
reduced, and the reduct of that inner call comes back as the definition's
raw eliminator on `e_` rather than refolded to `e_.mirror()`, so neither
`grind`'s congruence nor the IH's equation meets it.

## Direction

Refold a reduct's recursive calls to the named definition (the
`respell`/`GeneratedDefs` route the committed `whnf` of a type already takes)
when the solver unfolds a side, or let the solver rewrite the inner call
first (`Neg(e_).mirror()` to `Neg(e_.mirror())`, one δι step at the
innermost reducible call) before reading the outer one.

## Log

- 2026-12-04: Fixed: `induct_grind` reads nested recursive calls innermost first (`solver_induct`'s `try_nested_unfold_hints`): the inner call at a constructor is spelled (`Spell` refolds its recursive calls), the outer call rebuilt around that reduct by `Abstract` and spelled in turn, so its reduct meets the hypothesis. `Spell` itself is unchanged (grind's unfolding reads it on a hot path). Tests: `induct_ex_mirror_mirror`, `induct_ex_swap_neg_twice` (two recursive fields), `induct_list_nested_rec` in `blackboard_solvers_tests`.
- 2026-12-04: Scoped to a call nested in a call of its own definition (`mirror(mirror(…))`): seeding mixed nestings too (`sh(r, xs) ++ sh(r, [])`) made `bytes_memory`'s `rename_shadow_append` spend its request budget on the candidate variable that cannot close. Mixed nestings stay as before.
