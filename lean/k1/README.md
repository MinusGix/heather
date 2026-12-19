# K1 in Lean 4

From this directory, run `lake build` with the pinned Lean 4.19.0 toolchain.
Both modules use only Lean and Std. To inspect a proof's dependencies, run

```sh
printf 'import K1.Syntax\n#print axioms K1.Level.eq_iff_eval\n' | lake env lean --stdin
```

## Proof status

All 26 theorems below are proved and checked. There are no admitted proofs
or project axioms. Both examples in Syntax also check by reduction.

| Module | Checked public theorems |
| --- | --- |
| K1.Level | `isLeq_iff_eval`, `eq_iff_eval` |
| K1.Level | `eval_add`, `eval_succ`, `eval_max`, `eval_subst` |
| K1.Level | `canonical_add`, `canonical_succ`, `canonical_max`, `canonical_subst` |
| K1.Expr in K1.Syntax | `looseBvars_sound`, `shift_zero`, `shift_closed`, `replace_closed`, `replace_above`, `subst_nil`, `subst_slot`, `subst_closed` |

Checked private lemmas include `merge_valid`, `value_floor`, `eval_le`,
`le_spec`, `head_le`, `tail_covers`, `covers_antisymm` and `mapVars_id`.

## Scope

`Canonical` requires strictly increasing keys and offsets bounded by the floor.
Order completeness assumes a canonical right side. Equality assumes both
sides canonical. Level substitution takes a total parameter assignment.
`looseBvars_sound` characterizes scoping in both directions. Expression
substitution takes outermost-first arguments and lifts them under binders.

This is the unbounded model in the [K1 proof plan](../../docs/kernel/k1-metatheory.md).
It erases sharing and uses a membership search for order. Refinement to Rust's
sorted scan, radix table, arity checks, machine bounds and fuel remains open.
