# K1 in Lean 4

Run these commands here with Lean 4.19.0 and Bash. The four modules use only
Lean and Std. The audit lists all 50 explicitly named public theorems in
source order, including the 18 in Level and Syntax.

```sh
lake clean && lake build
{ echo 'import K1.Conv'
  awk '/^namespace / {ns=ns $2 "."} /^end / {sub($2 "\\.$","",ns)} /^theorem / {print "#print axioms " ns $2}' K1/{Level,Syntax,Typing,Conv}.lean
} | lake env lean --stdin
```

## Proof status

All 50 public theorems are checked without admitted proofs or project axioms.
The audit may report Lean's `propext`, `Quot.sound` and `Classical.choice`.

| Namespace | Checked public theorems |
| --- | --- |
| K1.Level | `isLeq_iff_eval`, `eq_iff_eval` |
| K1.Level | `eval_add`, `eval_succ`, `eval_max`, `eval_subst` |
| K1.Level | `canonical_add`, `canonical_succ`, `canonical_max`, `canonical_subst` |
| K1.Expr | `looseBvars_sound`, `shift_zero`, `shift_closed`, `replace_closed`, `replace_above`, `subst_nil`, `subst_slot`, `subst_closed` |
| K1 | `HasType.invert`, `sort_inv`, `pi_inv`, `sigma_inv`, `id_inv`, `nat_inv`, `j_inv`, `no_fixed_endpoint` |
| K1 | `trivialFn_typed`, `unit_beta`, `natLit_eq_iterSucc`, `unit_functions`, `unit_triangle`, `unit_pairs`, `Check.unit_functions` |
| K1.Conv | `left`, `right`, `refl`, `symm`, `trans`, `equivalence`, `single` |
| K1.Conv | `pi`, `sigma`, `id`, `seq`, `squash`, `succ`, `fst`, `snd`, `pi_eta`, `sigma_eta` |

## Reading the judgments

`K1.Typing` defines weak-head steps and the mutual inductive judgments for
the non-nominal core. Read `HasType D G e A` in a valid signature and a
well-formed context (`Context D G`, newest domain first). `Direct` records
the syntax rule before a possible change of type. `freshApp` includes the
binder form of application as a rule. General weakening remains open.
`JScope` binds a fresh endpoint followed by a fresh path. The negative result
excludes the fixed-endpoint telescope from that rule, without claiming a
semantic independence proof for K. Strict equality has no eliminator.

`Conv D G A a b` is a finite path at a common type. Every vertex carries
typing evidence. `Edge` alone is only a candidate step. `K1.Conv` proves
equivalence on the subtype of typed terms by reversing and appending paths.
Dependent congruences expose typing obligations for the changed domain or
tail. In particular `snd` checks the right projection at the left fiber.
For functions into Unit, eta compares applications at Unit even for two
neutral functions. `unit_triangle` also takes the path through the constant
lambda. Sigma eta observes both projections. There is no coinductive eta.

`Whnf` and `Check.Equal`, `Check.Types`, `Check.Rigid` describe finite
comparison traces with an abstract synthesis graph. Neutral prefixes stay
rigid. Forcing can reduce a stuck eliminator's operand where Rust retains
the original. Linking these traces to typed conversion and proving executable
checker refinement remain open.

## Scope

`Canonical` requires strictly increasing keys and offsets bounded by the floor.
Order completeness assumes a canonical right side. Equality assumes both
sides canonical. Level substitution takes a total parameter assignment.
`looseBvars_sound` characterizes scoping in both directions. Expression
substitution takes outermost-first arguments and lifts them under binders.

This is the unbounded model in the [K1 proof plan](../../docs/kernel/k1-metatheory.md).
Global lookup supplies instantiated types and transparent bodies at checked
arity. Signature validation, nominal rules, sharing, Rust's sorted scan,
radix table, machine bounds and fuel remain outside this model.
