# K1 in Lean 4

Run these commands here with Lean 4.19.0 and Bash. All eight modules
use only Lean and Std. The audit lists all 98 explicitly named public theorems.

```sh
lake clean && lake build
{ echo 'import K1.Model'
  echo 'import K1.Nominal'
  echo 'import K1.CheckSound'
  awk '/^namespace / {ns=ns $2 "."}
       /^end / {sub($2 "\\.$","",ns)}
       /^theorem / {sub(/\.\{.*/, "", $2); print "#print axioms " ns $2}' \
    K1/{Level,Syntax,Typing,Conv,Sets,Model,Nominal,CheckSound}.lean
} | lake env lean --stdin
```

## Proof status

All 98 public theorems are checked without admitted proofs or project axioms.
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
| K1.Model.ZFSet | 25 set membership, closure, computation and extensionality lemmas |
| K1.Model | `Conv.erase`, `HasType.erase`, `poly_id`, `Conv.sound`, `HasType.sound`, `consistent` |
| K1.Nominal | `raw_scoped`, `negative_arrow`, `to_empty`, `indirect`, `nested` |
| K1.Nominal | `forbidden_later`, `forbidden_result`, `forbidden_index`, `index_bound` |
| K1.Nominal | `independent`, `list_positive`, `vec_positive`, `only_proj` |
| K1.CheckSound | `infer_sound`, `convert_sound`, `convertAt_sound`, `check_sound` |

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
Rust checker refinement remain open.

## Executable checker

`K1.CheckSound` covers every constructor of `K1.Expr`, including strict
equality, both empty eliminators, `UnsquashEmpty` and globals. For any
signature D, depth n and context G, the four guarantees are

* `infer D n G e = some A` implies `HasType D G e A`.
* `check D n G e A = true` implies `HasType D G e A`.
* `convert D n G A B = some u` implies `Conv D G (.Sort u) A B`.
* `convertAt D n G T a b = true` implies `Conv D G T a b`.

Synthesis returns a direct derivation internally. Checking accepts an
exact type match or uses typed conversion. The compiler erases the proofs.
The `#guard` examples in the module run during the build.

Type comparison follows weak-head steps on either side at a common sort.
It compares Pi and Sigma codomains under the left domain and checks the
right codomain again under the right domain. It descends into Squash,
Id and SEq. Id and SEq compare endpoints at the left carrier and recheck
the right endpoints at the right carrier. Matching applications and
projections can also compare as types when their congruence yields a sort.

Term comparison checks the endpoints at the requested type, even for
reflexivity and irrelevance. It uses irrelevance at Unit, Empty, SEmpty,
SEq and Squash. It compares functions (including lambdas) by application
to a fresh variable and pairs by projections, using the left first
projection in the second component's type. It compares successors and
unfolds Nat literals one layer against Zero or Succ. Congruence covers
App, Fst, Snd, Refl, J, ElimNat and both empty eliminators. A change of
comparison type requires a typed conversion path and endpoint typings
at both types. A raw reduction alone never justifies conversion.

`fuel` suggests depth 64. Each synthesis or comparison layer calls the
preceding layer, with zero returning `none` (Boolean queries report `false`).
Depth does not bound total work, structural traversals or signature calls.
Failure is inconclusive. Formation and elimination require syntactically
visible heads, including a literal Sigma annotation for pairs. Search
does not try the special `freshApp` rule. It suppresses eta while comparing
application heads and projection operands to avoid immediately repeating
a neutral comparison. It does not enumerate intermediate terms or try
all possible types for congruence. For example, a dependent comparison
can fail when the right term cannot be rechecked at the left result type.

The implications require no extra hypotheses. As with the judgments,
callers supply a valid signature and well-formed context for the intended
interpretation. Lookup checks arity and level validity and trusts the
instantiated types and bodies. Checking does not separately validate an
exactly matching expected type. Completeness, correspondence to the
abstract traces or Rust, and soundness in the bounded model remain open.

## Scope

`Canonical` requires strictly increasing keys and offsets bounded by the floor.
Order completeness assumes a canonical right side. Equality assumes both
sides canonical. Level substitution takes a total parameter assignment.
`looseBvars_sound` characterizes scoping in both directions. Expression
substitution takes outermost-first arguments and lifts them under binders.

The original judgments are unbounded. Global lookup supplies instantiated
types and transparent bodies at checked arity. Signature validation, sharing,
Rust's sorted scan, radix table, machine bounds and fuel remain open.
See the [K1 proof plan](../../docs/kernel/k1-metatheory.md).

## Bounded consistency

`K1.Model.consistent v d l e` proves `¬ K1.Model.HasType v d [] e (.Empty l)`
for every assignment `v : Nat → Nat`, signature `d`, level `l` and term `e`.
The proof uses no signature assumptions. The modeled judgments omit
constant lookup and delta. They keep the original level validity checks.
The sort rule requires `u.eval v ≤ 2` so its successor fits in U₃.
All universe lookups use `min (u.eval v) 3`, which preserves max.
The bound applies throughout the derivation, including conversion premises.

The modeled computation rules require typing of the beta argument at the
lambda domain and of the successor predecessor at Nat. Squash computation
requires the witness at the constructor domain and the branch at
`squashBranch A m`. Unpacking requires the witness at an Empty type.
These premises apply under forcing frames too. The erasure theorems
embed both judgments into `K1.Typing`. The converse and consistency for
unrestricted `K1.HasType` remain open.

`K1.Sets` adapts the pure set library in sections 1–2 of
[K0 consistency](../../crates/core-kernel/lean/CoreKernel/Spec/Consistency.lean)
to Nat ranks and Lean 4.19.0. U₀ through U₃ live in `ZFSet.{4}`.
In every satisfying environment, typing gives set membership and conversion
gives equality of denotations. Functions are graphs, pairs are ordered
pairs and Nat uses an injective encoding of Lean naturals. Both empties
denote the empty set. Id and SEq denote a singleton exactly on equality,
and Squash denotes a singleton exactly on nonemptiness. This model
validates UIP and does not establish independence or head injectivity.

## Nominal declarations

`K1.Nominal.Positive` and `CoPositive` check declaration structure with
the old prefix size and universe arity supplied by `Prefix`. Domain and
field annotations supply the inferred sorts. Checking those annotations,
typing indices and validating the generated signatures remain separate.
Parameters have no smallness bound. Index domains and fields do.
Only `Rec` supplies a recursive codomain. `fieldTy` inserts the parameters
in order. Recursive children stay forbidden in later domains and indices.
Coinductive observations share only parameters and indices.

`observe` models one projection on a decoded producer. `only_proj` requires
an in-range field and step for every successful observation. Decoding,
ID checks and the link to Rust reduction remain open. The consistency
theorem covers the non-nominal core alone.
