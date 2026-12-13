# K0 metatheory in Heather

The [algorithmic soundness theorems](../../lib/c0/k0_alg.hthr#L3757)
still need a proof of

```text
(p : List<Option<K0Decl>>) → K0StrictEnvWF(p) → K0AlgMeta(p)
```

There are **14 remaining obligations**, down from 71. Count the individual
lemmas inside the records, including `core.base`, once each. They vary
greatly in difficulty. In particular, the five structural injectivity
lemmas may take more work than all the inversion lemmas combined.

[Strict well-formedness](../../lib/c0/k0_spec.hthr#L1867) gives a sort
for each present declaration's type and a typing for its body in the
prefix **before** its slot. It requires a body at every occupied slot.
The induction on the declaration list requests the witness for the
prefix already checked. Using the well-formedness of the final environment
here would be circular. The level-3 conclusion also needs the input level
bound.

[Lean's `SoundnessMeta`](../../crates/core-kernel/lean/CoreKernel/Spec/Soundness.lean#L705)
has a single field, `Fundamental.EnvWF`. The Lean development proves the
other facts from it. Replaying a Heather theorem with the Lean checker
checks its entire implication, including the hypothesis above. It does
not construct a Heather term of that type.

## What changed

The first pass removed 41 fields. Three were unused (`sort_inj`,
`sigma_inj`, `squash_inj`). The table accounts for the other 38 fields. Some
results depend on remaining fields, and some uses now have a more direct
proof than the old field statement.

| Former requirement | Heather proof and dependencies |
| --- | --- |
| All 26 fields of `TyInv`, `TmInv`, `ElimInv` | [Typing inversion](../../lib/c0/k0_inversion.hthr#L249) accumulates result conversions through `HTConv`. [Type inversion](../../lib/c0/k0_inversion.hthr#L355) uses regularity and tracks both endpoints, including the top sort and top Pi. The algorithm starts typing inversion with validity. Compare Lean's `hasType_inv` and `defEqTy_isSmall_or_top`. |
| `ctx_wf_of_has_type`, `subst_lift_cancel` | [Context extraction](../../lib/c0/k0_inversion.hthr#L334) follows a premise in the original context. [Cancellation](../../lib/c0/k0_batch.hthr#L625) specializes simultaneous substitution to a singleton. Both are independent of the record. |
| `validity`, `subject_reduction`, `reduces_to_def_eq_ty` | [Validity](../../lib/c0/k0_alg.hthr#L1032) follows from uniqueness at the same type twice. Regularity applied to typed reduction gives subject reduction. Type reduction uses inversion and the fact that sorts and Pis admit no proper head reduction. |
| `pi_eta_side_eq`, `sigma_eta_side_eq` | [Eta sides](../../lib/c0/k0_alg.hthr#L1122) use typed head reduction. Pi also uses weakening, the caller's extended context and [cancellation under a binder](../../lib/c0/k0_batch.hthr#L667). The second projection retains the type indexed by the first projection. |
| `def_eq_ty_to_def_eq`, uses of `def_eq_ty_same_sort` | [Conversion at a known sort](../../lib/c0/k0_alg.hthr#L1221) accepts a typing on either side. Regularity supplies a transitivity midpoint. Context conversion handles the second Pi domain. Uniqueness converts the result to the requested sort without proving index equality. Compare Lean's `defEqTy_small_iff`. |
| `j_base_conv`, `j_base_is_type` | [The J base](../../lib/c0/k0_alg.hthr#L1325) uses the known sort of the target carrier, reflexivity congruence and two-variable substitution. Instantiating both endpoints identically gives well-formedness. |
| `sup_fun_is_type` | [W children](../../lib/c0/k0_alg.hthr#L1349) use substitution into the position family and weakening of the tree type. |

### Closedness and weakening

The second pass removed five more fields. Only the first row below is a
structural rule. The four applications now use the typed substitution theorem below.

| Former requirement | Heather proof and dependencies |
| --- | --- |
| `weaken` | [Weakening at any cutoff](../../lib/c0/k0_weaken.hthr#L961) uses closedness derived from the checked prefix. |
| `case_branch_is_type`, `elim_squash_branch_is_type` | [Branch formation](../../lib/c0/k0_alg.hthr#L3148) weakens the motive below the scrutinee binder and substitutes the injection or squashed payload. |
| `elim_nat_step_is_type` | [Nat step](../../lib/c0/k0_alg.hthr#L3198) inserts the predecessor and induction hypothesis below the motive binder, then specializes to the successor of variable one. |
| `supf_vec_is_type` | [Vector formation](../../lib/c0/k0_alg.hthr#L2199) types the derived Nat eliminator using the level bound. The `supf` case substitutes the label into the arity. |

Two properties of a checked environment play different roles.

* [Prefix transport](../../lib/c0/k0_scope.hthr#L39) gives a typing in the
  current environment for each declaration type and present body. The
  [induction](../../lib/c0/k0_spec.hthr#L1653) preserves successful lookups,
  allowing holes. Only constant typing and delta unfolding use this premise.
* [Closedness](../../lib/c0/k0_scope.hthr#L245) follows directly from the
  original empty-context typings in each slot's own prefix. The [scope
  bound](../../lib/c0/k0_scope.hthr#L230) limits the loose variables of a
  typed term by the context length. Apply it separately to each declaration
  type and body. This is enough for weakening because lifting either leaves
  it unchanged.

Weakening acts simultaneously on context formation, typing, term equality
and type equality. Inserting a binder below `c` local binders shifts the
types of those binders and leaves the older context intact. The insertion
premise supplies a well-formed context at the insertion site. Its proof
depth is added to the original derivation depth, so the induction can reuse
the original step maps. The [lifting laws](../../lib/c0/k0_lift.hthr) handle
substitutions through three binders and the derived vector operations.
Both environment theorems obtain closedness inside their prefix induction.
Their public hypotheses are unchanged.

### Typed substitution and context conversion

The third pass removed eight fields. Three structural proofs depend only
on a closed environment. Five applications use these proofs. Some also
use the substitution congruence proved below.

| Former requirement | Heather proof and dependencies |
| --- | --- |
| `subst_has_type` | [Typed substitution](../../lib/c0/k0_substitution.hthr#L1066) specializes the simultaneous induction to cutoff zero. |
| `ctx_conv_has_type`, `ctx_conv_def_eq_ty` | [Context conversion](../../lib/c0/k0_substitution.hthr#L1085) inserts the target binder below the old binder, then substitutes variable zero for the old binder. |
| `elim_nat_step_conv` | [Nat step transport](../../lib/c0/k0_transport.hthr#L37) changes the induction hypothesis and specializes both motives to the same successor. |
| `case_branch_l_conv`, `case_branch_r_conv` | [Case transport](../../lib/c0/k0_alg.hthr#L2109) checks both injections at the original sum type. Their annotations can differ. The fourth pass below supplies the required substitution congruence. |
| `j_motive_ctx_conv` | [J motive transport](../../lib/c0/k0_alg.hthr#L2030) changes the endpoint [under the identity binder](../../lib/c0/k0_transport.hthr#L68), then converts the identity type by congruence at the known carrier sort. |
| `sup_fun_conv` | [W children](../../lib/c0/k0_alg.hthr#L1990) use the original tree equality for the codomain, substitution congruence for the position family and Pi congruence for the function. |

The [substitution induction](../../lib/c0/k0_substitution.hthr#L1044) acts
on all four judgments. The cutoff counts binders newer than the one being
removed. The transformation substitutes into each newer entry and leaves
older entries alone. For a well-formed context the induction also proves
that each original lookup becomes a typed expression. At the removed
binder this expression is the supplied replacement. [Passing under a
binder](../../lib/c0/k0_substitution.hthr#L128) weakens that typing and uses
[commutation with lifting](../../lib/c0/k0_subst.hthr#L97). The substitution
cases use [composition](../../lib/c0/k0_subst.hthr#L167), including the two-
and three-binder eliminators.

For context conversion the caller supplies well-formedness of the target
extension. This matters because type equality admits the top sort and top
Pi. Each algorithmic call site already has this proof or can build it
from typing premises. The new variable has the old type by weakening the
domain equality and converting. Substitution then restores the original
indices by [cancellation](../../lib/c0/k0_batch.hthr#L667). Neither public
environment theorem acquired a new hypothesis.

### Substitution congruence

The fourth pass removed three more fields, from 17 to 14. The general
theorems take regularity and validity of the result sort. At algorithmic
call sites the remaining `def_eq_reg` and `type_uniqueness` fields supply
these premises. The environment theorems keep their original signatures.

| Former requirement | Heather proof |
| --- | --- |
| `subst_val_cong_ty` | [One binder](../../lib/c0/k0_subst_cong.hthr#L342). Substitute the left argument in the body equality. Then vary the argument on the right endpoint. |
| `subst2_val_cong_ty` | [Two binders](../../lib/c0/k0_subst_cong.hthr#L357). The second argument equality is typed at the first argument on the left. Change the second argument there, then close the comparison of the first arguments using the right second argument. |
| `supf_cs_conv` | [Vector conversion](../../lib/c0/k0_alg.hthr#L2234). Instantiate `Vec #1 #0` at the two tree types and child counts. [Inversion](../../lib/c0/k0_alg.hthr#L2254) supplies tree equality and the level bound missing from the former field. |

At depth zero, [abstract the body](../../lib/c0/k0_subst_cong.hthr#L56)
and use application congruence between two beta steps. Under another
binder, the two arguments can induce different domain types. The
[paired substitution](../../lib/c0/k0_subst_cong.hthr#L196) transports
right-hand typings into the left context even beneath a later telescope.
[Extending it](../../lib/c0/k0_subst_cong.hthr#L232) abstracts the
binder, compares the lambdas, then applies both to variable zero.
[Induction on type equality](../../lib/c0/k0_subst_cong.hthr#L280)
handles both endpoints, including the top sort and top Pi cases.
Compare Lean's [paired contexts](../../crates/core-kernel/lean/CoreKernel/Spec/Metatheory.lean#L2491)
and [type congruence](../../crates/core-kernel/lean/CoreKernel/Spec/Metatheory.lean#L3428).

### Primitive level bounds

Lean uses `UInt64` levels. Heather represents them by `Nat`. Previously
`HTUnit` admitted `Unit(max + 1) : Sort(max + 1)` even in the empty
context. Applying uniqueness to this typing twice would give validity
of that sort. With regularity, type inversion would then require either
a typing for the sort, equality to the top sort, or a Pi head. None
is possible. This blocked a witness for the old metatheory premise.

The [declarative rules](../../lib/c0/k0_spec.hthr#L747) and
[algorithmic rules](../../lib/c0/k0_alg.hthr#L316) now require
`l <= k0_max_level()` for Unit, Triv, Empty and SEmpty. Sort formation
still needs strict inequality. The [machine proof](../../lib/c0/k0_5_check_helpers_sound.hthr#L195)
derives the bound from the arena payload. The wire format, checkers and
production Heather kernel are unchanged. The [boundary proofs](../../lib/c0/k0_primitive_levels.hthr#L112)
accept the maximum primitive level, rule out a successor sort there,
and exclude all four oversized annotations even through conversion.
They do not assume any metatheory fields.

### Regularity in progress

[Endpoint typing](../../lib/c0/k0_regularity.hthr#L50) now covers
the equivalence group (including delta and application beta), the
[eta and irrelevance group](../../lib/c0/k0_regularity.hthr#L82), and
[projection beta and Nat literals](../../lib/c0/k0_regularity.hthr#L260).
The equivalence group takes an induction hypothesis at the previous
derivation depth. Second projection and literal elimination use
[congruence with explicit typings](../../lib/c0/k0_regularity.hthr#L97)
so they need no recursive call on a newly constructed equality.

For example, if `p = (x, y)` at a dependent pair type, the projection
rule gives `snd p : B[fst p]`. The computation rule needs both `snd p`
and `y` at `B[x]`. [Transport the projection](../../lib/c0/k0_regularity.hthr#L118)
along `fst p ≡ x` using the typings of the first projection and `x`.
This avoids invoking regularity on another beta proof at the same depth.
Full `def_eq_reg` remains a field.

The outstanding [sort validity](../../lib/c0/k0_subst_cong.hthr#L220)
premise asks for `IsType(Sort(l))` given `e : Sort(l)`. Closedness alone
cannot supply this. A closed declaration could assign a constant an
oversized sort. Use well-formed prefixes to bound declaration types and
carry that bound through context lookup and substitution. Allow the
maximum sort as a result type. The [input level predicate](../../lib/c0/k0_spec.hthr#L342)
uses a strict inequality for a sort appearing as a term.

## Remaining fields and Lean proof sites

The field names below follow the [Heather record](../../lib/c0/k0_alg.hthr#L906).
The Lean links identify relevant arguments, including proofs local to checker
branches. Those branches sometimes have more premises available than the
corresponding Heather field.

| Record | Fields | Lean proof site |
| --- | --- | --- |
| [core.base](../../lib/c0/k0_exec.hthr#L804) | `pi_inj`, `sum_inj`, `id_inj`, `w_inj`, `wf_inj` | [Fundamental](../../crates/core-kernel/lean/CoreKernel/Spec/Fundamental.lean#L10108) · `defEqTy_*_inj` and [`wfInjFull`](../../crates/core-kernel/lean/CoreKernel/Spec/Soundness.lean#L1193) for possibly different levels |
| core.base | `type_uniqueness`, `reduces_to_def_eq` | [`typeUniqueness`](../../crates/core-kernel/lean/CoreKernel/Spec/Soundness.lean#L912), [`step_to_defEq`](../../crates/core-kernel/lean/CoreKernel/Spec/Soundness.lean#L1536) and `reduces_to_defEq` |
| [core](../../lib/c0/k0_alg.hthr#L851) | `def_eq_reg` | [`defEq_reg`](../../crates/core-kernel/lean/CoreKernel/Spec/Metatheory.lean#L2997) |
| [conv1](../../lib/c0/k0_alg.hthr#L856) | `empty_inj`, `sempty_inj` | [DomainModel](../../crates/core-kernel/lean/CoreKernel/Spec/DomainModel.lean#L9153) · `defEqTy_empty_inj`, `defEqTy_sEmpty_inj` |
| [conv2](../../lib/c0/k0_alg.hthr#L861) | `elim_w_step_conv`, `elim_wf_step_conv` | [`step_eqNeutral`](../../crates/core-kernel/lean/CoreKernel/Spec/Soundness.lean#L3952) · W and Wf |
| [wf](../../lib/c0/k0_alg.hthr#L884) | `elim_w_step_wf`, `elim_wf_step_wf` | [`step_infer`](../../crates/core-kernel/lean/CoreKernel/Spec/Soundness.lean#L4872) · W and Wf |

## Suggested proof order

1. **Finish regularity.** Prove validity of used sort indices independently of uniqueness. Complete the iota and structural congruence groups, then combine the eight groups by induction on derivation depth.
2. **Finish W and Wf formation and transport.** The finite case also needs typing for the derived vector indexing operation.
3. **Develop injectivity.** Empty levels need closedness. Structural injectivity needs a stronger argument in Lean, via the fundamental theorem. Port the dependencies used by uniqueness and reduction even if some auxiliary results, such as Sigma injectivity, no longer appear in the outer record.
4. **Prove uniqueness and typed reduction.** Use a raw typing inversion that records syntactic equality or conversion. Avoid calling `k0_typing_inv` in a proof of uniqueness because its initial validity proof already uses uniqueness. Prove the head rules and congruences, then close under transitivity using regularity.
5. **Remove the premise.** Build the witness from each strict prefix, specialize both environment theorems and their ELF corollaries, then repeat the [seven-root replay](trust-and-bootstrap-status.md#independent-replay-of-k05).

## Focused replay

Rust and Lean independently checked four overlapping exports in strict
mode at level 3. Each verified list matches every declaration in its input.
All three checkers reported zero axioms and zero rejections. These results
cover the revised Heather judgments. The [seven-root machine-code
snapshot](trust-and-bootstrap-status.md#independent-replay-of-k05)
predates the primitive level bounds and the reductions to `K0AlgMeta`.

| Roots | Wire bytes | Rust and Lean each | Native verified | Native fuel skips | Native dependency skips |
| --- | ---: | ---: | ---: | ---: | ---: |
| Primitive levels | 200,478 | 163/163 | 163/163 | 0 | 0 |
| Substitution congruence | 4,191,564 | 540/540 | 540/540 | 0 | 0 |
| Three regularity groups | 4,388,523 | 532/532 | 532/532 | 0 | 0 |
| Both environment theorems | 6,390,650 | 881/881 | 867/881 | 4 | 10 |

The unchanged 178,243-byte K0.5 ELF verified the first 852 declarations
of the algorithmic export. Successive prefixes locate its four fuel
skips at neutral case analysis (853), J (855), W (856) and Wf (857).
Positions are one-based. Nat elimination at 854 passed. The ten dependent
skips include both final environment theorems. See the [fuel issue](../../issues/k0-5-whnf-conv-cache-and-fuel.md).

The digests identify these specific exports. Generated aliases can
differ between exports, so compare the checkers on the same wire file.

```text
1f78a21bfec4a702bfd334424ed099c5070d1142aa625c510015dbc330833cb2  levels.k0
93de91273631b834e58280feafaa179220d2858cc20f83162b2715f0b8bbd5e3  congruence.k0
a05ca310967a31c4e1f73273bbe96216a18871e4a8b6545ddd1e3bc0f196fbf3  regularity.k0
9dbfe0a2bdfa57ac6ee4d65bd8c86f11075273a9ae09fc5d27215259982cb056  algorithm.k0
```

With release binaries and the pinned Lean checker built, run from the
repository root.

```sh
target/release/heather export-k0 --cache \
  --root k0_primitive_levels::k0_top_primitives \
  --root k0_primitive_levels::k0_primitive_overflow \
  -o /tmp/levels.k0 lib/c0/k0_primitive_levels.hthr
target/release/heather export-k0 --cache \
  --root k0_subst_cong::k0_subst_val_cong \
  --root k0_subst_cong::k0_subst_cong_ty \
  --root k0_subst_cong::k0_subst2_cong_ty \
  -o /tmp/congruence.k0 lib/c0/k0_subst_cong.hthr
target/release/heather export-k0 --cache \
  --root k0_regularity::k0_reg_equiv \
  --root k0_regularity::k0_reg_eta \
  --root k0_regularity::k0_reg_beta_nat \
  -o /tmp/regularity.k0 lib/c0/k0_regularity.hthr
target/release/heather export-k0 --cache \
  --root k0_alg::k0_alg_check_env_sound \
  --root k0_alg::k0_alg_check_env_le3_sound \
  -o /tmp/algorithm.k0 lib/c0/k0_alg.hthr
scripts/k0-crosscheck --max-level 3 --rust-fuel 30000000 \
  --rust-subst-limit 128000000 --lean-fuel 3000000000 \
  /tmp/levels.k0 /tmp/congruence.k0 /tmp/regularity.k0 /tmp/algorithm.k0
```
