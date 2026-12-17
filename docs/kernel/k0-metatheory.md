# K0 metatheory in Heather

The [algorithmic soundness theorems](../../lib/c0/k0_alg.hthr) (`k0_alg_check_env_sound`,
`k0_alg_check_env_le3_sound`) take no `K0AlgMeta` argument any more: all 71 of
its obligations are proved (71 → 0).

They were discharged constructively in layer-free Heather (`K0`), with no
axiom, no `Classical`, no `funext`, no `propext` and no quotients, inside
`--max-level 3`, and the result was accepted by both Rust `k0_check` and Lean 4
`k0_lean` `FastCheck` (`diff = 0`).

The machine-code theorems built on them (`k0_5_elf_sound`,
`k0_5_start_strict_sound` and their `_le3` forms) lost that argument too. They
are not without hypotheses: they assume memory and Linux law records and an
input-domain bound, and [`trust-claims.md`](trust-claims.md) says which of
those are still open. Where this page says "unconditional" below, it means "no
`K0AlgMeta` argument".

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

### Full regularity, sort validity, and W/Wf step lemmas

The fifth pass removed five more fields, from 14 to 9 (`def_eq_reg`,
`elim_w_step_wf`, `elim_wf_step_wf`, `elim_w_step_conv`, `elim_wf_step_conv`),
retiring `K0AlgMetaConv2` and `K0AlgMetaWf` completely.

| Former requirement | Heather proof |
| --- | --- |
| `def_eq_reg` | [Sort validity](../../lib/c0/k0_sort_valid.hthr) bounds all universe level annotations from `K0EnvWF` (`k0_sort_validity_of_env_wf`, `k0_empty_bound_of_env_wf`). [Regularity](../../lib/c0/k0_regularity.hthr) completes all eight `DefEq` rule groups (adding iota and the four congruence groups) and combines them by derivation depth into `k0_def_eq_regular_of_env_wf`. |
| `elim_w_step_wf`, `elim_wf_step_wf` | [W/Wf step formation](../../lib/c0/k0_w_step.hthr#L1670) derives typing for `k0_mk_vec`, `k0_mk_fin`, and `k0_mk_nth` and proves step context and target formation from `K0EnvClosed` alone. |
| `elim_w_step_conv`, `elim_wf_step_conv` | [W/Wf step transport](../../lib/c0/k0_w_step.hthr#L1792) proves congruence for `k0_mk_vec`, `k0_mk_fin`, and `k0_mk_nth` and transports step typings using `K0EnvClosed`, `K0DefEqRegular`, and `K0TypeUniqueness`. |

## Remaining fields and Lean proof sites

The field names below follow the [Heather record](../../lib/c0/k0_alg.hthr#L855).
The Lean links identify relevant arguments, including proofs local to checker
branches. Those branches sometimes have more premises available than the
corresponding Heather field.

| Record | Fields | Lean proof site |
| --- | --- | --- |
| [base](../../lib/c0/k0_exec.hthr#L804) | `pi_inj`, `sum_inj`, `id_inj`, `w_inj`, `wf_inj` | [Fundamental](../../crates/core-kernel/lean/CoreKernel/Spec/Fundamental.lean#L10108) · `defEqTy_*_inj` and [`wfInjFull`](../../crates/core-kernel/lean/CoreKernel/Spec/Soundness.lean#L1193) for possibly different levels |
| base | `type_uniqueness`, `reduces_to_def_eq` | [`typeUniqueness`](../../crates/core-kernel/lean/CoreKernel/Spec/Soundness.lean#L912), [`step_to_defEq`](../../crates/core-kernel/lean/CoreKernel/Spec/Soundness.lean#L1536) and `reduces_to_defEq` |
| [K0AlgMeta](../../lib/c0/k0_alg.hthr#L855) | `empty_inj`, `sempty_inj` | [DomainModel](../../crates/core-kernel/lean/CoreKernel/Spec/DomainModel.lean#L9153) · `defEqTy_empty_inj`, `defEqTy_sEmpty_inj` |

## Suggested proof order

1. **Develop injectivity (`empty_inj`, `sempty_inj`, `pi/sum/id/w/wf_inj`) via constructive Token-Set `D_∞`.** See [Constructive Token-Set `D_∞` design](#constructive-token-set-d_-design-for-the-remaining-9-obligations) below.
2. **Prove uniqueness and typed reduction.** Use a raw typing inversion that records syntactic equality or conversion. Avoid calling `k0_typing_inv` in a proof of uniqueness because its initial validity proof already uses uniqueness. Prove the head rules and congruences, then close under transitivity using regularity.
3. **Remove the premise.** Build the witness from each strict prefix, specialize both environment theorems and their ELF corollaries, then repeat the [seven-root replay](trust-and-bootstrap-status.md#independent-replay-of-k05).

## Constructive Token-Set `D_∞` design for the remaining 9 obligations

### Why Lean's `OmegaCPO` cannot be ported literally

An audit of Lean's 27.7k-LOC semantic metatheory ([DomainModel.lean](../../crates/core-kernel/lean/CoreKernel/Spec/DomainModel.lean), [Inversion.lean](../../crates/core-kernel/lean/CoreKernel/Spec/Inversion.lean), [Fundamental.lean](../../crates/core-kernel/lean/CoreKernel/Spec/Fundamental.lean)) shows:

- `DomainModel.lean` uses **71 `Classical`** (38 `Classical.choose`) and **91 `funext`** (0 `propext`, 0 `Quot`). All `Classical.choose` calls come from disjoint-sum `RawF.sup` (picking a non-bottom chain index) and coalesced `mkLam`/`mkPair` (deciding `≠ bot`).
- `Inversion.lean` uses **28 `Classical`** (19 `choose`) and **20 `funext`** — almost entirely `rawF_sup_cases`, `vecLenDn`, and 4 `IsTypeShape` splits.
- `Fundamental.lean` uses **0 `Classical`** and **73 `funext`** (purely pointwise `Nat → Expr` / `Nat → D` equalities).

Layer-free `K0` Heather has no `Classical.choice`, `funext`, `propext`, or quotients. Replacing `=` with a setoid on `RawF`/`Flat` alone does not remove `Classical.choose`.

### Token-Set / Filter `D_∞` architecture

Because Heather's Tier-1 `Wf` forbids nested inductives (`List<Tok>` inside `Tok`) and mutual inductives, bake finite input joins (`TNone`, `TBoth`) directly into a single 12-constructor plain Tier-1 inductive `Tok : Sort 0` (`THead`, `TTag1`, `TTag2L`, `TTag2R`, `TTri`, `TFamA`, `TFamB`, `TLam`, `TPairFst`, `TPairSnd`, `TNone`, `TBoth`).

- **Carrier & setoid order:** Unbundled `D := Tok → Sort 0` (living in `Sort 1`), structural token entailment `tok_le(t1, t2)` (contravariant in `inp`, covariant in `out`), closure `cl(x)(t) := ∃ t', x(t') ∧ tok_le(t', t)`, `DLe(x, y) := ∀ t, x(t) → cl(y)(t)`, `DEq := DLe ∧ DLe`, `botD := False`.
- **Constructive `sup` and `meetD`:**
  - `supD(s) := λ t => ∃ k, s(k, t)` (1-line union — zero `Classical`, zero `funext`).
  - `meetD(x, y) := λ t => cl(x)(t) ∧ cl(y)(t)` (replaces ~750 LOC of `meetDn`/`meetF`/`meetDom` in Lean with ~15 LOC).
- **Automatic coalescing:** `TLam` and `TPairFst`/`TPairSnd` carry no head token, so `lamD(const botD) ≡ botD` and `pairD(botD, botD) ≡ botD` hold automatically without classical splits.
- **No projective tower:** Because `Tok` is directly inductive with subterms `inp`/`out`, the entire Lean tower (`Dn n`, `epDn`, `projLimit`, `RelStage n`, `rawF_sup_cases`, `vecLenDn`, ~3,500+ LOC) disappears. `RelTyTok`/`RelTmTok` recurse structurally on `tok : Tok`, and `relTyInf_sup`/`relTmInf_sup` are 1-line proofs.
- **Projectors & η/irrelevance:** All 13 `pD`/`pTy` projectors, `pD_k_defl`, `pD_k_idem`, and all η/irrelevance laws (`unitEta`, `sEqIrr`, `sEmptyIrr`, `squashIrr`, `piEta`, `sigmaEta`) hold constructively without a consistency predicate.

### Universe budget (`--max-level 3`)

All declarations stay strictly inside `--max-level 3` (`l < 3`, no `Sort 3` or `Sort 4`) while proving injectivity for **all** `K0` universe levels (`0..2^64-1`):

- `Sort 0`: `Tok`, `tok_le`, `DLe`, `DEq`, `EnvSat`, `RelTyTok`, `RelTmTok`, `RelTyInf`, `RelTmInf`, `ConstRel`, list-recursive `RelSubst`, and all 9 `K0AlgMeta` obligations.
- `Sort 1`: `D`, `ScottCont`, `pD_k` (`ElimNat` at `lm = 1`), `evalHom` (`ElimWf` at `lm = 1`), `RelInvAt`, and the `eval_sound_*` / `fund_*_prefix` motives.

### Completed phases (all 4 phases landed & verified, 71 → 0!)

| Phase | Modules | Obligations discharged | Verified LOC |
| --- | --- | --- | ---: |
| **Phase 0 (Spike)** | `k0_domain_tok.hthr` | De-risked `Sort 1` `ElimNat`/`ElimWf` under `k0-crosscheck --max-level 3` (`478/478`) | 967 |
| **Phase 1 (Domain)** | `k0_domain_tok.hthr`, `k0_domain_proj.hthr`, `k0_domain_eval_{base,ht,de}.hthr`, `k0_domain_eval.hthr` | **9 → 7** (`empty_inj`, `sempty_inj` + `sort_inj`, `unit_inj`, `wf_level_inj`) | 15,112 |
| **Phase 2 (Logical Relation)** | `k0_lr_subst.hthr`, `k0_lr_rel.hthr`, `k0_lr_inv_{step,step2}.hthr`, `k0_lr_inv.hthr` | Token-indexed `RelTyTok`/`RelTmTok` & 5-way `RelInvAt` (`2,527/2,527`) | 12,534 |
| **Phase 3 (Fundamental)** | `k0_fund_{base,aux,w,wf,ht,de1,de2,main}.hthr` | **7 → 2** (`pi_inj`, `sum_inj`, `id_inj`, `w_inj`, `wf_inj` + `sigma_inj`, `squash_inj`; `3,895/3,895`) | 16,860 |
| **Phase 4 (Closure)** | `k0_uniqueness.hthr`, `k0_red_sound.hthr` + unconditional wiring in `k0_alg.hthr`, `k0_5_elf_sound.hthr`, `k0_5_start_sound.hthr` | **2 → 0** (`type_uniqueness`, `reduces_to_def_eq`, `k0_soundness_meta_of_env_wf`; `K0AlgMeta` removed!) | 2,461 |

## Focused replay

After completing all 4 phases (**71 → 0** obligations), Rust `k0_check` and Lean 4 `k0_lean` (`FastCheck`, 8 threads) independently verified all exports in strict mode at level 3 with zero axioms, zero skips, zero rejections, and `diff = 0`:

| Roots | Wire bytes | Rust and Lean each | Lean time (8T) | SHA-256 |
| --- | ---: | ---: | ---: | --- |
| Token-Set `D_∞` operations & 13 projectors (`k0_domain_proj.hthr`, 55 roots) | 2,458,615 | 1,272/1,272 | 1.0s | — |
| `eval` soundness & 5 level injectivities (`k0_domain_eval.hthr`, 6 roots) | 4,005,154 | 1,735/1,735 | ~3s | — |
| Token-indexed logical relation (`k0_lr_inv.hthr`, 20 roots) | 13,549,066 | 2,527/2,527 | 11.1s | — |
| Fundamental Lemma & 7 structural injectivities (`k0_fund_main.hthr`, 7 roots) | 25,909,541 | 3,895/3,895 | 12.3s | — |
| Complete `k0_soundness_meta_of_env_wf` (`k0_red_sound.hthr`) | 26,824,783 | 3,968/3,968 | 9.9s | — |
| Unconditional `k0_alg` environment theorems (0 obligations) | 28,584,565 | 4,204/4,204 | 13.1s | `455a1a803b357cb175efb14ea9d952d0260a72b9919b789da9522716fef8e0f5` |
| **Unified 9-root unconditional K0.5 + Linux `_start` closure (`scripts/k0-5-verify`)** | **79,767,672** | **9,006/9,006** | **139.4s** | **`5859d5a486c2caca641def886ad2fe9e856a39d13f10e1df4f0be31ab440fb0c`** |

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
