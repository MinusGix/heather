# K1 in Lean 4

Run these commands here with Lean 4.19.0 and Bash. All nine modules
use only Lean and Std. The audit lists all 175 explicitly named public theorems.

```sh
lake clean && lake build
{ echo 'import K1.Model'
  echo 'import K1.Nominal'
  echo 'import K1.CheckSound'
  echo 'import K1.Gpd'
  awk '/^namespace / {ns=ns $2 "."}
       /^end / {sub($2 "\\.$","",ns)}
       /^theorem / {sub(/\.\{.*/, "", $2); print "#print axioms " ns $2}' \
    K1/{Level,Syntax,Typing,Conv,Sets,Model,Nominal,CheckSound,Gpd}.lean
} | lake env lean --stdin
```

## Proof status

All 175 public theorems are checked without admitted proofs or project axioms.
The Lean 4.19.0 audit gives these exact dependency sets.

| Axioms | All public theorems | K1.Gpd | K1.Gpd.Univ |
| --- | ---: | ---: | ---: |
| None | 31 | 28 | 5 |
| `Quot.sound` | 17 | 17 | 5 |
| `propext` | 3 | 0 | 0 |
| `propext`, `Quot.sound` | 78 | 15 | 4 |
| `propext`, `Classical.choice`, `Quot.sound` | 46 | 0 | 0 |

The groupoid column includes the universe results. The five comprehension
laws use no axioms. The six sum laws, `Pi_subst` and `lam_subst` use only
`Quot.sound`. The four other product laws, contextual identity and contextual
BZ2 results use `propext` and `Quot.sound`.

| Namespace | Checked public theorems |
| --- | --- |
| K1.Level | `isLeq_iff_eval`, `eq_iff_eval` |
| K1.Level | `eval_add`, `eval_succ`, `eval_max`, `eval_subst` |
| K1.Level | `canonical_add`, `canonical_succ`, `canonical_max`, `canonical_subst`, `subst_bound` |
| K1.Expr | `looseBvars_sound`, `shift_zero`, `shift_closed`, `replace_closed`, `replace_above`, `subst_nil`, `subst_slot`, `subst_closed` |
| K1 | `HasType.invert`, `sort_inv`, `pi_inv`, `sigma_inv`, `id_inv`, `nat_inv`, `j_inv`, `no_fixed_endpoint` |
| K1 | `trivialFn_typed`, `unit_beta`, `natLit_eq_iterSucc`, `unit_functions`, `unit_triangle`, `unit_pairs`, `Check.unit_functions` |
| K1.Conv | `left`, `right`, `refl`, `symm`, `trans`, `equivalence`, `single` |
| K1.Conv | `pi`, `sigma`, `id`, `seq`, `squash`, `succ`, `fst`, `snd`, `pi_eta`, `sigma_eta` |
| K1.Model.ZFSet | 25 set membership, closure, computation and extensionality lemmas |
| K1.Model.ZFSet | `streamSet_mem_ULevel`, `stream_destruct`, `stream_final` |
| K1.Model.ZFSet | `list_nil`, `list_cons`, `listSet_mem_ULevel`, `list_initial` |
| K1.Model.ZFSet | `w_sup`, `wSet_mem_ULevel`, `w_initial` |
| K1 | `Step.substLevel`, `Conv.substLevel`, `HasType.substLevel` |
| K1.Model | `eval_substLevel`, `poly_def_valid`, `SigValid.env` |
| K1.Model | `Conv.erase`, `HasType.erase`, `poly_id`, `Conv.sound`, `HasType.sound`, `consistent` |
| K1.Nominal | `raw_scoped`, `negative_arrow`, `to_empty`, `indirect`, `nested` |
| K1.Nominal | `forbidden_later`, `forbidden_result`, `forbidden_index`, `index_bound` |
| K1.Nominal | `independent`, `list_positive`, `vec_positive`, `only_proj` |
| K1.CheckSound | `infer_sound`, `convert_sound`, `convertAt_sound`, `check_sound` |
| K1.Gpd | `J_refl`, `seq_irrel` |
| K1.Gpd.BZ2 | `J_loop`, `two_paths`, `loop_ne_refl`, `no_K`, `no_UIP`, `no_strict_transport` |
| K1.Gpd.GpdFam | `reindex_id`, `reindex_comp`, `J_refl` |
| K1.Gpd.GpdFam.Hom | `left`, `right`, `assoc`, `map_id`, `map_comp`, `reindex_id`, `reindex_comp` |
| K1.Gpd.BZ2 | `swap`, `gpd_J_loop`, `gpd_no_K`, `gpd_no_UIP` |
| K1.Gpd.GpdFam | `pair_proj`, `pair_var`, `pair_eta`, `pair_subst`, `weaken_subst` |
| K1.Gpd.GpdFam | `depJ_refl`, `Id_subst`, `refl_subst`, `depJ_subst` |
| K1.Gpd.BZ2 | `ctx_J_loop`, `ctx_no_K`, `ctx_no_UIP` |
| K1.Gpd.GpdFam | `Sigma_subst`, `fst_pack`, `snd_pack`, `pack_eta`, `pack_subst`, `projections_subst` |
| K1.Gpd.GpdFam | `Pi_subst`, `unlam_lam`, `app_lam`, `lam_eta`, `lam_subst`, `app_subst` |
| K1.Gpd.Univ | `decode_classify`, `classify_subst`, `classify_decode` |
| K1.Gpd.Univ | `decode_Sigma`, `decode_Pi`, `decode_Id`, `decode_Empty`, `decode_Triv`, `decode_Nat`, `decode_BZ2` |
| K1.Gpd.Univ | `swap_ne_id`, `depJ_loop`, `no_K`, `no_UIP` |

## Groupoid fragment

`K1.Gpd` checks the based identity rules for small groupoids with set-valued
functors as dependent families. The discrete identity fibre at y consists of
arrows from a to y. Equality between parallel arrows is Lean equality.
The groupoid `based a` extends the context by both y and the path p.
Its canonical arrow from `base a` to (y, p) lies over p. Transport along
that arrow gives `J M c : Section M`, including naturality. The beta law
uses the family's identity law. Arbitrary Lean predicates on loops need
not define such motives.

With `{G : Groupoid}` and `{a : G.Obj}`, the general theorems are

```lean
theorem J_refl (M : Family (based (G := G) a)) (c : M.fibre (base a)) :
    (J M c).val (base a) = c
theorem seq_irrel {x y : G.Obj} (p q : SEq G x y) : p = q
```

In `K1.Gpd.BZ2`, B has one object b and Boolean arrows composed by XOR.
Strict equality is mere connectedness (`Nonempty` of the arrow type).
A natural strict transporter applied to refl in the paths family would
select a path invariant under postcomposition by loop, which swaps the
two choices. These are the exact statements in that namespace.

```lean
theorem J_loop :
    (J (a := b) (weaken (paths b) (paths b)) refl).val ⟨b, loop⟩ = loop
theorem two_paths (p : B.Id b b) : p = refl ∨ p = loop
theorem loop_ne_refl : loop ≠ refl
theorem no_K : ¬ (∀ p : B.Id b b, p = refl)
theorem no_UIP : ¬ (∀ p q : B.Id b b, p = q)
theorem no_strict_transport :
    ¬ ∃ f : ∀ y, SEq B b y → B.Id b y,
      ∀ {y z} (q : B.Id y z) (e : SEq B b y) (e' : SEq B b z),
        B.trans (f y e) q = f z e'
```

### Groupoid-valued families

A `GpdFam G` assigns a small groupoid to each object. Transport along a base
arrow is a functor. The laws `map_id` and `map_comp` compare entire functors.
Composition is in traversal order. Strict natural transformations (`Hom`)
form the arrows between families. Precomposition acts contravariantly on
both families and arrows, with all the following laws holding by reduction.

```lean
variable {G H L : Groupoid} {a : G.Obj}
namespace GpdFam
theorem reindex_id (A : GpdFam G) : A.reindex (Functor.id G) = A
theorem reindex_comp (A : GpdFam L) (F : G ⥤ H) (D : H ⥤ L) :
    A.reindex (F.comp D) = (A.reindex D).reindex F

namespace Hom
variable {A B C E : GpdFam G}
theorem left (f : Hom A B) : (id A).comp f = f
theorem right (f : Hom A B) : f.comp (id B) = f
theorem assoc (f : Hom A B) (g : Hom B C) (h : Hom C E) :
    (f.comp g).comp h = f.comp (g.comp h)
theorem map_id (A : GpdFam G) (F : H ⥤ G) :
    (id A).reindex F = id (A.reindex F)
theorem map_comp (f : Hom A B) (g : Hom B C) (F : H ⥤ G) :
    (f.comp g).reindex F = (f.reindex F).comp (g.reindex F)
theorem reindex_id (f : Hom A B) : f.reindex (Functor.id G) = f
theorem reindex_comp (f : Hom A B) (F : H ⥤ G) (D : L ⥤ H) :
    f.reindex (D.comp F) = (f.reindex F).reindex D
end Hom
end GpdFam
```

A pathover from u to v along p is an arrow from the transport of u to v
in the target fibre. `overComp` first aligns the source using `map_comp`,
then transports the first arrow and composes with the second. A section
chooses pathovers respecting `overId` and `overComp`. `Section.reindex`
pulls back this data. The groupoid `GpdFam.pi` has these sections as objects
and pointwise arrows satisfying the naturality squares as morphisms.
For example, `BZ2.diagonal` over the constant B family sends loop to loop.

`GpdFam.J` allows any such family over the based path context. It transports
c along the radial arrow and derives coherent pathovers from strict
naturality. The `Family.toGpd` lift uses discrete groupoids with
arrows `PLift (x = y)`. In particular `BZ2.P` is `(paths b).toGpd`.
Here the negative statements rule out even mere existence of fibre arrows.

```lean
namespace GpdFam
theorem J_refl (M : GpdFam (based (G := G) a)) (c : (M.fibre (base a)).Obj) :
    (J M c).val (base a) = c
end GpdFam

namespace BZ2
theorem swap :
    (P.transport loop).obj refl = loop ∧ (P.transport loop).obj loop = refl
theorem gpd_J_loop :
    (GpdFam.J (a := b) (P.reindex (projection (paths b))) refl).val ⟨b, loop⟩ = loop
theorem gpd_no_K : ¬ (∀ p : (P.fibre b).Obj, Nonempty ((P.fibre b).Id p refl))
theorem gpd_no_UIP :
    ¬ (∀ p q : (P.fibre b).Obj, Nonempty ((P.fibre b).Id p q))
end BZ2
```

### Comprehension and dependent elimination

The next 24 theorems bring the groupoid module to 46 public theorems.
In `GpdFam`, `A.ext` has objects (γ, u) and arrows (p, i), where i is
a pathover along p. The projection forgets the second component. The
generic term `A.var` retains it. Pairing with the identity substitution
gives `A.diag a`, and `A.lift F` substitutes under the last binder.

```lean
namespace GpdFam
variable {G H L : Groupoid} (A : GpdFam G)
theorem pair_proj (F : H ⥤ G) (a : (A.reindex F).Section) :
    (A.pair F a).comp A.proj = F
theorem pair_var (F : H ⥤ G) (a : (A.reindex F).Section) :
    A.var.reindex (A.pair F a) = a
theorem pair_eta (D : H ⥤ A.ext) :
    A.pair (D.comp A.proj) (A.var.reindex D) = D
theorem pair_subst (F : H ⥤ G) (a : (A.reindex F).Section) (D : L ⥤ H) :
    D.comp (A.pair F a) = A.pair (D.comp F) (a.reindex D)
theorem weaken_subst (B : GpdFam G) (a : A.Section) :
    (B.reindex A.proj).reindex (A.diag a) = B
```

For any section a, `A.Id a` over Γ.A has the discrete groupoid of arrows
from a(γ) to the new endpoint. For two free endpoints use a = A.var in
the weakened family. Transport moves both endpoints by conjugation.
The context `(A.Id a).ext` binds the endpoint and the path together.
The natural arrow `ray` goes from the reflexivity case to each such pair.
Transporting an arbitrary section along it gives `depJ`. Computation and
substitution compare whole sections, including their chosen arrows.

```lean
variable (a : A.Section)
theorem depJ_refl (M : GpdFam (A.Id a).ext) (c : (M.reindex (A.introId a)).Section) :
    (A.depJ a M c).reindex (A.introId a) = c
theorem Id_subst (F : H ⥤ G) :
    (A.Id a).reindex (A.lift F) = (A.reindex F).Id (a.reindex F)
theorem refl_subst (F : H ⥤ G) :
    (A.refl a).reindex F = (A.reindex F).refl (a.reindex F)
theorem depJ_subst (M : GpdFam (A.Id a).ext) (c : (M.reindex (A.introId a)).Section)
    (F : H ⥤ G) :
    (A.depJ a M c).reindex (A.liftId a F) =
      (A.reindex F).depJ (a.reindex F) (M.reindex (A.liftId a F)) (c.reindex F)
end GpdFam
```

In `BZ2`, `loops` pulls the identity family of the diagonal section back
to equal endpoints. The motive of `recover` is the identity family weakened
over the path binder. Evaluating this instance of `depJ` at `loopPoint`
recovers the nonidentity Boolean arrow by computation. Even mere existence
of an arrow from this result to the reflexivity case is impossible.

```lean
namespace BZ2
theorem ctx_J_loop : recover.val loopPoint = loop
theorem ctx_no_K : ¬ (∀ p : (loops.fibre b).Obj,
    Nonempty ((loops.fibre b).Id p (recover.val ((constantB.introId diagonal).obj b))))
theorem ctx_no_UIP : ¬ (∀ p q : (loops.fibre b).Obj,
    Nonempty ((loops.fibre b).Id p q))
end BZ2
```

### Dependent sums and products

For B over Γ.A, restrict B along the inclusion of each fibre of A.
`SigmaTy` takes the extension of that restriction. Transport uses the
lift of a base arrow with identity fibre component. Factoring the
diagonal through this lift gives pairing and the dependent projection.

```lean
namespace GpdFam
variable {G H : Groupoid} (A : GpdFam G) (B : GpdFam A.ext)
theorem Sigma_subst (F : H ⥤ G) :
    (A.SigmaTy B).reindex F = (A.reindex F).SigmaTy (B.reindex (A.lift F))
variable (a : A.Section)
theorem fst_pack (b : (B.reindex (A.diag a)).Section) :
    A.fst B (A.pack B a b) = a
theorem snd_pack (b : (B.reindex (A.diag a)).Section) :
    A.snd B (A.pack B a b) = b
variable (s : (A.SigmaTy B).Section)
theorem pack_eta : A.pack B (A.fst B s) (A.snd B s) = s
end GpdFam
```

`PiTy` takes the section groupoid `pi` of the restriction. Transport
precomposes with inverse transport in A and then transports in the
codomain. To evaluate on an arrow, factor it into a vertical arrow
and a lift with prescribed target. The modification square makes this
factorization compatible with composition. Evaluation at the generic
variable (`unlam`) and abstraction are inverse on sections.

The equalities of substituted families are propositional. Heterogeneous
equality (`HEq`) compares terms across those equalities. In the last two
rules t is the reindexed section transported along the corresponding family
equality. Equality induction supplies e for this choice.

```lean
namespace GpdFam
variable {G H : Groupoid} (A : GpdFam G) (T : GpdFam A.ext)
variable (b : T.Section) (s : (A.PiTy T).Section)
theorem Pi_subst (F : H ⥤ G) :
    (A.PiTy T).reindex F = (A.reindex F).PiTy (T.reindex (A.lift F))
theorem unlam_lam : A.unlam T (A.lam T b) = b
theorem app_lam (a : A.Section) :
    A.app T (A.lam T b) a = b.reindex (A.diag a)
theorem lam_eta : A.lam T (A.unlam T s) = s
theorem lam_subst (F : H ⥤ G) :
    HEq ((A.lam T b).reindex F)
      ((A.reindex F).lam (T.reindex (A.lift F)) (b.reindex (A.lift F)))
theorem pack_subst (a : A.Section) (c : (T.reindex (A.diag a)).Section) (F : H ⥤ G) :
    HEq ((A.pack T a c).reindex F)
      ((A.reindex F).pack (T.reindex (A.lift F)) (a.reindex F) (c.reindex F))
theorem app_subst (a : A.Section) (F : H ⥤ G)
    (t : ((A.reindex F).PiTy (T.reindex (A.lift F))).Section) (e : HEq (s.reindex F) t) :
    (A.app T s a).reindex F =
      (A.reindex F).app (T.reindex (A.lift F)) t (a.reindex F)
theorem projections_subst (r : (A.SigmaTy T).Section) (F : H ⥤ G)
    (t : ((A.reindex F).SigmaTy (T.reindex (A.lift F))).Section) (e : HEq (r.reindex F) t) :
    (A.fst T r).reindex F = (A.reindex F).fst (T.reindex (A.lift F)) t ∧
    HEq ((A.snd T r).reindex F) ((A.reindex F).snd (T.reindex (A.lift F)) t)
end GpdFam
```

### A universe of small groupoids

The 14 results in `K1.Gpd.Univ` bring the module to 60 public theorems.
`U : Groupoid.{1}` has all `Groupoid.{0}` as objects. Its arrows are strict
isomorphisms with specified inverse functors. `El : GpdFam.{1,0} U` takes
the groupoid itself as fibre and transports by the forward functor.
`decode c` abbreviates `El.reindex c`. Classification uses transport along
the reverse path for the inverse. Decoding a classified family is definitional.
The opposite round trip and stability under substitution use equality of
functors, since the forward map determines its inverse.

For a code c over G, the second code d lives over the extended context.
The sum and product codes classify the corresponding dependent families.
The identity code fixes a source section a and varies the endpoint over
the extension. All three decoding laws hold by `rfl` for entire families,
including transport. The three discrete base codes give formation only.

`BZ2.loop` lives **inside** `El.fibre codeBZ2`. An automorphism of the
one-object BZ₂ must fix the identity and hence the only other arrow.
The nonidentity universe loop instead acts on the discrete two-element
path fibre `P.fibre b`, exchanging refl and loop. The constant code
`bz : B ⥤ U` decodes to `constantB`. Its diagonal gives the endpoint for
`decodedLoops`, and `recoverLoop` applies `depJ` to the weakened identity
family. Evaluating it at `loopPoint` witnesses the failure of K and UIP.

```lean
namespace K1.Gpd.Univ
universe u
variable {G : Groupoid.{u}}
theorem decode_classify (A : GpdFam.{u,0} G) : decode (classify A) = A
theorem classify_subst (A : GpdFam.{u,0} G) {H : Groupoid} (F : H ⥤ G) :
    classify (A.reindex F) = F.comp (classify A)
theorem classify_decode (c : G ⥤ U) : classify (decode c) = c
variable (c : G ⥤ U) (d : (decode c).ext ⥤ U) (a : (decode c).Section)
theorem decode_Sigma : decode (codeSigma c d) = (decode c).SigmaTy (decode d)
theorem decode_Pi : decode (codePi c d) = (decode c).PiTy (decode d)
theorem decode_Id : decode (codeId c a) = (decode c).Id a
theorem decode_Empty : El.fibre codeEmpty = discrete Empty
theorem decode_Triv : El.fibre codeTriv = discrete Unit
theorem decode_Nat : El.fibre codeNat = discrete Nat
theorem decode_BZ2 : El.fibre codeBZ2 = BZ2.B
open BZ2
theorem swap_ne_id : (classify P).map loop ≠ U.refl ((classify P).obj b)
theorem depJ_loop : recoverLoop.val loopPoint = loop
theorem no_K : ¬ (∀ p : (decodedLoops.fibre b).Obj,
    Nonempty ((decodedLoops.fibre b).Id p refl))
theorem no_UIP : ¬ (∀ p q : (decodedLoops.fibre b).Obj,
    Nonempty ((decodedLoops.fibre b).Id p q))
end K1.Gpd.Univ
```

### Remaining work on independence

The counterexample is semantic. This universe sits one level above its decoded
groupoids and does not contain itself. Full K1 independence still needs the
universe hierarchy and its level rules, interpretations of base eliminators,
the remaining type formers and globals, and a
translation of contexts, substitutions and terms. Prove soundness of
typing, conversion and computation for that translation. In particular,
connect the syntactic J telescope and its substitution rules to `depJ`,
and show that a syntactic K or UIP term would supply the refuted fibre
arrows. See the [groupoid argument](../../docs/kernel/no-uip-model.md).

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
types and transparent bodies at checked arity. Executable signature validation, sharing,
Rust's sorted scan, radix table, machine bounds and fuel remain open.
See the [K1 proof plan](../../docs/kernel/k1-metatheory.md).

## Bounded consistency

`K1.Model.consistent ok l e` proves `¬ K1.Model.HasType v d [] e (.Empty l)`
given `ok : SigValid v n d γ`. Here `v : Nat → Nat` interprets level parameters
and `γ : Nat → List Level → ZFSet.{4}` interprets global instances. Both
typing and conversion use the same tables throughout a derivation.
The sort rule requires `u.eval v ≤ 2` so its successor fits in U₃.
Universe lookups use `min (u.eval v) 3`, which preserves max.
The bound applies throughout, including conversion and declaration premises.

### Global declarations

`SigValid` starts with an empty table and a fixed number of ambient level
parameters. The `SigValid.add` rule checks slot `n` against the
first `n` slots. For **every** list of valid levels of the declared arity,
the instantiated type must be closed, refer only to older slots
(`Nominal.Raw`) and have a sort in the bounded judgment. The `Entry`
evidence for that instance determines the interpretation.

* An axiom requires a semantic inhabitant of the interpreted type. An
  axiom of Empty cannot pass this check.
* A transparent definition requires a closed term of the declared type
  in the old prefix. Its denotation supplies the value and δ exposes the term.
* An opaque theorem has the same typing and scope requirements. Its proof
  supplies the value and lookup exposes no body.

`SigValid.env` proves membership and agreement with any exposed body in
every local environment. The induction allows arbitrary future globals
that agree on the prefix. Closedness makes the choice of local environment
irrelevant. `Direct.const` and `Step.delta` use the original `InstanceOf`
check. The examples in `Model.lean` install all three kinds at arity one
and derive a typed δ path after a further extension.

### Schematic transparent definitions

`eval_substLevel` holds for every expression, environment and total level
substitution σ. Evaluating the substituted syntax amounts to interpreting
parameter i by `(σ i).eval v` and looking up each global at
`ls.map (·.subst σ)`. Keeping the same global table on unmodified argument
lists would fail for arbitrary syntax-indexed values.

`SigValid.of_schematic` installs a transparent definition after any valid
prefix. One `Scheme k ty e` proves that both expressions are closed with
k level parameters and no globals, and gives formation and typing proofs
for arbitrary numeric valuations in the empty global signature. No typing
proof over lists of actual level expressions is required. `instantiate`
uses zero-based arguments with zero for missing slots. `poly_def_valid`
proves semantic formation at a rank ≤ 3, membership and δ agreement for
every list, even across different environments. Lookup still checks arity
and validity. The Unit example installs all instances with one proof.

The valuation quantifier retains the bounded sort rule. For example,
`poly_id` requires a small level and cannot by itself supply this scheme.
Semantic schemes referencing earlier globals, schematic axioms and opaque
proofs, and validation of Rust tables remain open. The per-instance rule
remains available.

### Syntactic level substitution

In `Model.lean`, `K1.LevelSubst D E σ` requires every value of the total
assignment σ to be valid in E. For each legal instance in D, the mapped
level list must give a legal instance in E at the same index. Type lookup
must commute with substitution and any transparent body must map to the
substituted body. When D has no arities these lookup premises are vacuous.
`Level.subst_bound` bounds parameter indices in substituted levels.

Under these hypotheses `Step.substLevel`, `Conv.substLevel` and
`HasType.substLevel` transport the unrestricted K1 judgments from D to E,
mapping every context entry, term and type by `Expr.substLevel σ`.
This covers β and δ, the J telescope and all conversion edges. It gives
no preservation claim for the valuation-bounded `K1.Model` judgments.
Deriving the lookup laws for concrete global tables remains separate.

### Local rules and interpretation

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

### Finite lists

`listSet A` collects finite lists of representatives of elements of A.
`list_nil` and `list_cons` type the empty set and ordered pair constructors.
`listSet_mem_ULevel` preserves each supported rank, including rank zero.
For any set family B, base z in B(nil) and step s taking a head, tail and
recursive result to the corresponding cons fiber, `list_initial` gives a
unique graph f in `piSet (listSet A) B`. Its `IsListRec` equations are

* `appSet f emptySet = z`
* `appSet f (pairSet a t) = s a t (appSet f t)` for a in A and t in `listSet A`.

Constant B and a step ignoring t give initiality for 1 + A × X. The step
and family are Lean functions on sets. The result does not interpret
general inductive blocks or connect `Nominal.list_positive` to a generated
recursor, typing rule or syntactic ι step.

### Well-founded trees

`wSet A B` collects encodings of well-founded trees for Σ a : A, (B a → X).
Each node is `pairSet a f` with f a graph from B(a) to trees (`w_sup`).
Small representatives allow empty and infinitely branching arities.
`wSet_mem_ULevel` proves closure when A and each B(a) for a in A belong
to the same supported universe, including level zero.

In `ZFSet.{4}`, `w_initial` gives a unique graph r in `piSet (wSet A B) C`
for any family C and step s taking a, f and a graph of results in
C(f(b)) to an element of C(pairSet a f). For each typed node, `IsWRec`
requires the equation

```lean
appSet r (pairSet a f) = s a f (lamSet (B a) fun b => appSet r (appSet f b))
```

Constant C and a step ignoring f give ordinary initiality. B, C and s
are Lean functions on sets. Indexed and mutual inductives, translation
from nominal declarations and syntactic W rules remain open.

### Streams

The separate stream section of `K1.Sets` models streams over A as graphs
from the natural numbers to A. It proves closure at each supported rank,
typed head and tail, and a unique unfold satisfying both observation
equations for any Lean state type and transition with outputs in A.
Connecting this finality result to nominal checking, syntax and projection
reduction remains open.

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
