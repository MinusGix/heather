import K1.GpdRawUnivConv

namespace K1.GpdRaw

open Gpd Raw Gpd.Interp.Test Gpd.Interp.Test.Spine

namespace Space

variable {A : Space.{0}} {x y : A.Point} {T : Expr} {n : Nat} {R : Tree}

/-- The actual identity tree at the moving endpoint. Its root can be
empty when the two representatives are unrelated. -/
def pathTree (R : Tree) (x y : A.Point) : Tree :=
  leaf fun p q => R [] x.raw y.raw ∧ Based (R []) x.raw p ∧ Based (R []) x.raw q

private theorem pathStable (d : Decodes n T R) (r : ∀ i, R [] = A.rel i)
    (x : A.Point) {y z : A.Point} (p : A.realized.Id y z) :
    pathTree R x y = pathTree R x z := by
  have h : R [] y.raw z.raw := by rw [r y.obj]; exact p.property
  have s := stable d
  have e : R [] x.raw y.raw = R [] x.raw z.raw :=
    propext ⟨fun b => s.trans b h,fun b => s.trans b (s.symm h)⟩
  unfold pathTree
  rw [e]

def pathDisplay (d : Decodes n T R) (r : ∀ i, R [] = A.rel i)
    (x : A.Point) : Display A.realized where
  fam := (Gpd.paths (G := A.realized) x).toGpd
  rel y _ := pathTree R x y []
  per y _ := stable (Code.id (x := x.raw) (y := y.raw) d)
  along p _ := congrFun (pathStable d r x p) []

/-- Classify paths using the raw identity expression itself. -/
def pathCode (d : Decodes n T R) (r : ∀ i, R [] = A.rel i) (x : A.Point) :
    A.realized ⥤ (universeIso.{0} n).realized :=
  realizeCodes ((pathDisplay d r x).classify (pathTree R x) (fun p => pathStable d r x p))
    (fun y => .Id T x.raw y.raw) (fun _ => .id d)

theorem pathCode_transport (d : Decodes n T R) (r : ∀ i, R [] = A.rel i)
    (p : A.realized.Id x y) :
    ((pathCode d r x).map p).val.val.hom.obj (A.realized.refl x) = p :=
  A.realized.left p

theorem pathCode_faithful (d : Decodes n T R) (r : ∀ i, R [] = A.rel i)
    {p q : A.realized.Id x y} (h : (pathCode d r x).map p = (pathCode d r x).map q) :
    p = q := by
  calc
    p = _ := (pathCode_transport d r p).symm
    _ = q := by rw [h]; exact pathCode_transport d r q

end Space

/-- Test the action of arbitrary realized code families at a free
type. The rank is that of the assigned code. -/
def TransportSound : Prop :=
  ∀ {G σ i a b p q f n} {c : (Space.universeAt.{0} n).Point}
    {x y : c.obj.2.Point} {u v : (c.obj.2.ident x y).Point},
    K1.Context bare G → Assigned G σ → σ[i]? = some (.code n c) →
    Value σ a c.obj.2 x → Value σ b c.obj.2 y →
    Value σ p (c.obj.2.ident x y) u → Value σ q (c.obj.2.ident x y) v →
    Direct bare G f (.Id (.Id (.Var i) a b) p q) → Elimination f →
    ∀ C : c.obj.2.realized ⥤ (Space.universeIso.{0} n).realized, C.map u.obj = C.map v.obj

theorem parallel_iff_transport : ParallelSound ↔ TransportSound := by
  constructor
  · intro h G σ i a b p q f n c x y u v wf ctx e l r s t g z C
    exact congrArg C.map (Subtype.ext (h wf ctx (.var e) l r s t g z))
  · intro h G σ i a b p q f A x y u v wf ctx d l r s t g z
    cases d with
    | @var _ n c e =>
      have rel : ∀ i, c.obj.1 [] = c.obj.2.rel i := code_rel ctx e
      exact congrArg Subtype.val (Space.pathCode_faithful c.valid.1 rel
        (h wf ctx e l r s t g z (Space.pathCode c.valid.1 rel x)))

/-- A single probe suffices at every rank. Give the paths out of x
the indiscriminate Unit relation, keeping the entire transport action. -/
def probe {A : Space.{0}} (x : A.Point) :
    A.realized ⥤ (Space.universeIso.{0} 0).realized :=
  let P : Space.Display A.realized := {
    fam := (Gpd.paths (G := A.realized) x).toGpd
    rel := fun _ _ _ _ => True
    per := fun _ _ => ⟨fun _ => trivial,fun _ _ => trivial,fun _ => Iff.rfl⟩
    along := fun _ _ => rfl }
  Space.realizeCodes (P.classify (fun _ => leaf (fun _ _ => True)) (fun _ => rfl))
    (fun _ => .Unit .zero) (fun _ => .unit)

theorem probe_refl {A : Space.{0}} {x y : A.Point} (p : A.realized.Id x y) :
    ((probe x).map p).val.val.hom.obj (A.realized.refl x) = p :=
  A.realized.left p

/-- Test only the image of reflexivity in one fixed rank-zero family. -/
def ProbeSound : Prop :=
  ∀ {G σ i a b p q f} {A : Space.{0}} {x y : A.Point} {u v : (A.ident x y).Point},
    K1.Context bare G → Assigned G σ →
    Domain σ (.Var i) A → Value σ a A x → Value σ b A y →
    Value σ p (A.ident x y) u → Value σ q (A.ident x y) v →
    Direct bare G f (.Id (.Id (.Var i) a b) p q) → Elimination f →
    ((probe x).map u.obj).val.val.hom.obj (A.realized.refl x) =
      ((probe x).map v.obj).val.val.hom.obj (A.realized.refl x)

theorem transport_iff_probe : TransportSound ↔ ProbeSound := by
  constructor
  · intro h G σ i a b p q f A x y u v wf ctx d l r s t g z
    cases d with
    | @var _ n c e =>
      have eq := h wf ctx e l r s t g z ((probe x).comp (Space.raiseRank (Nat.zero_le n)))
      exact congrArg (fun k => k.val.val.hom.obj (c.obj.2.realized.refl x)) eq
  · intro h G σ i a b p q f n c x y u v wf ctx e l r s t g z C
    have eq := h wf ctx (.var e) l r s t g z
    rw [probe_refl,probe_refl] at eq
    exact congrArg C.map eq

theorem exclude_both_of_transportSound {D : Signature} [Bare D] (law : TransportSound)
    (ng : ∀ i, D.arity i = none) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) :=
  exclude_both_of_arrowSound
    (arrowSound_iff_parallel.mpr (parallel_iff_transport.mpr law)) ng

end K1.GpdRaw

namespace K1.GpdRaw

open Gpd Raw Space Gpd.Interp.Test Gpd.Interp.Test.Spine

universe u v w
variable {G : Groupoid.{u}} {X Y Z : Display.{u,v} G}

/-- A strict change of family. Both directions act on arrows, and
the computational relation is unchanged on the nose. -/
structure Comparison (X Y : Display.{u,v} G) where
  toMap : X.fam.Hom Y.fam
  fromMap : Y.fam.Hom X.fam
  left : toMap.comp fromMap = GpdFam.Hom.id _
  right : fromMap.comp toMap = GpdFam.Hom.id _
  rel : ∀ x i, X.rel x i = Y.rel x ((toMap.app x).obj i)

namespace Comparison

def refl (X : Display G) : Comparison X X :=
  ⟨.id _,.id _,rfl,rfl,fun _ _ => rfl⟩

def symm (e : Comparison X Y) : Comparison Y X where
  toMap := e.fromMap
  fromMap := e.toMap
  left := e.right
  right := e.left
  rel x i := by
    rw [e.rel]
    exact congrArg (Y.rel x) (congrArg (fun h => (h.app x).obj i) e.right).symm

def trans (e : Comparison X Y) (d : Comparison Y Z) : Comparison X Z where
  toMap := e.toMap.comp d.toMap
  fromMap := d.fromMap.comp e.fromMap
  left := by
    rw [GpdFam.Hom.assoc, ← GpdFam.Hom.assoc d.toMap, d.left]
    exact e.left
  right := by
    rw [GpdFam.Hom.assoc, ← GpdFam.Hom.assoc e.fromMap, e.right]
    exact d.right
  rel x i := (e.rel x i).trans (d.rel x _)

private def ofEq (h : X = Y) : Comparison X Y := h ▸ refl X

private theorem ofEq_trans (d : X = Y) (e : Y = Z) :
    (ofEq d).trans (ofEq e) = ofEq (d.trans e) := by
  cases d
  cases e
  rfl

def subst (e : Comparison X Y) {H : Groupoid.{w}} (F : H ⥤ G) :
    Comparison (X.subst F) (Y.subst F) where
  toMap := e.toMap.reindex F
  fromMap := e.fromMap.reindex F
  left := congrArg (fun h => h.reindex F) e.left
  right := congrArg (fun h => h.reindex F) e.right
  rel x := e.rel (F.obj x)

def push (e : Comparison X Y) (s : X.Term) : Y.Term where
  sec := e.toMap.push s.sec
  raw := s.raw
  resp := fun {x _} p => by
    change Y.rel x ((e.toMap.app x).obj _) _ _
    rw [← e.rel]
    exact s.resp p

variable {A : GpdFam.{u,0} G} {a : A.Section}
  {M N : Display.{u,v} (A.Id a).ext}

/-- The comparison of the reflexivity branches determines a comparison
of the full motives. No equality of the two fibre assignments is required. -/
def extend (e : Comparison (M.subst (A.introId a)) (N.subst (A.introId a))) :
    Comparison M N where
  toMap := A.extendComparison a M.fam N.fam e.toMap
  fromMap := A.extendComparison a N.fam M.fam e.fromMap
  left := A.comparison_inverse a M.fam N.fam _ _ e.left
  right := A.comparison_inverse a N.fam M.fam _ _ e.right
  rel t i := by
    let r := (A.Id a).ext.symm (A.ray a t)
    let j := (M.fam.transport r).obj i
    let k := (e.toMap.app t.1.1).obj j
    exact (M.along r ((M.fam.fibre _).refl j)).trans
      ((e.rel t.1.1 j).trans (N.along (A.ray a t) ((N.fam.fibre _).refl _ :
        (N.fam.fibre t).Id ((N.fam.transport (A.ray a t)).obj k) _)))

private theorem extend_comp {L : Display.{u,v} (A.Id a).ext}
    (e : Comparison (M.subst (A.introId a)) (N.subst (A.introId a)))
    (d : Comparison (N.subst (A.introId a)) (L.subst (A.introId a))) :
    ((extend (M := M) (N := N) e).trans (extend (M := N) (N := L) d)).toMap =
      (extend (M := M) (N := L) (e.trans d)).toMap := by
  let h := (A.extendComparison a M.fam N.fam e.toMap).comp
    (A.extendComparison a N.fam L.fam d.toMap)
  have r : h.reindex (A.introId a) = e.toMap.comp d.toMap := by
    unfold h
    rw [GpdFam.Hom.map_comp, A.comparison_refl, A.comparison_refl]
  exact (A.comparison_unique a M.fam L.fam h).symm.trans
    (congrArg (A.extendComparison a M.fam L.fam) r)

theorem extend_trans {L : Display.{u,v} (A.Id a).ext}
    (e : Comparison (M.subst (A.introId a)) (N.subst (A.introId a)))
    (d : Comparison (N.subst (A.introId a)) (L.subst (A.introId a))) :
    (extend (M := M) (N := N) e).trans (extend (M := N) (N := L) d) =
      extend (M := M) (N := L) (e.trans d) := by
  have ext {X Y : Display.{u,v} (A.Id a).ext} {f g : Comparison X Y}
      (h : f.toMap = g.toMap) (k : f.fromMap = g.fromMap) : f = g := by
    cases f
    cases g
    congr
  exact ext (extend_comp (M := M) (N := N) (L := L) e d)
    (extend_comp (M := L) (N := N) (L := M) d.symm e.symm)

theorem extend_depJ (e : Comparison (M.subst (A.introId a)) (N.subst (A.introId a)))
    (c : (M.subst (A.introId a)).Term) :
    (extend (M := M) (N := N) e).toMap.push (A.depJ a M.fam c.sec) =
      A.depJ a N.fam (e.push c).sec := by
  rw [A.depJ_natural]
  change A.depJ a N.fam (((A.extendComparison a M.fam N.fam e.toMap).reindex
    (A.introId a)).push c.sec) = _
  rw [A.comparison_refl]
  rfl

end Comparison

/-- Raw conversion supplies the PER part of an independently constructed
semantic isomorphism, including for families with different fibres. -/
def Frame.compare {Γ : Ctx} (ρ : Frame Γ G) {T U : Expr} {l : Level}
    (t : HasType bare Γ T (.Sort l)) (s : HasType bare Γ U (.Sort l))
    (c : Conv bare Γ (.Sort l) T U) {A B : GpdFam.{u,v} G}
    (h : A.Hom B) (k : B.Hom A) (d : h.comp k = .id _) (e : k.comp h = .id _) :
    Comparison (ρ.decorate t A) (ρ.decorate s B) :=
  ⟨h,k,d,e,fun x _ => congrFun (ρ.agree c (G.refl x)) []⟩

/-- Only the reflexivity restrictions of the two semantic families
need agree strictly. The raw trees agree by conversion. -/
def Frame.compareJ {Γ : Ctx} {A : GpdFam.{u,0} G} {a : A.Section}
    (ρ : Frame Γ (A.Id a).ext) {T U : Expr} {l : Level}
    (t : HasType bare Γ T (.Sort l)) (s : HasType bare Γ U (.Sort l))
    (c : Conv bare Γ (.Sort l) T U) {M N : GpdFam.{u,v} (A.Id a).ext}
    (h : M.reindex (A.introId a) = N.reindex (A.introId a)) :
    Comparison (ρ.decorate t M) (ρ.decorate s N) := by
  apply Comparison.extend
  have e : (ρ.decorate t M).subst (A.introId a) = (ρ.decorate s N).subst (A.introId a) := by
    rw [ρ.convert t s c M]
    change (ρ.subst (A.introId a)).decorate s (M.reindex (A.introId a)) = _
    rw [h]
    rfl
  exact Comparison.ofEq e

/-- Change the motive of an actual elimination. The result preserves
the section, its chosen naturality arrows, and the raw J expression. -/
theorem Comparison.elimJ {D : Display.{u,0} G} (a b : D.Term)
    {M N : Display.{u,v} (D.fam.Id a.sec).ext}
    (e : Comparison (M.subst (D.fam.introId a.sec)) (N.subst (D.fam.introId a.sec)))
    (c : (M.subst (D.fam.introId a.sec)).Term) (p : (Display.idTy a b).Term)
    (m : G.Obj → Expr) :
    ((e.extend (M := M) (N := N)).subst (Display.atPath a b p)).push
        (Display.elimJ a b M c p m) =
      Display.elimJ a b N (e.push c) p m := by
  have h := congrArg (fun s => GpdFam.Section.reindex s (Display.atPath a b p))
    (e.extend_depJ (M := M) (N := N) c)
  unfold Comparison.push Display.elimJ
  congr 1

open BZ2

/-- Even reflexive conversion and identical semantic fibres do not
justify an arbitrary choice of transport. A constant action cannot be
isomorphic over B to the swap action on its two paths. -/
theorem Frame.transport_obstruction {Γ : Ctx} (ρ : Frame Γ B) {T : Expr} {l : Level}
    (t : HasType bare Γ T (.Sort l)) :
    let C := GpdFam.constFam B (P.fibre b)
    (∀ x, P.fibre x = C.fibre x) ∧ Conv bare Γ (.Sort l) T T ∧
      ¬ Nonempty (Comparison (ρ.decorate t P) (ρ.decorate t C)) := by
  refine ⟨fun _ => rfl,.nil t,?_⟩
  rintro ⟨e⟩
  have h : (e.toMap.app b).obj loop = (e.toMap.app b).obj BZ2.refl :=
    congrArg (fun f => f.obj BZ2.refl) (e.toMap.natural loop)
  have inv (i : B.Id b b) : (e.fromMap.app b).obj ((e.toMap.app b).obj i) = i :=
    congrArg (fun f => (f.app b).obj i) e.left
  exact loop_ne_refl ((inv loop).symm.trans
    ((congrArg (e.fromMap.app b).obj h).trans (inv _)))

namespace Frame

variable {Γ : Ctx} {A : GpdFam.{u,0} G} {a : A.Section}
  (ρ : Frame Γ (A.Id a).ext) {l : Level}
  (F : ∀ T, HasType bare Γ T (.Sort l) → GpdFam.{u,v} (A.Id a).ext)
  (step : ∀ {T U} (t : HasType bare Γ T (.Sort l)) (s : HasType bare Γ U (.Sort l)),
    Edge bare Γ (.Sort l) T U →
    (F T t).reindex (A.introId a) = (F U s).reindex (A.introId a))
  {T U f : Expr}

/-- In a path telescope the semantic action of a conversion can be
constructed from edge agreement just on the reflexivity restriction.
Proof irrelevance makes this independent of the chosen conversion path. -/
def convertJ (c : Conv bare Γ (.Sort l) T U) :
    Comparison (ρ.decorate c.left (F T c.left)) (ρ.decorate c.right (F U c.right)) :=
  ρ.compareJ c.left c.right c
    (c.invariant (fun V v => (F V v).reindex (A.introId a)) step)

/-- Acting in two stages agrees with the comparison for the composite,
including the inverse and the action on arrows. -/
theorem convertJ_trans {V : Expr} (c : Conv bare Γ (.Sort l) T U)
    (d : Conv bare Γ (.Sort l) U V) :
    (ρ.convertJ F step c).trans (ρ.convertJ F step d) = ρ.convertJ F step (c.trans d) := by
  unfold convertJ compareJ
  rw [Comparison.extend_trans, Comparison.ofEq_trans]

/-- Interpret the final change of type given a section for the direct
judgment. The same raw representative realizes the converted section. -/
def changeJ (d : Direct bare Γ f T) (c : Conv bare Γ (.Sort l) T U)
    (s : (F T c.left).Section) : (ρ.decorate c.right (F U c.right)).Term :=
  (ρ.convertJ F step c).push (ρ.term c.left _ (.direct d) s)

theorem changeJ_raw (d : Direct bare Γ f T) (c : Conv bare Γ (.Sort l) T U)
    (s : (F T c.left).Section) (x : (A.Id a).ext.Obj) :
    (ρ.changeJ F step d c s).raw x = inst (ρ.env x) f := rfl

end Frame

theorem exclude_both_of_probeSound {D : Signature} [Bare D] (law : ProbeSound)
    (ng : ∀ i, D.arity i = none) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) :=
  exclude_both_of_transportSound (transport_iff_probe.mpr law) ng

end K1.GpdRaw
