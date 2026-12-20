import K1.GpdRawUnivSound
import K1.GpdRawSound

namespace K1.GpdRaw

open Gpd Raw Space Gpd.Interp.Test.Spine

universe u v w

/-- Raw environments varying over a semantic context. Bounds may depend
on the arrow. No global bound on ranks or choice of a decoding is needed. -/
structure Frame (Γ : Ctx) (G : Groupoid.{u}) where
  env : G.Obj → Env
  fits : ∀ {x y}, G.Id x y → ∃ k, Fits k Γ (env x) (env y)

namespace Frame

variable {Γ : Ctx} {G : Groupoid.{u}} {H : Groupoid.{w}} {T U f g : Expr}
  {l : Level} (ρ : Frame Γ G)

def empty (G : Groupoid.{u}) : Frame [] G :=
  ⟨fun _ => Expr.Var,fun _ => ⟨0,.nil⟩⟩

def subst (F : H ⥤ G) : Frame Γ H :=
  ⟨fun x => ρ.env (F.obj x),fun p => ρ.fits (F.map p)⟩

def tree (T : Expr) (x : G.Obj) := decode (inst (ρ.env x) T)

theorem agree (c : Conv bare Γ (.Sort l) T U) {x y} (p : G.Id x y) :
    ρ.tree T x = ρ.tree U y := by
  obtain ⟨_,h⟩ := ρ.fits p
  obtain ⟨_,a,b⟩ := universe_iff.mp ((fundamentalConv c).agree h)
  exact (decode_eq a).trans (decode_eq b).symm

theorem decodes (t : HasType bare Γ T (.Sort l)) (x : G.Obj) :
    Decodes (rank l) (inst (ρ.env x) T) (ρ.tree T x) := by
  obtain ⟨_,h⟩ := ρ.fits (G.refl x)
  obtain ⟨_,a,_⟩ := universe_iff.mp ((fundamental t).type h)
  unfold tree
  rw [decode_eq a]
  exact a

/-- Give every object the computational PER of the raw type. The
semantic family supplies the objects and all actions on paths. -/
def decorate (t : HasType bare Γ T (.Sort l)) (A : GpdFam.{u,v} G) : Display G where
  fam := A
  rel x _ := ρ.tree T x []
  per x _ := stable (ρ.decodes t x)
  along p _ := congrFun (ρ.agree (.nil t) p) []

def code (t : HasType bare Γ T (.Sort l)) (A : GpdFam.{u,v} G) :
    G ⥤ (universeIso.{v} (rank l)).realized :=
  realizeCodes ((ρ.decorate t A).classify (ρ.tree T) (fun p => ρ.agree (.nil t) p))
    (fun x => inst (ρ.env x) T) (ρ.decodes t)

theorem decode_code (t : HasType bare Γ T (.Sort l)) (A : GpdFam.{u,v} G) :
    display ((ρ.code t A).comp (universeIso _).forget) = ρ.decorate t A := rfl

private theorem sameMap {o : H.Obj → G.Obj}
    {a b : ∀ {x y}, H.Id x y → G.Id (o x) (o y)} {i j k m}
    (h : ∀ {x y} (p : H.Id x y), a p = b p) :
    (Gpd.Functor.mk o a i j : H ⥤ G) = Gpd.Functor.mk o b k m := by
  have e : @a = @b := by funext x y p; exact h p
  cases e
  rfl

theorem code_subst (t : HasType bare Γ T (.Sort l)) (A : GpdFam.{u,v} G) (F : H ⥤ G) :
    (ρ.subst F).code t (A.reindex F) = F.comp (ρ.code t A) := by
  apply sameMap
  intro x y p
  exact Subtype.ext (Subtype.ext (Univ.Iso.ext rfl))

theorem convert (t : HasType bare Γ T (.Sort l)) (s : HasType bare Γ U (.Sort l))
    (c : Conv bare Γ (.Sort l) T U) (A : GpdFam.{u,v} G) :
    ρ.decorate t A = ρ.decorate s A := by
  have e : ρ.tree T = ρ.tree U := funext fun x => ρ.agree c (G.refl x)
  unfold decorate
  congr 1
  exact congrArg (fun R : G.Obj → Tree => fun x (_ : (A.fibre x).Obj) => R x []) e

/-- Conversion relates representatives even across different environments. -/
theorem related (c : Conv bare Γ T f g) {x y} (p : G.Id x y) :
    ρ.tree T x [] (inst (ρ.env x) f) (inst (ρ.env y) g) := by
  obtain ⟨k,h⟩ := ρ.fits p
  have r := fundamentalConv c
  obtain ⟨_,a⟩ := r.1 k
  obtain ⟨_,d,e,z⟩ := a h
  unfold tree
  rw [decode_eq d]
  exact (stable d).trans z ((r.2 h.symm.left).get e)

def term (t : HasType bare Γ T (.Sort l)) (A : GpdFam.{u,v} G)
    (h : HasType bare Γ f T) (s : A.Section) : (ρ.decorate t A).Term where
  sec := s
  raw x := inst (ρ.env x) f
  resp p := ρ.related (.nil h) p

def extend (t : HasType bare Γ T (.Sort l)) {A : GpdFam.{u,v} G}
    (s : (ρ.decorate t A).Term) : Frame (T :: Γ) G where
  env x := push (s.raw x) (ρ.env x)
  fits := by
    intro x y p
    obtain ⟨k,h⟩ := ρ.fits p
    have r : At (rank l) (inst (ρ.env x) T) (inst (ρ.env y) T) (s.raw x) (s.raw y) :=
      ⟨_,ρ.decodes t x,by rw [ρ.agree (.nil t) p]; exact ρ.decodes t y,s.resp p⟩
    exact ⟨max k (rank l),.cons (h.lift (Nat.le_max_left _ _)) (r.lift (Nat.le_max_right _ _))⟩

end Frame
end K1.GpdRaw

namespace K1.GpdRaw

open Gpd Raw Space Gpd.Interp.Test.Spine

universe u v w

namespace Space

/-- Raising the raw bound leaves the semantic isomorphism intact. -/
def raiseRank {n m : Nat} (le : n ≤ m) :
    (universeIso.{v} n).realized ⥤ (universeIso.{v} m).realized where
  obj a := ⟨a.obj,a.raw,liftCode a.valid.1 le,liftCode a.valid.2 le⟩
  map p := ⟨p.val,liftCode p.property.1 le,liftCode p.property.2 le⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem raiseRank_display {G : Groupoid.{u}} {n m : Nat} (le : n ≤ m)
    (C : G ⥤ (universeIso.{v} n).realized) :
    display ((C.comp (raiseRank le)).comp (universeIso m).forget) =
      display (C.comp (universeIso n).forget) := rfl

private def onPoints {X Y : Space.{v}} (F : X.carrier ⥤ Y.carrier)
    (h : ∀ a, X.rel a = Y.rel (F.obj a)) : X.realized ⥤ Y.realized where
  obj a := ⟨F.obj a.obj,a.raw,by rw [← h]; exact a.valid⟩
  map p := ⟨F.map p.val,Eq.mp (congrFun (congrFun (h _) _) _) p.property⟩
  map_id _ := Subtype.ext (F.map_id _)
  map_comp _ _ := Subtype.ext (F.map_comp _ _)

namespace Display

variable {G : Groupoid.{u}} (A : Display.{u,v} G)

private def action {x y} (p : G.Id x y) :
    (A.atObj x).realized ⥤ (A.atObj y).realized :=
  onPoints (X := A.atObj x) (Y := A.atObj y) (A.fam.transport p)
    (fun _ => A.along p ((A.fam.fibre y).refl _))

private theorem onPoints_eq {X Y : Space.{v}} {F H : X.carrier ⥤ Y.carrier}
    {h k} (e : F = H) : onPoints (X := X) (Y := Y) F h = onPoints H k := by
  cases e
  rfl

/-- Bind a generic point together with its raw representative. -/
def points : GpdFam.{u,v} G where
  fibre x := (A.atObj x).realized
  transport p := A.action p
  map_id x := onPoints_eq (X := A.atObj x) (Y := A.atObj x)
    (h := fun _ => A.along (G.refl x) ((A.fam.fibre x).refl _))
    (k := fun _ => rfl) (A.fam.map_id x)
  map_comp := fun {x y z} p q => onPoints_eq (X := A.atObj x) (Y := A.atObj z)
    (H := (A.fam.transport p).comp (A.fam.transport q))
    (h := fun _ => A.along (G.trans p q) ((A.fam.fibre z).refl _))
    (k := fun _ => (A.along p ((A.fam.fibre y).refl _)).trans
      (A.along q ((A.fam.fibre z).refl _))) (A.fam.map_comp p q)

theorem points_subst {H : Groupoid.{w}} (F : H ⥤ G) :
    (A.subst F).points = A.points.reindex F := rfl

def forgetPoints : A.points.Hom A.fam where
  app x := (A.atObj x).forget
  natural _ := rfl

def variableTerm : (A.subst A.points.proj).Term where
  sec := (A.forgetPoints.reindex A.points.proj).push A.points.var
  raw x := x.2.raw
  resp := by
    intro x y p
    change A.rel x.1 x.2.obj x.2.raw y.2.raw
    rw [A.along p.1 ((A.fam.fibre _).refl _)]
    exact p.2.property

private theorem forgetEq {X : Space.{v}} {a b : X.Point} (e : a = b) :
    (GpdFam.ofEq (G := X.realized) e).val =
      GpdFam.ofEq (G := X.carrier) (congrArg Point.obj e) := by
  cases e
  rfl

variable {A}

def Term.sectionOfPoints (s : A.Term) : A.points.Section where
  val := s.point
  natural := fun {x y} p => ⟨s.sec.natural p,by
    change A.rel y ((A.fam.transport p).obj (s.sec.val x)) _ _
    rw [← A.along p ((A.fam.fibre y).refl _)]
    exact s.resp p⟩
  unit x := by
    apply Subtype.ext
    unfold GpdFam.overId
    rw [forgetEq]
    exact s.sec.unit x
  comp := by
    intro x y z p q
    apply Subtype.ext
    unfold GpdFam.overComp
    change _ = (A.fam.fibre z).trans (GpdFam.ofEq (G := (A.atObj z).realized) _).val _
    rw [forgetEq]
    exact s.sec.comp p q

theorem variable_beta (s : A.Term) :
    A.variableTerm.subst (A.points.diag s.sectionOfPoints) = s := by
  unfold variableTerm Term.subst GpdFam.Section.reindex GpdFam.Hom.push
  congr 2
  funext x y p
  exact (A.fam.fibre y).left (s.sec.natural p)

end Display
end Space

namespace Frame

variable {Γ : Ctx} {G : Groupoid.{u}} {T B : Expr} {l : Level}
  (ρ : Frame Γ G) (t : HasType bare Γ T (.Sort l)) (A : GpdFam.{u,v} G)

/-- The generic extension ranges over all representatives. It does not
require choosing a raw expression for each carrier object. -/
def bind : Frame (T :: Γ) (ρ.decorate t A).points.ext :=
  let X := ρ.decorate t A
  (ρ.subst X.points.proj).extend t (A := A.reindex X.points.proj) X.variableTerm

theorem bind_subst {H : Groupoid.{w}} (F : H ⥤ G) :
    (ρ.subst F).bind t (A.reindex F) =
      (ρ.bind t A).subst ((ρ.decorate t A).points.lift F) := rfl

theorem bind_beta (s : (ρ.decorate t A).Term) :
    (ρ.bind t A).subst ((ρ.decorate t A).points.diag s.sectionOfPoints) =
      ρ.extend t s := rfl

theorem bind_tree {a : Expr} (h : HasType bare Γ a T) (s : A.Section) (x : G.Obj) :
    (ρ.bind t A).tree B ⟨x,(ρ.term t A h s).point x⟩ = ρ.tree (B.subst [a]) x := by
  unfold tree
  rw [inst_subst]
  rfl

variable {a f : Expr} {j : Level} (d : HasType bare (T :: Γ) B (.Sort j))
  (D : GpdFam.{max u v,w} (ρ.decorate t A).points.ext)

/-- Use the actual argument representative in the dependent result. -/
def specialize (h : HasType bare Γ a T) (s : A.Section)
    (r : HasType bare Γ f (B.subst [a]))
    (q : (D.reindex ((ρ.decorate t A).points.diag
      (ρ.term t A h s).sectionOfPoints)).Section) :
    (((ρ.bind t A).decorate d D).subst ((ρ.decorate t A).points.diag
      (ρ.term t A h s).sectionOfPoints)).Term where
  sec := q
  raw x := inst (ρ.env x) f
  resp := by
    intro x y p
    change (ρ.bind t A).tree B ⟨x,(ρ.term t A h s).point x⟩ [] _ _
    rw [bind_tree]
    exact ρ.related (.nil r) p

def applyTerm (g : HasType bare Γ f (.Pi T B))
    (q : ((ρ.decorate t A).points.PiTy D).Section)
    (h : HasType bare Γ a T) (s : A.Section) :=
  ρ.specialize t A d D h s (.direct (.app g h))
    ((ρ.decorate t A).points.app D q (ρ.term t A h s).sectionOfPoints)

def abstractTerm (g : HasType bare (T :: Γ) f B) (q : D.Section) :=
  ρ.term (.direct (.pi t d)) ((ρ.decorate t A).points.PiTy D)
    (.direct (.lam t g)) ((ρ.decorate t A).points.lam D q)

theorem apply_abstract (g : HasType bare (T :: Γ) f B) (q : D.Section)
    (h : HasType bare Γ a T) (s : A.Section) :
    (ρ.applyTerm t A d D (.direct (.lam t g)) (ρ.abstractTerm t A d D g q).sec h s).sec =
      q.reindex ((ρ.decorate t A).points.diag (ρ.term t A h s).sectionOfPoints) :=
  (ρ.decorate t A).points.app_lam D q _

/-- A fresh application interprets the body on the entire extension. -/
def freshTerm (g : HasType bare Γ f (.Pi T B))
    (q : ((ρ.decorate t A).points.PiTy D).Section) :=
  (ρ.bind t A).term d D (.direct (.freshApp g)) ((ρ.decorate t A).points.unlam D q)

theorem fresh_ext {f' : Expr} (g : HasType bare Γ f (.Pi T B))
    (g' : HasType bare Γ f' (.Pi T B))
    (q q' : ((ρ.decorate t A).points.PiTy D).Section)
    (e : (ρ.freshTerm t A d D g q).sec = (ρ.freshTerm t A d D g' q').sec) :
    q = q' := by
  let X := (ρ.decorate t A).points
  exact (X.lam_eta D q).symm.trans
    ((congrArg (X.lam D) e).trans (X.lam_eta D q'))

end Frame
end K1.GpdRaw
