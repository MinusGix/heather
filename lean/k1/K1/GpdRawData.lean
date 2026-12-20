import K1.GpdRawUnivSound

namespace K1.GpdRaw.Space.Display

open Gpd Raw Gpd.Interp.Test.Spine

universe u v w
variable {G : Groupoid.{u}} (A : Display.{u,v} G)

/-- Closed types over arbitrary contexts. -/
def constant (G : Groupoid.{u}) (X : Space.{v}) : Display G where
  fam := {
    fibre := fun _ => X.carrier
    transport := fun _ => Gpd.Functor.id _
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }
  rel _ := X.rel
  per _ := X.per
  along _ q := X.along q

def absurd (p : (constant G empty).Term) (B : Display.{u,w} G) : B.Term where
  sec := B.fam.strictSection (fun x => Empty.elim (p.sec.val x))
    (fun {x _} _ => Empty.elim (p.sec.val x))
  raw x := Empty.elim (p.sec.val x)
  resp := fun {x _} _ => Empty.elim (p.sec.val x)

def numeral (G : Groupoid.{u}) (n : Nat) : (constant G nat).Term where
  sec := (constant G nat).fam.strictSection (fun _ => n) (fun _ => rfl)
  raw _ := .NatLit n
  resp _ := ⟨.lit,.lit⟩

def succ (p : (constant G nat).Term) : (constant G nat).Term where
  sec := (constant G nat).fam.strictSection (fun x => Nat.succ (p.sec.val x))
    (fun i => congrArg Nat.succ (p.sec.natural i).down.down)
  raw x := .Succ (p.raw x)
  resp i := ⟨.succ (p.resp i).1,.succ (p.resp i).2⟩

/-- Transport a realizer without changing its raw representative. -/
def move {x y} (p : G.Id x y) (a : (A.atObj x).Point) : (A.atObj y).Point where
  obj := (A.fam.transport p).obj a.obj
  raw := a.raw
  valid := by
    change A.rel y _ _ _
    rw [← A.along p ((A.fam.fibre y).refl _)]
    exact a.valid

private def truth (P : G.Obj → Prop) (h : ∀ {x y}, G.Id x y → P x → P y) : Family G where
  fibre x := PLift (P x)
  transport p a := ⟨h p a.down⟩
  unit _ _ := Subsingleton.elim _ _
  comp _ _ _ := Subsingleton.elim _ _

private theorem packAlong {x y} (p : G.Id x y) {t : Expr}
    (h : ∃ C a, Whnf bare t (.MkSquash C a) ∧ ∃ i, A.rel x i a a) :
    ∃ C a, Whnf bare t (.MkSquash C a) ∧ ∃ i, A.rel y i a a := by
  obtain ⟨C,a,e,i,r⟩ := h
  exact ⟨C,a,e,_,(A.move p ⟨i,a,r⟩).valid⟩

def squashTy : Display G where
  fam := (truth (fun x => Nonempty (A.atObj x).Point)
    (fun p ⟨a⟩ => ⟨A.move p a⟩)).toGpd
  rel x := (A.atObj x).squash.rel
  per x := (A.atObj x).squash.per
  along := by
    intro x y a b p _
    exact funext fun _ => funext fun _ => propext (and_congr
      ⟨A.packAlong p,A.packAlong (G.symm p)⟩ ⟨A.packAlong p,A.packAlong (G.symm p)⟩)

def pack (a : A.Term) (T : G.Obj → Expr) : A.squashTy.Term where
  sec := A.squashTy.fam.strictSection (fun x => ⟨⟨a.point x⟩⟩)
    (fun _ => Subsingleton.elim (α := PLift _) _ _)
  raw x := .MkSquash (T x) (a.raw x)
  resp := by
    intro x y i
    have d := A.per x (a.sec.val x)
    exact ⟨⟨_,_,.done (by intro _ s; cases s),_,d.leftSelf (a.resp i)⟩,
      ⟨_,_,.done (by intro _ s; cases s),_,d.leftSelf (d.symm (a.resp i))⟩⟩

variable {X : Display.{u,0} G} (a b : X.Term)

private theorem strictMap {x y} (p : G.Id x y)
    (h : Nonempty ((X.atObj x).realized.Id (a.point x) (b.point x))) :
    Nonempty ((X.atObj y).realized.Id (a.point y) (b.point y)) := by
  obtain ⟨i⟩ := h
  have r : X.rel x (a.sec.val x) (a.raw x) (b.raw x) := i.property
  have s : X.rel x (a.sec.val x) (b.raw x) (b.raw y) := by
    change (X.atObj x).rel (a.point x).obj _ _
    rw [(X.atObj x).along i.val]
    exact b.resp p
  have d := X.per x (a.sec.val x)
  refine ⟨⟨((idTy a b).fam.transport p).obj i.val,?_⟩⟩
  change X.rel y (a.sec.val y) _ _
  rw [← X.along p (a.sec.natural p)]
  exact d.trans (d.symm (a.resp p)) (d.trans r s)

def strictTy : Display G where
  fam := (truth (fun x => Nonempty ((X.atObj x).realized.Id (a.point x) (b.point x)))
    (fun p => strictMap a b p)).toGpd
  rel _ _ _ _ := True
  per _ _ := ⟨fun _ => trivial,fun _ _ => trivial,fun _ => Iff.rfl⟩
  along _ _ := rfl

def srefl (T : G.Obj → Expr) : (strictTy a a).Term where
  sec := (strictTy a a).fam.strictSection
    (fun x => ⟨⟨(X.atObj x).realized.refl (a.point x)⟩⟩)
    (fun _ => Subsingleton.elim (α := PLift _) _ _)
  raw x := .SRefl (T x) (a.raw x)
  resp _ := trivial


variable (B : Display.{u,w} G)

/-- Squash elimination into a squashed result requires only a pointwise
branch. No choice of an unsquashed section is made. -/
def elimSquash (p : A.squashTy.Term) (m f : G.Obj → Expr)
    (branch : ∀ x (z : (A.atObj x).Point),
      ∃ C t, Whnf bare (.App (f x) z.raw) (.MkSquash C t) ∧ ∃ i, B.rel x i t t) :
    B.squashTy.Term := by
  have inhabited (x) : Nonempty (B.atObj x).Point := by
    obtain ⟨z⟩ := (p.sec.val x).down
    obtain ⟨_,_,_,i,h⟩ := branch x z
    exact ⟨⟨i,_,h⟩⟩
  let s := B.squashTy.fam.strictSection (fun x => ⟨inhabited x⟩)
    (fun _ => Subsingleton.elim (α := PLift _) _ _)
  let t := fun x => Expr.ElimSquash (m x) (f x) (p.raw x)
  have valid (x) : B.squashTy.rel x (s.val x) (t x) (t x) := by
    apply (A.atObj x).squash_elim (m := m x) (b := f x)
      ⟨p.sec.val x,p.raw x,p.resp (G.refl x)⟩ (B.squashTy.per _ _)
    intro z
    exact ⟨branch x z,branch x z⟩
  exact ⟨s,t,fun i => ⟨(valid _).1,B.packAlong (G.symm i) (valid _).2⟩⟩

end K1.GpdRaw.Space.Display
