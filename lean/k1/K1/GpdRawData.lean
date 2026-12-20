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

namespace K1.GpdRaw.Space.Display

open Gpd Raw

universe u v
variable {G : Groupoid.{u}}

abbrev naturals (G : Groupoid.{u}) := constant G nat

def atNumber (G : Groupoid.{u}) (n : Nat) :=
  (naturals G).fam.diag (numeral G n).sec

variable (M : Display.{u,v} (naturals G).fam.ext)

/-- Glue independently coherent sections over the discrete Nat coordinate.
The context arrows need not be discrete. -/
def assemble (s : ∀ n, (M.subst (atNumber G n)).fam.Section) : M.fam.Section where
  val x := (s x.2).val x.1
  natural := by
    rintro ⟨x,i⟩ ⟨y,j⟩ ⟨p,h⟩
    have e : i = j := h.down.down
    cases e
    exact (s i).natural p
  unit x := (s x.2).unit x.1
  comp := by
    rintro ⟨x,i⟩ ⟨y,j⟩ ⟨z,k⟩ ⟨p,h⟩ ⟨q,t⟩
    have e : i = j := h.down.down
    have f : j = k := t.down.down
    cases e
    cases f
    exact (s i).comp p q

def nextNumber (G : Groupoid.{u}) :
    (naturals G).fam.ext ⥤ (naturals G).fam.ext :=
  (naturals G).fam.pair (naturals G).fam.proj
    (((naturals G).fam.reindex (naturals G).fam.proj).strictSection
      (fun x => Nat.succ x.2) (fun p => congrArg Nat.succ p.2.down.down))

def stepTarget := (M.subst (nextNumber G)).subst M.fam.proj

def stepType := (naturals G).piTy (M.piTy (stepTarget M))

variable (b : (M.subst (atNumber G 0)).Term) (s : (stepType M).Term)

/-- Recursion retains the branch's chosen naturality arrows. -/
def iterate : ∀ n, (M.subst (atNumber G n)).fam.Section
  | 0 => b.sec
  | n+1 =>
    let k := (naturals G).fam.unlam (M.piTy (stepTarget M)).fam s.sec
    (M.fam.unlam (stepTarget M).fam k).reindex
      (M.fam.pair (atNumber G n) (iterate n))

def elimNat (p : (naturals G).Term) (m : G.Obj → Expr) :
    (M.subst ((naturals G).fam.diag p.sec)).Term where
  sec := (assemble M (iterate M b s)).reindex ((naturals G).fam.diag p.sec)
  raw x := .ElimNat (m x) (b.raw x) (s.raw x) (p.raw x)
  resp := by
    intro x y f
    let P := fun n => M.rel ⟨x,n⟩ ((iterate M b s n).val x)
    apply Number.elimRelated (P := P) (fun _ => M.per _ _) (b.resp f) _ (p.resp f).1 (p.resp f).2
    intro n a c r t ha hc h
    exact s.resp f n a c ⟨ha,hc⟩ ((iterate M b s n).val x) r t h

theorem elimNat_zero (m : G.Obj → Expr) :
    (elimNat M b s (numeral G 0) m).sec = b.sec := rfl

theorem elimNat_succ (n : Nat) (m : G.Obj → Expr) :
    (elimNat M b s (numeral G (n+1)) m).sec =
      (M.fam.unlam (stepTarget M).fam
        ((naturals G).fam.unlam (M.piTy (stepTarget M)).fam s.sec)).reindex
          (M.fam.pair (atNumber G n) (elimNat M b s (numeral G n) m).sec) := rfl

end K1.GpdRaw.Space.Display
