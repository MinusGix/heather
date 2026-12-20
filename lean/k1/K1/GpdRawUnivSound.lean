import K1.GpdRawUniv

namespace K1.GpdRaw.Space.Display

open Gpd Raw

universe u v w
variable {G : Groupoid.{u}} (A : Display.{u,v} G)
  (B : Display.{max u v,w} A.fam.ext)

/-- Restrict a dependent type to one context object. -/
def slice (x : G.Obj) := B.subst (A.fam.incl x)

private theorem piAlong {x y : G.Obj} {s : (A.fam.slice B.fam x).Section}
    {t : (A.fam.slice B.fam y).Section} (p : G.Id x y)
    (q : (A.fam.PiTy B.fam).PathOver p s t) {f g : Expr}
    (h : ((A.atObj x).pi (A.slice B x)).rel s f g) :
    ((A.atObj y).pi (A.slice B y)).rel t f g := by
  intro a z z' r
  let i := A.fam.cart (G.symm p) a
  have d := A.along (G.symm p) i.2
  have e := B.along (A.fam.ret p a) (q.val a)
  exact Eq.mp (congrFun (congrFun e _) _) (h _ z z' (Eq.mp (congrFun (congrFun d z) z') r))

/-- The function PER is invariant under contravariant transport of
arguments and the natural transformation between the sections. -/
def piTy : Display G where
  fam := A.fam.PiTy B.fam
  rel x := ((A.atObj x).pi (A.slice B x)).rel
  per x := ((A.atObj x).pi (A.slice B x)).per
  along := by
    intro x y s t p q
    let i := (A.fam.PiTy B.fam).ext.symm (x := ⟨x,s⟩) (y := ⟨y,t⟩) ⟨p,q⟩
    exact funext fun _ => funext fun _ => propext
      ⟨A.piAlong B p q,A.piAlong B i.1 i.2⟩

/-- Pair transport first lifts the base arrow, then moves vertically
in the target slice. Both steps preserve the second PER. -/
def sigmaTy : Display G where
  fam := A.fam.SigmaTy B.fam
  rel x := ((A.atObj x).sigma (A.slice B x)).rel
  per x := ((A.atObj x).sigma (A.slice B x)).per
  along := by
    intro x y s t p q
    have d := A.along p q.1
    have e := (B.along (A.fam.cart p s.1)
      ((B.fam.fibre _).refl _)).trans (B.along (A.fam.vert q.1) q.2)
    change (fun a b => A.rel x s.1 (.Fst a) (.Fst b) ∧ B.rel ⟨x,s.1⟩ s.2 (.Snd a) (.Snd b)) = _
    change A.rel x s.1 = _ at d
    change B.rel ⟨x,s.1⟩ s.2 = _ at e
    rw [d,e]
    rfl

/-- A section with raw representatives related across substitutions. -/
structure Term where
  sec : A.fam.Section
  raw : G.Obj → Expr
  resp : ∀ {x y}, G.Id x y → A.rel x (sec.val x) (raw x) (raw y)

variable {A}
def Term.subst {H : Groupoid.{w}} (a : A.Term) (F : H ⥤ G) : (A.subst F).Term where
  sec := a.sec.reindex F
  raw x := a.raw (F.obj x)
  resp p := a.resp (F.map p)

def Term.point (a : A.Term) (x : G.Obj) : (A.atObj x).Point :=
  ⟨a.sec.val x,a.raw x,a.resp (G.refl x)⟩

variable {X : Display.{u,0} G} (a b : X.Term)

/-- Paths out of a section, before specializing the other endpoint. -/
def paths : Display X.fam.ext where
  fam := X.fam.Id a.sec
  rel t _ p q := Based (X.rel t.1 (a.sec.val t.1)) (a.raw t.1) p ∧
    Based (X.rel t.1 (a.sec.val t.1)) (a.raw t.1) q
  per t _ := ((X.atObj t.1).ident (a.point t.1) (a.point t.1)).per
    ((X.atObj t.1).realized.refl _)
  along := by
    intro x y i j p _
    rw [(X.per _ _).based (a.resp p.1),X.along p.1 (a.sec.natural p.1)]

def idTy := (paths a).subst (X.fam.diag b.sec)

def refl (T : G.Obj → Expr) : (idTy a a).Term where
  sec := X.fam.refl a.sec
  raw x := .Refl (T x) (a.raw x)
  resp := fun {_ _} p =>
    ⟨⟨_,_,.done (by intro _ s; cases s),a.resp (G.refl _)⟩,
     ⟨_,_,.done (by intro _ s; cases s),a.resp p⟩⟩

variable (M : Display.{u,v} (X.fam.Id a.sec).ext)
  (c : (M.subst (X.fam.introId a.sec)).Term)

/-- The result PER is exactly the one at the reflexivity branch,
even when the semantic branch value changes along the ray. -/
theorem j_rel (t : (X.fam.Id a.sec).ext.Obj) :
    M.rel t ((X.fam.depJ a.sec M.fam c.sec).val t) =
      M.rel ((X.fam.introId a.sec).obj t.1.1) (c.sec.val t.1.1) :=
  (M.along (X.fam.ray a.sec t) ((M.fam.fibre t).refl _)).symm

def atPath (p : (idTy a b).Term) :=
  (X.fam.Id a.sec).pair (X.fam.diag b.sec) p.sec

/-- Dependent J for varying environments, with arbitrary raw motive
annotations. The section transports along the given semantic path. -/
def elimJ (p : (idTy a b).Term) (m : G.Obj → Expr) :
    (M.subst (atPath a b p)).Term where
  sec := (X.fam.depJ a.sec M.fam c.sec).reindex (atPath a b p)
  raw x := .J (m x) (c.raw x) (p.raw x)
  resp := by
    intro x y i
    change M.rel _ ((X.fam.depJ a.sec M.fam c.sec).val ((atPath a b p).obj x)) _ _
    rw [j_rel]
    let R := (M.subst (X.fam.introId a.sec)).rel x (c.sec.val x)
    have d : Stable R := M.per _ _
    exact transportJ (R := leaf R) d (p.resp i).1.path
      (d.symm (transportJ (R := leaf R) d (p.resp i).2.path (d.symm (c.resp i))))

theorem j_beta (T m : G.Obj → Expr) :
    (elimJ a a M c (refl a T) m).sec = c.sec :=
  X.fam.depJ_refl a.sec M.fam c.sec

variable (A)

def app (f : (A.piTy B).Term) (z : A.Term) : (B.subst (A.fam.diag z.sec)).Term where
  sec := A.fam.app B.fam f.sec z.sec
  raw x := .App (f.raw x) (z.raw x)
  resp i := f.resp i _ _ _ (z.resp i)

/-- A lambda body must realize the section at all related raw arguments. -/
def lam (s : B.fam.Section) (T body : G.Obj → Expr)
    (h : ∀ {x y}, G.Id x y → ∀ i z w, A.rel x i z w →
      B.rel ⟨x,i⟩ (s.val ⟨x,i⟩) ((body x).subst [z]) ((body y).subst [w])) :
    (A.piTy B).Term where
  sec := A.fam.lam B.fam s
  raw x := .Lam (T x) (body x)
  resp := by
    intro x y p i z w r
    have d := B.per ⟨x,i⟩ (s.val ⟨x,i⟩)
    exact (d.step .beta).mpr ((d.right .beta).mpr (h p i z w r))

def pair (T : G.Obj → Expr) (z : A.Term) (w : (B.subst (A.fam.diag z.sec)).Term) :
    (A.sigmaTy B).Term where
  sec := A.fam.pack B.fam z.sec w.sec
  raw x := .Pair (T x) (z.raw x) (w.raw x)
  resp := by
    intro x y i
    have d := A.per x (z.sec.val x)
    have e := B.per ⟨x,z.sec.val x⟩ (w.sec.val x)
    exact ⟨(d.step .fst).mpr ((d.right .fst).mpr (z.resp i)),
      (e.step .snd).mpr ((e.right .snd).mpr (w.resp i))⟩

def fst (s : (A.sigmaTy B).Term) : A.Term where
  sec := A.fam.fst B.fam s.sec
  raw x := .Fst (s.raw x)
  resp i := (s.resp i).1

def snd (s : (A.sigmaTy B).Term) :
    (B.subst (A.fam.diag (A.fst B s).sec)).Term where
  sec := A.fam.snd B.fam s.sec
  raw x := .Snd (s.raw x)
  resp i := (s.resp i).2

end K1.GpdRaw.Space.Display
