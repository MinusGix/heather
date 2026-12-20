import K1.GpdRaw

namespace K1.GpdRaw

open Gpd Raw

/-! A path-sensitive alternative to the discrete universe of tests.
Keep the same objects and raw rank checks. A code arrow preserves the
raw tree and transports its decoration by a PER-preserving isomorphism. -/

universe u v w

namespace Space

private def Preserves (X Y : Space.{v}) (f : Univ.Iso X.carrier Y.carrier) :=
  ∀ x, X.rel x = Y.rel (f.hom.obj x)

private theorem inverse {X Y : Space.{v}} {f : Univ.Iso X.carrier Y.carrier}
    (h : Preserves X Y f) : Preserves Y X f.symm := by
  intro y
  have e := congrArg (fun g : Y.carrier ⥤ Y.carrier => g.obj y) f.right
  change f.hom.obj (f.inv.obj y) = y at e
  exact (congrArg Y.rel e.symm).trans (h _).symm

def codes : Groupoid.{v+1} where
  Obj := Tree × Space.{v}
  Id x y := {f : Univ.Iso x.2.carrier y.2.carrier //
    x.1 = y.1 ∧ Preserves x.2 y.2 f}
  refl _ := ⟨Univ.Iso.id _,rfl,fun _ => rfl⟩
  symm f := ⟨f.val.symm,f.property.1.symm,inverse f.property.2⟩
  trans f g := ⟨f.val.comp g.val,f.property.1.trans g.property.1,
    fun x => (f.property.2 x).trans (g.property.2 _)⟩
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  cancel f := Subtype.ext (Univ.core.cancel f.val)
  cancel' f := Subtype.ext (Univ.core.cancel' f.val)

def universeIso (n : Nat) : Space.{v+1} where
  carrier := codes.{v}
  rel c a b := Decodes n a c.1 ∧ Decodes n b c.1
  per _ := ⟨fun h => h.symm,fun h k => ⟨h.1,k.2⟩,
    fun e => and_congr_left' (Code.after e)⟩
  along f := congrArg (fun R a b => Decodes n a R ∧ Decodes n b R) f.property.1

def underlying : codes.{v} ⥤ Univ.core.{v} where
  obj c := c.2.carrier
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

variable {G : Groupoid.{u}}

/-- Decode code transport as well as its action on realizers. -/
def display (c : G ⥤ codes.{v}) : Display.{u,v} G where
  fam := {
    fibre := fun x => (c.obj x).2.carrier
    transport := fun f => (c.map f).val.hom
    map_id := fun x => congrArg (fun f => f.val.hom) (c.map_id x)
    map_comp := fun p q => congrArg (fun f => f.val.hom) (c.map_comp p q) }
  rel x := (c.obj x).2.rel
  per x := (c.obj x).2.per
  along := fun {_ b x _} p q => ((c.map p).property.2 x).trans ((c.obj b).2.along q)

namespace Display

variable (B : Display.{u,v} G)

def atObj (a : G.Obj) : Space.{v} where
  carrier := B.fam.fibre a
  rel := B.rel a
  per := B.per a
  along h := B.along (G.refl _) (B.fam.vert h).2

def classify (R : G.Obj → Tree) (stable : ∀ {a b}, G.Id a b → R a = R b) :
    G ⥤ codes.{v} where
  obj a := (R a,B.atObj a)
  map := fun {_ b} p => ⟨(Univ.classify B.fam).map p,stable p,
    fun x => B.along p ((B.fam.fibre b).refl ((B.fam.transport p).obj x))⟩
  map_id a := Subtype.ext ((Univ.classify B.fam).map_id a)
  map_comp p q := Subtype.ext ((Univ.classify B.fam).map_comp p q)

theorem display_classify (R : G.Obj → Tree) (h : ∀ {a b}, G.Id a b → R a = R b) :
    display (B.classify R h) = B := rfl

end Display


def Display.subst {H : Groupoid.{w}} (B : Display.{u,v} G) (f : H ⥤ G) :
    Display.{w,v} H where
  fam := B.fam.reindex f
  rel a := B.rel (f.obj a)
  per a := B.per (f.obj a)
  along p := B.along (f.map p)

theorem display_subst {H : Groupoid.{w}} (c : G ⥤ codes.{v}) (f : H ⥤ G) :
    display (f.comp c) = (display c).subst f := rfl

/-- Lift a family of codes to raw points without losing its action on arrows. -/
def realizeCodes {n : Nat} (c : G ⥤ codes.{v}) (t : G.Obj → Expr)
    (d : ∀ a, Decodes n (t a) (c.obj a).1) : G ⥤ (universeIso.{v} n).realized where
  obj a := ⟨c.obj a,t a,d a,d a⟩
  map := fun {a b} p => ⟨c.map p,d a,by rw [(c.map p).property.1]; exact d b⟩
  map_id a := Subtype.ext (c.map_id a)
  map_comp p q := Subtype.ext (c.map_comp p q)

theorem display_realize {n : Nat} (c : G ⥤ codes.{v}) (t : G.Obj → Expr)
    (d : ∀ a, Decodes n (t a) (c.obj a).1) :
    display ((realizeCodes c t d).comp (universeIso n).forget) = display c := rfl

open BZ2

/-- No decoding functor out of the discrete test universe can classify
the paths family. Every endomorphism in that universe is trivial. -/
theorem discrete_obstruction {n : Nat} (c : B ⥤ (universeAt.{0} n).realized)
    (el : (universeAt.{0} n).realized ⥤ Univ.U) :
    c.comp el ≠ Univ.classify P := by
  have eq : c.map loop = c.map (B.refl b) :=
    Subtype.ext (Subsingleton.elim (α := ULift (PLift ((c.obj b).obj = (c.obj b).obj))) _ _)
  have h : (c.comp el).map loop = Univ.U.refl ((c.comp el).obj b) := by
    change el.map (c.map loop) = _
    rw [eq]
    exact (c.comp el).map_id b
  intro e
  rw [e] at h
  exact Univ.swap_ne_id h

private def loopDisplay : Display B where
  fam := P
  rel _ _ _ _ := True
  per _ _ := ⟨fun _ => trivial,fun _ _ => trivial,fun _ => Iff.rfl⟩
  along _ _ := rfl

/-- A constant raw Unit code whose decoration swaps the two paths. -/
def loopCodes (n : Nat) : B ⥤ (universeIso.{0} n).realized :=
  realizeCodes (loopDisplay.classify (fun _ => leaf (fun _ _ => True)) (fun _ => rfl))
    (fun _ => .Unit .zero) (fun _ => .unit)

theorem loop_transport (n : Nat) :
    ((loopCodes n).comp (universeIso n).forget).comp underlying = Univ.classify P ∧
    ((display ((loopCodes n).comp (universeIso n).forget)).fam.transport loop).obj
      BZ2.refl = loop := ⟨rfl,rfl⟩

end Space
end K1.GpdRaw
