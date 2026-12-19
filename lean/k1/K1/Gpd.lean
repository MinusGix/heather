import Std

/-! A small semantic fragment, independent of the syntax and the bounded set model.
Paths are data. Lean equality compares parallel paths (the Id fibres are discrete).
Composition is written in traversal order. -/
namespace K1.Gpd

structure Groupoid where
  Obj : Type
  Id : Obj → Obj → Type
  refl (x : Obj) : Id x x
  symm {x y : Obj} : Id x y → Id y x
  trans {x y z : Obj} : Id x y → Id y z → Id x z
  left {x y} (p : Id x y) : trans (refl x) p = p
  right {x y} (p : Id x y) : trans p (refl y) = p
  assoc {w x y z} (p : Id w x) (q : Id x y) (r : Id y z) :
    trans (trans p q) r = trans p (trans q r)
  cancel {x y} (p : Id x y) : trans p (symm p) = refl x
  cancel' {x y} (p : Id x y) : trans (symm p) p = refl y

/-- A set-valued functor. Transport is invertible by the groupoid laws. -/
structure Family (G : Groupoid) where
  fibre : G.Obj → Type
  transport {x y} : G.Id x y → fibre x → fibre y
  unit (x) (v : fibre x) : transport (G.refl x) v = v
  comp {x y z} (p : G.Id x y) (q : G.Id y z) (v : fibre x) :
    transport (G.trans p q) v = transport q (transport p v)

variable {G : Groupoid}

structure Section (F : Family G) where
  val (x) : F.fibre x
  natural {x y} (p : G.Id x y) : F.transport p (val x) = val y

/-- The relevant identity family with source fixed. -/
def paths (a : G.Obj) : Family G where
  fibre := G.Id a
  transport q p := G.trans p q
  unit _ p := G.right p
  comp p q v := (G.assoc v p q).symm

/-- Context extension by a discrete family. An arrow must carry the
source element to the target element, with no extra choice of witness. -/
def total (F : Family G) : Groupoid where
  Obj := Σ x, F.fibre x
  Id u v := {p : G.Id u.1 v.1 // F.transport p u.2 = v.2}
  refl u := ⟨G.refl u.1, F.unit _ _⟩
  symm := fun ⟨p, h⟩ => ⟨G.symm p, by
    rw [← h, ← F.comp, G.cancel, F.unit]⟩
  trans p q := ⟨G.trans p.val q.val, by rw [F.comp, p.property, q.property]⟩
  left p := Subtype.ext (G.left p.val)
  right p := Subtype.ext (G.right p.val)
  assoc p q r := Subtype.ext (G.assoc p.val q.val r.val)
  cancel p := Subtype.ext (G.cancel p.val)
  cancel' p := Subtype.ext (G.cancel' p.val)

/-- Weaken a family along the projection from an extended context. -/
def weaken (F M : Family G) : Family (total F) where
  fibre u := M.fibre u.1
  transport p := M.transport p.val
  unit _ := M.unit _
  comp p q := M.comp p.val q.val

abbrev based (a : G.Obj) := total (paths (G := G) a)
variable {a : G.Obj}

def base (a : G.Obj) : (based (G := G) a).Obj := ⟨a, G.refl a⟩

/-- In the context (y, p : Id a y), p itself gives the canonical arrow. -/
def radial (u : (based (G := G) a).Obj) : (based a).Id (base a) u :=
  ⟨u.2, G.left u.2⟩

/-- Based path induction for every functorial discrete motive. -/
def J (M : Family (based (G := G) a)) (c : M.fibre (base a)) : Section M where
  val u := M.transport (radial u) c
  natural := fun {u v} p => by
    have h : (based a).trans (radial u) p = radial v := Subtype.ext p.property
    rw [← M.comp, h]

theorem J_refl (M : Family (based (G := G) a)) (c : M.fibre (base a)) :
    (J M c).val (base a) = c :=
  M.unit (base a) c

/-- Strict equality remembers only connectedness. -/
def SEq (G : Groupoid) (x y : G.Obj) : Prop := Nonempty (G.Id x y)

def srefl (x : G.Obj) : SEq G x x := ⟨G.refl x⟩

theorem seq_irrel {x y : G.Obj} (p q : SEq G x y) : p = q := rfl

namespace BZ2

def B : Groupoid where
  Obj := Unit
  Id _ _ := Bool
  refl _ := false
  symm p := p
  trans p q := xor p q
  left p := by cases p <;> rfl
  right p := by cases p <;> rfl
  assoc p q r := by cases p <;> cases q <;> cases r <;> rfl
  cancel p := by cases p <;> rfl
  cancel' p := by cases p <;> rfl

def b : B.Obj := ()
def refl : B.Id b b := B.refl b
def loop : B.Id b b := true

/-- Transporting refl in the weakened paths family recovers the loop. -/
theorem J_loop :
    (J (a := b) (weaken (paths b) (paths b)) refl).val ⟨b, loop⟩ = loop := rfl

theorem two_paths (p : B.Id b b) : p = refl ∨ p = loop := by
  cases p
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem loop_ne_refl : loop ≠ refl := Bool.noConfusion

theorem no_K : ¬ (∀ p : B.Id b b, p = refl) :=
  fun h => loop_ne_refl (h loop)

theorem no_UIP : ¬ (∀ p q : B.Id b b, p = q) :=
  fun h => loop_ne_refl (h loop refl)

/-- Relevant transport from b along strict equality, applied to refl in
the paths family, would give a natural choice of path. Postcomposition
by loop swaps both candidates while the strict witness stays the same. -/
theorem no_strict_transport :
    ¬ ∃ f : ∀ y, SEq B b y → B.Id b y,
      ∀ {y z} (q : B.Id y z) (e : SEq B b y) (e' : SEq B b z),
        B.trans (f y e) q = f z e' := by
  rintro ⟨f, h⟩
  have fixed := h loop (srefl b) (srefl b)
  rcases two_paths (f b (srefl b)) with hp | hp
  · rw [hp] at fixed
    exact loop_ne_refl fixed
  · rw [hp] at fixed
    exact loop_ne_refl fixed.symm

end BZ2

variable {H L : Groupoid}

structure Functor (G H : Groupoid) where
  obj : G.Obj → H.Obj
  map {x y} : G.Id x y → H.Id (obj x) (obj y)
  map_id (x) : map (G.refl x) = H.refl (obj x)
  map_comp {x y z} (p : G.Id x y) (q : G.Id y z) :
    map (G.trans p q) = H.trans (map p) (map q)

scoped infixr:26 " ⥤ " => Functor

def Functor.id (G : Groupoid) : G ⥤ G where
  obj x := x
  map p := p
  map_id _ := rfl
  map_comp _ _ := rfl

def Functor.comp (F : G ⥤ H) (D : H ⥤ L) : G ⥤ L where
  obj x := D.obj (F.obj x)
  map p := D.map (F.map p)
  map_id x := by rw [F.map_id, D.map_id]
  map_comp p q := by rw [F.map_comp, D.map_comp]

/-- Strict transport laws compare whole functors, including their arrow maps. -/
structure GpdFam (G : Groupoid) where
  fibre : G.Obj → Groupoid
  transport {x y} : G.Id x y → (fibre x ⥤ fibre y)
  map_id (x) : transport (G.refl x) = Functor.id (fibre x)
  map_comp {x y z} (p : G.Id x y) (q : G.Id y z) :
    transport (G.trans p q) = (transport p).comp (transport q)

namespace GpdFam

def reindex (A : GpdFam H) (F : G ⥤ H) : GpdFam G where
  fibre x := A.fibre (F.obj x)
  transport p := A.transport (F.map p)
  map_id x := by rw [F.map_id, A.map_id]
  map_comp p q := by rw [F.map_comp, A.map_comp]

theorem reindex_id (A : GpdFam G) : A.reindex (Functor.id G) = A := rfl

theorem reindex_comp (A : GpdFam L) (F : G ⥤ H) (D : H ⥤ L) :
    A.reindex (F.comp D) = (A.reindex D).reindex F := rfl

/-- Strict natural transformations between families over the same base. -/
structure Hom (A B : GpdFam G) where
  app (x) : A.fibre x ⥤ B.fibre x
  natural {x y} (p : G.Id x y) :
    (A.transport p).comp (app y) = (app x).comp (B.transport p)

namespace Hom

variable {A B C E : GpdFam G}

def id (A : GpdFam G) : Hom A A where
  app x := Functor.id (A.fibre x)
  natural _ := rfl

def comp (f : Hom A B) (g : Hom B C) : Hom A C where
  app x := (f.app x).comp (g.app x)
  natural := fun {x y} p => by
    change ((A.transport p).comp (f.app y)).comp (g.app y) = _
    rw [f.natural]
    change (f.app x).comp ((B.transport p).comp (g.app y)) = _
    rw [g.natural]
    rfl

theorem left (f : Hom A B) : (id A).comp f = f := rfl
theorem right (f : Hom A B) : f.comp (id B) = f := rfl
theorem assoc (f : Hom A B) (g : Hom B C) (h : Hom C E) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

def reindex {M N : GpdFam H} (f : Hom M N) (F : G ⥤ H) :
    Hom (M.reindex F) (N.reindex F) where
  app x := f.app (F.obj x)
  natural p := f.natural (F.map p)

theorem map_id (A : GpdFam G) (F : H ⥤ G) :
    (id A).reindex F = id (A.reindex F) := rfl

theorem map_comp (f : Hom A B) (g : Hom B C) (F : H ⥤ G) :
    (f.comp g).reindex F = (f.reindex F).comp (g.reindex F) := rfl

theorem reindex_id (f : Hom A B) : f.reindex (Functor.id G) = f := rfl

theorem reindex_comp (f : Hom A B) (F : H ⥤ G) (D : L ⥤ H) :
    f.reindex (D.comp F) = (f.reindex F).reindex D := rfl

end Hom

variable {x y z : G.Obj}

/-- Turn an equality of objects into an arrow, preserving its endpoints. -/
def ofEq (e : x = y) : G.Id x y := e ▸ G.refl x

private theorem chain (e : x = y) (d : y = z) :
    G.trans (ofEq e) (ofEq d) = ofEq (e.trans d) := by
  cases e
  cases d
  exact G.left _

private theorem mapEq (F : G ⥤ H) (e : x = y) :
    F.map (ofEq e) = ofEq (congrArg F.obj e) := by
  cases e
  exact F.map_id _

variable (A : GpdFam G)

def PathOver (p : G.Id x y) (u : (A.fibre x).Obj) (v : (A.fibre y).Obj) :=
  (A.fibre y).Id ((A.transport p).obj u) v

def overId (u : (A.fibre x).Obj) : A.PathOver (G.refl x) u u :=
  ofEq (congrArg (fun F => F.obj u) (A.map_id x))

def overComp {u : (A.fibre x).Obj} {v : (A.fibre y).Obj} {w : (A.fibre z).Obj}
    {p : G.Id x y} {q : G.Id y z} (r : A.PathOver p u v) (s : A.PathOver q v w) :
    A.PathOver (G.trans p q) u w :=
  (A.fibre z).trans (ofEq (congrArg (fun F => F.obj u) (A.map_comp p q)))
    ((A.fibre z).trans ((A.transport q).map r) s)

/-- A section may use nonidentity arrows as its naturality witnesses. -/
structure Section (A : GpdFam G) where
  val (x : G.Obj) : (A.fibre x).Obj
  natural {x y : G.Obj} (p : G.Id x y) : A.PathOver p (val x) (val y)
  unit (x : G.Obj) : natural (G.refl x) = A.overId (val x)
  comp {x y z : G.Obj} (p : G.Id x y) (q : G.Id y z) :
    natural (G.trans p q) = A.overComp (natural p) (natural q)

/-- Substitution preserves the chosen arrows as well as their endpoints. -/
def Section.reindex {M : GpdFam H} (s : Section M) (F : G ⥤ H) :
    Section (M.reindex F) where
  val x := s.val (F.obj x)
  natural p := s.natural (F.map p)
  unit x := by
    have aux (r : H.Id (F.obj x) (F.obj x)) (e : r = H.refl (F.obj x)) :
        s.natural r = ofEq (congrArg (fun T => T.obj (s.val (F.obj x)))
          ((congrArg M.transport e).trans (M.map_id _))) := by
      cases e
      exact s.unit _
    exact aux _ (F.map_id x)
  comp := fun {x y z} p q => by
    have aux (r : H.Id (F.obj x) (F.obj z)) (e : r = H.trans (F.map p) (F.map q)) :
        s.natural r = (M.fibre (F.obj z)).trans
          (ofEq (congrArg (fun T => T.obj (s.val (F.obj x)))
            ((congrArg M.transport e).trans (M.map_comp (F.map p) (F.map q)))))
          ((M.fibre (F.obj z)).trans ((M.transport (F.map q)).map (s.natural (F.map p)))
            (s.natural (F.map q))) := by
      cases e
      exact s.comp _ _
    exact aux _ (F.map_comp p q)

/-- Strictly preserved objects give a coherent section by equality induction. -/
def strictSection (v : ∀ x, (A.fibre x).Obj)
    (h : ∀ {x y} (p : G.Id x y), (A.transport p).obj (v x) = v y) :
    Section A where
  val := v
  natural p := ofEq (h p)
  unit _ := rfl
  comp p q := by
    unfold overComp
    rw [mapEq, chain, chain]

def J (M : GpdFam (based (G := G) a)) (c : (M.fibre (base a)).Obj) : Section M :=
  M.strictSection (fun u => (M.transport (radial u)).obj c) fun {u v} p => by
    have h : (based a).trans (radial u) p = radial v := Subtype.ext p.property
    exact congrArg (fun F => F.obj c) ((M.map_comp (radial u) p).symm.trans
      (congrArg M.transport h))

theorem J_refl (M : GpdFam (based (G := G) a)) (c : (M.fibre (base a)).Obj) :
    (J M c).val (base a) = c :=
  congrArg (fun F => F.obj c) (M.map_id (base a))

/-- Pointwise arrows whose squares with the two sections commute. -/
def Modification (s t : Section A) :=
  {f : ∀ x, (A.fibre x).Id (s.val x) (t.val x) //
    ∀ {x y} (p : G.Id x y),
      (A.fibre y).trans (s.natural p) (f y) =
      (A.fibre y).trans ((A.transport p).map (f x)) (t.natural p)}

private theorem inverseSquare {w : G.Obj} (p : G.Id w x) (q : G.Id y z)
    (f : G.Id w y) (g : G.Id x z) (h : G.trans p g = G.trans f q)
    (i : G.Id y w) (hi : G.trans i f = G.refl y) :
    G.trans q (G.symm g) = G.trans i p := by
  have e := congrArg (fun r => G.trans i r) h
  dsimp at e
  rw [← G.assoc, ← G.assoc, hi, G.left] at e
  rw [← e, G.assoc, G.cancel, G.right]

/-- Dependent product over a closed groupoid. -/
def pi : Groupoid where
  Obj := Section A
  Id := A.Modification
  refl s := ⟨fun x => (A.fibre x).refl (s.val x), fun {x y} p => by
    rw [(A.transport p).map_id, (A.fibre y).left, (A.fibre y).right]⟩
  symm := fun {s t} f => ⟨fun x => (A.fibre x).symm (f.val x), fun {x y} p => by
    apply inverseSquare _ _ _ _ (f.property p)
    rw [← (A.transport p).map_comp, (A.fibre x).cancel', (A.transport p).map_id]⟩
  trans f g := ⟨fun x => (A.fibre x).trans (f.val x) (g.val x), fun {x y} p => by
    rw [← (A.fibre y).assoc, f.property, (A.fibre y).assoc, g.property,
      (A.transport p).map_comp, (A.fibre y).assoc]⟩
  left f := Subtype.ext (funext fun x => (A.fibre x).left (f.val x))
  right f := Subtype.ext (funext fun x => (A.fibre x).right (f.val x))
  assoc f g h := Subtype.ext (funext fun x =>
    (A.fibre x).assoc (f.val x) (g.val x) (h.val x))
  cancel f := Subtype.ext (funext fun x => (A.fibre x).cancel (f.val x))
  cancel' f := Subtype.ext (funext fun x => (A.fibre x).cancel' (f.val x))

end GpdFam

def discrete (X : Type) : Groupoid where
  Obj := X
  Id x y := PLift (x = y)
  refl _ := ⟨rfl⟩
  symm p := ⟨p.down.symm⟩
  trans p q := ⟨p.down.trans q.down⟩
  left _ := Subsingleton.elim _ _
  right _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _
  cancel _ := Subsingleton.elim _ _
  cancel' _ := Subsingleton.elim _ _

def discreteMap {X Y : Type} (f : X → Y) : discrete X ⥤ discrete Y where
  obj := f
  map p := ⟨congrArg f p.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The original set-valued semantics embeds as discrete fibres. -/
def Family.toGpd (A : Family G) : GpdFam G where
  fibre x := discrete (A.fibre x)
  transport p := discreteMap (A.transport p)
  map_id x := congrArg discreteMap (funext (A.unit x))
  map_comp p q := congrArg discreteMap (funext (A.comp p q))

def projection (A : Family G) : total A ⥤ G where
  obj u := u.1
  map p := p.val
  map_id _ := rfl
  map_comp _ _ := rfl

namespace BZ2

/-- A section with a genuinely nonidentity pathover in a non-discrete fibre. -/
def constantB : GpdFam B where
  fibre _ := B
  transport _ := Functor.id B
  map_id _ := rfl
  map_comp _ _ := rfl

def diagonal : constantB.Section where
  val x := x
  natural p := p
  unit _ := rfl
  comp p q := (B.left (B.trans p q)).symm

example : diagonal.natural loop ≠ refl := loop_ne_refl

abbrev P : GpdFam B := (paths b).toGpd

theorem swap :
    (P.transport loop).obj refl = loop ∧ (P.transport loop).obj loop = refl :=
  ⟨rfl, rfl⟩

theorem gpd_J_loop :
    (GpdFam.J (a := b) (P.reindex (projection (paths b))) refl).val ⟨b, loop⟩ = loop :=
  rfl

theorem gpd_no_K : ¬ (∀ p : (P.fibre b).Obj, Nonempty ((P.fibre b).Id p refl)) :=
  fun h => (h loop).elim fun e => loop_ne_refl e.down

theorem gpd_no_UIP :
    ¬ (∀ p q : (P.fibre b).Obj, Nonempty ((P.fibre b).Id p q)) :=
  fun h => gpd_no_K fun p => h p refl

end BZ2
end K1.Gpd
