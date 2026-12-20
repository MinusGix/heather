import Std

/-! A small semantic fragment, independent of the syntax and the bounded set model.
Paths are data. Lean equality compares parallel paths (the Id fibres are discrete).
Composition is written in traversal order. -/
namespace K1.Gpd

structure Groupoid.{u} where
  Obj : Type u
  Id : Obj → Obj → Type u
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

structure Functor (G : Groupoid) (H : Groupoid) where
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

def Functor.comp {G : Groupoid} {H : Groupoid} {L : Groupoid} (F : G ⥤ H) (D : H ⥤ L) : G ⥤ L where
  obj x := D.obj (F.obj x)
  map p := D.map (F.map p)
  map_id x := by rw [F.map_id, D.map_id]
  map_comp p q := by rw [F.map_comp, D.map_comp]

/-- Strict transport laws compare whole functors, including their arrow maps. -/
structure GpdFam.{u,v} (G : Groupoid.{u}) where
  fibre : G.Obj → Groupoid.{v}
  transport {x y} : G.Id x y → (fibre x ⥤ fibre y)
  map_id (x) : transport (G.refl x) = Functor.id (fibre x)
  map_comp {x y z} (p : G.Id x y) (q : G.Id y z) :
    transport (G.trans p q) = (transport p).comp (transport q)

namespace GpdFam

def reindex {G : Groupoid} {H : Groupoid} (A : GpdFam H) (F : G ⥤ H) : GpdFam G where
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

/-! ## Comprehension
A pathover starts at a transported object. When transport preserves a composite
by equality of functors, the two source objects need not coincide definitionally.
The HEq lemmas below remove the resulting equality arrows before comparing
the fibre components. They never identify arbitrary parallel arrows. -/

namespace K1.Gpd
namespace GpdFam
variable {G H L : Groupoid} (A : GpdFam G)
variable {x y z : G.Obj} {u : (A.fibre x).Obj} {v : (A.fibre y).Obj}
  {w : (A.fibre z).Obj} {p : G.Id x y} {q : G.Id y z}

private theorem strip {D : Groupoid} {a b c : D.Obj} (e : a = b) (r : D.Id b c) :
    HEq (D.trans (ofEq e) r) r := by
  cases e
  exact heq_of_eq (D.left _)

private theorem mul (r : A.PathOver p u v) (s : A.PathOver q v w) :
    HEq (A.overComp r s) ((A.fibre z).trans ((A.transport q).map r) s) :=
  strip _ _

private theorem unitH (u : (A.fibre x).Obj) :
    HEq (A.overId u) ((A.fibre x).refl u) := by
  have aux {a b : (A.fibre x).Obj} (e : a = b) :
      HEq (ofEq (G := A.fibre x) e) ((A.fibre x).refl b) := by cases e; rfl
  exact aux _

private theorem changeMul {D E : Groupoid} {a a' b : D.Obj} {c : E.Obj}
    {F F' : D ⥤ E} {r : D.Id a b} {r' : D.Id a' b}
    {s : E.Id (F.obj b) c} {s' : E.Id (F'.obj b) c}
    (h : F = F') (e : a = a') (i : HEq r r') (j : HEq s s') :
    HEq (E.trans (F.map r) s) (E.trans (F'.map r') s') := by
  cases h; cases e; cases i; cases j; rfl

private theorem objId (a : (A.fibre x).Obj) :
    (A.transport (G.refl x)).obj a = a := by rw [A.map_id]; rfl

private theorem objComp (p : G.Id x y) (q : G.Id y z) (a : (A.fibre x).Obj) :
    (A.transport (G.trans p q)).obj a = (A.transport q).obj ((A.transport p).obj a) :=
  congrArg (fun F => F.obj a) (A.map_comp p q)

private theorem assocH {t : G.Obj} {d : (A.fibre t).Obj} {k : G.Id z t}
    (r : A.PathOver p u v) (s : A.PathOver q v w) (l : A.PathOver k w d) :
    HEq (A.overComp (A.overComp r s) l) (A.overComp r (A.overComp s l)) := by
  refine ((A.mul _ _).trans (changeMul rfl (A.objComp p q u) (A.mul r s) (HEq.refl l))).trans ?_
  apply HEq.trans _ ((A.mul _ _).trans
    (changeMul (A.map_comp q k) rfl (HEq.refl r) (A.mul s l))).symm
  apply heq_of_eq
  rw [(A.transport k).map_comp, (A.fibre t).assoc]
  rfl

private def back (r : A.PathOver p u v) : A.PathOver (G.symm p) v u :=
  (A.fibre x).trans ((A.transport (G.symm p)).map ((A.fibre y).symm r))
    (ofEq (((A.objComp p (G.symm p) u).symm.trans
      (congrArg (fun k => (A.transport k).obj u) (G.cancel p))).trans (A.objId u)))

private theorem cancelH (r : A.PathOver p u v) :
    HEq (A.overComp r (A.back r)) (A.overId u) := by
  apply (A.mul _ _).trans
  unfold back
  rw [← (A.fibre x).assoc, ← (A.transport _).map_comp, (A.fibre y).cancel,
    (A.transport _).map_id, (A.fibre x).left]
  apply HEq.trans _ (A.unitH u).symm
  have aux {a b : (A.fibre x).Obj} (e : a = b) :
      HEq (ofEq (G := A.fibre x) e) ((A.fibre x).refl b) := by cases e; rfl
  exact aux _

abbrev Point := Σ x, (A.fibre x).Obj
abbrev Arrow (a b : A.Point) := Σ p : G.Id a.1 b.1, A.PathOver p a.2 b.2

private def one (a : A.Point) : A.Arrow a a := ⟨_, A.overId a.2⟩
private def prod {a b c : A.Point} (f : A.Arrow a b) (g : A.Arrow b c) :
    A.Arrow a c := ⟨_, A.overComp f.2 g.2⟩
private def inv {a b : A.Point} (f : A.Arrow a b) : A.Arrow b a := ⟨_, A.back f.2⟩

private theorem leftP {a b : A.Point} (f : A.Arrow a b) :
    A.prod (A.one a) f = f := by
  refine Sigma.ext (G.left _) ((A.mul (A.overId a.2) f.2).trans ?_)
  apply (changeMul rfl (A.objId a.2) (A.unitH a.2) (HEq.refl f.2)).trans
  rw [(A.transport _).map_id, (A.fibre _).left]

private theorem rightP {a b : A.Point} (f : A.Arrow a b) :
    A.prod f (A.one b) = f := by
  refine Sigma.ext (G.right _) ((A.mul f.2 (A.overId b.2)).trans ?_)
  apply (changeMul (A.map_id _) rfl (HEq.refl f.2) (A.unitH b.2)).trans
  exact heq_of_eq ((A.fibre _).right _)

private theorem assocP {a b c d : A.Point} (f : A.Arrow a b) (g : A.Arrow b c)
    (h : A.Arrow c d) : A.prod (A.prod f g) h = A.prod f (A.prod g h) :=
  Sigma.ext (G.assoc _ _ _) (A.assocH f.2 g.2 h.2)

private theorem cancelP {a b : A.Point} (f : A.Arrow a b) :
    A.prod f (A.inv f) = A.one a := Sigma.ext (G.cancel _) (A.cancelH f.2)

/-- Grothendieck construction. The first component of an arrow is its projection. -/
def ext : Groupoid where
  Obj := A.Point
  Id := A.Arrow
  refl := A.one
  trans := A.prod
  symm := A.inv
  left := A.leftP
  right := A.rightP
  assoc := A.assocP
  cancel := A.cancelP
  cancel' := fun {a b} f => by
    have e : A.inv (A.inv f) = f := by
      calc
        _ = A.prod (A.prod f (A.inv f)) (A.inv (A.inv f)) := by rw [A.cancelP, A.leftP]
        _ = f := by rw [A.assocP, A.cancelP, A.rightP]
    have h := A.cancelP (A.inv f)
    rw [e] at h
    exact h

def proj : A.ext ⥤ G where
  obj a := a.1
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Extend a substitution by a term in the substituted family. -/
def pair (F : H ⥤ G) (a : (A.reindex F).Section) : H ⥤ A.ext where
  obj x := ⟨F.obj x, a.val x⟩
  map f := ⟨F.map f, a.natural f⟩
  map_id x := by
    refine Sigma.ext (F.map_id _) ?_
    change HEq (a.natural _) (A.overId _)
    rw [a.unit]
    exact ((A.reindex F).unitH _).trans (A.unitH _).symm
  map_comp f g := by
    refine Sigma.ext (F.map_comp f g) ?_
    change HEq (a.natural _) (A.overComp (a.natural f) (a.natural g))
    rw [a.comp]
    exact ((A.reindex F).mul _ _).trans (A.mul (a.natural f) (a.natural g)).symm

/-- The last variable in the extended context. -/
def var : (A.reindex A.proj).Section where
  val a := a.2
  natural f := f.2
  unit _ := rfl
  comp _ _ := rfl

def diag (a : A.Section) := A.pair (Functor.id G) a

/-- Substitution under a binder. -/
def lift (F : H ⥤ G) := A.pair ((A.reindex F).proj.comp F) (A.reindex F).var

theorem pair_proj (F : H ⥤ G) (a : (A.reindex F).Section) :
    (A.pair F a).comp A.proj = F := rfl

theorem pair_var (F : H ⥤ G) (a : (A.reindex F).Section) :
    A.var.reindex (A.pair F a) = a := rfl

theorem pair_eta (D : H ⥤ A.ext) :
    A.pair (D.comp A.proj) (A.var.reindex D) = D := rfl

theorem pair_subst (F : H ⥤ G) (a : (A.reindex F).Section) (D : L ⥤ H) :
    D.comp (A.pair F a) = A.pair (D.comp F) (a.reindex D) := rfl

theorem weaken_subst (B : GpdFam G) (a : A.Section) :
    (B.reindex A.proj).reindex (A.diag a) = B := rfl

variable {A} {B C : GpdFam G}

private theorem mapH {D E : Groupoid} {a a' b : D.Obj} {F F' : D ⥤ E}
    {r : D.Id a b} {r' : D.Id a' b} (h : F = F') (e : a = a') (i : HEq r r') :
    HEq (F.map r) (F'.map r') := by cases h; cases e; cases i; rfl

private theorem transH {D : Groupoid} {a a' b b' c : D.Obj}
    {r : D.Id a b} {r' : D.Id a' b'} {s : D.Id b c} {s' : D.Id b' c}
    (e : a = a') (d : b = b') (i : HEq r r') (j : HEq s s') :
    HEq (D.trans r s) (D.trans r' s') := by cases e; cases d; cases i; cases j; rfl

/-! ## Action on sections -/

namespace Hom
variable (h : Hom A B)
private theorem sq (p : G.Id x y) (u : (A.fibre x).Obj) :
    (B.transport p).obj ((h.app x).obj u) = (h.app y).obj ((A.transport p).obj u) :=
  congrArg (fun F => F.obj u) (h.natural p).symm

def act (r : A.PathOver p u v) : B.PathOver p ((h.app x).obj u) ((h.app y).obj v) :=
  (B.fibre y).trans (ofEq (h.sq p u)) ((h.app y).map r)

private theorem actH (r : A.PathOver p u v) : HEq (h.act r) ((h.app y).map r) :=
  strip _ _

private theorem actId (u : (A.fibre x).Obj) :
    h.act (A.overId u) = B.overId ((h.app x).obj u) := by
  apply eq_of_heq
  apply ((h.actH _).trans (mapH rfl (A.objId u) (A.unitH u))).trans
  rw [(h.app x).map_id]
  exact (B.unitH _).symm

private theorem actMul (r : A.PathOver p u v) (s : A.PathOver q v w) :
    h.act (A.overComp r s) = B.overComp (h.act r) (h.act s) := by
  apply eq_of_heq
  apply ((h.actH _).trans (mapH rfl (A.objComp p q u) (A.mul r s))).trans
  rw [(h.app z).map_comp]
  apply HEq.trans _ (B.mul _ _).symm
  exact transH (congrArg (fun F => F.obj ((A.transport p).obj u)) (h.natural q) |>.trans
      (congrArg (B.transport q).obj (h.sq p u).symm))
    (h.sq q v).symm
    (by
      have aux {D E : Groupoid} {a b : D.Obj} (f g : D ⥤ E) (e : f = g) (i : D.Id a b) :
          HEq (f.map i) (g.map i) := by cases e; rfl
      exact (aux _ _ (h.natural q) r).trans (mapH rfl (h.sq p u) (h.actH r)).symm)
    (h.actH s).symm

/-- Apply a strict map of families to the values and chosen arrows of a section. -/
def push (a : A.Section) : B.Section where
  val x := (h.app x).obj (a.val x)
  natural p := h.act (a.natural p)
  unit x := by rw [a.unit, h.actId]
  comp p q := by rw [a.comp, h.actMul]

private theorem pushId (a : A.Section) : (id A).push a = a := by
  have e : ∀ {x y} (p : G.Id x y), (id A).act (a.natural p) = a.natural p :=
    fun p => eq_of_heq ((id A).actH (a.natural p))
  unfold push
  simp only [e]
  rfl

end Hom

/-- Transport a family along a natural transformation of substitutions. -/
def slide (M : GpdFam G) {F D : H ⥤ G} (t : ∀ x, G.Id (F.obj x) (D.obj x))
    (h : ∀ {x y} (p : H.Id x y), G.trans (F.map p) (t y) = G.trans (t x) (D.map p)) :
    Hom (M.reindex F) (M.reindex D) where
  app x := M.transport (t x)
  natural p := (M.map_comp _ _).symm.trans
    ((congrArg M.transport (h p)).trans (M.map_comp _ _))

private theorem undo {x y z : G.Obj} (p : G.Id x y) (q : G.Id y z) :
    G.symm (G.trans p q) = G.trans (G.symm q) (G.symm p) := by
  have e := G.cancel' (G.trans p q)
  generalize G.symm (G.trans p q) = r at *
  calc
    _ = G.trans (G.trans r (G.trans p q)) (G.trans (G.symm q) (G.symm p)) := by
      rw [G.assoc, G.assoc p, ← G.assoc q, G.cancel, G.left, G.cancel, G.right]
    _ = _ := by rw [e, G.left]

private theorem mapInv (F : G ⥤ H) (p : G.Id x y) :
    F.map (G.symm p) = H.symm (F.map p) := by
  calc
    _ = H.trans (H.trans (F.map (G.symm p)) (F.map p)) (H.symm (F.map p)) := by
      rw [H.assoc, H.cancel, H.right]
    _ = _ := by rw [← F.map_comp, G.cancel', F.map_id, H.left]

/-! ## Identity with a moving basepoint -/

private def conj {D E : Groupoid} (F : D ⥤ E) {a b : D.Obj} {c d : E.Obj}
    (r : E.Id (F.obj a) c) (s : E.Id (F.obj b) d) (i : D.Id a b) :=
  E.trans (E.symm r) (E.trans (F.map i) s)

private theorem conjId {D : Groupoid} {a b : D.Obj} (F : D ⥤ D) (e : F = Functor.id D)
    (r : D.Id (F.obj a) a) (s : D.Id (F.obj b) b)
    (h : HEq r (D.refl a)) (k : HEq s (D.refl b)) (i : D.Id a b) :
    conj F r s i = i := by
  cases e
  have u : r = D.refl a := eq_of_heq h
  have v : s = D.refl b := eq_of_heq k
  unfold conj
  rw [u, v]
  change D.trans (D.symm (D.refl a)) (D.trans i (D.refl b)) = i
  rw [D.right, ← D.right (D.symm _), D.cancel', D.left]

private theorem conjMul {D E T : Groupoid} {a b : D.Obj} {c d : E.Obj} {l m : T.Obj}
    (F : D ⥤ E) (K : E ⥤ T) (U : D ⥤ T) (e : U = F.comp K)
    (r : E.Id (F.obj a) c) (s : E.Id (F.obj b) d)
    (t : T.Id (K.obj c) l) (j : T.Id (K.obj d) m)
    (v : T.Id (U.obj a) l) (w : T.Id (U.obj b) m)
    (h : HEq v (T.trans (K.map r) t)) (k : HEq w (T.trans (K.map s) j)) (i : D.Id a b) :
    conj U v w i = conj K t j (conj F r s i) := by
  cases e
  cases h
  cases k
  simp only [conj, Functor.comp, undo, Functor.map_comp, mapInv, Groupoid.assoc]

variable (A)
def pathsAt (a : A.Section) : Family A.ext where
  fibre u := (A.fibre u.1).Id (a.val u.1) u.2
  transport f i := conj (A.transport f.1) (a.natural f.1) f.2 i
  unit _ i := conjId _ (A.map_id _) _ _
    ((heq_of_eq (a.unit _)).trans (A.unitH _)) (A.unitH _) i
  comp f g i := conjMul _ _ _ (A.map_comp f.1 g.1) _ _ _ _ _ _
    ((heq_of_eq (a.comp f.1 g.1)).trans (A.mul _ _)) (A.mul f.2 g.2) i

/-- At (γ, y) the objects are arrows from a(γ) to y. Use A.var as the
basepoint over Γ.A to obtain the two-variable identity type. -/
def Id (a : A.Section) := (A.pathsAt a).toGpd

def refl (a : A.Section) : ((A.Id a).reindex (A.diag a)).Section :=
  strictSection _ (fun x => (A.fibre x).refl (a.val x)) fun {x y} p => by
    change conj (A.transport p) (a.natural p) (a.natural p) _ = _
    unfold conj
    rw [(A.transport p).map_id, (A.fibre y).left, (A.fibre y).cancel']

def introId (a : A.Section) := (A.Id a).pair (A.diag a) (A.refl a)

def forget (a : A.Section) := (A.Id a).proj.comp A.proj

def vert {b : (A.fibre x).Obj} (i : (A.fibre x).Id u b) :
    A.ext.Id ⟨x,u⟩ ⟨x,b⟩ := ⟨G.refl x, (A.fibre x).trans (A.overId u) i⟩

private theorem vertH {b : (A.fibre x).Obj} (i : (A.fibre x).Id u b) :
    HEq (A.vert i).2 i := strip _ _

private theorem vertId (u : (A.fibre x).Obj) :
    A.vert ((A.fibre x).refl u) = A.ext.refl ⟨x,u⟩ :=
  Sigma.ext rfl (heq_of_eq ((A.fibre x).right _))

private theorem vertLeft {b : (A.fibre x).Obj} (i : (A.fibre x).Id b u)
    (r : A.PathOver p u v) :
    HEq (A.overComp (A.vert i).2 r) ((A.fibre y).trans ((A.transport p).map i) r) :=
  (A.mul _ _).trans (changeMul rfl (A.objId _) (A.vertH i) (HEq.refl r))

private theorem vertRight {b : (A.fibre y).Obj} (r : A.PathOver p u v)
    (i : (A.fibre y).Id v b) : HEq (A.overComp r (A.vert i).2) ((A.fibre y).trans r i) :=
  (A.mul _ _).trans (changeMul (A.map_id _) rfl (HEq.refl r) (A.vertH i))

def incl (x : G.Obj) : A.fibre x ⥤ A.ext where
  obj u := ⟨x,u⟩
  map i := A.vert i
  map_id := A.vertId
  map_comp i j := Sigma.ext (G.left _).symm
    ((A.vertH _).trans ((A.vertRight (A.vert i).2 j).trans
      (transH (A.objId _) rfl (A.vertH i) (HEq.refl j))).symm)

variable (a : A.Section)
private theorem thin {s t : (A.Id a).ext.Obj} {f g : (A.Id a).ext.Id s t}
    (h : f.1 = g.1) : f = g := by
  obtain ⟨p,r⟩ := f
  obtain ⟨q,s⟩ := g
  change p = q at h
  cases h
  cases r; cases s; rfl

/-- From (γ, a(γ), refl) to (γ, y, i) over the identity of γ. -/
def ray (t : (A.Id a).ext.Obj) :
    (A.Id a).ext.Id ((A.introId a).obj ((A.forget a).obj t)) t :=
  ⟨A.vert t.2, ⟨by
    change conj (A.transport (G.refl t.1.1)) (a.natural _) (A.vert t.2).2
      ((A.fibre _).refl _) = t.2
    unfold conj
    rw [a.unit, (A.transport _).map_id, (A.fibre _).left]
    change (A.fibre _).trans _ ((A.fibre _).trans (A.overId _) t.2) = _
    rw [← (A.fibre _).assoc, (A.fibre _).cancel', (A.fibre _).left]⟩⟩

private theorem rayNat {s t : (A.Id a).ext.Obj} (f : (A.Id a).ext.Id s t) :
    (A.Id a).ext.trans ((A.introId a).map ((A.forget a).map f)) (A.ray a t) =
      (A.Id a).ext.trans (A.ray a s) f := by
  apply A.thin a
  refine Sigma.ext ((G.right f.1.1).trans (G.left _).symm) ?_
  apply (A.vertRight (a.natural f.1.1) t.2).trans
  apply HEq.trans _ (A.vertLeft s.2 f.1.2).symm
  have h : conj (A.transport f.1.1) (a.natural f.1.1) f.1.2 s.2 = t.2 := f.2.down
  apply heq_of_eq
  refine (congrArg ((A.fibre _).trans (a.natural f.1.1)) h.symm).trans ?_
  unfold conj
  rw [← (A.fibre _).assoc, (A.fibre _).cancel, (A.fibre _).left]

/-- Dependent elimination by transport along the natural family of rays. -/
def depJ (M : GpdFam (A.Id a).ext) (c : (M.reindex (A.introId a)).Section) : M.Section :=
  (M.slide (F := (A.forget a).comp (A.introId a)) (D := Functor.id _)
    (A.ray a) (A.rayNat a)).push (c.reindex (A.forget a))

private theorem homEq {f g : Hom B C} (e : ∀ x, f.app x = g.app x) : f = g := by
  cases f; cases g
  congr
  exact funext e

theorem depJ_refl (M : GpdFam (A.Id a).ext) (c : (M.reindex (A.introId a)).Section) :
    (A.depJ a M c).reindex (A.introId a) = c := by
  let h := M.slide (F := (A.forget a).comp (A.introId a)) (D := Functor.id _)
    (A.ray a) (A.rayNat a)
  have e : h.reindex (A.introId a) = Hom.id (M.reindex (A.introId a)) := by
    apply homEq
    intro x
    have r : A.ray a ((A.introId a).obj x) = (A.Id a).ext.refl _ :=
      A.thin a (A.vertId (a.val x))
    exact (congrArg M.transport r).trans (M.map_id _)
  exact (congrArg (fun k => Hom.push k c) e).trans (Hom.pushId c)

theorem Id_subst (F : H ⥤ G) :
    (A.Id a).reindex (A.lift F) = (A.reindex F).Id (a.reindex F) := rfl

def liftId (F : H ⥤ G) :
    ((A.reindex F).Id (a.reindex F)).ext ⥤ (A.Id a).ext :=
  (A.Id a).lift (A.lift F)

theorem refl_subst (F : H ⥤ G) :
    (A.refl a).reindex F = (A.reindex F).refl (a.reindex F) := rfl

private theorem liftVert (F : H ⥤ G) {x : H.Obj} {u v : (A.fibre (F.obj x)).Obj}
    (i : (A.fibre (F.obj x)).Id u v) :
    (A.lift F).map ((A.reindex F).vert i) = A.vert i :=
  Sigma.ext (F.map_id _) (((A.reindex F).vertH i).trans (A.vertH i).symm)

theorem depJ_subst (M : GpdFam (A.Id a).ext) (c : (M.reindex (A.introId a)).Section)
    (F : H ⥤ G) :
    (A.depJ a M c).reindex (A.liftId a F) =
      (A.reindex F).depJ (a.reindex F) (M.reindex (A.liftId a F)) (c.reindex F) := by
  let h := M.slide (F := (A.forget a).comp (A.introId a)) (D := Functor.id _)
    (A.ray a) (A.rayNat a)
  let D := A.reindex F
  let b := a.reindex F
  let k := (M.reindex (A.liftId a F)).slide (F := (D.forget b).comp (D.introId b))
    (D := Functor.id _) (D.ray b) (D.rayNat b)
  have e : h.reindex (A.liftId a F) = k := by
    apply homEq
    intro t
    exact congrArg M.transport (A.thin a (A.liftVert F t.2).symm)
  exact congrArg (fun l => Hom.push l ((c.reindex F).reindex (D.forget b))) e

end GpdFam

namespace BZ2
abbrev loops := (constantB.Id diagonal).reindex (constantB.diag diagonal)
def loopPoint : (constantB.Id diagonal).ext.Obj := ⟨⟨b,b⟩,loop⟩

/-- Eliminate into the weakened path family itself. -/
def recover := constantB.depJ diagonal
  ((constantB.Id diagonal).reindex (constantB.Id diagonal).proj)
  (constantB.refl diagonal)

theorem ctx_J_loop : recover.val loopPoint = loop := rfl

theorem ctx_no_K : ¬ (∀ p : (loops.fibre b).Obj,
    Nonempty ((loops.fibre b).Id p (recover.val ((constantB.introId diagonal).obj b)))) :=
  fun h => (h (recover.val loopPoint)).elim fun e => loop_ne_refl e.down

theorem ctx_no_UIP : ¬ (∀ p q : (loops.fibre b).Obj,
    Nonempty ((loops.fibre b).Id p q)) :=
  fun h => ctx_no_K fun p => h p _

end BZ2
end K1.Gpd

namespace K1.Gpd.GpdFam
variable {G H L : Groupoid} (A : GpdFam G) {x y z : G.Obj}

/-! ## Dependent sums -/

/-- Lift p with identity fibre component. -/
def cart (p : G.Id x y) (u : (A.fibre x).Obj) :
    A.ext.Id ⟨x,u⟩ ⟨y,(A.transport p).obj u⟩ := ⟨p,(A.fibre y).refl _⟩

private theorem cartNat (p : G.Id x y) {u v : (A.fibre x).Obj} (i : (A.fibre x).Id u v) :
    A.ext.trans (A.vert i) (A.cart p v) =
      A.ext.trans (A.cart p u) (A.vert ((A.transport p).map i)) := by
  refine Sigma.ext ((G.left _).trans (G.right _).symm) ?_
  apply (A.vertLeft i (A.cart p v).2).trans
  apply HEq.trans _ (A.vertRight (A.cart p u).2 _).symm
  exact heq_of_eq (((A.fibre y).right _).trans ((A.fibre y).left _).symm)

private theorem sigEq {D : Type _} {T : D → Type _} {a b : D} {i : T a} {j : T b}
    (h : Sigma.mk a i = Sigma.mk b j) : HEq i j := by cases h; rfl

private theorem cartId (u : (A.fibre x).Obj) :
    HEq (A.cart (G.refl x) u) (A.ext.refl ⟨x,u⟩) := by
  have aux (v : (A.fibre x).Obj) (e : (A.transport (G.refl x)).obj u = v) :
      HEq (A.cart (G.refl x) u)
        (show A.ext.Id ⟨x,u⟩ ⟨x,v⟩ from ⟨G.refl x, ofEq e⟩) := by cases e; rfl
  exact aux _ (A.objId u)

private theorem cartMul (p : G.Id x y) (q : G.Id y z) (u : (A.fibre x).Obj) :
    HEq (A.cart (G.trans p q) u)
      (A.ext.trans (A.cart p u) (A.cart q ((A.transport p).obj u))) := by
  have aux (v : (A.fibre z).Obj) (e : (A.transport (G.trans p q)).obj u = v) :
      HEq (A.cart (G.trans p q) u)
        (show A.ext.Id ⟨x,u⟩ ⟨z,v⟩ from ⟨G.trans p q, ofEq e⟩) := by cases e; rfl
  apply (aux _ (A.objComp p q u)).trans
  apply heq_of_eq
  refine Sigma.ext rfl ?_
  change HEq _ (A.overComp (p := p) (q := q) (u := u) ((A.fibre y).refl _) ((A.fibre z).refl _))
  unfold overComp
  rw [(A.transport q).map_id, (A.fibre z).right, (A.fibre z).right]

variable {A}
private theorem actComp {B C : GpdFam G} (h : Hom A B) (k : Hom B C)
    {u : (A.fibre x).Obj} {v : (A.fibre y).Obj} {p : G.Id x y} (r : A.PathOver p u v) :
    (h.comp k).act r = k.act (h.act r) :=
  eq_of_heq (((h.comp k).actH r).trans
    ((k.actH _).trans (mapH rfl (h.sq p u) (h.actH r))).symm)

private def direct {B : GpdFam H} (F : G ⥤ H) (h : Hom A (B.reindex F)) :
    A.ext ⥤ B.ext :=
  B.pair (A.proj.comp F) ((h.reindex A.proj).push A.var)

private theorem directId : direct (B := A) (Functor.id G) (Hom.id A) = Functor.id A.ext := by
  change A.pair A.proj ((Hom.id _).push A.var) = _
  rw [Hom.pushId]
  rfl

private theorem directComp {B : GpdFam H} {C : GpdFam L}
    (F : G ⥤ H) (D : H ⥤ L) (h : Hom A (B.reindex F)) (k : Hom B (C.reindex D)) :
    direct (B := C) (F.comp D) (h.comp (k.reindex F)) =
      (direct (B := B) F h).comp (direct (B := C) D k) := by
  unfold direct pair Functor.comp
  congr 1
  funext a b f
  exact Sigma.ext rfl (heq_of_eq (actComp h (k.reindex F) f.2))

private theorem directEq {B : GpdFam H} {F D : G ⥤ H}
    {h : Hom A (B.reindex F)} {k : Hom A (B.reindex D)}
    (e : F = D) (d : ∀ x, HEq (h.app x) (k.app x)) :
    direct (B := B) F h = direct D k := by
  cases e
  rw [homEq (f := h) (g := k) (fun x => eq_of_heq (d x))]

private theorem trH (B : GpdFam G) {x' y' : G.Obj} {f : G.Id x y} {g : G.Id x' y'}
    (e : x = x') (d : y = y') (h : HEq f g) : HEq (B.transport f) (B.transport g) := by
  cases e; cases d; cases h; rfl

variable (A) (B : GpdFam A.ext)
abbrev slice (x : G.Obj) := B.reindex (A.incl x)

def forward (p : G.Id x y) :
    Hom (A.slice B x) ((A.slice B y).reindex (A.transport p)) :=
  B.slide (F := A.incl x) (D := (A.transport p).comp (A.incl y))
    (A.cart p) (A.cartNat p)

/-- Extend each fibre by the restriction of B. Transport the second component
along the chosen lift of the first. -/
def SigmaTy : GpdFam G where
  fibre x := (A.slice B x).ext
  transport p := direct (B := A.slice B _) (A.transport p) (A.forward B p)
  map_id x := by
    apply Eq.trans _ directId
    apply directEq (A.map_id x)
    intro u
    exact (trH B rfl (congrArg (fun v => Sigma.mk x v) (A.objId u)) (A.cartId u)).trans
      (heq_of_eq (B.map_id _))
  map_comp p q := by
    apply Eq.trans _ (directComp _ _ (A.forward B p) (A.forward B q))
    apply directEq (A.map_comp p q)
    intro u
    exact (trH B rfl (congrArg (fun v => Sigma.mk _ v) (A.objComp p q u))
      (A.cartMul p q u)).trans (heq_of_eq (B.map_comp _ _))

private theorem liftIncl (F : H ⥤ G) (x : H.Obj) :
    ((A.reindex F).incl x).comp (A.lift F) = A.incl (F.obj x) := by
  unfold incl Functor.comp
  congr 1
  funext a b i
  exact A.liftVert F i


private theorem famEq {U V : GpdFam G} (e : ∀ x, U.fibre x = V.fibre x)
    (d : ∀ {x y} (p : G.Id x y), HEq (U.transport p) (V.transport p)) : U = V := by
  cases U; cases V
  cases funext e
  congr 1
  funext x y p
  exact eq_of_heq (d p)

private theorem directH {D E : GpdFam H} {C : GpdFam G} {F : G ⥤ H}
    {h : Hom A (D.reindex F)} {k : Hom C (E.reindex F)}
    (a : A = C) (b : D = E) (d : ∀ x, HEq (h.app x) (k.app x)) :
    HEq (direct (B := D) F h) (direct (B := E) F k) := by
  cases a; cases b
  exact heq_of_eq (directEq rfl d)

private theorem sliceSub (F : H ⥤ G) (x : H.Obj) :
    A.slice B (F.obj x) = (A.reindex F).slice (B.reindex (A.lift F)) x :=
  congrArg B.reindex (A.liftIncl F x).symm

theorem Sigma_subst (F : H ⥤ G) :
    (A.SigmaTy B).reindex F = (A.reindex F).SigmaTy (B.reindex (A.lift F)) := by
  apply famEq (fun x => congrArg ext (A.sliceSub B F x))
  intro x y p
  exact directH _ (h := A.forward B (F.map p))
    (k := (A.reindex F).forward (B.reindex (A.lift F)) p)
    (A.sliceSub B F x) (A.sliceSub B F y) (fun _ => HEq.rfl)

private theorem split {u : (A.fibre x).Obj} {v : (A.fibre y).Obj} {p : G.Id x y}
    (i : A.PathOver p u v) :
    A.ext.trans (A.cart p u) (A.vert i) = (show A.ext.Id ⟨x,u⟩ ⟨y,v⟩ from ⟨p,i⟩) :=
  Sigma.ext (G.right _) ((A.vertRight (A.cart p u).2 i).trans
    (heq_of_eq ((A.fibre y).left _)))

private theorem factor {s t : A.ext.Obj} (f : A.ext.Id s t) :
    B.transport f = (B.transport (A.cart f.1 s.2)).comp (B.transport (A.vert f.2)) :=
  (congrArg B.transport (A.split f.2).symm).trans (B.map_comp _ _)

private theorem components {D : GpdFam G} {a b c : D.ext.Obj}
    {f : D.ext.Id a c} {g : D.ext.Id b c} (e : a = b) (h : HEq f g) :
    HEq f.1 g.1 ∧ HEq f.2 g.2 := by cases e; cases h; exact ⟨HEq.rfl, HEq.rfl⟩

private theorem sigUnit {x : G.Obj} (u : ((A.SigmaTy B).fibre x).Obj) :
    HEq ((A.SigmaTy B).overId u).1 (A.overId u.1) ∧
    HEq ((A.SigmaTy B).overId u).2 (@overId A.ext ⟨x,u.1⟩ B u.2) := by
  have h := components (D := A.slice B x) ((A.SigmaTy B).objId u) ((A.SigmaTy B).unitH u)
  exact ⟨h.1.trans (A.unitH _).symm,
    h.2.trans (((A.slice B x).unitH _).trans (B.unitH _).symm)⟩

private theorem sigMul {p : G.Id x y} {q : G.Id y z}
    {u : ((A.SigmaTy B).fibre x).Obj} {v : ((A.SigmaTy B).fibre y).Obj}
    {w : ((A.SigmaTy B).fibre z).Obj}
    (r : (A.SigmaTy B).PathOver p u v) (s : (A.SigmaTy B).PathOver q v w) :
    HEq ((A.SigmaTy B).overComp r s).1 (A.overComp (p := p) (q := q) (u := u.1)
      (v := v.1) (w := w.1) r.1 s.1) ∧
    HEq ((A.SigmaTy B).overComp r s).2
      ((B.fibre ⟨z,w.1⟩).trans ((B.transport (A.vert s.1)).map
        ((B.transport (A.cart q v.1)).map r.2)) s.2) := by
  have h := components (D := A.slice B z) ((A.SigmaTy B).objComp p q u)
    ((A.SigmaTy B).mul r s)
  refine ⟨h.1.trans (A.mul _ _).symm, h.2.trans ?_⟩
  let k := A.forward B q
  have l := Hom.actH (G := A.fibre y) (A := A.slice B y) (p := r.1)
    (u := (B.transport (A.cart p u.1)).obj u.2) (v := v.2) k r.2
  apply ((A.slice B z).mul (p := (A.transport q).map r.1) (q := s.1)
    (u := (B.transport (A.cart q _)).obj ((B.transport (A.cart p u.1)).obj u.2))
    (v := (B.transport (A.cart q v.1)).obj v.2) (w := w.2) _ s.2).trans
  exact changeMul rfl (k.sq _ _) l (HEq.refl s.2)

private def adjust {D : Groupoid} {a b c : D.Obj} (e : a = b) (r : D.Id b c) : D.Id a c :=
  D.trans (ofEq e) r

private theorem adjustH {D : Groupoid} {a b c : D.Obj} (e : a = b) (r : D.Id b c) :
    HEq (adjust e r) r := strip _ _

variable (a : A.Section)
private theorem diagFactor (p : G.Id x y) (u : (B.fibre ⟨x,a.val x⟩).Obj) :
    (B.transport ((A.diag a).map p)).obj u =
      (B.transport (A.vert (a.natural p))).obj ((B.transport (A.cart p (a.val x))).obj u) :=
  congrArg (fun F => F.obj u) (A.factor B ((A.diag a).map p))

private theorem sigComp {p : G.Id x y} {q : G.Id y z}
    {u : (B.fibre ⟨x,a.val x⟩).Obj} {v : (B.fibre ⟨y,a.val y⟩).Obj}
    {w : (B.fibre ⟨z,a.val z⟩).Obj}
    (r : (A.SigmaTy B).PathOver p ⟨a.val x,u⟩ ⟨a.val y,v⟩)
    (s : (A.SigmaTy B).PathOver q ⟨a.val y,v⟩ ⟨a.val z,w⟩)
    (i : (B.reindex (A.diag a)).PathOver p u v)
    (j : (B.reindex (A.diag a)).PathOver q v w)
    (e : r.1 = a.natural p) (d : s.1 = a.natural q) (m : HEq r.2 i) (n : HEq s.2 j) :
    HEq ((A.SigmaTy B).overComp r s).2 ((B.reindex (A.diag a)).overComp i j) := by
  apply (A.sigMul B r s).2.trans
  apply HEq.trans _ ((B.reindex (A.diag a)).mul i j).symm
  have aux {x y : G.Obj} (p : G.Id x y) (f : A.PathOver p (a.val x) (a.val y)) (e : f = a.natural p) :
      (B.transport (A.cart p (a.val x))).comp (B.transport (A.vert f)) =
        B.transport ((A.diag a).map p) := by rw [e]; exact (A.factor B _).symm
  exact changeMul (aux q s.1 d) (congrArg (fun F => F.obj u) (aux p r.1 e)) m n

private theorem sectionEq {D : GpdFam G} {s t : D.Section} (e : ∀ x, s.val x = t.val x)
    (h : ∀ {x y} (p : G.Id x y), HEq (s.natural p) (t.natural p)) : s = t := by
  cases s; cases t
  cases funext e
  congr 1
  funext x y p
  exact eq_of_heq (h p)

/-- Pair terms using the factorization of a diagonal arrow into cart and vert. -/
def pack (b : (B.reindex (A.diag a)).Section) : (A.SigmaTy B).Section where
  val x := ⟨a.val x,b.val x⟩
  natural p := ⟨a.natural p, adjust (A.diagFactor B a p _).symm (b.natural p)⟩
  unit x := by
    have h := A.sigUnit B (x := x) ⟨a.val x,b.val x⟩
    exact Sigma.ext ((a.unit _).trans (eq_of_heq h.1.symm))
      ((adjustH _ _).trans ((heq_of_eq (b.unit x)).trans
        (((B.reindex (A.diag a)).unitH _).trans ((B.unitH _).symm.trans h.2.symm))))
  comp p q := by
    apply Sigma.ext
    · apply Eq.trans (a.comp p q); symm; apply eq_of_heq; exact (A.sigMul B _ _).1
    · exact (adjustH _ _).trans ((heq_of_eq (b.comp p q)).trans
        (A.sigComp B a _ _ _ _ rfl rfl (adjustH _ _) (adjustH _ _)).symm)

variable (s : (A.SigmaTy B).Section)
def fst : A.Section where
  val x := (s.val x).1
  natural p := (s.natural p).1
  unit x := by rw [s.unit]; exact eq_of_heq (A.sigUnit B _).1
  comp p q := by rw [s.comp]; exact eq_of_heq (A.sigMul B _ _).1

def snd : (B.reindex (A.diag (A.fst B s))).Section where
  val x := (s.val x).2
  natural p := adjust (A.diagFactor B (A.fst B s) p _) (s.natural p).2
  unit x := by
    apply eq_of_heq
    apply (adjustH _ _).trans
    apply (sigEq (s.unit x)).trans
    exact (A.sigUnit B _).2.trans ((B.unitH _).trans
      ((B.reindex (A.diag (A.fst B s))).unitH _).symm)
  comp p q := by
    apply eq_of_heq
    apply (adjustH _ _).trans
    apply (sigEq (s.comp p q)).trans
    exact A.sigComp B (A.fst B s) (s.natural p) (s.natural q) _ _ rfl rfl
      (adjustH _ _).symm (adjustH _ _).symm

theorem fst_pack (b : (B.reindex (A.diag a)).Section) :
    A.fst B (A.pack B a b) = a := rfl

theorem snd_pack (b : (B.reindex (A.diag a)).Section) :
    A.snd B (A.pack B a b) = b := by
  refine sectionEq (fun _ => rfl) ?_
  intro x y p
  exact (adjustH _ _).trans (adjustH _ _)

theorem pack_eta : A.pack B (A.fst B s) (A.snd B s) = s := by
  refine sectionEq (fun _ => rfl) ?_
  intro x y p
  exact heq_of_eq (Sigma.ext rfl ((adjustH _ _).trans (adjustH _ _)))

end K1.Gpd.GpdFam

namespace K1.Gpd.GpdFam
variable {G H L : Groupoid} {A B C : GpdFam G} {x y z : G.Obj}

/-! ## Dependent products -/

/-- Restrict sections along F, then push them along h. -/
private def indirect (F : H ⥤ G) {D : GpdFam H} (h : Hom (A.reindex F) D) :
    A.pi ⥤ D.pi where
  obj s := h.push (s.reindex F)
  map := fun {s t} m => ⟨fun x => (h.app x).map (m.val (F.obj x)), fun {x y} p => by
    apply eq_of_heq
    apply (transH (h.sq p _) rfl (h.actH ((s.reindex F).natural p))
      (HEq.refl ((h.app y).map (m.val (F.obj y))))).trans
    rw [← (h.app y).map_comp]
    change HEq ((h.app y).map ((A.fibre _).trans (s.natural (F.map p)) _)) _
    rw [m.property]
    apply (heq_of_eq ((h.app y).map_comp ((A.transport (F.map p)).map (m.val (F.obj x)))
      (t.natural (F.map p)))).trans
    exact transH (h.sq p _).symm (h.sq p _).symm
      (by
        have aux {X Y : Groupoid} {a b : X.Obj} {f g : X ⥤ Y} (e : f = g) (i : X.Id a b) :
            HEq (f.map i) (g.map i) := by cases e; rfl
        exact aux (h.natural p) (m.val (F.obj x)))
      (h.actH ((t.reindex F).natural p)).symm⟩
  map_id _ := Subtype.ext (funext fun x => (h.app x).map_id _)
  map_comp _ _ := Subtype.ext (funext fun x => (h.app x).map_comp _ _)

private theorem funEq {F D : G ⥤ H} (e : ∀ x, F.obj x = D.obj x)
    (h : ∀ {x y} (p : G.Id x y), HEq (F.map p) (D.map p)) : F = D := by
  cases F; cases D
  cases funext e
  congr 1
  funext x y p
  exact eq_of_heq (h p)

private theorem mods {s t u v : A.Section} {f : A.Modification s t} {g : A.Modification u v}
    (e : s = u) (d : t = v) (m : ∀ x, HEq (f.val x) (g.val x)) : HEq f g := by
  cases e; cases d
  exact heq_of_eq (Subtype.ext (funext fun x => eq_of_heq (m x)))

private theorem indirectId :
    indirect (A := A) (Functor.id G) (Hom.id A) = Functor.id A.pi := by
  apply funEq (fun s => Hom.pushId s)
  intro s t m
  exact mods (Hom.pushId s) (Hom.pushId t) (fun _ => HEq.rfl)

private theorem indirectComp {D : GpdFam H} {E : GpdFam L}
    (F : H ⥤ G) (K : L ⥤ H) (h : Hom (A.reindex F) D) (k : Hom (D.reindex K) E) :
    indirect (A := A) (K.comp F) ((h.reindex K).comp k) =
      (indirect (A := A) F h).comp (indirect (A := D) K k) := by
  have e (s : A.Section) : ((h.reindex K).comp k).push (s.reindex (K.comp F)) =
      k.push ((h.push (s.reindex F)).reindex K) := by
    refine sectionEq (fun _ => rfl) ?_
    intro x y p
    exact heq_of_eq (actComp (h.reindex K) k ((s.reindex (K.comp F)).natural p))
  apply funEq e
  intro s t m
  exact mods (e s) (e t) (fun _ => HEq.rfl)

private theorem indirectH {D E : GpdFam H} {F K : H ⥤ G}
    {h : Hom (A.reindex F) D} {k : Hom (C.reindex K) E}
    (a : A = C) (b : D = E) (e : F = K) (d : ∀ x, HEq (h.app x) (k.app x)) :
    HEq (indirect (A := A) F h) (indirect (A := C) K k) := by
  cases a; cases b; cases e
  rw [homEq (f := h) (g := k) (fun x => eq_of_heq (d x))]

private theorem twice (p : G.Id x y) : G.symm (G.symm p) = p := by
  calc
    _ = G.trans (G.trans p (G.symm p)) (G.symm (G.symm p)) := by rw [G.cancel, G.left]
    _ = _ := by rw [G.assoc, G.cancel, G.right]

private theorem invId (x : G.Obj) : G.symm (G.refl x) = G.refl x :=
  (G.left _).symm.trans (G.cancel _)

variable (A) (T : GpdFam A.ext)
def rev (p : G.Id x y) := A.transport (G.symm p)
/-- Lift p with prescribed target by inverting a lift of its inverse. -/
def ret (p : G.Id x y) (v : (A.fibre y).Obj) :
    A.ext.Id ⟨x,(A.rev p).obj v⟩ ⟨y,v⟩ :=
  A.ext.symm (A.cart (G.symm p) v)

private theorem retNat (p : G.Id x y) {v w : (A.fibre y).Obj} (i : (A.fibre y).Id v w) :
    A.ext.trans (A.vert ((A.rev p).map i)) (A.ret p w) =
      A.ext.trans (A.ret p v) (A.vert i) := by
  unfold ret rev
  apply Eq.trans _ (by rw [A.ext.assoc, A.ext.cancel, A.ext.right] :
    A.ext.trans (A.ext.symm (A.cart (G.symm p) v))
      (A.ext.trans (A.ext.trans (A.vert i) (A.cart (G.symm p) w)) (A.ext.symm (A.cart (G.symm p) w))) = _)
  rw [A.cartNat, ← A.ext.assoc, ← A.ext.assoc, A.ext.cancel', A.ext.left]

def backward (p : G.Id x y) :
    Hom ((A.slice T x).reindex (A.rev p)) (A.slice T y) :=
  T.slide (F := (A.rev p).comp (A.incl x)) (D := A.incl y)
    (A.ret p) (A.retNat p)

private theorem invH {u v w : G.Obj} {f : G.Id u v} {g : G.Id u w}
    (e : v = w) (h : HEq f g) : HEq (G.symm f) (G.symm g) := by cases e; cases h; rfl

private theorem revId (x : G.Obj) : A.rev (G.refl x) = Functor.id (A.fibre x) := by
  unfold rev; rw [invId, A.map_id]

private theorem revMul (p : G.Id x y) (q : G.Id y z) :
    A.rev (G.trans p q) = (A.rev q).comp (A.rev p) := by
  unfold rev; rw [undo, A.map_comp]

private theorem retId (u : (A.fibre x).Obj) :
    HEq (A.ret (G.refl x) u) (A.ext.refl ⟨x,u⟩) := by
  have aux (p : G.Id x x) (e : p = G.refl x) :
      HEq (A.ext.symm (A.cart p u)) (A.ext.refl ⟨x,u⟩) := by
    cases e
    exact (invH (congrArg (fun v => Sigma.mk x v) (A.objId u)) (A.cartId u)).trans
      (heq_of_eq (invId _))
  exact aux _ (invId _)

private theorem retMul (p : G.Id x y) (q : G.Id y z) (u : (A.fibre z).Obj) :
    HEq (A.ret (G.trans p q) u)
      (A.ext.trans (A.ret p ((A.rev q).obj u)) (A.ret q u)) := by
  have aux (k : G.Id z x) (e : k = G.trans (G.symm q) (G.symm p)) :
      HEq (A.ext.symm (A.cart k u))
        (A.ext.trans (A.ret p ((A.rev q).obj u)) (A.ret q u)) := by
    cases e
    exact (invH (congrArg (fun v => Sigma.mk x v) (A.objComp _ _ u))
      (A.cartMul (G.symm q) (G.symm p) u)).trans (heq_of_eq (undo _ _))
  exact aux _ (undo p q)

/-- The section groupoid of the restriction of T to each fibre. -/
def PiTy : GpdFam G where
  fibre x := (A.slice T x).pi
  transport p := indirect (A := A.slice T _) (A.rev p) (A.backward T p)
  map_id x := by
    apply Eq.trans _ indirectId
    apply eq_of_heq
    apply indirectH rfl rfl (A.revId x)
    intro u
    exact (trH T (congrArg (fun v => Sigma.mk x v)
      (congrArg (fun F => F.obj u) (A.revId x))) rfl (A.retId u)).trans (heq_of_eq (T.map_id _))
  map_comp p q := by
    apply Eq.trans _ (indirectComp _ _ (A.backward T p) (A.backward T q))
    apply eq_of_heq
    apply indirectH rfl rfl (A.revMul p q)
    intro u
    exact (trH T (congrArg (fun v => Sigma.mk _ v)
      (congrArg (fun F => F.obj u) (A.revMul p q))) rfl (A.retMul p q u)).trans
      (heq_of_eq (T.map_comp _ _))

theorem Pi_subst (F : H ⥤ G) :
    (A.PiTy T).reindex F = (A.reindex F).PiTy (T.reindex (A.lift F)) := by
  apply famEq (fun x => congrArg pi (A.sliceSub T F x))
  intro x y p
  have e : A.rev (F.map p) = (A.reindex F).rev p :=
    congrArg A.transport (mapInv F p).symm
  apply indirectH (h := A.backward T (F.map p))
    (k := (A.reindex F).backward (T.reindex (A.lift F)) p)
    (A.sliceSub T F x) (A.sliceSub T F y) e
  intro u
  have aux (q : G.Id (F.obj y) (F.obj x)) (d : q = F.map (H.symm p)) :
      HEq (T.transport (A.ext.symm (A.cart q u)))
        (T.transport ((A.lift F).map ((A.reindex F).ret p u))) := by
    cases d
    exact heq_of_eq (congrArg T.transport (mapInv (A.lift F) ((A.reindex F).cart (H.symm p) u)).symm)
  exact aux _ (mapInv F p).symm

private theorem atH {D : GpdFam G} {s t u : D.Section}
    {f : D.Modification s u} {g : D.Modification t u} (e : s = t) (h : HEq f g) (x : G.Obj) :
    HEq (f.val x) (g.val x) := by cases e; cases h; rfl

private theorem natH {s t u : G.Obj} {D : GpdFam G} (b : D.Section)
    {f : G.Id s u} {g : G.Id t u} (e : s = t) (h : HEq f g) :
    HEq (b.natural f) (b.natural g) := by cases e; cases h; rfl

private theorem natMul {s t u : G.Obj} {D : GpdFam G} (b : D.Section)
    (f : G.Id s t) (g : G.Id t u) :
    HEq (b.natural (G.trans f g))
      ((D.fibre u).trans ((D.transport g).map (b.natural f)) (b.natural g)) :=
  (heq_of_eq (b.comp f g)).trans (D.mul _ _)

variable (b : T.Section)
private def lamArrow (p : G.Id x y) : (A.PiTy T).PathOver p
    (b.reindex (A.incl x)) (b.reindex (A.incl y)) :=
  ⟨fun v => b.natural (A.ret p v), fun {v w} i => by
    let k := A.backward T p
    let r := (b.reindex (A.incl x)).reindex (A.rev p)
    apply eq_of_heq
    apply (transH (k.sq i _) rfl (k.actH (r.natural i))
      (HEq.refl (b.natural (A.ret p w)))).trans
    apply (natMul b (A.vert ((A.rev p).map i)) (A.ret p w)).symm.trans
    rw [A.retNat]
    exact natMul b _ _⟩

/-- Restrict to each fibre. The comparison at v is the action of b on ret p v. -/
def lam : (A.PiTy T).Section where
  val x := b.reindex (A.incl x)
  natural p := A.lamArrow T b p
  unit x := by
    apply Subtype.ext
    funext u
    apply eq_of_heq
    apply (natH b (congrArg (fun v => Sigma.mk x v) (congrArg (fun F => F.obj u)
      (A.revId x))) (A.retId u)).trans
    apply ((heq_of_eq (b.unit _)).trans (T.unitH _)).trans
    exact (atH (D := A.slice T x) ((A.PiTy T).objId (b.reindex (A.incl x)))
      ((A.PiTy T).unitH _) u).symm
  comp := fun {x y z} p q => by
    apply Subtype.ext
    funext u
    apply eq_of_heq
    apply (natH b (congrArg (fun v => Sigma.mk x v) (congrArg (fun F => F.obj u)
      (A.revMul p q))) (A.retMul p q u)).trans
    apply (natMul b _ _).trans
    exact (atH (D := A.slice T z) ((A.PiTy T).objComp p q (b.reindex (A.incl x)))
      ((A.PiTy T).mul (A.lamArrow T b p) (A.lamArrow T b q)) u).symm

variable (s : (A.PiTy T).Section)
/- Evaluation uses the factorization of f into a vertical arrow followed by ret.
V and R lift those two pieces to T.ext. The modification square (vr) commutes
them past each other. Bundling the source with R in rId and rMul lets us
rewrite even when reverse transport changes the source by equality. -/
private def pt (u : A.ext.Obj) : T.ext.Obj := ⟨u,(s.val u.1).val u.2⟩

private def V {u v : (A.fibre x).Obj} (i : (A.fibre x).Id u v) :
    T.ext.Id (A.pt T s ⟨x,u⟩) (A.pt T s ⟨x,v⟩) :=
  ⟨A.vert i,(s.val x).natural i⟩

private def R (p : G.Id x y) (v : (A.fibre y).Obj) :
    T.ext.Id (A.pt T s ⟨x,(A.rev p).obj v⟩) (A.pt T s ⟨y,v⟩) :=
  ⟨A.ret p v,(s.natural p).val v⟩

private theorem vId (u : (A.fibre x).Obj) :
    A.V T s ((A.fibre x).refl u) = T.ext.refl (A.pt T s ⟨x,u⟩) := by
  apply Sigma.ext (A.vertId _)
  exact ((heq_of_eq ((s.val x).unit u)).trans ((A.slice T x).unitH _)).trans
    (T.unitH _).symm

private theorem vMul {u v w : (A.fibre x).Obj} (i : (A.fibre x).Id u v) (j : (A.fibre x).Id v w) :
    A.V T s ((A.fibre x).trans i j) = T.ext.trans (A.V T s i) (A.V T s j) := by
  apply Sigma.ext ((A.incl x).map_comp i j)
  exact (natMul (s.val x) i j).trans (T.mul (A.V T s i).2 (A.V T s j).2).symm

private theorem vr (p : G.Id x y) {v w : (A.fibre y).Obj} (i : (A.fibre y).Id v w) :
    T.ext.trans (A.V T s ((A.rev p).map i)) (A.R T s p w) =
      T.ext.trans (A.R T s p v) (A.V T s i) := by
  apply Sigma.ext (A.retNat p i)
  apply (T.mul (A.V T s ((A.rev p).map i)).2 (A.R T s p w).2).trans
  apply HEq.trans _ (T.mul (A.R T s p v).2 (A.V T s i).2).symm
  let k := A.backward T p
  let r := (s.val x).reindex (A.rev p)
  exact (transH (k.sq i _) rfl (k.actH (r.natural i))
    (HEq.refl ((s.natural p).val w))).symm.trans (heq_of_eq ((s.natural p).property i))

private theorem rEq {u v : (A.fibre x).Obj} {t : A.ext.Obj}
    {f : T.ext.Id (A.pt T s ⟨x,u⟩) (A.pt T s t)}
    {g : T.ext.Id (A.pt T s ⟨x,v⟩) (A.pt T s t)}
    (e : u = v) (d : HEq f.1 g.1) (h : HEq f.2 g.2) :
    (Sigma.mk u f : Σ a, T.ext.Id (A.pt T s ⟨x,a⟩) (A.pt T s t)) = Sigma.mk v g := by
  cases e
  exact Sigma.ext rfl (heq_of_eq (Sigma.ext (eq_of_heq d) h))

private theorem rId (u : (A.fibre x).Obj) :
    (Sigma.mk _ (A.R T s (G.refl x) u) :
      Σ a, T.ext.Id (A.pt T s ⟨x,a⟩) (A.pt T s ⟨x,u⟩)) =
      Sigma.mk u (T.ext.refl _) := by
  apply A.rEq T s (congrArg (fun F => F.obj u) (A.revId x)) (A.retId u)
  apply (atH (D := A.slice T x) ((A.PiTy T).objId (s.val x))
    ((heq_of_eq (s.unit x)).trans ((A.PiTy T).unitH _)) u).trans
  exact (T.unitH _).symm

private theorem rMul (p : G.Id x y) (q : G.Id y z) (u : (A.fibre z).Obj) :
    (Sigma.mk _ (A.R T s (G.trans p q) u) :
      Σ a, T.ext.Id (A.pt T s ⟨x,a⟩) (A.pt T s ⟨z,u⟩)) =
      ⟨(A.rev p).obj ((A.rev q).obj u), T.ext.trans (A.R T s p ((A.rev q).obj u)) (A.R T s q u)⟩ := by
  apply A.rEq T s (congrArg (fun F => F.obj u) (A.revMul p q)) (A.retMul p q u)
  apply (atH (D := A.slice T z) ((A.PiTy T).objComp p q (s.val x))
    (natMul s p q) u).trans
  exact (T.mul (A.R T s p ((A.rev q).obj u)).2 (A.R T s q u).2).symm

private def lead {u v : A.ext.Obj} (f : A.ext.Id u v) :
    (A.fibre u.1).Id u.2 ((A.rev f.1).obj v.2) := (A.fibre u.1).symm (A.ext.symm f).2

private theorem factorRet {u v : A.ext.Obj} (f : A.ext.Id u v) :
    A.ext.trans (A.vert (A.lead f)) (A.ret f.1 v.2) = f := by
  have e : A.ext.trans (A.cart (G.symm f.1) v.2) (A.vert (A.ext.symm f).2) =
      A.ext.symm f := A.split (A.ext.symm f).2
  have k := congrArg A.ext.symm e
  rw [undo, twice] at k
  unfold lead ret
  exact (congrArg (fun g => A.ext.trans g _) (mapInv (A.incl u.1) (A.ext.symm f).2)).trans k

private theorem vertInj {u v : (A.fibre x).Obj} {i j : (A.fibre x).Id u v}
    (h : A.vert i = A.vert j) : i = j :=
  eq_of_heq ((A.vertH i).symm.trans ((sigEq h).trans (A.vertH j)))

private def ev {u v : A.ext.Obj} (f : A.ext.Id u v) :
    T.ext.Id (A.pt T s u) (A.pt T s v) :=
  T.ext.trans (A.V T s (A.lead f)) (A.R T s f.1 v.2)

private theorem evOver {u v : A.ext.Obj} (f : A.ext.Id u v) :
    (A.ev T s f).1 = f := A.factorRet f

private theorem evUnique {u v : A.ext.Obj} (f : A.ext.Id u v)
    (p : G.Id u.1 v.1) (e : f.1 = p)
    {w : (A.fibre u.1).Obj} (r : T.ext.Id (A.pt T s ⟨u.1,w⟩) (A.pt T s v))
    (h : (Sigma.mk w r : Σ a, T.ext.Id (A.pt T s ⟨u.1,a⟩) (A.pt T s v)) =
      ⟨(A.rev p).obj v.2,A.R T s p v.2⟩)
    (i : (A.fibre u.1).Id u.2 w)
    (d : A.ext.trans (A.vert i) r.1 = f) :
    A.ev T s f = T.ext.trans (A.V T s i) r := by
  subst p
  cases h
  have l := (A.factorRet f).trans d.symm
  have j := congrArg (fun k => A.ext.trans k (A.ext.symm (A.ret f.1 v.2))) l
  change A.ext.trans (A.ext.trans _ _) _ =
    A.ext.trans (A.ext.trans (A.vert i) (A.ret f.1 v.2)) _ at j
  simp only [Groupoid.assoc, Groupoid.cancel, Groupoid.right] at j
  unfold ev
  rw [A.vertInj j]

private def evalFunctor : A.ext ⥤ T.ext where
  obj := A.pt T s
  map f := A.ev T s f
  map_id u := by
    apply Eq.trans (A.evUnique T s _ (G.refl u.1) rfl (T.ext.refl _) (A.rId T s u.2).symm
      ((A.fibre _).refl u.2) (by rw [A.vertId]; exact A.ext.left _))
    rw [A.vId, T.ext.left]
    rfl
  map_comp := fun {u v w} f g => by
    apply Eq.trans (A.evUnique T s _ (G.trans f.1 g.1) rfl _
      (A.rMul T s f.1 g.1 w.2).symm
      ((A.fibre _).trans (A.lead f) ((A.rev f.1).map (A.lead g))) (by
        change A.ext.trans ((A.incl _).map _) (A.ext.trans (A.ret _ _) (A.ret _ _)) = _
        rw [(A.incl _).map_comp]
        change A.ext.trans (A.ext.trans (A.vert _) (A.vert _)) _ = _
        rw [A.ext.assoc, ← A.ext.assoc (A.vert ((A.rev _).map _)), A.retNat,
          A.ext.assoc (A.ret _ _), A.factorRet, ← A.ext.assoc, A.factorRet]))
    unfold ev
    rw [A.vMul, T.ext.assoc, ← T.ext.assoc (A.V _ _ ((A.rev _).map _)), A.vr]
    simp only [Groupoid.assoc]

private def evPath {u v : A.ext.Obj} (f : A.ext.Id u v) :
    T.PathOver f (A.pt T s u).2 (A.pt T s v).2 :=
  (A.evOver T s f) ▸ (A.ev T s f).2

private theorem evPathEq {u v : A.ext.Obj} (f : A.ext.Id u v) :
    (show T.ext.Id (A.pt T s u) (A.pt T s v) from ⟨f,A.evPath T s f⟩) = A.ev T s f := by
  have aux (g : T.ext.Id (A.pt T s u) (A.pt T s v)) (e : g.1 = f) :
      (show T.ext.Id (A.pt T s u) (A.pt T s v) from
        ⟨f, e ▸ g.2⟩) = g := by cases e; rfl
  exact aux _ (A.evOver T s f)
private theorem arrowEq {u v : T.ext.Obj} {f g : T.ext.Id u v} (e : f = g) : HEq f.2 g.2 := by cases e; rfl


/-- Evaluate at the last variable, retaining the entire section over Γ.A. -/
def unlam : T.Section where
  val u := (A.pt T s u).2
  natural f := A.evPath T s f
  unit u := eq_of_heq (A.arrowEq T ((A.evPathEq T s _).trans ((A.evalFunctor T s).map_id u)))
  comp f g := by
    have e := ((A.evPathEq T s _).trans ((A.evalFunctor T s).map_comp f g)).trans
      (congr (congrArg T.ext.trans (A.evPathEq T s f).symm) (A.evPathEq T s g).symm)
    exact eq_of_heq (A.arrowEq T e)

def app (a : A.Section) : (T.reindex (A.diag a)).Section :=
  (A.unlam T s).reindex (A.diag a)

theorem unlam_lam : A.unlam T (A.lam T b) = b := by
  refine sectionEq (fun _ => rfl) ?_
  intro u v f
  have e : A.ev T (A.lam T b) f = (T.diag b).map f := by
    apply Eq.trans ((T.diag b).map_comp (A.vert (A.lead f)) (A.ret f.1 v.2)).symm
    rw [A.factorRet]
  exact A.arrowEq T ((A.evPathEq T _ _).trans e)

theorem app_lam (a : A.Section) :
    A.app T (A.lam T b) a = b.reindex (A.diag a) :=
  congrArg (fun c => Section.reindex c (A.diag a)) (A.unlam_lam T b)

private theorem etaVal (x : G.Obj) : (A.lam T (A.unlam T s)).val x = s.val x := by
  refine sectionEq (fun _ => rfl) ?_
  intro u v i
  have e : A.ev T s (A.vert i) = A.V T s i := by
    apply Eq.trans (A.evUnique T s (A.vert i) (G.refl x) rfl (T.ext.refl _) (A.rId T s v).symm
      i (A.ext.right _))
    exact T.ext.right _
  exact A.arrowEq T ((A.evPathEq T s (A.vert i)).trans e)

theorem lam_eta : A.lam T (A.unlam T s) = s := by
  refine sectionEq (A.etaVal T s) ?_
  intro x y p
  apply mods (congrArg ((A.PiTy T).transport p).obj (A.etaVal T s x)) (A.etaVal T s y)
  intro v
  have e : A.ev T s (A.ret p v) = A.R T s p v := by
    apply Eq.trans (A.evUnique T s (A.ret p v) p (twice p) _ rfl
      ((A.fibre _).refl _) (by rw [A.vertId]; exact A.ext.left _))
    rw [A.vId, T.ext.left]
  exact A.arrowEq T ((A.evPathEq T s (A.ret p v)).trans e)

/-! ## Substitution for term operations
The family equalities Sigma_subst and Pi_subst are propositional. HEq compares
sections across these equalities without choosing a particular cast. -/

private theorem sectionH {D E : GpdFam G} {r : D.Section} {t : E.Section} (e : D = E)
    (v : ∀ x, HEq (r.val x) (t.val x))
    (n : ∀ {x y} (p : G.Id x y), HEq (r.natural p) (t.natural p)) : HEq r t := by
  cases e
  exact heq_of_eq (sectionEq (fun x => eq_of_heq (v x)) n)

private theorem modH {D E : GpdFam G} {r t : D.Section} {u v : E.Section}
    {f : D.Modification r t} {g : E.Modification u v}
    (e : D = E) (a : HEq r u) (b : HEq t v) (m : ∀ x, HEq (f.val x) (g.val x)) :
    HEq f g := by
  cases e; cases a; cases b
  exact mods rfl rfl m

private theorem objH {D E : GpdFam G} (e : D = E) {p : G.Id x y}
    {a : (D.fibre x).Obj} {b : (E.fibre x).Obj} (h : HEq a b) :
    HEq ((D.transport p).obj a) ((E.transport p).obj b) := by cases e; cases h; rfl

theorem lam_subst (F : H ⥤ G) :
    HEq ((A.lam T b).reindex F)
      ((A.reindex F).lam (T.reindex (A.lift F)) (b.reindex (A.lift F))) := by
  have val (x : H.Obj) :
      HEq (b.reindex (A.incl (F.obj x)))
        (b.reindex (((A.reindex F).incl x).comp (A.lift F))) := by
    rw [A.liftIncl]
  refine sectionH (A.Pi_subst T F) val ?_
  intro x y p
  apply modH (A.sliceSub T F y) (objH (p := p) (A.Pi_subst T F) (val x)) (val y)
  intro u
  have aux (q : G.Id (F.obj y) (F.obj x)) (d : q = F.map (H.symm p)) :
      HEq (b.natural (A.ext.symm (A.cart q u)))
        (b.natural ((A.lift F).map ((A.reindex F).ret p u))) := by
    cases d
    exact natH b rfl (heq_of_eq (mapInv (A.lift F) ((A.reindex F).cart (H.symm p) u)).symm)
  exact aux _ (mapInv F p).symm

private theorem pairH {X : Type _} {D E : X → Type _} {f : Sigma D} {g : Sigma E}
    (e : D = E) (h : f.1 = g.1) (d : HEq f.2 g.2) : HEq f g := by
  cases e
  exact heq_of_eq (Sigma.ext h d)

theorem pack_subst (a : A.Section) (c : (T.reindex (A.diag a)).Section) (F : H ⥤ G) :
    HEq ((A.pack T a c).reindex F)
      ((A.reindex F).pack (T.reindex (A.lift F)) (a.reindex F) (c.reindex F)) := by
  refine sectionH (A.Sigma_subst T F) (fun _ => HEq.rfl) ?_
  intro x y p
  refine pairH ?_ ?_ ?_
  · funext i
    exact congrArg (fun f => (T.fibre ⟨F.obj y,a.val (F.obj y)⟩).Id
      ((T.transport f).obj ((T.transport (A.cart (F.map p) (a.val (F.obj x)))).obj (c.val (F.obj x)))) (c.val (F.obj y)))
      (A.liftVert F i).symm
  · rfl
  · exact (adjustH _ _).trans (adjustH _ _).symm

theorem app_subst (a : A.Section) (F : H ⥤ G)
    (t : ((A.reindex F).PiTy (T.reindex (A.lift F))).Section) (e : HEq (s.reindex F) t) :
    (A.app T s a).reindex F =
      (A.reindex F).app (T.reindex (A.lift F)) t (a.reindex F) := by
  have h := A.lam_subst T (A.unlam T s) F
  rw [A.lam_eta] at h
  rw [eq_of_heq (e.symm.trans h)]
  rw [app_lam]; rfl

theorem projections_subst (r : (A.SigmaTy T).Section) (F : H ⥤ G)
    (t : ((A.reindex F).SigmaTy (T.reindex (A.lift F))).Section) (e : HEq (r.reindex F) t) :
    (A.fst T r).reindex F = (A.reindex F).fst (T.reindex (A.lift F)) t ∧
    HEq ((A.snd T r).reindex F) ((A.reindex F).snd (T.reindex (A.lift F)) t) := by
  have h := A.pack_subst T (A.fst T r) (A.snd T r) F
  rw [A.pack_eta] at h
  rw [eq_of_heq (e.symm.trans h)]
  exact ⟨rfl, heq_of_eq ((A.reindex F).snd_pack (T.reindex (A.lift F))
    ((A.fst T r).reindex F) ((A.snd T r).reindex F)).symm⟩

end K1.Gpd.GpdFam

namespace K1.Gpd.Univ

/-! The core of small groupoids. Strict inverses make transport strictly
functorial. Both the forward and inverse functors are data. -/
universe v
structure Iso (A B : Groupoid.{v}) : Type (v+1) where
  hom : A ⥤ B
  inv : B ⥤ A
  left : hom.comp inv = Functor.id A
  right : inv.comp hom = Functor.id B

namespace Iso
variable {A B C : Groupoid.{v}}

def id (A : Groupoid.{v}) : Iso A A :=
  ⟨Functor.id A, Functor.id A, rfl, rfl⟩

def symm (f : Iso A B) : Iso B A := ⟨f.inv, f.hom, f.right, f.left⟩

private theorem cancel (f : Iso A B) (g : Iso B C) :
    (f.hom.comp g.hom).comp (g.inv.comp f.inv) = Functor.id A := by
  change (f.hom.comp (g.hom.comp g.inv)).comp f.inv = _
  rw [g.left]
  exact f.left

def comp (f : Iso A B) (g : Iso B C) : Iso A C :=
  ⟨f.hom.comp g.hom, g.inv.comp f.inv, cancel f g, cancel g.symm f.symm⟩

theorem ext {f g : Iso A B} (e : f.hom = g.hom) : f = g := by
  have h : f.inv = g.inv := calc
    _ = f.inv.comp (Functor.id A) := rfl
    _ = f.inv.comp (g.hom.comp g.inv) := by rw [g.left]
    _ = (f.inv.comp f.hom).comp g.inv := by rw [e]; rfl
    _ = _ := by rw [f.right]; rfl
  cases f
  cases g
  cases e
  cases h
  rfl

end Iso

def core : Groupoid.{v+1} where
  Obj := Groupoid.{v}
  Id := Iso
  refl := Iso.id
  symm := Iso.symm
  trans := Iso.comp
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  cancel f := Iso.ext f.left
  cancel' f := Iso.ext f.right

abbrev U := core.{0}

def El : GpdFam.{1,0} U where
  fibre A := A
  transport f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

universe u
variable {G : Groupoid.{u}}

/-- Transport along the reverse path supplies the inverse without choice. -/
def classify (A : GpdFam.{u,v} G) : G ⥤ core.{v} where
  obj := A.fibre
  map p := ⟨A.transport p, A.transport (G.symm p),
    by rw [← A.map_comp, G.cancel, A.map_id],
    by rw [← A.map_comp, G.cancel', A.map_id]⟩
  map_id x := Iso.ext (A.map_id x)
  map_comp p q := Iso.ext (A.map_comp p q)

abbrev decode (c : G ⥤ U) := El.reindex c

theorem decode_classify (A : GpdFam.{u,0} G) : decode (classify A) = A := rfl

private theorem code_ext {o : G.Obj → U.Obj}
    {f g : ∀ {x y}, G.Id x y → U.Id (o x) (o y)}
    {i j k l} (h : ∀ {x y} (p : G.Id x y), (f p).hom = (g p).hom) :
    (Functor.mk o f i j : G ⥤ U) = Functor.mk o g k l := by
  have e : @f = @g := by
    funext x y p
    exact Iso.ext (h p)
  cases e
  rfl

theorem classify_subst (A : GpdFam.{u,0} G) {H : Groupoid} (F : H ⥤ G) :
    classify (A.reindex F) = F.comp (classify A) :=
  code_ext fun _ => rfl

theorem classify_decode (c : G ⥤ U) : classify (decode c) = c :=
  code_ext fun _ => rfl

variable (c : G ⥤ U) (d : (decode c).ext ⥤ U) (a : (decode c).Section)

def codeSigma := classify ((decode c).SigmaTy (decode d))
def codePi := classify ((decode c).PiTy (decode d))
def codeId := classify ((decode c).Id a)

theorem decode_Sigma : decode (codeSigma c d) = (decode c).SigmaTy (decode d) := rfl
theorem decode_Pi : decode (codePi c d) = (decode c).PiTy (decode d) := rfl
theorem decode_Id : decode (codeId c a) = (decode c).Id a := rfl

def codeEmpty : U.Obj := discrete Empty
def codeTriv : U.Obj := discrete Unit
def codeNat : U.Obj := discrete Nat
def codeBZ2 : U.Obj := BZ2.B

theorem decode_Empty : El.fibre codeEmpty = discrete Empty := rfl
theorem decode_Triv : El.fibre codeTriv = discrete Unit := rfl
theorem decode_Nat : El.fibre codeNat = discrete Nat := rfl
theorem decode_BZ2 : El.fibre codeBZ2 = BZ2.B := rfl

open BZ2

/-- The swap acts on the discrete two-path groupoid, not on BZ₂ itself. -/
theorem swap_ne_id : (classify P).map loop ≠ U.refl ((classify P).obj b) :=
  fun e => loop_ne_refl (congrArg (fun f : Iso (P.fibre b) (P.fibre b) => f.hom.obj refl) e)

/-- The constant code at BZ₂ decodes definitionally to constantB. -/
def bz : B ⥤ U where
  obj _ := codeBZ2
  map _ := U.refl codeBZ2
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev decodedLoops := ((decode bz).Id diagonal).reindex ((decode bz).diag diagonal)

def recoverLoop := (decode bz).depJ diagonal
  (((decode bz).Id diagonal).reindex ((decode bz).Id diagonal).proj)
  ((decode bz).refl diagonal)

theorem depJ_loop : recoverLoop.val loopPoint = loop := rfl

theorem no_K : ¬ (∀ p : (decodedLoops.fibre b).Obj,
    Nonempty ((decodedLoops.fibre b).Id p refl)) :=
  fun h => (h (recoverLoop.val loopPoint)).elim fun e => loop_ne_refl e.down

theorem no_UIP : ¬ (∀ p q : (decodedLoops.fibre b).Obj,
    Nonempty ((decodedLoops.fibre b).Id p q)) :=
  fun h => no_K fun p => h p _

end K1.Gpd.Univ

namespace K1.Gpd.GpdFam

variable {G : Groupoid} (A : GpdFam G) (a : A.Section)
  (M N : GpdFam (A.Id a).ext)

private def outward :=
  M.slide (F := (A.forget a).comp (A.introId a)) (D := Functor.id _)
    (A.ray a) (A.rayNat a)

private theorem reverseSquare {E : Groupoid} {x y z w : E.Obj}
    (i : E.Id x y) (j : E.Id z w) (p : E.Id y w) (q : E.Id x z)
    (e : E.trans q j = E.trans i p) :
    E.trans p (E.symm j) = E.trans (E.symm i) q := by
  have d : E.trans (E.symm i) (E.trans q j) = p := by
    rw [e, ← E.assoc, E.cancel', E.left]
  rw [← d, E.assoc, E.assoc, E.cancel, E.right]

private def inward :=
  M.slide (F := Functor.id _) (D := (A.forget a).comp (A.introId a))
    (fun t => (A.Id a).ext.symm (A.ray a t)) (fun p =>
      reverseSquare (E := (A.Id a).ext) _ _ _ _ (A.rayNat a p))

private theorem rays_cancel :
    (A.inward a M).comp (A.outward a M) = Hom.id M := by
  apply homEq
  intro t
  exact (M.map_comp _ _).symm.trans
    ((congrArg M.transport ((A.Id a).ext.cancel' (A.ray a t))).trans (M.map_id _))

/-- Compare independently chosen J motives by transporting back to
reflexivity, comparing there, and transporting out in the other motive. -/
def extendComparison
    (h : Hom (M.reindex (A.introId a)) (N.reindex (A.introId a))) : Hom M N :=
  ((A.inward a M).comp (h.reindex (A.forget a))).comp (A.outward a N)

theorem comparison_refl
    (h : Hom (M.reindex (A.introId a)) (N.reindex (A.introId a))) :
    (A.extendComparison a M N h).reindex (A.introId a) = h := by
  apply homEq
  intro x
  have r : A.ray a ((A.introId a).obj x) = (A.Id a).ext.refl _ :=
    A.thin a (A.vertId (a.val x))
  have i : (A.Id a).ext.symm (A.ray a ((A.introId a).obj x)) = (A.Id a).ext.refl _ := by
    rw [r]
    exact ((A.Id a).ext.left _).symm.trans ((A.Id a).ext.cancel _)
  change ((M.transport _).comp (h.app x)).comp (N.transport _) = _
  dsimp only
  erw [i,r,M.map_id,N.map_id]
  rfl

/-- A comparison on the reflexivity branch has exactly one extension. -/
theorem comparison_unique (h : Hom M N) :
    A.extendComparison a M N (h.reindex (A.introId a)) = h := by
  unfold extendComparison
  rw [Hom.assoc]
  have e : ((h.reindex (A.introId a)).reindex (A.forget a)).comp (A.outward a N) =
      (A.outward a M).comp h := by
    apply homEq
    intro t
    exact (h.natural (A.ray a t)).symm
  rw [e, ← Hom.assoc, rays_cancel]
  rfl

private theorem push_comp {X Y Z : GpdFam G} (h : Hom X Y) (k : Hom Y Z)
    (s : X.Section) : (h.comp k).push s = k.push (h.push s) := by
  refine sectionEq (fun _ => rfl) ?_
  intro x y p
  exact heq_of_eq (actComp h k (s.natural p))

/-- Naturality of dependent J includes the chosen arrows of the section. -/
theorem depJ_natural (h : Hom M N) (c : (M.reindex (A.introId a)).Section) :
    h.push (A.depJ a M c) =
      A.depJ a N ((h.reindex (A.introId a)).push c) := by
  have e : (A.outward a M).comp h =
      ((h.reindex (A.introId a)).reindex (A.forget a)).comp (A.outward a N) := by
    apply homEq
    intro t
    exact h.natural (A.ray a t)
  change h.push ((A.outward a M).push (c.reindex (A.forget a))) = _
  rw [← push_comp, e, push_comp]
  rfl

/-- Coherence of a round trip reduces to its reflexivity branch. -/
theorem comparison_inverse
    (h : Hom (M.reindex (A.introId a)) (N.reindex (A.introId a)))
    (k : Hom (N.reindex (A.introId a)) (M.reindex (A.introId a)))
    (e : h.comp k = Hom.id _) :
    (A.extendComparison a M N h).comp (A.extendComparison a N M k) = Hom.id M := by
  let f := (A.extendComparison a M N h).comp (A.extendComparison a N M k)
  have r : f.reindex (A.introId a) = (Hom.id M).reindex (A.introId a) := by
    unfold f
    rw [Hom.map_comp, comparison_refl, comparison_refl, e]
    rfl
  exact (A.comparison_unique a M M f).symm.trans
    ((congrArg (A.extendComparison a M M) r).trans (A.comparison_unique a M M _))

end K1.Gpd.GpdFam
