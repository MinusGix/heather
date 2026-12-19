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
end K1.Gpd
