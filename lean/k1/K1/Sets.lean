import Std

/- Adapted from sections 1–2 of crates/core-kernel/lean/CoreKernel/Spec/Consistency.lean.
Keep the pure set construction independent of K0 syntax and machine integers. -/
namespace K1.Model
attribute [local instance] Classical.propDecidable

-- ============================================================================
-- Section 1: Well-Founded Pure Sets (`PSet.{u}` / `ZFSet.{u}`) & Universes
-- ============================================================================

/-- Aczel's well-founded pure sets at universe `u`. -/
inductive PSet.{u} : Type (u + 1)
  | mk (α : Type u) (A : α → PSet)

namespace PSet

def idx.{u} : PSet.{u} → Type u
  | .mk α _ => α

def elem.{u} : (p : PSet.{u}) → p.idx → PSet.{u}
  | .mk _ A => A

/-- Extensional bisimulation on `PSet`. -/
def Equiv.{u} : PSet.{u} → PSet.{u} → Prop
  | .mk _ A, .mk _ B =>
      (∀ a, ∃ b, Equiv (A a) (B b)) ∧ (∀ b, ∃ a, Equiv (A a) (B b))

private theorem Equiv.refl.{u} : ∀ x : PSet.{u}, Equiv x x
  | .mk _ A => ⟨fun a => ⟨a, Equiv.refl (A a)⟩, fun a => ⟨a, Equiv.refl (A a)⟩⟩

private theorem Equiv.symm.{u} : ∀ {x y : PSet.{u}}, Equiv x y → Equiv y x
  | .mk _ _, .mk _ _, ⟨h1, h2⟩ =>
      ⟨fun b => let ⟨a, h⟩ := h2 b; ⟨a, Equiv.symm h⟩,
       fun a => let ⟨b, h⟩ := h1 a; ⟨b, Equiv.symm h⟩⟩

private theorem Equiv.trans.{u} : ∀ {x y z : PSet.{u}}, Equiv x y → Equiv y z → Equiv x z
  | .mk _ _, .mk _ _, .mk _ _, ⟨h1, h2⟩, ⟨h3, h4⟩ =>
      ⟨fun a => let ⟨b, hab⟩ := h1 a; let ⟨c, hbc⟩ := h3 b; ⟨c, Equiv.trans hab hbc⟩,
       fun c => let ⟨b, hbc⟩ := h4 c; let ⟨a, hab⟩ := h2 b; ⟨a, Equiv.trans hab hbc⟩⟩

instance setoid.{u} : Setoid PSet.{u} where
  r := Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

def Mem.{u} (x : PSet.{u}) : PSet.{u} → Prop
  | .mk _ A => ∃ a, Equiv x (A a)

private theorem Mem.congr_left.{u} {x y z : PSet.{u}} (h : Equiv x y) (hm : Mem x z) : Mem y z := by
  cases z with
  | mk _ A => let ⟨a, ha⟩ := hm; exact ⟨a, Equiv.trans (Equiv.symm h) ha⟩

private theorem Mem.congr_right.{u} {x y z : PSet.{u}} (h : Equiv y z) (hm : Mem x y) : Mem x z := by
  cases y with | mk _ A =>
  cases z with | mk _ B =>
  let ⟨a, ha⟩ := hm; let ⟨b, hb⟩ := h.1 a; exact ⟨b, Equiv.trans ha hb⟩

private theorem mem_irrefl.{u} (p : PSet.{u}) : ∀ q, Equiv q p → ¬ Mem q p := by
  induction p with
  | mk α A ih =>
    intro q e m
    obtain ⟨a, ha⟩ := m
    exact ih a q ha (Mem.congr_right (Equiv.trans (Equiv.symm e) ha) ⟨a, ha⟩)

/-- Universe lifting of `PSet.{u}` into `PSet.{max u v}`. -/
def ulift.{u, v} : PSet.{u} → PSet.{max u v}
  | .mk α A => .mk (ULift.{v, u} α) (fun a => (A a.down).ulift)

private theorem ulift_equiv_iff.{u, v} : ∀ {x y : PSet.{u}}, Equiv (ulift.{u, v} x) (ulift.{u, v} y) ↔ Equiv x y
  | .mk _ _, .mk _ _ => by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun a => let ⟨b, hb⟩ := h1 (ULift.up a); ⟨b.down, ulift_equiv_iff.mp hb⟩,
             fun b => let ⟨a, ha⟩ := h2 (ULift.up b); ⟨a.down, ulift_equiv_iff.mp ha⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun a => let ⟨b, hb⟩ := h1 a.down; ⟨ULift.up b, ulift_equiv_iff.mpr hb⟩,
             fun b => let ⟨a, ha⟩ := h2 b.down; ⟨ULift.up a, ulift_equiv_iff.mpr ha⟩⟩

private theorem ulift_ulift.{u, v, w} : ∀ (x : PSet.{u}),
    Equiv (ulift.{max u v, w} (ulift.{u, v} x)) (ulift.{u, max v w} x)
  | .mk _ A =>
    ⟨fun a => ⟨ULift.up a.down.down, ulift_ulift (A a.down.down)⟩,
     fun a => ⟨ULift.up (ULift.up a.down), ulift_ulift (A a.down)⟩⟩

end PSet

/-- Quotient of `PSet.{u}` by extensional equivalence. -/
def ZFSet.{u} : Type (u + 1) := Quotient PSet.setoid.{u}

namespace ZFSet

def mk.{u} (p : PSet.{u}) : ZFSet.{u} := Quotient.mk PSet.setoid.{u} p

/-- Set membership `x ∈' y` on `ZFSet.{u}`. -/
def Mem.{u} : ZFSet.{u} → ZFSet.{u} → Prop :=
  Quotient.lift₂ PSet.Mem fun _ _ _ _ h1 h2 =>
    propext ⟨fun hm => PSet.Mem.congr_right h2 (PSet.Mem.congr_left h1 hm),
             fun hm => PSet.Mem.congr_right (PSet.Equiv.symm h2)
                         (PSet.Mem.congr_left (PSet.Equiv.symm h1) hm)⟩

scoped infix:50 " ∈' " => ZFSet.Mem

private theorem mem_mk.{u} {x : PSet.{u}} {α : Type u} {A : α → PSet.{u}} :
    mk x ∈' mk (PSet.mk α A) ↔ ∃ a, mk x = mk (A a) := by
  change (∃ a, PSet.Equiv x (A a)) ↔ _
  exact ⟨fun ⟨a, ha⟩ => ⟨a, Quotient.sound ha⟩, fun ⟨a, ha⟩ => ⟨a, Quotient.exact ha⟩⟩

@[ext]
private theorem ext.{u} {x y : ZFSet.{u}} (h : ∀ z, z ∈' x ↔ z ∈' y) : x = y := by
  refine Quotient.inductionOn₂ x y (fun a b hab => ?_) h
  apply Quotient.sound
  cases a with | mk α A =>
  cases b with | mk β B =>
  exact ⟨fun i => let ⟨j, hj⟩ := mem_mk.mp ((hab (mk (A i))).mp (mem_mk.mpr ⟨i, rfl⟩));
                  ⟨j, Quotient.exact hj⟩,
         fun j => let ⟨i, hi⟩ := mem_mk.mp ((hab (mk (B j))).mpr (mem_mk.mpr ⟨j, rfl⟩));
                  ⟨i, PSet.Equiv.symm (Quotient.exact hi)⟩⟩

noncomputable def rep.{u} (x : ZFSet.{u}) : PSet.{u} :=
  Classical.choose (Quotient.exists_rep x)

private theorem mk_rep.{u} (x : ZFSet.{u}) : mk x.rep = x :=
  Classical.choose_spec (Quotient.exists_rep x)

/-- Universe lifting on `ZFSet`. -/
def ulift.{u, v} : ZFSet.{u} → ZFSet.{max u v} :=
  Quotient.lift (fun p => mk ((PSet.ulift.{u, v} p))) fun _ _ h =>
    Quotient.sound (PSet.ulift_equiv_iff.mpr h)

private theorem ulift_mk.{u, v} (p : PSet.{u}) : (ulift.{u, v} (mk p)) = mk ((PSet.ulift.{u, v} p)) := rfl

private theorem ulift_inj.{u, v} {x y : ZFSet.{u}} (h : (ulift.{u, v} x) = (ulift.{u, v} y)) : x = y := by
  refine Quotient.inductionOn₂ x y (fun a b hab => ?_) h
  exact Quotient.sound (PSet.ulift_equiv_iff.mp (Quotient.exact hab))

private theorem ulift_mem_iff.{u, v} {x y : ZFSet.{u}} :
    (ulift.{u, v} x) ∈' (ulift.{u, v} y) ↔ x ∈' y := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  cases b with | mk β B =>
  change mk a.ulift ∈' mk (PSet.mk (ULift.{v, u} β) fun i => (B i.down).ulift) ↔
         mk a ∈' mk (PSet.mk β B)
  simp only [mem_mk]
  exact ⟨fun ⟨i, hi⟩ => ⟨i.down, Quotient.sound (PSet.ulift_equiv_iff.mp (Quotient.exact hi))⟩,
         fun ⟨i, hi⟩ => ⟨ULift.up i, Quotient.sound (PSet.ulift_equiv_iff.mpr (Quotient.exact hi))⟩⟩

private theorem mem_ulift_iff.{u, v} {z : ZFSet.{max u v}} {y : ZFSet.{u}} :
    z ∈' (ulift.{u, v} y) ↔ ∃ x : ZFSet.{u}, z = (ulift.{u, v} x) ∧ x ∈' y := by
  refine Quotient.inductionOn y (fun b => ?_)
  cases b with | mk β B =>
  constructor
  · intro hz
    refine Quotient.inductionOn z (fun q hq => ?_) hz
    change mk q ∈' mk (PSet.mk (ULift.{v, u} β) fun i => (B i.down).ulift) at hq
    let ⟨i, hi⟩ := mem_mk.mp hq
    exact ⟨mk (B i.down), hi, mem_mk.mpr ⟨i.down, rfl⟩⟩
  · rintro ⟨x, rfl, hx⟩; exact ulift_mem_iff.mpr hx

private theorem ulift_ulift.{u, v, w} (x : ZFSet.{u}) :
    (ulift.{max u v, w} (ulift.{u, v} x)) = (ulift.{u, max v w} x) := by
  refine Quotient.inductionOn x (fun p => Quotient.sound (PSet.ulift_ulift p))

/-- Grothendieck universe containing all sets of `ZFSet.{u}` as a set in `ZFSet.{u+1}`. -/
noncomputable def univSet.{u} : ZFSet.{u + 1} :=
  mk (PSet.mk (ZFSet.{u}) (fun x => (PSet.ulift.{u, u + 1} x.rep)))

private theorem mem_univSet.{u} {x : ZFSet.{u + 1}} :
    x ∈' univSet.{u} ↔ ∃ y : ZFSet.{u}, x = (ulift.{u, u + 1} y) := by
  refine Quotient.inductionOn x (fun p => ?_)
  change mk p ∈' mk (PSet.mk (ZFSet.{u}) (fun y => (PSet.ulift.{u, u + 1} y.rep))) ↔ _
  simp only [mem_mk]
  have hrep : ∀ y : ZFSet.{u}, mk ((PSet.ulift.{u, u + 1} y.rep)) = (ulift.{u, u + 1} y) :=
    fun y => by rw [← ulift_mk, mk_rep]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.trans (hrep y)⟩, fun ⟨y, hy⟩ => ⟨y, hy.trans (hrep y).symm⟩⟩

/-- The four cumulative Grothendieck universes `U0 ∈' U1 ∈' U2 ∈' U3` in `ZFSet.{4}`. -/
noncomputable def U0 : ZFSet.{4} := (ulift.{1, 4} univSet.{0})
noncomputable def U1 : ZFSet.{4} := (ulift.{2, 4} univSet.{1})
noncomputable def U2 : ZFSet.{4} := (ulift.{3, 4} univSet.{2})
noncomputable def U3 : ZFSet.{4} := univSet.{3}

private theorem mem_U0 {x : ZFSet.{4}} : x ∈' U0 ↔ ∃ y : ZFSet.{0}, x = (ulift.{0, 4} y) := by
  simp only [U0, mem_ulift_iff, mem_univSet]
  exact ⟨fun ⟨_, h1, y, h2⟩ => ⟨y, by rw [h1, h2, ulift_ulift]⟩,
         fun ⟨y, h⟩ => ⟨(ulift.{0, 1} y), by rw [h, ulift_ulift], y, rfl⟩⟩

private theorem mem_U1 {x : ZFSet.{4}} : x ∈' U1 ↔ ∃ y : ZFSet.{1}, x = (ulift.{1, 4} y) := by
  simp only [U1, mem_ulift_iff, mem_univSet]
  exact ⟨fun ⟨_, h1, y, h2⟩ => ⟨y, by rw [h1, h2, ulift_ulift]⟩,
         fun ⟨y, h⟩ => ⟨(ulift.{1, 2} y), by rw [h, ulift_ulift], y, rfl⟩⟩

private theorem mem_U2 {x : ZFSet.{4}} : x ∈' U2 ↔ ∃ y : ZFSet.{2}, x = (ulift.{2, 4} y) := by
  simp only [U2, mem_ulift_iff, mem_univSet]
  exact ⟨fun ⟨_, h1, y, h2⟩ => ⟨y, by rw [h1, h2, ulift_ulift]⟩,
         fun ⟨y, h⟩ => ⟨(ulift.{2, 3} y), by rw [h, ulift_ulift], y, rfl⟩⟩

private theorem mem_U3 {x : ZFSet.{4}} : x ∈' U3 ↔ ∃ y : ZFSet.{3}, x = (ulift.{3, 4} y) :=
  mem_univSet

private theorem U0_mem_U1 : U0 ∈' U1 := mem_U1.mpr ⟨univSet.{0}, rfl⟩
private theorem U1_mem_U2 : U1 ∈' U2 := mem_U2.mpr ⟨univSet.{1}, rfl⟩
private theorem U2_mem_U3 : U2 ∈' U3 := mem_U3.mpr ⟨univSet.{2}, rfl⟩

private theorem U0_sub_U1 {x : ZFSet.{4}} (h : x ∈' U0) : x ∈' U1 := by
  rcases mem_U0.mp h with ⟨y, rfl⟩; exact mem_U1.mpr ⟨(ulift.{0, 1} y), (ulift_ulift y).symm⟩

private theorem U1_sub_U2 {x : ZFSet.{4}} (h : x ∈' U1) : x ∈' U2 := by
  rcases mem_U1.mp h with ⟨y, rfl⟩; exact mem_U2.mpr ⟨(ulift.{1, 2} y), (ulift_ulift y).symm⟩

private theorem U2_sub_U3 {x : ZFSet.{4}} (h : x ∈' U2) : x ∈' U3 := by
  rcases mem_U2.mp h with ⟨y, rfl⟩; exact mem_U3.mpr ⟨(ulift.{2, 3} y), (ulift_ulift y).symm⟩

/-- Index-based universe lookup for bounded levels `l ≤ 3`. -/
noncomputable def ULevel (l : Nat) : ZFSet.{4} :=
  match l with
  | 0 => U0 | 1 => U1 | 2 => U2 | 3 => U3 | _ => mk (PSet.mk PEmpty PEmpty.elim)

theorem ULevel_sub {l1 l2 : Nat} (h12 : l1 ≤ l2) (h2 : l2 ≤ 3) {x : ZFSet.{4}}
    (hx : x ∈' ULevel l1) : x ∈' ULevel l2 := by
  have hn12 : l1 ≤ l2 := h12
  have hn2 : l2 ≤ 3 := h2
  have hcases : (l1 = 0 ∨ l1 = 1 ∨ l1 = 2 ∨ l1 = 3) ∧
                (l2 = 0 ∨ l2 = 1 ∨ l2 = 2 ∨ l2 = 3) := by omega
  rcases hcases with ⟨h1 | h1 | h1 | h1, h2' | h2' | h2' | h2'⟩ <;>
    simp only [ULevel, h1, h2'] at hx ⊢
  all_goals first | exact hx | omega | exact U0_sub_U1 hx | exact U1_sub_U2 hx | exact U2_sub_U3 hx
                  | exact U1_sub_U2 (U0_sub_U1 hx) | exact U2_sub_U3 (U1_sub_U2 hx)
                  | exact U2_sub_U3 (U1_sub_U2 (U0_sub_U1 hx))

theorem mem_irrefl.{u} (x : ZFSet.{u}) : ¬ x ∈' x :=
  Quotient.inductionOn x fun p => PSet.mem_irrefl p p (PSet.Equiv.refl p)

theorem ULevel_succ_mem {l : Nat} (hl : l ≤ 2) : ULevel l ∈' ULevel (l + 1) := by
  have hn : l ≤ 2 := hl
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases hcases with h | h | h <;> simp [ULevel, h, U0_mem_U1, U1_mem_U2, U2_mem_U3]

theorem ULevel_mem_lt {l k : Nat} (hl : l ≤ 3) (h : ULevel l ∈' ULevel k) : l < k :=
  Nat.lt_of_not_le fun le => mem_irrefl _ (ULevel_sub le hl h)

theorem ULevel_inj {l k : Nat} (hl : l ≤ 3) (hk : k ≤ 3) (h : ULevel l = ULevel k) : l = k := by
  have low {l k : Nat} (hk : k ≤ 3) (h : ULevel l = ULevel k) : ¬ l < k := fun lt =>
    mem_irrefl (ULevel l) (Eq.mpr (congrArg (_ ∈' ·) h) (ULevel_sub (Nat.succ_le_of_lt lt) hk
      (ULevel_succ_mem (by omega))))
  have := low hk h; have := low hl h.symm
  omega

-- ============================================================================
-- Section 2: Set-Theoretic Type & Term Formers and Universe Closure
-- ============================================================================

noncomputable def collect.{u} (α : Type u) (f : α → ZFSet.{u}) : ZFSet.{u} :=
  mk (PSet.mk α (fun a => (f a).rep))

private theorem mem_collect.{u} {α : Type u} {f : α → ZFSet.{u}} {z : ZFSet.{u}} :
    z ∈' collect α f ↔ ∃ a, z = f a := by
  refine Quotient.inductionOn z (fun p => ?_)
  change mk p ∈' mk (PSet.mk α (fun a => (f a).rep)) ↔ ∃ a, mk p = f a
  simp only [mem_mk, mk_rep]

/-- Universe-preserving quotient of the elements of `A : ZFSet.{u}` in `Type u`. -/
noncomputable def ElemRep.{u} (A : ZFSet.{u}) : Type u :=
  Quotient (Setoid.mk (fun i j : A.rep.idx => mk (A.rep.elem i) = mk (A.rep.elem j))
    ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩)

noncomputable def repVal.{u} (A : ZFSet.{u}) : ElemRep A → ZFSet.{u} :=
  Quotient.lift (fun i => mk (A.rep.elem i)) fun _ _ h => h

private theorem repVal_inj.{u} {A : ZFSet.{u}} {e1 e2 : ElemRep A}
    (h : repVal A e1 = repVal A e2) : e1 = e2 :=
  Quotient.inductionOn₂ e1 e2 (fun _ _ hab => Quotient.sound hab) h

private theorem mem_mk_rep.{u} {p : PSet.{u}} {x : ZFSet.{u}} :
    x ∈' mk p ↔ ∃ i : p.idx, x = mk (p.elem i) := by
  cases p with
  | mk α F =>
    refine Quotient.inductionOn x (fun q => ?_)
    exact mem_mk

private theorem repVal_mem.{u} {A : ZFSet.{u}} (e : ElemRep A) : repVal A e ∈' A := by
  refine Quotient.inductionOn e (fun i => ?_)
  have h : mk (A.rep.elem i) ∈' mk A.rep := mem_mk_rep.mpr ⟨i, rfl⟩
  rwa [mk_rep A] at h

private theorem mem_iff_exists_rep.{u} {A x : ZFSet.{u}} :
    x ∈' A ↔ ∃ e : ElemRep A, x = repVal A e := by
  constructor
  · intro hx
    rw [← mk_rep A] at hx
    let ⟨i, hi⟩ := mem_mk_rep.mp hx
    exact ⟨Quotient.mk _ i, hi⟩
  · rintro ⟨e, rfl⟩; exact repVal_mem e

noncomputable def ofMem.{u} {A x : ZFSet.{u}} (hx : x ∈' A) : ElemRep A :=
  Classical.choose (mem_iff_exists_rep.mp hx)

private theorem repVal_ofMem.{u} {A x : ZFSet.{u}} (hx : x ∈' A) : repVal A (ofMem hx) = x :=
  (Classical.choose_spec (mem_iff_exists_rep.mp hx)).symm

/-- Empty set `∅`. -/
noncomputable def emptySet.{u} : ZFSet.{u} := collect PEmpty PEmpty.elim

theorem mem_emptySet.{u} {x : ZFSet.{u}} : ¬ (x ∈' emptySet.{u}) := by
  intro h; let ⟨e, _⟩ := mem_collect.mp h; exact e.elim

private theorem ulift_emptySet.{u, v} : (ulift.{u, v} (emptySet.{u})) = emptySet.{max u v} := by
  apply ext; intro z; simp [mem_ulift_iff, mem_emptySet]

/-- Unordered pair `{a, b}` and singleton `{a}`. -/
noncomputable def pair2.{u} (a b : ZFSet.{u}) : ZFSet.{u} :=
  collect (ULift.{u} Bool) (fun c => if c.down then a else b)

private theorem mem_pair2.{u} {z a b : ZFSet.{u}} : z ∈' pair2 a b ↔ z = a ∨ z = b := by
  simp only [pair2, mem_collect]
  constructor
  · rintro ⟨⟨b'⟩, h⟩; cases b' <;> simp at h
    · exact Or.inr h
    · exact Or.inl h
  · rintro (rfl | rfl)
    · exact ⟨ULift.up true, rfl⟩
    · exact ⟨ULift.up false, rfl⟩

private theorem ulift_pair2.{u, v} (a b : ZFSet.{u}) :
    (ulift.{u, v} (pair2 a b)) = pair2 ((ulift.{u, v} a)) ((ulift.{u, v} b)) := by
  apply ext; intro z; simp only [mem_ulift_iff, mem_pair2]
  exact ⟨fun ⟨_, hz, hx⟩ => by rcases hx with rfl | rfl <;> simp [hz],
         fun h => by rcases h with rfl | rfl; exact ⟨a, rfl, Or.inl rfl⟩; exact ⟨b, rfl, Or.inr rfl⟩⟩

noncomputable def singleton.{u} (a : ZFSet.{u}) : ZFSet.{u} := pair2 a a

theorem mem_singleton.{u} {z a : ZFSet.{u}} : z ∈' singleton a ↔ z = a := by
  simp [singleton, mem_pair2]

private theorem ulift_singleton.{u, v} (a : ZFSet.{u}) :
    (ulift.{u, v} (singleton a)) = singleton ((ulift.{u, v} a)) := ulift_pair2 a a

private theorem singleton_inj.{u} {a b : ZFSet.{u}} (h : singleton a = singleton b) : a = b :=
  mem_singleton.mp (h ▸ mem_singleton.mpr rfl)

/-- Kuratowski ordered pair `(a, b) = {{a}, {a, b}}`. -/
noncomputable def pairSet.{u} (a b : ZFSet.{u}) : ZFSet.{u} :=
  pair2 (singleton a) (pair2 a b)

private theorem ulift_pairSet.{u, v} (a b : ZFSet.{u}) :
    (ulift.{u, v} (pairSet a b)) = pairSet ((ulift.{u, v} a)) ((ulift.{u, v} b)) := by
  simp [pairSet, ulift_pair2, ulift_singleton]

theorem pairSet_inj.{u} {a b c d : ZFSet.{u}} (h : pairSet a b = pairSet c d) :
    a = c ∧ b = d := by
  have h1 : singleton a ∈' pairSet c d := h ▸ mem_pair2.mpr (Or.inl rfl)
  have h2 : pair2 a b ∈' pairSet c d := h ▸ mem_pair2.mpr (Or.inr rfl)
  have h4 : pair2 c d ∈' pairSet a b := h.symm ▸ mem_pair2.mpr (Or.inr rfl)
  have hac : a = c := by
    rcases mem_pair2.mp h1 with hs | hp
    · exact singleton_inj hs
    · exact (mem_singleton.mp (hp ▸ mem_pair2.mpr (Or.inl rfl))).symm
  refine ⟨hac, ?_⟩
  subst hac
  by_cases hab : a = b
  · subst hab
    have hd : d ∈' pair2 a a := by
      rcases mem_pair2.mp h4 with hs | hp
      · have : d ∈' pair2 a d := mem_pair2.mpr (Or.inr rfl)
        rw [hs] at this; exact this
      · have : d ∈' pair2 a d := mem_pair2.mpr (Or.inr rfl)
        rw [hp] at this; exact this
    rcases mem_pair2.mp hd with rfl | rfl <;> rfl
  · rcases mem_pair2.mp h2 with hs | hp
    · have : b ∈' pair2 a b := mem_pair2.mpr (Or.inr rfl)
      rw [hs] at this
      exact absurd (mem_singleton.mp this).symm hab
    · have : b ∈' pair2 a b := mem_pair2.mpr (Or.inr rfl)
      rw [hp] at this
      rcases mem_pair2.mp this with hba | hbd
      · exact absurd hba.symm hab
      · exact hbd

private theorem pairSet_ne_empty.{u} (a b : ZFSet.{u}) : pairSet a b ≠ emptySet := by
  intro h
  have hm : singleton a ∈' pairSet a b := mem_pair2.mpr (Or.inl rfl)
  rw [h] at hm
  exact mem_emptySet hm

noncomputable def fstSet.{u} (p : ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ a b, p = pairSet a b then Classical.choose h else emptySet

noncomputable def sndSet.{u} (p : ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ a b, p = pairSet a b then Classical.choose (Classical.choose_spec h) else emptySet

theorem fstSet_pairSet.{u} (a b : ZFSet.{u}) : fstSet (pairSet a b) = a := by
  have hex : ∃ x y, pairSet a b = pairSet x y := ⟨a, b, rfl⟩
  simp only [fstSet, hex, ↓reduceDIte]
  exact (pairSet_inj (Classical.choose_spec (Classical.choose_spec hex))).1.symm

theorem sndSet_pairSet.{u} (a b : ZFSet.{u}) : sndSet (pairSet a b) = b := by
  have hex : ∃ x y, pairSet a b = pairSet x y := ⟨a, b, rfl⟩
  simp only [sndSet, hex, ↓reduceDIte]
  exact (pairSet_inj (Classical.choose_spec (Classical.choose_spec hex))).2.symm

/-- Unit set `{∅}` and its unique inhabitant `∅`. -/
noncomputable def unitSet.{u} : ZFSet.{u} := singleton emptySet
noncomputable def unitVal.{u} : ZFSet.{u} := emptySet

theorem mem_unitSet.{u} {x : ZFSet.{u}} : x ∈' unitSet.{u} ↔ x = unitVal.{u} := mem_singleton

private theorem ulift_unitSet.{u, v} : (ulift.{u, v} (unitSet.{u})) = unitSet.{max u v} := by
  simp [unitSet, ulift_singleton, ulift_emptySet]

-- ---- Image, Sigma, Lam, Pi, App ----

noncomputable def image.{u} (A : ZFSet.{u}) (f : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  collect (ElemRep A) (fun e => f (repVal A e))

private theorem mem_image.{u} {A : ZFSet.{u}} {f : ZFSet.{u} → ZFSet.{u}} {z : ZFSet.{u}} :
    z ∈' image A f ↔ ∃ a, a ∈' A ∧ z = f a := by
  simp only [image, mem_collect]
  exact ⟨fun ⟨e, h⟩ => ⟨repVal A e, repVal_mem e, h⟩,
         fun ⟨a, ha, h⟩ => ⟨ofMem ha, by rw [repVal_ofMem, h]⟩⟩

/-- Dependent sum `Σ(x ∈ A), B x`. -/
noncomputable def sigmaSet.{u} (A : ZFSet.{u}) (B : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  collect (Σ e : ElemRep A, ElemRep (B (repVal A e)))
    (fun ⟨ea, eb⟩ => pairSet (repVal A ea) (repVal _ eb))

theorem mem_sigmaSet.{u} {A : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}} {z : ZFSet.{u}} :
    z ∈' sigmaSet A B ↔ ∃ a, a ∈' A ∧ ∃ b, b ∈' B a ∧ z = pairSet a b := by
  simp only [sigmaSet, mem_collect]
  constructor
  · rintro ⟨⟨ea, eb⟩, rfl⟩
    exact ⟨repVal A ea, repVal_mem ea, repVal _ eb, repVal_mem eb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    have hb' : b ∈' B (repVal A (ofMem ha)) := by rwa [repVal_ofMem]
    exact ⟨⟨ofMem ha, ofMem hb'⟩, by
      show pairSet a b = pairSet (repVal A (ofMem ha)) (repVal _ (ofMem hb'))
      rw [repVal_ofMem hb', repVal_ofMem ha]⟩

theorem sigmaSet_congr.{u} {A1 A2 : ZFSet.{u}} {B1 B2 : ZFSet.{u} → ZFSet.{u}}
    (hA : A1 = A2) (hB : ∀ a, a ∈' A1 → B1 a = B2 a) : sigmaSet A1 B1 = sigmaSet A2 B2 := by
  subst hA; apply ext; intro z; simp only [mem_sigmaSet]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨a, ha, b, hB a ha ▸ hb, h⟩,
         fun ⟨a, ha, b, hb, h⟩ => ⟨a, ha, b, (hB a ha).symm ▸ hb, h⟩⟩

/-- Function graph `λ(x ∈ A). g x = {(a, g a) | a ∈ A}`. -/
noncomputable def lamSet.{u} (A : ZFSet.{u}) (g : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  image A (fun a => pairSet a (g a))

theorem mem_lamSet.{u} {A : ZFSet.{u}} {g : ZFSet.{u} → ZFSet.{u}} {z : ZFSet.{u}} :
    z ∈' lamSet A g ↔ ∃ a, a ∈' A ∧ z = pairSet a (g a) := mem_image

theorem lamSet_congr.{u} {A1 A2 : ZFSet.{u}} {g1 g2 : ZFSet.{u} → ZFSet.{u}}
    (hA : A1 = A2) (hg : ∀ a, a ∈' A1 → g1 a = g2 a) : lamSet A1 g1 = lamSet A2 g2 := by
  subst hA; apply ext; intro z; simp only [mem_lamSet]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, by rw [h, hg a ha]⟩,
         fun ⟨a, ha, h⟩ => ⟨a, ha, by rw [h, hg a ha]⟩⟩

/-- Dependent function space `Π(x ∈ A), B x`. -/
noncomputable def piSet.{u} (A : ZFSet.{u}) (B : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  collect ((e : ElemRep A) → ElemRep (B (repVal A e)))
    (fun fn => collect (ElemRep A) (fun e => pairSet (repVal A e) (repVal _ (fn e))))

theorem mem_piSet.{u} {A : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}} {f : ZFSet.{u}} :
    f ∈' piSet A B ↔ ∃ g : ZFSet.{u} → ZFSet.{u}, (∀ a, a ∈' A → g a ∈' B a) ∧ f = lamSet A g := by
  simp only [piSet, mem_collect]
  constructor
  · rintro ⟨fn, rfl⟩
    let g : ZFSet.{u} → ZFSet.{u} := fun a =>
      if h : a ∈' A then repVal _ (fn (ofMem h)) else emptySet
    refine ⟨g, fun a ha => ?_, ?_⟩
    · simp only [g, ha, ↓reduceDIte]
      have hm := repVal_mem (fn (ofMem ha))
      exact (congrArg B (repVal_ofMem ha)) ▸ hm
    · apply ext; intro z; simp only [mem_collect, mem_lamSet]
      constructor
      · rintro ⟨e, rfl⟩
        refine ⟨repVal A e, repVal_mem e, ?_⟩
        simp only [g, repVal_mem e, ↓reduceDIte]
        have he : ofMem (repVal_mem e) = e := repVal_inj (repVal_ofMem _)
        rw [he]
      · rintro ⟨a, ha, rfl⟩
        refine ⟨ofMem ha, ?_⟩
        simp only [g, ha, ↓reduceDIte]
        exact congrArg (pairSet · _) (repVal_ofMem ha).symm
  · rintro ⟨g, hg, rfl⟩
    refine ⟨fun e => ofMem (hg (repVal A e) (repVal_mem e)), ?_⟩
    apply ext; intro z; simp only [mem_lamSet, mem_collect]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨ofMem ha, ?_⟩
      show pairSet a (g a) = pairSet (repVal A (ofMem ha)) (repVal _ (ofMem (hg (repVal A (ofMem ha)) (repVal_mem (ofMem ha)))))
      rw [repVal_ofMem (hg (repVal A (ofMem ha)) (repVal_mem (ofMem ha))), repVal_ofMem ha]
    · rintro ⟨e, rfl⟩
      exact ⟨repVal A e, repVal_mem e, by rw [repVal_ofMem]⟩

theorem lamSet_mem_piSet.{u} {A : ZFSet.{u}} {B g : ZFSet.{u} → ZFSet.{u}}
    (hg : ∀ a, a ∈' A → g a ∈' B a) : lamSet A g ∈' piSet A B :=
  mem_piSet.mpr ⟨g, hg, rfl⟩

theorem piSet_congr.{u} {A1 A2 : ZFSet.{u}} {B1 B2 : ZFSet.{u} → ZFSet.{u}}
    (hA : A1 = A2) (hB : ∀ a, a ∈' A1 → B1 a = B2 a) : piSet A1 B1 = piSet A2 B2 := by
  subst hA; apply ext; intro f; simp only [mem_piSet]
  exact ⟨fun ⟨g, hg, h⟩ => ⟨g, fun a ha => hB a ha ▸ hg a ha, h⟩,
         fun ⟨g, hg, h⟩ => ⟨g, fun a ha => (hB a ha).symm ▸ hg a ha, h⟩⟩

noncomputable def appSet.{u} (f a : ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ b, pairSet a b ∈' f then Classical.choose h else emptySet

theorem appSet_lamSet.{u} {A : ZFSet.{u}} {g : ZFSet.{u} → ZFSet.{u}} {a : ZFSet.{u}}
    (ha : a ∈' A) : appSet (lamSet A g) a = g a := by
  have hex : ∃ b, pairSet a b ∈' lamSet A g := ⟨g a, mem_lamSet.mpr ⟨a, ha, rfl⟩⟩
  simp only [appSet, hex, ↓reduceDIte]
  rcases mem_lamSet.mp (Classical.choose_spec hex) with ⟨a', _, heq⟩
  rcases pairSet_inj heq with ⟨rfl, hb'⟩; exact hb'

theorem appSet_mem.{u} {A : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}} {f a : ZFSet.{u}}
    (hf : f ∈' piSet A B) (ha : a ∈' A) : appSet f a ∈' B a := by
  rcases mem_piSet.mp hf with ⟨g, hg, rfl⟩
  rw [appSet_lamSet ha]; exact hg a ha

theorem piSet_eta.{u} {A : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}} {f g : ZFSet.{u}}
    (hf : f ∈' piSet A B) (hg : g ∈' piSet A B)
    (heq : ∀ a, a ∈' A → appSet f a = appSet g a) : f = g := by
  rcases mem_piSet.mp hf with ⟨f', _, rfl⟩
  rcases mem_piSet.mp hg with ⟨g', _, rfl⟩
  apply lamSet_congr rfl; intro a ha
  have := heq a ha; rwa [appSet_lamSet ha, appSet_lamSet ha] at this

-- ---- Natural numbers, Identity, Squash ----

noncomputable def succSet.{u} (x : ZFSet.{u}) : ZFSet.{u} := pairSet unitSet x

noncomputable def natOfNat.{u} : Nat → ZFSet.{u}
  | 0 => emptySet
  | n + 1 => succSet (natOfNat n)

private theorem natOfNat_ne_zero.{u} (n : Nat) : natOfNat.{u} (n + 1) ≠ natOfNat.{u} 0 :=
  pairSet_ne_empty unitSet (natOfNat n)

private theorem natOfNat_inj.{u} : ∀ {m n : Nat}, natOfNat.{u} m = natOfNat.{u} n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h.symm (natOfNat_ne_zero _)
  | _ + 1, 0, h => absurd h (natOfNat_ne_zero _)
  | _ + 1, _ + 1, h => congrArg Nat.succ (natOfNat_inj (pairSet_inj h).2)

private theorem ulift_natOfNat.{u, v} : ∀ (n : Nat),
    (ulift.{u, v} (natOfNat.{u} n)) = natOfNat.{max u v} n
  | 0 => ulift_emptySet
  | n + 1 => by simp [natOfNat, succSet, ulift_pairSet, ulift_unitSet, ulift_natOfNat n]

noncomputable def natSet.{u} : ZFSet.{u} :=
  collect (ULift.{u} Nat) (fun n => natOfNat n.down)

theorem mem_natSet.{u} {x : ZFSet.{u}} : x ∈' natSet.{u} ↔ ∃ n : Nat, x = natOfNat n := by
  simp only [natSet, mem_collect]
  exact ⟨fun ⟨⟨n⟩, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨ULift.up n, h⟩⟩

private theorem ulift_natSet.{u, v} : (ulift.{u, v} (natSet.{u})) = natSet.{max u v} := by
  apply ext; intro z; simp only [mem_ulift_iff, mem_natSet]
  exact ⟨fun ⟨_, hz, n, hx⟩ => ⟨n, by rw [hz, hx, ulift_natOfNat]⟩,
         fun ⟨n, hz⟩ => ⟨natOfNat n, by rw [hz, ulift_natOfNat], n, rfl⟩⟩

noncomputable def toNatSet.{u} (x : ZFSet.{u}) : Nat :=
  if h : ∃ n : Nat, x = natOfNat n then Classical.choose h else 0

theorem toNatSet_natOfNat.{u} (n : Nat) : toNatSet (natOfNat.{u} n) = n := by
  have hex : ∃ k : Nat, natOfNat.{u} n = natOfNat k := ⟨n, rfl⟩
  simp only [toNatSet, hex, ↓reduceDIte]
  exact (natOfNat_inj (Classical.choose_spec hex)).symm

noncomputable def elimNatSet.{u} (bv : ZFSet.{u})
    (stf : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (s : ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ n : Nat, s = natOfNat n then
    Nat.rec bv (fun k ih => stf (natOfNat k) ih) (Classical.choose h)
  else emptySet

private theorem elimNatSet_natOfNat.{u} (bv : ZFSet.{u})
    (stf : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (n : Nat) :
    elimNatSet bv stf (natOfNat n) = Nat.rec bv (fun k ih => stf (natOfNat k) ih) n := by
  have hex : ∃ k : Nat, natOfNat.{u} n = natOfNat k := ⟨n, rfl⟩
  simp only [elimNatSet, hex, ↓reduceDIte]
  rw [(natOfNat_inj (Classical.choose_spec hex)).symm]

theorem elimNatSet_zero.{u} (bv : ZFSet.{u}) (stf : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) :
    elimNatSet bv stf (natOfNat 0) = bv := elimNatSet_natOfNat bv stf 0

theorem elimNatSet_succ.{u} (bv : ZFSet.{u}) (stf : ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (n : Nat) :
    elimNatSet bv stf (succSet (natOfNat n)) =
      stf (natOfNat n) (elimNatSet bv stf (natOfNat n)) := by
  change elimNatSet bv stf (natOfNat (n + 1)) = _
  rw [elimNatSet_natOfNat, elimNatSet_natOfNat]

/-- Proof-irrelevant identity / strict equality set. -/
noncomputable def idSet.{u} (a b : ZFSet.{u}) : ZFSet.{u} :=
  if a = b then unitSet else emptySet

theorem mem_idSet.{u} {a b x : ZFSet.{u}} : x ∈' idSet a b ↔ a = b ∧ x = unitVal := by
  by_cases h : a = b <;> simp [idSet, h, mem_unitSet, mem_emptySet]

/-- Propositional truncation / squash set. -/
noncomputable def squashSet.{u} (A : ZFSet.{u}) : ZFSet.{u} :=
  if ∃ x, x ∈' A then unitSet else emptySet

theorem mem_squashSet.{u} {A x : ZFSet.{u}} : x ∈' squashSet A ↔ (∃ a, a ∈' A) ∧ x = unitVal := by
  by_cases h : ∃ a, a ∈' A <;> simp [squashSet, h, mem_unitSet, mem_emptySet]

private theorem ulift_sigmaSet.{u, v} (A : ZFSet.{u}) (B : ZFSet.{u} → ZFSet.{u})
    (B' : ZFSet.{max u v} → ZFSet.{max u v})
    (hB : ∀ a, a ∈' A → (ulift.{u, v} (B a)) = B' ((ulift.{u, v} a))) :
    (ulift.{u, v} (sigmaSet A B)) = sigmaSet ((ulift.{u, v} A)) B' := by
  apply ext; intro z
  rw [mem_ulift_iff, mem_sigmaSet]
  constructor
  · rintro ⟨_, rfl, h⟩
    rcases mem_sigmaSet.mp h with ⟨a, ha, b, hb, rfl⟩
    exact ⟨a.ulift, ulift_mem_iff.mpr ha, b.ulift, hB a ha ▸ ulift_mem_iff.mpr hb, ulift_pairSet a b⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases mem_ulift_iff.mp ha with ⟨a0, rfl, ha0⟩
    rw [← hB a0 ha0] at hb
    rcases mem_ulift_iff.mp hb with ⟨b0, rfl, hb0⟩
    exact ⟨pairSet a0 b0, (ulift_pairSet a0 b0).symm, mem_sigmaSet.mpr ⟨a0, ha0, b0, hb0, rfl⟩⟩

private theorem ulift_lamSet.{u, v} (A : ZFSet.{u}) (g : ZFSet.{u} → ZFSet.{u})
    (g' : ZFSet.{max u v} → ZFSet.{max u v})
    (hg : ∀ a, a ∈' A → (ulift.{u, v} (g a)) = g' ((ulift.{u, v} a))) :
    (ulift.{u, v} (lamSet A g)) = lamSet ((ulift.{u, v} A)) g' := by
  apply ext; intro z
  rw [mem_ulift_iff, mem_lamSet]
  constructor
  · rintro ⟨_, rfl, h⟩
    rcases mem_lamSet.mp h with ⟨a, ha, rfl⟩
    exact ⟨a.ulift, ulift_mem_iff.mpr ha, by rw [ulift_pairSet, hg a ha]⟩
  · rintro ⟨a, ha, rfl⟩
    rcases mem_ulift_iff.mp ha with ⟨a0, rfl, ha0⟩
    exact ⟨pairSet a0 (g a0), by rw [ulift_pairSet, hg a0 ha0], mem_lamSet.mpr ⟨a0, ha0, rfl⟩⟩

private theorem ulift_piSet.{u, v} (A : ZFSet.{u}) (B : ZFSet.{u} → ZFSet.{u})
    (B' : ZFSet.{max u v} → ZFSet.{max u v})
    (hB : ∀ a, a ∈' A → (ulift.{u, v} (B a)) = B' ((ulift.{u, v} a))) :
    (ulift.{u, v} (piSet A B)) = piSet ((ulift.{u, v} A)) B' := by
  apply ext; intro f
  rw [mem_ulift_iff, mem_piSet]
  constructor
  · rintro ⟨_, rfl, h⟩
    rcases mem_piSet.mp h with ⟨g, hg, rfl⟩
    let g' : ZFSet.{max u v} → ZFSet.{max u v} := fun a =>
      if h : ∃ a0 : ZFSet.{u}, a = (ulift.{u, v} a0) then (ulift.{u, v} (g (Classical.choose h)))
      else emptySet
    have hg'_eq : ∀ a0, a0 ∈' A → (ulift.{u, v} (g a0)) = g' ((ulift.{u, v} a0)) := by
      intro a0 _
      have hex : ∃ x : ZFSet.{u}, (ulift.{u, v} a0) = (ulift.{u, v} x) := ⟨a0, rfl⟩
      simp only [g', hex, ↓reduceDIte]
      exact congrArg (fun x => (ulift.{u, v} (g x))) (ulift_inj (Classical.choose_spec hex))
    refine ⟨g', fun a ha => ?_, ulift_lamSet A g g' hg'_eq⟩
    rcases mem_ulift_iff.mp ha with ⟨a0, rfl, ha0⟩
    rw [← hg'_eq a0 ha0, ← hB a0 ha0]; exact ulift_mem_iff.mpr (hg a0 ha0)
  · rintro ⟨g', hg', rfl⟩
    have hex_g : ∀ a0, a0 ∈' A → ∃ b0 : ZFSet.{u}, g' ((ulift.{u, v} a0)) = (ulift.{u, v} b0) ∧ b0 ∈' B a0 :=
      fun a0 ha0 => mem_ulift_iff.mp (hB a0 ha0 ▸ hg' a0.ulift (ulift_mem_iff.mpr ha0))
    let g : ZFSet.{u} → ZFSet.{u} := fun a0 =>
      if h : a0 ∈' A then Classical.choose (hex_g a0 h) else emptySet
    have hg_eq : ∀ a0, a0 ∈' A → (ulift.{u, v} (g a0)) = g' ((ulift.{u, v} a0)) :=
      fun a0 ha0 => by simp only [g, ha0, ↓reduceDIte]; exact (Classical.choose_spec (hex_g a0 ha0)).1.symm
    have hg_mem : ∀ a0, a0 ∈' A → g a0 ∈' B a0 :=
      fun a0 ha0 => by simp only [g, ha0, ↓reduceDIte]; exact (Classical.choose_spec (hex_g a0 ha0)).2
    exact ⟨lamSet A g, (ulift_lamSet A g g' hg_eq).symm, lamSet_mem_piSet hg_mem⟩

theorem emptySet_mem_ULevel {l : Nat} (hl : l ≤ 3) : emptySet.{4} ∈' ULevel l :=
  ULevel_sub (Nat.zero_le _) hl (mem_U0.mpr ⟨emptySet.{0}, ulift_emptySet.symm⟩)

theorem unitSet_mem_ULevel {l : Nat} (hl : l ≤ 3) : unitSet.{4} ∈' ULevel l :=
  ULevel_sub (Nat.zero_le _) hl (mem_U0.mpr ⟨unitSet.{0}, ulift_unitSet.symm⟩)

theorem natSet_mem_U0 : natSet.{4} ∈' U0 :=
  mem_U0.mpr ⟨natSet.{0}, ulift_natSet.symm⟩

theorem idSet_mem_ULevel {l : Nat} (hl : l ≤ 3) (a b : ZFSet.{4}) : idSet a b ∈' ULevel l := by
  by_cases h : a = b <;> simp [idSet, h, unitSet_mem_ULevel hl, emptySet_mem_ULevel hl]

theorem squashSet_mem_ULevel {l : Nat} (hl : l ≤ 3) (A : ZFSet.{4}) : squashSet A ∈' ULevel l := by
  by_cases h : ∃ x, x ∈' A <;> simp [squashSet, h, unitSet_mem_ULevel hl, emptySet_mem_ULevel hl]

private theorem dep_mem_ULevel_aux.{u, v}
    {op_u : ZFSet.{u} → (ZFSet.{u} → ZFSet.{u}) → ZFSet.{u}}
    {op_v : ZFSet.{max u v} → (ZFSet.{max u v} → ZFSet.{max u v}) → ZFSet.{max u v}}
    (hcomm : ∀ (A : ZFSet.{u}) (B : ZFSet.{u} → ZFSet.{u}) (B' : ZFSet.{max u v} → ZFSet.{max u v}),
      (∀ a, a ∈' A → (ulift.{u, v} (B a)) = B' ((ulift.{u, v} a))) →
      (ulift.{u, v} (op_u A B)) = op_v ((ulift.{u, v} A)) B')
    {A : ZFSet.{max u v}} {B' : ZFSet.{max u v} → ZFSet.{max u v}}
    (hA : ∃ A0 : ZFSet.{u}, A = (ulift.{u, v} A0))
    (hB : ∀ a, a ∈' A → ∃ B0 : ZFSet.{u}, B' a = (ulift.{u, v} B0)) :
    ∃ R : ZFSet.{u}, op_v A B' = (ulift.{u, v} R) := by
  rcases hA with ⟨A0, rfl⟩
  let B0 : ZFSet.{u} → ZFSet.{u} := fun a0 =>
    if h : a0 ∈' A0 then Classical.choose (hB a0.ulift (ulift_mem_iff.mpr h)) else emptySet
  have hB_eq : ∀ a0, a0 ∈' A0 → (ulift.{u, v} (B0 a0)) = B' ((ulift.{u, v} a0)) :=
    fun a0 ha0 => by simp only [B0, ha0, ↓reduceDIte]; exact (Classical.choose_spec (hB a0.ulift (ulift_mem_iff.mpr ha0))).symm
  exact ⟨op_u A0 B0, (hcomm A0 B0 B' hB_eq).symm⟩

theorem piSet_mem_ULevel {l : Nat} (hl : l ≤ 3) {A : ZFSet.{4}} {B : ZFSet.{4} → ZFSet.{4}}
    (hA : A ∈' ULevel l) (hB : ∀ a, a ∈' A → B a ∈' ULevel l) : piSet A B ∈' ULevel l := by
  have hn : l ≤ 3 := hl
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hcases with h | h | h | h <;> simp only [ULevel, h] at hA hB ⊢
  · exact mem_U0.mpr (dep_mem_ULevel_aux.{0, 4} ulift_piSet.{0, 4} (mem_U0.mp hA) (fun a ha => mem_U0.mp (hB a ha)))
  · exact mem_U1.mpr (dep_mem_ULevel_aux.{1, 4} ulift_piSet.{1, 4} (mem_U1.mp hA) (fun a ha => mem_U1.mp (hB a ha)))
  · exact mem_U2.mpr (dep_mem_ULevel_aux.{2, 4} ulift_piSet.{2, 4} (mem_U2.mp hA) (fun a ha => mem_U2.mp (hB a ha)))
  · exact mem_U3.mpr (dep_mem_ULevel_aux.{3, 4} ulift_piSet.{3, 4} (mem_U3.mp hA) (fun a ha => mem_U3.mp (hB a ha)))

theorem sigmaSet_mem_ULevel {l : Nat} (hl : l ≤ 3) {A : ZFSet.{4}} {B : ZFSet.{4} → ZFSet.{4}}
    (hA : A ∈' ULevel l) (hB : ∀ a, a ∈' A → B a ∈' ULevel l) : sigmaSet A B ∈' ULevel l := by
  have hn : l ≤ 3 := hl
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hcases with h | h | h | h <;> simp only [ULevel, h] at hA hB ⊢
  · exact mem_U0.mpr (dep_mem_ULevel_aux.{0, 4} ulift_sigmaSet.{0, 4} (mem_U0.mp hA) (fun a ha => mem_U0.mp (hB a ha)))
  · exact mem_U1.mpr (dep_mem_ULevel_aux.{1, 4} ulift_sigmaSet.{1, 4} (mem_U1.mp hA) (fun a ha => mem_U1.mp (hB a ha)))
  · exact mem_U2.mpr (dep_mem_ULevel_aux.{2, 4} ulift_sigmaSet.{2, 4} (mem_U2.mp hA) (fun a ha => mem_U2.mp (hB a ha)))
  · exact mem_U3.mpr (dep_mem_ULevel_aux.{3, 4} ulift_sigmaSet.{3, 4} (mem_U3.mp hA) (fun a ha => mem_U3.mp (hB a ha)))

/-! Finite lists as the initial algebra for X ↦ 1 + A × X. -/
noncomputable section

-- Index by small representatives so the collection lives at A's own rank.
private def encode.{u} (A : ZFSet.{u}) : List (ElemRep A) → ZFSet.{u}
  | [] => emptySet
  | a :: xs => pairSet (repVal A a) (encode A xs)

def listSet.{u} (A : ZFSet.{u}) := collect (List (ElemRep A)) (encode A)

theorem list_nil.{u} (A : ZFSet.{u}) : emptySet ∈' listSet A :=
  mem_collect.mpr ⟨[], rfl⟩

theorem list_cons.{u} {A a t : ZFSet.{u}} (ha : a ∈' A) (ht : t ∈' listSet A) :
    pairSet a t ∈' listSet A := by
  obtain ⟨xs, rfl⟩ := mem_collect.mp ht
  exact mem_collect.mpr ⟨ofMem ha :: xs, by rw [encode, repVal_ofMem]⟩

private theorem list_induction.{u} {A t : ZFSet.{u}} {P : ZFSet.{u} → Prop}
    (ht : t ∈' listSet A) (nil : P emptySet)
    (cons : ∀ a t, a ∈' A → t ∈' listSet A → P t → P (pairSet a t)) : P t := by
  obtain ⟨xs, rfl⟩ := mem_collect.mp ht
  clear ht
  induction xs with
  | nil => exact nil
  | cons a xs ih => exact cons _ _ (repVal_mem a) (mem_collect.mpr ⟨xs, rfl⟩) ih

private theorem ulift_listSet.{u, v} (A : ZFSet.{u}) :
    ulift.{u,v} (listSet A) = listSet (ulift.{u,v} A) := by
  apply ext
  intro z
  rw [mem_ulift_iff]
  constructor
  · rintro ⟨x, rfl, hx⟩
    refine list_induction (P := fun y => ulift.{u,v} y ∈' listSet (ulift.{u,v} A)) hx ?_ ?_
    · simp only [ulift_emptySet]; exact list_nil _
    · intro a t ha _ ih; simp only [ulift_pairSet]; exact list_cons (ulift_mem_iff.mpr ha) ih
  · intro hz
    refine list_induction (P := fun y => ∃ x, y = ulift.{u,v} x ∧ x ∈' listSet A) hz ?_ ?_
    · exact ⟨emptySet, ulift_emptySet.symm, list_nil _⟩
    · intro a t ha _ ih
      obtain ⟨b, rfl, hb⟩ := mem_ulift_iff.mp ha
      obtain ⟨s, rfl, hs⟩ := ih
      exact ⟨pairSet b s, (ulift_pairSet b s).symm, list_cons hb hs⟩

theorem listSet_mem_ULevel {l : Nat} (hl : l ≤ 3) {A : ZFSet.{4}}
    (ha : A ∈' ULevel l) : listSet A ∈' ULevel l := by
  have cases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;>
    simp only [ULevel, mem_U0, mem_U1, mem_U2, mem_U3] at ha ⊢ <;>
    obtain ⟨B, rfl⟩ := ha <;> exact ⟨listSet B, (ulift_listSet B).symm⟩

private theorem encode_inj.{u} {A : ZFSet.{u}} {xs ys : List (ElemRep A)}
    (h : encode A xs = encode A ys) : xs = ys := by
  induction xs generalizing ys <;> cases ys <;> simp only [encode] at h
  · rfl
  · exact (pairSet_ne_empty _ _ h.symm).elim
  · exact (pairSet_ne_empty _ _ h).elim
  · rename_i ih _ _
    obtain ⟨a,b⟩ := pairSet_inj h
    rw [repVal_inj a, ih b]

def IsListRec (A : ZFSet.{4}) (B : ZFSet.{4} → ZFSet.{4}) (z : ZFSet.{4})
    (s : ZFSet.{4} → ZFSet.{4} → ZFSet.{4} → ZFSet.{4}) (f : ZFSet.{4}) :=
  f ∈' piSet (listSet A) B ∧ appSet f emptySet = z ∧
  ∀ a t, a ∈' A → t ∈' listSet A → appSet f (pairSet a t) = s a t (appSet f t)

/-- Dependent recursion with both computation equations and graph uniqueness.
Constant B and a step ignoring the tail specialize to initiality. -/
theorem list_initial {A : ZFSet.{4}} (B : ZFSet.{4} → ZFSet.{4}) {z : ZFSet.{4}}
    (s : ZFSet.{4} → ZFSet.{4} → ZFSet.{4} → ZFSet.{4}) (hz : z ∈' B emptySet)
    (hs : ∀ a t r, a ∈' A → t ∈' listSet A → r ∈' B t → s a t r ∈' B (pairSet a t)) :
    ∃ f, IsListRec A B z s f ∧ ∀ g, IsListRec A B z s g → g = f := by
  classical
  let run : List (ElemRep A) → ZFSet.{4} :=
    List.rec z (fun a xs r => s (repVal A a) (encode A xs) r)
  let go := fun t => if h : t ∈' listSet A then run (mem_collect.mp h).choose else emptySet
  have atCode (xs) : go (encode A xs) = run xs := by
    have h : encode A xs ∈' listSet A := mem_collect.mpr ⟨xs,rfl⟩
    unfold go
    rw [dif_pos h]
    exact congrArg run (encode_inj (mem_collect.mp h).choose_spec.symm)
  let f := lamSet (listSet A) go
  have spec : IsListRec A B z s f := by
    refine ⟨lamSet_mem_piSet ?_, (appSet_lamSet (list_nil A)).trans (atCode []), ?_⟩
    · intro t ht
      obtain ⟨xs, rfl⟩ := mem_collect.mp ht
      rw [atCode]
      clear ht
      induction xs with
      | nil => exact hz
      | cons a xs ih => exact hs _ _ _ (repVal_mem a) (mem_collect.mpr ⟨xs,rfl⟩) ih
    · intro a t ha ht
      unfold f
      rw [appSet_lamSet (list_cons ha ht), appSet_lamSet ht]
      obtain ⟨xs, rfl⟩ := mem_collect.mp ht
      obtain ⟨b, rfl⟩ := mem_iff_exists_rep.mp ha
      rw [atCode xs]
      exact atCode (b :: xs)
  refine ⟨f, spec, fun g hg => piSet_eta hg.1 spec.1 ?_⟩
  intro t ht
  refine list_induction (P := fun y => appSet g y = appSet f y) ht ?_ ?_
  · exact hg.2.1.trans spec.2.1.symm
  · intro a t ha ht ih; simp only [hg.2.2 a t ha ht, spec.2.2 a t ha ht, ih]

end

/-! Well-founded trees for the polynomial X ↦ Σ a : A, (B a → X). -/
noncomputable section

-- The index type stays small even for infinitely branching nodes.
private inductive Tree.{u} (A : ZFSet.{u}) (B : ZFSet.{u} → ZFSet.{u}) : Type u where
  | node (a : ElemRep A) (kids : ElemRep (B (repVal A a)) → Tree A B)

private def graph.{u} (D : ZFSet.{u}) (f : ElemRep D → ZFSet.{u}) :=
  lamSet D fun b => if h : b ∈' D then f (ofMem h) else emptySet

private theorem graph_at.{u} {D : ZFSet.{u}} (f : ElemRep D → ZFSet.{u}) (i : ElemRep D) :
    appSet (graph D f) (repVal D i) = f i := by
  unfold graph
  rw [appSet_lamSet (repVal_mem i), dif_pos (repVal_mem i),
    repVal_inj (repVal_ofMem (repVal_mem i))]

private def code.{u} {A : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}} :
    Tree A B → ZFSet.{u} :=
  Tree.rec fun a _ ih => pairSet (repVal A a) (graph (B (repVal A a)) ih)

def wSet.{u} (A : ZFSet.{u}) (B : ZFSet.{u} → ZFSet.{u}) :=
  collect (Tree A B) code

private theorem code_inj.{u} {A : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}}
    {t s : Tree A B} (h : code t = code s) : t = s := by
  induction t generalizing s with
  | node a k ih =>
    cases s with
    | node b j =>
      obtain ⟨e, d⟩ := pairSet_inj h
      obtain rfl := repVal_inj e
      congr 1
      funext i
      apply ih i
      exact (graph_at (fun x => code (k x)) i).symm.trans
        ((congrArg (fun f => appSet f (repVal _ i)) d).trans (graph_at (fun x => code (j x)) i))

theorem w_sup.{u} {A a f : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}}
    (ha : a ∈' A) (hf : f ∈' piSet (B a) (fun _ => wSet A B)) :
    pairSet a f ∈' wSet A B := by
  obtain ⟨i, rfl⟩ := mem_iff_exists_rep.mp ha
  obtain ⟨g, hg, rfl⟩ := mem_piSet.mp hf
  let k := fun j : ElemRep (B (repVal A i)) => (mem_collect.mp (hg _ (repVal_mem j))).choose
  refine mem_collect.mpr ⟨.node i k, congrArg (pairSet _) (lamSet_congr rfl ?_)⟩
  intro b hb
  rw [dif_pos hb]
  exact (congrArg g (repVal_ofMem hb)).symm.trans
    (mem_collect.mp (hg _ (repVal_mem (ofMem hb)))).choose_spec

private theorem w_ind.{u} {A t : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}} {P : ZFSet.{u} → Prop}
    (ht : t ∈' wSet A B)
    (step : ∀ a f, a ∈' A → f ∈' piSet (B a) (fun _ => wSet A B) →
      (∀ b, b ∈' B a → P (appSet f b)) → P (pairSet a f)) : P t := by
  obtain ⟨s, rfl⟩ := mem_collect.mp ht
  clear ht
  induction s with
  | node a k ih =>
    apply step _ _ (repVal_mem a)
    · apply lamSet_mem_piSet
      intro b hb
      rw [dif_pos hb]
      exact mem_collect.mpr ⟨k (ofMem hb), rfl⟩
    · intro b hb
      obtain ⟨j, rfl⟩ := mem_iff_exists_rep.mp hb
      rw [graph_at]
      exact ih j

private theorem ulift_wSet.{u, v} (A : ZFSet.{u}) (B : ZFSet.{u} → ZFSet.{u})
    (C : ZFSet.{max u v} → ZFSet.{max u v})
    (h : ∀ a, a ∈' A → ulift.{u,v} (B a) = C a.ulift) :
    ulift.{u,v} (wSet A B) = wSet A.ulift C := by
  apply ext
  intro t
  constructor
  · intro ht
    obtain ⟨s, rfl, hs⟩ := mem_ulift_iff.mp ht
    refine w_ind (P := fun x => ulift.{u,v} x ∈' wSet A.ulift C) hs ?_
    intro a f ha hf ih
    rw [ulift_pairSet]
    apply w_sup (ulift_mem_iff.mpr ha)
    rw [← h a ha]
    obtain ⟨g, hg, rfl⟩ := mem_piSet.mp hf
    let down := fun b : ZFSet.{max u v} =>
      if e : ∃ x : ZFSet.{u}, b = x.ulift then e.choose else emptySet
    have eq (b : ZFSet.{u}) : down b.ulift = b := by
      have e : ∃ x : ZFSet.{u}, ulift.{u,v} b = x.ulift := ⟨b, rfl⟩
      unfold down
      rw [dif_pos e]
      exact ulift_inj e.choose_spec.symm
    rw [ulift_lamSet _ _ (fun b => ulift.{u,v} (g (down b))) (by intro b _; simp only [eq])]
    apply lamSet_mem_piSet
    intro b hb
    obtain ⟨x, rfl, hx⟩ := mem_ulift_iff.mp hb
    rw [eq, ← appSet_lamSet (g := g) hx]
    exact ih x hx
  · intro ht
    refine w_ind (P := fun x => x ∈' ulift.{u,v} (wSet A B)) ht ?_
    intro a f ha hf ih
    obtain ⟨x, rfl, hx⟩ := mem_ulift_iff.mp ha
    have small : f ∈' ulift.{u,v} (piSet (B x) (fun _ => wSet A B)) := by
      rw [ulift_piSet _ _ (fun _ => ulift.{u,v} (wSet A B)) (by intros; rfl), h x hx]
      obtain ⟨g, hg, rfl⟩ := mem_piSet.mp hf
      apply lamSet_mem_piSet
      intro b hb
      rw [← appSet_lamSet (g := g) hb]
      exact ih b hb
    obtain ⟨g, rfl, hg⟩ := mem_ulift_iff.mp small
    rw [← ulift_pairSet]
    exact ulift_mem_iff.mpr (w_sup hx hg)

theorem wSet_mem_ULevel {l : Nat} (hl : l ≤ 3) {A : ZFSet.{4}} {B : ZFSet.{4} → ZFSet.{4}}
    (hA : A ∈' ULevel l) (hB : ∀ a, a ∈' A → B a ∈' ULevel l) : wSet A B ∈' ULevel l := by
  have hn : l ≤ 3 := hl
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hcases with h | h | h | h <;> simp only [ULevel, h] at hA hB ⊢
  · exact mem_U0.mpr (dep_mem_ULevel_aux.{0, 4} ulift_wSet.{0, 4} (mem_U0.mp hA) (fun a ha => mem_U0.mp (hB a ha)))
  · exact mem_U1.mpr (dep_mem_ULevel_aux.{1, 4} ulift_wSet.{1, 4} (mem_U1.mp hA) (fun a ha => mem_U1.mp (hB a ha)))
  · exact mem_U2.mpr (dep_mem_ULevel_aux.{2, 4} ulift_wSet.{2, 4} (mem_U2.mp hA) (fun a ha => mem_U2.mp (hB a ha)))
  · exact mem_U3.mpr (dep_mem_ULevel_aux.{3, 4} ulift_wSet.{3, 4} (mem_U3.mp hA) (fun a ha => mem_U3.mp (hB a ha)))

def IsWRec (A : ZFSet.{4}) (B C : ZFSet.{4} → ZFSet.{4})
    (s : ZFSet.{4} → ZFSet.{4} → ZFSet.{4} → ZFSet.{4}) (r : ZFSet.{4}) : Prop :=
  r ∈' piSet (wSet A B) C ∧
  ∀ a f, a ∈' A → f ∈' piSet (B a) (fun _ => wSet A B) →
    appSet r (pairSet a f) = s a f (lamSet (B a) fun b => appSet r (appSet f b))

/-- The step receives the label, the child graph and the graph of recursive results. -/
theorem w_initial {A : ZFSet.{4}} {B : ZFSet.{4} → ZFSet.{4}} (C : ZFSet.{4} → ZFSet.{4})
    (s : ZFSet.{4} → ZFSet.{4} → ZFSet.{4} → ZFSet.{4})
    (hs : ∀ a f r, a ∈' A → f ∈' piSet (B a) (fun _ => wSet A B) →
      r ∈' piSet (B a) (fun b => C (appSet f b)) → s a f r ∈' C (pairSet a f)) :
    ∃ r, IsWRec A B C s r ∧ ∀ q, IsWRec A B C s q → q = r := by
  let run : Tree A B → ZFSet.{4} := Tree.rec fun i k ih =>
    s (repVal A i) (graph (B (repVal A i)) (fun j => code (k j))) (graph (B (repVal A i)) ih)
  let go := fun t => if h : t ∈' wSet A B then run (mem_collect.mp h).choose else emptySet
  have atCode (t : Tree A B) : go (code t) = run t := by
    have h : code t ∈' wSet A B := mem_collect.mpr ⟨t, rfl⟩
    unfold go
    rw [dif_pos h]
    exact congrArg run (code_inj (mem_collect.mp h).choose_spec.symm)
  let r := lamSet (wSet A B) go
  have eq : ∀ a f, a ∈' A → f ∈' piSet (B a) (fun _ => wSet A B) →
      appSet r (pairSet a f) = s a f (lamSet (B a) fun b => appSet r (appSet f b)) := by
    intro a f ha hf
    obtain ⟨⟨i, k⟩, e⟩ := mem_collect.mp (w_sup ha hf)
    obtain ⟨rfl, rfl⟩ := pairSet_inj e
    unfold r
    rw [appSet_lamSet (w_sup ha hf)]
    refine (atCode (.node i k)).trans ?_
    refine congrArg (s _ _) (lamSet_congr rfl ?_)
    intro b hb
    obtain ⟨j, rfl⟩ := mem_iff_exists_rep.mp hb
    rw [graph_at, dif_pos hb]
    have hm : code (k j) ∈' wSet A B := mem_collect.mpr ⟨_, rfl⟩
    change run (k (ofMem hb)) = appSet (lamSet (wSet A B) go) (code (k j))
    rw [appSet_lamSet hm]
    exact (congrArg (fun x => run (k x)) (repVal_inj (repVal_ofMem hb))).trans (atCode (k j)).symm
  have spec : IsWRec A B C s r := by
    refine ⟨?_, eq⟩
    have typed (t) (ht : t ∈' wSet A B) : appSet r t ∈' C t := by
      refine w_ind (P := fun x => appSet r x ∈' C x) ht ?_
      intro a f ha hf ih
      rw [eq a f ha hf]
      exact hs _ _ _ ha hf (lamSet_mem_piSet ih)
    apply lamSet_mem_piSet
    intro t ht
    simpa only [r, appSet_lamSet ht] using typed t ht
  refine ⟨r, spec, fun q hq => piSet_eta hq.1 spec.1 ?_⟩
  intro t ht
  refine w_ind (P := fun x => appSet q x = appSet r x) ht ?_
  intro a f ha hf ih
  rw [hq.2 a f ha hf, eq a f ha hf]
  exact congrArg (s a f) (lamSet_congr rfl ih)

end

/-! Streams as the final coalgebra for X ↦ A × X. -/
noncomputable section

def streamSet (A : ZFSet.{4}) := piSet natSet (fun _ => A)

def headSet (s : ZFSet.{4}) := appSet s (natOfNat 0)

def tailSet (s : ZFSet.{4}) := lamSet natSet (fun i => appSet s (succSet i))

theorem streamSet_mem_ULevel {l : Nat} (hl : l ≤ 3) {A : ZFSet.{4}}
    (ha : A ∈' ULevel l) : streamSet A ∈' ULevel l :=
  piSet_mem_ULevel hl (ULevel_sub (Nat.zero_le l) hl natSet_mem_U0) (fun _ _ => ha)

theorem stream_destruct {A s : ZFSet.{4}} (hs : s ∈' streamSet A) :
    headSet s ∈' A ∧ tailSet s ∈' streamSet A := by
  refine ⟨appSet_mem hs (mem_natSet.mpr ⟨0,rfl⟩), lamSet_mem_piSet ?_⟩
  intro i hi
  obtain ⟨n,rfl⟩ := mem_natSet.mp hi
  exact appSet_mem hs (mem_natSet.mpr ⟨n+1,rfl⟩)

def IsUnfold {S : Type u} (A : ZFSet.{4}) (out : S → ZFSet.{4}) (next : S → S)
    (f : S → ZFSet.{4}) :=
  ∀ x, f x ∈' streamSet A ∧ headSet (f x) = out x ∧ tailSet (f x) = f (next x)

theorem stream_final {S : Type u} {A : ZFSet.{4}} (out : S → ZFSet.{4}) (next : S → S)
    (ho : ∀ x, out x ∈' A) :
    ∃ f, IsUnfold A out next f ∧ ∀ g, IsUnfold A out next g → g = f := by
  let run : Nat → S → ZFSet.{4} := Nat.rec out (fun _ prev x => prev (next x))
  let f := fun x => lamSet natSet (fun i => run (toNatSet i) x)
  have atNat (x : S) (n : Nat) : appSet (f x) (natOfNat n) = run n x := by
    unfold f
    rw [appSet_lamSet (mem_natSet.mpr ⟨n,rfl⟩), toNatSet_natOfNat]
  have mem (x : S) : f x ∈' streamSet A := by
    apply lamSet_mem_piSet
    intro i _
    suffices ∀ n, run n x ∈' A from this (toNatSet i)
    intro n
    induction n generalizing x with
    | zero => exact ho x
    | succ n ih => exact ih (next x)
  refine ⟨f, ?_, ?_⟩
  · intro x
    refine ⟨mem x, atNat x 0, piSet_eta (stream_destruct (mem x)).2 (mem (next x)) ?_⟩
    intro i hi
    unfold tailSet
    rw [appSet_lamSet hi]
    obtain ⟨n,rfl⟩ := mem_natSet.mp hi
    exact (atNat x (n+1)).trans (atNat (next x) n).symm
  · intro g hg
    funext x
    apply piSet_eta (hg x).1 (mem x)
    intro i hi
    obtain ⟨n,rfl⟩ := mem_natSet.mp hi
    clear hi
    rw [atNat]
    induction n generalizing x with
    | zero => exact (hg x).2.1
    | succ n ih =>
      have step := ih (next x)
      rw [← (hg x).2.2, tailSet, appSet_lamSet (mem_natSet.mpr ⟨n,rfl⟩)] at step
      exact step

end

/-! Mutual indexed families. One label set `A` for the whole block: a label is a
constructor with its plain fields. `B a` is the set of recursive positions of `a`,
`o a` the member and indices it builds, `t a b` those of the child at `b`. -/
noncomputable section

private theorem ulift_of_sub.{u, v} {x : ZFSet.{max u v}} {y : ZFSet.{u}}
    (h : ∀ z, z ∈' x → z ∈' ulift.{u,v} y) : ∃ w : ZFSet.{u}, x = ulift.{u,v} w := by
  refine ⟨collect {e : ElemRep y // ulift.{u,v} (repVal y e) ∈' x} (fun e => repVal y e.1), ?_⟩
  apply ext
  intro z
  rw [mem_ulift_iff]
  constructor
  · intro hz
    obtain ⟨w, rfl, hw⟩ := mem_ulift_iff.mp (h z hz)
    obtain ⟨e, rfl⟩ := mem_iff_exists_rep.mp hw
    exact ⟨_, rfl, mem_collect.mpr ⟨⟨e, hz⟩, rfl⟩⟩
  · rintro ⟨w, rfl, hw⟩
    obtain ⟨e, rfl⟩ := mem_collect.mp hw
    exact e.2

theorem sub_mem_ULevel {l : Nat} (hl : l ≤ 3) {x y : ZFSet.{4}} (hy : y ∈' ULevel l)
    (h : ∀ z, z ∈' x → z ∈' y) : x ∈' ULevel l := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hcases with e | e | e | e <;> simp only [ULevel, e] at hy ⊢
  · obtain ⟨y, rfl⟩ := mem_U0.mp hy; exact mem_U0.mpr (ulift_of_sub.{0,4} h)
  · obtain ⟨y, rfl⟩ := mem_U1.mp hy; exact mem_U1.mpr (ulift_of_sub.{1,4} h)
  · obtain ⟨y, rfl⟩ := mem_U2.mp hy; exact mem_U2.mpr (ulift_of_sub.{2,4} h)
  · obtain ⟨y, rfl⟩ := mem_U3.mp hy; exact mem_U3.mpr (ulift_of_sub.{3,4} h)

theorem piSet_retype.{u} {A f : ZFSet.{u}} {B C : ZFSet.{u} → ZFSet.{u}}
    (hf : f ∈' piSet A B) (h : ∀ a, a ∈' A → appSet f a ∈' C a) : f ∈' piSet A C := by
  obtain ⟨g, _, rfl⟩ := mem_piSet.mp hf
  exact lamSet_mem_piSet fun a ha => by simpa only [appSet_lamSet ha] using h a ha

/-- A function knows its domain. -/
theorem piSet_domain.{u} {A A' f : ZFSet.{u}} {B B' : ZFSet.{u} → ZFSet.{u}}
    (h : f ∈' piSet A B) (h' : f ∈' piSet A' B') : A = A' := by
  have sub {A A' : ZFSet.{u}} {g g' : ZFSet.{u} → ZFSet.{u}} (e : lamSet A g = lamSet A' g')
      (a : ZFSet.{u}) (ha : a ∈' A) : a ∈' A' := by
    obtain ⟨b, hb, eq⟩ := mem_lamSet.mp (e ▸ mem_lamSet.mpr ⟨a, ha, rfl⟩)
    exact (pairSet_inj eq).1 ▸ hb
  obtain ⟨g, _, rfl⟩ := mem_piSet.mp h
  obtain ⟨g', _, e⟩ := mem_piSet.mp h'
  exact ext fun a => ⟨sub e a, sub e.symm a⟩

/-- So a typed β redex needs no premise about the domain that the λ names. -/
theorem lamSet_domain.{u} {A A' : ZFSet.{u}} {B g : ZFSet.{u} → ZFSet.{u}}
    (h : lamSet A g ∈' piSet A' B) : A' = A :=
  piSet_domain h (lamSet_mem_piSet (B := fun a => singleton (g a)) fun _ _ => mem_singleton.mpr rfl)

variable {A A' z x : ZFSet.{4}} {B o : ZFSet.{4} → ZFSet.{4}} {t : ZFSet.{4} → ZFSet.{4} → ZFSet.{4}}

/-- A raw tree whose every node builds the index its parent asks for. -/
private inductive Good (A : ZFSet.{4}) (B o : ZFSet.{4} → ZFSet.{4})
    (t : ZFSet.{4} → ZFSet.{4} → ZFSet.{4}) : ZFSet.{4} → ZFSet.{4} → Prop where
  | sup {a f : ZFSet.{4}} : a ∈' A → f ∈' piSet (B a) (fun _ => wSet A B) →
      (∀ b, b ∈' B a → Good A B o t (t a b) (appSet f b)) → Good A B o t (o a) (pairSet a f)

private theorem Good.raw (h : Good A B o t z x) : x ∈' wSet A B := by
  cases h with | sup ha hf _ => exact w_sup ha hf

def treeSet (A : ZFSet.{4}) (B o : ZFSet.{4} → ZFSet.{4})
    (t : ZFSet.{4} → ZFSet.{4} → ZFSet.{4}) (z : ZFSet.{4}) : ZFSet.{4} :=
  collect {e : ElemRep (wSet A B) // Good A B o t z (repVal _ e)} (fun e => repVal _ e.1)

private theorem mem_treeSet : x ∈' treeSet A B o t z ↔ Good A B o t z x := by
  refine mem_collect.trans ⟨fun ⟨e, h⟩ => h ▸ e.2, fun h => ?_⟩
  exact ⟨⟨ofMem h.raw, by rwa [repVal_ofMem h.raw]⟩, (repVal_ofMem h.raw).symm⟩

private theorem tree_kids {a f : ZFSet.{4}} (hf : f ∈' piSet (B a) (fun b => treeSet A B o t (t a b)))
    (b : ZFSet.{4}) (hb : b ∈' B a) : Good A B o t (t a b) (appSet f b) :=
  mem_treeSet.mp (appSet_mem (B := fun b => treeSet A B o t (t a b)) hf hb)

/-- The constructor. -/
theorem tree_sup {a f : ZFSet.{4}} (ha : a ∈' A)
    (hf : f ∈' piSet (B a) (fun b => treeSet A B o t (t a b))) :
    pairSet a f ∈' treeSet A B o t (o a) := by
  have good := tree_kids hf
  exact mem_treeSet.mpr (.sup ha (piSet_retype hf fun b hb => (good b hb).raw) good)

/-- A tree determines its label, its children and its index. -/
theorem tree_inv {a f : ZFSet.{4}} (h : pairSet a f ∈' treeSet A B o t z) :
    a ∈' A ∧ z = o a ∧ f ∈' piSet (B a) (fun b => treeSet A B o t (t a b)) := by
  generalize e : pairSet a f = x at h
  cases mem_treeSet.mp h with
  | sup ha hf kids =>
    obtain ⟨rfl, rfl⟩ := pairSet_inj e
    exact ⟨ha, rfl, piSet_retype hf fun b hb => mem_treeSet.mpr (kids b hb)⟩

theorem tree_node (h : x ∈' treeSet A B o t z) : ∃ a f, x = pairSet a f := by
  cases mem_treeSet.mp h with | sup => exact ⟨_, _, rfl⟩

theorem tree_index_unique {z' : ZFSet.{4}} (h : x ∈' treeSet A B o t z)
    (h' : x ∈' treeSet A B o t z') : z = z' := by
  cases mem_treeSet.mp h with
  | sup => exact (tree_inv h').2.1.symm

/-- Dropping labels that no tree at `z` can reach changes nothing. A member's sort
therefore bounds only the constructors it can reach, not the whole block. -/
theorem tree_restrict {P : ZFSet.{4} → Prop} (sub : ∀ a, a ∈' A' → a ∈' A)
    (closed : ∀ a, a ∈' A → P (o a) → a ∈' A' ∧ ∀ b, b ∈' B a → P (t a b)) (hz : P z) :
    treeSet A B o t z = treeSet A' B o t z := by
  apply ext
  intro x
  rw [mem_treeSet, mem_treeSet]
  constructor
  · intro h
    induction h with
    | sup ha hf _ ih =>
      obtain ⟨ha', next⟩ := closed _ ha hz
      have kids := fun b hb => ih b hb (next b hb)
      exact .sup ha' (piSet_retype hf fun b hb => (kids b hb).raw) kids
  · intro h
    clear hz
    induction h with
    | sup ha hf _ ih => exact .sup (sub _ ha) (piSet_retype hf fun b hb => (ih b hb).raw) ih

theorem treeSet_mem_ULevel {l : Nat} (hl : l ≤ 3) {P : ZFSet.{4} → Prop}
    (sub : ∀ a, a ∈' A' → a ∈' A)
    (closed : ∀ a, a ∈' A → P (o a) → a ∈' A' ∧ ∀ b, b ∈' B a → P (t a b)) (hz : P z)
    (hA : A' ∈' ULevel l) (hB : ∀ a, a ∈' A' → B a ∈' ULevel l) :
    treeSet A B o t z ∈' ULevel l := by
  rw [tree_restrict sub closed hz]
  refine sub_mem_ULevel hl (wSet_mem_ULevel hl hA hB) fun x hx => (mem_treeSet.mp hx).raw

private theorem w_rec (s : ZFSet.{4} → ZFSet.{4} → ZFSet.{4} → ZFSet.{4}) :
    ∃ go : ZFSet.{4} → ZFSet.{4}, ∀ a f, a ∈' A → f ∈' piSet (B a) (fun _ => wSet A B) →
      go (pairSet a f) = s a f (lamSet (B a) fun b => go (appSet f b)) := by
  let run : Tree A B → ZFSet.{4} := Tree.rec fun i k ih =>
    s (repVal A i) (graph (B (repVal A i)) (fun j => code (k j))) (graph (B (repVal A i)) ih)
  let go := fun t => if h : t ∈' wSet A B then run (mem_collect.mp h).choose else emptySet
  have atCode (t : Tree A B) : go (code t) = run t := by
    have h : code t ∈' wSet A B := mem_collect.mpr ⟨t, rfl⟩
    unfold go
    rw [dif_pos h]
    exact congrArg run (code_inj (mem_collect.mp h).choose_spec.symm)
  refine ⟨go, fun a f ha hf => ?_⟩
  obtain ⟨⟨i, k⟩, e⟩ := mem_collect.mp (w_sup ha hf)
  obtain ⟨rfl, rfl⟩ := pairSet_inj e
  refine (atCode (.node i k)).trans (congrArg (s _ _) (lamSet_congr rfl ?_))
  intro b hb
  obtain ⟨j, rfl⟩ := mem_iff_exists_rep.mp hb
  rw [graph_at, dif_pos hb]
  exact (congrArg (fun x => run (k x)) (repVal_inj (repVal_ofMem hb))).trans (atCode (k j)).symm

/-- The recursors of a block, with one motive over member, indices and tree.
The equation is ι. `C` may live in any universe. -/
theorem tree_rec (s : ZFSet.{4} → ZFSet.{4} → ZFSet.{4} → ZFSet.{4}) :
    ∃ go : ZFSet.{4} → ZFSet.{4},
      (∀ a f, a ∈' A → f ∈' piSet (B a) (fun b => treeSet A B o t (t a b)) →
        go (pairSet a f) = s a f (lamSet (B a) fun b => go (appSet f b))) ∧
      ∀ C : ZFSet.{4} → ZFSet.{4} → ZFSet.{4},
        (∀ a f r, a ∈' A → f ∈' piSet (B a) (fun b => treeSet A B o t (t a b)) →
          r ∈' piSet (B a) (fun b => C (t a b) (appSet f b)) → s a f r ∈' C (o a) (pairSet a f)) →
        ∀ z x, x ∈' treeSet A B o t z → go x ∈' C z x := by
  obtain ⟨go, eq⟩ := w_rec (A := A) (B := B) s
  have raw {a f} (hf : f ∈' piSet (B a) (fun b => treeSet A B o t (t a b))) :
      f ∈' piSet (B a) (fun _ => wSet A B) := 
    piSet_retype hf fun b hb => (tree_kids hf b hb).raw
  refine ⟨go, fun a f ha hf => eq a f ha (raw hf), fun C hs z x hx => ?_⟩
  have h := mem_treeSet.mp hx
  clear hx
  induction h with
  | sup ha hf kids ih =>
    rw [eq _ _ ha hf]
    exact hs _ _ _ ha (piSet_retype hf fun b hb => mem_treeSet.mpr (kids b hb))
      (lamSet_mem_piSet ih)

end

/-! Indexed records of observations. At index `z` there is a plain part in `O z`, and
one child for each `b` in `B z`, at index `t z b`. An element answers every finite depth. -/
noncomputable section

variable {O B : ZFSet.{4} → ZFSet.{4}} {t : ZFSet.{4} → ZFSet.{4} → ZFSet.{4}}

private def depth (O B : ZFSet.{4} → ZFSet.{4}) (t : ZFSet.{4} → ZFSet.{4} → ZFSet.{4}) :
    Nat → ZFSet.{4} → ZFSet.{4}
  | 0, z => O z
  | n+1, z => piSet (B z) fun b => depth O B t n (t z b)

def recordSet (O B : ZFSet.{4} → ZFSet.{4}) (t : ZFSet.{4} → ZFSet.{4} → ZFSet.{4})
    (z : ZFSet.{4}) := piSet natSet fun i => depth O B t (toNatSet i) z

def childSet (x b : ZFSet.{4}) := lamSet natSet fun i => appSet (appSet x (succSet i)) b

theorem recordSet_mem_ULevel {l : Nat} (hl : l ≤ 3) {P : ZFSet.{4} → Prop}
    (small : ∀ z, P z → O z ∈' ULevel l ∧ B z ∈' ULevel l ∧ ∀ b, b ∈' B z → P (t z b))
    {z : ZFSet.{4}} (hz : P z) : recordSet O B t z ∈' ULevel l := by
  refine piSet_mem_ULevel hl (ULevel_sub (Nat.zero_le l) hl natSet_mem_U0) fun i _ => ?_
  generalize toNatSet i = n
  induction n generalizing z with
  | zero => exact (small z hz).1
  | succ n ih => exact piSet_mem_ULevel hl (small z hz).2.1 fun b hb => ih ((small z hz).2.2 b hb)

/-- The projections. -/
theorem record_observe {z x : ZFSet.{4}} (hx : x ∈' recordSet O B t z) :
    appSet x (natOfNat 0) ∈' O z ∧
    ∀ b, b ∈' B z → childSet x b ∈' recordSet O B t (t z b) := by
  have at' n : appSet x (natOfNat n) ∈' depth O B t n z := by
    simpa only [toNatSet_natOfNat] using appSet_mem hx (mem_natSet.mpr ⟨n, rfl⟩)
  refine ⟨at' 0, fun b hb => lamSet_mem_piSet fun i hi => ?_⟩
  obtain ⟨n, rfl⟩ := mem_natSet.mp hi
  rw [toNatSet_natOfNat]
  exact appSet_mem (at' (n+1)) hb

/-- `Corec` and its computation rules. The states `S` may live in any universe. -/
theorem record_corec (out : ZFSet.{4} → ZFSet.{4} → ZFSet.{4})
    (next : ZFSet.{4} → ZFSet.{4} → ZFSet.{4} → ZFSet.{4}) :
    ∃ go : ZFSet.{4} → ZFSet.{4} → ZFSet.{4},
      (∀ z w, appSet (go z w) (natOfNat 0) = out z w) ∧
      (∀ z w b, b ∈' B z → childSet (go z w) b = go (t z b) (next z w b)) ∧
      ∀ S : ZFSet.{4} → ZFSet.{4},
        (∀ z w, w ∈' S z → out z w ∈' O z ∧ ∀ b, b ∈' B z → next z w b ∈' S (t z b)) →
        ∀ z w, w ∈' S z → go z w ∈' recordSet O B t z := by
  let run : Nat → ZFSet.{4} → ZFSet.{4} → ZFSet.{4} :=
    Nat.rec out fun _ prev z w => lamSet (B z) fun b => prev (t z b) (next z w b)
  let go := fun z w => lamSet natSet fun i => run (toNatSet i) z w
  have atNat z w n : appSet (go z w) (natOfNat n) = run n z w := by
    unfold go
    rw [appSet_lamSet (mem_natSet.mpr ⟨n, rfl⟩), toNatSet_natOfNat]
  refine ⟨go, fun z w => atNat z w 0, fun z w b hb => lamSet_congr rfl fun i hi => ?_,
    fun S h z w hw => lamSet_mem_piSet fun i _ => ?_⟩
  · obtain ⟨n, rfl⟩ := mem_natSet.mp hi
    rw [toNatSet_natOfNat]
    exact (congrArg (appSet · b) (atNat z w (n+1))).trans (appSet_lamSet hb)
  · generalize toNatSet i = n
    induction n generalizing z w with
    | zero => exact (h z w hw).1
    | succ n ih => exact lamSet_mem_piSet fun b hb => ih _ _ ((h z w hw).2 b hb)

end
end ZFSet
end K1.Model
