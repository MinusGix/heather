import CoreKernel.Expr
import CoreKernel.Subst
import CoreKernel.Ctx
import CoreKernel.Spec.Declarative

/-!
Bounded-universe logical consistency for `K0`'s typed declarative specification
(`CoreKernel.Spec.Declarative`).

Unlike `DomainModel.lean` (which interprets all `2^64` universe levels in Scott's
untyped `D_∞`, where `⊥` inhabits `Empty`), this file constructs a **well-founded
set-theoretic model** (`ZFSet.{4}`) containing four cumulative Grothendieck
universes `U0 ∈ U1 ∈ U2 ∈ U3` (built via Aczel's `PSet.{u}` and universe lifting)
in which `Empty` and `SEmpty` are literally the empty set `∅`.

Main results:
1. `CtxWFLe` / `HasTypeLe` / `DefEqTyLe` / `DefEqLe`: the bounded-universe fragment
   of `Declarative.lean` covering levels `0, 1, 2` (with `sort 0 : sort 1`,
   `sort 1 : sort 2`, `sort 2 : sort 3`, and `sort 3` as the enclosing top sort),
   together with faithful embeddings `hasTypeLe_to_hasType`, `defEqTyLe_to_defEqTy`,
   and `defEqLe_to_defEq` into `Declarative.lean`.
2. `hasTypeLe_sound`, `defEqTyLe_sound`, `defEqLe_sound`: full soundness of typing,
   type conversion, and typed term conversion (all β, ι, η, proof-irrelevance,
   `natLit`, `W`, and derived `Vec`/`Fin`/`nth`/`Wf` rules) in `ZFSet.{4}`.
3. `empty_uninhabited`, `sEmpty_uninhabited`, `nat_zero_ne_succ`,
   `sort_levels_distinct`: logical consistency and no-confusion theorems.

Zero `sorry`, zero extra axioms (only `[propext, Classical.choice, Quot.sound]`).
-/

namespace CoreKernel.Spec.Consistency

open CoreKernel CoreKernel.Spec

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

theorem Equiv.refl.{u} : ∀ x : PSet.{u}, Equiv x x
  | .mk _ A => ⟨fun a => ⟨a, Equiv.refl (A a)⟩, fun a => ⟨a, Equiv.refl (A a)⟩⟩

theorem Equiv.symm.{u} : ∀ {x y : PSet.{u}}, Equiv x y → Equiv y x
  | .mk _ _, .mk _ _, ⟨h1, h2⟩ =>
      ⟨fun b => let ⟨a, h⟩ := h2 b; ⟨a, Equiv.symm h⟩,
       fun a => let ⟨b, h⟩ := h1 a; ⟨b, Equiv.symm h⟩⟩

theorem Equiv.trans.{u} : ∀ {x y z : PSet.{u}}, Equiv x y → Equiv y z → Equiv x z
  | .mk _ _, .mk _ _, .mk _ _, ⟨h1, h2⟩, ⟨h3, h4⟩ =>
      ⟨fun a => let ⟨b, hab⟩ := h1 a; let ⟨c, hbc⟩ := h3 b; ⟨c, Equiv.trans hab hbc⟩,
       fun c => let ⟨b, hbc⟩ := h4 c; let ⟨a, hab⟩ := h2 b; ⟨a, Equiv.trans hab hbc⟩⟩

instance setoid.{u} : Setoid PSet.{u} where
  r := Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

def Mem.{u} (x : PSet.{u}) : PSet.{u} → Prop
  | .mk _ A => ∃ a, Equiv x (A a)

theorem Mem.congr_left.{u} {x y z : PSet.{u}} (h : Equiv x y) (hm : Mem x z) : Mem y z := by
  cases z with
  | mk _ A => let ⟨a, ha⟩ := hm; exact ⟨a, Equiv.trans (Equiv.symm h) ha⟩

theorem Mem.congr_right.{u} {x y z : PSet.{u}} (h : Equiv y z) (hm : Mem x y) : Mem x z := by
  cases y with | mk _ A =>
  cases z with | mk _ B =>
  let ⟨a, ha⟩ := hm; let ⟨b, hb⟩ := h.1 a; exact ⟨b, Equiv.trans ha hb⟩

/-- Universe lifting of `PSet.{u}` into `PSet.{max u v}`. -/
def ulift.{u, v} : PSet.{u} → PSet.{max u v}
  | .mk α A => .mk (ULift.{v, u} α) (fun a => (A a.down).ulift)

theorem ulift_equiv_iff.{u, v} : ∀ {x y : PSet.{u}}, Equiv x.ulift.{u, v} y.ulift.{u, v} ↔ Equiv x y
  | .mk _ _, .mk _ _ => by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun a => let ⟨b, hb⟩ := h1 (ULift.up a); ⟨b.down, ulift_equiv_iff.mp hb⟩,
             fun b => let ⟨a, ha⟩ := h2 (ULift.up b); ⟨a.down, ulift_equiv_iff.mp ha⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun a => let ⟨b, hb⟩ := h1 a.down; ⟨ULift.up b, ulift_equiv_iff.mpr hb⟩,
             fun b => let ⟨a, ha⟩ := h2 b.down; ⟨ULift.up a, ulift_equiv_iff.mpr ha⟩⟩

theorem ulift_ulift.{u, v, w} : ∀ (x : PSet.{u}),
    Equiv (x.ulift.{u, v}).ulift.{max u v, w} x.ulift.{u, max v w}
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

theorem mem_mk.{u} {x : PSet.{u}} {α : Type u} {A : α → PSet.{u}} :
    mk x ∈' mk (PSet.mk α A) ↔ ∃ a, mk x = mk (A a) := by
  change (∃ a, PSet.Equiv x (A a)) ↔ _
  exact ⟨fun ⟨a, ha⟩ => ⟨a, Quotient.sound ha⟩, fun ⟨a, ha⟩ => ⟨a, Quotient.exact ha⟩⟩

@[ext]
theorem ext.{u} {x y : ZFSet.{u}} (h : ∀ z, z ∈' x ↔ z ∈' y) : x = y := by
  refine Quotient.inductionOn₂ x y (fun a b hab => ?_) h
  apply Quotient.sound
  cases a with | mk α A =>
  cases b with | mk β B =>
  exact ⟨fun i => let ⟨j, hj⟩ := mem_mk.mp ((hab (mk (A i))).mp (mem_mk.mpr ⟨i, rfl⟩));
                  ⟨j, Quotient.exact hj⟩,
         fun j => let ⟨i, hi⟩ := mem_mk.mp ((hab (mk (B j))).mpr (mem_mk.mpr ⟨j, rfl⟩));
                  ⟨i, PSet.Equiv.symm (Quotient.exact hi)⟩⟩

/-- Well-foundedness of `∈'` on `ZFSet.{u}` (Foundation). -/
theorem wf_mem.{u} : WellFounded (fun x y : ZFSet.{u} => x ∈' y) := by
  constructor; intro x
  refine Quotient.inductionOn x (fun p => ?_)
  induction p with
  | mk α A ih =>
    constructor; intro y hy
    refine Quotient.inductionOn y (fun q hq => ?_) hy
    let ⟨a, ha⟩ := mem_mk.mp hq
    change Acc (fun x y => x ∈' y) (mk q)
    rw [ha]; exact ih a

/-- Transitive closure of `∈'` (also well-founded). -/
inductive MemTC.{u} : ZFSet.{u} → ZFSet.{u} → Prop
  | single {x y} : x ∈' y → MemTC x y
  | trans {x y z} : MemTC x y → MemTC y z → MemTC x z

private theorem acc_memTC.{u} {x : ZFSet.{u}} (h : Acc (fun a b => a ∈' b) x) :
    Acc MemTC x := by
  induction h with
  | intro y _ ih =>
    constructor; intro z hzy
    have haux : ∀ {a b}, MemTC a b → (∀ c, c ∈' b → Acc MemTC c) → Acc MemTC a := by
      intro a b hab
      induction hab with
      | single h1 => intro f; exact f _ h1
      | trans _ _ ih1 ih2 => intro f; exact ih1 (fun c hc => (ih2 f).inv (MemTC.single hc))
    exact haux hzy ih

theorem wf_memTC.{u} : WellFounded (MemTC.{u}) :=
  ⟨fun x => acc_memTC (wf_mem.apply x)⟩

theorem mem_irrefl.{u} (x : ZFSet.{u}) : ¬ (x ∈' x) := by
  have h : ∀ y, Acc (fun a b => a ∈' b) y → ¬ (y ∈' y) := by
    intro y hy; induction hy with | intro z _ ih => intro hz; exact ih z hz hz
  exact h x (wf_mem.apply x)

noncomputable def rep.{u} (x : ZFSet.{u}) : PSet.{u} :=
  Classical.choose (Quotient.exists_rep x)

theorem mk_rep.{u} (x : ZFSet.{u}) : mk x.rep = x :=
  Classical.choose_spec (Quotient.exists_rep x)

/-- Universe lifting on `ZFSet`. -/
def ulift.{u, v} : ZFSet.{u} → ZFSet.{max u v} :=
  Quotient.lift (fun p => mk (p.ulift.{u, v})) fun _ _ h =>
    Quotient.sound (PSet.ulift_equiv_iff.mpr h)

theorem ulift_mk.{u, v} (p : PSet.{u}) : (mk p).ulift.{u, v} = mk (p.ulift.{u, v}) := rfl

theorem ulift_inj.{u, v} {x y : ZFSet.{u}} (h : x.ulift.{u, v} = y.ulift.{u, v}) : x = y := by
  refine Quotient.inductionOn₂ x y (fun a b hab => ?_) h
  exact Quotient.sound (PSet.ulift_equiv_iff.mp (Quotient.exact hab))

theorem ulift_mem_iff.{u, v} {x y : ZFSet.{u}} :
    x.ulift.{u, v} ∈' y.ulift.{u, v} ↔ x ∈' y := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  cases b with | mk β B =>
  change mk a.ulift ∈' mk (PSet.mk (ULift.{v, u} β) fun i => (B i.down).ulift) ↔
         mk a ∈' mk (PSet.mk β B)
  simp only [mem_mk]
  exact ⟨fun ⟨i, hi⟩ => ⟨i.down, Quotient.sound (PSet.ulift_equiv_iff.mp (Quotient.exact hi))⟩,
         fun ⟨i, hi⟩ => ⟨ULift.up i, Quotient.sound (PSet.ulift_equiv_iff.mpr (Quotient.exact hi))⟩⟩

theorem mem_ulift_iff.{u, v} {z : ZFSet.{max u v}} {y : ZFSet.{u}} :
    z ∈' y.ulift.{u, v} ↔ ∃ x : ZFSet.{u}, z = x.ulift.{u, v} ∧ x ∈' y := by
  refine Quotient.inductionOn y (fun b => ?_)
  cases b with | mk β B =>
  constructor
  · intro hz
    refine Quotient.inductionOn z (fun q hq => ?_) hz
    change mk q ∈' mk (PSet.mk (ULift.{v, u} β) fun i => (B i.down).ulift) at hq
    let ⟨i, hi⟩ := mem_mk.mp hq
    exact ⟨mk (B i.down), hi, mem_mk.mpr ⟨i.down, rfl⟩⟩
  · rintro ⟨x, rfl, hx⟩; exact ulift_mem_iff.mpr hx

theorem ulift_ulift.{u, v, w} (x : ZFSet.{u}) :
    (x.ulift.{u, v}).ulift.{max u v, w} = x.ulift.{u, max v w} := by
  refine Quotient.inductionOn x (fun p => Quotient.sound (PSet.ulift_ulift p))

/-- Grothendieck universe containing all sets of `ZFSet.{u}` as a set in `ZFSet.{u+1}`. -/
noncomputable def univSet.{u} : ZFSet.{u + 1} :=
  mk (PSet.mk (ZFSet.{u}) (fun x => x.rep.ulift.{u, u + 1}))

theorem mem_univSet.{u} {x : ZFSet.{u + 1}} :
    x ∈' univSet.{u} ↔ ∃ y : ZFSet.{u}, x = y.ulift.{u, u + 1} := by
  refine Quotient.inductionOn x (fun p => ?_)
  change mk p ∈' mk (PSet.mk (ZFSet.{u}) (fun y => y.rep.ulift.{u, u + 1})) ↔ _
  simp only [mem_mk]
  have hrep : ∀ y : ZFSet.{u}, mk (y.rep.ulift.{u, u + 1}) = y.ulift.{u, u + 1} :=
    fun y => by rw [← ulift_mk, mk_rep]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.trans (hrep y)⟩, fun ⟨y, hy⟩ => ⟨y, hy.trans (hrep y).symm⟩⟩

/-- The four cumulative Grothendieck universes `U0 ∈' U1 ∈' U2 ∈' U3` in `ZFSet.{4}`. -/
noncomputable def U0 : ZFSet.{4} := univSet.{0}.ulift.{1, 4}
noncomputable def U1 : ZFSet.{4} := univSet.{1}.ulift.{2, 4}
noncomputable def U2 : ZFSet.{4} := univSet.{2}.ulift.{3, 4}
noncomputable def U3 : ZFSet.{4} := univSet.{3}

theorem mem_U0 {x : ZFSet.{4}} : x ∈' U0 ↔ ∃ y : ZFSet.{0}, x = y.ulift.{0, 4} := by
  simp only [U0, mem_ulift_iff, mem_univSet]
  exact ⟨fun ⟨_, h1, y, h2⟩ => ⟨y, by rw [h1, h2, ulift_ulift]⟩,
         fun ⟨y, h⟩ => ⟨y.ulift.{0, 1}, by rw [h, ulift_ulift], y, rfl⟩⟩

theorem mem_U1 {x : ZFSet.{4}} : x ∈' U1 ↔ ∃ y : ZFSet.{1}, x = y.ulift.{1, 4} := by
  simp only [U1, mem_ulift_iff, mem_univSet]
  exact ⟨fun ⟨_, h1, y, h2⟩ => ⟨y, by rw [h1, h2, ulift_ulift]⟩,
         fun ⟨y, h⟩ => ⟨y.ulift.{1, 2}, by rw [h, ulift_ulift], y, rfl⟩⟩

theorem mem_U2 {x : ZFSet.{4}} : x ∈' U2 ↔ ∃ y : ZFSet.{2}, x = y.ulift.{2, 4} := by
  simp only [U2, mem_ulift_iff, mem_univSet]
  exact ⟨fun ⟨_, h1, y, h2⟩ => ⟨y, by rw [h1, h2, ulift_ulift]⟩,
         fun ⟨y, h⟩ => ⟨y.ulift.{2, 3}, by rw [h, ulift_ulift], y, rfl⟩⟩

theorem mem_U3 {x : ZFSet.{4}} : x ∈' U3 ↔ ∃ y : ZFSet.{3}, x = y.ulift.{3, 4} :=
  mem_univSet

theorem U0_mem_U1 : U0 ∈' U1 := mem_U1.mpr ⟨univSet.{0}, rfl⟩
theorem U1_mem_U2 : U1 ∈' U2 := mem_U2.mpr ⟨univSet.{1}, rfl⟩
theorem U2_mem_U3 : U2 ∈' U3 := mem_U3.mpr ⟨univSet.{2}, rfl⟩

theorem U0_sub_U1 {x : ZFSet.{4}} (h : x ∈' U0) : x ∈' U1 := by
  rcases mem_U0.mp h with ⟨y, rfl⟩; exact mem_U1.mpr ⟨y.ulift.{0, 1}, (ulift_ulift y).symm⟩

theorem U1_sub_U2 {x : ZFSet.{4}} (h : x ∈' U1) : x ∈' U2 := by
  rcases mem_U1.mp h with ⟨y, rfl⟩; exact mem_U2.mpr ⟨y.ulift.{1, 2}, (ulift_ulift y).symm⟩

theorem U2_sub_U3 {x : ZFSet.{4}} (h : x ∈' U2) : x ∈' U3 := by
  rcases mem_U2.mp h with ⟨y, rfl⟩; exact mem_U3.mpr ⟨y.ulift.{2, 3}, (ulift_ulift y).symm⟩

/-- Index-based universe lookup for bounded levels `l ≤ 3`. -/
noncomputable def ULevel (l : Level) : ZFSet.{4} :=
  match l.toNat with
  | 0 => U0 | 1 => U1 | 2 => U2 | 3 => U3 | _ => mk (PSet.mk PEmpty PEmpty.elim)

theorem ULevel_sub {l1 l2 : Level} (h12 : l1 ≤ l2) (h2 : l2 ≤ 3) {x : ZFSet.{4}}
    (hx : x ∈' ULevel l1) : x ∈' ULevel l2 := by
  have hn12 : l1.toNat ≤ l2.toNat := UInt64.le_iff_toNat_le.mp h12
  have hn2 : l2.toNat ≤ 3 := UInt64.le_iff_toNat_le.mp h2
  have hcases : (l1.toNat = 0 ∨ l1.toNat = 1 ∨ l1.toNat = 2 ∨ l1.toNat = 3) ∧
                (l2.toNat = 0 ∨ l2.toNat = 1 ∨ l2.toNat = 2 ∨ l2.toNat = 3) := by omega
  rcases hcases with ⟨h1 | h1 | h1 | h1, h2' | h2' | h2' | h2'⟩ <;>
    simp only [ULevel, h1, h2'] at hx ⊢
  all_goals first | exact hx | omega | exact U0_sub_U1 hx | exact U1_sub_U2 hx | exact U2_sub_U3 hx
                  | exact U1_sub_U2 (U0_sub_U1 hx) | exact U2_sub_U3 (U1_sub_U2 hx)
                  | exact U2_sub_U3 (U1_sub_U2 (U0_sub_U1 hx))

theorem ULevel_succ_mem {l : Level} (hl : l ≤ 2) : ULevel l ∈' ULevel (l + 1) := by
  have hn : l.toNat ≤ 2 := UInt64.le_iff_toNat_le.mp hl
  have hs : (l + 1).toNat = l.toNat + 1 := by
    rw [UInt64.toNat_add]
    have : l.toNat + 1 < UInt64.size := by have : UInt64.size = 2 ^ 64 := rfl; omega
    simp [Nat.mod_eq_of_lt this]
  have hcases : l.toNat = 0 ∨ l.toNat = 1 ∨ l.toNat = 2 := by omega
  rcases hcases with h | h | h <;> simp [ULevel, hs, h, U0_mem_U1, U1_mem_U2, U2_mem_U3]

-- ============================================================================
-- Section 2: Set-Theoretic Type & Term Formers and Universe Closure
-- ============================================================================

noncomputable def collect.{u} (α : Type u) (f : α → ZFSet.{u}) : ZFSet.{u} :=
  mk (PSet.mk α (fun a => (f a).rep))

theorem mem_collect.{u} {α : Type u} {f : α → ZFSet.{u}} {z : ZFSet.{u}} :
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

theorem repVal_inj.{u} {A : ZFSet.{u}} {e1 e2 : ElemRep A}
    (h : repVal A e1 = repVal A e2) : e1 = e2 :=
  Quotient.inductionOn₂ e1 e2 (fun _ _ hab => Quotient.sound hab) h

private theorem mem_mk_rep.{u} {p : PSet.{u}} {x : ZFSet.{u}} :
    x ∈' mk p ↔ ∃ i : p.idx, x = mk (p.elem i) := by
  cases p with
  | mk α F =>
    refine Quotient.inductionOn x (fun q => ?_)
    exact mem_mk

theorem repVal_mem.{u} {A : ZFSet.{u}} (e : ElemRep A) : repVal A e ∈' A := by
  refine Quotient.inductionOn e (fun i => ?_)
  have h : mk (A.rep.elem i) ∈' mk A.rep := mem_mk_rep.mpr ⟨i, rfl⟩
  rwa [mk_rep A] at h

theorem mem_iff_exists_rep.{u} {A x : ZFSet.{u}} :
    x ∈' A ↔ ∃ e : ElemRep A, x = repVal A e := by
  constructor
  · intro hx
    rw [← mk_rep A] at hx
    let ⟨i, hi⟩ := mem_mk_rep.mp hx
    exact ⟨Quotient.mk _ i, hi⟩
  · rintro ⟨e, rfl⟩; exact repVal_mem e

noncomputable def ofMem.{u} {A x : ZFSet.{u}} (hx : x ∈' A) : ElemRep A :=
  Classical.choose (mem_iff_exists_rep.mp hx)

theorem repVal_ofMem.{u} {A x : ZFSet.{u}} (hx : x ∈' A) : repVal A (ofMem hx) = x :=
  (Classical.choose_spec (mem_iff_exists_rep.mp hx)).symm

/-- Empty set `∅`. -/
noncomputable def emptySet.{u} : ZFSet.{u} := collect PEmpty PEmpty.elim

theorem mem_emptySet.{u} {x : ZFSet.{u}} : ¬ (x ∈' emptySet.{u}) := by
  intro h; let ⟨e, _⟩ := mem_collect.mp h; exact e.elim

theorem ulift_emptySet.{u, v} : (emptySet.{u}).ulift.{u, v} = emptySet.{max u v} := by
  apply ext; intro z; simp [mem_ulift_iff, mem_emptySet]

/-- Unordered pair `{a, b}` and singleton `{a}`. -/
noncomputable def pair2.{u} (a b : ZFSet.{u}) : ZFSet.{u} :=
  collect (ULift.{u} Bool) (fun c => if c.down then a else b)

theorem mem_pair2.{u} {z a b : ZFSet.{u}} : z ∈' pair2 a b ↔ z = a ∨ z = b := by
  simp only [pair2, mem_collect]
  constructor
  · rintro ⟨⟨b'⟩, h⟩; cases b' <;> simp at h
    · exact Or.inr h
    · exact Or.inl h
  · rintro (rfl | rfl)
    · exact ⟨ULift.up true, rfl⟩
    · exact ⟨ULift.up false, rfl⟩

theorem ulift_pair2.{u, v} (a b : ZFSet.{u}) :
    (pair2 a b).ulift.{u, v} = pair2 (a.ulift.{u, v}) (b.ulift.{u, v}) := by
  apply ext; intro z; simp only [mem_ulift_iff, mem_pair2]
  exact ⟨fun ⟨_, hz, hx⟩ => by rcases hx with rfl | rfl <;> simp [hz],
         fun h => by rcases h with rfl | rfl; exact ⟨a, rfl, Or.inl rfl⟩; exact ⟨b, rfl, Or.inr rfl⟩⟩

noncomputable def singleton.{u} (a : ZFSet.{u}) : ZFSet.{u} := pair2 a a

theorem mem_singleton.{u} {z a : ZFSet.{u}} : z ∈' singleton a ↔ z = a := by
  simp [singleton, mem_pair2]

theorem ulift_singleton.{u, v} (a : ZFSet.{u}) :
    (singleton a).ulift.{u, v} = singleton (a.ulift.{u, v}) := ulift_pair2 a a

theorem singleton_inj.{u} {a b : ZFSet.{u}} (h : singleton a = singleton b) : a = b :=
  mem_singleton.mp (h ▸ mem_singleton.mpr rfl)

/-- Kuratowski ordered pair `(a, b) = {{a}, {a, b}}`. -/
noncomputable def pairSet.{u} (a b : ZFSet.{u}) : ZFSet.{u} :=
  pair2 (singleton a) (pair2 a b)

theorem ulift_pairSet.{u, v} (a b : ZFSet.{u}) :
    (pairSet a b).ulift.{u, v} = pairSet (a.ulift.{u, v}) (b.ulift.{u, v}) := by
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

theorem pairSet_ne_empty.{u} (a b : ZFSet.{u}) : pairSet a b ≠ emptySet := by
  intro h
  have hm : singleton a ∈' pairSet a b := mem_pair2.mpr (Or.inl rfl)
  rw [h] at hm
  exact mem_emptySet hm

theorem memTC_pairSet_left.{u} (a b : ZFSet.{u}) : MemTC a (pairSet a b) :=
  .trans (.single (mem_singleton.mpr rfl)) (.single (mem_pair2.mpr (Or.inl rfl)))

theorem memTC_pairSet_right.{u} (a b : ZFSet.{u}) : MemTC b (pairSet a b) :=
  .trans (.single (mem_pair2.mpr (Or.inr rfl))) (.single (mem_pair2.mpr (Or.inr rfl)))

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

theorem ulift_unitSet.{u, v} : (unitSet.{u}).ulift.{u, v} = unitSet.{max u v} := by
  simp [unitSet, ulift_singleton, ulift_emptySet]

-- ---- Image, union, separation, Sigma, Lam, Pi, App, Dom ----

noncomputable def image.{u} (A : ZFSet.{u}) (f : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  collect (ElemRep A) (fun e => f (repVal A e))

theorem mem_image.{u} {A : ZFSet.{u}} {f : ZFSet.{u} → ZFSet.{u}} {z : ZFSet.{u}} :
    z ∈' image A f ↔ ∃ a, a ∈' A ∧ z = f a := by
  simp only [image, mem_collect]
  exact ⟨fun ⟨e, h⟩ => ⟨repVal A e, repVal_mem e, h⟩,
         fun ⟨a, ha, h⟩ => ⟨ofMem ha, by rw [repVal_ofMem, h]⟩⟩

noncomputable def union2.{u} (A B : ZFSet.{u}) : ZFSet.{u} :=
  collect (ElemRep A ⊕ ElemRep B) (Sum.elim (repVal A) (repVal B))

theorem mem_union2.{u} {A B z : ZFSet.{u}} : z ∈' union2 A B ↔ z ∈' A ∨ z ∈' B := by
  simp only [union2, mem_collect]
  constructor
  · rintro ⟨e, rfl⟩
    cases e with
    | inl e => exact Or.inl (repVal_mem e)
    | inr e => exact Or.inr (repVal_mem e)
  · rintro (h | h)
    · exact ⟨Sum.inl (ofMem h), (repVal_ofMem h).symm⟩
    · exact ⟨Sum.inr (ofMem h), (repVal_ofMem h).symm⟩

noncomputable def sep.{u} (A : ZFSet.{u}) (P : ZFSet.{u} → Prop) : ZFSet.{u} :=
  collect { e : ElemRep A // P (repVal A e) } (fun x => repVal A x.val)

theorem mem_sep.{u} {A : ZFSet.{u}} {P : ZFSet.{u} → Prop} {z : ZFSet.{u}} :
    z ∈' sep A P ↔ z ∈' A ∧ P z := by
  simp only [sep, mem_collect]
  exact ⟨fun ⟨⟨e, he⟩, h⟩ => h ▸ ⟨repVal_mem e, he⟩,
         fun ⟨hz, hp⟩ => ⟨⟨ofMem hz, by rwa [repVal_ofMem]⟩, (repVal_ofMem hz).symm⟩⟩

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

noncomputable def domSet.{u} (f : ZFSet.{u}) : ZFSet.{u} :=
  sep (image f fstSet) (fun a => ∃ b, pairSet a b ∈' f)

theorem mem_domSet.{u} {f a : ZFSet.{u}} : a ∈' domSet f ↔ ∃ b, pairSet a b ∈' f := by
  simp only [domSet, mem_sep, mem_image]
  exact ⟨And.right, fun ⟨b, hb⟩ => ⟨⟨pairSet a b, hb, (fstSet_pairSet a b).symm⟩, b, hb⟩⟩

theorem domSet_lamSet.{u} (A : ZFSet.{u}) (g : ZFSet.{u} → ZFSet.{u}) :
    domSet (lamSet A g) = A := by
  apply ext; intro z; simp only [mem_domSet, mem_lamSet]
  exact ⟨fun ⟨_, a, ha, heq⟩ => (pairSet_inj heq).1 ▸ ha,
         fun hz => ⟨g z, z, hz, rfl⟩⟩

theorem appSet_memTC.{u} {f a : ZFSet.{u}} (ha : a ∈' domSet f) :
    MemTC (appSet f a) f := by
  have hex : ∃ b, pairSet a b ∈' f := mem_domSet.mp ha
  simp only [appSet, hex, ↓reduceDIte]
  exact .trans (memTC_pairSet_right a _) (.single (Classical.choose_spec hex))

-- ---- Natural numbers, Binary sums, Identity, Squash ----

noncomputable def succSet.{u} (x : ZFSet.{u}) : ZFSet.{u} := pairSet unitSet x

noncomputable def natOfNat.{u} : Nat → ZFSet.{u}
  | 0 => emptySet
  | n + 1 => succSet (natOfNat n)

theorem natOfNat_ne_zero.{u} (n : Nat) : natOfNat.{u} (n + 1) ≠ natOfNat.{u} 0 :=
  pairSet_ne_empty unitSet (natOfNat n)

theorem natOfNat_inj.{u} : ∀ {m n : Nat}, natOfNat.{u} m = natOfNat.{u} n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h.symm (natOfNat_ne_zero _)
  | _ + 1, 0, h => absurd h (natOfNat_ne_zero _)
  | _ + 1, _ + 1, h => congrArg Nat.succ (natOfNat_inj (pairSet_inj h).2)

theorem ulift_natOfNat.{u, v} : ∀ (n : Nat),
    (natOfNat.{u} n).ulift.{u, v} = natOfNat.{max u v} n
  | 0 => ulift_emptySet
  | n + 1 => by simp [natOfNat, succSet, ulift_pairSet, ulift_unitSet, ulift_natOfNat n]

noncomputable def natSet.{u} : ZFSet.{u} :=
  collect (ULift.{u} Nat) (fun n => natOfNat n.down)

theorem mem_natSet.{u} {x : ZFSet.{u}} : x ∈' natSet.{u} ↔ ∃ n : Nat, x = natOfNat n := by
  simp only [natSet, mem_collect]
  exact ⟨fun ⟨⟨n⟩, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨ULift.up n, h⟩⟩

theorem ulift_natSet.{u, v} : (natSet.{u}).ulift.{u, v} = natSet.{max u v} := by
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

theorem elimNatSet_natOfNat.{u} (bv : ZFSet.{u})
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

/-- Binary disjoint sum `A + B`. -/
noncomputable def inlSet.{u} (x : ZFSet.{u}) : ZFSet.{u} := pairSet (natOfNat 0) x
noncomputable def inrSet.{u} (y : ZFSet.{u}) : ZFSet.{u} := pairSet (natOfNat 1) y

theorem inlSet_inj.{u} {x y : ZFSet.{u}} (h : inlSet x = inlSet y) : x = y := (pairSet_inj h).2
theorem inrSet_inj.{u} {x y : ZFSet.{u}} (h : inrSet x = inrSet y) : x = y := (pairSet_inj h).2
theorem inlSet_ne_inrSet.{u} (x y : ZFSet.{u}) : inlSet x ≠ inrSet y :=
  fun h => natOfNat_ne_zero 0 (pairSet_inj h).1.symm

noncomputable def sumSet.{u} (A B : ZFSet.{u}) : ZFSet.{u} :=
  union2 (image A inlSet) (image B inrSet)

theorem mem_sumSet.{u} {A B z : ZFSet.{u}} :
    z ∈' sumSet A B ↔ (∃ x, x ∈' A ∧ z = inlSet x) ∨ (∃ y, y ∈' B ∧ z = inrSet y) := by
  simp [sumSet, mem_union2, mem_image]

noncomputable def caseSet.{u} (fl fr : ZFSet.{u} → ZFSet.{u}) (s : ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ x, s = inlSet x then fl (Classical.choose h)
  else if h : ∃ y, s = inrSet y then fr (Classical.choose h)
  else emptySet

theorem caseSet_inl.{u} (fl fr : ZFSet.{u} → ZFSet.{u}) (x : ZFSet.{u}) :
    caseSet fl fr (inlSet x) = fl x := by
  have hex : ∃ a, inlSet x = inlSet a := ⟨x, rfl⟩
  simp only [caseSet, hex, ↓reduceDIte]
  exact congrArg fl (inlSet_inj (Classical.choose_spec hex)).symm

theorem caseSet_inr.{u} (fl fr : ZFSet.{u} → ZFSet.{u}) (y : ZFSet.{u}) :
    caseSet fl fr (inrSet y) = fr y := by
  have hno : ¬ ∃ a, inrSet y = inlSet a := fun ⟨a, ha⟩ => inlSet_ne_inrSet a y ha.symm
  have hex : ∃ b, inrSet y = inrSet b := ⟨y, rfl⟩
  simp only [caseSet, hno, hex, ↓reduceDIte]
  exact congrArg fr (inrSet_inj (Classical.choose_spec hex)).symm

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

-- ---- Derived Fin, Vec, vecLen, nthSet ----

noncomputable def finSet.{u} : Nat → ZFSet.{u}
  | 0 => emptySet
  | n + 1 => sumSet unitSet (finSet n)

noncomputable def vecSet.{u} (T : ZFSet.{u}) : Nat → ZFSet.{u}
  | 0 => unitSet
  | n + 1 => sigmaSet T (fun _ => vecSet T n)

noncomputable def finOfFin.{u} : (n : Nat) → Fin n → ZFSet.{u}
  | _ + 1, ⟨0, _⟩ => inlSet unitVal
  | n + 1, ⟨k + 1, hk⟩ => inrSet (finOfFin n ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

theorem finOfFin_mem.{u} : ∀ (n : Nat) (i : Fin n), finOfFin.{u} n i ∈' finSet.{u} n
  | _ + 1, ⟨0, _⟩ => mem_sumSet.mpr (Or.inl ⟨unitVal, mem_unitSet.mpr rfl, rfl⟩)
  | n + 1, ⟨k + 1, hk⟩ =>
      mem_sumSet.mpr (Or.inr ⟨finOfFin n ⟨k, Nat.lt_of_succ_lt_succ hk⟩,
        finOfFin_mem n ⟨k, Nat.lt_of_succ_lt_succ hk⟩, rfl⟩)

theorem mem_finSet_iff.{u} : ∀ (n : Nat) (x : ZFSet.{u}),
    x ∈' finSet.{u} n ↔ ∃ i : Fin n, x = finOfFin.{u} n i
  | 0, _ => by simp only [finSet, mem_emptySet, false_iff]; rintro ⟨i, _⟩; exact Fin.elim0 i
  | n + 1, _ => by
    simp only [finSet, mem_sumSet, mem_unitSet]
    constructor
    · rintro (⟨_, rfl, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨⟨0, Nat.zero_lt_succ n⟩, rfl⟩
      · rcases (mem_finSet_iff n y).mp hy with ⟨⟨k, hk⟩, rfl⟩
        exact ⟨⟨k + 1, Nat.succ_lt_succ hk⟩, rfl⟩
    · rintro ⟨⟨k, hk⟩, rfl⟩
      cases k with
      | zero => exact Or.inl ⟨unitVal, rfl, rfl⟩
      | succ k =>
        exact Or.inr ⟨finOfFin n ⟨k, Nat.lt_of_succ_lt_succ hk⟩,
          finOfFin_mem n ⟨k, Nat.lt_of_succ_lt_succ hk⟩, rfl⟩

noncomputable def vecOfFn.{u} : (n : Nat) → (Fin n → ZFSet.{u}) → ZFSet.{u}
  | 0, _ => unitVal
  | n + 1, f => pairSet (f ⟨0, Nat.zero_lt_succ n⟩)
      (vecOfFn n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

theorem vecOfFn_mem.{u} {T : ZFSet.{u}} :
    ∀ (n : Nat) (f : Fin n → ZFSet.{u}), (∀ i, f i ∈' T) → vecOfFn n f ∈' vecSet T n
  | 0, _, _ => mem_unitSet.mpr rfl
  | n + 1, f, hf =>
      mem_sigmaSet.mpr ⟨f ⟨0, Nat.zero_lt_succ n⟩, hf _,
        vecOfFn n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩),
        vecOfFn_mem n _ (fun _ => hf _), rfl⟩

theorem mem_vecSet_iff.{u} {T : ZFSet.{u}} :
    ∀ (n : Nat) (cs : ZFSet.{u}),
      cs ∈' vecSet T n ↔ ∃ f : Fin n → ZFSet.{u}, (∀ i, f i ∈' T) ∧ cs = vecOfFn n f
  | 0, _ => by
    simp only [vecSet, mem_unitSet]
    exact ⟨fun h => ⟨Fin.elim0, fun i => i.elim0, h⟩, fun ⟨_, _, h⟩ => h⟩
  | n + 1, _ => by
    simp only [vecSet, mem_sigmaSet]
    constructor
    · rintro ⟨hd, hhd, tl, htl, rfl⟩
      rcases (mem_vecSet_iff n tl).mp htl with ⟨f, hf, rfl⟩
      refine ⟨fun i => match i with
        | ⟨0, _⟩ => hd
        | ⟨k + 1, hk⟩ => f ⟨k, Nat.lt_of_succ_lt_succ hk⟩, ?_, rfl⟩
      intro ⟨k, hk⟩; cases k with | zero => exact hhd | succ k => exact hf _
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f ⟨0, Nat.zero_lt_succ n⟩, hf _,
        vecOfFn n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩),
        vecOfFn_mem n _ (fun i => hf _), rfl⟩

noncomputable def vecLen.{u} : ZFSet.{u} → Nat :=
  wf_memTC.fix fun s rec =>
    if h : ∃ a b, s = pairSet a b then
      let b := Classical.choose (Classical.choose_spec h)
      have hlt : MemTC b s := by
        rw [Classical.choose_spec (Classical.choose_spec h)]; exact memTC_pairSet_right _ _
      rec b hlt + 1
    else 0

theorem vecLen_unitVal.{u} : vecLen (unitVal.{u}) = 0 := by
  rw [vecLen, WellFounded.fix_eq]
  have hno : ¬ ∃ a b, unitVal.{u} = pairSet a b := fun ⟨a, b, h⟩ => pairSet_ne_empty a b h.symm
  simp [hno]

theorem vecLen_pairSet.{u} (a b : ZFSet.{u}) : vecLen (pairSet a b) = vecLen b + 1 := by
  rw [vecLen, WellFounded.fix_eq]
  have hex : ∃ x y, pairSet a b = pairSet x y := ⟨a, b, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hb : Classical.choose (Classical.choose_spec hex) = b :=
    (pairSet_inj (Classical.choose_spec (Classical.choose_spec hex))).2.symm
  exact congrArg (· + 1) (congrArg vecLen hb)

theorem vecLen_of_mem_vecSet.{u} {T : ZFSet.{u}} :
    ∀ (n : Nat) (cs : ZFSet.{u}), cs ∈' vecSet T n → vecLen cs = n
  | 0, _, h => by rw [mem_unitSet.mp h, vecLen_unitVal]
  | n + 1, _, h => by
      rcases mem_sigmaSet.mp h with ⟨_, _, b, hb, rfl⟩
      rw [vecLen_pairSet, vecLen_of_mem_vecSet n b hb]

noncomputable def nthSet.{u} : Nat → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}
  | 0, _, _ => emptySet
  | n + 1, cs, idx => caseSet (fun _ => fstSet cs) (fun idx' => nthSet n (sndSet cs) idx') idx

theorem nthSet_vecOfFn.{u} :
    ∀ (n : Nat) (f : Fin n → ZFSet.{u}) (i : Fin n),
      nthSet n (vecOfFn n f) (finOfFin n i) = f i
  | _ + 1, _, ⟨0, _⟩ => by simp [nthSet, vecOfFn, finOfFin, caseSet_inl, fstSet_pairSet]
  | n + 1, f, ⟨k + 1, hk⟩ => by
      simp [nthSet, vecOfFn, finOfFin, caseSet_inr, sndSet_pairSet,
            nthSet_vecOfFn n (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
              ⟨k, Nat.lt_of_succ_lt_succ hk⟩]

theorem nthSet_memTC_of_vecLen.{u} :
    ∀ (n : Nat) (cs idx : ZFSet.{u}),
      vecLen cs = n → idx ∈' finSet n → MemTC (nthSet n cs idx) cs
  | 0, _, _, _, hidx => absurd hidx mem_emptySet
  | n + 1, cs, idx, hlen, hidx => by
      have hex : ∃ a b, cs = pairSet a b := by
        cases Classical.em (∃ a b, cs = pairSet a b) with
        | inl h => exact h
        | inr hno =>
          have h0 : vecLen cs = 0 := by rw [vecLen, WellFounded.fix_eq]; simp [hno]
          omega
      rcases hex with ⟨a, b, rfl⟩
      rw [vecLen_pairSet] at hlen
      rcases mem_sumSet.mp hidx with ⟨_, _, rfl⟩ | ⟨idx', hidx', rfl⟩
      · simp only [nthSet, caseSet_inl, fstSet_pairSet]; exact memTC_pairSet_left a b
      · simp only [nthSet, caseSet_inr, sndSet_pairSet]
        exact .trans (nthSet_memTC_of_vecLen n b idx' (by omega) hidx') (memTC_pairSet_right a b)

-- ---- Well-founded trees `W` and finitary trees `Wf` ----

inductive WTree.{u} (α : Type u) (β : α → Type u) : Type u
  | sup (a : α) (f : β a → WTree α β)

noncomputable def WTree.toSet.{u} {A : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}} :
    WTree (ElemRep A) (fun e => ElemRep (B (repVal A e))) → ZFSet.{u}
  | .sup a f =>
      pairSet (repVal A a)
        (lamSet (B (repVal A a)) (fun b =>
          if h : b ∈' B (repVal A a) then (f (ofMem h)).toSet else emptySet))

noncomputable def wSet.{u} (A : ZFSet.{u}) (B : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  collect (WTree (ElemRep A) (fun e => ElemRep (B (repVal A e)))) WTree.toSet

theorem sup_mem_wSet.{u} {A : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}} {a f : ZFSet.{u}}
    (ha : a ∈' A) (hf : f ∈' piSet (B a) (fun _ => wSet A B)) :
    pairSet a f ∈' wSet A B := by
  rcases mem_iff_exists_rep.mp ha with ⟨ea, rfl⟩
  rcases mem_piSet.mp hf with ⟨g, hg, rfl⟩
  let child : ElemRep (B (repVal A ea)) →
      WTree (ElemRep A) (fun e => ElemRep (B (repVal A e))) :=
    fun eb => Classical.choose (mem_collect.mp (hg (repVal _ eb) (repVal_mem eb)))
  refine mem_collect.mpr ⟨.sup ea child, ?_⟩
  simp only [WTree.toSet]
  congr 1; apply lamSet_congr rfl; intro b hb
  simp only [hb, ↓reduceDIte]
  have hspec := Classical.choose_spec (mem_collect.mp (hg (repVal _ (ofMem hb)) (repVal_mem (ofMem hb))))
  rw [← hspec, repVal_ofMem hb]

theorem wSet_ind.{u} {A : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}} (P : ZFSet.{u} → Prop)
    (hstep : ∀ a, a ∈' A → ∀ f, f ∈' piSet (B a) (fun _ => wSet A B) →
      (∀ b, b ∈' B a → P (appSet f b)) → P (pairSet a f)) :
    ∀ x, x ∈' wSet A B → P x := by
  intro x hx; rcases mem_collect.mp hx with ⟨t, rfl⟩; clear hx
  induction t with
  | sup ea f ih =>
    let a := repVal A ea
    let g : ZFSet.{u} → ZFSet.{u} :=
      fun b => if h : b ∈' B a then (f (ofMem h)).toSet else emptySet
    have hg : ∀ b, b ∈' B a → g b ∈' wSet A B :=
      fun b hb => by simp only [g, hb, ↓reduceDIte]; exact mem_collect.mpr ⟨_, rfl⟩
    apply hstep a (repVal_mem ea) (lamSet (B a) g) (lamSet_mem_piSet hg)
    intro b hb; rw [appSet_lamSet hb]; simp only [g, hb, ↓reduceDIte]; exact ih (ofMem hb)

theorem wSet_congr.{u} {A1 A2 : ZFSet.{u}} {B1 B2 : ZFSet.{u} → ZFSet.{u}}
    (hA : A1 = A2) (hB : ∀ a, a ∈' A1 → B1 a = B2 a) : wSet A1 B1 = wSet A2 B2 := by
  subst hA; apply ext; intro x
  constructor
  · intro hx; refine wSet_ind (fun z => z ∈' wSet A1 B2) ?_ x hx
    intro a ha f hf ih
    rcases mem_piSet.mp hf with ⟨g, _, rfl⟩
    apply sup_mem_wSet ha; rw [← hB a ha]
    exact lamSet_mem_piSet fun b hb => by
      have := ih b hb; rwa [appSet_lamSet hb] at this
  · intro hx; refine wSet_ind (fun z => z ∈' wSet A1 B1) ?_ x hx
    intro a ha f hf ih
    rcases mem_piSet.mp hf with ⟨g, _, rfl⟩
    apply sup_mem_wSet ha; rw [hB a ha]
    exact lamSet_mem_piSet fun b hb => by
      have := ih b hb; rwa [appSet_lamSet hb] at this

/-- Syntax-independent eliminator for `W` via well-founded recursion on `MemTC`. -/
noncomputable def elimWSet.{u}
    (stf : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} :=
  wf_memTC.fix fun s rec =>
    if h : ∃ a f, s = pairSet a f then
      let a := Classical.choose h
      let f := Classical.choose (Classical.choose_spec h)
      have hs : s = pairSet a f := Classical.choose_spec (Classical.choose_spec h)
      let ih := lamSet (domSet f) (fun b =>
        if hb : b ∈' domSet f then
          rec (appSet f b) (by rw [hs]; exact .trans (appSet_memTC hb) (memTC_pairSet_right a f))
        else emptySet)
      stf a f ih
    else emptySet

theorem elimWSet_pairSet.{u} (stf : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (a f : ZFSet.{u}) :
    elimWSet stf (pairSet a f) =
      stf a f (lamSet (domSet f) (fun b => elimWSet stf (appSet f b))) := by
  rw [elimWSet, WellFounded.fix_eq]
  have hex : ∃ x y, pairSet a f = pairSet x y := ⟨a, f, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  have ha : Classical.choose hex = a := (pairSet_inj hspec).1.symm
  have hf : Classical.choose (Classical.choose_spec hex) = f := (pairSet_inj hspec).2.symm
  refine congr (congr (congrArg stf ha) hf) ?_
  apply lamSet_congr (congrArg domSet hf)
  intro b hb
  simp only [hb, ↓reduceDIte]
  exact congrArg (elimWSet stf) (congrArg (appSet · b) hf)

/-- Finitary well-founded trees `Wf`. -/
inductive WfTree.{u} (α : Type u) (ar : α → Nat) : Type u
  | sup (a : α) (f : Fin (ar a) → WfTree α ar)

noncomputable def WfTree.toSet.{u} {A : ZFSet.{u}} {ar : ZFSet.{u} → Nat} :
    WfTree (ElemRep A) (fun e => ar (repVal A e)) → ZFSet.{u}
  | .sup a f => pairSet (repVal A a) (vecOfFn (ar (repVal A a)) (fun i => (f i).toSet))

noncomputable def wfSet.{u} (A : ZFSet.{u}) (ar : ZFSet.{u} → Nat) : ZFSet.{u} :=
  collect (WfTree (ElemRep A) (fun e => ar (repVal A e))) WfTree.toSet

theorem supf_mem_wfSet.{u} {A : ZFSet.{u}} {ar : ZFSet.{u} → Nat} {a cs : ZFSet.{u}}
    (ha : a ∈' A) (hcs : cs ∈' vecSet (wfSet A ar) (ar a)) :
    pairSet a cs ∈' wfSet A ar := by
  rcases mem_iff_exists_rep.mp ha with ⟨ea, rfl⟩
  rcases (mem_vecSet_iff (ar (repVal A ea)) cs).mp hcs with ⟨f, hf, rfl⟩
  let child : Fin (ar (repVal A ea)) → WfTree (ElemRep A) (fun e => ar (repVal A e)) :=
    fun i => Classical.choose (mem_collect.mp (hf i))
  refine mem_collect.mpr ⟨.sup ea child, ?_⟩
  simp only [WfTree.toSet]
  congr 2; funext i
  exact Classical.choose_spec (mem_collect.mp (hf i))

theorem wfSet_ind.{u} {A : ZFSet.{u}} {ar : ZFSet.{u} → Nat} (P : ZFSet.{u} → Prop)
    (hstep : ∀ a, a ∈' A → ∀ cs, cs ∈' vecSet (wfSet A ar) (ar a) →
      (∀ idx, idx ∈' finSet (ar a) → P (nthSet (ar a) cs idx)) → P (pairSet a cs)) :
    ∀ x, x ∈' wfSet A ar → P x := by
  intro x hx; rcases mem_collect.mp hx with ⟨t, rfl⟩; clear hx
  induction t with
  | sup ea f ih =>
    let a := repVal A ea
    have hcs : vecOfFn (ar a) (fun i => (f i).toSet) ∈' vecSet (wfSet A ar) (ar a) :=
      vecOfFn_mem (ar a) _ (fun i => mem_collect.mpr ⟨f i, rfl⟩)
    apply hstep a (repVal_mem ea) _ hcs
    intro idx hidx; rcases (mem_finSet_iff (ar a) idx).mp hidx with ⟨i, rfl⟩
    rw [nthSet_vecOfFn]; exact ih i

theorem wfSet_congr.{u} {A1 A2 : ZFSet.{u}} {ar1 ar2 : ZFSet.{u} → Nat}
    (hA : A1 = A2) (har : ∀ a, a ∈' A1 → ar1 a = ar2 a) : wfSet A1 ar1 = wfSet A2 ar2 := by
  subst hA; apply ext; intro x
  constructor
  · intro hx; refine wfSet_ind (fun z => z ∈' wfSet A1 ar2) ?_ x hx
    intro a ha cs hcs ih
    apply supf_mem_wfSet ha; rw [← har a ha]
    rcases (mem_vecSet_iff (ar1 a) cs).mp hcs with ⟨f, _, rfl⟩
    exact vecOfFn_mem (ar1 a) f fun i => by
      rw [← nthSet_vecOfFn (ar1 a) f i]; exact ih _ (finOfFin_mem (ar1 a) i)
  · intro hx; refine wfSet_ind (fun z => z ∈' wfSet A1 ar1) ?_ x hx
    intro a ha cs hcs ih
    apply supf_mem_wfSet ha; rw [har a ha]
    rcases (mem_vecSet_iff (ar2 a) cs).mp hcs with ⟨f, _, rfl⟩
    exact vecOfFn_mem (ar2 a) f fun i => by
      rw [← nthSet_vecOfFn (ar2 a) f i]; exact ih _ (finOfFin_mem (ar2 a) i)

/-- Syntax-independent eliminator for `Wf` via well-founded recursion on `MemTC`. -/
noncomputable def elimWfSet.{u}
    (stf : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} :=
  wf_memTC.fix fun s rec =>
    if h : ∃ a cs, s = pairSet a cs then
      let a := Classical.choose h
      let cs := Classical.choose (Classical.choose_spec h)
      have hs : s = pairSet a cs := Classical.choose_spec (Classical.choose_spec h)
      let n := vecLen cs
      let ih := lamSet (finSet n) (fun idx =>
        if hidx : idx ∈' finSet n then
          rec (nthSet n cs idx) (by
            rw [hs]
            exact .trans (nthSet_memTC_of_vecLen n cs idx rfl hidx) (memTC_pairSet_right a cs))
        else emptySet)
      stf a cs ih
    else emptySet

theorem elimWfSet_pairSet.{u} (stf : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (a cs : ZFSet.{u}) :
    elimWfSet stf (pairSet a cs) =
      stf a cs (lamSet (finSet (vecLen cs)) (fun idx => elimWfSet stf (nthSet (vecLen cs) cs idx))) := by
  rw [elimWfSet, WellFounded.fix_eq]
  have hex : ∃ x y, pairSet a cs = pairSet x y := ⟨a, cs, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  have ha : Classical.choose hex = a := (pairSet_inj hspec).1.symm
  have hcs : Classical.choose (Classical.choose_spec hex) = cs := (pairSet_inj hspec).2.symm
  refine congr (congr (congrArg stf ha) hcs) ?_
  apply lamSet_congr (congrArg finSet (congrArg vecLen hcs))
  intro idx hidx
  simp only [hidx, ↓reduceDIte]
  have hn : vecLen (Classical.choose (Classical.choose_spec hex)) = vecLen cs := congrArg vecLen hcs
  exact congrArg (elimWfSet stf) (by rw [hn, hcs])

-- ---- `ulift` commutation & `ULevel` closure for all type formers ----

theorem ulift_sumSet.{u, v} (A B : ZFSet.{u}) :
    (sumSet A B).ulift.{u, v} = sumSet (A.ulift.{u, v}) (B.ulift.{u, v}) := by
  apply ext; intro z
  rw [mem_ulift_iff, mem_sumSet]
  constructor
  · rintro ⟨_, rfl, h⟩
    rcases mem_sumSet.mp h with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact Or.inl ⟨x.ulift, ulift_mem_iff.mpr hx, by simp [inlSet, ulift_pairSet, ulift_natOfNat]⟩
    · exact Or.inr ⟨y.ulift, ulift_mem_iff.mpr hy, by simp [inrSet, ulift_pairSet, ulift_natOfNat]⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · rcases mem_ulift_iff.mp hx with ⟨x0, rfl, hx0⟩
      exact ⟨inlSet x0, by simp [inlSet, ulift_pairSet, ulift_natOfNat],
        mem_sumSet.mpr (Or.inl ⟨x0, hx0, rfl⟩)⟩
    · rcases mem_ulift_iff.mp hy with ⟨y0, rfl, hy0⟩
      exact ⟨inrSet y0, by simp [inrSet, ulift_pairSet, ulift_natOfNat],
        mem_sumSet.mpr (Or.inr ⟨y0, hy0, rfl⟩)⟩

theorem ulift_sigmaSet.{u, v} (A : ZFSet.{u}) (B : ZFSet.{u} → ZFSet.{u})
    (B' : ZFSet.{max u v} → ZFSet.{max u v})
    (hB : ∀ a, a ∈' A → (B a).ulift.{u, v} = B' (a.ulift.{u, v})) :
    (sigmaSet A B).ulift.{u, v} = sigmaSet (A.ulift.{u, v}) B' := by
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

theorem ulift_lamSet.{u, v} (A : ZFSet.{u}) (g : ZFSet.{u} → ZFSet.{u})
    (g' : ZFSet.{max u v} → ZFSet.{max u v})
    (hg : ∀ a, a ∈' A → (g a).ulift.{u, v} = g' (a.ulift.{u, v})) :
    (lamSet A g).ulift.{u, v} = lamSet (A.ulift.{u, v}) g' := by
  apply ext; intro z
  rw [mem_ulift_iff, mem_lamSet]
  constructor
  · rintro ⟨_, rfl, h⟩
    rcases mem_lamSet.mp h with ⟨a, ha, rfl⟩
    exact ⟨a.ulift, ulift_mem_iff.mpr ha, by rw [ulift_pairSet, hg a ha]⟩
  · rintro ⟨a, ha, rfl⟩
    rcases mem_ulift_iff.mp ha with ⟨a0, rfl, ha0⟩
    exact ⟨pairSet a0 (g a0), by rw [ulift_pairSet, hg a0 ha0], mem_lamSet.mpr ⟨a0, ha0, rfl⟩⟩

theorem ulift_piSet.{u, v} (A : ZFSet.{u}) (B : ZFSet.{u} → ZFSet.{u})
    (B' : ZFSet.{max u v} → ZFSet.{max u v})
    (hB : ∀ a, a ∈' A → (B a).ulift.{u, v} = B' (a.ulift.{u, v})) :
    (piSet A B).ulift.{u, v} = piSet (A.ulift.{u, v}) B' := by
  apply ext; intro f
  rw [mem_ulift_iff, mem_piSet]
  constructor
  · rintro ⟨_, rfl, h⟩
    rcases mem_piSet.mp h with ⟨g, hg, rfl⟩
    let g' : ZFSet.{max u v} → ZFSet.{max u v} := fun a =>
      if h : ∃ a0 : ZFSet.{u}, a = a0.ulift.{u, v} then (g (Classical.choose h)).ulift.{u, v}
      else emptySet
    have hg'_eq : ∀ a0, a0 ∈' A → (g a0).ulift.{u, v} = g' (a0.ulift.{u, v}) := by
      intro a0 _
      have hex : ∃ x : ZFSet.{u}, a0.ulift.{u, v} = x.ulift.{u, v} := ⟨a0, rfl⟩
      simp only [g', hex, ↓reduceDIte]
      exact congrArg (fun x => (g x).ulift.{u, v}) (ulift_inj (Classical.choose_spec hex))
    refine ⟨g', fun a ha => ?_, ulift_lamSet A g g' hg'_eq⟩
    rcases mem_ulift_iff.mp ha with ⟨a0, rfl, ha0⟩
    rw [← hg'_eq a0 ha0, ← hB a0 ha0]; exact ulift_mem_iff.mpr (hg a0 ha0)
  · rintro ⟨g', hg', rfl⟩
    have hex_g : ∀ a0, a0 ∈' A → ∃ b0 : ZFSet.{u}, g' (a0.ulift.{u, v}) = b0.ulift.{u, v} ∧ b0 ∈' B a0 :=
      fun a0 ha0 => mem_ulift_iff.mp (hB a0 ha0 ▸ hg' a0.ulift (ulift_mem_iff.mpr ha0))
    let g : ZFSet.{u} → ZFSet.{u} := fun a0 =>
      if h : a0 ∈' A then Classical.choose (hex_g a0 h) else emptySet
    have hg_eq : ∀ a0, a0 ∈' A → (g a0).ulift.{u, v} = g' (a0.ulift.{u, v}) :=
      fun a0 ha0 => by simp only [g, ha0, ↓reduceDIte]; exact (Classical.choose_spec (hex_g a0 ha0)).1.symm
    have hg_mem : ∀ a0, a0 ∈' A → g a0 ∈' B a0 :=
      fun a0 ha0 => by simp only [g, ha0, ↓reduceDIte]; exact (Classical.choose_spec (hex_g a0 ha0)).2
    exact ⟨lamSet A g, (ulift_lamSet A g g' hg_eq).symm, lamSet_mem_piSet hg_mem⟩

theorem ulift_wSet.{u, v} (A : ZFSet.{u}) (B : ZFSet.{u} → ZFSet.{u})
    (B' : ZFSet.{max u v} → ZFSet.{max u v})
    (hB : ∀ a, a ∈' A → (B a).ulift.{u, v} = B' (a.ulift.{u, v})) :
    (wSet A B).ulift.{u, v} = wSet (A.ulift.{u, v}) B' := by
  apply ext; intro z
  constructor
  · intro hz; rcases mem_ulift_iff.mp hz with ⟨x, rfl, hx⟩
    refine wSet_ind (fun w => w.ulift.{u, v} ∈' wSet A.ulift B') ?_ x hx
    intro a ha f hf ih
    rw [ulift_pairSet]; apply sup_mem_wSet (ulift_mem_iff.mpr ha)
    rcases mem_piSet.mp hf with ⟨g, _, rfl⟩
    let g' : ZFSet.{max u v} → ZFSet.{max u v} := fun b =>
      if h : ∃ b0 : ZFSet.{u}, b = b0.ulift.{u, v} then (g (Classical.choose h)).ulift.{u, v}
      else emptySet
    have hg'_eq : ∀ b0, b0 ∈' B a → (g b0).ulift.{u, v} = g' (b0.ulift.{u, v}) := by
      intro b0 _
      have hex : ∃ x : ZFSet.{u}, b0.ulift.{u, v} = x.ulift.{u, v} := ⟨b0, rfl⟩
      simp only [g', hex, ↓reduceDIte]
      exact congrArg (fun x => (g x).ulift.{u, v}) (ulift_inj (Classical.choose_spec hex))
    rw [ulift_lamSet (B a) g g' hg'_eq, hB a ha]
    apply lamSet_mem_piSet; intro b hb
    rw [← hB a ha] at hb
    rcases mem_ulift_iff.mp hb with ⟨b0, rfl, hb0⟩
    rw [← hg'_eq b0 hb0]
    have := ih b0 hb0; rwa [appSet_lamSet hb0] at this
  · intro hz
    refine wSet_ind (fun w => w ∈' (wSet A B).ulift.{u, v}) ?_ z hz
    intro a ha f hf ih
    rcases mem_ulift_iff.mp ha with ⟨a0, rfl, ha0⟩
    have hf_sub : f ∈' piSet ((B a0).ulift.{u, v}) (fun _ => (wSet A B).ulift.{u, v}) := by
      rcases mem_piSet.mp hf with ⟨g, _, rfl⟩
      rw [← hB a0 ha0]
      exact lamSet_mem_piSet fun b hb => by
        have := ih b (hB a0 ha0 ▸ hb); rwa [appSet_lamSet (hB a0 ha0 ▸ hb)] at this
    rw [← ulift_piSet (B a0) (fun _ => wSet A B) (fun _ => (wSet A B).ulift.{u, v}) (fun _ _ => rfl)] at hf_sub
    rcases mem_ulift_iff.mp hf_sub with ⟨f0, rfl, hf0⟩
    rw [← ulift_pairSet]; exact ulift_mem_iff.mpr (sup_mem_wSet ha0 hf0)

theorem ulift_vecOfFn.{u, v} : ∀ (n : Nat) (f : Fin n → ZFSet.{u}),
    (vecOfFn n f).ulift.{u, v} = vecOfFn n (fun i => (f i).ulift.{u, v})
  | 0, _ => ulift_emptySet
  | n + 1, f => by simp [vecOfFn, ulift_pairSet, ulift_vecOfFn n]

theorem ulift_vecSet.{u, v} (T : ZFSet.{u}) : ∀ (n : Nat),
    (vecSet T n).ulift.{u, v} = vecSet (T.ulift.{u, v}) n
  | 0 => ulift_unitSet
  | n + 1 => ulift_sigmaSet T (fun _ => vecSet T n) (fun _ => vecSet T.ulift n)
      (fun _ _ => ulift_vecSet T n)

theorem ulift_wfSet.{u, v} (A : ZFSet.{u}) (ar : ZFSet.{u} → Nat)
    (ar' : ZFSet.{max u v} → Nat)
    (har : ∀ a, a ∈' A → ar a = ar' (a.ulift.{u, v})) :
    (wfSet A ar).ulift.{u, v} = wfSet (A.ulift.{u, v}) ar' := by
  apply ext; intro z
  constructor
  · intro hz; rcases mem_ulift_iff.mp hz with ⟨x, rfl, hx⟩
    refine wfSet_ind (fun w => w.ulift.{u, v} ∈' wfSet A.ulift ar') ?_ x hx
    intro a ha cs hcs ih
    rw [ulift_pairSet]; apply supf_mem_wfSet (ulift_mem_iff.mpr ha)
    rcases (mem_vecSet_iff (ar a) cs).mp hcs with ⟨f, _, rfl⟩
    rw [ulift_vecOfFn, ← har a ha]
    exact vecOfFn_mem _ _ fun i => by
      rw [← nthSet_vecOfFn (ar a) f i]; exact ih _ (finOfFin_mem (ar a) i)
  · intro hz
    refine wfSet_ind (fun w => w ∈' (wfSet A ar).ulift.{u, v}) ?_ z hz
    intro a ha cs hcs ih
    rcases mem_ulift_iff.mp ha with ⟨a0, rfl, ha0⟩
    have hcs_sub : cs ∈' vecSet ((wfSet A ar).ulift.{u, v}) (ar a0) := by
      rw [har a0 ha0]
      rcases (mem_vecSet_iff (ar' a0.ulift) cs).mp hcs with ⟨f, _, rfl⟩
      exact vecOfFn_mem _ f fun i => by
        rw [← nthSet_vecOfFn _ f i]; exact ih _ (finOfFin_mem _ i)
    rw [← ulift_vecSet (wfSet A ar) (ar a0)] at hcs_sub
    rcases mem_ulift_iff.mp hcs_sub with ⟨cs0, rfl, hcs0⟩
    rw [← ulift_pairSet]; exact ulift_mem_iff.mpr (supf_mem_wfSet ha0 hcs0)

-- ---- `ULevel` closure lemmas (`l ≤ 3`) ----

theorem emptySet_mem_ULevel {l : Level} (hl : l ≤ 3) : emptySet.{4} ∈' ULevel l :=
  ULevel_sub UInt64.zero_le hl (mem_U0.mpr ⟨emptySet.{0}, ulift_emptySet.symm⟩)

theorem unitSet_mem_ULevel {l : Level} (hl : l ≤ 3) : unitSet.{4} ∈' ULevel l :=
  ULevel_sub UInt64.zero_le hl (mem_U0.mpr ⟨unitSet.{0}, ulift_unitSet.symm⟩)

theorem natSet_mem_U0 : natSet.{4} ∈' U0 :=
  mem_U0.mpr ⟨natSet.{0}, ulift_natSet.symm⟩

theorem idSet_mem_ULevel {l : Level} (hl : l ≤ 3) (a b : ZFSet.{4}) : idSet a b ∈' ULevel l := by
  by_cases h : a = b <;> simp [idSet, h, unitSet_mem_ULevel hl, emptySet_mem_ULevel hl]

theorem squashSet_mem_ULevel {l : Level} (hl : l ≤ 3) (A : ZFSet.{4}) : squashSet A ∈' ULevel l := by
  by_cases h : ∃ x, x ∈' A <;> simp [squashSet, h, unitSet_mem_ULevel hl, emptySet_mem_ULevel hl]

private theorem dep_mem_ULevel_aux.{u, v}
    {op_u : ZFSet.{u} → (ZFSet.{u} → ZFSet.{u}) → ZFSet.{u}}
    {op_v : ZFSet.{max u v} → (ZFSet.{max u v} → ZFSet.{max u v}) → ZFSet.{max u v}}
    (hcomm : ∀ (A : ZFSet.{u}) (B : ZFSet.{u} → ZFSet.{u}) (B' : ZFSet.{max u v} → ZFSet.{max u v}),
      (∀ a, a ∈' A → (B a).ulift.{u, v} = B' (a.ulift.{u, v})) →
      (op_u A B).ulift.{u, v} = op_v (A.ulift.{u, v}) B')
    {A : ZFSet.{max u v}} {B' : ZFSet.{max u v} → ZFSet.{max u v}}
    (hA : ∃ A0 : ZFSet.{u}, A = A0.ulift.{u, v})
    (hB : ∀ a, a ∈' A → ∃ B0 : ZFSet.{u}, B' a = B0.ulift.{u, v}) :
    ∃ R : ZFSet.{u}, op_v A B' = R.ulift.{u, v} := by
  rcases hA with ⟨A0, rfl⟩
  let B0 : ZFSet.{u} → ZFSet.{u} := fun a0 =>
    if h : a0 ∈' A0 then Classical.choose (hB a0.ulift (ulift_mem_iff.mpr h)) else emptySet
  have hB_eq : ∀ a0, a0 ∈' A0 → (B0 a0).ulift.{u, v} = B' (a0.ulift.{u, v}) :=
    fun a0 ha0 => by simp only [B0, ha0, ↓reduceDIte]; exact (Classical.choose_spec (hB a0.ulift (ulift_mem_iff.mpr ha0))).symm
  exact ⟨op_u A0 B0, (hcomm A0 B0 B' hB_eq).symm⟩

theorem piSet_mem_ULevel {l : Level} (hl : l ≤ 3) {A : ZFSet.{4}} {B : ZFSet.{4} → ZFSet.{4}}
    (hA : A ∈' ULevel l) (hB : ∀ a, a ∈' A → B a ∈' ULevel l) : piSet A B ∈' ULevel l := by
  have hn : l.toNat ≤ 3 := UInt64.le_iff_toNat_le.mp hl
  have hcases : l.toNat = 0 ∨ l.toNat = 1 ∨ l.toNat = 2 ∨ l.toNat = 3 := by omega
  rcases hcases with h | h | h | h <;> simp only [ULevel, h] at hA hB ⊢
  · exact mem_U0.mpr (dep_mem_ULevel_aux.{0, 4} ulift_piSet.{0, 4} (mem_U0.mp hA) (fun a ha => mem_U0.mp (hB a ha)))
  · exact mem_U1.mpr (dep_mem_ULevel_aux.{1, 4} ulift_piSet.{1, 4} (mem_U1.mp hA) (fun a ha => mem_U1.mp (hB a ha)))
  · exact mem_U2.mpr (dep_mem_ULevel_aux.{2, 4} ulift_piSet.{2, 4} (mem_U2.mp hA) (fun a ha => mem_U2.mp (hB a ha)))
  · exact mem_U3.mpr (dep_mem_ULevel_aux.{3, 4} ulift_piSet.{3, 4} (mem_U3.mp hA) (fun a ha => mem_U3.mp (hB a ha)))

theorem sigmaSet_mem_ULevel {l : Level} (hl : l ≤ 3) {A : ZFSet.{4}} {B : ZFSet.{4} → ZFSet.{4}}
    (hA : A ∈' ULevel l) (hB : ∀ a, a ∈' A → B a ∈' ULevel l) : sigmaSet A B ∈' ULevel l := by
  have hn : l.toNat ≤ 3 := UInt64.le_iff_toNat_le.mp hl
  have hcases : l.toNat = 0 ∨ l.toNat = 1 ∨ l.toNat = 2 ∨ l.toNat = 3 := by omega
  rcases hcases with h | h | h | h <;> simp only [ULevel, h] at hA hB ⊢
  · exact mem_U0.mpr (dep_mem_ULevel_aux.{0, 4} ulift_sigmaSet.{0, 4} (mem_U0.mp hA) (fun a ha => mem_U0.mp (hB a ha)))
  · exact mem_U1.mpr (dep_mem_ULevel_aux.{1, 4} ulift_sigmaSet.{1, 4} (mem_U1.mp hA) (fun a ha => mem_U1.mp (hB a ha)))
  · exact mem_U2.mpr (dep_mem_ULevel_aux.{2, 4} ulift_sigmaSet.{2, 4} (mem_U2.mp hA) (fun a ha => mem_U2.mp (hB a ha)))
  · exact mem_U3.mpr (dep_mem_ULevel_aux.{3, 4} ulift_sigmaSet.{3, 4} (mem_U3.mp hA) (fun a ha => mem_U3.mp (hB a ha)))

theorem wSet_mem_ULevel {l : Level} (hl : l ≤ 3) {A : ZFSet.{4}} {B : ZFSet.{4} → ZFSet.{4}}
    (hA : A ∈' ULevel l) (hB : ∀ a, a ∈' A → B a ∈' ULevel l) : wSet A B ∈' ULevel l := by
  have hn : l.toNat ≤ 3 := UInt64.le_iff_toNat_le.mp hl
  have hcases : l.toNat = 0 ∨ l.toNat = 1 ∨ l.toNat = 2 ∨ l.toNat = 3 := by omega
  rcases hcases with h | h | h | h <;> simp only [ULevel, h] at hA hB ⊢
  · exact mem_U0.mpr (dep_mem_ULevel_aux.{0, 4} ulift_wSet.{0, 4} (mem_U0.mp hA) (fun a ha => mem_U0.mp (hB a ha)))
  · exact mem_U1.mpr (dep_mem_ULevel_aux.{1, 4} ulift_wSet.{1, 4} (mem_U1.mp hA) (fun a ha => mem_U1.mp (hB a ha)))
  · exact mem_U2.mpr (dep_mem_ULevel_aux.{2, 4} ulift_wSet.{2, 4} (mem_U2.mp hA) (fun a ha => mem_U2.mp (hB a ha)))
  · exact mem_U3.mpr (dep_mem_ULevel_aux.{3, 4} ulift_wSet.{3, 4} (mem_U3.mp hA) (fun a ha => mem_U3.mp (hB a ha)))

theorem sumSet_mem_ULevel {l : Level} (hl : l ≤ 3) {A B : ZFSet.{4}}
    (hA : A ∈' ULevel l) (hB : B ∈' ULevel l) : sumSet A B ∈' ULevel l := by
  have hn : l.toNat ≤ 3 := UInt64.le_iff_toNat_le.mp hl
  have hcases : l.toNat = 0 ∨ l.toNat = 1 ∨ l.toNat = 2 ∨ l.toNat = 3 := by omega
  rcases hcases with h | h | h | h <;> simp only [ULevel, h] at hA hB ⊢
  · rcases mem_U0.mp hA with ⟨A0, rfl⟩; rcases mem_U0.mp hB with ⟨B0, rfl⟩
    exact mem_U0.mpr ⟨sumSet A0 B0, (ulift_sumSet A0 B0).symm⟩
  · rcases mem_U1.mp hA with ⟨A0, rfl⟩; rcases mem_U1.mp hB with ⟨B0, rfl⟩
    exact mem_U1.mpr ⟨sumSet A0 B0, (ulift_sumSet A0 B0).symm⟩
  · rcases mem_U2.mp hA with ⟨A0, rfl⟩; rcases mem_U2.mp hB with ⟨B0, rfl⟩
    exact mem_U2.mpr ⟨sumSet A0 B0, (ulift_sumSet A0 B0).symm⟩
  · rcases mem_U3.mp hA with ⟨A0, rfl⟩; rcases mem_U3.mp hB with ⟨B0, rfl⟩
    exact mem_U3.mpr ⟨sumSet A0 B0, (ulift_sumSet A0 B0).symm⟩

theorem wfSet_mem_ULevel {l : Level} (hl : l ≤ 3) {A : ZFSet.{4}} (ar : ZFSet.{4} → Nat)
    (hA : A ∈' ULevel l) : wfSet A ar ∈' ULevel l := by
  have hn : l.toNat ≤ 3 := UInt64.le_iff_toNat_le.mp hl
  have hcases : l.toNat = 0 ∨ l.toNat = 1 ∨ l.toNat = 2 ∨ l.toNat = 3 := by omega
  rcases hcases with h | h | h | h <;> simp only [ULevel, h] at hA ⊢
  · rcases mem_U0.mp hA with ⟨A0, rfl⟩
    exact mem_U0.mpr ⟨wfSet A0 (fun a => ar a.ulift.{0, 4}), (ulift_wfSet A0 _ ar (fun _ _ => rfl)).symm⟩
  · rcases mem_U1.mp hA with ⟨A0, rfl⟩
    exact mem_U1.mpr ⟨wfSet A0 (fun a => ar a.ulift.{1, 4}), (ulift_wfSet A0 _ ar (fun _ _ => rfl)).symm⟩
  · rcases mem_U2.mp hA with ⟨A0, rfl⟩
    exact mem_U2.mpr ⟨wfSet A0 (fun a => ar a.ulift.{2, 4}), (ulift_wfSet A0 _ ar (fun _ _ => rfl)).symm⟩
  · rcases mem_U3.mp hA with ⟨A0, rfl⟩
    exact mem_U3.mpr ⟨wfSet A0 (fun a => ar a.ulift.{3, 4}), (ulift_wfSet A0 _ ar (fun _ _ => rfl)).symm⟩

end ZFSet

-- ============================================================================
-- Section 3: Syntax-Directed Evaluator `eval` & De Bruijn Lemmas
-- ============================================================================

open ZFSet

/-- Environment value assignment for global constants. -/
abbrev EnvVal := UInt32 → ZFSet.{4}
/-- Local de Bruijn valuation. -/
abbrev LocalEnv := Nat → ZFSet.{4}

def consEnv (v : ZFSet.{4}) (ρ : LocalEnv) : LocalEnv
  | 0 => v
  | i + 1 => ρ i

def dropAt (k c : Nat) (ρ : LocalEnv) (i : Nat) : ZFSet.{4} :=
  if i < c then ρ i else ρ (i + k)

def insertAt (d : Nat) (v : ZFSet.{4}) (ρ : LocalEnv) (i : Nat) : ZFSet.{4} :=
  if i < d then ρ i else if i = d then v else ρ (i - 1)

theorem dropAt_zero (c : Nat) (ρ : LocalEnv) : dropAt 0 c ρ = ρ := by
  funext i; simp [dropAt]

theorem dropAt_cons (k c : Nat) (v : ZFSet.{4}) (ρ : LocalEnv) :
    dropAt k (c + 1) (consEnv v ρ) = consEnv v (dropAt k c ρ) := by
  funext i; cases i with
  | zero => simp [dropAt, consEnv]
  | succ i =>
    simp only [dropAt, consEnv, Nat.add_lt_add_iff_right]
    by_cases h : i < c <;> simp [h, Nat.add_right_comm]

theorem dropAt_succ_zero_cons (d : Nat) (v : ZFSet.{4}) (ρ : LocalEnv) :
    dropAt (d + 1) 0 (consEnv v ρ) = dropAt d 0 ρ := by
  funext i; simp [dropAt, consEnv, Nat.add_comm]

theorem insertAt_zero (v : ZFSet.{4}) (ρ : LocalEnv) : insertAt 0 v ρ = consEnv v ρ := by
  funext i; cases i with
  | zero => simp [insertAt, consEnv]
  | succ i => simp [insertAt, consEnv]

theorem insertAt_cons (d : Nat) (v w : ZFSet.{4}) (ρ : LocalEnv) :
    insertAt (d + 1) v (consEnv w ρ) = consEnv w (insertAt d v ρ) := by
  funext i; cases i with
  | zero => simp [insertAt, consEnv]
  | succ i =>
    simp only [insertAt, consEnv, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
    by_cases h1 : i < d
    · simp [h1]
    · by_cases h2 : i = d
      · simp [h2]
      · have hgt : i ≥ 1 := by omega
        simp only [h1, h2, ↓reduceIte]
        cases i with
        | zero => omega
        | succ j => rfl

/-- Syntax-directed, derivation-independent evaluator into `ZFSet.{4}`. -/
noncomputable def eval (ev : EnvVal) : Expr → LocalEnv → ZFSet.{4}
  | .var i, ρ => ρ i
  | .const id, _ => ev id
  | .sort l, _ => ULevel l
  | .pi dom cod, ρ => piSet (eval ev dom ρ) (fun x => eval ev cod (consEnv x ρ))
  | .lam dom body, ρ => lamSet (eval ev dom ρ) (fun x => eval ev body (consEnv x ρ))
  | .app f a, ρ => appSet (eval ev f ρ) (eval ev a ρ)
  | .sigma a b, ρ => sigmaSet (eval ev a ρ) (fun x => eval ev b (consEnv x ρ))
  | .pair _ _ a b, ρ => pairSet (eval ev a ρ) (eval ev b ρ)
  | .fst p, ρ => fstSet (eval ev p ρ)
  | .snd p, ρ => sndSet (eval ev p ρ)
  | .unit _, _ => unitSet
  | .triv _, _ => unitVal
  | .empty _, _ => emptySet
  | .elimEmpty _ _, _ => emptySet
  | .sum a b, ρ => sumSet (eval ev a ρ) (eval ev b ρ)
  | .inl _ _ x, ρ => inlSet (eval ev x ρ)
  | .inr _ _ y, ρ => inrSet (eval ev y ρ)
  | .case _ cl cr s, ρ =>
      caseSet (fun x => eval ev cl (consEnv x ρ)) (fun y => eval ev cr (consEnv y ρ)) (eval ev s ρ)
  | .nat, _ => natSet
  | .zero, _ => natOfNat 0
  | .natLit n, _ => natOfNat n.toNat
  | .succ n, ρ => succSet (eval ev n ρ)
  | .elimNat _ b st s, ρ =>
      elimNatSet (eval ev b ρ) (fun k ih => eval ev st (consEnv ih (consEnv k ρ))) (eval ev s ρ)
  | .id _ a b, ρ => idSet (eval ev a ρ) (eval ev b ρ)
  | .refl _ _, _ => unitVal
  | .j _ b _, ρ => eval ev b ρ
  | .sEq _ a b, ρ => idSet (eval ev a ρ) (eval ev b ρ)
  | .sRefl _ _, _ => unitVal
  | .sEmpty _, _ => emptySet
  | .elimSEmpty _ _, _ => emptySet
  | .squash a, ρ => squashSet (eval ev a ρ)
  | .mkSquash _ _, _ => unitVal
  | .elimSquash _ _ _, _ => unitVal
  | .unsquashEmpty _, _ => emptySet
  | .w shape pos, ρ => wSet (eval ev shape ρ) (fun x => eval ev pos (consEnv x ρ))
  | .sup _ _ a f, ρ => pairSet (eval ev a ρ) (eval ev f ρ)
  | .elimW _ st s, ρ =>
      elimWSet (fun a f ih => eval ev st (consEnv ih (consEnv f (consEnv a ρ)))) (eval ev s ρ)
  | .wf _ shape ar, ρ =>
      wfSet (eval ev shape ρ) (fun a => toNatSet (eval ev ar (consEnv a ρ)))
  | .supf _ _ _ a cs, ρ => pairSet (eval ev a ρ) (eval ev cs ρ)
  | .elimWf _ st s, ρ =>
      elimWfSet (fun a cs ih => eval ev st (consEnv ih (consEnv cs (consEnv a ρ)))) (eval ev s ρ)

theorem eval_lift (ev : EnvVal) (e : Expr) (k : Nat) :
    ∀ (c : Nat) (ρ : LocalEnv), eval ev (lift e k c) ρ = eval ev e (dropAt k c ρ) := by
  by_cases hk : k = 0
  · subst hk; intro c ρ; unfold lift; simp [dropAt_zero]
  · have hnk : (k == 0) = false := beq_false_of_ne hk
    induction e with
    | var i =>
      intro c ρ
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, eval, dropAt]
      by_cases h : i < c
      · have hng : ¬ (i ≥ c) := by omega
        simp [h, hng, eval]
      · have hg : i ≥ c := by omega
        simp [h, hg, eval]
    | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
      intro c ρ; simp [lift, hnk, eval]
    | pi a b iha ihb =>
      intro c ρ; simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, eval]
      rw [iha c ρ]; congr 1; funext x; rw [ihb (c + 1), dropAt_cons]
    | lam a b iha ihb =>
      intro c ρ; simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, eval]
      rw [iha c ρ]; congr 1; funext x; rw [ihb (c + 1), dropAt_cons]
    | app f a ihf iha =>
      intro c ρ; simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, eval, ihf, iha]
    | sigma a b iha ihb =>
      intro c ρ; simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, eval]
      rw [iha c ρ]; congr 1; funext x; rw [ihb (c + 1), dropAt_cons]
    | pair _ _ a b _ _ iha ihb =>
      intro c ρ; simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, eval, iha, ihb]
    | fst p ihp | snd p ihp | succ p ihp | squash p ihp =>
      intro c ρ; simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, eval, ihp]
    | elimEmpty _ _ _ _ | elimSEmpty _ _ _ _ | refl _ _ _ _ | sRefl _ _ _ _
    | mkSquash _ _ _ _ | elimSquash _ _ _ _ _ _ | unsquashEmpty _ _ =>
      intro c ρ; simp [lift, hnk, eval]
    | sum a b iha ihb =>
      intro c ρ; simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, eval, iha, ihb]
    | inl _ _ x _ _ ihx | inr _ _ x _ _ ihx | j _ x _ _ ihx _ =>
      intro c ρ; simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, eval, ihx]
    | case _ cl cr s _ ihcl ihcr ihs =>
      intro c ρ; simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, eval]
      rw [ihs c ρ]; congr 1
      · funext x; rw [ihcl (c + 1), dropAt_cons]
      · funext y; rw [ihcr (c + 1), dropAt_cons]
    | elimNat _ b st s _ ihb ihst ihs =>
      intro c ρ; simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, eval]
      rw [ihb c ρ, ihs c ρ]; congr 1
      funext n ih; rw [ihst (c + 2), dropAt_cons, dropAt_cons]
    | id _ a b _ iha ihb | sEq _ a b _ iha ihb =>
      intro c ρ; simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, eval, iha, ihb]
    | w s p ihs ihp =>
      intro c ρ; simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, eval]
      rw [ihs c ρ]; congr 1; funext x; rw [ihp (c + 1), dropAt_cons]
    | sup _ _ a f _ _ iha ihf | supf _ _ _ a f _ _ iha ihf =>
      intro c ρ; simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, eval, iha, ihf]
    | elimW _ st s _ ihst ihs | elimWf _ st s _ ihst ihs =>
      intro c ρ; simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, eval]
      rw [ihs c ρ]; congr 1
      funext a f ih; rw [ihst (c + 3), dropAt_cons, dropAt_cons, dropAt_cons]
    | wf _ s n ihs ihn =>
      intro c ρ; simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, eval]
      rw [ihs c ρ]; congr 1; funext a; rw [ihn (c + 1), dropAt_cons]

theorem eval_substAt (ev : EnvVal) (e val : Expr) :
    ∀ (d : Nat) (ρ : LocalEnv),
      eval ev (substAt e val d) ρ = eval ev e (insertAt d (eval ev val (dropAt d 0 ρ)) ρ) := by
  induction e with
  | var i =>
    intro d ρ
    simp only [substAt, eval, insertAt]
    by_cases hlt : i < d
    · have hne : (i == d) = false := beq_false_of_ne (by omega)
      have hng : ¬ (i > d) := by omega
      simp [hlt, hne, hng, eval]
    · by_cases heq : i = d
      · subst heq; simp [eval_lift]
      · have hne : (i == d) = false := beq_false_of_ne heq
        have hgt : i > d := by omega
        simp [hlt, heq, hne, hgt, eval]
  | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
    intro d ρ; simp [substAt, eval]
  | pi a b iha ihb =>
    intro d ρ; simp only [substAt, eval]
    rw [iha d ρ]; congr 1; funext x
    rw [ihb (d + 1), dropAt_succ_zero_cons, insertAt_cons]
  | lam a b iha ihb =>
    intro d ρ; simp only [substAt, eval]
    rw [iha d ρ]; congr 1; funext x
    rw [ihb (d + 1), dropAt_succ_zero_cons, insertAt_cons]
  | app f a ihf iha =>
    intro d ρ; simp only [substAt, eval, ihf, iha]
  | sigma a b iha ihb =>
    intro d ρ; simp only [substAt, eval]
    rw [iha d ρ]; congr 1; funext x
    rw [ihb (d + 1), dropAt_succ_zero_cons, insertAt_cons]
  | pair _ _ a b _ _ iha ihb =>
    intro d ρ; simp only [substAt, eval, iha, ihb]
  | fst p ihp | snd p ihp | succ p ihp | squash p ihp =>
    intro d ρ; simp only [substAt, eval, ihp]
  | elimEmpty _ _ _ _ | elimSEmpty _ _ _ _ | refl _ _ _ _ | sRefl _ _ _ _
  | mkSquash _ _ _ _ | elimSquash _ _ _ _ _ _ | unsquashEmpty _ _ =>
    intro d ρ; simp [substAt, eval]
  | sum a b iha ihb =>
    intro d ρ; simp only [substAt, eval, iha, ihb]
  | inl _ _ x _ _ ihx | inr _ _ x _ _ ihx | j _ x _ _ ihx _ =>
    intro d ρ; simp only [substAt, eval, ihx]
  | case _ cl cr s _ ihcl ihcr ihs =>
    intro d ρ; simp only [substAt, eval]
    rw [ihs d ρ]; congr 1
    · funext x; rw [ihcl (d + 1), dropAt_succ_zero_cons, insertAt_cons]
    · funext y; rw [ihcr (d + 1), dropAt_succ_zero_cons, insertAt_cons]
  | elimNat _ b st s _ ihb ihst ihs =>
    intro d ρ; simp only [substAt, eval]
    rw [ihb d ρ, ihs d ρ]; congr 1
    funext n ih
    rw [ihst (d + 2), dropAt_succ_zero_cons, dropAt_succ_zero_cons, insertAt_cons, insertAt_cons]
  | id _ a b _ iha ihb | sEq _ a b _ iha ihb =>
    intro d ρ; simp only [substAt, eval, iha, ihb]
  | w s p ihs ihp =>
    intro d ρ; simp only [substAt, eval]
    rw [ihs d ρ]; congr 1; funext x
    rw [ihp (d + 1), dropAt_succ_zero_cons, insertAt_cons]
  | sup _ _ a f _ _ iha ihf | supf _ _ _ a f _ _ iha ihf =>
    intro d ρ; simp only [substAt, eval, iha, ihf]
  | elimW _ st s _ ihst ihs | elimWf _ st s _ ihst ihs =>
    intro d ρ; simp only [substAt, eval]
    rw [ihs d ρ]; congr 1
    funext a f ih
    rw [ihst (d + 3), dropAt_succ_zero_cons, dropAt_succ_zero_cons, dropAt_succ_zero_cons,
        insertAt_cons, insertAt_cons, insertAt_cons]
  | wf _ s n ihs ihn =>
    intro d ρ; simp only [substAt, eval]
    rw [ihs d ρ]; congr 1; funext a
    rw [ihn (d + 1), dropAt_succ_zero_cons, insertAt_cons]

theorem eval_subst (ev : EnvVal) (e val : Expr) (ρ : LocalEnv) :
    eval ev (subst e val) ρ = eval ev e (consEnv (eval ev val ρ) ρ) := by
  rw [subst, eval_substAt, dropAt_zero, insertAt_zero]

theorem eval_subst2 (ev : EnvVal) (e v1 v0 : Expr) (ρ : LocalEnv) :
    eval ev (subst2 e v1 v0) ρ = eval ev e (consEnv (eval ev v0 ρ) (consEnv (eval ev v1 ρ) ρ)) := by
  rw [subst2, eval_subst, eval_substAt, dropAt_succ_zero_cons, dropAt_zero,
      insertAt_cons, insertAt_zero]

theorem eval_subst3 (ev : EnvVal) (e v2 v1 v0 : Expr) (ρ : LocalEnv) :
    eval ev (subst3 e v2 v1 v0) ρ =
      eval ev e (consEnv (eval ev v0 ρ) (consEnv (eval ev v1 ρ) (consEnv (eval ev v2 ρ) ρ))) := by
  rw [subst3, eval_subst, eval_substAt, eval_substAt,
      dropAt_succ_zero_cons, dropAt_zero,
      insertAt_cons, insertAt_zero,
      dropAt_succ_zero_cons, dropAt_succ_zero_cons, dropAt_zero,
      insertAt_cons, insertAt_cons, insertAt_zero]

-- ---- Evaluation of derived `mkFin`, `mkVec`, `mkNth` ----

theorem eval_mkFin (ev : EnvVal) (len : Expr) (ρ : LocalEnv) (n : Nat)
    (hlen : eval ev len ρ = natOfNat n) :
    eval ev (mkFin len) ρ = finSet n := by
  simp only [mkFin, eval, hlen, elimNatSet_natOfNat]
  clear hlen
  induction n with
  | zero => rfl
  | succ k ih => simpa [finSet, consEnv] using congrArg (sumSet unitSet) ih

theorem eval_mkVec (ev : EnvVal) (l : Level) (elem len : Expr) (ρ : LocalEnv) (n : Nat)
    (hlen : eval ev len ρ = natOfNat n) :
    eval ev (mkVec l elem len) ρ = vecSet (eval ev elem ρ) n := by
  simp only [mkVec, eval, hlen, elimNatSet_natOfNat]
  clear hlen
  have hstep : ∀ k ih,
      sigmaSet (eval ev (lift elem 2 0) (consEnv ih (consEnv (natOfNat k) ρ)))
        (fun x => consEnv x (consEnv ih (consEnv (natOfNat k) ρ)) 1) =
      sigmaSet (eval ev elem ρ) (fun _ => ih) := by
    intro k ih
    simp only [consEnv, eval_lift, dropAt_succ_zero_cons, dropAt_zero]
  induction n with
  | zero => rfl
  | succ k ih =>
    change sigmaSet (eval ev (lift elem 2 0) _) _ = sigmaSet (eval ev elem ρ) (fun _ => vecSet (eval ev elem ρ) k)
    rw [hstep, ih]

theorem eval_mkNth (ev : EnvVal) (l : Level) (elem len cs idx : Expr) (ρ : LocalEnv) (n : Nat)
    (hlen : eval ev len ρ = natOfNat n)
    (hcs : eval ev cs ρ ∈' vecSet (eval ev elem ρ) n)
    (hidx : eval ev idx ρ ∈' finSet n) :
    eval ev (mkNth l elem len cs idx) ρ = nthSet n (eval ev cs ρ) (eval ev idx ρ) := by
  unfold mkNth
  simp only [eval, hlen]
  let T := eval ev elem ρ
  let base : Expr := .lam (mkVec l elem .zero) (.lam (mkFin .zero) (.elimEmpty (lift elem 3 0) (.var 0)))
  let step : Expr := .lam (mkVec l (lift elem 2 0) (.succ (.var 1)))
      (.lam (mkFin (.succ (.var 2)))
        (.case (lift elem 5 0) (.fst (.var 2))
          (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0)))
  have haux : ∀ k c i, c ∈' vecSet T k → i ∈' finSet k →
      appSet (appSet (elimNatSet (eval ev base ρ)
        (fun j ih => eval ev step (consEnv ih (consEnv j ρ))) (natOfNat k)) c) i =
      nthSet k c i := by
    intro k
    induction k with
    | zero => intro _ i _ hi; exact absurd hi mem_emptySet
    | succ k ih =>
      intro c i hc hi
      let f := elimNatSet (eval ev base ρ)
        (fun j ih => eval ev step (consEnv ih (consEnv j ρ)))
      have hf_succ : f (natOfNat (k + 1)) = eval ev step (consEnv (f (natOfNat k)) (consEnv (natOfNat k) ρ)) := by
        change elimNatSet _ _ (succSet (natOfNat k)) = _
        rw [elimNatSet_succ]
      change appSet (appSet (f (natOfNat (k + 1))) c) i = nthSet (k + 1) c i
      rw [hf_succ]
      have hvec_step : eval ev (mkVec l (lift elem 2 0) (.succ (.var 1)))
          (consEnv (f (natOfNat k)) (consEnv (natOfNat k) ρ)) = vecSet T (k + 1) := by
        have hv := eval_mkVec ev l (lift elem 2 0) (.succ (.var 1))
          (consEnv (f (natOfNat k)) (consEnv (natOfNat k) ρ)) (k + 1) rfl
        rw [hv, eval_lift, dropAt_succ_zero_cons, dropAt_succ_zero_cons, dropAt_zero]
      have hfin_step : eval ev (mkFin (.succ (.var 2)))
          (consEnv c (consEnv (f (natOfNat k)) (consEnv (natOfNat k) ρ))) = finSet (k + 1) :=
        eval_mkFin ev (.succ (.var 2)) _ (k + 1) rfl
      change appSet (appSet (lamSet (eval ev (mkVec l (lift elem 2 0) (.succ (.var 1)))
        (consEnv (f (natOfNat k)) (consEnv (natOfNat k) ρ))) (fun c' =>
          lamSet (eval ev (mkFin (.succ (.var 2))) (consEnv c' (consEnv (f (natOfNat k)) (consEnv (natOfNat k) ρ))))
            (fun i' => caseSet (fun _ => fstSet c')
              (fun j' => appSet (appSet (f (natOfNat k)) (sndSet c')) j') i'))) c) i = _
      rw [hvec_step, appSet_lamSet hc, hfin_step, appSet_lamSet hi]
      rcases mem_sigmaSet.mp hc with ⟨hd, _, tl, htl, rfl⟩
      rcases mem_sumSet.mp hi with ⟨_, _, rfl⟩ | ⟨i', hi', rfl⟩
      · simp [caseSet_inl, nthSet, fstSet_pairSet]
      · simp only [caseSet_inr, nthSet, sndSet_pairSet]
        exact ih tl i' htl hi'
  exact haux n (eval ev cs ρ) (eval ev idx ρ) hcs hidx

-- ---- Context and Environment semantic satisfaction ----

/-- Semantic satisfaction of a local context `ctx` by valuation `ρ`. -/
def CtxSat (ev : EnvVal) (ctx : Ctx) (ρ : LocalEnv) : Prop :=
  ∀ (i : Nat) (ty : Expr), ctx.lookup i = some ty → ρ i ∈' eval ev ty ρ

theorem CtxSat_nil (ev : EnvVal) (ρ : LocalEnv) : CtxSat ev #[] ρ := by
  intro i ty h; simp [Ctx.lookup] at h

theorem CtxSat_push {ev : EnvVal} {ctx : Ctx} {A : Expr} {ρ : LocalEnv} {x : ZFSet.{4}}
    (hρ : CtxSat ev ctx ρ) (hx : x ∈' eval ev A ρ) :
    CtxSat ev (ctx.push A) (consEnv x ρ) := by
  intro i ty hl
  simp only [Ctx.lookup, Array.size_push] at hl
  split at hl
  · rename_i hlt
    cases hl
    cases i with
    | zero =>
      simp only [Nat.add_sub_cancel, Nat.sub_zero, Array.getElem_push_eq, consEnv,
        eval_lift, dropAt_succ_zero_cons, dropAt_zero]
      exact hx
    | succ j =>
      have hjlt : j < ctx.size := by omega
      have hidx : ctx.size + 1 - 1 - (j + 1) = ctx.size - 1 - j := by omega
      have hidx_lt : ctx.size - 1 - j < ctx.size := by omega
      simp only [hidx, Array.getElem_push_lt hidx_lt, consEnv]
      have hprev := hρ j (lift ctx[ctx.size - 1 - j] (j + 1) 0)
        (by simp [Ctx.lookup, hjlt])
      rw [eval_lift] at hprev
      rw [eval_lift, dropAt_succ_zero_cons]
      exact hprev
  · cases hl

/-- Semantic satisfaction of a global environment `env` by `ev`. -/
def EnvSat (env : Env) (ev : EnvVal) : Prop :=
  ∀ id d, env.get id = some d →
    (∀ ρ, ev id ∈' eval ev d.ty ρ) ∧
    (∀ body, d.body = some body → ∀ ρ, ev id = eval ev body ρ)

theorem EnvSat_empty : EnvSat {} (fun _ => emptySet) := by
  intro id d h; simp [Env.get] at h

-- ============================================================================
-- Section 4: Bounded-Universe Declarative Specification (`l ≤ 2`, top `3`)
-- ============================================================================

private theorem level_ne_max_of_le2 {l : Level} (hl : l ≤ 2) :
    l ≠ UInt64.size.toUInt64 - 1 := by
  intro h
  have h1 : l.toNat ≤ 2 := UInt64.le_iff_toNat_le.mp hl
  have h2 : (UInt64.size.toUInt64 - 1).toNat = 18446744073709551615 := by decide
  rw [h] at h1; omega

mutual

/-- Bounded-universe context well-formedness (`l ≤ 3` for types, `l ≤ 2` for `sort`). -/
inductive CtxWFLe (env : Env) : Ctx → Prop where
  | nil : CtxWFLe env #[]
  | cons {ctx : Ctx} {a : Expr} {l : Level} :
      l ≤ 3 →
      CtxWFLe env ctx →
      HasTypeLe env ctx a (.sort l) →
      CtxWFLe env (ctx.push a)

/-- Bounded-universe declarative typing judgment mirroring `Declarative.HasType`
    for universe levels `0, 1, 2` (with `sort 0 : sort 1`, `sort 1 : sort 2`,
    `sort 2 : sort 3`, and `sort 3` as the enclosing top sort). -/
inductive HasTypeLe (env : Env) : Ctx → Expr → Expr → Prop where
  | var {ctx : Ctx} {i : Nat} {ty : Expr} :
      CtxWFLe env ctx →
      ctx.lookup i = some ty →
      HasTypeLe env ctx (.var i) ty
  | const {ctx : Ctx} {id : UInt32} {d : Decl} :
      CtxWFLe env ctx →
      env.get id = some d →
      HasTypeLe env ctx (.const id) d.ty
  | sort {ctx : Ctx} {l : Level} :
      CtxWFLe env ctx →
      l ≤ 2 →
      HasTypeLe env ctx (.sort l) (.sort (l + 1))

  -- Dependent functions
  | pi {ctx : Ctx} {dom cod : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      HasTypeLe env ctx dom (.sort l1) →
      HasTypeLe env (ctx.push dom) cod (.sort l2) →
      HasTypeLe env ctx (.pi dom cod) (.sort (max l1 l2))
  | lam {ctx : Ctx} {dom body cod : Expr} {l1 : Level} :
      l1 ≤ 3 →
      HasTypeLe env ctx dom (.sort l1) →
      HasTypeLe env (ctx.push dom) body cod →
      HasTypeLe env ctx (.lam dom body) (.pi dom cod)
  | app {ctx : Ctx} {fun_ arg dom cod : Expr} :
      HasTypeLe env ctx fun_ (.pi dom cod) →
      HasTypeLe env ctx arg dom →
      HasTypeLe env ctx (.app fun_ arg) (subst cod arg)

  -- Dependent pairs
  | sigma {ctx : Ctx} {a b : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      HasTypeLe env ctx a (.sort l1) →
      HasTypeLe env (ctx.push a) b (.sort l2) →
      HasTypeLe env ctx (.sigma a b) (.sort (max l1 l2))
  | pair {ctx : Ctx} {aT bT a b : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      HasTypeLe env ctx aT (.sort l1) →
      HasTypeLe env (ctx.push aT) bT (.sort l2) →
      HasTypeLe env ctx a aT →
      HasTypeLe env ctx b (subst bT a) →
      HasTypeLe env ctx (.pair aT bT a b) (.sigma aT bT)
  | fst {ctx : Ctx} {p aT bT : Expr} :
      HasTypeLe env ctx p (.sigma aT bT) →
      HasTypeLe env ctx (.fst p) aT
  | snd {ctx : Ctx} {p aT bT : Expr} :
      HasTypeLe env ctx p (.sigma aT bT) →
      HasTypeLe env ctx (.snd p) (subst bT (.fst p))

  -- Unit and Empty
  | unit {ctx : Ctx} {l : Level} :
      l ≤ 3 → CtxWFLe env ctx → HasTypeLe env ctx (.unit l) (.sort l)
  | triv {ctx : Ctx} {l : Level} :
      l ≤ 3 → CtxWFLe env ctx → HasTypeLe env ctx (.triv l) (.unit l)
  | empty {ctx : Ctx} {l : Level} :
      l ≤ 3 → CtxWFLe env ctx → HasTypeLe env ctx (.empty l) (.sort l)
  | elimEmpty {ctx : Ctx} {m s : Expr} {ls lm : Level} :
      ls ≤ 3 → lm ≤ 3 →
      HasTypeLe env ctx s (.empty ls) →
      HasTypeLe env (ctx.push (.empty ls)) m (.sort lm) →
      HasTypeLe env ctx (.elimEmpty m s) (subst m s)

  -- Binary sums
  | sum {ctx : Ctx} {a b : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      HasTypeLe env ctx a (.sort l1) →
      HasTypeLe env ctx b (.sort l2) →
      HasTypeLe env ctx (.sum a b) (.sort (max l1 l2))
  | inl {ctx : Ctx} {a b x : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      HasTypeLe env ctx a (.sort l1) →
      HasTypeLe env ctx b (.sort l2) →
      HasTypeLe env ctx x a →
      HasTypeLe env ctx (.inl a b x) (.sum a b)
  | inr {ctx : Ctx} {a b y : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      HasTypeLe env ctx a (.sort l1) →
      HasTypeLe env ctx b (.sort l2) →
      HasTypeLe env ctx y b →
      HasTypeLe env ctx (.inr a b y) (.sum a b)
  | case {ctx : Ctx} {m cl cr s lTy rTy : Expr} {lm : Level} :
      lm ≤ 3 →
      HasTypeLe env ctx s (.sum lTy rTy) →
      HasTypeLe env (ctx.push (.sum lTy rTy)) m (.sort lm) →
      HasTypeLe env (ctx.push lTy) cl (subst (lift m 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) →
      HasTypeLe env (ctx.push rTy) cr (subst (lift m 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) →
      HasTypeLe env ctx (.case m cl cr s) (subst m s)

  -- Natural numbers
  | nat {ctx : Ctx} : CtxWFLe env ctx → HasTypeLe env ctx .nat (.sort 0)
  | zero {ctx : Ctx} : CtxWFLe env ctx → HasTypeLe env ctx .zero .nat
  | natLit {ctx : Ctx} {n : UInt64} : CtxWFLe env ctx → HasTypeLe env ctx (.natLit n) .nat
  | succ {ctx : Ctx} {n : Expr} : HasTypeLe env ctx n .nat → HasTypeLe env ctx (.succ n) .nat
  | elimNat {ctx : Ctx} {m b st s : Expr} {lm : Level} :
      lm ≤ 3 →
      HasTypeLe env (ctx.push .nat) m (.sort lm) →
      HasTypeLe env ctx b (subst m .zero) →
      HasTypeLe env ((ctx.push .nat).push m) st (subst (lift m 2 1) (.succ (.var 1))) →
      HasTypeLe env ctx s .nat →
      HasTypeLe env ctx (.elimNat m b st s) (subst m s)

  -- Proof-relevant identity
  | id {ctx : Ctx} {ty lhs rhs : Expr} {l : Level} :
      l ≤ 3 →
      HasTypeLe env ctx ty (.sort l) →
      HasTypeLe env ctx lhs ty →
      HasTypeLe env ctx rhs ty →
      HasTypeLe env ctx (.id ty lhs rhs) (.sort l)
  | refl {ctx : Ctx} {ty a : Expr} {l : Level} :
      l ≤ 3 →
      HasTypeLe env ctx ty (.sort l) →
      HasTypeLe env ctx a ty →
      HasTypeLe env ctx (.refl ty a) (.id ty a a)
  | j {ctx : Ctx} {m b eq aTy lhs rhs : Expr} {lm : Level} :
      lm ≤ 3 →
      HasTypeLe env ctx eq (.id aTy lhs rhs) →
      HasTypeLe env ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0))) m (.sort lm) →
      HasTypeLe env ctx b (subst2 m lhs (.refl aTy lhs)) →
      HasTypeLe env ctx (.j m b eq) (subst2 m rhs eq)

  -- Irrelevant / strict formers
  | sEq {ctx : Ctx} {ty lhs rhs : Expr} {l : Level} :
      l ≤ 3 →
      HasTypeLe env ctx ty (.sort l) →
      HasTypeLe env ctx lhs ty →
      HasTypeLe env ctx rhs ty →
      HasTypeLe env ctx (.sEq ty lhs rhs) (.sort l)
  | sRefl {ctx : Ctx} {ty a : Expr} {l : Level} :
      l ≤ 3 →
      HasTypeLe env ctx ty (.sort l) →
      HasTypeLe env ctx a ty →
      HasTypeLe env ctx (.sRefl ty a) (.sEq ty a a)
  | sEmpty {ctx : Ctx} {l : Level} :
      l ≤ 3 → CtxWFLe env ctx → HasTypeLe env ctx (.sEmpty l) (.sort l)
  | elimSEmpty {ctx : Ctx} {m s : Expr} {ls lm : Level} :
      ls ≤ 3 → lm ≤ 3 →
      HasTypeLe env ctx s (.sEmpty ls) →
      HasTypeLe env (ctx.push (.sEmpty ls)) m (.sort lm) →
      HasTypeLe env ctx (.elimSEmpty m s) (subst m s)
  | squash {ctx : Ctx} {ty : Expr} {l : Level} :
      l ≤ 3 → HasTypeLe env ctx ty (.sort l) → HasTypeLe env ctx (.squash ty) (.sort l)
  | mkSquash {ctx : Ctx} {ty a : Expr} {l : Level} :
      l ≤ 3 →
      HasTypeLe env ctx ty (.sort l) →
      HasTypeLe env ctx a ty →
      HasTypeLe env ctx (.mkSquash ty a) (.squash ty)
  | elimSquash {ctx : Ctx} {m c s srcTy : Expr} {lm : Level} :
      lm ≤ 3 →
      HasTypeLe env ctx s (.squash srcTy) →
      HasTypeLe env (ctx.push (.squash srcTy)) m (.sort lm) →
      HasTypeLe env (ctx.push srcTy) c
        (.squash (subst (lift m 1 1) (.mkSquash (lift srcTy 1 0) (.var 0)))) →
      HasTypeLe env ctx (.elimSquash m c s) (.squash (subst m s))
  | unsquashEmpty {ctx : Ctx} {s : Expr} {l : Level} :
      l ≤ 3 →
      HasTypeLe env ctx s (.squash (.empty l)) →
      HasTypeLe env ctx (.unsquashEmpty s) (.empty l)

  -- Well-founded trees (W) and finitary branching trees (Wf)
  | w {ctx : Ctx} {shape pos : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      HasTypeLe env ctx shape (.sort l1) →
      HasTypeLe env (ctx.push shape) pos (.sort l2) →
      HasTypeLe env ctx (.w shape pos) (.sort (max l1 l2))
  | sup {ctx : Ctx} {shape pos a f : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      HasTypeLe env ctx shape (.sort l1) →
      HasTypeLe env (ctx.push shape) pos (.sort l2) →
      HasTypeLe env ctx a shape →
      HasTypeLe env ctx f (.pi (subst pos a) (lift (.w shape pos) 1 0)) →
      HasTypeLe env ctx (.sup shape pos a f) (.w shape pos)
  | elimW {ctx : Ctx} {m st s shape pos : Expr} {lm : Level} :
      lm ≤ 3 →
      HasTypeLe env ctx s (.w shape pos) →
      HasTypeLe env (ctx.push (.w shape pos)) m (.sort lm) →
      HasTypeLe env
        (((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
          (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))))
        st (subst (lift m 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) →
      HasTypeLe env ctx (.elimW m st s) (subst m s)
  | wf {ctx : Ctx} {l : Level} {shape arity : Expr} :
      l ≤ 2 →
      HasTypeLe env ctx shape (.sort l) →
      HasTypeLe env (ctx.push shape) arity .nat →
      HasTypeLe env ctx (.wf l shape arity) (.sort l)
  | supf {ctx : Ctx} {l : Level} {shape arity a cs : Expr} :
      l ≤ 2 →
      HasTypeLe env ctx shape (.sort l) →
      HasTypeLe env (ctx.push shape) arity .nat →
      HasTypeLe env ctx a shape →
      HasTypeLe env ctx cs (mkVec l (.wf l shape arity) (subst arity a)) →
      HasTypeLe env ctx (.supf l shape arity a cs) (.wf l shape arity)
  | elimWf {ctx : Ctx} {l : Level} {m st s shape arity : Expr} {lm : Level} :
      l ≤ 2 → lm ≤ 3 →
      HasTypeLe env (ctx.push shape) arity .nat →
      HasTypeLe env ctx s (.wf l shape arity) →
      HasTypeLe env (ctx.push (.wf l shape arity)) m (.sort lm) →
      HasTypeLe env
        (((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
          (.pi (mkFin (lift arity 1 0))
            (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))))
        st (subst (lift m 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) →
      HasTypeLe env ctx (.elimWf m st s) (subst m s)

  -- Typed conversion rule
  | conv {ctx : Ctx} {e t1 t2 : Expr} :
      HasTypeLe env ctx e t1 →
      DefEqTyLe env ctx t1 t2 →
      HasTypeLe env ctx e t2

/-- Bounded-universe type conversion (`sort 3` serves as the enclosing top sort). -/
inductive DefEqTyLe (env : Env) : Ctx → Expr → Expr → Prop where
  | ofSort {ctx : Ctx} {l : Level} {a b : Expr} :
      l ≤ 3 → DefEqLe env ctx (.sort l) a b → DefEqTyLe env ctx a b
  | topSort {ctx : Ctx} :
      CtxWFLe env ctx → DefEqTyLe env ctx (.sort 3) (.sort 3)
  | topPi {ctx : Ctx} {l1 : Level} {d1 d2 c1 c2 : Expr} :
      l1 ≤ 3 →
      DefEqLe env ctx (.sort l1) d1 d2 →
      DefEqTyLe env (ctx.push d1) c1 c2 →
      DefEqTyLe env (ctx.push d2) c2 c2 →
      DefEqTyLe env ctx (.pi d1 c1) (.pi d2 c2)
  | symm {ctx : Ctx} {a b : Expr} :
      DefEqTyLe env ctx a b → DefEqTyLe env ctx b a
  | trans {ctx : Ctx} {a b c : Expr} :
      DefEqTyLe env ctx a b → DefEqTyLe env ctx b c → DefEqTyLe env ctx a c

/-- Bounded-universe typed term conversion mirroring all rules of `Declarative.DefEq`. -/
inductive DefEqLe (env : Env) : Ctx → Expr → Expr → Expr → Prop where
  | refl {ctx : Ctx} {a ty : Expr} : HasTypeLe env ctx a ty → DefEqLe env ctx ty a a
  | symm {ctx : Ctx} {ty a b : Expr} : DefEqLe env ctx ty a b → DefEqLe env ctx ty b a
  | trans {ctx : Ctx} {ty a b c : Expr} :
      DefEqLe env ctx ty a b → DefEqLe env ctx ty b c → DefEqLe env ctx ty a c
  | conv {ctx : Ctx} {t1 t2 a b : Expr} :
      DefEqLe env ctx t1 a b → DefEqTyLe env ctx t1 t2 → DefEqLe env ctx t2 a b

  -- Typed δ, β, ι, and `natLit` computation rules
  | delta {ctx : Ctx} {id : UInt32} {d : Decl} {body : Expr} :
      CtxWFLe env ctx →
      env.get id = some d →
      d.body = some body →
      HasTypeLe env #[] body d.ty →
      DefEqLe env ctx d.ty (.const id) body
  | betaApp {ctx : Ctx} {dom body arg cod : Expr} {l1 : Level} :
      l1 ≤ 3 →
      HasTypeLe env ctx dom (.sort l1) →
      HasTypeLe env (ctx.push dom) body cod →
      HasTypeLe env ctx arg dom →
      DefEqLe env ctx (subst cod arg) (.app (.lam dom body) arg) (subst body arg)
  | betaFst {ctx : Ctx} {aT bT a b : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      HasTypeLe env ctx aT (.sort l1) →
      HasTypeLe env (ctx.push aT) bT (.sort l2) →
      HasTypeLe env ctx a aT →
      HasTypeLe env ctx b (subst bT a) →
      DefEqLe env ctx aT (.fst (.pair aT bT a b)) a
  | betaSnd {ctx : Ctx} {aT bT a b : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      HasTypeLe env ctx aT (.sort l1) →
      HasTypeLe env (ctx.push aT) bT (.sort l2) →
      HasTypeLe env ctx a aT →
      HasTypeLe env ctx b (subst bT a) →
      DefEqLe env ctx (subst bT a) (.snd (.pair aT bT a b)) b
  | natLitZero {ctx : Ctx} :
      CtxWFLe env ctx → DefEqLe env ctx .nat (.natLit 0) .zero
  | natLitSucc {ctx : Ctx} {n : UInt64} (hn : n ≠ 0) :
      CtxWFLe env ctx →
      DefEqLe env ctx .nat (.natLit n) (.succ (if n == 1 then .zero else .natLit (n - 1)))
  | iotaNatZero {ctx : Ctx} {m b st : Expr} {lm : Level} :
      lm ≤ 3 →
      HasTypeLe env (ctx.push .nat) m (.sort lm) →
      HasTypeLe env ctx b (subst m .zero) →
      HasTypeLe env ((ctx.push .nat).push m) st (subst (lift m 2 1) (.succ (.var 1))) →
      DefEqLe env ctx (subst m .zero) (.elimNat m b st .zero) b
  | iotaNatLitZero {ctx : Ctx} {m b st : Expr} {lm : Level} :
      lm ≤ 3 →
      HasTypeLe env (ctx.push .nat) m (.sort lm) →
      HasTypeLe env ctx b (subst m .zero) →
      HasTypeLe env ((ctx.push .nat).push m) st (subst (lift m 2 1) (.succ (.var 1))) →
      DefEqLe env ctx (subst m (.natLit 0)) (.elimNat m b st (.natLit 0)) b
  | iotaNatLitSucc {ctx : Ctx} {m b st : Expr} {lm : Level} {n : UInt64} (hn : n ≠ 0) :
      lm ≤ 3 →
      HasTypeLe env (ctx.push .nat) m (.sort lm) →
      HasTypeLe env ctx b (subst m .zero) →
      HasTypeLe env ((ctx.push .nat).push m) st (subst (lift m 2 1) (.succ (.var 1))) →
      DefEqLe env ctx (subst m (.natLit n))
        (.elimNat m b st (.natLit n))
        (let k := if n == 1 then .zero else .natLit (n - 1)
         subst2 st k (.elimNat m b st k))
  | iotaNatSucc {ctx : Ctx} {m b st k : Expr} {lm : Level} :
      lm ≤ 3 →
      HasTypeLe env (ctx.push .nat) m (.sort lm) →
      HasTypeLe env ctx b (subst m .zero) →
      HasTypeLe env ((ctx.push .nat).push m) st (subst (lift m 2 1) (.succ (.var 1))) →
      HasTypeLe env ctx k .nat →
      DefEqLe env ctx (subst m (.succ k))
        (.elimNat m b st (.succ k))
        (subst2 st k (.elimNat m b st k))
  | iotaCaseInl {ctx : Ctx} {m cl cr lTy rTy a : Expr} {l1 l2 lm : Level} :
      l1 ≤ 3 → l2 ≤ 3 → lm ≤ 3 →
      HasTypeLe env ctx lTy (.sort l1) →
      HasTypeLe env ctx rTy (.sort l2) →
      HasTypeLe env ctx a lTy →
      HasTypeLe env (ctx.push (.sum lTy rTy)) m (.sort lm) →
      HasTypeLe env (ctx.push lTy) cl (subst (lift m 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) →
      HasTypeLe env (ctx.push rTy) cr (subst (lift m 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) →
      DefEqLe env ctx (subst m (.inl lTy rTy a)) (.case m cl cr (.inl lTy rTy a)) (subst cl a)
  | iotaCaseInr {ctx : Ctx} {m cl cr lTy rTy b : Expr} {l1 l2 lm : Level} :
      l1 ≤ 3 → l2 ≤ 3 → lm ≤ 3 →
      HasTypeLe env ctx lTy (.sort l1) →
      HasTypeLe env ctx rTy (.sort l2) →
      HasTypeLe env ctx b rTy →
      HasTypeLe env (ctx.push (.sum lTy rTy)) m (.sort lm) →
      HasTypeLe env (ctx.push lTy) cl (subst (lift m 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) →
      HasTypeLe env (ctx.push rTy) cr (subst (lift m 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) →
      DefEqLe env ctx (subst m (.inr lTy rTy b)) (.case m cl cr (.inr lTy rTy b)) (subst cr b)
  | iotaJ {ctx : Ctx} {m b aTy a : Expr} {l lm : Level} :
      l ≤ 3 → lm ≤ 3 →
      HasTypeLe env ctx aTy (.sort l) →
      HasTypeLe env ctx a aTy →
      HasTypeLe env ((ctx.push aTy).push (.id (lift aTy 1 0) (lift a 1 0) (.var 0))) m (.sort lm) →
      HasTypeLe env ctx b (subst2 m a (.refl aTy a)) →
      DefEqLe env ctx (subst2 m a (.refl aTy a)) (.j m b (.refl aTy a)) b
  | iotaUnsquashEmpty {ctx : Ctx} {a : Expr} {l : Level} :
      l ≤ 3 →
      HasTypeLe env ctx a (.empty l) →
      DefEqLe env ctx (.empty l) (.unsquashEmpty (.mkSquash (.empty l) a)) a
  | iotaW {ctx : Ctx} {m st shape pos a f : Expr} {l1 l2 lm : Level} :
      l1 ≤ 3 → l2 ≤ 3 → lm ≤ 3 →
      HasTypeLe env ctx shape (.sort l1) →
      HasTypeLe env (ctx.push shape) pos (.sort l2) →
      HasTypeLe env ctx a shape →
      HasTypeLe env ctx f (.pi (subst pos a) (lift (.w shape pos) 1 0)) →
      HasTypeLe env (ctx.push (.w shape pos)) m (.sort lm) →
      HasTypeLe env
        (((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
          (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))))
        st (subst (lift m 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) →
      DefEqLe env ctx (subst m (.sup shape pos a f))
        (.elimW m st (.sup shape pos a f))
        (let dom := subst pos a
         let ih := .lam dom (.elimW (lift m 1 1) (lift st 1 3) (.app (lift f 1 0) (.var 0)))
         subst3 st a f ih)
  | iotaWf {ctx : Ctx} {l : Level} {m st shape arity a cs : Expr} {lm : Level} :
      l ≤ 2 → lm ≤ 3 →
      HasTypeLe env ctx shape (.sort l) →
      HasTypeLe env (ctx.push shape) arity .nat →
      HasTypeLe env ctx a shape →
      HasTypeLe env ctx cs (mkVec l (.wf l shape arity) (subst arity a)) →
      HasTypeLe env (ctx.push (.wf l shape arity)) m (.sort lm) →
      HasTypeLe env
        (((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
          (.pi (mkFin (lift arity 1 0))
            (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))))
        st (subst (lift m 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) →
      DefEqLe env ctx (subst m (.supf l shape arity a cs))
        (.elimWf m st (.supf l shape arity a cs))
        (let wfTy := .wf l shape arity
         let nA := subst arity a
         let child := mkNth l (lift wfTy 1 0) (lift nA 1 0) (lift cs 1 0) (.var 0)
         let ih := .lam (mkFin nA) (.elimWf (lift m 1 1) (lift st 1 3) child)
         subst3 st a cs ih)

  -- Typed η and proof-irrelevance rules
  | unitEta {ctx : Ctx} {a b : Expr} {l : Level} :
      l ≤ 3 → HasTypeLe env ctx a (.unit l) → HasTypeLe env ctx b (.unit l) →
      DefEqLe env ctx (.unit l) a b
  | sEqIrr {ctx : Ctx} {a b ty x y : Expr} :
      HasTypeLe env ctx a (.sEq ty x y) → HasTypeLe env ctx b (.sEq ty x y) →
      DefEqLe env ctx (.sEq ty x y) a b
  | sEmptyIrr {ctx : Ctx} {a b : Expr} {l : Level} :
      l ≤ 3 → HasTypeLe env ctx a (.sEmpty l) → HasTypeLe env ctx b (.sEmpty l) →
      DefEqLe env ctx (.sEmpty l) a b
  | squashIrr {ctx : Ctx} {a b ty : Expr} :
      HasTypeLe env ctx a (.squash ty) → HasTypeLe env ctx b (.squash ty) →
      DefEqLe env ctx (.squash ty) a b
  | piEta {ctx : Ctx} {f g dom cod : Expr} {l1 : Level} :
      l1 ≤ 3 →
      HasTypeLe env ctx dom (.sort l1) →
      HasTypeLe env ctx f (.pi dom cod) →
      HasTypeLe env ctx g (.pi dom cod) →
      DefEqLe env (ctx.push dom) cod (.app (lift f 1 0) (.var 0)) (.app (lift g 1 0) (.var 0)) →
      DefEqLe env ctx (.pi dom cod) f g
  | sigmaEta {ctx : Ctx} {p q fstTy sndTy : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      HasTypeLe env ctx fstTy (.sort l1) →
      HasTypeLe env (ctx.push fstTy) sndTy (.sort l2) →
      HasTypeLe env ctx p (.sigma fstTy sndTy) →
      HasTypeLe env ctx q (.sigma fstTy sndTy) →
      DefEqLe env ctx fstTy (.fst p) (.fst q) →
      DefEqLe env ctx (subst sndTy (.fst p)) (.snd p) (.snd q) →
      DefEqLe env ctx (.sigma fstTy sndTy) p q

  -- Typed structural congruences (type formers)
  | congPi {ctx : Ctx} {d1 d2 c1 c2 : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      DefEqLe env ctx (.sort l1) d1 d2 →
      DefEqLe env (ctx.push d1) (.sort l2) c1 c2 →
      HasTypeLe env (ctx.push d2) c2 (.sort l2) →
      DefEqLe env ctx (.sort (max l1 l2)) (.pi d1 c1) (.pi d2 c2)
  | congSigma {ctx : Ctx} {d1 d2 c1 c2 : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      DefEqLe env ctx (.sort l1) d1 d2 →
      DefEqLe env (ctx.push d1) (.sort l2) c1 c2 →
      HasTypeLe env (ctx.push d2) c2 (.sort l2) →
      DefEqLe env ctx (.sort (max l1 l2)) (.sigma d1 c1) (.sigma d2 c2)
  | congW {ctx : Ctx} {d1 d2 c1 c2 : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      DefEqLe env ctx (.sort l1) d1 d2 →
      DefEqLe env (ctx.push d1) (.sort l2) c1 c2 →
      HasTypeLe env (ctx.push d2) c2 (.sort l2) →
      DefEqLe env ctx (.sort (max l1 l2)) (.w d1 c1) (.w d2 c2)
  | congSum {ctx : Ctx} {a1 a2 b1 b2 : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      DefEqLe env ctx (.sort l1) a1 a2 →
      DefEqLe env ctx (.sort l2) b1 b2 →
      DefEqLe env ctx (.sort (max l1 l2)) (.sum a1 b1) (.sum a2 b2)
  | congId {ctx : Ctx} {t1 t2 l1 l2 r1 r2 : Expr} {lv : Level} :
      lv ≤ 3 →
      DefEqLe env ctx (.sort lv) t1 t2 →
      DefEqLe env ctx t1 l1 l2 →
      DefEqLe env ctx t1 r1 r2 →
      DefEqLe env ctx (.sort lv) (.id t1 l1 r1) (.id t2 l2 r2)
  | congSEq {ctx : Ctx} {t1 t2 l1 l2 r1 r2 : Expr} {lv : Level} :
      lv ≤ 3 →
      DefEqLe env ctx (.sort lv) t1 t2 →
      DefEqLe env ctx t1 l1 l2 →
      DefEqLe env ctx t1 r1 r2 →
      DefEqLe env ctx (.sort lv) (.sEq t1 l1 r1) (.sEq t2 l2 r2)
  | congSquash {ctx : Ctx} {t1 t2 : Expr} {lv : Level} :
      lv ≤ 3 →
      DefEqLe env ctx (.sort lv) t1 t2 →
      DefEqLe env ctx (.sort lv) (.squash t1) (.squash t2)
  | congWf {ctx : Ctx} {l : Level} {s1 s2 n1 n2 : Expr} :
      l ≤ 2 →
      DefEqLe env ctx (.sort l) s1 s2 →
      DefEqLe env (ctx.push s1) .nat n1 n2 →
      HasTypeLe env (ctx.push s2) n2 .nat →
      DefEqLe env ctx (.sort l) (.wf l s1 n1) (.wf l s2 n2)

  -- Typed structural congruences (terms & eliminators)
  | congApp {ctx : Ctx} {f1 f2 a1 a2 dom cod : Expr} :
      DefEqLe env ctx (.pi dom cod) f1 f2 →
      DefEqLe env ctx dom a1 a2 →
      DefEqTyLe env ctx (subst cod a2) (subst cod a1) →
      DefEqLe env ctx (subst cod a1) (.app f1 a1) (.app f2 a2)
  | congFst {ctx : Ctx} {p1 p2 aT bT : Expr} :
      DefEqLe env ctx (.sigma aT bT) p1 p2 →
      DefEqLe env ctx aT (.fst p1) (.fst p2)
  | congSnd {ctx : Ctx} {p1 p2 aT bT : Expr} :
      DefEqLe env ctx (.sigma aT bT) p1 p2 →
      DefEqTyLe env ctx (subst bT (.fst p2)) (subst bT (.fst p1)) →
      DefEqLe env ctx (subst bT (.fst p1)) (.snd p1) (.snd p2)
  | congSucc {ctx : Ctx} {x y : Expr} :
      DefEqLe env ctx .nat x y →
      DefEqLe env ctx .nat (.succ x) (.succ y)
  | congInl {ctx : Ctx} {lTy rTy a1 b1 x1 a2 b2 x2 : Expr} :
      DefEqLe env ctx lTy x1 x2 →
      HasTypeLe env ctx (.inl a1 b1 x1) (.sum lTy rTy) →
      HasTypeLe env ctx (.inl a2 b2 x2) (.sum lTy rTy) →
      DefEqLe env ctx (.sum lTy rTy) (.inl a1 b1 x1) (.inl a2 b2 x2)
  | congInr {ctx : Ctx} {lTy rTy a1 b1 y1 a2 b2 y2 : Expr} :
      DefEqLe env ctx rTy y1 y2 →
      HasTypeLe env ctx (.inr a1 b1 y1) (.sum lTy rTy) →
      HasTypeLe env ctx (.inr a2 b2 y2) (.sum lTy rTy) →
      DefEqLe env ctx (.sum lTy rTy) (.inr a1 b1 y1) (.inr a2 b2 y2)
  | congRefl {ctx : Ctx} {elemTy lhs rhs t1 x1 t2 x2 : Expr} :
      DefEqLe env ctx elemTy x1 x2 →
      HasTypeLe env ctx (.refl t1 x1) (.id elemTy lhs rhs) →
      HasTypeLe env ctx (.refl t2 x2) (.id elemTy lhs rhs) →
      DefEqLe env ctx (.id elemTy lhs rhs) (.refl t1 x1) (.refl t2 x2)
  | congSup {ctx : Ctx} {shape pos s1 p1 a1 f1 s2 p2 a2 f2 : Expr} :
      DefEqLe env ctx shape a1 a2 →
      DefEqLe env ctx (.pi (subst pos a1) (lift (.w shape pos) 1 0)) f1 f2 →
      HasTypeLe env ctx (.sup s1 p1 a1 f1) (.w shape pos) →
      HasTypeLe env ctx (.sup s2 p2 a2 f2) (.w shape pos) →
      DefEqLe env ctx (.w shape pos) (.sup s1 p1 a1 f1) (.sup s2 p2 a2 f2)
  | congSupf {ctx : Ctx} {l : Level} {shape arity s1 n1 a1 cs1 s2 n2 a2 cs2 : Expr} :
      l ≤ 2 →
      DefEqLe env ctx shape a1 a2 →
      DefEqLe env ctx (mkVec l (.wf l shape arity) (subst arity a1)) cs1 cs2 →
      HasTypeLe env ctx (.supf l s1 n1 a1 cs1) (.wf l shape arity) →
      HasTypeLe env ctx (.supf l s2 n2 a2 cs2) (.wf l shape arity) →
      DefEqLe env ctx (.wf l shape arity) (.supf l s1 n1 a1 cs1) (.supf l s2 n2 a2 cs2)
  | congElimEmpty {ctx : Ctx} {m1 m2 s1 s2 : Expr} {ls lm : Level} :
      ls ≤ 3 → lm ≤ 3 →
      DefEqLe env ctx (.empty ls) s1 s2 →
      DefEqLe env (ctx.push (.empty ls)) (.sort lm) m1 m2 →
      DefEqTyLe env ctx (subst m2 s2) (subst m1 s1) →
      DefEqLe env ctx (subst m1 s1) (.elimEmpty m1 s1) (.elimEmpty m2 s2)
  | congElimSEmpty {ctx : Ctx} {m1 m2 s1 s2 : Expr} {ls lm : Level} :
      ls ≤ 3 → lm ≤ 3 →
      HasTypeLe env ctx s1 (.sEmpty ls) →
      HasTypeLe env ctx s2 (.sEmpty ls) →
      DefEqLe env (ctx.push (.sEmpty ls)) (.sort lm) m1 m2 →
      DefEqTyLe env ctx (subst m2 s2) (subst m1 s1) →
      DefEqLe env ctx (subst m1 s1) (.elimSEmpty m1 s1) (.elimSEmpty m2 s2)
  | congUnsquashEmpty {ctx : Ctx} {s1 s2 : Expr} {l : Level} :
      l ≤ 3 →
      HasTypeLe env ctx s1 (.squash (.empty l)) →
      HasTypeLe env ctx s2 (.squash (.empty l)) →
      DefEqLe env ctx (.empty l) (.unsquashEmpty s1) (.unsquashEmpty s2)
  | congCase {ctx : Ctx} {m1 cl1 cr1 s1 m2 cl2 cr2 s2 lTy rTy : Expr} {l1 l2 lm : Level} :
      l1 ≤ 3 → l2 ≤ 3 → lm ≤ 3 →
      HasTypeLe env ctx lTy (.sort l1) →
      HasTypeLe env ctx rTy (.sort l2) →
      DefEqLe env ctx (.sum lTy rTy) s1 s2 →
      DefEqLe env (ctx.push (.sum lTy rTy)) (.sort lm) m1 m2 →
      DefEqLe env (ctx.push lTy)
        (subst (lift m1 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) cl1 cl2 →
      DefEqLe env (ctx.push rTy)
        (subst (lift m1 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) cr1 cr2 →
      HasTypeLe env ctx (.case m2 cl2 cr2 s2) (subst m1 s1) →
      DefEqLe env ctx (subst m1 s1) (.case m1 cl1 cr1 s1) (.case m2 cl2 cr2 s2)
  | congElimNat {ctx : Ctx} {m1 b1 st1 s1 m2 b2 st2 s2 : Expr} {lm : Level} :
      lm ≤ 3 →
      DefEqLe env ctx .nat s1 s2 →
      DefEqLe env (ctx.push .nat) (.sort lm) m1 m2 →
      DefEqLe env ctx (subst m1 .zero) b1 b2 →
      DefEqLe env ((ctx.push .nat).push m1) (subst (lift m1 2 1) (.succ (.var 1))) st1 st2 →
      HasTypeLe env ctx (.elimNat m2 b2 st2 s2) (subst m1 s1) →
      DefEqLe env ctx (subst m1 s1) (.elimNat m1 b1 st1 s1) (.elimNat m2 b2 st2 s2)
  | congJ {ctx : Ctx} {m1 c1 eq1 m2 c2 eq2 aTy lhs rhs : Expr} {la lm : Level} :
      la ≤ 3 → lm ≤ 3 →
      HasTypeLe env ctx aTy (.sort la) →
      HasTypeLe env ctx lhs aTy →
      DefEqLe env ctx (.id aTy lhs rhs) eq1 eq2 →
      DefEqLe env ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)))
        (.sort lm) m1 m2 →
      DefEqLe env ctx (subst2 m1 lhs (.refl aTy lhs)) c1 c2 →
      HasTypeLe env ctx (.j m2 c2 eq2) (subst2 m1 rhs eq1) →
      DefEqLe env ctx (subst2 m1 rhs eq1) (.j m1 c1 eq1) (.j m2 c2 eq2)
  | congElimW {ctx : Ctx} {m1 st1 s1 m2 st2 s2 shape pos : Expr} {l1 l2 lm : Level} :
      l1 ≤ 3 → l2 ≤ 3 → lm ≤ 3 →
      HasTypeLe env ctx shape (.sort l1) →
      HasTypeLe env (ctx.push shape) pos (.sort l2) →
      DefEqLe env ctx (.w shape pos) s1 s2 →
      DefEqLe env (ctx.push (.w shape pos)) (.sort lm) m1 m2 →
      DefEqLe env
        (((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
          (.pi (lift pos 1 0) (subst (lift m1 3 1) (.app (.var 1) (.var 0)))))
        (subst (lift m1 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1)))
        st1 st2 →
      HasTypeLe env ctx (.elimW m2 st2 s2) (subst m1 s1) →
      DefEqLe env ctx (subst m1 s1) (.elimW m1 st1 s1) (.elimW m2 st2 s2)
  | congElimWf {ctx : Ctx} {l : Level} {m1 st1 s1 m2 st2 s2 shape arity : Expr} {lm : Level} :
      l ≤ 2 → lm ≤ 3 →
      HasTypeLe env ctx shape (.sort l) →
      HasTypeLe env (ctx.push shape) arity .nat →
      DefEqLe env ctx (.wf l shape arity) s1 s2 →
      DefEqLe env (ctx.push (.wf l shape arity)) (.sort lm) m1 m2 →
      DefEqLe env
        (((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
          (.pi (mkFin (lift arity 1 0))
            (subst (lift m1 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))))
        (subst (lift m1 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1)))
        st1 st2 →
      HasTypeLe env ctx (.elimWf m2 st2 s2) (subst m1 s1) →
      DefEqLe env ctx (subst m1 s1) (.elimWf m1 st1 s1) (.elimWf m2 st2 s2)

end

-- ---- Faithful embedding of the bounded-universe fragment into `Declarative.lean` ----

mutual

theorem ctxWFLe_to_ctxWF {env : Env} {ctx : Ctx} (h : CtxWFLe env ctx) : CtxWF env ctx :=
  match h with
  | .nil => .nil
  | .cons _ h1 h2 => .cons (ctxWFLe_to_ctxWF h1) (hasTypeLe_to_hasType h2)

theorem hasTypeLe_to_hasType {env : Env} {ctx : Ctx} {e ty : Expr}
    (h : HasTypeLe env ctx e ty) : HasType env ctx e ty :=
  match h with
  | .var hwf hl => .var (ctxWFLe_to_ctxWF hwf) hl
  | .const hwf hg => .const (ctxWFLe_to_ctxWF hwf) hg
  | .sort hwf hl => .sort (ctxWFLe_to_ctxWF hwf) (level_ne_max_of_le2 hl)
  | .pi _ _ h1 h2 => .pi (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
  | .lam _ h1 h2 => .lam (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
  | .app h1 h2 => .app (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
  | .sigma _ _ h1 h2 => .sigma (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
  | .pair _ _ h1 h2 h3 h4 =>
      .pair (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
        (hasTypeLe_to_hasType h3) (hasTypeLe_to_hasType h4)
  | .fst h1 => .fst (hasTypeLe_to_hasType h1)
  | .snd h1 => .snd (hasTypeLe_to_hasType h1)
  | .unit _ hwf => .unit (ctxWFLe_to_ctxWF hwf)
  | .triv _ hwf => .triv (ctxWFLe_to_ctxWF hwf)
  | .empty _ hwf => .empty (ctxWFLe_to_ctxWF hwf)
  | .elimEmpty _ _ h1 h2 => .elimEmpty (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
  | .sum _ _ h1 h2 => .sum (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
  | .inl _ _ h1 h2 h3 =>
      .inl (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2) (hasTypeLe_to_hasType h3)
  | .inr _ _ h1 h2 h3 =>
      .inr (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2) (hasTypeLe_to_hasType h3)
  | .case _ h1 h2 h3 h4 =>
      .case (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
        (hasTypeLe_to_hasType h3) (hasTypeLe_to_hasType h4)
  | .nat hwf => .nat (ctxWFLe_to_ctxWF hwf)
  | .zero hwf => .zero (ctxWFLe_to_ctxWF hwf)
  | .natLit hwf => .natLit (ctxWFLe_to_ctxWF hwf)
  | .succ h1 => .succ (hasTypeLe_to_hasType h1)
  | .elimNat _ h1 h2 h3 h4 =>
      .elimNat (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
        (hasTypeLe_to_hasType h3) (hasTypeLe_to_hasType h4)
  | .id _ h1 h2 h3 =>
      .id (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2) (hasTypeLe_to_hasType h3)
  | .refl _ h1 h2 => .refl (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
  | .j _ h1 h2 h3 =>
      .j (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2) (hasTypeLe_to_hasType h3)
  | .sEq _ h1 h2 h3 =>
      .sEq (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2) (hasTypeLe_to_hasType h3)
  | .sRefl _ h1 h2 => .sRefl (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
  | .sEmpty _ hwf => .sEmpty (ctxWFLe_to_ctxWF hwf)
  | .elimSEmpty _ _ h1 h2 => .elimSEmpty (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
  | .squash _ h1 => .squash (hasTypeLe_to_hasType h1)
  | .mkSquash _ h1 h2 => .mkSquash (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
  | .elimSquash _ h1 h2 h3 =>
      .elimSquash (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2) (hasTypeLe_to_hasType h3)
  | .unsquashEmpty _ h1 => .unsquashEmpty (hasTypeLe_to_hasType h1)
  | .w _ _ h1 h2 => .w (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
  | .sup _ _ h1 h2 h3 h4 =>
      .sup (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
        (hasTypeLe_to_hasType h3) (hasTypeLe_to_hasType h4)
  | .elimW _ h1 h2 h3 =>
      .elimW (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2) (hasTypeLe_to_hasType h3)
  | .wf hl h1 h2 =>
      .wf (level_ne_max_of_le2 hl) (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
  | .supf hl h1 h2 h3 h4 =>
      .supf (level_ne_max_of_le2 hl) (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
        (hasTypeLe_to_hasType h3) (hasTypeLe_to_hasType h4)
  | .elimWf _ _ _ h1 h2 h3 =>
      .elimWf (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2) (hasTypeLe_to_hasType h3)
  | .conv h1 h2 => .conv (hasTypeLe_to_hasType h1) (defEqTyLe_to_defEqTy h2)

theorem defEqTyLe_to_defEqTy {env : Env} {ctx : Ctx} {a b : Expr}
    (h : DefEqTyLe env ctx a b) : DefEqTy env ctx a b :=
  match h with
  | .ofSort _ h1 => .ofSort (defEqLe_to_defEq h1)
  | .topSort hwf => .ofSort (.refl (.sort (ctxWFLe_to_ctxWF hwf) (by decide)))
  | .topPi _ h1 h2 h3 =>
      .topPi (defEqLe_to_defEq h1) (defEqTyLe_to_defEqTy h2) (defEqTyLe_to_defEqTy h3)
  | .symm h1 => .symm (defEqTyLe_to_defEqTy h1)
  | .trans h1 h2 => .trans (defEqTyLe_to_defEqTy h1) (defEqTyLe_to_defEqTy h2)

theorem defEqLe_to_defEq {env : Env} {ctx : Ctx} {ty a b : Expr}
    (h : DefEqLe env ctx ty a b) : DefEq env ctx ty a b :=
  match h with
  | .refl h1 => .refl (hasTypeLe_to_hasType h1)
  | .symm h1 => .symm (defEqLe_to_defEq h1)
  | .trans h1 h2 => .trans (defEqLe_to_defEq h1) (defEqLe_to_defEq h2)
  | .conv h1 h2 => .conv (defEqLe_to_defEq h1) (defEqTyLe_to_defEqTy h2)
  | .delta hwf hg hb h1 => .delta (ctxWFLe_to_ctxWF hwf) hg hb (hasTypeLe_to_hasType h1)
  | .betaApp _ h1 h2 h3 =>
      .betaApp (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2) (hasTypeLe_to_hasType h3)
  | .betaFst _ _ h1 h2 h3 h4 =>
      .betaFst (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
        (hasTypeLe_to_hasType h3) (hasTypeLe_to_hasType h4)
  | .betaSnd _ _ h1 h2 h3 h4 =>
      .betaSnd (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
        (hasTypeLe_to_hasType h3) (hasTypeLe_to_hasType h4)
  | .natLitZero hwf => .natLitZero (ctxWFLe_to_ctxWF hwf)
  | .natLitSucc hn hwf => .natLitSucc hn (ctxWFLe_to_ctxWF hwf)
  | .iotaNatZero _ h1 h2 h3 =>
      .iotaNatZero (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2) (hasTypeLe_to_hasType h3)
  | .iotaNatLitZero _ h1 h2 h3 =>
      .iotaNatLitZero (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2) (hasTypeLe_to_hasType h3)
  | .iotaNatLitSucc hn _ h1 h2 h3 =>
      .iotaNatLitSucc hn (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2) (hasTypeLe_to_hasType h3)
  | .iotaNatSucc _ h1 h2 h3 h4 =>
      .iotaNatSucc (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
        (hasTypeLe_to_hasType h3) (hasTypeLe_to_hasType h4)
  | .iotaCaseInl _ _ _ h1 h2 h3 h4 h5 h6 =>
      .iotaCaseInl (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2) (hasTypeLe_to_hasType h3)
        (hasTypeLe_to_hasType h4) (hasTypeLe_to_hasType h5) (hasTypeLe_to_hasType h6)
  | .iotaCaseInr _ _ _ h1 h2 h3 h4 h5 h6 =>
      .iotaCaseInr (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2) (hasTypeLe_to_hasType h3)
        (hasTypeLe_to_hasType h4) (hasTypeLe_to_hasType h5) (hasTypeLe_to_hasType h6)
  | .iotaJ _ _ h1 h2 h3 h4 =>
      .iotaJ (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
        (hasTypeLe_to_hasType h3) (hasTypeLe_to_hasType h4)
  | .iotaUnsquashEmpty _ h1 => .iotaUnsquashEmpty (hasTypeLe_to_hasType h1)
  | .iotaW _ _ _ h1 h2 h3 h4 h5 h6 =>
      .iotaW (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2) (hasTypeLe_to_hasType h3)
        (hasTypeLe_to_hasType h4) (hasTypeLe_to_hasType h5) (hasTypeLe_to_hasType h6)
  | .iotaWf hl _ h1 h2 h3 h4 h5 h6 =>
      .iotaWf (level_ne_max_of_le2 hl) (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
        (hasTypeLe_to_hasType h3) (hasTypeLe_to_hasType h4)
        (hasTypeLe_to_hasType h5) (hasTypeLe_to_hasType h6)
  | .unitEta _ h1 h2 => .unitEta (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
  | .sEqIrr h1 h2 => .sEqIrr (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
  | .sEmptyIrr _ h1 h2 => .sEmptyIrr (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
  | .squashIrr h1 h2 => .squashIrr (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
  | .piEta _ h1 h2 h3 h4 =>
      .piEta (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
        (hasTypeLe_to_hasType h3) (defEqLe_to_defEq h4)
  | .sigmaEta _ _ h1 h2 h3 h4 h5 h6 =>
      .sigmaEta (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
        (hasTypeLe_to_hasType h3) (hasTypeLe_to_hasType h4)
        (defEqLe_to_defEq h5) (defEqLe_to_defEq h6)
  | .congPi _ _ h1 h2 h3 =>
      .congPi (defEqLe_to_defEq h1) (defEqLe_to_defEq h2) (hasTypeLe_to_hasType h3)
  | .congSigma _ _ h1 h2 h3 =>
      .congSigma (defEqLe_to_defEq h1) (defEqLe_to_defEq h2) (hasTypeLe_to_hasType h3)
  | .congW _ _ h1 h2 h3 =>
      .congW (defEqLe_to_defEq h1) (defEqLe_to_defEq h2) (hasTypeLe_to_hasType h3)
  | .congSum _ _ h1 h2 => .congSum (defEqLe_to_defEq h1) (defEqLe_to_defEq h2)
  | .congId _ h1 h2 h3 =>
      .congId (defEqLe_to_defEq h1) (defEqLe_to_defEq h2) (defEqLe_to_defEq h3)
  | .congSEq _ h1 h2 h3 =>
      .congSEq (defEqLe_to_defEq h1) (defEqLe_to_defEq h2) (defEqLe_to_defEq h3)
  | .congSquash _ h1 => .congSquash (defEqLe_to_defEq h1)
  | .congWf hl h1 h2 h3 =>
      .congWf (level_ne_max_of_le2 hl) (defEqLe_to_defEq h1)
        (defEqLe_to_defEq h2) (hasTypeLe_to_hasType h3)
  | .congApp h1 h2 h3 =>
      .congApp (defEqLe_to_defEq h1) (defEqLe_to_defEq h2) (defEqTyLe_to_defEqTy h3)
  | .congFst h1 => .congFst (defEqLe_to_defEq h1)
  | .congSnd h1 h2 => .congSnd (defEqLe_to_defEq h1) (defEqTyLe_to_defEqTy h2)
  | .congSucc h1 => .congSucc (defEqLe_to_defEq h1)
  | .congInl h1 h2 h3 =>
      .congInl (defEqLe_to_defEq h1) (hasTypeLe_to_hasType h2) (hasTypeLe_to_hasType h3)
  | .congInr h1 h2 h3 =>
      .congInr (defEqLe_to_defEq h1) (hasTypeLe_to_hasType h2) (hasTypeLe_to_hasType h3)
  | .congRefl h1 h2 h3 =>
      .congRefl (defEqLe_to_defEq h1) (hasTypeLe_to_hasType h2) (hasTypeLe_to_hasType h3)
  | .congSup h1 h2 h3 h4 =>
      .congSup (defEqLe_to_defEq h1) (defEqLe_to_defEq h2)
        (hasTypeLe_to_hasType h3) (hasTypeLe_to_hasType h4)
  | .congSupf _ h1 h2 h3 h4 =>
      .congSupf (defEqLe_to_defEq h1) (defEqLe_to_defEq h2)
        (hasTypeLe_to_hasType h3) (hasTypeLe_to_hasType h4)
  | .congElimEmpty _ _ h1 h2 h3 =>
      .congElimEmpty (defEqLe_to_defEq h1) (defEqLe_to_defEq h2) (defEqTyLe_to_defEqTy h3)
  | .congElimSEmpty _ _ h1 h2 h3 h4 =>
      .congElimSEmpty (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
        (defEqLe_to_defEq h3) (defEqTyLe_to_defEqTy h4)
  | .congUnsquashEmpty _ h1 h2 =>
      .congUnsquashEmpty (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
  | .congCase _ _ _ h1 h2 h3 h4 h5 h6 h7 =>
      .congCase (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2) (defEqLe_to_defEq h3)
        (defEqLe_to_defEq h4) (defEqLe_to_defEq h5) (defEqLe_to_defEq h6)
        (hasTypeLe_to_hasType h7)
  | .congElimNat _ h1 h2 h3 h4 h5 =>
      .congElimNat (defEqLe_to_defEq h1) (defEqLe_to_defEq h2) (defEqLe_to_defEq h3)
        (defEqLe_to_defEq h4) (hasTypeLe_to_hasType h5)
  | .congJ _ _ h1 h2 h3 h4 h5 h6 =>
      .congJ (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2) (defEqLe_to_defEq h3)
        (defEqLe_to_defEq h4) (defEqLe_to_defEq h5) (hasTypeLe_to_hasType h6)
  | .congElimW _ _ _ h1 h2 h3 h4 h5 h6 =>
      .congElimW (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2) (defEqLe_to_defEq h3)
        (defEqLe_to_defEq h4) (defEqLe_to_defEq h5) (hasTypeLe_to_hasType h6)
  | .congElimWf hl _ h1 h2 h3 h4 h5 h6 =>
      .congElimWf (level_ne_max_of_le2 hl) (hasTypeLe_to_hasType h1) (hasTypeLe_to_hasType h2)
        (defEqLe_to_defEq h3) (defEqLe_to_defEq h4) (defEqLe_to_defEq h5)
        (hasTypeLe_to_hasType h6)

end

-- ============================================================================
-- Section 5: Soundness in `ZFSet.{4}` & Logical Consistency Theorems
-- ============================================================================

private theorem max_le_three {l1 l2 : Level} (h1 : l1 ≤ 3) (h2 : l2 ≤ 3) : max l1 l2 ≤ 3 := by
  change (if l1 ≤ l2 then l2 else l1) ≤ 3
  split <;> assumption

private theorem le_max_left_u64 (l1 l2 : Level) : l1 ≤ max l1 l2 := by
  change l1 ≤ if l1 ≤ l2 then l2 else l1
  split
  · assumption
  · exact UInt64.le_refl _

private theorem le_max_right_u64 (l1 l2 : Level) : l2 ≤ max l1 l2 := by
  change l2 ≤ if l1 ≤ l2 then l2 else l1
  split
  · exact UInt64.le_refl _
  · rename_i h
    exact UInt64.le_iff_toNat_le.mpr (by
      have : ¬ (l1.toNat ≤ l2.toNat) := fun h' => h (UInt64.le_iff_toNat_le.mpr h'); omega)

private theorem level_le2_le3 {l : Level} (h : l ≤ 2) : l ≤ 3 := by
  have h1 : l.toNat ≤ 2 := UInt64.le_iff_toNat_le.mp h
  exact UInt64.le_iff_toNat_le.mpr (by change l.toNat ≤ 3; omega)

private theorem eval_natLit_succ_eq (ev : EnvVal) (ρ : LocalEnv) {n : UInt64} (hn : n ≠ 0) :
    natOfNat.{4} n.toNat =
      succSet (eval ev (if n == 1 then .zero else .natLit (n - 1)) ρ) := by
  have hn_pos : 0 < n.toNat := by
    cases h0 : n.toNat with
    | zero => exfalso; exact hn (UInt64.toNat_inj.mp (by simpa using h0))
    | succ _ => omega
  by_cases h1 : n = 1
  · subst h1; simp [eval, natOfNat]
  · have hbeq : (n == 1) = false := beq_false_of_ne h1
    have hsub : (n - 1).toNat = n.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le]
      · simp
      · exact UInt64.le_iff_toNat_le.mpr (by simp; omega)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, eval, hsub]
    cases hk : n.toNat with
    | zero => omega
    | succ m => simp [natOfNat]

private theorem elimW_ctxSat {ev : EnvVal} {ctx : Ctx} {shape pos m : Expr}
    {ρ : LocalEnv} {a f ih : ZFSet.{4}}
    (hρ : CtxSat ev ctx ρ)
    (ha : a ∈' eval ev shape ρ)
    (hf : f ∈' piSet (eval ev pos (consEnv a ρ)) (fun _ => wSet (eval ev shape ρ) (fun x => eval ev pos (consEnv x ρ))))
    (hih : ih ∈' piSet (eval ev pos (consEnv a ρ)) (fun b => eval ev m (consEnv (appSet f b) ρ))) :
    CtxSat ev (((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
      (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))))
      (consEnv ih (consEnv f (consEnv a ρ))) := by
  have h1 : CtxSat ev (ctx.push shape) (consEnv a ρ) := CtxSat_push hρ ha
  have h2 : CtxSat ev ((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0)))
      (consEnv f (consEnv a ρ)) := by
    apply CtxSat_push h1
    simp only [eval, eval_lift, dropAt_succ_zero_cons, dropAt_zero]
    exact hf
  apply CtxSat_push h2
  simp only [eval, eval_lift, eval_subst, dropAt_succ_zero_cons, dropAt_cons, dropAt_zero, consEnv]
  exact hih

private theorem elimWf_ctxSat {ev : EnvVal} {ctx : Ctx} {l : Level} {shape arity m : Expr}
    {ρ : LocalEnv} {a cs ih : ZFSet.{4}} {n : Nat}
    (hρ : CtxSat ev ctx ρ)
    (ha : a ∈' eval ev shape ρ)
    (hn : eval ev arity (consEnv a ρ) = natOfNat n)
    (hcs : cs ∈' vecSet (wfSet (eval ev shape ρ) (fun x => toNatSet (eval ev arity (consEnv x ρ)))) n)
    (hih : ih ∈' piSet (finSet n) (fun idx => eval ev m (consEnv (nthSet n cs idx) ρ))) :
    CtxSat ev (((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
      (.pi (mkFin (lift arity 1 0))
        (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))))
      (consEnv ih (consEnv cs (consEnv a ρ))) := by
  have h1 : CtxSat ev (ctx.push shape) (consEnv a ρ) := CtxSat_push hρ ha
  have h2 : CtxSat ev ((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity))
      (consEnv cs (consEnv a ρ)) := by
    apply CtxSat_push h1
    rw [eval_mkVec ev l _ arity (consEnv a ρ) n hn]
    simpa [eval, eval_lift, dropAt_succ_zero_cons, dropAt_zero] using hcs
  apply CtxSat_push h2
  simp only [eval]
  have hfin : eval ev (mkFin (lift arity 1 0)) (consEnv cs (consEnv a ρ)) = finSet n := by
    apply eval_mkFin ev _ _ n
    rw [eval_lift, dropAt_succ_zero_cons, dropAt_zero, hn]
  rw [hfin]
  have hcod : ∀ idx, idx ∈' finSet n →
      eval ev (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))
        (consEnv idx (consEnv cs (consEnv a ρ))) =
      eval ev m (consEnv (nthSet n cs idx) ρ) := by
    intro idx hidx
    rw [eval_subst, eval_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_succ_zero_cons,
        dropAt_succ_zero_cons, dropAt_zero]
    congr 1; congr 1
    have hlen : eval ev (lift arity 2 0) (consEnv idx (consEnv cs (consEnv a ρ))) = natOfNat n := by
      rw [eval_lift, dropAt_succ_zero_cons, dropAt_succ_zero_cons, dropAt_zero, hn]
    have hwf_eq : eval ev (lift (.wf l shape arity) 3 0) (consEnv idx (consEnv cs (consEnv a ρ))) =
        wfSet (eval ev shape ρ) (fun x => toNatSet (eval ev arity (consEnv x ρ))) := by
      rw [eval_lift, dropAt_succ_zero_cons, dropAt_succ_zero_cons, dropAt_succ_zero_cons, dropAt_zero]
      rfl
    exact eval_mkNth ev l _ _ (.var 1) (.var 0) _ n hlen
      (by simpa [eval, consEnv, hwf_eq] using hcs) (by simpa [eval, consEnv] using hidx)
  rw [piSet_congr rfl hcod]
  exact hih

private theorem elimNat_mem {ev : EnvVal} {m b st : Expr} {ρ : LocalEnv}
    (hb : eval ev b ρ ∈' eval ev m (consEnv (natOfNat 0) ρ))
    (hst : ∀ k ih, ih ∈' eval ev m (consEnv (natOfNat k) ρ) →
      eval ev st (consEnv ih (consEnv (natOfNat k) ρ)) ∈' eval ev m (consEnv (succSet (natOfNat k)) ρ)) :
    ∀ n : Nat,
      elimNatSet (eval ev b ρ) (fun j r => eval ev st (consEnv r (consEnv j ρ))) (natOfNat n) ∈'
        eval ev m (consEnv (natOfNat n) ρ)
  | 0 => by rwa [elimNatSet_zero]
  | k + 1 => by
      change elimNatSet _ _ (succSet (natOfNat k)) ∈' eval ev m (consEnv (succSet (natOfNat k)) ρ)
      rw [elimNatSet_succ]
      exact hst k _ (elimNat_mem hb hst k)

private theorem elimW_mem {ev : EnvVal} {ctx : Ctx} {shape pos m st : Expr} {ρ : LocalEnv}
    (hρ : CtxSat ev ctx ρ)
    (hst : ∀ ρ', CtxSat ev (((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
        (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0))))) ρ' →
      eval ev st ρ' ∈' eval ev (subst (lift m 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) ρ')
    {x : ZFSet.{4}} (hx : x ∈' eval ev (.w shape pos) ρ) :
    elimWSet (fun a f ih => eval ev st (consEnv ih (consEnv f (consEnv a ρ)))) x ∈'
      eval ev m (consEnv x ρ) := by
  refine wSet_ind (fun z => elimWSet (fun a f ih => eval ev st (consEnv ih (consEnv f (consEnv a ρ)))) z ∈'
      eval ev m (consEnv z ρ)) ?_ x hx
  intro a ha f hf ih
  rw [elimWSet_pairSet]
  rcases mem_piSet.mp hf with ⟨g, _, rfl⟩
  rw [domSet_lamSet]
  have hih : lamSet (eval ev pos (consEnv a ρ))
      (fun b => elimWSet (fun a f ih => eval ev st (consEnv ih (consEnv f (consEnv a ρ))))
        (appSet (lamSet (eval ev pos (consEnv a ρ)) g) b)) ∈'
      piSet (eval ev pos (consEnv a ρ))
        (fun b => eval ev m (consEnv (appSet (lamSet (eval ev pos (consEnv a ρ)) g) b) ρ)) :=
    lamSet_mem_piSet ih
  have hres := hst _ (elimW_ctxSat hρ ha hf hih)
  simpa [eval, eval_subst, eval_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv] using hres

private theorem elimWf_mem {ev : EnvVal} {ctx : Ctx} {l : Level} {shape arity m st : Expr} {ρ : LocalEnv}
    (hρ : CtxSat ev ctx ρ)
    (har : ∀ a, a ∈' eval ev shape ρ → eval ev arity (consEnv a ρ) ∈' natSet)
    (hst : ∀ ρ', CtxSat ev (((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
        (.pi (mkFin (lift arity 1 0))
          (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0))))) ρ' →
      eval ev st ρ' ∈' eval ev (subst (lift m 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) ρ')
    {x : ZFSet.{4}} (hx : x ∈' eval ev (.wf l shape arity) ρ) :
    elimWfSet (fun a cs ih => eval ev st (consEnv ih (consEnv cs (consEnv a ρ)))) x ∈'
      eval ev m (consEnv x ρ) := by
  refine wfSet_ind (fun z => elimWfSet (fun a cs ih => eval ev st (consEnv ih (consEnv cs (consEnv a ρ)))) z ∈'
      eval ev m (consEnv z ρ)) ?_ x hx
  intro a ha cs hcs ih
  rcases mem_natSet.mp (har a ha) with ⟨n, hn⟩
  have hto : toNatSet (eval ev arity (consEnv a ρ)) = n := by rw [hn, toNatSet_natOfNat]
  rw [hto] at hcs ih
  rw [elimWfSet_pairSet, vecLen_of_mem_vecSet n cs hcs]
  have hih : lamSet (finSet n)
      (fun idx => elimWfSet (fun a cs ih => eval ev st (consEnv ih (consEnv cs (consEnv a ρ)))) (nthSet n cs idx)) ∈'
      piSet (finSet n) (fun idx => eval ev m (consEnv (nthSet n cs idx) ρ)) :=
    lamSet_mem_piSet ih
  have hres := hst _ (elimWf_ctxSat hρ ha hn hcs hih)
  simpa [eval, eval_subst, eval_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv] using hres

mutual

/-- Soundness of bounded-universe typing `HasTypeLe` in `ZFSet.{4}`. -/
theorem hasTypeLe_sound {env : Env} {ev : EnvVal} (henv : EnvSat env ev)
    {ctx : Ctx} {e ty : Expr} (h : HasTypeLe env ctx e ty) :
    ∀ ρ, CtxSat ev ctx ρ → eval ev e ρ ∈' eval ev ty ρ :=
  match h with
  | .var _ hl => fun ρ hρ => hρ _ _ hl
  | .const _ hg => fun ρ _ => (henv _ _ hg).1 ρ
  | .sort _ hl => fun _ _ => ULevel_succ_mem hl
  | .pi hl1 hl2 h1 h2 => fun ρ hρ => by
      have hmax := max_le_three hl1 hl2
      exact piSet_mem_ULevel hmax
        (ULevel_sub (le_max_left_u64 _ _) hmax (hasTypeLe_sound henv h1 ρ hρ))
        (fun x hx => ULevel_sub (le_max_right_u64 _ _) hmax
          (hasTypeLe_sound henv h2 (consEnv x ρ) (CtxSat_push hρ hx)))
  | .lam _ _ h2 => fun ρ hρ =>
      lamSet_mem_piSet fun x hx => hasTypeLe_sound henv h2 (consEnv x ρ) (CtxSat_push hρ hx)
  | .app h1 h2 => fun ρ hρ => by
      rw [eval_subst]
      exact appSet_mem (hasTypeLe_sound henv h1 ρ hρ) (hasTypeLe_sound henv h2 ρ hρ)
  | .sigma hl1 hl2 h1 h2 => fun ρ hρ => by
      have hmax := max_le_three hl1 hl2
      exact sigmaSet_mem_ULevel hmax
        (ULevel_sub (le_max_left_u64 _ _) hmax (hasTypeLe_sound henv h1 ρ hρ))
        (fun x hx => ULevel_sub (le_max_right_u64 _ _) hmax
          (hasTypeLe_sound henv h2 (consEnv x ρ) (CtxSat_push hρ hx)))
  | .pair _ _ _ _ h3 h4 => fun ρ hρ => by
      have ha := hasTypeLe_sound henv h3 ρ hρ
      have hb := hasTypeLe_sound henv h4 ρ hρ
      rw [eval_subst] at hb
      exact mem_sigmaSet.mpr ⟨eval ev _ ρ, ha, eval ev _ ρ, hb, rfl⟩
  | .fst h1 => fun ρ hρ => by
      rcases mem_sigmaSet.mp (hasTypeLe_sound henv h1 ρ hρ) with ⟨a, ha, b, _, heq⟩
      simp only [eval, heq, fstSet_pairSet]; exact ha
  | .snd h1 => fun ρ hρ => by
      rcases mem_sigmaSet.mp (hasTypeLe_sound henv h1 ρ hρ) with ⟨a, _, b, hb, heq⟩
      rw [eval_subst]
      simp only [eval, heq, fstSet_pairSet, sndSet_pairSet]; exact hb
  | .unit hl _ => fun _ _ => unitSet_mem_ULevel hl
  | .triv _ _ => fun _ _ => mem_unitSet.mpr rfl
  | .empty hl _ => fun _ _ => emptySet_mem_ULevel hl
  | .elimEmpty _ _ h1 _ => fun ρ hρ => absurd (hasTypeLe_sound henv h1 ρ hρ) mem_emptySet
  | .sum hl1 hl2 h1 h2 => fun ρ hρ => by
      have hmax := max_le_three hl1 hl2
      exact sumSet_mem_ULevel hmax
        (ULevel_sub (le_max_left_u64 _ _) hmax (hasTypeLe_sound henv h1 ρ hρ))
        (ULevel_sub (le_max_right_u64 _ _) hmax (hasTypeLe_sound henv h2 ρ hρ))
  | .inl _ _ _ _ h3 => fun ρ hρ =>
      mem_sumSet.mpr (Or.inl ⟨eval ev _ ρ, hasTypeLe_sound henv h3 ρ hρ, rfl⟩)
  | .inr _ _ _ _ h3 => fun ρ hρ =>
      mem_sumSet.mpr (Or.inr ⟨eval ev _ ρ, hasTypeLe_sound henv h3 ρ hρ, rfl⟩)
  | .case _ h1 _ h3 h4 => fun ρ hρ => by
      rw [eval_subst]
      rcases mem_sumSet.mp (hasTypeLe_sound henv h1 ρ hρ) with ⟨x, hx, heq⟩ | ⟨y, hy, heq⟩
      · simp only [eval, heq, caseSet_inl]
        have hcl := hasTypeLe_sound henv h3 (consEnv x ρ) (CtxSat_push hρ hx)
        simpa [eval, eval_subst, eval_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv] using hcl
      · simp only [eval, heq, caseSet_inr]
        have hcr := hasTypeLe_sound henv h4 (consEnv y ρ) (CtxSat_push hρ hy)
        simpa [eval, eval_subst, eval_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv] using hcr
  | .nat _ => fun _ _ => natSet_mem_U0
  | .zero _ => fun _ _ => mem_natSet.mpr ⟨0, rfl⟩
  | .natLit _ => fun _ _ => mem_natSet.mpr ⟨_, rfl⟩
  | .succ h1 => fun ρ hρ => by
      rcases mem_natSet.mp (hasTypeLe_sound henv h1 ρ hρ) with ⟨n, hn⟩
      exact mem_natSet.mpr ⟨n + 1, by simp [eval, hn, natOfNat]⟩
  | @HasTypeLe.elimNat _ _ m b st s _ _ _ h2 h3 h4 => fun ρ hρ => by
      rcases mem_natSet.mp (hasTypeLe_sound henv h4 ρ hρ) with ⟨n, hn⟩
      have hb := hasTypeLe_sound henv h2 ρ hρ
      rw [eval_subst] at hb
      have hst : ∀ k ih, ih ∈' eval ev m (consEnv (natOfNat k) ρ) →
          eval ev st (consEnv ih (consEnv (natOfNat k) ρ)) ∈' eval ev m (consEnv (succSet (natOfNat k)) ρ) := by
        intro k ih hih
        have h' := hasTypeLe_sound henv h3 (consEnv ih (consEnv (natOfNat k) ρ))
          (CtxSat_push (CtxSat_push hρ (mem_natSet.mpr ⟨k, rfl⟩)) hih)
        simpa [eval, eval_subst, eval_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv] using h'
      rw [eval_subst]; simp only [eval, hn]; exact elimNat_mem hb hst n
  | .id hl _ _ _ => fun _ _ => idSet_mem_ULevel hl _ _
  | .refl _ _ _ => fun _ _ => mem_idSet.mpr ⟨rfl, rfl⟩
  | .j _ h1 _ h3 => fun ρ hρ => by
      rcases mem_idSet.mp (hasTypeLe_sound henv h1 ρ hρ) with ⟨heq, hu⟩
      have hb := hasTypeLe_sound henv h3 ρ hρ
      rw [eval_subst2] at hb ⊢
      simpa [eval, heq, hu] using hb
  | .sEq hl _ _ _ => fun _ _ => idSet_mem_ULevel hl _ _
  | .sRefl _ _ _ => fun _ _ => mem_idSet.mpr ⟨rfl, rfl⟩
  | .sEmpty hl _ => fun _ _ => emptySet_mem_ULevel hl
  | .elimSEmpty _ _ h1 _ => fun ρ hρ => absurd (hasTypeLe_sound henv h1 ρ hρ) mem_emptySet
  | .squash hl _ => fun _ _ => squashSet_mem_ULevel hl _
  | .mkSquash _ _ h2 => fun ρ hρ => mem_squashSet.mpr ⟨⟨eval ev _ ρ, hasTypeLe_sound henv h2 ρ hρ⟩, rfl⟩
  | .elimSquash _ h1 _ h3 => fun ρ hρ => by
      rcases mem_squashSet.mp (hasTypeLe_sound henv h1 ρ hρ) with ⟨⟨x, hx⟩, hs⟩
      have hc := hasTypeLe_sound henv h3 (consEnv x ρ) (CtxSat_push hρ hx)
      simp only [eval, eval_subst, eval_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero] at hc
      rcases mem_squashSet.mp hc with ⟨hne, _⟩
      rw [eval, eval_subst, hs]
      exact mem_squashSet.mpr ⟨hne, rfl⟩
  | .unsquashEmpty _ h1 => fun ρ hρ => by
      rcases mem_squashSet.mp (hasTypeLe_sound henv h1 ρ hρ) with ⟨⟨_, hx⟩, _⟩
      exact absurd hx mem_emptySet
  | .w hl1 hl2 h1 h2 => fun ρ hρ => by
      have hmax := max_le_three hl1 hl2
      exact wSet_mem_ULevel hmax
        (ULevel_sub (le_max_left_u64 _ _) hmax (hasTypeLe_sound henv h1 ρ hρ))
        (fun x hx => ULevel_sub (le_max_right_u64 _ _) hmax
          (hasTypeLe_sound henv h2 (consEnv x ρ) (CtxSat_push hρ hx)))
  | .sup _ _ _ _ h3 h4 => fun ρ hρ => by
      have ha := hasTypeLe_sound henv h3 ρ hρ
      have hf := hasTypeLe_sound henv h4 ρ hρ
      simp only [eval, eval_subst, eval_lift, dropAt_succ_zero_cons, dropAt_zero] at hf
      exact sup_mem_wSet ha hf
  | .elimW _ h1 _ h3 => fun ρ hρ => by
      rw [eval_subst]
      exact elimW_mem hρ (hasTypeLe_sound henv h3) (hasTypeLe_sound henv h1 ρ hρ)
  | .wf hl h1 _ => fun ρ hρ =>
      wfSet_mem_ULevel (level_le2_le3 hl) _ (hasTypeLe_sound henv h1 ρ hρ)
  | @HasTypeLe.supf _ _ l shape arity a cs _ _ h2 h3 h4 => fun ρ hρ => by
      have ha := hasTypeLe_sound henv h3 ρ hρ
      have har := hasTypeLe_sound henv h2 (consEnv (eval ev a ρ) ρ) (CtxSat_push hρ ha)
      rcases mem_natSet.mp har with ⟨n, hn⟩
      have hcs := hasTypeLe_sound henv h4 ρ hρ
      have hlen : eval ev (subst arity a) ρ = natOfNat n := by rw [eval_subst, hn]
      rw [eval_mkVec ev l (.wf l shape arity) (subst arity a) ρ n hlen] at hcs
      have hto : toNatSet (eval ev arity (consEnv (eval ev a ρ) ρ)) = n := by rw [hn, toNatSet_natOfNat]
      exact supf_mem_wfSet ha (hto.symm ▸ hcs)
  | .elimWf _ _ har h1 _ h3 => fun ρ hρ => by
      rw [eval_subst]
      exact elimWf_mem hρ (fun a ha => hasTypeLe_sound henv har (consEnv a ρ) (CtxSat_push hρ ha))
        (hasTypeLe_sound henv h3) (hasTypeLe_sound henv h1 ρ hρ)
  | .conv h1 h2 => fun ρ hρ =>
      defEqTyLe_sound henv h2 ρ hρ ▸ hasTypeLe_sound henv h1 ρ hρ

/-- Soundness of bounded-universe type conversion `DefEqTyLe` in `ZFSet.{4}`. -/
theorem defEqTyLe_sound {env : Env} {ev : EnvVal} (henv : EnvSat env ev)
    {ctx : Ctx} {a b : Expr} (h : DefEqTyLe env ctx a b) :
    ∀ ρ, CtxSat ev ctx ρ → eval ev a ρ = eval ev b ρ :=
  match h with
  | .ofSort _ h1 => fun ρ hρ => (defEqLe_sound henv h1 ρ hρ).2
  | .topSort _ => fun _ _ => rfl
  | .topPi _ h1 h2 _ => fun ρ hρ =>
      piSet_congr (defEqLe_sound henv h1 ρ hρ).2 fun x hx =>
        defEqTyLe_sound henv h2 (consEnv x ρ) (CtxSat_push hρ hx)
  | .symm h1 => fun ρ hρ => (defEqTyLe_sound henv h1 ρ hρ).symm
  | .trans h1 h2 => fun ρ hρ =>
      (defEqTyLe_sound henv h1 ρ hρ).trans (defEqTyLe_sound henv h2 ρ hρ)

/-- Soundness of bounded-universe typed term conversion `DefEqLe` in `ZFSet.{4}`. -/
theorem defEqLe_sound {env : Env} {ev : EnvVal} (henv : EnvSat env ev)
    {ctx : Ctx} {ty a b : Expr} (h : DefEqLe env ctx ty a b) :
    ∀ ρ, CtxSat ev ctx ρ → eval ev a ρ ∈' eval ev ty ρ ∧ eval ev a ρ = eval ev b ρ :=
  match h with
  | .refl h1 => fun ρ hρ => ⟨hasTypeLe_sound henv h1 ρ hρ, rfl⟩
  | .symm h1 => fun ρ hρ =>
      let ⟨hm, heq⟩ := defEqLe_sound henv h1 ρ hρ
      ⟨heq ▸ hm, heq.symm⟩
  | .trans h1 h2 => fun ρ hρ =>
      let ⟨hm1, heq1⟩ := defEqLe_sound henv h1 ρ hρ
      let ⟨_, heq2⟩ := defEqLe_sound henv h2 ρ hρ
      ⟨hm1, heq1.trans heq2⟩
  | .conv h1 h2 => fun ρ hρ =>
      let ⟨hm, heq⟩ := defEqLe_sound henv h1 ρ hρ
      ⟨defEqTyLe_sound henv h2 ρ hρ ▸ hm, heq⟩
  | .delta _ hg hb _ => fun ρ _ =>
      let ⟨hm, heq⟩ := henv _ _ hg
      ⟨hm ρ, heq _ hb ρ⟩
  | @DefEqLe.betaApp _ _ dom body arg cod _ _ _ h2 h3 => fun ρ hρ => by
      have ha := hasTypeLe_sound henv h3 ρ hρ
      have hres : appSet (lamSet (eval ev dom ρ) (fun x => eval ev body (consEnv x ρ))) (eval ev arg ρ) =
          eval ev body (consEnv (eval ev arg ρ) ρ) := appSet_lamSet ha
      refine ⟨?_, ?_⟩
      · rw [eval_subst]; simp only [eval, hres]
        exact hasTypeLe_sound henv h2 (consEnv _ ρ) (CtxSat_push hρ ha)
      · rw [eval_subst]; exact hres
  | .betaFst _ _ _ _ h3 _ => fun ρ hρ =>
      ⟨by simpa [eval, fstSet_pairSet] using hasTypeLe_sound henv h3 ρ hρ, fstSet_pairSet _ _⟩
  | .betaSnd _ _ _ _ _ h4 => fun ρ hρ =>
      ⟨by simpa [eval, sndSet_pairSet] using hasTypeLe_sound henv h4 ρ hρ, sndSet_pairSet _ _⟩
  | .natLitZero _ => fun _ _ => ⟨mem_natSet.mpr ⟨0, rfl⟩, rfl⟩
  | .natLitSucc hn _ => fun ρ _ =>
      ⟨mem_natSet.mpr ⟨_, rfl⟩, eval_natLit_succ_eq ev ρ hn⟩
  | .iotaNatZero _ _ h2 _ => fun ρ hρ =>
      ⟨by simpa [eval, elimNatSet_zero] using hasTypeLe_sound henv h2 ρ hρ, elimNatSet_zero _ _⟩
  | @DefEqLe.iotaNatLitZero _ _ m b st _ _ _ h2 _ => fun ρ hρ =>
      ⟨by
        have hb := hasTypeLe_sound henv h2 ρ hρ
        rw [eval_subst] at hb; rw [eval_subst]
        simpa [eval, elimNatSet_zero] using hb,
       elimNatSet_zero _ _⟩
  | @DefEqLe.iotaNatLitSucc _ _ m b st _ n hn _ _ h2 h3 => fun ρ hρ => by
      have hb := hasTypeLe_sound henv h2 ρ hρ
      rw [eval_subst] at hb
      have hst : ∀ k ih, ih ∈' eval ev m (consEnv (natOfNat k) ρ) →
          eval ev st (consEnv ih (consEnv (natOfNat k) ρ)) ∈' eval ev m (consEnv (succSet (natOfNat k)) ρ) := by
        intro k ih hih
        have h' := hasTypeLe_sound henv h3 (consEnv ih (consEnv (natOfNat k) ρ))
          (CtxSat_push (CtxSat_push hρ (mem_natSet.mpr ⟨k, rfl⟩)) hih)
        simpa [eval, eval_subst, eval_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv] using h'
      refine ⟨?_, ?_⟩
      · rw [eval_subst]; exact elimNat_mem hb hst n.toNat
      · have heq := eval_natLit_succ_eq ev ρ hn
        have hk : ∃ k' : Nat, eval ev (if n == 1 then .zero else .natLit (n - 1)) ρ = natOfNat k' := by
          split <;> exact ⟨_, rfl⟩
        rcases hk with ⟨k', hk'⟩
        rw [eval_subst2]; simp only [eval, heq, hk', elimNatSet_succ]
  | @DefEqLe.iotaNatSucc _ _ m b st k _ _ _ h2 h3 h4 => fun ρ hρ => by
      have hb := hasTypeLe_sound henv h2 ρ hρ
      rw [eval_subst] at hb
      have hst : ∀ j ih, ih ∈' eval ev m (consEnv (natOfNat j) ρ) →
          eval ev st (consEnv ih (consEnv (natOfNat j) ρ)) ∈' eval ev m (consEnv (succSet (natOfNat j)) ρ) := by
        intro j ih hih
        have h' := hasTypeLe_sound henv h3 (consEnv ih (consEnv (natOfNat j) ρ))
          (CtxSat_push (CtxSat_push hρ (mem_natSet.mpr ⟨j, rfl⟩)) hih)
        simpa [eval, eval_subst, eval_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv] using h'
      rcases mem_natSet.mp (hasTypeLe_sound henv h4 ρ hρ) with ⟨n, hn⟩
      refine ⟨?_, ?_⟩
      · rw [eval_subst]; simp only [eval, hn]; exact elimNat_mem hb hst (n + 1)
      · rw [eval_subst2]; simp only [eval, hn, elimNatSet_succ]
  | .iotaCaseInl _ _ _ _ _ h3 _ h5 _ => fun ρ hρ => by
      have ha := hasTypeLe_sound henv h3 ρ hρ
      have hcl := hasTypeLe_sound henv h5 (consEnv _ ρ) (CtxSat_push hρ ha)
      simp only [eval, eval_subst, eval_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv] at hcl
      refine ⟨?_, ?_⟩
      · rw [eval_subst]; simpa [eval, caseSet_inl] using hcl
      · rw [eval_subst]; exact caseSet_inl _ _ _
  | .iotaCaseInr _ _ _ _ _ h3 _ _ h6 => fun ρ hρ => by
      have hb := hasTypeLe_sound henv h3 ρ hρ
      have hcr := hasTypeLe_sound henv h6 (consEnv _ ρ) (CtxSat_push hρ hb)
      simp only [eval, eval_subst, eval_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv] at hcr
      refine ⟨?_, ?_⟩
      · rw [eval_subst]; simpa [eval, caseSet_inr] using hcr
      · rw [eval_subst]; exact caseSet_inr _ _ _
  | .iotaJ _ _ _ _ _ h4 => fun ρ hρ => ⟨hasTypeLe_sound henv h4 ρ hρ, rfl⟩
  | .iotaUnsquashEmpty _ h1 => fun ρ hρ => absurd (hasTypeLe_sound henv h1 ρ hρ) mem_emptySet
  | @DefEqLe.iotaW _ _ m st shape pos a f _ _ _ _ _ _ _ _ h3 h4 _ h6 => fun ρ hρ => by
      have ha := hasTypeLe_sound henv h3 ρ hρ
      have hf := hasTypeLe_sound henv h4 ρ hρ
      simp only [eval, eval_subst, eval_lift, dropAt_succ_zero_cons, dropAt_zero] at hf
      have hsup : eval ev (.sup shape pos a f) ρ ∈' eval ev (.w shape pos) ρ := sup_mem_wSet ha hf
      refine ⟨by rw [eval_subst]; exact elimW_mem hρ (hasTypeLe_sound henv h6) hsup, ?_⟩
      rcases mem_piSet.mp hf with ⟨g, _, hfeq⟩
      rw [eval_subst3]; simp only [eval, elimWSet_pairSet, hfeq, domSet_lamSet]
      congr 2; apply lamSet_congr (eval_subst ev pos a ρ).symm
      intro b _
      simp only [eval_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv, hfeq]
  | @DefEqLe.iotaWf _ _ l m st shape arity a cs _ _ _ _ h2 h3 h4 _ h6 => fun ρ hρ => by
      have ha := hasTypeLe_sound henv h3 ρ hρ
      rcases mem_natSet.mp (hasTypeLe_sound henv h2 (consEnv (eval ev a ρ) ρ) (CtxSat_push hρ ha)) with ⟨n, hn⟩
      have hlen : eval ev (subst arity a) ρ = natOfNat n := by rw [eval_subst, hn]
      have hcs := hasTypeLe_sound henv h4 ρ hρ
      rw [eval_mkVec ev l (.wf l shape arity) (subst arity a) ρ n hlen] at hcs
      have hto : toNatSet (eval ev arity (consEnv (eval ev a ρ) ρ)) = n := by rw [hn, toNatSet_natOfNat]
      have hsup : eval ev (.supf l shape arity a cs) ρ ∈' eval ev (.wf l shape arity) ρ :=
        supf_mem_wfSet ha (hto.symm ▸ hcs)
      refine ⟨by rw [eval_subst]
                 exact elimWf_mem hρ (fun x hx => hasTypeLe_sound henv h2 (consEnv x ρ) (CtxSat_push hρ hx))
                   (hasTypeLe_sound henv h6) hsup, ?_⟩
      rw [eval_subst3]
      simp only [eval, elimWfSet_pairSet, vecLen_of_mem_vecSet n _ hcs]
      congr 2
      apply lamSet_congr (eval_mkFin ev (subst arity a) ρ n hlen).symm
      intro idx hidx
      have hchild : eval ev (mkNth l (lift (.wf l shape arity) 1 0) (lift (subst arity a) 1 0) (lift cs 1 0) (.var 0))
          (consEnv idx ρ) = nthSet n (eval ev cs ρ) idx := by
        have hlen' : eval ev (lift (subst arity a) 1 0) (consEnv idx ρ) = natOfNat n := by
          rw [eval_lift, dropAt_succ_zero_cons, dropAt_zero, hlen]
        have hcs' : eval ev (lift cs 1 0) (consEnv idx ρ) ∈'
            vecSet (eval ev (lift (.wf l shape arity) 1 0) (consEnv idx ρ)) n := by
          simpa [eval_lift, dropAt_succ_zero_cons, dropAt_zero] using hcs
        have hnth := eval_mkNth ev l (lift (.wf l shape arity) 1 0) (lift (subst arity a) 1 0)
          (lift cs 1 0) (.var 0) (consEnv idx ρ) n hlen' hcs' hidx
        simpa [eval, eval_lift, dropAt_succ_zero_cons, dropAt_zero, consEnv] using hnth
      simp only [eval_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, hchild]
  | .unitEta _ h1 h2 => fun ρ hρ =>
      let ha := hasTypeLe_sound henv h1 ρ hρ
      let hb := hasTypeLe_sound henv h2 ρ hρ
      ⟨ha, (mem_unitSet.mp ha).trans (mem_unitSet.mp hb).symm⟩
  | .sEqIrr h1 h2 => fun ρ hρ =>
      let ha := hasTypeLe_sound henv h1 ρ hρ
      let hb := hasTypeLe_sound henv h2 ρ hρ
      ⟨ha, (mem_idSet.mp ha).2.trans (mem_idSet.mp hb).2.symm⟩
  | .sEmptyIrr _ h1 _ => fun ρ hρ => absurd (hasTypeLe_sound henv h1 ρ hρ) mem_emptySet
  | .squashIrr h1 h2 => fun ρ hρ =>
      let ha := hasTypeLe_sound henv h1 ρ hρ
      let hb := hasTypeLe_sound henv h2 ρ hρ
      ⟨ha, (mem_squashSet.mp ha).2.trans (mem_squashSet.mp hb).2.symm⟩
  | .piEta _ _ h2 h3 h4 => fun ρ hρ =>
      let hf := hasTypeLe_sound henv h2 ρ hρ
      let hg := hasTypeLe_sound henv h3 ρ hρ
      ⟨hf, piSet_eta hf hg fun x hx => by
        have heq := (defEqLe_sound henv h4 (consEnv x ρ) (CtxSat_push hρ hx)).2
        simpa [eval, eval_lift, dropAt_succ_zero_cons, dropAt_zero, consEnv] using heq⟩
  | .sigmaEta _ _ _ _ h3 h4 h5 h6 => fun ρ hρ => by
      have hp := hasTypeLe_sound henv h3 ρ hρ
      have hq := hasTypeLe_sound henv h4 ρ hρ
      rcases mem_sigmaSet.mp hp with ⟨a1, _, b1, _, hp_eq⟩
      rcases mem_sigmaSet.mp hq with ⟨a2, _, b2, _, hq_eq⟩
      have hfst := (defEqLe_sound henv h5 ρ hρ).2
      have hsnd := (defEqLe_sound henv h6 ρ hρ).2
      simp only [eval, hp_eq, hq_eq, fstSet_pairSet, sndSet_pairSet] at hfst hsnd
      exact ⟨hp, by rw [hp_eq, hq_eq, hfst, hsnd]⟩
  | .congPi hl1 hl2 h1 h2 _ => fun ρ hρ => by
      let ⟨hd1, hdeq⟩ := defEqLe_sound henv h1 ρ hρ
      have hmax := max_le_three hl1 hl2
      exact ⟨piSet_mem_ULevel hmax (ULevel_sub (le_max_left_u64 _ _) hmax hd1)
          (fun x hx => ULevel_sub (le_max_right_u64 _ _) hmax
            (defEqLe_sound henv h2 (consEnv x ρ) (CtxSat_push hρ hx)).1),
        piSet_congr hdeq fun x hx => (defEqLe_sound henv h2 (consEnv x ρ) (CtxSat_push hρ hx)).2⟩
  | .congSigma hl1 hl2 h1 h2 _ => fun ρ hρ => by
      let ⟨hd1, hdeq⟩ := defEqLe_sound henv h1 ρ hρ
      have hmax := max_le_three hl1 hl2
      exact ⟨sigmaSet_mem_ULevel hmax (ULevel_sub (le_max_left_u64 _ _) hmax hd1)
          (fun x hx => ULevel_sub (le_max_right_u64 _ _) hmax
            (defEqLe_sound henv h2 (consEnv x ρ) (CtxSat_push hρ hx)).1),
        sigmaSet_congr hdeq fun x hx => (defEqLe_sound henv h2 (consEnv x ρ) (CtxSat_push hρ hx)).2⟩
  | .congW hl1 hl2 h1 h2 _ => fun ρ hρ => by
      let ⟨hd1, hdeq⟩ := defEqLe_sound henv h1 ρ hρ
      have hmax := max_le_three hl1 hl2
      exact ⟨wSet_mem_ULevel hmax (ULevel_sub (le_max_left_u64 _ _) hmax hd1)
          (fun x hx => ULevel_sub (le_max_right_u64 _ _) hmax
            (defEqLe_sound henv h2 (consEnv x ρ) (CtxSat_push hρ hx)).1),
        wSet_congr hdeq fun x hx => (defEqLe_sound henv h2 (consEnv x ρ) (CtxSat_push hρ hx)).2⟩
  | .congSum hl1 hl2 h1 h2 => fun ρ hρ => by
      let ⟨ha1, haeq⟩ := defEqLe_sound henv h1 ρ hρ
      let ⟨hb1, hbeq⟩ := defEqLe_sound henv h2 ρ hρ
      have hmax := max_le_three hl1 hl2
      exact ⟨sumSet_mem_ULevel hmax (ULevel_sub (le_max_left_u64 _ _) hmax ha1)
          (ULevel_sub (le_max_right_u64 _ _) hmax hb1),
        by simp [eval, haeq, hbeq]⟩
  | .congId hlv _ h2 h3 => fun ρ hρ =>
      ⟨idSet_mem_ULevel hlv _ _,
       by simp [eval, (defEqLe_sound henv h2 ρ hρ).2, (defEqLe_sound henv h3 ρ hρ).2]⟩
  | .congSEq hlv _ h2 h3 => fun ρ hρ =>
      ⟨idSet_mem_ULevel hlv _ _,
       by simp [eval, (defEqLe_sound henv h2 ρ hρ).2, (defEqLe_sound henv h3 ρ hρ).2]⟩
  | .congSquash hlv h1 => fun ρ hρ =>
      ⟨squashSet_mem_ULevel hlv _, by simp [eval, (defEqLe_sound henv h1 ρ hρ).2]⟩
  | .congWf hl h1 h2 _ => fun ρ hρ => by
      let ⟨hs1, hseq⟩ := defEqLe_sound henv h1 ρ hρ
      exact ⟨wfSet_mem_ULevel (level_le2_le3 hl) _ hs1,
        wfSet_congr hseq fun x hx =>
          congrArg toNatSet (defEqLe_sound henv h2 (consEnv x ρ) (CtxSat_push hρ hx)).2⟩
  | .congApp h1 h2 _ => fun ρ hρ => by
      let ⟨hf1, hfeq⟩ := defEqLe_sound henv h1 ρ hρ
      let ⟨ha1, haeq⟩ := defEqLe_sound henv h2 ρ hρ
      exact ⟨by rw [eval_subst]; exact appSet_mem hf1 ha1, by simp [eval, hfeq, haeq]⟩
  | .congFst h1 => fun ρ hρ => by
      let ⟨hp1, hpeq⟩ := defEqLe_sound henv h1 ρ hρ
      rcases mem_sigmaSet.mp hp1 with ⟨a, ha, _, _, heq⟩
      exact ⟨by simp [eval, heq, fstSet_pairSet]; exact ha, by simp [eval, hpeq]⟩
  | .congSnd h1 _ => fun ρ hρ => by
      let ⟨hp1, hpeq⟩ := defEqLe_sound henv h1 ρ hρ
      rcases mem_sigmaSet.mp hp1 with ⟨a, _, b, hb, heq⟩
      exact ⟨by rw [eval_subst]; simpa [eval, heq, fstSet_pairSet, sndSet_pairSet] using hb,
             by simp [eval, hpeq]⟩
  | .congSucc h1 => fun ρ hρ => by
      let ⟨hx, heq⟩ := defEqLe_sound henv h1 ρ hρ
      rcases mem_natSet.mp hx with ⟨n, hn⟩
      exact ⟨mem_natSet.mpr ⟨n + 1, by simp [eval, hn, natOfNat]⟩, by simp [eval, heq]⟩
  | .congInl h1 h2 _ => fun ρ hρ =>
      ⟨hasTypeLe_sound henv h2 ρ hρ, by simp [eval, (defEqLe_sound henv h1 ρ hρ).2]⟩
  | .congInr h1 h2 _ => fun ρ hρ =>
      ⟨hasTypeLe_sound henv h2 ρ hρ, by simp [eval, (defEqLe_sound henv h1 ρ hρ).2]⟩
  | .congRefl _ h2 _ => fun ρ hρ => ⟨hasTypeLe_sound henv h2 ρ hρ, rfl⟩
  | .congSup h1 h2 h3 _ => fun ρ hρ =>
      ⟨hasTypeLe_sound henv h3 ρ hρ,
       by simp [eval, (defEqLe_sound henv h1 ρ hρ).2, (defEqLe_sound henv h2 ρ hρ).2]⟩
  | .congSupf _ h1 h2 h3 _ => fun ρ hρ =>
      ⟨hasTypeLe_sound henv h3 ρ hρ,
       by simp [eval, (defEqLe_sound henv h1 ρ hρ).2, (defEqLe_sound henv h2 ρ hρ).2]⟩
  | .congElimEmpty _ _ h1 _ _ => fun ρ hρ => absurd (defEqLe_sound henv h1 ρ hρ).1 mem_emptySet
  | .congElimSEmpty _ _ h1 _ _ _ => fun ρ hρ => absurd (hasTypeLe_sound henv h1 ρ hρ) mem_emptySet
  | .congUnsquashEmpty _ h1 _ => fun ρ hρ => by
      rcases mem_squashSet.mp (hasTypeLe_sound henv h1 ρ hρ) with ⟨⟨_, hx⟩, _⟩
      exact absurd hx mem_emptySet
  | .congCase _ _ _ _ _ h3 _ h5 h6 _ => fun ρ hρ => by
      let ⟨hs1, hseq⟩ := defEqLe_sound henv h3 ρ hρ
      rcases mem_sumSet.mp hs1 with ⟨x, hx, heq⟩ | ⟨y, hy, heq⟩
      · let ⟨hcl1, hcleq⟩ := defEqLe_sound henv h5 (consEnv x ρ) (CtxSat_push hρ hx)
        simp only [eval, eval_subst, eval_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv] at hcl1
        exact ⟨by rw [eval_subst]; simpa [eval, heq, caseSet_inl] using hcl1,
               by simp [eval, ← hseq, heq, caseSet_inl, hcleq]⟩
      · let ⟨hcr1, hcreq⟩ := defEqLe_sound henv h6 (consEnv y ρ) (CtxSat_push hρ hy)
        simp only [eval, eval_subst, eval_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv] at hcr1
        exact ⟨by rw [eval_subst]; simpa [eval, heq, caseSet_inr] using hcr1,
               by simp [eval, ← hseq, heq, caseSet_inr, hcreq]⟩
  | .congElimNat _ h1 _ h3 h4 _ => fun ρ hρ => by
      let ⟨hs1, hseq⟩ := defEqLe_sound henv h1 ρ hρ
      rcases mem_natSet.mp hs1 with ⟨n, hn⟩
      rw [eval_subst]; simp only [eval, ← hseq, hn]
      clear hn hs1 hseq
      induction n with
      | zero =>
        let ⟨hb1, hbeq⟩ := defEqLe_sound henv h3 ρ hρ
        rw [eval_subst] at hb1
        exact ⟨by simpa [eval, elimNatSet_zero] using hb1, by simp [elimNatSet_zero, hbeq]⟩
      | succ k ih =>
        let ⟨ih_mem, ih_eq⟩ := ih
        change elimNatSet _ _ (succSet (natOfNat k)) ∈' _ ∧
               elimNatSet _ _ (succSet (natOfNat k)) = elimNatSet _ _ (succSet (natOfNat k))
        rw [elimNatSet_succ, elimNatSet_succ]
        let ⟨hst1, hsteq⟩ := defEqLe_sound henv h4
          (consEnv _ (consEnv (natOfNat k) ρ))
          (CtxSat_push (CtxSat_push hρ (mem_natSet.mpr ⟨k, rfl⟩)) ih_mem)
        simp only [eval, eval_subst, eval_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv] at hst1
        exact ⟨hst1, by rw [hsteq, ih_eq]⟩
  | .congJ _ _ _ _ h3 _ h5 _ => fun ρ hρ => by
      let ⟨heq_mem, _⟩ := defEqLe_sound henv h3 ρ hρ
      rcases mem_idSet.mp heq_mem with ⟨hlr, hu⟩
      let ⟨hc1, hceq⟩ := defEqLe_sound henv h5 ρ hρ
      rw [eval_subst2] at hc1 ⊢
      exact ⟨by simpa [eval, hlr, hu] using hc1, hceq⟩
  | .congElimW _ _ _ _ _ h3 _ h5 _ => fun ρ hρ => by
      let ⟨hs1, hseq⟩ := defEqLe_sound henv h3 ρ hρ
      rw [eval_subst]; simp only [eval, ← hseq]
      refine wSet_ind (fun z =>
          elimWSet (fun a f ih => eval ev _ (consEnv ih (consEnv f (consEnv a ρ)))) z ∈' eval ev _ (consEnv z ρ) ∧
          elimWSet (fun a f ih => eval ev _ (consEnv ih (consEnv f (consEnv a ρ)))) z =
          elimWSet (fun a f ih => eval ev _ (consEnv ih (consEnv f (consEnv a ρ)))) z) ?_ _ hs1
      intro a ha f hf ih
      rw [elimWSet_pairSet, elimWSet_pairSet]
      rcases mem_piSet.mp hf with ⟨g, _, rfl⟩
      rw [domSet_lamSet]
      have hih1 : lamSet (eval ev _ (consEnv a ρ)) (fun b => elimWSet _ (appSet (lamSet _ g) b)) ∈'
          piSet (eval ev _ (consEnv a ρ)) (fun b => eval ev _ (consEnv (appSet (lamSet _ g) b) ρ)) :=
        lamSet_mem_piSet fun b hb => (ih b hb).1
      have hih_eq : lamSet (eval ev _ (consEnv a ρ)) (fun b => elimWSet _ (appSet (lamSet _ g) b)) =
          lamSet (eval ev _ (consEnv a ρ)) (fun b => elimWSet _ (appSet (lamSet _ g) b)) :=
        lamSet_congr rfl fun b hb => (ih b hb).2
      let ⟨hst1, hsteq⟩ := defEqLe_sound henv h5 _ (elimW_ctxSat hρ ha hf hih1)
      simp only [eval, eval_subst, eval_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv] at hst1
      exact ⟨hst1, by rw [hsteq, hih_eq]⟩
  | @DefEqLe.congElimWf _ _ l m1 st1 s1 m2 st2 s2 shape arity _ _ _ _ h2 h3 _ h5 _ => fun ρ hρ => by
      let ⟨hs1, hseq⟩ := defEqLe_sound henv h3 ρ hρ
      rw [eval_subst]; simp only [eval, ← hseq]
      refine wfSet_ind (fun z =>
          elimWfSet (fun a cs ih => eval ev st1 (consEnv ih (consEnv cs (consEnv a ρ)))) z ∈' eval ev m1 (consEnv z ρ) ∧
          elimWfSet (fun a cs ih => eval ev st1 (consEnv ih (consEnv cs (consEnv a ρ)))) z =
          elimWfSet (fun a cs ih => eval ev st2 (consEnv ih (consEnv cs (consEnv a ρ)))) z) ?_ _ hs1
      intro a ha cs hcs ih
      rcases mem_natSet.mp (hasTypeLe_sound henv h2 (consEnv a ρ) (CtxSat_push hρ ha)) with ⟨n, hn⟩
      have hto : toNatSet (eval ev arity (consEnv a ρ)) = n := by rw [hn, toNatSet_natOfNat]
      rw [hto] at hcs ih
      rw [elimWfSet_pairSet, elimWfSet_pairSet, vecLen_of_mem_vecSet n cs hcs]
      have hih1 : lamSet (finSet n)
          (fun idx => elimWfSet (fun a cs ih => eval ev st1 (consEnv ih (consEnv cs (consEnv a ρ)))) (nthSet n cs idx)) ∈'
          piSet (finSet n) (fun idx => eval ev m1 (consEnv (nthSet n cs idx) ρ)) :=
        lamSet_mem_piSet fun idx hidx => (ih idx hidx).1
      have hih_eq : lamSet (finSet n)
          (fun idx => elimWfSet (fun a cs ih => eval ev st1 (consEnv ih (consEnv cs (consEnv a ρ)))) (nthSet n cs idx)) =
          lamSet (finSet n)
          (fun idx => elimWfSet (fun a cs ih => eval ev st2 (consEnv ih (consEnv cs (consEnv a ρ)))) (nthSet n cs idx)) :=
        lamSet_congr rfl fun idx hidx => (ih idx hidx).2
      let ⟨hst1, hsteq⟩ := defEqLe_sound henv h5 _ (elimWf_ctxSat hρ ha hn hcs hih1)
      simp only [eval, eval_subst, eval_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv] at hst1
      exact ⟨hst1, by rw [hsteq, hih_eq]⟩

end

-- ---- Logical Consistency & No-Confusion Corollaries ----

/-- **Logical consistency (`Empty`)**: no closed term inhabits `Empty l` for any `l`. -/
theorem empty_uninhabited (e : Expr) (l : Level) :
    ¬ HasTypeLe {} #[] e (.empty l) := by
  intro h
  have hm := hasTypeLe_sound EnvSat_empty h (fun _ => emptySet) (CtxSat_nil _ _)
  exact mem_emptySet hm

/-- **Logical consistency (`Empty 0`)**: no closed term inhabits `Empty 0`. -/
theorem empty0_uninhabited (e : Expr) :
    ¬ HasTypeLe {} #[] e (.empty 0) :=
  empty_uninhabited e 0

/-- **Logical consistency (`SEmpty`)**: no closed term inhabits `SEmpty l` for any `l`. -/
theorem sEmpty_uninhabited (e : Expr) (l : Level) :
    ¬ HasTypeLe {} #[] e (.sEmpty l) := by
  intro h
  have hm := hasTypeLe_sound EnvSat_empty h (fun _ => emptySet) (CtxSat_nil _ _)
  exact mem_emptySet hm

/-- **Logical consistency (`SEmpty 0`)**: no closed term inhabits `SEmpty 0`. -/
theorem sEmpty0_uninhabited (e : Expr) :
    ¬ HasTypeLe {} #[] e (.sEmpty 0) :=
  sEmpty_uninhabited e 0

/-- **Nat no-confusion**: `zero` is not definitionally equal to `succ n` in the empty context. -/
theorem nat_zero_ne_succ (n : Expr) :
    ¬ DefEqLe {} #[] .nat .zero (.succ n) := by
  intro h
  have heq := (defEqLe_sound EnvSat_empty h (fun _ => emptySet) (CtxSat_nil _ _)).2
  exact pairSet_ne_empty unitSet (eval (fun _ => emptySet) n (fun _ => emptySet)) heq.symm

/-- **Universe distinctness**: distinct bounded sorts `l1 ≠ l2` (`l1, l2 ≤ 2`) are not
    definitionally equal types in the empty context. -/
theorem sort_levels_distinct (l1 l2 : Level) (h1 : l1 ≤ 2) (h2 : l2 ≤ 2) (hne : l1 ≠ l2) :
    ¬ DefEqTyLe {} #[] (.sort l1) (.sort l2) := by
  intro h
  have heq : ULevel l1 = ULevel l2 :=
    defEqTyLe_sound EnvSat_empty h (fun _ => emptySet) (CtxSat_nil _ _)
  have hn1 : l1.toNat ≤ 2 := UInt64.le_iff_toNat_le.mp h1
  have hn2 : l2.toNat ≤ 2 := UInt64.le_iff_toNat_le.mp h2
  have hneN : l1.toNat ≠ l2.toNat := fun he => hne (UInt64.toNat_inj.mp he)
  have hcases : (l1.toNat = 0 ∨ l1.toNat = 1 ∨ l1.toNat = 2) ∧
                (l2.toNat = 0 ∨ l2.toNat = 1 ∨ l2.toNat = 2) := by omega
  have h02 : U0 ∈' U2 := U1_sub_U2 U0_mem_U1
  rcases hcases with ⟨c1 | c1 | c1, c2 | c2 | c2⟩ <;> simp only [ULevel, c1, c2] at heq
  all_goals first
    | omega
    | exact mem_irrefl U0 (heq ▸ U0_mem_U1)
    | exact mem_irrefl U0 (heq.symm ▸ U0_mem_U1)
    | exact mem_irrefl U1 (heq ▸ U1_mem_U2)
    | exact mem_irrefl U1 (heq.symm ▸ U1_mem_U2)
    | exact mem_irrefl U0 (heq ▸ h02)
    | exact mem_irrefl U0 (heq.symm ▸ h02)

end CoreKernel.Spec.Consistency
