import CoreKernel.Check
import CoreKernel.Spec.DeBruijn
import CoreKernel.Spec.Consistency

/-!
End-to-end logical consistency of executable `checkEnv` with `maxLevel = some 3`
and `allowAxioms = false` (closing Gap A3: bridging `CoreKernel.Check` directly
into `Consistency.lean`'s `ZFSet.{4}` set-theoretic model).

Architecture:
We build a **Tarski-coded universe interpretation** directly inside `ZFSet.{4}`
(reusing `U0 ∈ U1 ∈ U2 ∈ U3` and every set former from `Consistency.lean`):
- Every type former maps to a tagged code `cUnit l`, `cEmpty l`, `cSEmpty l`,
  `cNat`, `cSort l := (4, ULevel l)`, `cPi A B`, `cSigma A B`, `cSum A B`,
  `cId A a b`, `cSEq A a b`, `cSquash A`, `cW A B`, `cWf l A ar`.
- A single `wf_memTC.fix` decoding function `El : ZFSet.{4} → ZFSet.{4}` maps
  each code to its set of inhabitants, satisfying:
  1. `El_mem_ULevel`: `c ∈' ULevel l → El c ∈' ULevel l` for ALL `c ∈' ULevel l`
     (thanks to `cSort l = (4, ULevel l)`).
  2. **Unconditional injectivity of all 13 type formers** (even when empty!)
     directly from `pairSet_inj`, eliminating any need to duplicate
     `DomainModel.lean` or `Fundamental.lean`.
- A single non-mutual semantic typing judgment `SemTyped` (with semantic
  type-code equality conversion `convSem`) then yields:
  - semantic type uniqueness (`semTyped_type_unique`),
  - soundness of `whnf` and `unfoldHeadOnce`,
  - strong-induction soundness of all 10 mutually recursive functions in
    `CoreKernel.Check`,
  - and unconditional consistency of `checkEnv` with `maxLevel = some 3` and
    `allowAxioms = false` (`checkEnv_le3_consistent`, `checkEnv_le3_no_empty`,
    `checkEnv_le3_no_sEmpty`).

Zero `sorry`, zero custom axioms (only `[propext, Classical.choice, Quot.sound]`).
-/

namespace CoreKernel.Spec.CheckConsistency

open CoreKernel
open CoreKernel.Spec
open CoreKernel.Spec.Consistency
open CoreKernel.Spec.Consistency.ZFSet

attribute [local instance] Classical.propDecidable

-- ============================================================================
-- Section 1: Transitivity & Closure of `ULevel l` and Tarski Codes in `ZFSet.{4}`
-- ============================================================================

private theorem mem_of_mem_ulift.{u, v} {x : ZFSet.{max u v}} {y : ZFSet.{u}}
    (h : x ∈' y.ulift.{u, v}) : ∃ x0 : ZFSet.{u}, x = x0.ulift.{u, v} := by
  induction x using Quotient.ind with
  | _ px =>
    induction y using Quotient.ind with
    | _ py =>
      cases py with
      | mk α A =>
        rcases h with ⟨a, ha⟩
        exact ⟨ZFSet.mk (A a.down), Quotient.sound ha⟩

theorem ULevel_mem_trans {l : Level} (hl : l ≤ 3) {x y : ZFSet.{4}}
    (hy : y ∈' ULevel l) (hxy : x ∈' y) : x ∈' ULevel l := by
  have hlt : l.toNat ≤ 3 := UInt64.le_iff_toNat_le.mp hl
  have hcases : l.toNat = 0 ∨ l.toNat = 1 ∨ l.toNat = 2 ∨ l.toNat = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · simp only [ULevel, h0] at hy ⊢
    rcases mem_U0.mp hy with ⟨y0, rfl⟩
    exact mem_U0.mpr (mem_of_mem_ulift hxy)
  · simp only [ULevel, h1] at hy ⊢
    rcases mem_U1.mp hy with ⟨y0, rfl⟩
    exact mem_U1.mpr (mem_of_mem_ulift hxy)
  · simp only [ULevel, h2] at hy ⊢
    rcases mem_U2.mp hy with ⟨y0, rfl⟩
    exact mem_U2.mpr (mem_of_mem_ulift hxy)
  · simp only [ULevel, h3] at hy ⊢
    rcases mem_U3.mp hy with ⟨y0, rfl⟩
    exact mem_U3.mpr (mem_of_mem_ulift hxy)

theorem ULevel_memTC {l : Level} (hl : l ≤ 3) {x y : ZFSet.{4}}
    (hy : y ∈' ULevel l) (h : MemTC x y) : x ∈' ULevel l := by
  induction h with
  | single hxy => exact ULevel_mem_trans hl hy hxy
  | trans _ _ ih1 ih2 => exact ih1 (ih2 hy)

theorem natOfNat_mem_U0 (n : Nat) : natOfNat.{4} n ∈' U0 :=
  ULevel_mem_trans (l := 0) (by decide) natSet_mem_U0 (mem_natSet.mpr ⟨n, rfl⟩)

theorem natOfNat_mem_ULevel {l : Level} (hl : l ≤ 3) (n : Nat) :
    natOfNat.{4} n ∈' ULevel l :=
  ULevel_sub (l1 := 0) (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hl (natOfNat_mem_U0 n)

theorem pairSet_mem_ULevel {l : Level} (hl : l ≤ 3) {a b : ZFSet.{4}}
    (ha : a ∈' ULevel l) (hb : b ∈' ULevel l) : pairSet a b ∈' ULevel l := by
  have hlt : l.toNat ≤ 3 := UInt64.le_iff_toNat_le.mp hl
  have hcases : l.toNat = 0 ∨ l.toNat = 1 ∨ l.toNat = 2 ∨ l.toNat = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · simp only [ULevel, h0] at ha hb ⊢
    rcases mem_U0.mp ha with ⟨a0, rfl⟩; rcases mem_U0.mp hb with ⟨b0, rfl⟩
    exact mem_U0.mpr ⟨pairSet a0 b0, (ulift_pairSet a0 b0).symm⟩
  · simp only [ULevel, h1] at ha hb ⊢
    rcases mem_U1.mp ha with ⟨a0, rfl⟩; rcases mem_U1.mp hb with ⟨b0, rfl⟩
    exact mem_U1.mpr ⟨pairSet a0 b0, (ulift_pairSet a0 b0).symm⟩
  · simp only [ULevel, h2] at ha hb ⊢
    rcases mem_U2.mp ha with ⟨a0, rfl⟩; rcases mem_U2.mp hb with ⟨b0, rfl⟩
    exact mem_U2.mpr ⟨pairSet a0 b0, (ulift_pairSet a0 b0).symm⟩
  · simp only [ULevel, h3] at ha hb ⊢
    rcases mem_U3.mp ha with ⟨a0, rfl⟩; rcases mem_U3.mp hb with ⟨b0, rfl⟩
    exact mem_U3.mpr ⟨pairSet a0 b0, (ulift_pairSet a0 b0).symm⟩

private theorem mem_ulift_iff.{u, v} {a A : ZFSet.{u}} :
    a.ulift.{u, v} ∈' A.ulift.{u, v} ↔ a ∈' A := by
  induction a using Quotient.ind with
  | _ pa =>
    induction A using Quotient.ind with
    | _ pA =>
      cases pA with
      | mk α F =>
        constructor
        · rintro ⟨x, hx⟩; exact ⟨x.down, PSet.ulift_equiv_iff.mp hx⟩
        · rintro ⟨x, hx⟩; exact ⟨ULift.up x, PSet.ulift_equiv_iff.mpr hx⟩

private theorem lamSet_mem_ulift_aux.{u, v} (A0 : ZFSet.{u}) (g : ZFSet.{max u v} → ZFSet.{max u v})
    (hg : ∀ x, x ∈' A0.ulift.{u, v} → ∃ y0 : ZFSet.{u}, g x = y0.ulift.{u, v}) :
    ∃ f0 : ZFSet.{u}, lamSet (A0.ulift.{u, v}) g = f0.ulift.{u, v} := by
  let g0 : ZFSet.{u} → ZFSet.{u} := fun x0 =>
    if h : x0.ulift.{u, v} ∈' A0.ulift.{u, v} then Classical.choose (hg x0.ulift.{u, v} h)
    else emptySet
  refine ⟨lamSet A0 g0, ?_⟩
  rw [ulift_lamSet A0 g0 g]
  intro a ha
  have ha' : a.ulift.{u, v} ∈' A0.ulift.{u, v} := mem_ulift_iff.mpr ha
  simp only [g0, ha', ↓reduceDIte]
  exact (Classical.choose_spec (hg a.ulift.{u, v} ha')).symm

theorem lamSet_mem_ULevel {l : Level} (hl : l ≤ 3) {A : ZFSet.{4}} {g : ZFSet.{4} → ZFSet.{4}}
    (hA : A ∈' ULevel l) (hg : ∀ x, x ∈' A → g x ∈' ULevel l) :
    lamSet A g ∈' ULevel l := by
  have hlt : l.toNat ≤ 3 := UInt64.le_iff_toNat_le.mp hl
  have hcases : l.toNat = 0 ∨ l.toNat = 1 ∨ l.toNat = 2 ∨ l.toNat = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · simp only [ULevel, h0] at hA hg ⊢
    rcases mem_U0.mp hA with ⟨A0, rfl⟩
    exact mem_U0.mpr (lamSet_mem_ulift_aux A0 g fun x hx => mem_U0.mp (hg x hx))
  · simp only [ULevel, h1] at hA hg ⊢
    rcases mem_U1.mp hA with ⟨A0, rfl⟩
    exact mem_U1.mpr (lamSet_mem_ulift_aux A0 g fun x hx => mem_U1.mp (hg x hx))
  · simp only [ULevel, h2] at hA hg ⊢
    rcases mem_U2.mp hA with ⟨A0, rfl⟩
    exact mem_U2.mpr (lamSet_mem_ulift_aux A0 g fun x hx => mem_U2.mp (hg x hx))
  · simp only [ULevel, h3] at hA hg ⊢
    rcases mem_U3.mp hA with ⟨A0, rfl⟩
    exact mem_U3.mpr (lamSet_mem_ulift_aux A0 g fun x hx => mem_U3.mp (hg x hx))

-- ---- Tarski decoding function `El : ZFSet.{4} → ZFSet.{4}` ----

private theorem memTC_fstSet_of_isPair.{u} {p : ZFSet.{u}} (h : ∃ a b, p = pairSet a b) :
    MemTC (fstSet p) p := by
  rcases h with ⟨a, b, rfl⟩
  rw [fstSet_pairSet]; exact memTC_pairSet_left a b

private theorem memTC_sndSet_of_isPair.{u} {p : ZFSet.{u}} (h : ∃ a b, p = pairSet a b) :
    MemTC (sndSet p) p := by
  rcases h with ⟨a, b, rfl⟩
  rw [sndSet_pairSet]; exact memTC_pairSet_right a b

private noncomputable def ElStep (c : ZFSet.{4}) (rec : ∀ y, MemTC y c → ZFSet.{4}) : ZFSet.{4} :=
  if h : ∃ t p, c = pairSet t p then
    let t := fstSet c
    let p := sndSet c
    have hp_lt : MemTC p c := memTC_sndSet_of_isPair h
    if t = natOfNat 0 then unitSet
    else if t = natOfNat 1 then emptySet
    else if t = natOfNat 2 then emptySet
    else if t = natOfNat 3 then natSet
    else if t = natOfNat 4 then p
    else if t = natOfNat 5 then
      if hp : ∃ A B, p = pairSet A B then
        have hA_lt : MemTC (fstSet p) c := .trans (memTC_fstSet_of_isPair hp) hp_lt
        have hB_lt : MemTC (sndSet p) c := .trans (memTC_sndSet_of_isPair hp) hp_lt
        piSet (rec (fstSet p) hA_lt) (fun x =>
          if hx : x ∈' domSet (sndSet p) then rec (appSet (sndSet p) x) (.trans (appSet_memTC hx) hB_lt)
          else emptySet)
      else emptySet
    else if t = natOfNat 6 then
      if hp : ∃ A B, p = pairSet A B then
        have hA_lt : MemTC (fstSet p) c := .trans (memTC_fstSet_of_isPair hp) hp_lt
        have hB_lt : MemTC (sndSet p) c := .trans (memTC_sndSet_of_isPair hp) hp_lt
        sigmaSet (rec (fstSet p) hA_lt) (fun x =>
          if hx : x ∈' domSet (sndSet p) then rec (appSet (sndSet p) x) (.trans (appSet_memTC hx) hB_lt)
          else emptySet)
      else emptySet
    else if t = natOfNat 7 then
      if hp : ∃ A B, p = pairSet A B then
        have hA_lt : MemTC (fstSet p) c := .trans (memTC_fstSet_of_isPair hp) hp_lt
        have hB_lt : MemTC (sndSet p) c := .trans (memTC_sndSet_of_isPair hp) hp_lt
        sumSet (rec (fstSet p) hA_lt) (rec (sndSet p) hB_lt)
      else emptySet
    else if t = natOfNat 8 then
      if _ : ∃ A ab, p = pairSet A ab then
        let ab := sndSet p
        if _ : ∃ a b, ab = pairSet a b then idSet (fstSet ab) (sndSet ab)
        else emptySet
      else emptySet
    else if t = natOfNat 9 then
      if _ : ∃ A ab, p = pairSet A ab then
        let ab := sndSet p
        if _ : ∃ a b, ab = pairSet a b then idSet (fstSet ab) (sndSet ab)
        else emptySet
      else emptySet
    else if t = natOfNat 10 then
      squashSet (rec p hp_lt)
    else if t = natOfNat 11 then
      if hp : ∃ A B, p = pairSet A B then
        have hA_lt : MemTC (fstSet p) c := .trans (memTC_fstSet_of_isPair hp) hp_lt
        have hB_lt : MemTC (sndSet p) c := .trans (memTC_sndSet_of_isPair hp) hp_lt
        wSet (rec (fstSet p) hA_lt) (fun x =>
          if hx : x ∈' domSet (sndSet p) then rec (appSet (sndSet p) x) (.trans (appSet_memTC hx) hB_lt)
          else emptySet)
      else emptySet
    else if t = natOfNat 12 then
      if hp : ∃ ltag q, p = pairSet ltag q then
        let q := sndSet p
        have hq_lt : MemTC q c := .trans (memTC_sndSet_of_isPair hp) hp_lt
        if hq : ∃ A ar, q = pairSet A ar then
          have hA_lt : MemTC (fstSet q) c := .trans (memTC_fstSet_of_isPair hq) hq_lt
          wfSet (rec (fstSet q) hA_lt) (fun a => toNatSet (appSet (sndSet q) a))
        else emptySet
      else emptySet
    else emptySet
  else emptySet

/-- Tarski decoding of type codes in `ZFSet.{4}`, defined by well-founded
    recursion on `MemTC`. Tag assignments:
    0 = Unit, 1 = Empty, 2 = SEmpty, 3 = Nat, 4 = Sort (`(4, ULevel l)`),
    5 = Pi, 6 = Sigma, 7 = Sum, 8 = Id, 9 = SEq, 10 = Squash, 11 = W, 12 = Wf. -/
noncomputable def El : ZFSet.{4} → ZFSet.{4} :=
  wf_memTC.fix ElStep

private theorem El_eq_ElStep (c : ZFSet.{4}) : El c = ElStep c (fun y _ => El y) :=
  WellFounded.fix_eq wf_memTC ElStep c

-- ---- Tarski Type Code Constructors ----

noncomputable def cUnit (l : Level) : ZFSet.{4} := pairSet (natOfNat 0) (natOfNat l.toNat)
noncomputable def cEmpty (l : Level) : ZFSet.{4} := pairSet (natOfNat 1) (natOfNat l.toNat)
noncomputable def cSEmpty (l : Level) : ZFSet.{4} := pairSet (natOfNat 2) (natOfNat l.toNat)
noncomputable def cNat : ZFSet.{4} := pairSet (natOfNat 3) emptySet
noncomputable def cSort (l : Level) : ZFSet.{4} := pairSet (natOfNat 4) (ULevel l)
noncomputable def cPi (A : ZFSet.{4}) (B : ZFSet.{4} → ZFSet.{4}) : ZFSet.{4} :=
  pairSet (natOfNat 5) (pairSet A (lamSet (El A) B))
noncomputable def cSigma (A : ZFSet.{4}) (B : ZFSet.{4} → ZFSet.{4}) : ZFSet.{4} :=
  pairSet (natOfNat 6) (pairSet A (lamSet (El A) B))
noncomputable def cSum (A B : ZFSet.{4}) : ZFSet.{4} :=
  pairSet (natOfNat 7) (pairSet A B)
noncomputable def cId (A a b : ZFSet.{4}) : ZFSet.{4} :=
  pairSet (natOfNat 8) (pairSet A (pairSet a b))
noncomputable def cSEq (A a b : ZFSet.{4}) : ZFSet.{4} :=
  pairSet (natOfNat 9) (pairSet A (pairSet a b))
noncomputable def cSquash (A : ZFSet.{4}) : ZFSet.{4} :=
  pairSet (natOfNat 10) A
noncomputable def cW (A : ZFSet.{4}) (B : ZFSet.{4} → ZFSet.{4}) : ZFSet.{4} :=
  pairSet (natOfNat 11) (pairSet A (lamSet (El A) B))
noncomputable def cWf (l : Level) (A : ZFSet.{4}) (ar : ZFSet.{4} → ZFSet.{4}) : ZFSet.{4} :=
  pairSet (natOfNat 12) (pairSet (natOfNat l.toNat) (pairSet A (lamSet (El A) ar)))

private theorem natOfNat_ne {m n : Nat} (h : m ≠ n) : natOfNat.{4} m ≠ natOfNat.{4} n :=
  fun heq => h (natOfNat_inj heq)

private theorem El_pairSet_step (t p : ZFSet.{4}) :
    El (pairSet t p) =
      if t = natOfNat 0 then unitSet
      else if t = natOfNat 1 then emptySet
      else if t = natOfNat 2 then emptySet
      else if t = natOfNat 3 then natSet
      else if t = natOfNat 4 then p
      else if t = natOfNat 5 then
        if ∃ A B, p = pairSet A B then
          piSet (El (fstSet p)) (fun x => if x ∈' domSet (sndSet p) then El (appSet (sndSet p) x) else emptySet)
        else emptySet
      else if t = natOfNat 6 then
        if ∃ A B, p = pairSet A B then
          sigmaSet (El (fstSet p)) (fun x => if x ∈' domSet (sndSet p) then El (appSet (sndSet p) x) else emptySet)
        else emptySet
      else if t = natOfNat 7 then
        if ∃ A B, p = pairSet A B then
          sumSet (El (fstSet p)) (El (sndSet p))
        else emptySet
      else if t = natOfNat 8 then
        if ∃ A ab, p = pairSet A ab then
          if ∃ a b, sndSet p = pairSet a b then idSet (fstSet (sndSet p)) (sndSet (sndSet p))
          else emptySet
        else emptySet
      else if t = natOfNat 9 then
        if ∃ A ab, p = pairSet A ab then
          if ∃ a b, sndSet p = pairSet a b then idSet (fstSet (sndSet p)) (sndSet (sndSet p))
          else emptySet
        else emptySet
      else if t = natOfNat 10 then
        squashSet (El p)
      else if t = natOfNat 11 then
        if ∃ A B, p = pairSet A B then
          wSet (El (fstSet p)) (fun x => if x ∈' domSet (sndSet p) then El (appSet (sndSet p) x) else emptySet)
        else emptySet
      else if t = natOfNat 12 then
        if ∃ ltag q, p = pairSet ltag q then
          if ∃ A ar, sndSet p = pairSet A ar then
            wfSet (El (fstSet (sndSet p))) (fun a => toNatSet (appSet (sndSet (sndSet p)) a))
          else emptySet
        else emptySet
      else emptySet := by
  rw [El_eq_ElStep, ElStep]
  have hex : ∃ t' p', pairSet t p = pairSet t' p' := ⟨t, p, rfl⟩
  simp only [hex, ↓reduceDIte, fstSet_pairSet, sndSet_pairSet]
  repeat first
    | rfl
    | (split <;> first | rfl | (split <;> first | rfl | split <;> rfl))

-- ---- `El` computation equations for all 13 type formers ----

theorem El_cUnit (l : Level) : El (cUnit l) = unitSet := by
  simp [cUnit, El_pairSet_step]

theorem El_cEmpty (l : Level) : El (cEmpty l) = emptySet := by
  simp [cEmpty, El_pairSet_step, natOfNat_ne (by decide : 1 ≠ 0)]

theorem El_cSEmpty (l : Level) : El (cSEmpty l) = emptySet := by
  simp [cSEmpty, El_pairSet_step, natOfNat_ne (by decide : 2 ≠ 0), natOfNat_ne (by decide : 2 ≠ 1)]

theorem El_cNat : El cNat = natSet := by
  simp [cNat, El_pairSet_step, natOfNat_ne (by decide : 3 ≠ 0),
        natOfNat_ne (by decide : 3 ≠ 1), natOfNat_ne (by decide : 3 ≠ 2)]

theorem El_cSort (l : Level) : El (cSort l) = ULevel l := by
  simp [cSort, El_pairSet_step, natOfNat_ne (by decide : 4 ≠ 0),
        natOfNat_ne (by decide : 4 ≠ 1), natOfNat_ne (by decide : 4 ≠ 2),
        natOfNat_ne (by decide : 4 ≠ 3)]

theorem El_cPi (A : ZFSet.{4}) (B : ZFSet.{4} → ZFSet.{4}) :
    El (cPi A B) = piSet (El A) (fun x => El (B x)) := by
  rw [cPi, El_pairSet_step]
  have hp : ∃ A' B', pairSet A (lamSet (El A) B) = pairSet A' B' := ⟨A, lamSet (El A) B, rfl⟩
  simp only [natOfNat_ne (by decide : 5 ≠ 0), natOfNat_ne (by decide : 5 ≠ 1),
             natOfNat_ne (by decide : 5 ≠ 2), natOfNat_ne (by decide : 5 ≠ 3),
             natOfNat_ne (by decide : 5 ≠ 4), hp, ↓reduceIte, fstSet_pairSet, sndSet_pairSet]
  apply piSet_congr rfl
  intro x hx
  simp only [domSet_lamSet, hx, ↓reduceIte, appSet_lamSet hx]

theorem El_cSigma (A : ZFSet.{4}) (B : ZFSet.{4} → ZFSet.{4}) :
    El (cSigma A B) = sigmaSet (El A) (fun x => El (B x)) := by
  rw [cSigma, El_pairSet_step]
  have hp : ∃ A' B', pairSet A (lamSet (El A) B) = pairSet A' B' := ⟨A, lamSet (El A) B, rfl⟩
  simp only [natOfNat_ne (by decide : 6 ≠ 0), natOfNat_ne (by decide : 6 ≠ 1),
             natOfNat_ne (by decide : 6 ≠ 2), natOfNat_ne (by decide : 6 ≠ 3),
             natOfNat_ne (by decide : 6 ≠ 4), natOfNat_ne (by decide : 6 ≠ 5),
             hp, ↓reduceIte, fstSet_pairSet, sndSet_pairSet]
  apply sigmaSet_congr rfl
  intro x hx
  simp only [domSet_lamSet, hx, ↓reduceIte, appSet_lamSet hx]

theorem El_cSum (A B : ZFSet.{4}) : El (cSum A B) = sumSet (El A) (El B) := by
  rw [cSum, El_pairSet_step]
  have hp : ∃ A' B', pairSet A B = pairSet A' B' := ⟨A, B, rfl⟩
  simp only [natOfNat_ne (by decide : 7 ≠ 0), natOfNat_ne (by decide : 7 ≠ 1),
             natOfNat_ne (by decide : 7 ≠ 2), natOfNat_ne (by decide : 7 ≠ 3),
             natOfNat_ne (by decide : 7 ≠ 4), natOfNat_ne (by decide : 7 ≠ 5),
             natOfNat_ne (by decide : 7 ≠ 6), hp, ↓reduceIte, fstSet_pairSet, sndSet_pairSet]

theorem El_cId (A a b : ZFSet.{4}) : El (cId A a b) = idSet a b := by
  rw [cId, El_pairSet_step]
  have hp : ∃ A' ab', pairSet A (pairSet a b) = pairSet A' ab' := ⟨A, pairSet a b, rfl⟩
  have hab : ∃ a' b', pairSet a b = pairSet a' b' := ⟨a, b, rfl⟩
  simp only [natOfNat_ne (by decide : 8 ≠ 0), natOfNat_ne (by decide : 8 ≠ 1),
             natOfNat_ne (by decide : 8 ≠ 2), natOfNat_ne (by decide : 8 ≠ 3),
             natOfNat_ne (by decide : 8 ≠ 4), natOfNat_ne (by decide : 8 ≠ 5),
             natOfNat_ne (by decide : 8 ≠ 6), natOfNat_ne (by decide : 8 ≠ 7),
             hp, hab, ↓reduceIte, fstSet_pairSet, sndSet_pairSet]

theorem El_cSEq (A a b : ZFSet.{4}) : El (cSEq A a b) = idSet a b := by
  rw [cSEq, El_pairSet_step]
  have hp : ∃ A' ab', pairSet A (pairSet a b) = pairSet A' ab' := ⟨A, pairSet a b, rfl⟩
  have hab : ∃ a' b', pairSet a b = pairSet a' b' := ⟨a, b, rfl⟩
  simp only [natOfNat_ne (by decide : 9 ≠ 0), natOfNat_ne (by decide : 9 ≠ 1),
             natOfNat_ne (by decide : 9 ≠ 2), natOfNat_ne (by decide : 9 ≠ 3),
             natOfNat_ne (by decide : 9 ≠ 4), natOfNat_ne (by decide : 9 ≠ 5),
             natOfNat_ne (by decide : 9 ≠ 6), natOfNat_ne (by decide : 9 ≠ 7),
             natOfNat_ne (by decide : 9 ≠ 8), hp, hab, ↓reduceIte, fstSet_pairSet, sndSet_pairSet]

theorem El_cSquash (A : ZFSet.{4}) : El (cSquash A) = squashSet (El A) := by
  rw [cSquash, El_pairSet_step]
  simp only [natOfNat_ne (by decide : 10 ≠ 0), natOfNat_ne (by decide : 10 ≠ 1),
             natOfNat_ne (by decide : 10 ≠ 2), natOfNat_ne (by decide : 10 ≠ 3),
             natOfNat_ne (by decide : 10 ≠ 4), natOfNat_ne (by decide : 10 ≠ 5),
             natOfNat_ne (by decide : 10 ≠ 6), natOfNat_ne (by decide : 10 ≠ 7),
             natOfNat_ne (by decide : 10 ≠ 8), natOfNat_ne (by decide : 10 ≠ 9), ↓reduceIte]

theorem El_cW (A : ZFSet.{4}) (B : ZFSet.{4} → ZFSet.{4}) :
    El (cW A B) = wSet (El A) (fun x => El (B x)) := by
  rw [cW, El_pairSet_step]
  have hp : ∃ A' B', pairSet A (lamSet (El A) B) = pairSet A' B' := ⟨A, lamSet (El A) B, rfl⟩
  simp only [natOfNat_ne (by decide : 11 ≠ 0), natOfNat_ne (by decide : 11 ≠ 1),
             natOfNat_ne (by decide : 11 ≠ 2), natOfNat_ne (by decide : 11 ≠ 3),
             natOfNat_ne (by decide : 11 ≠ 4), natOfNat_ne (by decide : 11 ≠ 5),
             natOfNat_ne (by decide : 11 ≠ 6), natOfNat_ne (by decide : 11 ≠ 7),
             natOfNat_ne (by decide : 11 ≠ 8), natOfNat_ne (by decide : 11 ≠ 9),
             natOfNat_ne (by decide : 11 ≠ 10), hp, ↓reduceIte, fstSet_pairSet, sndSet_pairSet]
  apply wSet_congr rfl
  intro x hx
  simp only [domSet_lamSet, hx, ↓reduceIte, appSet_lamSet hx]

theorem El_cWf (l : Level) (A : ZFSet.{4}) (ar : ZFSet.{4} → ZFSet.{4}) :
    El (cWf l A ar) = wfSet (El A) (fun a => toNatSet (ar a)) := by
  rw [cWf, El_pairSet_step]
  have hp : ∃ ltag q, pairSet (natOfNat l.toNat) (pairSet A (lamSet (El A) ar)) = pairSet ltag q :=
    ⟨natOfNat l.toNat, pairSet A (lamSet (El A) ar), rfl⟩
  have hq : ∃ A' ar', pairSet A (lamSet (El A) ar) = pairSet A' ar' := ⟨A, lamSet (El A) ar, rfl⟩
  simp only [natOfNat_ne (by decide : 12 ≠ 0), natOfNat_ne (by decide : 12 ≠ 1),
             natOfNat_ne (by decide : 12 ≠ 2), natOfNat_ne (by decide : 12 ≠ 3),
             natOfNat_ne (by decide : 12 ≠ 4), natOfNat_ne (by decide : 12 ≠ 5),
             natOfNat_ne (by decide : 12 ≠ 6), natOfNat_ne (by decide : 12 ≠ 7),
             natOfNat_ne (by decide : 12 ≠ 8), natOfNat_ne (by decide : 12 ≠ 9),
             natOfNat_ne (by decide : 12 ≠ 10), natOfNat_ne (by decide : 12 ≠ 11),
             hp, hq, ↓reduceIte, fstSet_pairSet, sndSet_pairSet]
  apply wfSet_congr rfl
  intro a ha
  rw [appSet_lamSet ha]

/-- **Universe closure of `El`**: EVERY set `c ∈' ULevel l` (`l ≤ 3`) decodes
    into `El c ∈' ULevel l` (by well-founded induction on `MemTC`). -/
theorem El_mem_ULevel {l : Level} (hl : l ≤ 3) :
    ∀ c : ZFSet.{4}, c ∈' ULevel l → El c ∈' ULevel l := by
  intro c
  refine wf_memTC.induction (C := fun c => c ∈' ULevel l → El c ∈' ULevel l) c ?_
  intro c ih hc
  rw [El_eq_ElStep, ElStep]
  by_cases hex : ∃ t p, c = pairSet t p
  · simp only [hex, ↓reduceDIte]
    have hp_lt : MemTC (sndSet c) c := memTC_sndSet_of_isPair hex
    have hp_mem : sndSet c ∈' ULevel l := ULevel_memTC hl hc hp_lt
    by_cases h0 : fstSet c = natOfNat 0; · simp only [h0, ↓reduceIte]; exact unitSet_mem_ULevel hl
    simp only [h0, ↓reduceIte]
    by_cases h1 : fstSet c = natOfNat 1; · simp only [h1, ↓reduceIte]; exact emptySet_mem_ULevel hl
    simp only [h1, ↓reduceIte]
    by_cases h2 : fstSet c = natOfNat 2; · simp only [h2, ↓reduceIte]; exact emptySet_mem_ULevel hl
    simp only [h2, ↓reduceIte]
    by_cases h3 : fstSet c = natOfNat 3
    · simp only [h3, ↓reduceIte]; exact ULevel_sub (l1 := 0) (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hl natSet_mem_U0
    simp only [h3, ↓reduceIte]
    by_cases h4 : fstSet c = natOfNat 4; · simp only [h4, ↓reduceIte]; exact hp_mem
    simp only [h4, ↓reduceIte]
    by_cases h5 : fstSet c = natOfNat 5
    · simp only [h5, ↓reduceIte]
      by_cases hp : ∃ A B, sndSet c = pairSet A B
      · simp only [hp, ↓reduceDIte]
        have hA_lt : MemTC (fstSet (sndSet c)) c := .trans (memTC_fstSet_of_isPair hp) hp_lt
        have hB_lt : MemTC (sndSet (sndSet c)) c := .trans (memTC_sndSet_of_isPair hp) hp_lt
        refine piSet_mem_ULevel hl (ih _ hA_lt (ULevel_memTC hl hc hA_lt)) fun x _ => ?_
        by_cases hx : x ∈' domSet (sndSet (sndSet c))
        · simp only [hx, ↓reduceDIte]
          exact ih _ (.trans (appSet_memTC hx) hB_lt) (ULevel_memTC hl hc (.trans (appSet_memTC hx) hB_lt))
        · simp only [hx, ↓reduceDIte]; exact emptySet_mem_ULevel hl
      · simp only [hp, ↓reduceDIte]; exact emptySet_mem_ULevel hl
    simp only [h5, ↓reduceIte]
    by_cases h6 : fstSet c = natOfNat 6
    · simp only [h6, ↓reduceIte]
      by_cases hp : ∃ A B, sndSet c = pairSet A B
      · simp only [hp, ↓reduceDIte]
        have hA_lt : MemTC (fstSet (sndSet c)) c := .trans (memTC_fstSet_of_isPair hp) hp_lt
        have hB_lt : MemTC (sndSet (sndSet c)) c := .trans (memTC_sndSet_of_isPair hp) hp_lt
        refine sigmaSet_mem_ULevel hl (ih _ hA_lt (ULevel_memTC hl hc hA_lt)) fun x _ => ?_
        by_cases hx : x ∈' domSet (sndSet (sndSet c))
        · simp only [hx, ↓reduceDIte]
          exact ih _ (.trans (appSet_memTC hx) hB_lt) (ULevel_memTC hl hc (.trans (appSet_memTC hx) hB_lt))
        · simp only [hx, ↓reduceDIte]; exact emptySet_mem_ULevel hl
      · simp only [hp, ↓reduceDIte]; exact emptySet_mem_ULevel hl
    simp only [h6, ↓reduceIte]
    by_cases h7 : fstSet c = natOfNat 7
    · simp only [h7, ↓reduceIte]
      by_cases hp : ∃ A B, sndSet c = pairSet A B
      · simp only [hp, ↓reduceDIte]
        have hA_lt : MemTC (fstSet (sndSet c)) c := .trans (memTC_fstSet_of_isPair hp) hp_lt
        have hB_lt : MemTC (sndSet (sndSet c)) c := .trans (memTC_sndSet_of_isPair hp) hp_lt
        exact sumSet_mem_ULevel hl
          (ih _ hA_lt (ULevel_memTC hl hc hA_lt))
          (ih _ hB_lt (ULevel_memTC hl hc hB_lt))
      · simp only [hp, ↓reduceDIte]; exact emptySet_mem_ULevel hl
    simp only [h7, ↓reduceIte]
    by_cases h8 : fstSet c = natOfNat 8
    · simp only [h8, ↓reduceIte]
      by_cases hp : ∃ A ab, sndSet c = pairSet A ab
      · simp only [hp, ↓reduceDIte]
        by_cases hab : ∃ a b, sndSet (sndSet c) = pairSet a b
        · simp only [hab, ↓reduceDIte]; exact idSet_mem_ULevel hl _ _
        · simp only [hab, ↓reduceDIte]; exact emptySet_mem_ULevel hl
      · simp only [hp, ↓reduceDIte]; exact emptySet_mem_ULevel hl
    simp only [h8, ↓reduceIte]
    by_cases h9 : fstSet c = natOfNat 9
    · simp only [h9, ↓reduceIte]
      by_cases hp : ∃ A ab, sndSet c = pairSet A ab
      · simp only [hp, ↓reduceDIte]
        by_cases hab : ∃ a b, sndSet (sndSet c) = pairSet a b
        · simp only [hab, ↓reduceDIte]; exact idSet_mem_ULevel hl _ _
        · simp only [hab, ↓reduceDIte]; exact emptySet_mem_ULevel hl
      · simp only [hp, ↓reduceDIte]; exact emptySet_mem_ULevel hl
    simp only [h9, ↓reduceIte]
    by_cases h10 : fstSet c = natOfNat 10
    · simp only [h10, ↓reduceIte]; exact squashSet_mem_ULevel hl _
    simp only [h10, ↓reduceIte]
    by_cases h11 : fstSet c = natOfNat 11
    · simp only [h11, ↓reduceIte]
      by_cases hp : ∃ A B, sndSet c = pairSet A B
      · simp only [hp, ↓reduceDIte]
        have hA_lt : MemTC (fstSet (sndSet c)) c := .trans (memTC_fstSet_of_isPair hp) hp_lt
        have hB_lt : MemTC (sndSet (sndSet c)) c := .trans (memTC_sndSet_of_isPair hp) hp_lt
        refine wSet_mem_ULevel hl (ih _ hA_lt (ULevel_memTC hl hc hA_lt)) fun x _ => ?_
        by_cases hx : x ∈' domSet (sndSet (sndSet c))
        · simp only [hx, ↓reduceDIte]
          exact ih _ (.trans (appSet_memTC hx) hB_lt) (ULevel_memTC hl hc (.trans (appSet_memTC hx) hB_lt))
        · simp only [hx, ↓reduceDIte]; exact emptySet_mem_ULevel hl
      · simp only [hp, ↓reduceDIte]; exact emptySet_mem_ULevel hl
    simp only [h11, ↓reduceIte]
    by_cases h12 : fstSet c = natOfNat 12
    · simp only [h12, ↓reduceIte]
      by_cases hp : ∃ ltag q, sndSet c = pairSet ltag q
      · simp only [hp, ↓reduceDIte]
        have hq_lt : MemTC (sndSet (sndSet c)) c := .trans (memTC_sndSet_of_isPair hp) hp_lt
        by_cases hq : ∃ A ar, sndSet (sndSet c) = pairSet A ar
        · simp only [hq, ↓reduceDIte]
          have hA_lt : MemTC (fstSet (sndSet (sndSet c))) c :=
            .trans (memTC_fstSet_of_isPair hq) hq_lt
          exact wfSet_mem_ULevel hl _ (ih _ hA_lt (ULevel_memTC hl hc hA_lt))
        · simp only [hq, ↓reduceDIte]; exact emptySet_mem_ULevel hl
      · simp only [hp, ↓reduceDIte]; exact emptySet_mem_ULevel hl
    simp only [h12, ↓reduceIte]
    exact emptySet_mem_ULevel hl
  · simp only [hex, ↓reduceDIte]; exact emptySet_mem_ULevel hl

-- ---- Unconditional Injectivity & Code-Congruence Lemmas ----

theorem cPi_inj {A1 A2 : ZFSet.{4}} {B1 B2 : ZFSet.{4} → ZFSet.{4}}
    (h : cPi A1 B1 = cPi A2 B2) :
    A1 = A2 ∧ ∀ x, x ∈' El A1 → B1 x = B2 x := by
  have h1 := (pairSet_inj (pairSet_inj h).2).1
  have h2 := (pairSet_inj (pairSet_inj h).2).2
  refine ⟨h1, fun x hx => ?_⟩
  have := congrArg (fun f => appSet f x) h2
  rw [appSet_lamSet hx, appSet_lamSet (h1 ▸ hx)] at this
  exact this

theorem cSigma_inj {A1 A2 : ZFSet.{4}} {B1 B2 : ZFSet.{4} → ZFSet.{4}}
    (h : cSigma A1 B1 = cSigma A2 B2) :
    A1 = A2 ∧ ∀ x, x ∈' El A1 → B1 x = B2 x := by
  have h1 := (pairSet_inj (pairSet_inj h).2).1
  have h2 := (pairSet_inj (pairSet_inj h).2).2
  refine ⟨h1, fun x hx => ?_⟩
  have := congrArg (fun f => appSet f x) h2
  rw [appSet_lamSet hx, appSet_lamSet (h1 ▸ hx)] at this
  exact this

theorem cSum_inj {A1 B1 A2 B2 : ZFSet.{4}} (h : cSum A1 B1 = cSum A2 B2) :
    A1 = A2 ∧ B1 = B2 :=
  pairSet_inj (pairSet_inj h).2

theorem cId_inj {A1 a1 b1 A2 a2 b2 : ZFSet.{4}} (h : cId A1 a1 b1 = cId A2 a2 b2) :
    A1 = A2 ∧ a1 = a2 ∧ b1 = b2 :=
  let ⟨hA, hab⟩ := pairSet_inj (pairSet_inj h).2
  ⟨hA, pairSet_inj hab⟩

theorem cSEq_inj {A1 a1 b1 A2 a2 b2 : ZFSet.{4}} (h : cSEq A1 a1 b1 = cSEq A2 a2 b2) :
    A1 = A2 ∧ a1 = a2 ∧ b1 = b2 :=
  let ⟨hA, hab⟩ := pairSet_inj (pairSet_inj h).2
  ⟨hA, pairSet_inj hab⟩

theorem cSquash_inj {A1 A2 : ZFSet.{4}} (h : cSquash A1 = cSquash A2) : A1 = A2 :=
  (pairSet_inj h).2

theorem cW_inj {A1 A2 : ZFSet.{4}} {B1 B2 : ZFSet.{4} → ZFSet.{4}}
    (h : cW A1 B1 = cW A2 B2) :
    A1 = A2 ∧ ∀ x, x ∈' El A1 → B1 x = B2 x := by
  have h1 := (pairSet_inj (pairSet_inj h).2).1
  have h2 := (pairSet_inj (pairSet_inj h).2).2
  refine ⟨h1, fun x hx => ?_⟩
  have := congrArg (fun f => appSet f x) h2
  rw [appSet_lamSet hx, appSet_lamSet (h1 ▸ hx)] at this
  exact this

theorem cWf_inj {l1 l2 : Level} {A1 A2 : ZFSet.{4}} {ar1 ar2 : ZFSet.{4} → ZFSet.{4}}
    (h : cWf l1 A1 ar1 = cWf l2 A2 ar2) :
    l1 = l2 ∧ A1 = A2 ∧ ∀ a, a ∈' El A1 → ar1 a = ar2 a := by
  have ⟨hl, hq⟩ := pairSet_inj (pairSet_inj h).2
  have hl' : l1 = l2 := UInt64.toNat_inj.mp (natOfNat_inj hl)
  have ⟨hA, har⟩ := pairSet_inj hq
  refine ⟨hl', hA, fun a ha => ?_⟩
  have := congrArg (fun f => appSet f a) har
  rw [appSet_lamSet ha, appSet_lamSet (hA ▸ ha)] at this
  exact this

theorem cSort_inj {l1 l2 : Level} (h1 : l1 ≤ 2) (h2 : l2 ≤ 2)
    (h : cSort l1 = cSort l2) : l1 = l2 := by
  have hu : ULevel l1 = ULevel l2 := (pairSet_inj h).2
  have hn1 : l1.toNat ≤ 2 := UInt64.le_iff_toNat_le.mp h1
  have hn2 : l2.toNat ≤ 2 := UInt64.le_iff_toNat_le.mp h2
  refine Classical.byContradiction fun hne => ?_
  have hneN : l1.toNat ≠ l2.toNat := fun he => hne (UInt64.toNat_inj.mp he)
  have hcases : (l1.toNat = 0 ∨ l1.toNat = 1 ∨ l1.toNat = 2) ∧
                (l2.toNat = 0 ∨ l2.toNat = 1 ∨ l2.toNat = 2) := by omega
  have h02 : U0 ∈' U2 := U1_sub_U2 U0_mem_U1
  rcases hcases with ⟨c1 | c1 | c1, c2 | c2 | c2⟩ <;> simp only [ULevel, c1, c2] at hu
  all_goals first
    | omega
    | exact mem_irrefl U0 (hu ▸ U0_mem_U1)
    | exact mem_irrefl U0 (hu.symm ▸ U0_mem_U1)
    | exact mem_irrefl U1 (hu ▸ U1_mem_U2)
    | exact mem_irrefl U1 (hu.symm ▸ U1_mem_U2)
    | exact mem_irrefl U0 (hu ▸ h02)
    | exact mem_irrefl U0 (hu.symm ▸ h02)

theorem cUnit_inj {l1 l2 : Level} (h : cUnit l1 = cUnit l2) : l1 = l2 :=
  UInt64.toNat_inj.mp (natOfNat_inj (pairSet_inj h).2)

theorem cEmpty_inj {l1 l2 : Level} (h : cEmpty l1 = cEmpty l2) : l1 = l2 :=
  UInt64.toNat_inj.mp (natOfNat_inj (pairSet_inj h).2)

theorem cSEmpty_inj {l1 l2 : Level} (h : cSEmpty l1 = cSEmpty l2) : l1 = l2 :=
  UInt64.toNat_inj.mp (natOfNat_inj (pairSet_inj h).2)

theorem cPi_congr {A1 A2 : ZFSet.{4}} {B1 B2 : ZFSet.{4} → ZFSet.{4}}
    (hA : A1 = A2) (hB : ∀ x, x ∈' El A1 → B1 x = B2 x) : cPi A1 B1 = cPi A2 B2 := by
  subst hA; simp only [cPi]; congr 2; exact lamSet_congr rfl hB

theorem cSigma_congr {A1 A2 : ZFSet.{4}} {B1 B2 : ZFSet.{4} → ZFSet.{4}}
    (hA : A1 = A2) (hB : ∀ x, x ∈' El A1 → B1 x = B2 x) : cSigma A1 B1 = cSigma A2 B2 := by
  subst hA; simp only [cSigma]; congr 2; exact lamSet_congr rfl hB

theorem cW_congr {A1 A2 : ZFSet.{4}} {B1 B2 : ZFSet.{4} → ZFSet.{4}}
    (hA : A1 = A2) (hB : ∀ x, x ∈' El A1 → B1 x = B2 x) : cW A1 B1 = cW A2 B2 := by
  subst hA; simp only [cW]; congr 2; exact lamSet_congr rfl hB

theorem cWf_congr {l : Level} {A1 A2 : ZFSet.{4}} {ar1 ar2 : ZFSet.{4} → ZFSet.{4}}
    (hA : A1 = A2) (har : ∀ a, a ∈' El A1 → ar1 a = ar2 a) : cWf l A1 ar1 = cWf l A2 ar2 := by
  subst hA; simp only [cWf]; congr 3; exact lamSet_congr rfl har

-- ---- Code membership in `ULevel l` ----

theorem cUnit_mem_ULevel {l : Level} (hl : l ≤ 3) : cUnit l ∈' ULevel l :=
  pairSet_mem_ULevel hl (natOfNat_mem_ULevel hl 0) (natOfNat_mem_ULevel hl l.toNat)

theorem cEmpty_mem_ULevel {l : Level} (hl : l ≤ 3) : cEmpty l ∈' ULevel l :=
  pairSet_mem_ULevel hl (natOfNat_mem_ULevel hl 1) (natOfNat_mem_ULevel hl l.toNat)

theorem cSEmpty_mem_ULevel {l : Level} (hl : l ≤ 3) : cSEmpty l ∈' ULevel l :=
  pairSet_mem_ULevel hl (natOfNat_mem_ULevel hl 2) (natOfNat_mem_ULevel hl l.toNat)

theorem cNat_mem_U0 : cNat ∈' U0 :=
  pairSet_mem_ULevel (l := 0) (by decide) (natOfNat_mem_U0 3) (emptySet_mem_ULevel (l := 0) (by decide))

theorem cSort_mem_ULevel {l : Level} (hl : l ≤ 2) : cSort l ∈' ULevel (l + 1) := by
  have hl1 : l + 1 ≤ 3 := by
    rw [UInt64.le_iff_toNat_le] at hl ⊢
    have h1 : (1 : Level).toNat = 1 := by decide
    have h2 : (2 : Level).toNat = 2 := by decide
    have h3 : (3 : Level).toNat = 3 := by decide
    have hsz : UInt64.size = 18446744073709551616 := by decide
    rw [UInt64.toNat_add, h1]; omega
  exact pairSet_mem_ULevel hl1 (natOfNat_mem_ULevel hl1 4) (ULevel_succ_mem hl)

theorem cPi_mem_ULevel {l : Level} (hl : l ≤ 3) {A : ZFSet.{4}} {B : ZFSet.{4} → ZFSet.{4}}
    (hA : A ∈' ULevel l) (hB : ∀ x, x ∈' El A → B x ∈' ULevel l) : cPi A B ∈' ULevel l :=
  pairSet_mem_ULevel hl (natOfNat_mem_ULevel hl 5)
    (pairSet_mem_ULevel hl hA (lamSet_mem_ULevel hl (El_mem_ULevel hl A hA) hB))

theorem cSigma_mem_ULevel {l : Level} (hl : l ≤ 3) {A : ZFSet.{4}} {B : ZFSet.{4} → ZFSet.{4}}
    (hA : A ∈' ULevel l) (hB : ∀ x, x ∈' El A → B x ∈' ULevel l) : cSigma A B ∈' ULevel l :=
  pairSet_mem_ULevel hl (natOfNat_mem_ULevel hl 6)
    (pairSet_mem_ULevel hl hA (lamSet_mem_ULevel hl (El_mem_ULevel hl A hA) hB))

theorem cSum_mem_ULevel {l : Level} (hl : l ≤ 3) {A B : ZFSet.{4}}
    (hA : A ∈' ULevel l) (hB : B ∈' ULevel l) : cSum A B ∈' ULevel l :=
  pairSet_mem_ULevel hl (natOfNat_mem_ULevel hl 7) (pairSet_mem_ULevel hl hA hB)

theorem cId_mem_ULevel {l : Level} (hl : l ≤ 3) {A a b : ZFSet.{4}}
    (hA : A ∈' ULevel l) (ha : a ∈' El A) (hb : b ∈' El A) : cId A a b ∈' ULevel l :=
  pairSet_mem_ULevel hl (natOfNat_mem_ULevel hl 8)
    (pairSet_mem_ULevel hl hA
      (pairSet_mem_ULevel hl
        (ULevel_mem_trans hl (El_mem_ULevel hl A hA) ha)
        (ULevel_mem_trans hl (El_mem_ULevel hl A hA) hb)))

theorem cSEq_mem_ULevel {l : Level} (hl : l ≤ 3) {A a b : ZFSet.{4}}
    (hA : A ∈' ULevel l) (ha : a ∈' El A) (hb : b ∈' El A) : cSEq A a b ∈' ULevel l :=
  pairSet_mem_ULevel hl (natOfNat_mem_ULevel hl 9)
    (pairSet_mem_ULevel hl hA
      (pairSet_mem_ULevel hl
        (ULevel_mem_trans hl (El_mem_ULevel hl A hA) ha)
        (ULevel_mem_trans hl (El_mem_ULevel hl A hA) hb)))

theorem cSquash_mem_ULevel {l : Level} (hl : l ≤ 3) {A : ZFSet.{4}}
    (hA : A ∈' ULevel l) : cSquash A ∈' ULevel l :=
  pairSet_mem_ULevel hl (natOfNat_mem_ULevel hl 10) hA

theorem cW_mem_ULevel {l : Level} (hl : l ≤ 3) {A : ZFSet.{4}} {B : ZFSet.{4} → ZFSet.{4}}
    (hA : A ∈' ULevel l) (hB : ∀ x, x ∈' El A → B x ∈' ULevel l) : cW A B ∈' ULevel l :=
  pairSet_mem_ULevel hl (natOfNat_mem_ULevel hl 11)
    (pairSet_mem_ULevel hl hA (lamSet_mem_ULevel hl (El_mem_ULevel hl A hA) hB))

theorem cWf_mem_ULevel {l : Level} (hl : l ≤ 3) {A : ZFSet.{4}} {ar : ZFSet.{4} → ZFSet.{4}}
    (hA : A ∈' ULevel l) (har : ∀ a, a ∈' El A → ar a ∈' natSet) : cWf l A ar ∈' ULevel l :=
  pairSet_mem_ULevel hl (natOfNat_mem_ULevel hl 12)
    (pairSet_mem_ULevel hl (natOfNat_mem_ULevel hl l.toNat)
      (pairSet_mem_ULevel hl hA
        (lamSet_mem_ULevel hl (El_mem_ULevel hl A hA) fun a ha =>
          ULevel_mem_trans hl (ULevel_sub (l1 := 0) (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hl natSet_mem_U0)
            (har a ha))))

-- ============================================================================
-- Section 2: Tarski Evaluator `evalT`, Context/Environment Satisfaction, & `SemTyped`
-- ============================================================================

/-- Tarski-coded evaluator into `ZFSet.{4}`: types evaluate to tagged codes
    `cUnit..cWf`, and terms evaluate to elements of `El (evalT ev ty ρ)`. -/
noncomputable def evalT (ev : EnvVal) : Expr → LocalEnv → ZFSet.{4}
  | .var i, ρ => ρ i
  | .const id, _ => ev id
  | .sort l, _ => cSort l
  | .pi dom cod, ρ => cPi (evalT ev dom ρ) (fun x => evalT ev cod (consEnv x ρ))
  | .lam dom body, ρ => lamSet (El (evalT ev dom ρ)) (fun x => evalT ev body (consEnv x ρ))
  | .app f a, ρ => appSet (evalT ev f ρ) (evalT ev a ρ)
  | .sigma a b, ρ => cSigma (evalT ev a ρ) (fun x => evalT ev b (consEnv x ρ))
  | .pair _ _ a b, ρ => pairSet (evalT ev a ρ) (evalT ev b ρ)
  | .fst p, ρ => fstSet (evalT ev p ρ)
  | .snd p, ρ => sndSet (evalT ev p ρ)
  | .unit l, _ => cUnit l
  | .triv _, _ => unitVal
  | .empty l, _ => cEmpty l
  | .elimEmpty _ _, _ => emptySet
  | .sum a b, ρ => cSum (evalT ev a ρ) (evalT ev b ρ)
  | .inl _ _ x, ρ => inlSet (evalT ev x ρ)
  | .inr _ _ y, ρ => inrSet (evalT ev y ρ)
  | .case _ cl cr s, ρ =>
      caseSet (fun x => evalT ev cl (consEnv x ρ)) (fun y => evalT ev cr (consEnv y ρ)) (evalT ev s ρ)
  | .nat, _ => cNat
  | .zero, _ => natOfNat 0
  | .natLit n, _ => natOfNat n.toNat
  | .succ n, ρ => succSet (evalT ev n ρ)
  | .elimNat _ b st s, ρ =>
      elimNatSet (evalT ev b ρ) (fun k ih => evalT ev st (consEnv ih (consEnv k ρ))) (evalT ev s ρ)
  | .id ty a b, ρ => cId (evalT ev ty ρ) (evalT ev a ρ) (evalT ev b ρ)
  | .refl _ _, _ => unitVal
  | .j _ b _, ρ => evalT ev b ρ
  | .sEq ty a b, ρ => cSEq (evalT ev ty ρ) (evalT ev a ρ) (evalT ev b ρ)
  | .sRefl _ _, _ => unitVal
  | .sEmpty l, _ => cSEmpty l
  | .elimSEmpty _ _, _ => emptySet
  | .squash a, ρ => cSquash (evalT ev a ρ)
  | .mkSquash _ _, _ => unitVal
  | .elimSquash _ _ _, _ => unitVal
  | .unsquashEmpty _, _ => emptySet
  | .w shape pos, ρ => cW (evalT ev shape ρ) (fun x => evalT ev pos (consEnv x ρ))
  | .sup _ _ a f, ρ => pairSet (evalT ev a ρ) (evalT ev f ρ)
  | .elimW _ st s, ρ =>
      elimWSet (fun a f ih => evalT ev st (consEnv ih (consEnv f (consEnv a ρ)))) (evalT ev s ρ)
  | .wf l shape ar, ρ => cWf l (evalT ev shape ρ) (fun a => evalT ev ar (consEnv a ρ))
  | .supf _ _ _ a cs, ρ => pairSet (evalT ev a ρ) (evalT ev cs ρ)
  | .elimWf _ st s, ρ =>
      elimWfSet (fun a cs ih => evalT ev st (consEnv ih (consEnv cs (consEnv a ρ)))) (evalT ev s ρ)

theorem evalT_lift (ev : EnvVal) (e : Expr) (k : Nat) :
    ∀ (c : Nat) (ρ : LocalEnv), evalT ev (lift e k c) ρ = evalT ev e (dropAt k c ρ) := by
  by_cases hk : k = 0
  · subst hk
    intro c ρ
    rw [dropAt_zero]; unfold lift; simp
  · have hkne : (k == 0) = false := beq_false_of_ne hk
    induction e with
    | var i =>
      intro c ρ
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, evalT, dropAt]
      by_cases hlt : i < c
      · have hge : ¬ (i ≥ c) := by omega
        simp [hlt, hge, evalT]
      · have hge : i ≥ c := by omega
        simp [hlt, hge, evalT]
    | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
      intro c ρ; simp [lift, hkne, evalT]
    | elimEmpty _ _ | refl _ _ | sRefl _ _ | elimSEmpty _ _ | mkSquash _ _ | elimSquash _ _ _ | unsquashEmpty _ =>
      intro c ρ; simp [lift, hkne, evalT]
    | pi d b ihd ihb =>
      intro c ρ; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, evalT]
      rw [ihd c ρ]; congr 1; funext x; rw [ihb (c + 1), dropAt_cons]
    | lam d b ihd ihb =>
      intro c ρ; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, evalT]
      rw [ihd c ρ]; congr 1; funext x; rw [ihb (c + 1), dropAt_cons]
    | app f a ihf iha =>
      intro c ρ; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, evalT, ihf, iha]
    | sigma a b iha ihb =>
      intro c ρ; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, evalT]
      rw [iha c ρ]; congr 1; funext x; rw [ihb (c + 1), dropAt_cons]
    | pair _ _ a b _ _ iha ihb =>
      intro c ρ; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, evalT, iha, ihb]
    | fst p ihp | snd p ihp | succ p ihp | squash p ihp =>
      intro c ρ; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, evalT, ihp]
    | sum a b iha ihb =>
      intro c ρ; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, evalT, iha, ihb]
    | inl _ _ x _ _ ihx | inr _ _ x _ _ ihx =>
      intro c ρ; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, evalT, ihx]
    | case _ cl cr s _ ihcl ihcr ihs =>
      intro c ρ; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, evalT]
      rw [ihs c ρ]; congr 1
      · funext x; rw [ihcl (c + 1), dropAt_cons]
      · funext y; rw [ihcr (c + 1), dropAt_cons]
    | elimNat _ b st s _ ihb ihst ihs =>
      intro c ρ; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, evalT]
      rw [ihb c ρ, ihs c ρ]; congr 1
      funext n ih; rw [ihst (c + 2), dropAt_cons, dropAt_cons]
    | id t a b iht iha ihb | sEq t a b iht iha ihb =>
      intro c ρ; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, evalT, iht, iha, ihb]
    | j _ b _ _ ihb _ =>
      intro c ρ; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, evalT, ihb]
    | w s p ihs ihp =>
      intro c ρ; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, evalT]
      rw [ihs c ρ]; congr 1; funext x; rw [ihp (c + 1), dropAt_cons]
    | sup _ _ a f _ _ iha ihf | supf _ _ _ a f _ _ iha ihf =>
      intro c ρ; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, evalT, iha, ihf]
    | elimW _ st s _ ihst ihs | elimWf _ st s _ ihst ihs =>
      intro c ρ; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, evalT]
      rw [ihs c ρ]; congr 1
      funext a f ih; rw [ihst (c + 3), dropAt_cons, dropAt_cons, dropAt_cons]
    | wf _ s n ihs ihn =>
      intro c ρ; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, evalT]
      rw [ihs c ρ]; congr 1; funext a; rw [ihn (c + 1), dropAt_cons]

theorem evalT_substAt (ev : EnvVal) (e val : Expr) :
    ∀ (d : Nat) (ρ : LocalEnv),
      evalT ev (substAt e val d) ρ =
        evalT ev e (insertAt d (evalT ev val (dropAt d 0 ρ)) ρ) := by
  induction e with
  | var i =>
    intro d ρ
    simp only [substAt, evalT, insertAt]
    by_cases h1 : i < d
    · have hne : ¬ (i = d) := by omega
      have hgt : ¬ (i > d) := by omega
      simp [h1, hne, hgt, evalT]
    · by_cases h2 : i = d
      · subst h2
        simp [evalT_lift]
      · have hgt : i > d := by omega
        simp [h1, h2, hgt, evalT]
  | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
    intro d ρ; rfl
  | elimEmpty _ _ | refl _ _ | sRefl _ _ | elimSEmpty _ _ | mkSquash _ _ | elimSquash _ _ _ | unsquashEmpty _ =>
    intro d ρ; rfl
  | pi dom b ihd ihb =>
    intro d ρ; simp only [substAt, evalT]
    rw [ihd d ρ]; congr 1; funext x
    rw [ihb (d + 1), dropAt_succ_zero_cons, insertAt_cons]
  | lam dom b ihd ihb =>
    intro d ρ; simp only [substAt, evalT]
    rw [ihd d ρ]; congr 1; funext x
    rw [ihb (d + 1), dropAt_succ_zero_cons, insertAt_cons]
  | app f a ihf iha =>
    intro d ρ; simp only [substAt, evalT, ihf, iha]
  | sigma a b iha ihb =>
    intro d ρ; simp only [substAt, evalT]
    rw [iha d ρ]; congr 1; funext x
    rw [ihb (d + 1), dropAt_succ_zero_cons, insertAt_cons]
  | pair _ _ a b _ _ iha ihb =>
    intro d ρ; simp only [substAt, evalT, iha, ihb]
  | fst p ihp | snd p ihp | succ p ihp | squash p ihp =>
    intro d ρ; simp only [substAt, evalT, ihp]
  | sum a b iha ihb =>
    intro d ρ; simp only [substAt, evalT, iha, ihb]
  | inl _ _ x _ _ ihx | inr _ _ x _ _ ihx =>
    intro d ρ; simp only [substAt, evalT, ihx]
  | case _ cl cr s _ ihcl ihcr ihs =>
    intro d ρ; simp only [substAt, evalT]
    rw [ihs d ρ]; congr 1
    · funext x; rw [ihcl (d + 1), dropAt_succ_zero_cons, insertAt_cons]
    · funext y; rw [ihcr (d + 1), dropAt_succ_zero_cons, insertAt_cons]
  | elimNat _ b st s _ ihb ihst ihs =>
    intro d ρ; simp only [substAt, evalT]
    rw [ihb d ρ, ihs d ρ]; congr 1
    funext n ih
    rw [ihst (d + 2), dropAt_succ_zero_cons, dropAt_succ_zero_cons, insertAt_cons, insertAt_cons]
  | id t a b iht iha ihb | sEq t a b iht iha ihb =>
    intro d ρ; simp only [substAt, evalT, iht, iha, ihb]
  | j _ b _ _ ihb _ =>
    intro d ρ; simp only [substAt, evalT, ihb]
  | w s p ihs ihp =>
    intro d ρ; simp only [substAt, evalT]
    rw [ihs d ρ]; congr 1; funext x
    rw [ihp (d + 1), dropAt_succ_zero_cons, insertAt_cons]
  | sup _ _ a f _ _ iha ihf | supf _ _ _ a f _ _ iha ihf =>
    intro d ρ; simp only [substAt, evalT, iha, ihf]
  | elimW _ st s _ ihst ihs | elimWf _ st s _ ihst ihs =>
    intro d ρ; simp only [substAt, evalT]
    rw [ihs d ρ]; congr 1
    funext a f ih
    rw [ihst (d + 3), dropAt_succ_zero_cons, dropAt_succ_zero_cons, dropAt_succ_zero_cons,
        insertAt_cons, insertAt_cons, insertAt_cons]
  | wf _ s n ihs ihn =>
    intro d ρ; simp only [substAt, evalT]
    rw [ihs d ρ]; congr 1; funext a
    rw [ihn (d + 1), dropAt_succ_zero_cons, insertAt_cons]

theorem evalT_subst (ev : EnvVal) (e val : Expr) (ρ : LocalEnv) :
    evalT ev (subst e val) ρ = evalT ev e (consEnv (evalT ev val ρ) ρ) := by
  rw [subst, evalT_substAt, dropAt_zero, insertAt_zero]

theorem evalT_subst2 (ev : EnvVal) (e v1 v0 : Expr) (ρ : LocalEnv) :
    evalT ev (subst2 e v1 v0) ρ =
      evalT ev e (consEnv (evalT ev v0 ρ) (consEnv (evalT ev v1 ρ) ρ)) := by
  rw [subst2, evalT_subst, evalT_substAt, dropAt_succ_zero_cons, dropAt_zero,
      insertAt_cons, insertAt_zero]

theorem evalT_subst3 (ev : EnvVal) (e v2 v1 v0 : Expr) (ρ : LocalEnv) :
    evalT ev (subst3 e v2 v1 v0) ρ =
      evalT ev e (consEnv (evalT ev v0 ρ) (consEnv (evalT ev v1 ρ) (consEnv (evalT ev v2 ρ) ρ))) := by
  rw [subst3, evalT_subst, evalT_substAt, evalT_substAt,
      dropAt_succ_zero_cons, dropAt_zero,
      insertAt_cons, insertAt_zero,
      dropAt_succ_zero_cons, dropAt_succ_zero_cons, dropAt_zero,
      insertAt_cons, insertAt_cons, insertAt_zero]

-- ---- Derived `mkFin`, `mkVec`, `mkNth` under `evalT` ----

theorem El_evalT_mkFin (ev : EnvVal) (len : Expr) (ρ : LocalEnv) (n : Nat)
    (hlen : evalT ev len ρ = natOfNat n) :
    El (evalT ev (mkFin len) ρ) = finSet n := by
  simp only [mkFin, evalT, hlen, elimNatSet_natOfNat, consEnv]
  clear hlen
  induction n with
  | zero => exact El_cEmpty 0
  | succ k ih =>
    change El (cSum (cUnit 0) _) = sumSet unitSet (finSet k)
    rw [El_cSum, El_cUnit, ih]

theorem El_evalT_mkVec (ev : EnvVal) (l : Level) (elem len : Expr) (ρ : LocalEnv) (n : Nat)
    (hlen : evalT ev len ρ = natOfNat n) :
    El (evalT ev (mkVec l elem len) ρ) = vecSet (El (evalT ev elem ρ)) n := by
  simp only [mkVec, evalT, hlen, elimNatSet_natOfNat]
  clear hlen
  have hstep : ∀ k ih,
      El (cSigma (evalT ev (lift elem 2 0) (consEnv ih (consEnv (natOfNat k) ρ)))
        (fun x => consEnv x (consEnv ih (consEnv (natOfNat k) ρ)) 1)) =
      sigmaSet (El (evalT ev elem ρ)) (fun _ => El ih) := by
    intro k ih
    rw [El_cSigma]
    simp only [consEnv, evalT_lift, dropAt_succ_zero_cons, dropAt_zero]
  induction n with
  | zero => exact El_cUnit l
  | succ k ih =>
    change El (cSigma (evalT ev (lift elem 2 0) _) _) =
      sigmaSet (El (evalT ev elem ρ)) (fun _ => vecSet (El (evalT ev elem ρ)) k)
    rw [hstep, ih]

theorem evalT_mkNth (ev : EnvVal) (l : Level) (elem len cs idx : Expr) (ρ : LocalEnv) (n : Nat)
    (hlen : evalT ev len ρ = natOfNat n)
    (hcs : evalT ev cs ρ ∈' vecSet (El (evalT ev elem ρ)) n)
    (hidx : evalT ev idx ρ ∈' finSet n) :
    evalT ev (mkNth l elem len cs idx) ρ = nthSet n (evalT ev cs ρ) (evalT ev idx ρ) := by
  unfold mkNth
  simp only [evalT, hlen]
  let T := El (evalT ev elem ρ)
  let base : Expr := .lam (mkVec l elem .zero) (.lam (mkFin .zero) (.elimEmpty (lift elem 3 0) (.var 0)))
  let step : Expr := .lam (mkVec l (lift elem 2 0) (.succ (.var 1)))
      (.lam (mkFin (.succ (.var 2)))
        (.case (lift elem 5 0) (.fst (.var 2))
          (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0)))
  have haux : ∀ k c i, c ∈' vecSet T k → i ∈' finSet k →
      appSet (appSet (elimNatSet (evalT ev base ρ)
        (fun j ih => evalT ev step (consEnv ih (consEnv j ρ))) (natOfNat k)) c) i =
      nthSet k c i := by
    intro k
    induction k with
    | zero => intro _ i _ hi; exact absurd hi mem_emptySet
    | succ k ih =>
      intro c i hc hi
      let f := elimNatSet (evalT ev base ρ)
        (fun j ih => evalT ev step (consEnv ih (consEnv j ρ)))
      have hf_succ : f (natOfNat (k + 1)) =
          evalT ev step (consEnv (f (natOfNat k)) (consEnv (natOfNat k) ρ)) := by
        change elimNatSet _ _ (succSet (natOfNat k)) = _
        rw [elimNatSet_succ]
      change appSet (appSet (f (natOfNat (k + 1))) c) i = nthSet (k + 1) c i
      rw [hf_succ]
      have hvec_step : El (evalT ev (mkVec l (lift elem 2 0) (.succ (.var 1)))
          (consEnv (f (natOfNat k)) (consEnv (natOfNat k) ρ))) = vecSet T (k + 1) := by
        have hv := El_evalT_mkVec ev l (lift elem 2 0) (.succ (.var 1))
          (consEnv (f (natOfNat k)) (consEnv (natOfNat k) ρ)) (k + 1) rfl
        rw [hv, evalT_lift, dropAt_succ_zero_cons, dropAt_succ_zero_cons, dropAt_zero]
      have hfin_step : El (evalT ev (mkFin (.succ (.var 2)))
          (consEnv c (consEnv (f (natOfNat k)) (consEnv (natOfNat k) ρ)))) = finSet (k + 1) :=
        El_evalT_mkFin ev (.succ (.var 2)) _ (k + 1) rfl
      change appSet (appSet (lamSet (El (evalT ev (mkVec l (lift elem 2 0) (.succ (.var 1)))
        (consEnv (f (natOfNat k)) (consEnv (natOfNat k) ρ)))) (fun c' =>
          lamSet (El (evalT ev (mkFin (.succ (.var 2))) (consEnv c' (consEnv (f (natOfNat k)) (consEnv (natOfNat k) ρ)))))
            (fun i' => caseSet (fun _ => fstSet c')
              (fun j' => appSet (appSet (f (natOfNat k)) (sndSet c')) j') i'))) c) i = _
      rw [hvec_step, appSet_lamSet hc, hfin_step, appSet_lamSet hi]
      rcases mem_sigmaSet.mp hc with ⟨hd, _, tl, htl, rfl⟩
      rcases mem_sumSet.mp hi with ⟨_, _, rfl⟩ | ⟨i', hi', rfl⟩
      · simp [caseSet_inl, nthSet, fstSet_pairSet]
      · simp only [caseSet_inr, nthSet, sndSet_pairSet]
        exact ih tl i' htl hi'
  exact haux n (evalT ev cs ρ) (evalT ev idx ρ) hcs hidx

/-- Semantic satisfaction of a local context `ctx` by valuation `ρ` under `evalT`. -/
def CtxSatT (ev : EnvVal) (ctx : Ctx) (ρ : LocalEnv) : Prop :=
  ∀ (i : Nat) (ty : Expr), ctx.lookup i = some ty → ρ i ∈' El (evalT ev ty ρ)

theorem CtxSatT_nil (ev : EnvVal) (ρ : LocalEnv) : CtxSatT ev #[] ρ := by
  intro i ty h; simp [Ctx.lookup] at h

theorem CtxSatT_push {ev : EnvVal} {ctx : Ctx} {A : Expr} {ρ : LocalEnv} {x : ZFSet.{4}}
    (hρ : CtxSatT ev ctx ρ) (hx : x ∈' El (evalT ev A ρ)) :
    CtxSatT ev (ctx.push A) (consEnv x ρ) := by
  intro i ty hl
  simp only [Ctx.lookup, Array.size_push] at hl
  split at hl
  · rename_i hlt
    cases hl
    cases i with
    | zero =>
      simp only [Nat.add_sub_cancel, Nat.sub_zero, Array.getElem_push_eq, consEnv,
        evalT_lift, dropAt_succ_zero_cons, dropAt_zero]
      exact hx
    | succ j =>
      have hjlt : j < ctx.size := by omega
      have hidx : ctx.size + 1 - 1 - (j + 1) = ctx.size - 1 - j := by omega
      have hidx_lt : ctx.size - 1 - j < ctx.size := by omega
      simp only [hidx, Array.getElem_push_lt hidx_lt, consEnv]
      have hprev := hρ j (lift ctx[ctx.size - 1 - j] (j + 1) 0)
        (by simp [Ctx.lookup, hjlt])
      rw [evalT_lift] at hprev
      rw [evalT_lift, dropAt_succ_zero_cons]
      exact hprev
  · cases hl

/-- Semantic satisfaction of a global environment `env` by `ev` under `evalT`. -/
def EnvSatT (env : Env) (ev : EnvVal) : Prop :=
  ∀ id d, env.get id = some d →
    (∀ ρ, ev id ∈' El (evalT ev d.ty ρ)) ∧
    (∀ body, d.body = some body → ∀ ρ, ev id = evalT ev body ρ)

theorem EnvSatT_empty : EnvSatT {} (fun _ => emptySet) := by
  intro id d h; simp [Env.get] at h

-- ---- Level arithmetic helpers ----

private theorem lt3_iff_le2 {l : Level} : (decide (l < 3)) = true ↔ l ≤ 2 := by
  rw [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  have h3 : (3 : Level).toNat = 3 := by decide
  have h2 : (2 : Level).toNat = 2 := by decide
  rw [h3, h2]; omega

private theorem max_le3 {l1 l2 : Level} (h1 : l1 ≤ 3) (h2 : l2 ≤ 3) : max l1 l2 ≤ 3 := by
  by_cases h : l1 ≤ l2 <;> simp [max, h, h1, h2]

private theorem le_max_left_lvl (l1 l2 : Level) : l1 ≤ max l1 l2 := by
  simp only [max, Max.max]
  by_cases h : l1 ≤ l2
  · simp [h]
  · simp [h]

private theorem le_max_right_lvl (l1 l2 : Level) : l2 ≤ max l1 l2 := by
  simp only [max, Max.max]
  by_cases h : l1 ≤ l2
  · simp [h]
  · simp only [h, ↓reduceIte]; rw [UInt64.le_iff_toNat_le] at h ⊢; omega

private theorem le2_to_le3 {l : Level} (h : l ≤ 2) : l ≤ 3 := by
  rw [UInt64.le_iff_toNat_le] at h ⊢
  have h2 : (2 : Level).toNat = 2 := by decide
  have h3 : (3 : Level).toNat = 3 := by decide
  omega

private theorem le2_succ_le3 {l : Level} (h : l ≤ 2) : l + 1 ≤ 3 := by
  rw [UInt64.le_iff_toNat_le] at h ⊢
  have h1 : (1 : Level).toNat = 1 := by decide
  have h2 : (2 : Level).toNat = 2 := by decide
  have h3 : (3 : Level).toNat = 3 := by decide
  have hsz : UInt64.size = 18446744073709551616 := by decide
  rw [UInt64.toNat_add, h1]; omega

-- ---- Non-mutual Semantic Typing (`SemTyped`) ----

mutual

/-- Non-mutual semantic typing judgment for `K0` bounded at top enclosing sort `3`,
    using Tarski type-code equality for conversion (`convSem`). -/
inductive SemTyped (env : Env) (ev : EnvVal) : Ctx → Expr → Expr → Prop where
  | var {ctx : Ctx} {i : Nat} {ty : Expr} :
      ctx.lookup i = some ty →
      SemTyped env ev ctx (.var i) ty
  | const {ctx : Ctx} {id : UInt32} {d : Decl} :
      env.get id = some d →
      SemTyped env ev ctx (.const id) d.ty
  | sort {ctx : Ctx} {l : Level} :
      l ≤ 2 →
      SemTyped env ev ctx (.sort l) (.sort (l + 1))

  -- Dependent functions
  | pi {ctx : Ctx} {dom cod : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      SemTyped env ev ctx dom (.sort l1) →
      SemTyped env ev (ctx.push dom) cod (.sort l2) →
      SemTyped env ev ctx (.pi dom cod) (.sort (max l1 l2))
  | lam {ctx : Ctx} {dom body cod : Expr} {l1 : Level} :
      l1 ≤ 3 →
      SemTyped env ev ctx dom (.sort l1) →
      SemTyped env ev (ctx.push dom) body cod →
      SemTyped env ev ctx (.lam dom body) (.pi dom cod)
  | app {ctx : Ctx} {fun_ arg dom cod : Expr} :
      SemTyped env ev ctx fun_ (.pi dom cod) →
      SemTyped env ev ctx arg dom →
      SemTyped env ev ctx (.app fun_ arg) (subst cod arg)

  -- Dependent pairs
  | sigma {ctx : Ctx} {a b : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      SemTyped env ev ctx a (.sort l1) →
      SemTyped env ev (ctx.push a) b (.sort l2) →
      SemTyped env ev ctx (.sigma a b) (.sort (max l1 l2))
  | pair {ctx : Ctx} {aT bT a b : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      SemTyped env ev ctx aT (.sort l1) →
      SemTyped env ev (ctx.push aT) bT (.sort l2) →
      SemTyped env ev ctx a aT →
      SemTyped env ev ctx b (subst bT a) →
      SemTyped env ev ctx (.pair aT bT a b) (.sigma aT bT)
  | fst {ctx : Ctx} {p aT bT : Expr} :
      SemTyped env ev ctx p (.sigma aT bT) →
      SemTyped env ev ctx (.fst p) aT
  | snd {ctx : Ctx} {p aT bT : Expr} :
      SemTyped env ev ctx p (.sigma aT bT) →
      SemTyped env ev ctx (.snd p) (subst bT (.fst p))

  -- Unit and Empty
  | unit {ctx : Ctx} {l : Level} : l ≤ 3 → SemTyped env ev ctx (.unit l) (.sort l)
  | triv {ctx : Ctx} {l : Level} : l ≤ 3 → SemTyped env ev ctx (.triv l) (.unit l)
  | empty {ctx : Ctx} {l : Level} : l ≤ 3 → SemTyped env ev ctx (.empty l) (.sort l)
  | elimEmpty {ctx : Ctx} {m s : Expr} {ls lm : Level} :
      ls ≤ 3 → lm ≤ 3 →
      SemTyped env ev ctx s (.empty ls) →
      SemTyped env ev (ctx.push (.empty ls)) m (.sort lm) →
      SemTyped env ev ctx (.elimEmpty m s) (subst m s)

  -- Binary sums
  | sum {ctx : Ctx} {a b : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      SemTyped env ev ctx a (.sort l1) →
      SemTyped env ev ctx b (.sort l2) →
      SemTyped env ev ctx (.sum a b) (.sort (max l1 l2))
  | inl {ctx : Ctx} {a b x : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      SemTyped env ev ctx a (.sort l1) →
      SemTyped env ev ctx b (.sort l2) →
      SemTyped env ev ctx x a →
      SemTyped env ev ctx (.inl a b x) (.sum a b)
  | inr {ctx : Ctx} {a b y : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      SemTyped env ev ctx a (.sort l1) →
      SemTyped env ev ctx b (.sort l2) →
      SemTyped env ev ctx y b →
      SemTyped env ev ctx (.inr a b y) (.sum a b)
  | case {ctx : Ctx} {m cl cr s lTy rTy : Expr} {lm : Level} :
      lm ≤ 3 →
      SemTyped env ev ctx s (.sum lTy rTy) →
      SemTyped env ev (ctx.push (.sum lTy rTy)) m (.sort lm) →
      SemTyped env ev (ctx.push lTy) cl (subst (lift m 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) →
      SemTyped env ev (ctx.push rTy) cr (subst (lift m 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) →
      SemTyped env ev ctx (.case m cl cr s) (subst m s)

  -- Natural numbers
  | nat {ctx : Ctx} : SemTyped env ev ctx .nat (.sort 0)
  | zero {ctx : Ctx} : SemTyped env ev ctx .zero .nat
  | natLit {ctx : Ctx} {n : UInt64} : SemTyped env ev ctx (.natLit n) .nat
  | succ {ctx : Ctx} {n : Expr} : SemTyped env ev ctx n .nat → SemTyped env ev ctx (.succ n) .nat
  | elimNat {ctx : Ctx} {m b st s : Expr} {lm : Level} :
      lm ≤ 3 →
      SemTyped env ev (ctx.push .nat) m (.sort lm) →
      SemTyped env ev ctx b (subst m .zero) →
      SemTyped env ev ((ctx.push .nat).push m) st (subst (lift m 2 1) (.succ (.var 1))) →
      SemTyped env ev ctx s .nat →
      SemTyped env ev ctx (.elimNat m b st s) (subst m s)

  -- Identity (Paulin-Mohring J)
  | id {ctx : Ctx} {ty lhs rhs : Expr} {l : Level} :
      l ≤ 3 →
      SemTyped env ev ctx ty (.sort l) →
      SemTyped env ev ctx lhs ty →
      SemTyped env ev ctx rhs ty →
      SemTyped env ev ctx (.id ty lhs rhs) (.sort l)
  | refl {ctx : Ctx} {ty a : Expr} {l : Level} :
      l ≤ 3 →
      SemTyped env ev ctx ty (.sort l) →
      SemTyped env ev ctx a ty →
      SemTyped env ev ctx (.refl ty a) (.id ty a a)
  | j {ctx : Ctx} {m b eq aTy lhs rhs : Expr} {lm : Level} :
      lm ≤ 3 →
      SemTyped env ev ctx eq (.id aTy lhs rhs) →
      SemTyped env ev ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0))) m (.sort lm) →
      SemTyped env ev ctx b (subst2 m lhs (.refl aTy lhs)) →
      SemTyped env ev ctx (.j m b eq) (subst2 m rhs eq)

  -- Irrelevant / strict formers
  | sEq {ctx : Ctx} {ty lhs rhs : Expr} {l : Level} :
      l ≤ 3 →
      SemTyped env ev ctx ty (.sort l) →
      SemTyped env ev ctx lhs ty →
      SemTyped env ev ctx rhs ty →
      SemTyped env ev ctx (.sEq ty lhs rhs) (.sort l)
  | sRefl {ctx : Ctx} {ty a : Expr} {l : Level} :
      l ≤ 3 →
      SemTyped env ev ctx ty (.sort l) →
      SemTyped env ev ctx a ty →
      SemTyped env ev ctx (.sRefl ty a) (.sEq ty a a)
  | sEmpty {ctx : Ctx} {l : Level} : l ≤ 3 → SemTyped env ev ctx (.sEmpty l) (.sort l)
  | elimSEmpty {ctx : Ctx} {m s : Expr} {ls lm : Level} :
      ls ≤ 3 → lm ≤ 3 →
      SemTyped env ev ctx s (.sEmpty ls) →
      SemTyped env ev (ctx.push (.sEmpty ls)) m (.sort lm) →
      SemTyped env ev ctx (.elimSEmpty m s) (subst m s)
  | squash {ctx : Ctx} {ty : Expr} {l : Level} :
      l ≤ 3 →
      SemTyped env ev ctx ty (.sort l) →
      SemTyped env ev ctx (.squash ty) (.sort l)
  | mkSquash {ctx : Ctx} {ty a : Expr} {l : Level} :
      l ≤ 3 →
      SemTyped env ev ctx ty (.sort l) →
      SemTyped env ev ctx a ty →
      SemTyped env ev ctx (.mkSquash ty a) (.squash ty)
  | elimSquash {ctx : Ctx} {m c s srcTy : Expr} {lm : Level} :
      lm ≤ 3 →
      SemTyped env ev ctx s (.squash srcTy) →
      SemTyped env ev (ctx.push (.squash srcTy)) m (.sort lm) →
      SemTyped env ev (ctx.push srcTy) c
        (.squash (subst (lift m 1 1) (.mkSquash (lift srcTy 1 0) (.var 0)))) →
      SemTyped env ev ctx (.elimSquash m c s) (.squash (subst m s))
  | unsquashEmpty {ctx : Ctx} {s : Expr} {l : Level} :
      l ≤ 3 →
      SemTyped env ev ctx s (.squash (.empty l)) →
      SemTyped env ev ctx (.unsquashEmpty s) (.empty l)

  -- Well-founded trees (W) and finitary branching trees (Wf)
  | w {ctx : Ctx} {shape pos : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      SemTyped env ev ctx shape (.sort l1) →
      SemTyped env ev (ctx.push shape) pos (.sort l2) →
      SemTyped env ev ctx (.w shape pos) (.sort (max l1 l2))
  | sup {ctx : Ctx} {shape pos a f : Expr} {l1 l2 : Level} :
      l1 ≤ 3 → l2 ≤ 3 →
      SemTyped env ev ctx shape (.sort l1) →
      SemTyped env ev (ctx.push shape) pos (.sort l2) →
      SemTyped env ev ctx a shape →
      SemTyped env ev ctx f (.pi (subst pos a) (lift (.w shape pos) 1 0)) →
      SemTyped env ev ctx (.sup shape pos a f) (.w shape pos)
  | elimW {ctx : Ctx} {m st s shape pos : Expr} {lm : Level} :
      lm ≤ 3 →
      SemTyped env ev ctx s (.w shape pos) →
      SemTyped env ev (ctx.push (.w shape pos)) m (.sort lm) →
      SemTyped env ev
        (((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
          (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))))
        st (subst (lift m 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) →
      SemTyped env ev ctx (.elimW m st s) (subst m s)
  | wf {ctx : Ctx} {l : Level} {shape arity : Expr} :
      l ≤ 2 →
      SemTyped env ev ctx shape (.sort l) →
      SemTyped env ev (ctx.push shape) arity .nat →
      SemTyped env ev ctx (.wf l shape arity) (.sort l)
  | supf {ctx : Ctx} {l : Level} {shape arity a cs : Expr} :
      l ≤ 2 →
      SemTyped env ev ctx shape (.sort l) →
      SemTyped env ev (ctx.push shape) arity .nat →
      SemTyped env ev ctx a shape →
      SemTyped env ev ctx cs (mkVec l (.wf l shape arity) (subst arity a)) →
      SemTyped env ev ctx (.supf l shape arity a cs) (.wf l shape arity)
  | elimWf {ctx : Ctx} {l : Level} {m st s shape arity : Expr} {lm : Level} :
      l ≤ 2 → lm ≤ 3 →
      SemTyped env ev (ctx.push shape) arity .nat →
      SemTyped env ev ctx s (.wf l shape arity) →
      SemTyped env ev (ctx.push (.wf l shape arity)) m (.sort lm) →
      SemTyped env ev
        (((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
          (.pi (mkFin (lift arity 1 0))
            (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))))
        st (subst (lift m 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) →
      SemTyped env ev ctx (.elimWf m st s) (subst m s)

  -- Tarski type-code conversion
  | convSem {ctx : Ctx} {e t1 t2 : Expr} :
      SemTyped env ev ctx e t1 →
      SemIsType env ev ctx t2 →
      (∀ ρ, CtxSatT ev ctx ρ → evalT ev t1 ρ = evalT ev t2 ρ) →
      SemTyped env ev ctx e t2

/-- Semantic type well-formedness: either typed at `sort l` (`l ≤ 3`), the top
    enclosing sort `sort 3`, or a dependent product into a `SemIsType`. -/
inductive SemIsType (env : Env) (ev : EnvVal) : Ctx → Expr → Prop where
  | ofSort {ctx : Ctx} {ty : Expr} {l : Level} :
      l ≤ 3 → SemTyped env ev ctx ty (.sort l) → SemIsType env ev ctx ty
  | topSort {ctx : Ctx} : SemIsType env ev ctx (.sort 3)
  | topPi {ctx : Ctx} {dom cod : Expr} {l1 : Level} :
      l1 ≤ 3 → SemTyped env ev ctx dom (.sort l1) →
      SemIsType env ev (ctx.push dom) cod →
      SemIsType env ev ctx (.pi dom cod)

end

/-- Semantic context well-formedness: every lookup returns a `SemTyped` type at some `l ≤ 3`. -/
def SemCtxWF (env : Env) (ev : EnvVal) (ctx : Ctx) : Prop :=
  ∀ (i : Nat) (ty : Expr), ctx.lookup i = some ty → ∃ l, l ≤ 3 ∧ SemTyped env ev ctx ty (.sort l)

/-- Well-formedness of a verified environment in the Tarski `ZFSet.{4}` model (no axioms). -/
structure SemEnvWF (env : Env) (ev : EnvVal) : Prop where
  sat : EnvSatT env ev
  closed : EnvClosed env
  noAxioms : ∀ id d, env.get id = some d → d.body.isSome = true
  levels : ∀ id d, env.get id = some d → declLevelsWithin 3 d = true
  types : ∀ id d, env.get id = some d → ∃ l, l ≤ 3 ∧ SemTyped env ev #[] d.ty (.sort l)
  bodies : ∀ id d b, env.get id = some d → d.body = some b → SemTyped env ev #[] b d.ty

-- ---- `semTyped_evalT`: Model Soundness of `SemTyped` ----

private theorem elimW_ctxSatT {ev : EnvVal} {ctx : Ctx} {shape pos m : Expr}
    {ρ : LocalEnv} {a f ih : ZFSet.{4}}
    (hρ : CtxSatT ev ctx ρ)
    (ha : a ∈' El (evalT ev shape ρ))
    (hf : f ∈' piSet (El (evalT ev pos (consEnv a ρ)))
        (fun _ => wSet (El (evalT ev shape ρ)) (fun x => El (evalT ev pos (consEnv x ρ)))))
    (hih : ih ∈' piSet (El (evalT ev pos (consEnv a ρ)))
        (fun b => El (evalT ev m (consEnv (appSet f b) ρ)))) :
    CtxSatT ev
      (((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
        (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))))
      (consEnv ih (consEnv f (consEnv a ρ))) := by
  refine CtxSatT_push (CtxSatT_push (CtxSatT_push hρ ha) ?_) ?_
  · simp only [evalT, El_cPi, El_cW, evalT_lift, dropAt_succ_zero_cons, dropAt_zero]
    exact hf
  · simp only [evalT, El_cPi, evalT_subst, evalT_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv]
    exact hih

private theorem elimWf_ctxSatT {ev : EnvVal} {ctx : Ctx} {l : Level} {shape arity m : Expr}
    {ρ : LocalEnv} {a cs ih : ZFSet.{4}} {n : Nat}
    (hρ : CtxSatT ev ctx ρ)
    (ha : a ∈' El (evalT ev shape ρ))
    (hn : evalT ev arity (consEnv a ρ) = natOfNat n)
    (hcs : cs ∈' vecSet (wfSet (El (evalT ev shape ρ)) (fun x => toNatSet (evalT ev arity (consEnv x ρ)))) n)
    (hih : ih ∈' piSet (finSet n) (fun idx => El (evalT ev m (consEnv (nthSet n cs idx) ρ)))) :
    CtxSatT ev
      (((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
        (.pi (mkFin (lift arity 1 0))
          (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))))
      (consEnv ih (consEnv cs (consEnv a ρ))) := by
  refine CtxSatT_push (CtxSatT_push (CtxSatT_push hρ ha) ?_) ?_
  · rw [El_evalT_mkVec ev l _ arity (consEnv a ρ) n hn]
    simp only [evalT_lift, dropAt_succ_zero_cons, dropAt_zero, evalT, El_cWf]
    exact hcs
  · simp only [evalT, El_cPi]
    have hfin : El (evalT ev (mkFin (lift arity 1 0)) (consEnv cs (consEnv a ρ))) = finSet n := by
      apply El_evalT_mkFin ev (lift arity 1 0) _ n
      rw [evalT_lift, dropAt_succ_zero_cons, dropAt_zero]; exact hn
    rw [hfin]
    have hcod : ∀ idx, idx ∈' finSet n →
        El (evalT ev (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))
          (consEnv idx (consEnv cs (consEnv a ρ)))) =
        El (evalT ev m (consEnv (nthSet n cs idx) ρ)) := by
      intro idx hidx
      rw [evalT_subst, evalT_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_succ_zero_cons,
          dropAt_succ_zero_cons, dropAt_zero]
      congr 2; congr 1
      have hlen : evalT ev (lift arity 2 0) (consEnv idx (consEnv cs (consEnv a ρ))) = natOfNat n := by
        rw [evalT_lift, dropAt_succ_zero_cons, dropAt_succ_zero_cons, dropAt_zero]; exact hn
      have helem : El (evalT ev (lift (.wf l shape arity) 3 0) (consEnv idx (consEnv cs (consEnv a ρ)))) =
          wfSet (El (evalT ev shape ρ)) (fun x => toNatSet (evalT ev arity (consEnv x ρ))) := by
        rw [evalT_lift, dropAt_succ_zero_cons, dropAt_succ_zero_cons, dropAt_succ_zero_cons, dropAt_zero]
        exact El_cWf _ _ _
      exact evalT_mkNth ev l _ _ (.var 1) (.var 0) _ n hlen (by simpa [helem, evalT, consEnv] using hcs) hidx
    rw [piSet_congr rfl hcod]
    exact hih

/-- **Model Soundness of `SemTyped`**: every `SemTyped` derivation holds in the Tarski `ZFSet.{4}` model. -/
theorem semTyped_evalT {env : Env} {ev : EnvVal} (henv : EnvSatT env ev)
    {ctx : Ctx} {e ty : Expr} (h : SemTyped env ev ctx e ty)
    {ρ : LocalEnv} (hρ : CtxSatT ev ctx ρ) : evalT ev e ρ ∈' El (evalT ev ty ρ) := by
  match h with
  | .var hlk => exact hρ _ _ hlk
  | .const hget => exact (henv _ _ hget).1 ρ
  | .sort hl => rw [evalT, evalT, El_cSort]; exact cSort_mem_ULevel hl
  | .pi hl1 hl2 h1 h2 =>
    rw [evalT, evalT, El_cSort]
    exact cPi_mem_ULevel (max_le3 hl1 hl2)
      (ULevel_sub (le_max_left_lvl _ _) (max_le3 hl1 hl2) (by simpa [evalT, El_cSort] using semTyped_evalT henv h1 hρ))
      (fun x hx => ULevel_sub (le_max_right_lvl _ _) (max_le3 hl1 hl2)
        (by simpa [evalT, El_cSort] using semTyped_evalT henv h2 (CtxSatT_push hρ hx)))
  | .lam _ _ hb =>
    rw [evalT, evalT, El_cPi]
    exact lamSet_mem_piSet fun x hx => semTyped_evalT henv hb (CtxSatT_push hρ hx)
  | .app hf ha =>
    rw [evalT_subst]
    have hf' := semTyped_evalT henv hf hρ; simp only [evalT, El_cPi] at hf'
    exact appSet_mem hf' (semTyped_evalT henv ha hρ)
  | .sigma hl1 hl2 h1 h2 =>
    rw [evalT, evalT, El_cSort]
    exact cSigma_mem_ULevel (max_le3 hl1 hl2)
      (ULevel_sub (le_max_left_lvl _ _) (max_le3 hl1 hl2) (by simpa [evalT, El_cSort] using semTyped_evalT henv h1 hρ))
      (fun x hx => ULevel_sub (le_max_right_lvl _ _) (max_le3 hl1 hl2)
        (by simpa [evalT, El_cSort] using semTyped_evalT henv h2 (CtxSatT_push hρ hx)))
  | .pair _ _ _ _ ha hb =>
    rw [evalT, evalT, El_cSigma]
    have hb' := semTyped_evalT henv hb hρ; rw [evalT_subst] at hb'
    exact mem_sigmaSet.mpr ⟨_, semTyped_evalT henv ha hρ, _, hb', rfl⟩
  | .fst hp =>
    have hp' := semTyped_evalT henv hp hρ; simp only [evalT, El_cSigma] at hp'
    rcases mem_sigmaSet.mp hp' with ⟨a, ha, b, _, heq⟩
    simp only [evalT, heq, fstSet_pairSet]; exact ha
  | .snd hp =>
    have hp' := semTyped_evalT henv hp hρ; simp only [evalT, El_cSigma] at hp'
    rcases mem_sigmaSet.mp hp' with ⟨a, _, b, hb, heq⟩
    rw [evalT_subst]; simp only [evalT, heq, fstSet_pairSet, sndSet_pairSet]; exact hb
  | .unit hl => rw [evalT, evalT, El_cSort]; exact cUnit_mem_ULevel hl
  | .triv _ => rw [evalT, evalT, El_cUnit]; exact mem_unitSet.mpr rfl
  | .empty hl => rw [evalT, evalT, El_cSort]; exact cEmpty_mem_ULevel hl
  | .elimEmpty _ _ hs _ =>
    have hs' := semTyped_evalT henv hs hρ; simp only [evalT, El_cEmpty] at hs'
    exact absurd hs' mem_emptySet
  | .sum hl1 hl2 h1 h2 =>
    rw [evalT, evalT, El_cSort]
    exact cSum_mem_ULevel (max_le3 hl1 hl2)
      (ULevel_sub (le_max_left_lvl _ _) (max_le3 hl1 hl2) (by simpa [evalT, El_cSort] using semTyped_evalT henv h1 hρ))
      (ULevel_sub (le_max_right_lvl _ _) (max_le3 hl1 hl2) (by simpa [evalT, El_cSort] using semTyped_evalT henv h2 hρ))
  | .inl _ _ _ _ hx =>
    rw [evalT, evalT, El_cSum]; exact mem_sumSet.mpr (Or.inl ⟨_, semTyped_evalT henv hx hρ, rfl⟩)
  | .inr _ _ _ _ hy =>
    rw [evalT, evalT, El_cSum]; exact mem_sumSet.mpr (Or.inr ⟨_, semTyped_evalT henv hy hρ, rfl⟩)
  | .case _ hs _ hcl hcr =>
    have hs' := semTyped_evalT henv hs hρ; simp only [evalT, El_cSum] at hs'
    rcases mem_sumSet.mp hs' with ⟨x, hx, heq⟩ | ⟨y, hy, heq⟩
    · have hcl' := semTyped_evalT henv hcl (CtxSatT_push hρ hx)
      simp only [evalT, evalT_subst, evalT_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv] at hcl'
      rw [evalT_subst]; simpa [evalT, heq, caseSet_inl] using hcl'
    · have hcr' := semTyped_evalT henv hcr (CtxSatT_push hρ hy)
      simp only [evalT, evalT_subst, evalT_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv] at hcr'
      rw [evalT_subst]; simpa [evalT, heq, caseSet_inr] using hcr'
  | .nat => rw [evalT, evalT, El_cSort]; exact cNat_mem_U0
  | .zero => rw [evalT, evalT, El_cNat]; exact mem_natSet.mpr ⟨0, rfl⟩
  | @SemTyped.natLit _ _ _ n => rw [evalT, evalT, El_cNat]; exact mem_natSet.mpr ⟨n.toNat, rfl⟩
  | .succ hn =>
    have hn' := semTyped_evalT henv hn hρ; simp only [evalT, El_cNat] at hn'
    rcases mem_natSet.mp hn' with ⟨k, hk⟩
    rw [evalT, El_cNat]; exact mem_natSet.mpr ⟨k + 1, by simp [evalT, hk, natOfNat]⟩
  | .elimNat _ _ hb hst hs =>
    have hs' := semTyped_evalT henv hs hρ; simp only [evalT, El_cNat] at hs'
    rcases mem_natSet.mp hs' with ⟨n, hn⟩
    rw [evalT_subst]; simp only [evalT, hn]
    clear hn hs'
    induction n with
    | zero =>
      have hb' := semTyped_evalT henv hb hρ; rw [evalT_subst] at hb'
      simpa [elimNatSet_zero, evalT] using hb'
    | succ k ihk =>
      change elimNatSet _ _ (succSet (natOfNat k)) ∈' _
      rw [elimNatSet_succ]
      have hst' := semTyped_evalT henv hst
        (CtxSatT_push (CtxSatT_push hρ (by simpa [evalT, El_cNat] using mem_natSet.mpr ⟨k, rfl⟩)) ihk)
      simp only [evalT, evalT_subst, evalT_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv] at hst'
      exact hst'
  | .id hl ht h1 h2 =>
    rw [evalT, evalT, El_cSort]
    exact cId_mem_ULevel hl (by simpa [evalT, El_cSort] using semTyped_evalT henv ht hρ)
      (semTyped_evalT henv h1 hρ) (semTyped_evalT henv h2 hρ)
  | .refl _ _ _ => rw [evalT, evalT, El_cId]; exact mem_idSet.mpr ⟨rfl, rfl⟩
  | .j _ heq _ hb =>
    have heq' := semTyped_evalT henv heq hρ; simp only [evalT, El_cId] at heq'
    rcases mem_idSet.mp heq' with ⟨hlr, hu⟩
    have hb' := semTyped_evalT henv hb hρ
    rw [evalT_subst2] at hb' ⊢
    simpa [evalT, hlr, hu] using hb'
  | .sEq hl ht h1 h2 =>
    rw [evalT, evalT, El_cSort]
    exact cSEq_mem_ULevel hl (by simpa [evalT, El_cSort] using semTyped_evalT henv ht hρ)
      (semTyped_evalT henv h1 hρ) (semTyped_evalT henv h2 hρ)
  | .sRefl _ _ _ => rw [evalT, evalT, El_cSEq]; exact mem_idSet.mpr ⟨rfl, rfl⟩
  | .sEmpty hl => rw [evalT, evalT, El_cSort]; exact cSEmpty_mem_ULevel hl
  | .elimSEmpty _ _ hs _ =>
    have hs' := semTyped_evalT henv hs hρ; simp only [evalT, El_cSEmpty] at hs'
    exact absurd hs' mem_emptySet
  | .squash hl h1 =>
    rw [evalT, evalT, El_cSort]
    exact cSquash_mem_ULevel hl (by simpa [evalT, El_cSort] using semTyped_evalT henv h1 hρ)
  | .mkSquash _ _ ha =>
    rw [evalT, evalT, El_cSquash]
    exact mem_squashSet.mpr ⟨⟨_, semTyped_evalT henv ha hρ⟩, rfl⟩
  | .elimSquash _ hs _ hc =>
    have hs' := semTyped_evalT henv hs hρ; simp only [evalT, El_cSquash] at hs'
    rcases mem_squashSet.mp hs' with ⟨⟨x, hx⟩, hseq⟩
    have hc' := semTyped_evalT henv hc (CtxSatT_push hρ hx)
    simp only [evalT, El_cSquash, evalT_subst, evalT_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero] at hc'
    rcases mem_squashSet.mp hc' with ⟨hne, _⟩
    rw [evalT, evalT, El_cSquash, evalT_subst]
    exact mem_squashSet.mpr ⟨by simpa [hseq] using hne, rfl⟩
  | .unsquashEmpty _ hs =>
    have hs' := semTyped_evalT henv hs hρ; simp only [evalT, El_cSquash, El_cEmpty] at hs'
    rcases mem_squashSet.mp hs' with ⟨⟨_, hx⟩, _⟩
    exact absurd hx mem_emptySet
  | .w hl1 hl2 h1 h2 =>
    rw [evalT, evalT, El_cSort]
    exact cW_mem_ULevel (max_le3 hl1 hl2)
      (ULevel_sub (le_max_left_lvl _ _) (max_le3 hl1 hl2) (by simpa [evalT, El_cSort] using semTyped_evalT henv h1 hρ))
      (fun x hx => ULevel_sub (le_max_right_lvl _ _) (max_le3 hl1 hl2)
        (by simpa [evalT, El_cSort] using semTyped_evalT henv h2 (CtxSatT_push hρ hx)))
  | .sup _ _ _ _ ha hf =>
    rw [evalT, evalT, El_cW]
    have hf' := semTyped_evalT henv hf hρ
    simp only [evalT, El_cPi, El_cW, evalT_subst, evalT_lift, dropAt_succ_zero_cons, dropAt_zero] at hf'
    exact sup_mem_wSet (semTyped_evalT henv ha hρ) hf'
  | .elimW _ hs _ hst =>
    have hs' := semTyped_evalT henv hs hρ; simp only [evalT, El_cW] at hs'
    rw [evalT_subst]; simp only [evalT]
    refine wSet_ind (fun z =>
        elimWSet (fun a f ih => evalT ev _ (consEnv ih (consEnv f (consEnv a ρ)))) z ∈'
          El (evalT ev _ (consEnv z ρ))) ?_ _ hs'
    intro a ha f hf ih
    rw [elimWSet_pairSet]
    rcases mem_piSet.mp hf with ⟨g, _, rfl⟩
    rw [domSet_lamSet]
    have hih : lamSet (El (evalT ev _ (consEnv a ρ)))
        (fun b => elimWSet _ (appSet (lamSet _ g) b)) ∈'
        piSet (El (evalT ev _ (consEnv a ρ))) (fun b => El (evalT ev _ (consEnv (appSet (lamSet _ g) b) ρ))) :=
      lamSet_mem_piSet fun b hb => ih b hb
    have hst' := semTyped_evalT henv hst (elimW_ctxSatT hρ ha hf hih)
    simp only [evalT, evalT_subst, evalT_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv] at hst'
    exact hst'
  | .wf hl h1 h2 =>
    rw [evalT, evalT, El_cSort]
    exact cWf_mem_ULevel (le2_to_le3 hl) (by simpa [evalT, El_cSort] using semTyped_evalT henv h1 hρ)
      (fun a ha => by simpa [evalT, El_cNat] using semTyped_evalT henv h2 (CtxSatT_push hρ ha))
  | @SemTyped.supf _ _ _ l shape arity a cs _ _ ha_nat ha hcs =>
    rw [evalT, evalT, El_cWf]
    have hnat := semTyped_evalT henv ha_nat (CtxSatT_push hρ (semTyped_evalT henv ha hρ))
    simp only [evalT, El_cNat] at hnat
    rcases mem_natSet.mp hnat with ⟨n, hn⟩
    have hcs' := semTyped_evalT henv hcs hρ
    have hsub : evalT ev (subst arity a) ρ = natOfNat n := by rw [evalT_subst]; exact hn
    rw [El_evalT_mkVec ev l (.wf l shape arity) (subst arity a) ρ n hsub] at hcs'
    have hto : toNatSet (evalT ev arity (consEnv (evalT ev a ρ) ρ)) = n := by
      rw [hn, toNatSet_natOfNat]
    exact supf_mem_wfSet (semTyped_evalT henv ha hρ) (by simpa [evalT, El_cWf, hto] using hcs')
  | @SemTyped.elimWf _ _ _ l m st s shape arity lm _ _ ha_nat hs _ hst =>
    have hs' := semTyped_evalT henv hs hρ; simp only [evalT, El_cWf] at hs'
    rw [evalT_subst]; simp only [evalT]
    refine wfSet_ind (fun z =>
        elimWfSet (fun a cs ih => evalT ev st (consEnv ih (consEnv cs (consEnv a ρ)))) z ∈'
          El (evalT ev m (consEnv z ρ))) ?_ _ hs'
    intro a ha cs hcs ih
    have hnat := semTyped_evalT henv ha_nat (CtxSatT_push hρ ha); simp only [evalT, El_cNat] at hnat
    rcases mem_natSet.mp hnat with ⟨n, hn⟩
    have hto : toNatSet (evalT ev arity (consEnv a ρ)) = n := by rw [hn, toNatSet_natOfNat]
    rw [hto] at hcs ih
    rw [elimWfSet_pairSet, vecLen_of_mem_vecSet n cs hcs]
    have hih : lamSet (finSet n) (fun idx => elimWfSet (fun a cs ih => evalT ev st (consEnv ih (consEnv cs (consEnv a ρ)))) (nthSet n cs idx)) ∈'
        piSet (finSet n) (fun idx => El (evalT ev m (consEnv (nthSet n cs idx) ρ))) :=
      lamSet_mem_piSet fun idx hidx => ih idx hidx
    have hst' := semTyped_evalT henv hst (elimWf_ctxSatT hρ ha hn hcs hih)
    simp only [evalT, evalT_subst, evalT_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv] at hst'
    exact hst'
  | .convSem he _ heq =>
    rw [← heq ρ hρ]; exact semTyped_evalT henv he hρ
termination_by structural h

-- ============================================================================
-- Section 3: Structural Metatheory of `SemTyped` (Lift, Subst, Uniqueness, WHNF)
-- ============================================================================

theorem semTyped_conv {env : Env} {ev : EnvVal} {ctx : Ctx} {e t1 t2 : Expr}
    (he : SemTyped env ev ctx e t1) (ht2 : SemIsType env ev ctx t2)
    (heq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev t1 ρ = evalT ev t2 ρ) :
    SemTyped env ev ctx e t2 :=
  .convSem he ht2 heq

/-- Context lifting relation between `ctx1` and `ctx2` at shift `(k, c)`. -/
def CtxLiftRel (ev : EnvVal) (k c : Nat) (ctx1 ctx2 : Ctx) : Prop :=
  (∀ i ty, ctx1.lookup i = some ty →
    ctx2.lookup (if i < c then i else i + k) = some (lift ty k c)) ∧
  (∀ ρ, CtxSatT ev ctx2 ρ → CtxSatT ev ctx1 (dropAt k c ρ))

private theorem ctx_lookup_push_zero (ctx : Ctx) (A : Expr) :
    Ctx.lookup (ctx.push A) 0 = some (lift A 1 0) := by
  simp [Ctx.lookup]

private theorem ctx_lookup_push_succ (ctx : Ctx) (A : Expr) (j : Nat) :
    Ctx.lookup (ctx.push A) (j + 1) = (ctx.lookup j).map (fun t => lift t 1 0) := by
  simp only [Ctx.lookup, Array.size_push]
  by_cases hj : j < ctx.size
  · have hj1 : j + 1 < ctx.size + 1 := by omega
    have hidx : ctx.size + 1 - 1 - (j + 1) = ctx.size - 1 - j := by omega
    simp only [hj, hj1, ↓reduceDIte, hidx, Array.getElem_push_lt (by omega : ctx.size - 1 - j < ctx.size),
               Option.map_some, Option.some.injEq]
    exact (lift_lift ctx[ctx.size - 1 - j] (j + 1) 1 0 0 (Nat.le_refl _) (Nat.zero_le _)).symm
  · have hj1 : ¬ (j + 1 < ctx.size + 1) := by omega
    simp [hj, hj1]

private theorem ctxLiftRel_push {ev : EnvVal} {k c : Nat} {ctx1 ctx2 : Ctx} {A : Expr}
    (h : CtxLiftRel ev k c ctx1 ctx2) :
    CtxLiftRel ev k (c + 1) (ctx1.push A) (ctx2.push (lift A k c)) := by
  constructor
  · intro i ty hl
    cases i with
    | zero =>
      rw [ctx_lookup_push_zero] at hl
      cases hl
      simp only [Nat.zero_lt_succ, ↓reduceIte, ctx_lookup_push_zero, Option.some.injEq]
      exact (lift_lift_comm A 1 k 0 c (Nat.zero_le c)).symm
    | succ j =>
      rw [ctx_lookup_push_succ] at hl
      cases hlj : ctx1.lookup j with
      | none => rw [hlj] at hl; cases hl
      | some ty0 =>
        rw [hlj] at hl; cases hl
        have hprev := h.1 j ty0 hlj
        by_cases hjc : j < c
        · have hj1 : j + 1 < c + 1 := by omega
          simp only [hjc, ↓reduceIte] at hprev
          simp only [hj1, ↓reduceIte, ctx_lookup_push_succ, hprev, Option.map_some, Option.some.injEq]
          exact (lift_lift_comm ty0 1 k 0 c (Nat.zero_le c)).symm
        · have hj1 : ¬ (j + 1 < c + 1) := by omega
          have heq : j + 1 + k = (j + k) + 1 := by omega
          simp only [hjc, ↓reduceIte] at hprev
          simp only [hj1, ↓reduceIte, heq, ctx_lookup_push_succ, hprev, Option.map_some, Option.some.injEq]
          exact (lift_lift_comm ty0 1 k 0 c (Nat.zero_le c)).symm
  · intro ρ hρ
    have htail : CtxSatT ev ctx2 (dropAt 1 0 ρ) := by
      intro i ty hl
      have h1 := hρ (i + 1) (lift ty 1 0) (by rw [ctx_lookup_push_succ, hl]; rfl)
      rw [evalT_lift] at h1
      simpa [dropAt] using h1
    have hdrop := h.2 (dropAt 1 0 ρ) htail
    have hcons : consEnv (ρ 0) (dropAt k c (dropAt 1 0 ρ)) = dropAt k (c + 1) ρ := by
      funext i
      cases i with
      | zero => simp [consEnv, dropAt]
      | succ j =>
        simp only [consEnv, dropAt, Nat.not_lt_zero, ↓reduceIte]
        by_cases hj : j < c
        · have hj1 : j + 1 < c + 1 := by omega
          simp [hj, hj1]
        · have hj1 : ¬ (j + 1 < c + 1) := by omega
          simp only [hj, hj1, ↓reduceIte]
          congr 1; omega
    rw [← hcons]
    have h0 := hρ 0 (lift (lift A k c) 1 0) (ctx_lookup_push_zero _ _)
    rw [evalT_lift, evalT_lift] at h0
    exact CtxSatT_push hdrop h0

private theorem ctxLiftRel_push1 (ev : EnvVal) (ctx : Ctx) (A : Expr) :
    CtxLiftRel ev 1 0 ctx (ctx.push A) := by
  constructor
  · intro i ty hl
    simp only [Nat.not_lt_zero, ↓reduceIte, ctx_lookup_push_succ, hl, Option.map_some]
  · intro ρ hρ i ty hl
    have h1 := hρ (i + 1) (lift ty 1 0) (by rw [ctx_lookup_push_succ, hl]; rfl)
    rw [evalT_lift] at h1
    simpa [dropAt] using h1

private theorem ctxLiftRel_nil (ev : EnvVal) (ctx : Ctx) :
    CtxLiftRel ev ctx.size 0 #[] ctx :=
  ⟨fun _ _ hl => by simp [Ctx.lookup] at hl, fun _ _ => CtxSatT_nil ev _⟩

mutual

/-- Lifting preserves `SemTyped` under any valid `CtxLiftRel` (for closed environments). -/
theorem semTyped_lift {env : Env} {ev : EnvVal} (hClosed : EnvClosed env)
    {ctx1 : Ctx} {e ty : Expr} (h : SemTyped env ev ctx1 e ty)
    {k c : Nat} {ctx2 : Ctx} (hrel : CtxLiftRel ev k c ctx1 ctx2) :
    SemTyped env ev ctx2 (lift e k c) (lift ty k c) := by
  match h with
  | @SemTyped.var _ _ _ i _ hlk =>
    rw [lift_var]
    by_cases hlt : i < c
    · have hge : ¬ (i ≥ c) := by omega
      simp only [hge, ↓reduceIte]
      have := hrel.1 i _ hlk
      simp only [hlt, ↓reduceIte] at this
      exact .var this
    · have hge : i ≥ c := by omega
      simp only [hge, ↓reduceIte]
      have := hrel.1 i _ hlk
      simp only [hlt, ↓reduceIte] at this
      exact .var this
  | @SemTyped.const _ _ _ id d hget =>
    have hcl := hClosed id d hget
    rw [lift_noop (.const id) k c (by simp [looseBvars]), lift_noop d.ty k c (by omega)]
    exact .const hget
  | .sort hl =>
    rw [lift_noop (.sort _) k c (by simp [looseBvars]), lift_noop (.sort _) k c (by simp [looseBvars])]
    exact .sort hl
  | .pi hl1 hl2 h1 h2 =>
    have h1' := semTyped_lift hClosed h1 hrel
    have h2' := semTyped_lift hClosed h2 (ctxLiftRel_push hrel)
    simp only [lift_noop (.sort _) k _ (by simp [looseBvars])] at h1' h2' ⊢
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at h1' h2' ⊢; exact .pi hl1 hl2 h1' h2'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simpa [lift, hkne] using SemTyped.pi hl1 hl2 h1' h2'
  | .lam hl1 h1 hb =>
    have h1' := semTyped_lift hClosed h1 hrel
    have hb' := semTyped_lift hClosed hb (ctxLiftRel_push hrel)
    simp only [lift_noop (.sort _) k _ (by simp [looseBvars])] at h1'
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at h1' hb' ⊢; exact .lam hl1 h1' hb'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simpa [lift, hkne] using SemTyped.lam hl1 h1' hb'
  | .app hf ha =>
    have hf' := semTyped_lift hClosed hf hrel
    have ha' := semTyped_lift hClosed ha hrel
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at hf' ha' ⊢; exact .app hf' ha'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at hf' ⊢
      rw [lift_subst]
      exact .app hf' ha'
  | .sigma hl1 hl2 h1 h2 =>
    have h1' := semTyped_lift hClosed h1 hrel
    have h2' := semTyped_lift hClosed h2 (ctxLiftRel_push hrel)
    simp only [lift_noop (.sort _) k _ (by simp [looseBvars])] at h1' h2' ⊢
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at h1' h2' ⊢; exact .sigma hl1 hl2 h1' h2'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simpa [lift, hkne] using SemTyped.sigma hl1 hl2 h1' h2'
  | .pair hl1 hl2 h1 h2 ha hb =>
    have h1' := semTyped_lift hClosed h1 hrel
    have h2' := semTyped_lift hClosed h2 (ctxLiftRel_push hrel)
    have ha' := semTyped_lift hClosed ha hrel
    have hb' := semTyped_lift hClosed hb hrel
    simp only [lift_noop (.sort _) k _ (by simp [looseBvars])] at h1' h2'
    rw [lift_subst] at hb'
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at h1' h2' ha' hb' ⊢; exact .pair hl1 hl2 h1' h2' ha' hb'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simpa [lift, hkne] using SemTyped.pair hl1 hl2 h1' h2' ha' hb'
  | .fst hp =>
    have hp' := semTyped_lift hClosed hp hrel
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at hp' ⊢; exact .fst hp'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at hp' ⊢
      exact .fst hp'
  | .snd hp =>
    have hp' := semTyped_lift hClosed hp hrel
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at hp' ⊢; exact .snd hp'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at hp' ⊢
      rw [lift_subst]
      simpa [lift, hkne] using SemTyped.snd hp'
  | .unit hl =>
    rw [lift_noop (.unit _) k c (by simp [looseBvars]), lift_noop (.sort _) k c (by simp [looseBvars])]
    exact .unit hl
  | .triv hl =>
    rw [lift_noop (.triv _) k c (by simp [looseBvars]), lift_noop (.unit _) k c (by simp [looseBvars])]
    exact .triv hl
  | .empty hl =>
    rw [lift_noop (.empty _) k c (by simp [looseBvars]), lift_noop (.sort _) k c (by simp [looseBvars])]
    exact .empty hl
  | .elimEmpty hls hlm hs hm =>
    have hs' := semTyped_lift hClosed hs hrel
    have hm' := semTyped_lift hClosed hm (ctxLiftRel_push hrel)
    simp only [lift_noop (.empty _) k _ (by simp [looseBvars]),
               lift_noop (.sort _) k _ (by simp [looseBvars])] at hs' hm'
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at hs' hm' ⊢; exact .elimEmpty hls hlm hs' hm'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte]
      rw [lift_subst]
      exact .elimEmpty hls hlm hs' hm'
  | .sum hl1 hl2 h1 h2 =>
    have h1' := semTyped_lift hClosed h1 hrel
    have h2' := semTyped_lift hClosed h2 hrel
    simp only [lift_noop (.sort _) k _ (by simp [looseBvars])] at h1' h2' ⊢
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at h1' h2' ⊢; exact .sum hl1 hl2 h1' h2'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simpa [lift, hkne] using SemTyped.sum hl1 hl2 h1' h2'
  | .inl hl1 hl2 h1 h2 hx =>
    have h1' := semTyped_lift hClosed h1 hrel
    have h2' := semTyped_lift hClosed h2 hrel
    have hx' := semTyped_lift hClosed hx hrel
    simp only [lift_noop (.sort _) k _ (by simp [looseBvars])] at h1' h2'
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at h1' h2' hx' ⊢; exact .inl hl1 hl2 h1' h2' hx'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simpa [lift, hkne] using SemTyped.inl hl1 hl2 h1' h2' hx'
  | .inr hl1 hl2 h1 h2 hy =>
    have h1' := semTyped_lift hClosed h1 hrel
    have h2' := semTyped_lift hClosed h2 hrel
    have hy' := semTyped_lift hClosed hy hrel
    simp only [lift_noop (.sort _) k _ (by simp [looseBvars])] at h1' h2'
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at h1' h2' hy' ⊢; exact .inr hl1 hl2 h1' h2' hy'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simpa [lift, hkne] using SemTyped.inr hl1 hl2 h1' h2' hy'
  | @SemTyped.case _ _ _ m cl cr s lTy rTy lm hlm hs hm hcl hcr =>
    by_cases hk : k = 0
    · subst hk; simp [lift_zero]
      exact .case hlm (by simpa [lift_zero] using semTyped_lift hClosed hs hrel)
        (by simpa [lift_zero] using semTyped_lift hClosed hm (ctxLiftRel_push hrel))
        (by simpa [lift_zero] using semTyped_lift hClosed hcl (ctxLiftRel_push hrel))
        (by simpa [lift_zero] using semTyped_lift hClosed hcr (ctxLiftRel_push hrel))
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      have hs' := semTyped_lift hClosed hs hrel; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at hs'
      have hm' := semTyped_lift hClosed hm (ctxLiftRel_push hrel); simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at hm'
      have hcl' := semTyped_lift hClosed hcl (ctxLiftRel_push hrel)
      have hcr' := semTyped_lift hClosed hcr (ctxLiftRel_push hrel)
      rw [lift_subst, lift_lift_comm m 1 k 1 (c + 1) (by omega)] at hcl' hcr'
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at hcl' hcr' ⊢
      rw [lift_lift_comm lTy 1 k 0 c (Nat.zero_le c), lift_lift_comm rTy 1 k 0 c (Nat.zero_le c)] at hcl' hcr'
      simp only [show ¬ (0 ≥ c + 1) from by omega, ↓reduceIte] at hcl' hcr'
      rw [lift_subst]
      exact .case hlm hs' hm' hcl' hcr'
  | .nat =>
    rw [lift_noop .nat k c (by simp [looseBvars]), lift_noop (.sort 0) k c (by simp [looseBvars])]
    exact .nat
  | .zero =>
    rw [lift_noop .zero k c (by simp [looseBvars]), lift_noop .nat k c (by simp [looseBvars])]
    exact .zero
  | .natLit =>
    rw [lift_noop (.natLit _) k c (by simp [looseBvars]), lift_noop .nat k c (by simp [looseBvars])]
    exact .natLit
  | .succ hn =>
    have hn' := semTyped_lift hClosed hn hrel
    simp only [lift_noop .nat k _ (by simp [looseBvars])] at hn' ⊢
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at hn' ⊢; exact .succ hn'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simpa [lift, hkne] using SemTyped.succ hn'
  | @SemTyped.elimNat _ _ _ m b st s lm hlm hm hb hst hs =>
    by_cases hk : k = 0
    · subst hk; simp [lift_zero]
      exact .elimNat hlm (by simpa [lift_zero] using semTyped_lift hClosed hm (ctxLiftRel_push hrel))
        (by simpa [lift_zero] using semTyped_lift hClosed hb hrel)
        (by simpa [lift_zero] using semTyped_lift hClosed hst (ctxLiftRel_push (ctxLiftRel_push hrel)))
        (by simpa [lift_zero] using semTyped_lift hClosed hs hrel)
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      have hm' := semTyped_lift hClosed hm (ctxLiftRel_push hrel); simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at hm'
      have hb' := semTyped_lift hClosed hb hrel; rw [lift_subst] at hb'; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at hb'
      have hst' := semTyped_lift hClosed hst (ctxLiftRel_push (ctxLiftRel_push hrel))
      rw [lift_subst, lift_lift_comm m 2 k 1 (c + 1) (by omega)] at hst'
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, show ¬ (1 ≥ c + 2) from by omega] at hst'
      have hs' := semTyped_lift hClosed hs hrel; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at hs'
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte]
      rw [lift_subst]
      exact .elimNat hlm hm' hb' hst' hs'
  | .id hl ht h1 h2 =>
    have ht' := semTyped_lift hClosed ht hrel
    have h1' := semTyped_lift hClosed h1 hrel
    have h2' := semTyped_lift hClosed h2 hrel
    simp only [lift_noop (.sort _) k _ (by simp [looseBvars])] at ht' ⊢
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at ht' h1' h2' ⊢; exact .id hl ht' h1' h2'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simpa [lift, hkne] using SemTyped.id hl ht' h1' h2'
  | .refl hl ht ha =>
    have ht' := semTyped_lift hClosed ht hrel
    have ha' := semTyped_lift hClosed ha hrel
    simp only [lift_noop (.sort _) k _ (by simp [looseBvars])] at ht'
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at ht' ha' ⊢; exact .refl hl ht' ha'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simpa [lift, hkne] using SemTyped.refl hl ht' ha'
  | @SemTyped.j _ _ _ m b eq aTy lhs rhs lm hlm heq hm hb =>
    by_cases hk : k = 0
    · subst hk; simp [lift_zero]
      exact .j hlm (by simpa [lift_zero] using semTyped_lift hClosed heq hrel)
        (by simpa [lift_zero] using semTyped_lift hClosed hm (ctxLiftRel_push (ctxLiftRel_push hrel)))
        (by simpa [lift_zero] using semTyped_lift hClosed hb hrel)
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      have heq' := semTyped_lift hClosed heq hrel; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at heq'
      have hm' := semTyped_lift hClosed hm (ctxLiftRel_push (ctxLiftRel_push hrel))
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, show ¬ (0 ≥ c + 1) from by omega] at hm'
      rw [lift_lift_comm aTy 1 k 0 c (Nat.zero_le c), lift_lift_comm lhs 1 k 0 c (Nat.zero_le c)] at hm'
      have hb' := semTyped_lift hClosed hb hrel; rw [lift_subst2] at hb'
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at hb' ⊢
      rw [lift_subst2]
      exact .j hlm heq' hm' hb'
  | .sEq hl ht h1 h2 =>
    have ht' := semTyped_lift hClosed ht hrel
    have h1' := semTyped_lift hClosed h1 hrel
    have h2' := semTyped_lift hClosed h2 hrel
    simp only [lift_noop (.sort _) k _ (by simp [looseBvars])] at ht' ⊢
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at ht' h1' h2' ⊢; exact .sEq hl ht' h1' h2'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simpa [lift, hkne] using SemTyped.sEq hl ht' h1' h2'
  | .sRefl hl ht ha =>
    have ht' := semTyped_lift hClosed ht hrel
    have ha' := semTyped_lift hClosed ha hrel
    simp only [lift_noop (.sort _) k _ (by simp [looseBvars])] at ht'
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at ht' ha' ⊢; exact .sRefl hl ht' ha'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simpa [lift, hkne] using SemTyped.sRefl hl ht' ha'
  | .sEmpty hl =>
    rw [lift_noop (.sEmpty _) k c (by simp [looseBvars]), lift_noop (.sort _) k c (by simp [looseBvars])]
    exact .sEmpty hl
  | .elimSEmpty hls hlm hs hm =>
    have hs' := semTyped_lift hClosed hs hrel
    have hm' := semTyped_lift hClosed hm (ctxLiftRel_push hrel)
    simp only [lift_noop (.sEmpty _) k _ (by simp [looseBvars]),
               lift_noop (.sort _) k _ (by simp [looseBvars])] at hs' hm'
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at hs' hm' ⊢; exact .elimSEmpty hls hlm hs' hm'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte]
      rw [lift_subst]
      exact .elimSEmpty hls hlm hs' hm'
  | .squash hl h1 =>
    have h1' := semTyped_lift hClosed h1 hrel
    simp only [lift_noop (.sort _) k _ (by simp [looseBvars])] at h1' ⊢
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at h1' ⊢; exact .squash hl h1'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simpa [lift, hkne] using SemTyped.squash hl h1'
  | .mkSquash hl ht ha =>
    have ht' := semTyped_lift hClosed ht hrel
    have ha' := semTyped_lift hClosed ha hrel
    simp only [lift_noop (.sort _) k _ (by simp [looseBvars])] at ht'
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at ht' ha' ⊢; exact .mkSquash hl ht' ha'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simpa [lift, hkne] using SemTyped.mkSquash hl ht' ha'
  | @SemTyped.elimSquash _ _ _ m c0 s srcTy lm hlm hs hm hc =>
    by_cases hk : k = 0
    · subst hk; simp [lift_zero]
      exact .elimSquash hlm (by simpa [lift_zero] using semTyped_lift hClosed hs hrel)
        (by simpa [lift_zero] using semTyped_lift hClosed hm (ctxLiftRel_push hrel))
        (by simpa [lift_zero] using semTyped_lift hClosed hc (ctxLiftRel_push hrel))
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      have hs' := semTyped_lift hClosed hs hrel; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at hs'
      have hm' := semTyped_lift hClosed hm (ctxLiftRel_push hrel); simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at hm'
      have hc' := semTyped_lift hClosed hc (ctxLiftRel_push hrel)
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at hc' ⊢
      rw [lift_subst, lift_lift_comm m 1 k 1 (c + 1) (by omega)] at hc'
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, show ¬ (0 ≥ c + 1) from by omega] at hc'
      rw [lift_lift_comm srcTy 1 k 0 c (Nat.zero_le c)] at hc'
      rw [lift_subst]
      exact .elimSquash hlm hs' hm' hc'
  | .unsquashEmpty hl hs =>
    have hs' := semTyped_lift hClosed hs hrel
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at hs' ⊢; exact .unsquashEmpty hl hs'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at hs' ⊢
      exact .unsquashEmpty hl hs'
  | .w hl1 hl2 h1 h2 =>
    have h1' := semTyped_lift hClosed h1 hrel
    have h2' := semTyped_lift hClosed h2 (ctxLiftRel_push hrel)
    simp only [lift_noop (.sort _) k _ (by simp [looseBvars])] at h1' h2' ⊢
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at h1' h2' ⊢; exact .w hl1 hl2 h1' h2'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simpa [lift, hkne] using SemTyped.w hl1 hl2 h1' h2'
  | @SemTyped.sup _ _ _ shape pos a f l1 l2 hl1 hl2 h1 h2 ha hf =>
    by_cases hk : k = 0
    · subst hk; simp [lift_zero]
      exact .sup hl1 hl2 (by simpa [lift_zero] using semTyped_lift hClosed h1 hrel)
        (by simpa [lift_zero] using semTyped_lift hClosed h2 (ctxLiftRel_push hrel))
        (by simpa [lift_zero] using semTyped_lift hClosed ha hrel)
        (by simpa [lift_zero] using semTyped_lift hClosed hf hrel)
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      have h1' := semTyped_lift hClosed h1 hrel
      have h2' := semTyped_lift hClosed h2 (ctxLiftRel_push hrel)
      have ha' := semTyped_lift hClosed ha hrel
      have hf' := semTyped_lift hClosed hf hrel
      rw [show lift (.pi (subst pos a) (lift (.w shape pos) 1 0)) k c =
            .pi (subst (lift pos k (c + 1)) (lift a k c))
                (lift (.w (lift shape k c) (lift pos k (c + 1))) 1 0) by
          have hcomm := lift_lift_comm (.w shape pos) 1 k 0 c (Nat.zero_le c)
          have hsub := lift_subst pos a k c
          rw [show lift (.pi (subst pos a) (lift (.w shape pos) 1 0)) k c =
                .pi (lift (subst pos a) k c) (lift (lift (.w shape pos) 1 0) k (c + 1)) by
              simp [lift, hkne]]
          rw [hsub, hcomm]
          simp [lift, hkne]] at hf'
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
      exact .sup hl1 hl2 h1' h2' ha' hf'
  | @SemTyped.elimW _ _ _ m st s shape pos lm hlm hs hm hst =>
    by_cases hk : k = 0
    · subst hk; simp [lift_zero]
      exact .elimW hlm (by simpa [lift_zero] using semTyped_lift hClosed hs hrel)
        (by simpa [lift_zero] using semTyped_lift hClosed hm (ctxLiftRel_push hrel))
        (by simpa [lift_zero] using semTyped_lift hClosed hst (ctxLiftRel_push (ctxLiftRel_push (ctxLiftRel_push hrel))))
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      have hs' := semTyped_lift hClosed hs hrel; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at hs'
      have hm' := semTyped_lift hClosed hm (ctxLiftRel_push hrel); simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at hm'
      have hst' := semTyped_lift hClosed hst (ctxLiftRel_push (ctxLiftRel_push (ctxLiftRel_push hrel)))
      have harg1 : lift (.pi pos (lift (.w shape pos) 2 0)) k (c + 1) =
          .pi (lift pos k (c + 1)) (lift (.w (lift shape k c) (lift pos k (c + 1))) 2 0) := by
        simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte]
        congr 1
        have := lift_lift_comm (.w shape pos) 2 k 0 c (Nat.zero_le c)
        simpa [lift, hkne] using this
      have harg2 : lift (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))) k (c + 2) =
          .pi (lift (lift pos k (c + 1)) 1 0)
              (subst (lift (lift m k (c + 1)) 3 1) (.app (.var 1) (.var 0))) := by
        have h1 := lift_lift_comm pos 1 k 0 (c + 1) (Nat.zero_le _)
        have h2 := lift_lift_comm m 3 k 1 (c + 1) (by omega)
        rw [show lift (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))) k (c + 2) =
              .pi (lift (lift pos 1 0) k (c + 2)) (lift (subst (lift m 3 1) (.app (.var 1) (.var 0))) k (c + 3)) by
            simp [lift, hkne]]
        rw [h1, lift_subst, show lift (lift m 3 1) k (c + 3 + 1) = lift (lift m k (c + 1)) 3 1 by
              simpa [Nat.add_assoc] using h2]
        congr 2
        simp [lift, hkne, show ¬ (1 ≥ c + 3) from by omega, show ¬ (0 ≥ c + 3) from by omega]
      have hret : lift (subst (lift m 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) k (c + 3) =
          subst (lift (lift m k (c + 1)) 3 1)
            (.sup (lift (lift shape k c) 3 0) (lift (lift pos k (c + 1)) 3 1) (.var 2) (.var 1)) := by
        rw [lift_subst]
        congr 1
        · have := lift_lift_comm m 3 k 1 (c + 1) (by omega)
          simpa [Nat.add_assoc] using this
        · simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte,
                     show ¬ (2 ≥ c + 3) from by omega, show ¬ (1 ≥ c + 3) from by omega]
          congr 1
          · exact lift_lift_comm shape 3 k 0 c (Nat.zero_le c)
          · have := lift_lift_comm pos 3 k 1 (c + 1) (by omega)
            simpa [Nat.add_assoc] using this
      rw [harg1, harg2, hret] at hst'
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte]
      rw [lift_subst]
      exact .elimW hlm hs' hm' hst'
  | .wf hl h1 h2 =>
    have h1' := semTyped_lift hClosed h1 hrel
    have h2' := semTyped_lift hClosed h2 (ctxLiftRel_push hrel)
    simp only [lift_noop (.sort _) k _ (by simp [looseBvars]),
               lift_noop .nat k _ (by simp [looseBvars])] at h1' h2' ⊢
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at h1' h2' ⊢; exact .wf hl h1' h2'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simpa [lift, hkne] using SemTyped.wf hl h1' h2'
  | @SemTyped.supf _ _ _ l shape arity a cs hl h1 h2 ha hcs =>
    by_cases hk : k = 0
    · subst hk; simp [lift_zero]
      exact .supf hl (by simpa [lift_zero] using semTyped_lift hClosed h1 hrel)
        (by simpa [lift_zero] using semTyped_lift hClosed h2 (ctxLiftRel_push hrel))
        (by simpa [lift_zero] using semTyped_lift hClosed ha hrel)
        (by simpa [lift_zero] using semTyped_lift hClosed hcs hrel)
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      have h1' := semTyped_lift hClosed h1 hrel
      have h2' := semTyped_lift hClosed h2 (ctxLiftRel_push hrel)
      have ha' := semTyped_lift hClosed ha hrel
      have hcs' := semTyped_lift hClosed hcs hrel
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
      rw [lift_mkVec, lift_subst] at hcs'
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at hcs'
      exact .supf hl h1' h2' ha' hcs'
  | @SemTyped.elimWf _ _ _ l m st s shape arity lm hl hlm ha hs hm hst =>
    by_cases hk : k = 0
    · subst hk; simp [lift_zero]
      exact .elimWf hl hlm (by simpa [lift_zero] using semTyped_lift hClosed ha (ctxLiftRel_push hrel))
        (by simpa [lift_zero] using semTyped_lift hClosed hs hrel)
        (by simpa [lift_zero] using semTyped_lift hClosed hm (ctxLiftRel_push hrel))
        (by simpa [lift_zero] using semTyped_lift hClosed hst (ctxLiftRel_push (ctxLiftRel_push (ctxLiftRel_push hrel))))
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      have ha' := semTyped_lift hClosed ha (ctxLiftRel_push hrel); simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at ha'
      have hs' := semTyped_lift hClosed hs hrel; simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at hs'
      have hm' := semTyped_lift hClosed hm (ctxLiftRel_push hrel); simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte] at hm'
      have hst' := semTyped_lift hClosed hst (ctxLiftRel_push (ctxLiftRel_push (ctxLiftRel_push hrel)))
      have harg1 : lift (mkVec l (lift (.wf l shape arity) 1 0) arity) k (c + 1) =
          mkVec l (lift (.wf l (lift shape k c) (lift arity k (c + 1))) 1 0) (lift arity k (c + 1)) := by
        rw [lift_mkVec]; congr 1
        have := lift_lift_comm (.wf l shape arity) 1 k 0 c (Nat.zero_le c)
        simpa [lift, hkne] using this
      have harg2 : lift (.pi (mkFin (lift arity 1 0))
            (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))) k (c + 2) =
          .pi (mkFin (lift (lift arity k (c + 1)) 1 0))
            (subst (lift (lift m k (c + 1)) 3 1)
              (mkNth l (lift (.wf l (lift shape k c) (lift arity k (c + 1))) 3 0)
                (lift (lift arity k (c + 1)) 2 0) (.var 1) (.var 0))) := by
        rw [show lift (.pi (mkFin (lift arity 1 0))
              (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))) k (c + 2) =
            .pi (lift (mkFin (lift arity 1 0)) k (c + 2))
              (lift (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0))) k (c + 3)) by
            simp [lift, hkne]]
        rw [lift_mkFin, lift_lift_comm arity 1 k 0 (c + 1) (Nat.zero_le _), lift_subst, lift_mkNth]
        congr 2
        · have := lift_lift_comm m 3 k 1 (c + 1) (by omega)
          simpa [Nat.add_assoc] using this
        · congr 1
          · have := lift_lift_comm (.wf l shape arity) 3 k 0 c (Nat.zero_le c)
            simpa [lift, hkne] using this
          · have := lift_lift_comm arity 2 k 0 (c + 1) (Nat.zero_le _)
            simpa [Nat.add_assoc] using this
          · simp [lift, hkne, show ¬ (1 ≥ c + 3) from by omega]
          · simp [lift, hkne, show ¬ (0 ≥ c + 3) from by omega]
      have hret : lift (subst (lift m 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) k (c + 3) =
          subst (lift (lift m k (c + 1)) 3 1)
            (.supf l (lift (lift shape k c) 3 0) (lift (lift arity k (c + 1)) 3 1) (.var 2) (.var 1)) := by
        rw [lift_subst]
        congr 1
        · have := lift_lift_comm m 3 k 1 (c + 1) (by omega)
          simpa [Nat.add_assoc] using this
        · simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte,
                     show ¬ (2 ≥ c + 3) from by omega, show ¬ (1 ≥ c + 3) from by omega]
          congr 1
          · exact lift_lift_comm shape 3 k 0 c (Nat.zero_le c)
          · have := lift_lift_comm arity 3 k 1 (c + 1) (by omega)
            simpa [Nat.add_assoc] using this
      rw [harg1, harg2, hret] at hst'
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte]
      rw [lift_subst]
      exact .elimWf hl hlm ha' hs' hm' hst'
  | .convSem he ht heq =>
    exact .convSem (semTyped_lift hClosed he hrel) (semIsType_lift hClosed ht hrel) fun ρ hρ => by
      rw [evalT_lift, evalT_lift]; exact heq _ (hrel.2 ρ hρ)
termination_by structural h

theorem semIsType_lift {env : Env} {ev : EnvVal} (hClosed : EnvClosed env)
    {ctx1 : Ctx} {ty : Expr} (h : SemIsType env ev ctx1 ty)
    {k c : Nat} {ctx2 : Ctx} (hrel : CtxLiftRel ev k c ctx1 ctx2) :
    SemIsType env ev ctx2 (lift ty k c) := by
  match h with
  | .ofSort hl ht =>
    have ht' := semTyped_lift hClosed ht hrel
    rw [lift_noop (.sort _) k c (by simp [looseBvars])] at ht'
    exact .ofSort hl ht'
  | .topSort =>
    rw [lift_noop (.sort 3) k c (by simp [looseBvars])]
    exact .topSort
  | .topPi hl1 hdom hcod =>
    have hdom' := semTyped_lift hClosed hdom hrel
    rw [lift_noop (.sort _) k c (by simp [looseBvars])] at hdom'
    have hcod' := semIsType_lift hClosed hcod (ctxLiftRel_push hrel)
    by_cases hk : k = 0
    · subst hk; simp [lift_zero] at hdom' hcod' ⊢; exact .topPi hl1 hdom' hcod'
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simpa [lift, hkne] using SemIsType.topPi hl1 hdom' hcod'
termination_by structural h

end

theorem semTyped_weaken1 {env : Env} {ev : EnvVal} (hClosed : EnvClosed env)
    {ctx : Ctx} {A e ty : Expr} (h : SemTyped env ev ctx e ty) :
    SemTyped env ev (ctx.push A) (lift e 1 0) (lift ty 1 0) :=
  semTyped_lift hClosed h (ctxLiftRel_push1 ev ctx A)

theorem semTyped_weaken_nil {env : Env} {ev : EnvVal} (hClosed : EnvClosed env)
    {ctx : Ctx} {e ty : Expr} (h : SemTyped env ev #[] e ty)
    (he : looseBvars e = 0) (hty : looseBvars ty = 0) :
    SemTyped env ev ctx e ty := by
  have h1 := semTyped_lift hClosed h (ctxLiftRel_nil ev ctx)
  rw [lift_noop e ctx.size 0 (by omega), lift_noop ty ctx.size 0 (by omega)] at h1
  exact h1

-- ---- Substitution for `SemTyped` ----

/-- Context substitution relation at depth `d` with substituted term `val`. -/
def CtxSubstRel (env : Env) (ev : EnvVal) (val : Expr) (d : Nat) (ctx1 ctx2 : Ctx) : Prop :=
  (∀ i ty, ctx1.lookup i = some ty →
    (i < d → ctx2.lookup i = some (substAt ty val d)) ∧
    (i = d → SemTyped env ev ctx2 (lift val d 0) (substAt ty val d)) ∧
    (i > d → ctx2.lookup (i - 1) = some (substAt ty val d))) ∧
  (∀ ρ, CtxSatT ev ctx2 ρ → CtxSatT ev ctx1 (insertAt d (evalT ev val (dropAt d 0 ρ)) ρ))

private theorem ctxSubstRel_push {env : Env} {ev : EnvVal} (hClosed : EnvClosed env)
    {val : Expr} {d : Nat} {ctx1 ctx2 : Ctx} {A : Expr}
    (h : CtxSubstRel env ev val d ctx1 ctx2) :
    CtxSubstRel env ev val (d + 1) (ctx1.push A) (ctx2.push (substAt A val d)) := by
  constructor
  · intro i ty hl
    cases i with
    | zero =>
      rw [ctx_lookup_push_zero] at hl; cases hl
      refine ⟨fun _ => ?_, fun h0 => by omega, fun h0 => by omega⟩
      rw [ctx_lookup_push_zero, lift_substAt_le A val 1 0 d (Nat.zero_le d)]
    | succ j =>
      rw [ctx_lookup_push_succ] at hl
      cases hlj : ctx1.lookup j with
      | none => rw [hlj] at hl; cases hl
      | some ty0 =>
        rw [hlj] at hl; cases hl
        have ⟨hlt, heq, hgt⟩ := h.1 j ty0 hlj
        refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
        · rw [ctx_lookup_push_succ, hlt (by omega), Option.map_some, Option.some.injEq]
          exact lift_substAt_le ty0 val 1 0 d (Nat.zero_le d)
        · have hj : j = d := by omega
          have hsub := semTyped_weaken1 hClosed (A := substAt A val d) (heq hj)
          rw [lift_lift val d 1 0 0 (Nat.le_refl _) (Nat.zero_le _),
              lift_substAt_le ty0 val 1 0 d (Nat.zero_le d)] at hsub
          exact hsub
        · have hsub1 : j + 1 - 1 = (j - 1) + 1 := by omega
          rw [hsub1, ctx_lookup_push_succ, hgt (by omega), Option.map_some, Option.some.injEq]
          exact lift_substAt_le ty0 val 1 0 d (Nat.zero_le d)
  · intro ρ hρ
    have htail : CtxSatT ev ctx2 (dropAt 1 0 ρ) := by
      intro i ty hl
      have h1 := hρ (i + 1) (lift ty 1 0) (by rw [ctx_lookup_push_succ, hl]; rfl)
      rw [evalT_lift] at h1
      simpa [dropAt] using h1
    have hins := h.2 (dropAt 1 0 ρ) htail
    have hdrop1 : dropAt (d + 1) 0 ρ = dropAt d 0 (dropAt 1 0 ρ) := by
      funext i; simp only [dropAt, Nat.not_lt_zero, ↓reduceIte]; congr 1
    have hcons : consEnv (ρ 0) (insertAt d (evalT ev val (dropAt (d + 1) 0 ρ)) (dropAt 1 0 ρ)) =
        insertAt (d + 1) (evalT ev val (dropAt (d + 1) 0 ρ)) ρ := by
      funext i
      cases i with
      | zero => simp [consEnv, insertAt]
      | succ j =>
        simp only [consEnv, insertAt]
        by_cases h1 : j < d
        · have h1' : j + 1 < d + 1 := by omega
          simp [h1, h1', dropAt]
        · by_cases h2 : j = d
          · subst h2; simp
          · have h1' : ¬ (j + 1 < d + 1) := by omega
            have h2' : ¬ (j + 1 = d + 1) := by omega
            simp only [h1, h2, h1', h2', ↓reduceIte, dropAt, Nat.not_lt_zero]
            congr 1; omega
    rw [← hcons, hdrop1]
    have h0 := hρ 0 (lift (substAt A val d) 1 0) (ctx_lookup_push_zero _ _)
    rw [evalT_lift, evalT_substAt] at h0
    exact CtxSatT_push hins h0

private theorem ctxSubstRel_zero {env : Env} {ev : EnvVal} (henv : EnvSatT env ev)
    {ctx : Ctx} {A val : Expr} (hval : SemTyped env ev ctx val A) :
    CtxSubstRel env ev val 0 (ctx.push A) ctx := by
  constructor
  · intro i ty hl
    cases i with
    | zero =>
      rw [ctx_lookup_push_zero] at hl; cases hl
      refine ⟨fun h => by omega, fun _ => ?_, fun h => by omega⟩
      rw [lift_zero, substAt_lift_same A val 1 0 0 (Nat.le_refl _) (by omega), lift_zero]
      exact hval
    | succ j =>
      rw [ctx_lookup_push_succ] at hl
      cases hlj : ctx.lookup j with
      | none => rw [hlj] at hl; cases hl
      | some ty0 =>
        rw [hlj] at hl; cases hl
        refine ⟨fun h => by omega, fun h => by omega, fun _ => ?_⟩
        simp only [Nat.add_sub_cancel, hlj, Option.some.injEq]
        rw [substAt_lift_same ty0 val 1 0 0 (Nat.le_refl _) (by omega), lift_zero]
  · intro ρ hρ
    rw [dropAt_zero, insertAt_zero]
    exact CtxSatT_push hρ (semTyped_evalT henv hval hρ)

mutual

/-- Substitution preserves `SemTyped` under any valid `CtxSubstRel`. -/
theorem semTyped_substAt {env : Env} {ev : EnvVal} (hClosed : EnvClosed env)
    {ctx1 : Ctx} {e ty : Expr} (h : SemTyped env ev ctx1 e ty)
    {val : Expr} {d : Nat} {ctx2 : Ctx} (hrel : CtxSubstRel env ev val d ctx1 ctx2) :
    SemTyped env ev ctx2 (substAt e val d) (substAt ty val d) := by
  match h with
  | @SemTyped.var _ _ _ i _ hlk =>
    have ⟨hlt, heq, hgt⟩ := hrel.1 i _ hlk
    simp only [substAt]
    by_cases h1 : i = d
    · have hb : (i == d) = true := by simp [h1]
      simp only [hb, ↓reduceIte]; exact heq h1
    · have hb : (i == d) = false := beq_false_of_ne h1
      by_cases h2 : i > d
      · simp only [hb, Bool.false_eq_true, h2, ↓reduceIte]; exact .var (hgt h2)
      · simp only [hb, Bool.false_eq_true, h2, ↓reduceIte]; exact .var (hlt (by omega))
  | @SemTyped.const _ _ _ id c hget =>
    have hcl := hClosed id c hget
    rw [substAt_noop (.const id) val d (by simp [looseBvars]), substAt_noop c.ty val d (by omega)]
    exact .const hget
  | .sort hl => simp only [substAt]; exact .sort hl
  | .pi hl1 hl2 h1 h2 =>
    simpa [substAt] using SemTyped.pi hl1 hl2 (semTyped_substAt hClosed h1 hrel)
      (semTyped_substAt hClosed h2 (ctxSubstRel_push hClosed hrel))
  | .lam hl1 h1 hb =>
    simpa [substAt] using SemTyped.lam hl1 (semTyped_substAt hClosed h1 hrel)
      (semTyped_substAt hClosed hb (ctxSubstRel_push hClosed hrel))
  | .app hf ha =>
    simp only [substAt]; rw [substAt_subst]
    exact .app (semTyped_substAt hClosed hf hrel) (semTyped_substAt hClosed ha hrel)
  | .sigma hl1 hl2 h1 h2 =>
    simpa [substAt] using SemTyped.sigma hl1 hl2 (semTyped_substAt hClosed h1 hrel)
      (semTyped_substAt hClosed h2 (ctxSubstRel_push hClosed hrel))
  | .pair hl1 hl2 h1 h2 ha hb =>
    have hb' := semTyped_substAt hClosed hb hrel; rw [substAt_subst] at hb'
    simpa [substAt] using SemTyped.pair hl1 hl2 (semTyped_substAt hClosed h1 hrel)
      (semTyped_substAt hClosed h2 (ctxSubstRel_push hClosed hrel)) (semTyped_substAt hClosed ha hrel) hb'
  | .fst hp => simpa [substAt] using SemTyped.fst (semTyped_substAt hClosed hp hrel)
  | .snd hp =>
    simp only [substAt]; rw [substAt_subst]
    exact .snd (semTyped_substAt hClosed hp hrel)
  | .unit hl => simp only [substAt]; exact .unit hl
  | .triv hl => simp only [substAt]; exact .triv hl
  | .empty hl => simp only [substAt]; exact .empty hl
  | .elimEmpty hls hlm hs hm =>
    simp only [substAt]; rw [substAt_subst]
    exact .elimEmpty hls hlm (semTyped_substAt hClosed hs hrel)
      (semTyped_substAt hClosed hm (ctxSubstRel_push hClosed hrel))
  | .sum hl1 hl2 h1 h2 =>
    simpa [substAt] using SemTyped.sum hl1 hl2 (semTyped_substAt hClosed h1 hrel) (semTyped_substAt hClosed h2 hrel)
  | .inl hl1 hl2 h1 h2 hx =>
    simpa [substAt] using SemTyped.inl hl1 hl2 (semTyped_substAt hClosed h1 hrel)
      (semTyped_substAt hClosed h2 hrel) (semTyped_substAt hClosed hx hrel)
  | .inr hl1 hl2 h1 h2 hy =>
    simpa [substAt] using SemTyped.inr hl1 hl2 (semTyped_substAt hClosed h1 hrel)
      (semTyped_substAt hClosed h2 hrel) (semTyped_substAt hClosed hy hrel)
  | @SemTyped.case _ _ _ m cl cr s lTy rTy lm hlm hs hm hcl hcr =>
    have hs' := semTyped_substAt hClosed hs hrel; simp only [substAt] at hs'
    have hm' := semTyped_substAt hClosed hm (ctxSubstRel_push hClosed hrel); simp only [substAt] at hm'
    have hcl' := semTyped_substAt hClosed hcl (ctxSubstRel_push hClosed hrel)
    have hcr' := semTyped_substAt hClosed hcr (ctxSubstRel_push hClosed hrel)
    rw [substAt_subst] at hcl' hcr'
    simp only [substAt, show (0 == d + 1) = false from by simp, show ¬ (0 > d + 1) from by omega, ↓reduceIte] at hcl' hcr' ⊢
    rw [show substAt (lift m 1 1) val (d + 1 + 1) = lift (substAt m val (d + 1)) 1 1 by
          exact (lift_substAt_le m val 1 1 (d + 1) (by omega)).symm,
        ← lift_substAt_le lTy val 1 0 d (Nat.zero_le d),
        ← lift_substAt_le rTy val 1 0 d (Nat.zero_le d)] at hcl' hcr'
    rw [substAt_subst]
    exact .case hlm hs' hm' hcl' hcr'
  | .nat => simp only [substAt]; exact .nat
  | .zero => simp only [substAt]; exact .zero
  | .natLit => simp only [substAt]; exact .natLit
  | .succ hn => simpa [substAt] using SemTyped.succ (semTyped_substAt hClosed hn hrel)
  | @SemTyped.elimNat _ _ _ m b st s lm hlm hm hb hst hs =>
    have hm' := semTyped_substAt hClosed hm (ctxSubstRel_push hClosed hrel); simp only [substAt] at hm'
    have hb' := semTyped_substAt hClosed hb hrel; rw [substAt_subst] at hb'; simp only [substAt] at hb'
    have hst' := semTyped_substAt hClosed hst (ctxSubstRel_push hClosed (ctxSubstRel_push hClosed hrel))
    rw [substAt_subst] at hst'
    simp only [substAt, show (1 == d + 1 + 1) = false from by simp,
               show ¬ (1 > d + 1 + 1) from by omega, ↓reduceIte] at hst'
    rw [show substAt (lift m 2 1) val (d + 1 + 1 + 1) = lift (substAt m val (d + 1)) 2 1 by
          exact (lift_substAt_le m val 2 1 (d + 1) (by omega)).symm] at hst'
    have hs' := semTyped_substAt hClosed hs hrel; simp only [substAt] at hs'
    simp only [substAt]; rw [substAt_subst]
    exact .elimNat hlm hm' hb' hst' hs'
  | .id hl ht h1 h2 =>
    simpa [substAt] using SemTyped.id hl (semTyped_substAt hClosed ht hrel)
      (semTyped_substAt hClosed h1 hrel) (semTyped_substAt hClosed h2 hrel)
  | .refl hl ht ha =>
    simpa [substAt] using SemTyped.refl hl (semTyped_substAt hClosed ht hrel) (semTyped_substAt hClosed ha hrel)
  | @SemTyped.j _ _ _ m b eq aTy lhs rhs lm hlm heq hm hb =>
    have heq' := semTyped_substAt hClosed heq hrel; simp only [substAt] at heq'
    have hm' := semTyped_substAt hClosed hm (ctxSubstRel_push hClosed (ctxSubstRel_push hClosed hrel))
    simp only [substAt, show (0 == d + 1) = false from by simp, show ¬ (0 > d + 1) from by omega, ↓reduceIte] at hm'
    rw [← lift_substAt_le aTy val 1 0 d (Nat.zero_le d),
        ← lift_substAt_le lhs val 1 0 d (Nat.zero_le d)] at hm'
    have hb' := semTyped_substAt hClosed hb hrel; rw [substAt_subst2] at hb'; simp only [substAt] at hb'
    simp only [substAt]; rw [substAt_subst2]
    exact .j hlm heq' hm' hb'
  | .sEq hl ht h1 h2 =>
    simpa [substAt] using SemTyped.sEq hl (semTyped_substAt hClosed ht hrel)
      (semTyped_substAt hClosed h1 hrel) (semTyped_substAt hClosed h2 hrel)
  | .sRefl hl ht ha =>
    simpa [substAt] using SemTyped.sRefl hl (semTyped_substAt hClosed ht hrel) (semTyped_substAt hClosed ha hrel)
  | .sEmpty hl => simp only [substAt]; exact .sEmpty hl
  | .elimSEmpty hls hlm hs hm =>
    simp only [substAt]; rw [substAt_subst]
    exact .elimSEmpty hls hlm (semTyped_substAt hClosed hs hrel)
      (semTyped_substAt hClosed hm (ctxSubstRel_push hClosed hrel))
  | .squash hl h1 => simpa [substAt] using SemTyped.squash hl (semTyped_substAt hClosed h1 hrel)
  | .mkSquash hl ht ha =>
    simpa [substAt] using SemTyped.mkSquash hl (semTyped_substAt hClosed ht hrel) (semTyped_substAt hClosed ha hrel)
  | @SemTyped.elimSquash _ _ _ m c0 s srcTy lm hlm hs hm hc =>
    have hs' := semTyped_substAt hClosed hs hrel; simp only [substAt] at hs'
    have hm' := semTyped_substAt hClosed hm (ctxSubstRel_push hClosed hrel); simp only [substAt] at hm'
    have hc' := semTyped_substAt hClosed hc (ctxSubstRel_push hClosed hrel)
    simp only [substAt] at hc' ⊢
    rw [substAt_subst] at hc'
    simp only [substAt, show (0 == d + 1) = false from by simp, show ¬ (0 > d + 1) from by omega, ↓reduceIte] at hc'
    rw [show substAt (lift m 1 1) val (d + 1 + 1) = lift (substAt m val (d + 1)) 1 1 by
          exact (lift_substAt_le m val 1 1 (d + 1) (by omega)).symm,
        ← lift_substAt_le srcTy val 1 0 d (Nat.zero_le d)] at hc'
    rw [substAt_subst]
    exact .elimSquash hlm hs' hm' hc'
  | .unsquashEmpty hl hs => simpa [substAt] using SemTyped.unsquashEmpty hl (semTyped_substAt hClosed hs hrel)
  | .w hl1 hl2 h1 h2 =>
    simpa [substAt] using SemTyped.w hl1 hl2 (semTyped_substAt hClosed h1 hrel)
      (semTyped_substAt hClosed h2 (ctxSubstRel_push hClosed hrel))
  | @SemTyped.sup _ _ _ shape pos a f l1 l2 hl1 hl2 h1 h2 ha hf =>
    have h1' := semTyped_substAt hClosed h1 hrel
    have h2' := semTyped_substAt hClosed h2 (ctxSubstRel_push hClosed hrel)
    have ha' := semTyped_substAt hClosed ha hrel
    have hf' := semTyped_substAt hClosed hf hrel
    simp only [substAt] at h1' h2' hf' ⊢
    rw [substAt_subst] at hf'
    rw [show substAt (lift (.w shape pos) 1 0) val (d + 1) =
          lift (.w (substAt shape val d) (substAt pos val (d + 1))) 1 0 by
        have := (lift_substAt_le (.w shape pos) val 1 0 d (Nat.zero_le d)).symm
        simpa [substAt] using this] at hf'
    exact .sup hl1 hl2 h1' h2' ha' hf'
  | @SemTyped.elimW _ _ _ m st s shape pos lm hlm hs hm hst =>
    have hs' := semTyped_substAt hClosed hs hrel; simp only [substAt] at hs'
    have hm' := semTyped_substAt hClosed hm (ctxSubstRel_push hClosed hrel); simp only [substAt] at hm'
    have hst' := semTyped_substAt hClosed hst (ctxSubstRel_push hClosed (ctxSubstRel_push hClosed (ctxSubstRel_push hClosed hrel)))
    have harg1 : substAt (.pi pos (lift (.w shape pos) 2 0)) val (d + 1) =
        .pi (substAt pos val (d + 1)) (lift (.w (substAt shape val d) (substAt pos val (d + 1))) 2 0) := by
      simp only [substAt]; congr 1
      have := (lift_substAt_le (.w shape pos) val 2 0 d (Nat.zero_le d)).symm
      simpa [substAt] using this
    have harg2 : substAt (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))) val (d + 2) =
        .pi (lift (substAt pos val (d + 1)) 1 0)
            (subst (lift (substAt m val (d + 1)) 3 1) (.app (.var 1) (.var 0))) := by
      rw [show substAt (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))) val (d + 2) =
            .pi (substAt (lift pos 1 0) val (d + 2))
                (substAt (subst (lift m 3 1) (.app (.var 1) (.var 0))) val (d + 3)) by rfl]
      rw [← lift_substAt_le pos val 1 0 (d + 1) (Nat.zero_le _), substAt_subst,
          show substAt (lift m 3 1) val (d + 3 + 1) = lift (substAt m val (d + 1)) 3 1 by
            exact (lift_substAt_le m val 3 1 (d + 1) (by omega)).symm]
      simp [substAt, show ¬ (1 > d + 3) from by omega, show ¬ (0 > d + 3) from by omega]
    have hret : substAt (subst (lift m 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) val (d + 3) =
        subst (lift (substAt m val (d + 1)) 3 1)
          (.sup (lift (substAt shape val d) 3 0) (lift (substAt pos val (d + 1)) 3 1) (.var 2) (.var 1)) := by
      rw [substAt_subst]
      congr 1
      · exact (lift_substAt_le m val 3 1 (d + 1) (by omega)).symm
      · simp only [substAt, show (2 == d + 3) = false from by simp, show ¬ (2 > d + 3) from by omega,
                   show (1 == d + 3) = false from by simp, show ¬ (1 > d + 3) from by omega, ↓reduceIte]
        congr 1
        · exact (lift_substAt_le shape val 3 0 d (Nat.zero_le d)).symm
        · exact (lift_substAt_le pos val 3 1 (d + 1) (by omega)).symm
    rw [harg1, harg2, hret] at hst'
    simp only [substAt]; rw [substAt_subst]
    exact .elimW hlm hs' hm' hst'
  | .wf hl h1 h2 =>
    simpa [substAt] using SemTyped.wf hl (semTyped_substAt hClosed h1 hrel)
      (semTyped_substAt hClosed h2 (ctxSubstRel_push hClosed hrel))
  | @SemTyped.supf _ _ _ l shape arity a cs hl h1 h2 ha hcs =>
    have h1' := semTyped_substAt hClosed h1 hrel
    have h2' := semTyped_substAt hClosed h2 (ctxSubstRel_push hClosed hrel)
    have ha' := semTyped_substAt hClosed ha hrel
    have hcs' := semTyped_substAt hClosed hcs hrel
    simp only [substAt] at h1' h2' ⊢
    rw [substAt_mkVec, substAt_subst] at hcs'
    exact .supf hl h1' h2' ha' hcs'
  | @SemTyped.elimWf _ _ _ l m st s shape arity lm hl hlm ha hs hm hst =>
    have ha' := semTyped_substAt hClosed ha (ctxSubstRel_push hClosed hrel); simp only [substAt] at ha'
    have hs' := semTyped_substAt hClosed hs hrel; simp only [substAt] at hs'
    have hm' := semTyped_substAt hClosed hm (ctxSubstRel_push hClosed hrel); simp only [substAt] at hm'
    have hst' := semTyped_substAt hClosed hst (ctxSubstRel_push hClosed (ctxSubstRel_push hClosed (ctxSubstRel_push hClosed hrel)))
    have harg1 : substAt (mkVec l (lift (.wf l shape arity) 1 0) arity) val (d + 1) =
        mkVec l (lift (.wf l (substAt shape val d) (substAt arity val (d + 1))) 1 0) (substAt arity val (d + 1)) := by
      rw [substAt_mkVec]; congr 1
      have := (lift_substAt_le (.wf l shape arity) val 1 0 d (Nat.zero_le d)).symm
      simpa [substAt] using this
    have harg2 : substAt (.pi (mkFin (lift arity 1 0))
          (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))) val (d + 2) =
        .pi (mkFin (lift (substAt arity val (d + 1)) 1 0))
          (subst (lift (substAt m val (d + 1)) 3 1)
            (mkNth l (lift (.wf l (substAt shape val d) (substAt arity val (d + 1))) 3 0)
              (lift (substAt arity val (d + 1)) 2 0) (.var 1) (.var 0))) := by
      rw [show substAt (.pi (mkFin (lift arity 1 0))
            (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))) val (d + 2) =
          .pi (substAt (mkFin (lift arity 1 0)) val (d + 2))
            (substAt (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0))) val (d + 3)) by rfl]
      rw [substAt_mkFin, ← lift_substAt_le arity val 1 0 (d + 1) (Nat.zero_le _), substAt_subst, substAt_mkNth,
          show substAt (lift m 3 1) val (d + 3 + 1) = lift (substAt m val (d + 1)) 3 1 by
            exact (lift_substAt_le m val 3 1 (d + 1) (by omega)).symm,
          show substAt (lift (.wf l shape arity) 3 0) val (d + 3) =
            lift (.wf l (substAt shape val d) (substAt arity val (d + 1))) 3 0 by
            have := (lift_substAt_le (.wf l shape arity) val 3 0 d (Nat.zero_le d)).symm
            simpa [substAt] using this,
          show substAt (lift arity 2 0) val (d + 3) = lift (substAt arity val (d + 1)) 2 0 by
            exact (lift_substAt_le arity val 2 0 (d + 1) (Nat.zero_le _)).symm]
      simp [substAt, show ¬ (1 > d + 3) from by omega, show ¬ (0 > d + 3) from by omega]
    have hret : substAt (subst (lift m 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) val (d + 3) =
        subst (lift (substAt m val (d + 1)) 3 1)
          (.supf l (lift (substAt shape val d) 3 0) (lift (substAt arity val (d + 1)) 3 1) (.var 2) (.var 1)) := by
      rw [substAt_subst]
      congr 1
      · exact (lift_substAt_le m val 3 1 (d + 1) (by omega)).symm
      · simp only [substAt, show (2 == d + 3) = false from by simp, show ¬ (2 > d + 3) from by omega,
                   show (1 == d + 3) = false from by simp, show ¬ (1 > d + 3) from by omega, ↓reduceIte]
        congr 1
        · exact (lift_substAt_le shape val 3 0 d (Nat.zero_le d)).symm
        · exact (lift_substAt_le arity val 3 1 (d + 1) (by omega)).symm
    rw [harg1, harg2, hret] at hst'
    simp only [substAt]; rw [substAt_subst]
    exact .elimWf hl hlm ha' hs' hm' hst'
  | .convSem he ht heq =>
    exact .convSem (semTyped_substAt hClosed he hrel) (semIsType_substAt hClosed ht hrel) fun ρ hρ => by
      rw [evalT_substAt, evalT_substAt]; exact heq _ (hrel.2 ρ hρ)
termination_by structural h

theorem semIsType_substAt {env : Env} {ev : EnvVal} (hClosed : EnvClosed env)
    {ctx1 : Ctx} {ty : Expr} (h : SemIsType env ev ctx1 ty)
    {val : Expr} {d : Nat} {ctx2 : Ctx} (hrel : CtxSubstRel env ev val d ctx1 ctx2) :
    SemIsType env ev ctx2 (substAt ty val d) := by
  match h with
  | .ofSort hl ht => exact .ofSort hl (by simpa [substAt] using semTyped_substAt hClosed ht hrel)
  | .topSort => simp only [substAt]; exact .topSort
  | .topPi hl1 hdom hcod =>
    simpa [substAt] using SemIsType.topPi hl1 (semTyped_substAt hClosed hdom hrel)
      (semIsType_substAt hClosed hcod (ctxSubstRel_push hClosed hrel))
termination_by structural h

end

theorem semTyped_subst {env : Env} {ev : EnvVal} (hClosed : EnvClosed env) (henv : EnvSatT env ev)
    {ctx : Ctx} {A body cod val : Expr}
    (hb : SemTyped env ev (ctx.push A) body cod) (hval : SemTyped env ev ctx val A) :
    SemTyped env ev ctx (subst body val) (subst cod val) :=
  semTyped_substAt hClosed hb (ctxSubstRel_zero henv hval)

theorem semTyped_subst2 {env : Env} {ev : EnvVal} (hClosed : EnvClosed env) (henv : EnvSatT env ev)
    {ctx : Ctx} {A B body cod v1 v0 : Expr}
    (hb : SemTyped env ev ((ctx.push A).push B) body cod)
    (hv1 : SemTyped env ev ctx v1 A) (hv0 : SemTyped env ev ctx v0 (subst B v1)) :
    SemTyped env ev ctx (subst2 body v1 v0) (subst2 cod v1 v0) := by
  have h1 := semTyped_substAt hClosed hb (ctxSubstRel_push hClosed (ctxSubstRel_zero henv hv1))
  exact semTyped_subst hClosed henv h1 hv0

theorem semTyped_subst3 {env : Env} {ev : EnvVal} (hClosed : EnvClosed env) (henv : EnvSatT env ev)
    {ctx : Ctx} {A B C body cod v2 v1 v0 : Expr}
    (hb : SemTyped env ev (((ctx.push A).push B).push C) body cod)
    (hv2 : SemTyped env ev ctx v2 A)
    (hv1 : SemTyped env ev ctx v1 (subst B v2))
    (hv0 : SemTyped env ev ctx v0 (subst2 C v2 v1)) :
    SemTyped env ev ctx (subst3 body v2 v1 v0) (subst3 cod v2 v1 v0) := by
  have h1 := semTyped_substAt hClosed hb
    (ctxSubstRel_push hClosed (ctxSubstRel_push hClosed (ctxSubstRel_zero henv hv2)))
  exact semTyped_subst2 hClosed henv h1 hv1 hv0

theorem semIsType_subst {env : Env} {ev : EnvVal} (hClosed : EnvClosed env) (henv : EnvSatT env ev)
    {ctx : Ctx} {A ty val : Expr}
    (hty : SemIsType env ev (ctx.push A) ty) (hval : SemTyped env ev ctx val A) :
    SemIsType env ev ctx (subst ty val) :=
  semIsType_substAt hClosed hty (ctxSubstRel_zero henv hval)

-- ---- Context Conversion (`CtxEquiv`) ----

/-- Two contexts `ctx1` and `ctx2` are semantically equivalent (allowing identical slots without extra typing). -/
def CtxEquiv (env : Env) (ev : EnvVal) (ctx1 ctx2 : Ctx) : Prop :=
  (∀ i ty1, ctx1.lookup i = some ty1 →
    ∃ ty2, ctx2.lookup i = some ty2 ∧
      (ty1 = ty2 ∨ (SemIsType env ev ctx2 ty1 ∧
                    ∀ ρ, CtxSatT ev ctx2 ρ → evalT ev ty2 ρ = evalT ev ty1 ρ))) ∧
  (∀ ρ, CtxSatT ev ctx2 ρ → CtxSatT ev ctx1 ρ)

private theorem ctxEquiv_push {env : Env} {ev : EnvVal} (hClosed : EnvClosed env)
    {ctx1 ctx2 : Ctx} {A1 A2 : Expr}
    (heq : CtxEquiv env ev ctx1 ctx2)
    (hA1 : SemIsType env ev ctx2 A1)
    (hAeq : ∀ ρ, CtxSatT ev ctx2 ρ → evalT ev A2 ρ = evalT ev A1 ρ) :
    CtxEquiv env ev (ctx1.push A1) (ctx2.push A2) := by
  have htail : ∀ ρ, CtxSatT ev (ctx2.push A2) ρ → CtxSatT ev ctx2 (dropAt 1 0 ρ) := by
    intro ρ hρ i ty hl'
    have h1 := hρ (i + 1) (lift ty 1 0) (by rw [ctx_lookup_push_succ, hl']; rfl)
    rw [evalT_lift] at h1; simpa [dropAt] using h1
  constructor
  · intro i ty1 hlk
    cases i with
    | zero =>
      rw [ctx_lookup_push_zero] at hlk; cases hlk
      refine ⟨lift A2 1 0, ctx_lookup_push_zero _ _, Or.inr ⟨semIsType_lift hClosed hA1 (ctxLiftRel_push1 ev ctx2 A2),
        fun ρ hρ => by rw [evalT_lift, evalT_lift]; exact hAeq _ (htail ρ hρ)⟩⟩
    | succ j =>
      rw [ctx_lookup_push_succ] at hlk
      cases hlj : ctx1.lookup j with
      | none => rw [hlj] at hlk; cases hlk
      | some t0 =>
        rw [hlj] at hlk; cases hlk
        obtain ⟨t2, hlk2, hdisj⟩ := heq.1 j t0 hlj
        refine ⟨lift t2 1 0, by rw [ctx_lookup_push_succ, hlk2]; rfl, ?_⟩
        rcases hdisj with rfl | ⟨ht0, hteq⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨semIsType_lift hClosed ht0 (ctxLiftRel_push1 ev ctx2 A2),
            fun ρ hρ => by rw [evalT_lift, evalT_lift]; exact hteq _ (htail ρ hρ)⟩
  · intro ρ hρ i ty1 hlk
    cases i with
    | zero =>
      rw [ctx_lookup_push_zero] at hlk; cases hlk
      have h0 := hρ 0 (lift A2 1 0) (ctx_lookup_push_zero _ _)
      rw [evalT_lift] at h0 ⊢
      rw [← hAeq _ (htail ρ hρ)]; exact h0
    | succ j =>
      rw [ctx_lookup_push_succ] at hlk
      cases hlj : ctx1.lookup j with
      | none => rw [hlj] at hlk; cases hlk
      | some t0 =>
        rw [hlj] at hlk; cases hlk
        have hprev := heq.2 (dropAt 1 0 ρ) (htail ρ hρ) j t0 hlj
        rw [evalT_lift]; simpa [dropAt] using hprev

private theorem ctxEquiv_push_same {env : Env} {ev : EnvVal} (hClosed : EnvClosed env)
    {ctx1 ctx2 : Ctx} (A : Expr) (heq : CtxEquiv env ev ctx1 ctx2) :
    CtxEquiv env ev (ctx1.push A) (ctx2.push A) := by
  have htail : ∀ ρ, CtxSatT ev (ctx2.push A) ρ → CtxSatT ev ctx2 (dropAt 1 0 ρ) := by
    intro ρ hρ i ty hl'
    have h1 := hρ (i + 1) (lift ty 1 0) (by rw [ctx_lookup_push_succ, hl']; rfl)
    rw [evalT_lift] at h1; simpa [dropAt] using h1
  constructor
  · intro i ty1 hlk
    cases i with
    | zero =>
      rw [ctx_lookup_push_zero] at hlk; cases hlk
      exact ⟨lift A 1 0, ctx_lookup_push_zero _ _, Or.inl rfl⟩
    | succ j =>
      rw [ctx_lookup_push_succ] at hlk
      cases hlj : ctx1.lookup j with
      | none => rw [hlj] at hlk; cases hlk
      | some t0 =>
        rw [hlj] at hlk; cases hlk
        obtain ⟨t2, hlk2, hdisj⟩ := heq.1 j t0 hlj
        refine ⟨lift t2 1 0, by rw [ctx_lookup_push_succ, hlk2]; rfl, ?_⟩
        rcases hdisj with rfl | ⟨ht0, hteq⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨semIsType_lift hClosed ht0 (ctxLiftRel_push1 ev ctx2 A),
            fun ρ hρ => by rw [evalT_lift, evalT_lift]; exact hteq _ (htail ρ hρ)⟩
  · intro ρ hρ i ty1 hlk
    cases i with
    | zero =>
      rw [ctx_lookup_push_zero] at hlk; cases hlk
      exact hρ 0 (lift A 1 0) (ctx_lookup_push_zero _ _)
    | succ j =>
      rw [ctx_lookup_push_succ] at hlk
      cases hlj : ctx1.lookup j with
      | none => rw [hlj] at hlk; cases hlk
      | some t0 =>
        rw [hlj] at hlk; cases hlk
        have hprev := heq.2 (dropAt 1 0 ρ) (htail ρ hρ) j t0 hlj
        rw [evalT_lift]; simpa [dropAt] using hprev

theorem ctxEquiv_refl (env : Env) (ev : EnvVal) (ctx : Ctx) : CtxEquiv env ev ctx ctx :=
  ⟨fun _ ty hlk => ⟨ty, hlk, Or.inl rfl⟩, fun _ hρ => hρ⟩

mutual

/-- Context conversion preserves `SemTyped`. -/
theorem semTyped_ctx_conv {env : Env} {ev : EnvVal} (hClosed : EnvClosed env)
    {ctx1 : Ctx} {e ty : Expr} (h : SemTyped env ev ctx1 e ty)
    {ctx2 : Ctx} (heq : CtxEquiv env ev ctx1 ctx2) :
    SemTyped env ev ctx2 e ty := by
  match h with
  | .var hlk =>
    obtain ⟨ty2, hlk2, hdisj⟩ := heq.1 _ _ hlk
    rcases hdisj with rfl | ⟨hty1, hteq⟩
    · exact .var hlk2
    · exact .convSem (.var hlk2) hty1 hteq
  | .const hget => exact .const hget
  | .sort hl => exact .sort hl
  | .pi hl1 hl2 h1 h2 =>
    exact .pi hl1 hl2 (semTyped_ctx_conv hClosed h1 heq)
      (semTyped_ctx_conv hClosed h2 (ctxEquiv_push_same hClosed _ heq))
  | .lam hl1 h1 hb =>
    exact .lam hl1 (semTyped_ctx_conv hClosed h1 heq)
      (semTyped_ctx_conv hClosed hb (ctxEquiv_push_same hClosed _ heq))
  | .app hf ha => exact .app (semTyped_ctx_conv hClosed hf heq) (semTyped_ctx_conv hClosed ha heq)
  | .sigma hl1 hl2 h1 h2 =>
    exact .sigma hl1 hl2 (semTyped_ctx_conv hClosed h1 heq)
      (semTyped_ctx_conv hClosed h2 (ctxEquiv_push_same hClosed _ heq))
  | .pair hl1 hl2 h1 h2 ha hb =>
    exact .pair hl1 hl2 (semTyped_ctx_conv hClosed h1 heq)
      (semTyped_ctx_conv hClosed h2 (ctxEquiv_push_same hClosed _ heq))
      (semTyped_ctx_conv hClosed ha heq) (semTyped_ctx_conv hClosed hb heq)
  | .fst hp => exact .fst (semTyped_ctx_conv hClosed hp heq)
  | .snd hp => exact .snd (semTyped_ctx_conv hClosed hp heq)
  | .unit hl => exact .unit hl
  | .triv hl => exact .triv hl
  | .empty hl => exact .empty hl
  | .elimEmpty hls hlm hs hm =>
    exact .elimEmpty hls hlm (semTyped_ctx_conv hClosed hs heq)
      (semTyped_ctx_conv hClosed hm (ctxEquiv_push_same hClosed _ heq))
  | .sum hl1 hl2 h1 h2 => exact .sum hl1 hl2 (semTyped_ctx_conv hClosed h1 heq) (semTyped_ctx_conv hClosed h2 heq)
  | .inl hl1 hl2 h1 h2 hx =>
    exact .inl hl1 hl2 (semTyped_ctx_conv hClosed h1 heq) (semTyped_ctx_conv hClosed h2 heq) (semTyped_ctx_conv hClosed hx heq)
  | .inr hl1 hl2 h1 h2 hy =>
    exact .inr hl1 hl2 (semTyped_ctx_conv hClosed h1 heq) (semTyped_ctx_conv hClosed h2 heq) (semTyped_ctx_conv hClosed hy heq)
  | .case hlm hs hm hcl hcr =>
    exact .case hlm (semTyped_ctx_conv hClosed hs heq)
      (semTyped_ctx_conv hClosed hm (ctxEquiv_push_same hClosed _ heq))
      (semTyped_ctx_conv hClosed hcl (ctxEquiv_push_same hClosed _ heq))
      (semTyped_ctx_conv hClosed hcr (ctxEquiv_push_same hClosed _ heq))
  | .nat => exact .nat
  | .zero => exact .zero
  | .natLit => exact .natLit
  | .succ hn => exact .succ (semTyped_ctx_conv hClosed hn heq)
  | .elimNat hlm hm hb hst hs =>
    exact .elimNat hlm (semTyped_ctx_conv hClosed hm (ctxEquiv_push_same hClosed _ heq))
      (semTyped_ctx_conv hClosed hb heq)
      (semTyped_ctx_conv hClosed hst (ctxEquiv_push_same hClosed _ (ctxEquiv_push_same hClosed _ heq)))
      (semTyped_ctx_conv hClosed hs heq)
  | .id hl ht h1 h2 =>
    exact .id hl (semTyped_ctx_conv hClosed ht heq) (semTyped_ctx_conv hClosed h1 heq) (semTyped_ctx_conv hClosed h2 heq)
  | .refl hl ht ha => exact .refl hl (semTyped_ctx_conv hClosed ht heq) (semTyped_ctx_conv hClosed ha heq)
  | .j hlm heq0 hm hb =>
    exact .j hlm (semTyped_ctx_conv hClosed heq0 heq)
      (semTyped_ctx_conv hClosed hm (ctxEquiv_push_same hClosed _ (ctxEquiv_push_same hClosed _ heq)))
      (semTyped_ctx_conv hClosed hb heq)
  | .sEq hl ht h1 h2 =>
    exact .sEq hl (semTyped_ctx_conv hClosed ht heq) (semTyped_ctx_conv hClosed h1 heq) (semTyped_ctx_conv hClosed h2 heq)
  | .sRefl hl ht ha => exact .sRefl hl (semTyped_ctx_conv hClosed ht heq) (semTyped_ctx_conv hClosed ha heq)
  | .sEmpty hl => exact .sEmpty hl
  | .elimSEmpty hls hlm hs hm =>
    exact .elimSEmpty hls hlm (semTyped_ctx_conv hClosed hs heq)
      (semTyped_ctx_conv hClosed hm (ctxEquiv_push_same hClosed _ heq))
  | .squash hl h1 => exact .squash hl (semTyped_ctx_conv hClosed h1 heq)
  | .mkSquash hl ht ha => exact .mkSquash hl (semTyped_ctx_conv hClosed ht heq) (semTyped_ctx_conv hClosed ha heq)
  | .elimSquash hlm hs hm hc =>
    exact .elimSquash hlm (semTyped_ctx_conv hClosed hs heq)
      (semTyped_ctx_conv hClosed hm (ctxEquiv_push_same hClosed _ heq))
      (semTyped_ctx_conv hClosed hc (ctxEquiv_push_same hClosed _ heq))
  | .unsquashEmpty hl hs => exact .unsquashEmpty hl (semTyped_ctx_conv hClosed hs heq)
  | .w hl1 hl2 h1 h2 =>
    exact .w hl1 hl2 (semTyped_ctx_conv hClosed h1 heq)
      (semTyped_ctx_conv hClosed h2 (ctxEquiv_push_same hClosed _ heq))
  | .sup hl1 hl2 h1 h2 ha hf =>
    exact .sup hl1 hl2 (semTyped_ctx_conv hClosed h1 heq)
      (semTyped_ctx_conv hClosed h2 (ctxEquiv_push_same hClosed _ heq))
      (semTyped_ctx_conv hClosed ha heq) (semTyped_ctx_conv hClosed hf heq)
  | .elimW hlm hs hm hst =>
    exact .elimW hlm (semTyped_ctx_conv hClosed hs heq)
      (semTyped_ctx_conv hClosed hm (ctxEquiv_push_same hClosed _ heq))
      (semTyped_ctx_conv hClosed hst (ctxEquiv_push_same hClosed _ (ctxEquiv_push_same hClosed _ (ctxEquiv_push_same hClosed _ heq))))
  | .wf hl h1 h2 =>
    exact .wf hl (semTyped_ctx_conv hClosed h1 heq)
      (semTyped_ctx_conv hClosed h2 (ctxEquiv_push_same hClosed _ heq))
  | .supf hl h1 h2 ha hcs =>
    exact .supf hl (semTyped_ctx_conv hClosed h1 heq)
      (semTyped_ctx_conv hClosed h2 (ctxEquiv_push_same hClosed _ heq))
      (semTyped_ctx_conv hClosed ha heq) (semTyped_ctx_conv hClosed hcs heq)
  | .elimWf hl hlm ha hs hm hst =>
    exact .elimWf hl hlm (semTyped_ctx_conv hClosed ha (ctxEquiv_push_same hClosed _ heq))
      (semTyped_ctx_conv hClosed hs heq)
      (semTyped_ctx_conv hClosed hm (ctxEquiv_push_same hClosed _ heq))
      (semTyped_ctx_conv hClosed hst (ctxEquiv_push_same hClosed _ (ctxEquiv_push_same hClosed _ (ctxEquiv_push_same hClosed _ heq))))
  | .convSem he ht hteq =>
    exact .convSem (semTyped_ctx_conv hClosed he heq) (semIsType_ctx_conv hClosed ht heq)
      (fun ρ hρ => hteq ρ (heq.2 ρ hρ))
termination_by structural h

theorem semIsType_ctx_conv {env : Env} {ev : EnvVal} (hClosed : EnvClosed env)
    {ctx1 : Ctx} {ty : Expr} (h : SemIsType env ev ctx1 ty)
    {ctx2 : Ctx} (heq : CtxEquiv env ev ctx1 ctx2) :
    SemIsType env ev ctx2 ty := by
  match h with
  | .ofSort hl ht => exact .ofSort hl (semTyped_ctx_conv hClosed ht heq)
  | .topSort => exact .topSort
  | .topPi hl1 hdom hcod =>
    exact .topPi hl1 (semTyped_ctx_conv hClosed hdom heq)
      (semIsType_ctx_conv hClosed hcod (ctxEquiv_push_same hClosed _ heq))
termination_by structural h

end

theorem semTyped_ctx_push_conv {env : Env} {ev : EnvVal} (hClosed : EnvClosed env)
    {ctx : Ctx} {A1 A2 e ty : Expr}
    (h : SemTyped env ev (ctx.push A1) e ty)
    (hA1 : SemIsType env ev ctx A1)
    (hAeq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev A2 ρ = evalT ev A1 ρ) :
    SemTyped env ev (ctx.push A2) e ty :=
  semTyped_ctx_conv hClosed h (ctxEquiv_push hClosed (ctxEquiv_refl env ev ctx) hA1 hAeq)

theorem semIsType_ctx_push_conv {env : Env} {ev : EnvVal} (hClosed : EnvClosed env)
    {ctx : Ctx} {A1 A2 ty : Expr}
    (h : SemIsType env ev (ctx.push A1) ty)
    (hA1 : SemIsType env ev ctx A1)
    (hAeq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev A2 ρ = evalT ev A1 ρ) :
    SemIsType env ev (ctx.push A2) ty :=
  semIsType_ctx_conv hClosed h (ctxEquiv_push hClosed (ctxEquiv_refl env ev ctx) hA1 hAeq)

-- ---- `SemCtxWF`, `SemIsType` helpers, `levelsWithin`, and `looseBvars` ----

theorem semCtxWF_nil (env : Env) (ev : EnvVal) : SemCtxWF env ev #[] := by
  intro i ty hlk; simp [Ctx.lookup] at hlk

theorem semCtxWF_push {env : Env} {ev : EnvVal} (hClosed : EnvClosed env)
    {ctx : Ctx} {A : Expr} {l : Level}
    (hwf : SemCtxWF env ev ctx) (hl : l ≤ 3) (hA : SemTyped env ev ctx A (.sort l)) :
    SemCtxWF env ev (ctx.push A) := by
  intro i ty hlk
  cases i with
  | zero =>
    rw [ctx_lookup_push_zero] at hlk; cases hlk
    exact ⟨l, hl, by simpa [lift] using semTyped_weaken1 hClosed (A := A) hA⟩
  | succ j =>
    rw [ctx_lookup_push_succ] at hlk
    cases hlj : ctx.lookup j with
    | none => rw [hlj] at hlk; cases hlk
    | some ty0 =>
      rw [hlj] at hlk; cases hlk
      obtain ⟨l0, hl0, ht0⟩ := hwf j ty0 hlj
      exact ⟨l0, hl0, by simpa [lift] using semTyped_weaken1 hClosed (A := A) ht0⟩

theorem semIsType_weaken1 {env : Env} {ev : EnvVal} (hClosed : EnvClosed env)
    {ctx : Ctx} {A ty : Expr} (h : SemIsType env ev ctx ty) :
    SemIsType env ev (ctx.push A) (lift ty 1 0) :=
  semIsType_lift hClosed h (ctxLiftRel_push1 ev ctx A)

theorem semIsType_subst2 {env : Env} {ev : EnvVal} (hClosed : EnvClosed env) (henv : EnvSatT env ev)
    {ctx : Ctx} {A B ty v1 v0 : Expr}
    (h : SemIsType env ev ((ctx.push A).push B) ty)
    (hv1 : SemTyped env ev ctx v1 A) (hv0 : SemTyped env ev ctx v0 (subst B v1)) :
    SemIsType env ev ctx (subst2 ty v1 v0) :=
  semIsType_subst hClosed henv (semIsType_substAt hClosed h (ctxSubstRel_push hClosed (ctxSubstRel_zero henv hv1))) hv0

theorem semIsType_sort {env : Env} {ev : EnvVal} {ctx : Ctx} {l : Level} (hl : l ≤ 3) :
    SemIsType env ev ctx (.sort l) := by
  have hn : l.toNat ≤ 3 := UInt64.le_iff_toNat_le.mp hl
  have h3n : (3 : Level).toNat = 3 := by decide
  by_cases h2 : l.toNat ≤ 2
  · have hl2 : l ≤ 2 := UInt64.le_iff_toNat_le.mpr h2
    have hl1 : l + 1 ≤ 3 := by
      rw [UInt64.le_iff_toNat_le]
      have h1 : (1 : Level).toNat = 1 := by decide
      have hsz : UInt64.size = 18446744073709551616 := by decide
      rw [UInt64.toNat_add, h1]; omega
    exact .ofSort hl1 (.sort hl2)
  · have h3 : l = 3 := UInt64.toNat_inj.mp (by omega)
    subst h3; exact .topSort

private theorem lt3_of_le2 {l : Level} (hl : l ≤ 2) : decide (l < 3) = true := by
  rw [UInt64.le_iff_toNat_le] at hl
  have h2 : (2 : Level).toNat = 2 := by decide
  have h3 : (3 : Level).toNat = 3 := by decide
  exact decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by omega))

private theorem le2_of_lt3 {l : Level} (hl : decide (l < 3) = true) : l ≤ 2 := by
  have hlt : l < 3 := of_decide_eq_true hl
  rw [UInt64.lt_iff_toNat_lt] at hlt
  rw [UInt64.le_iff_toNat_le]
  have h2 : (2 : Level).toNat = 2 := by decide
  have h3 : (3 : Level).toNat = 3 := by decide
  omega

private theorem le3_of_decide {l : Level} (hl : decide (l ≤ 3) = true) : l ≤ 3 :=
  of_decide_eq_true hl

private theorem max_self_lvl (l : Level) : max l l = l := by
  simp [max]

private theorem max_zero_lvl (l : Level) : max (0 : Level) l = l := by
  simp only [max, Max.max, UInt64.le_iff_toNat_le, show (0 : Level).toNat = 0 by decide, Nat.zero_le, ↓reduceIte]

/-- Every `SemTyped` term syntactically satisfies `exprLevelsWithin 3 e = true`. -/
theorem semTyped_levelsWithin {env : Env} {ev : EnvVal} {ctx : Ctx} {e ty : Expr}
    (h : SemTyped env ev ctx e ty) : exprLevelsWithin 3 e = true := by
  match h with
  | .var _ | .const _ | .nat | .zero | .natLit => rfl
  | .sort hl => exact lt3_of_le2 hl
  | .unit hl | .triv hl | .empty hl | .sEmpty hl => exact decide_eq_true hl
  | .pi _ _ h1 h2 =>
    simp [exprLevelsWithin, semTyped_levelsWithin h1, semTyped_levelsWithin h2]
  | .lam _ h1 hb =>
    simp [exprLevelsWithin, semTyped_levelsWithin h1, semTyped_levelsWithin hb]
  | .app hf ha =>
    simp [exprLevelsWithin, semTyped_levelsWithin hf, semTyped_levelsWithin ha]
  | .sigma _ _ h1 h2 =>
    simp [exprLevelsWithin, semTyped_levelsWithin h1, semTyped_levelsWithin h2]
  | .pair _ _ h1 h2 ha hb =>
    simp [exprLevelsWithin, semTyped_levelsWithin h1, semTyped_levelsWithin h2,
          semTyped_levelsWithin ha, semTyped_levelsWithin hb]
  | .fst hp | .snd hp | .succ hp | .squash _ hp | .unsquashEmpty _ hp =>
    simp [exprLevelsWithin, semTyped_levelsWithin hp]
  | .elimEmpty _ _ hs hm | .elimSEmpty _ _ hs hm =>
    simp [exprLevelsWithin, semTyped_levelsWithin hm, semTyped_levelsWithin hs]
  | .sum _ _ h1 h2 =>
    simp [exprLevelsWithin, semTyped_levelsWithin h1, semTyped_levelsWithin h2]
  | .inl _ _ h1 h2 hx | .inr _ _ h1 h2 hx =>
    simp [exprLevelsWithin, semTyped_levelsWithin h1, semTyped_levelsWithin h2, semTyped_levelsWithin hx]
  | .case _ hs hm hcl hcr =>
    simp [exprLevelsWithin, semTyped_levelsWithin hm, semTyped_levelsWithin hcl,
          semTyped_levelsWithin hcr, semTyped_levelsWithin hs]
  | .elimNat _ hm hb hst hs =>
    simp [exprLevelsWithin, semTyped_levelsWithin hm, semTyped_levelsWithin hb,
          semTyped_levelsWithin hst, semTyped_levelsWithin hs]
  | .id _ ht h1 h2 | .sEq _ ht h1 h2 =>
    simp [exprLevelsWithin, semTyped_levelsWithin ht, semTyped_levelsWithin h1, semTyped_levelsWithin h2]
  | .refl _ ht ha | .sRefl _ ht ha | .mkSquash _ ht ha =>
    simp [exprLevelsWithin, semTyped_levelsWithin ht, semTyped_levelsWithin ha]
  | .j _ heq hm hb =>
    simp [exprLevelsWithin, semTyped_levelsWithin hm, semTyped_levelsWithin hb, semTyped_levelsWithin heq]
  | .elimSquash _ hs hm hc =>
    simp [exprLevelsWithin, semTyped_levelsWithin hm, semTyped_levelsWithin hc, semTyped_levelsWithin hs]
  | .w _ _ h1 h2 =>
    simp [exprLevelsWithin, semTyped_levelsWithin h1, semTyped_levelsWithin h2]
  | .sup _ _ h1 h2 ha hf =>
    simp [exprLevelsWithin, semTyped_levelsWithin h1, semTyped_levelsWithin h2,
          semTyped_levelsWithin ha, semTyped_levelsWithin hf]
  | .elimW _ hs hm hst =>
    simp [exprLevelsWithin, semTyped_levelsWithin hm, semTyped_levelsWithin hst, semTyped_levelsWithin hs]
  | .wf hl h1 h2 =>
    simp [exprLevelsWithin, lt3_of_le2 hl, semTyped_levelsWithin h1, semTyped_levelsWithin h2]
  | .supf hl h1 h2 ha hcs =>
    simp [exprLevelsWithin, lt3_of_le2 hl, semTyped_levelsWithin h1, semTyped_levelsWithin h2,
          semTyped_levelsWithin ha, semTyped_levelsWithin hcs]
  | .elimWf _ _ _ hs hm hst =>
    simp [exprLevelsWithin, semTyped_levelsWithin hm, semTyped_levelsWithin hst, semTyped_levelsWithin hs]
  | .convSem he _ _ => exact semTyped_levelsWithin he
termination_by structural h

/-- Every `SemTyped` term has all free de Bruijn variables `< ctx.size`. -/
theorem semTyped_looseBvars {env : Env} {ev : EnvVal} {ctx : Ctx} {e ty : Expr}
    (h : SemTyped env ev ctx e ty) : looseBvars e ≤ ctx.size := by
  match h with
  | @SemTyped.var _ _ _ i _ hlk =>
    simp only [Ctx.lookup] at hlk
    split at hlk
    · rename_i hlt; simp only [looseBvars]; omega
    · cases hlk
  | .const _ | .sort _ | .unit _ | .triv _ | .empty _ | .nat | .zero | .natLit | .sEmpty _ =>
    simp [looseBvars]
  | .pi _ _ h1 h2 | .lam _ h1 h2 | .sigma _ _ h1 h2 | .w _ _ h1 h2 | .wf _ h1 h2 =>
    have hb1 := semTyped_looseBvars h1
    have hb2 := semTyped_looseBvars h2
    simp only [Array.size_push] at hb2
    simp only [looseBvars]; omega
  | .app h1 h2 | .sum _ _ h1 h2 | .refl _ h1 h2 | .sRefl _ h1 h2 | .mkSquash _ h1 h2 =>
    have hb1 := semTyped_looseBvars h1
    have hb2 := semTyped_looseBvars h2
    simp only [looseBvars]; omega
  | .pair _ _ h1 h2 ha hb | .sup _ _ h1 h2 ha hb | .supf _ h1 h2 ha hb =>
    have hb1 := semTyped_looseBvars h1
    have hb2 := semTyped_looseBvars h2
    have hba := semTyped_looseBvars ha
    have hbb := semTyped_looseBvars hb
    simp only [Array.size_push] at hb2
    simp only [looseBvars]; omega
  | .fst hp | .snd hp | .succ hp | .squash _ hp | .unsquashEmpty _ hp =>
    simp [looseBvars, semTyped_looseBvars hp]
  | .elimEmpty _ _ hs hm | .elimSEmpty _ _ hs hm =>
    have hbs := semTyped_looseBvars hs
    have hbm := semTyped_looseBvars hm
    simp only [Array.size_push] at hbm
    simp only [looseBvars]; omega
  | .inl _ _ h1 h2 h3 | .inr _ _ h1 h2 h3 | .id _ h1 h2 h3 | .sEq _ h1 h2 h3 =>
    have hb1 := semTyped_looseBvars h1
    have hb2 := semTyped_looseBvars h2
    have hb3 := semTyped_looseBvars h3
    simp only [looseBvars]; omega
  | .case _ hs hm hcl hcr =>
    have hbs := semTyped_looseBvars hs
    have hbm := semTyped_looseBvars hm
    have hbl := semTyped_looseBvars hcl
    have hbr := semTyped_looseBvars hcr
    simp only [Array.size_push] at hbm hbl hbr
    simp only [looseBvars]; omega
  | .elimNat _ hm hb hst hs =>
    have hbm := semTyped_looseBvars hm
    have hbb := semTyped_looseBvars hb
    have hbst := semTyped_looseBvars hst
    have hbs := semTyped_looseBvars hs
    simp only [Array.size_push] at hbm hbst
    simp only [looseBvars]; omega
  | .j _ heq hm hb =>
    have hbe := semTyped_looseBvars heq
    have hbm := semTyped_looseBvars hm
    have hbb := semTyped_looseBvars hb
    simp only [Array.size_push] at hbm
    simp only [looseBvars]; omega
  | .elimSquash _ hs hm hc =>
    have hbs := semTyped_looseBvars hs
    have hbm := semTyped_looseBvars hm
    have hbc := semTyped_looseBvars hc
    simp only [Array.size_push] at hbm hbc
    simp only [looseBvars]; omega
  | .elimW _ hs hm hst | .elimWf _ _ _ hs hm hst =>
    have hbs := semTyped_looseBvars hs
    have hbm := semTyped_looseBvars hm
    have hbst := semTyped_looseBvars hst
    simp only [Array.size_push] at hbm hbst
    simp only [looseBvars]; omega
  | .convSem he _ _ => exact semTyped_looseBvars he
termination_by structural h

-- ---- Derived typing for `mkFin`, `mkVec`, `mkNth` ----

theorem semTyped_mkFin {env : Env} {ev : EnvVal} {ctx : Ctx} {len : Expr}
    (hlen : SemTyped env ev ctx len .nat) :
    SemTyped env ev ctx (mkFin len) (.sort 0) := by
  have hm : SemTyped env ev (ctx.push .nat) (.sort 0) (.sort 1) := .sort (by decide)
  have hb : SemTyped env ev ctx (.empty 0) (subst (.sort 0) .zero) := .empty (by decide)
  have hst : SemTyped env ev ((ctx.push .nat).push (.sort 0))
      (.sum (.unit 0) (.var 0)) (subst (lift (.sort 0) 2 1) (.succ (.var 1))) := by
    have hv0 : SemTyped env ev ((ctx.push .nat).push (.sort 0)) (.var 0) (.sort 0) :=
      .var (by rw [ctx_lookup_push_zero]; rfl)
    simpa [lift, subst, substAt, max_self_lvl] using SemTyped.sum (l1 := 0) (l2 := 0) (by decide) (by decide) (.unit (by decide)) hv0
  simpa [mkFin, subst, substAt] using SemTyped.elimNat (lm := 1) (by decide) hm hb hst hlen

theorem semTyped_mkVec {env : Env} {ev : EnvVal} (hClosed : EnvClosed env)
    {ctx : Ctx} {l : Level} {elem len : Expr}
    (hl : l ≤ 2) (helem : SemTyped env ev ctx elem (.sort l))
    (hlen : SemTyped env ev ctx len .nat) :
    SemTyped env ev ctx (mkVec l elem len) (.sort l) := by
  have hl1 : l + 1 ≤ 3 := by
    rw [UInt64.le_iff_toNat_le] at hl ⊢
    have h1 : (1 : Level).toNat = 1 := by decide
    have h2 : (2 : Level).toNat = 2 := by decide
    have h3 : (3 : Level).toNat = 3 := by decide
    have hsz : UInt64.size = 18446744073709551616 := by decide
    rw [UInt64.toNat_add, h1]; omega
  have hl3 : l ≤ 3 := le2_to_le3 hl
  have hm : SemTyped env ev (ctx.push .nat) (.sort l) (.sort (l + 1)) := .sort hl
  have hb : SemTyped env ev ctx (.unit l) (subst (.sort l) .zero) := .unit hl3
  have helem2 : SemTyped env ev ((ctx.push .nat).push (.sort l)) (lift elem 2 0) (.sort l) := by
    have h1 := semTyped_weaken1 hClosed (A := .nat) helem
    have h2 := semTyped_weaken1 hClosed (A := .sort l) h1
    rw [lift_lift elem 1 1 0 0 (Nat.le_refl _) (Nat.zero_le _)] at h2
    simpa [lift] using h2
  have hv1 : SemTyped env ev (((ctx.push .nat).push (.sort l)).push (lift elem 2 0)) (.var 1) (.sort l) :=
    .var (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
  have hst : SemTyped env ev ((ctx.push .nat).push (.sort l))
      (.sigma (lift elem 2 0) (.var 1)) (subst (lift (.sort l) 2 1) (.succ (.var 1))) := by
    have hmax : max l l = l := max_self_lvl l
    simpa [lift, subst, substAt, hmax] using SemTyped.sigma hl3 hl3 helem2 hv1
  simpa [mkVec, subst, substAt] using SemTyped.elimNat hl1 hm hb hst hlen

private theorem lift_var_zero (n : Nat) : lift (.var 0) n 0 = .var n := by
  rw [lift_var]; simp

private theorem semTyped_weakenN {env : Env} {ev : EnvVal} (hClosed : EnvClosed env)
    {ctx : Ctx} {A B e ty : Expr} (h : SemTyped env ev ctx e ty) :
    SemTyped env ev ((ctx.push A).push B) (lift e 2 0) (lift ty 2 0) := by
  have h1 := semTyped_weaken1 hClosed (A := A) h
  have h2 := semTyped_weaken1 hClosed (A := B) h1
  rwa [lift_lift e 1 1 0 0 (Nat.le_refl _) (Nat.zero_le _),
       lift_lift ty 1 1 0 0 (Nat.le_refl _) (Nat.zero_le _)] at h2

private theorem evalT_mkVec_succ (ev : EnvVal) (l : Level) (elem n : Expr) (ρ : LocalEnv)
    (hn : evalT ev n ρ ∈' natSet) :
    evalT ev (mkVec l elem (.succ n)) ρ =
    evalT ev (.sigma elem (lift (mkVec l elem n) 1 0)) ρ := by
  rcases mem_natSet.mp hn with ⟨k, hk⟩
  simp only [mkVec, evalT, hk]
  change elimNatSet _ _ (succSet (natOfNat k)) = _
  rw [elimNatSet_succ]
  simp only [evalT_lift, dropAt_succ_zero_cons, dropAt_zero, consEnv]
  apply cSigma_congr rfl
  intro x _
  simp only [evalT, hk, evalT_lift, dropAt_succ_zero_cons, dropAt_zero, consEnv]

private theorem evalT_mkFin_zero (ev : EnvVal) (ρ : LocalEnv) :
    evalT ev (mkFin .zero) ρ = evalT ev (.empty 0) ρ := by
  simp only [mkFin, evalT]
  exact elimNatSet_zero _ _

private theorem evalT_mkFin_succ (ev : EnvVal) (n : Expr) (ρ : LocalEnv)
    (hn : evalT ev n ρ ∈' natSet) :
    evalT ev (mkFin (.succ n)) ρ = evalT ev (.sum (.unit 0) (mkFin n)) ρ := by
  rcases mem_natSet.mp hn with ⟨k, hk⟩
  simp only [mkFin, evalT, hk]
  change elimNatSet _ _ (succSet (natOfNat k)) = _
  rw [elimNatSet_succ]
  simp only [consEnv]

theorem semTyped_mkNth {env : Env} {ev : EnvVal} (hClosed : EnvClosed env) (henv : EnvSatT env ev)
    {ctx : Ctx} {l : Level} {elem len cs idx : Expr}
    (hl : l ≤ 2) (helem : SemTyped env ev ctx elem (.sort l))
    (hlen : SemTyped env ev ctx len .nat)
    (hcs : SemTyped env ev ctx cs (mkVec l elem len))
    (hidx : SemTyped env ev ctx idx (mkFin len)) :
    SemTyped env ev ctx (mkNth l elem len cs idx) elem := by
  have hl3 : l ≤ 3 := le2_to_le3 hl
  have h03 : (0 : Level) ≤ 3 := by decide
  have hmax0 : max (0 : Level) l = l := max_zero_lvl l
  have hmaxl : max l l = l := max_self_lvl l
  -- Abbreviations matching `mkNth`
  let motive := Expr.pi (mkVec l (lift elem 1 0) (.var 0)) (.pi (mkFin (.var 1)) (lift elem 3 0))
  let base := Expr.lam (mkVec l elem .zero) (.lam (mkFin .zero) (.elimEmpty (lift elem 3 0) (.var 0)))
  let step := Expr.lam (mkVec l (lift elem 2 0) (.succ (.var 1)))
    (.lam (mkFin (.succ (.var 2)))
      (.case (lift elem 5 0) (.fst (.var 2)) (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0)))
  -- Lift helpers for `elem`
  have he1 : SemTyped env ev (ctx.push .nat) (lift elem 1 0) (.sort l) := by
    simpa [lift] using semTyped_weaken1 hClosed (A := .nat) helem
  have hv0_nat : SemTyped env ev (ctx.push .nat) (.var 0) .nat :=
    .var (by rw [ctx_lookup_push_zero]; rfl)
  have hvec1 : SemTyped env ev (ctx.push .nat) (mkVec l (lift elem 1 0) (.var 0)) (.sort l) :=
    semTyped_mkVec hClosed hl he1 hv0_nat
  have hv1_nat : SemTyped env ev ((ctx.push .nat).push (mkVec l (lift elem 1 0) (.var 0))) (.var 1) .nat :=
    .var (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
  have hfin1 : SemTyped env ev ((ctx.push .nat).push (mkVec l (lift elem 1 0) (.var 0))) (mkFin (.var 1)) (.sort 0) :=
    semTyped_mkFin hv1_nat
  have he3 : SemTyped env ev (((ctx.push .nat).push (mkVec l (lift elem 1 0) (.var 0))).push (mkFin (.var 1)))
      (lift elem 3 0) (.sort l) := by
    have h := semTyped_weakenN hClosed (A := mkVec l (lift elem 1 0) (.var 0)) (B := mkFin (.var 1)) he1
    rw [lift_lift elem 1 2 0 0 (Nat.le_refl _) (Nat.zero_le _)] at h
    simpa [lift] using h
  have hm : SemTyped env ev (ctx.push .nat) motive (.sort l) := by
    have hinner : SemTyped env ev ((ctx.push .nat).push (mkVec l (lift elem 1 0) (.var 0)))
        (.pi (mkFin (.var 1)) (lift elem 3 0)) (.sort l) := by
      simpa [hmax0] using SemTyped.pi h03 hl3 hfin1 he3
    simpa [motive, hmaxl] using SemTyped.pi hl3 hl3 hvec1 hinner
  -- Substitutions of `motive`
  have hsub_motive : ∀ n, subst motive n = .pi (mkVec l elem n) (.pi (mkFin (lift n 1 0)) (lift elem 2 0)) := by
    intro n
    simp only [motive, subst, substAt, substAt_mkVec, substAt_mkFin]
    rw [substAt_lift_same elem n 1 0 0 (by omega) (by omega),
        substAt_lift_same elem n 3 2 0 (by omega) (by omega)]
    simp [lift_zero]
  have hsub_motive_step :
      subst (lift motive 2 1) (.succ (.var 1)) =
      .pi (mkVec l (lift elem 2 0) (.succ (.var 1))) (.pi (mkFin (.succ (.var 2))) (lift elem 4 0)) := by
    have h2ne : (2 == 0) = false := rfl
    have h1 := lift_lift elem 1 2 0 1 (by omega) (by omega)
    have h3 := lift_lift elem 3 2 0 3 (by omega) (by omega)
    simp only [motive, lift, h2ne, Bool.false_eq_true, ↓reduceIte, lift_mkVec, lift_mkFin,
      show (1 : Nat) + 1 + 1 = 3 by omega, h1, h3]
    simp only [subst, substAt, substAt_mkVec, substAt_mkFin]
    rw [substAt_lift_same elem (.succ (.var 1)) 3 0 0 (by omega) (by omega),
        substAt_lift_same elem (.succ (.var 1)) 5 2 0 (by omega) (by omega)]
    rfl
  -- Base typing
  have hb : SemTyped env ev ctx base (subst motive .zero) := by
    rw [hsub_motive .zero]
    have hvec0 : SemTyped env ev ctx (mkVec l elem .zero) (.sort l) :=
      semTyped_mkVec hClosed hl helem .zero
    have hfin0 : SemTyped env ev (ctx.push (mkVec l elem .zero)) (mkFin .zero) (.sort 0) :=
      semTyped_mkFin .zero
    have hv0_fin : SemTyped env ev ((ctx.push (mkVec l elem .zero)).push (mkFin .zero)) (.var 0) (.empty 0) := by
      have hv : SemTyped env ev ((ctx.push (mkVec l elem .zero)).push (mkFin .zero)) (.var 0) (mkFin .zero) :=
        .var (by rw [ctx_lookup_push_zero, lift_mkFin]; rfl)
      exact .convSem hv (.ofSort h03 (.empty h03)) (fun ρ _ => evalT_mkFin_zero ev ρ)
    have he3_b : SemTyped env ev (((ctx.push (mkVec l elem .zero)).push (mkFin .zero)).push (.empty 0))
        (lift elem 3 0) (.sort l) := by
      have h1 := semTyped_weakenN hClosed (A := mkVec l elem .zero) (B := mkFin .zero) helem
      have h2 := semTyped_weaken1 hClosed (A := .empty 0) h1
      rw [lift_lift elem 2 1 0 0 (Nat.le_refl _) (Nat.zero_le _)] at h2
      simpa [lift] using h2
    have helim : SemTyped env ev ((ctx.push (mkVec l elem .zero)).push (mkFin .zero))
        (.elimEmpty (lift elem 3 0) (.var 0)) (lift elem 2 0) := by
      have h := SemTyped.elimEmpty h03 hl3 hv0_fin he3_b
      rwa [subst, substAt_lift_same elem (.var 0) 3 0 0 (by omega) (by omega)] at h
    simpa [base, lift] using SemTyped.lam hl3 hvec0 (SemTyped.lam h03 hfin0 helim)
  -- Step typing
  have hst : SemTyped env ev ((ctx.push .nat).push motive) step (subst (lift motive 2 1) (.succ (.var 1))) := by
    rw [hsub_motive_step]
    let c2 := (ctx.push .nat).push motive
    have he2 : SemTyped env ev c2 (lift elem 2 0) (.sort l) := by
      simpa [c2, lift] using semTyped_weakenN hClosed (A := .nat) (B := motive) helem
    have hv1_c2 : SemTyped env ev c2 (.var 1) .nat :=
      .var (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
    have hvec_c2 : SemTyped env ev c2 (mkVec l (lift elem 2 0) (.succ (.var 1))) (.sort l) :=
      semTyped_mkVec hClosed hl he2 (.succ hv1_c2)
    let c3 := c2.push (mkVec l (lift elem 2 0) (.succ (.var 1)))
    have hv2_c3 : SemTyped env ev c3 (.var 2) .nat :=
      .var (by rw [ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
    have hfin_c3 : SemTyped env ev c3 (mkFin (.succ (.var 2))) (.sort 0) :=
      semTyped_mkFin (.succ hv2_c3)
    let c4 := c3.push (mkFin (.succ (.var 2)))
    have hv3_c4 : SemTyped env ev c4 (.var 3) .nat :=
      .var (by rw [ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
    have he4 : SemTyped env ev c4 (lift elem 4 0) (.sort l) := by
      have h := semTyped_weakenN hClosed (A := mkVec l (lift elem 2 0) (.succ (.var 1)))
        (B := mkFin (.succ (.var 2))) he2
      rw [lift_lift elem 2 2 0 0 (Nat.le_refl _) (Nat.zero_le _)] at h
      simpa [c4, c3, lift] using h
    have hsumTy : SemTyped env ev c4 (.sum (.unit 0) (mkFin (.var 3))) (.sort 0) := by
      simpa [max_self_lvl] using SemTyped.sum h03 h03 (.unit h03) (semTyped_mkFin hv3_c4)
    have hscrut : SemTyped env ev c4 (.var 0) (.sum (.unit 0) (mkFin (.var 3))) := by
      have hv0 : SemTyped env ev c4 (.var 0) (mkFin (.succ (.var 3))) :=
        .var (by rw [ctx_lookup_push_zero, lift_mkFin]; rfl)
      refine .convSem hv0 (.ofSort h03 hsumTy) (fun ρ hρ => ?_)
      exact evalT_mkFin_succ ev (.var 3) ρ (by simpa [evalT, El_cNat] using semTyped_evalT henv hv3_c4 hρ)
    have hcaseM : SemTyped env ev (c4.push (.sum (.unit 0) (mkFin (.var 3)))) (lift elem 5 0) (.sort l) := by
      have h := semTyped_weaken1 hClosed (A := .sum (.unit 0) (mkFin (.var 3))) he4
      rw [lift_lift elem 4 1 0 0 (Nat.le_refl _) (Nat.zero_le _)] at h
      simpa [lift] using h
    -- Left branch: `.fst (.var 2)` in `c4.push (.unit 0)`
    have hcl : SemTyped env ev (c4.push (.unit 0)) (.fst (.var 2))
        (subst (lift (lift elem 5 0) 1 1) (.inl (lift (.unit 0) 1 0) (lift (mkFin (.var 3)) 1 0) (.var 0))) := by
      have h5 : lift (lift elem 5 0) 1 1 = lift elem 6 0 := lift_lift elem 5 1 0 1 (by omega) (by omega)
      rw [h5, subst, substAt_lift_same elem _ 6 0 0 (by omega) (by omega)]
      have he5 : SemTyped env ev (c4.push (.unit 0)) (lift elem 5 0) (.sort l) := by
        have h := semTyped_weaken1 hClosed (A := .unit 0) he4
        rw [lift_lift elem 4 1 0 0 (Nat.le_refl _) (Nat.zero_le _)] at h
        simpa [lift] using h
      have hv4 : SemTyped env ev (c4.push (.unit 0)) (.var 4) .nat :=
        .var (by rw [ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
      have hv2 : SemTyped env ev (c4.push (.unit 0)) (.var 2) (mkVec l (lift elem 5 0) (.succ (.var 4))) := by
        refine .var ?_
        rw [ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]
        simp only [Option.map_some, lift_mkVec]
        rw [lift_lift elem 2 1 0 0 (by omega) (by omega),
            lift_lift elem 3 1 0 0 (by omega) (by omega),
            lift_lift elem 4 1 0 0 (by omega) (by omega)]
        rfl
      have hsig : SemTyped env ev (c4.push (.unit 0))
          (.sigma (lift elem 5 0) (lift (mkVec l (lift elem 5 0) (.var 4)) 1 0)) (.sort l) := by
        have hv5 : SemTyped env ev ((c4.push (.unit 0)).push (lift elem 5 0)) (.var 5) .nat :=
          .var (by rw [ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
        have he6 : SemTyped env ev ((c4.push (.unit 0)).push (lift elem 5 0)) (lift elem 6 0) (.sort l) := by
          have h := semTyped_weaken1 hClosed (A := lift elem 5 0) he5
          rw [lift_lift elem 5 1 0 0 (by omega) (by omega)] at h
          simpa [lift] using h
        have hvec6 : SemTyped env ev ((c4.push (.unit 0)).push (lift elem 5 0))
            (lift (mkVec l (lift elem 5 0) (.var 4)) 1 0) (.sort l) := by
          rw [lift_mkVec, lift_lift elem 5 1 0 0 (by omega) (by omega)]
          exact semTyped_mkVec hClosed hl he6 hv5
        simpa [hmaxl] using SemTyped.sigma hl3 hl3 he5 hvec6
      have hv2' : SemTyped env ev (c4.push (.unit 0)) (.var 2)
          (.sigma (lift elem 5 0) (lift (mkVec l (lift elem 5 0) (.var 4)) 1 0)) :=
        .convSem hv2 (.ofSort hl3 hsig) (fun ρ hρ =>
          evalT_mkVec_succ ev l (lift elem 5 0) (.var 4) ρ
            (by simpa [evalT, El_cNat] using semTyped_evalT henv hv4 hρ))
      exact .fst hv2'
    -- Right branch: `.app (.app (.var 3) (.snd (.var 2))) (.var 0)` in `c4.push (mkFin (.var 3))`
    have hcr : SemTyped env ev (c4.push (mkFin (.var 3)))
        (.app (.app (.var 3) (.snd (.var 2))) (.var 0))
        (subst (lift (lift elem 5 0) 1 1) (.inr (lift (.unit 0) 1 0) (lift (mkFin (.var 3)) 1 0) (.var 0))) := by
      have h5 : lift (lift elem 5 0) 1 1 = lift elem 6 0 := lift_lift elem 5 1 0 1 (by omega) (by omega)
      rw [h5, subst, substAt_lift_same elem _ 6 0 0 (by omega) (by omega)]
      let c5 := c4.push (mkFin (.var 3))
      have he5 : SemTyped env ev c5 (lift elem 5 0) (.sort l) := by
        have h := semTyped_weaken1 hClosed (A := mkFin (.var 3)) he4
        rw [lift_lift elem 4 1 0 0 (by omega) (by omega)] at h
        simpa [c5, lift] using h
      have hv4 : SemTyped env ev c5 (.var 4) .nat :=
        .var (by rw [ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
      have hv0 : SemTyped env ev c5 (.var 0) (mkFin (.var 4)) :=
        .var (by rw [ctx_lookup_push_zero, lift_mkFin]; rfl)
      have hv2 : SemTyped env ev c5 (.var 2) (mkVec l (lift elem 5 0) (.succ (.var 4))) := by
        refine .var ?_
        rw [ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]
        simp only [Option.map_some, lift_mkVec]
        rw [lift_lift elem 2 1 0 0 (by omega) (by omega),
            lift_lift elem 3 1 0 0 (by omega) (by omega),
            lift_lift elem 4 1 0 0 (by omega) (by omega)]
        rfl
      have hsig : SemTyped env ev c5
          (.sigma (lift elem 5 0) (lift (mkVec l (lift elem 5 0) (.var 4)) 1 0)) (.sort l) := by
        have hv5 : SemTyped env ev (c5.push (lift elem 5 0)) (.var 5) .nat :=
          .var (by rw [ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
        have he6 : SemTyped env ev (c5.push (lift elem 5 0)) (lift elem 6 0) (.sort l) := by
          have h := semTyped_weaken1 hClosed (A := lift elem 5 0) he5
          rw [lift_lift elem 5 1 0 0 (by omega) (by omega)] at h
          simpa [lift] using h
        have hvec6 : SemTyped env ev (c5.push (lift elem 5 0))
            (lift (mkVec l (lift elem 5 0) (.var 4)) 1 0) (.sort l) := by
          rw [lift_mkVec, lift_lift elem 5 1 0 0 (by omega) (by omega)]
          exact semTyped_mkVec hClosed hl he6 hv5
        simpa [hmaxl] using SemTyped.sigma hl3 hl3 he5 hvec6
      have hsnd : SemTyped env ev c5 (.snd (.var 2)) (mkVec l (lift elem 5 0) (.var 4)) := by
        have hv2' : SemTyped env ev c5 (.var 2)
            (.sigma (lift elem 5 0) (lift (mkVec l (lift elem 5 0) (.var 4)) 1 0)) :=
          .convSem hv2 (.ofSort hl3 hsig) (fun ρ hρ =>
            evalT_mkVec_succ ev l (lift elem 5 0) (.var 4) ρ
              (by simpa [evalT, El_cNat] using semTyped_evalT henv hv4 hρ))
        have hs := SemTyped.snd hv2'
        rwa [subst, substAt_lift_same _ _ 1 0 0 (by omega) (by omega), lift_zero] at hs
      have hv3_ih : SemTyped env ev c5 (.var 3)
          (.pi (mkVec l (lift elem 5 0) (.var 4)) (.pi (mkFin (.var 5)) (lift elem 7 0))) := by
        refine .var ?_
        rw [ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]
        simp only [Option.map_some, motive]
        have hne : (1 == 0) = false := rfl
        simp only [lift, hne, Bool.false_eq_true, ↓reduceIte, lift_mkVec, lift_mkFin]
        rw [lift_lift elem 1 1 0 0 (by omega) (by omega),
            lift_lift elem 2 1 0 0 (by omega) (by omega),
            lift_lift elem 3 1 0 0 (by omega) (by omega),
            lift_lift elem 4 1 0 0 (by omega) (by omega),
            lift_lift elem 3 1 0 2 (by omega) (by omega),
            lift_lift elem 4 1 0 2 (by omega) (by omega),
            lift_lift elem 5 1 0 2 (by omega) (by omega),
            lift_lift elem 6 1 0 2 (by omega) (by omega)]
        simp [lift]
      have happ1 : SemTyped env ev c5 (.app (.var 3) (.snd (.var 2)))
          (.pi (mkFin (.var 4)) (lift elem 6 0)) := by
        have h := SemTyped.app hv3_ih hsnd
        simp only [subst, substAt, substAt_mkFin] at h
        rw [substAt_lift_same elem (.snd (.var 2)) 7 1 0 (by omega) (by omega)] at h
        exact h
      have happ2 := SemTyped.app happ1 hv0
      rwa [subst, substAt_lift_same elem (.var 0) 6 0 0 (by omega) (by omega)] at happ2
    have hcase : SemTyped env ev c4
        (.case (lift elem 5 0) (.fst (.var 2)) (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0))
        (lift elem 4 0) := by
      have h := SemTyped.case hl3 hscrut hcaseM hcl hcr
      rwa [subst, substAt_lift_same elem (.var 0) 5 0 0 (by omega) (by omega)] at h
    exact SemTyped.lam hl3 hvec_c2 (SemTyped.lam h03 hfin_c3 hcase)
  have helim : SemTyped env ev ctx (.elimNat motive base step len)
      (.pi (mkVec l elem len) (.pi (mkFin (lift len 1 0)) (lift elem 2 0))) := by
    rw [← hsub_motive len]
    exact SemTyped.elimNat hl3 hm hb hst hlen
  have happ1 : SemTyped env ev ctx (.app (.elimNat motive base step len) cs)
      (.pi (mkFin len) (lift elem 1 0)) := by
    have h := SemTyped.app helim hcs
    simp only [subst, substAt, substAt_mkFin] at h
    rw [substAt_lift_same len cs 1 0 0 (by omega) (by omega), lift_zero,
        substAt_lift_same elem cs 2 1 0 (by omega) (by omega)] at h
    exact h
  have happ2 := SemTyped.app happ1 hidx
  rw [subst, substAt_lift_same elem idx 1 0 0 (by omega) (by omega), lift_zero] at happ2
  exact happ2

-- ---- `EqOrSortHeaded` and Semantic Type Compatibility ----

/-- Two Tarski type codes are either equal, both sorts, or both `cPi` with identical
    domain code and `EqOrSortHeaded` codomains. This captures the exact semantic
    uniqueness of `SemTyped` (since only `.pi`/`.sigma`/`.w` over an uninhabited
    domain can differ in universe level, and that difference stays inside `cSort` /
    `cPi ... (cSort _)`). -/
inductive EqOrSortHeaded : ZFSet.{4} → ZFSet.{4} → Prop where
  | refl (x : ZFSet.{4}) : EqOrSortHeaded x x
  | sort (l1 l2 : Level) : EqOrSortHeaded (cSort l1) (cSort l2)
  | pi (A : ZFSet.{4}) (B1 B2 : ZFSet.{4} → ZFSet.{4}) :
      (∀ x, x ∈' El A → EqOrSortHeaded (B1 x) (B2 x)) →
      EqOrSortHeaded (cPi A B1) (cPi A B2)

theorem EqOrSortHeaded.symm {x y : ZFSet.{4}} (h : EqOrSortHeaded x y) : EqOrSortHeaded y x := by
  induction h with
  | refl x => exact .refl x
  | sort l1 l2 => exact .sort l2 l1
  | pi A B1 B2 _ ih => exact .pi A B2 B1 (fun x hx => ih x hx)

private theorem cSort_ne_cPi (l : Level) (A : ZFSet.{4}) (B : ZFSet.{4} → ZFSet.{4}) :
    cSort l ≠ cPi A B := by
  intro h; exact absurd (natOfNat_inj (pairSet_inj h).1) (by decide)

theorem EqOrSortHeaded.trans {x y z : ZFSet.{4}}
    (h1 : EqOrSortHeaded x y) (h2 : EqOrSortHeaded y z) : EqOrSortHeaded x z := by
  induction h1 generalizing z with
  | refl _ => exact h2
  | sort l1 l2 =>
    generalize hy : cSort l2 = y at h2
    cases h2 with
    | refl _ => rw [← hy]; exact .sort l1 l2
    | sort _ l3 => exact .sort l1 l3
    | pi A B1 B2 _ => exact absurd hy (cSort_ne_cPi l2 A B1)
  | pi A B1 B2 hB1 ih =>
    generalize hy : cPi A B2 = y at h2
    cases h2 with
    | refl _ => rw [← hy]; exact .pi A B1 B2 hB1
    | sort l1 _ => exact absurd hy.symm (cSort_ne_cPi l1 A B2)
    | pi A' B2' B3 hB2 =>
      obtain ⟨hA, hB⟩ := cPi_inj hy
      subst hA
      exact .pi A B1 B3 (fun x hx => ih x hx (by rw [hB x hx]; exact hB2 x hx))

theorem EqOrSortHeaded.eq_of_ne {x y : ZFSet.{4}} (h : EqOrSortHeaded x y)
    (hns : ∀ l, x ≠ cSort l) (hnp : ∀ A B, x ≠ cPi A B) : x = y := by
  cases h with
  | refl _ => rfl
  | sort l1 _ => exact absurd rfl (hns l1)
  | pi A B1 _ _ => exact absurd rfl (hnp A B1)

theorem EqOrSortHeaded.pi_inv {A1 A2 : ZFSet.{4}} {B1 B2 : ZFSet.{4} → ZFSet.{4}}
    (h : EqOrSortHeaded (cPi A1 B1) (cPi A2 B2)) :
    A1 = A2 ∧ ∀ x, x ∈' El A1 → EqOrSortHeaded (B1 x) (B2 x) := by
  generalize hx : cPi A1 B1 = x at h
  generalize hy : cPi A2 B2 = y at h
  cases h with
  | refl _ =>
    have heq : cPi A1 B1 = cPi A2 B2 := hx.trans hy.symm
    obtain ⟨hA, hB⟩ := cPi_inj heq
    exact ⟨hA, fun x hx' => by rw [hB x hx']; exact .refl _⟩
  | sort l1 _ => exact absurd hx.symm (cSort_ne_cPi l1 A1 B1)
  | pi A B1' B2' hB =>
    obtain ⟨hA1, h1⟩ := cPi_inj hx
    obtain ⟨hA2, h2⟩ := cPi_inj hy
    subst hA1; subst hA2
    exact ⟨rfl, fun x hx' => by rw [h1 x hx', h2 x hx']; exact hB x hx'⟩

-- Wait: for `EqOrSortHeaded.pi_inv` with `cases h`, Lean may need explicit equation!
-- Let's also define tag-mismatch helpers for non-sort/non-pi codes.
private theorem tag_ne {m n : Nat} {a b : ZFSet.{4}} (hne : m ≠ n) :
    pairSet (natOfNat m) a ≠ pairSet (natOfNat n) b := by
  intro h; exact hne (natOfNat_inj (pairSet_inj h).1)

theorem EqOrSortHeaded.eq_of_cSigma {A1 B1_ty : ZFSet.{4}} {B1 : ZFSet.{4} → ZFSet.{4}}
    (h : EqOrSortHeaded (cSigma A1 B1) B1_ty) : cSigma A1 B1 = B1_ty :=
  h.eq_of_ne (fun _ => tag_ne (by decide)) (fun _ _ => tag_ne (by decide))

theorem EqOrSortHeaded.eq_of_cSum {A1 B1 y : ZFSet.{4}}
    (h : EqOrSortHeaded (cSum A1 B1) y) : cSum A1 B1 = y :=
  h.eq_of_ne (fun _ => tag_ne (by decide)) (fun _ _ => tag_ne (by decide))

theorem EqOrSortHeaded.eq_of_cId {A a b y : ZFSet.{4}}
    (h : EqOrSortHeaded (cId A a b) y) : cId A a b = y :=
  h.eq_of_ne (fun _ => tag_ne (by decide)) (fun _ _ => tag_ne (by decide))

theorem EqOrSortHeaded.eq_of_cSEq {A a b y : ZFSet.{4}}
    (h : EqOrSortHeaded (cSEq A a b) y) : cSEq A a b = y :=
  h.eq_of_ne (fun _ => tag_ne (by decide)) (fun _ _ => tag_ne (by decide))

theorem EqOrSortHeaded.eq_of_cSquash {A y : ZFSet.{4}}
    (h : EqOrSortHeaded (cSquash A) y) : cSquash A = y :=
  h.eq_of_ne (fun _ => tag_ne (by decide)) (fun _ _ => tag_ne (by decide))

theorem EqOrSortHeaded.eq_of_cW {A : ZFSet.{4}} {B : ZFSet.{4} → ZFSet.{4}} {y : ZFSet.{4}}
    (h : EqOrSortHeaded (cW A B) y) : cW A B = y :=
  h.eq_of_ne (fun _ => tag_ne (by decide)) (fun _ _ => tag_ne (by decide))

theorem EqOrSortHeaded.eq_of_cWf {l : Level} {A : ZFSet.{4}} {ar : ZFSet.{4} → ZFSet.{4}} {y : ZFSet.{4}}
    (h : EqOrSortHeaded (cWf l A ar) y) : cWf l A ar = y :=
  h.eq_of_ne (fun _ => tag_ne (by decide)) (fun _ _ => tag_ne (by decide))

/-- Predicate identifying the non-`convSem` root constructors of `SemTyped`. -/
def SemTypedRoot (env : Env) (ev : EnvVal) (ctx : Ctx) : Expr → Expr → Prop
  | .var i, ty => ctx.lookup i = some ty
  | .const id, ty => ∃ d, env.get id = some d ∧ d.ty = ty
  | .sort l, ty => l ≤ 2 ∧ ty = .sort (l + 1)
  | .pi d c, ty => ∃ l1 l2, l1 ≤ 3 ∧ l2 ≤ 3 ∧
      SemTyped env ev ctx d (.sort l1) ∧ SemTyped env ev (ctx.push d) c (.sort l2) ∧ ty = .sort (max l1 l2)
  | .lam d b, ty => ∃ l1 cod, l1 ≤ 3 ∧
      SemTyped env ev ctx d (.sort l1) ∧ SemTyped env ev (ctx.push d) b cod ∧ ty = .pi d cod
  | .app f a, ty => ∃ d c, SemTyped env ev ctx f (.pi d c) ∧ SemTyped env ev ctx a d ∧ ty = subst c a
  | .sigma f s, ty => ∃ l1 l2, l1 ≤ 3 ∧ l2 ≤ 3 ∧
      SemTyped env ev ctx f (.sort l1) ∧ SemTyped env ev (ctx.push f) s (.sort l2) ∧ ty = .sort (max l1 l2)
  | .pair f s a b, ty => ∃ l1 l2, l1 ≤ 3 ∧ l2 ≤ 3 ∧
      SemTyped env ev ctx f (.sort l1) ∧ SemTyped env ev (ctx.push f) s (.sort l2) ∧
      SemTyped env ev ctx a f ∧ SemTyped env ev ctx b (subst s a) ∧ ty = .sigma f s
  | .fst p, ty => ∃ f s, SemTyped env ev ctx p (.sigma f s) ∧ ty = f
  | .snd p, ty => ∃ f s, SemTyped env ev ctx p (.sigma f s) ∧ ty = subst s (.fst p)
  | .unit l, ty => l ≤ 3 ∧ ty = .sort l
  | .triv l, ty => l ≤ 3 ∧ ty = .unit l
  | .empty l, ty => l ≤ 3 ∧ ty = .sort l
  | .elimEmpty m s, ty => ∃ ls lm, ls ≤ 3 ∧ lm ≤ 3 ∧
      SemTyped env ev ctx s (.empty ls) ∧ SemTyped env ev (ctx.push (.empty ls)) m (.sort lm) ∧ ty = subst m s
  | .sum a b, ty => ∃ l1 l2, l1 ≤ 3 ∧ l2 ≤ 3 ∧
      SemTyped env ev ctx a (.sort l1) ∧ SemTyped env ev ctx b (.sort l2) ∧ ty = .sort (max l1 l2)
  | .inl a b x, ty => ∃ l1 l2, l1 ≤ 3 ∧ l2 ≤ 3 ∧
      SemTyped env ev ctx a (.sort l1) ∧ SemTyped env ev ctx b (.sort l2) ∧
      SemTyped env ev ctx x a ∧ ty = .sum a b
  | .inr a b y, ty => ∃ l1 l2, l1 ≤ 3 ∧ l2 ≤ 3 ∧
      SemTyped env ev ctx a (.sort l1) ∧ SemTyped env ev ctx b (.sort l2) ∧
      SemTyped env ev ctx y b ∧ ty = .sum a b
  | .case m cl cr s, ty => ∃ lTy rTy lm, lm ≤ 3 ∧
      SemTyped env ev ctx s (.sum lTy rTy) ∧
      SemTyped env ev (ctx.push (.sum lTy rTy)) m (.sort lm) ∧
      SemTyped env ev (ctx.push lTy) cl (subst (lift m 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) ∧
      SemTyped env ev (ctx.push rTy) cr (subst (lift m 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) ∧
      ty = subst m s
  | .nat, ty => ty = .sort 0
  | .zero, ty => ty = .nat
  | .natLit _, ty => ty = .nat
  | .succ n, ty => SemTyped env ev ctx n .nat ∧ ty = .nat
  | .elimNat m b st s, ty => ∃ lm, lm ≤ 3 ∧
      SemTyped env ev (ctx.push .nat) m (.sort lm) ∧
      SemTyped env ev ctx b (subst m .zero) ∧
      SemTyped env ev ((ctx.push .nat).push m) st (subst (lift m 2 1) (.succ (.var 1))) ∧
      SemTyped env ev ctx s .nat ∧ ty = subst m s
  | .id a l r, ty => ∃ lv, lv ≤ 3 ∧
      SemTyped env ev ctx a (.sort lv) ∧ SemTyped env ev ctx l a ∧ SemTyped env ev ctx r a ∧ ty = .sort lv
  | .refl a x, ty => ∃ lv, lv ≤ 3 ∧
      SemTyped env ev ctx a (.sort lv) ∧ SemTyped env ev ctx x a ∧ ty = .id a x x
  | .j m b eq, ty => ∃ aTy lhs rhs lm, lm ≤ 3 ∧
      SemTyped env ev ctx eq (.id aTy lhs rhs) ∧
      SemTyped env ev ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0))) m (.sort lm) ∧
      SemTyped env ev ctx b (subst2 m lhs (.refl aTy lhs)) ∧ ty = subst2 m rhs eq
  | .sEq a l r, ty => ∃ lv, lv ≤ 3 ∧
      SemTyped env ev ctx a (.sort lv) ∧ SemTyped env ev ctx l a ∧ SemTyped env ev ctx r a ∧ ty = .sort lv
  | .sRefl a x, ty => ∃ lv, lv ≤ 3 ∧
      SemTyped env ev ctx a (.sort lv) ∧ SemTyped env ev ctx x a ∧ ty = .sEq a x x
  | .sEmpty l, ty => l ≤ 3 ∧ ty = .sort l
  | .elimSEmpty m s, ty => ∃ ls lm, ls ≤ 3 ∧ lm ≤ 3 ∧
      SemTyped env ev ctx s (.sEmpty ls) ∧ SemTyped env ev (ctx.push (.sEmpty ls)) m (.sort lm) ∧ ty = subst m s
  | .squash a, ty => ∃ lv, lv ≤ 3 ∧ SemTyped env ev ctx a (.sort lv) ∧ ty = .sort lv
  | .mkSquash a x, ty => ∃ lv, lv ≤ 3 ∧ SemTyped env ev ctx a (.sort lv) ∧ SemTyped env ev ctx x a ∧ ty = .squash a
  | .elimSquash m c s, ty => ∃ srcTy lm, lm ≤ 3 ∧
      SemTyped env ev ctx s (.squash srcTy) ∧
      SemTyped env ev (ctx.push (.squash srcTy)) m (.sort lm) ∧
      SemTyped env ev (ctx.push srcTy) c (.squash (subst (lift m 1 1) (.mkSquash (lift srcTy 1 0) (.var 0)))) ∧
      ty = .squash (subst m s)
  | .unsquashEmpty s, ty => ∃ lv, lv ≤ 3 ∧ SemTyped env ev ctx s (.squash (.empty lv)) ∧ ty = .empty lv
  | .w sh pos, ty => ∃ l1 l2, l1 ≤ 3 ∧ l2 ≤ 3 ∧
      SemTyped env ev ctx sh (.sort l1) ∧ SemTyped env ev (ctx.push sh) pos (.sort l2) ∧ ty = .sort (max l1 l2)
  | .sup sh pos a f, ty => ∃ l1 l2, l1 ≤ 3 ∧ l2 ≤ 3 ∧
      SemTyped env ev ctx sh (.sort l1) ∧ SemTyped env ev (ctx.push sh) pos (.sort l2) ∧
      SemTyped env ev ctx a sh ∧ SemTyped env ev ctx f (.pi (subst pos a) (lift (.w sh pos) 1 0)) ∧ ty = .w sh pos
  | .elimW m st s, ty => ∃ sh pos lm, lm ≤ 3 ∧
      SemTyped env ev ctx s (.w sh pos) ∧
      SemTyped env ev (ctx.push (.w sh pos)) m (.sort lm) ∧
      SemTyped env ev
        (((ctx.push sh).push (.pi pos (lift (.w sh pos) 2 0))).push
          (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))))
        st (subst (lift m 3 1) (.sup (lift sh 3 0) (lift pos 3 1) (.var 2) (.var 1))) ∧
      ty = subst m s
  | .wf l sh ar, ty => l ≤ 2 ∧
      SemTyped env ev ctx sh (.sort l) ∧ SemTyped env ev (ctx.push sh) ar .nat ∧ ty = .sort l
  | .supf l sh ar a cs, ty => l ≤ 2 ∧
      SemTyped env ev ctx sh (.sort l) ∧ SemTyped env ev (ctx.push sh) ar .nat ∧
      SemTyped env ev ctx a sh ∧ SemTyped env ev ctx cs (mkVec l (.wf l sh ar) (subst ar a)) ∧ ty = .wf l sh ar
  | .elimWf m st s, ty => ∃ l sh ar lm, l ≤ 2 ∧ lm ≤ 3 ∧
      SemTyped env ev (ctx.push sh) ar .nat ∧
      SemTyped env ev ctx s (.wf l sh ar) ∧
      SemTyped env ev (ctx.push (.wf l sh ar)) m (.sort lm) ∧
      SemTyped env ev
        (((ctx.push sh).push (mkVec l (lift (.wf l sh ar) 1 0) ar)).push
          (.pi (mkFin (lift ar 1 0))
            (subst (lift m 3 1) (mkNth l (lift (.wf l sh ar) 3 0) (lift ar 2 0) (.var 1) (.var 0)))))
        st (subst (lift m 3 1) (.supf l (lift sh 3 0) (lift ar 3 1) (.var 2) (.var 1))) ∧
      ty = subst m s

/-- Peel all trailing `convSem` steps from any `SemTyped` derivation. -/
theorem semTyped_peel {env : Env} {ev : EnvVal} {ctx : Ctx} {e ty : Expr}
    (h : SemTyped env ev ctx e ty) :
    ∃ ty0, SemTypedRoot env ev ctx e ty0 ∧
      ∀ ρ, CtxSatT ev ctx ρ → evalT ev ty0 ρ = evalT ev ty ρ := by
  match h with
  | .var hlk => exact ⟨_, hlk, fun _ _ => rfl⟩
  | .const hget => exact ⟨_, ⟨_, hget, rfl⟩, fun _ _ => rfl⟩
  | .sort hl => exact ⟨_, ⟨hl, rfl⟩, fun _ _ => rfl⟩
  | .pi hl1 hl2 h1 h2 => exact ⟨_, ⟨_, _, hl1, hl2, h1, h2, rfl⟩, fun _ _ => rfl⟩
  | .lam hl1 h1 hb => exact ⟨_, ⟨_, _, hl1, h1, hb, rfl⟩, fun _ _ => rfl⟩
  | .app hf ha => exact ⟨_, ⟨_, _, hf, ha, rfl⟩, fun _ _ => rfl⟩
  | .sigma hl1 hl2 h1 h2 => exact ⟨_, ⟨_, _, hl1, hl2, h1, h2, rfl⟩, fun _ _ => rfl⟩
  | .pair hl1 hl2 h1 h2 ha hb => exact ⟨_, ⟨_, _, hl1, hl2, h1, h2, ha, hb, rfl⟩, fun _ _ => rfl⟩
  | .fst hp => exact ⟨_, ⟨_, _, hp, rfl⟩, fun _ _ => rfl⟩
  | .snd hp => exact ⟨_, ⟨_, _, hp, rfl⟩, fun _ _ => rfl⟩
  | .unit hl => exact ⟨_, ⟨hl, rfl⟩, fun _ _ => rfl⟩
  | .triv hl => exact ⟨_, ⟨hl, rfl⟩, fun _ _ => rfl⟩
  | .empty hl => exact ⟨_, ⟨hl, rfl⟩, fun _ _ => rfl⟩
  | .elimEmpty hls hlm hs hm => exact ⟨_, ⟨_, _, hls, hlm, hs, hm, rfl⟩, fun _ _ => rfl⟩
  | .sum hl1 hl2 h1 h2 => exact ⟨_, ⟨_, _, hl1, hl2, h1, h2, rfl⟩, fun _ _ => rfl⟩
  | .inl hl1 hl2 h1 h2 hx => exact ⟨_, ⟨_, _, hl1, hl2, h1, h2, hx, rfl⟩, fun _ _ => rfl⟩
  | .inr hl1 hl2 h1 h2 hy => exact ⟨_, ⟨_, _, hl1, hl2, h1, h2, hy, rfl⟩, fun _ _ => rfl⟩
  | .case hlm hs hm hcl hcr => exact ⟨_, ⟨_, _, _, hlm, hs, hm, hcl, hcr, rfl⟩, fun _ _ => rfl⟩
  | .nat => exact ⟨_, rfl, fun _ _ => rfl⟩
  | .zero => exact ⟨_, rfl, fun _ _ => rfl⟩
  | .natLit => exact ⟨_, rfl, fun _ _ => rfl⟩
  | .succ hn => exact ⟨_, ⟨hn, rfl⟩, fun _ _ => rfl⟩
  | .elimNat hlm hm hb hst hs => exact ⟨_, ⟨_, hlm, hm, hb, hst, hs, rfl⟩, fun _ _ => rfl⟩
  | .id hl ht h1 h2 => exact ⟨_, ⟨_, hl, ht, h1, h2, rfl⟩, fun _ _ => rfl⟩
  | .refl hl ht ha => exact ⟨_, ⟨_, hl, ht, ha, rfl⟩, fun _ _ => rfl⟩
  | .j hlm heq hm hb => exact ⟨_, ⟨_, _, _, _, hlm, heq, hm, hb, rfl⟩, fun _ _ => rfl⟩
  | .sEq hl ht h1 h2 => exact ⟨_, ⟨_, hl, ht, h1, h2, rfl⟩, fun _ _ => rfl⟩
  | .sRefl hl ht ha => exact ⟨_, ⟨_, hl, ht, ha, rfl⟩, fun _ _ => rfl⟩
  | .sEmpty hl => exact ⟨_, ⟨hl, rfl⟩, fun _ _ => rfl⟩
  | .elimSEmpty hls hlm hs hm => exact ⟨_, ⟨_, _, hls, hlm, hs, hm, rfl⟩, fun _ _ => rfl⟩
  | .squash hl h1 => exact ⟨_, ⟨_, hl, h1, rfl⟩, fun _ _ => rfl⟩
  | .mkSquash hl ht ha => exact ⟨_, ⟨_, hl, ht, ha, rfl⟩, fun _ _ => rfl⟩
  | .elimSquash hlm hs hm hc => exact ⟨_, ⟨_, _, hlm, hs, hm, hc, rfl⟩, fun _ _ => rfl⟩
  | .unsquashEmpty hl hs => exact ⟨_, ⟨_, hl, hs, rfl⟩, fun _ _ => rfl⟩
  | .w hl1 hl2 h1 h2 => exact ⟨_, ⟨_, _, hl1, hl2, h1, h2, rfl⟩, fun _ _ => rfl⟩
  | .sup hl1 hl2 h1 h2 ha hf => exact ⟨_, ⟨_, _, hl1, hl2, h1, h2, ha, hf, rfl⟩, fun _ _ => rfl⟩
  | .elimW hlm hs hm hst => exact ⟨_, ⟨_, _, _, hlm, hs, hm, hst, rfl⟩, fun _ _ => rfl⟩
  | .wf hl h1 h2 => exact ⟨_, ⟨hl, h1, h2, rfl⟩, fun _ _ => rfl⟩
  | .supf hl h1 h2 ha hcs => exact ⟨_, ⟨hl, h1, h2, ha, hcs, rfl⟩, fun _ _ => rfl⟩
  | .elimWf hl hlm ha hs hm hst => exact ⟨_, ⟨_, _, _, _, hl, hlm, ha, hs, hm, hst, rfl⟩, fun _ _ => rfl⟩
  | .convSem he _ heq =>
    obtain ⟨ty0, hroot, heq0⟩ := semTyped_peel he
    exact ⟨ty0, hroot, fun ρ hρ => (heq0 ρ hρ).trans (heq ρ hρ)⟩
termination_by structural h

/-- **Semantic Type Compatibility**: any two `SemTyped` types for the same term `e`
    evaluate to `EqOrSortHeaded` type codes under any satisfying environment `ρ`. -/
theorem semTyped_type_compat {env : Env} {ev : EnvVal} (henv : EnvSatT env ev)
    {ctx : Ctx} {e t1 t2 : Expr}
    (h1 : SemTyped env ev ctx e t1) (h2 : SemTyped env ev ctx e t2)
    {ρ : LocalEnv} (hρ : CtxSatT ev ctx ρ) :
    EqOrSortHeaded (evalT ev t1 ρ) (evalT ev t2 ρ) := by
  match h1 with
  | .convSem he1 _ heq1 =>
    rw [← heq1 ρ hρ]; exact semTyped_type_compat henv he1 h2 hρ
  | .var hlk1 =>
    obtain ⟨t2', hlk2, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]
    simp only [SemTypedRoot] at hlk2
    rw [hlk1] at hlk2; cases hlk2; exact .refl _
  | .const hget1 =>
    obtain ⟨t2', ⟨d2, hget2, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ, hget1] at *; cases hget2; exact .refl _
  | .sort _ =>
    obtain ⟨t2', ⟨_, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .refl _
  | .pi _ _ _ _ =>
    obtain ⟨t2', ⟨_, _, _, _, _, _, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .sort _ _
  | .lam _ _ hb1 =>
    obtain ⟨t2', ⟨_, cod2, _, _, hb2, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; simp only [evalT]
    exact .pi _ _ _ (fun x hx => semTyped_type_compat henv hb1 hb2 (CtxSatT_push hρ hx))
  | .app hf1 ha1 =>
    obtain ⟨t2', ⟨d2, c2, hf2, _, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]
    have hcomp := semTyped_type_compat henv hf1 hf2 hρ
    simp only [evalT] at hcomp
    obtain ⟨hd, hc⟩ := hcomp.pi_inv
    rw [evalT_subst, evalT_subst]
    exact hc (evalT ev _ ρ) (semTyped_evalT henv ha1 hρ)
  | .sigma _ _ _ _ =>
    obtain ⟨t2', ⟨_, _, _, _, _, _, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .sort _ _
  | .pair _ _ _ _ _ _ =>
    obtain ⟨t2', ⟨_, _, _, _, _, _, _, _, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .refl _
  | .fst hp1 =>
    obtain ⟨t2', ⟨f2, s2, hp2, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]
    have hcomp := semTyped_type_compat henv hp1 hp2 hρ
    simp only [evalT] at hcomp
    have heq := hcomp.eq_of_cSigma
    rw [(cSigma_inj heq).1]; exact .refl _
  | .snd hp1 =>
    obtain ⟨t2', ⟨f2, s2, hp2, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]
    have hcomp := semTyped_type_compat henv hp1 hp2 hρ
    simp only [evalT] at hcomp
    have ⟨_, hs⟩ := cSigma_inj hcomp.eq_of_cSigma
    have hfst : evalT ev (.fst _) ρ ∈' El (evalT ev _ ρ) := semTyped_evalT henv (.fst hp1) hρ
    rw [evalT_subst, evalT_subst, hs _ hfst]; exact .refl _
  | .unit _ =>
    obtain ⟨t2', ⟨_, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .refl _
  | .triv _ =>
    obtain ⟨t2', ⟨_, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .refl _
  | .empty _ =>
    obtain ⟨t2', ⟨_, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .refl _
  | .sEmpty _ =>
    obtain ⟨t2', ⟨_, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .refl _
  | .wf _ _ _ =>
    obtain ⟨t2', ⟨_, _, _, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .refl _
  | .supf _ _ _ _ _ =>
    obtain ⟨t2', ⟨_, _, _, _, _, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .refl _
  | .nat | .zero | .natLit =>
    obtain ⟨t2', rfl, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .refl _
  | .succ _ =>
    obtain ⟨t2', ⟨_, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .refl _
  | .elimEmpty _ _ _ _ | .elimSEmpty _ _ _ _ =>
    obtain ⟨t2', ⟨_, _, _, _, _, _, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .refl _
  | .sum _ _ _ _ =>
    obtain ⟨t2', ⟨_, _, _, _, _, _, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .sort _ _
  | .inl _ _ _ _ _ | .inr _ _ _ _ _ =>
    obtain ⟨t2', ⟨_, _, _, _, _, _, _, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .refl _
  | .case _ _ _ _ _ =>
    obtain ⟨t2', ⟨_, _, _, _, _, _, _, _, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .refl _
  | .elimNat _ _ _ _ _ =>
    obtain ⟨t2', ⟨_, _, _, _, _, _, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .refl _
  | .id _ _ _ _ | .sEq _ _ _ _ =>
    obtain ⟨t2', ⟨_, _, _, _, _, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .sort _ _
  | .refl _ _ _ | .sRefl _ _ _ | .mkSquash _ _ _ =>
    obtain ⟨t2', ⟨_, _, _, _, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .refl _
  | .j _ heq1 _ _ =>
    obtain ⟨t2', ⟨a2, l2, r2, _, _, heq2, _, _, rfl⟩, heqT⟩ := semTyped_peel h2
    rw [← heqT ρ hρ]
    have hcomp := semTyped_type_compat henv heq1 heq2 hρ
    simp only [evalT] at hcomp
    have ⟨_, _, hr⟩ := cId_inj hcomp.eq_of_cId
    rw [evalT_subst2, evalT_subst2, hr]; exact .refl _
  | .squash _ _ =>
    obtain ⟨t2', ⟨_, _, _, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .sort _ _
  | .elimSquash _ _ _ _ =>
    obtain ⟨t2', ⟨_, _, _, _, _, _, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .refl _
  | .unsquashEmpty _ hs1 =>
    have hs1' := semTyped_evalT henv hs1 hρ
    simp only [evalT, El_cSquash, El_cEmpty] at hs1'
    rcases mem_squashSet.mp hs1' with ⟨⟨_, hx⟩, _⟩
    exact absurd hx mem_emptySet
  | .w _ _ _ _ =>
    obtain ⟨t2', ⟨_, _, _, _, _, _, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .sort _ _
  | .sup _ _ _ _ _ _ =>
    obtain ⟨t2', ⟨_, _, _, _, _, _, _, _, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .refl _
  | .elimW _ _ _ _ =>
    obtain ⟨t2', ⟨_, _, _, _, _, _, _, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .refl _
  | .elimWf _ _ _ _ _ _ =>
    obtain ⟨t2', ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩, heq2⟩ := semTyped_peel h2
    rw [← heq2 ρ hρ]; exact .refl _
termination_by structural h1

-- ---- `SemIsType` Inversion Lemmas & `semTyped_validity` ----

theorem semIsType_sort_le3 {env : Env} {ev : EnvVal} {ctx : Ctx} {l : Level}
    (h : SemIsType env ev ctx (.sort l)) : l ≤ 3 := by
  cases h with
  | topSort => decide
  | ofSort _ ht =>
    obtain ⟨_, ⟨hl2, _⟩, _⟩ := semTyped_peel ht
    exact le2_to_le3 hl2

theorem semIsType_pi_inv {env : Env} {ev : EnvVal} {ctx : Ctx} {dom cod : Expr}
    (h : SemIsType env ev ctx (.pi dom cod)) :
    (∃ l1, l1 ≤ 3 ∧ SemTyped env ev ctx dom (.sort l1)) ∧ SemIsType env ev (ctx.push dom) cod := by
  cases h with
  | topPi hl1 hdom hcod => exact ⟨⟨_, hl1, hdom⟩, hcod⟩
  | ofSort _ ht =>
    obtain ⟨_, ⟨l1, l2, hl1, hl2, hdom, hcod, _⟩, _⟩ := semTyped_peel ht
    exact ⟨⟨l1, hl1, hdom⟩, .ofSort hl2 hcod⟩

theorem semIsType_sigma_inv {env : Env} {ev : EnvVal} {ctx : Ctx} {f s : Expr}
    (h : SemIsType env ev ctx (.sigma f s)) :
    (∃ l1, l1 ≤ 3 ∧ SemTyped env ev ctx f (.sort l1)) ∧
    (∃ l2, l2 ≤ 3 ∧ SemTyped env ev (ctx.push f) s (.sort l2)) := by
  cases h with
  | ofSort _ ht =>
    obtain ⟨_, ⟨l1, l2, hl1, hl2, hf, hs, _⟩, _⟩ := semTyped_peel ht
    exact ⟨⟨l1, hl1, hf⟩, ⟨l2, hl2, hs⟩⟩

theorem semIsType_sum_inv {env : Env} {ev : EnvVal} {ctx : Ctx} {a b : Expr}
    (h : SemIsType env ev ctx (.sum a b)) :
    (∃ l1, l1 ≤ 3 ∧ SemTyped env ev ctx a (.sort l1)) ∧
    (∃ l2, l2 ≤ 3 ∧ SemTyped env ev ctx b (.sort l2)) := by
  cases h with
  | ofSort _ ht =>
    obtain ⟨_, ⟨l1, l2, hl1, hl2, ha, hb, _⟩, _⟩ := semTyped_peel ht
    exact ⟨⟨l1, hl1, ha⟩, ⟨l2, hl2, hb⟩⟩

theorem semIsType_id_inv {env : Env} {ev : EnvVal} {ctx : Ctx} {ty lhs rhs : Expr}
    (h : SemIsType env ev ctx (.id ty lhs rhs)) :
    ∃ l, l ≤ 3 ∧ SemTyped env ev ctx ty (.sort l) ∧
      SemTyped env ev ctx lhs ty ∧ SemTyped env ev ctx rhs ty := by
  cases h with
  | ofSort _ ht =>
    obtain ⟨_, ⟨l, hl, hty, hlhs, hrhs, _⟩, _⟩ := semTyped_peel ht
    exact ⟨l, hl, hty, hlhs, hrhs⟩

theorem semIsType_sEq_inv {env : Env} {ev : EnvVal} {ctx : Ctx} {ty lhs rhs : Expr}
    (h : SemIsType env ev ctx (.sEq ty lhs rhs)) :
    ∃ l, l ≤ 3 ∧ SemTyped env ev ctx ty (.sort l) ∧
      SemTyped env ev ctx lhs ty ∧ SemTyped env ev ctx rhs ty := by
  cases h with
  | ofSort _ ht =>
    obtain ⟨_, ⟨l, hl, hty, hlhs, hrhs, _⟩, _⟩ := semTyped_peel ht
    exact ⟨l, hl, hty, hlhs, hrhs⟩

theorem semIsType_squash_inv {env : Env} {ev : EnvVal} {ctx : Ctx} {ty : Expr}
    (h : SemIsType env ev ctx (.squash ty)) :
    ∃ l, l ≤ 3 ∧ SemTyped env ev ctx ty (.sort l) := by
  cases h with
  | ofSort _ ht =>
    obtain ⟨_, ⟨l, hl, hty, _⟩, _⟩ := semTyped_peel ht
    exact ⟨l, hl, hty⟩

theorem semIsType_w_inv {env : Env} {ev : EnvVal} {ctx : Ctx} {sh pos : Expr}
    (h : SemIsType env ev ctx (.w sh pos)) :
    (∃ l1, l1 ≤ 3 ∧ SemTyped env ev ctx sh (.sort l1)) ∧
    (∃ l2, l2 ≤ 3 ∧ SemTyped env ev (ctx.push sh) pos (.sort l2)) := by
  cases h with
  | ofSort _ ht =>
    obtain ⟨_, ⟨l1, l2, hl1, hl2, hsh, hpos, _⟩, _⟩ := semTyped_peel ht
    exact ⟨⟨l1, hl1, hsh⟩, ⟨l2, hl2, hpos⟩⟩

theorem semIsType_wf_inv {env : Env} {ev : EnvVal} {ctx : Ctx} {l : Level} {sh ar : Expr}
    (h : SemIsType env ev ctx (.wf l sh ar)) :
    l ≤ 2 ∧ SemTyped env ev ctx sh (.sort l) ∧ SemTyped env ev (ctx.push sh) ar .nat := by
  cases h with
  | ofSort _ ht =>
    obtain ⟨_, ⟨hl, hsh, har, _⟩, _⟩ := semTyped_peel ht
    exact ⟨hl, hsh, har⟩

theorem semIsType_empty_inv {env : Env} {ev : EnvVal} {ctx : Ctx} {l : Level}
    (h : SemIsType env ev ctx (.empty l)) : l ≤ 3 := by
  cases h with
  | ofSort _ ht =>
    obtain ⟨_, ⟨hl, _⟩, _⟩ := semTyped_peel ht
    exact hl

theorem semIsType_sEmpty_inv {env : Env} {ev : EnvVal} {ctx : Ctx} {l : Level}
    (h : SemIsType env ev ctx (.sEmpty l)) : l ≤ 3 := by
  cases h with
  | ofSort _ ht =>
    obtain ⟨_, ⟨hl, _⟩, _⟩ := semTyped_peel ht
    exact hl

theorem semIsType_unit_inv {env : Env} {ev : EnvVal} {ctx : Ctx} {l : Level}
    (h : SemIsType env ev ctx (.unit l)) : l ≤ 3 := by
  cases h with
  | ofSort _ ht =>
    obtain ⟨_, ⟨hl, _⟩, _⟩ := semTyped_peel ht
    exact hl

/-- **Semantic Validity**: the type of every `SemTyped` term is a `SemIsType`. -/
theorem semTyped_validity {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    {ctx : Ctx} (hwf : SemCtxWF env ev ctx) {e ty : Expr}
    (h : SemTyped env ev ctx e ty) : SemIsType env ev ctx ty := by
  match h with
  | .var hlk =>
    obtain ⟨l, hl, ht⟩ := hwf _ _ hlk
    exact .ofSort hl ht
  | .const hget =>
    obtain ⟨l, hl, ht⟩ := hWF.types _ _ hget
    have hcl := hWF.closed _ _ hget
    exact .ofSort hl (semTyped_weaken_nil hWF.closed ht hcl.1 (by simp [looseBvars]))
  | @SemTyped.sort _ _ _ l hl =>
    have hl1 : l + 1 ≤ 3 := by
      rw [UInt64.le_iff_toNat_le] at hl ⊢
      have h1 : (1 : Level).toNat = 1 := by decide
      have h2 : (2 : Level).toNat = 2 := by decide
      have h3 : (3 : Level).toNat = 3 := by decide
      have hsz : UInt64.size = 18446744073709551616 := by decide
      rw [UInt64.toNat_add, h1]; omega
    exact semIsType_sort hl1
  | .pi hl1 hl2 _ _ | .sigma hl1 hl2 _ _ | .sum hl1 hl2 _ _ | .w hl1 hl2 _ _ =>
    exact semIsType_sort (max_le3 hl1 hl2)
  | .lam hl1 hdom hb =>
    exact .topPi hl1 hdom (semTyped_validity hWF (semCtxWF_push hWF.closed hwf hl1 hdom) hb)
  | .app hf ha =>
    have hpi := semTyped_validity hWF hwf hf
    exact semIsType_subst hWF.closed hWF.sat (semIsType_pi_inv hpi).2 ha
  | .pair hl1 hl2 h1 h2 _ _ => exact .ofSort (max_le3 hl1 hl2) (.sigma hl1 hl2 h1 h2)
  | .fst hp =>
    obtain ⟨⟨l1, hl1, hf⟩, _⟩ := semIsType_sigma_inv (semTyped_validity hWF hwf hp)
    exact .ofSort hl1 hf
  | .snd hp =>
    obtain ⟨_, ⟨l2, hl2, hs⟩⟩ := semIsType_sigma_inv (semTyped_validity hWF hwf hp)
    exact .ofSort hl2 (by simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hs (.fst hp))
  | .unit hl | .empty hl | .sEmpty hl | .id hl _ _ _ | .sEq hl _ _ _ | .squash hl _ =>
    exact semIsType_sort hl
  | .triv hl => exact .ofSort hl (.unit hl)
  | .elimEmpty _ hlm hs hm | .elimSEmpty _ hlm hs hm | .case hlm hs hm _ _
  | .elimNat hlm hm _ _ hs | .elimW hlm hs hm _ | .elimWf _ hlm _ hs hm _ =>
    exact .ofSort hlm (by simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hm hs)
  | .inl hl1 hl2 h1 h2 _ | .inr hl1 hl2 h1 h2 _ => exact .ofSort (max_le3 hl1 hl2) (.sum hl1 hl2 h1 h2)
  | .nat => exact semIsType_sort (by decide)
  | .zero | .natLit | .succ _ => exact .ofSort (by decide) .nat
  | .refl hl ht ha => exact .ofSort hl (.id hl ht ha ha)
  | @SemTyped.j _ _ _ m _ eq aTy lhs rhs lm hlm heq hm _ =>
    obtain ⟨_, _, _, _, hrhs⟩ := semIsType_id_inv (semTyped_validity hWF hwf heq)
    have hsub : subst (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) rhs = .id aTy lhs rhs := by
      simp only [subst, substAt,
        substAt_lift_same aTy rhs 1 0 0 (by omega) (by omega),
        substAt_lift_same lhs rhs 1 0 0 (by omega) (by omega),
        Nat.sub_self, lift_zero, beq_self_eq_true, ↓reduceIte]
    exact .ofSort hlm (by
      have := semTyped_subst2 hWF.closed hWF.sat hm hrhs (by rwa [hsub])
      simpa [subst2, subst, substAt] using this)
  | .sRefl hl ht ha => exact .ofSort hl (.sEq hl ht ha ha)
  | .mkSquash hl ht _ => exact .ofSort hl (.squash hl ht)
  | .elimSquash hlm hs hm _ =>
    exact .ofSort hlm (.squash hlm (by simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hm hs))
  | .unsquashEmpty hl _ => exact .ofSort hl (.empty hl)
  | .sup hl1 hl2 h1 h2 _ _ => exact .ofSort (max_le3 hl1 hl2) (.w hl1 hl2 h1 h2)
  | .wf hl _ _ => exact semIsType_sort (le2_to_le3 hl)
  | .supf hl h1 h2 _ _ => exact .ofSort (le2_to_le3 hl) (.wf hl h1 h2)
  | .convSem _ ht _ => exact ht
termination_by structural h

-- ---- `evalT` invariance for closed terms, `whnf`, and `unfoldHeadOnce` ----

theorem evalT_eq_of_looseBvars (ev : EnvVal) :
    ∀ (e : Expr) (n : Nat) (ρ1 ρ2 : LocalEnv),
      looseBvars e ≤ n → (∀ i, i < n → ρ1 i = ρ2 i) → evalT ev e ρ1 = evalT ev e ρ2
  | .var i, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb
    exact hρ i (by omega)
  | .const _, _, _, _, _, _ | .sort _, _, _, _, _, _ | .unit _, _, _, _, _, _
  | .triv _, _, _, _, _, _ | .empty _, _, _, _, _, _ | .sEmpty _, _, _, _, _, _
  | .nat, _, _, _, _, _ | .zero, _, _, _, _, _ | .natLit _, _, _, _, _, _ => rfl
  | .pi a b, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    refine cPi_congr (evalT_eq_of_looseBvars ev a n ρ1 ρ2 (by omega) hρ) (fun x _ => ?_)
    refine evalT_eq_of_looseBvars ev b (n + 1) (consEnv x ρ1) (consEnv x ρ2) (by omega) ?_
    intro i hi; cases i with | zero => rfl | succ j => exact hρ j (by omega)
  | .lam a b, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    refine lamSet_congr (congrArg El (evalT_eq_of_looseBvars ev a n ρ1 ρ2 (by omega) hρ)) (fun x _ => ?_)
    refine evalT_eq_of_looseBvars ev b (n + 1) (consEnv x ρ1) (consEnv x ρ2) (by omega) ?_
    intro i hi; cases i with | zero => rfl | succ j => exact hρ j (by omega)
  | .app f a, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    rw [evalT_eq_of_looseBvars ev f n ρ1 ρ2 (by omega) hρ,
        evalT_eq_of_looseBvars ev a n ρ1 ρ2 (by omega) hρ]
  | .sigma a b, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    refine cSigma_congr (evalT_eq_of_looseBvars ev a n ρ1 ρ2 (by omega) hρ) (fun x _ => ?_)
    refine evalT_eq_of_looseBvars ev b (n + 1) (consEnv x ρ1) (consEnv x ρ2) (by omega) ?_
    intro i hi; cases i with | zero => rfl | succ j => exact hρ j (by omega)
  | .pair _ _ a b, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    rw [evalT_eq_of_looseBvars ev a n ρ1 ρ2 (by omega) hρ,
        evalT_eq_of_looseBvars ev b n ρ1 ρ2 (by omega) hρ]
  | .fst p, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    rw [evalT_eq_of_looseBvars ev p n ρ1 ρ2 hlb hρ]
  | .snd p, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    rw [evalT_eq_of_looseBvars ev p n ρ1 ρ2 hlb hρ]
  | .elimEmpty _ _, _, _, _, _, _ | .elimSEmpty _ _, _, _, _, _, _
  | .refl _ _, _, _, _, _, _ | .sRefl _ _, _, _, _, _, _
  | .mkSquash _ _, _, _, _, _, _ | .elimSquash _ _ _, _, _, _, _, _
  | .unsquashEmpty _, _, _, _, _, _ => rfl
  | .sum a b, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    rw [evalT_eq_of_looseBvars ev a n ρ1 ρ2 (by omega) hρ,
        evalT_eq_of_looseBvars ev b n ρ1 ρ2 (by omega) hρ]
  | .inl _ _ x, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    rw [evalT_eq_of_looseBvars ev x n ρ1 ρ2 (by omega) hρ]
  | .inr _ _ y, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    rw [evalT_eq_of_looseBvars ev y n ρ1 ρ2 (by omega) hρ]
  | .case _ cl cr s, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    have hs := evalT_eq_of_looseBvars ev s n ρ1 ρ2 (by omega) hρ
    have hcl : (fun x => evalT ev cl (consEnv x ρ1)) = (fun x => evalT ev cl (consEnv x ρ2)) := by
      funext x; refine evalT_eq_of_looseBvars ev cl (n + 1) _ _ (by omega) ?_
      intro i hi; cases i with | zero => rfl | succ j => exact hρ j (by omega)
    have hcr : (fun y => evalT ev cr (consEnv y ρ1)) = (fun y => evalT ev cr (consEnv y ρ2)) := by
      funext y; refine evalT_eq_of_looseBvars ev cr (n + 1) _ _ (by omega) ?_
      intro i hi; cases i with | zero => rfl | succ j => exact hρ j (by omega)
    rw [hs, hcl, hcr]
  | .succ k, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    rw [evalT_eq_of_looseBvars ev k n ρ1 ρ2 hlb hρ]
  | .elimNat _ b st s, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    have hb := evalT_eq_of_looseBvars ev b n ρ1 ρ2 (by omega) hρ
    have hs := evalT_eq_of_looseBvars ev s n ρ1 ρ2 (by omega) hρ
    have hst : (fun k ih => evalT ev st (consEnv ih (consEnv k ρ1))) =
               (fun k ih => evalT ev st (consEnv ih (consEnv k ρ2))) := by
      funext k ih; refine evalT_eq_of_looseBvars ev st (n + 2) _ _ (by omega) ?_
      intro i hi
      cases i with
      | zero => rfl
      | succ j => cases j with | zero => rfl | succ m => exact hρ m (by omega)
    rw [hb, hs, hst]
  | .id t a b, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    rw [evalT_eq_of_looseBvars ev t n ρ1 ρ2 (by omega) hρ,
        evalT_eq_of_looseBvars ev a n ρ1 ρ2 (by omega) hρ,
        evalT_eq_of_looseBvars ev b n ρ1 ρ2 (by omega) hρ]
  | .j _ b _, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    exact evalT_eq_of_looseBvars ev b n ρ1 ρ2 (by omega) hρ
  | .sEq t a b, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    rw [evalT_eq_of_looseBvars ev t n ρ1 ρ2 (by omega) hρ,
        evalT_eq_of_looseBvars ev a n ρ1 ρ2 (by omega) hρ,
        evalT_eq_of_looseBvars ev b n ρ1 ρ2 (by omega) hρ]
  | .squash a, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    rw [evalT_eq_of_looseBvars ev a n ρ1 ρ2 hlb hρ]
  | .w a b, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    refine cW_congr (evalT_eq_of_looseBvars ev a n ρ1 ρ2 (by omega) hρ) (fun x _ => ?_)
    refine evalT_eq_of_looseBvars ev b (n + 1) (consEnv x ρ1) (consEnv x ρ2) (by omega) ?_
    intro i hi; cases i with | zero => rfl | succ j => exact hρ j (by omega)
  | .sup _ _ a f, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    rw [evalT_eq_of_looseBvars ev a n ρ1 ρ2 (by omega) hρ,
        evalT_eq_of_looseBvars ev f n ρ1 ρ2 (by omega) hρ]
  | .elimW _ st s, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    have hs := evalT_eq_of_looseBvars ev s n ρ1 ρ2 (by omega) hρ
    have hst : (fun a f ih => evalT ev st (consEnv ih (consEnv f (consEnv a ρ1)))) =
               (fun a f ih => evalT ev st (consEnv ih (consEnv f (consEnv a ρ2)))) := by
      funext a f ih; refine evalT_eq_of_looseBvars ev st (n + 3) _ _ (by omega) ?_
      intro i hi
      cases i with
      | zero => rfl
      | succ j => cases j with | zero => rfl | succ k => cases k with | zero => rfl | succ m => exact hρ m (by omega)
    rw [hs, hst]
  | .wf _ a b, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    refine cWf_congr (evalT_eq_of_looseBvars ev a n ρ1 ρ2 (by omega) hρ) (fun x _ => ?_)
    refine evalT_eq_of_looseBvars ev b (n + 1) (consEnv x ρ1) (consEnv x ρ2) (by omega) ?_
    intro i hi; cases i with | zero => rfl | succ j => exact hρ j (by omega)
  | .supf _ _ _ a cs, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    rw [evalT_eq_of_looseBvars ev a n ρ1 ρ2 (by omega) hρ,
        evalT_eq_of_looseBvars ev cs n ρ1 ρ2 (by omega) hρ]
  | .elimWf _ st s, n, ρ1, ρ2, hlb, hρ => by
    simp only [looseBvars] at hlb; simp only [evalT]
    have hs := evalT_eq_of_looseBvars ev s n ρ1 ρ2 (by omega) hρ
    have hst : (fun a cs ih => evalT ev st (consEnv ih (consEnv cs (consEnv a ρ1)))) =
               (fun a cs ih => evalT ev st (consEnv ih (consEnv cs (consEnv a ρ2)))) := by
      funext a cs ih; refine evalT_eq_of_looseBvars ev st (n + 3) _ _ (by omega) ?_
      intro i hi
      cases i with
      | zero => rfl
      | succ j => cases j with | zero => rfl | succ k => cases k with | zero => rfl | succ m => exact hρ m (by omega)
    rw [hs, hst]

theorem evalT_eq_of_closed (ev : EnvVal) {e : Expr} (hcl : looseBvars e = 0) (ρ1 ρ2 : LocalEnv) :
    evalT ev e ρ1 = evalT ev e ρ2 :=
  evalT_eq_of_looseBvars ev e 0 ρ1 ρ2 (by omega) (fun _ hi => absurd hi (Nat.not_lt_zero _))

private theorem okFuel_inv {α : Type} {fuel : Nat} {a a' : α} {r : Nat} {h : r ≤ fuel}
    {rem : { r : Nat // r ≤ fuel }} (heq : okFuel a r h = .ok (a', rem)) : a = a' := by
  simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at heq
  exact heq.1

private theorem liftRes_inv {α : Type} {f1 f2 : Nat} {hle : f1 ≤ f2}
    {res : FuelRes α f1} {a : α} {rem : { r : Nat // r ≤ f2 }}
    (h : liftRes res hle = .ok (a, rem)) :
    ∃ rem1 : { r : Nat // r ≤ f1 }, res = .ok (a, rem1) := by
  cases res with
  | error e => simp [liftRes] at h
  | ok p =>
    rcases p with ⟨v, ⟨r, hr⟩⟩
    simp only [liftRes, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact ⟨⟨r, hr⟩, rfl⟩

private theorem whnf_beta_elimW {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    {ctx : Ctx} (hwf : SemCtxWF env ev ctx)
    {motive step scrut ty sh pos sh' pos' a f : Expr} {lm : Level}
    (htyValid : SemIsType env ev ctx ty)
    (hlm : lm ≤ 3)
    (hs : SemTyped env ev ctx scrut (.w sh pos))
    (hs' : SemTyped env ev ctx (.sup sh' pos' a f) (.w sh pos))
    (hm : SemTyped env ev (ctx.push (.w sh pos)) motive (.sort lm))
    (hst : SemTyped env ev
      (((ctx.push sh).push (.pi pos (lift (.w sh pos) 2 0))).push
        (.pi (lift pos 1 0) (subst (lift motive 3 1) (.app (.var 1) (.var 0)))))
      step (subst (lift motive 3 1) (.sup (lift sh 3 0) (lift pos 3 1) (.var 2) (.var 1))))
    (heqs : ∀ ρ, CtxSatT ev ctx ρ → evalT ev scrut ρ = evalT ev (.sup sh' pos' a f) ρ)
    (heqTy : ∀ ρ, CtxSatT ev ctx ρ → evalT ev (subst motive scrut) ρ = evalT ev ty ρ) :
    let ih := Expr.lam (subst pos' a) (.elimW (lift motive 1 1) (lift step 1 3) (.app (lift f 1 0) (.var 0)))
    SemTyped env ev ctx (subst3 step a f ih) ty ∧
    ∀ ρ, CtxSatT ev ctx ρ → evalT ev (.elimW motive step scrut) ρ = evalT ev (subst3 step a f ih) ρ := by
  have ⟨⟨l1, hl1, hsh⟩, ⟨l2, hl2, hpos⟩⟩ := semIsType_w_inv (semTyped_validity hWF hwf hs)
  obtain ⟨_, ⟨l1', l2', hl1', hl2', hsh', hpos', ha, hf, rfl⟩, heqW⟩ := semTyped_peel hs'
  have hshEq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev sh' ρ = evalT ev sh ρ := fun ρ hρ =>
    (cW_inj (by simpa [evalT] using heqW ρ hρ)).1
  have hposEq : ∀ ρ, CtxSatT ev ctx ρ → ∀ x, x ∈' El (evalT ev sh' ρ) →
      evalT ev pos' (consEnv x ρ) = evalT ev pos (consEnv x ρ) := fun ρ hρ x hx =>
    (cW_inj (by simpa [evalT] using heqW ρ hρ)).2 x hx
  have ha' : SemTyped env ev ctx a sh := .convSem ha (.ofSort hl1 hsh) hshEq
  have hposA : SemTyped env ev ctx (subst pos a) (.sort l2) := by
    simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hpos ha'
  have hpos'A : SemTyped env ev ctx (subst pos' a) (.sort l2') := by
    simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hpos' ha
  have hw1_pi : SemTyped env ev (ctx.push (subst pos a)) (lift (.w sh pos) 1 0) (.sort (max l1 l2)) := by
    simpa [lift] using semTyped_weaken1 hWF.closed (A := subst pos a) (.w hl1 hl2 hsh hpos)
  have hfTyValid : SemIsType env ev ctx (.pi (subst pos a) (lift (.w sh pos) 1 0)) :=
    .ofSort (max_le3 hl2 (max_le3 hl1 hl2)) (.pi hl2 (max_le3 hl1 hl2) hposA hw1_pi)
  have hf' : SemTyped env ev ctx f (.pi (subst pos a) (lift (.w sh pos) 1 0)) := by
    refine .convSem hf hfTyValid (fun ρ hρ => ?_)
    simp only [evalT]
    refine cPi_congr ?_ (fun _ _ => ?_)
    · rw [evalT_subst, evalT_subst]; exact hposEq ρ hρ _ (semTyped_evalT hWF.sat ha hρ)
    · rw [evalT_lift, evalT_lift, dropAt_succ_zero_cons, dropAt_zero]
      exact heqW ρ hρ
  let dom := subst pos' a
  let ihBody := Expr.elimW (lift motive 1 1) (lift step 1 3) (.app (lift f 1 0) (.var 0))
  let ihTerm := Expr.lam dom ihBody
  have hdomEq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev dom ρ = evalT ev (subst pos a) ρ := by
    intro ρ hρ; rw [evalT_subst, evalT_subst]
    exact hposEq ρ hρ _ (semTyped_evalT hWF.sat ha hρ)
  have hihBody : SemTyped env ev (ctx.push dom) ihBody
      (subst (lift motive 1 1) (.app (lift f 1 0) (.var 0))) := by
    have hf1 : SemTyped env ev (ctx.push dom) (lift f 1 0)
        (.pi (lift (subst pos a) 1 0) (lift (lift (.w sh pos) 1 0) 1 1)) := by
      have h1 := semTyped_weaken1 hWF.closed (A := dom) hf'
      have hne : (1 == 0) = false := rfl
      simpa [lift, hne] using h1
    have hv0 : SemTyped env ev (ctx.push dom) (.var 0) (lift (subst pos a) 1 0) := by
      refine .convSem (.var (ctx_lookup_push_zero ctx dom))
        (.ofSort hl2 (by simpa [lift] using semTyped_weaken1 hWF.closed (A := dom) hposA))
        (fun ρ hρ => ?_)
      rw [evalT_lift, evalT_lift]
      exact hdomEq _ ((ctxLiftRel_push1 ev ctx dom).2 ρ hρ)
    have happ : SemTyped env ev (ctx.push dom) (.app (lift f 1 0) (.var 0))
        (lift (.w sh pos) 1 0) := by
      have ha1 := SemTyped.app hf1 hv0
      have h2 : lift (lift (.w sh pos) 1 0) 1 1 = lift (.w sh pos) 2 0 :=
        lift_lift (.w sh pos) 1 1 0 1 (by omega) (by omega)
      rw [h2, subst, substAt_lift_same (.w sh pos) _ 2 0 0 (by omega) (by omega)] at ha1
      exact ha1
    have hm1 := semTyped_lift hWF.closed hm (ctxLiftRel_push (ctxLiftRel_push1 ev ctx dom))
    simp only [lift_noop (.sort _) 1 _ (by simp [looseBvars])] at hm1
    have hst1 := semTyped_lift hWF.closed hst
      (ctxLiftRel_push (ctxLiftRel_push (ctxLiftRel_push (ctxLiftRel_push1 ev ctx dom))))
    have hne : (1 == 0) = false := rfl
    have hctx1 : lift (.pi pos (lift (.w sh pos) 2 0)) 1 1 =
        .pi (lift pos 1 1) (lift (lift (.w sh pos) 1 0) 2 0) := by
      simp only [lift, hne, Bool.false_eq_true, ↓reduceIte]
      congr 1
      calc lift (lift (.w sh pos) 2 0) 1 2
          = lift (.w sh pos) 3 0 := lift_lift (.w sh pos) 2 1 0 2 (by omega) (by omega)
        _ = lift (lift (.w sh pos) 1 0) 2 0 := (lift_lift (.w sh pos) 1 2 0 0 (by omega) (by omega)).symm
    have hctx2 : lift (.pi (lift pos 1 0) (subst (lift motive 3 1) (.app (.var 1) (.var 0)))) 1 2 =
        .pi (lift (lift pos 1 1) 1 0) (subst (lift (lift motive 1 1) 3 1) (.app (.var 1) (.var 0))) := by
      simp only [lift, hne, Bool.false_eq_true, ↓reduceIte]
      congr 1
      · exact lift_lift_comm pos 1 1 0 1 (by omega)
      · rw [lift_subst, lift_lift motive 3 1 1 4 (by omega) (by omega),
            ← lift_lift motive 1 3 1 1 (by omega) (by omega)]
        simp [lift]
    have hret1 : lift (subst (lift motive 3 1) (.sup (lift sh 3 0) (lift pos 3 1) (.var 2) (.var 1))) 1 3 =
        subst (lift (lift motive 1 1) 3 1)
          (.sup (lift (lift sh 1 0) 3 0) (lift (lift pos 1 1) 3 1) (.var 2) (.var 1)) := by
      rw [lift_subst, lift_lift motive 3 1 1 4 (by omega) (by omega),
          ← lift_lift motive 1 3 1 1 (by omega) (by omega)]
      congr 1
      simp only [lift, hne, Bool.false_eq_true, ↓reduceIte]
      have hshL : lift (lift sh 3 0) 1 3 = lift (lift sh 1 0) 3 0 :=
        (lift_lift sh 3 1 0 3 (by omega) (by omega)).trans (lift_lift sh 1 3 0 0 (by omega) (by omega)).symm
      have hposL : lift (lift pos 3 1) 1 4 = lift (lift pos 1 1) 3 1 :=
        (lift_lift pos 3 1 1 4 (by omega) (by omega)).trans (lift_lift pos 1 3 1 1 (by omega) (by omega)).symm
      rw [hshL, hposL]; simp
    have hw1_eq : lift (.w sh pos) 1 0 = .w (lift sh 1 0) (lift pos 1 1) := by simp [lift]
    rw [hctx1, hctx2, hret1] at hst1
    rw [hw1_eq] at happ hm1 hst1
    exact .elimW hlm happ hm1 hst1
  have hpi_eq : subst2 (.pi (lift pos 1 0) (subst (lift motive 3 1) (.app (.var 1) (.var 0)))) a f =
      .pi (subst pos a) (subst (lift motive 1 1) (.app (lift f 1 0) (.var 0))) := by
    simp only [subst2, subst, substAt]
    congr 1
    · rw [substAt_lift_ge pos a 1 0 1 (by omega)]
      simp only [Nat.sub_self, substAt_lift_same _ f 1 0 0 (by omega) (by omega), lift_zero]
    · change substAt (substAt (subst (lift motive 3 1) (.app (.var 1) (.var 0))) a 2) f 1 = _
      rw [substAt_subst, substAt_subst]
      have hm1 : substAt (substAt (lift motive 3 1) a 3) f 2 = lift motive 1 1 := by
        rw [substAt_lift_same motive a 3 3 1 (by omega) (by omega),
            substAt_lift_same motive f 2 2 1 (by omega) (by omega)]
      rw [hm1]; simp [subst, substAt]
  have hih_ty_valid : SemIsType env ev ctx
      (subst2 (.pi (lift pos 1 0) (subst (lift motive 3 1) (.app (.var 1) (.var 0)))) a f) := by
    rw [hpi_eq]
    have hcodS : SemTyped env ev (ctx.push (subst pos a))
        (subst (lift motive 1 1) (.app (lift f 1 0) (.var 0))) (.sort lm) := by
      have hv0 : SemTyped env ev (ctx.push (subst pos a)) (.var 0) (lift (subst pos a) 1 0) :=
        .var (ctx_lookup_push_zero _ _)
      have hf1 : SemTyped env ev (ctx.push (subst pos a)) (lift f 1 0)
          (.pi (lift (subst pos a) 1 0) (lift (lift (.w sh pos) 1 0) 1 1)) := by
        have h := semTyped_weaken1 hWF.closed (A := subst pos a) hf'
        have hne : (1 == 0) = false := rfl
        simpa [lift, hne] using h
      have happ : SemTyped env ev (ctx.push (subst pos a)) (.app (lift f 1 0) (.var 0))
          (lift (.w sh pos) 1 0) := by
        have h := SemTyped.app hf1 hv0
        have h2 : lift (lift (.w sh pos) 1 0) 1 1 = lift (.w sh pos) 2 0 :=
          lift_lift (.w sh pos) 1 1 0 1 (by omega) (by omega)
        rw [h2] at h
        have h3 : subst (lift (.w sh pos) 2 0) (.var 0) = lift (.w sh pos) 1 0 :=
          substAt_lift_same (.w sh pos) (.var 0) 2 0 0 (by omega) (by omega)
        rwa [h3] at h
      have hm1 := semTyped_lift hWF.closed hm (ctxLiftRel_push (ctxLiftRel_push1 ev ctx (subst pos a)))
      simp only [lift_noop (.sort _) 1 _ (by simp [looseBvars])] at hm1
      simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hm1 happ
    exact .ofSort (max_le3 hl2 hlm) (.pi hl2 hlm hposA hcodS)
  have hih' : SemTyped env ev ctx ihTerm
      (subst2 (.pi (lift pos 1 0) (subst (lift motive 3 1) (.app (.var 1) (.var 0)))) a f) := by
    refine .convSem (.lam hl2' hpos'A hihBody) hih_ty_valid (fun ρ hρ => ?_)
    rw [hpi_eq]; simp only [evalT]
    exact cPi_congr (hdomEq ρ hρ) (fun _ _ => rfl)
  have hsub3 : SemTyped env ev ctx (subst3 step a f ihTerm) ty := by
    have hsub_fTy : subst (.pi pos (lift (.w sh pos) 2 0)) a = .pi (subst pos a) (lift (.w sh pos) 1 0) := by
      simp only [subst, substAt]
      rw [substAt_lift_same (.w sh pos) a 2 1 0 (by omega) (by omega)]
    have hs3 := semTyped_subst3 hWF.closed hWF.sat hst ha' (by rwa [hsub_fTy]) hih'
    refine .convSem hs3 htyValid (fun ρ hρ => ?_)
    rw [evalT_subst3, evalT_subst, evalT_lift, dropAt_cons,
        dropAt_succ_zero_cons, dropAt_succ_zero_cons, dropAt_succ_zero_cons, dropAt_zero]
    simp only [evalT, consEnv]
    change evalT ev motive (consEnv (evalT ev (.sup sh' pos' a f) ρ) ρ) = _
    rw [← heqs ρ hρ, ← evalT_subst]; exact heqTy ρ hρ
  refine ⟨hsub3, fun ρ hρ => ?_⟩
  have hf_mem := semTyped_evalT hWF.sat hf' hρ
  simp only [evalT, El_cPi, evalT_subst] at hf_mem
  rcases mem_piSet.mp hf_mem with ⟨g, _, hfg⟩
  have hdom_eq : domSet (evalT ev f ρ) = El (evalT ev dom ρ) := by
    rw [hfg, domSet_lamSet, hdomEq ρ hρ, evalT_subst]
  let F := fun a0 f0 ih0 => evalT ev step (consEnv ih0 (consEnv f0 (consEnv a0 ρ)))
  change elimWSet F (evalT ev scrut ρ) = evalT ev (subst3 step a f ihTerm) ρ
  rw [heqs ρ hρ]; simp only [evalT]
  rw [elimWSet_pairSet, evalT_subst3]
  change F (evalT ev a ρ) (evalT ev f ρ)
      (lamSet (domSet (evalT ev f ρ)) (fun b => elimWSet F (appSet (evalT ev f ρ) b))) =
    F (evalT ev a ρ) (evalT ev f ρ) (evalT ev ihTerm ρ)
  congr 1
  simp only [ihTerm, ihBody, evalT, hdom_eq]
  apply lamSet_congr rfl; intro b _
  simp only [evalT_lift, dropAt_succ_zero_cons, dropAt_zero, consEnv]
  congr 1; funext a0 f0 ih0
  simp only [F, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero]

private theorem whnf_beta_elimWf {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    {ctx : Ctx} (hwf : SemCtxWF env ev ctx)
    {motive step scrut ty sh ar sh' ar' a cs : Expr} {l l' lm : Level}
    (htyValid : SemIsType env ev ctx ty)
    (hl : l ≤ 2) (hlm : lm ≤ 3)
    (har : SemTyped env ev (ctx.push sh) ar .nat)
    (hs : SemTyped env ev ctx scrut (.wf l sh ar))
    (hs' : SemTyped env ev ctx (.supf l' sh' ar' a cs) (.wf l sh ar))
    (hm : SemTyped env ev (ctx.push (.wf l sh ar)) motive (.sort lm))
    (hst : SemTyped env ev
      (((ctx.push sh).push (mkVec l (lift (.wf l sh ar) 1 0) ar)).push
        (.pi (mkFin (lift ar 1 0))
          (subst (lift motive 3 1) (mkNth l (lift (.wf l sh ar) 3 0) (lift ar 2 0) (.var 1) (.var 0)))))
      step (subst (lift motive 3 1) (.supf l (lift sh 3 0) (lift ar 3 1) (.var 2) (.var 1))))
    (heqs : ∀ ρ, CtxSatT ev ctx ρ → evalT ev scrut ρ = evalT ev (.supf l' sh' ar' a cs) ρ)
    (heqTy : ∀ ρ, CtxSatT ev ctx ρ → evalT ev (subst motive scrut) ρ = evalT ev ty ρ) :
    let wfTy' := Expr.wf l' sh' ar'
    let nA := subst ar' a
    let child := mkNth l' (lift wfTy' 1 0) (lift nA 1 0) (lift cs 1 0) (.var 0)
    let ih := Expr.lam (mkFin nA) (.elimWf (lift motive 1 1) (lift step 1 3) child)
    SemTyped env ev ctx (subst3 step a cs ih) ty ∧
    ∀ ρ, CtxSatT ev ctx ρ → evalT ev (.elimWf motive step scrut) ρ = evalT ev (subst3 step a cs ih) ρ := by
  have ⟨_, hsh, _⟩ := semIsType_wf_inv (semTyped_validity hWF hwf hs)
  have hl3 : l ≤ 3 := le2_to_le3 hl
  obtain ⟨_, ⟨hl', hsh', har', ha, hcs, rfl⟩, heqWf⟩ := semTyped_peel hs'
  have hshEq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev sh' ρ = evalT ev sh ρ := fun ρ hρ =>
    (cWf_inj (by simpa [evalT] using heqWf ρ hρ)).2.1
  have harEq : ∀ ρ, CtxSatT ev ctx ρ → ∀ x, x ∈' El (evalT ev sh' ρ) →
      evalT ev ar' (consEnv x ρ) = evalT ev ar (consEnv x ρ) := fun ρ hρ x hx =>
    (cWf_inj (by simpa [evalT] using heqWf ρ hρ)).2.2 x hx
  have ha' : SemTyped env ev ctx a sh := .convSem ha (.ofSort hl3 hsh) hshEq
  have harA : SemTyped env ev ctx (subst ar a) .nat := by
    simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat har ha'
  have har'A : SemTyped env ev ctx (subst ar' a) .nat := by
    simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat har' ha
  have harAEq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev (subst ar' a) ρ = evalT ev (subst ar a) ρ := by
    intro ρ hρ; rw [evalT_subst, evalT_subst]
    exact harEq ρ hρ _ (semTyped_evalT hWF.sat ha hρ)
  have hcsTyValid : SemIsType env ev ctx (mkVec l (.wf l sh ar) (subst ar a)) :=
    .ofSort hl3 (semTyped_mkVec hWF.closed hl (.wf hl hsh har) harA)
  have hcs' : SemTyped env ev ctx cs (mkVec l (.wf l sh ar) (subst ar a)) := by
    refine .convSem hcs hcsTyValid (fun ρ hρ => ?_)
    have hl_eq : l' = l := (cWf_inj (by simpa [evalT] using heqWf ρ hρ)).1
    have hwf_eq : evalT ev (.wf l' sh' ar') ρ = evalT ev (.wf l sh ar) ρ := heqWf ρ hρ
    have hnat := semTyped_evalT hWF.sat har'A hρ
    simp only [evalT, El_cNat] at hnat
    rcases mem_natSet.mp hnat with ⟨n, hn⟩
    have hn2 : evalT ev (subst ar a) ρ = natOfNat n := (harAEq ρ hρ).symm.trans hn
    simp only [mkVec, evalT, hn, hn2, evalT_lift, dropAt_succ_zero_cons, dropAt_zero, consEnv]
    clear hn hn2 hnat
    induction n with
    | zero => rw [elimNatSet_zero, elimNatSet_zero, hl_eq]
    | succ k ihk =>
      change elimNatSet _ _ (succSet (natOfNat k)) = elimNatSet _ _ (succSet (natOfNat k))
      rw [elimNatSet_succ, elimNatSet_succ]
      exact cSigma_congr hwf_eq (fun _ _ => ihk)
  let wfTy' := Expr.wf l' sh' ar'
  let nA := subst ar' a
  let dom := mkFin nA
  let child := mkNth l' (lift wfTy' 1 0) (lift nA 1 0) (lift cs 1 0) (.var 0)
  let ihBody := Expr.elimWf (lift motive 1 1) (lift step 1 3) child
  let ihTerm := Expr.lam dom ihBody
  have h03 : (0 : Level) ≤ 3 := by decide
  have hdomTy : SemTyped env ev ctx dom (.sort 0) := semTyped_mkFin har'A
  have hihBody : SemTyped env ev (ctx.push dom) ihBody (subst (lift motive 1 1) child) := by
    have hwf1' : SemTyped env ev (ctx.push dom) (lift wfTy' 1 0) (.sort l') := by
      have h := semTyped_weaken1 hWF.closed (A := dom) (.wf hl' hsh' har')
      rwa [lift_noop (.sort l') 1 0 (by simp [looseBvars])] at h
    have hnA1 : SemTyped env ev (ctx.push dom) (lift nA 1 0) .nat := by
      simpa [lift] using semTyped_weaken1 hWF.closed (A := dom) har'A
    have hcs1 : SemTyped env ev (ctx.push dom) (lift cs 1 0) (mkVec l' (lift wfTy' 1 0) (lift nA 1 0)) := by
      simpa [lift_mkVec] using semTyped_weaken1 hWF.closed (A := dom) hcs
    have hv0 : SemTyped env ev (ctx.push dom) (.var 0) (mkFin (lift nA 1 0)) :=
      .var (by rw [ctx_lookup_push_zero, lift_mkFin])
    have hchild' : SemTyped env ev (ctx.push dom) child (lift wfTy' 1 0) :=
      semTyped_mkNth hWF.closed hWF.sat hl' hwf1' hnA1 hcs1 hv0
    have hwf1_eq : lift (.wf l sh ar) 1 0 = .wf l (lift sh 1 0) (lift ar 1 1) := by simp [lift]
    have hchild : SemTyped env ev (ctx.push dom) child (.wf l (lift sh 1 0) (lift ar 1 1)) := by
      refine .convSem hchild' (.ofSort hl3 (by
        rw [← hwf1_eq]; simpa [lift] using semTyped_weaken1 hWF.closed (A := dom) (.wf hl hsh har)))
        (fun ρ hρ => ?_)
      rw [← hwf1_eq, evalT_lift, evalT_lift]
      exact heqWf _ ((ctxLiftRel_push1 ev ctx dom).2 ρ hρ)
    have har1 : SemTyped env ev ((ctx.push dom).push (lift sh 1 0)) (lift ar 1 1) .nat := by
      simpa [lift] using semTyped_lift hWF.closed har (ctxLiftRel_push (ctxLiftRel_push1 ev ctx dom))
    have hm1 := semTyped_lift hWF.closed hm (ctxLiftRel_push (ctxLiftRel_push1 ev ctx dom))
    simp only [lift_noop (.sort _) 1 _ (by simp [looseBvars])] at hm1
    have hst1 := semTyped_lift hWF.closed hst
      (ctxLiftRel_push (ctxLiftRel_push (ctxLiftRel_push (ctxLiftRel_push1 ev ctx dom))))
    have hne : (1 == 0) = false := rfl
    have hctx1 : lift (mkVec l (lift (.wf l sh ar) 1 0) ar) 1 1 =
        mkVec l (lift (.wf l (lift sh 1 0) (lift ar 1 1)) 1 0) (lift ar 1 1) := by
      rw [lift_mkVec, ← hwf1_eq]
      congr 1
      calc lift (lift (.wf l sh ar) 1 0) 1 1
          = lift (.wf l sh ar) 2 0 := lift_lift (.wf l sh ar) 1 1 0 1 (by omega) (by omega)
        _ = lift (lift (.wf l sh ar) 1 0) 1 0 := (lift_lift (.wf l sh ar) 1 1 0 0 (by omega) (by omega)).symm
    have hctx2 : lift (.pi (mkFin (lift ar 1 0))
        (subst (lift motive 3 1) (mkNth l (lift (.wf l sh ar) 3 0) (lift ar 2 0) (.var 1) (.var 0)))) 1 2 =
        .pi (mkFin (lift (lift ar 1 1) 1 0))
          (subst (lift (lift motive 1 1) 3 1)
            (mkNth l (lift (.wf l (lift sh 1 0) (lift ar 1 1)) 3 0) (lift (lift ar 1 1) 2 0) (.var 1) (.var 0))) := by
      rw [show lift (.pi (mkFin (lift ar 1 0))
          (subst (lift motive 3 1) (mkNth l (lift (.wf l sh ar) 3 0) (lift ar 2 0) (.var 1) (.var 0)))) 1 2 =
          .pi (lift (mkFin (lift ar 1 0)) 1 2)
            (lift (subst (lift motive 3 1) (mkNth l (lift (.wf l sh ar) 3 0) (lift ar 2 0) (.var 1) (.var 0))) 1 3) from rfl]
      congr 1
      · rw [lift_mkFin]; congr 1; exact lift_lift_comm ar 1 1 0 1 (by omega)
      · rw [lift_subst, lift_lift motive 3 1 1 4 (by omega) (by omega),
            ← lift_lift motive 1 3 1 1 (by omega) (by omega), lift_mkNth]
        congr 1
        have hwfL : lift (lift (.wf l sh ar) 3 0) 1 3 = lift (.wf l (lift sh 1 0) (lift ar 1 1)) 3 0 := by
          rw [← hwf1_eq]
          exact (lift_lift (.wf l sh ar) 3 1 0 3 (by omega) (by omega)).trans
            (lift_lift (.wf l sh ar) 1 3 0 0 (by omega) (by omega)).symm
        have harL : lift (lift ar 2 0) 1 3 = lift (lift ar 1 1) 2 0 :=
          lift_lift_comm ar 2 1 0 1 (by omega)
        rw [hwfL, harL]; simp [lift]
    have hret1 : lift (subst (lift motive 3 1) (.supf l (lift sh 3 0) (lift ar 3 1) (.var 2) (.var 1))) 1 3 =
        subst (lift (lift motive 1 1) 3 1)
          (.supf l (lift (lift sh 1 0) 3 0) (lift (lift ar 1 1) 3 1) (.var 2) (.var 1)) := by
      rw [lift_subst, lift_lift motive 3 1 1 4 (by omega) (by omega),
          ← lift_lift motive 1 3 1 1 (by omega) (by omega)]
      congr 1
      simp only [lift, hne, Bool.false_eq_true, ↓reduceIte]
      have hshL : lift (lift sh 3 0) 1 3 = lift (lift sh 1 0) 3 0 :=
        (lift_lift sh 3 1 0 3 (by omega) (by omega)).trans (lift_lift sh 1 3 0 0 (by omega) (by omega)).symm
      have harL : lift (lift ar 3 1) 1 4 = lift (lift ar 1 1) 3 1 :=
        (lift_lift ar 3 1 1 4 (by omega) (by omega)).trans (lift_lift ar 1 3 1 1 (by omega) (by omega)).symm
      rw [hshL, harL]; simp
    rw [hctx1, hctx2, hret1] at hst1
    rw [hwf1_eq] at hm1
    exact .elimWf hl hlm har1 hchild hm1 hst1
  have hih_ty_eq :
      subst2 (.pi (mkFin (lift ar 1 0))
        (subst (lift motive 3 1) (mkNth l (lift (.wf l sh ar) 3 0) (lift ar 2 0) (.var 1) (.var 0)))) a cs =
      .pi (mkFin (subst ar a))
        (subst (lift motive 1 1) (mkNth l (lift (.wf l sh ar) 1 0) (lift (subst ar a) 1 0) (lift cs 1 0) (.var 0))) := by
    simp only [subst2, subst, substAt, substAt_mkFin]
    congr 1
    · congr 1
      rw [substAt_lift_ge ar a 1 0 1 (by omega)]
      simp only [Nat.sub_self, substAt_lift_same _ cs 1 0 0 (by omega) (by omega), lift_zero]
    · change substAt (substAt (subst (lift motive 3 1) (mkNth l (lift (.wf l sh ar) 3 0) (lift ar 2 0) (.var 1) (.var 0))) a 2) cs 1 = _
      rw [substAt_subst, substAt_subst, substAt_mkNth, substAt_mkNth]
      have hm1 : substAt (substAt (lift motive 3 1) a 3) cs 2 = lift motive 1 1 := by
        rw [substAt_lift_same motive a 3 3 1 (by omega) (by omega),
            substAt_lift_same motive cs 2 2 1 (by omega) (by omega)]
      have he1 : substAt (substAt (lift (.wf l sh ar) 3 0) a 2) cs 1 = lift (.wf l sh ar) 1 0 := by
        rw [substAt_lift_same (.wf l sh ar) a 3 2 0 (by omega) (by omega),
            substAt_lift_same (.wf l sh ar) cs 2 1 0 (by omega) (by omega)]
      have ha1 : substAt (substAt (lift ar 2 0) a 2) cs 1 = lift (subst ar a) 1 0 := by
        rw [substAt_lift_ge ar a 2 0 2 (by omega)]
        simp only [Nat.sub_self, substAt_lift_same (substAt ar a 0) cs 2 1 0 (by omega) (by omega)]
        rfl
      have hv1 : substAt (substAt (.var 1) a 2) cs 1 = lift cs 1 0 := by simp [substAt]
      have hv0 : substAt (substAt (.var 0) a 2) cs 1 = .var 0 := by simp [substAt]
      rw [hm1, he1, ha1, hv1, hv0]; rfl
  have hih_ty_valid : SemIsType env ev ctx
      (subst2 (.pi (mkFin (lift ar 1 0))
        (subst (lift motive 3 1) (mkNth l (lift (.wf l sh ar) 3 0) (lift ar 2 0) (.var 1) (.var 0)))) a cs) := by
    rw [hih_ty_eq]
    have hfinA : SemTyped env ev ctx (mkFin (subst ar a)) (.sort 0) := semTyped_mkFin harA
    have hcodS : SemTyped env ev (ctx.push (mkFin (subst ar a)))
        (subst (lift motive 1 1)
          (mkNth l (lift (.wf l sh ar) 1 0) (lift (subst ar a) 1 0) (lift cs 1 0) (.var 0))) (.sort lm) := by
      have hwf1 : SemTyped env ev (ctx.push (mkFin (subst ar a))) (lift (.wf l sh ar) 1 0) (.sort l) := by
        have h := semTyped_weaken1 hWF.closed (A := mkFin (subst ar a)) (.wf hl hsh har)
        rwa [lift_noop (.sort l) 1 0 (by simp [looseBvars])] at h
      have hn1 : SemTyped env ev (ctx.push (mkFin (subst ar a))) (lift (subst ar a) 1 0) .nat := by
        simpa [lift] using semTyped_weaken1 hWF.closed (A := mkFin (subst ar a)) harA
      have hcs1 : SemTyped env ev (ctx.push (mkFin (subst ar a))) (lift cs 1 0)
          (mkVec l (lift (.wf l sh ar) 1 0) (lift (subst ar a) 1 0)) := by
        simpa [lift_mkVec] using semTyped_weaken1 hWF.closed (A := mkFin (subst ar a)) hcs'
      have hv0 : SemTyped env ev (ctx.push (mkFin (subst ar a))) (.var 0) (mkFin (lift (subst ar a) 1 0)) :=
        .var (by rw [ctx_lookup_push_zero, lift_mkFin])
      have hnth := semTyped_mkNth hWF.closed hWF.sat hl hwf1 hn1 hcs1 hv0
      have hm1 := semTyped_lift hWF.closed hm (ctxLiftRel_push (ctxLiftRel_push1 ev ctx (mkFin (subst ar a))))
      simp only [lift_noop (.sort _) 1 _ (by simp [looseBvars])] at hm1
      simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hm1 hnth
    exact .ofSort (max_le3 h03 hlm) (.pi h03 hlm hfinA hcodS)
  have hih' : SemTyped env ev ctx ihTerm
      (subst2 (.pi (mkFin (lift ar 1 0))
        (subst (lift motive 3 1) (mkNth l (lift (.wf l sh ar) 3 0) (lift ar 2 0) (.var 1) (.var 0)))) a cs) := by
    refine .convSem (.lam h03 hdomTy hihBody) hih_ty_valid (fun ρ hρ => ?_)
    rw [hih_ty_eq]; simp only [evalT]
    have hfinEq : evalT ev dom ρ = evalT ev (mkFin (subst ar a)) ρ := by
      simp only [dom, mkFin, evalT, nA, harAEq ρ hρ]
    refine cPi_congr hfinEq (fun idx hidx => ?_)
    rw [evalT_subst, evalT_subst, evalT_lift, evalT_lift,
        dropAt_cons, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero]
    have hnat := semTyped_evalT hWF.sat har'A hρ
    simp only [evalT, El_cNat] at hnat
    rcases mem_natSet.mp hnat with ⟨n, hn⟩
    have hn2 : evalT ev (subst ar a) ρ = natOfNat n := (harAEq ρ hρ).symm.trans hn
    have hidx_fin : idx ∈' finSet n := by
      rw [← El_evalT_mkFin ev nA ρ n hn]; exact hidx
    have hcs_mem := semTyped_evalT hWF.sat hcs hρ
    rw [El_evalT_mkVec ev l' wfTy' nA ρ n hn] at hcs_mem
    have hcs_mem2 := semTyped_evalT hWF.sat hcs' hρ
    rw [El_evalT_mkVec ev l (.wf l sh ar) (subst ar a) ρ n hn2] at hcs_mem2
    have hnth1 := evalT_mkNth ev l' (lift wfTy' 1 0) (lift nA 1 0) (lift cs 1 0) (.var 0)
      (consEnv idx ρ) n
      (by rw [evalT_lift, dropAt_succ_zero_cons, dropAt_zero]; exact hn)
      (by simp only [evalT_lift, dropAt_succ_zero_cons, dropAt_zero]; exact hcs_mem)
      (by simpa [evalT, consEnv] using hidx_fin)
    have hnth2 := evalT_mkNth ev l (lift (.wf l sh ar) 1 0) (lift (subst ar a) 1 0) (lift cs 1 0) (.var 0)
      (consEnv idx ρ) n
      (by rw [evalT_lift, dropAt_succ_zero_cons, dropAt_zero]; exact hn2)
      (by simp only [evalT_lift, dropAt_succ_zero_cons, dropAt_zero]; exact hcs_mem2)
      (by simpa [evalT, consEnv] using hidx_fin)
    simp only [evalT_lift, dropAt_succ_zero_cons, dropAt_zero, evalT, consEnv] at hnth1 hnth2
    exact congrArg (fun z => evalT ev motive (consEnv z ρ)) (hnth1.trans hnth2.symm)
  have hsub3 : SemTyped env ev ctx (subst3 step a cs ihTerm) ty := by
    have hsub_csTy : subst (mkVec l (lift (.wf l sh ar) 1 0) ar) a = mkVec l (.wf l sh ar) (subst ar a) := by
      simp only [subst, substAt_mkVec, substAt_lift_same (.wf l sh ar) a 1 0 0 (by omega) (by omega),
                 Nat.sub_self, lift_zero]
    have hs3 := semTyped_subst3 hWF.closed hWF.sat hst ha' (by rwa [hsub_csTy]) hih'
    refine .convSem hs3 htyValid (fun ρ hρ => ?_)
    rw [evalT_subst3, evalT_subst, evalT_lift, dropAt_cons,
        dropAt_succ_zero_cons, dropAt_succ_zero_cons, dropAt_succ_zero_cons, dropAt_zero]
    simp only [evalT, consEnv]
    change evalT ev motive (consEnv (evalT ev (.supf l' sh' ar' a cs) ρ) ρ) = _
    rw [← heqs ρ hρ, ← evalT_subst]; exact heqTy ρ hρ
  refine ⟨hsub3, fun ρ hρ => ?_⟩
  have hnat := semTyped_evalT hWF.sat har'A hρ
  simp only [evalT, El_cNat] at hnat
  rcases mem_natSet.mp hnat with ⟨n, hn⟩
  have hcs_mem := semTyped_evalT hWF.sat hcs hρ
  rw [El_evalT_mkVec ev l' wfTy' nA ρ n hn] at hcs_mem
  have hlen : vecLen (evalT ev cs ρ) = n := vecLen_of_mem_vecSet n _ hcs_mem
  have hfin : El (evalT ev dom ρ) = finSet n := El_evalT_mkFin ev nA ρ n hn
  let F := fun a0 cs0 ih0 => evalT ev step (consEnv ih0 (consEnv cs0 (consEnv a0 ρ)))
  change elimWfSet F (evalT ev scrut ρ) = evalT ev (subst3 step a cs ihTerm) ρ
  rw [heqs ρ hρ]; simp only [evalT]
  rw [elimWfSet_pairSet, hlen, evalT_subst3]
  change F (evalT ev a ρ) (evalT ev cs ρ)
      (lamSet (finSet n) (fun idx => elimWfSet F (nthSet n (evalT ev cs ρ) idx))) =
    F (evalT ev a ρ) (evalT ev cs ρ) (evalT ev ihTerm ρ)
  congr 1
  simp only [ihTerm, ihBody, evalT, hfin]
  apply lamSet_congr rfl; intro idx hidx
  have hnth := evalT_mkNth ev l' (lift wfTy' 1 0) (lift nA 1 0) (lift cs 1 0) (.var 0)
    (consEnv idx ρ) n
    (by rw [evalT_lift, dropAt_succ_zero_cons, dropAt_zero]; exact hn)
    (by simp only [evalT_lift, dropAt_succ_zero_cons, dropAt_zero]; exact hcs_mem)
    (by simpa [evalT, consEnv] using hidx)
  simp only [evalT_lift, dropAt_succ_zero_cons, dropAt_zero, evalT, consEnv] at hnth
  rw [show evalT ev child (consEnv idx ρ) = nthSet n (evalT ev cs ρ) idx from hnth]
  congr 1; funext a0 cs0 ih0
  simp only [F, evalT_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero]

/-- **Soundness of `whnf`**: weak-head normalization preserves `SemTyped` and `evalT`. -/
theorem semTyped_whnf {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    (fuel : Nat) :
    ∀ {ctx : Ctx}, SemCtxWF env ev ctx → ∀ {e ty : Expr},
      SemTyped env ev ctx e ty → ∀ (ud : Bool) {e' : Expr} {rem : { r : Nat // r ≤ fuel }},
        whnf env e ud fuel = .ok (e', rem) →
        SemTyped env ev ctx e' ty ∧ ∀ ρ, CtxSatT ev ctx ρ → evalT ev e ρ = evalT ev e' ρ := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro ctx hwf e ty h ud e' rem hw
    cases fuel with
    | zero => simp [whnf] at hw
    | succ fuel' =>
      have htyValid : SemIsType env ev ctx ty := semTyped_validity hWF hwf h
      cases e
      case const id =>
        simp only [whnf] at hw
        by_cases hud : ud = true
        · simp only [hud, ↓reduceIte] at hw
          cases hb : env.body id with
          | none =>
            rw [hb] at hw; cases okFuel_inv hw; exact ⟨h, fun _ _ => rfl⟩
          | some b =>
            rw [hb] at hw
            obtain ⟨rem1, hw1⟩ := liftRes_inv hw
            obtain ⟨_, ⟨d, hget, rfl⟩, heqTy⟩ := semTyped_peel h
            simp only [Env.body, hget] at hb
            have hbody := hWF.bodies id d b hget hb
            have hcl := hWF.closed id d hget
            have hb_ctx : SemTyped env ev ctx b ty :=
              .convSem (semTyped_weaken_nil hWF.closed hbody (hcl.2 b hb) hcl.1) htyValid heqTy
            obtain ⟨ht', heq'⟩ := ih fuel' (Nat.lt_succ_self _) hwf hb_ctx true hw1
            exact ⟨ht', fun ρ hρ => ((hWF.sat id d hget).2 b hb ρ).trans (heq' ρ hρ)⟩
        · have hne : ud = false := Bool.eq_false_iff.mpr hud
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hw
          cases okFuel_inv hw; exact ⟨h, fun _ _ => rfl⟩

      case app fun_ arg =>
        simp only [whnf] at hw
        cases hwf1 : whnf env fun_ ud fuel' with
        | error err => rw [hwf1] at hw; cases hw
        | ok p =>
          rcases p with ⟨f, ⟨r1, hr1⟩⟩
          rw [hwf1] at hw; dsimp only at hw
          obtain ⟨_, ⟨d, c, hfun, harg, rfl⟩, heqTy⟩ := semTyped_peel h
          obtain ⟨hf', heqf⟩ := ih fuel' (Nat.lt_succ_self _) hwf hfun ud hwf1
          split at hw
          · rename_i dom body
            obtain ⟨rem2, hw2⟩ := liftRes_inv hw
            obtain ⟨_, ⟨l1, cod, hl1, hdom, hbody, rfl⟩, heqPi⟩ := semTyped_peel hf'
            have hdomEq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev dom ρ = evalT ev d ρ := fun ρ hρ =>
              (cPi_inj (by simpa [evalT] using heqPi ρ hρ)).1
            have hcodEq : ∀ ρ, CtxSatT ev ctx ρ → ∀ x, x ∈' El (evalT ev dom ρ) →
                evalT ev cod (consEnv x ρ) = evalT ev c (consEnv x ρ) := fun ρ hρ x hx =>
              (cPi_inj (by simpa [evalT] using heqPi ρ hρ)).2 x hx
            have harg' : SemTyped env ev ctx arg dom :=
              .convSem harg (.ofSort hl1 hdom) (fun ρ hρ => (hdomEq ρ hρ).symm)
            have hsub : SemTyped env ev ctx (subst body arg) ty := by
              refine .convSem (semTyped_subst hWF.closed hWF.sat hbody harg') htyValid (fun ρ hρ => ?_)
              rw [evalT_subst, hcodEq ρ hρ (evalT ev arg ρ) (semTyped_evalT hWF.sat harg' hρ),
                  ← evalT_subst, heqTy ρ hρ]
            obtain ⟨ht', heq'⟩ := ih r1 (by omega) hwf hsub ud hw2
            refine ⟨ht', fun ρ hρ => ?_⟩
            calc evalT ev (.app fun_ arg) ρ
                = appSet (evalT ev fun_ ρ) (evalT ev arg ρ) := rfl
              _ = appSet (evalT ev (.lam dom body) ρ) (evalT ev arg ρ) := by rw [heqf ρ hρ]
              _ = evalT ev body (consEnv (evalT ev arg ρ) ρ) :=
                  appSet_lamSet (semTyped_evalT hWF.sat harg' hρ)
              _ = evalT ev (subst body arg) ρ := (evalT_subst ev body arg ρ).symm
              _ = evalT ev e' ρ := heq' ρ hρ
          · cases okFuel_inv hw
            exact ⟨.convSem (.app hf' harg) htyValid heqTy, fun ρ hρ => by simp [evalT, heqf ρ hρ]⟩

      case fst p =>
        simp only [whnf] at hw
        cases hwp : whnf env p ud fuel' with
        | error err => rw [hwp] at hw; cases hw
        | ok q =>
          rcases q with ⟨pw, ⟨r1, hr1⟩⟩
          rw [hwp] at hw; dsimp only at hw
          obtain ⟨_, ⟨fTy, sTy, hp, rfl⟩, heqTy⟩ := semTyped_peel h
          obtain ⟨hp', heqp⟩ := ih fuel' (Nat.lt_succ_self _) hwf hp ud hwp
          split at hw
          · rename_i aT bT a b
            obtain ⟨rem2, hw2⟩ := liftRes_inv hw
            obtain ⟨_, ⟨_, _, _, _, _, _, ha, _, rfl⟩, heqSig⟩ := semTyped_peel hp'
            have ha_ty : SemTyped env ev ctx a ty :=
              .convSem ha htyValid (fun ρ hρ =>
                ((cSigma_inj (by simpa [evalT] using heqSig ρ hρ)).1).trans (heqTy ρ hρ))
            obtain ⟨ht', heq'⟩ := ih r1 (by omega) hwf ha_ty ud hw2
            refine ⟨ht', fun ρ hρ => ?_⟩
            calc evalT ev (.fst p) ρ
                = fstSet (evalT ev p ρ) := rfl
              _ = fstSet (evalT ev (.pair aT bT a b) ρ) := by rw [heqp ρ hρ]
              _ = evalT ev a ρ := fstSet_pairSet _ _
              _ = evalT ev e' ρ := heq' ρ hρ
          · cases okFuel_inv hw
            exact ⟨.convSem (.fst hp') htyValid heqTy, fun ρ hρ => by simp [evalT, heqp ρ hρ]⟩

      case snd p =>
        simp only [whnf] at hw
        cases hwp : whnf env p ud fuel' with
        | error err => rw [hwp] at hw; cases hw
        | ok q =>
          rcases q with ⟨pw, ⟨r1, hr1⟩⟩
          rw [hwp] at hw; dsimp only at hw
          obtain ⟨_, ⟨fTy, sTy, hp, rfl⟩, heqTy⟩ := semTyped_peel h
          obtain ⟨hp', heqp⟩ := ih fuel' (Nat.lt_succ_self _) hwf hp ud hwp
          split at hw
          · rename_i aT bT a b
            obtain ⟨rem2, hw2⟩ := liftRes_inv hw
            obtain ⟨_, ⟨_, _, _, _, _, _, ha, hb, rfl⟩, heqSig⟩ := semTyped_peel hp'
            have hb_ty : SemTyped env ev ctx b ty := by
              refine .convSem hb htyValid (fun ρ hρ => ?_)
              obtain ⟨_, hsEq⟩ := cSigma_inj (by simpa [evalT] using heqSig ρ hρ)
              have ha_mem := semTyped_evalT hWF.sat ha hρ
              have hfst : evalT ev (.fst p) ρ = evalT ev a ρ := by
                simp only [evalT, heqp ρ hρ, fstSet_pairSet]
              rw [evalT_subst, hsEq _ ha_mem, ← hfst, ← evalT_subst, heqTy ρ hρ]
            obtain ⟨ht', heq'⟩ := ih r1 (by omega) hwf hb_ty ud hw2
            refine ⟨ht', fun ρ hρ => ?_⟩
            calc evalT ev (.snd p) ρ
                = sndSet (evalT ev p ρ) := rfl
              _ = sndSet (evalT ev (.pair aT bT a b) ρ) := by rw [heqp ρ hρ]
              _ = evalT ev b ρ := sndSet_pairSet _ _
              _ = evalT ev e' ρ := heq' ρ hρ
          · cases okFuel_inv hw
            have hty' : SemTyped env ev ctx (.snd pw) ty := by
              refine .convSem (.snd hp') htyValid (fun ρ hρ => ?_)
              rw [evalT_subst, show evalT ev (.fst pw) ρ = evalT ev (.fst p) ρ by simp [evalT, heqp ρ hρ],
                  ← evalT_subst, heqTy ρ hρ]
            exact ⟨hty', fun ρ hρ => by simp [evalT, heqp ρ hρ]⟩

      case elimNat motive base step scrut =>
        simp only [whnf] at hw
        cases hws : whnf env scrut ud fuel' with
        | error err => rw [hws] at hw; cases hw
        | ok q =>
          rcases q with ⟨s, ⟨r1, hr1⟩⟩
          rw [hws] at hw; dsimp only at hw
          obtain ⟨_, ⟨lm, hlm, hm, hb, hst, hs, rfl⟩, heqTy⟩ := semTyped_peel h
          obtain ⟨hs', heqs⟩ := ih fuel' (Nat.lt_succ_self _) hwf hs ud hws
          split at hw
          · obtain ⟨rem2, hw2⟩ := liftRes_inv hw
            have hb_ty : SemTyped env ev ctx base ty := by
              refine .convSem hb htyValid (fun ρ hρ => ?_)
              rw [evalT_subst, show evalT ev .zero ρ = evalT ev scrut ρ from (heqs ρ hρ).symm,
                  ← evalT_subst, heqTy ρ hρ]
            obtain ⟨ht', heq'⟩ := ih r1 (by omega) hwf hb_ty ud hw2
            refine ⟨ht', fun ρ hρ => ?_⟩
            simp only [evalT, heqs ρ hρ, elimNatSet_zero]; exact heq' ρ hρ
          · rename_i n
            by_cases hn0 : (n == 0) = true
            · simp only [hn0, ↓reduceIte] at hw
              obtain ⟨rem2, hw2⟩ := liftRes_inv hw
              have hn0' : n = 0 := beq_iff_eq.mp hn0
              have hb_ty : SemTyped env ev ctx base ty := by
                refine .convSem hb htyValid (fun ρ hρ => ?_)
                have hzs : evalT ev .zero ρ = evalT ev scrut ρ := by rw [heqs ρ hρ, hn0']; rfl
                rw [evalT_subst, hzs, ← evalT_subst, heqTy ρ hρ]
              obtain ⟨ht', heq'⟩ := ih r1 (by omega) hwf hb_ty ud hw2
              refine ⟨ht', fun ρ hρ => ?_⟩
              have hev : evalT ev (.elimNat motive base step scrut) ρ = evalT ev base ρ := by
                simp only [evalT, heqs ρ hρ, hn0']
                exact elimNatSet_zero _ _
              exact hev.trans (heq' ρ hρ)
            · have hn0f : (n == 0) = false := Bool.eq_false_iff.mpr hn0
              simp only [hn0f, Bool.false_eq_true, ↓reduceIte] at hw
              obtain ⟨rem2, hw2⟩ := liftRes_inv hw
              have hnpos : n.toNat > 0 := by
                have hne : n ≠ 0 := fun heq => hn0 (beq_iff_eq.mpr heq)
                have hz : (0 : UInt64).toNat = 0 := by decide
                exact Classical.byContradiction fun hle => hne (UInt64.toNat_inj.mp (by omega))
              let k : Expr := if n == 1 then .zero else .natLit (n - 1)
              have hk : SemTyped env ev ctx k .nat := by
                dsimp only [k]
                split
                · exact .zero
                · exact .natLit
              have hk_eval : ∀ ρ, evalT ev k ρ = natOfNat (n.toNat - 1) := by
                intro ρ; dsimp only [k]
                by_cases h1 : (n == 1) = true
                · have h1' : n = 1 := beq_iff_eq.mp h1; simp [h1', evalT]
                · have h1f : (n == 1) = false := Bool.eq_false_iff.mpr h1
                  simp only [h1f, Bool.false_eq_true, ↓reduceIte, evalT]
                  congr 1
                  have h1t : (1 : UInt64).toNat = 1 := by decide
                  rw [UInt64.toNat_sub_of_le n 1 (UInt64.le_iff_toNat_le.mpr (by omega)), h1t]
              have hsucc_eq : ∀ ρ, succSet (evalT ev k ρ) = evalT ev (.natLit n) ρ := by
                intro ρ; rw [hk_eval ρ]
                have hnat : n.toNat - 1 + 1 = n.toNat := by omega
                change natOfNat (n.toNat - 1 + 1) = natOfNat n.toNat; rw [hnat]
              let ihTerm : Expr := .elimNat motive base step k
              have hih : SemTyped env ev ctx ihTerm (subst motive k) := .elimNat hlm hm hb hst hk
              have hsub2 : SemTyped env ev ctx (subst2 step k ihTerm) ty := by
                have hst2 := semTyped_subst2 hWF.closed hWF.sat hst hk hih
                refine .convSem hst2 htyValid (fun ρ hρ => ?_)
                rw [evalT_subst2, evalT_subst, evalT_lift, dropAt_cons, dropAt_succ_zero_cons,
                    dropAt_succ_zero_cons, dropAt_zero]
                simp only [evalT, consEnv]
                change evalT ev motive (consEnv (succSet (evalT ev k ρ)) ρ) = evalT ev ty ρ
                rw [hsucc_eq ρ, ← heqs ρ hρ, ← evalT_subst]; exact heqTy ρ hρ
              obtain ⟨ht', heq'⟩ := ih r1 (by omega) hwf hsub2 ud hw2
              refine ⟨ht', fun ρ hρ => ?_⟩
              have h1 : evalT ev (.elimNat motive base step scrut) ρ = evalT ev (subst2 step k ihTerm) ρ := by
                have hn_eq : natOfNat n.toNat = succSet (natOfNat (n.toNat - 1)) := by
                  change natOfNat n.toNat = natOfNat (n.toNat - 1 + 1); congr 1; omega
                simp only [evalT, heqs ρ hρ]
                rw [hn_eq, elimNatSet_succ, evalT_subst2]
                simp [ihTerm, evalT, hk_eval ρ]
              exact h1.trans (heq' ρ hρ)
          · rename_i k
            obtain ⟨rem2, hw2⟩ := liftRes_inv hw
            obtain ⟨_, ⟨hk, _⟩, _⟩ := semTyped_peel hs'
            let ihTerm : Expr := .elimNat motive base step k
            have hih : SemTyped env ev ctx ihTerm (subst motive k) := .elimNat hlm hm hb hst hk
            have hsub2 : SemTyped env ev ctx (subst2 step k ihTerm) ty := by
              have hst2 := semTyped_subst2 hWF.closed hWF.sat hst hk hih
              refine .convSem hst2 htyValid (fun ρ hρ => ?_)
              rw [evalT_subst2, evalT_subst, evalT_lift, dropAt_cons, dropAt_succ_zero_cons,
                  dropAt_succ_zero_cons, dropAt_zero]
              simp only [evalT, consEnv]
              change evalT ev motive (consEnv (evalT ev (.succ k) ρ) ρ) = _
              rw [← heqs ρ hρ, ← evalT_subst]; exact heqTy ρ hρ
            obtain ⟨ht', heq'⟩ := ih r1 (by omega) hwf hsub2 ud hw2
            refine ⟨ht', fun ρ hρ => ?_⟩
            have hk_nat := semTyped_evalT hWF.sat hk hρ
            simp only [evalT, El_cNat] at hk_nat
            rcases mem_natSet.mp hk_nat with ⟨m, hm_eq⟩
            have h1 : evalT ev (.elimNat motive base step scrut) ρ = evalT ev (subst2 step k ihTerm) ρ := by
              simp only [evalT, heqs ρ hρ, hm_eq]
              change elimNatSet (evalT ev base ρ) (fun a b => evalT ev step (consEnv b (consEnv a ρ)))
                  (succSet (natOfNat m)) = _
              rw [elimNatSet_succ, evalT_subst2]
              simp [ihTerm, evalT, hm_eq]
            exact h1.trans (heq' ρ hρ)
          · cases okFuel_inv hw
            have hty' : SemTyped env ev ctx (.elimNat motive base step s) ty :=
              .convSem (.elimNat hlm hm hb hst hs') htyValid (fun ρ hρ => by
                rw [evalT_subst, ← heqs ρ hρ, ← evalT_subst]; exact heqTy ρ hρ)
            exact ⟨hty', fun ρ hρ => by simp [evalT, heqs ρ hρ]⟩

      case case motive caseL caseR scrut =>
        simp only [whnf] at hw
        cases hws : whnf env scrut ud fuel' with
        | error err => rw [hws] at hw; cases hw
        | ok q =>
          rcases q with ⟨s, ⟨r1, hr1⟩⟩
          rw [hws] at hw; dsimp only at hw
          obtain ⟨_, ⟨lTy, rTy, lm, hlm, hs, hm, hcl, hcr, rfl⟩, heqTy⟩ := semTyped_peel h
          obtain ⟨hs', heqs⟩ := ih fuel' (Nat.lt_succ_self _) hwf hs ud hws
          have ⟨⟨ll, hll, hlTy⟩, ⟨lr, hlr, hrTy⟩⟩ := semIsType_sum_inv (semTyped_validity hWF hwf hs)
          split at hw
          · rename_i a b x
            obtain ⟨rem2, hw2⟩ := liftRes_inv hw
            obtain ⟨_, ⟨_, _, _, _, _, _, hx, rfl⟩, heqSum⟩ := semTyped_peel hs'
            have hx' : SemTyped env ev ctx x lTy :=
              .convSem hx (.ofSort hll hlTy) (fun ρ hρ => (cSum_inj (by simpa [evalT] using heqSum ρ hρ)).1)
            have hsub : SemTyped env ev ctx (subst caseL x) ty := by
              refine .convSem (semTyped_subst hWF.closed hWF.sat hcl hx') htyValid (fun ρ hρ => ?_)
              rw [evalT_subst, evalT_subst, evalT_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero]
              simp only [evalT, consEnv]
              change evalT ev motive (consEnv (evalT ev (.inl a b x) ρ) ρ) = _
              rw [← heqs ρ hρ, ← evalT_subst]; exact heqTy ρ hρ
            obtain ⟨ht', heq'⟩ := ih r1 (by omega) hwf hsub ud hw2
            refine ⟨ht', fun ρ hρ => ?_⟩
            have h1 : evalT ev (.case motive caseL caseR scrut) ρ = evalT ev (subst caseL x) ρ := by
              simp only [evalT, heqs ρ hρ]
              rw [caseSet_inl, evalT_subst]
            exact h1.trans (heq' ρ hρ)
          · rename_i a b y
            obtain ⟨rem2, hw2⟩ := liftRes_inv hw
            obtain ⟨_, ⟨_, _, _, _, _, _, hy, rfl⟩, heqSum⟩ := semTyped_peel hs'
            have hy' : SemTyped env ev ctx y rTy :=
              .convSem hy (.ofSort hlr hrTy) (fun ρ hρ => (cSum_inj (by simpa [evalT] using heqSum ρ hρ)).2)
            have hsub : SemTyped env ev ctx (subst caseR y) ty := by
              refine .convSem (semTyped_subst hWF.closed hWF.sat hcr hy') htyValid (fun ρ hρ => ?_)
              rw [evalT_subst, evalT_subst, evalT_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero]
              simp only [evalT, consEnv]
              change evalT ev motive (consEnv (evalT ev (.inr a b y) ρ) ρ) = _
              rw [← heqs ρ hρ, ← evalT_subst]; exact heqTy ρ hρ
            obtain ⟨ht', heq'⟩ := ih r1 (by omega) hwf hsub ud hw2
            refine ⟨ht', fun ρ hρ => ?_⟩
            have h1 : evalT ev (.case motive caseL caseR scrut) ρ = evalT ev (subst caseR y) ρ := by
              simp only [evalT, heqs ρ hρ]
              rw [caseSet_inr, evalT_subst]
            exact h1.trans (heq' ρ hρ)
          · cases okFuel_inv hw
            have hty' : SemTyped env ev ctx (.case motive caseL caseR s) ty :=
              .convSem (.case hlm hs' hm hcl hcr) htyValid (fun ρ hρ => by
                rw [evalT_subst, ← heqs ρ hρ, ← evalT_subst]; exact heqTy ρ hρ)
            exact ⟨hty', fun ρ hρ => by simp [evalT, heqs ρ hρ]⟩

      case j motive base eq =>
        simp only [whnf] at hw
        cases hwe : whnf env eq ud fuel' with
        | error err => rw [hwe] at hw; cases hw
        | ok q =>
          rcases q with ⟨s, ⟨r1, hr1⟩⟩
          rw [hwe] at hw; dsimp only at hw
          obtain ⟨_, ⟨aTy, lhs, rhs, lm, hlm, heq0, hm, hb, rfl⟩, heqTy⟩ := semTyped_peel h
          obtain ⟨heq0', heqe⟩ := ih fuel' (Nat.lt_succ_self _) hwf heq0 ud hwe
          split at hw
          · rename_i a x
            obtain ⟨rem2, hw2⟩ := liftRes_inv hw
            obtain ⟨_, ⟨_, _, _, _, rfl⟩, heqId⟩ := semTyped_peel heq0'
            have hb_ty : SemTyped env ev ctx base ty := by
              refine .convSem hb htyValid (fun ρ hρ => ?_)
              obtain ⟨_, hxl, hxr⟩ := cId_inj (by simpa [evalT] using heqId ρ hρ)
              rw [evalT_subst2, hxl.symm.trans hxr,
                  show evalT ev (.refl aTy lhs) ρ = evalT ev eq ρ by rw [heqe ρ hρ]; rfl,
                  ← evalT_subst2, heqTy ρ hρ]
            obtain ⟨ht', heq'⟩ := ih r1 (by omega) hwf hb_ty ud hw2
            exact ⟨ht', fun ρ hρ => heq' ρ hρ⟩
          · cases okFuel_inv hw
            have hty' : SemTyped env ev ctx (.j motive base s) ty :=
              .convSem (.j hlm heq0' hm hb) htyValid (fun ρ hρ => by
                rw [evalT_subst2, ← heqe ρ hρ, ← evalT_subst2]; exact heqTy ρ hρ)
            exact ⟨hty', fun _ _ => rfl⟩

      case elimSquash motive case scrut =>
        simp only [whnf] at hw
        cases hws : whnf env scrut ud fuel' with
        | error err => rw [hws] at hw; cases hw
        | ok q =>
          rcases q with ⟨s, ⟨r1, hr1⟩⟩
          rw [hws] at hw; dsimp only at hw
          obtain ⟨_, ⟨srcTy, lm, hlm, hs, hm, hc, rfl⟩, heqTy⟩ := semTyped_peel h
          obtain ⟨hs', heqs⟩ := ih fuel' (Nat.lt_succ_self _) hwf hs ud hws
          obtain ⟨lsrc, hlsrc, hsrc⟩ := semIsType_squash_inv (semTyped_validity hWF hwf hs)
          split at hw
          · rename_i a x
            obtain ⟨rem2, hw2⟩ := liftRes_inv hw
            obtain ⟨_, ⟨_, _, _, hx, rfl⟩, heqSq⟩ := semTyped_peel hs'
            have hx' : SemTyped env ev ctx x srcTy :=
              .convSem hx (.ofSort hlsrc hsrc) (fun ρ hρ => cSquash_inj (by simpa [evalT] using heqSq ρ hρ))
            have hsub : SemTyped env ev ctx (subst case x) ty := by
              refine .convSem (semTyped_subst hWF.closed hWF.sat hc hx') htyValid (fun ρ hρ => ?_)
              rw [evalT_subst, ← heqTy ρ hρ]; simp only [evalT]; congr 1
              rw [evalT_subst, evalT_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero]
              change evalT ev motive (consEnv emptySet ρ) = evalT ev (subst motive scrut) ρ
              rw [evalT_subst, heqs ρ hρ]; rfl
            obtain ⟨ht', heq'⟩ := ih r1 (by omega) hwf hsub ud hw2
            refine ⟨ht', fun ρ hρ => ?_⟩
            have hsub_mem := semTyped_evalT hWF.sat (semTyped_subst hWF.closed hWF.sat hc hx') hρ
            rw [evalT_subst ev (.squash _) x ρ] at hsub_mem
            simp only [evalT, El_cSquash] at hsub_mem
            have hsub_eq : evalT ev (subst case x) ρ = emptySet := (mem_squashSet.mp hsub_mem).2
            calc evalT ev (.elimSquash motive case scrut) ρ
                = emptySet := rfl
              _ = evalT ev (subst case x) ρ := hsub_eq.symm
              _ = evalT ev e' ρ := heq' ρ hρ
          · cases okFuel_inv hw
            have hty' : SemTyped env ev ctx (.elimSquash motive case s) ty :=
              .convSem (.elimSquash hlm hs' hm hc) htyValid (fun ρ hρ => by
                rw [← heqTy ρ hρ]; simp only [evalT]; congr 1; rw [evalT_subst, evalT_subst, heqs ρ hρ])
            exact ⟨hty', fun _ _ => rfl⟩

      case unsquashEmpty scrut =>
        simp only [whnf] at hw
        cases hws : whnf env scrut ud fuel' with
        | error err => rw [hws] at hw; cases hw
        | ok q =>
          rcases q with ⟨s, ⟨r1, hr1⟩⟩
          rw [hws] at hw; dsimp only at hw
          obtain ⟨_, ⟨lv, hlv, hs, rfl⟩, heqTy⟩ := semTyped_peel h
          obtain ⟨hs', heqs⟩ := ih fuel' (Nat.lt_succ_self _) hwf hs ud hws
          split at hw
          · rename_i a x
            obtain ⟨rem2, hw2⟩ := liftRes_inv hw
            obtain ⟨_, ⟨_, _, _, hx, rfl⟩, heqSq⟩ := semTyped_peel hs'
            have hx' : SemTyped env ev ctx x ty :=
              .convSem hx htyValid (fun ρ hρ =>
                (cSquash_inj (by simpa [evalT] using heqSq ρ hρ)).trans (heqTy ρ hρ))
            obtain ⟨ht', _⟩ := ih r1 (by omega) hwf hx' ud hw2
            refine ⟨ht', fun ρ hρ => ?_⟩
            have hxm := semTyped_evalT hWF.sat (.convSem hx (.ofSort hlv (.empty hlv))
              (fun ρ hρ => cSquash_inj (by simpa [evalT] using heqSq ρ hρ))) hρ
            simp only [evalT, El_cEmpty] at hxm
            exact absurd hxm mem_emptySet
          · cases okFuel_inv hw
            exact ⟨.convSem (.unsquashEmpty hlv hs') htyValid heqTy, fun _ _ => rfl⟩

      case elimW motive step scrut =>
        simp only [whnf] at hw
        cases hws : whnf env scrut ud fuel' with
        | error err => rw [hws] at hw; cases hw
        | ok q =>
          rcases q with ⟨s, ⟨r1, hr1⟩⟩
          rw [hws] at hw; dsimp only at hw
          obtain ⟨_, ⟨sh, pos, lm, hlm, hs, hm, hst, rfl⟩, heqTy⟩ := semTyped_peel h
          obtain ⟨hs', heqs⟩ := ih fuel' (Nat.lt_succ_self _) hwf hs ud hws
          split at hw
          · rename_i sh' pos' a f
            obtain ⟨rem2, hw2⟩ := liftRes_inv hw
            obtain ⟨hsub3, heqStep⟩ := whnf_beta_elimW hWF hwf htyValid hlm hs hs' hm hst heqs heqTy
            obtain ⟨ht', heq'⟩ := ih r1 (by omega) hwf hsub3 ud hw2
            exact ⟨ht', fun ρ hρ => (heqStep ρ hρ).trans (heq' ρ hρ)⟩
          · cases okFuel_inv hw
            have hty' : SemTyped env ev ctx (.elimW motive step s) ty :=
              .convSem (.elimW hlm hs' hm hst) htyValid (fun ρ hρ => by
                rw [evalT_subst, ← heqs ρ hρ, ← evalT_subst]; exact heqTy ρ hρ)
            exact ⟨hty', fun ρ hρ => by simp [evalT, heqs ρ hρ]⟩

      case elimWf motive step scrut =>
        simp only [whnf] at hw
        cases hws : whnf env scrut ud fuel' with
        | error err => rw [hws] at hw; cases hw
        | ok q =>
          rcases q with ⟨s, ⟨r1, hr1⟩⟩
          rw [hws] at hw; dsimp only at hw
          obtain ⟨_, ⟨l, sh, ar, lm, hl, hlm, har, hs, hm, hst, rfl⟩, heqTy⟩ := semTyped_peel h
          obtain ⟨hs', heqs⟩ := ih fuel' (Nat.lt_succ_self _) hwf hs ud hws
          split at hw
          · rename_i l' sh' ar' a cs
            obtain ⟨rem2, hw2⟩ := liftRes_inv hw
            obtain ⟨hsub3, heqStep⟩ := whnf_beta_elimWf hWF hwf htyValid hl hlm har hs hs' hm hst heqs heqTy
            obtain ⟨ht', heq'⟩ := ih r1 (by omega) hwf hsub3 ud hw2
            exact ⟨ht', fun ρ hρ => (heqStep ρ hρ).trans (heq' ρ hρ)⟩
          · cases okFuel_inv hw
            have hty' : SemTyped env ev ctx (.elimWf motive step s) ty :=
              .convSem (.elimWf hl hlm har hs' hm hst) htyValid (fun ρ hρ => by
                rw [evalT_subst, ← heqs ρ hρ, ← evalT_subst]; exact heqTy ρ hρ)
            exact ⟨hty', fun ρ hρ => by simp [evalT, heqs ρ hρ]⟩

      all_goals (simp only [whnf] at hw; cases okFuel_inv hw; exact ⟨h, fun _ _ => rfl⟩)

/-- `whnf` preserves `SemIsType` and `evalT`. -/
theorem semIsType_whnf {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    {ctx : Ctx} (hwf : SemCtxWF env ev ctx) {ty ty' : Expr}
    (h : SemIsType env ev ctx ty) (ud : Bool) {fuel : Nat} {rem : { r : Nat // r ≤ fuel }}
    (hw : whnf env ty ud fuel = .ok (ty', rem)) :
    SemIsType env ev ctx ty' ∧ ∀ ρ, CtxSatT ev ctx ρ → evalT ev ty ρ = evalT ev ty' ρ := by
  cases h with
  | ofSort hl ht =>
    obtain ⟨ht', heq⟩ := semTyped_whnf hWF fuel hwf ht ud hw
    exact ⟨.ofSort hl ht', heq⟩
  | topSort =>
    cases fuel with
    | zero => simp [whnf] at hw
    | succ f =>
      simp only [whnf] at hw; cases okFuel_inv hw
      exact ⟨.topSort, fun _ _ => rfl⟩
  | topPi hl1 hdom hcod =>
    cases fuel with
    | zero => simp [whnf] at hw
    | succ f =>
      simp only [whnf] at hw; cases okFuel_inv hw
      exact ⟨.topPi hl1 hdom hcod, fun _ _ => rfl⟩

/-- Single head δ-unfolding (`unfoldHeadOnce`) preserves `SemTyped` and `evalT`. -/
theorem semTyped_unfoldHeadOnce {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    {ctx : Ctx} (hwf : SemCtxWF env ev ctx) :
    ∀ {e e' ty : Expr}, SemTyped env ev ctx e ty → unfoldHeadOnce env e = some e' →
      SemTyped env ev ctx e' ty ∧ ∀ ρ, CtxSatT ev ctx ρ → evalT ev e ρ = evalT ev e' ρ := by
  intro e
  induction e
  case const id =>
    intro e' ty h hu
    simp only [unfoldHeadOnce] at hu
    obtain ⟨_, ⟨d, hget, rfl⟩, heqTy⟩ := semTyped_peel h
    simp only [Env.body, hget] at hu
    have hbody := hWF.bodies id d e' hget hu
    have hcl := hWF.closed id d hget
    have htyV := semTyped_validity hWF hwf h
    refine ⟨.convSem (semTyped_weaken_nil hWF.closed hbody (hcl.2 e' hu) hcl.1) htyV heqTy, fun ρ _ => ?_⟩
    exact (hWF.sat id d hget).2 e' hu ρ
  case app f a ihf _ =>
    intro e' ty h hu
    simp only [unfoldHeadOnce] at hu
    cases huf : unfoldHeadOnce env f with
    | none => simp [huf] at hu
    | some f' =>
      simp only [huf, Option.map_some, Option.some.injEq] at hu; subst hu
      obtain ⟨_, ⟨d, c, hf, ha, rfl⟩, heqTy⟩ := semTyped_peel h
      obtain ⟨hf', heqf⟩ := ihf hf huf
      exact ⟨.convSem (.app hf' ha) (semTyped_validity hWF hwf h) heqTy,
             fun ρ hρ => by simp [evalT, heqf ρ hρ]⟩
  case fst p ihp =>
    intro e' ty h hu
    simp only [unfoldHeadOnce] at hu
    cases hup : unfoldHeadOnce env p with
    | none => simp [hup] at hu
    | some p' =>
      simp only [hup, Option.map_some, Option.some.injEq] at hu; subst hu
      obtain ⟨_, ⟨f, s, hp, rfl⟩, heqTy⟩ := semTyped_peel h
      obtain ⟨hp', heqp⟩ := ihp hp hup
      exact ⟨.convSem (.fst hp') (semTyped_validity hWF hwf h) heqTy,
             fun ρ hρ => by simp [evalT, heqp ρ hρ]⟩
  case snd p ihp =>
    intro e' ty h hu
    simp only [unfoldHeadOnce] at hu
    cases hup : unfoldHeadOnce env p with
    | none => simp [hup] at hu
    | some p' =>
      simp only [hup, Option.map_some, Option.some.injEq] at hu; subst hu
      obtain ⟨_, ⟨f, s, hp, rfl⟩, heqTy⟩ := semTyped_peel h
      obtain ⟨hp', heqp⟩ := ihp hp hup
      refine ⟨.convSem (.snd hp') (semTyped_validity hWF hwf h) (fun ρ hρ => ?_),
              fun ρ hρ => by simp [evalT, heqp ρ hρ]⟩
      rw [evalT_subst, show evalT ev (.fst p') ρ = evalT ev (.fst p) ρ by simp [evalT, heqp ρ hρ],
          ← evalT_subst, heqTy ρ hρ]
  case elimEmpty m s _ ihs =>
    intro e' ty h hu
    simp only [unfoldHeadOnce] at hu
    cases hus : unfoldHeadOnce env s with
    | none => simp [hus] at hu
    | some s' =>
      simp only [hus, Option.map_some, Option.some.injEq] at hu; subst hu
      obtain ⟨_, ⟨ls, lm, hls, hlm, hs, hm, rfl⟩, heqTy⟩ := semTyped_peel h
      obtain ⟨hs', heqs⟩ := ihs hs hus
      refine ⟨.convSem (.elimEmpty hls hlm hs' hm) (semTyped_validity hWF hwf h) (fun ρ hρ => ?_),
              fun _ _ => rfl⟩
      rw [evalT_subst, ← heqs ρ hρ, ← evalT_subst, heqTy ρ hρ]
  case elimSEmpty m s _ ihs =>
    intro e' ty h hu
    simp only [unfoldHeadOnce] at hu
    cases hus : unfoldHeadOnce env s with
    | none => simp [hus] at hu
    | some s' =>
      simp only [hus, Option.map_some, Option.some.injEq] at hu; subst hu
      obtain ⟨_, ⟨ls, lm, hls, hlm, hs, hm, rfl⟩, heqTy⟩ := semTyped_peel h
      obtain ⟨hs', heqs⟩ := ihs hs hus
      refine ⟨.convSem (.elimSEmpty hls hlm hs' hm) (semTyped_validity hWF hwf h) (fun ρ hρ => ?_),
              fun _ _ => rfl⟩
      rw [evalT_subst, ← heqs ρ hρ, ← evalT_subst, heqTy ρ hρ]
  case case m cl cr s _ _ _ ihs =>
    intro e' ty h hu
    simp only [unfoldHeadOnce] at hu
    cases hus : unfoldHeadOnce env s with
    | none => simp [hus] at hu
    | some s' =>
      simp only [hus, Option.map_some, Option.some.injEq] at hu; subst hu
      obtain ⟨_, ⟨lTy, rTy, lm, hlm, hs, hm, hcl, hcr, rfl⟩, heqTy⟩ := semTyped_peel h
      obtain ⟨hs', heqs⟩ := ihs hs hus
      refine ⟨.convSem (.case hlm hs' hm hcl hcr) (semTyped_validity hWF hwf h) (fun ρ hρ => ?_),
              fun ρ hρ => by simp [evalT, heqs ρ hρ]⟩
      rw [evalT_subst, ← heqs ρ hρ, ← evalT_subst, heqTy ρ hρ]
  case elimNat m b st s _ _ _ ihs =>
    intro e' ty h hu
    simp only [unfoldHeadOnce] at hu
    cases hus : unfoldHeadOnce env s with
    | none => simp [hus] at hu
    | some s' =>
      simp only [hus, Option.map_some, Option.some.injEq] at hu; subst hu
      obtain ⟨_, ⟨lm, hlm, hm, hb, hst, hs, rfl⟩, heqTy⟩ := semTyped_peel h
      obtain ⟨hs', heqs⟩ := ihs hs hus
      refine ⟨.convSem (.elimNat hlm hm hb hst hs') (semTyped_validity hWF hwf h) (fun ρ hρ => ?_),
              fun ρ hρ => by simp [evalT, heqs ρ hρ]⟩
      rw [evalT_subst, ← heqs ρ hρ, ← evalT_subst, heqTy ρ hρ]
  case j m b s _ _ ihs =>
    intro e' ty h hu
    simp only [unfoldHeadOnce] at hu
    cases hus : unfoldHeadOnce env s with
    | none => simp [hus] at hu
    | some s' =>
      simp only [hus, Option.map_some, Option.some.injEq] at hu; subst hu
      obtain ⟨_, ⟨aTy, lhs, rhs, lm, hlm, hs, hm, hb, rfl⟩, heqTy⟩ := semTyped_peel h
      obtain ⟨hs', heqs⟩ := ihs hs hus
      refine ⟨.convSem (.j hlm hs' hm hb) (semTyped_validity hWF hwf h) (fun ρ hρ => ?_),
              fun _ _ => rfl⟩
      rw [evalT_subst2, ← heqs ρ hρ, ← evalT_subst2, heqTy ρ hρ]
  case elimSquash m c s _ _ ihs =>
    intro e' ty h hu
    simp only [unfoldHeadOnce] at hu
    cases hus : unfoldHeadOnce env s with
    | none => simp [hus] at hu
    | some s' =>
      simp only [hus, Option.map_some, Option.some.injEq] at hu; subst hu
      obtain ⟨_, ⟨srcTy, lm, hlm, hs, hm, hc, rfl⟩, heqTy⟩ := semTyped_peel h
      obtain ⟨hs', heqs⟩ := ihs hs hus
      refine ⟨.convSem (.elimSquash hlm hs' hm hc) (semTyped_validity hWF hwf h) (fun ρ hρ => ?_),
              fun _ _ => rfl⟩
      rw [← heqTy ρ hρ]; simp only [evalT]; congr 1; rw [evalT_subst, evalT_subst, heqs ρ hρ]
  case unsquashEmpty s ihs =>
    intro e' ty h hu
    simp only [unfoldHeadOnce] at hu
    cases hus : unfoldHeadOnce env s with
    | none => simp [hus] at hu
    | some s' =>
      simp only [hus, Option.map_some, Option.some.injEq] at hu; subst hu
      obtain ⟨_, ⟨lv, hlv, hs, rfl⟩, heqTy⟩ := semTyped_peel h
      obtain ⟨hs', _⟩ := ihs hs hus
      exact ⟨.convSem (.unsquashEmpty hlv hs') (semTyped_validity hWF hwf h) heqTy, fun _ _ => rfl⟩
  case elimW m st s _ _ ihs =>
    intro e' ty h hu
    simp only [unfoldHeadOnce] at hu
    cases hus : unfoldHeadOnce env s with
    | none => simp [hus] at hu
    | some s' =>
      simp only [hus, Option.map_some, Option.some.injEq] at hu; subst hu
      obtain ⟨_, ⟨sh, pos, lm, hlm, hs, hm, hst, rfl⟩, heqTy⟩ := semTyped_peel h
      obtain ⟨hs', heqs⟩ := ihs hs hus
      refine ⟨.convSem (.elimW hlm hs' hm hst) (semTyped_validity hWF hwf h) (fun ρ hρ => ?_),
              fun ρ hρ => by simp [evalT, heqs ρ hρ]⟩
      rw [evalT_subst, ← heqs ρ hρ, ← evalT_subst, heqTy ρ hρ]
  case elimWf m st s _ _ ihs =>
    intro e' ty h hu
    simp only [unfoldHeadOnce] at hu
    cases hus : unfoldHeadOnce env s with
    | none => simp [hus] at hu
    | some s' =>
      simp only [hus, Option.map_some, Option.some.injEq] at hu; subst hu
      obtain ⟨_, ⟨l, sh, ar, lm, hl, hlm, har, hs, hm, hst, rfl⟩, heqTy⟩ := semTyped_peel h
      obtain ⟨hs', heqs⟩ := ihs hs hus
      refine ⟨.convSem (.elimWf hl hlm har hs' hm hst) (semTyped_validity hWF hwf h) (fun ρ hρ => ?_),
              fun ρ hρ => by simp [evalT, heqs ρ hρ]⟩
      rw [evalT_subst, ← heqs ρ hρ, ← evalT_subst, heqTy ρ hρ]
  all_goals (intro _ _ _ hu; simp [unfoldHeadOnce] at hu)

/-- `unfoldHeadOnce` preserves `SemIsType` and `evalT`. -/
theorem semIsType_unfoldHeadOnce {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    {ctx : Ctx} (hwf : SemCtxWF env ev ctx) {ty ty' : Expr}
    (h : SemIsType env ev ctx ty) (hu : unfoldHeadOnce env ty = some ty') :
    SemIsType env ev ctx ty' ∧ ∀ ρ, CtxSatT ev ctx ρ → evalT ev ty ρ = evalT ev ty' ρ := by
  cases h with
  | ofSort hl ht =>
    obtain ⟨ht', heq⟩ := semTyped_unfoldHeadOnce hWF hwf ht hu
    exact ⟨.ofSort hl ht', heq⟩
  | topSort => simp [unfoldHeadOnce] at hu
  | topPi _ _ _ => simp [unfoldHeadOnce] at hu

-- ============================================================================
-- Section 4: Executable `Check.lean` Soundness & End-to-End Consistency
-- ============================================================================

/-- Well-formedness of an expression as either a `SemIsType` or a `SemTyped` term. -/
def SemWFExpr (env : Env) (ev : EnvVal) (ctx : Ctx) (e : Expr) : Prop :=
  SemIsType env ev ctx e ∨ ∃ ty, SemTyped env ev ctx e ty

private theorem semWFExpr_whnf {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    {ctx : Ctx} (hwf : SemCtxWF env ev ctx) {e e' : Expr}
    (h : SemWFExpr env ev ctx e) (ud : Bool) {fuel : Nat} {rem : { r : Nat // r ≤ fuel }}
    (hw : whnf env e ud fuel = .ok (e', rem)) :
    (SemIsType env ev ctx e → SemIsType env ev ctx e') ∧
    (∀ ty, SemTyped env ev ctx e ty → SemTyped env ev ctx e' ty) ∧
    (∀ ρ, CtxSatT ev ctx ρ → evalT ev e ρ = evalT ev e' ρ) := by
  refine ⟨fun ht => (semIsType_whnf hWF hwf ht ud hw).1,
          fun ty ht => (semTyped_whnf hWF fuel hwf ht ud hw).1, ?_⟩
  rcases h with ht | ⟨ty, ht⟩
  · exact (semIsType_whnf hWF hwf ht ud hw).2
  · exact (semTyped_whnf hWF fuel hwf ht ud hw).2

private theorem semWFExpr_unfoldHeadOnce {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    {ctx : Ctx} (hwf : SemCtxWF env ev ctx) {e e' : Expr}
    (h : SemWFExpr env ev ctx e) (hu : unfoldHeadOnce env e = some e') :
    (SemIsType env ev ctx e → SemIsType env ev ctx e') ∧
    (∀ ty, SemTyped env ev ctx e ty → SemTyped env ev ctx e' ty) ∧
    (∀ ρ, CtxSatT ev ctx ρ → evalT ev e ρ = evalT ev e' ρ) := by
  refine ⟨fun ht => (semIsType_unfoldHeadOnce hWF hwf ht hu).1,
          fun ty ht => (semTyped_unfoldHeadOnce hWF hwf ht hu).1, ?_⟩
  rcases h with ht | ⟨ty, ht⟩
  · exact (semIsType_unfoldHeadOnce hWF hwf ht hu).2
  · exact (semTyped_unfoldHeadOnce hWF hwf ht hu).2

private theorem semWFExpr_of_isType {env : Env} {ev : EnvVal} {ctx : Ctx} {e : Expr}
    (h : SemIsType env ev ctx e) : SemWFExpr env ev ctx e := Or.inl h

private theorem semWFExpr_of_typed {env : Env} {ev : EnvVal} {ctx : Ctx} {e ty : Expr}
    (h : SemTyped env ev ctx e ty) : SemWFExpr env ev ctx e := Or.inr ⟨ty, h⟩

private theorem semWFExpr_to_typed {env : Env} {ev : EnvVal} {ctx : Ctx} {e : Expr}
    (h : SemWFExpr env ev ctx e) (hns : e ≠ .sort 3) (hnp : ∀ d c, e ≠ .pi d c) :
    ∃ ty, SemTyped env ev ctx e ty := by
  rcases h with ht | hterm
  · cases ht with
    | ofSort _ h' => exact ⟨_, h'⟩
    | topSort => exact absurd rfl hns
    | topPi _ _ _ => exact absurd rfl (hnp _ _)
  · exact hterm

private theorem semIsType_of_head {env : Env} {ev : EnvVal} {ctx : Ctx} {e : Expr}
    (hHead : isSmallTypeHead e = true) (h : SemIsType env ev ctx e) :
    ∃ l, l ≤ 3 ∧ SemTyped env ev ctx e (.sort l) := by
  cases h with
  | ofSort hl ht => exact ⟨_, hl, ht⟩
  | topSort => simp [isSmallTypeHead] at hHead
  | topPi _ _ _ => simp [isSmallTypeHead] at hHead

private theorem piSet_eta {A : ZFSet.{4}} {B : ZFSet.{4} → ZFSet.{4}} {f : ZFSet.{4}}
    (hf : f ∈' piSet A B) : f = lamSet A (fun x => appSet f x) := by
  rcases mem_piSet.mp hf with ⟨g, _, rfl⟩
  exact lamSet_congr rfl (fun x hx => (appSet_lamSet hx).symm)

private theorem sigmaSet_eta {A : ZFSet.{4}} {B : ZFSet.{4} → ZFSet.{4}} {p : ZFSet.{4}}
    (hp : p ∈' sigmaSet A B) : p = pairSet (fstSet p) (sndSet p) := by
  rcases mem_sigmaSet.mp hp with ⟨a, _, b, _, rfl⟩
  rw [fstSet_pairSet, sndSet_pairSet]

/-- Combined soundness statement at a fixed `fuel` for all 10 mutual functions in `CoreKernel.Check`. -/
def SemSoundAt (env : Env) (ev : EnvVal) (fuel : Nat) : Prop :=
  -- 1. isDefEqTy
  (∀ ctx a b (rem : { r : Nat // r ≤ fuel }),
    SemCtxWF env ev ctx → SemIsType env ev ctx a → SemIsType env ev ctx b →
    isDefEqTy env ctx a b fuel = .ok (true, rem) →
    ∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev b ρ) ∧
  -- 2. isDefEq
  (∀ ctx a b ty (rem : { r : Nat // r ≤ fuel }),
    SemCtxWF env ev ctx → SemTyped env ev ctx a ty → SemTyped env ev ctx b ty →
    isDefEq env ctx a b ty fuel = .ok (true, rem) →
    ∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev b ρ) ∧
  -- 3. tryMeetBeforeEta
  (∀ ctx a b ty res (rem : { r : Nat // r ≤ fuel }),
    SemCtxWF env ev ctx → SemTyped env ev ctx a ty → SemTyped env ev ctx b ty →
    tryMeetBeforeEta env ctx a b fuel = .ok (res, rem) →
    match res with
    | none => ∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev b ρ
    | some (a', b') =>
        SemTyped env ev ctx a' ty ∧ SemTyped env ev ctx b' ty ∧
        (∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev a' ρ) ∧
        (∀ ρ, CtxSatT ev ctx ρ → evalT ev b ρ = evalT ev b' ρ)) ∧
  -- 4. tryMeetLoop
  (∀ ctx a b ty res (rem : { r : Nat // r ≤ fuel }),
    SemCtxWF env ev ctx → SemTyped env ev ctx a ty → SemTyped env ev ctx b ty →
    tryMeetLoop env ctx a b fuel = .ok (res, rem) →
    match res with
    | none => ∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev b ρ
    | some (a', b') =>
        SemTyped env ev ctx a' ty ∧ SemTyped env ev ctx b' ty ∧
        (∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev a' ρ) ∧
        (∀ ρ, CtxSatT ev ctx ρ → evalT ev b ρ = evalT ev b' ρ)) ∧
  -- 5. reduceForEq
  (∀ ctx a b res (rem : { r : Nat // r ≤ fuel }),
    SemCtxWF env ev ctx → SemWFExpr env ev ctx a → SemWFExpr env ev ctx b →
    reduceForEq env ctx a b fuel = .ok (res, rem) →
    match res with
    | none => ∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev b ρ
    | some (a', b') =>
        (SemIsType env ev ctx a → SemIsType env ev ctx a') ∧
        (SemIsType env ev ctx b → SemIsType env ev ctx b') ∧
        (∀ ty, SemTyped env ev ctx a ty → SemTyped env ev ctx a' ty) ∧
        (∀ ty, SemTyped env ev ctx b ty → SemTyped env ev ctx b' ty) ∧
        (∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev a' ρ) ∧
        (∀ ρ, CtxSatT ev ctx ρ → evalT ev b ρ = evalT ev b' ρ)) ∧
  -- 6. reduceLoop
  (∀ ctx a b res (rem : { r : Nat // r ≤ fuel }),
    SemCtxWF env ev ctx → SemWFExpr env ev ctx a → SemWFExpr env ev ctx b →
    reduceLoop env ctx a b fuel = .ok (res, rem) →
    match res with
    | none => ∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev b ρ
    | some (a', b') =>
        (SemIsType env ev ctx a → SemIsType env ev ctx a') ∧
        (SemIsType env ev ctx b → SemIsType env ev ctx b') ∧
        (∀ ty, SemTyped env ev ctx a ty → SemTyped env ev ctx a' ty) ∧
        (∀ ty, SemTyped env ev ctx b ty → SemTyped env ev ctx b' ty) ∧
        (∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev a' ρ) ∧
        (∀ ρ, CtxSatT ev ctx ρ → evalT ev b ρ = evalT ev b' ρ)) ∧
  -- 7. eqNeutral
  (∀ ctx a b ty (rem : { r : Nat // r ≤ fuel }),
    SemCtxWF env ev ctx → SemWFExpr env ev ctx a → SemWFExpr env ev ctx b →
    eqNeutral env ctx a b fuel = .ok (some ty, rem) →
    SemTyped env ev ctx a ty ∧ SemTyped env ev ctx b ty ∧
    ∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev b ρ) ∧
  -- 8. inferSort
  (∀ ctx e l (rem : { r : Nat // r ≤ fuel }),
    SemCtxWF env ev ctx → exprLevelsWithin 3 e = true →
    inferSort env ctx e fuel = .ok (l, rem) →
    l ≤ 3 ∧ SemTyped env ev ctx e (.sort l)) ∧
  -- 9. check
  (∀ ctx e expected (rem : { r : Nat // r ≤ fuel }),
    SemCtxWF env ev ctx → SemIsType env ev ctx expected → exprLevelsWithin 3 e = true →
    check env ctx e expected fuel = .ok ((), rem) →
    SemTyped env ev ctx e expected) ∧
  -- 10. infer
  (∀ ctx e ty (rem : { r : Nat // r ≤ fuel }),
    SemCtxWF env ev ctx → exprLevelsWithin 3 e = true →
    infer env ctx e fuel = .ok (ty, rem) →
    SemTyped env ev ctx e ty)

-- ---- Step 1: `isDefEqTy` ----

private theorem step_isDefEqTy {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    (fuel' : Nat) (ih : ∀ m, m < fuel' + 1 → SemSoundAt env ev m) :
    ∀ ctx a b (rem : { r : Nat // r ≤ fuel' + 1 }),
      SemCtxWF env ev ctx → SemIsType env ev ctx a → SemIsType env ev ctx b →
      isDefEqTy env ctx a b (fuel' + 1) = .ok (true, rem) →
      ∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev b ρ := by
  intro ctx a b rem hwf ha hb hcall
  unfold isDefEqTy at hcall
  by_cases hsl : sameExpr a b = true
  · intro ρ _; rw [sameExpr_eq hsl]
  · have hslf : sameExpr a b = false := Bool.eq_false_iff.mpr hsl
    simp only [hslf, Bool.false_eq_true, ↓reduceIte] at hcall
    cases hred : reduceForEq env ctx a b fuel' with
    | error err => rw [hred] at hcall; cases hcall
    | ok p =>
      rcases p with ⟨red, ⟨r1, hr1⟩⟩
      rw [hred] at hcall; dsimp only at hcall
      have hredS := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.1 ctx a b red ⟨r1, hr1⟩ hwf
        (semWFExpr_of_isType ha) (semWFExpr_of_isType hb) hred
      cases red with
      | none => exact hredS
      | some ab =>
        rcases ab with ⟨a', b'⟩
        obtain ⟨ha'f, hb'f, ha't, hb't, haeq, hbeq⟩ := hredS
        have ha' := ha'f ha
        have hb' := hb'f hb
        clear ha'f hb'f ha't hb't
        obtain ⟨rem1, h1⟩ := liftRes_inv hcall
        dsimp only at h1
        have hEqOf : (∀ ρ, CtxSatT ev ctx ρ → evalT ev a' ρ = evalT ev b' ρ) →
            ∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev b ρ :=
          fun h ρ hρ => (haeq ρ hρ).trans ((h ρ hρ).trans (hbeq ρ hρ).symm)
        apply hEqOf
        -- Fall-back helper for `eqNeutral`
        have hNeu : ∀ (rem0 : { r : Nat // r ≤ r1 }),
            (match eqNeutral env ctx a' b' r1 with
             | Except.error err => Except.error err
             | Except.ok (ne, ⟨r2, _⟩) => liftRes (okFuel ne.isSome r2 (by omega)) (by omega)) =
            .ok (true, rem0) →
            ∀ ρ, CtxSatT ev ctx ρ → evalT ev a' ρ = evalT ev b' ρ := by
          intro rem0 hne
          cases heq : eqNeutral env ctx a' b' r1 with
          | error err => rw [heq] at hne; cases hne
          | ok q =>
            rcases q with ⟨ne, ⟨r2, hr2⟩⟩
            rw [heq] at hne; dsimp only at hne
            obtain ⟨_, hok⟩ := liftRes_inv hne
            have hsome := okFuel_inv hok
            cases ne with
            | none => cases hsome
            | some ty =>
              exact ((ih r1 (by omega)).2.2.2.2.2.2.1 ctx a' b' ty ⟨r2, hr2⟩ hwf
                (semWFExpr_of_isType ha') (semWFExpr_of_isType hb') heq).2.2
        split at h1
        · rename_i l1 l2
          have hl : l1 = l2 := beq_iff_eq.mp (okFuel_inv h1)
          subst hl; exact fun _ _ => rfl
        · exact fun _ _ => rfl
        · rename_i l1 l2
          have hl : l1 = l2 := beq_iff_eq.mp (okFuel_inv h1)
          subst hl; exact fun _ _ => rfl
        · rename_i l1 l2
          have hl : l1 = l2 := beq_iff_eq.mp (okFuel_inv h1)
          subst hl; exact fun _ _ => rfl
        · rename_i l1 l2
          have hl : l1 = l2 := beq_iff_eq.mp (okFuel_inv h1)
          subst hl; exact fun _ _ => rfl
        · -- Pi
          rename_i d1 c1 d2 c2
          obtain ⟨⟨l1, hl1, hd1⟩, hc1⟩ := semIsType_pi_inv ha'
          obtain ⟨⟨l2, hl2, hd2⟩, hc2⟩ := semIsType_pi_inv hb'
          cases hd : isDefEqTy env ctx d1 d2 r1 with
          | error err => rw [hd] at h1; cases h1
          | ok q =>
            rcases q with ⟨eqD, ⟨r2, hr2⟩⟩
            rw [hd] at h1; dsimp only at h1
            obtain ⟨rem2, h2⟩ := liftRes_inv h1
            cases eqD with
            | false => simp only [Bool.not_false, ↓reduceIte] at h2; cases okFuel_inv h2
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
              have hdEq := (ih r1 (by omega)).1 ctx d1 d2 ⟨r2, hr2⟩ hwf (.ofSort hl1 hd1) (.ofSort hl2 hd2) hd
              have hc2' := semIsType_ctx_push_conv hWF.closed hc2 (.ofSort hl2 hd2) hdEq
              have hcEq := (ih r2 (by omega)).1 (ctx.push d1) c1 c2 rem2
                (semCtxWF_push hWF.closed hwf hl1 hd1) hc1 hc2' h2
              intro ρ hρ; simp only [evalT]
              exact cPi_congr (hdEq ρ hρ) (fun x hx => hcEq _ (CtxSatT_push hρ hx))
        · -- Sigma
          rename_i d1 c1 d2 c2
          obtain ⟨⟨l1, hl1, hd1⟩, ⟨lc1, hlc1, hc1⟩⟩ := semIsType_sigma_inv ha'
          obtain ⟨⟨l2, hl2, hd2⟩, ⟨lc2, hlc2, hc2⟩⟩ := semIsType_sigma_inv hb'
          cases hd : isDefEqTy env ctx d1 d2 r1 with
          | error err => rw [hd] at h1; cases h1
          | ok q =>
            rcases q with ⟨eqD, ⟨r2, hr2⟩⟩
            rw [hd] at h1; dsimp only at h1
            obtain ⟨rem2, h2⟩ := liftRes_inv h1
            cases eqD with
            | false => simp only [Bool.not_false, ↓reduceIte] at h2; cases okFuel_inv h2
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
              have hdEq := (ih r1 (by omega)).1 ctx d1 d2 ⟨r2, hr2⟩ hwf (.ofSort hl1 hd1) (.ofSort hl2 hd2) hd
              have hc2' := semIsType_ctx_push_conv hWF.closed (.ofSort hlc2 hc2) (.ofSort hl2 hd2) hdEq
              have hcEq := (ih r2 (by omega)).1 (ctx.push d1) c1 c2 rem2
                (semCtxWF_push hWF.closed hwf hl1 hd1) (.ofSort hlc1 hc1) hc2' h2
              intro ρ hρ; simp only [evalT]
              exact cSigma_congr (hdEq ρ hρ) (fun x hx => hcEq _ (CtxSatT_push hρ hx))
        · -- W
          rename_i d1 c1 d2 c2
          obtain ⟨⟨l1, hl1, hd1⟩, ⟨lc1, hlc1, hc1⟩⟩ := semIsType_w_inv ha'
          obtain ⟨⟨l2, hl2, hd2⟩, ⟨lc2, hlc2, hc2⟩⟩ := semIsType_w_inv hb'
          cases hd : isDefEqTy env ctx d1 d2 r1 with
          | error err => rw [hd] at h1; cases h1
          | ok q =>
            rcases q with ⟨eqD, ⟨r2, hr2⟩⟩
            rw [hd] at h1; dsimp only at h1
            obtain ⟨rem2, h2⟩ := liftRes_inv h1
            cases eqD with
            | false => simp only [Bool.not_false, ↓reduceIte] at h2; cases okFuel_inv h2
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
              have hdEq := (ih r1 (by omega)).1 ctx d1 d2 ⟨r2, hr2⟩ hwf (.ofSort hl1 hd1) (.ofSort hl2 hd2) hd
              have hc2' := semIsType_ctx_push_conv hWF.closed (.ofSort hlc2 hc2) (.ofSort hl2 hd2) hdEq
              have hcEq := (ih r2 (by omega)).1 (ctx.push d1) c1 c2 rem2
                (semCtxWF_push hWF.closed hwf hl1 hd1) (.ofSort hlc1 hc1) hc2' h2
              intro ρ hρ; simp only [evalT]
              exact cW_congr (hdEq ρ hρ) (fun x hx => hcEq _ (CtxSatT_push hρ hx))
        · -- Sum
          rename_i a1 b1 a2 b2
          obtain ⟨⟨la1, hla1, ha1⟩, ⟨lb1, hlb1, hb1⟩⟩ := semIsType_sum_inv ha'
          obtain ⟨⟨la2, hla2, ha2⟩, ⟨lb2, hlb2, hb2⟩⟩ := semIsType_sum_inv hb'
          cases hA : isDefEqTy env ctx a1 a2 r1 with
          | error err => rw [hA] at h1; cases h1
          | ok q =>
            rcases q with ⟨eqA, ⟨r2, hr2⟩⟩
            rw [hA] at h1; dsimp only at h1
            obtain ⟨rem2, h2⟩ := liftRes_inv h1
            cases eqA with
            | false => simp only [Bool.not_false, ↓reduceIte] at h2; cases okFuel_inv h2
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
              have hAEq := (ih r1 (by omega)).1 ctx a1 a2 ⟨r2, hr2⟩ hwf (.ofSort hla1 ha1) (.ofSort hla2 ha2) hA
              have hBEq := (ih r2 (by omega)).1 ctx b1 b2 rem2 hwf (.ofSort hlb1 hb1) (.ofSort hlb2 hb2) h2
              intro ρ hρ; simp only [evalT, hAEq ρ hρ, hBEq ρ hρ]
        · -- Id
          rename_i t1 l1 x1 t2 l2 x2
          obtain ⟨lt1, hlt1, ht1, hl1, hx1⟩ := semIsType_id_inv ha'
          obtain ⟨lt2, hlt2, ht2, hl2, hx2⟩ := semIsType_id_inv hb'
          cases hT : isDefEqTy env ctx t1 t2 r1 with
          | error err => rw [hT] at h1; cases h1
          | ok q1 =>
            rcases q1 with ⟨eqT, ⟨r2, hr2⟩⟩
            rw [hT] at h1; dsimp only at h1
            obtain ⟨rem2, h2⟩ := liftRes_inv h1
            cases eqT with
            | false => simp only [Bool.not_false, ↓reduceIte] at h2; cases okFuel_inv h2
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
              have hTEq := (ih r1 (by omega)).1 ctx t1 t2 ⟨r2, hr2⟩ hwf (.ofSort hlt1 ht1) (.ofSort hlt2 ht2) hT
              have hl2' : SemTyped env ev ctx l2 t1 := .convSem hl2 (.ofSort hlt1 ht1) (fun ρ hρ => (hTEq ρ hρ).symm)
              have hx2' : SemTyped env ev ctx x2 t1 := .convSem hx2 (.ofSort hlt1 ht1) (fun ρ hρ => (hTEq ρ hρ).symm)
              cases hL : isDefEq env ctx l1 l2 t1 r2 with
              | error err => rw [hL] at h2; cases h2
              | ok q2 =>
                rcases q2 with ⟨eqL, ⟨r3, hr3⟩⟩
                rw [hL] at h2; dsimp only at h2
                obtain ⟨rem3, h3⟩ := liftRes_inv h2
                cases eqL with
                | false => simp only [Bool.not_false, ↓reduceIte] at h3; cases okFuel_inv h3
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
                  have hLEq := (ih r2 (by omega)).2.1 ctx l1 l2 t1 ⟨r3, hr3⟩ hwf hl1 hl2' hL
                  have hXEq := (ih r3 (by omega)).2.1 ctx x1 x2 t1 rem3 hwf hx1 hx2' h3
                  intro ρ hρ; simp only [evalT, hTEq ρ hρ, hLEq ρ hρ, hXEq ρ hρ]
        · -- SEq
          rename_i t1 l1 x1 t2 l2 x2
          obtain ⟨lt1, hlt1, ht1, hl1, hx1⟩ := semIsType_sEq_inv ha'
          obtain ⟨lt2, hlt2, ht2, hl2, hx2⟩ := semIsType_sEq_inv hb'
          cases hT : isDefEqTy env ctx t1 t2 r1 with
          | error err => rw [hT] at h1; cases h1
          | ok q1 =>
            rcases q1 with ⟨eqT, ⟨r2, hr2⟩⟩
            rw [hT] at h1; dsimp only at h1
            obtain ⟨rem2, h2⟩ := liftRes_inv h1
            cases eqT with
            | false => simp only [Bool.not_false, ↓reduceIte] at h2; cases okFuel_inv h2
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
              have hTEq := (ih r1 (by omega)).1 ctx t1 t2 ⟨r2, hr2⟩ hwf (.ofSort hlt1 ht1) (.ofSort hlt2 ht2) hT
              have hl2' : SemTyped env ev ctx l2 t1 := .convSem hl2 (.ofSort hlt1 ht1) (fun ρ hρ => (hTEq ρ hρ).symm)
              have hx2' : SemTyped env ev ctx x2 t1 := .convSem hx2 (.ofSort hlt1 ht1) (fun ρ hρ => (hTEq ρ hρ).symm)
              cases hL : isDefEq env ctx l1 l2 t1 r2 with
              | error err => rw [hL] at h2; cases h2
              | ok q2 =>
                rcases q2 with ⟨eqL, ⟨r3, hr3⟩⟩
                rw [hL] at h2; dsimp only at h2
                obtain ⟨rem3, h3⟩ := liftRes_inv h2
                cases eqL with
                | false => simp only [Bool.not_false, ↓reduceIte] at h3; cases okFuel_inv h3
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
                  have hLEq := (ih r2 (by omega)).2.1 ctx l1 l2 t1 ⟨r3, hr3⟩ hwf hl1 hl2' hL
                  have hXEq := (ih r3 (by omega)).2.1 ctx x1 x2 t1 rem3 hwf hx1 hx2' h3
                  intro ρ hρ; simp only [evalT, hTEq ρ hρ, hLEq ρ hρ, hXEq ρ hρ]
        · -- Squash
          rename_i t1 t2
          obtain ⟨l1, hl1, ht1⟩ := semIsType_squash_inv ha'
          obtain ⟨l2, hl2, ht2⟩ := semIsType_squash_inv hb'
          have hTEq := (ih r1 (by omega)).1 ctx t1 t2 rem1 hwf (.ofSort hl1 ht1) (.ofSort hl2 ht2) h1
          intro ρ hρ; simp only [evalT, hTEq ρ hρ]
        · -- Wf
          rename_i l1 s1 n1 l2 s2 n2
          obtain ⟨hl1, hs1, hn1⟩ := semIsType_wf_inv ha'
          obtain ⟨hl2, hs2, hn2⟩ := semIsType_wf_inv hb'
          by_cases hne : (l1 != l2) = true
          · simp only [hne, ↓reduceIte] at h1; cases okFuel_inv h1
          · have hnef : (l1 != l2) = false := Bool.eq_false_iff.mpr hne
            simp only [hnef, Bool.false_eq_true, ↓reduceIte] at h1
            have hleq : l1 = l2 := Classical.byContradiction fun h => hne (bne_iff_ne.mpr h)
            subst hleq
            cases hS : isDefEqTy env ctx s1 s2 r1 with
            | error err => rw [hS] at h1; cases h1
            | ok q1 =>
              rcases q1 with ⟨eqS, ⟨r2, hr2⟩⟩
              rw [hS] at h1; dsimp only at h1
              obtain ⟨rem2, h2⟩ := liftRes_inv h1
              cases eqS with
              | false => simp only [Bool.not_false, ↓reduceIte] at h2; cases okFuel_inv h2
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
                have hSEq := (ih r1 (by omega)).1 ctx s1 s2 ⟨r2, hr2⟩ hwf
                  (.ofSort (le2_to_le3 hl1) hs1) (.ofSort (le2_to_le3 hl2) hs2) hS
                have hn2' := semTyped_ctx_push_conv hWF.closed hn2 (.ofSort (le2_to_le3 hl2) hs2) hSEq
                have hNEq := (ih r2 (by omega)).2.1 (ctx.push s1) n1 n2 .nat rem2
                  (semCtxWF_push hWF.closed hwf (le2_to_le3 hl1) hs1) hn1 hn2' h2
                intro ρ hρ; simp only [evalT]
                exact cWf_congr (hSEq ρ hρ) (fun x hx => hNEq _ (CtxSatT_push hρ hx))
        · exact hNeu rem1 h1

-- ---- Step 2: `isDefEq` ----

private theorem mkVec_evalT_congr {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    {ctx : Ctx} {l0 l : Level} {sh0 ar0 a0 sh ar a : Expr}
    (ha0 : SemTyped env ev ctx a0 sh0)
    (harA : SemTyped env ev ctx (subst ar a) .nat)
    (heq0 : ∀ ρ, CtxSatT ev ctx ρ → evalT ev (.wf l0 sh0 ar0) ρ = evalT ev (.wf l sh ar) ρ)
    (ha0eq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev a0 ρ = evalT ev a ρ) :
    ∀ ρ, CtxSatT ev ctx ρ →
      evalT ev (mkVec l0 (.wf l0 sh0 ar0) (subst ar0 a0)) ρ =
      evalT ev (mkVec l (.wf l sh ar) (subst ar a)) ρ := by
  intro ρ hρ
  have hl0 := (cWf_inj (by simpa [evalT] using heq0 ρ hρ)).1
  have har0_eq : evalT ev (subst ar0 a0) ρ = evalT ev (subst ar a) ρ := by
    rw [evalT_subst, evalT_subst]
    exact ((cWf_inj (by simpa [evalT] using heq0 ρ hρ)).2.2 _ (semTyped_evalT hWF.sat ha0 hρ)).trans
      (by rw [ha0eq ρ hρ])
  have hnat := semTyped_evalT hWF.sat harA hρ
  simp only [evalT, El_cNat] at hnat
  rcases mem_natSet.mp hnat with ⟨n, hn⟩
  have hn0 : evalT ev (subst ar0 a0) ρ = natOfNat n := har0_eq.trans hn
  simp only [mkVec, evalT, hn, hn0, evalT_lift, dropAt_succ_zero_cons, dropAt_zero, consEnv]
  clear hn hn0 hnat
  induction n with
  | zero => rw [elimNatSet_zero, elimNatSet_zero, hl0]
  | succ k ihk =>
    change elimNatSet _ _ (succSet (natOfNat k)) = elimNatSet _ _ (succSet (natOfNat k))
    rw [elimNatSet_succ, elimNatSet_succ]
    exact cSigma_congr (heq0 ρ hρ) (fun _ _ => ihk)

private theorem step_isDefEq {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    (fuel' : Nat) (ih : ∀ m, m < fuel' + 1 → SemSoundAt env ev m) :
    ∀ ctx a b ty (rem : { r : Nat // r ≤ fuel' + 1 }),
      SemCtxWF env ev ctx → SemTyped env ev ctx a ty → SemTyped env ev ctx b ty →
      isDefEq env ctx a b ty (fuel' + 1) = .ok (true, rem) →
      ∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev b ρ := by
  intro ctx a b ty rem hwf ha hb hcall
  unfold isDefEq at hcall
  by_cases hsl : sameExpr a b = true
  · intro ρ _; rw [sameExpr_eq hsl]
  · have hslf : sameExpr a b = false := Bool.eq_false_iff.mpr hsl
    simp only [hslf, Bool.false_eq_true, ↓reduceIte] at hcall
    cases hwt : whnf env ty true fuel' with
    | error err => rw [hwt] at hcall; cases hcall
    | ok p =>
      rcases p with ⟨tyW, ⟨r1, hr1⟩⟩
      rw [hwt] at hcall; dsimp only at hcall
      obtain ⟨htyW, htyEq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf ha) true hwt
      have haW : SemTyped env ev ctx a tyW := .convSem ha htyW htyEq
      have hbW : SemTyped env ev ctx b tyW := .convSem hb htyW htyEq
      obtain ⟨rem1, h1⟩ := liftRes_inv hcall
      split at h1
      · -- Unit η
        intro ρ hρ
        have ma := semTyped_evalT hWF.sat haW hρ; simp only [evalT, El_cUnit] at ma
        have mb := semTyped_evalT hWF.sat hbW hρ; simp only [evalT, El_cUnit] at mb
        exact (mem_unitSet.mp ma).trans (mem_unitSet.mp mb).symm
      · -- SEq proof irrelevance
        intro ρ hρ
        have ma := semTyped_evalT hWF.sat haW hρ; simp only [evalT, El_cSEq] at ma
        have mb := semTyped_evalT hWF.sat hbW hρ; simp only [evalT, El_cSEq] at mb
        exact (mem_idSet.mp ma).2.trans (mem_idSet.mp mb).2.symm
      · -- SEmpty ex falso
        intro ρ hρ
        have ma := semTyped_evalT hWF.sat haW hρ; simp only [evalT, El_cSEmpty] at ma
        exact absurd ma mem_emptySet
      · -- Squash proof irrelevance
        intro ρ hρ
        have ma := semTyped_evalT hWF.sat haW hρ; simp only [evalT, El_cSquash] at ma
        have mb := semTyped_evalT hWF.sat hbW hρ; simp only [evalT, El_cSquash] at mb
        exact (mem_squashSet.mp ma).2.trans (mem_squashSet.mp mb).2.symm
      · -- Sort: compare as types
        rename_i l
        have hl3 := semIsType_sort_le3 htyW
        exact (ih r1 (by omega)).1 ctx a b rem1 hwf (.ofSort hl3 haW) (.ofSort hl3 hbW) h1
      · -- Pi η
        rename_i dom cod
        obtain ⟨⟨ld, hld, hdom⟩, hcod⟩ := semIsType_pi_inv htyW
        cases hm : tryMeetBeforeEta env ctx a b r1 with
        | error err => rw [hm] at h1; cases h1
        | ok q =>
          rcases q with ⟨m, ⟨r2, hr2⟩⟩
          rw [hm] at h1; dsimp only at h1
          have hmS := (ih r1 (by omega)).2.2.1 ctx a b (.pi dom cod) m ⟨r2, hr2⟩ hwf haW hbW hm
          cases m with
          | none => exact hmS
          | some ab =>
            rcases ab with ⟨a0, b0⟩
            obtain ⟨ha0, hb0, ha0eq, hb0eq⟩ := hmS
            obtain ⟨rem2, h2⟩ := liftRes_inv h1
            dsimp only at h2
            have mkEta : ∀ (t : Expr), SemTyped env ev ctx t (.pi dom cod) →
                let body := match t with | .lam _ body => body | _ => .app (lift t 1 0) (.var 0)
                SemTyped env ev (ctx.push dom) body cod ∧
                ∀ ρ, CtxSatT ev ctx ρ →
                  evalT ev t ρ = lamSet (El (evalT ev dom ρ)) (fun x => evalT ev body (consEnv x ρ)) := by
              intro t ht
              dsimp only
              split
              · rename_i d body
                obtain ⟨_, ⟨l1, cod0, hl1, hd, hbody, rfl⟩, heqPi⟩ := semTyped_peel ht
                have hdeq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev dom ρ = evalT ev d ρ :=
                  fun ρ hρ => ((cPi_inj (by simpa [evalT] using heqPi ρ hρ)).1).symm
                have hbody' := semTyped_ctx_push_conv hWF.closed hbody (.ofSort hl1 hd) hdeq
                refine ⟨.convSem hbody' hcod (fun ρ hρ => ?_), fun ρ hρ => ?_⟩
                · have htail := (ctxLiftRel_push1 ev ctx dom).2 ρ hρ
                  have h0 := hρ 0 (lift dom 1 0) (ctx_lookup_push_zero _ _)
                  rw [evalT_lift] at h0
                  have hcons : consEnv (ρ 0) (dropAt 1 0 ρ) = ρ := by
                    funext i; cases i <;> rfl
                  rw [← hcons]
                  exact (cPi_inj (by simpa [evalT] using heqPi _ htail)).2 (ρ 0)
                    (by rw [← hdeq _ htail]; exact h0)
                · simp only [evalT]; exact lamSet_congr (congrArg El (hdeq ρ hρ).symm) (fun _ _ => rfl)
              · have ht1 : SemTyped env ev (ctx.push dom) (lift t 1 0) (.pi (lift dom 1 0) (lift cod 1 1)) := by
                  have h := semTyped_weaken1 hWF.closed (A := dom) ht
                  have hne : (1 == 0) = false := rfl
                  simpa [lift, hne] using h
                have hv0 : SemTyped env ev (ctx.push dom) (.var 0) (lift dom 1 0) :=
                  .var (ctx_lookup_push_zero ctx dom)
                have happ : SemTyped env ev (ctx.push dom) (.app (lift t 1 0) (.var 0)) cod := by
                  have h := SemTyped.app ht1 hv0
                  rwa [etaCancel_uncond cod] at h
                refine ⟨happ, fun ρ hρ => ?_⟩
                have ht_mem := semTyped_evalT hWF.sat ht hρ
                simp only [evalT, El_cPi] at ht_mem
                rw [piSet_eta ht_mem]
                exact lamSet_congr rfl (fun x _ => by
                  simp [evalT, evalT_lift, dropAt_succ_zero_cons, dropAt_zero, consEnv])
            obtain ⟨hlhsT, hlhsE⟩ := mkEta a0 ha0
            obtain ⟨hrhsT, hrhsE⟩ := mkEta b0 hb0
            have hbodyEq := (ih r2 (by omega)).2.1 (ctx.push dom) _ _ cod rem2
              (semCtxWF_push hWF.closed hwf hld hdom) hlhsT hrhsT h2
            intro ρ hρ
            rw [ha0eq ρ hρ, hb0eq ρ hρ, hlhsE ρ hρ, hrhsE ρ hρ]
            exact lamSet_congr rfl (fun x hx => hbodyEq _ (CtxSatT_push hρ hx))
      · -- Sigma η
        rename_i fstTy sndTy
        obtain ⟨⟨lf, hlf, hfst⟩, ⟨ls, hls, hsnd⟩⟩ := semIsType_sigma_inv htyW
        cases hm : tryMeetBeforeEta env ctx a b r1 with
        | error err => rw [hm] at h1; cases h1
        | ok q =>
          rcases q with ⟨m, ⟨r2, hr2⟩⟩
          rw [hm] at h1; dsimp only at h1
          have hmS := (ih r1 (by omega)).2.2.1 ctx a b (.sigma fstTy sndTy) m ⟨r2, hr2⟩ hwf haW hbW hm
          cases m with
          | none => exact hmS
          | some ab =>
            rcases ab with ⟨a0, b0⟩
            obtain ⟨ha0, hb0, ha0eq, hb0eq⟩ := hmS
            obtain ⟨rem2, h2⟩ := liftRes_inv h1
            dsimp only at h2
            have mkFst : ∀ (t : Expr), SemTyped env ev ctx t (.sigma fstTy sndTy) →
                let ft := match t with | .pair _ _ x _ => x | _ => .fst t
                SemTyped env ev ctx ft fstTy ∧
                ∀ ρ, CtxSatT ev ctx ρ → evalT ev ft ρ = fstSet (evalT ev t ρ) := by
              intro t ht
              dsimp only
              split
              · rename_i aT bT x y
                obtain ⟨_, ⟨_, _, _, _, _, _, hx, _, rfl⟩, heqSig⟩ := semTyped_peel ht
                exact ⟨.convSem hx (.ofSort hlf hfst) (fun ρ hρ => (cSigma_inj (by simpa [evalT] using heqSig ρ hρ)).1),
                       fun ρ _ => by simp [evalT, fstSet_pairSet]⟩
              · exact ⟨.fst ht, fun _ _ => rfl⟩
            have mkSnd : ∀ (t : Expr), SemTyped env ev ctx t (.sigma fstTy sndTy) →
                let ft := match t with | .pair _ _ x _ => x | _ => .fst t
                let st := match t with | .pair _ _ _ y => y | _ => .snd t
                SemTyped env ev ctx st (subst sndTy ft) ∧
                ∀ ρ, CtxSatT ev ctx ρ → evalT ev st ρ = sndSet (evalT ev t ρ) := by
              intro t ht
              dsimp only
              split
              · rename_i aT bT x y
                obtain ⟨_, ⟨_, _, _, _, _, _, hx, hy, rfl⟩, heqSig⟩ := semTyped_peel ht
                have hx' : SemTyped env ev ctx x fstTy :=
                  .convSem hx (.ofSort hlf hfst) (fun ρ hρ => (cSigma_inj (by simpa [evalT] using heqSig ρ hρ)).1)
                have hsndX : SemIsType env ev ctx (subst sndTy x) :=
                  .ofSort hls (by simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hsnd hx')
                refine ⟨.convSem hy hsndX (fun ρ hρ => ?_), fun ρ _ => by simp [evalT, sndSet_pairSet]⟩
                rw [evalT_subst, evalT_subst]
                exact (cSigma_inj (by simpa [evalT] using heqSig ρ hρ)).2 _ (semTyped_evalT hWF.sat hx hρ)
              · exact ⟨.snd ht, fun _ _ => rfl⟩
            obtain ⟨hfaT, hfaE⟩ := mkFst a0 ha0
            obtain ⟨hfbT, hfbE⟩ := mkFst b0 hb0
            obtain ⟨hsaT, hsaE⟩ := mkSnd a0 ha0
            obtain ⟨hsbT, hsbE⟩ := mkSnd b0 hb0
            cases hF : isDefEq env ctx _ _ fstTy r2 with
            | error err => rw [hF] at h2; cases h2
            | ok q2 =>
              rcases q2 with ⟨eqF, ⟨r3, hr3⟩⟩
              rw [hF] at h2; dsimp only at h2
              obtain ⟨rem3, h3⟩ := liftRes_inv h2
              cases eqF with
              | false => simp only [Bool.not_false, ↓reduceIte] at h3; cases okFuel_inv h3
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
                have hFEq := (ih r2 (by omega)).2.1 ctx _ _ fstTy ⟨r3, hr3⟩ hwf hfaT hfbT hF
                have hsndA : SemIsType env ev ctx (subst sndTy _) :=
                  .ofSort hls (by simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hsnd hfaT)
                have hsbT' : SemTyped env ev ctx _ (subst sndTy _) :=
                  .convSem hsbT hsndA (fun ρ hρ => by rw [evalT_subst, evalT_subst, hFEq ρ hρ])
                have hSEq := (ih r3 (by omega)).2.1 ctx _ _ (subst sndTy _) rem3 hwf hsaT hsbT' h3
                intro ρ hρ
                have ma := semTyped_evalT hWF.sat ha0 hρ; simp only [evalT, El_cSigma] at ma
                have mb := semTyped_evalT hWF.sat hb0 hρ; simp only [evalT, El_cSigma] at mb
                rw [ha0eq ρ hρ, hb0eq ρ hρ, sigmaSet_eta ma, sigmaSet_eta mb,
                    ← hfaE ρ hρ, ← hfbE ρ hρ, ← hsaE ρ hρ, ← hsbE ρ hρ, hFEq ρ hρ, hSEq ρ hρ]
      · -- Positive and neutral types
        cases hred : reduceForEq env ctx a b r1 with
        | error err => rw [hred] at h1; cases h1
        | ok q =>
          rcases q with ⟨red, ⟨r2, hr2⟩⟩
          rw [hred] at h1; dsimp only at h1
          have hredS := (ih r1 (by omega)).2.2.2.2.1 ctx a b red ⟨r2, hr2⟩ hwf
            (semWFExpr_of_typed haW) (semWFExpr_of_typed hbW) hred
          cases red with
          | none => exact hredS
          | some ab =>
            rcases ab with ⟨a', b'⟩
            obtain ⟨ha'T, hb'T, ha'f, hb'f, haeq, hbeq⟩ := hredS
            have ha' := ha'f tyW haW
            have hb' := hb'f tyW hbW
            clear ha'T hb'T ha'f hb'f
            obtain ⟨rem2, h2⟩ := liftRes_inv h1
            dsimp only at h2
            have hEqOf : (∀ ρ, CtxSatT ev ctx ρ → evalT ev a' ρ = evalT ev b' ρ) →
                ∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev b ρ :=
              fun h ρ hρ => (haeq ρ hρ).trans ((h ρ hρ).trans (hbeq ρ hρ).symm)
            apply hEqOf
            have hNeu : ∀ (rem0 : { r : Nat // r ≤ r2 }),
                (match eqNeutral env ctx a' b' r2 with
                 | Except.error err => Except.error err
                 | Except.ok (ne, ⟨r3, _⟩) => liftRes (okFuel ne.isSome r3 (by omega)) (by omega)) =
                .ok (true, rem0) →
                ∀ ρ, CtxSatT ev ctx ρ → evalT ev a' ρ = evalT ev b' ρ := by
              intro rem0 hne
              cases heq : eqNeutral env ctx a' b' r2 with
              | error err => rw [heq] at hne; cases hne
              | ok q' =>
                rcases q' with ⟨ne, ⟨r3, hr3⟩⟩
                rw [heq] at hne; dsimp only at hne
                obtain ⟨_, hok⟩ := liftRes_inv hne
                have hsome := okFuel_inv hok
                cases ne with
                | none => cases hsome
                | some ty0 =>
                  exact ((ih r2 (by omega)).2.2.2.2.2.2.1 ctx a' b' ty0 ⟨r3, hr3⟩ hwf
                    (semWFExpr_of_typed ha') (semWFExpr_of_typed hb') heq).2.2
            split at h2
            · -- Nat
              split at h2
              · exact fun _ _ => rfl
              · exact fun _ _ => rfl
              · exact fun _ _ => rfl
              · rename_i x y
                have hxy : x = y := beq_iff_eq.mp (okFuel_inv h2)
                subst hxy; exact fun _ _ => rfl
              · rename_i x y
                obtain ⟨_, ⟨hx, _⟩, _⟩ := semTyped_peel ha'
                obtain ⟨_, ⟨hy, _⟩, _⟩ := semTyped_peel hb'
                have hxy := (ih r2 (by omega)).2.1 ctx x y .nat rem2 hwf hx hy h2
                intro ρ hρ; simp only [evalT, hxy ρ hρ]
              · rename_i n y
                by_cases hn : n > 0
                · simp only [hn, ↓reduceIte] at h2
                  obtain ⟨_, ⟨hy, _⟩, _⟩ := semTyped_peel hb'
                  let pred : Expr := if n == 1 then .zero else .natLit (n - 1)
                  have hpred : SemTyped env ev ctx pred .nat := by
                    dsimp only [pred]
                    split
                    · exact .zero
                    · exact .natLit
                  have hpy := (ih r2 (by omega)).2.1 ctx pred y .nat rem2 hwf hpred hy h2
                  have hnpos : n.toNat > 0 := by
                    have h0t : (0 : UInt64).toNat = 0 := by decide
                    have hlt := UInt64.lt_iff_toNat_lt.mp (show (0 : UInt64) < n from hn)
                    omega
                  intro ρ hρ
                  have hp_eval : evalT ev pred ρ = natOfNat (n.toNat - 1) := by
                    dsimp only [pred]
                    by_cases h1 : (n == 1) = true
                    · have h1' : n = 1 := beq_iff_eq.mp h1; simp [h1', evalT]
                    · have h1f : (n == 1) = false := Bool.eq_false_iff.mpr h1
                      simp only [h1f, Bool.false_eq_true, ↓reduceIte, evalT]; congr 1
                      have h1t : (1 : UInt64).toNat = 1 := by decide
                      rw [UInt64.toNat_sub_of_le n 1 (UInt64.le_iff_toNat_le.mpr (by omega)), h1t]
                  simp only [evalT, ← hpy ρ hρ, hp_eval]
                  change natOfNat n.toNat = natOfNat (n.toNat - 1 + 1); congr 1; omega
                · simp only [hn, ↓reduceIte] at h2; cases okFuel_inv h2
              · rename_i y n
                by_cases hn : n > 0
                · simp only [hn, ↓reduceIte] at h2
                  obtain ⟨_, ⟨hy, _⟩, _⟩ := semTyped_peel ha'
                  let pred : Expr := if n == 1 then .zero else .natLit (n - 1)
                  have hpred : SemTyped env ev ctx pred .nat := by
                    dsimp only [pred]
                    split
                    · exact .zero
                    · exact .natLit
                  have hpy := (ih r2 (by omega)).2.1 ctx pred y .nat rem2 hwf hpred hy h2
                  have hnpos : n.toNat > 0 := by
                    have h0t : (0 : UInt64).toNat = 0 := by decide
                    have hlt := UInt64.lt_iff_toNat_lt.mp (show (0 : UInt64) < n from hn)
                    omega
                  intro ρ hρ
                  have hp_eval : evalT ev pred ρ = natOfNat (n.toNat - 1) := by
                    dsimp only [pred]
                    by_cases h1 : (n == 1) = true
                    · have h1' : n = 1 := beq_iff_eq.mp h1; simp [h1', evalT]
                    · have h1f : (n == 1) = false := Bool.eq_false_iff.mpr h1
                      simp only [h1f, Bool.false_eq_true, ↓reduceIte, evalT]; congr 1
                      have h1t : (1 : UInt64).toNat = 1 := by decide
                      rw [UInt64.toNat_sub_of_le n 1 (UInt64.le_iff_toNat_le.mpr (by omega)), h1t]
                  simp only [evalT, ← hpy ρ hρ, hp_eval]
                  change natOfNat (n.toNat - 1 + 1) = natOfNat n.toNat; congr 1; omega
                · simp only [hn, ↓reduceIte] at h2; cases okFuel_inv h2
              · exact hNeu rem2 h2
            · -- Sum
              obtain ⟨⟨ll, hll, hlTy⟩, ⟨lr, hlr, hrTy⟩⟩ := semIsType_sum_inv htyW
              split at h2
              · obtain ⟨_, ⟨_, _, _, _, _, _, hx, rfl⟩, heqA⟩ := semTyped_peel ha'
                obtain ⟨_, ⟨_, _, _, _, _, _, hy, rfl⟩, heqB⟩ := semTyped_peel hb'
                have hx' : SemTyped env ev ctx _ _ :=
                  .convSem hx (.ofSort hll hlTy) (fun ρ hρ => (cSum_inj (by simpa [evalT] using heqA ρ hρ)).1)
                have hy' : SemTyped env ev ctx _ _ :=
                  .convSem hy (.ofSort hll hlTy) (fun ρ hρ => (cSum_inj (by simpa [evalT] using heqB ρ hρ)).1)
                have hxy := (ih r2 (by omega)).2.1 ctx _ _ _ rem2 hwf hx' hy' h2
                intro ρ hρ; simp only [evalT, hxy ρ hρ]
              · obtain ⟨_, ⟨_, _, _, _, _, _, hx, rfl⟩, heqA⟩ := semTyped_peel ha'
                obtain ⟨_, ⟨_, _, _, _, _, _, hy, rfl⟩, heqB⟩ := semTyped_peel hb'
                have hx' : SemTyped env ev ctx _ _ :=
                  .convSem hx (.ofSort hlr hrTy) (fun ρ hρ => (cSum_inj (by simpa [evalT] using heqA ρ hρ)).2)
                have hy' : SemTyped env ev ctx _ _ :=
                  .convSem hy (.ofSort hlr hrTy) (fun ρ hρ => (cSum_inj (by simpa [evalT] using heqB ρ hρ)).2)
                have hxy := (ih r2 (by omega)).2.1 ctx _ _ _ rem2 hwf hx' hy' h2
                intro ρ hρ; simp only [evalT, hxy ρ hρ]
              · exact hNeu rem2 h2
            · -- Id
              split at h2
              · exact fun _ _ => rfl
              · exact hNeu rem2 h2
            · -- W
              obtain ⟨⟨l1, hl1, hsh⟩, ⟨l2, hl2, hpos⟩⟩ := semIsType_w_inv htyW
              split at h2
              · obtain ⟨_, ⟨_, _, _, _, _, _, ha1, hf1, rfl⟩, heqA⟩ := semTyped_peel ha'
                obtain ⟨_, ⟨_, _, _, _, _, _, ha2, hf2, rfl⟩, heqB⟩ := semTyped_peel hb'
                have ha1' : SemTyped env ev ctx _ _ :=
                  .convSem ha1 (.ofSort hl1 hsh) (fun ρ hρ => (cW_inj (by simpa [evalT] using heqA ρ hρ)).1)
                have ha2' : SemTyped env ev ctx _ _ :=
                  .convSem ha2 (.ofSort hl1 hsh) (fun ρ hρ => (cW_inj (by simpa [evalT] using heqB ρ hρ)).1)
                cases hA : isDefEq env ctx _ _ _ r2 with
                | error err => rw [hA] at h2; cases h2
                | ok q' =>
                  rcases q' with ⟨eqA, ⟨r3, hr3⟩⟩
                  rw [hA] at h2; dsimp only at h2
                  obtain ⟨rem3, h3⟩ := liftRes_inv h2
                  cases eqA with
                  | false => simp only [Bool.not_false, ↓reduceIte] at h3; cases okFuel_inv h3
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
                    have hAEq := (ih r2 (by omega)).2.1 ctx _ _ _ ⟨r3, hr3⟩ hwf ha1' ha2' hA
                    have hposA1 := semTyped_subst hWF.closed hWF.sat hpos ha1'
                    have hfTy := SemIsType.ofSort (max_le3 hl2 (max_le3 hl1 hl2))
                      (.pi hl2 (max_le3 hl1 hl2) hposA1 (semTyped_weaken1 hWF.closed (.w hl1 hl2 hsh hpos)))
                    have hf1' := SemTyped.convSem hf1 hfTy (fun ρ hρ => by
                      simp only [evalT]
                      refine cPi_congr ?_ (fun _ _ => by rw [evalT_lift, evalT_lift, dropAt_succ_zero_cons, dropAt_zero]; exact heqA ρ hρ)
                      rw [evalT_subst, evalT_subst]
                      exact (cW_inj (by simpa [evalT] using heqA ρ hρ)).2 _ (semTyped_evalT hWF.sat ha1 hρ))
                    have hf2' := SemTyped.convSem hf2 hfTy (fun ρ hρ => by
                      simp only [evalT]
                      refine cPi_congr ?_ (fun _ _ => by rw [evalT_lift, evalT_lift, dropAt_succ_zero_cons, dropAt_zero]; exact heqB ρ hρ)
                      rw [evalT_subst, evalT_subst]
                      exact ((cW_inj (by simpa [evalT] using heqB ρ hρ)).2 _ (semTyped_evalT hWF.sat ha2 hρ)).trans
                        (by rw [← hAEq ρ hρ]))
                    have hFEq := (ih r3 (by omega)).2.1 ctx _ _ _ rem3 hwf hf1' hf2' h3
                    intro ρ hρ; simp only [evalT, hAEq ρ hρ, hFEq ρ hρ]
              · exact hNeu rem2 h2
            · -- Wf
              obtain ⟨hl, hsh, har⟩ := semIsType_wf_inv htyW
              have hl3 : _ ≤ 3 := le2_to_le3 hl
              split at h2
              · obtain ⟨_, ⟨hl1, hsh1, har1, ha1, hcs1, rfl⟩, heqA⟩ := semTyped_peel ha'
                obtain ⟨_, ⟨hl2, hsh2, har2, ha2, hcs2, rfl⟩, heqB⟩ := semTyped_peel hb'
                have ha1' : SemTyped env ev ctx _ _ :=
                  .convSem ha1 (.ofSort hl3 hsh) (fun ρ hρ => (cWf_inj (by simpa [evalT] using heqA ρ hρ)).2.1)
                have ha2' : SemTyped env ev ctx _ _ :=
                  .convSem ha2 (.ofSort hl3 hsh) (fun ρ hρ => (cWf_inj (by simpa [evalT] using heqB ρ hρ)).2.1)
                cases hA : isDefEq env ctx _ _ _ r2 with
                | error err => rw [hA] at h2; cases h2
                | ok q' =>
                  rcases q' with ⟨eqA, ⟨r3, hr3⟩⟩
                  rw [hA] at h2; dsimp only at h2
                  obtain ⟨rem3, h3⟩ := liftRes_inv h2
                  cases eqA with
                  | false => simp only [Bool.not_false, ↓reduceIte] at h3; cases okFuel_inv h3
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
                    have hAEq := (ih r2 (by omega)).2.1 ctx _ _ _ ⟨r3, hr3⟩ hwf ha1' ha2' hA
                    have harA1 := semTyped_subst hWF.closed hWF.sat har ha1'
                    have hvecTy := SemIsType.ofSort hl3 (semTyped_mkVec hWF.closed hl (.wf hl hsh har) harA1)
                    have hcs1' := SemTyped.convSem hcs1 hvecTy (mkVec_evalT_congr hWF ha1 harA1 heqA (fun _ _ => rfl))
                    have hcs2' := SemTyped.convSem hcs2 hvecTy (mkVec_evalT_congr hWF ha2 harA1 heqB (fun ρ hρ => (hAEq ρ hρ).symm))
                    have hCsEq := (ih r3 (by omega)).2.1 ctx _ _ _ rem3 hwf hcs1' hcs2' h3
                    intro ρ hρ; simp only [evalT, hAEq ρ hρ, hCsEq ρ hρ]
              · exact hNeu rem2 h2
            · exact hNeu rem2 h2

-- ---- Step 3 & 4: `tryMeetBeforeEta` & `tryMeetLoop` ----

private theorem step_tryMeetBeforeEta {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    (fuel' : Nat) (ih : ∀ m, m < fuel' + 1 → SemSoundAt env ev m) :
    ∀ ctx a b ty res (rem : { r : Nat // r ≤ fuel' + 1 }),
      SemCtxWF env ev ctx → SemTyped env ev ctx a ty → SemTyped env ev ctx b ty →
      tryMeetBeforeEta env ctx a b (fuel' + 1) = .ok (res, rem) →
      match res with
      | none => ∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev b ρ
      | some (a', b') =>
          SemTyped env ev ctx a' ty ∧ SemTyped env ev ctx b' ty ∧
          (∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev a' ρ) ∧
          (∀ ρ, CtxSatT ev ctx ρ → evalT ev b ρ = evalT ev b' ρ) := by
  intro ctx a b ty res rem hwf ha hb hcall
  unfold tryMeetBeforeEta at hcall
  cases hwa : whnf env a false fuel' with
  | error err => rw [hwa] at hcall; cases hcall
  | ok p1 =>
    rcases p1 with ⟨a0, ⟨r1, hr1⟩⟩
    rw [hwa] at hcall; dsimp only at hcall
    obtain ⟨rem1, h1⟩ := liftRes_inv hcall
    cases hwb : whnf env b false r1 with
    | error err => rw [hwb] at h1; cases h1
    | ok p2 =>
      rcases p2 with ⟨b0, ⟨r2, hr2⟩⟩
      rw [hwb] at h1; dsimp only at h1
      obtain ⟨rem2, h2⟩ := liftRes_inv h1
      obtain ⟨ha0, ha0eq⟩ := semTyped_whnf hWF fuel' hwf ha false hwa
      obtain ⟨hb0, hb0eq⟩ := semTyped_whnf hWF r1 hwf hb false hwb
      have hloop := (ih r2 (by omega)).2.2.2.1 ctx a0 b0 ty res rem2 hwf ha0 hb0 h2
      cases res with
      | none => intro ρ hρ; exact (ha0eq ρ hρ).trans ((hloop ρ hρ).trans (hb0eq ρ hρ).symm)
      | some ab =>
        rcases ab with ⟨a', b'⟩
        obtain ⟨ha', hb', ha'e, hb'e⟩ := hloop
        exact ⟨ha', hb', fun ρ hρ => (ha0eq ρ hρ).trans (ha'e ρ hρ), fun ρ hρ => (hb0eq ρ hρ).trans (hb'e ρ hρ)⟩

private theorem step_tryMeetLoop {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    (fuel' : Nat) (ih : ∀ m, m < fuel' + 1 → SemSoundAt env ev m) :
    ∀ ctx a b ty res (rem : { r : Nat // r ≤ fuel' + 1 }),
      SemCtxWF env ev ctx → SemTyped env ev ctx a ty → SemTyped env ev ctx b ty →
      tryMeetLoop env ctx a b (fuel' + 1) = .ok (res, rem) →
      match res with
      | none => ∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev b ρ
      | some (a', b') =>
          SemTyped env ev ctx a' ty ∧ SemTyped env ev ctx b' ty ∧
          (∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev a' ρ) ∧
          (∀ ρ, CtxSatT ev ctx ρ → evalT ev b ρ = evalT ev b' ρ) := by
  intro ctx a b ty res rem hwf ha hb hcall
  unfold tryMeetLoop at hcall
  by_cases hsl : sameExpr a b = true
  · simp only [hsl, ↓reduceIte] at hcall
    cases okFuel_inv hcall; intro ρ _; rw [sameExpr_eq hsl]
  · have hslf : sameExpr a b = false := Bool.eq_false_iff.mpr hsl
    simp only [hslf, Bool.false_eq_true, ↓reduceIte] at hcall
    cases hda : deltaHead env a <;> cases hdb : deltaHead env b <;> simp only [hda, hdb] at hcall
    · -- none, none
      by_cases heta : (!isEtaIntro a && !isEtaIntro b) = true
      · simp only [heta, ↓reduceIte] at hcall
        cases hne : eqNeutral env ctx a b fuel' with
        | error err => rw [hne] at hcall; cases hcall
        | ok q =>
          rcases q with ⟨ne, ⟨r1, hr1⟩⟩
          rw [hne] at hcall; dsimp only at hcall
          obtain ⟨rem1, h1⟩ := liftRes_inv hcall
          cases ne with
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1
            cases okFuel_inv h1; exact ⟨ha, hb, fun _ _ => rfl, fun _ _ => rfl⟩
          | some ty0 =>
            simp only [Option.isSome_some, ↓reduceIte] at h1
            cases okFuel_inv h1
            exact ((ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.1 ctx a b ty0 ⟨r1, hr1⟩ hwf
              (semWFExpr_of_typed ha) (semWFExpr_of_typed hb) hne).2.2
      · have hetaf : (!isEtaIntro a && !isEtaIntro b) = false := Bool.eq_false_iff.mpr heta
        simp only [hetaf, Bool.false_eq_true, ↓reduceIte] at hcall
        cases okFuel_inv hcall; exact ⟨ha, hb, fun _ _ => rfl, fun _ _ => rfl⟩
    · -- none, some cb
      by_cases heta : (!isEtaIntro a) = true
      · simp only [heta, ↓reduceIte] at hcall
        cases hub : unfoldHeadOnce env b with
        | none => rw [hub] at hcall; cases okFuel_inv hcall; exact ⟨ha, hb, fun _ _ => rfl, fun _ _ => rfl⟩
        | some bNext =>
          rw [hub] at hcall; dsimp only at hcall
          obtain ⟨hbN, hbNeq⟩ := semTyped_unfoldHeadOnce hWF hwf hb hub
          cases hwb : whnf env bNext false fuel' with
          | error err => rw [hwb] at hcall; cases hcall
          | ok p =>
            rcases p with ⟨b1, ⟨r1, hr1⟩⟩
            rw [hwb] at hcall; dsimp only at hcall
            obtain ⟨rem1, h1⟩ := liftRes_inv hcall
            obtain ⟨hb1, hb1eq⟩ := semTyped_whnf hWF fuel' hwf hbN false hwb
            have hloop := (ih r1 (by omega)).2.2.2.1 ctx a b1 ty res rem1 hwf ha hb1 h1
            cases res with
            | none => intro ρ hρ; exact (hloop ρ hρ).trans ((hb1eq ρ hρ).symm.trans (hbNeq ρ hρ).symm)
            | some ab =>
              rcases ab with ⟨a', b'⟩
              obtain ⟨ha', hb', ha'e, hb'e⟩ := hloop
              exact ⟨ha', hb', ha'e, fun ρ hρ => (hbNeq ρ hρ).trans ((hb1eq ρ hρ).trans (hb'e ρ hρ))⟩
      · have hetaf : (!isEtaIntro a) = false := Bool.eq_false_iff.mpr heta
        simp only [hetaf, Bool.false_eq_true, ↓reduceIte] at hcall
        cases okFuel_inv hcall; exact ⟨ha, hb, fun _ _ => rfl, fun _ _ => rfl⟩
    · -- some ca, none
      by_cases heta : (!isEtaIntro b) = true
      · simp only [heta, ↓reduceIte] at hcall
        cases hua : unfoldHeadOnce env a with
        | none => rw [hua] at hcall; cases okFuel_inv hcall; exact ⟨ha, hb, fun _ _ => rfl, fun _ _ => rfl⟩
        | some aNext =>
          rw [hua] at hcall; dsimp only at hcall
          obtain ⟨haN, haNeq⟩ := semTyped_unfoldHeadOnce hWF hwf ha hua
          cases hwa : whnf env aNext false fuel' with
          | error err => rw [hwa] at hcall; cases hcall
          | ok p =>
            rcases p with ⟨a1, ⟨r1, hr1⟩⟩
            rw [hwa] at hcall; dsimp only at hcall
            obtain ⟨rem1, h1⟩ := liftRes_inv hcall
            obtain ⟨ha1, ha1eq⟩ := semTyped_whnf hWF fuel' hwf haN false hwa
            have hloop := (ih r1 (by omega)).2.2.2.1 ctx a1 b ty res rem1 hwf ha1 hb h1
            cases res with
            | none => intro ρ hρ; exact (haNeq ρ hρ).trans ((ha1eq ρ hρ).trans (hloop ρ hρ))
            | some ab =>
              rcases ab with ⟨a', b'⟩
              obtain ⟨ha', hb', ha'e, hb'e⟩ := hloop
              exact ⟨ha', hb', fun ρ hρ => (haNeq ρ hρ).trans ((ha1eq ρ hρ).trans (ha'e ρ hρ)), hb'e⟩
      · have hetaf : (!isEtaIntro b) = false := Bool.eq_false_iff.mpr heta
        simp only [hetaf, Bool.false_eq_true, ↓reduceIte] at hcall
        cases okFuel_inv hcall; exact ⟨ha, hb, fun _ _ => rfl, fun _ _ => rfl⟩
    · -- some ca, some cb
      rename_i ca cb
      by_cases heqC : (ca == cb) = true
      · simp only [heqC, ↓reduceIte] at hcall
        cases hne : eqNeutral env ctx a b fuel' with
        | error err => rw [hne] at hcall; cases hcall
        | ok q =>
          rcases q with ⟨ne, ⟨r1, hr1⟩⟩
          rw [hne] at hcall; dsimp only at hcall
          obtain ⟨rem1, h1⟩ := liftRes_inv hcall
          cases ne with
          | some ty0 =>
            simp only [Option.isSome_some, ↓reduceIte] at h1
            cases okFuel_inv h1
            exact ((ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.1 ctx a b ty0 ⟨r1, hr1⟩ hwf
              (semWFExpr_of_typed ha) (semWFExpr_of_typed hb) hne).2.2
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1
            cases hua : unfoldHeadOnce env a <;> cases hub : unfoldHeadOnce env b <;>
              simp only [hua, hub] at h1
            · cases okFuel_inv h1; exact ⟨ha, hb, fun _ _ => rfl, fun _ _ => rfl⟩
            · cases okFuel_inv h1; exact ⟨ha, hb, fun _ _ => rfl, fun _ _ => rfl⟩
            · cases okFuel_inv h1; exact ⟨ha, hb, fun _ _ => rfl, fun _ _ => rfl⟩
            · rename_i aNext bNext
              obtain ⟨haN, haNeq⟩ := semTyped_unfoldHeadOnce hWF hwf ha hua
              obtain ⟨hbN, hbNeq⟩ := semTyped_unfoldHeadOnce hWF hwf hb hub
              cases hwa : whnf env aNext false r1 with
              | error err => rw [hwa] at h1; cases h1
              | ok p1 =>
                rcases p1 with ⟨a1, ⟨r2, hr2⟩⟩
                rw [hwa] at h1; dsimp only at h1
                obtain ⟨rem2, h2⟩ := liftRes_inv h1
                cases hwb : whnf env bNext false r2 with
                | error err => rw [hwb] at h2; cases h2
                | ok p2 =>
                  rcases p2 with ⟨b1, ⟨r3, hr3⟩⟩
                  rw [hwb] at h2; dsimp only at h2
                  obtain ⟨rem3, h3⟩ := liftRes_inv h2
                  obtain ⟨ha1, ha1eq⟩ := semTyped_whnf hWF r1 hwf haN false hwa
                  obtain ⟨hb1, hb1eq⟩ := semTyped_whnf hWF r2 hwf hbN false hwb
                  have hloop := (ih r3 (by omega)).2.2.2.1 ctx a1 b1 ty res rem3 hwf ha1 hb1 h3
                  cases res with
                  | none =>
                    intro ρ hρ
                    exact (haNeq ρ hρ).trans ((ha1eq ρ hρ).trans ((hloop ρ hρ).trans ((hb1eq ρ hρ).symm.trans (hbNeq ρ hρ).symm)))
                  | some ab =>
                    rcases ab with ⟨a', b'⟩
                    obtain ⟨ha', hb', ha'e, hb'e⟩ := hloop
                    exact ⟨ha', hb',
                      fun ρ hρ => (haNeq ρ hρ).trans ((ha1eq ρ hρ).trans (ha'e ρ hρ)),
                      fun ρ hρ => (hbNeq ρ hρ).trans ((hb1eq ρ hρ).trans (hb'e ρ hρ))⟩
      · have heqCf : (ca == cb) = false := Bool.eq_false_iff.mpr heqC
        simp only [heqCf, Bool.false_eq_true, ↓reduceIte] at hcall
        by_cases hgt : unfoldLeft a b ca cb = true
        · simp only [hgt, ↓reduceIte] at hcall
          cases hua : unfoldHeadOnce env a with
          | none => rw [hua] at hcall; cases okFuel_inv hcall; exact ⟨ha, hb, fun _ _ => rfl, fun _ _ => rfl⟩
          | some aNext =>
            rw [hua] at hcall; dsimp only at hcall
            obtain ⟨haN, haNeq⟩ := semTyped_unfoldHeadOnce hWF hwf ha hua
            cases hwa : whnf env aNext false fuel' with
            | error err => rw [hwa] at hcall; cases hcall
            | ok p =>
              rcases p with ⟨a1, ⟨r1, hr1⟩⟩
              rw [hwa] at hcall; dsimp only at hcall
              obtain ⟨rem1, h1⟩ := liftRes_inv hcall
              obtain ⟨ha1, ha1eq⟩ := semTyped_whnf hWF fuel' hwf haN false hwa
              have hloop := (ih r1 (by omega)).2.2.2.1 ctx a1 b ty res rem1 hwf ha1 hb h1
              cases res with
              | none => intro ρ hρ; exact (haNeq ρ hρ).trans ((ha1eq ρ hρ).trans (hloop ρ hρ))
              | some ab =>
                rcases ab with ⟨a', b'⟩
                obtain ⟨ha', hb', ha'e, hb'e⟩ := hloop
                exact ⟨ha', hb', fun ρ hρ => (haNeq ρ hρ).trans ((ha1eq ρ hρ).trans (ha'e ρ hρ)), hb'e⟩
        · rw [ite_eq_right hgt] at hcall
          cases hub : unfoldHeadOnce env b with
          | none => rw [hub] at hcall; cases okFuel_inv hcall; exact ⟨ha, hb, fun _ _ => rfl, fun _ _ => rfl⟩
          | some bNext =>
            rw [hub] at hcall; dsimp only at hcall
            obtain ⟨hbN, hbNeq⟩ := semTyped_unfoldHeadOnce hWF hwf hb hub
            cases hwb : whnf env bNext false fuel' with
            | error err => rw [hwb] at hcall; cases hcall
            | ok p =>
              rcases p with ⟨b1, ⟨r1, hr1⟩⟩
              rw [hwb] at hcall; dsimp only at hcall
              obtain ⟨rem1, h1⟩ := liftRes_inv hcall
              obtain ⟨hb1, hb1eq⟩ := semTyped_whnf hWF fuel' hwf hbN false hwb
              have hloop := (ih r1 (by omega)).2.2.2.1 ctx a b1 ty res rem1 hwf ha hb1 h1
              cases res with
              | none => intro ρ hρ; exact (hloop ρ hρ).trans ((hb1eq ρ hρ).symm.trans (hbNeq ρ hρ).symm)
              | some ab =>
                rcases ab with ⟨a', b'⟩
                obtain ⟨ha', hb', ha'e, hb'e⟩ := hloop
                exact ⟨ha', hb', ha'e, fun ρ hρ => (hbNeq ρ hρ).trans ((hb1eq ρ hρ).trans (hb'e ρ hρ))⟩

-- ---- Step 5 & 6: `reduceForEq` & `reduceLoop` ----

private theorem step_reduceForEq {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    (fuel' : Nat) (ih : ∀ m, m < fuel' + 1 → SemSoundAt env ev m) :
    ∀ ctx a b res (rem : { r : Nat // r ≤ fuel' + 1 }),
      SemCtxWF env ev ctx → SemWFExpr env ev ctx a → SemWFExpr env ev ctx b →
      reduceForEq env ctx a b (fuel' + 1) = .ok (res, rem) →
      match res with
      | none => ∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev b ρ
      | some (a', b') =>
          (SemIsType env ev ctx a → SemIsType env ev ctx a') ∧
          (SemIsType env ev ctx b → SemIsType env ev ctx b') ∧
          (∀ ty, SemTyped env ev ctx a ty → SemTyped env ev ctx a' ty) ∧
          (∀ ty, SemTyped env ev ctx b ty → SemTyped env ev ctx b' ty) ∧
          (∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev a' ρ) ∧
          (∀ ρ, CtxSatT ev ctx ρ → evalT ev b ρ = evalT ev b' ρ) := by
  intro ctx a b res rem hwf ha hb hcall
  unfold reduceForEq at hcall
  cases hwa : whnf env a false fuel' with
  | error err => rw [hwa] at hcall; cases hcall
  | ok p1 =>
    rcases p1 with ⟨a0, ⟨r1, hr1⟩⟩
    rw [hwa] at hcall; dsimp only at hcall
    obtain ⟨rem1, h1⟩ := liftRes_inv hcall
    cases hwb : whnf env b false r1 with
    | error err => rw [hwb] at h1; cases h1
    | ok p2 =>
      rcases p2 with ⟨b0, ⟨r2, hr2⟩⟩
      rw [hwb] at h1; dsimp only at h1
      obtain ⟨rem2, h2⟩ := liftRes_inv h1
      obtain ⟨ha0T, ha0E, ha0eq⟩ := semWFExpr_whnf hWF hwf ha false hwa
      obtain ⟨hb0T, hb0E, hb0eq⟩ := semWFExpr_whnf hWF hwf hb false hwb
      have ha0W : SemWFExpr env ev ctx a0 := ha.elim (fun h => Or.inl (ha0T h)) (fun ⟨t, h⟩ => Or.inr ⟨t, ha0E t h⟩)
      have hb0W : SemWFExpr env ev ctx b0 := hb.elim (fun h => Or.inl (hb0T h)) (fun ⟨t, h⟩ => Or.inr ⟨t, hb0E t h⟩)
      have hloop := (ih r2 (by omega)).2.2.2.2.2.1 ctx a0 b0 res rem2 hwf ha0W hb0W h2
      cases res with
      | none => intro ρ hρ; exact (ha0eq ρ hρ).trans ((hloop ρ hρ).trans (hb0eq ρ hρ).symm)
      | some ab =>
        rcases ab with ⟨a', b'⟩
        obtain ⟨ha'T, hb'T, ha'E, hb'E, ha'eq, hb'eq⟩ := hloop
        exact ⟨fun h => ha'T (ha0T h), fun h => hb'T (hb0T h),
               fun ty h => ha'E ty (ha0E ty h), fun ty h => hb'E ty (hb0E ty h),
               fun ρ hρ => (ha0eq ρ hρ).trans (ha'eq ρ hρ),
               fun ρ hρ => (hb0eq ρ hρ).trans (hb'eq ρ hρ)⟩

private theorem step_reduceLoop {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    (fuel' : Nat) (ih : ∀ m, m < fuel' + 1 → SemSoundAt env ev m) :
    ∀ ctx a b res (rem : { r : Nat // r ≤ fuel' + 1 }),
      SemCtxWF env ev ctx → SemWFExpr env ev ctx a → SemWFExpr env ev ctx b →
      reduceLoop env ctx a b (fuel' + 1) = .ok (res, rem) →
      match res with
      | none => ∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev b ρ
      | some (a', b') =>
          (SemIsType env ev ctx a → SemIsType env ev ctx a') ∧
          (SemIsType env ev ctx b → SemIsType env ev ctx b') ∧
          (∀ ty, SemTyped env ev ctx a ty → SemTyped env ev ctx a' ty) ∧
          (∀ ty, SemTyped env ev ctx b ty → SemTyped env ev ctx b' ty) ∧
          (∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev a' ρ) ∧
          (∀ ρ, CtxSatT ev ctx ρ → evalT ev b ρ = evalT ev b' ρ) := by
  intro ctx a b res rem hwf ha hb hcall
  unfold reduceLoop at hcall
  by_cases hsl : sameExpr a b = true
  · simp only [hsl, ↓reduceIte] at hcall
    cases okFuel_inv hcall; intro ρ _; rw [sameExpr_eq hsl]
  · have hslf : sameExpr a b = false := Bool.eq_false_iff.mpr hsl
    simp only [hslf, Bool.false_eq_true, ↓reduceIte] at hcall
    cases hda : deltaHead env a <;> cases hdb : deltaHead env b <;> simp only [hda, hdb] at hcall
    · -- none, none
      cases okFuel_inv hcall; exact ⟨id, id, fun _ => id, fun _ => id, fun _ _ => rfl, fun _ _ => rfl⟩
    · -- none, some cb
      by_cases hca : isCanonicalHead a = true
      · simp only [hca, ↓reduceIte] at hcall
        cases hwb : whnf env b true fuel' with
        | error err => rw [hwb] at hcall; cases hcall
        | ok p =>
          rcases p with ⟨b1, ⟨r1, hr1⟩⟩
          rw [hwb] at hcall; dsimp only at hcall
          obtain ⟨_, hok⟩ := liftRes_inv hcall
          obtain ⟨hb1T, hb1E, hb1eq⟩ := semWFExpr_whnf hWF hwf hb true hwb
          by_cases hsm : sameExpr a b1 = true
          · simp only [hsm, ↓reduceIte] at hok
            cases okFuel_inv hok
            intro ρ hρ; rw [sameExpr_eq hsm]; exact (hb1eq ρ hρ).symm
          · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at hok
            cases okFuel_inv hok
            exact ⟨id, hb1T, fun _ => id, hb1E, fun _ _ => rfl, hb1eq⟩
      · have hcaf : isCanonicalHead a = false := Bool.eq_false_iff.mpr hca
        simp only [hcaf, Bool.false_eq_true, ↓reduceIte] at hcall
        cases hub : unfoldHeadOnce env b with
        | none => rw [hub] at hcall; cases okFuel_inv hcall; exact ⟨id, id, fun _ => id, fun _ => id, fun _ _ => rfl, fun _ _ => rfl⟩
        | some bNext =>
          rw [hub] at hcall; dsimp only at hcall
          obtain ⟨hbNT, hbNE, hbNeq⟩ := semWFExpr_unfoldHeadOnce hWF hwf hb hub
          have hbNW : SemWFExpr env ev ctx bNext := hb.elim (fun h => Or.inl (hbNT h)) (fun ⟨t, h⟩ => Or.inr ⟨t, hbNE t h⟩)
          cases hwb : whnf env bNext false fuel' with
          | error err => rw [hwb] at hcall; cases hcall
          | ok p =>
            rcases p with ⟨b1, ⟨r1, hr1⟩⟩
            rw [hwb] at hcall; dsimp only at hcall
            obtain ⟨rem1, h1⟩ := liftRes_inv hcall
            obtain ⟨hb1T, hb1E, hb1eq⟩ := semWFExpr_whnf hWF hwf hbNW false hwb
            have hb1W : SemWFExpr env ev ctx b1 := hbNW.elim (fun h => Or.inl (hb1T h)) (fun ⟨t, h⟩ => Or.inr ⟨t, hb1E t h⟩)
            have hloop := (ih r1 (by omega)).2.2.2.2.2.1 ctx a b1 res rem1 hwf ha hb1W h1
            cases res with
            | none => intro ρ hρ; exact (hloop ρ hρ).trans ((hb1eq ρ hρ).symm.trans (hbNeq ρ hρ).symm)
            | some ab =>
              rcases ab with ⟨a', b'⟩
              obtain ⟨ha'T, hb'T, ha'E, hb'E, ha'eq, hb'eq⟩ := hloop
              exact ⟨ha'T, fun h => hb'T (hb1T (hbNT h)), ha'E, fun ty h => hb'E ty (hb1E ty (hbNE ty h)),
                     ha'eq, fun ρ hρ => (hbNeq ρ hρ).trans ((hb1eq ρ hρ).trans (hb'eq ρ hρ))⟩
    · -- some ca, none
      by_cases hcb : isCanonicalHead b = true
      · simp only [hcb, ↓reduceIte] at hcall
        cases hwa : whnf env a true fuel' with
        | error err => rw [hwa] at hcall; cases hcall
        | ok p =>
          rcases p with ⟨a1, ⟨r1, hr1⟩⟩
          rw [hwa] at hcall; dsimp only at hcall
          obtain ⟨_, hok⟩ := liftRes_inv hcall
          obtain ⟨ha1T, ha1E, ha1eq⟩ := semWFExpr_whnf hWF hwf ha true hwa
          by_cases hsm : sameExpr a1 b = true
          · simp only [hsm, ↓reduceIte] at hok
            cases okFuel_inv hok
            intro ρ hρ; rw [← sameExpr_eq hsm]; exact ha1eq ρ hρ
          · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at hok
            cases okFuel_inv hok
            exact ⟨ha1T, id, ha1E, fun _ => id, ha1eq, fun _ _ => rfl⟩
      · have hcbf : isCanonicalHead b = false := Bool.eq_false_iff.mpr hcb
        simp only [hcbf, Bool.false_eq_true, ↓reduceIte] at hcall
        cases hua : unfoldHeadOnce env a with
        | none => rw [hua] at hcall; cases okFuel_inv hcall; exact ⟨id, id, fun _ => id, fun _ => id, fun _ _ => rfl, fun _ _ => rfl⟩
        | some aNext =>
          rw [hua] at hcall; dsimp only at hcall
          obtain ⟨haNT, haNE, haNeq⟩ := semWFExpr_unfoldHeadOnce hWF hwf ha hua
          have haNW : SemWFExpr env ev ctx aNext := ha.elim (fun h => Or.inl (haNT h)) (fun ⟨t, h⟩ => Or.inr ⟨t, haNE t h⟩)
          cases hwa : whnf env aNext false fuel' with
          | error err => rw [hwa] at hcall; cases hcall
          | ok p =>
            rcases p with ⟨a1, ⟨r1, hr1⟩⟩
            rw [hwa] at hcall; dsimp only at hcall
            obtain ⟨rem1, h1⟩ := liftRes_inv hcall
            obtain ⟨ha1T, ha1E, ha1eq⟩ := semWFExpr_whnf hWF hwf haNW false hwa
            have ha1W : SemWFExpr env ev ctx a1 := haNW.elim (fun h => Or.inl (ha1T h)) (fun ⟨t, h⟩ => Or.inr ⟨t, ha1E t h⟩)
            have hloop := (ih r1 (by omega)).2.2.2.2.2.1 ctx a1 b res rem1 hwf ha1W hb h1
            cases res with
            | none => intro ρ hρ; exact (haNeq ρ hρ).trans ((ha1eq ρ hρ).trans (hloop ρ hρ))
            | some ab =>
              rcases ab with ⟨a', b'⟩
              obtain ⟨ha'T, hb'T, ha'E, hb'E, ha'eq, hb'eq⟩ := hloop
              exact ⟨fun h => ha'T (ha1T (haNT h)), hb'T, fun ty h => ha'E ty (ha1E ty (haNE ty h)), hb'E,
                     fun ρ hρ => (haNeq ρ hρ).trans ((ha1eq ρ hρ).trans (ha'eq ρ hρ)), hb'eq⟩
    · -- some ca, some cb
      rename_i ca cb
      by_cases heqC : (ca == cb) = true
      · simp only [heqC, ↓reduceIte] at hcall
        cases hne : eqNeutral env ctx a b fuel' with
        | error err => rw [hne] at hcall; cases hcall
        | ok q =>
          rcases q with ⟨ne, ⟨r1, hr1⟩⟩
          rw [hne] at hcall; dsimp only at hcall
          obtain ⟨rem1, h1⟩ := liftRes_inv hcall
          cases ne with
          | some ty0 =>
            simp only [Option.isSome_some, ↓reduceIte] at h1
            cases okFuel_inv h1
            exact ((ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.1 ctx a b ty0 ⟨r1, hr1⟩ hwf ha hb hne).2.2
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1
            cases hua : unfoldHeadOnce env a <;> cases hub : unfoldHeadOnce env b <;>
              simp only [hua, hub] at h1
            · cases okFuel_inv h1; exact ⟨id, id, fun _ => id, fun _ => id, fun _ _ => rfl, fun _ _ => rfl⟩
            · cases okFuel_inv h1; exact ⟨id, id, fun _ => id, fun _ => id, fun _ _ => rfl, fun _ _ => rfl⟩
            · cases okFuel_inv h1; exact ⟨id, id, fun _ => id, fun _ => id, fun _ _ => rfl, fun _ _ => rfl⟩
            · rename_i aNext bNext
              obtain ⟨haNT, haNE, haNeq⟩ := semWFExpr_unfoldHeadOnce hWF hwf ha hua
              obtain ⟨hbNT, hbNE, hbNeq⟩ := semWFExpr_unfoldHeadOnce hWF hwf hb hub
              have haNW : SemWFExpr env ev ctx aNext := ha.elim (fun h => Or.inl (haNT h)) (fun ⟨t, h⟩ => Or.inr ⟨t, haNE t h⟩)
              have hbNW : SemWFExpr env ev ctx bNext := hb.elim (fun h => Or.inl (hbNT h)) (fun ⟨t, h⟩ => Or.inr ⟨t, hbNE t h⟩)
              cases hwa : whnf env aNext false r1 with
              | error err => rw [hwa] at h1; cases h1
              | ok p1 =>
                rcases p1 with ⟨a1, ⟨r2, hr2⟩⟩
                rw [hwa] at h1; dsimp only at h1
                obtain ⟨rem2, h2⟩ := liftRes_inv h1
                cases hwb : whnf env bNext false r2 with
                | error err => rw [hwb] at h2; cases h2
                | ok p2 =>
                  rcases p2 with ⟨b1, ⟨r3, hr3⟩⟩
                  rw [hwb] at h2; dsimp only at h2
                  obtain ⟨rem3, h3⟩ := liftRes_inv h2
                  obtain ⟨ha1T, ha1E, ha1eq⟩ := semWFExpr_whnf hWF hwf haNW false hwa
                  obtain ⟨hb1T, hb1E, hb1eq⟩ := semWFExpr_whnf hWF hwf hbNW false hwb
                  have ha1W : SemWFExpr env ev ctx a1 := haNW.elim (fun h => Or.inl (ha1T h)) (fun ⟨t, h⟩ => Or.inr ⟨t, ha1E t h⟩)
                  have hb1W : SemWFExpr env ev ctx b1 := hbNW.elim (fun h => Or.inl (hb1T h)) (fun ⟨t, h⟩ => Or.inr ⟨t, hb1E t h⟩)
                  have hloop := (ih r3 (by omega)).2.2.2.2.2.1 ctx a1 b1 res rem3 hwf ha1W hb1W h3
                  cases res with
                  | none =>
                    intro ρ hρ
                    exact (haNeq ρ hρ).trans ((ha1eq ρ hρ).trans ((hloop ρ hρ).trans ((hb1eq ρ hρ).symm.trans (hbNeq ρ hρ).symm)))
                  | some ab =>
                    rcases ab with ⟨a', b'⟩
                    obtain ⟨ha'T, hb'T, ha'E, hb'E, ha'eq, hb'eq⟩ := hloop
                    exact ⟨fun h => ha'T (ha1T (haNT h)), fun h => hb'T (hb1T (hbNT h)),
                           fun ty h => ha'E ty (ha1E ty (haNE ty h)), fun ty h => hb'E ty (hb1E ty (hbNE ty h)),
                           fun ρ hρ => (haNeq ρ hρ).trans ((ha1eq ρ hρ).trans (ha'eq ρ hρ)),
                           fun ρ hρ => (hbNeq ρ hρ).trans ((hb1eq ρ hρ).trans (hb'eq ρ hρ))⟩
      · have heqCf : (ca == cb) = false := Bool.eq_false_iff.mpr heqC
        simp only [heqCf, Bool.false_eq_true, ↓reduceIte] at hcall
        by_cases hgt : ca > cb
        · simp only [hgt, ↓reduceIte] at hcall
          cases hua : unfoldHeadOnce env a with
          | none => rw [hua] at hcall; cases okFuel_inv hcall; exact ⟨id, id, fun _ => id, fun _ => id, fun _ _ => rfl, fun _ _ => rfl⟩
          | some aNext =>
            rw [hua] at hcall; dsimp only at hcall
            obtain ⟨haNT, haNE, haNeq⟩ := semWFExpr_unfoldHeadOnce hWF hwf ha hua
            have haNW : SemWFExpr env ev ctx aNext := ha.elim (fun h => Or.inl (haNT h)) (fun ⟨t, h⟩ => Or.inr ⟨t, haNE t h⟩)
            cases hwa : whnf env aNext false fuel' with
            | error err => rw [hwa] at hcall; cases hcall
            | ok p =>
              rcases p with ⟨a1, ⟨r1, hr1⟩⟩
              rw [hwa] at hcall; dsimp only at hcall
              obtain ⟨rem1, h1⟩ := liftRes_inv hcall
              obtain ⟨ha1T, ha1E, ha1eq⟩ := semWFExpr_whnf hWF hwf haNW false hwa
              have ha1W : SemWFExpr env ev ctx a1 := haNW.elim (fun h => Or.inl (ha1T h)) (fun ⟨t, h⟩ => Or.inr ⟨t, ha1E t h⟩)
              have hloop := (ih r1 (by omega)).2.2.2.2.2.1 ctx a1 b res rem1 hwf ha1W hb h1
              cases res with
              | none => intro ρ hρ; exact (haNeq ρ hρ).trans ((ha1eq ρ hρ).trans (hloop ρ hρ))
              | some ab =>
                rcases ab with ⟨a', b'⟩
                obtain ⟨ha'T, hb'T, ha'E, hb'E, ha'eq, hb'eq⟩ := hloop
                exact ⟨fun h => ha'T (ha1T (haNT h)), hb'T,
                       fun ty h => ha'E ty (ha1E ty (haNE ty h)), hb'E,
                       fun ρ hρ => (haNeq ρ hρ).trans ((ha1eq ρ hρ).trans (ha'eq ρ hρ)), hb'eq⟩
        · simp only [hgt, ↓reduceIte] at hcall
          cases hub : unfoldHeadOnce env b with
          | none => rw [hub] at hcall; cases okFuel_inv hcall; exact ⟨id, id, fun _ => id, fun _ => id, fun _ _ => rfl, fun _ _ => rfl⟩
          | some bNext =>
            rw [hub] at hcall; dsimp only at hcall
            obtain ⟨hbNT, hbNE, hbNeq⟩ := semWFExpr_unfoldHeadOnce hWF hwf hb hub
            have hbNW : SemWFExpr env ev ctx bNext := hb.elim (fun h => Or.inl (hbNT h)) (fun ⟨t, h⟩ => Or.inr ⟨t, hbNE t h⟩)
            cases hwb : whnf env bNext false fuel' with
            | error err => rw [hwb] at hcall; cases hcall
            | ok p =>
              rcases p with ⟨b1, ⟨r1, hr1⟩⟩
              rw [hwb] at hcall; dsimp only at hcall
              obtain ⟨rem1, h1⟩ := liftRes_inv hcall
              obtain ⟨hb1T, hb1E, hb1eq⟩ := semWFExpr_whnf hWF hwf hbNW false hwb
              have hb1W : SemWFExpr env ev ctx b1 := hbNW.elim (fun h => Or.inl (hb1T h)) (fun ⟨t, h⟩ => Or.inr ⟨t, hb1E t h⟩)
              have hloop := (ih r1 (by omega)).2.2.2.2.2.1 ctx a b1 res rem1 hwf ha hb1W h1
              cases res with
              | none => intro ρ hρ; exact (hloop ρ hρ).trans ((hb1eq ρ hρ).symm.trans (hbNeq ρ hρ).symm)
              | some ab =>
                rcases ab with ⟨a', b'⟩
                obtain ⟨ha'T, hb'T, ha'E, hb'E, ha'eq, hb'eq⟩ := hloop
                exact ⟨ha'T, fun h => hb'T (hb1T (hbNT h)),
                       ha'E, fun ty h => hb'E ty (hb1E ty (hbNE ty h)),
                       ha'eq, fun ρ hρ => (hbNeq ρ hρ).trans ((hb1eq ρ hρ).trans (hb'eq ρ hρ))⟩

-- ---- Shared context/type well-formedness helpers for `eqNeutral` and `infer` ----

private theorem ctxLiftRel_comp0 {ev : EnvVal} {k1 k2 : Nat} {ctx1 ctx2 ctx3 : Ctx}
    (h1 : CtxLiftRel ev k1 0 ctx1 ctx2) (h2 : CtxLiftRel ev k2 0 ctx2 ctx3) :
    CtxLiftRel ev (k1 + k2) 0 ctx1 ctx3 := by
  constructor
  · intro i ty hl
    have h1' := h1.1 i ty hl
    simp only [Nat.not_lt_zero, ↓reduceIte] at h1' ⊢
    have h2' := h2.1 (i + k1) (lift ty k1 0) h1'
    simp only [Nat.not_lt_zero, ↓reduceIte] at h2'
    rw [show i + (k1 + k2) = i + k1 + k2 by omega, h2']
    congr 1
    exact lift_lift ty k1 k2 0 0 (Nat.le_refl _) (Nat.zero_le _)
  · intro ρ hρ
    have := h1.2 (dropAt k2 0 ρ) (h2.2 ρ hρ)
    have hdrop : dropAt k1 0 (dropAt k2 0 ρ) = dropAt (k1 + k2) 0 ρ := by
      funext i; simp only [dropAt, Nat.not_lt_zero, ↓reduceIte]; congr 1; omega
    rwa [hdrop] at this

private theorem semTyped_weaken2 {env : Env} {ev : EnvVal} (hClosed : EnvClosed env)
    {ctx : Ctx} {A B e ty : Expr} (h : SemTyped env ev ctx e ty) :
    SemTyped env ev ((ctx.push A).push B) (lift e 2 0) (lift ty 2 0) :=
  semTyped_lift hClosed h (ctxLiftRel_comp0 (ctxLiftRel_push1 ev ctx A) (ctxLiftRel_push1 ev (ctx.push A) B))

private theorem semTyped_weaken3 {env : Env} {ev : EnvVal} (hClosed : EnvClosed env)
    {ctx : Ctx} {A B C e ty : Expr} (h : SemTyped env ev ctx e ty) :
    SemTyped env ev (((ctx.push A).push B).push C) (lift e 3 0) (lift ty 3 0) :=
  semTyped_lift hClosed h
    (ctxLiftRel_comp0 (ctxLiftRel_comp0 (ctxLiftRel_push1 ev ctx A) (ctxLiftRel_push1 ev (ctx.push A) B))
      (ctxLiftRel_push1 ev ((ctx.push A).push B) C))

private theorem consEnv_dropAt_succ (k : Nat) (ρ : LocalEnv) :
    consEnv (ρ k) (dropAt (k + 1) 0 ρ) = dropAt k 0 ρ := by
  funext i
  cases i with
  | zero => simp [consEnv, dropAt]
  | succ j => simp only [consEnv, dropAt, Nat.not_lt_zero, ↓reduceIte]; congr 1; omega

private theorem case_branch_wf {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    {ctx : Ctx} {lTy rTy m : Expr} {lm : Level}
    (hwf : SemCtxWF env ev ctx)
    (hsum : SemIsType env ev ctx (.sum lTy rTy))
    (hlm : lm ≤ 3) (hm : SemTyped env ev (ctx.push (.sum lTy rTy)) m (.sort lm)) :
    SemCtxWF env ev (ctx.push lTy) ∧
    SemIsType env ev (ctx.push lTy) (subst (lift m 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) ∧
    SemCtxWF env ev (ctx.push rTy) ∧
    SemIsType env ev (ctx.push rTy) (subst (lift m 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) := by
  obtain ⟨⟨ll, hll, hlTy⟩, ⟨lr, hlr, hrTy⟩⟩ := semIsType_sum_inv hsum
  have hwfL := semCtxWF_push hWF.closed hwf hll hlTy
  have hwfR := semCtxWF_push hWF.closed hwf hlr hrTy
  have hmL := semTyped_lift hWF.closed hm (ctxLiftRel_push (ctxLiftRel_push1 ev ctx lTy))
  simp only [lift] at hmL
  have hinl : SemTyped env ev (ctx.push lTy) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))
      (.sum (lift lTy 1 0) (lift rTy 1 0)) :=
    .inl hll hlr (by simpa [lift] using semTyped_weaken1 hWF.closed (A := lTy) hlTy)
      (by simpa [lift] using semTyped_weaken1 hWF.closed (A := lTy) hrTy)
      (.var (ctx_lookup_push_zero ctx lTy))
  have hml : SemIsType env ev (ctx.push lTy)
      (subst (lift m 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) :=
    .ofSort hlm (by simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hmL hinl)
  have hmR := semTyped_lift hWF.closed hm (ctxLiftRel_push (ctxLiftRel_push1 ev ctx rTy))
  simp only [lift] at hmR
  have hinr : SemTyped env ev (ctx.push rTy) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))
      (.sum (lift lTy 1 0) (lift rTy 1 0)) :=
    .inr hll hlr (by simpa [lift] using semTyped_weaken1 hWF.closed (A := rTy) hlTy)
      (by simpa [lift] using semTyped_weaken1 hWF.closed (A := rTy) hrTy)
      (.var (ctx_lookup_push_zero ctx rTy))
  have hmr : SemIsType env ev (ctx.push rTy)
      (subst (lift m 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) :=
    .ofSort hlm (by simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hmR hinr)
  exact ⟨hwfL, hml, hwfR, hmr⟩

private theorem elimNat_wf {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    {ctx : Ctx} {m : Expr} {lm : Level}
    (hwf : SemCtxWF env ev ctx) (hlm : lm ≤ 3)
    (hm : SemTyped env ev (ctx.push .nat) m (.sort lm)) :
    SemIsType env ev ctx (subst m .zero) ∧
    SemCtxWF env ev ((ctx.push .nat).push m) ∧
    SemIsType env ev ((ctx.push .nat).push m) (subst (lift m 2 1) (.succ (.var 1))) := by
  have h03 : (0 : Level) ≤ 3 := by decide
  have hwf1 := semCtxWF_push hWF.closed hwf h03 .nat
  have hwf2 := semCtxWF_push hWF.closed hwf1 hlm hm
  have hbase : SemIsType env ev ctx (subst m .zero) :=
    .ofSort hlm (by simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hm .zero)
  have hrel : CtxLiftRel ev 2 1 (ctx.push .nat) (((ctx.push .nat).push m).push .nat) := by
    simpa [lift] using ctxLiftRel_push (A := .nat)
      (ctxLiftRel_comp0 (ctxLiftRel_push1 ev ctx .nat) (ctxLiftRel_push1 ev (ctx.push .nat) m))
  have hm2 := semTyped_lift hWF.closed hm hrel
  have hv1 : SemTyped env ev ((ctx.push .nat).push m) (.var 1) .nat :=
    .var (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
  have hst : SemIsType env ev ((ctx.push .nat).push m) (subst (lift m 2 1) (.succ (.var 1))) :=
    .ofSort hlm (by simpa [subst, substAt, lift] using semTyped_subst hWF.closed hWF.sat hm2 (.succ hv1))
  exact ⟨hbase, hwf2, hst⟩

private theorem j_ctx_wf {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    {ctx : Ctx} {aTy lhs rhs : Expr}
    (hwf : SemCtxWF env ev ctx) (hid : SemIsType env ev ctx (.id aTy lhs rhs)) :
    SemCtxWF env ev ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0))) := by
  obtain ⟨lv, hlv, haTy, hlhs, _⟩ := semIsType_id_inv hid
  have hwf1 := semCtxWF_push hWF.closed hwf hlv haTy
  have ha1 : SemTyped env ev (ctx.push aTy) (lift aTy 1 0) (.sort lv) := by
    simpa [lift] using semTyped_weaken1 hWF.closed (A := aTy) haTy
  have hlhs1 : SemTyped env ev (ctx.push aTy) (lift lhs 1 0) (lift aTy 1 0) :=
    semTyped_weaken1 hWF.closed (A := aTy) hlhs
  have hv0 : SemTyped env ev (ctx.push aTy) (.var 0) (lift aTy 1 0) :=
    .var (ctx_lookup_push_zero ctx aTy)
  exact semCtxWF_push hWF.closed hwf1 hlv (.id hlv ha1 hlhs1 hv0)

private theorem j_baseTy_wf {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    {ctx : Ctx} {aTy lhs rhs m : Expr} {lm : Level}
    (hid : SemIsType env ev ctx (.id aTy lhs rhs))
    (hlm : lm ≤ 3)
    (hm : SemTyped env ev ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0))) m (.sort lm)) :
    SemIsType env ev ctx (subst2 m lhs (.refl aTy lhs)) := by
  obtain ⟨lv, hlv, haTy, hlhs, _⟩ := semIsType_id_inv hid
  have hrefl : SemTyped env ev ctx (.refl aTy lhs) (.id aTy lhs lhs) := .refl hlv haTy hlhs
  have hrefl' : SemTyped env ev ctx (.refl aTy lhs)
      (subst (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) lhs) := by
    have heq : subst (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) lhs = .id aTy lhs lhs := by
      simp [subst, substAt, substAt_lift_same _ _ 1 0 0 (by omega) (by omega), lift_zero]
    rwa [heq]
  have hsub := semTyped_subst2 hWF.closed hWF.sat hm hlhs hrefl'
  exact .ofSort hlm (by simpa [subst2, subst, substAt] using hsub)

private theorem elimSquash_case_wf {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    {ctx : Ctx} {srcTy m : Expr} {lm : Level}
    (hwf : SemCtxWF env ev ctx) (hsq : SemIsType env ev ctx (.squash srcTy))
    (hlm : lm ≤ 3) (hm : SemTyped env ev (ctx.push (.squash srcTy)) m (.sort lm)) :
    SemCtxWF env ev (ctx.push srcTy) ∧
    SemIsType env ev (ctx.push srcTy)
      (.squash (subst (lift m 1 1) (.mkSquash (lift srcTy 1 0) (.var 0)))) := by
  obtain ⟨lv, hlv, hsrc⟩ := semIsType_squash_inv hsq
  have hwf1 := semCtxWF_push hWF.closed hwf hlv hsrc
  have hm1 := semTyped_lift hWF.closed hm (ctxLiftRel_push (ctxLiftRel_push1 ev ctx srcTy))
  simp only [lift] at hm1
  have hmk : SemTyped env ev (ctx.push srcTy) (.mkSquash (lift srcTy 1 0) (.var 0))
      (.squash (lift srcTy 1 0)) :=
    .mkSquash hlv (by simpa [lift] using semTyped_weaken1 hWF.closed (A := srcTy) hsrc)
      (.var (ctx_lookup_push_zero ctx srcTy))
  have hsub : SemTyped env ev (ctx.push srcTy)
      (subst (lift m 1 1) (.mkSquash (lift srcTy 1 0) (.var 0))) (.sort lm) := by
    simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hm1 hmk
  exact ⟨hwf1, .ofSort hlm (.squash hlm hsub)⟩

private theorem elimW_wf {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    {ctx : Ctx} {shape pos m : Expr} {lm : Level}
    (hwf : SemCtxWF env ev ctx) (hw : SemIsType env ev ctx (.w shape pos))
    (hlm : lm ≤ 3) (hm : SemTyped env ev (ctx.push (.w shape pos)) m (.sort lm)) :
    let wTy := Expr.w shape pos
    let fTy := Expr.pi pos (lift wTy 2 0)
    let ihTy := Expr.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))
    let stTy := subst (lift m 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))
    SemCtxWF env ev (((ctx.push shape).push fTy).push ihTy) ∧
    SemIsType env ev (((ctx.push shape).push fTy).push ihTy) stTy := by
  obtain ⟨⟨l1, hl1, hsh⟩, ⟨l2, hl2, hpos⟩⟩ := semIsType_w_inv hw
  let wTy := Expr.w shape pos
  let fTy := Expr.pi pos (lift wTy 2 0)
  let ihTy := Expr.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))
  let stTy := subst (lift m 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))
  have hw0 : SemTyped env ev ctx wTy (.sort (max l1 l2)) := .w hl1 hl2 hsh hpos
  have hwf1 := semCtxWF_push hWF.closed hwf hl1 hsh
  have hw2 : SemTyped env ev ((ctx.push shape).push pos) (lift wTy 2 0) (.sort (max l1 l2)) := by
    simpa [lift] using semTyped_weaken2 hWF.closed (A := shape) (B := pos) hw0
  have hfTy : SemTyped env ev (ctx.push shape) fTy (.sort (max l2 (max l1 l2))) :=
    .pi hl2 (max_le3 hl1 hl2) hpos hw2
  have hwf2 := semCtxWF_push hWF.closed hwf1 (max_le3 hl2 (max_le3 hl1 hl2)) hfTy
  have hpos1 : SemTyped env ev ((ctx.push shape).push fTy) (lift pos 1 0) (.sort l2) := by
    simpa [lift] using semTyped_weaken1 hWF.closed (A := fTy) hpos
  let c3 := ((ctx.push shape).push fTy).push (lift pos 1 0)
  have hrel3 : CtxLiftRel ev 3 1 (ctx.push wTy) (c3.push (lift wTy 3 0)) :=
    ctxLiftRel_push (ctxLiftRel_comp0 (ctxLiftRel_comp0 (ctxLiftRel_push1 ev ctx shape)
      (ctxLiftRel_push1 ev (ctx.push shape) fTy)) (ctxLiftRel_push1 ev ((ctx.push shape).push fTy) (lift pos 1 0)))
  have hm3 : SemTyped env ev (c3.push (lift wTy 3 0)) (lift m 3 1) (.sort lm) := by
    simpa [lift] using semTyped_lift hWF.closed hm hrel3
  have hv1_f : SemTyped env ev c3 (.var 1) (.pi (lift pos 2 0) (lift wTy 4 0)) := by
    refine .var ?_
    rw [ctx_lookup_push_succ, ctx_lookup_push_zero]
    simp only [Option.map_some, fTy]
    rw [lift_lift fTy 1 1 0 0 (Nat.le_refl _) (Nat.zero_le _)]
    have h2ne : (2 == 0) = false := rfl
    simp only [fTy, lift, h2ne, Bool.false_eq_true, ↓reduceIte]
    congr 2; rw [lift_lift wTy 2 2 0 1 (by omega) (by omega)]
  have hv0_p : SemTyped env ev c3 (.var 0) (lift pos 2 0) := by
    refine .var ?_
    rw [ctx_lookup_push_zero, lift_lift pos 1 1 0 0 (Nat.le_refl _) (Nat.zero_le _)]
  have happ : SemTyped env ev c3 (.app (.var 1) (.var 0)) (lift wTy 3 0) := by
    have h := SemTyped.app hv1_f hv0_p
    rwa [subst, substAt_lift_same wTy (.var 0) 4 0 0 (by omega) (by omega)] at h
  have hihCod : SemTyped env ev c3 (subst (lift m 3 1) (.app (.var 1) (.var 0))) (.sort lm) := by
    simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hm3 happ
  have hihTy : SemTyped env ev ((ctx.push shape).push fTy) ihTy (.sort (max l2 lm)) :=
    .pi hl2 hlm hpos1 hihCod
  have hwf3 := semCtxWF_push hWF.closed hwf2 (max_le3 hl2 hlm) hihTy
  let cSt := ((ctx.push shape).push fTy).push ihTy
  have hrelSt : CtxLiftRel ev 3 1 (ctx.push wTy) (cSt.push (lift wTy 3 0)) :=
    ctxLiftRel_push (ctxLiftRel_comp0 (ctxLiftRel_comp0 (ctxLiftRel_push1 ev ctx shape)
      (ctxLiftRel_push1 ev (ctx.push shape) fTy)) (ctxLiftRel_push1 ev ((ctx.push shape).push fTy) ihTy))
  have hmSt : SemTyped env ev (cSt.push (lift wTy 3 0)) (lift m 3 1) (.sort lm) := by
    simpa [lift] using semTyped_lift hWF.closed hm hrelSt
  have hsh3 : SemTyped env ev cSt (lift shape 3 0) (.sort l1) := by
    simpa [lift] using semTyped_weaken3 hWF.closed (A := shape) (B := fTy) (C := ihTy) hsh
  have hpos3 : SemTyped env ev (cSt.push (lift shape 3 0)) (lift pos 3 1) (.sort l2) := by
    have hrelP : CtxLiftRel ev 3 1 (ctx.push shape) (cSt.push (lift shape 3 0)) :=
      ctxLiftRel_push (ctxLiftRel_comp0 (ctxLiftRel_comp0 (ctxLiftRel_push1 ev ctx shape)
        (ctxLiftRel_push1 ev (ctx.push shape) fTy)) (ctxLiftRel_push1 ev ((ctx.push shape).push fTy) ihTy))
    simpa [lift] using semTyped_lift hWF.closed hpos hrelP
  have hv2_a : SemTyped env ev cSt (.var 2) (lift shape 3 0) := by
    refine .var ?_
    rw [ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]
    simp only [Option.map_some]
    rw [lift_lift shape 1 1 0 0 (by omega) (by omega), lift_lift shape 2 1 0 0 (by omega) (by omega)]
  have hposSub : SemTyped env ev cSt (subst (lift pos 3 1) (.var 2)) (.sort l2) := by
    simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hpos3 hv2_a
  have hwfSupTy : SemIsType env ev cSt
      (.pi (subst (lift pos 3 1) (.var 2)) (lift (.w (lift shape 3 0) (lift pos 3 1)) 1 0)) :=
    .ofSort (max_le3 hl2 (max_le3 hl1 hl2))
      (.pi hl2 (max_le3 hl1 hl2) hposSub (semTyped_weaken1 hWF.closed (.w hl1 hl2 hsh3 hpos3)))
  have hv1_fSt : SemTyped env ev cSt (.var 1)
      (.pi (subst (lift pos 3 1) (.var 2)) (lift (.w (lift shape 3 0) (lift pos 3 1)) 1 0)) := by
    have hvar : SemTyped env ev cSt (.var 1) (.pi (lift pos 2 0) (lift wTy 4 0)) := by
      refine .var ?_
      rw [ctx_lookup_push_succ, ctx_lookup_push_zero]
      simp only [Option.map_some, fTy]
      rw [lift_lift fTy 1 1 0 0 (Nat.le_refl _) (Nat.zero_le _)]
      have h2ne : (2 == 0) = false := rfl
      simp only [fTy, lift, h2ne, Bool.false_eq_true, ↓reduceIte]
      congr 2; rw [lift_lift wTy 2 2 0 1 (by omega) (by omega)]
    refine .convSem hvar hwfSupTy (fun ρ _ => ?_)
    simp only [evalT]
    refine cPi_congr ?_ (fun x _ => ?_)
    · rw [evalT_lift, evalT_subst, evalT_lift, dropAt_cons, show evalT ev (.var 2) ρ = ρ 2 from rfl]
      rw [consEnv_dropAt_succ 2 ρ]
    · simp only [evalT_lift, dropAt_succ_zero_cons, dropAt_zero, wTy, evalT]
      refine cW_congr rfl (fun y _ => ?_)
      rw [dropAt_cons]
  have hsup : SemTyped env ev cSt (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1)) (lift wTy 3 0) := by
    have h := SemTyped.sup hl1 hl2 hsh3 hpos3 hv2_a hv1_fSt
    have h3ne : (3 == 0) = false := rfl
    simpa [wTy, lift, h3ne] using h
  have hstTy : SemIsType env ev cSt stTy :=
    .ofSort hlm (by simpa [stTy, subst, substAt] using semTyped_subst hWF.closed hWF.sat hmSt hsup)
  exact ⟨hwf3, hstTy⟩

private theorem elimWf_wf {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    {ctx : Ctx} {l : Level} {shape arity m : Expr} {lm : Level}
    (hwf : SemCtxWF env ev ctx) (hwfTy : SemIsType env ev ctx (.wf l shape arity))
    (hlm : lm ≤ 3) (hm : SemTyped env ev (ctx.push (.wf l shape arity)) m (.sort lm)) :
    let wfTy := Expr.wf l shape arity
    let csTy := mkVec l (lift wfTy 1 0) arity
    let ihTy := Expr.pi (mkFin (lift arity 1 0))
      (subst (lift m 3 1) (mkNth l (lift wfTy 3 0) (lift arity 2 0) (.var 1) (.var 0)))
    let stTy := subst (lift m 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))
    SemCtxWF env ev (((ctx.push shape).push csTy).push ihTy) ∧
    SemIsType env ev (((ctx.push shape).push csTy).push ihTy) stTy := by
  obtain ⟨hl, hsh, har⟩ := semIsType_wf_inv hwfTy
  have hl3 : l ≤ 3 := le2_to_le3 hl
  have h03 : (0 : Level) ≤ 3 := by decide
  let wfTy := Expr.wf l shape arity
  let csTy := mkVec l (lift wfTy 1 0) arity
  let ihTy := Expr.pi (mkFin (lift arity 1 0))
    (subst (lift m 3 1) (mkNth l (lift wfTy 3 0) (lift arity 2 0) (.var 1) (.var 0)))
  let stTy := subst (lift m 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))
  have hwf0 : SemTyped env ev ctx wfTy (.sort l) := .wf hl hsh har
  have hwf1 := semCtxWF_push hWF.closed hwf hl3 hsh
  have hwf_w1 : SemTyped env ev (ctx.push shape) (lift wfTy 1 0) (.sort l) := by
    simpa [lift] using semTyped_weaken1 hWF.closed (A := shape) hwf0
  have hcsTy : SemTyped env ev (ctx.push shape) csTy (.sort l) :=
    semTyped_mkVec hWF.closed hl hwf_w1 har
  have hwf2 := semCtxWF_push hWF.closed hwf1 hl3 hcsTy
  have har1 : SemTyped env ev ((ctx.push shape).push csTy) (lift arity 1 0) .nat := by
    simpa [lift] using semTyped_weaken1 hWF.closed (A := csTy) har
  have hfin1 : SemTyped env ev ((ctx.push shape).push csTy) (mkFin (lift arity 1 0)) (.sort 0) :=
    semTyped_mkFin har1
  let c3 := ((ctx.push shape).push csTy).push (mkFin (lift arity 1 0))
  have hrel3 : CtxLiftRel ev 3 1 (ctx.push wfTy) (c3.push (lift wfTy 3 0)) :=
    ctxLiftRel_push (ctxLiftRel_comp0 (ctxLiftRel_comp0 (ctxLiftRel_push1 ev ctx shape)
      (ctxLiftRel_push1 ev (ctx.push shape) csTy)) (ctxLiftRel_push1 ev ((ctx.push shape).push csTy) (mkFin (lift arity 1 0))))
  have hm3 : SemTyped env ev (c3.push (lift wfTy 3 0)) (lift m 3 1) (.sort lm) := by
    simpa [lift] using semTyped_lift hWF.closed hm hrel3
  have hwf_c3 : SemTyped env ev c3 (lift wfTy 3 0) (.sort l) := by
    simpa [lift] using semTyped_weaken3 hWF.closed (A := shape) (B := csTy) (C := mkFin (lift arity 1 0)) hwf0
  have har_c3 : SemTyped env ev c3 (lift arity 2 0) .nat := by
    simpa [lift] using semTyped_weaken2 hWF.closed (A := csTy) (B := mkFin (lift arity 1 0)) har
  have hv1_cs : SemTyped env ev c3 (.var 1) (mkVec l (lift wfTy 3 0) (lift arity 2 0)) := by
    refine .var ?_
    rw [ctx_lookup_push_succ, ctx_lookup_push_zero]
    simp only [Option.map_some, csTy]
    rw [lift_lift csTy 1 1 0 0 (Nat.le_refl _) (Nat.zero_le _), lift_mkVec,
        lift_lift wfTy 1 2 0 0 (by omega) (by omega)]
  have hv0_idx : SemTyped env ev c3 (.var 0) (mkFin (lift arity 2 0)) := by
    refine .var ?_
    rw [ctx_lookup_push_zero, lift_mkFin, lift_lift arity 1 1 0 0 (Nat.le_refl _) (Nat.zero_le _)]
  have hnth : SemTyped env ev c3 (mkNth l (lift wfTy 3 0) (lift arity 2 0) (.var 1) (.var 0)) (lift wfTy 3 0) :=
    semTyped_mkNth hWF.closed hWF.sat hl hwf_c3 har_c3 hv1_cs hv0_idx
  have hihCod : SemTyped env ev c3
      (subst (lift m 3 1) (mkNth l (lift wfTy 3 0) (lift arity 2 0) (.var 1) (.var 0))) (.sort lm) := by
    simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hm3 hnth
  have hihTy : SemTyped env ev ((ctx.push shape).push csTy) ihTy (.sort (max 0 lm)) :=
    .pi h03 hlm hfin1 hihCod
  have hwf3 := semCtxWF_push hWF.closed hwf2 (max_le3 h03 hlm) hihTy
  let cSt := ((ctx.push shape).push csTy).push ihTy
  have hrelSt : CtxLiftRel ev 3 1 (ctx.push wfTy) (cSt.push (lift wfTy 3 0)) :=
    ctxLiftRel_push (ctxLiftRel_comp0 (ctxLiftRel_comp0 (ctxLiftRel_push1 ev ctx shape)
      (ctxLiftRel_push1 ev (ctx.push shape) csTy)) (ctxLiftRel_push1 ev ((ctx.push shape).push csTy) ihTy))
  have hmSt : SemTyped env ev (cSt.push (lift wfTy 3 0)) (lift m 3 1) (.sort lm) := by
    simpa [lift] using semTyped_lift hWF.closed hm hrelSt
  have hsh3 : SemTyped env ev cSt (lift shape 3 0) (.sort l) := by
    simpa [lift] using semTyped_weaken3 hWF.closed (A := shape) (B := csTy) (C := ihTy) hsh
  have har3 : SemTyped env ev (cSt.push (lift shape 3 0)) (lift arity 3 1) .nat := by
    have hrelA : CtxLiftRel ev 3 1 (ctx.push shape) (cSt.push (lift shape 3 0)) :=
      ctxLiftRel_push (ctxLiftRel_comp0 (ctxLiftRel_comp0 (ctxLiftRel_push1 ev ctx shape)
        (ctxLiftRel_push1 ev (ctx.push shape) csTy)) (ctxLiftRel_push1 ev ((ctx.push shape).push csTy) ihTy))
    simpa [lift] using semTyped_lift hWF.closed har hrelA
  have hv2_a : SemTyped env ev cSt (.var 2) (lift shape 3 0) := by
    refine .var ?_
    rw [ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]
    simp only [Option.map_some]
    rw [lift_lift shape 1 1 0 0 (by omega) (by omega), lift_lift shape 2 1 0 0 (by omega) (by omega)]
  have harSub : SemTyped env ev cSt (subst (lift arity 3 1) (.var 2)) .nat := by
    simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat har3 hv2_a
  have hvecExp : SemIsType env ev cSt
      (mkVec l (.wf l (lift shape 3 0) (lift arity 3 1)) (subst (lift arity 3 1) (.var 2))) :=
    .ofSort hl3 (semTyped_mkVec hWF.closed hl (.wf hl hsh3 har3) harSub)
  have hv1_csSt : SemTyped env ev cSt (.var 1)
      (mkVec l (.wf l (lift shape 3 0) (lift arity 3 1)) (subst (lift arity 3 1) (.var 2))) := by
    have hvar : SemTyped env ev cSt (.var 1) (mkVec l (lift wfTy 3 0) (lift arity 2 0)) := by
      refine .var ?_
      rw [ctx_lookup_push_succ, ctx_lookup_push_zero]
      simp only [Option.map_some, csTy]
      rw [lift_lift csTy 1 1 0 0 (Nat.le_refl _) (Nat.zero_le _), lift_mkVec,
          lift_lift wfTy 1 2 0 0 (by omega) (by omega)]
    refine .convSem hvar hvecExp (fun ρ hρ => ?_)
    have hnat := semTyped_evalT hWF.sat harSub hρ
    simp only [evalT, El_cNat] at hnat
    rcases mem_natSet.mp hnat with ⟨n, hn⟩
    have harEq : evalT ev (lift arity 2 0) ρ = evalT ev (subst (lift arity 3 1) (.var 2)) ρ := by
      rw [evalT_lift, evalT_subst, evalT_lift, dropAt_cons, show evalT ev (.var 2) ρ = ρ 2 from rfl,
          consEnv_dropAt_succ 2 ρ]
    have hwfEq : evalT ev wfTy (dropAt 3 0 ρ) =
        cWf l (evalT ev shape (dropAt 3 0 ρ)) (fun a => evalT ev arity (dropAt 3 1 (consEnv a ρ))) := by
      simp only [wfTy, evalT]
      exact cWf_congr rfl (fun a _ => by rw [dropAt_cons])
    have hn0 : evalT ev (lift arity 2 0) ρ = natOfNat n := harEq.trans hn
    simp only [mkVec, evalT, hn, hn0, evalT_lift, dropAt_succ_zero_cons, dropAt_zero, consEnv]
    clear hn hn0 hnat harEq
    induction n with
    | zero => rw [elimNatSet_zero, elimNatSet_zero]
    | succ k ihk =>
      change elimNatSet _ _ (succSet (natOfNat k)) = elimNatSet _ _ (succSet (natOfNat k))
      rw [elimNatSet_succ, elimNatSet_succ]
      exact cSigma_congr hwfEq (fun _ _ => ihk)
  have hsupf : SemTyped env ev cSt (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1)) (lift wfTy 3 0) := by
    have h := SemTyped.supf hl hsh3 har3 hv2_a hv1_csSt
    have h3ne : (3 == 0) = false := rfl
    simpa [wfTy, lift, h3ne] using h
  have hstTy : SemIsType env ev cSt stTy :=
    .ofSort hlm (by simpa [stTy, subst, substAt] using semTyped_subst hWF.closed hWF.sat hmSt hsupf)
  exact ⟨hwf3, hstTy⟩

-- ---- Recursive eliminator congruence helpers for `eqNeutral` ----

private theorem elimNatSet_congr {ev : EnvVal} {ctx : Ctx} {m b1 b2 st1 st2 : Expr} {ρ : LocalEnv}
    (_hρ : CtxSatT ev ctx ρ)
    (hb_mem : evalT ev b1 ρ ∈' El (evalT ev m (consEnv (natOfNat 0) ρ)))
    (hb_eq : evalT ev b1 ρ = evalT ev b2 ρ)
    (hst_mem : ∀ k ih, ih ∈' El (evalT ev m (consEnv (natOfNat k) ρ)) →
      evalT ev st1 (consEnv ih (consEnv (natOfNat k) ρ)) ∈' El (evalT ev m (consEnv (natOfNat (k + 1)) ρ)))
    (hst_eq : ∀ k ih, ih ∈' El (evalT ev m (consEnv (natOfNat k) ρ)) →
      evalT ev st1 (consEnv ih (consEnv (natOfNat k) ρ)) = evalT ev st2 (consEnv ih (consEnv (natOfNat k) ρ))) :
    ∀ n, elimNatSet (evalT ev b1 ρ) (fun k ih => evalT ev st1 (consEnv ih (consEnv k ρ))) (natOfNat n) ∈'
           El (evalT ev m (consEnv (natOfNat n) ρ)) ∧
         elimNatSet (evalT ev b1 ρ) (fun k ih => evalT ev st1 (consEnv ih (consEnv k ρ))) (natOfNat n) =
           elimNatSet (evalT ev b2 ρ) (fun k ih => evalT ev st2 (consEnv ih (consEnv k ρ))) (natOfNat n) := by
  intro n
  induction n with
  | zero =>
    rw [elimNatSet_zero, elimNatSet_zero]
    exact ⟨hb_mem, hb_eq⟩
  | succ k ihk =>
    have h1 : elimNatSet (evalT ev b1 ρ) (fun j ih => evalT ev st1 (consEnv ih (consEnv j ρ))) (natOfNat (k + 1)) =
        evalT ev st1 (consEnv (elimNatSet (evalT ev b1 ρ) (fun j ih => evalT ev st1 (consEnv ih (consEnv j ρ))) (natOfNat k))
          (consEnv (natOfNat k) ρ)) := elimNatSet_succ _ _ _
    have h2 : elimNatSet (evalT ev b2 ρ) (fun j ih => evalT ev st2 (consEnv ih (consEnv j ρ))) (natOfNat (k + 1)) =
        evalT ev st2 (consEnv (elimNatSet (evalT ev b2 ρ) (fun j ih => evalT ev st2 (consEnv ih (consEnv j ρ))) (natOfNat k))
          (consEnv (natOfNat k) ρ)) := elimNatSet_succ _ _ _
    rw [h1, h2, ← ihk.2]
    exact ⟨hst_mem k _ ihk.1, hst_eq k _ ihk.1⟩

private theorem elimWSet_congr {ev : EnvVal} {shape pos m st1 st2 : Expr} {ρ : LocalEnv}
    (hst_mem : ∀ a f ih, a ∈' El (evalT ev shape ρ) →
      f ∈' piSet (El (evalT ev pos (consEnv a ρ)))
        (fun _ => wSet (El (evalT ev shape ρ)) (fun x => El (evalT ev pos (consEnv x ρ)))) →
      ih ∈' piSet (El (evalT ev pos (consEnv a ρ))) (fun b => El (evalT ev m (consEnv (appSet f b) ρ))) →
      evalT ev st1 (consEnv ih (consEnv f (consEnv a ρ))) ∈' El (evalT ev m (consEnv (pairSet a f) ρ)))
    (hst_eq : ∀ a f ih, a ∈' El (evalT ev shape ρ) →
      f ∈' piSet (El (evalT ev pos (consEnv a ρ)))
        (fun _ => wSet (El (evalT ev shape ρ)) (fun x => El (evalT ev pos (consEnv x ρ)))) →
      ih ∈' piSet (El (evalT ev pos (consEnv a ρ))) (fun b => El (evalT ev m (consEnv (appSet f b) ρ))) →
      evalT ev st1 (consEnv ih (consEnv f (consEnv a ρ))) = evalT ev st2 (consEnv ih (consEnv f (consEnv a ρ)))) :
    ∀ z, z ∈' wSet (El (evalT ev shape ρ)) (fun x => El (evalT ev pos (consEnv x ρ))) →
      elimWSet (fun a f ih => evalT ev st1 (consEnv ih (consEnv f (consEnv a ρ)))) z ∈'
        El (evalT ev m (consEnv z ρ)) ∧
      elimWSet (fun a f ih => evalT ev st1 (consEnv ih (consEnv f (consEnv a ρ)))) z =
        elimWSet (fun a f ih => evalT ev st2 (consEnv ih (consEnv f (consEnv a ρ)))) z := by
  intro z hz
  refine wSet_ind (fun z =>
      elimWSet (fun a f ih => evalT ev st1 (consEnv ih (consEnv f (consEnv a ρ)))) z ∈'
        El (evalT ev m (consEnv z ρ)) ∧
      elimWSet (fun a f ih => evalT ev st1 (consEnv ih (consEnv f (consEnv a ρ)))) z =
        elimWSet (fun a f ih => evalT ev st2 (consEnv ih (consEnv f (consEnv a ρ)))) z) ?_ z hz
  intro a ha f hf ih
  have hdom : domSet f = El (evalT ev pos (consEnv a ρ)) := by
    rcases mem_piSet.mp hf with ⟨g, _, rfl⟩; exact domSet_lamSet _ _
  rw [elimWSet_pairSet, elimWSet_pairSet, hdom]
  have hih_mem : lamSet (El (evalT ev pos (consEnv a ρ)))
      (fun b => elimWSet (fun a f ih => evalT ev st1 (consEnv ih (consEnv f (consEnv a ρ)))) (appSet f b)) ∈'
      piSet (El (evalT ev pos (consEnv a ρ))) (fun b => El (evalT ev m (consEnv (appSet f b) ρ))) :=
    lamSet_mem_piSet fun b hb => (ih b hb).1
  have hih_eq : lamSet (El (evalT ev pos (consEnv a ρ)))
      (fun b => elimWSet (fun a f ih => evalT ev st1 (consEnv ih (consEnv f (consEnv a ρ)))) (appSet f b)) =
      lamSet (El (evalT ev pos (consEnv a ρ)))
      (fun b => elimWSet (fun a f ih => evalT ev st2 (consEnv ih (consEnv f (consEnv a ρ)))) (appSet f b)) :=
    lamSet_congr rfl fun b hb => (ih b hb).2
  rw [← hih_eq]
  exact ⟨hst_mem a f _ ha hf hih_mem, hst_eq a f _ ha hf hih_mem⟩

private theorem elimWfSet_congr {ev : EnvVal} {shape arity m st1 st2 : Expr} {ρ : LocalEnv}
    (har_nat : ∀ a, a ∈' El (evalT ev shape ρ) → evalT ev arity (consEnv a ρ) ∈' natSet)
    (hst_mem : ∀ a cs ih n, a ∈' El (evalT ev shape ρ) →
      evalT ev arity (consEnv a ρ) = natOfNat n →
      cs ∈' vecSet (wfSet (El (evalT ev shape ρ)) (fun x => toNatSet (evalT ev arity (consEnv x ρ)))) n →
      ih ∈' piSet (finSet n) (fun idx => El (evalT ev m (consEnv (nthSet n cs idx) ρ))) →
      evalT ev st1 (consEnv ih (consEnv cs (consEnv a ρ))) ∈' El (evalT ev m (consEnv (pairSet a cs) ρ)))
    (hst_eq : ∀ a cs ih n, a ∈' El (evalT ev shape ρ) →
      evalT ev arity (consEnv a ρ) = natOfNat n →
      cs ∈' vecSet (wfSet (El (evalT ev shape ρ)) (fun x => toNatSet (evalT ev arity (consEnv x ρ)))) n →
      ih ∈' piSet (finSet n) (fun idx => El (evalT ev m (consEnv (nthSet n cs idx) ρ))) →
      evalT ev st1 (consEnv ih (consEnv cs (consEnv a ρ))) = evalT ev st2 (consEnv ih (consEnv cs (consEnv a ρ)))) :
    ∀ z, z ∈' wfSet (El (evalT ev shape ρ)) (fun x => toNatSet (evalT ev arity (consEnv x ρ))) →
      elimWfSet (fun a cs ih => evalT ev st1 (consEnv ih (consEnv cs (consEnv a ρ)))) z ∈'
        El (evalT ev m (consEnv z ρ)) ∧
      elimWfSet (fun a cs ih => evalT ev st1 (consEnv ih (consEnv cs (consEnv a ρ)))) z =
        elimWfSet (fun a cs ih => evalT ev st2 (consEnv ih (consEnv cs (consEnv a ρ)))) z := by
  intro z hz
  refine wfSet_ind (fun z =>
      elimWfSet (fun a cs ih => evalT ev st1 (consEnv ih (consEnv cs (consEnv a ρ)))) z ∈'
        El (evalT ev m (consEnv z ρ)) ∧
      elimWfSet (fun a cs ih => evalT ev st1 (consEnv ih (consEnv cs (consEnv a ρ)))) z =
        elimWfSet (fun a cs ih => evalT ev st2 (consEnv ih (consEnv cs (consEnv a ρ)))) z) ?_ z hz
  intro a ha cs hcs ih
  rcases mem_natSet.mp (har_nat a ha) with ⟨n, hn⟩
  have hto : toNatSet (evalT ev arity (consEnv a ρ)) = n := by rw [hn, toNatSet_natOfNat]
  rw [hto] at hcs ih
  rw [elimWfSet_pairSet, elimWfSet_pairSet, vecLen_of_mem_vecSet n cs hcs]
  have hih_mem : lamSet (finSet n)
      (fun idx => elimWfSet (fun a cs ih => evalT ev st1 (consEnv ih (consEnv cs (consEnv a ρ)))) (nthSet n cs idx)) ∈'
      piSet (finSet n) (fun idx => El (evalT ev m (consEnv (nthSet n cs idx) ρ))) :=
    lamSet_mem_piSet fun idx hidx => (ih idx hidx).1
  have hih_eq : lamSet (finSet n)
      (fun idx => elimWfSet (fun a cs ih => evalT ev st1 (consEnv ih (consEnv cs (consEnv a ρ)))) (nthSet n cs idx)) =
      lamSet (finSet n)
      (fun idx => elimWfSet (fun a cs ih => evalT ev st2 (consEnv ih (consEnv cs (consEnv a ρ)))) (nthSet n cs idx)) :=
    lamSet_congr rfl fun idx hidx => (ih idx hidx).2
  rw [← hih_eq]
  exact ⟨hst_mem a cs _ n ha hn hcs hih_mem, hst_eq a cs _ n ha hn hcs hih_mem⟩

private theorem nthSet_mem_vecSet {T : ZFSet.{4}} : ∀ (n : Nat) (cs idx : ZFSet.{4}),
    cs ∈' vecSet T n → idx ∈' finSet n → nthSet n cs idx ∈' T := by
  intro n
  induction n with
  | zero => intro _ _ _ hi; exact absurd hi mem_emptySet
  | succ k ih =>
    intro cs idx hcs hidx
    rcases mem_sigmaSet.mp hcs with ⟨hd, hhd, tl, htl, rfl⟩
    rcases mem_sumSet.mp hidx with ⟨_, _, rfl⟩ | ⟨i', hi', rfl⟩
    · simp [nthSet, caseSet_inl, fstSet_pairSet]; exact hhd
    · simp [nthSet, caseSet_inr, sndSet_pairSet]; exact ih tl i' htl hi'

-- ---- Step 7: `eqNeutral` ----

private theorem step_eqNeutral {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    (fuel' : Nat) (ih : ∀ m, m < fuel' + 1 → SemSoundAt env ev m) :
    ∀ ctx a b ty (rem : { r : Nat // r ≤ fuel' + 1 }),
      SemCtxWF env ev ctx → SemWFExpr env ev ctx a → SemWFExpr env ev ctx b →
      eqNeutral env ctx a b (fuel' + 1) = .ok (some ty, rem) →
      SemTyped env ev ctx a ty ∧ SemTyped env ev ctx b ty ∧
      ∀ ρ, CtxSatT ev ctx ρ → evalT ev a ρ = evalT ev b ρ := by
  intro ctx a b ty rem hwf ha hb hcall
  unfold eqNeutral at hcall
  split at hcall
  · -- var
    rename_i i j
    by_cases hij : (i == j) = true
    · simp only [hij, ↓reduceIte] at hcall
      have heq : i = j := beq_iff_eq.mp hij
      subst heq
      have hlk := okFuel_inv hcall
      exact ⟨.var hlk, .var hlk, fun _ _ => rfl⟩
    · simp only [hij] at hcall; cases okFuel_inv hcall
  · -- const
    rename_i c1 c2
    by_cases hc : (c1 == c2) = true
    · simp only [hc, ↓reduceIte] at hcall
      have heq : c1 = c2 := beq_iff_eq.mp hc
      subst heq
      have hmap := okFuel_inv hcall
      cases hg : env.get c1 with
      | none => rw [hg] at hmap; cases hmap
      | some d =>
        rw [hg] at hmap; cases hmap
        exact ⟨.const hg, .const hg, fun _ _ => rfl⟩
    · simp only [hc] at hcall; cases okFuel_inv hcall
  · -- app
    rename_i f1 a1 f2 a2
    obtain ⟨_, haT⟩ := semWFExpr_to_typed ha (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, hbT⟩ := semWFExpr_to_typed hb (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, ⟨d1, c1, hf1, ha1, rfl⟩, _⟩ := semTyped_peel haT
    obtain ⟨_, ⟨d2, c2, hf2, ha2, rfl⟩, _⟩ := semTyped_peel hbT
    cases hfn : eqNeutral env ctx f1 f2 fuel' with
    | error err => rw [hfn] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨fTyOpt, ⟨r1, hr1⟩⟩
      rw [hfn] at hcall; dsimp only at hcall
      obtain ⟨rem1, h1⟩ := liftRes_inv hcall
      cases fTyOpt with
      | none => cases okFuel_inv h1
      | some fTy =>
        dsimp only at h1
        obtain ⟨hf1_t, hf2_t, hfeq⟩ := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.1 ctx f1 f2 fTy ⟨r1, hr1⟩ hwf
          (Or.inr ⟨_, hf1⟩) (Or.inr ⟨_, hf2⟩) hfn
        cases hwfTy : whnf env fTy true r1 with
        | error err => rw [hwfTy] at h1; cases h1
        | ok p2 =>
          rcases p2 with ⟨fTyW, ⟨r2, hr2⟩⟩
          rw [hwfTy] at h1; dsimp only at h1
          obtain ⟨rem2, h2⟩ := liftRes_inv h1
          obtain ⟨hfTyW, hfTyEq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hf1_t) true hwfTy
          cases fTyW with
          | pi dom cod =>
            dsimp only at h2
            obtain ⟨⟨ld, hld, hdom⟩, _⟩ := semIsType_pi_inv hfTyW
            have hf1' : SemTyped env ev ctx f1 (.pi dom cod) := .convSem hf1_t hfTyW hfTyEq
            have hf2' : SemTyped env ev ctx f2 (.pi dom cod) := .convSem hf2_t hfTyW hfTyEq
            have ha1' : SemTyped env ev ctx a1 dom := .convSem ha1 (.ofSort hld hdom) (fun ρ hρ =>
              (semTyped_type_compat hWF.sat hf1 hf1' hρ).pi_inv.1)
            have ha2' : SemTyped env ev ctx a2 dom := .convSem ha2 (.ofSort hld hdom) (fun ρ hρ =>
              (semTyped_type_compat hWF.sat hf2 hf2' hρ).pi_inv.1)
            cases haEq : isDefEq env ctx a1 a2 dom r2 with
            | error err => rw [haEq] at h2; cases h2
            | ok p3 =>
              rcases p3 with ⟨eqA, ⟨r3, hr3⟩⟩
              rw [haEq] at h2; dsimp only at h2
              obtain ⟨_, h3⟩ := liftRes_inv h2
              cases eqA with
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at h3; cases okFuel_inv h3
              | true =>
                simp only [↓reduceIte] at h3
                cases okFuel_inv h3
                have hA := (ih r2 (by omega)).2.1 ctx a1 a2 dom ⟨r3, hr3⟩ hwf ha1' ha2' haEq
                have ht1 : SemTyped env ev ctx (.app f1 a1) (subst cod a1) := .app hf1' ha1'
                have ht2 : SemTyped env ev ctx (.app f2 a2) (subst cod a1) :=
                  .convSem (.app hf2' ha2') (semTyped_validity hWF hwf ht1)
                    (fun ρ hρ => by rw [evalT_subst, evalT_subst, hA ρ hρ])
                exact ⟨ht1, ht2, fun ρ hρ => by simp only [evalT, hfeq ρ hρ, hA ρ hρ]⟩
          | _ => cases okFuel_inv h2
  · -- fst
    rename_i p1 p2
    obtain ⟨_, haT⟩ := semWFExpr_to_typed ha (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, hbT⟩ := semWFExpr_to_typed hb (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, ⟨_, _, hp1, rfl⟩, _⟩ := semTyped_peel haT
    obtain ⟨_, ⟨_, _, hp2, rfl⟩, _⟩ := semTyped_peel hbT
    cases hpn : eqNeutral env ctx p1 p2 fuel' with
    | error err => rw [hpn] at hcall; cases hcall
    | ok q1 =>
      rcases q1 with ⟨pTyOpt, ⟨r1, hr1⟩⟩
      rw [hpn] at hcall; dsimp only at hcall
      obtain ⟨rem1, h1⟩ := liftRes_inv hcall
      cases pTyOpt with
      | none => cases okFuel_inv h1
      | some pTy =>
        dsimp only at h1
        obtain ⟨hp1_t, hp2_t, hpeq⟩ := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.1 ctx p1 p2 pTy ⟨r1, hr1⟩ hwf
          (Or.inr ⟨_, hp1⟩) (Or.inr ⟨_, hp2⟩) hpn
        cases hwp : whnf env pTy true r1 with
        | error err => rw [hwp] at h1; cases h1
        | ok q2 =>
          rcases q2 with ⟨pTyW, ⟨r2, hr2⟩⟩
          rw [hwp] at h1; dsimp only at h1
          obtain ⟨_, h2⟩ := liftRes_inv h1
          obtain ⟨hpTyW, hpTyEq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hp1_t) true hwp
          cases pTyW with
          | sigma fstTy sndTy =>
            cases okFuel_inv h2
            exact ⟨.fst (.convSem hp1_t hpTyW hpTyEq), .fst (.convSem hp2_t hpTyW hpTyEq),
                   fun ρ hρ => by simp only [evalT, hpeq ρ hρ]⟩
          | _ => cases okFuel_inv h2
  · -- snd
    rename_i p1 p2
    obtain ⟨_, haT⟩ := semWFExpr_to_typed ha (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, hbT⟩ := semWFExpr_to_typed hb (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, ⟨_, _, hp1, rfl⟩, _⟩ := semTyped_peel haT
    obtain ⟨_, ⟨_, _, hp2, rfl⟩, _⟩ := semTyped_peel hbT
    cases hpn : eqNeutral env ctx p1 p2 fuel' with
    | error err => rw [hpn] at hcall; cases hcall
    | ok q1 =>
      rcases q1 with ⟨pTyOpt, ⟨r1, hr1⟩⟩
      rw [hpn] at hcall; dsimp only at hcall
      obtain ⟨rem1, h1⟩ := liftRes_inv hcall
      cases pTyOpt with
      | none => cases okFuel_inv h1
      | some pTy =>
        dsimp only at h1
        obtain ⟨hp1_t, hp2_t, hpeq⟩ := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.1 ctx p1 p2 pTy ⟨r1, hr1⟩ hwf
          (Or.inr ⟨_, hp1⟩) (Or.inr ⟨_, hp2⟩) hpn
        cases hwp : whnf env pTy true r1 with
        | error err => rw [hwp] at h1; cases h1
        | ok q2 =>
          rcases q2 with ⟨pTyW, ⟨r2, hr2⟩⟩
          rw [hwp] at h1; dsimp only at h1
          obtain ⟨_, h2⟩ := liftRes_inv h1
          obtain ⟨hpTyW, hpTyEq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hp1_t) true hwp
          cases pTyW with
          | sigma fstTy sndTy =>
            cases okFuel_inv h2
            have ht1 : SemTyped env ev ctx (.snd p1) (subst sndTy (.fst p1)) := .snd (.convSem hp1_t hpTyW hpTyEq)
            have ht2 : SemTyped env ev ctx (.snd p2) (subst sndTy (.fst p1)) :=
              .convSem (.snd (.convSem hp2_t hpTyW hpTyEq)) (semTyped_validity hWF hwf ht1)
                (fun ρ hρ => by rw [evalT_subst, evalT_subst]; simp only [evalT, hpeq ρ hρ])
            exact ⟨ht1, ht2, fun ρ hρ => by simp only [evalT, hpeq ρ hρ]⟩
          | _ => cases okFuel_inv h2
  · -- elimEmpty
    rename_i m1 s1 m2 s2
    obtain ⟨_, haT⟩ := semWFExpr_to_typed ha (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, hbT⟩ := semWFExpr_to_typed hb (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, ⟨ls1, lm1, hls1, hlm1, hs1, hm1, rfl⟩, _⟩ := semTyped_peel haT
    obtain ⟨_, ⟨ls2, lm2, hls2, hlm2, hs2, hm2, rfl⟩, _⟩ := semTyped_peel hbT
    cases hsn : eqNeutral env ctx s1 s2 fuel' with
    | error err => rw [hsn] at hcall; cases hcall
    | ok q1 =>
      rcases q1 with ⟨sTyOpt, ⟨r1, hr1⟩⟩
      rw [hsn] at hcall; dsimp only at hcall
      obtain ⟨rem1, h1⟩ := liftRes_inv hcall
      cases sTyOpt with
      | none => cases okFuel_inv h1
      | some sTy =>
        dsimp only at h1
        obtain ⟨hs1_t, hs2_t, hsEq⟩ := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.1 ctx s1 s2 sTy ⟨r1, hr1⟩ hwf
          (Or.inr ⟨_, hs1⟩) (Or.inr ⟨_, hs2⟩) hsn
        cases hws : whnf env sTy true r1 with
        | error err => rw [hws] at h1; cases h1
        | ok q2 =>
          rcases q2 with ⟨sTyW, ⟨r2, hr2⟩⟩
          rw [hws] at h1; dsimp only at h1
          obtain ⟨rem2, h2⟩ := liftRes_inv h1
          obtain ⟨hsTyW, hsTyEq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hs1_t) true hws
          cases sTyW with
          | empty ls =>
            dsimp only at h2
            have hls := semIsType_empty_inv hsTyW
            have hs1' : SemTyped env ev ctx s1 (.empty ls) := .convSem hs1_t hsTyW hsTyEq
            have hs2' : SemTyped env ev ctx s2 (.empty ls) := .convSem hs2_t hsTyW hsTyEq
            have hm1' : SemTyped env ev (ctx.push (.empty ls)) m1 (.sort lm1) :=
              semTyped_ctx_push_conv hWF.closed hm1 (.ofSort hls1 (.empty hls1)) (fun ρ hρ =>
                ((semTyped_type_compat hWF.sat hs1 hs1' hρ).eq_of_ne
                  (fun _ => tag_ne (by decide)) (fun _ _ => tag_ne (by decide))).symm)
            have hm2' : SemTyped env ev (ctx.push (.empty ls)) m2 (.sort lm2) :=
              semTyped_ctx_push_conv hWF.closed hm2 (.ofSort hls2 (.empty hls2)) (fun ρ hρ =>
                ((semTyped_type_compat hWF.sat hs2 hs2' hρ).eq_of_ne
                  (fun _ => tag_ne (by decide)) (fun _ _ => tag_ne (by decide))).symm)
            cases hmEq : isDefEqTy env (ctx.push (.empty ls)) m1 m2 r2 with
            | error err => rw [hmEq] at h2; cases h2
            | ok q3 =>
              rcases q3 with ⟨eqM, ⟨r3, hr3⟩⟩
              rw [hmEq] at h2; dsimp only at h2
              obtain ⟨_, h3⟩ := liftRes_inv h2
              cases eqM with
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at h3; cases okFuel_inv h3
              | true =>
                simp only [↓reduceIte] at h3
                cases okFuel_inv h3
                have ht1 : SemTyped env ev ctx (.elimEmpty m1 s1) (subst m1 s1) := .elimEmpty hls hlm1 hs1' hm1'
                have ht2 : SemTyped env ev ctx (.elimEmpty m2 s2) (subst m1 s1) :=
                  .convSem (.elimEmpty hls hlm2 hs2' hm2') (semTyped_validity hWF hwf ht1) (fun ρ hρ => by
                    have hmem := semTyped_evalT hWF.sat hs1' hρ
                    simp only [evalT, El_cEmpty] at hmem
                    exact absurd hmem mem_emptySet)
                exact ⟨ht1, ht2, fun _ _ => rfl⟩
          | _ => cases okFuel_inv h2
  · -- elimSEmpty
    rename_i m1 s1 m2 s2
    obtain ⟨_, haT⟩ := semWFExpr_to_typed ha (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, hbT⟩ := semWFExpr_to_typed hb (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, ⟨ls1, lm1, hls1, hlm1, hs1, hm1, rfl⟩, _⟩ := semTyped_peel haT
    obtain ⟨_, ⟨ls2, lm2, hls2, hlm2, hs2, hm2, rfl⟩, _⟩ := semTyped_peel hbT
    cases hi1 : infer env ctx s1 fuel' with
    | error err => rw [hi1] at hcall; cases hcall
    | ok q1 =>
      rcases q1 with ⟨t1, ⟨r1, hr1⟩⟩
      rw [hi1] at hcall; dsimp only at hcall
      obtain ⟨rem1, h1⟩ := liftRes_inv hcall
      have hs1_t := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.2.2 ctx s1 t1 ⟨r1, hr1⟩ hwf (semTyped_levelsWithin hs1) hi1
      cases hw1 : whnf env t1 true r1 with
      | error err => rw [hw1] at h1; cases h1
      | ok q2 =>
        rcases q2 with ⟨t1W, ⟨r2, hr2⟩⟩
        rw [hw1] at h1; dsimp only at h1
        obtain ⟨rem2, h2⟩ := liftRes_inv h1
        obtain ⟨ht1W, ht1Eq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hs1_t) true hw1
        cases hi2 : infer env ctx s2 r2 with
        | error err => rw [hi2] at h2; cases h2
        | ok q3 =>
          rcases q3 with ⟨t2, ⟨r3, hr3⟩⟩
          rw [hi2] at h2; dsimp only at h2
          obtain ⟨rem3, h3⟩ := liftRes_inv h2
          have hs2_t := (ih r2 (by omega)).2.2.2.2.2.2.2.2.2 ctx s2 t2 ⟨r3, hr3⟩ hwf (semTyped_levelsWithin hs2) hi2
          cases hw2 : whnf env t2 true r3 with
          | error err => rw [hw2] at h3; cases h3
          | ok q4 =>
            rcases q4 with ⟨t2W, ⟨r4, hr4⟩⟩
            rw [hw2] at h3; dsimp only at h3
            obtain ⟨rem4, h4⟩ := liftRes_inv h3
            obtain ⟨ht2W, ht2Eq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hs2_t) true hw2
            split at h4
            · rename_i l1 l2
              cases hne : (l1 != l2) with
              | true => simp only [hne, ↓reduceIte] at h4; cases okFuel_inv h4
              | false =>
                simp only [hne, Bool.false_eq_true, ↓reduceIte] at h4
                have hlEq : l1 = l2 := bne_eq_false_iff_eq.mp hne
                subst hlEq
                have hl1 := semIsType_sEmpty_inv ht1W
                have hs1' : SemTyped env ev ctx s1 (.sEmpty l1) := .convSem hs1_t ht1W ht1Eq
                have hs2' : SemTyped env ev ctx s2 (.sEmpty l1) := .convSem hs2_t ht2W ht2Eq
                have hm1' : SemTyped env ev (ctx.push (.sEmpty l1)) m1 (.sort lm1) :=
                  semTyped_ctx_push_conv hWF.closed hm1 (.ofSort hls1 (.sEmpty hls1)) (fun ρ hρ =>
                    ((semTyped_type_compat hWF.sat hs1 hs1' hρ).eq_of_ne
                      (fun _ => tag_ne (by decide)) (fun _ _ => tag_ne (by decide))).symm)
                have hm2' : SemTyped env ev (ctx.push (.sEmpty l1)) m2 (.sort lm2) :=
                  semTyped_ctx_push_conv hWF.closed hm2 (.ofSort hls2 (.sEmpty hls2)) (fun ρ hρ =>
                    ((semTyped_type_compat hWF.sat hs2 hs2' hρ).eq_of_ne
                      (fun _ => tag_ne (by decide)) (fun _ _ => tag_ne (by decide))).symm)
                cases hmEq : isDefEqTy env (ctx.push (.sEmpty l1)) m1 m2 r4 with
                | error err => rw [hmEq] at h4; cases h4
                | ok q5 =>
                  rcases q5 with ⟨eqM, ⟨r5, hr5⟩⟩
                  rw [hmEq] at h4; dsimp only at h4
                  obtain ⟨_, h5⟩ := liftRes_inv h4
                  cases eqM with
                  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h5; cases okFuel_inv h5
                  | true =>
                    simp only [↓reduceIte] at h5
                    cases okFuel_inv h5
                    have ht1 : SemTyped env ev ctx (.elimSEmpty m1 s1) (subst m1 s1) := .elimSEmpty hl1 hlm1 hs1' hm1'
                    have ht2 : SemTyped env ev ctx (.elimSEmpty m2 s2) (subst m1 s1) :=
                      .convSem (.elimSEmpty hl1 hlm2 hs2' hm2') (semTyped_validity hWF hwf ht1) (fun ρ hρ => by
                        have hmem := semTyped_evalT hWF.sat hs1' hρ
                        simp only [evalT, El_cSEmpty] at hmem
                        exact absurd hmem mem_emptySet)
                    exact ⟨ht1, ht2, fun _ _ => rfl⟩
            · cases okFuel_inv h4
  · -- elimSquash
    rename_i m1 c1 s1 m2 c2 s2
    obtain ⟨_, haT⟩ := semWFExpr_to_typed ha (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, hbT⟩ := semWFExpr_to_typed hb (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, ⟨src1, lm1, hlm1, hs1, hm1, hc1, rfl⟩, _⟩ := semTyped_peel haT
    obtain ⟨_, ⟨src2, lm2, hlm2, hs2, hm2, hc2, rfl⟩, _⟩ := semTyped_peel hbT
    cases hi1 : infer env ctx s1 fuel' with
    | error err => rw [hi1] at hcall; cases hcall
    | ok q1 =>
      rcases q1 with ⟨t1, ⟨r1, hr1⟩⟩
      rw [hi1] at hcall; dsimp only at hcall
      obtain ⟨rem1, h1⟩ := liftRes_inv hcall
      have hs1_t := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.2.2 ctx s1 t1 ⟨r1, hr1⟩ hwf (semTyped_levelsWithin hs1) hi1
      cases hw1 : whnf env t1 true r1 with
      | error err => rw [hw1] at h1; cases h1
      | ok q2 =>
        rcases q2 with ⟨t1W, ⟨r2, hr2⟩⟩
        rw [hw1] at h1; dsimp only at h1
        obtain ⟨rem2, h2⟩ := liftRes_inv h1
        obtain ⟨ht1W, ht1Eq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hs1_t) true hw1
        cases hi2 : infer env ctx s2 r2 with
        | error err => rw [hi2] at h2; cases h2
        | ok q3 =>
          rcases q3 with ⟨t2, ⟨r3, hr3⟩⟩
          rw [hi2] at h2; dsimp only at h2
          obtain ⟨rem3, h3⟩ := liftRes_inv h2
          have hs2_t := (ih r2 (by omega)).2.2.2.2.2.2.2.2.2 ctx s2 t2 ⟨r3, hr3⟩ hwf (semTyped_levelsWithin hs2) hi2
          cases hw2 : whnf env t2 true r3 with
          | error err => rw [hw2] at h3; cases h3
          | ok q4 =>
            rcases q4 with ⟨t2W, ⟨r4, hr4⟩⟩
            rw [hw2] at h3; dsimp only at h3
            obtain ⟨rem4, h4⟩ := liftRes_inv h3
            obtain ⟨ht2W, ht2Eq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hs2_t) true hw2
            split at h4
            · rename_i a1 a2
              obtain ⟨la1, hla1, ha1Ty⟩ := semIsType_squash_inv ht1W
              obtain ⟨la2, hla2, ha2Ty⟩ := semIsType_squash_inv ht2W
              cases hA : isDefEqTy env ctx a1 a2 r4 with
              | error err => rw [hA] at h4; cases h4
              | ok q5 =>
                rcases q5 with ⟨eqA, ⟨r5, hr5⟩⟩
                rw [hA] at h4; dsimp only at h4
                obtain ⟨rem5, h5⟩ := liftRes_inv h4
                cases eqA with
                | false => simp only [Bool.not_false, ↓reduceIte] at h5; cases okFuel_inv h5
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h5
                  have haEq := (ih r4 (by omega)).1 ctx a1 a2 ⟨r5, hr5⟩ hwf (.ofSort hla1 ha1Ty) (.ofSort hla2 ha2Ty) hA
                  have hs1' : SemTyped env ev ctx s1 (.squash a1) := .convSem hs1_t ht1W ht1Eq
                  have hs2' : SemTyped env ev ctx s2 (.squash a1) :=
                    .convSem (.convSem hs2_t ht2W ht2Eq) ht1W (fun ρ hρ => by simp [evalT, haEq ρ hρ])
                  have hsrc1_eq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev src1 ρ = evalT ev a1 ρ := fun ρ hρ =>
                    cSquash_inj ((semTyped_type_compat hWF.sat hs1 hs1' hρ).eq_of_cSquash)
                  have hsrc2_eq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev src2 ρ = evalT ev a1 ρ := fun ρ hρ =>
                    cSquash_inj ((semTyped_type_compat hWF.sat hs2 hs2' hρ).eq_of_cSquash)
                  have hsq1_wf := semTyped_validity hWF hwf hs1
                  have hsq2_wf := semTyped_validity hWF hwf hs2
                  obtain ⟨lsrc1, hlsrc1, hsrc1Ty⟩ := semIsType_squash_inv hsq1_wf
                  obtain ⟨lsrc2, hlsrc2, hsrc2Ty⟩ := semIsType_squash_inv hsq2_wf
                  have hm1' : SemTyped env ev (ctx.push (.squash a1)) m1 (.sort lm1) :=
                    semTyped_ctx_push_conv hWF.closed hm1 hsq1_wf (fun ρ hρ => by simp [evalT, hsrc1_eq ρ hρ])
                  have hm2' : SemTyped env ev (ctx.push (.squash a1)) m2 (.sort lm2) :=
                    semTyped_ctx_push_conv hWF.closed hm2 hsq2_wf (fun ρ hρ => by simp [evalT, hsrc2_eq ρ hρ])
                  cases hmEq : isDefEqTy env (ctx.push (.squash a1)) m1 m2 r5 with
                  | error err => rw [hmEq] at h5; cases h5
                  | ok q6 =>
                    rcases q6 with ⟨eqM, ⟨r6, hr6⟩⟩
                    rw [hmEq] at h5; dsimp only at h5
                    obtain ⟨_, h6⟩ := liftRes_inv h5
                    cases eqM with
                    | false => simp only [Bool.false_eq_true, ↓reduceIte] at h6; cases okFuel_inv h6
                    | true =>
                      simp only [↓reduceIte] at h6
                      cases okFuel_inv h6
                      have hMEq := (ih r5 (by omega)).1 (ctx.push (.squash a1)) m1 m2 ⟨r6, hr6⟩
                        (semCtxWF_push hWF.closed hwf hla1 (.squash hla1 ha1Ty))
                        (.ofSort hlm1 hm1') (.ofSort hlm2 hm2') hmEq
                      obtain ⟨_, hcase1Ty⟩ := elimSquash_case_wf hWF hwf ht1W hlm1 hm1'
                      obtain ⟨_, hcase2Ty⟩ := elimSquash_case_wf hWF hwf ht1W hlm2 hm2'
                      have hc1' : SemTyped env ev (ctx.push a1) c1
                          (.squash (subst (lift m1 1 1) (.mkSquash (lift a1 1 0) (.var 0)))) :=
                        .convSem (semTyped_ctx_push_conv hWF.closed hc1 (.ofSort hlsrc1 hsrc1Ty)
                            (fun ρ hρ => (hsrc1_eq ρ hρ).symm))
                          hcase1Ty (fun ρ _ => by simp [evalT, evalT_subst, evalT_lift])
                      have hc2' : SemTyped env ev (ctx.push a1) c2
                          (.squash (subst (lift m2 1 1) (.mkSquash (lift a1 1 0) (.var 0)))) :=
                        .convSem (semTyped_ctx_push_conv hWF.closed hc2 (.ofSort hlsrc2 hsrc2Ty)
                            (fun ρ hρ => (hsrc2_eq ρ hρ).symm))
                          hcase2Ty (fun ρ _ => by simp [evalT, evalT_subst, evalT_lift])
                      have ht1 : SemTyped env ev ctx (.elimSquash m1 c1 s1) (.squash (subst m1 s1)) :=
                        .elimSquash hlm1 hs1' hm1' hc1'
                      have ht2 : SemTyped env ev ctx (.elimSquash m2 c2 s2) (.squash (subst m1 s1)) := by
                        refine .convSem (.elimSquash hlm2 hs2' hm2' hc2') (semTyped_validity hWF hwf ht1) (fun ρ hρ => ?_)
                        have ms1 := semTyped_evalT hWF.sat hs1' hρ; simp only [evalT, El_cSquash] at ms1
                        have ms2 := semTyped_evalT hWF.sat hs2' hρ; simp only [evalT, El_cSquash] at ms2
                        have hsEq : evalT ev s1 ρ = evalT ev s2 ρ :=
                          (mem_squashSet.mp ms1).2.trans (mem_squashSet.mp ms2).2.symm
                        simp only [evalT, evalT_subst, ← hsEq]
                        congr 1
                        exact (hMEq (consEnv (evalT ev s1 ρ) ρ) (CtxSatT_push hρ (semTyped_evalT hWF.sat hs1' hρ))).symm
                      exact ⟨ht1, ht2, fun _ _ => rfl⟩
            · cases okFuel_inv h4
  · -- unsquashEmpty
    rename_i s1 s2
    obtain ⟨_, haT⟩ := semWFExpr_to_typed ha (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, hbT⟩ := semWFExpr_to_typed hb (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, ⟨_, _, hs1, rfl⟩, _⟩ := semTyped_peel haT
    obtain ⟨_, ⟨_, _, hs2, rfl⟩, _⟩ := semTyped_peel hbT
    cases hi1 : infer env ctx s1 fuel' with
    | error err => rw [hi1] at hcall; cases hcall
    | ok q1 =>
      rcases q1 with ⟨t1, ⟨r1, hr1⟩⟩
      rw [hi1] at hcall; dsimp only at hcall
      obtain ⟨rem1, h1⟩ := liftRes_inv hcall
      have hs1_t := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.2.2 ctx s1 t1 ⟨r1, hr1⟩ hwf (semTyped_levelsWithin hs1) hi1
      cases hw1 : whnf env t1 true r1 with
      | error err => rw [hw1] at h1; cases h1
      | ok q2 =>
        rcases q2 with ⟨t1W, ⟨r2, hr2⟩⟩
        rw [hw1] at h1; dsimp only at h1
        obtain ⟨rem2, h2⟩ := liftRes_inv h1
        obtain ⟨ht1W, ht1Eq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hs1_t) true hw1
        cases hi2 : infer env ctx s2 r2 with
        | error err => rw [hi2] at h2; cases h2
        | ok q3 =>
          rcases q3 with ⟨t2, ⟨r3, hr3⟩⟩
          rw [hi2] at h2; dsimp only at h2
          obtain ⟨rem3, h3⟩ := liftRes_inv h2
          have hs2_t := (ih r2 (by omega)).2.2.2.2.2.2.2.2.2 ctx s2 t2 ⟨r3, hr3⟩ hwf (semTyped_levelsWithin hs2) hi2
          cases hw2 : whnf env t2 true r3 with
          | error err => rw [hw2] at h3; cases h3
          | ok q4 =>
            rcases q4 with ⟨t2W, ⟨r4, hr4⟩⟩
            rw [hw2] at h3; dsimp only at h3
            obtain ⟨rem4, h4⟩ := liftRes_inv h3
            obtain ⟨ht2W, ht2Eq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hs2_t) true hw2
            split at h4
            · rename_i e1 e2
              obtain ⟨le1, hle1, he1Ty⟩ := semIsType_squash_inv ht1W
              obtain ⟨le2, hle2, he2Ty⟩ := semIsType_squash_inv ht2W
              cases hwe1 : whnf env e1 true r4 with
              | error err => rw [hwe1] at h4; cases h4
              | ok q5 =>
                rcases q5 with ⟨e1W, ⟨r5, hr5⟩⟩
                rw [hwe1] at h4; dsimp only at h4
                obtain ⟨rem5, h5⟩ := liftRes_inv h4
                obtain ⟨he1W, he1Eq⟩ := semIsType_whnf hWF hwf (.ofSort hle1 he1Ty) true hwe1
                cases hwe2 : whnf env e2 true r5 with
                | error err => rw [hwe2] at h5; cases h5
                | ok q6 =>
                  rcases q6 with ⟨e2W, ⟨r6, hr6⟩⟩
                  rw [hwe2] at h5; dsimp only at h5
                  obtain ⟨_, h6⟩ := liftRes_inv h5
                  obtain ⟨he2W, he2Eq⟩ := semIsType_whnf hWF hwf (.ofSort hle2 he2Ty) true hwe2
                  split at h6
                  · rename_i l1 l2
                    by_cases hl : (l1 == l2) = true
                    · simp only [hl, ↓reduceIte] at h6
                      have hleq : l1 = l2 := beq_iff_eq.mp hl
                      subst hleq
                      cases okFuel_inv h6
                      have hl1 := semIsType_empty_inv he1W
                      have hsqE : SemIsType env ev ctx (.squash (.empty l1)) := .ofSort hl1 (.squash hl1 (.empty hl1))
                      have hs1' : SemTyped env ev ctx s1 (.squash (.empty l1)) :=
                        .convSem (.convSem hs1_t ht1W ht1Eq) hsqE (fun ρ hρ => by simp [evalT, he1Eq ρ hρ])
                      have hs2' : SemTyped env ev ctx s2 (.squash (.empty l1)) :=
                        .convSem (.convSem hs2_t ht2W ht2Eq) hsqE (fun ρ hρ => by simp [evalT, he2Eq ρ hρ])
                      exact ⟨.unsquashEmpty hl1 hs1', .unsquashEmpty hl1 hs2', fun _ _ => rfl⟩
                    · simp only [hl] at h6; cases okFuel_inv h6
                  · cases okFuel_inv h6
            · cases okFuel_inv h4
  · -- case
    rename_i m1 cl1 cr1 s1 m2 cl2 cr2 s2
    obtain ⟨_, haT⟩ := semWFExpr_to_typed ha (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, hbT⟩ := semWFExpr_to_typed hb (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, ⟨l1, r1Ty, lm1, hlm1, hs1, hm1, hcl1, hcr1, rfl⟩, _⟩ := semTyped_peel haT
    obtain ⟨_, ⟨l2, r2Ty, lm2, hlm2, hs2, hm2, hcl2, hcr2, rfl⟩, _⟩ := semTyped_peel hbT
    cases hsn : eqNeutral env ctx s1 s2 fuel' with
    | error err => rw [hsn] at hcall; cases hcall
    | ok q1 =>
      rcases q1 with ⟨sTyOpt, ⟨r1, hr1⟩⟩
      rw [hsn] at hcall; dsimp only at hcall
      obtain ⟨rem1, h1⟩ := liftRes_inv hcall
      cases sTyOpt with
      | none => cases okFuel_inv h1
      | some sTy =>
        dsimp only at h1
        obtain ⟨hs1_t, hs2_t, hsEq⟩ := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.1 ctx s1 s2 sTy ⟨r1, hr1⟩ hwf
          (Or.inr ⟨_, hs1⟩) (Or.inr ⟨_, hs2⟩) hsn
        cases hws : whnf env sTy true r1 with
        | error err => rw [hws] at h1; cases h1
        | ok q2 =>
          rcases q2 with ⟨sTyW, ⟨r2, hr2⟩⟩
          rw [hws] at h1; dsimp only at h1
          obtain ⟨rem2, h2⟩ := liftRes_inv h1
          obtain ⟨hsTyW, hsTyEq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hs1_t) true hws
          cases sTyW with
          | sum lTy rTy =>
            dsimp only at h2
            obtain ⟨⟨ll, hll, hlTy⟩, ⟨lr, hlr, hrTy⟩⟩ := semIsType_sum_inv hsTyW
            have hs1' : SemTyped env ev ctx s1 (.sum lTy rTy) := .convSem hs1_t hsTyW hsTyEq
            have hs2' : SemTyped env ev ctx s2 (.sum lTy rTy) := .convSem hs2_t hsTyW hsTyEq
            have hsum1_wf := semTyped_validity hWF hwf hs1
            have hsum2_wf := semTyped_validity hWF hwf hs2
            obtain ⟨⟨ll1, hll1, hl1Ty⟩, ⟨lr1, hlr1, hr1Ty⟩⟩ := semIsType_sum_inv hsum1_wf
            obtain ⟨⟨ll2, hll2, hl2Ty⟩, ⟨lr2, hlr2, hr2Ty⟩⟩ := semIsType_sum_inv hsum2_wf
            have hsum1_eq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev (.sum l1 r1Ty) ρ = evalT ev (.sum lTy rTy) ρ :=
              fun ρ hρ => (semTyped_type_compat hWF.sat hs1 hs1' hρ).eq_of_cSum
            have hsum2_eq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev (.sum l2 r2Ty) ρ = evalT ev (.sum lTy rTy) ρ :=
              fun ρ hρ => (semTyped_type_compat hWF.sat hs2 hs2' hρ).eq_of_cSum
            have hm1' : SemTyped env ev (ctx.push (.sum lTy rTy)) m1 (.sort lm1) :=
              semTyped_ctx_push_conv hWF.closed hm1 hsum1_wf (fun ρ hρ => (hsum1_eq ρ hρ).symm)
            have hm2' : SemTyped env ev (ctx.push (.sum lTy rTy)) m2 (.sort lm2) :=
              semTyped_ctx_push_conv hWF.closed hm2 hsum2_wf (fun ρ hρ => (hsum2_eq ρ hρ).symm)
            cases hmEq : isDefEqTy env (ctx.push (.sum lTy rTy)) m1 m2 r2 with
            | error err => rw [hmEq] at h2; cases h2
            | ok q3 =>
              rcases q3 with ⟨eqM, ⟨r3, hr3⟩⟩
              rw [hmEq] at h2; dsimp only at h2
              obtain ⟨rem3, h3⟩ := liftRes_inv h2
              cases eqM with
              | false => simp only [Bool.not_false, ↓reduceIte] at h3; cases okFuel_inv h3
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
                have hMEq := (ih r2 (by omega)).1 (ctx.push (.sum lTy rTy)) m1 m2 ⟨r3, hr3⟩
                  (semCtxWF_push hWF.closed hwf (max_le3 hll hlr) (.sum hll hlr hlTy hrTy))
                  (.ofSort hlm1 hm1') (.ofSort hlm2 hm2') hmEq
                obtain ⟨hwfL, hml1, hwfR, hmr1⟩ := case_branch_wf hWF hwf hsTyW hlm1 hm1'
                obtain ⟨_, hml2, _, hmr2⟩ := case_branch_wf hWF hwf hsTyW hlm2 hm2'
                have hcl1' : SemTyped env ev (ctx.push lTy) cl1
                    (subst (lift m1 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) :=
                  .convSem (semTyped_ctx_push_conv hWF.closed hcl1 (.ofSort hll1 hl1Ty)
                      (fun ρ hρ => (cSum_inj (by simpa [evalT] using hsum1_eq ρ hρ)).1.symm))
                    hml1 (fun ρ _ => by simp [evalT, evalT_subst, evalT_lift])
                have hcl2_m2 : SemTyped env ev (ctx.push lTy) cl2
                    (subst (lift m2 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) :=
                  .convSem (semTyped_ctx_push_conv hWF.closed hcl2 (.ofSort hll2 hl2Ty)
                      (fun ρ hρ => (cSum_inj (by simpa [evalT] using hsum2_eq ρ hρ)).1.symm))
                    hml2 (fun ρ _ => by simp [evalT, evalT_subst, evalT_lift])
                have hcl2' : SemTyped env ev (ctx.push lTy) cl2
                    (subst (lift m1 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) :=
                  .convSem hcl2_m2 hml1 (fun ρ hρ => by
                    have htail : CtxSatT ev ctx (dropAt 1 0 ρ) := (ctxLiftRel_push1 ev ctx lTy).2 ρ hρ
                    have h0 : ρ 0 ∈' El (evalT ev lTy (dropAt 1 0 ρ)) := by
                      have := hρ 0 (lift lTy 1 0) (ctx_lookup_push_zero ctx lTy); rwa [evalT_lift] at this
                    simp only [evalT_subst, evalT_lift, dropAt_cons, evalT]
                    exact (hMEq (consEnv (pairSet (natOfNat 0) (ρ 0)) (dropAt 1 0 ρ))
                      (CtxSatT_push htail (by simp only [evalT, El_cSum]; exact mem_sumSet.mpr (Or.inl ⟨_, h0, rfl⟩)))).symm)
                cases hL : isDefEq env (ctx.push lTy) cl1 cl2 _ r3 with
                | error err => rw [hL] at h3; cases h3
                | ok q4 =>
                  rcases q4 with ⟨eqL, ⟨r4, hr4⟩⟩
                  rw [hL] at h3; dsimp only at h3
                  obtain ⟨rem4, h4⟩ := liftRes_inv h3
                  cases eqL with
                  | false => simp only [Bool.not_false, ↓reduceIte] at h4; cases okFuel_inv h4
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
                    have hLEq := (ih r3 (by omega)).2.1 (ctx.push lTy) cl1 cl2 _ ⟨r4, hr4⟩ hwfL hcl1' hcl2' hL
                    have hcr1' : SemTyped env ev (ctx.push rTy) cr1
                        (subst (lift m1 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) :=
                      .convSem (semTyped_ctx_push_conv hWF.closed hcr1 (.ofSort hlr1 hr1Ty)
                          (fun ρ hρ => (cSum_inj (by simpa [evalT] using hsum1_eq ρ hρ)).2.symm))
                        hmr1 (fun ρ _ => by simp [evalT, evalT_subst, evalT_lift])
                    have hcr2_m2 : SemTyped env ev (ctx.push rTy) cr2
                        (subst (lift m2 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) :=
                      .convSem (semTyped_ctx_push_conv hWF.closed hcr2 (.ofSort hlr2 hr2Ty)
                          (fun ρ hρ => (cSum_inj (by simpa [evalT] using hsum2_eq ρ hρ)).2.symm))
                        hmr2 (fun ρ _ => by simp [evalT, evalT_subst, evalT_lift])
                    have hcr2' : SemTyped env ev (ctx.push rTy) cr2
                        (subst (lift m1 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) :=
                      .convSem hcr2_m2 hmr1 (fun ρ hρ => by
                        have htail : CtxSatT ev ctx (dropAt 1 0 ρ) := (ctxLiftRel_push1 ev ctx rTy).2 ρ hρ
                        have h0 : ρ 0 ∈' El (evalT ev rTy (dropAt 1 0 ρ)) := by
                          have := hρ 0 (lift rTy 1 0) (ctx_lookup_push_zero ctx rTy); rwa [evalT_lift] at this
                        simp only [evalT_subst, evalT_lift, dropAt_cons, evalT]
                        exact (hMEq (consEnv (pairSet (natOfNat 1) (ρ 0)) (dropAt 1 0 ρ))
                          (CtxSatT_push htail (by simp only [evalT, El_cSum]; exact mem_sumSet.mpr (Or.inr ⟨_, h0, rfl⟩)))).symm)
                    cases hR : isDefEq env (ctx.push rTy) cr1 cr2 _ r4 with
                    | error err => rw [hR] at h4; cases h4
                    | ok q5 =>
                      rcases q5 with ⟨eqR, ⟨r5, hr5⟩⟩
                      rw [hR] at h4; dsimp only at h4
                      obtain ⟨_, h5⟩ := liftRes_inv h4
                      cases eqR with
                      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h5; cases okFuel_inv h5
                      | true =>
                        simp only [↓reduceIte] at h5
                        cases okFuel_inv h5
                        have hREq := (ih r4 (by omega)).2.1 (ctx.push rTy) cr1 cr2 _ ⟨r5, hr5⟩ hwfR hcr1' hcr2' hR
                        have ht1 : SemTyped env ev ctx (.case m1 cl1 cr1 s1) (subst m1 s1) :=
                          .case hlm1 hs1' hm1' hcl1' hcr1'
                        have ht2 : SemTyped env ev ctx (.case m2 cl2 cr2 s2) (subst m1 s1) :=
                          .convSem (.case hlm2 hs2' hm2' hcl2_m2 hcr2_m2) (semTyped_validity hWF hwf ht1)
                            (fun ρ hρ => by
                              rw [evalT_subst, evalT_subst, ← hsEq ρ hρ]
                              exact (hMEq _ (CtxSatT_push hρ (semTyped_evalT hWF.sat hs1' hρ))).symm)
                        refine ⟨ht1, ht2, fun ρ hρ => ?_⟩
                        have hsm := semTyped_evalT hWF.sat hs1' hρ; simp only [evalT, El_cSum] at hsm
                        simp only [evalT, ← hsEq ρ hρ]
                        rcases mem_sumSet.mp hsm with ⟨x, hx, h⟩ | ⟨y, hy, h⟩
                        · rw [h, caseSet_inl, caseSet_inl]; exact hLEq _ (CtxSatT_push hρ hx)
                        · rw [h, caseSet_inr, caseSet_inr]; exact hREq _ (CtxSatT_push hρ hy)
          | _ => cases okFuel_inv h2
  · -- elimNat
    rename_i m1 b1 st1 s1 m2 b2 st2 s2
    obtain ⟨_, haT⟩ := semWFExpr_to_typed ha (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, hbT⟩ := semWFExpr_to_typed hb (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, ⟨lm1, hlm1, hm1, hb1, hst1, hs1, rfl⟩, _⟩ := semTyped_peel haT
    obtain ⟨_, ⟨lm2, hlm2, hm2, hb2, hst2, hs2, rfl⟩, _⟩ := semTyped_peel hbT
    cases hsn : eqNeutral env ctx s1 s2 fuel' with
    | error err => rw [hsn] at hcall; cases hcall
    | ok q1 =>
      rcases q1 with ⟨sTyOpt, ⟨r1, hr1⟩⟩
      rw [hsn] at hcall; dsimp only at hcall
      obtain ⟨rem1, h1⟩ := liftRes_inv hcall
      cases sTyOpt with
      | none => cases okFuel_inv h1
      | some sTy =>
        dsimp only at h1
        obtain ⟨hs1_t, hs2_t, hsEq⟩ := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.1 ctx s1 s2 sTy ⟨r1, hr1⟩ hwf
          (Or.inr ⟨_, hs1⟩) (Or.inr ⟨_, hs2⟩) hsn
        cases hws : whnf env sTy true r1 with
        | error err => rw [hws] at h1; cases h1
        | ok q2 =>
          rcases q2 with ⟨sTyW, ⟨r2, hr2⟩⟩
          rw [hws] at h1; dsimp only at h1
          obtain ⟨rem2, h2⟩ := liftRes_inv h1
          obtain ⟨hsTyW, hsTyEq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hs1_t) true hws
          cases sTyW with
          | nat =>
            dsimp only at h2
            have h03 : (0 : Level) ≤ 3 := by decide
            have hwfNat := semCtxWF_push hWF.closed hwf h03 .nat
            cases hmEq : isDefEqTy env (ctx.push .nat) m1 m2 r2 with
            | error err => rw [hmEq] at h2; cases h2
            | ok q3 =>
              rcases q3 with ⟨eqM, ⟨r3, hr3⟩⟩
              rw [hmEq] at h2; dsimp only at h2
              obtain ⟨rem3, h3⟩ := liftRes_inv h2
              cases eqM with
              | false => simp only [Bool.not_false, ↓reduceIte] at h3; cases okFuel_inv h3
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
                have hMEq := (ih r2 (by omega)).1 (ctx.push .nat) m1 m2 ⟨r3, hr3⟩ hwfNat (.ofSort hlm1 hm1) (.ofSort hlm2 hm2) hmEq
                obtain ⟨hbase1, hwfSt1, hstTy1⟩ := elimNat_wf hWF hwf hlm1 hm1
                have hb2' : SemTyped env ev ctx b2 (subst m1 .zero) :=
                  .convSem hb2 hbase1 (fun ρ hρ => by
                    rw [evalT_subst, evalT_subst]
                    exact (hMEq _ (CtxSatT_push hρ (by simp only [evalT, El_cNat]; exact mem_natSet.mpr ⟨0, rfl⟩))).symm)
                cases hB : isDefEq env ctx b1 b2 (subst m1 .zero) r3 with
                | error err => rw [hB] at h3; cases h3
                | ok q4 =>
                  rcases q4 with ⟨eqB, ⟨r4, hr4⟩⟩
                  rw [hB] at h3; dsimp only at h3
                  obtain ⟨rem4, h4⟩ := liftRes_inv h3
                  cases eqB with
                  | false => simp only [Bool.not_false, ↓reduceIte] at h4; cases okFuel_inv h4
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
                    have hBEq := (ih r3 (by omega)).2.1 ctx b1 b2 (subst m1 .zero) ⟨r4, hr4⟩ hwf hb1 hb2' hB
                    have hst2' : SemTyped env ev ((ctx.push .nat).push m1) st2 (subst (lift m1 2 1) (.succ (.var 1))) :=
                      .convSem (semTyped_ctx_push_conv hWF.closed hst2 (.ofSort hlm2 hm2) (fun ρ hρ => hMEq ρ hρ))
                        hstTy1 (fun ρ hρ => by
                          have htail1 : CtxSatT ev (ctx.push .nat) (dropAt 1 0 ρ) := (ctxLiftRel_push1 ev (ctx.push .nat) m1).2 ρ hρ
                          have htail2 : CtxSatT ev ctx (dropAt 2 0 ρ) := by
                            have := (ctxLiftRel_push1 ev ctx .nat).2 (dropAt 1 0 ρ) htail1
                            have hd : dropAt 1 0 (dropAt 1 0 ρ) = dropAt 2 0 ρ := by
                              funext i; simp only [dropAt, Nat.not_lt_zero, ↓reduceIte]
                            rwa [hd] at this
                          have hv1 : ρ 1 ∈' natSet := by
                            have := hρ 1 .nat (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
                            simpa [evalT, El_cNat] using this
                          simp only [evalT_subst, evalT_lift, dropAt_cons, evalT]
                          exact (hMEq (consEnv (succSet (ρ 1)) (dropAt 2 0 ρ))
                            (CtxSatT_push htail2 (by
                              simp only [evalT, El_cNat]
                              rcases mem_natSet.mp hv1 with ⟨k, hk⟩
                              exact mem_natSet.mpr ⟨k + 1, by rw [hk]; rfl⟩))).symm)
                    cases hSt : isDefEq env ((ctx.push .nat).push m1) st1 st2 (subst (lift m1 2 1) (.succ (.var 1))) r4 with
                    | error err => rw [hSt] at h4; cases h4
                    | ok q5 =>
                      rcases q5 with ⟨eqSt, ⟨r5, hr5⟩⟩
                      rw [hSt] at h4; dsimp only at h4
                      obtain ⟨_, h5⟩ := liftRes_inv h4
                      cases eqSt with
                      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h5; cases okFuel_inv h5
                      | true =>
                        simp only [↓reduceIte] at h5
                        cases okFuel_inv h5
                        have hStEq := (ih r4 (by omega)).2.1 ((ctx.push .nat).push m1) st1 st2 _ ⟨r5, hr5⟩ hwfSt1 hst1 hst2' hSt
                        have ht1 : SemTyped env ev ctx (.elimNat m1 b1 st1 s1) (subst m1 s1) :=
                          .elimNat hlm1 hm1 hb1 hst1 hs1
                        have ht2 : SemTyped env ev ctx (.elimNat m2 b2 st2 s2) (subst m1 s1) :=
                          .convSem (.elimNat hlm2 hm2 hb2 hst2 hs2) (semTyped_validity hWF hwf ht1)
                            (fun ρ hρ => by
                              rw [evalT_subst, evalT_subst, ← hsEq ρ hρ]
                              exact (hMEq _ (CtxSatT_push hρ (semTyped_evalT hWF.sat hs1 hρ))).symm)
                        refine ⟨ht1, ht2, fun ρ hρ => ?_⟩
                        have hnat := semTyped_evalT hWF.sat hs1 hρ; simp only [evalT, El_cNat] at hnat
                        rcases mem_natSet.mp hnat with ⟨n, hn⟩
                        simp only [evalT, ← hsEq ρ hρ, hn]
                        refine (elimNatSet_congr (m := m1) hρ ?_ (hBEq ρ hρ) ?_ ?_ n).2
                        · have := semTyped_evalT hWF.sat hb1 hρ; rwa [evalT_subst] at this
                        · intro k ihv hih
                          have hsat : CtxSatT ev ((ctx.push .nat).push m1) (consEnv ihv (consEnv (natOfNat k) ρ)) :=
                            CtxSatT_push (CtxSatT_push (A := .nat) hρ (by simp only [evalT, El_cNat]; exact mem_natSet.mpr ⟨k, rfl⟩)) hih
                          have := semTyped_evalT hWF.sat hst1 hsat
                          simp only [evalT, evalT_subst, evalT_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv] at this
                          exact this
                        · intro k ihv hih
                          have hsat : CtxSatT ev ((ctx.push .nat).push m1) (consEnv ihv (consEnv (natOfNat k) ρ)) :=
                            CtxSatT_push (CtxSatT_push (A := .nat) hρ (by simp only [evalT, El_cNat]; exact mem_natSet.mpr ⟨k, rfl⟩)) hih
                          exact hStEq _ hsat
          | _ => cases okFuel_inv h2
  · -- j
    rename_i m1 c1 eq1 m2 c2 eq2
    obtain ⟨_, haT⟩ := semWFExpr_to_typed ha (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, hbT⟩ := semWFExpr_to_typed hb (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, ⟨a1, l1, r1_, lm1, hlm1, heq1, hm1, hc1, rfl⟩, _⟩ := semTyped_peel haT
    obtain ⟨_, ⟨a2, l2, r2_, lm2, hlm2, heq2, hm2, hc2, rfl⟩, _⟩ := semTyped_peel hbT
    cases hen : eqNeutral env ctx eq1 eq2 fuel' with
    | error err => rw [hen] at hcall; cases hcall
    | ok q1 =>
      rcases q1 with ⟨eqTyOpt, ⟨r1, hr1⟩⟩
      rw [hen] at hcall; dsimp only at hcall
      obtain ⟨rem1, h1⟩ := liftRes_inv hcall
      cases eqTyOpt with
      | none => cases okFuel_inv h1
      | some eqTy =>
        dsimp only at h1
        obtain ⟨heq1_t, heq2_t, heqEq⟩ := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.1 ctx eq1 eq2 eqTy ⟨r1, hr1⟩ hwf
          (Or.inr ⟨_, heq1⟩) (Or.inr ⟨_, heq2⟩) hen
        cases hwe : whnf env eqTy true r1 with
        | error err => rw [hwe] at h1; cases h1
        | ok q2 =>
          rcases q2 with ⟨eqTyW, ⟨r2, hr2⟩⟩
          rw [hwe] at h1; dsimp only at h1
          obtain ⟨rem2, h2⟩ := liftRes_inv h1
          obtain ⟨heqTyW, heqTyEq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf heq1_t) true hwe
          cases eqTyW with
          | id aTy lhs rhs =>
            dsimp only at h2
            have heq1' : SemTyped env ev ctx eq1 (.id aTy lhs rhs) := .convSem heq1_t heqTyW heqTyEq
            have heq2' : SemTyped env ev ctx eq2 (.id aTy lhs rhs) := .convSem heq2_t heqTyW heqTyEq
            have hid1_wf := semTyped_validity hWF hwf heq1
            have hid2_wf := semTyped_validity hWF hwf heq2
            obtain ⟨lv1, hlv1, ha1Ty, hl1Ty, _⟩ := semIsType_id_inv hid1_wf
            obtain ⟨lv2, hlv2, ha2Ty, hl2Ty, _⟩ := semIsType_id_inv hid2_wf
            have hid1_eq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev (.id a1 l1 r1_) ρ = evalT ev (.id aTy lhs rhs) ρ :=
              fun ρ hρ => (semTyped_type_compat hWF.sat heq1 heq1' hρ).eq_of_cId
            have hid2_eq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev (.id a2 l2 r2_) ρ = evalT ev (.id aTy lhs rhs) ρ :=
              fun ρ hρ => (semTyped_type_compat hWF.sat heq2 heq2' hρ).eq_of_cId
            have hwfJ := j_ctx_wf hWF hwf heqTyW
            -- Build CtxEquiv for `((ctx.push a1).push id1) → ((ctx.push aTy).push idAY)`
            have mkJConv : ∀ a0 l0 r0 m0 lm0,
                SemIsType env ev ctx (.id a0 l0 r0) →
                (∀ ρ, CtxSatT ev ctx ρ → evalT ev (.id a0 l0 r0) ρ = evalT ev (.id aTy lhs rhs) ρ) →
                SemTyped env ev ((ctx.push a0).push (.id (lift a0 1 0) (lift l0 1 0) (.var 0))) m0 (.sort lm0) →
                SemTyped env ev ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0))) m0 (.sort lm0) := by
              intro a0 l0 r0 m0 lm0 hid0 h0eq hm0
              obtain ⟨lv0, hlv0, ha0Ty, hl0Ty, _⟩ := semIsType_id_inv hid0
              have ha0_eq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev aTy ρ = evalT ev a0 ρ := fun ρ hρ =>
                (cId_inj (by simpa [evalT] using h0eq ρ hρ)).1.symm
              have hl0_eq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev lhs ρ = evalT ev l0 ρ := fun ρ hρ =>
                (cId_inj (by simpa [evalT] using h0eq ρ hρ)).2.1.symm
              have heqA : CtxEquiv env ev (ctx.push a0) (ctx.push aTy) :=
                ctxEquiv_push hWF.closed (ctxEquiv_refl env ev ctx) (.ofSort hlv0 ha0Ty) ha0_eq
              have hid0_1 : SemIsType env ev (ctx.push a0) (.id (lift a0 1 0) (lift l0 1 0) (.var 0)) :=
                .ofSort hlv0 (.id hlv0 (by simpa [lift] using semTyped_weaken1 hWF.closed (A := a0) ha0Ty)
                  (semTyped_weaken1 hWF.closed (A := a0) hl0Ty) (.var (ctx_lookup_push_zero ctx a0)))
              have heqB : CtxEquiv env ev
                  ((ctx.push a0).push (.id (lift a0 1 0) (lift l0 1 0) (.var 0)))
                  ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0))) :=
                ctxEquiv_push hWF.closed heqA (semIsType_ctx_conv hWF.closed hid0_1 heqA) (fun ρ hρ => by
                  have htail := (ctxLiftRel_push1 ev ctx aTy).2 ρ hρ
                  simp only [evalT, evalT_lift, ha0_eq _ htail, hl0_eq _ htail])
              exact semTyped_ctx_conv hWF.closed hm0 heqB
            have hm1' := mkJConv a1 l1 r1_ m1 lm1 hid1_wf hid1_eq hm1
            have hm2' := mkJConv a2 l2 r2_ m2 lm2 hid2_wf hid2_eq hm2
            cases hmEq : isDefEqTy env ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0))) m1 m2 r2 with
            | error err => rw [hmEq] at h2; cases h2
            | ok q3 =>
              rcases q3 with ⟨eqM, ⟨r3, hr3⟩⟩
              rw [hmEq] at h2; dsimp only at h2
              obtain ⟨rem3, h3⟩ := liftRes_inv h2
              cases eqM with
              | false => simp only [Bool.not_false, ↓reduceIte] at h3; cases okFuel_inv h3
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
                have hMEq := (ih r2 (by omega)).1 _ m1 m2 ⟨r3, hr3⟩ hwfJ (.ofSort hlm1 hm1') (.ofSort hlm2 hm2') hmEq
                have hbase1 := j_baseTy_wf hWF heqTyW hlm1 hm1'
                have hbase2 := j_baseTy_wf hWF heqTyW hlm2 hm2'
                have hc1' : SemTyped env ev ctx c1 (subst2 m1 lhs (.refl aTy lhs)) :=
                  .convSem hc1 hbase1 (fun ρ hρ => by
                    rw [evalT_subst2, evalT_subst2]
                    have h := (cId_inj (by simpa [evalT] using hid1_eq ρ hρ)).2.1
                    simp only [evalT, h])
                have hc2_m2 : SemTyped env ev ctx c2 (subst2 m2 lhs (.refl aTy lhs)) :=
                  .convSem hc2 hbase2 (fun ρ hρ => by
                    rw [evalT_subst2, evalT_subst2]
                    have h := (cId_inj (by simpa [evalT] using hid2_eq ρ hρ)).2.1
                    simp only [evalT, h])
                have hc2' : SemTyped env ev ctx c2 (subst2 m1 lhs (.refl aTy lhs)) :=
                  .convSem hc2_m2 hbase1 (fun ρ hρ => by
                    obtain ⟨_, _, _, hlhs, _⟩ := semIsType_id_inv heqTyW
                    have hlhsM := semTyped_evalT hWF.sat hlhs hρ
                    rw [evalT_subst2, evalT_subst2]
                    have hsat : CtxSatT ev ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)))
                        (consEnv (evalT ev (.refl aTy lhs) ρ) (consEnv (evalT ev lhs ρ) ρ)) :=
                      CtxSatT_push (CtxSatT_push hρ hlhsM) (by
                        simp only [evalT, evalT_lift, dropAt_succ_zero_cons, dropAt_zero, El_cId, consEnv]
                        exact mem_idSet.mpr ⟨rfl, rfl⟩)
                    exact (hMEq _ hsat).symm)
                cases hC : isDefEq env ctx c1 c2 (subst2 m1 lhs (.refl aTy lhs)) r3 with
                | error err => rw [hC] at h3; cases h3
                | ok q4 =>
                  rcases q4 with ⟨eqC, ⟨r4, hr4⟩⟩
                  rw [hC] at h3; dsimp only at h3
                  obtain ⟨_, h4⟩ := liftRes_inv h3
                  cases eqC with
                  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h4; cases okFuel_inv h4
                  | true =>
                    simp only [↓reduceIte] at h4
                    cases okFuel_inv h4
                    have hCEq := (ih r3 (by omega)).2.1 ctx c1 c2 (subst2 m1 lhs (.refl aTy lhs)) ⟨r4, hr4⟩ hwf hc1' hc2' hC
                    have ht1 : SemTyped env ev ctx (.j m1 c1 eq1) (subst2 m1 rhs eq1) := .j hlm1 heq1' hm1' hc1'
                    have ht2 : SemTyped env ev ctx (.j m2 c2 eq2) (subst2 m1 rhs eq1) :=
                      .convSem (.j hlm2 heq2' hm2' hc2_m2) (semTyped_validity hWF hwf ht1) (fun ρ hρ => by
                        obtain ⟨_, _, _, _, hrhs⟩ := semIsType_id_inv heqTyW
                        have hrhsM := semTyped_evalT hWF.sat hrhs hρ
                        have heqM := semTyped_evalT hWF.sat heq1' hρ
                        rw [evalT_subst2, evalT_subst2, ← heqEq ρ hρ]
                        have hsat : CtxSatT ev ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)))
                            (consEnv (evalT ev eq1 ρ) (consEnv (evalT ev rhs ρ) ρ)) :=
                          CtxSatT_push (CtxSatT_push hρ hrhsM) (by
                            simp only [evalT, evalT_lift, dropAt_succ_zero_cons, dropAt_zero, consEnv]
                            exact heqM)
                        exact (hMEq _ hsat).symm)
                    exact ⟨ht1, ht2, fun ρ hρ => by simp only [evalT]; exact hCEq ρ hρ⟩
          | _ => cases okFuel_inv h2
  · -- elimW
    rename_i m1 st1 s1 m2 st2 s2
    obtain ⟨_, haT⟩ := semWFExpr_to_typed ha (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, hbT⟩ := semWFExpr_to_typed hb (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, ⟨sh1, pos1, lm1, hlm1, hs1, hm1, hst1, rfl⟩, _⟩ := semTyped_peel haT
    obtain ⟨_, ⟨sh2, pos2, lm2, hlm2, hs2, hm2, hst2, rfl⟩, _⟩ := semTyped_peel hbT
    cases hsn : eqNeutral env ctx s1 s2 fuel' with
    | error err => rw [hsn] at hcall; cases hcall
    | ok q1 =>
      rcases q1 with ⟨sTyOpt, ⟨r1, hr1⟩⟩
      rw [hsn] at hcall; dsimp only at hcall
      obtain ⟨rem1, h1⟩ := liftRes_inv hcall
      cases sTyOpt with
      | none => cases okFuel_inv h1
      | some sTy =>
        dsimp only at h1
        obtain ⟨hs1_t, hs2_t, hsEq⟩ := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.1 ctx s1 s2 sTy ⟨r1, hr1⟩ hwf
          (Or.inr ⟨_, hs1⟩) (Or.inr ⟨_, hs2⟩) hsn
        cases hws : whnf env sTy true r1 with
        | error err => rw [hws] at h1; cases h1
        | ok q2 =>
          rcases q2 with ⟨sTyW, ⟨r2, hr2⟩⟩
          rw [hws] at h1; dsimp only at h1
          obtain ⟨rem2, h2⟩ := liftRes_inv h1
          obtain ⟨hsTyW, hsTyEq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hs1_t) true hws
          cases sTyW with
          | w shape pos =>
            dsimp only at h2
            obtain ⟨⟨l1, hl1, hsh⟩, ⟨l2, hl2, hpos⟩⟩ := semIsType_w_inv hsTyW
            have hs1' : SemTyped env ev ctx s1 (.w shape pos) := .convSem hs1_t hsTyW hsTyEq
            have hs2' : SemTyped env ev ctx s2 (.w shape pos) := .convSem hs2_t hsTyW hsTyEq
            have hw1_wf := semTyped_validity hWF hwf hs1
            have hw2_wf := semTyped_validity hWF hwf hs2
            have hw1_eq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev (.w sh1 pos1) ρ = evalT ev (.w shape pos) ρ :=
              fun ρ hρ => (semTyped_type_compat hWF.sat hs1 hs1' hρ).eq_of_cW
            have hw2_eq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev (.w sh2 pos2) ρ = evalT ev (.w shape pos) ρ :=
              fun ρ hρ => (semTyped_type_compat hWF.sat hs2 hs2' hρ).eq_of_cW
            have hm1' : SemTyped env ev (ctx.push (.w shape pos)) m1 (.sort lm1) :=
              semTyped_ctx_push_conv hWF.closed hm1 hw1_wf (fun ρ hρ => (hw1_eq ρ hρ).symm)
            have hm2' : SemTyped env ev (ctx.push (.w shape pos)) m2 (.sort lm2) :=
              semTyped_ctx_push_conv hWF.closed hm2 hw2_wf (fun ρ hρ => (hw2_eq ρ hρ).symm)
            cases hmEq : isDefEqTy env (ctx.push (.w shape pos)) m1 m2 r2 with
            | error err => rw [hmEq] at h2; cases h2
            | ok q3 =>
              rcases q3 with ⟨eqM, ⟨r3, hr3⟩⟩
              rw [hmEq] at h2; dsimp only at h2
              obtain ⟨rem3, h3⟩ := liftRes_inv h2
              cases eqM with
              | false => simp only [Bool.not_false, ↓reduceIte] at h3; cases okFuel_inv h3
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
                have hMEq := (ih r2 (by omega)).1 (ctx.push (.w shape pos)) m1 m2 ⟨r3, hr3⟩
                  (semCtxWF_push hWF.closed hwf (max_le3 hl1 hl2) (.w hl1 hl2 hsh hpos))
                  (.ofSort hlm1 hm1') (.ofSort hlm2 hm2') hmEq
                obtain ⟨hwfSt1, hstTy1⟩ := elimW_wf hWF hwf hsTyW hlm1 hm1'
                obtain ⟨_, hstTy2⟩ := elimW_wf hWF hwf hsTyW hlm2 hm2'
                have mkWSt : ∀ sh0 pos0 m0 st0 lm0,
                    SemIsType env ev ctx (.w sh0 pos0) →
                    (∀ ρ, CtxSatT ev ctx ρ → evalT ev (.w sh0 pos0) ρ = evalT ev (.w shape pos) ρ) →
                    (hlm0 : lm0 ≤ 3) →
                    (hm0 : SemTyped env ev (ctx.push (.w sh0 pos0)) m0 (.sort lm0)) →
                    SemTyped env ev
                      (((ctx.push sh0).push (.pi pos0 (lift (.w sh0 pos0) 2 0))).push
                        (.pi (lift pos0 1 0) (subst (lift m0 3 1) (.app (.var 1) (.var 0)))))
                      st0 (subst (lift m0 3 1) (.sup (lift sh0 3 0) (lift pos0 3 1) (.var 2) (.var 1))) →
                    SemTyped env ev
                      (((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
                        (.pi (lift pos 1 0) (subst (lift m0 3 1) (.app (.var 1) (.var 0)))))
                      st0 (subst (lift m0 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) := by
                  intro sh0 pos0 m0 st0 lm0 hw0 h0eq hlm0 hm0 hst0
                  obtain ⟨⟨l01, hl01, hsh0⟩, ⟨l02, hl02, hpos0⟩⟩ := semIsType_w_inv hw0
                  have hm0' : SemTyped env ev (ctx.push (.w shape pos)) m0 (.sort lm0) :=
                    semTyped_ctx_push_conv hWF.closed hm0 hw0 (fun ρ hρ => (h0eq ρ hρ).symm)
                  obtain ⟨_, hstTy0⟩ := elimW_wf hWF hwf hsTyW hlm0 hm0'
                  have hsh0_eq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev shape ρ = evalT ev sh0 ρ := fun ρ hρ =>
                    (cW_inj (by simpa [evalT] using h0eq ρ hρ)).1.symm
                  have hpos0_eq : ∀ ρ, CtxSatT ev (ctx.push shape) ρ → evalT ev pos ρ = evalT ev pos0 ρ := fun ρ hρ => by
                    have htail := (ctxLiftRel_push1 ev ctx shape).2 ρ hρ
                    have h0 : ρ 0 ∈' El (evalT ev sh0 (dropAt 1 0 ρ)) := by
                      have h := hρ 0 (lift shape 1 0) (ctx_lookup_push_zero ctx shape)
                      rw [evalT_lift, hsh0_eq _ htail] at h; exact h
                    have := (cW_inj (by simpa [evalT] using h0eq _ htail)).2 (ρ 0) h0
                    simpa [consEnv_dropAt_succ 0 ρ, dropAt_zero] using this.symm
                  have heq1 : CtxEquiv env ev (ctx.push sh0) (ctx.push shape) :=
                    ctxEquiv_push hWF.closed (ctxEquiv_refl env ev ctx) (.ofSort hl01 hsh0) hsh0_eq
                  have hfTy0 : SemIsType env ev (ctx.push sh0) (.pi pos0 (lift (.w sh0 pos0) 2 0)) :=
                    .ofSort (max_le3 hl02 (max_le3 hl01 hl02))
                      (.pi hl02 (max_le3 hl01 hl02) hpos0 (by simpa [lift] using semTyped_weaken2 hWF.closed (.w hl01 hl02 hsh0 hpos0)))
                  have heq2 : CtxEquiv env ev
                      ((ctx.push sh0).push (.pi pos0 (lift (.w sh0 pos0) 2 0)))
                      ((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0))) :=
                    ctxEquiv_push hWF.closed heq1 (semIsType_ctx_conv hWF.closed hfTy0 heq1) (fun ρ hρ => by
                      have htail := (ctxLiftRel_push1 ev ctx shape).2 ρ hρ
                      simp only [evalT]
                      refine cPi_congr (hpos0_eq ρ hρ) (fun x _ => ?_)
                      rw [evalT_lift, evalT_lift, dropAt_succ_zero_cons]
                      exact (h0eq _ htail).symm)
                  have hihTy0 : SemIsType env ev ((ctx.push sh0).push (.pi pos0 (lift (.w sh0 pos0) 2 0)))
                      (.pi (lift pos0 1 0) (subst (lift m0 3 1) (.app (.var 1) (.var 0)))) := by
                    have hpos0_1 : SemTyped env ev ((ctx.push sh0).push (.pi pos0 (lift (.w sh0 pos0) 2 0)))
                        (lift pos0 1 0) (.sort l02) := by
                      simpa [lift] using semTyped_weaken1 hWF.closed (A := .pi pos0 (lift (.w sh0 pos0) 2 0)) hpos0
                    let c0 := ((ctx.push sh0).push (.pi pos0 (lift (.w sh0 pos0) 2 0))).push (lift pos0 1 0)
                    have hm0_3 : SemTyped env ev (c0.push (lift (.w sh0 pos0) 3 0)) (lift m0 3 1) (.sort lm0) := by
                      simpa [lift] using semTyped_lift hWF.closed hm0
                        (ctxLiftRel_push (ctxLiftRel_comp0 (ctxLiftRel_comp0 (ctxLiftRel_push1 ev ctx sh0)
                          (ctxLiftRel_push1 ev (ctx.push sh0) _)) (ctxLiftRel_push1 ev _ _)))
                    have hv1 : SemTyped env ev c0 (.var 1) (.pi (lift pos0 2 0) (lift (.w sh0 pos0) 4 0)) := by
                      refine .var ?_; rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; simp only [Option.map_some]
                      rw [lift_lift (.pi pos0 (lift (.w sh0 pos0) 2 0)) 1 1 0 0 (Nat.le_refl _) (Nat.zero_le _)]
                      have hpi : lift (.pi pos0 (lift (.w sh0 pos0) 2 0)) 2 0 =
                          .pi (lift pos0 2 0) (lift (lift (.w sh0 pos0) 2 0) 2 1) := rfl
                      rw [hpi, lift_lift (.w sh0 pos0) 2 2 0 1 (by omega) (by omega)]
                    have hv0 : SemTyped env ev c0 (.var 0) (lift pos0 2 0) :=
                      .var (by rw [ctx_lookup_push_zero, lift_lift pos0 1 1 0 0 (Nat.le_refl _) (Nat.zero_le _)])
                    have happ : SemTyped env ev c0 (.app (.var 1) (.var 0)) (lift (.w sh0 pos0) 3 0) := by
                      have h := SemTyped.app hv1 hv0
                      rwa [subst, substAt_lift_same (.w sh0 pos0) (.var 0) 4 0 0 (by omega) (by omega)] at h
                    exact .ofSort (max_le3 hl02 hlm0) (.pi hl02 hlm0 hpos0_1
                      (by simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hm0_3 happ))
                  have heq3 := ctxEquiv_push hWF.closed heq2 (semIsType_ctx_conv hWF.closed hihTy0 heq2)
                    (A2 := .pi (lift pos 1 0) (subst (lift m0 3 1) (.app (.var 1) (.var 0)))) (fun ρ hρ => by
                    have htail := (ctxLiftRel_push1 ev (ctx.push shape) _).2 ρ hρ
                    simp only [evalT]
                    refine cPi_congr (by rw [evalT_lift, evalT_lift]; exact hpos0_eq _ htail) (fun x _ => rfl))
                  exact .convSem (semTyped_ctx_conv hWF.closed hst0 heq3) hstTy0
                    (fun ρ _ => by simp [evalT, evalT_subst, evalT_lift])
                have hst1' := mkWSt sh1 pos1 m1 st1 lm1 hw1_wf hw1_eq hlm1 hm1 hst1
                have hst2_m2 := mkWSt sh2 pos2 m2 st2 lm2 hw2_wf hw2_eq hlm2 hm2 hst2
                -- Convert `hst2_m2` from `m2` to `m1`
                have hst2' : SemTyped env ev
                    (((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
                      (.pi (lift pos 1 0) (subst (lift m1 3 1) (.app (.var 1) (.var 0)))))
                    st2 (subst (lift m1 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) := by
                  have hihTy2 : SemIsType env ev ((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0)))
                      (.pi (lift pos 1 0) (subst (lift m2 3 1) (.app (.var 1) (.var 0)))) := by
                    have hpos1 : SemTyped env ev ((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0)))
                        (lift pos 1 0) (.sort l2) := by
                      simpa [lift] using semTyped_weaken1 hWF.closed (A := .pi pos (lift (.w shape pos) 2 0)) hpos
                    let c0 := ((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push (lift pos 1 0)
                    have hm2_3 : SemTyped env ev (c0.push (lift (.w shape pos) 3 0)) (lift m2 3 1) (.sort lm2) := by
                      simpa [lift] using semTyped_lift hWF.closed hm2'
                        (ctxLiftRel_push (ctxLiftRel_comp0 (ctxLiftRel_comp0 (ctxLiftRel_push1 ev ctx shape)
                          (ctxLiftRel_push1 ev (ctx.push shape) _)) (ctxLiftRel_push1 ev _ _)))
                    have hv1 : SemTyped env ev c0 (.var 1) (.pi (lift pos 2 0) (lift (.w shape pos) 4 0)) := by
                      refine .var ?_; rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; simp only [Option.map_some]
                      rw [lift_lift (.pi pos (lift (.w shape pos) 2 0)) 1 1 0 0 (Nat.le_refl _) (Nat.zero_le _)]
                      have hpi : lift (.pi pos (lift (.w shape pos) 2 0)) 2 0 =
                          .pi (lift pos 2 0) (lift (lift (.w shape pos) 2 0) 2 1) := rfl
                      rw [hpi, lift_lift (.w shape pos) 2 2 0 1 (by omega) (by omega)]
                    have hv0 : SemTyped env ev c0 (.var 0) (lift pos 2 0) :=
                      .var (by rw [ctx_lookup_push_zero, lift_lift pos 1 1 0 0 (Nat.le_refl _) (Nat.zero_le _)])
                    have happ : SemTyped env ev c0 (.app (.var 1) (.var 0)) (lift (.w shape pos) 3 0) := by
                      have h := SemTyped.app hv1 hv0
                      rwa [subst, substAt_lift_same (.w shape pos) (.var 0) 4 0 0 (by omega) (by omega)] at h
                    exact .ofSort (max_le3 hl2 hlm2) (.pi hl2 hlm2 hpos1
                      (by simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hm2_3 happ))
                  have hconv := semTyped_ctx_push_conv hWF.closed hst2_m2 hihTy2
                    (A2 := .pi (lift pos 1 0) (subst (lift m1 3 1) (.app (.var 1) (.var 0)))) (fun ρ hρ => by
                    have htail1 := (ctxLiftRel_push1 ev (ctx.push shape) _).2 ρ hρ
                    have htail2 := (ctxLiftRel_push1 ev ctx shape).2 (dropAt 1 0 ρ) htail1
                    have hd2 : dropAt 1 0 (dropAt 1 0 ρ) = dropAt 2 0 ρ := by
                      funext i; simp only [dropAt, Nat.not_lt_zero, ↓reduceIte]
                    rw [hd2] at htail2
                    have hfM : ρ 0 ∈' El (evalT ev (.pi (lift pos 1 0) (lift (.w shape pos) 3 0)) ρ) := by
                      have := hρ 0 (lift (.pi pos (lift (.w shape pos) 2 0)) 1 0) (ctx_lookup_push_zero _ _)
                      have hpi : lift (.pi pos (lift (.w shape pos) 2 0)) 1 0 =
                          .pi (lift pos 1 0) (lift (lift (.w shape pos) 2 0) 1 1) := rfl
                      rw [hpi, lift_lift (.w shape pos) 2 1 0 1 (by omega) (by omega)] at this
                      exact this
                    simp only [evalT, El_cPi, evalT_lift] at hfM ⊢
                    refine cPi_congr rfl (fun b hb => ?_)
                    have hfb := appSet_mem hfM hb
                    simp only [dropAt_succ_zero_cons] at hfb
                    simp only [evalT_subst, evalT_lift, dropAt_cons, dropAt_succ_zero_cons, evalT, consEnv]
                    exact hMEq _ (CtxSatT_push htail2 hfb))
                  refine .convSem hconv hstTy1 (fun ρ hρ => ?_)
                  have htail1 := (ctxLiftRel_push1 ev ((ctx.push shape).push _) _).2 ρ hρ
                  have htail2 := (ctxLiftRel_push1 ev (ctx.push shape) _).2 (dropAt 1 0 ρ) htail1
                  have htail3 := (ctxLiftRel_push1 ev ctx shape).2 (dropAt 1 0 (dropAt 1 0 ρ)) htail2
                  have hd3 : dropAt 1 0 (dropAt 1 0 (dropAt 1 0 ρ)) = dropAt 3 0 ρ := by
                    funext i; simp only [dropAt, Nat.not_lt_zero, ↓reduceIte]
                  have hd2 : dropAt 1 0 (dropAt 1 0 ρ) = dropAt 2 0 ρ := by
                    funext i; simp only [dropAt, Nat.not_lt_zero, ↓reduceIte]
                  rw [hd3] at htail3
                  have haM : ρ 2 ∈' El (evalT ev shape (dropAt 3 0 ρ)) := by
                    have h := hρ 2 _ (by rw [ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
                    dsimp only [Option.map_some] at h
                    rw [lift_lift shape 1 1 0 0 (by omega) (by omega), lift_lift shape 2 1 0 0 (by omega) (by omega),
                        evalT_lift] at h
                    exact h
                  have hfM : ρ 1 ∈' piSet (El (evalT ev pos (consEnv (ρ 2) (dropAt 3 0 ρ))))
                      (fun _ => wSet (El (evalT ev shape (dropAt 3 0 ρ))) (fun x => El (evalT ev pos (consEnv x (dropAt 3 0 ρ))))) := by
                    have h := hρ 1 _ (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
                    dsimp only [Option.map_some] at h
                    rw [lift_lift _ 1 1 0 0 (by omega) (by omega)] at h
                    have hpi : lift (.pi pos (lift (.w shape pos) 2 0)) 2 0 =
                        .pi (lift pos 2 0) (lift (lift (.w shape pos) 2 0) 2 1) := rfl
                    rw [hpi, lift_lift (.w shape pos) 2 2 0 1 (by omega) (by omega)] at h
                    simp only [evalT, El_cPi, evalT_lift, dropAt_succ_zero_cons, El_cW] at h
                    simpa [consEnv_dropAt_succ 2 ρ] using h
                  have hsupM : pairSet (ρ 2) (ρ 1) ∈' El (evalT ev (.w shape pos) (dropAt 3 0 ρ)) := by
                    simp only [evalT, El_cW]; exact sup_mem_wSet haM hfM
                  simp only [evalT_subst, evalT_lift, dropAt_cons, evalT]
                  exact (hMEq _ (CtxSatT_push htail3 hsupM)).symm
                cases hSt : isDefEq env _ st1 st2 _ r3 with
                | error err => rw [hSt] at h3; cases h3
                | ok q4 =>
                  rcases q4 with ⟨eqSt, ⟨r4, hr4⟩⟩
                  rw [hSt] at h3; dsimp only at h3
                  obtain ⟨_, h4⟩ := liftRes_inv h3
                  cases eqSt with
                  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h4; cases okFuel_inv h4
                  | true =>
                    simp only [↓reduceIte] at h4
                    cases okFuel_inv h4
                    have hStEq := (ih r3 (by omega)).2.1 _ st1 st2 _ ⟨r4, hr4⟩ hwfSt1 hst1' hst2' hSt
                    have ht1 : SemTyped env ev ctx (.elimW m1 st1 s1) (subst m1 s1) :=
                      .elimW hlm1 hs1' hm1' hst1'
                    have ht2 : SemTyped env ev ctx (.elimW m2 st2 s2) (subst m1 s1) :=
                      .convSem (.elimW hlm2 hs2' hm2' hst2_m2) (semTyped_validity hWF hwf ht1)
                        (fun ρ hρ => by
                          rw [evalT_subst, evalT_subst, ← hsEq ρ hρ]
                          exact (hMEq _ (CtxSatT_push hρ (semTyped_evalT hWF.sat hs1' hρ))).symm)
                    refine ⟨ht1, ht2, fun ρ hρ => ?_⟩
                    have hwm := semTyped_evalT hWF.sat hs1' hρ; simp only [evalT, El_cW] at hwm
                    simp only [evalT, ← hsEq ρ hρ]
                    refine (elimWSet_congr (m := m1) ?_ ?_ _ hwm).2
                    · intro a f ihv haM hfM hihM
                      have hsat := elimW_ctxSatT hρ haM hfM hihM
                      have := semTyped_evalT hWF.sat hst1' hsat
                      simpa [evalT, evalT_subst, evalT_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv] using this
                    · intro a f ihv haM hfM hihM
                      exact hStEq _ (elimW_ctxSatT hρ haM hfM hihM)
          | _ => cases okFuel_inv h2
  · -- elimWf
    rename_i m1 st1 s1 m2 st2 s2
    obtain ⟨_, haT⟩ := semWFExpr_to_typed ha (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, hbT⟩ := semWFExpr_to_typed hb (by intro h; cases h) (by intro _ _ h; cases h)
    obtain ⟨_, ⟨l1_, sh1, ar1, lm1, hl1_, hlm1, har1, hs1, hm1, hst1, rfl⟩, _⟩ := semTyped_peel haT
    obtain ⟨_, ⟨l2_, sh2, ar2, lm2, hl2_, hlm2, har2, hs2, hm2, hst2, rfl⟩, _⟩ := semTyped_peel hbT
    cases hsn : eqNeutral env ctx s1 s2 fuel' with
    | error err => rw [hsn] at hcall; cases hcall
    | ok q1 =>
      rcases q1 with ⟨sTyOpt, ⟨r1, hr1⟩⟩
      rw [hsn] at hcall; dsimp only at hcall
      obtain ⟨rem1, h1⟩ := liftRes_inv hcall
      cases sTyOpt with
      | none => cases okFuel_inv h1
      | some sTy =>
        dsimp only at h1
        obtain ⟨hs1_t, hs2_t, hsEq⟩ := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.1 ctx s1 s2 sTy ⟨r1, hr1⟩ hwf
          (Or.inr ⟨_, hs1⟩) (Or.inr ⟨_, hs2⟩) hsn
        cases hws : whnf env sTy true r1 with
        | error err => rw [hws] at h1; cases h1
        | ok q2 =>
          rcases q2 with ⟨sTyW, ⟨r2, hr2⟩⟩
          rw [hws] at h1; dsimp only at h1
          obtain ⟨rem2, h2⟩ := liftRes_inv h1
          obtain ⟨hsTyW, hsTyEq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hs1_t) true hws
          cases sTyW with
          | wf l shape arity =>
            dsimp only at h2
            obtain ⟨hl, hsh, har⟩ := semIsType_wf_inv hsTyW
            have hl3 : l ≤ 3 := le2_to_le3 hl
            have h03 : (0 : Level) ≤ 3 := by decide
            have hs1' : SemTyped env ev ctx s1 (.wf l shape arity) := .convSem hs1_t hsTyW hsTyEq
            have hs2' : SemTyped env ev ctx s2 (.wf l shape arity) := .convSem hs2_t hsTyW hsTyEq
            have hwf1_wf := semTyped_validity hWF hwf hs1
            have hwf2_wf := semTyped_validity hWF hwf hs2
            have hwf1_eq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev (.wf l1_ sh1 ar1) ρ = evalT ev (.wf l shape arity) ρ :=
              fun ρ hρ => (semTyped_type_compat hWF.sat hs1 hs1' hρ).eq_of_cWf
            have hwf2_eq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev (.wf l2_ sh2 ar2) ρ = evalT ev (.wf l shape arity) ρ :=
              fun ρ hρ => (semTyped_type_compat hWF.sat hs2 hs2' hρ).eq_of_cWf
            have hm1' : SemTyped env ev (ctx.push (.wf l shape arity)) m1 (.sort lm1) :=
              semTyped_ctx_push_conv hWF.closed hm1 hwf1_wf (fun ρ hρ => (hwf1_eq ρ hρ).symm)
            have hm2' : SemTyped env ev (ctx.push (.wf l shape arity)) m2 (.sort lm2) :=
              semTyped_ctx_push_conv hWF.closed hm2 hwf2_wf (fun ρ hρ => (hwf2_eq ρ hρ).symm)
            cases hmEq : isDefEqTy env (ctx.push (.wf l shape arity)) m1 m2 r2 with
            | error err => rw [hmEq] at h2; cases h2
            | ok q3 =>
              rcases q3 with ⟨eqM, ⟨r3, hr3⟩⟩
              rw [hmEq] at h2; dsimp only at h2
              obtain ⟨rem3, h3⟩ := liftRes_inv h2
              cases eqM with
              | false => simp only [Bool.not_false, ↓reduceIte] at h3; cases okFuel_inv h3
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
                have hMEq := (ih r2 (by omega)).1 (ctx.push (.wf l shape arity)) m1 m2 ⟨r3, hr3⟩
                  (semCtxWF_push hWF.closed hwf hl3 (.wf hl hsh har))
                  (.ofSort hlm1 hm1') (.ofSort hlm2 hm2') hmEq
                obtain ⟨hwfSt1, hstTy1⟩ := elimWf_wf hWF hwf hsTyW hlm1 hm1'
                obtain ⟨_, hstTy2⟩ := elimWf_wf hWF hwf hsTyW hlm2 hm2'
                have mkWfSt : ∀ l0 sh0 ar0 m0 st0 lm0,
                    SemIsType env ev ctx (.wf l0 sh0 ar0) →
                    (∀ ρ, CtxSatT ev ctx ρ → evalT ev (.wf l0 sh0 ar0) ρ = evalT ev (.wf l shape arity) ρ) →
                    (hlm0 : lm0 ≤ 3) →
                    (hm0 : SemTyped env ev (ctx.push (.wf l0 sh0 ar0)) m0 (.sort lm0)) →
                    SemTyped env ev
                      (((ctx.push sh0).push (mkVec l0 (lift (.wf l0 sh0 ar0) 1 0) ar0)).push
                        (.pi (mkFin (lift ar0 1 0))
                          (subst (lift m0 3 1) (mkNth l0 (lift (.wf l0 sh0 ar0) 3 0) (lift ar0 2 0) (.var 1) (.var 0)))))
                      st0 (subst (lift m0 3 1) (.supf l0 (lift sh0 3 0) (lift ar0 3 1) (.var 2) (.var 1))) →
                    SemTyped env ev
                      (((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
                        (.pi (mkFin (lift arity 1 0))
                          (subst (lift m0 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))))
                      st0 (subst (lift m0 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) := by
                  intro l0 sh0 ar0 m0 st0 lm0 hwf0 h0eq hlm0 hm0 hst0
                  obtain ⟨hl0, hsh0, har0⟩ := semIsType_wf_inv hwf0
                  have hl03 : l0 ≤ 3 := le2_to_le3 hl0
                  have hm0' : SemTyped env ev (ctx.push (.wf l shape arity)) m0 (.sort lm0) :=
                    semTyped_ctx_push_conv hWF.closed hm0 hwf0 (fun ρ hρ => (h0eq ρ hρ).symm)
                  obtain ⟨_, hstTy0⟩ := elimWf_wf hWF hwf hsTyW hlm0 hm0'
                  have hsh0_eq : ∀ ρ, CtxSatT ev ctx ρ → evalT ev shape ρ = evalT ev sh0 ρ := fun ρ hρ =>
                    (cWf_inj (by simpa [evalT] using h0eq ρ hρ)).2.1.symm
                  have har0_eq : ∀ ρ, CtxSatT ev (ctx.push shape) ρ → evalT ev arity ρ = evalT ev ar0 ρ := fun ρ hρ => by
                    have htail := (ctxLiftRel_push1 ev ctx shape).2 ρ hρ
                    have h0 : ρ 0 ∈' El (evalT ev sh0 (dropAt 1 0 ρ)) := by
                      have h := hρ 0 (lift shape 1 0) (ctx_lookup_push_zero ctx shape)
                      rw [evalT_lift, hsh0_eq _ htail] at h; exact h
                    have := (cWf_inj (by simpa [evalT] using h0eq _ htail)).2.2 (ρ 0) h0
                    simpa [consEnv_dropAt_succ 0 ρ, dropAt_zero] using this.symm
                  have heq1 : CtxEquiv env ev (ctx.push sh0) (ctx.push shape) :=
                    ctxEquiv_push hWF.closed (ctxEquiv_refl env ev ctx) (.ofSort hl03 hsh0) hsh0_eq
                  have hcsTy0 : SemIsType env ev (ctx.push sh0) (mkVec l0 (lift (.wf l0 sh0 ar0) 1 0) ar0) :=
                    .ofSort hl03 (semTyped_mkVec hWF.closed hl0
                      (by simpa [lift] using semTyped_weaken1 hWF.closed (A := sh0) (.wf hl0 hsh0 har0)) har0)
                  have heq2 : CtxEquiv env ev
                      ((ctx.push sh0).push (mkVec l0 (lift (.wf l0 sh0 ar0) 1 0) ar0))
                      ((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)) :=
                    ctxEquiv_push hWF.closed heq1 (semIsType_ctx_conv hWF.closed hcsTy0 heq1) (fun ρ hρ => by
                      have htail := (ctxLiftRel_push1 ev ctx shape).2 ρ hρ
                      have hl0_eq := (cWf_inj (by simpa [evalT] using h0eq _ htail)).1
                      have hnat := semTyped_evalT hWF.sat har hρ; simp only [evalT, El_cNat] at hnat
                      rcases mem_natSet.mp hnat with ⟨n, hn⟩
                      have hn0 : evalT ev ar0 ρ = natOfNat n := (har0_eq ρ hρ).symm.trans hn
                      simp only [mkVec, evalT, hn, hn0, evalT_lift, dropAt_succ_zero_cons, dropAt_zero, consEnv]
                      clear hn hn0 hnat
                      induction n with
                      | zero => rw [elimNatSet_zero, elimNatSet_zero, hl0_eq]
                      | succ k ihk =>
                        change elimNatSet _ _ (succSet (natOfNat k)) = elimNatSet _ _ (succSet (natOfNat k))
                        rw [elimNatSet_succ, elimNatSet_succ]
                        exact cSigma_congr (h0eq _ htail).symm (fun _ _ => ihk))
                  have hihTy0 : SemIsType env ev ((ctx.push sh0).push (mkVec l0 (lift (.wf l0 sh0 ar0) 1 0) ar0))
                      (.pi (mkFin (lift ar0 1 0))
                        (subst (lift m0 3 1) (mkNth l0 (lift (.wf l0 sh0 ar0) 3 0) (lift ar0 2 0) (.var 1) (.var 0)))) := by
                    have har0_1 : SemTyped env ev ((ctx.push sh0).push (mkVec l0 (lift (.wf l0 sh0 ar0) 1 0) ar0))
                        (lift ar0 1 0) .nat := by
                      simpa [lift] using semTyped_weaken1 hWF.closed (A := mkVec l0 (lift (.wf l0 sh0 ar0) 1 0) ar0) har0
                    let c0 := ((ctx.push sh0).push (mkVec l0 (lift (.wf l0 sh0 ar0) 1 0) ar0)).push (mkFin (lift ar0 1 0))
                    have hm0_3 : SemTyped env ev (c0.push (lift (.wf l0 sh0 ar0) 3 0)) (lift m0 3 1) (.sort lm0) := by
                      simpa [lift] using semTyped_lift hWF.closed hm0
                        (ctxLiftRel_push (ctxLiftRel_comp0 (ctxLiftRel_comp0 (ctxLiftRel_push1 ev ctx sh0)
                          (ctxLiftRel_push1 ev (ctx.push sh0) _)) (ctxLiftRel_push1 ev _ _)))
                    have hv1 : SemTyped env ev c0 (.var 1) (mkVec l0 (lift (.wf l0 sh0 ar0) 3 0) (lift ar0 2 0)) := by
                      refine .var ?_; rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; simp only [Option.map_some]
                      rw [lift_lift _ 1 1 0 0 (Nat.le_refl _) (Nat.zero_le _), lift_mkVec,
                          lift_lift (.wf l0 sh0 ar0) 1 2 0 0 (by omega) (by omega)]
                    have hv0 : SemTyped env ev c0 (.var 0) (mkFin (lift ar0 2 0)) :=
                      .var (by rw [ctx_lookup_push_zero, lift_mkFin, lift_lift ar0 1 1 0 0 (Nat.le_refl _) (Nat.zero_le _)])
                    have hnth := semTyped_mkNth hWF.closed hWF.sat hl0
                      (by simpa [lift] using semTyped_weaken3 hWF.closed (.wf hl0 hsh0 har0))
                      (by simpa [lift] using semTyped_weaken2 hWF.closed har0) hv1 hv0
                    exact .ofSort (max_le3 h03 hlm0) (.pi h03 hlm0 (semTyped_mkFin har0_1)
                      (by simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hm0_3 hnth))
                  have heq3 := ctxEquiv_push hWF.closed heq2 (semIsType_ctx_conv hWF.closed hihTy0 heq2)
                    (A2 := .pi (mkFin (lift arity 1 0))
                      (subst (lift m0 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0))))
                    (fun ρ hρ => by
                    have htail1 := (ctxLiftRel_push1 ev (ctx.push shape) _).2 ρ hρ
                    have htail2 := (ctxLiftRel_push1 ev ctx shape).2 (dropAt 1 0 ρ) htail1
                    have hd2 : dropAt 1 0 (dropAt 1 0 ρ) = dropAt 2 0 ρ := by
                      funext i; simp only [dropAt, Nat.not_lt_zero, ↓reduceIte]
                    rw [hd2] at htail2
                    have hnat := semTyped_evalT hWF.sat har htail1; simp only [evalT, El_cNat] at hnat
                    rcases mem_natSet.mp hnat with ⟨n, hn⟩
                    have hn0 : evalT ev ar0 (dropAt 1 0 ρ) = natOfNat n := (har0_eq _ htail1).symm.trans hn
                    have hfinEq : evalT ev (mkFin (lift arity 1 0)) ρ = evalT ev (mkFin (lift ar0 1 0)) ρ := by
                      simp only [mkFin, evalT, evalT_lift, hn, hn0]
                    have hcsM : ρ 0 ∈' vecSet (El (evalT ev (.wf l shape arity) (dropAt 2 0 ρ))) n := by
                      have h := hρ 0 _ (ctx_lookup_push_zero _ _)
                      rw [lift_mkVec, lift_lift _ 1 1 0 0 (by omega) (by omega)] at h
                      rw [El_evalT_mkVec ev l (lift (.wf l shape arity) 2 0) (lift arity 1 0) ρ n
                        (by rw [evalT_lift]; exact hn)] at h
                      rwa [evalT_lift] at h
                    have hcsM0 : ρ 0 ∈' vecSet (El (evalT ev (.wf l0 sh0 ar0) (dropAt 2 0 ρ))) n := by
                      rwa [h0eq _ htail2]
                    simp only [evalT]
                    refine cPi_congr hfinEq (fun idx hidx => ?_)
                    have hidx' : idx ∈' finSet n := by
                      rwa [El_evalT_mkFin ev (lift arity 1 0) ρ n (by rw [evalT_lift]; exact hn)] at hidx
                    have hnth1 : evalT ev (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0))
                        (consEnv idx ρ) = nthSet n (ρ 0) idx :=
                      evalT_mkNth ev l _ _ (.var 1) (.var 0) (consEnv idx ρ) n
                        (by rw [evalT_lift, dropAt_succ_zero_cons]; exact hn)
                        (by rw [evalT_lift, dropAt_succ_zero_cons]; exact hcsM) hidx'
                    have hnth0 : evalT ev (mkNth l0 (lift (.wf l0 sh0 ar0) 3 0) (lift ar0 2 0) (.var 1) (.var 0))
                        (consEnv idx ρ) = nthSet n (ρ 0) idx :=
                      evalT_mkNth ev l0 _ _ (.var 1) (.var 0) (consEnv idx ρ) n
                        (by rw [evalT_lift, dropAt_succ_zero_cons]; exact hn0)
                        (by rw [evalT_lift, dropAt_succ_zero_cons]; exact hcsM0) hidx'
                    simp only [evalT_subst, evalT_lift, dropAt_cons, hnth1, hnth0])
                  exact .convSem (semTyped_ctx_conv hWF.closed hst0 heq3) hstTy0
                    (fun ρ _ => by simp [evalT, evalT_subst, evalT_lift])
                have hst1' := mkWfSt l1_ sh1 ar1 m1 st1 lm1 hwf1_wf hwf1_eq hlm1 hm1 hst1
                have hst2_m2 := mkWfSt l2_ sh2 ar2 m2 st2 lm2 hwf2_wf hwf2_eq hlm2 hm2 hst2
                -- Convert `hst2_m2` from `m2` to `m1`
                have hst2' : SemTyped env ev
                    (((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
                      (.pi (mkFin (lift arity 1 0))
                        (subst (lift m1 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))))
                    st2 (subst (lift m1 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) := by
                  have hihTy2 : SemIsType env ev ((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity))
                      (.pi (mkFin (lift arity 1 0))
                        (subst (lift m2 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))) := by
                    have har1_ : SemTyped env ev ((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity))
                        (lift arity 1 0) .nat := by
                      simpa [lift] using semTyped_weaken1 hWF.closed (A := mkVec l (lift (.wf l shape arity) 1 0) arity) har
                    let c0 := ((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push (mkFin (lift arity 1 0))
                    have hm2_3 : SemTyped env ev (c0.push (lift (.wf l shape arity) 3 0)) (lift m2 3 1) (.sort lm2) := by
                      simpa [lift] using semTyped_lift hWF.closed hm2'
                        (ctxLiftRel_push (ctxLiftRel_comp0 (ctxLiftRel_comp0 (ctxLiftRel_push1 ev ctx shape)
                          (ctxLiftRel_push1 ev (ctx.push shape) _)) (ctxLiftRel_push1 ev _ _)))
                    have hv1 : SemTyped env ev c0 (.var 1) (mkVec l (lift (.wf l shape arity) 3 0) (lift arity 2 0)) := by
                      refine .var ?_; rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; simp only [Option.map_some]
                      rw [lift_lift _ 1 1 0 0 (Nat.le_refl _) (Nat.zero_le _), lift_mkVec,
                          lift_lift (.wf l shape arity) 1 2 0 0 (by omega) (by omega)]
                    have hv0 : SemTyped env ev c0 (.var 0) (mkFin (lift arity 2 0)) :=
                      .var (by rw [ctx_lookup_push_zero, lift_mkFin, lift_lift arity 1 1 0 0 (Nat.le_refl _) (Nat.zero_le _)])
                    have hnth := semTyped_mkNth hWF.closed hWF.sat hl
                      (by simpa [lift] using semTyped_weaken3 hWF.closed (.wf hl hsh har))
                      (by simpa [lift] using semTyped_weaken2 hWF.closed har) hv1 hv0
                    exact .ofSort (max_le3 h03 hlm2) (.pi h03 hlm2 (semTyped_mkFin har1_)
                      (by simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hm2_3 hnth))
                  have hconv := semTyped_ctx_push_conv hWF.closed hst2_m2 hihTy2
                    (A2 := .pi (mkFin (lift arity 1 0))
                      (subst (lift m1 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0))))
                    (fun ρ hρ => by
                    have htail1 := (ctxLiftRel_push1 ev (ctx.push shape) _).2 ρ hρ
                    have htail2 := (ctxLiftRel_push1 ev ctx shape).2 (dropAt 1 0 ρ) htail1
                    have hd2 : dropAt 1 0 (dropAt 1 0 ρ) = dropAt 2 0 ρ := by
                      funext i; simp only [dropAt, Nat.not_lt_zero, ↓reduceIte]
                    rw [hd2] at htail2
                    have hnat := semTyped_evalT hWF.sat har htail1; simp only [evalT, El_cNat] at hnat
                    rcases mem_natSet.mp hnat with ⟨n, hn⟩
                    have hcsM : ρ 0 ∈' vecSet (El (evalT ev (.wf l shape arity) (dropAt 2 0 ρ))) n := by
                      have h := hρ 0 _ (ctx_lookup_push_zero _ _)
                      rw [lift_mkVec, lift_lift _ 1 1 0 0 (by omega) (by omega)] at h
                      rw [El_evalT_mkVec ev l (lift (.wf l shape arity) 2 0) (lift arity 1 0) ρ n
                        (by rw [evalT_lift]; exact hn)] at h
                      rwa [evalT_lift] at h
                    simp only [evalT]
                    refine cPi_congr rfl (fun idx hidx => ?_)
                    have hidx' : idx ∈' finSet n := by
                      rwa [El_evalT_mkFin ev (lift arity 1 0) ρ n (by rw [evalT_lift]; exact hn)] at hidx
                    have hnth : evalT ev (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0))
                        (consEnv idx ρ) = nthSet n (ρ 0) idx :=
                      evalT_mkNth ev l _ _ (.var 1) (.var 0) (consEnv idx ρ) n
                        (by rw [evalT_lift, dropAt_succ_zero_cons]; exact hn)
                        (by rw [evalT_lift, dropAt_succ_zero_cons]; exact hcsM) hidx'
                    simp only [evalT_subst, evalT_lift, dropAt_cons, dropAt_succ_zero_cons, hnth]
                    exact hMEq _ (CtxSatT_push htail2 (nthSet_mem_vecSet n (ρ 0) idx hcsM hidx')))
                  refine .convSem hconv hstTy1 (fun ρ hρ => ?_)
                  have htail1 := (ctxLiftRel_push1 ev ((ctx.push shape).push _) _).2 ρ hρ
                  have htail2 := (ctxLiftRel_push1 ev (ctx.push shape) _).2 (dropAt 1 0 ρ) htail1
                  have htail3 := (ctxLiftRel_push1 ev ctx shape).2 (dropAt 1 0 (dropAt 1 0 ρ)) htail2
                  have hd3 : dropAt 1 0 (dropAt 1 0 (dropAt 1 0 ρ)) = dropAt 3 0 ρ := by
                    funext i; simp only [dropAt, Nat.not_lt_zero, ↓reduceIte]
                  have hd2 : dropAt 1 0 (dropAt 1 0 ρ) = dropAt 2 0 ρ := by
                    funext i; simp only [dropAt, Nat.not_lt_zero, ↓reduceIte]
                  rw [hd3] at htail3
                  rw [hd2] at htail2
                  have haM : ρ 2 ∈' El (evalT ev shape (dropAt 3 0 ρ)) := by
                    have h := hρ 2 _ (by rw [ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
                    dsimp only [Option.map_some] at h
                    rw [lift_lift shape 1 1 0 0 (by omega) (by omega), lift_lift shape 2 1 0 0 (by omega) (by omega),
                        evalT_lift] at h
                    exact h
                  have hnat := semTyped_evalT hWF.sat har htail2; simp only [evalT, El_cNat] at hnat
                  rcases mem_natSet.mp hnat with ⟨n, hn⟩
                  have hcsM : ρ 1 ∈' vecSet (El (evalT ev (.wf l shape arity) (dropAt 3 0 ρ))) n := by
                    have h := hρ 1 _ (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
                    dsimp only [Option.map_some] at h
                    rw [lift_lift _ 1 1 0 0 (by omega) (by omega), lift_mkVec,
                        lift_lift (.wf l shape arity) 1 2 0 0 (by omega) (by omega)] at h
                    rw [El_evalT_mkVec ev l (lift (.wf l shape arity) 3 0) (lift arity 2 0) ρ n
                      (by rw [evalT_lift]; exact hn)] at h
                    rwa [evalT_lift] at h
                  have hsupfM : pairSet (ρ 2) (ρ 1) ∈' El (evalT ev (.wf l shape arity) (dropAt 3 0 ρ)) := by
                    simp only [evalT, El_cWf] at hcsM ⊢
                    have hto : toNatSet (evalT ev arity (consEnv (ρ 2) (dropAt 3 0 ρ))) = n := by
                      rw [consEnv_dropAt_succ 2 ρ, hn, toNatSet_natOfNat]
                    rw [← hto] at hcsM
                    exact supf_mem_wfSet haM hcsM
                  simp only [evalT_subst, evalT_lift, dropAt_cons, evalT]
                  exact (hMEq _ (CtxSatT_push htail3 hsupfM)).symm
                cases hSt : isDefEq env _ st1 st2 _ r3 with
                | error err => rw [hSt] at h3; cases h3
                | ok q4 =>
                  rcases q4 with ⟨eqSt, ⟨r4, hr4⟩⟩
                  rw [hSt] at h3; dsimp only at h3
                  obtain ⟨_, h4⟩ := liftRes_inv h3
                  cases eqSt with
                  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h4; cases okFuel_inv h4
                  | true =>
                    simp only [↓reduceIte] at h4
                    cases okFuel_inv h4
                    have hStEq := (ih r3 (by omega)).2.1 _ st1 st2 _ ⟨r4, hr4⟩ hwfSt1 hst1' hst2' hSt
                    have ht1 : SemTyped env ev ctx (.elimWf m1 st1 s1) (subst m1 s1) :=
                      .elimWf hl hlm1 har hs1' hm1' hst1'
                    have ht2 : SemTyped env ev ctx (.elimWf m2 st2 s2) (subst m1 s1) :=
                      .convSem (.elimWf hl hlm2 har hs2' hm2' hst2_m2) (semTyped_validity hWF hwf ht1)
                        (fun ρ hρ => by
                          rw [evalT_subst, evalT_subst, ← hsEq ρ hρ]
                          exact (hMEq _ (CtxSatT_push hρ (semTyped_evalT hWF.sat hs1' hρ))).symm)
                    refine ⟨ht1, ht2, fun ρ hρ => ?_⟩
                    have hwfm := semTyped_evalT hWF.sat hs1' hρ; simp only [evalT, El_cWf] at hwfm
                    simp only [evalT, ← hsEq ρ hρ]
                    refine (elimWfSet_congr (m := m1) ?_ ?_ ?_ _ hwfm).2
                    · intro a haM
                      have := semTyped_evalT hWF.sat har (CtxSatT_push hρ haM)
                      simpa [evalT, El_cNat] using this
                    · intro a cs ihv n haM hn hcsM hihM
                      have hsat := elimWf_ctxSatT (l := l) hρ haM hn hcsM hihM
                      have := semTyped_evalT hWF.sat hst1' hsat
                      simpa [evalT, evalT_subst, evalT_lift, dropAt_cons, dropAt_succ_zero_cons, dropAt_zero, consEnv] using this
                    · intro a cs ihv n haM hn hcsM hihM
                      exact hStEq _ (elimWf_ctxSatT (l := l) hρ haM hn hcsM hihM)
          | _ => cases okFuel_inv h2
  · -- catch-all
    cases okFuel_inv hcall

-- ---- Step 8, 9, 10: `inferSort`, `check`, `infer` & `semSoundAt_all` ----

private theorem step_inferSort {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    (fuel' : Nat) (ih : ∀ m, m < fuel' + 1 → SemSoundAt env ev m) :
    ∀ ctx e l (rem : { r : Nat // r ≤ fuel' + 1 }),
      SemCtxWF env ev ctx → exprLevelsWithin 3 e = true →
      inferSort env ctx e (fuel' + 1) = .ok (l, rem) →
      l ≤ 3 ∧ SemTyped env ev ctx e (.sort l) := by
  intro ctx e l rem hwf hlv hcall
  unfold inferSort at hcall
  cases hi : infer env ctx e fuel' with
  | error err => rw [hi] at hcall; cases hcall
  | ok p1 =>
    rcases p1 with ⟨ty, ⟨r1, hr1⟩⟩
    rw [hi] at hcall; dsimp only at hcall
    obtain ⟨rem1, h1⟩ := liftRes_inv hcall
    have he := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.2.2 ctx e ty ⟨r1, hr1⟩ hwf hlv hi
    cases hw : whnf env ty true r1 with
    | error err => rw [hw] at h1; cases h1
    | ok p2 =>
      rcases p2 with ⟨tyW, ⟨r2, hr2⟩⟩
      rw [hw] at h1; dsimp only at h1
      obtain ⟨_, h2⟩ := liftRes_inv h1
      obtain ⟨htyW, htyEq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf he) true hw
      cases tyW with
      | sort l' =>
        cases okFuel_inv h2
        exact ⟨semIsType_sort_le3 htyW, .convSem he htyW htyEq⟩
      | _ => cases h2

private theorem step_check {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    (fuel' : Nat) (ih : ∀ m, m < fuel' + 1 → SemSoundAt env ev m) :
    ∀ ctx e expected (rem : { r : Nat // r ≤ fuel' + 1 }),
      SemCtxWF env ev ctx → SemIsType env ev ctx expected → exprLevelsWithin 3 e = true →
      check env ctx e expected (fuel' + 1) = .ok ((), rem) →
      SemTyped env ev ctx e expected := by
  intro ctx e expected rem hwf hexp hlv hcall
  unfold check at hcall
  cases hi : infer env ctx e fuel' with
  | error err => rw [hi] at hcall; cases hcall
  | ok p1 =>
    rcases p1 with ⟨got, ⟨r1, hr1⟩⟩
    rw [hi] at hcall; dsimp only at hcall
    obtain ⟨rem1, h1⟩ := liftRes_inv hcall
    have he := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.2.2 ctx e got ⟨r1, hr1⟩ hwf hlv hi
    cases hdeq : isDefEqTy env ctx got expected r1 with
    | error err => rw [hdeq] at h1; cases h1
    | ok p2 =>
      rcases p2 with ⟨eq, ⟨r2, hr2⟩⟩
      rw [hdeq] at h1; dsimp only at h1
      obtain ⟨_, h2⟩ := liftRes_inv h1
      cases eq with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h2; cases h2
      | true =>
        have hEq := (ih r1 (by omega)).1 ctx got expected ⟨r2, hr2⟩ hwf (semTyped_validity hWF hwf he) hexp hdeq
        exact .convSem he hexp hEq

private theorem step_infer {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    (fuel' : Nat) (ih : ∀ m, m < fuel' + 1 → SemSoundAt env ev m) :
    ∀ ctx e ty (rem : { r : Nat // r ≤ fuel' + 1 }),
      SemCtxWF env ev ctx → exprLevelsWithin 3 e = true →
      infer env ctx e (fuel' + 1) = .ok (ty, rem) →
      SemTyped env ev ctx e ty := by
  intro ctx e ty rem hwf hlv hcall
  unfold infer at hcall
  cases e with
  | var i =>
    dsimp only at hcall
    cases hlk : ctx.lookup i with
    | none => rw [hlk] at hcall; cases hcall
    | some t => rw [hlk] at hcall; cases okFuel_inv hcall; exact .var hlk
  | const id =>
    dsimp only at hcall
    cases hg : env.get id with
    | none => rw [hg] at hcall; cases hcall
    | some d => rw [hg] at hcall; cases okFuel_inv hcall; exact .const hg
  | sort l =>
    dsimp only at hcall
    have hl2 : l ≤ 2 := le2_of_lt3 hlv
    cases hov : (l == UInt64.size.toUInt64 - 1) with
    | true => simp only [hov, ↓reduceIte] at hcall; cases hcall
    | false => simp only [hov, Bool.false_eq_true, ↓reduceIte] at hcall; cases okFuel_inv hcall; exact .sort hl2
  | pi dom cod =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    cases h1 : inferSort env ctx dom fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨l1, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      obtain ⟨hl1, hdom⟩ := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.1 ctx dom l1 ⟨r1, hr1⟩ hwf hlv.1 h1
      cases h2 : inferSort env (ctx.push dom) cod r1 with
      | error err => rw [h2] at hc1; cases hc1
      | ok p2 =>
        rcases p2 with ⟨l2, ⟨r2, hr2⟩⟩
        rw [h2] at hc1; dsimp only at hc1
        obtain ⟨_, hc2⟩ := liftRes_inv hc1
        cases okFuel_inv hc2
        obtain ⟨hl2, hcod⟩ := (ih r1 (by omega)).2.2.2.2.2.2.2.1 (ctx.push dom) cod l2 ⟨r2, hr2⟩
          (semCtxWF_push hWF.closed hwf hl1 hdom) hlv.2 h2
        exact .pi hl1 hl2 hdom hcod
  | lam dom body =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    cases h1 : inferSort env ctx dom fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨l1, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      obtain ⟨hl1, hdom⟩ := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.1 ctx dom l1 ⟨r1, hr1⟩ hwf hlv.1 h1
      cases h2 : infer env (ctx.push dom) body r1 with
      | error err => rw [h2] at hc1; cases hc1
      | ok p2 =>
        rcases p2 with ⟨cod, ⟨r2, hr2⟩⟩
        rw [h2] at hc1; dsimp only at hc1
        obtain ⟨_, hc2⟩ := liftRes_inv hc1
        cases okFuel_inv hc2
        have hbody := (ih r1 (by omega)).2.2.2.2.2.2.2.2.2 (ctx.push dom) body cod ⟨r2, hr2⟩
          (semCtxWF_push hWF.closed hwf hl1 hdom) hlv.2 h2
        exact .lam hl1 hdom hbody
  | app fn arg =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    cases h1 : infer env ctx fn fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨fTy, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      have hfn := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.2.2 ctx fn fTy ⟨r1, hr1⟩ hwf hlv.1 h1
      cases h2 : whnf env fTy true r1 with
      | error err => rw [h2] at hc1; cases hc1
      | ok p2 =>
        rcases p2 with ⟨fTyW, ⟨r2, hr2⟩⟩
        rw [h2] at hc1; dsimp only at hc1
        obtain ⟨rem2, hc2⟩ := liftRes_inv hc1
        obtain ⟨hfTyW, hfTyEq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hfn) true h2
        cases fTyW with
        | pi dom cod =>
          dsimp only at hc2
          obtain ⟨⟨ld, hld, hdom⟩, _⟩ := semIsType_pi_inv hfTyW
          cases h3 : check env ctx arg dom r2 with
          | error err => rw [h3] at hc2; cases hc2
          | ok p3 =>
            rcases p3 with ⟨_, ⟨r3, hr3⟩⟩
            rw [h3] at hc2; dsimp only at hc2
            obtain ⟨_, hc3⟩ := liftRes_inv hc2
            cases okFuel_inv hc3
            have harg := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ctx arg dom ⟨r3, hr3⟩ hwf (.ofSort hld hdom) hlv.2 h3
            exact .app (.convSem hfn hfTyW hfTyEq) harg
        | _ => cases hc2
  | sigma fstTy sndTy =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    cases h1 : inferSort env ctx fstTy fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨l1, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      obtain ⟨hl1, hf⟩ := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.1 ctx fstTy l1 ⟨r1, hr1⟩ hwf hlv.1 h1
      cases h2 : inferSort env (ctx.push fstTy) sndTy r1 with
      | error err => rw [h2] at hc1; cases hc1
      | ok p2 =>
        rcases p2 with ⟨l2, ⟨r2, hr2⟩⟩
        rw [h2] at hc1; dsimp only at hc1
        obtain ⟨_, hc2⟩ := liftRes_inv hc1
        cases okFuel_inv hc2
        obtain ⟨hl2, hs⟩ := (ih r1 (by omega)).2.2.2.2.2.2.2.1 (ctx.push fstTy) sndTy l2 ⟨r2, hr2⟩
          (semCtxWF_push hWF.closed hwf hl1 hf) hlv.2 h2
        exact .sigma hl1 hl2 hf hs
  | pair fstTy sndTy a b =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    cases h1 : infer env ctx a fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨gotA, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      have ha0 := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.2.2 ctx a gotA ⟨r1, hr1⟩ hwf hlv.1.2 h1
      by_cases hsm : (isSmallTypeHead fstTy && sameExpr gotA fstTy) = true
      · simp only [hsm, ↓reduceIte] at hc1
        simp only [Bool.and_eq_true] at hsm
        rw [sameExpr_eq hsm.2] at ha0
        obtain ⟨l1, hl1, hf⟩ := semIsType_of_head hsm.1 (semTyped_validity hWF hwf ha0)
        cases h2 : inferSort env (ctx.push fstTy) sndTy r1 with
        | error err => rw [h2] at hc1; cases hc1
        | ok p2 =>
          rcases p2 with ⟨l2, ⟨r2, hr2⟩⟩
          rw [h2] at hc1; dsimp only at hc1
          obtain ⟨rem2, hc2⟩ := liftRes_inv hc1
          obtain ⟨hl2, hs⟩ := (ih r1 (by omega)).2.2.2.2.2.2.2.1 (ctx.push fstTy) sndTy l2 ⟨r2, hr2⟩
            (semCtxWF_push hWF.closed hwf hl1 hf) hlv.1.1.2 h2
          have hsA : SemIsType env ev ctx (subst sndTy a) :=
            .ofSort hl2 (by simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hs ha0)
          cases h3 : check env ctx b (subst sndTy a) r2 with
          | error err => rw [h3] at hc2; cases hc2
          | ok p3 =>
            rcases p3 with ⟨_, ⟨r3, hr3⟩⟩
            rw [h3] at hc2; dsimp only at hc2
            obtain ⟨_, hc3⟩ := liftRes_inv hc2
            cases okFuel_inv hc3
            have hb := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ctx b (subst sndTy a) ⟨r3, hr3⟩ hwf hsA hlv.2 h3
            exact .pair hl1 hl2 hf hs ha0 hb
      · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at hc1
        cases h2 : inferSort env ctx fstTy r1 with
        | error err => rw [h2] at hc1; cases hc1
        | ok p2 =>
          rcases p2 with ⟨l1, ⟨r2, hr2⟩⟩
          rw [h2] at hc1; dsimp only at hc1
          obtain ⟨rem2, hc2⟩ := liftRes_inv hc1
          obtain ⟨hl1, hf⟩ := (ih r1 (by omega)).2.2.2.2.2.2.2.1 ctx fstTy l1 ⟨r2, hr2⟩ hwf hlv.1.1.1 h2
          cases h3 : isDefEqTy env ctx gotA fstTy r2 with
          | error err => rw [h3] at hc2; cases hc2
          | ok p3 =>
            rcases p3 with ⟨eqA, ⟨r3, hr3⟩⟩
            rw [h3] at hc2; dsimp only at hc2
            obtain ⟨rem3, hc3⟩ := liftRes_inv hc2
            cases eqA with
            | false => cases hc3
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc3
              have heqA := (ih r2 (by omega)).1 ctx gotA fstTy ⟨r3, hr3⟩ hwf (semTyped_validity hWF hwf ha0) (.ofSort hl1 hf) h3
              have ha := SemTyped.convSem ha0 (.ofSort hl1 hf) heqA
              cases h4 : inferSort env (ctx.push fstTy) sndTy r3 with
              | error err => rw [h4] at hc3; cases hc3
              | ok p4 =>
                rcases p4 with ⟨l2, ⟨r4, hr4⟩⟩
                rw [h4] at hc3; dsimp only at hc3
                obtain ⟨rem4, hc4⟩ := liftRes_inv hc3
                obtain ⟨hl2, hs⟩ := (ih r3 (by omega)).2.2.2.2.2.2.2.1 (ctx.push fstTy) sndTy l2 ⟨r4, hr4⟩
                  (semCtxWF_push hWF.closed hwf hl1 hf) hlv.1.1.2 h4
                have hsA : SemIsType env ev ctx (subst sndTy a) :=
                  .ofSort hl2 (by simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hs ha)
                cases h5 : check env ctx b (subst sndTy a) r4 with
                | error err => rw [h5] at hc4; cases hc4
                | ok p5 =>
                  rcases p5 with ⟨_, ⟨r5, hr5⟩⟩
                  rw [h5] at hc4; dsimp only at hc4
                  obtain ⟨_, hc5⟩ := liftRes_inv hc4
                  cases okFuel_inv hc5
                  have hb := (ih r4 (by omega)).2.2.2.2.2.2.2.2.1 ctx b (subst sndTy a) ⟨r5, hr5⟩ hwf hsA hlv.2 h5
                  exact .pair hl1 hl2 hf hs ha hb
  | fst p =>
    dsimp only [exprLevelsWithin] at hlv
    dsimp only at hcall
    cases h1 : infer env ctx p fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨pTy, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      have hp := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.2.2 ctx p pTy ⟨r1, hr1⟩ hwf hlv h1
      cases h2 : whnf env pTy true r1 with
      | error err => rw [h2] at hc1; cases hc1
      | ok p2 =>
        rcases p2 with ⟨pTyW, ⟨r2, hr2⟩⟩
        rw [h2] at hc1; dsimp only at hc1
        obtain ⟨_, hc2⟩ := liftRes_inv hc1
        obtain ⟨hpTyW, hpTyEq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hp) true h2
        cases pTyW with
        | sigma fstTy sndTy => cases okFuel_inv hc2; exact .fst (.convSem hp hpTyW hpTyEq)
        | _ => cases hc2
  | snd p =>
    dsimp only [exprLevelsWithin] at hlv
    dsimp only at hcall
    cases h1 : infer env ctx p fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨pTy, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      have hp := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.2.2 ctx p pTy ⟨r1, hr1⟩ hwf hlv h1
      cases h2 : whnf env pTy true r1 with
      | error err => rw [h2] at hc1; cases hc1
      | ok p2 =>
        rcases p2 with ⟨pTyW, ⟨r2, hr2⟩⟩
        rw [h2] at hc1; dsimp only at hc1
        obtain ⟨_, hc2⟩ := liftRes_inv hc1
        obtain ⟨hpTyW, hpTyEq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hp) true h2
        cases pTyW with
        | sigma fstTy sndTy => cases okFuel_inv hc2; exact .snd (.convSem hp hpTyW hpTyEq)
        | _ => cases hc2
  | unit l =>
    dsimp only at hcall; cases okFuel_inv hcall; exact .unit (le3_of_decide hlv)
  | triv l =>
    dsimp only at hcall; cases okFuel_inv hcall; exact .triv (le3_of_decide hlv)
  | empty l =>
    dsimp only at hcall; cases okFuel_inv hcall; exact .empty (le3_of_decide hlv)
  | elimEmpty motive scrut =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    cases h1 : infer env ctx scrut fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨sTy, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      have hs := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.2.2 ctx scrut sTy ⟨r1, hr1⟩ hwf hlv.2 h1
      cases h2 : whnf env sTy true r1 with
      | error err => rw [h2] at hc1; cases hc1
      | ok p2 =>
        rcases p2 with ⟨sTyW, ⟨r2, hr2⟩⟩
        rw [h2] at hc1; dsimp only at hc1
        obtain ⟨rem2, hc2⟩ := liftRes_inv hc1
        obtain ⟨hsTyW, hsTyEq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hs) true h2
        cases sTyW with
        | empty ls =>
          dsimp only at hc2
          have hls := semIsType_empty_inv hsTyW
          cases h3 : inferSort env (ctx.push (.empty ls)) motive r2 with
          | error err => rw [h3] at hc2; cases hc2
          | ok p3 =>
            rcases p3 with ⟨lm, ⟨r3, hr3⟩⟩
            rw [h3] at hc2; dsimp only at hc2
            obtain ⟨_, hc3⟩ := liftRes_inv hc2
            cases okFuel_inv hc3
            obtain ⟨hlm, hm⟩ := (ih r2 (by omega)).2.2.2.2.2.2.2.1 (ctx.push (.empty ls)) motive lm ⟨r3, hr3⟩
              (semCtxWF_push hWF.closed hwf hls (.empty hls)) hlv.1 h3
            exact .elimEmpty hls hlm (.convSem hs hsTyW hsTyEq) hm
        | _ => cases hc2
  | sum a b =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    cases h1 : inferSort env ctx a fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨l1, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      obtain ⟨hl1, ha⟩ := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.1 ctx a l1 ⟨r1, hr1⟩ hwf hlv.1 h1
      cases h2 : inferSort env ctx b r1 with
      | error err => rw [h2] at hc1; cases hc1
      | ok p2 =>
        rcases p2 with ⟨l2, ⟨r2, hr2⟩⟩
        rw [h2] at hc1; dsimp only at hc1
        obtain ⟨_, hc2⟩ := liftRes_inv hc1
        cases okFuel_inv hc2
        obtain ⟨hl2, hb⟩ := (ih r1 (by omega)).2.2.2.2.2.2.2.1 ctx b l2 ⟨r2, hr2⟩ hwf hlv.2 h2
        exact .sum hl1 hl2 ha hb
  | inl a b x =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    cases h1 : infer env ctx x fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨got, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      have hx0 := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.2.2 ctx x got ⟨r1, hr1⟩ hwf hlv.2 h1
      by_cases hsm : (isSmallTypeHead a && sameExpr got a) = true
      · simp only [hsm, ↓reduceIte] at hc1
        simp only [Bool.and_eq_true] at hsm
        rw [sameExpr_eq hsm.2] at hx0
        obtain ⟨l1, hl1, ha⟩ := semIsType_of_head hsm.1 (semTyped_validity hWF hwf hx0)
        cases h2 : inferSort env ctx b r1 with
        | error err => rw [h2] at hc1; cases hc1
        | ok p2 =>
          rcases p2 with ⟨l2, ⟨r2, hr2⟩⟩
          rw [h2] at hc1; dsimp only at hc1
          obtain ⟨_, hc2⟩ := liftRes_inv hc1
          cases okFuel_inv hc2
          obtain ⟨hl2, hb⟩ := (ih r1 (by omega)).2.2.2.2.2.2.2.1 ctx b l2 ⟨r2, hr2⟩ hwf hlv.1.2 h2
          exact .inl hl1 hl2 ha hb hx0
      · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at hc1
        cases h2 : inferSort env ctx a r1 with
        | error err => rw [h2] at hc1; cases hc1
        | ok p2 =>
          rcases p2 with ⟨l1, ⟨r2, hr2⟩⟩
          rw [h2] at hc1; dsimp only at hc1
          obtain ⟨rem2, hc2⟩ := liftRes_inv hc1
          obtain ⟨hl1, ha⟩ := (ih r1 (by omega)).2.2.2.2.2.2.2.1 ctx a l1 ⟨r2, hr2⟩ hwf hlv.1.1 h2
          cases h3 : isDefEqTy env ctx got a r2 with
          | error err => rw [h3] at hc2; cases hc2
          | ok p3 =>
            rcases p3 with ⟨eqA, ⟨r3, hr3⟩⟩
            rw [h3] at hc2; dsimp only at hc2
            obtain ⟨rem3, hc3⟩ := liftRes_inv hc2
            cases eqA with
            | false => cases hc3
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc3
              have heqA := (ih r2 (by omega)).1 ctx got a ⟨r3, hr3⟩ hwf (semTyped_validity hWF hwf hx0) (.ofSort hl1 ha) h3
              have hx := SemTyped.convSem hx0 (.ofSort hl1 ha) heqA
              cases h4 : inferSort env ctx b r3 with
              | error err => rw [h4] at hc3; cases hc3
              | ok p4 =>
                rcases p4 with ⟨l2, ⟨r4, hr4⟩⟩
                rw [h4] at hc3; dsimp only at hc3
                obtain ⟨_, hc4⟩ := liftRes_inv hc3
                cases okFuel_inv hc4
                obtain ⟨hl2, hb⟩ := (ih r3 (by omega)).2.2.2.2.2.2.2.1 ctx b l2 ⟨r4, hr4⟩ hwf hlv.1.2 h4
                exact .inl hl1 hl2 ha hb hx
  | inr a b y =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    cases h1 : inferSort env ctx a fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨l1, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      obtain ⟨hl1, ha⟩ := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.1 ctx a l1 ⟨r1, hr1⟩ hwf hlv.1.1 h1
      cases h2 : infer env ctx y r1 with
      | error err => rw [h2] at hc1; cases hc1
      | ok p2 =>
        rcases p2 with ⟨got, ⟨r2, hr2⟩⟩
        rw [h2] at hc1; dsimp only at hc1
        obtain ⟨rem2, hc2⟩ := liftRes_inv hc1
        have hy0 := (ih r1 (by omega)).2.2.2.2.2.2.2.2.2 ctx y got ⟨r2, hr2⟩ hwf hlv.2 h2
        by_cases hsm : (isSmallTypeHead b && sameExpr got b) = true
        · simp only [hsm, ↓reduceIte] at hc2
          cases okFuel_inv hc2
          simp only [Bool.and_eq_true] at hsm
          rw [sameExpr_eq hsm.2] at hy0
          obtain ⟨l2, hl2, hb⟩ := semIsType_of_head hsm.1 (semTyped_validity hWF hwf hy0)
          exact .inr hl1 hl2 ha hb hy0
        · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at hc2
          cases h3 : inferSort env ctx b r2 with
          | error err => rw [h3] at hc2; cases hc2
          | ok p3 =>
            rcases p3 with ⟨l2, ⟨r3, hr3⟩⟩
            rw [h3] at hc2; dsimp only at hc2
            obtain ⟨rem3, hc3⟩ := liftRes_inv hc2
            obtain ⟨hl2, hb⟩ := (ih r2 (by omega)).2.2.2.2.2.2.2.1 ctx b l2 ⟨r3, hr3⟩ hwf hlv.1.2 h3
            cases h4 : isDefEqTy env ctx got b r3 with
            | error err => rw [h4] at hc3; cases hc3
            | ok p4 =>
              rcases p4 with ⟨eqB, ⟨r4, hr4⟩⟩
              rw [h4] at hc3; dsimp only at hc3
              obtain ⟨_, hc4⟩ := liftRes_inv hc3
              cases eqB with
              | false => cases hc4
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc4
                cases okFuel_inv hc4
                have heqB := (ih r3 (by omega)).1 ctx got b ⟨r4, hr4⟩ hwf (semTyped_validity hWF hwf hy0) (.ofSort hl2 hb) h4
                exact .inr hl1 hl2 ha hb (.convSem hy0 (.ofSort hl2 hb) heqB)
  | case motive caseL caseR scrut =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    cases h1 : infer env ctx scrut fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨sTy, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      have hs := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.2.2 ctx scrut sTy ⟨r1, hr1⟩ hwf hlv.2 h1
      cases h2 : whnf env sTy true r1 with
      | error err => rw [h2] at hc1; cases hc1
      | ok p2 =>
        rcases p2 with ⟨sTyW, ⟨r2, hr2⟩⟩
        rw [h2] at hc1; dsimp only at hc1
        obtain ⟨rem2, hc2⟩ := liftRes_inv hc1
        obtain ⟨hsTyW, hsTyEq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hs) true h2
        cases sTyW with
        | sum lTy rTy =>
          dsimp only at hc2
          obtain ⟨⟨ll, hll, hlTy⟩, ⟨lr, hlr, hrTy⟩⟩ := semIsType_sum_inv hsTyW
          cases h3 : inferSort env (ctx.push (.sum lTy rTy)) motive r2 with
          | error err => rw [h3] at hc2; cases hc2
          | ok p3 =>
            rcases p3 with ⟨lm, ⟨r3, hr3⟩⟩
            rw [h3] at hc2; dsimp only at hc2
            obtain ⟨rem3, hc3⟩ := liftRes_inv hc2
            obtain ⟨hlm, hm⟩ := (ih r2 (by omega)).2.2.2.2.2.2.2.1 (ctx.push (.sum lTy rTy)) motive lm ⟨r3, hr3⟩
              (semCtxWF_push hWF.closed hwf (max_le3 hll hlr) (.sum hll hlr hlTy hrTy)) hlv.1.1.1 h3
            obtain ⟨hwfL, hml, hwfR, hmr⟩ := case_branch_wf hWF hwf hsTyW hlm hm
            cases h4 : check env (ctx.push lTy) caseL _ r3 with
            | error err => rw [h4] at hc3; cases hc3
            | ok p4 =>
              rcases p4 with ⟨_, ⟨r4, hr4⟩⟩
              rw [h4] at hc3; dsimp only at hc3
              obtain ⟨rem4, hc4⟩ := liftRes_inv hc3
              have hcl := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 (ctx.push lTy) caseL _ ⟨r4, hr4⟩ hwfL hml hlv.1.1.2 h4
              cases h5 : check env (ctx.push rTy) caseR _ r4 with
              | error err => rw [h5] at hc4; cases hc4
              | ok p5 =>
                rcases p5 with ⟨_, ⟨r5, hr5⟩⟩
                rw [h5] at hc4; dsimp only at hc4
                obtain ⟨_, hc5⟩ := liftRes_inv hc4
                cases okFuel_inv hc5
                have hcr := (ih r4 (by omega)).2.2.2.2.2.2.2.2.1 (ctx.push rTy) caseR _ ⟨r5, hr5⟩ hwfR hmr hlv.1.2 h5
                exact .case hlm (.convSem hs hsTyW hsTyEq) hm hcl hcr
        | _ => cases hc2
  | nat => dsimp only at hcall; cases okFuel_inv hcall; exact .nat
  | zero => dsimp only at hcall; cases okFuel_inv hcall; exact .zero
  | natLit _ => dsimp only at hcall; cases okFuel_inv hcall; exact .natLit
  | succ n =>
    dsimp only [exprLevelsWithin] at hlv
    dsimp only at hcall
    cases h1 : check env ctx n .nat fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨_, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨_, hc1⟩ := liftRes_inv hcall
      cases okFuel_inv hc1
      exact .succ ((ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.2.1 ctx n .nat ⟨r1, hr1⟩ hwf (.ofSort (by decide) .nat) hlv h1)
  | elimNat motive base step scrut =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    have h03 : (0 : Level) ≤ 3 := by decide
    cases h1 : inferSort env (ctx.push .nat) motive fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨lm, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      obtain ⟨hlm, hm⟩ := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.1 (ctx.push .nat) motive lm ⟨r1, hr1⟩
        (semCtxWF_push hWF.closed hwf h03 .nat) hlv.1.1.1 h1
      obtain ⟨hbaseTy, hwfSt, hstTy⟩ := elimNat_wf hWF hwf hlm hm
      cases h2 : check env ctx base (subst motive .zero) r1 with
      | error err => rw [h2] at hc1; cases hc1
      | ok p2 =>
        rcases p2 with ⟨_, ⟨r2, hr2⟩⟩
        rw [h2] at hc1; dsimp only at hc1
        obtain ⟨rem2, hc2⟩ := liftRes_inv hc1
        have hb := (ih r1 (by omega)).2.2.2.2.2.2.2.2.1 ctx base (subst motive .zero) ⟨r2, hr2⟩ hwf hbaseTy hlv.1.1.2 h2
        cases h3 : check env ((ctx.push .nat).push motive) step _ r2 with
        | error err => rw [h3] at hc2; cases hc2
        | ok p3 =>
          rcases p3 with ⟨_, ⟨r3, hr3⟩⟩
          rw [h3] at hc2; dsimp only at hc2
          obtain ⟨rem3, hc3⟩ := liftRes_inv hc2
          have hst := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ((ctx.push .nat).push motive) step _ ⟨r3, hr3⟩ hwfSt hstTy hlv.1.2 h3
          cases h4 : check env ctx scrut .nat r3 with
          | error err => rw [h4] at hc3; cases hc3
          | ok p4 =>
            rcases p4 with ⟨_, ⟨r4, hr4⟩⟩
            rw [h4] at hc3; dsimp only at hc3
            obtain ⟨_, hc4⟩ := liftRes_inv hc3
            cases okFuel_inv hc4
            have hs := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 ctx scrut .nat ⟨r4, hr4⟩ hwf (.ofSort h03 .nat) hlv.2 h4
            exact .elimNat hlm hm hb hst hs
  | id aTy lhs rhs =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    cases h1 : inferSort env ctx aTy fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨lv, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      obtain ⟨hlv_, ha⟩ := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.1 ctx aTy lv ⟨r1, hr1⟩ hwf hlv.1.1 h1
      cases h2 : check env ctx lhs aTy r1 with
      | error err => rw [h2] at hc1; cases hc1
      | ok p2 =>
        rcases p2 with ⟨_, ⟨r2, hr2⟩⟩
        rw [h2] at hc1; dsimp only at hc1
        obtain ⟨rem2, hc2⟩ := liftRes_inv hc1
        have hl := (ih r1 (by omega)).2.2.2.2.2.2.2.2.1 ctx lhs aTy ⟨r2, hr2⟩ hwf (.ofSort hlv_ ha) hlv.1.2 h2
        cases h3 : check env ctx rhs aTy r2 with
        | error err => rw [h3] at hc2; cases hc2
        | ok p3 =>
          rcases p3 with ⟨_, ⟨r3, hr3⟩⟩
          rw [h3] at hc2; dsimp only at hc2
          obtain ⟨_, hc3⟩ := liftRes_inv hc2
          cases okFuel_inv hc3
          have hr := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ctx rhs aTy ⟨r3, hr3⟩ hwf (.ofSort hlv_ ha) hlv.2 h3
          exact .id hlv_ ha hl hr
  | refl aTy a =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    cases h1 : infer env ctx a fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨got, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      have hx0 := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.2.2 ctx a got ⟨r1, hr1⟩ hwf hlv.2 h1
      by_cases hsm : (isSmallTypeHead aTy && sameExpr got aTy) = true
      · simp only [hsm, ↓reduceIte] at hc1
        cases okFuel_inv hc1
        simp only [Bool.and_eq_true] at hsm
        rw [sameExpr_eq hsm.2] at hx0
        obtain ⟨lv, hlv_, ha⟩ := semIsType_of_head hsm.1 (semTyped_validity hWF hwf hx0)
        exact .refl hlv_ ha hx0
      · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at hc1
        cases h2 : inferSort env ctx aTy r1 with
        | error err => rw [h2] at hc1; cases hc1
        | ok p2 =>
          rcases p2 with ⟨lv, ⟨r2, hr2⟩⟩
          rw [h2] at hc1; dsimp only at hc1
          obtain ⟨rem2, hc2⟩ := liftRes_inv hc1
          obtain ⟨hlv_, ha⟩ := (ih r1 (by omega)).2.2.2.2.2.2.2.1 ctx aTy lv ⟨r2, hr2⟩ hwf hlv.1 h2
          cases h3 : isDefEqTy env ctx got aTy r2 with
          | error err => rw [h3] at hc2; cases hc2
          | ok p3 =>
            rcases p3 with ⟨eqT, ⟨r3, hr3⟩⟩
            rw [h3] at hc2; dsimp only at hc2
            obtain ⟨_, hc3⟩ := liftRes_inv hc2
            cases eqT with
            | false => cases hc3
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc3
              cases okFuel_inv hc3
              have heqT := (ih r2 (by omega)).1 ctx got aTy ⟨r3, hr3⟩ hwf (semTyped_validity hWF hwf hx0) (.ofSort hlv_ ha) h3
              exact .refl hlv_ ha (.convSem hx0 (.ofSort hlv_ ha) heqT)
  | j motive base eq =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    cases h1 : infer env ctx eq fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨eqTy, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      have heq := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.2.2 ctx eq eqTy ⟨r1, hr1⟩ hwf hlv.2 h1
      cases h2 : whnf env eqTy true r1 with
      | error err => rw [h2] at hc1; cases hc1
      | ok p2 =>
        rcases p2 with ⟨eqTyW, ⟨r2, hr2⟩⟩
        rw [h2] at hc1; dsimp only at hc1
        obtain ⟨rem2, hc2⟩ := liftRes_inv hc1
        obtain ⟨heqTyW, heqTyEq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf heq) true h2
        cases eqTyW with
        | id aTy lhs rhs =>
          dsimp only at hc2
          have hwfJ := j_ctx_wf hWF hwf heqTyW
          cases h3 : inferSort env ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0))) motive r2 with
          | error err => rw [h3] at hc2; cases hc2
          | ok p3 =>
            rcases p3 with ⟨lm, ⟨r3, hr3⟩⟩
            rw [h3] at hc2; dsimp only at hc2
            obtain ⟨rem3, hc3⟩ := liftRes_inv hc2
            obtain ⟨hlm, hm⟩ := (ih r2 (by omega)).2.2.2.2.2.2.2.1 _ motive lm ⟨r3, hr3⟩ hwfJ hlv.1.1 h3
            have hbaseTy := j_baseTy_wf hWF heqTyW hlm hm
            cases h4 : check env ctx base (subst2 motive lhs (.refl aTy lhs)) r3 with
            | error err => rw [h4] at hc3; cases hc3
            | ok p4 =>
              rcases p4 with ⟨_, ⟨r4, hr4⟩⟩
              rw [h4] at hc3; dsimp only at hc3
              obtain ⟨_, hc4⟩ := liftRes_inv hc3
              cases okFuel_inv hc4
              have hb := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 ctx base _ ⟨r4, hr4⟩ hwf hbaseTy hlv.1.2 h4
              exact .j hlm (.convSem heq heqTyW heqTyEq) hm hb
        | _ => cases hc2
  | sEq aTy lhs rhs =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    cases h1 : inferSort env ctx aTy fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨lv, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      obtain ⟨hlv_, ha⟩ := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.1 ctx aTy lv ⟨r1, hr1⟩ hwf hlv.1.1 h1
      cases h2 : check env ctx lhs aTy r1 with
      | error err => rw [h2] at hc1; cases hc1
      | ok p2 =>
        rcases p2 with ⟨_, ⟨r2, hr2⟩⟩
        rw [h2] at hc1; dsimp only at hc1
        obtain ⟨rem2, hc2⟩ := liftRes_inv hc1
        have hl := (ih r1 (by omega)).2.2.2.2.2.2.2.2.1 ctx lhs aTy ⟨r2, hr2⟩ hwf (.ofSort hlv_ ha) hlv.1.2 h2
        cases h3 : check env ctx rhs aTy r2 with
        | error err => rw [h3] at hc2; cases hc2
        | ok p3 =>
          rcases p3 with ⟨_, ⟨r3, hr3⟩⟩
          rw [h3] at hc2; dsimp only at hc2
          obtain ⟨_, hc3⟩ := liftRes_inv hc2
          cases okFuel_inv hc3
          have hr := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ctx rhs aTy ⟨r3, hr3⟩ hwf (.ofSort hlv_ ha) hlv.2 h3
          exact .sEq hlv_ ha hl hr
  | sRefl aTy a =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    cases h1 : infer env ctx a fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨got, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      have hx0 := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.2.2 ctx a got ⟨r1, hr1⟩ hwf hlv.2 h1
      by_cases hsm : (isSmallTypeHead aTy && sameExpr got aTy) = true
      · simp only [hsm, ↓reduceIte] at hc1
        cases okFuel_inv hc1
        simp only [Bool.and_eq_true] at hsm
        rw [sameExpr_eq hsm.2] at hx0
        obtain ⟨lv, hlv_, ha⟩ := semIsType_of_head hsm.1 (semTyped_validity hWF hwf hx0)
        exact .sRefl hlv_ ha hx0
      · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at hc1
        cases h2 : inferSort env ctx aTy r1 with
        | error err => rw [h2] at hc1; cases hc1
        | ok p2 =>
          rcases p2 with ⟨lv, ⟨r2, hr2⟩⟩
          rw [h2] at hc1; dsimp only at hc1
          obtain ⟨rem2, hc2⟩ := liftRes_inv hc1
          obtain ⟨hlv_, ha⟩ := (ih r1 (by omega)).2.2.2.2.2.2.2.1 ctx aTy lv ⟨r2, hr2⟩ hwf hlv.1 h2
          cases h3 : isDefEqTy env ctx got aTy r2 with
          | error err => rw [h3] at hc2; cases hc2
          | ok p3 =>
            rcases p3 with ⟨eqT, ⟨r3, hr3⟩⟩
            rw [h3] at hc2; dsimp only at hc2
            obtain ⟨_, hc3⟩ := liftRes_inv hc2
            cases eqT with
            | false => cases hc3
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc3
              cases okFuel_inv hc3
              have heqT := (ih r2 (by omega)).1 ctx got aTy ⟨r3, hr3⟩ hwf (semTyped_validity hWF hwf hx0) (.ofSort hlv_ ha) h3
              exact .sRefl hlv_ ha (.convSem hx0 (.ofSort hlv_ ha) heqT)
  | sEmpty l =>
    dsimp only at hcall; cases okFuel_inv hcall; exact .sEmpty (le3_of_decide hlv)
  | elimSEmpty motive scrut =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    cases h1 : infer env ctx scrut fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨sTy, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      have hs := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.2.2 ctx scrut sTy ⟨r1, hr1⟩ hwf hlv.2 h1
      cases h2 : whnf env sTy true r1 with
      | error err => rw [h2] at hc1; cases hc1
      | ok p2 =>
        rcases p2 with ⟨sTyW, ⟨r2, hr2⟩⟩
        rw [h2] at hc1; dsimp only at hc1
        obtain ⟨rem2, hc2⟩ := liftRes_inv hc1
        obtain ⟨hsTyW, hsTyEq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hs) true h2
        cases sTyW with
        | sEmpty ls =>
          dsimp only at hc2
          have hls := semIsType_sEmpty_inv hsTyW
          cases h3 : inferSort env (ctx.push (.sEmpty ls)) motive r2 with
          | error err => rw [h3] at hc2; cases hc2
          | ok p3 =>
            rcases p3 with ⟨lm, ⟨r3, hr3⟩⟩
            rw [h3] at hc2; dsimp only at hc2
            obtain ⟨_, hc3⟩ := liftRes_inv hc2
            cases okFuel_inv hc3
            obtain ⟨hlm, hm⟩ := (ih r2 (by omega)).2.2.2.2.2.2.2.1 (ctx.push (.sEmpty ls)) motive lm ⟨r3, hr3⟩
              (semCtxWF_push hWF.closed hwf hls (.sEmpty hls)) hlv.1 h3
            exact .elimSEmpty hls hlm (.convSem hs hsTyW hsTyEq) hm
        | _ => cases hc2
  | squash aTy =>
    dsimp only [exprLevelsWithin] at hlv
    dsimp only at hcall
    cases h1 : inferSort env ctx aTy fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨lv, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨_, hc1⟩ := liftRes_inv hcall
      cases okFuel_inv hc1
      obtain ⟨hlv_, ha⟩ := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.1 ctx aTy lv ⟨r1, hr1⟩ hwf hlv h1
      exact .squash hlv_ ha
  | mkSquash aTy a =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    cases h1 : infer env ctx a fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨got, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      have hx0 := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.2.2 ctx a got ⟨r1, hr1⟩ hwf hlv.2 h1
      by_cases hsm : (isSmallTypeHead aTy && sameExpr got aTy) = true
      · simp only [hsm, ↓reduceIte] at hc1
        cases okFuel_inv hc1
        simp only [Bool.and_eq_true] at hsm
        rw [sameExpr_eq hsm.2] at hx0
        obtain ⟨lv, hlv_, ha⟩ := semIsType_of_head hsm.1 (semTyped_validity hWF hwf hx0)
        exact .mkSquash hlv_ ha hx0
      · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at hc1
        cases h2 : inferSort env ctx aTy r1 with
        | error err => rw [h2] at hc1; cases hc1
        | ok p2 =>
          rcases p2 with ⟨lv, ⟨r2, hr2⟩⟩
          rw [h2] at hc1; dsimp only at hc1
          obtain ⟨rem2, hc2⟩ := liftRes_inv hc1
          obtain ⟨hlv_, ha⟩ := (ih r1 (by omega)).2.2.2.2.2.2.2.1 ctx aTy lv ⟨r2, hr2⟩ hwf hlv.1 h2
          cases h3 : isDefEqTy env ctx got aTy r2 with
          | error err => rw [h3] at hc2; cases hc2
          | ok p3 =>
            rcases p3 with ⟨eqT, ⟨r3, hr3⟩⟩
            rw [h3] at hc2; dsimp only at hc2
            obtain ⟨_, hc3⟩ := liftRes_inv hc2
            cases eqT with
            | false => cases hc3
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc3
              cases okFuel_inv hc3
              have heqT := (ih r2 (by omega)).1 ctx got aTy ⟨r3, hr3⟩ hwf (semTyped_validity hWF hwf hx0) (.ofSort hlv_ ha) h3
              exact .mkSquash hlv_ ha (.convSem hx0 (.ofSort hlv_ ha) heqT)
  | elimSquash motive case scrut =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    cases h1 : infer env ctx scrut fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨sTy, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      have hs := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.2.2 ctx scrut sTy ⟨r1, hr1⟩ hwf hlv.2 h1
      cases h2 : whnf env sTy true r1 with
      | error err => rw [h2] at hc1; cases hc1
      | ok p2 =>
        rcases p2 with ⟨sTyW, ⟨r2, hr2⟩⟩
        rw [h2] at hc1; dsimp only at hc1
        obtain ⟨rem2, hc2⟩ := liftRes_inv hc1
        obtain ⟨hsTyW, hsTyEq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hs) true h2
        cases sTyW with
        | squash srcTy =>
          dsimp only at hc2
          obtain ⟨lv, hlv_, hsrc⟩ := semIsType_squash_inv hsTyW
          cases h3 : inferSort env (ctx.push (.squash srcTy)) motive r2 with
          | error err => rw [h3] at hc2; cases hc2
          | ok p3 =>
            rcases p3 with ⟨lm, ⟨r3, hr3⟩⟩
            rw [h3] at hc2; dsimp only at hc2
            obtain ⟨rem3, hc3⟩ := liftRes_inv hc2
            obtain ⟨hlm, hm⟩ := (ih r2 (by omega)).2.2.2.2.2.2.2.1 (ctx.push (.squash srcTy)) motive lm ⟨r3, hr3⟩
              (semCtxWF_push hWF.closed hwf hlv_ (.squash hlv_ hsrc)) hlv.1.1 h3
            obtain ⟨hwfC, hcaseTy⟩ := elimSquash_case_wf hWF hwf hsTyW hlm hm
            cases h4 : check env (ctx.push srcTy) case _ r3 with
            | error err => rw [h4] at hc3; cases hc3
            | ok p4 =>
              rcases p4 with ⟨_, ⟨r4, hr4⟩⟩
              rw [h4] at hc3; dsimp only at hc3
              obtain ⟨_, hc4⟩ := liftRes_inv hc3
              cases okFuel_inv hc4
              have hc := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 (ctx.push srcTy) case _ ⟨r4, hr4⟩ hwfC hcaseTy hlv.1.2 h4
              exact .elimSquash hlm (.convSem hs hsTyW hsTyEq) hm hc
        | _ => cases hc2
  | unsquashEmpty scrut =>
    dsimp only [exprLevelsWithin] at hlv
    dsimp only at hcall
    cases h1 : infer env ctx scrut fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨sTy, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      have hs := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.2.2 ctx scrut sTy ⟨r1, hr1⟩ hwf hlv h1
      cases h2 : whnf env sTy true r1 with
      | error err => rw [h2] at hc1; cases hc1
      | ok p2 =>
        rcases p2 with ⟨sTyW, ⟨r2, hr2⟩⟩
        rw [h2] at hc1; dsimp only at hc1
        obtain ⟨rem2, hc2⟩ := liftRes_inv hc1
        obtain ⟨hsTyW, hsTyEq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hs) true h2
        cases sTyW with
        | squash inner =>
          dsimp only at hc2
          obtain ⟨li, hli, hinner⟩ := semIsType_squash_inv hsTyW
          cases h3 : whnf env inner true r2 with
          | error err => rw [h3] at hc2; cases hc2
          | ok p3 =>
            rcases p3 with ⟨innerW, ⟨r3, hr3⟩⟩
            rw [h3] at hc2; dsimp only at hc2
            obtain ⟨_, hc3⟩ := liftRes_inv hc2
            obtain ⟨hinnerW, hinnerEq⟩ := semIsType_whnf hWF hwf (.ofSort hli hinner) true h3
            cases innerW with
            | empty le =>
              cases okFuel_inv hc3
              have hle := semIsType_empty_inv hinnerW
              have hsqE : SemIsType env ev ctx (.squash (.empty le)) := .ofSort hle (.squash hle (.empty hle))
              exact .unsquashEmpty hle (.convSem (.convSem hs hsTyW hsTyEq) hsqE (fun ρ hρ => by simp [evalT, hinnerEq ρ hρ]))
            | _ => cases hc3
        | _ => cases hc2
  | w shape pos =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    cases h1 : inferSort env ctx shape fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨l1, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      obtain ⟨hl1, hsh⟩ := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.1 ctx shape l1 ⟨r1, hr1⟩ hwf hlv.1 h1
      cases h2 : inferSort env (ctx.push shape) pos r1 with
      | error err => rw [h2] at hc1; cases hc1
      | ok p2 =>
        rcases p2 with ⟨l2, ⟨r2, hr2⟩⟩
        rw [h2] at hc1; dsimp only at hc1
        obtain ⟨_, hc2⟩ := liftRes_inv hc1
        cases okFuel_inv hc2
        obtain ⟨hl2, hpos⟩ := (ih r1 (by omega)).2.2.2.2.2.2.2.1 (ctx.push shape) pos l2 ⟨r2, hr2⟩
          (semCtxWF_push hWF.closed hwf hl1 hsh) hlv.2 h2
        exact .w hl1 hl2 hsh hpos
  | sup shape pos a f =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    cases h1 : inferSort env ctx shape fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨l1, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      obtain ⟨hl1, hsh⟩ := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.1 ctx shape l1 ⟨r1, hr1⟩ hwf hlv.1.1.1 h1
      cases h2 : inferSort env (ctx.push shape) pos r1 with
      | error err => rw [h2] at hc1; cases hc1
      | ok p2 =>
        rcases p2 with ⟨l2, ⟨r2, hr2⟩⟩
        rw [h2] at hc1; dsimp only at hc1
        obtain ⟨rem2, hc2⟩ := liftRes_inv hc1
        obtain ⟨hl2, hpos⟩ := (ih r1 (by omega)).2.2.2.2.2.2.2.1 (ctx.push shape) pos l2 ⟨r2, hr2⟩
          (semCtxWF_push hWF.closed hwf hl1 hsh) hlv.1.1.2 h2
        cases h3 : check env ctx a shape r2 with
        | error err => rw [h3] at hc2; cases hc2
        | ok p3 =>
          rcases p3 with ⟨_, ⟨r3, hr3⟩⟩
          rw [h3] at hc2; dsimp only at hc2
          obtain ⟨rem3, hc3⟩ := liftRes_inv hc2
          have ha := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ctx a shape ⟨r3, hr3⟩ hwf (.ofSort hl1 hsh) hlv.1.2 h3
          have hfExp : SemIsType env ev ctx (.pi (subst pos a) (lift (.w shape pos) 1 0)) :=
            .ofSort (max_le3 hl2 (max_le3 hl1 hl2))
              (.pi hl2 (max_le3 hl1 hl2) (by simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat hpos ha)
                (by simpa [lift] using semTyped_weaken1 hWF.closed (.w hl1 hl2 hsh hpos)))
          cases h4 : check env ctx f (.pi (subst pos a) (lift (.w shape pos) 1 0)) r3 with
          | error err => rw [h4] at hc3; cases hc3
          | ok p4 =>
            rcases p4 with ⟨_, ⟨r4, hr4⟩⟩
            rw [h4] at hc3; dsimp only at hc3
            obtain ⟨_, hc4⟩ := liftRes_inv hc3
            cases okFuel_inv hc4
            have hf := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 ctx f _ ⟨r4, hr4⟩ hwf hfExp hlv.2 h4
            exact .sup hl1 hl2 hsh hpos ha hf
  | elimW motive step scrut =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    cases h1 : infer env ctx scrut fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨sTy, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      have hs := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.2.2 ctx scrut sTy ⟨r1, hr1⟩ hwf hlv.2 h1
      cases h2 : whnf env sTy true r1 with
      | error err => rw [h2] at hc1; cases hc1
      | ok p2 =>
        rcases p2 with ⟨sTyW, ⟨r2, hr2⟩⟩
        rw [h2] at hc1; dsimp only at hc1
        obtain ⟨rem2, hc2⟩ := liftRes_inv hc1
        obtain ⟨hsTyW, hsTyEq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hs) true h2
        cases sTyW with
        | w shape pos =>
          dsimp only at hc2
          obtain ⟨⟨l1, hl1, hsh⟩, ⟨l2, hl2, hpos⟩⟩ := semIsType_w_inv hsTyW
          cases h3 : inferSort env (ctx.push (.w shape pos)) motive r2 with
          | error err => rw [h3] at hc2; cases hc2
          | ok p3 =>
            rcases p3 with ⟨lm, ⟨r3, hr3⟩⟩
            rw [h3] at hc2; dsimp only at hc2
            obtain ⟨rem3, hc3⟩ := liftRes_inv hc2
            obtain ⟨hlm, hm⟩ := (ih r2 (by omega)).2.2.2.2.2.2.2.1 (ctx.push (.w shape pos)) motive lm ⟨r3, hr3⟩
              (semCtxWF_push hWF.closed hwf (max_le3 hl1 hl2) (.w hl1 hl2 hsh hpos)) hlv.1.1 h3
            obtain ⟨hwfSt, hstTy⟩ := elimW_wf hWF hwf hsTyW hlm hm
            cases h4 : check env _ step _ r3 with
            | error err => rw [h4] at hc3; cases hc3
            | ok p4 =>
              rcases p4 with ⟨_, ⟨r4, hr4⟩⟩
              rw [h4] at hc3; dsimp only at hc3
              obtain ⟨_, hc4⟩ := liftRes_inv hc3
              cases okFuel_inv hc4
              have hst := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 _ step _ ⟨r4, hr4⟩ hwfSt hstTy hlv.1.2 h4
              exact .elimW hlm (.convSem hs hsTyW hsTyEq) hm hst
        | _ => cases hc2
  | wf l shape arity =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    have hl2 : l ≤ 2 := le2_of_lt3 hlv.1.1
    cases hov : (l == UInt64.size.toUInt64 - 1) with
    | true => simp only [hov, ↓reduceIte] at hcall; cases hcall
    | false =>
      simp only [hov, Bool.false_eq_true, ↓reduceIte] at hcall
      cases h1 : inferSort env ctx shape fuel' with
      | error err => rw [h1] at hcall; cases hcall
      | ok p1 =>
        rcases p1 with ⟨sl, ⟨r1, hr1⟩⟩
        rw [h1] at hcall; dsimp only at hcall
        obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
        cases hne : (sl != l) with
        | true => simp only [hne, ↓reduceIte] at hc1; cases hc1
        | false =>
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hc1
          have hsl : sl = l := bne_eq_false_iff_eq.mp hne
          subst hsl
          obtain ⟨hsl3, hsh⟩ := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.1 ctx shape sl ⟨r1, hr1⟩ hwf hlv.1.2 h1
          cases h2 : check env (ctx.push shape) arity .nat r1 with
          | error err => rw [h2] at hc1; cases hc1
          | ok p2 =>
            rcases p2 with ⟨_, ⟨r2, hr2⟩⟩
            rw [h2] at hc1; dsimp only at hc1
            obtain ⟨_, hc2⟩ := liftRes_inv hc1
            cases okFuel_inv hc2
            have har := (ih r1 (by omega)).2.2.2.2.2.2.2.2.1 (ctx.push shape) arity .nat ⟨r2, hr2⟩
              (semCtxWF_push hWF.closed hwf hsl3 hsh) (.ofSort (by decide) .nat) hlv.2 h2
            exact .wf hl2 hsh har
  | supf l shape arity a cs =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    have hl2 : l ≤ 2 := le2_of_lt3 hlv.1.1.1.1
    cases hov : (l == UInt64.size.toUInt64 - 1) with
    | true => simp only [hov, ↓reduceIte] at hcall; cases hcall
    | false =>
      simp only [hov, Bool.false_eq_true, ↓reduceIte] at hcall
      cases h1 : inferSort env ctx shape fuel' with
      | error err => rw [h1] at hcall; cases hcall
      | ok p1 =>
        rcases p1 with ⟨sl, ⟨r1, hr1⟩⟩
        rw [h1] at hcall; dsimp only at hcall
        obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
        cases hne : (sl != l) with
        | true => simp only [hne, ↓reduceIte] at hc1; cases hc1
        | false =>
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hc1
          have hsl : sl = l := bne_eq_false_iff_eq.mp hne
          subst hsl
          obtain ⟨hsl3, hsh⟩ := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.1 ctx shape sl ⟨r1, hr1⟩ hwf hlv.1.1.1.2 h1
          cases h2 : check env (ctx.push shape) arity .nat r1 with
          | error err => rw [h2] at hc1; cases hc1
          | ok p2 =>
            rcases p2 with ⟨_, ⟨r2, hr2⟩⟩
            rw [h2] at hc1; dsimp only at hc1
            obtain ⟨rem2, hc2⟩ := liftRes_inv hc1
            have har := (ih r1 (by omega)).2.2.2.2.2.2.2.2.1 (ctx.push shape) arity .nat ⟨r2, hr2⟩
              (semCtxWF_push hWF.closed hwf hsl3 hsh) (.ofSort (by decide) .nat) hlv.1.1.2 h2
            cases h3 : check env ctx a shape r2 with
            | error err => rw [h3] at hc2; cases hc2
            | ok p3 =>
              rcases p3 with ⟨_, ⟨r3, hr3⟩⟩
              rw [h3] at hc2; dsimp only at hc2
              obtain ⟨rem3, hc3⟩ := liftRes_inv hc2
              have ha := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ctx a shape ⟨r3, hr3⟩ hwf (.ofSort hsl3 hsh) hlv.1.2 h3
              have hcsExp : SemIsType env ev ctx (mkVec sl (.wf sl shape arity) (subst arity a)) :=
                .ofSort hsl3 (semTyped_mkVec hWF.closed hl2 (.wf hl2 hsh har)
                  (by simpa [subst, substAt] using semTyped_subst hWF.closed hWF.sat har ha))
              cases h4 : check env ctx cs (mkVec sl (.wf sl shape arity) (subst arity a)) r3 with
              | error err => rw [h4] at hc3; cases hc3
              | ok p4 =>
                rcases p4 with ⟨_, ⟨r4, hr4⟩⟩
                rw [h4] at hc3; dsimp only at hc3
                obtain ⟨_, hc4⟩ := liftRes_inv hc3
                cases okFuel_inv hc4
                have hcs := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 ctx cs _ ⟨r4, hr4⟩ hwf hcsExp hlv.2 h4
                exact .supf hl2 hsh har ha hcs
  | elimWf motive step scrut =>
    simp only [exprLevelsWithin, Bool.and_eq_true] at hlv
    dsimp only at hcall
    cases h1 : infer env ctx scrut fuel' with
    | error err => rw [h1] at hcall; cases hcall
    | ok p1 =>
      rcases p1 with ⟨sTy, ⟨r1, hr1⟩⟩
      rw [h1] at hcall; dsimp only at hcall
      obtain ⟨rem1, hc1⟩ := liftRes_inv hcall
      have hs := (ih fuel' (Nat.lt_succ_self _)).2.2.2.2.2.2.2.2.2 ctx scrut sTy ⟨r1, hr1⟩ hwf hlv.2 h1
      cases h2 : whnf env sTy true r1 with
      | error err => rw [h2] at hc1; cases hc1
      | ok p2 =>
        rcases p2 with ⟨sTyW, ⟨r2, hr2⟩⟩
        rw [h2] at hc1; dsimp only at hc1
        obtain ⟨rem2, hc2⟩ := liftRes_inv hc1
        obtain ⟨hsTyW, hsTyEq⟩ := semIsType_whnf hWF hwf (semTyped_validity hWF hwf hs) true h2
        cases sTyW with
        | wf l shape arity =>
          dsimp only at hc2
          obtain ⟨hl, hsh, har⟩ := semIsType_wf_inv hsTyW
          have hl3 : l ≤ 3 := le2_to_le3 hl
          cases h3 : inferSort env (ctx.push (.wf l shape arity)) motive r2 with
          | error err => rw [h3] at hc2; cases hc2
          | ok p3 =>
            rcases p3 with ⟨lm, ⟨r3, hr3⟩⟩
            rw [h3] at hc2; dsimp only at hc2
            obtain ⟨rem3, hc3⟩ := liftRes_inv hc2
            obtain ⟨hlm, hm⟩ := (ih r2 (by omega)).2.2.2.2.2.2.2.1 (ctx.push (.wf l shape arity)) motive lm ⟨r3, hr3⟩
              (semCtxWF_push hWF.closed hwf hl3 (.wf hl hsh har)) hlv.1.1 h3
            obtain ⟨hwfSt, hstTy⟩ := elimWf_wf hWF hwf hsTyW hlm hm
            cases h4 : check env _ step _ r3 with
            | error err => rw [h4] at hc3; cases hc3
            | ok p4 =>
              rcases p4 with ⟨_, ⟨r4, hr4⟩⟩
              rw [h4] at hc3; dsimp only at hc3
              obtain ⟨_, hc4⟩ := liftRes_inv hc3
              cases okFuel_inv hc4
              have hst := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 _ step _ ⟨r4, hr4⟩ hwfSt hstTy hlv.1.2 h4
              exact .elimWf hl hlm har (.convSem hs hsTyW hsTyEq) hm hst
        | _ => cases hc2

/-- Master semantic soundness theorem for the entire mutually recursive checker at all fuel bounds. -/
theorem semSoundAt_all {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev) :
    ∀ fuel, SemSoundAt env ev fuel := by
  intro fuel
  refine Nat.strongRecOn fuel ?_
  intro n ih
  cases n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ h; unfold isDefEqTy at h; cases h
    · intro _ _ _ _ _ _ _ _ h; unfold isDefEq at h; cases h
    · intro _ _ _ _ _ _ _ _ _ h; unfold tryMeetBeforeEta at h; cases h
    · intro _ _ _ _ _ _ _ _ _ h; unfold tryMeetLoop at h; cases h
    · intro _ _ _ _ _ _ _ _ h; unfold reduceForEq at h; cases h
    · intro _ _ _ _ _ _ _ _ h; unfold reduceLoop at h; cases h
    · intro _ _ _ _ _ _ _ _ h; unfold eqNeutral at h; cases h
    · intro _ _ _ _ _ _ h; unfold inferSort at h; cases h
    · intro _ _ _ _ _ _ _ h; unfold check at h; cases h
    · intro _ _ _ _ _ _ h; unfold infer at h; cases h
  | succ fuel' =>
    exact ⟨step_isDefEqTy hWF fuel' ih,
           step_isDefEq hWF fuel' ih,
           step_tryMeetBeforeEta hWF fuel' ih,
           step_tryMeetLoop hWF fuel' ih,
           step_reduceForEq hWF fuel' ih,
           step_reduceLoop hWF fuel' ih,
           step_eqNeutral hWF fuel' ih,
           step_inferSort hWF fuel' ih,
           step_check hWF fuel' ih,
           step_infer hWF fuel' ih⟩

-- ============================================================================
-- Section 5: Environment Extension & End-to-End `checkEnv` Consistency (≤ 3)
-- ============================================================================

/-- Every `.const id` syntactically appearing in `e` satisfies `id.toNat < n`. -/
def ConstsLt (n : Nat) : Expr → Prop
  | .const id => id.toNat < n
  | .var _ | .sort _ | .unit _ | .triv _ | .empty _ | .nat | .zero | .natLit _ | .sEmpty _ => True
  | .fst a | .snd a | .succ a | .squash a | .unsquashEmpty a => ConstsLt n a
  | .pi a b | .lam a b | .app a b | .sigma a b | .elimEmpty a b | .sum a b
  | .refl a b | .sRefl a b | .elimSEmpty a b | .mkSquash a b | .w a b | .wf _ a b =>
      ConstsLt n a ∧ ConstsLt n b
  | .inl a b c | .inr a b c | .id a b c | .j a b c | .sEq a b c
  | .elimSquash a b c | .elimW a b c | .elimWf a b c =>
      ConstsLt n a ∧ ConstsLt n b ∧ ConstsLt n c
  | .pair a b c d | .case a b c d | .elimNat a b c d | .sup a b c d | .supf _ a b c d =>
      ConstsLt n a ∧ ConstsLt n b ∧ ConstsLt n c ∧ ConstsLt n d

private theorem evalT_eq_of_constsLt {ev1 ev2 : EnvVal} {n : Nat}
    (hev : ∀ id, id.toNat < n → ev1 id = ev2 id) :
    ∀ {e : Expr}, ConstsLt n e → ∀ ρ, evalT ev1 e ρ = evalT ev2 e ρ := by
  intro e
  induction e with
  | const id => intro h _; exact hev id h
  | var _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
    intro _ _; rfl
  | elimEmpty _ _ | refl _ _ | sRefl _ _ | elimSEmpty _ _ | mkSquash _ _ | elimSquash _ _ _ | unsquashEmpty _ =>
    intro _ _; rfl
  | fst a iha | snd a iha | succ a iha | squash a iha =>
    intro h ρ; simp only [evalT, iha h ρ]
  | pi a b iha ihb | lam a b iha ihb | sigma a b iha ihb | w a b iha ihb | wf _ a b iha ihb =>
    intro ⟨ha, hb⟩ ρ; simp only [evalT, iha ha ρ]
    congr 1; funext x; exact ihb hb _
  | app a b iha ihb | sum a b iha ihb =>
    intro ⟨ha, hb⟩ ρ; simp only [evalT, iha ha ρ, ihb hb ρ]
  | pair _ _ a b _ _ iha ihb | sup _ _ a b _ _ iha ihb | supf _ _ _ a b _ _ iha ihb =>
    intro ⟨_, _, ha, hb⟩ ρ; simp only [evalT, iha ha ρ, ihb hb ρ]
  | inl _ _ x _ _ ihx | inr _ _ x _ _ ihx =>
    intro ⟨_, _, hx⟩ ρ; simp only [evalT, ihx hx ρ]
  | case _ cl cr s _ ihcl ihcr ihs =>
    intro ⟨_, hcl, hcr, hs⟩ ρ; simp only [evalT, ihs hs ρ]
    congr 1
    · funext x; exact ihcl hcl _
    · funext y; exact ihcr hcr _
  | elimNat _ b st s _ ihb ihst ihs =>
    intro ⟨_, hb, hst, hs⟩ ρ; simp only [evalT, ihb hb ρ, ihs hs ρ]
    congr 1; funext k ih; exact ihst hst _
  | id a l r iha ihl ihr | sEq a l r iha ihl ihr =>
    intro ⟨ha, hl, hr⟩ ρ; simp only [evalT, iha ha ρ, ihl hl ρ, ihr hr ρ]
  | j _ b _ _ ihb _ =>
    intro ⟨_, hb, _⟩ ρ; simp only [evalT, ihb hb ρ]
  | elimW _ st s _ ihst ihs | elimWf _ st s _ ihst ihs =>
    intro ⟨_, hst, hs⟩ ρ; simp only [evalT, ihs hs ρ]
    congr 1; funext a f ih; exact ihst hst _

private theorem constsLt_lift {n : Nat} : ∀ {e : Expr}, ConstsLt n e → ∀ k c, ConstsLt n (lift e k c) := by
  intro e
  induction e with
  | var _ =>
    intro h k c; by_cases hk : k = 0
    · subst hk; simp [lift]; exact h
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte]; split <;> trivial
  | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
    intro h k c; by_cases hk : k = 0
    · subst hk; simp only [lift, beq_self_eq_true, ↓reduceIte]; exact h
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte]; exact h
  | fst a iha | snd a iha | succ a iha | squash a iha | unsquashEmpty a iha =>
    intro h k c; by_cases hk : k = 0
    · subst hk; simp only [lift, beq_self_eq_true, ↓reduceIte]; exact h
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, ConstsLt]; exact iha h k c
  | pi a b iha ihb | lam a b iha ihb | app a b iha ihb | sigma a b iha ihb | elimEmpty a b iha ihb
  | sum a b iha ihb | refl a b iha ihb | sRefl a b iha ihb | elimSEmpty a b iha ihb | mkSquash a b iha ihb
  | w a b iha ihb | wf _ a b iha ihb =>
    intro ⟨ha, hb⟩ k c; by_cases hk : k = 0
    · subst hk; simp only [lift, beq_self_eq_true, ↓reduceIte]; exact ⟨ha, hb⟩
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, ConstsLt]; exact ⟨iha ha k _, ihb hb k _⟩
  | inl a b c_ iha ihb ihc | inr a b c_ iha ihb ihc | id a b c_ iha ihb ihc | j a b c_ iha ihb ihc
  | sEq a b c_ iha ihb ihc | elimSquash a b c_ iha ihb ihc | elimW a b c_ iha ihb ihc | elimWf a b c_ iha ihb ihc =>
    intro ⟨ha, hb, hc⟩ k c; by_cases hk : k = 0
    · subst hk; simp only [lift, beq_self_eq_true, ↓reduceIte]; exact ⟨ha, hb, hc⟩
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, ConstsLt]; exact ⟨iha ha k _, ihb hb k _, ihc hc k _⟩
  | pair a b c_ d_ iha ihb ihc ihd | case a b c_ d_ iha ihb ihc ihd | elimNat a b c_ d_ iha ihb ihc ihd
  | sup a b c_ d_ iha ihb ihc ihd | supf _ a b c_ d_ iha ihb ihc ihd =>
    intro ⟨ha, hb, hc, hd⟩ k c; by_cases hk : k = 0
    · subst hk; simp only [lift, beq_self_eq_true, ↓reduceIte]; exact ⟨ha, hb, hc, hd⟩
    · have hkne : (k == 0) = false := beq_false_of_ne hk
      simp only [lift, hkne, Bool.false_eq_true, ↓reduceIte, ConstsLt]; exact ⟨iha ha k _, ihb hb k _, ihc hc k _, ihd hd k _⟩

private theorem constsLt_substAt {n : Nat} {val : Expr} (hv : ConstsLt n val) :
    ∀ {e : Expr}, ConstsLt n e → ∀ d, ConstsLt n (substAt e val d) := by
  intro e
  induction e with
  | var i =>
    intro _ d; simp only [substAt]
    split
    · exact constsLt_lift hv d 0
    · split <;> trivial
  | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
    intro h _; exact h
  | fst a iha | snd a iha | succ a iha | squash a iha | unsquashEmpty a iha =>
    intro h d; exact iha h d
  | pi a b iha ihb | lam a b iha ihb | app a b iha ihb | sigma a b iha ihb | elimEmpty a b iha ihb
  | sum a b iha ihb | refl a b iha ihb | sRefl a b iha ihb | elimSEmpty a b iha ihb | mkSquash a b iha ihb
  | w a b iha ihb | wf _ a b iha ihb =>
    intro ⟨ha, hb⟩ d; exact ⟨iha ha _, ihb hb _⟩
  | inl a b c_ iha ihb ihc | inr a b c_ iha ihb ihc | id a b c_ iha ihb ihc | j a b c_ iha ihb ihc
  | sEq a b c_ iha ihb ihc | elimSquash a b c_ iha ihb ihc | elimW a b c_ iha ihb ihc | elimWf a b c_ iha ihb ihc =>
    intro ⟨ha, hb, hc⟩ d; exact ⟨iha ha _, ihb hb _, ihc hc _⟩
  | pair a b c_ d_ iha ihb ihc ihd | case a b c_ d_ iha ihb ihc ihd | elimNat a b c_ d_ iha ihb ihc ihd
  | sup a b c_ d_ iha ihb ihc ihd | supf _ a b c_ d_ iha ihb ihc ihd =>
    intro ⟨ha, hb, hc, hd⟩ d; exact ⟨iha ha _, ihb hb _, ihc hc _, ihd hd _⟩

private theorem constsLt_subst {n : Nat} {e val : Expr} (he : ConstsLt n e) (hv : ConstsLt n val) :
    ConstsLt n (subst e val) := constsLt_substAt hv he 0

private theorem constsLt_subst2 {n : Nat} {e v1 v0 : Expr}
    (he : ConstsLt n e) (h1 : ConstsLt n v1) (h0 : ConstsLt n v0) :
    ConstsLt n (subst2 e v1 v0) := constsLt_subst (constsLt_substAt h1 he 1) h0

private theorem constsLt_mkFin {n : Nat} {len : Expr} (h : ConstsLt n len) : ConstsLt n (mkFin len) :=
  ⟨trivial, trivial, ⟨trivial, trivial⟩, h⟩

private theorem constsLt_mkVec {n : Nat} {l : Level} {elem len : Expr}
    (he : ConstsLt n elem) (hl : ConstsLt n len) : ConstsLt n (mkVec l elem len) :=
  ⟨trivial, trivial, ⟨constsLt_lift he 2 0, trivial⟩, hl⟩

private theorem constsLt_mkNth {n : Nat} {l : Level} {elem len cs idx : Expr}
    (he : ConstsLt n elem) (hl : ConstsLt n len) (hcs : ConstsLt n cs) (hidx : ConstsLt n idx) :
    ConstsLt n (mkNth l elem len cs idx) := by
  refine ⟨⟨⟨?_, ?_, ?_, hl⟩, hcs⟩, hidx⟩
  · exact ⟨constsLt_mkVec (constsLt_lift he 1 0) trivial, constsLt_mkFin trivial, constsLt_lift he 3 0⟩
  · exact ⟨constsLt_mkVec he trivial, constsLt_mkFin trivial, constsLt_lift he 3 0, trivial⟩
  · exact ⟨constsLt_mkVec (constsLt_lift he 2 0) trivial, constsLt_mkFin trivial,
           constsLt_lift he 5 0, trivial, ⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩

private theorem env_get_lt {env : Env} {id : UInt32} {d : Decl} (h : env.get id = some d) :
    id.toNat < env.slots.size := by
  simp only [Env.get] at h
  split at h
  · assumption
  · cases h

private theorem env_get_push_lt {env : Env} {opt : Option Decl} {id : UInt32}
    (hlt : id.toNat < env.slots.size) : (env.push opt).get id = env.get id := by
  simp only [Env.push, Env.get, Array.size_push, hlt, Nat.lt_succ_of_lt hlt, ↓reduceDIte,
    Array.getElem_push_lt hlt]

private theorem env_get_push_eq {env : Env} {opt : Option Decl} {id : UInt32}
    (heq : id.toNat = env.slots.size) : (env.push opt).get id = opt := by
  simp only [Env.push, Env.get, Array.size_push, heq, Nat.lt_succ_self, ↓reduceDIte,
    Array.getElem_push_eq]

private theorem semTyped_e_constsLt {env : Env} {ev : EnvVal} {ctx : Ctx} {e ty : Expr}
    (h : SemTyped env ev ctx e ty) : ConstsLt env.slots.size e := by
  match h with
  | .var _ | .sort _ | .unit _ | .triv _ | .empty _ | .nat | .zero | .natLit | .sEmpty _ => trivial
  | .const hget => exact env_get_lt hget
  | .pi _ _ h1 h2 | .lam _ h1 h2 | .app h1 h2 | .sigma _ _ h1 h2 | .sum _ _ h1 h2
  | .refl _ h1 h2 | .sRefl _ h1 h2 | .mkSquash _ h1 h2 | .w _ _ h1 h2 | .wf _ h1 h2 =>
    exact ⟨semTyped_e_constsLt h1, semTyped_e_constsLt h2⟩
  | .elimEmpty _ _ hs hm | .elimSEmpty _ _ hs hm =>
    exact ⟨semTyped_e_constsLt hm, semTyped_e_constsLt hs⟩
  | .fst h1 | .snd h1 | .succ h1 | .squash _ h1 | .unsquashEmpty _ h1 =>
    dsimp only [ConstsLt]; exact semTyped_e_constsLt h1
  | .inl _ _ h1 h2 h3 | .inr _ _ h1 h2 h3 | .id _ h1 h2 h3 | .sEq _ h1 h2 h3 =>
    exact ⟨semTyped_e_constsLt h1, semTyped_e_constsLt h2, semTyped_e_constsLt h3⟩
  | .j _ heq hm hb =>
    exact ⟨semTyped_e_constsLt hm, semTyped_e_constsLt hb, semTyped_e_constsLt heq⟩
  | .elimSquash _ hs hm hc =>
    exact ⟨semTyped_e_constsLt hm, semTyped_e_constsLt hc, semTyped_e_constsLt hs⟩
  | .elimW _ hs hm hst | .elimWf _ _ _ hs hm hst =>
    exact ⟨semTyped_e_constsLt hm, semTyped_e_constsLt hst, semTyped_e_constsLt hs⟩
  | .pair _ _ h1 h2 h3 h4 | .sup _ _ h1 h2 h3 h4 | .supf _ h1 h2 h3 h4 =>
    exact ⟨semTyped_e_constsLt h1, semTyped_e_constsLt h2, semTyped_e_constsLt h3, semTyped_e_constsLt h4⟩
  | .case _ hs hm hcl hcr =>
    exact ⟨semTyped_e_constsLt hm, semTyped_e_constsLt hcl, semTyped_e_constsLt hcr, semTyped_e_constsLt hs⟩
  | .elimNat _ hm hb hst hs =>
    exact ⟨semTyped_e_constsLt hm, semTyped_e_constsLt hb, semTyped_e_constsLt hst, semTyped_e_constsLt hs⟩
  | .convSem he _ _ => exact semTyped_e_constsLt he
termination_by structural h

private theorem semIsType_constsLt {env : Env} {ev : EnvVal} {ctx : Ctx} {ty : Expr}
    (h : SemIsType env ev ctx ty) : ConstsLt env.slots.size ty := by
  match h with
  | .ofSort _ ht => exact semTyped_e_constsLt ht
  | .topSort => trivial
  | .topPi _ hd hc => exact ⟨semTyped_e_constsLt hd, semIsType_constsLt hc⟩
termination_by structural h

private def CtxConstsLt (n : Nat) (ctx : Ctx) : Prop :=
  ∀ i ty, ctx.lookup i = some ty → ConstsLt n ty

private theorem ctxConstsLt_nil (n : Nat) : CtxConstsLt n #[] := by
  intro i ty h; simp [Ctx.lookup] at h

private theorem ctxConstsLt_push {n : Nat} {ctx : Ctx} {A : Expr}
    (hctx : CtxConstsLt n ctx) (hA : ConstsLt n A) : CtxConstsLt n (ctx.push A) := by
  intro i ty hl
  cases i with
  | zero => rw [ctx_lookup_push_zero] at hl; cases hl; exact constsLt_lift hA 1 0
  | succ j =>
    rw [ctx_lookup_push_succ] at hl
    cases hlj : ctx.lookup j with
    | none => rw [hlj] at hl; cases hl
    | some t0 => rw [hlj] at hl; cases hl; exact constsLt_lift (hctx j t0 hlj) 1 0

private theorem ctxSatT_iff_of_constsLt {ev1 ev2 : EnvVal} {n : Nat} {ctx : Ctx}
    (hev : ∀ id, id.toNat < n → ev1 id = ev2 id) (hctx : CtxConstsLt n ctx) (ρ : LocalEnv) :
    CtxSatT ev1 ctx ρ ↔ CtxSatT ev2 ctx ρ := by
  constructor
  · intro h i ty hl; rw [← evalT_eq_of_constsLt hev (hctx i ty hl) ρ]; exact h i ty hl
  · intro h i ty hl; rw [evalT_eq_of_constsLt hev (hctx i ty hl) ρ]; exact h i ty hl

private theorem semTyped_ty_constsLt {env : Env} {ev : EnvVal}
    (henv : ∀ id d, env.get id = some d → ConstsLt env.slots.size d.ty)
    {ctx : Ctx} {e ty : Expr} (hctx : CtxConstsLt env.slots.size ctx)
    (h : SemTyped env ev ctx e ty) : ConstsLt env.slots.size ty := by
  match h with
  | .var hlk => exact hctx _ _ hlk
  | .const hget => exact henv _ _ hget
  | .sort _ | .pi _ _ _ _ | .sigma _ _ _ _ | .unit _ | .triv _ | .empty _ | .sum _ _ _ _
  | .nat | .zero | .natLit | .succ _ | .id _ _ _ _ | .sEq _ _ _ _ | .sEmpty _ | .squash _ _
  | .w _ _ _ _ | .wf _ _ _ | .unsquashEmpty _ _ => trivial
  | .lam _ h1 hb =>
    exact ⟨semTyped_e_constsLt h1, semTyped_ty_constsLt henv (ctxConstsLt_push hctx (semTyped_e_constsLt h1)) hb⟩
  | .app hf ha =>
    exact constsLt_subst (semTyped_ty_constsLt henv hctx hf).2 (semTyped_e_constsLt ha)
  | .pair _ _ h1 h2 _ _ => exact ⟨semTyped_e_constsLt h1, semTyped_e_constsLt h2⟩
  | .fst hp => exact (semTyped_ty_constsLt henv hctx hp).1
  | @SemTyped.snd _ _ _ p _ _ hp =>
    have hc : ConstsLt env.slots.size (.fst p) := by dsimp only [ConstsLt]; exact semTyped_e_constsLt hp
    exact constsLt_subst (semTyped_ty_constsLt henv hctx hp).2 hc
  | .elimEmpty _ _ hs hm | .elimSEmpty _ _ hs hm | .case _ hs hm _ _ | .elimNat _ hm _ _ hs
  | .elimW _ hs hm _ | .elimWf _ _ _ hs hm _ =>
    exact constsLt_subst (semTyped_e_constsLt hm) (semTyped_e_constsLt hs)
  | .inl _ _ h1 h2 _ | .inr _ _ h1 h2 _ => exact ⟨semTyped_e_constsLt h1, semTyped_e_constsLt h2⟩
  | .refl _ ht ha | .sRefl _ ht ha => exact ⟨semTyped_e_constsLt ht, semTyped_e_constsLt ha, semTyped_e_constsLt ha⟩
  | .j _ heq hm _ =>
    exact constsLt_subst2 (semTyped_e_constsLt hm) (semTyped_ty_constsLt henv hctx heq).2.2 (semTyped_e_constsLt heq)
  | .mkSquash _ ht _ => dsimp only [ConstsLt]; exact semTyped_e_constsLt ht
  | .elimSquash _ hs hm _ => exact constsLt_subst (semTyped_e_constsLt hm) (semTyped_e_constsLt hs)
  | .sup _ _ h1 h2 _ _ | .supf _ h1 h2 _ _ => exact ⟨semTyped_e_constsLt h1, semTyped_e_constsLt h2⟩
  | .convSem _ ht _ => exact semIsType_constsLt ht
termination_by structural h

mutual

private theorem semTyped_env_push {env : Env} {ev ev' : EnvVal} {opt : Option Decl}
    (henv : ∀ id d, env.get id = some d → ConstsLt env.slots.size d.ty)
    (hev : ∀ id, id.toNat < env.slots.size → ev' id = ev id)
    {ctx : Ctx} (hctx : CtxConstsLt env.slots.size ctx)
    {e ty : Expr} (h : SemTyped env ev ctx e ty) :
    SemTyped (env.push opt) ev' ctx e ty := by
  match h with
  | .var hlk => exact .var hlk
  | .const hget =>
    exact .const (by rw [env_get_push_lt (env_get_lt hget)]; exact hget)
  | .sort hl => exact .sort hl
  | .pi hl1 hl2 h1 h2 =>
    exact .pi hl1 hl2 (semTyped_env_push henv hev hctx h1)
      (semTyped_env_push henv hev (ctxConstsLt_push hctx (semTyped_e_constsLt h1)) h2)
  | .lam hl1 h1 hb =>
    exact .lam hl1 (semTyped_env_push henv hev hctx h1)
      (semTyped_env_push henv hev (ctxConstsLt_push hctx (semTyped_e_constsLt h1)) hb)
  | .app hf ha => exact .app (semTyped_env_push henv hev hctx hf) (semTyped_env_push henv hev hctx ha)
  | .sigma hl1 hl2 h1 h2 =>
    exact .sigma hl1 hl2 (semTyped_env_push henv hev hctx h1)
      (semTyped_env_push henv hev (ctxConstsLt_push hctx (semTyped_e_constsLt h1)) h2)
  | .pair hl1 hl2 h1 h2 ha hb =>
    exact .pair hl1 hl2 (semTyped_env_push henv hev hctx h1)
      (semTyped_env_push henv hev (ctxConstsLt_push hctx (semTyped_e_constsLt h1)) h2)
      (semTyped_env_push henv hev hctx ha) (semTyped_env_push henv hev hctx hb)
  | .fst hp => exact .fst (semTyped_env_push henv hev hctx hp)
  | .snd hp => exact .snd (semTyped_env_push henv hev hctx hp)
  | .unit hl => exact .unit hl
  | .triv hl => exact .triv hl
  | .empty hl => exact .empty hl
  | .elimEmpty hls hlm hs hm =>
    exact .elimEmpty hls hlm (semTyped_env_push henv hev hctx hs)
      (semTyped_env_push henv hev (ctxConstsLt_push (A := .empty _) hctx trivial) hm)
  | .sum hl1 hl2 h1 h2 => exact .sum hl1 hl2 (semTyped_env_push henv hev hctx h1) (semTyped_env_push henv hev hctx h2)
  | .inl hl1 hl2 h1 h2 hx =>
    exact .inl hl1 hl2 (semTyped_env_push henv hev hctx h1) (semTyped_env_push henv hev hctx h2)
      (semTyped_env_push henv hev hctx hx)
  | .inr hl1 hl2 h1 h2 hy =>
    exact .inr hl1 hl2 (semTyped_env_push henv hev hctx h1) (semTyped_env_push henv hev hctx h2)
      (semTyped_env_push henv hev hctx hy)
  | .case hlm hs hm hcl hcr =>
    have hsumC := semTyped_ty_constsLt henv hctx hs
    exact .case hlm (semTyped_env_push henv hev hctx hs)
      (semTyped_env_push henv hev (ctxConstsLt_push hctx hsumC) hm)
      (semTyped_env_push henv hev (ctxConstsLt_push hctx hsumC.1) hcl)
      (semTyped_env_push henv hev (ctxConstsLt_push hctx hsumC.2) hcr)
  | .nat => exact .nat
  | .zero => exact .zero
  | .natLit => exact .natLit
  | .succ hn => exact .succ (semTyped_env_push henv hev hctx hn)
  | .elimNat hlm hm hb hst hs =>
    exact .elimNat hlm
      (semTyped_env_push henv hev (ctxConstsLt_push (A := .nat) hctx trivial) hm)
      (semTyped_env_push henv hev hctx hb)
      (semTyped_env_push henv hev (ctxConstsLt_push (ctxConstsLt_push (A := .nat) hctx trivial) (semTyped_e_constsLt hm)) hst)
      (semTyped_env_push henv hev hctx hs)
  | .id hl ht h1 h2 =>
    exact .id hl (semTyped_env_push henv hev hctx ht)
      (semTyped_env_push henv hev hctx h1) (semTyped_env_push henv hev hctx h2)
  | .refl hl ht ha => exact .refl hl (semTyped_env_push henv hev hctx ht) (semTyped_env_push henv hev hctx ha)
  | .j hlm heq hm hb =>
    have hidC := semTyped_ty_constsLt henv hctx heq
    have hctx1 := ctxConstsLt_push hctx hidC.1
    have hctx2 := ctxConstsLt_push (A := .id (lift _ 1 0) (lift _ 1 0) (.var 0)) hctx1
      ⟨constsLt_lift hidC.1 1 0, constsLt_lift hidC.2.1 1 0, trivial⟩
    exact .j hlm (semTyped_env_push henv hev hctx heq)
      (semTyped_env_push henv hev hctx2 hm) (semTyped_env_push henv hev hctx hb)
  | .sEq hl ht h1 h2 =>
    exact .sEq hl (semTyped_env_push henv hev hctx ht)
      (semTyped_env_push henv hev hctx h1) (semTyped_env_push henv hev hctx h2)
  | .sRefl hl ht ha => exact .sRefl hl (semTyped_env_push henv hev hctx ht) (semTyped_env_push henv hev hctx ha)
  | .sEmpty hl => exact .sEmpty hl
  | .elimSEmpty hls hlm hs hm =>
    exact .elimSEmpty hls hlm (semTyped_env_push henv hev hctx hs)
      (semTyped_env_push henv hev (ctxConstsLt_push (A := .sEmpty _) hctx trivial) hm)
  | .squash hl h1 => exact .squash hl (semTyped_env_push henv hev hctx h1)
  | .mkSquash hl ht ha => exact .mkSquash hl (semTyped_env_push henv hev hctx ht) (semTyped_env_push henv hev hctx ha)
  | @SemTyped.elimSquash _ _ _ m c s srcTy lm hlm hs hm hc =>
    have hsqC : ConstsLt env.slots.size (.squash srcTy) := semTyped_ty_constsLt henv hctx hs
    have hsrcC : ConstsLt env.slots.size srcTy := hsqC
    exact .elimSquash hlm (semTyped_env_push henv hev hctx hs)
      (semTyped_env_push henv hev (ctxConstsLt_push hctx hsqC) hm)
      (semTyped_env_push henv hev (ctxConstsLt_push hctx hsrcC) hc)
  | .unsquashEmpty hl hs => exact .unsquashEmpty hl (semTyped_env_push henv hev hctx hs)
  | .w hl1 hl2 h1 h2 =>
    exact .w hl1 hl2 (semTyped_env_push henv hev hctx h1)
      (semTyped_env_push henv hev (ctxConstsLt_push hctx (semTyped_e_constsLt h1)) h2)
  | .sup hl1 hl2 h1 h2 ha hf =>
    exact .sup hl1 hl2 (semTyped_env_push henv hev hctx h1)
      (semTyped_env_push henv hev (ctxConstsLt_push hctx (semTyped_e_constsLt h1)) h2)
      (semTyped_env_push henv hev hctx ha) (semTyped_env_push henv hev hctx hf)
  | @SemTyped.elimW _ _ _ m st s sh pos lm hlm hs hm hst =>
    have hwC : ConstsLt env.slots.size (.w sh pos) := semTyped_ty_constsLt henv hctx hs
    have hctx1 := ctxConstsLt_push hctx hwC.1
    have hctx2 := ctxConstsLt_push (A := .pi pos (lift (.w sh pos) 2 0)) hctx1 ⟨hwC.2, constsLt_lift hwC 2 0⟩
    have hctx3 := ctxConstsLt_push (A := .pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))) hctx2
      ⟨constsLt_lift hwC.2 1 0, constsLt_subst (constsLt_lift (semTyped_e_constsLt hm) 3 1) ⟨trivial, trivial⟩⟩
    exact .elimW hlm (semTyped_env_push henv hev hctx hs)
      (semTyped_env_push henv hev (ctxConstsLt_push hctx hwC) hm)
      (semTyped_env_push henv hev hctx3 hst)
  | .wf hl h1 h2 =>
    exact .wf hl (semTyped_env_push henv hev hctx h1)
      (semTyped_env_push henv hev (ctxConstsLt_push hctx (semTyped_e_constsLt h1)) h2)
  | .supf hl h1 h2 ha hcs =>
    exact .supf hl (semTyped_env_push henv hev hctx h1)
      (semTyped_env_push henv hev (ctxConstsLt_push hctx (semTyped_e_constsLt h1)) h2)
      (semTyped_env_push henv hev hctx ha) (semTyped_env_push henv hev hctx hcs)
  | @SemTyped.elimWf _ _ _ l m st s sh ar lm hl hlm har hs hm hst =>
    have hwfC : ConstsLt env.slots.size (.wf l sh ar) := semTyped_ty_constsLt henv hctx hs
    have hctx1 := ctxConstsLt_push hctx hwfC.1
    have hctx2 := ctxConstsLt_push (A := mkVec l (lift (.wf l sh ar) 1 0) ar) hctx1
      (constsLt_mkVec (constsLt_lift hwfC 1 0) hwfC.2)
    have hctx3 := ctxConstsLt_push
      (A := .pi (mkFin (lift ar 1 0)) (subst (lift m 3 1) (mkNth l (lift (.wf l sh ar) 3 0) (lift ar 2 0) (.var 1) (.var 0)))) hctx2
      ⟨constsLt_mkFin (constsLt_lift hwfC.2 1 0),
       constsLt_subst (constsLt_lift (semTyped_e_constsLt hm) 3 1)
         (constsLt_mkNth (constsLt_lift hwfC 3 0) (constsLt_lift hwfC.2 2 0) trivial trivial)⟩
    exact .elimWf hl hlm
      (semTyped_env_push henv hev hctx1 har)
      (semTyped_env_push henv hev hctx hs)
      (semTyped_env_push henv hev (ctxConstsLt_push hctx hwfC) hm)
      (semTyped_env_push henv hev hctx3 hst)
  | .convSem he ht hteq =>
    have ht1C := semTyped_ty_constsLt henv hctx he
    have ht2C := semIsType_constsLt ht
    refine .convSem (semTyped_env_push henv hev hctx he) (semIsType_env_push henv hev hctx ht) ?_
    intro ρ hρ
    have hρ' := (ctxSatT_iff_of_constsLt hev hctx ρ).mp hρ
    rw [evalT_eq_of_constsLt hev ht1C ρ, evalT_eq_of_constsLt hev ht2C ρ]
    exact hteq ρ hρ'
termination_by structural h

private theorem semIsType_env_push {env : Env} {ev ev' : EnvVal} {opt : Option Decl}
    (henv : ∀ id d, env.get id = some d → ConstsLt env.slots.size d.ty)
    (hev : ∀ id, id.toNat < env.slots.size → ev' id = ev id)
    {ctx : Ctx} (hctx : CtxConstsLt env.slots.size ctx)
    {ty : Expr} (h : SemIsType env ev ctx ty) :
    SemIsType (env.push opt) ev' ctx ty := by
  match h with
  | .ofSort hl ht => exact .ofSort hl (semTyped_env_push henv hev hctx ht)
  | .topSort => exact .topSort
  | .topPi hl1 hdom hcod =>
    exact .topPi hl1 (semTyped_env_push henv hev hctx hdom)
      (semIsType_env_push henv hev (ctxConstsLt_push hctx (semTyped_e_constsLt hdom)) hcod)
termination_by structural h

end

private theorem semEnvWF_tyConstsLt {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev) :
    ∀ id d, env.get id = some d → ConstsLt env.slots.size d.ty := by
  intro id d hget
  obtain ⟨_, _, ht⟩ := hWF.types id d hget
  exact semTyped_e_constsLt ht

private theorem semEnvWF_empty : SemEnvWF {} (fun _ => emptySet) where
  sat := EnvSatT_empty
  closed := fun _ _ h => by simp [Env.get] at h
  noAxioms := fun _ _ h => by simp [Env.get] at h
  levels := fun _ _ h => by simp [Env.get] at h
  types := fun _ _ h => by simp [Env.get] at h
  bodies := fun _ _ _ h => by simp [Env.get] at h

private theorem semEnvWF_pushNone {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev) :
    SemEnvWF (env.push none) ev := by
  have henvC := semEnvWF_tyConstsLt hWF
  have hget_inv : ∀ id d, (env.push none).get id = some d → env.get id = some d := by
    intro id d hg
    have hlt := env_get_lt hg
    simp only [Env.push, Array.size_push] at hlt
    by_cases h : id.toNat < env.slots.size
    · rwa [env_get_push_lt h] at hg
    · have heq : id.toNat = env.slots.size := by omega
      rw [env_get_push_eq heq] at hg; cases hg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro id d hg; exact hWF.sat id d (hget_inv id d hg)
  · intro id d hg; exact hWF.closed id d (hget_inv id d hg)
  · intro id d hg; exact hWF.noAxioms id d (hget_inv id d hg)
  · intro id d hg; exact hWF.levels id d (hget_inv id d hg)
  · intro id d hg
    obtain ⟨l, hl, ht⟩ := hWF.types id d (hget_inv id d hg)
    exact ⟨l, hl, semTyped_env_push henvC (fun _ _ => rfl) (ctxConstsLt_nil _) ht⟩
  · intro id d b hg hb
    exact semTyped_env_push henvC (fun _ _ => rfl) (ctxConstsLt_nil _) (hWF.bodies id d b (hget_inv id d hg) hb)

private theorem checkEnvStep_le3_consistent {env : Env} {ev : EnvVal} (hWF : SemEnvWF env ev)
    (cfg : CheckConfig) (hml : cfg.maxLevel = some 3) (hax : cfg.allowAxioms = false)
    (statuses : Array DeclStatus) (d : Decl) :
    ∃ ev', SemEnvWF (checkEnvStep cfg env statuses d).1 ev' := by
  unfold checkEnvStep
  dsimp only
  split
  · exact ⟨ev, semEnvWF_pushNone hWF⟩
  · cases hbad : !(scanRefs env env.slots.size (declRefs d) 0 #[]).2.isEmpty with
    | true => simp only [↓reduceIte]; exact ⟨ev, semEnvWF_pushNone hWF⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases haxD : (d.body.isNone && !cfg.allowAxioms) with
      | true => simp only [↓reduceIte]; exact ⟨ev, semEnvWF_pushNone hWF⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hlvD : !declAllowedByMaxLevel cfg d with
        | true => simp only [↓reduceIte]; exact ⟨ev, semEnvWF_pushNone hWF⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hcd : checkDecl env d cfg.fuelPerDecl with
          | error err =>
            cases err <;> exact ⟨ev, semEnvWF_pushNone hWF⟩
          | ok _ =>
            dsimp only
            -- Extract `d.body = some b` and `declLevelsWithin 3 d = true`
            have hbody_some : ∃ b, d.body = some b := by
              cases hb : d.body with
              | none => simp [hb, hax] at haxD
              | some b => exact ⟨b, rfl⟩
            rcases hbody_some with ⟨b, hb_eq⟩
            have hdeclLv : declLevelsWithin 3 d = true := by
              have h1 : declAllowedByMaxLevel cfg d = true := by
                revert hlvD; cases declAllowedByMaxLevel cfg d <;> simp
              simpa [declAllowedByMaxLevel, hml] using h1
            have htyLv : exprLevelsWithin 3 d.ty = true := by
              simp only [declLevelsWithin, hb_eq, Bool.and_eq_true] at hdeclLv; exact hdeclLv.1
            have hbLv : exprLevelsWithin 3 b = true := by
              simp only [declLevelsWithin, hb_eq, Bool.and_eq_true] at hdeclLv; exact hdeclLv.2
            -- Extract `inferSort` and `check` from `checkDecl`
            unfold checkDecl at hcd
            cases his : inferSort env #[] d.ty cfg.fuelPerDecl with
            | error err => rw [his] at hcd; cases hcd
            | ok p1 =>
              rcases p1 with ⟨l, ⟨r1, hr1⟩⟩
              rw [his, hb_eq] at hcd; dsimp only at hcd
              cases hchk : check env #[] b d.ty r1 with
              | error err => rw [hchk] at hcd; cases hcd
              | ok p2 =>
                rcases p2 with ⟨_, ⟨r2, hr2⟩⟩
                obtain ⟨hl, hty⟩ := (semSoundAt_all hWF cfg.fuelPerDecl).2.2.2.2.2.2.2.1 #[] d.ty l ⟨r1, hr1⟩
                  (semCtxWF_nil env ev) htyLv his
                have hb := (semSoundAt_all hWF r1).2.2.2.2.2.2.2.2.1 #[] b d.ty ⟨r2, hr2⟩
                  (semCtxWF_nil env ev) (.ofSort hl hty) hbLv hchk
                -- Extend `ev` at `env.slots.size` with the denotation of `b`
                let ρ0 : LocalEnv := fun _ => emptySet
                let ev' : EnvVal := fun id => if id.toNat = env.slots.size then evalT ev b ρ0 else ev id
                have hev_lt : ∀ id, id.toNat < env.slots.size → ev' id = ev id := by
                  intro id hlt
                  have hne : id.toNat ≠ env.slots.size := by omega
                  simp [ev', hne]
                have henvC := semEnvWF_tyConstsLt hWF
                have hty_closed : looseBvars d.ty = 0 := by
                  have := semTyped_looseBvars hty; simp at this; exact this
                have hb_closed : looseBvars b = 0 := by
                  have := semTyped_looseBvars hb; simp at this; exact this
                have htyC : ConstsLt env.slots.size d.ty := semTyped_e_constsLt hty
                have hbC : ConstsLt env.slots.size b := semTyped_e_constsLt hb
                refine ⟨ev', ?_, ?_, ?_, ?_, ?_, ?_⟩
                · -- EnvSatT
                  intro id d0 hg
                  have hlt := env_get_lt hg
                  simp only [Env.push, Array.size_push] at hlt
                  by_cases h : id.toNat < env.slots.size
                  · rw [env_get_push_lt h] at hg
                    have hsat0 := hWF.sat id d0 hg
                    have hd0tyC := henvC id d0 hg
                    refine ⟨fun ρ => ?_, fun b0 hb0 ρ => ?_⟩
                    · rw [hev_lt id h, evalT_eq_of_constsLt hev_lt hd0tyC ρ]; exact hsat0.1 ρ
                    · have hb0C := semTyped_e_constsLt (hWF.bodies id d0 b0 hg hb0)
                      rw [hev_lt id h, evalT_eq_of_constsLt hev_lt hb0C ρ]; exact hsat0.2 b0 hb0 ρ
                  · have heq : id.toNat = env.slots.size := by omega
                    rw [env_get_push_eq heq] at hg; cases hg
                    have hev_eq : ev' id = evalT ev b ρ0 := by simp [ev', heq]
                    refine ⟨fun ρ => ?_, fun b0 hb0 ρ => ?_⟩
                    · rw [hev_eq, evalT_eq_of_constsLt hev_lt htyC ρ, evalT_eq_of_closed ev hty_closed ρ ρ0]
                      exact semTyped_evalT hWF.sat hb (CtxSatT_nil ev ρ0)
                    · rw [hb_eq] at hb0; cases hb0
                      rw [hev_eq, evalT_eq_of_constsLt hev_lt hbC ρ, evalT_eq_of_closed ev hb_closed ρ ρ0]
                · -- EnvClosed
                  intro id d0 hg
                  have hlt := env_get_lt hg; simp only [Env.push, Array.size_push] at hlt
                  by_cases h : id.toNat < env.slots.size
                  · rw [env_get_push_lt h] at hg; exact hWF.closed id d0 hg
                  · have heq : id.toNat = env.slots.size := by omega
                    rw [env_get_push_eq heq] at hg; cases hg
                    exact ⟨hty_closed, fun b0 hb0 => by rw [hb_eq] at hb0; cases hb0; exact hb_closed⟩
                · -- noAxioms
                  intro id d0 hg
                  have hlt := env_get_lt hg; simp only [Env.push, Array.size_push] at hlt
                  by_cases h : id.toNat < env.slots.size
                  · rw [env_get_push_lt h] at hg; exact hWF.noAxioms id d0 hg
                  · have heq : id.toNat = env.slots.size := by omega
                    rw [env_get_push_eq heq] at hg; cases hg
                    simp [hb_eq]
                · -- levels
                  intro id d0 hg
                  have hlt := env_get_lt hg; simp only [Env.push, Array.size_push] at hlt
                  by_cases h : id.toNat < env.slots.size
                  · rw [env_get_push_lt h] at hg; exact hWF.levels id d0 hg
                  · have heq : id.toNat = env.slots.size := by omega
                    rw [env_get_push_eq heq] at hg; cases hg
                    exact hdeclLv
                · -- types
                  intro id d0 hg
                  have hlt := env_get_lt hg; simp only [Env.push, Array.size_push] at hlt
                  by_cases h : id.toNat < env.slots.size
                  · rw [env_get_push_lt h] at hg
                    obtain ⟨l0, hl0, ht0⟩ := hWF.types id d0 hg
                    exact ⟨l0, hl0, semTyped_env_push henvC hev_lt (ctxConstsLt_nil _) ht0⟩
                  · have heq : id.toNat = env.slots.size := by omega
                    rw [env_get_push_eq heq] at hg; cases hg
                    exact ⟨l, hl, semTyped_env_push henvC hev_lt (ctxConstsLt_nil _) hty⟩
                · -- bodies
                  intro id d0 b0 hg hb0
                  have hlt := env_get_lt hg; simp only [Env.push, Array.size_push] at hlt
                  by_cases h : id.toNat < env.slots.size
                  · rw [env_get_push_lt h] at hg
                    exact semTyped_env_push henvC hev_lt (ctxConstsLt_nil _) (hWF.bodies id d0 b0 hg hb0)
                  · have heq : id.toNat = env.slots.size := by omega
                    rw [env_get_push_eq heq] at hg; cases hg
                    rw [hb_eq] at hb0; cases hb0
                    exact semTyped_env_push henvC hev_lt (ctxConstsLt_nil _) hb

private theorem checkEnvLoop_le3_consistent (decls : Array Decl) (cfg : CheckConfig)
    (hml : cfg.maxLevel = some 3) (hax : cfg.allowAxioms = false)
    (idx : Nat) (env : Env) (statuses : Array DeclStatus)
    (hWF : ∃ ev, SemEnvWF env ev) :
    ∃ ev', SemEnvWF (checkEnvLoop decls cfg idx env statuses).env ev' := by
  unfold checkEnvLoop
  split
  · rename_i hlt
    rcases hWF with ⟨ev, hwf⟩
    have hstep := checkEnvStep_le3_consistent hwf cfg hml hax statuses decls[idx]
    exact checkEnvLoop_le3_consistent decls cfg hml hax (idx + 1)
      (checkEnvStep cfg env statuses decls[idx]).1
      (checkEnvStep cfg env statuses decls[idx]).2 hstep
  · exact hWF
termination_by decls.size - idx

/-- **Unconditional end-to-end semantic soundness of `checkEnv` with `--max-level 3`
    and axioms disallowed**: the verified environment built by the executable checker
    always admits a `ZFSet.{4}` Tarski model (zero `sorry`, zero custom axioms). -/
theorem checkEnv_le3_consistent (decls : Array Decl) (cfg : CheckConfig)
    (hml : cfg.maxLevel = some 3) (hax : cfg.allowAxioms = false) :
    ∃ ev, SemEnvWF (checkEnv decls cfg).env ev :=
  checkEnvLoop_le3_consistent decls cfg hml hax 0 {} (Array.mkEmpty decls.size) ⟨_, semEnvWF_empty⟩

/-- **Unconditional consistency of `checkEnv` (`--max-level 3`, no axioms)**:
    no declaration accepted by the executable checker can have type `Empty l`. -/
theorem checkEnv_le3_no_empty (decls : Array Decl) (cfg : CheckConfig)
    (hml : cfg.maxLevel = some 3) (hax : cfg.allowAxioms = false)
    (id : UInt32) (d : Decl) (l : Level)
    (hget : (checkEnv decls cfg).env.get id = some d)
    (hty : d.ty = .empty l) : False := by
  obtain ⟨ev, hWF⟩ := checkEnv_le3_consistent decls cfg hml hax
  have hmem := (hWF.sat id d hget).1 (fun _ => emptySet)
  rw [hty] at hmem
  simp only [evalT, El_cEmpty] at hmem
  exact mem_emptySet hmem

/-- **Unconditional consistency of `checkEnv` (`--max-level 3`, no axioms)**:
    no declaration accepted by the executable checker can have type `SEmpty l`. -/
theorem checkEnv_le3_no_sEmpty (decls : Array Decl) (cfg : CheckConfig)
    (hml : cfg.maxLevel = some 3) (hax : cfg.allowAxioms = false)
    (id : UInt32) (d : Decl) (l : Level)
    (hget : (checkEnv decls cfg).env.get id = some d)
    (hty : d.ty = .sEmpty l) : False := by
  obtain ⟨ev, hWF⟩ := checkEnv_le3_consistent decls cfg hml hax
  have hmem := (hWF.sat id d hget).1 (fun _ => emptySet)
  rw [hty] at hmem
  simp only [evalT, El_cSEmpty] at hmem
  exact mem_emptySet hmem

/-- **Unconditional closed-term consistency**: no closed term `e` with levels within 3
    can pass `check` against `Empty l` (`l ≤ 3`) in any environment checked with `--max-level 3`. -/
theorem checkEnv_le3_no_closed_empty_term (decls : Array Decl) (cfg : CheckConfig)
    (hml : cfg.maxLevel = some 3) (hax : cfg.allowAxioms = false)
    (e : Expr) (l : Level) (hl : l ≤ 3) (hlv : exprLevelsWithin 3 e = true)
    (fuel : Nat) (rem : { r : Nat // r ≤ fuel })
    (hchk : check (checkEnv decls cfg).env #[] e (.empty l) fuel = .ok ((), rem)) : False := by
  obtain ⟨ev, hWF⟩ := checkEnv_le3_consistent decls cfg hml hax
  have he := (semSoundAt_all hWF fuel).2.2.2.2.2.2.2.2.1 #[] e (.empty l) rem
    (semCtxWF_nil _ _) (.ofSort hl (.empty hl)) hlv hchk
  have hmem := semTyped_evalT hWF.sat he (CtxSatT_nil ev (fun _ => emptySet))
  simp only [evalT, El_cEmpty] at hmem
  exact mem_emptySet hmem

end CoreKernel.Spec.CheckConsistency
