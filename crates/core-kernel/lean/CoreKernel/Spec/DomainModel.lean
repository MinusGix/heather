import CoreKernel.Expr
import CoreKernel.Subst
import CoreKernel.Spec.Declarative
import CoreKernel.Spec.DeBruijn
import CoreKernel.Spec.Metatheory

/-!
Domain-theoretic model (`D ≅ F D` via Scott's `D_∞` projective limit of `ω`-CPOs)
and finitary-projector semantics (`pD : D → D → D`) for typed declarative `K0`,
following Carneiro, Coquand, Frabetti Mathieu, Lennon-Bertrand, Melliès, and
Weirich (*Definitional Inversion, Without Normalisation*, arXiv:2607.13662v1).

Zero `sorry`, zero extra axioms.
-/

namespace CoreKernel.Spec.DomainModel

open CoreKernel CoreKernel.Spec

-- ============================================================================
-- Section 1: Generic ω-CPOs, Continuous Maps, Embedding-Projection Pairs, D_∞
-- ============================================================================

/-- An ω-complete partial order with least element `bot`. -/
structure OmegaCPO where
  α : Type
  bot : α
  le : α → α → Prop
  sup : (Nat → α) → α
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  bot_le : ∀ x, le bot x
  le_sup : ∀ (s : Nat → α), (∀ k, le (s k) (s (k + 1))) → ∀ k, le (s k) (sup s)
  sup_le : ∀ (s : Nat → α) (u : α), (∀ k, le (s k) (s (k + 1))) →
    (∀ k, le (s k) u) → le (sup s) u

namespace OmegaCPO

def Chain (A : OmegaCPO) (s : Nat → A.α) : Prop :=
  ∀ k, A.le (s k) (s (k + 1))

theorem Chain.le_of_le {A : OmegaCPO} {s : Nat → A.α} (hs : A.Chain s)
    {i j : Nat} (hij : i ≤ j) : A.le (s i) (s j) := by
  induction hij with
  | refl => exact A.le_refl _
  | @step m _ ih => exact A.le_trans ih (hs m)

theorem le_bot_iff {A : OmegaCPO} {x : A.α} : A.le x A.bot ↔ x = A.bot :=
  ⟨fun h => A.le_antisymm h (A.bot_le x), fun h => h ▸ A.le_refl _⟩

theorem sup_eq_of_eq {A : OmegaCPO} {s1 s2 : Nat → A.α}
    (h1 : A.Chain s1) (h2 : A.Chain s2) (heq : ∀ k, s1 k = s2 k) :
    A.sup s1 = A.sup s2 := by
  apply A.le_antisymm
  · exact A.sup_le s1 (A.sup s2) h1 (fun k => by rw [heq k]; exact A.le_sup s2 h2 k)
  · exact A.sup_le s2 (A.sup s1) h2 (fun k => by rw [← heq k]; exact A.le_sup s1 h1 k)

theorem sup_const {A : OmegaCPO} (x : A.α) : A.sup (fun _ => x) = x := by
  have hc : A.Chain (fun _ => x) := fun _ => A.le_refl x
  exact A.le_antisymm (A.sup_le _ x hc (fun _ => A.le_refl x)) (A.le_sup _ hc 0)

theorem sup_shift {A : OmegaCPO} {s : Nat → A.α} (hs : A.Chain s) :
    A.sup (fun k => s (k + 1)) = A.sup s := by
  have hs' : A.Chain (fun k => s (k + 1)) := fun k => hs (k + 1)
  apply A.le_antisymm
  · exact A.sup_le _ _ hs' (fun k => A.le_sup s hs (k + 1))
  · exact A.sup_le _ _ hs (fun k => A.le_trans (hs k) (A.le_sup _ hs' k))

theorem sup_le_sup {A : OmegaCPO} {s1 s2 : Nat → A.α}
    (h1 : A.Chain s1) (h2 : A.Chain s2) (hle : ∀ k, A.le (s1 k) (s2 k)) :
    A.le (A.sup s1) (A.sup s2) :=
  A.sup_le s1 (A.sup s2) h1 (fun k => A.le_trans (hle k) (A.le_sup s2 h2 k))

theorem sup_comm {A : OmegaCPO} (f : Nat → Nat → A.α)
    (hr : ∀ i, A.Chain (fun j => f i j)) (hc : ∀ j, A.Chain (fun i => f i j)) :
    A.sup (fun i => A.sup (fun j => f i j)) = A.sup (fun j => A.sup (fun i => f i j)) := by
  have hL : A.Chain (fun i => A.sup (fun j => f i j)) :=
    fun i => sup_le_sup (hr i) (hr (i + 1)) (fun j => hc j i)
  have hR : A.Chain (fun j => A.sup (fun i => f i j)) :=
    fun j => sup_le_sup (hc j) (hc (j + 1)) (fun i => hr i j)
  apply A.le_antisymm
  · exact A.sup_le _ _ hL fun i => A.sup_le _ _ (hr i) fun j =>
      A.le_trans (A.le_sup (fun i => f i j) (hc j) i) (A.le_sup _ hR j)
  · exact A.sup_le _ _ hR fun j => A.sup_le _ _ (hc j) fun i =>
      A.le_trans (A.le_sup (fun j => f i j) (hr i) j) (A.le_sup _ hL i)

theorem sup_diag {A : OmegaCPO} (f : Nat → Nat → A.α)
    (hr : ∀ i, A.Chain (fun j => f i j)) (hc : ∀ j, A.Chain (fun i => f i j)) :
    A.sup (fun k => f k k) = A.sup (fun i => A.sup (fun j => f i j)) := by
  have hd : A.Chain (fun k => f k k) :=
    fun k => A.le_trans (hc k k) (hr (k + 1) k)
  have hL : A.Chain (fun i => A.sup (fun j => f i j)) :=
    fun i => sup_le_sup (hr i) (hr (i + 1)) (fun j => hc j i)
  apply A.le_antisymm
  · exact A.sup_le _ _ hd fun k =>
      A.le_trans (A.le_sup (fun j => f k j) (hr k) k) (A.le_sup _ hL k)
  · exact A.sup_le _ _ hL fun i => A.sup_le _ _ (hr i) fun j =>
      let m := max i j
      A.le_trans (A.le_trans ((hc j).le_of_le (Nat.le_max_left i j))
        ((hr m).le_of_le (Nat.le_max_right i j))) (A.le_sup _ hd m)

theorem sup_eventually_const {A : OmegaCPO} {s : Nat → A.α} (hs : A.Chain s)
    (n0 : Nat) (x : A.α) (h : ∀ k ≥ n0, s k = x) : A.sup s = x := by
  apply A.le_antisymm
  · apply A.sup_le s x hs
    intro k
    by_cases hk : k ≤ n0
    · rw [← h n0 (Nat.le_refl _)]; exact hs.le_of_le hk
    · rw [h k (by omega)]; exact A.le_refl x
  · rw [← h n0 (Nat.le_refl _)]; exact A.le_sup s hs n0

end OmegaCPO

/-- ω-continuous map between ω-CPOs. -/
structure ContHom (A B : OmegaCPO) where
  fn : A.α → B.α
  mono : ∀ {x y}, A.le x y → B.le (fn x) (fn y)
  cont : ∀ (s : Nat → A.α), A.Chain s → fn (A.sup s) = B.sup (fun k => fn (s k))

namespace ContHom

@[ext]
theorem ext {A B : OmegaCPO} {f g : ContHom A B} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact funext h

def id (A : OmegaCPO) : ContHom A A where
  fn x := x
  mono h := h
  cont _ _ := rfl

def comp {A B C : OmegaCPO} (g : ContHom B C) (f : ContHom A B) : ContHom A C where
  fn x := g.fn (f.fn x)
  mono h := g.mono (f.mono h)
  cont s hs := by
    rw [f.cont s hs, g.cont (fun k => f.fn (s k)) (fun k => f.mono (hs k))]

def const (A : OmegaCPO) {B : OmegaCPO} (b : B.α) : ContHom A B where
  fn _ := b
  mono _ := B.le_refl b
  cont _ _ := (B.sup_const b).symm

def bot (A B : OmegaCPO) : ContHom A B := const A B.bot

def sup {A B : OmegaCPO} (fs : Nat → ContHom A B)
    (hfs : ∀ k x, B.le ((fs k).fn x) ((fs (k + 1)).fn x)) : ContHom A B where
  fn x := B.sup (fun k => (fs k).fn x)
  mono hxy := OmegaCPO.sup_le_sup (fun k => hfs k _) (fun k => hfs k _) (fun k => (fs k).mono hxy)
  cont s hs := by
    have h1 : ∀ k, (fs k).fn (A.sup s) = B.sup (fun j => (fs k).fn (s j)) :=
      fun k => (fs k).cont s hs
    have hEq := OmegaCPO.sup_eq_of_eq (fun k => hfs k (A.sup s))
      (fun k => OmegaCPO.sup_le_sup (fun j => (fs k).mono (hs j))
        (fun j => (fs (k + 1)).mono (hs j)) (fun j => hfs k (s j))) h1
    rw [hEq]
    exact OmegaCPO.sup_comm (fun k j => (fs k).fn (s j))
      (fun k j => (fs k).mono (hs j)) (fun j k => hfs k (s j))

end ContHom

/-- Embedding-projection pair `A ◁ B`. -/
structure EP (A B : OmegaCPO) where
  e : ContHom A B
  p : ContHom B A
  pe : ∀ x, p.fn (e.fn x) = x
  ep : ∀ y, B.le (e.fn (p.fn y)) y

def EP.id (A : OmegaCPO) : EP A A where
  e := ContHom.id A
  p := ContHom.id A
  pe _ := rfl
  ep y := A.le_refl y

def EP.comp {A B C : OmegaCPO} (g : EP B C) (f : EP A B) : EP A C where
  e := g.e.comp f.e
  p := f.p.comp g.p
  pe x := by simp [ContHom.comp, g.pe, f.pe]
  ep y := C.le_trans (g.e.mono (f.ep (g.p.fn y))) (g.ep y)

theorem EP.e_strict {A B : OmegaCPO} (ep : EP A B) : ep.e.fn A.bot = B.bot :=
  B.le_antisymm (B.le_trans (ep.e.mono (A.bot_le (ep.p.fn B.bot))) (ep.ep B.bot)) (B.bot_le _)

theorem EP.p_strict {A B : OmegaCPO} (ep : EP A B) : ep.p.fn B.bot = A.bot := by
  rw [← ep.e_strict, ep.pe]

theorem EP.e_reflects_le {A B : OmegaCPO} (ep : EP A B) {x y : A.α}
    (h : B.le (ep.e.fn x) (ep.e.fn y)) : A.le x y := by
  have := ep.p.mono h
  rwa [ep.pe, ep.pe] at this

theorem EP.e_inj {A B : OmegaCPO} (ep : EP A B) {x y : A.α}
    (h : ep.e.fn x = ep.e.fn y) : x = y := by
  have := congrArg ep.p.fn h
  rwa [ep.pe, ep.pe] at this

/-- Trivial one-point ω-CPO. -/
def unitCPO : OmegaCPO where
  α := PUnit
  bot := ()
  le _ _ := True
  sup _ := ()
  le_refl _ := trivial
  le_trans _ _ := trivial
  le_antisymm _ _ := rfl
  bot_le _ := trivial
  le_sup _ _ _ := trivial
  sup_le _ _ _ _ := trivial

def epUnit (A : OmegaCPO) : EP unitCPO A where
  e := ContHom.bot unitCPO A
  p := ContHom.const A ()
  pe _ := rfl
  ep y := A.bot_le y

-- ---- Projective limit `projLimit` ----

structure ProjElem (T : Nat → OmegaCPO) (ep : ∀ n, EP (T n) (T (n + 1))) where
  val : ∀ n, (T n).α
  coh : ∀ n, (ep n).p.fn (val (n + 1)) = val n

@[ext]
theorem ProjElem.ext {T : Nat → OmegaCPO} {ep : ∀ n, EP (T n) (T (n + 1))}
    {x y : ProjElem T ep} (h : ∀ n, x.val n = y.val n) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact funext h

private noncomputable def projLimitSup (T : Nat → OmegaCPO) (ep : ∀ n, EP (T n) (T (n + 1)))
    (s : Nat → ProjElem T ep) : ProjElem T ep := by
  classical
  exact if hc : ∀ k n, (T n).le ((s k).val n) ((s (k + 1)).val n) then
    ⟨fun n => (T n).sup (fun k => (s k).val n), fun n => by
      rw [(ep n).p.cont (fun k => (s k).val (n + 1)) (fun k => hc k (n + 1))]
      exact OmegaCPO.sup_eq_of_eq (fun k => (ep n).p.mono (hc k (n + 1)))
        (fun k => hc k n) (fun k => (s k).coh n)⟩
  else
    ⟨fun n => (T n).bot, fun n => (ep n).p_strict⟩

/-- Projective limit `D_∞` of an EP-tower as an `OmegaCPO`. -/
noncomputable def projLimit (T : Nat → OmegaCPO) (ep : ∀ n, EP (T n) (T (n + 1))) : OmegaCPO where
  α := ProjElem T ep
  bot := ⟨fun n => (T n).bot, fun n => (ep n).p_strict⟩
  le x y := ∀ n, (T n).le (x.val n) (y.val n)
  sup := projLimitSup T ep
  le_refl x n := (T n).le_refl _
  le_trans h1 h2 n := (T n).le_trans (h1 n) (h2 n)
  le_antisymm h1 h2 := ProjElem.ext fun n => (T n).le_antisymm (h1 n) (h2 n)
  bot_le x n := (T n).bot_le _
  le_sup s hs k n := by
    classical
    have hc : ∀ j m, (T m).le ((s j).val m) ((s (j + 1)).val m) := fun j m => hs j m
    simp [projLimitSup, hc]
    exact (T n).le_sup (fun j => (s j).val n) (fun j => hs j n) k
  sup_le s u hs hu n := by
    classical
    have hc : ∀ j m, (T m).le ((s j).val m) ((s (j + 1)).val m) := fun j m => hs j m
    simp [projLimitSup, hc]
    exact (T n).sup_le (fun j => (s j).val n) (u.val n) (fun j => hs j n) (fun j => hu j n)

theorem projLimit_sup_val {T : Nat → OmegaCPO} {ep : ∀ n, EP (T n) (T (n + 1))}
    {s : Nat → (projLimit T ep).α} (hs : (projLimit T ep).Chain s) (n : Nat) :
    ((projLimit T ep).sup s).val n = (T n).sup (fun k => (s k).val n) := by
  classical
  have hc : ∀ j m, (T m).le ((s j).val m) ((s (j + 1)).val m) := fun j m => hs j m
  simp [projLimit, projLimitSup, hc]

/-- Multi-step EP between `T n` and `T m` for `n ≤ m`. -/
def epTo (T : Nat → OmegaCPO) (ep : ∀ n, EP (T n) (T (n + 1))) (n : Nat) :
    ∀ m, n ≤ m → EP (T n) (T m)
  | 0, h => by
    have hn : n = 0 := Nat.eq_zero_of_le_zero h
    subst hn; exact EP.id (T 0)
  | m + 1, h =>
    if heq : n = m + 1 then by subst heq; exact EP.id (T (m + 1))
    else (ep m).comp (epTo T ep n m (by omega))

theorem epTo_refl (T : Nat → OmegaCPO) (ep : ∀ n, EP (T n) (T (n + 1))) (n : Nat) (h : n ≤ n) :
    epTo T ep n n h = EP.id (T n) := by
  cases n <;> simp [epTo]

theorem epTo_step (T : Nat → OmegaCPO) (ep : ∀ n, EP (T n) (T (n + 1))) {n m : Nat}
    (h : n ≤ m) (h' : n ≤ m + 1) :
    epTo T ep n (m + 1) h' = (ep m).comp (epTo T ep n m h) := by
  have hne : n ≠ m + 1 := by omega
  simp [epTo, hne]

theorem epTo_succ_left (T : Nat → OmegaCPO) (ep : ∀ n, EP (T n) (T (n + 1))) {n m : Nat}
    (h : n + 1 ≤ m) :
    (epTo T ep (n + 1) m h).comp (ep n) = epTo T ep n m (Nat.le_of_succ_le h) := by
  induction h with
  | refl =>
    rw [epTo_refl, epTo_step T ep (Nat.le_refl n) _, epTo_refl]
    cases ep n; rfl
  | @step m hm ih =>
    rw [epTo_step T ep hm _, epTo_step T ep (Nat.le_of_succ_le hm) _, ← ih]
    cases ep m; cases epTo T ep (n + 1) m hm; cases ep n; rfl

/-- General transition map `T n → T m` along an EP-tower. -/
def towerMap (T : Nat → OmegaCPO) (ep : ∀ n, EP (T n) (T (n + 1))) (n m : Nat) :
    ContHom (T n) (T m) :=
  if h : n ≤ m then (epTo T ep n m h).e
  else (epTo T ep m n (Nat.le_of_not_le h)).p

theorem towerMap_refl (T : Nat → OmegaCPO) (ep : ∀ n, EP (T n) (T (n + 1))) (n : Nat) :
    towerMap T ep n n = ContHom.id (T n) := by
  simp [towerMap, epTo_refl, EP.id]

theorem towerMap_coh (T : Nat → OmegaCPO) (ep : ∀ n, EP (T n) (T (n + 1))) (n m : Nat)
    (x : (T n).α) :
    (ep m).p.fn ((towerMap T ep n (m + 1)).fn x) = (towerMap T ep n m).fn x := by
  unfold towerMap
  by_cases h1 : n ≤ m
  · have h2 : n ≤ m + 1 := Nat.le_succ_of_le h1
    simp only [h1, h2, ↓reduceDIte]
    rw [epTo_step T ep h1 h2]
    exact (ep m).pe _
  · by_cases h2 : n ≤ m + 1
    · have hnm : n = m + 1 := by omega
      subst hnm
      simp only [h1, h2, ↓reduceDIte]
      rw [epTo_refl, epTo_step T ep (Nat.le_refl m) _, epTo_refl]
      rfl
    · simp only [h1, h2, ↓reduceDIte]
      have h3 : m + 1 ≤ n := by omega
      rw [← epTo_succ_left T ep h3]
      rfl

/-- Canonical EP `T n ◁ projLimit T ep`. -/
def epInf (T : Nat → OmegaCPO) (ep : ∀ n, EP (T n) (T (n + 1))) (n : Nat) :
    EP (T n) (projLimit T ep) where
  e := {
    fn := fun x => ⟨fun m => (towerMap T ep n m).fn x, fun m => towerMap_coh T ep n m x⟩
    mono := fun h m => (towerMap T ep n m).mono h
    cont := fun s hs => by
      apply ProjElem.ext; intro m
      have hch : (projLimit T ep).Chain (fun k =>
          ⟨fun j => (towerMap T ep n j).fn (s k), fun j => towerMap_coh T ep n j (s k)⟩) :=
        fun k j => (towerMap T ep n j).mono (hs k)
      have hsup := projLimit_sup_val (T := T) (ep := ep) hch m
      exact ((towerMap T ep n m).cont s hs).trans hsup.symm
  }
  p := {
    fn := fun x => x.val n
    mono := fun h => h n
    cont := fun s hs => projLimit_sup_val hs n
  }
  pe x := by
    change (towerMap T ep n n).fn x = x
    rw [towerMap_refl]; rfl
  ep y m := by
    change (T m).le ((towerMap T ep n m).fn (y.val n)) (y.val m)
    have hProj : ∀ {a b : Nat} (hab : a ≤ b), (epTo T ep a b hab).p.fn (y.val b) = y.val a := by
      intro a b hab
      induction hab with
      | refl => rw [epTo_refl]; rfl
      | @step k hk ih =>
        rw [epTo_step T ep hk _]
        change (epTo T ep a k hk).p.fn ((ep k).p.fn (y.val (k + 1))) = y.val a
        rw [y.coh k, ih]
    unfold towerMap
    by_cases h : n ≤ m
    · simp only [h, ↓reduceDIte]
      rw [← hProj h]
      exact (epTo T ep n m h).ep (y.val m)
    · simp only [h, ↓reduceDIte]
      rw [hProj (Nat.le_of_not_le h)]
      exact (T m).le_refl _

theorem epInf_comp (T : Nat → OmegaCPO) (ep : ∀ n, EP (T n) (T (n + 1))) (n : Nat) :
    (epInf T ep (n + 1)).comp (ep n) = epInf T ep n := by
  have he : ∀ x, ((epInf T ep (n + 1)).e.fn ((ep n).e.fn x)) = (epInf T ep n).e.fn x := by
    intro x
    apply ProjElem.ext; intro m
    change (towerMap T ep (n + 1) m).fn ((ep n).e.fn x) = (towerMap T ep n m).fn x
    unfold towerMap
    by_cases h1 : n + 1 ≤ m
    · have h2 : n ≤ m := Nat.le_of_succ_le h1
      simp only [h1, h2, ↓reduceDIte]
      rw [← epTo_succ_left T ep h1]
      rfl
    · by_cases h2 : n ≤ m
      · have hnm : n = m := by omega
        subst hnm
        simp only [h1, h2, ↓reduceDIte]
        rw [epTo_refl, epTo_step T ep (Nat.le_refl n) _, epTo_refl]
        exact (ep n).pe x
      · simp only [h1, h2, ↓reduceDIte]
        have h3 : m ≤ n := by omega
        rw [epTo_step T ep h3 (Nat.le_succ_of_le h3)]
        change (epTo T ep m n h3).p.fn ((ep n).p.fn ((ep n).e.fn x)) = (epTo T ep m n h3).p.fn x
        rw [(ep n).pe x]
  have hp : ∀ y, (ep n).p.fn ((epInf T ep (n + 1)).p.fn y) = (epInf T ep n).p.fn y :=
    fun y => y.coh n
  cases hA : epInf T ep n
  cases hB : (epInf T ep (n + 1)).comp (ep n)
  have h1 : ∀ x, ((epInf T ep (n + 1)).comp (ep n)).e.fn x = (epInf T ep n).e.fn x := he
  have h2 : ∀ y, ((epInf T ep (n + 1)).comp (ep n)).p.fn y = (epInf T ep n).p.fn y := hp
  rw [hA, hB] at h1 h2
  congr 1
  · exact ContHom.ext h1
  · exact ContHom.ext h2

theorem epInf_mono (T : Nat → OmegaCPO) (ep : ∀ n, EP (T n) (T (n + 1))) (n : Nat)
    (y : (projLimit T ep).α) :
    (projLimit T ep).le
      ((epInf T ep n).e.fn ((epInf T ep n).p.fn y))
      ((epInf T ep (n + 1)).e.fn ((epInf T ep (n + 1)).p.fn y)) := by
  rw [← epInf_comp T ep n]
  exact (epInf T ep (n + 1)).e.mono ((ep n).ep ((epInf T ep (n + 1)).p.fn y))

theorem epInf_sup_id (T : Nat → OmegaCPO) (ep : ∀ n, EP (T n) (T (n + 1)))
    (y : (projLimit T ep).α) :
    (projLimit T ep).sup (fun n => (epInf T ep n).e.fn ((epInf T ep n).p.fn y)) = y := by
  have hc : (projLimit T ep).Chain (fun n => (epInf T ep n).e.fn ((epInf T ep n).p.fn y)) :=
    fun n => epInf_mono T ep n y
  apply (projLimit T ep).le_antisymm
  · exact (projLimit T ep).sup_le _ y hc (fun n => (epInf T ep n).ep y)
  · intro m
    have hle := (projLimit T ep).le_sup _ hc m m
    have heq : ((epInf T ep m).e.fn ((epInf T ep m).p.fn y)).val m = y.val m :=
      (epInf T ep m).pe (y.val m)
    rwa [heq] at hle

-- ============================================================================
-- Section 2: Domain Functor `F : OmegaCPO → OmegaCPO` (8 grouped constructors)
-- ============================================================================

inductive AtomTag where
  | sort (l : Level)
  | unit (l : Level)
  | empty (l : Level)
  | sEmpty (l : Level)
  | nat
  | sEq
  | zero
  deriving DecidableEq

inductive Tag1 where
  | squash | inl | inr | succ | refl
  deriving DecidableEq

inductive Tag3 where
  | id | supf
  deriving DecidableEq

inductive FamTag where
  | pi | sigma | w | wf (l : Level) | sup
  deriving DecidableEq

/-- One-step coalesced domain functor for all 38 constructors of `K0`. -/
inductive RawF (A : OmegaCPO) : Type where
  | bot
  | atom (t : AtomTag)
  | tag1 (t : Tag1) (a : A.α)
  | sum (a b : A.α)
  | tri (t : Tag3) (a b c : A.α)
  | fam (t : FamTag) (a : A.α) (b : ContHom A A)
  | lam (f : ContHom A A) (hne : f.fn ≠ fun _ => A.bot)
  | pair (a b : A.α) (hne : a ≠ A.bot ∨ b ≠ A.bot)

namespace RawF

noncomputable def mkLam {A : OmegaCPO} (f : ContHom A A) : RawF A := by
  classical
  exact if h : f.fn = fun _ => A.bot then .bot else .lam f h

noncomputable def mkPair {A : OmegaCPO} (a b : A.α) : RawF A := by
  classical
  exact if h : a = A.bot ∧ b = A.bot then .bot else
    .pair a b (by
      by_cases ha : a = A.bot
      · exact Or.inr (fun hb => h ⟨ha, hb⟩)
      · exact Or.inl ha)

def appF {A : OmegaCPO} : RawF A → A.α → A.α
  | .lam f _, x => f.fn x
  | _, _ => A.bot

def fstF {A : OmegaCPO} : RawF A → A.α
  | .pair a _ _ => a
  | _ => A.bot

def sndF {A : OmegaCPO} : RawF A → A.α
  | .pair _ b _ => b
  | _ => A.bot

theorem appF_mkLam {A : OmegaCPO} (f : ContHom A A) (x : A.α) :
    appF (mkLam f) x = f.fn x := by
  classical
  unfold mkLam
  split
  · rename_i h; simp [appF, h]
  · rfl

theorem fstF_mkPair {A : OmegaCPO} (a b : A.α) : fstF (mkPair a b) = a := by
  classical
  unfold mkPair
  split
  · rename_i h; simp [fstF, h.1]
  · rfl

theorem sndF_mkPair {A : OmegaCPO} (a b : A.α) : sndF (mkPair a b) = b := by
  classical
  unfold mkPair
  split
  · rename_i h; simp [sndF, h.2]
  · rfl

theorem mkLam_bot {A : OmegaCPO} : mkLam (ContHom.bot A A) = .bot := by
  classical
  simp [mkLam, ContHom.bot, ContHom.const]

theorem mkPair_bot {A : OmegaCPO} : mkPair A.bot A.bot = .bot := by
  classical
  simp [mkPair]

theorem mkLam_eq_self {A : OmegaCPO} (f : ContHom A A) (hne : f.fn ≠ fun _ => A.bot) :
    mkLam f = .lam f hne := by
  classical
  simp [mkLam, hne]

theorem mkPair_eq_self {A : OmegaCPO} (a b : A.α) (hne : a ≠ A.bot ∨ b ≠ A.bot) :
    mkPair a b = .pair a b hne := by
  classical
  have h : ¬ (a = A.bot ∧ b = A.bot) := fun ⟨ha, hb⟩ => hne.elim (· ha) (· hb)
  simp [mkPair, h]

/-- Information order on `RawF A`. -/
def le {A : OmegaCPO} : RawF A → RawF A → Prop
  | .bot, _ => True
  | .atom t1, .atom t2 => t1 = t2
  | .tag1 t1 a1, .tag1 t2 a2 => t1 = t2 ∧ A.le a1 a2
  | .sum a1 b1, .sum a2 b2 => A.le a1 a2 ∧ A.le b1 b2
  | .tri t1 a1 b1 c1, .tri t2 a2 b2 c2 => t1 = t2 ∧ A.le a1 a2 ∧ A.le b1 b2 ∧ A.le c1 c2
  | .fam t1 a1 b1, .fam t2 a2 b2 => t1 = t2 ∧ A.le a1 a2 ∧ ∀ x, A.le (b1.fn x) (b2.fn x)
  | .lam f1 _, .lam f2 _ => ∀ x, A.le (f1.fn x) (f2.fn x)
  | .pair a1 b1 _, .pair a2 b2 _ => A.le a1 a2 ∧ A.le b1 b2
  | _, _ => False

theorem le_refl {A : OmegaCPO} (x : RawF A) : le x x := by
  cases x <;> simp [le, A.le_refl]

theorem le_trans {A : OmegaCPO} {x y z : RawF A} (h1 : le x y) (h2 : le y z) : le x z := by
  cases x <;> cases y <;> cases z <;> simp only [le] at h1 h2 ⊢
  all_goals first
    | trivial
    | exact False.elim h1
    | exact False.elim h2
    | exact h1.trans h2
    | exact ⟨h1.1.trans h2.1, A.le_trans h1.2 h2.2⟩
    | exact ⟨A.le_trans h1.1 h2.1, A.le_trans h1.2 h2.2⟩
    | exact ⟨h1.1.trans h2.1, A.le_trans h1.2.1 h2.2.1, A.le_trans h1.2.2.1 h2.2.2.1, A.le_trans h1.2.2.2 h2.2.2.2⟩
    | exact ⟨h1.1.trans h2.1, A.le_trans h1.2.1 h2.2.1, fun w => A.le_trans (h1.2.2 w) (h2.2.2 w)⟩
    | exact fun w => A.le_trans (h1 w) (h2 w)

theorem le_antisymm {A : OmegaCPO} {x y : RawF A} (h1 : le x y) (h2 : le y x) : x = y := by
  cases x <;> cases y <;> simp only [le] at h1 h2
  all_goals first
    | rfl
    | exact False.elim h1
    | exact False.elim h2
    | (subst h1; rfl)
    | (obtain ⟨rfl, h1⟩ := h1; obtain ⟨_, h2⟩ := h2; rw [A.le_antisymm h1 h2])
    | (rw [A.le_antisymm h1.1 h2.1, A.le_antisymm h1.2 h2.2])
    | (obtain ⟨rfl, ha1, hb1, hc1⟩ := h1; obtain ⟨_, ha2, hb2, hc2⟩ := h2
       rw [A.le_antisymm ha1 ha2, A.le_antisymm hb1 hb2, A.le_antisymm hc1 hc2])
    | (obtain ⟨rfl, ha1, hb1⟩ := h1; obtain ⟨_, ha2, hb2⟩ := h2
       rw [A.le_antisymm ha1 ha2, ContHom.ext (fun w => A.le_antisymm (hb1 w) (hb2 w))])
    | (have ha := A.le_antisymm h1.1 h2.1; have hb := A.le_antisymm h1.2 h2.2; subst ha; subst hb; rfl)
    | (have hf : _ = _ := ContHom.ext (fun w => A.le_antisymm (h1 w) (h2 w)); subst hf; rfl)

theorem le_mkLam {A : OmegaCPO} {f g : ContHom A A}
    (h : ∀ x, A.le (f.fn x) (g.fn x)) : le (mkLam f) (mkLam g) := by
  classical
  unfold mkLam
  split
  · trivial
  · rename_i hnf
    split
    · rename_i hg
      exfalso; apply hnf; funext x
      have hx := h x; rw [hg] at hx
      exact A.le_antisymm hx (A.bot_le _)
    · exact h

theorem le_mkPair {A : OmegaCPO} {a1 b1 a2 b2 : A.α}
    (ha : A.le a1 a2) (hb : A.le b1 b2) : le (mkPair a1 b1) (mkPair a2 b2) := by
  classical
  unfold mkPair
  split
  · trivial
  · rename_i h1
    split
    · rename_i h2
      exfalso; apply h1
      exact ⟨A.le_antisymm (h2.1 ▸ ha) (A.bot_le _), A.le_antisymm (h2.2 ▸ hb) (A.bot_le _)⟩
    · exact ⟨ha, hb⟩

-- Projection helpers for computing chain suprema on `RawF A`
private def projTag1 {A : OmegaCPO} : RawF A → A.α | .tag1 _ a => a | _ => A.bot
private def projSumL {A : OmegaCPO} : RawF A → A.α | .sum a _ => a | _ => A.bot
private def projSumR {A : OmegaCPO} : RawF A → A.α | .sum _ b => b | _ => A.bot
private def projTri1 {A : OmegaCPO} : RawF A → A.α | .tri _ a _ _ => a | _ => A.bot
private def projTri2 {A : OmegaCPO} : RawF A → A.α | .tri _ _ b _ => b | _ => A.bot
private def projTri3 {A : OmegaCPO} : RawF A → A.α | .tri _ _ _ c => c | _ => A.bot
private def projFamA {A : OmegaCPO} : RawF A → A.α | .fam _ a _ => a | _ => A.bot
private def projFamB {A : OmegaCPO} : RawF A → ContHom A A
  | .fam _ _ b => b
  | _ => ContHom.bot A A
private def projLamF {A : OmegaCPO} : RawF A → ContHom A A
  | .lam f _ => f
  | _ => ContHom.bot A A

private theorem projTag1_mono {A : OmegaCPO} {x y : RawF A} (h : le x y) :
    A.le (projTag1 x) (projTag1 y) := by
  cases x <;> cases y <;> simp only [le, projTag1] at h ⊢ <;> first | exact A.bot_le _ | exact False.elim h | exact h.2

private theorem projSumL_mono {A : OmegaCPO} {x y : RawF A} (h : le x y) :
    A.le (projSumL x) (projSumL y) := by
  cases x <;> cases y <;> simp only [le, projSumL] at h ⊢ <;> first | exact A.bot_le _ | exact False.elim h | exact h.1

private theorem projSumR_mono {A : OmegaCPO} {x y : RawF A} (h : le x y) :
    A.le (projSumR x) (projSumR y) := by
  cases x <;> cases y <;> simp only [le, projSumR] at h ⊢ <;> first | exact A.bot_le _ | exact False.elim h | exact h.2

private theorem projTri1_mono {A : OmegaCPO} {x y : RawF A} (h : le x y) :
    A.le (projTri1 x) (projTri1 y) := by
  cases x <;> cases y <;> simp only [le, projTri1] at h ⊢ <;> first | exact A.bot_le _ | exact False.elim h | exact h.2.1

private theorem projTri2_mono {A : OmegaCPO} {x y : RawF A} (h : le x y) :
    A.le (projTri2 x) (projTri2 y) := by
  cases x <;> cases y <;> simp only [le, projTri2] at h ⊢ <;> first | exact A.bot_le _ | exact False.elim h | exact h.2.2.1

private theorem projTri3_mono {A : OmegaCPO} {x y : RawF A} (h : le x y) :
    A.le (projTri3 x) (projTri3 y) := by
  cases x <;> cases y <;> simp only [le, projTri3] at h ⊢ <;> first | exact A.bot_le _ | exact False.elim h | exact h.2.2.2

private theorem projFamA_mono {A : OmegaCPO} {x y : RawF A} (h : le x y) :
    A.le (projFamA x) (projFamA y) := by
  cases x <;> cases y <;> simp only [le, projFamA] at h ⊢ <;> first | exact A.bot_le _ | exact False.elim h | exact h.2.1

private theorem projFamB_mono {A : OmegaCPO} {x y : RawF A} (h : le x y) (w : A.α) :
    A.le ((projFamB x).fn w) ((projFamB y).fn w) := by
  cases x <;> cases y <;> simp only [le, projFamB, ContHom.bot, ContHom.const] at h ⊢ <;>
    first | exact A.bot_le _ | exact False.elim h | exact h.2.2 w

private theorem projLamF_mono {A : OmegaCPO} {x y : RawF A} (h : le x y) (w : A.α) :
    A.le ((projLamF x).fn w) ((projLamF y).fn w) := by
  cases x <;> cases y <;> simp only [le, projLamF, ContHom.bot, ContHom.const] at h ⊢ <;>
    first | exact A.bot_le _ | exact False.elim h | exact h w

private theorem fstF_mono {A : OmegaCPO} {x y : RawF A} (h : le x y) :
    A.le (fstF x) (fstF y) := by
  cases x <;> cases y <;> simp only [le, fstF] at h ⊢ <;> first | exact A.bot_le _ | exact False.elim h | exact h.1

private theorem sndF_mono {A : OmegaCPO} {x y : RawF A} (h : le x y) :
    A.le (sndF x) (sndF y) := by
  cases x <;> cases y <;> simp only [le, sndF] at h ⊢ <;> first | exact A.bot_le _ | exact False.elim h | exact h.2

/-- Least upper bound of a chain in `RawF A`. -/
noncomputable def sup {A : OmegaCPO} (s : Nat → RawF A) : RawF A := by
  classical
  exact if hch : ∀ k, le (s k) (s (k + 1)) then
    if hne : ∃ k, s k ≠ .bot then
      match s (Classical.choose hne) with
      | .bot => .bot
      | .atom t => .atom t
      | .tag1 t _ => .tag1 t (A.sup (fun k => projTag1 (s k)))
      | .sum _ _ => .sum (A.sup (fun k => projSumL (s k))) (A.sup (fun k => projSumR (s k)))
      | .tri t _ _ _ => .tri t (A.sup (fun k => projTri1 (s k)))
          (A.sup (fun k => projTri2 (s k))) (A.sup (fun k => projTri3 (s k)))
      | .fam t _ _ => .fam t (A.sup (fun k => projFamA (s k)))
          (ContHom.sup (fun k => projFamB (s k)) (fun k w => projFamB_mono (hch k) w))
      | .lam _ _ => mkLam (ContHom.sup (fun k => projLamF (s k)) (fun k w => projLamF_mono (hch k) w))
      | .pair _ _ _ => mkPair (A.sup (fun k => fstF (s k))) (A.sup (fun k => sndF (s k)))
    else .bot
  else .bot

private theorem chain_le_of_le {A : OmegaCPO} {s : Nat → RawF A}
    (hs : ∀ k, le (s k) (s (k + 1))) {i j : Nat} (hij : i ≤ j) : le (s i) (s j) := by
  induction hij with
  | refl => exact le_refl _
  | @step m _ ih => exact le_trans ih (hs m)

private theorem chain_compat {A : OmegaCPO} {s : Nat → RawF A}
    (hs : ∀ k, le (s k) (s (k + 1))) (i j : Nat) : le (s i) (s j) ∨ le (s j) (s i) := by
  by_cases h : i ≤ j
  · exact Or.inl (chain_le_of_le hs h)
  · exact Or.inr (chain_le_of_le hs (by omega))

theorem le_sup {A : OmegaCPO} (s : Nat → RawF A) (hs : ∀ k, le (s k) (s (k + 1))) (k : Nat) :
    le (s k) (sup s) := by
  classical
  unfold sup
  rw [dite_eq_left hs]
  by_cases hne : ∃ j, s j ≠ .bot
  · rw [dite_eq_left hne]
    let k0 := Classical.choose hne
    have hk0 : s k0 ≠ .bot := Classical.choose_spec hne
    have hcomp := chain_compat hs k k0
    change le (s k) (match s k0 with
      | .bot => .bot
      | .atom t => .atom t
      | .tag1 t _ => .tag1 t (A.sup (fun k => projTag1 (s k)))
      | .sum _ _ => .sum (A.sup (fun k => projSumL (s k))) (A.sup (fun k => projSumR (s k)))
      | .tri t _ _ _ => .tri t (A.sup (fun k => projTri1 (s k)))
          (A.sup (fun k => projTri2 (s k))) (A.sup (fun k => projTri3 (s k)))
      | .fam t _ _ => .fam t (A.sup (fun k => projFamA (s k)))
          (ContHom.sup (fun k => projFamB (s k)) (fun k w => projFamB_mono (hs k) w))
      | .lam _ _ => mkLam (ContHom.sup (fun k => projLamF (s k)) (fun k w => projLamF_mono (hs k) w))
      | .pair _ _ _ => mkPair (A.sup (fun k => fstF (s k))) (A.sup (fun k => sndF (s k))))
    cases hsk0 : s k0 with
    | bot => exact absurd hsk0 hk0
    | atom t =>
      cases hsk : s k with
      | bot => trivial
      | atom t' => rw [hsk, hsk0] at hcomp; rcases hcomp with h | h <;> simp [le] at h ⊢ <;> first | exact h | exact h.symm
      | _ => rw [hsk, hsk0] at hcomp; rcases hcomp with h | h <;> simp [le] at h
    | tag1 t a0 =>
      cases hsk : s k with
      | bot => trivial
      | tag1 t' a =>
        rw [hsk, hsk0] at hcomp
        have ht : t' = t := by rcases hcomp with h | h <;> simp [le] at h <;> exact h.1.symm ▸ rfl
        exact ⟨ht, by
          have hle := A.le_sup (fun j => projTag1 (s j)) (fun j => projTag1_mono (hs j)) k
          simpa [projTag1, hsk] using hle⟩
      | _ => rw [hsk, hsk0] at hcomp; rcases hcomp with h | h <;> simp [le] at h
    | sum a0 b0 =>
      cases hsk : s k with
      | bot => trivial
      | sum a b =>
        exact ⟨by simpa [projSumL, hsk] using A.le_sup (fun j => projSumL (s j)) (fun j => projSumL_mono (hs j)) k,
               by simpa [projSumR, hsk] using A.le_sup (fun j => projSumR (s j)) (fun j => projSumR_mono (hs j)) k⟩
      | _ => rw [hsk, hsk0] at hcomp; rcases hcomp with h | h <;> simp [le] at h
    | tri t a0 b0 c0 =>
      cases hsk : s k with
      | bot => trivial
      | tri t' a b c =>
        rw [hsk, hsk0] at hcomp
        have ht : t' = t := by rcases hcomp with h | h <;> simp [le] at h <;> exact h.1.symm ▸ rfl
        exact ⟨ht,
          by simpa [projTri1, hsk] using A.le_sup (fun j => projTri1 (s j)) (fun j => projTri1_mono (hs j)) k,
          by simpa [projTri2, hsk] using A.le_sup (fun j => projTri2 (s j)) (fun j => projTri2_mono (hs j)) k,
          by simpa [projTri3, hsk] using A.le_sup (fun j => projTri3 (s j)) (fun j => projTri3_mono (hs j)) k⟩
      | _ => rw [hsk, hsk0] at hcomp; rcases hcomp with h | h <;> simp [le] at h
    | fam t a0 b0 =>
      cases hsk : s k with
      | bot => trivial
      | fam t' a b =>
        rw [hsk, hsk0] at hcomp
        have ht : t' = t := by rcases hcomp with h | h <;> simp [le] at h <;> exact h.1.symm ▸ rfl
        exact ⟨ht,
          by simpa [projFamA, hsk] using A.le_sup (fun j => projFamA (s j)) (fun j => projFamA_mono (hs j)) k,
          fun w => by
            simpa [projFamB, ContHom.sup, hsk] using
              A.le_sup (fun j => (projFamB (s j)).fn w) (fun j => projFamB_mono (hs j) w) k⟩
      | _ => rw [hsk, hsk0] at hcomp; rcases hcomp with h | h <;> simp [le] at h
    | lam f0 hne0 =>
      cases hsk : s k with
      | bot => trivial
      | lam f hnef =>
        rw [← mkLam_eq_self f hnef]
        apply le_mkLam
        intro w
        simpa [projLamF, ContHom.sup, hsk] using
          A.le_sup (fun j => (projLamF (s j)).fn w) (fun j => projLamF_mono (hs j) w) k
      | _ => rw [hsk, hsk0] at hcomp; rcases hcomp with h | h <;> simp [le] at h
    | pair a0 b0 hne0 =>
      cases hsk : s k with
      | bot => trivial
      | pair a b hnep =>
        rw [← mkPair_eq_self a b hnep]
        exact le_mkPair
          (by simpa [fstF, hsk] using A.le_sup (fun j => fstF (s j)) (fun j => fstF_mono (hs j)) k)
          (by simpa [sndF, hsk] using A.le_sup (fun j => sndF (s j)) (fun j => sndF_mono (hs j)) k)
      | _ => rw [hsk, hsk0] at hcomp; rcases hcomp with h | h <;> simp [le] at h
  · rw [dite_eq_right hne]
    have hbot : s k = .bot := Classical.byContradiction fun h => hne ⟨k, h⟩
    rw [hbot]; trivial

theorem sup_le {A : OmegaCPO} (s : Nat → RawF A) (u : RawF A)
    (hs : ∀ k, le (s k) (s (k + 1))) (hu : ∀ k, le (s k) u) : le (sup s) u := by
  classical
  unfold sup
  rw [dite_eq_left hs]
  by_cases hne : ∃ j, s j ≠ .bot
  · rw [dite_eq_left hne]
    let k0 := Classical.choose hne
    have hk0 : s k0 ≠ .bot := Classical.choose_spec hne
    have huk0 := hu k0
    change le (match s k0 with
      | .bot => .bot
      | .atom t => .atom t
      | .tag1 t _ => .tag1 t (A.sup (fun k => projTag1 (s k)))
      | .sum _ _ => .sum (A.sup (fun k => projSumL (s k))) (A.sup (fun k => projSumR (s k)))
      | .tri t _ _ _ => .tri t (A.sup (fun k => projTri1 (s k)))
          (A.sup (fun k => projTri2 (s k))) (A.sup (fun k => projTri3 (s k)))
      | .fam t _ _ => .fam t (A.sup (fun k => projFamA (s k)))
          (ContHom.sup (fun k => projFamB (s k)) (fun k w => projFamB_mono (hs k) w))
      | .lam _ _ => mkLam (ContHom.sup (fun k => projLamF (s k)) (fun k w => projLamF_mono (hs k) w))
      | .pair _ _ _ => mkPair (A.sup (fun k => fstF (s k))) (A.sup (fun k => sndF (s k)))) u
    cases hsk0 : s k0 with
    | bot => exact absurd hsk0 hk0
    | atom t =>
      rw [hsk0] at huk0; exact huk0
    | tag1 t a0 =>
      rw [hsk0] at huk0
      cases u with
      | tag1 tu au =>
        exact ⟨huk0.1, A.sup_le _ au (fun j => projTag1_mono (hs j)) fun j => by
          simpa [projTag1] using projTag1_mono (hu j)⟩
      | _ => exact False.elim huk0
    | sum a0 b0 =>
      rw [hsk0] at huk0
      cases u with
      | sum au bu =>
        exact ⟨A.sup_le _ au (fun j => projSumL_mono (hs j)) fun j => by simpa [projSumL] using projSumL_mono (hu j),
               A.sup_le _ bu (fun j => projSumR_mono (hs j)) fun j => by simpa [projSumR] using projSumR_mono (hu j)⟩
      | _ => exact False.elim huk0
    | tri t a0 b0 c0 =>
      rw [hsk0] at huk0
      cases u with
      | tri tu au bu cu =>
        exact ⟨huk0.1,
          A.sup_le _ au (fun j => projTri1_mono (hs j)) fun j => by simpa [projTri1] using projTri1_mono (hu j),
          A.sup_le _ bu (fun j => projTri2_mono (hs j)) fun j => by simpa [projTri2] using projTri2_mono (hu j),
          A.sup_le _ cu (fun j => projTri3_mono (hs j)) fun j => by simpa [projTri3] using projTri3_mono (hu j)⟩
      | _ => exact False.elim huk0
    | fam t a0 b0 =>
      rw [hsk0] at huk0
      cases u with
      | fam tu au bu =>
        exact ⟨huk0.1,
          A.sup_le _ au (fun j => projFamA_mono (hs j)) fun j => by simpa [projFamA] using projFamA_mono (hu j),
          fun w => A.sup_le _ (bu.fn w) (fun j => projFamB_mono (hs j) w) fun j => by
            simpa [projFamB] using projFamB_mono (hu j) w⟩
      | _ => exact False.elim huk0
    | lam f0 hne0 =>
      rw [hsk0] at huk0
      cases u with
      | lam fu hneu =>
        rw [← mkLam_eq_self fu hneu]
        apply le_mkLam
        intro w
        exact A.sup_le _ (fu.fn w) (fun j => projLamF_mono (hs j) w) fun j => by
          simpa [projLamF] using projLamF_mono (hu j) w
      | _ => exact False.elim huk0
    | pair a0 b0 hne0 =>
      rw [hsk0] at huk0
      cases u with
      | pair au bu hneu =>
        rw [← mkPair_eq_self au bu hneu]
        exact le_mkPair
          (A.sup_le _ au (fun j => fstF_mono (hs j)) fun j => by simpa [fstF] using fstF_mono (hu j))
          (A.sup_le _ bu (fun j => sndF_mono (hs j)) fun j => by simpa [sndF] using sndF_mono (hu j))
      | _ => exact False.elim huk0
  · rw [dite_eq_right hne]; trivial

end RawF

/-- The endofunctor `F : OmegaCPO → OmegaCPO` for `K0`. -/
noncomputable def F (A : OmegaCPO) : OmegaCPO where
  α := RawF A
  bot := .bot
  le := RawF.le
  sup := RawF.sup
  le_refl := RawF.le_refl
  le_trans := RawF.le_trans
  le_antisymm := RawF.le_antisymm
  bot_le _ := trivial
  le_sup := RawF.le_sup
  sup_le := RawF.sup_le

-- Helper: action of a pair of continuous maps `(f : A → B, g : B → A)` on `RawF A → RawF B`
noncomputable def mapRawF {A B : OmegaCPO} (f : ContHom A B) (g : ContHom B A) : RawF A → RawF B
  | .bot => .bot
  | .atom t => .atom t
  | .tag1 t a => .tag1 t (f.fn a)
  | .sum a b => .sum (f.fn a) (f.fn b)
  | .tri t a b c => .tri t (f.fn a) (f.fn b) (f.fn c)
  | .fam t a b => .fam t (f.fn a) ((f.comp b).comp g)
  | .lam h _ => RawF.mkLam ((f.comp h).comp g)
  | .pair a b _ => RawF.mkPair (f.fn a) (f.fn b)

theorem mapRawF_mkLam {A B : OmegaCPO} (f : ContHom A B) (g : ContHom B A) (h : ContHom A A)
    (hf : f.fn A.bot = B.bot) :
    mapRawF f g (RawF.mkLam h) = RawF.mkLam ((f.comp h).comp g) := by
  classical
  unfold RawF.mkLam
  split
  · rename_i hbot
    have hbot' : ((f.comp h).comp g).fn = fun _ => B.bot := by
      funext x; simp [ContHom.comp, hbot, hf]
    simp [mapRawF, hbot']
  · rfl

theorem mapRawF_mkPair {A B : OmegaCPO} (f : ContHom A B) (g : ContHom B A) (a b : A.α)
    (hf : f.fn A.bot = B.bot) :
    mapRawF f g (RawF.mkPair a b) = RawF.mkPair (f.fn a) (f.fn b) := by
  classical
  unfold RawF.mkPair
  split
  · rename_i hbot
    simp [mapRawF, hbot.1, hbot.2, hf]
  · rfl

theorem mapRawF_mono {A B : OmegaCPO} (f : ContHom A B) (g : ContHom B A)
    {x y : RawF A} (h : RawF.le x y) : RawF.le (mapRawF f g x) (mapRawF f g y) := by
  cases x <;> cases y <;> simp only [RawF.le, mapRawF] at h ⊢
  all_goals first
    | trivial
    | exact False.elim h
    | exact h
    | exact ⟨h.1, f.mono h.2⟩
    | exact ⟨f.mono h.1, f.mono h.2⟩
    | exact ⟨h.1, f.mono h.2.1, f.mono h.2.2.1, f.mono h.2.2.2⟩
    | exact ⟨h.1, f.mono h.2.1, fun w => f.mono (h.2.2 (g.fn w))⟩
    | exact RawF.le_mkLam (fun w => f.mono (h (g.fn w)))
    | exact RawF.le_mkPair (f.mono h.1) (f.mono h.2)

theorem mapRawF_cont {A B : OmegaCPO} (f : ContHom A B) (g : ContHom B A)
    (hf : f.fn A.bot = B.bot) (s : Nat → RawF A) (hs : (F A).Chain s) :
    mapRawF f g ((F A).sup s) = (F B).sup (fun k => mapRawF f g (s k)) := by
  have hsB : (F B).Chain (fun k => mapRawF f g (s k)) := fun k => mapRawF_mono f g (hs k)
  apply (F B).le_antisymm
  · -- Show `mapRawF f g (sup s) ≤ sup (mapRawF f g ∘ s)`
    classical
    change RawF.le (mapRawF f g (RawF.sup s)) (RawF.sup (fun k => mapRawF f g (s k)))
    have hsup_ge : ∀ k, RawF.le (mapRawF f g (s k)) (RawF.sup (fun j => mapRawF f g (s j))) :=
      fun k => RawF.le_sup (fun j => mapRawF f g (s j)) hsB k
    conv => lhs; arg 3; unfold RawF.sup
    have hs' : ∀ k, (s k).le (s (k + 1)) := hs
    rw [dite_eq_left hs']
    by_cases hne : ∃ j, s j ≠ .bot
    · rw [dite_eq_left hne]
      let k0 := Classical.choose hne
      have hk0 : s k0 ≠ .bot := Classical.choose_spec hne
      change RawF.le (mapRawF f g (match s k0 with
        | .bot => .bot
        | .atom t => .atom t
        | .tag1 t _ => .tag1 t (A.sup (fun k => RawF.projTag1 (s k)))
        | .sum _ _ => .sum (A.sup (fun k => RawF.projSumL (s k))) (A.sup (fun k => RawF.projSumR (s k)))
        | .tri t _ _ _ => .tri t (A.sup (fun k => RawF.projTri1 (s k)))
            (A.sup (fun k => RawF.projTri2 (s k))) (A.sup (fun k => RawF.projTri3 (s k)))
        | .fam t _ _ => .fam t (A.sup (fun k => RawF.projFamA (s k)))
            (ContHom.sup (fun k => RawF.projFamB (s k)) (fun k w => RawF.projFamB_mono (hs k) w))
        | .lam _ _ => RawF.mkLam (ContHom.sup (fun k => RawF.projLamF (s k)) (fun k w => RawF.projLamF_mono (hs k) w))
        | .pair _ _ _ => RawF.mkPair (A.sup (fun k => RawF.fstF (s k))) (A.sup (fun k => RawF.sndF (s k))))) _
      cases hsk0 : s k0 with
      | bot => exact absurd hsk0 hk0
      | atom t =>
        have h := hsup_ge k0; rw [hsk0] at h; exact h
      | tag1 t a0 =>
        have h := hsup_ge k0; rw [hsk0] at h
        cases hU : RawF.sup (fun j => mapRawF f g (s j)) with
        | tag1 tu au =>
          rw [hU] at h
          refine ⟨h.1, ?_⟩
          rw [f.cont _ (fun j => RawF.projTag1_mono (hs j))]
          apply B.sup_le _ au (fun j => f.mono (RawF.projTag1_mono (hs j)))
          intro j
          have hj := hsup_ge j; rw [hU] at hj
          cases hsj : s j with
          | bot => simp [RawF.projTag1, hf, B.bot_le]
          | tag1 _ _ => rw [hsj] at hj; simpa [RawF.projTag1, mapRawF, RawF.le] using hj.2
          | _ => have hc := RawF.chain_compat hs j k0; rw [hsj, hsk0] at hc; rcases hc with h | h <;> simp [RawF.le] at h
        | _ => rw [hU] at h; exact False.elim h
      | sum a0 b0 =>
        have h := hsup_ge k0; rw [hsk0] at h
        cases hU : RawF.sup (fun j => mapRawF f g (s j)) with
        | sum au bu =>
          rw [hU] at h
          refine ⟨?_, ?_⟩
          · rw [f.cont _ (fun j => RawF.projSumL_mono (hs j))]
            apply B.sup_le _ au (fun j => f.mono (RawF.projSumL_mono (hs j)))
            intro j
            have hj := hsup_ge j; rw [hU] at hj
            cases hsj : s j with
            | bot => simp [RawF.projSumL, hf, B.bot_le]
            | sum _ _ => rw [hsj] at hj; simpa [RawF.projSumL, mapRawF, RawF.le] using hj.1
            | _ => have hc := RawF.chain_compat hs j k0; rw [hsj, hsk0] at hc; rcases hc with h | h <;> simp [RawF.le] at h
          · rw [f.cont _ (fun j => RawF.projSumR_mono (hs j))]
            apply B.sup_le _ bu (fun j => f.mono (RawF.projSumR_mono (hs j)))
            intro j
            have hj := hsup_ge j; rw [hU] at hj
            cases hsj : s j with
            | bot => simp [RawF.projSumR, hf, B.bot_le]
            | sum _ _ => rw [hsj] at hj; simpa [RawF.projSumR, mapRawF, RawF.le] using hj.2
            | _ => have hc := RawF.chain_compat hs j k0; rw [hsj, hsk0] at hc; rcases hc with h | h <;> simp [RawF.le] at h
        | _ => rw [hU] at h; exact False.elim h
      | tri t a0 b0 c0 =>
        have h := hsup_ge k0; rw [hsk0] at h
        cases hU : RawF.sup (fun j => mapRawF f g (s j)) with
        | tri tu au bu cu =>
          rw [hU] at h
          refine ⟨h.1, ?_, ?_, ?_⟩
          · rw [f.cont _ (fun j => RawF.projTri1_mono (hs j))]
            apply B.sup_le _ au (fun j => f.mono (RawF.projTri1_mono (hs j)))
            intro j
            have hj := hsup_ge j; rw [hU] at hj
            cases hsj : s j with
            | bot => simp [RawF.projTri1, hf, B.bot_le]
            | tri _ _ _ _ => rw [hsj] at hj; simpa [RawF.projTri1, mapRawF, RawF.le] using hj.2.1
            | _ => have hc := RawF.chain_compat hs j k0; rw [hsj, hsk0] at hc; rcases hc with h | h <;> simp [RawF.le] at h
          · rw [f.cont _ (fun j => RawF.projTri2_mono (hs j))]
            apply B.sup_le _ bu (fun j => f.mono (RawF.projTri2_mono (hs j)))
            intro j
            have hj := hsup_ge j; rw [hU] at hj
            cases hsj : s j with
            | bot => simp [RawF.projTri2, hf, B.bot_le]
            | tri _ _ _ _ => rw [hsj] at hj; simpa [RawF.projTri2, mapRawF, RawF.le] using hj.2.2.1
            | _ => have hc := RawF.chain_compat hs j k0; rw [hsj, hsk0] at hc; rcases hc with h | h <;> simp [RawF.le] at h
          · rw [f.cont _ (fun j => RawF.projTri3_mono (hs j))]
            apply B.sup_le _ cu (fun j => f.mono (RawF.projTri3_mono (hs j)))
            intro j
            have hj := hsup_ge j; rw [hU] at hj
            cases hsj : s j with
            | bot => simp [RawF.projTri3, hf, B.bot_le]
            | tri _ _ _ _ => rw [hsj] at hj; simpa [RawF.projTri3, mapRawF, RawF.le] using hj.2.2.2
            | _ => have hc := RawF.chain_compat hs j k0; rw [hsj, hsk0] at hc; rcases hc with h | h <;> simp [RawF.le] at h
        | _ => rw [hU] at h; exact False.elim h
      | fam t a0 b0 =>
        have h := hsup_ge k0; rw [hsk0] at h
        cases hU : RawF.sup (fun j => mapRawF f g (s j)) with
        | fam tu au bu =>
          rw [hU] at h
          refine ⟨h.1, ?_, ?_⟩
          · rw [f.cont _ (fun j => RawF.projFamA_mono (hs j))]
            apply B.sup_le _ au (fun j => f.mono (RawF.projFamA_mono (hs j)))
            intro j
            have hj := hsup_ge j; rw [hU] at hj
            cases hsj : s j with
            | bot => simp [RawF.projFamA, hf, B.bot_le]
            | fam _ _ _ => rw [hsj] at hj; simpa [RawF.projFamA, mapRawF, RawF.le] using hj.2.1
            | _ => have hc := RawF.chain_compat hs j k0; rw [hsj, hsk0] at hc; rcases hc with h | h <;> simp [RawF.le] at h
          · intro w
            simp only [ContHom.comp, ContHom.sup]
            rw [f.cont _ (fun j => RawF.projFamB_mono (hs j) (g.fn w))]
            apply B.sup_le _ (bu.fn w) (fun j => f.mono (RawF.projFamB_mono (hs j) (g.fn w)))
            intro j
            have hj := hsup_ge j; rw [hU] at hj
            cases hsj : s j with
            | bot => simp [RawF.projFamB, ContHom.bot, ContHom.const, hf, B.bot_le]
            | fam _ _ _ => rw [hsj] at hj; simpa [RawF.projFamB, mapRawF, ContHom.comp, RawF.le] using hj.2.2 w
            | _ => have hc := RawF.chain_compat hs j k0; rw [hsj, hsk0] at hc; rcases hc with h | h <;> simp [RawF.le] at h
        | _ => rw [hU] at h; exact False.elim h
      | lam f0 hne0 =>
        rw [mapRawF_mkLam f g _ hf]
        let Fsup : ContHom B B := (f.comp (ContHom.sup (fun k => RawF.projLamF (s k))
            (fun k w => RawF.projLamF_mono (hs k) w))).comp g
        change RawF.le (RawF.mkLam Fsup) _
        by_cases hFbot : Fsup.fn = fun _ => B.bot
        · simp [RawF.mkLam, hFbot, RawF.le]
        · have hex : ∃ j, mapRawF f g (s j) ≠ .bot :=
            Classical.byContradiction fun hall => by
              have hall' : ∀ j, mapRawF f g (s j) = .bot := fun j =>
                Classical.byContradiction fun h => hall ⟨j, h⟩
              apply hFbot; funext w
              change f.fn (A.sup (fun j => (RawF.projLamF (s j)).fn (g.fn w))) = B.bot
              rw [f.cont _ (fun j => RawF.projLamF_mono (hs j) (g.fn w))]
              apply B.le_antisymm _ (B.bot_le _)
              apply B.sup_le _ B.bot (fun j => f.mono (RawF.projLamF_mono (hs j) (g.fn w)))
              intro j
              have hj := hall' j
              cases hsj : s j with
              | bot => simp [RawF.projLamF, ContHom.bot, ContHom.const, hf, B.le_refl]
              | lam fj _ =>
                rw [hsj] at hj
                simp only [mapRawF, RawF.mkLam] at hj
                split at hj
                · rename_i hfb; simp [RawF.projLamF, ContHom.comp] at hfb ⊢; rw [congrFun hfb w]; exact B.le_refl _
                · exact absurd hj (by intro hc; cases hc)
              | _ =>
                have hc := RawF.chain_compat hs j k0; rw [hsj, hsk0] at hc
                rcases hc with h | h <;> simp [RawF.le] at h
          obtain ⟨j1, hj1⟩ := hex
          have h1 := hsup_ge j1
          cases hsj1 : s j1 with
          | bot => rw [hsj1] at hj1; exact absurd rfl hj1
          | lam fj1 _ =>
            rw [hsj1] at hj1 h1
            have hne1 : ((f.comp fj1).comp g).fn ≠ fun _ => B.bot := by
              intro hb; simp [mapRawF, RawF.mkLam, hb] at hj1
            rw [mapRawF, RawF.mkLam_eq_self _ hne1] at h1
            cases hU : RawF.sup (fun j => mapRawF f g (s j)) with
            | lam fu hneu =>
              rw [← RawF.mkLam_eq_self fu hneu]
              apply RawF.le_mkLam
              intro w
              change B.le (f.fn (A.sup (fun j => (RawF.projLamF (s j)).fn (g.fn w)))) (fu.fn w)
              rw [f.cont _ (fun j => RawF.projLamF_mono (hs j) (g.fn w))]
              apply B.sup_le _ (fu.fn w) (fun j => f.mono (RawF.projLamF_mono (hs j) (g.fn w)))
              intro j
              have hj := hsup_ge j; rw [hU] at hj
              cases hsj : s j with
              | bot => simp [RawF.projLamF, ContHom.bot, ContHom.const, hf, B.bot_le]
              | lam fj _ =>
                rw [hsj] at hj
                simp only [mapRawF, RawF.mkLam] at hj
                split at hj
                · rename_i hfb; simp [RawF.projLamF, ContHom.comp] at hfb ⊢; rw [congrFun hfb w]; exact B.bot_le _
                · exact hj w
              | _ =>
                have hc := RawF.chain_compat hs j k0; rw [hsj, hsk0] at hc
                rcases hc with h | h <;> simp [RawF.le] at h
            | _ => rw [hU] at h1; exact False.elim h1
          | _ =>
            have hc := RawF.chain_compat hs j1 k0; rw [hsj1, hsk0] at hc
            rcases hc with h | h <;> simp [RawF.le] at h
      | pair a0 b0 hne0 =>
        rw [mapRawF_mkPair f g _ _ hf]
        let aS := f.fn (A.sup (fun k => RawF.fstF (s k)))
        let bS := f.fn (A.sup (fun k => RawF.sndF (s k)))
        change RawF.le (RawF.mkPair aS bS) _
        by_cases hbot : aS = B.bot ∧ bS = B.bot
        · simp [RawF.mkPair, hbot, RawF.le]
        · have hex : ∃ j, mapRawF f g (s j) ≠ .bot :=
            Classical.byContradiction fun hall => by
              have hall' : ∀ j, mapRawF f g (s j) = .bot := fun j =>
                Classical.byContradiction fun h => hall ⟨j, h⟩
              apply hbot
              have hcompBot : ∀ (pr : RawF A → A.α), (∀ a b hne, pr (.pair a b hne) = a ∨ pr (.pair a b hne) = b) →
                  (pr .bot = A.bot) → (∀ j, A.le (pr (s j)) (pr (s (j + 1)))) →
                  f.fn (A.sup (fun j => pr (s j))) = B.bot := by
                intro pr hpr hprb hprm
                rw [f.cont _ hprm]
                apply B.le_antisymm _ (B.bot_le _)
                apply B.sup_le _ B.bot (fun j => f.mono (hprm j))
                intro j
                have hj := hall' j
                cases hsj : s j with
                | bot => rw [hprb, hf]; exact B.le_refl _
                | pair aj bj hnej =>
                  rw [hsj] at hj
                  simp only [mapRawF, RawF.mkPair] at hj
                  split at hj
                  · rename_i hab
                    rcases hpr aj bj hnej with h | h <;> rw [h]
                    · rw [hab.1]; exact B.le_refl _
                    · rw [hab.2]; exact B.le_refl _
                  · exact absurd hj (by intro hc; cases hc)
                | _ =>
                  have hc := RawF.chain_compat hs j k0; rw [hsj, hsk0] at hc
                  rcases hc with h | h <;> simp [RawF.le] at h
              exact ⟨hcompBot RawF.fstF (fun _ _ _ => Or.inl rfl) rfl (fun j => RawF.fstF_mono (hs j)),
                     hcompBot RawF.sndF (fun _ _ _ => Or.inr rfl) rfl (fun j => RawF.sndF_mono (hs j))⟩
          obtain ⟨j1, hj1⟩ := hex
          have h1 := hsup_ge j1
          cases hsj1 : s j1 with
          | bot => rw [hsj1] at hj1; exact absurd rfl hj1
          | pair aj1 bj1 _ =>
            rw [hsj1] at hj1 h1
            have hne1 : f.fn aj1 ≠ B.bot ∨ f.fn bj1 ≠ B.bot :=
              Classical.byContradiction fun h => by
                have h1' : f.fn aj1 = B.bot := Classical.byContradiction fun ha => h (Or.inl ha)
                have h2' : f.fn bj1 = B.bot := Classical.byContradiction fun hb => h (Or.inr hb)
                simp [mapRawF, RawF.mkPair, h1', h2'] at hj1
            rw [mapRawF, RawF.mkPair_eq_self _ _ hne1] at h1
            cases hU : RawF.sup (fun j => mapRawF f g (s j)) with
            | pair au bu hneu =>
              rw [← RawF.mkPair_eq_self au bu hneu]
              apply RawF.le_mkPair
              · change B.le (f.fn (A.sup (fun j => RawF.fstF (s j)))) au
                rw [f.cont _ (fun j => RawF.fstF_mono (hs j))]
                apply B.sup_le _ au (fun j => f.mono (RawF.fstF_mono (hs j)))
                intro j
                have hj := hsup_ge j; rw [hU] at hj
                cases hsj : s j with
                | bot => simp [RawF.fstF, hf, B.bot_le]
                | pair aj bj _ =>
                  rw [hsj] at hj; simp only [mapRawF, RawF.mkPair] at hj
                  split at hj
                  · rename_i hab; rw [RawF.fstF, hab.1]; exact B.bot_le _
                  · exact hj.1
                | _ =>
                  have hc := RawF.chain_compat hs j k0; rw [hsj, hsk0] at hc
                  rcases hc with h | h <;> simp [RawF.le] at h
              · change B.le (f.fn (A.sup (fun j => RawF.sndF (s j)))) bu
                rw [f.cont _ (fun j => RawF.sndF_mono (hs j))]
                apply B.sup_le _ bu (fun j => f.mono (RawF.sndF_mono (hs j)))
                intro j
                have hj := hsup_ge j; rw [hU] at hj
                cases hsj : s j with
                | bot => simp [RawF.sndF, hf, B.bot_le]
                | pair aj bj _ =>
                  rw [hsj] at hj; simp only [mapRawF, RawF.mkPair] at hj
                  split at hj
                  · rename_i hab; rw [RawF.sndF, hab.2]; exact B.bot_le _
                  · exact hj.2
                | _ =>
                  have hc := RawF.chain_compat hs j k0; rw [hsj, hsk0] at hc
                  rcases hc with h | h <;> simp [RawF.le] at h
            | _ => rw [hU] at h1; exact False.elim h1
          | _ =>
            have hc := RawF.chain_compat hs j1 k0; rw [hsj1, hsk0] at hc
            rcases hc with h | h <;> simp [RawF.le] at h
    · simp only [hne, ↓reduceDIte, mapRawF, RawF.le]
  · exact (F B).sup_le _ _ hsB (fun k => mapRawF_mono f g ((F A).le_sup s hs k))

/-- Action of `F` on embedding-projection pairs: `A ◁ B ⟹ F A ◁ F B`. -/
noncomputable def F_ep {A B : OmegaCPO} (ep : EP A B) : EP (F A) (F B) where
  e := {
    fn := mapRawF ep.e ep.p
    mono := mapRawF_mono ep.e ep.p
    cont := mapRawF_cont ep.e ep.p ep.e_strict
  }
  p := {
    fn := mapRawF ep.p ep.e
    mono := mapRawF_mono ep.p ep.e
    cont := mapRawF_cont ep.p ep.e ep.p_strict
  }
  pe x := by
    cases x with
    | bot => rfl
    | atom _ => rfl
    | tag1 _ a => change RawF.tag1 _ (ep.p.fn (ep.e.fn a)) = _; rw [ep.pe]
    | sum a b => change RawF.sum (ep.p.fn (ep.e.fn a)) (ep.p.fn (ep.e.fn b)) = _; rw [ep.pe, ep.pe]
    | tri _ a b c =>
      change RawF.tri _ (ep.p.fn (ep.e.fn a)) (ep.p.fn (ep.e.fn b)) (ep.p.fn (ep.e.fn c)) = _
      rw [ep.pe, ep.pe, ep.pe]
    | fam _ a b =>
      change RawF.fam _ (ep.p.fn (ep.e.fn a)) ((ep.p.comp ((ep.e.comp b).comp ep.p)).comp ep.e) = _
      rw [ep.pe]; congr 1; ext w; simp [ContHom.comp, ep.pe]
    | lam f hne =>
      change mapRawF ep.p ep.e (RawF.mkLam ((ep.e.comp f).comp ep.p)) = _
      rw [mapRawF_mkLam ep.p ep.e _ ep.p_strict]
      have hf : ((ep.p.comp ((ep.e.comp f).comp ep.p)).comp ep.e) = f := by
        ext w; simp [ContHom.comp, ep.pe]
      rw [hf, RawF.mkLam_eq_self f hne]
    | pair a b hne =>
      change mapRawF ep.p ep.e (RawF.mkPair (ep.e.fn a) (ep.e.fn b)) = _
      rw [mapRawF_mkPair ep.p ep.e _ _ ep.p_strict, ep.pe, ep.pe, RawF.mkPair_eq_self a b hne]
  ep y := by
    cases y with
    | bot => trivial
    | atom _ => rfl
    | tag1 _ a => exact ⟨rfl, ep.ep a⟩
    | sum a b => exact ⟨ep.ep a, ep.ep b⟩
    | tri _ a b c => exact ⟨rfl, ep.ep a, ep.ep b, ep.ep c⟩
    | fam _ a b =>
      exact ⟨rfl, ep.ep a, fun w => B.le_trans (ep.ep (b.fn (ep.e.fn (ep.p.fn w)))) (b.mono (ep.ep w))⟩
    | lam f hne =>
      change RawF.le (mapRawF ep.e ep.p (RawF.mkLam ((ep.p.comp f).comp ep.e))) (RawF.lam f hne)
      rw [mapRawF_mkLam ep.e ep.p _ ep.e_strict, ← RawF.mkLam_eq_self f hne]
      exact RawF.le_mkLam fun w =>
        B.le_trans (ep.ep (f.fn (ep.e.fn (ep.p.fn w)))) (f.mono (ep.ep w))
    | pair a b hne =>
      change RawF.le (mapRawF ep.e ep.p (RawF.mkPair (ep.p.fn a) (ep.p.fn b))) (RawF.pair a b hne)
      rw [mapRawF_mkPair ep.e ep.p _ _ ep.e_strict, ← RawF.mkPair_eq_self a b hne]
      exact RawF.le_mkPair (ep.ep a) (ep.ep b)

theorem F_ep_comp {A B C : OmegaCPO} (g : EP B C) (f : EP A B) :
    F_ep (g.comp f) = (F_ep g).comp (F_ep f) := by
  have he : ∀ x, (F_ep (g.comp f)).e.fn x = ((F_ep g).comp (F_ep f)).e.fn x := by
    intro x
    cases x with
    | bot | atom _ | tag1 _ _ | sum _ _ | tri _ _ _ _ => rfl
    | fam _ a b => rfl
    | lam h _ =>
      change RawF.mkLam (((g.comp f).e.comp h).comp (g.comp f).p) =
        mapRawF g.e g.p (RawF.mkLam ((f.e.comp h).comp f.p))
      rw [mapRawF_mkLam g.e g.p _ g.e_strict]
      rfl
    | pair a b _ =>
      change RawF.mkPair (g.e.fn (f.e.fn a)) (g.e.fn (f.e.fn b)) =
        mapRawF g.e g.p (RawF.mkPair (f.e.fn a) (f.e.fn b))
      rw [mapRawF_mkPair g.e g.p _ _ g.e_strict]
  have hp : ∀ y, (F_ep (g.comp f)).p.fn y = ((F_ep g).comp (F_ep f)).p.fn y := by
    intro y
    cases y with
    | bot | atom _ | tag1 _ _ | sum _ _ | tri _ _ _ _ => rfl
    | fam _ a b => rfl
    | lam h _ =>
      change RawF.mkLam (((g.comp f).p.comp h).comp (g.comp f).e) =
        mapRawF f.p f.e (RawF.mkLam ((g.p.comp h).comp g.e))
      rw [mapRawF_mkLam f.p f.e _ f.p_strict]
      rfl
    | pair a b _ =>
      change RawF.mkPair (f.p.fn (g.p.fn a)) (f.p.fn (g.p.fn b)) =
        mapRawF f.p f.e (RawF.mkPair (g.p.fn a) (g.p.fn b))
      rw [mapRawF_mkPair f.p f.e _ _ f.p_strict]
  cases h1 : F_ep (g.comp f)
  cases h2 : (F_ep g).comp (F_ep f)
  have h1' : ∀ x, (F_ep (g.comp f)).e.fn x = ((F_ep g).comp (F_ep f)).e.fn x := he
  have h2' : ∀ y, (F_ep (g.comp f)).p.fn y = ((F_ep g).comp (F_ep f)).p.fn y := hp
  rw [h1, h2] at h1' h2'
  congr 1
  · exact ContHom.ext h1'
  · exact ContHom.ext h2'

-- ============================================================================
-- Section 3: Scott's `D_∞` Domain Solution `D ≅ F D`
-- ============================================================================

/-- Stratified approximation tower `D_0 = 1`, `D_{n+1} = F D_n`. -/
noncomputable def Dn : Nat → OmegaCPO
  | 0 => unitCPO
  | n + 1 => F (Dn n)

/-- EP-tower `D_n ◁ D_{n+1}`. -/
noncomputable def epDn : ∀ n, EP (Dn n) (Dn (n + 1))
  | 0 => epUnit (F unitCPO)
  | n + 1 => F_ep (epDn n)

/-- The Scott domain `D = D_∞` solving `D ≅ F D`. -/
noncomputable def Dom : OmegaCPO := projLimit Dn epDn

abbrev D : Type := Dom.α

noncomputable def epDom (n : Nat) : EP (Dn n) Dom := epInf Dn epDn n

private theorem epF_comp (n : Nat) :
    (F_ep (epDom (n + 1))).comp (epDn (n + 1)) = F_ep (epDom n) := by
  change (F_ep (epInf Dn epDn (n + 1))).comp (F_ep (epDn n)) = F_ep (epInf Dn epDn n)
  rw [← F_ep_comp, epInf_comp]

private theorem epF_mono (n : Nat) (x : D) :
    (F Dom).le
      ((F_ep (epDom n)).e.fn (x.val (n + 1)))
      ((F_ep (epDom (n + 1))).e.fn (x.val (n + 2))) := by
  rw [← epF_comp n]
  change (F Dom).le
    ((F_ep (epDom (n + 1))).e.fn ((epDn (n + 1)).e.fn (x.val (n + 1))))
    ((F_ep (epDom (n + 1))).e.fn (x.val (n + 2)))
  rw [← x.coh (n + 1)]
  exact (F_ep (epDom (n + 1))).e.mono ((epDn (n + 1)).ep (x.val (n + 2)))

/-- Isomorphism `unfoldD : Dom → F Dom`. -/
noncomputable def unfoldHom : ContHom Dom (F Dom) where
  fn x := (F Dom).sup (fun n => (F_ep (epDom n)).e.fn (x.val (n + 1)))
  mono h := OmegaCPO.sup_le_sup (fun n => epF_mono n _) (fun n => epF_mono n _)
    (fun n => (F_ep (epDom n)).e.mono (h (n + 1)))
  cont s hs := by
    have h1 : ∀ n, (F_ep (epDom n)).e.fn ((Dom.sup s).val (n + 1)) =
        (F Dom).sup (fun k => (F_ep (epDom n)).e.fn ((s k).val (n + 1))) := fun n => by
      have hsval : (Dom.sup s).val (n + 1) = (Dn (n + 1)).sup (fun k => (s k).val (n + 1)) :=
        projLimit_sup_val (T := Dn) (ep := epDn) hs (n + 1)
      rw [hsval]
      exact (F_ep (epDom n)).e.cont (fun k => (s k).val (n + 1)) (fun k => hs k (n + 1))
    rw [OmegaCPO.sup_eq_of_eq (fun n => epF_mono n (Dom.sup s))
      (fun n => OmegaCPO.sup_le_sup
        (fun k => (F_ep (epDom n)).e.mono (hs k (n + 1)))
        (fun k => (F_ep (epDom (n + 1))).e.mono (hs k (n + 2)))
        (fun k => epF_mono n (s k))) h1]
    exact OmegaCPO.sup_comm (fun n k => (F_ep (epDom n)).e.fn ((s k).val (n + 1)))
      (fun n k => (F_ep (epDom n)).e.mono (hs k (n + 1)))
      (fun k n => epF_mono n (s k))

/-- Isomorphism `foldD : F Dom → Dom`. -/
noncomputable def foldHom : ContHom (F Dom) Dom where
  fn y := ⟨fun n => match n with
    | 0 => ()
    | k + 1 => (F_ep (epDom k)).p.fn y, fun n => by
    cases n with
    | zero => rfl
    | succ k =>
      have h := congrArg (fun ep => ep.p.fn y) (epF_comp k)
      exact h⟩
  mono h n := by
    cases n with
    | zero => trivial
    | succ k => exact (F_ep (epDom k)).p.mono h
  cont s hs := by
    apply ProjElem.ext; intro n
    let chain : Nat → ProjElem Dn epDn := fun k => ⟨fun m => match m with
        | 0 => () | j + 1 => (F_ep (epDom j)).p.fn (s k), fun m => by
        cases m with
        | zero => rfl
        | succ j => exact congrArg (fun ep => ep.p.fn (s k)) (epF_comp j)⟩
    have hch : (projLimit Dn epDn).Chain chain :=
      fun k m => match m with | 0 => trivial | j + 1 => (F_ep (epDom j)).p.mono (hs k)
    have hsup : (Dom.sup chain).val n = (Dn n).sup (fun k => (chain k).val n) :=
      projLimit_sup_val (T := Dn) (ep := epDn) hch n
    cases n with
    | zero => rfl
    | succ k =>
      change (F_ep (epDom k)).p.fn ((F Dom).sup s) = (Dom.sup chain).val (k + 1)
      rw [hsup]
      exact (F_ep (epDom k)).p.cont s hs

theorem fold_unfold (x : D) : foldHom.fn (unfoldHom.fn x) = x := by
  apply ProjElem.ext; intro n
  cases n with
  | zero => rfl
  | succ k =>
    change (F_ep (epDom k)).p.fn ((F Dom).sup (fun m => (F_ep (epDom m)).e.fn (x.val (m + 1)))) = x.val (k + 1)
    rw [(F_ep (epDom k)).p.cont _ (fun m => epF_mono m x)]
    apply OmegaCPO.sup_eventually_const (fun m => (F_ep (epDom k)).p.mono (epF_mono m x)) k
    intro m hkm
    -- For m ≥ k, `(F_ep (epDom k)).p ∘ (F_ep (epDom m)).e` equals the projection from `m+1` to `k+1`!
    have hEq : ∀ {a b : Nat} (hab : a ≤ b),
        (F_ep (epDom a)).p.fn ((F_ep (epDom b)).e.fn (x.val (b + 1))) = x.val (a + 1) := by
      intro a b hab
      induction hab with
      | refl => exact (F_ep (epDom a)).pe (x.val (a + 1))
      | @step j hj ih =>
        have hstep := epF_comp j
        have heq1 : (F_ep (epDom j)).e.fn (x.val (j + 1)) =
            (F_ep (epDom (j + 1))).e.fn ((epDn (j + 1)).e.fn (x.val (j + 1))) := by
          rw [← hstep]; rfl
        -- Directly: `(F_ep (epDom a)).p = (epTo Dn epDn (a+1) (j+2)).p ∘ (F_ep (epDom (j+1))).p`
        have hp : ∀ {p q : Nat} (hpq : p ≤ q) (z : (F Dom).α),
            (epTo Dn epDn (p + 1) (q + 1) (Nat.add_le_add_right hpq 1)).p.fn ((F_ep (epDom q)).p.fn z) =
              (F_ep (epDom p)).p.fn z := by
          intro p q hpq z
          induction hpq with
          | refl => rw [epTo_refl]; rfl
          | @step r hr ihr =>
            rw [epTo_step Dn epDn (Nat.add_le_add_right hr 1) _]
            change (epTo Dn epDn (p + 1) (r + 1) _).p.fn ((epDn (r + 1)).p.fn ((F_ep (epDom (r + 1))).p.fn z)) = _
            have hc := congrArg (fun ep => ep.p.fn z) (epF_comp r)
            change (epDn (r + 1)).p.fn ((F_ep (epDom (r + 1))).p.fn z) = (F_ep (epDom r)).p.fn z at hc
            rw [hc, ihr]
        rw [← hp (Nat.le_succ_of_le hj)]
        have hpe := (F_ep (epDom (j + 1))).pe (x.val (j + 2))
        change (epTo Dn epDn (a + 1) (j + 2) _).p.fn
          ((F_ep (epDom (j + 1))).p.fn ((F_ep (epDom (j + 1))).e.fn (x.val (j + 2)))) = x.val (a + 1)
        rw [hpe]
        -- Now `(epTo Dn epDn (a+1) (j+2)).p (x.val (j+2)) = x.val (a+1)`
        have hProj : ∀ {u v : Nat} (huv : u ≤ v), (epTo Dn epDn u v huv).p.fn (x.val v) = x.val u := by
          intro u v huv
          induction huv with
          | refl => rw [epTo_refl]; rfl
          | @step r hr ihr =>
            rw [epTo_step Dn epDn hr _]
            change (epTo Dn epDn u r hr).p.fn ((epDn r).p.fn (x.val (r + 1))) = x.val u
            rw [x.coh r, ihr]
        exact hProj (Nat.add_le_add_right (Nat.le_succ_of_le hj) 1)
    exact hEq hkm

theorem unfold_fold (y : RawF Dom) : unfoldHom.fn (foldHom.fn y) = y := by
  change (F Dom).sup (fun n => (F_ep (epDom n)).e.fn ((F_ep (epDom n)).p.fn y)) = y
  have hch : (F Dom).Chain (fun n => (F_ep (epDom n)).e.fn ((F_ep (epDom n)).p.fn y)) :=
    fun n => epF_mono n (foldHom.fn y)
  have hr : ∀ a : D, Dom.sup (fun n => (epDom n).e.fn ((epDom n).p.fn a)) = a :=
    fun a => epInf_sup_id Dn epDn a
  have hrc : ∀ a : D, Dom.Chain (fun n => (epDom n).e.fn ((epDom n).p.fn a)) :=
    fun a n => epInf_mono Dn epDn n a
  have hHom : ∀ (b : ContHom Dom Dom) (w : D),
      Dom.sup (fun n => (epDom n).e.fn ((epDom n).p.fn (b.fn ((epDom n).e.fn ((epDom n).p.fn w))))) = b.fn w := by
    intro b w
    rw [OmegaCPO.sup_diag
      (fun i j => (epDom i).e.fn ((epDom i).p.fn (b.fn ((epDom j).e.fn ((epDom j).p.fn w)))))
      (fun i j => (epDom i).e.mono ((epDom i).p.mono (b.mono (hrc w j))))
      (fun j i => hrc (b.fn ((epDom j).e.fn ((epDom j).p.fn w))) i)]
    have h1 : ∀ i, Dom.sup (fun j => (epDom i).e.fn ((epDom i).p.fn (b.fn ((epDom j).e.fn ((epDom j).p.fn w))))) =
        (epDom i).e.fn ((epDom i).p.fn (b.fn w)) := fun i => by
      have hc := ((epDom i).e.comp ((epDom i).p.comp b)).cont _ (hrc w)
      dsimp [ContHom.comp] at hc
      rw [← hc, hr w]
    rw [OmegaCPO.sup_eq_of_eq
      (fun i => OmegaCPO.sup_le_sup
        (fun j => (epDom i).e.mono ((epDom i).p.mono (b.mono (hrc w j))))
        (fun j => (epDom (i + 1)).e.mono ((epDom (i + 1)).p.mono (b.mono (hrc w j))))
        (fun j => hrc (b.fn ((epDom j).e.fn ((epDom j).p.fn w))) i))
      (hrc (b.fn w)) h1]
    exact hr (b.fn w)
  apply (F Dom).le_antisymm
  · exact (F Dom).sup_le _ y hch (fun n => (F_ep (epDom n)).ep y)
  · cases y with
    | bot => trivial
    | atom t => exact (F Dom).le_sup _ hch 0
    | tag1 t a =>
      have h0 := (F Dom).le_sup _ hch 0
      cases hU : (F Dom).sup (fun n => (F_ep (epDom n)).e.fn ((F_ep (epDom n)).p.fn (.tag1 t a))) with
      | tag1 tu au =>
        rw [hU] at h0
        refine ⟨h0.1, ?_⟩
        rw [← hr a]
        exact Dom.sup_le _ au (hrc a) fun n => by
          have hn := (F Dom).le_sup _ hch n; rw [hU] at hn; exact hn.2
      | _ => rw [hU] at h0; exact False.elim h0
    | sum a b =>
      have h0 := (F Dom).le_sup _ hch 0
      cases hU : (F Dom).sup (fun n => (F_ep (epDom n)).e.fn ((F_ep (epDom n)).p.fn (.sum a b))) with
      | sum au bu =>
        refine ⟨?_, ?_⟩
        · rw [← hr a]; exact Dom.sup_le _ au (hrc a) fun n => by
            have hn := (F Dom).le_sup _ hch n; rw [hU] at hn; exact hn.1
        · rw [← hr b]; exact Dom.sup_le _ bu (hrc b) fun n => by
            have hn := (F Dom).le_sup _ hch n; rw [hU] at hn; exact hn.2
      | _ => rw [hU] at h0; exact False.elim h0
    | tri t a b c =>
      have h0 := (F Dom).le_sup _ hch 0
      cases hU : (F Dom).sup (fun n => (F_ep (epDom n)).e.fn ((F_ep (epDom n)).p.fn (.tri t a b c))) with
      | tri tu au bu cu =>
        rw [hU] at h0
        refine ⟨h0.1, ?_, ?_, ?_⟩
        · rw [← hr a]; exact Dom.sup_le _ au (hrc a) fun n => by
            have hn := (F Dom).le_sup _ hch n; rw [hU] at hn; exact hn.2.1
        · rw [← hr b]; exact Dom.sup_le _ bu (hrc b) fun n => by
            have hn := (F Dom).le_sup _ hch n; rw [hU] at hn; exact hn.2.2.1
        · rw [← hr c]; exact Dom.sup_le _ cu (hrc c) fun n => by
            have hn := (F Dom).le_sup _ hch n; rw [hU] at hn; exact hn.2.2.2
      | _ => rw [hU] at h0; exact False.elim h0
    | fam t a b =>
      have h0 := (F Dom).le_sup _ hch 0
      cases hU : (F Dom).sup (fun n => (F_ep (epDom n)).e.fn ((F_ep (epDom n)).p.fn (.fam t a b))) with
      | fam tu au bu =>
        rw [hU] at h0
        refine ⟨h0.1, ?_, ?_⟩
        · rw [← hr a]; exact Dom.sup_le _ au (hrc a) fun n => by
            have hn := (F Dom).le_sup _ hch n; rw [hU] at hn; exact hn.2.1
        · intro w; rw [← hHom b w]
          exact Dom.sup_le _ (bu.fn w)
            (fun n => Dom.le_trans (hrc _ n) ((epDom (n + 1)).e.mono ((epDom (n + 1)).p.mono (b.mono (hrc w n)))))
            fun n => by have hn := (F Dom).le_sup _ hch n; rw [hU] at hn; exact hn.2.2 w
      | _ => rw [hU] at h0; exact False.elim h0
    | lam f hne =>
      have hne_ex : ∃ w, f.fn w ≠ Dom.bot :=
        Classical.byContradiction fun hall => hne (funext fun w =>
          Classical.byContradiction fun hw => hall ⟨w, hw⟩)
      obtain ⟨w0, hw0⟩ := hne_ex
      have hn_ex : ∃ n, (epDom n).e.fn ((epDom n).p.fn (f.fn ((epDom n).e.fn ((epDom n).p.fn w0)))) ≠ Dom.bot :=
        Classical.byContradiction fun hall => by
          have hall' : ∀ n, (epDom n).e.fn ((epDom n).p.fn (f.fn ((epDom n).e.fn ((epDom n).p.fn w0)))) = Dom.bot :=
            fun n => Classical.byContradiction fun hn => hall ⟨n, hn⟩
          apply hw0; rw [← hHom f w0]
          rw [OmegaCPO.sup_eq_of_eq
            (fun n => Dom.le_trans (hrc _ n) ((epDom (n + 1)).e.mono ((epDom (n + 1)).p.mono (f.mono (hrc w0 n)))))
            (fun _ => Dom.le_refl Dom.bot) hall', OmegaCPO.sup_const]
      obtain ⟨n0, hn0⟩ := hn_ex
      have h0 := (F Dom).le_sup _ hch n0
      have hfn0 : (F_ep (epDom n0)).e.fn ((F_ep (epDom n0)).p.fn (.lam f hne)) ≠ .bot := by
        change mapRawF (epDom n0).e (epDom n0).p (RawF.mkLam (((epDom n0).p.comp f).comp (epDom n0).e)) ≠ .bot
        rw [mapRawF_mkLam (epDom n0).e (epDom n0).p _ (epDom n0).e_strict]
        intro hbot
        simp only [RawF.mkLam] at hbot
        split at hbot
        · rename_i hfn
          have := congrFun hfn w0
          exact hn0 this
        · cases hbot
      cases hU : (F Dom).sup (fun n => (F_ep (epDom n)).e.fn ((F_ep (epDom n)).p.fn (.lam f hne))) with
      | lam fu hneu =>
        intro w; rw [← hHom f w]
        exact Dom.sup_le _ (fu.fn w)
          (fun n => Dom.le_trans (hrc _ n) ((epDom (n + 1)).e.mono ((epDom (n + 1)).p.mono (f.mono (hrc w n)))))
          fun n => by
            have hn := (F Dom).le_sup _ hch n; rw [hU] at hn
            change RawF.le (mapRawF (epDom n).e (epDom n).p (RawF.mkLam (((epDom n).p.comp f).comp (epDom n).e))) (RawF.lam fu hneu) at hn
            rw [mapRawF_mkLam (epDom n).e (epDom n).p _ (epDom n).e_strict] at hn
            simp only [RawF.mkLam] at hn
            split at hn
            · rename_i hfn; have hfw := congrFun hfn w; dsimp [ContHom.comp] at hfw; rw [hfw]; exact Dom.bot_le _
            · exact hn w
      | _ =>
        rw [hU] at h0
        change RawF.le (mapRawF (epDom n0).e (epDom n0).p (RawF.mkLam (((epDom n0).p.comp f).comp (epDom n0).e))) _ at h0
        change mapRawF (epDom n0).e (epDom n0).p (RawF.mkLam (((epDom n0).p.comp f).comp (epDom n0).e)) ≠ .bot at hfn0
        rw [mapRawF_mkLam (epDom n0).e (epDom n0).p _ (epDom n0).e_strict] at h0 hfn0
        simp only [RawF.mkLam] at h0 hfn0
        split at h0
        · rename_i hfn; simp [hfn] at hfn0
        · simp [RawF.le] at h0
    | pair a b hne =>
      have hn_ex : ∃ n, (epDom n).e.fn ((epDom n).p.fn a) ≠ Dom.bot ∨ (epDom n).e.fn ((epDom n).p.fn b) ≠ Dom.bot :=
        Classical.byContradiction fun hall => by
          have hall' : ∀ n, (epDom n).e.fn ((epDom n).p.fn a) = Dom.bot ∧ (epDom n).e.fn ((epDom n).p.fn b) = Dom.bot :=
            fun n => ⟨Classical.byContradiction fun ha => hall ⟨n, Or.inl ha⟩,
                      Classical.byContradiction fun hb => hall ⟨n, Or.inr hb⟩⟩
          rcases hne with ha | hb
          · apply ha; rw [← hr a, OmegaCPO.sup_eq_of_eq (hrc a) (fun _ => Dom.le_refl _) (fun n => (hall' n).1), OmegaCPO.sup_const]
          · apply hb; rw [← hr b, OmegaCPO.sup_eq_of_eq (hrc b) (fun _ => Dom.le_refl _) (fun n => (hall' n).2), OmegaCPO.sup_const]
      obtain ⟨n0, hn0⟩ := hn_ex
      have h0 := (F Dom).le_sup _ hch n0
      cases hU : (F Dom).sup (fun n => (F_ep (epDom n)).e.fn ((F_ep (epDom n)).p.fn (.pair a b hne))) with
      | pair au bu hneu =>
        refine ⟨?_, ?_⟩
        · rw [← hr a]; exact Dom.sup_le _ au (hrc a) fun n => by
            have hn := (F Dom).le_sup _ hch n; rw [hU] at hn
            change RawF.le (mapRawF (epDom n).e (epDom n).p (RawF.mkPair ((epDom n).p.fn a) ((epDom n).p.fn b))) (RawF.pair au bu hneu) at hn
            rw [mapRawF_mkPair (epDom n).e (epDom n).p _ _ (epDom n).e_strict] at hn
            simp only [RawF.mkPair] at hn
            split at hn
            · rename_i hab; rw [hab.1]; exact Dom.bot_le _
            · exact hn.1
        · rw [← hr b]; exact Dom.sup_le _ bu (hrc b) fun n => by
            have hn := (F Dom).le_sup _ hch n; rw [hU] at hn
            change RawF.le (mapRawF (epDom n).e (epDom n).p (RawF.mkPair ((epDom n).p.fn a) ((epDom n).p.fn b))) (RawF.pair au bu hneu) at hn
            rw [mapRawF_mkPair (epDom n).e (epDom n).p _ _ (epDom n).e_strict] at hn
            simp only [RawF.mkPair] at hn
            split at hn
            · rename_i hab; rw [hab.2]; exact Dom.bot_le _
            · exact hn.2
      | _ =>
        rw [hU] at h0
        change RawF.le (mapRawF (epDom n0).e (epDom n0).p (RawF.mkPair ((epDom n0).p.fn a) ((epDom n0).p.fn b))) _ at h0
        rw [mapRawF_mkPair (epDom n0).e (epDom n0).p _ _ (epDom n0).e_strict] at h0
        rw [RawF.mkPair_eq_self _ _ hn0] at h0
        simp [RawF.le] at h0

-- ============================================================================
-- Section 4: CPO Combinators, Smart Constructors, Eliminators, and Meet `⊓`
-- ============================================================================

theorem OmegaCPO.chain_le_of_le {C : OmegaCPO} {s : Nat → C.α} (hs : C.Chain s) {i j : Nat} (h : i ≤ j) :
    C.le (s i) (s j) := hs.le_of_le h

/-- Product `OmegaCPO` (`A × B`). -/
noncomputable def PairCPO (A B : OmegaCPO) : OmegaCPO where
  α := A.α × B.α
  bot := (A.bot, B.bot)
  le x y := A.le x.1 y.1 ∧ B.le x.2 y.2
  sup s := (A.sup (fun k => (s k).1), B.sup (fun k => (s k).2))
  le_refl x := ⟨A.le_refl x.1, B.le_refl x.2⟩
  le_trans h1 h2 := ⟨A.le_trans h1.1 h2.1, B.le_trans h1.2 h2.2⟩
  le_antisymm h1 h2 := Prod.ext (A.le_antisymm h1.1 h2.1) (B.le_antisymm h1.2 h2.2)
  bot_le x := ⟨A.bot_le x.1, B.bot_le x.2⟩
  le_sup _ hs k := ⟨A.le_sup _ (fun j => (hs j).1) k, B.le_sup _ (fun j => (hs j).2) k⟩
  sup_le _ u hs hu := ⟨A.sup_le _ u.1 (fun j => (hs j).1) (fun j => (hu j).1),
                       B.sup_le _ u.2 (fun j => (hs j).2) (fun j => (hu j).2)⟩

/-- Pointwise function `OmegaCPO` (`ι → A`). -/
noncomputable def FunCPO (ι : Type) (A : OmegaCPO) : OmegaCPO where
  α := ι → A.α
  bot := fun _ => A.bot
  le f g := ∀ i, A.le (f i) (g i)
  sup s i := A.sup (fun k => s k i)
  le_refl f i := A.le_refl (f i)
  le_trans h1 h2 i := A.le_trans (h1 i) (h2 i)
  le_antisymm h1 h2 := funext fun i => A.le_antisymm (h1 i) (h2 i)
  bot_le f i := A.bot_le (f i)
  le_sup _ hs k i := A.le_sup _ (fun j => hs j i) k
  sup_le _ u hs hu i := A.sup_le _ (u i) (fun j => hs j i) (fun j => hu j i)

/-- Continuous pairing `(f, g) : A → B × C`. -/
noncomputable def ContHom.pair {A B C : OmegaCPO} (f : ContHom A B) (g : ContHom A C) :
    ContHom A (PairCPO B C) where
  fn x := (f.fn x, g.fn x)
  mono h := ⟨f.mono h, g.mono h⟩
  cont s hs := Prod.ext (f.cont s hs) (g.cont s hs)

noncomputable def ContHom.fst {A B : OmegaCPO} : ContHom (PairCPO A B) A where
  fn p := p.1
  mono h := h.1
  cont _ _ := rfl

noncomputable def ContHom.snd {A B : OmegaCPO} : ContHom (PairCPO A B) B where
  fn p := p.2
  mono h := h.2
  cont _ _ := rfl

/-- Currying a continuous function `A × B → C` at fixed `a : A`. -/
noncomputable def ContHom.curryLeft {A B C : OmegaCPO} (f : ContHom (PairCPO A B) C) (a : A.α) : ContHom B C where
  fn b := f.fn (a, b)
  mono h := f.mono ⟨A.le_refl a, h⟩
  cont s hs := by
    have hch : (PairCPO A B).Chain (fun k => (a, s k)) := fun k => ⟨A.le_refl a, hs k⟩
    have hc := f.cont (fun k => (a, s k)) hch
    have hconst : (PairCPO A B).sup (fun k => (a, s k)) = (a, B.sup s) :=
      Prod.ext (OmegaCPO.sup_const a) rfl
    rw [hconst] at hc
    exact hc

/-- Applying a 2-argument continuous map pointwise to two continuous maps. -/
noncomputable def ContHom.app2 {X A B C : OmegaCPO} (h : ContHom (PairCPO A B) C)
    (f : ContHom X A) (g : ContHom X B) : ContHom X C :=
  h.comp (f.pair g)

-- ---- Fold / Unfold on `D` ----

noncomputable abbrev botD : D := Dom.bot
noncomputable abbrev foldD (y : RawF Dom) : D := foldHom.fn y
noncomputable abbrev unfoldD (x : D) : RawF Dom := unfoldHom.fn x

theorem unfoldD_foldD (y : RawF Dom) : unfoldD (foldD y) = y := unfold_fold y
theorem foldD_unfoldD (x : D) : foldD (unfoldD x) = x := fold_unfold x

theorem fold_bot : foldD .bot = botD := by
  apply ProjElem.ext; intro n
  cases n with
  | zero => rfl
  | succ k => rfl

theorem unfold_bot : unfoldD botD = .bot := by
  rw [← fold_bot, unfoldD_foldD]

theorem fold_le_iff {y1 y2 : RawF Dom} : Dom.le (foldD y1) (foldD y2) ↔ RawF.le y1 y2 :=
  ⟨fun h => by have hu := unfoldHom.mono h; change RawF.le (unfoldD (foldD y1)) (unfoldD (foldD y2)) at hu; rwa [unfoldD_foldD, unfoldD_foldD] at hu,
   fun h => foldHom.mono h⟩

theorem unfold_le_iff {x1 x2 : D} : RawF.le (unfoldD x1) (unfoldD x2) ↔ Dom.le x1 x2 :=
  ⟨fun h => by have hf := foldHom.mono h; change Dom.le (foldD (unfoldD x1)) (foldD (unfoldD x2)) at hf; rwa [foldD_unfoldD, foldD_unfoldD] at hf,
   fun h => unfoldHom.mono h⟩

theorem fold_inj {y1 y2 : RawF Dom} (h : foldD y1 = foldD y2) : y1 = y2 := by
  have := congrArg unfoldD h; rwa [unfoldD_foldD, unfoldD_foldD] at this

theorem unfold_inj {x1 x2 : D} (h : unfoldD x1 = unfoldD x2) : x1 = x2 := by
  have := congrArg foldD h; rwa [foldD_unfoldD, foldD_unfoldD] at this

-- ---- Smart constructors on `D` ----

noncomputable def sortD (l : Level) : D := foldD (.atom (.sort l))
noncomputable def unitD (l : Level) : D := foldD (.atom (.unit l))
noncomputable def emptyD (l : Level) : D := foldD (.atom (.empty l))
noncomputable def sEmptyD (l : Level) : D := foldD (.atom (.sEmpty l))
noncomputable def natD : D := foldD (.atom .nat)
noncomputable def sEqD : D := foldD (.atom .sEq)
noncomputable def zeroD : D := foldD (.atom .zero)

noncomputable def succD (n : D) : D := foldD (.tag1 .succ n)
noncomputable def inlD (x : D) : D := foldD (.tag1 .inl x)
noncomputable def inrD (y : D) : D := foldD (.tag1 .inr y)
noncomputable def reflD (x : D) : D := foldD (.tag1 .refl x)
noncomputable def squashD (a : D) : D := foldD (.tag1 .squash a)

noncomputable def sumD (a b : D) : D := foldD (.sum a b)
noncomputable def idD (t a b : D) : D := foldD (.tri .id t a b)
noncomputable def supfD (a cs : D) : D := foldD (.tri .supf botD a cs)

noncomputable def piD (a : D) (b : ContHom Dom Dom) : D := foldD (.fam .pi a b)
noncomputable def sigmaD (a : D) (b : ContHom Dom Dom) : D := foldD (.fam .sigma a b)
noncomputable def wD (s : D) (p : ContHom Dom Dom) : D := foldD (.fam .w s p)
noncomputable def wfD (l : Level) (s : D) (n : ContHom Dom Dom) : D := foldD (.fam (.wf l) s n)
noncomputable def supD' (a f : D) : D := foldD (.fam .sup a (ContHom.const Dom f))

noncomputable def lamD (f : ContHom Dom Dom) : D := foldD (RawF.mkLam f)
noncomputable def pairD (a b : D) : D := foldD (RawF.mkPair a b)

noncomputable def natLitD_nat : Nat → D
  | 0 => zeroD
  | n + 1 => succD (natLitD_nat n)

noncomputable def natLitD (n : UInt64) : D := natLitD_nat n.toNat

theorem natLitD_zero : natLitD 0 = zeroD := rfl

theorem natLitD_succ {n : UInt64} (hn : n ≠ 0) :
    natLitD n = succD (if n == 1 then zeroD else natLitD (n - 1)) := by
  have hpos : n.toNat ≠ 0 := fun h0 => hn (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0))
  by_cases h1 : n == 1
  · simp only [h1, ↓reduceIte]
    have h1' : n = 1 := eq_of_beq h1
    subst h1'; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have hne1 : n.toNat ≠ 1 := fun heq => h1 (beq_iff_eq.mpr (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq)))
    have hsub : (n - 1).toNat = n.toNat - 1 := by
      have h1nat : (1 : UInt64).toNat = 1 := rfl
      have := UInt64.toNat_sub_of_le n 1 (by change (1 : UInt64).toNat ≤ n.toNat; omega)
      simpa [h1nat] using this
    unfold natLitD
    rw [hsub]
    obtain ⟨m, hm⟩ : ∃ m, n.toNat = m + 1 := ⟨n.toNat - 1, by omega⟩
    rw [hm]; rfl

-- ---- Continuity of smart constructors ----

theorem rawF_sup_tag1 (t : Tag1) (s : Nat → D) (hs : Dom.Chain s) :
    (F Dom).sup (fun k => RawF.tag1 t (s k)) = RawF.tag1 t (Dom.sup s) := by
  apply (F Dom).le_antisymm
  · exact (F Dom).sup_le _ _ (fun k => ⟨rfl, hs k⟩) (fun k => ⟨rfl, Dom.le_sup s hs k⟩)
  · have h0 := (F Dom).le_sup (fun k => RawF.tag1 t (s k)) (fun k => ⟨rfl, hs k⟩) 0
    cases hU : (F Dom).sup (fun k => RawF.tag1 t (s k)) with
    | tag1 tu au =>
      rw [hU] at h0
      exact ⟨h0.1, Dom.sup_le s au hs fun k => by
        have hk := (F Dom).le_sup (fun j => RawF.tag1 t (s j)) (fun j => ⟨rfl, hs j⟩) k
        rw [hU] at hk; exact hk.2⟩
    | _ => rw [hU] at h0; exact False.elim h0

theorem rawF_sup_sum (s1 s2 : Nat → D) (h1 : Dom.Chain s1) (h2 : Dom.Chain s2) :
    (F Dom).sup (fun k => RawF.sum (s1 k) (s2 k)) = RawF.sum (Dom.sup s1) (Dom.sup s2) := by
  apply (F Dom).le_antisymm
  · exact (F Dom).sup_le _ _ (fun k => ⟨h1 k, h2 k⟩) (fun k => ⟨Dom.le_sup s1 h1 k, Dom.le_sup s2 h2 k⟩)
  · have h0 := (F Dom).le_sup (fun k => RawF.sum (s1 k) (s2 k)) (fun k => ⟨h1 k, h2 k⟩) 0
    cases hU : (F Dom).sup (fun k => RawF.sum (s1 k) (s2 k)) with
    | sum au bu =>
      exact ⟨Dom.sup_le s1 au h1 fun k => by
               have hk := (F Dom).le_sup (fun j => RawF.sum (s1 j) (s2 j)) (fun j => ⟨h1 j, h2 j⟩) k
               rw [hU] at hk; exact hk.1,
             Dom.sup_le s2 bu h2 fun k => by
               have hk := (F Dom).le_sup (fun j => RawF.sum (s1 j) (s2 j)) (fun j => ⟨h1 j, h2 j⟩) k
               rw [hU] at hk; exact hk.2⟩
    | _ => rw [hU] at h0; exact False.elim h0

theorem rawF_sup_tri (t : Tag3) (s1 s2 s3 : Nat → D) (h1 : Dom.Chain s1) (h2 : Dom.Chain s2) (h3 : Dom.Chain s3) :
    (F Dom).sup (fun k => RawF.tri t (s1 k) (s2 k) (s3 k)) = RawF.tri t (Dom.sup s1) (Dom.sup s2) (Dom.sup s3) := by
  apply (F Dom).le_antisymm
  · exact (F Dom).sup_le _ _ (fun k => ⟨rfl, h1 k, h2 k, h3 k⟩)
      (fun k => ⟨rfl, Dom.le_sup s1 h1 k, Dom.le_sup s2 h2 k, Dom.le_sup s3 h3 k⟩)
  · have h0 := (F Dom).le_sup (fun k => RawF.tri t (s1 k) (s2 k) (s3 k)) (fun k => ⟨rfl, h1 k, h2 k, h3 k⟩) 0
    cases hU : (F Dom).sup (fun k => RawF.tri t (s1 k) (s2 k) (s3 k)) with
    | tri tu au bu cu =>
      rw [hU] at h0
      exact ⟨h0.1,
        Dom.sup_le s1 au h1 fun k => by
          have hk := (F Dom).le_sup (fun j => RawF.tri t (s1 j) (s2 j) (s3 j)) (fun j => ⟨rfl, h1 j, h2 j, h3 j⟩) k
          rw [hU] at hk; exact hk.2.1,
        Dom.sup_le s2 bu h2 fun k => by
          have hk := (F Dom).le_sup (fun j => RawF.tri t (s1 j) (s2 j) (s3 j)) (fun j => ⟨rfl, h1 j, h2 j, h3 j⟩) k
          rw [hU] at hk; exact hk.2.2.1,
        Dom.sup_le s3 cu h3 fun k => by
          have hk := (F Dom).le_sup (fun j => RawF.tri t (s1 j) (s2 j) (s3 j)) (fun j => ⟨rfl, h1 j, h2 j, h3 j⟩) k
          rw [hU] at hk; exact hk.2.2.2⟩
    | _ => rw [hU] at h0; exact False.elim h0

theorem rawF_sup_fam (t : FamTag) (sa : Nat → D) (sb : Nat → ContHom Dom Dom)
    (ha : Dom.Chain sa) (hb : ∀ k w, Dom.le ((sb k).fn w) ((sb (k + 1)).fn w)) :
    (F Dom).sup (fun k => RawF.fam t (sa k) (sb k)) = RawF.fam t (Dom.sup sa) (ContHom.sup sb hb) := by
  apply (F Dom).le_antisymm
  · exact (F Dom).sup_le _ _ (fun k => ⟨rfl, ha k, hb k⟩)
      (fun k => ⟨rfl, Dom.le_sup sa ha k, fun w => Dom.le_sup (fun j => (sb j).fn w) (fun j => hb j w) k⟩)
  · have h0 := (F Dom).le_sup (fun k => RawF.fam t (sa k) (sb k)) (fun k => ⟨rfl, ha k, hb k⟩) 0
    cases hU : (F Dom).sup (fun k => RawF.fam t (sa k) (sb k)) with
    | fam tu au bu =>
      rw [hU] at h0
      exact ⟨h0.1,
        Dom.sup_le sa au ha fun k => by
          have hk := (F Dom).le_sup (fun j => RawF.fam t (sa j) (sb j)) (fun j => ⟨rfl, ha j, hb j⟩) k
          rw [hU] at hk; exact hk.2.1,
        fun w => Dom.sup_le (fun j => (sb j).fn w) (bu.fn w) (fun j => hb j w) fun k => by
          have hk := (F Dom).le_sup (fun j => RawF.fam t (sa j) (sb j)) (fun j => ⟨rfl, ha j, hb j⟩) k
          rw [hU] at hk; exact hk.2.2 w⟩
    | _ => rw [hU] at h0; exact False.elim h0

theorem rawF_sup_mkLam (sf : Nat → ContHom Dom Dom)
    (hf : ∀ k w, Dom.le ((sf k).fn w) ((sf (k + 1)).fn w)) :
    (F Dom).sup (fun k => RawF.mkLam (sf k)) = RawF.mkLam (ContHom.sup sf hf) := by
  have hch : (F Dom).Chain (fun k => RawF.mkLam (sf k)) := fun k => RawF.le_mkLam (hf k)
  apply (F Dom).le_antisymm
  · exact (F Dom).sup_le _ _ hch (fun k => RawF.le_mkLam (fun w => Dom.le_sup (fun j => (sf j).fn w) (fun j => hf j w) k))
  · classical
    by_cases hne : (ContHom.sup sf hf).fn = fun _ => botD
    · have : RawF.mkLam (ContHom.sup sf hf) = .bot := by simp [RawF.mkLam, hne]
      rw [this]; trivial
    · rw [RawF.mkLam_eq_self _ hne]
      have hex : ∃ k, RawF.mkLam (sf k) ≠ .bot :=
        Classical.byContradiction fun hall => by
          have hall' : ∀ k, RawF.mkLam (sf k) = .bot := fun k => Classical.byContradiction fun h => hall ⟨k, h⟩
          apply hne; funext w
          apply Dom.le_antisymm _ (Dom.bot_le _)
          apply Dom.sup_le _ botD (fun j => hf j w)
          intro k
          have hk := hall' k; simp only [RawF.mkLam] at hk
          split at hk
          · rename_i hbot; rw [congrFun hbot w]; exact Dom.le_refl _
          · cases hk
      obtain ⟨k0, hk0⟩ := hex
      have h0 := (F Dom).le_sup _ hch k0
      have hne0 : (sf k0).fn ≠ fun _ => botD := fun hbot => by simp [RawF.mkLam, hbot] at hk0
      rw [RawF.mkLam_eq_self _ hne0] at h0
      cases hU : (F Dom).sup (fun k => RawF.mkLam (sf k)) with
      | lam fu hneu =>
        change ∀ w, Dom.le ((ContHom.sup sf hf).fn w) (fu.fn w)
        intro w
        exact Dom.sup_le (fun j => (sf j).fn w) (fu.fn w) (fun j => hf j w) fun k => by
          have hk := (F Dom).le_sup _ hch k; rw [hU] at hk
          simp only [RawF.mkLam] at hk
          split at hk
          · rename_i hbot; rw [congrFun hbot w]; exact Dom.bot_le _
          · exact hk w
      | _ => rw [hU] at h0; exact False.elim h0

theorem rawF_sup_mkPair (sa sb : Nat → D) (ha : Dom.Chain sa) (hb : Dom.Chain sb) :
    (F Dom).sup (fun k => RawF.mkPair (sa k) (sb k)) = RawF.mkPair (Dom.sup sa) (Dom.sup sb) := by
  have hch : (F Dom).Chain (fun k => RawF.mkPair (sa k) (sb k)) := fun k => RawF.le_mkPair (ha k) (hb k)
  apply (F Dom).le_antisymm
  · exact (F Dom).sup_le _ _ hch (fun k => RawF.le_mkPair (Dom.le_sup sa ha k) (Dom.le_sup sb hb k))
  · classical
    by_cases hbot : Dom.sup sa = botD ∧ Dom.sup sb = botD
    · have : RawF.mkPair (Dom.sup sa) (Dom.sup sb) = .bot := by simp [RawF.mkPair, hbot]
      rw [this]; trivial
    · have hne : Dom.sup sa ≠ botD ∨ Dom.sup sb ≠ botD :=
        Classical.byContradiction fun h =>
          hbot ⟨Classical.byContradiction fun ha0 => h (Or.inl ha0),
                Classical.byContradiction fun hb0 => h (Or.inr hb0)⟩
      rw [RawF.mkPair_eq_self _ _ hne]
      have hex : ∃ k, RawF.mkPair (sa k) (sb k) ≠ .bot :=
        Classical.byContradiction fun hall => by
          have hall' : ∀ k, RawF.mkPair (sa k) (sb k) = .bot := fun k => Classical.byContradiction fun h => hall ⟨k, h⟩
          apply hbot
          have hbot' : ∀ k, sa k = botD ∧ sb k = botD := fun k => by
            have hk := hall' k; simp only [RawF.mkPair] at hk
            split at hk
            · assumption
            · cases hk
          exact ⟨Dom.le_antisymm (Dom.sup_le sa botD ha (fun k => (hbot' k).1 ▸ Dom.le_refl _)) (Dom.bot_le _),
                 Dom.le_antisymm (Dom.sup_le sb botD hb (fun k => (hbot' k).2 ▸ Dom.le_refl _)) (Dom.bot_le _)⟩
      obtain ⟨k0, hk0⟩ := hex
      have h0 := (F Dom).le_sup _ hch k0
      have hne0 : sa k0 ≠ botD ∨ sb k0 ≠ botD :=
        Classical.byContradiction fun h => by
          have h1 : sa k0 = botD := Classical.byContradiction fun ha0 => h (Or.inl ha0)
          have h2 : sb k0 = botD := Classical.byContradiction fun hb0 => h (Or.inr hb0)
          simp [RawF.mkPair, h1, h2] at hk0
      rw [RawF.mkPair_eq_self _ _ hne0] at h0
      cases hU : (F Dom).sup (fun k => RawF.mkPair (sa k) (sb k)) with
      | pair au bu hneu =>
        change Dom.le (Dom.sup sa) au ∧ Dom.le (Dom.sup sb) bu
        exact ⟨Dom.sup_le sa au ha fun k => by
                 have hk := (F Dom).le_sup _ hch k; rw [hU] at hk
                 simp only [RawF.mkPair] at hk
                 split at hk
                 · rename_i h; rw [h.1]; exact Dom.bot_le _
                 · exact hk.1,
               Dom.sup_le sb bu hb fun k => by
                 have hk := (F Dom).le_sup _ hch k; rw [hU] at hk
                 simp only [RawF.mkPair] at hk
                 split at hk
                 · rename_i h; rw [h.2]; exact Dom.bot_le _
                 · exact hk.2⟩
      | _ => rw [hU] at h0; exact False.elim h0

-- Continuous smart-constructor combinators for any `X : OmegaCPO`

theorem foldD_sup (s : Nat → RawF Dom) (hs : (F Dom).Chain s) :
    foldD ((F Dom).sup s) = Dom.sup (fun k => foldD (s k)) :=
  foldHom.cont s hs

private theorem pair_le {A B : OmegaCPO} {a1 a2 : A.α} {b1 b2 : B.α}
    (ha : A.le a1 a2) (hb : B.le b1 b2) : (PairCPO A B).le (a1, b1) (a2, b2) := ⟨ha, hb⟩

noncomputable def tag1Hom {X : OmegaCPO} (t : Tag1) (f : ContHom X Dom) : ContHom X Dom where
  fn x := foldD (.tag1 t (f.fn x))
  mono h := foldHom.mono ⟨rfl, f.mono h⟩
  cont s hs := by
    rw [f.cont s hs, ← rawF_sup_tag1 t (fun k => f.fn (s k)) (fun k => f.mono (hs k))]
    exact foldD_sup _ (fun k => ⟨rfl, f.mono (hs k)⟩)

noncomputable def sumHom {X : OmegaCPO} (f g : ContHom X Dom) : ContHom X Dom where
  fn x := sumD (f.fn x) (g.fn x)
  mono h := foldHom.mono ⟨f.mono h, g.mono h⟩
  cont s hs := by
    change foldD (.sum (f.fn (X.sup s)) (g.fn (X.sup s))) = _
    rw [f.cont s hs, g.cont s hs, ← rawF_sup_sum _ _ (fun k => f.mono (hs k)) (fun k => g.mono (hs k))]
    exact foldD_sup _ (fun k => ⟨f.mono (hs k), g.mono (hs k)⟩)

noncomputable def triHom {X : OmegaCPO} (t : Tag3) (f g h : ContHom X Dom) : ContHom X Dom where
  fn x := foldD (.tri t (f.fn x) (g.fn x) (h.fn x))
  mono hle := foldHom.mono ⟨rfl, f.mono hle, g.mono hle, h.mono hle⟩
  cont s hs := by
    rw [f.cont s hs, g.cont s hs, h.cont s hs,
      ← rawF_sup_tri t _ _ _ (fun k => f.mono (hs k)) (fun k => g.mono (hs k)) (fun k => h.mono (hs k))]
    exact foldD_sup _ (fun k => ⟨rfl, f.mono (hs k), g.mono (hs k), h.mono (hs k)⟩)

noncomputable def famHom {X : OmegaCPO} (t : FamTag) (fa : ContHom X Dom)
    (fb : ContHom (PairCPO X Dom) Dom) : ContHom X Dom where
  fn x := foldD (.fam t (fa.fn x) (fb.curryLeft x))
  mono h := foldHom.mono ⟨rfl, fa.mono h, fun w => fb.mono ⟨h, Dom.le_refl w⟩⟩
  cont s hs := by
    have hchb : ∀ k w, Dom.le ((fb.curryLeft (s k)).fn w) ((fb.curryLeft (s (k + 1))).fn w) :=
      fun k w => fb.mono ⟨hs k, Dom.le_refl w⟩
    have hsupb : fb.curryLeft (X.sup s) = ContHom.sup (fun k => fb.curryLeft (s k)) hchb := by
      apply ContHom.ext; intro w
      have hchp : (PairCPO X Dom).Chain (fun k => (s k, w)) := fun k => ⟨hs k, Dom.le_refl w⟩
      have hc := fb.cont (fun k => (s k, w)) hchp
      have hsp : (PairCPO X Dom).sup (fun k => (s k, w)) = (X.sup s, w) :=
        Prod.ext rfl (OmegaCPO.sup_const (A := Dom) w)
      rw [hsp] at hc
      exact hc
    rw [fa.cont s hs, hsupb, ← rawF_sup_fam t _ _ (fun k => fa.mono (hs k)) hchb]
    exact foldD_sup _ (fun k => ⟨rfl, fa.mono (hs k), hchb k⟩)

noncomputable def lamHom {X : OmegaCPO} (f : ContHom (PairCPO X Dom) Dom) : ContHom X Dom where
  fn x := lamD (f.curryLeft x)
  mono h := foldHom.mono (RawF.le_mkLam (fun w => f.mono ⟨h, Dom.le_refl w⟩))
  cont s hs := by
    have hchf : ∀ k w, Dom.le ((f.curryLeft (s k)).fn w) ((f.curryLeft (s (k + 1))).fn w) :=
      fun k w => f.mono ⟨hs k, Dom.le_refl w⟩
    have hsupf : f.curryLeft (X.sup s) = ContHom.sup (fun k => f.curryLeft (s k)) hchf := by
      apply ContHom.ext; intro w
      have hchp : (PairCPO X Dom).Chain (fun k => (s k, w)) := fun k => ⟨hs k, Dom.le_refl w⟩
      have hc := f.cont (fun k => (s k, w)) hchp
      have hsp : (PairCPO X Dom).sup (fun k => (s k, w)) = (X.sup s, w) :=
        Prod.ext rfl (OmegaCPO.sup_const (A := Dom) w)
      rw [hsp] at hc
      exact hc
    change foldD (RawF.mkLam (f.curryLeft (X.sup s))) = _
    rw [hsupf, ← rawF_sup_mkLam _ hchf]
    exact foldD_sup _ (fun k => RawF.le_mkLam (hchf k))

noncomputable def pairHom {X : OmegaCPO} (f g : ContHom X Dom) : ContHom X Dom where
  fn x := pairD (f.fn x) (g.fn x)
  mono h := foldHom.mono (RawF.le_mkPair (f.mono h) (g.mono h))
  cont s hs := by
    change foldD (RawF.mkPair (f.fn (X.sup s)) (g.fn (X.sup s))) = _
    rw [f.cont s hs, g.cont s hs, ← rawF_sup_mkPair _ _ (fun k => f.mono (hs k)) (fun k => g.mono (hs k))]
    exact foldD_sup _ (fun k => RawF.le_mkPair (f.mono (hs k)) (g.mono (hs k)))

-- ---- Eliminators on `D` ----

noncomputable def appD (f x : D) : D := RawF.appF (unfoldD f) x
noncomputable def fstD (p : D) : D := RawF.fstF (unfoldD p)
noncomputable def sndD (p : D) : D := RawF.sndF (unfoldD p)

theorem appD_lamD (f : ContHom Dom Dom) (x : D) : appD (lamD f) x = f.fn x := by
  simp [appD, lamD, unfold_fold, RawF.appF_mkLam]

theorem appD_bot (x : D) : appD botD x = botD := by
  simp [appD, unfold_bot, RawF.appF]

theorem fstD_pairD (a b : D) : fstD (pairD a b) = a := by
  simp [fstD, pairD, unfold_fold, RawF.fstF_mkPair]

theorem sndD_pairD (a b : D) : sndD (pairD a b) = b := by
  simp [sndD, pairD, unfold_fold, RawF.sndF_mkPair]

theorem fstD_bot : fstD botD = botD := by
  simp [fstD, unfold_bot, RawF.fstF]

theorem sndD_bot : sndD botD = botD := by
  simp [sndD, unfold_bot, RawF.sndF]

theorem RawF.mkLam_eq_bot_or_lam {A : OmegaCPO} (f : ContHom A A) :
    RawF.mkLam f = .bot ∨ ∃ h, RawF.mkLam f = .lam f h := by
  classical
  unfold RawF.mkLam; split
  · exact Or.inl rfl
  · exact Or.inr ⟨by assumption, rfl⟩

theorem RawF.mkPair_eq_bot_or_pair {A : OmegaCPO} (a b : A.α) :
    RawF.mkPair a b = .bot ∨ ∃ h, RawF.mkPair a b = .pair a b h := by
  classical
  unfold RawF.mkPair; split
  · exact Or.inl rfl
  · rename_i h
    exact Or.inr ⟨match Classical.em (a = A.bot) with
      | .inl ha => Or.inr (fun hb => h ⟨ha, hb⟩)
      | .inr ha => Or.inl ha, rfl⟩

private theorem ite_eq_self_eq {α β : Sort _} {x : α} [Decidable (x = x)] (a b : β) :
    (if x = x then a else b) = a := by
  split
  · rfl
  · exact absurd rfl (by assumption)

theorem unfoldD_sup {s : Nat → D} (hs : Dom.Chain s) :
    unfoldD (Dom.sup s) = (F Dom).sup (fun k => unfoldD (s k)) := unfoldHom.cont s hs

theorem appF_mono {f1 f2 : RawF Dom} {x1 x2 : D} (hf : RawF.le f1 f2) (hx : Dom.le x1 x2) :
    Dom.le (RawF.appF f1 x1) (RawF.appF f2 x2) := by
  cases f1 <;> cases f2 <;> simp only [RawF.le, RawF.appF] at hf ⊢
  all_goals first
    | exact Dom.bot_le _
    | exact False.elim hf
    | exact Dom.le_trans (hf x1) (by rename_i _ _ g _; exact g.mono hx)

noncomputable def appDHom : ContHom (PairCPO Dom Dom) Dom where
  fn p := appD p.1 p.2
  mono h := appF_mono (unfoldHom.mono h.1) h.2
  cont s hs := by
    have h1 : Dom.Chain (fun k => (s k).1) := fun k => (hs k).1
    have h2 : Dom.Chain (fun k => (s k).2) := fun k => (hs k).2
    have huf : (F Dom).Chain (fun k => unfoldD (s k).1) := fun k => unfoldHom.mono (h1 k)
    change RawF.appF (unfoldD (Dom.sup (fun k => (s k).1))) (Dom.sup (fun k => (s k).2)) = _
    rw [unfoldD_sup h1]
    apply Dom.le_antisymm
    · classical
      change Dom.le (RawF.appF (RawF.sup (fun k => unfoldD (s k).1)) (Dom.sup (fun k => (s k).2))) _
      unfold RawF.sup
      have huf' : ∀ k, (unfoldD (s k).1).le (unfoldD (s (k + 1)).1) := huf
      rw [dite_eq_left huf']
      by_cases hne : ∃ k, unfoldD (s k).1 ≠ .bot
      · rw [dite_eq_left hne]; dsimp only
        let k0 := Classical.choose hne
        have hk0 : unfoldD (s k0).1 ≠ .bot := Classical.choose_spec hne
        cases hsk0 : unfoldD (s k0).1 with
        | bot => exact absurd hsk0 hk0
        | lam f0 _ =>
          change Dom.le (RawF.appF (RawF.mkLam (ContHom.sup (fun k => RawF.projLamF (unfoldD (s k).1))
            (fun k w => RawF.projLamF_mono (huf k) w))) (Dom.sup (fun k => (s k).2))) _
          rw [RawF.appF_mkLam]
          change Dom.le (Dom.sup (fun k => (RawF.projLamF (unfoldD (s k).1)).fn (Dom.sup (fun j => (s j).2)))) _
          apply Dom.sup_le _ _ (fun k => RawF.projLamF_mono (huf k) _)
          intro k
          rw [(RawF.projLamF (unfoldD (s k).1)).cont _ h2]
          apply Dom.sup_le _ _ (fun j => (RawF.projLamF (unfoldD (s k).1)).mono (h2 j))
          intro j
          let m := max k j
          have hkm : k ≤ m := Nat.le_max_left k j
          have hjm : j ≤ m := Nat.le_max_right k j
          have hle1 := RawF.projLamF_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf hkm) (s j).2
          have hle2 := (RawF.projLamF (unfoldD (s m).1)).mono (OmegaCPO.chain_le_of_le h2 hjm)
          have hle3 : Dom.le ((RawF.projLamF (unfoldD (s m).1)).fn (s m).2) (appD (s m).1 (s m).2) := by
            cases hm : unfoldD (s m).1 <;> simp [RawF.projLamF, RawF.appF, appD, ContHom.bot, ContHom.const, hm, Dom.bot_le, Dom.le_refl]
          exact Dom.le_trans (Dom.le_trans hle1 hle2)
            (Dom.le_trans hle3 (Dom.le_sup (fun i => appD (s i).1 (s i).2)
              (fun i => appF_mono (unfoldHom.mono (hs i).1) (hs i).2) m))
        | pair _ _ _ => dsimp only; rcases RawF.mkPair_eq_bot_or_pair _ _ with h | ⟨_, h⟩ <;> (rw [h]; exact Dom.bot_le _)
        | _ => exact Dom.bot_le _
      · rw [dite_eq_right hne]; exact Dom.bot_le _
    · exact Dom.sup_le _ _ (fun i => appF_mono (unfoldHom.mono (hs i).1) (hs i).2)
        (fun i => appF_mono ((F Dom).le_sup _ huf i) (Dom.le_sup _ h2 i))

noncomputable def fstDHom : ContHom Dom Dom where
  fn := fstD
  mono h := RawF.fstF_mono (unfoldHom.mono h)
  cont s hs := by
    have huf : (F Dom).Chain (fun k => unfoldD (s k)) := fun k => unfoldHom.mono (hs k)
    change RawF.fstF (unfoldD (Dom.sup s)) = _
    rw [unfoldD_sup hs]
    apply Dom.le_antisymm
    · classical
      change Dom.le (RawF.fstF (RawF.sup (fun k => unfoldD (s k)))) _
      unfold RawF.sup
      have huf' : ∀ k, (unfoldD (s k)).le (unfoldD (s (k + 1))) := huf
      rw [dite_eq_left huf']
      by_cases hne : ∃ k, unfoldD (s k) ≠ .bot
      · rw [dite_eq_left hne]; dsimp only
        let k0 := Classical.choose hne
        have hk0 : unfoldD (s k0) ≠ .bot := Classical.choose_spec hne
        cases hsk0 : unfoldD (s k0) with
        | bot => exact absurd hsk0 hk0
        | pair _ _ _ =>
          change Dom.le (RawF.fstF (RawF.mkPair (Dom.sup (fun k => RawF.fstF (unfoldD (s k))))
            (Dom.sup (fun k => RawF.sndF (unfoldD (s k)))))) _
          rw [RawF.fstF_mkPair]; exact Dom.le_refl _
        | lam _ _ => dsimp only; rcases RawF.mkLam_eq_bot_or_lam _ with h | ⟨_, h⟩ <;> (rw [h]; exact Dom.bot_le _)
        | _ => exact Dom.bot_le _
      · rw [dite_eq_right hne]; exact Dom.bot_le _
    · exact Dom.sup_le _ _ (fun k => RawF.fstF_mono (huf k))
        (fun k => RawF.fstF_mono ((F Dom).le_sup _ huf k))

noncomputable def sndDHom : ContHom Dom Dom where
  fn := sndD
  mono h := RawF.sndF_mono (unfoldHom.mono h)
  cont s hs := by
    have huf : (F Dom).Chain (fun k => unfoldD (s k)) := fun k => unfoldHom.mono (hs k)
    change RawF.sndF (unfoldD (Dom.sup s)) = _
    rw [unfoldD_sup hs]
    apply Dom.le_antisymm
    · classical
      change Dom.le (RawF.sndF (RawF.sup (fun k => unfoldD (s k)))) _
      unfold RawF.sup
      have huf' : ∀ k, (unfoldD (s k)).le (unfoldD (s (k + 1))) := huf
      rw [dite_eq_left huf']
      by_cases hne : ∃ k, unfoldD (s k) ≠ .bot
      · rw [dite_eq_left hne]; dsimp only
        let k0 := Classical.choose hne
        have hk0 : unfoldD (s k0) ≠ .bot := Classical.choose_spec hne
        cases hsk0 : unfoldD (s k0) with
        | bot => exact absurd hsk0 hk0
        | pair _ _ _ =>
          change Dom.le (RawF.sndF (RawF.mkPair (Dom.sup (fun k => RawF.fstF (unfoldD (s k))))
            (Dom.sup (fun k => RawF.sndF (unfoldD (s k)))))) _
          rw [RawF.sndF_mkPair]; exact Dom.le_refl _
        | lam _ _ => dsimp only; rcases RawF.mkLam_eq_bot_or_lam _ with h | ⟨_, h⟩ <;> (rw [h]; exact Dom.bot_le _)
        | _ => exact Dom.bot_le _
      · rw [dite_eq_right hne]; exact Dom.bot_le _
    · exact Dom.sup_le _ _ (fun k => RawF.sndF_mono (huf k))
        (fun k => RawF.sndF_mono ((F Dom).le_sup _ huf k))

/-- Helper: strict continuous case-analysis on `unfoldD (s x)` over a fixed `X : OmegaCPO`.
    Given `body : X.α → RawF Dom → D` that is `botD` on `.bot` and continuous on each
    matching constructor, `matchUnfold` builds a `ContHom X Dom`. -/
noncomputable def caseHom {X : OmegaCPO}
    (cl cr : ContHom (PairCPO X Dom) Dom) (scrut : ContHom X Dom) : ContHom X Dom where
  fn x := match unfoldD (scrut.fn x) with
    | .tag1 .inl a => cl.fn (x, a)
    | .tag1 .inr b => cr.fn (x, b)
    | _ => botD
  mono {x y} h := by
    have hs : RawF.le (unfoldD (scrut.fn x)) (unfoldD (scrut.fn y)) := unfoldHom.mono (scrut.mono h)
    cases h1 : unfoldD (scrut.fn x) <;> cases h2 : unfoldD (scrut.fn y) <;>
      rw [h1, h2] at hs <;> dsimp only [RawF.le] at hs
    all_goals first
      | exact Dom.bot_le _
      | exact False.elim hs
      | (obtain ⟨rfl, ha⟩ := hs; rename_i t _ _
         cases t <;> first | exact Dom.bot_le _ | exact cl.mono ⟨h, ha⟩ | exact cr.mono ⟨h, ha⟩)
  cont s hs := by
    have huf : (F Dom).Chain (fun k => unfoldD (scrut.fn (s k))) :=
      fun k => unfoldHom.mono (scrut.mono (hs k))
    have hch : Dom.Chain (fun k => match unfoldD (scrut.fn (s k)) with
        | .tag1 .inl a => cl.fn (s k, a) | .tag1 .inr b => cr.fn (s k, b) | _ => botD) := fun k => by
      have hle : RawF.le (unfoldD (scrut.fn (s k))) (unfoldD (scrut.fn (s (k + 1)))) := huf k
      dsimp only
      cases h1 : unfoldD (scrut.fn (s k)) <;> cases h2 : unfoldD (scrut.fn (s (k + 1))) <;>
        rw [h1, h2] at hle <;> dsimp only [RawF.le] at hle
      all_goals first
        | exact Dom.bot_le _
        | exact False.elim hle
        | (obtain ⟨rfl, ha⟩ := hle; rename_i t _ _
           cases t <;> first | exact Dom.bot_le _ | exact cl.mono ⟨hs k, ha⟩ | exact cr.mono ⟨hs k, ha⟩)
    rw [scrut.cont s hs, unfoldD_sup (fun k => scrut.mono (hs k))]
    apply Dom.le_antisymm
    · classical
      change Dom.le (match RawF.sup (fun k => unfoldD (scrut.fn (s k))) with
        | .tag1 .inl a => cl.fn (X.sup s, a) | .tag1 .inr b => cr.fn (X.sup s, b) | _ => botD) _
      unfold RawF.sup
      have huf' : ∀ k, (unfoldD (scrut.fn (s k))).le (unfoldD (scrut.fn (s (k + 1)))) := huf
      rw [dite_eq_left huf']
      by_cases hne : ∃ k, unfoldD (scrut.fn (s k)) ≠ .bot
      · rw [dite_eq_left hne]; dsimp only
        let k0 := Classical.choose hne
        have hk0 : unfoldD (scrut.fn (s k0)) ≠ .bot := Classical.choose_spec hne
        cases hsk0 : unfoldD (scrut.fn (s k0)) with
        | bot => exact absurd hsk0 hk0
        | tag1 t a0 =>
          cases t with
          | inl =>
            change Dom.le (cl.fn (X.sup s, Dom.sup (fun k => RawF.projTag1 (unfoldD (scrut.fn (s k)))))) _
            have hchp : (PairCPO X Dom).Chain (fun k => (s k, RawF.projTag1 (unfoldD (scrut.fn (s k))))) :=
              fun k => ⟨hs k, RawF.projTag1_mono (huf k)⟩
            have hc := cl.cont _ hchp
            change cl.fn (X.sup s, Dom.sup (fun k => RawF.projTag1 (unfoldD (scrut.fn (s k))))) = _ at hc
            rw [hc]
            apply Dom.sup_le _ _ (fun k => cl.mono (hchp k))
            intro k
            let m := max k k0
            have hkm : k ≤ m := Nat.le_max_left k k0
            have hk0m : k0 ≤ m := Nat.le_max_right k k0
            have hle0 := OmegaCPO.chain_le_of_le (C := F Dom) huf hk0m
            rw [hsk0] at hle0
            cases hsm : unfoldD (scrut.fn (s m)) with
            | tag1 tm am =>
              rw [hsm] at hle0; obtain ⟨rfl, _⟩ := hle0
              have hcl := cl.mono (show (PairCPO X Dom).le (s k, RawF.projTag1 (unfoldD (scrut.fn (s k))))
                (s m, RawF.projTag1 (unfoldD (scrut.fn (s m)))) from
                ⟨OmegaCPO.chain_le_of_le hs hkm, RawF.projTag1_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf hkm)⟩)
              have hle_sup := Dom.le_sup _ hch m
              simp only [hsm, RawF.projTag1] at hcl hle_sup
              exact Dom.le_trans hcl hle_sup
            | _ => rw [hsm] at hle0; exact False.elim hle0
          | inr =>
            change Dom.le (cr.fn (X.sup s, Dom.sup (fun k => RawF.projTag1 (unfoldD (scrut.fn (s k)))))) _
            have hchp : (PairCPO X Dom).Chain (fun k => (s k, RawF.projTag1 (unfoldD (scrut.fn (s k))))) :=
              fun k => ⟨hs k, RawF.projTag1_mono (huf k)⟩
            have hc := cr.cont _ hchp
            change cr.fn (X.sup s, Dom.sup (fun k => RawF.projTag1 (unfoldD (scrut.fn (s k))))) = _ at hc
            rw [hc]
            apply Dom.sup_le _ _ (fun k => cr.mono (hchp k))
            intro k
            let m := max k k0
            have hkm : k ≤ m := Nat.le_max_left k k0
            have hk0m : k0 ≤ m := Nat.le_max_right k k0
            have hle0 := OmegaCPO.chain_le_of_le (C := F Dom) huf hk0m
            rw [hsk0] at hle0
            cases hsm : unfoldD (scrut.fn (s m)) with
            | tag1 tm am =>
              rw [hsm] at hle0; obtain ⟨rfl, _⟩ := hle0
              have hcr := cr.mono (show (PairCPO X Dom).le (s k, RawF.projTag1 (unfoldD (scrut.fn (s k))))
                (s m, RawF.projTag1 (unfoldD (scrut.fn (s m)))) from
                ⟨OmegaCPO.chain_le_of_le hs hkm, RawF.projTag1_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf hkm)⟩)
              have hle_sup := Dom.le_sup _ hch m
              simp only [hsm, RawF.projTag1] at hcr hle_sup
              exact Dom.le_trans hcr hle_sup
            | _ => rw [hsm] at hle0; exact False.elim hle0
          | _ => exact Dom.bot_le _
        | lam _ _ => dsimp only; rcases RawF.mkLam_eq_bot_or_lam _ with h | ⟨_, h⟩ <;> (rw [h]; exact Dom.bot_le _)
        | pair _ _ _ => dsimp only; rcases RawF.mkPair_eq_bot_or_pair _ _ with h | ⟨_, h⟩ <;> (rw [h]; exact Dom.bot_le _)
        | _ => exact Dom.bot_le _
      · rw [dite_eq_right hne]; exact Dom.bot_le _
    · apply Dom.sup_le _ _ hch
      intro k
      have hle : RawF.le (unfoldD (scrut.fn (s k))) ((F Dom).sup (fun j => unfoldD (scrut.fn (s j)))) :=
        (F Dom).le_sup _ huf k
      cases hsk : unfoldD (scrut.fn (s k)) <;>
        cases hsu : (F Dom).sup (fun j => unfoldD (scrut.fn (s j))) <;>
        rw [hsk, hsu] at hle <;> dsimp only [RawF.le] at hle
      all_goals first
        | exact Dom.bot_le _
        | exact False.elim hle
        | (obtain ⟨rfl, ha⟩ := hle; rename_i t _ _
           cases t <;> (first | exact Dom.bot_le _ | exact cl.mono ⟨X.le_sup s hs k, ha⟩ | exact cr.mono ⟨X.le_sup s hs k, ha⟩))

-- ---- `elimNatHom` via step approximations `elimNatHom_k` ----

noncomputable def elimNatStep {X : OmegaCPO}
    (base : ContHom X Dom) (step : ContHom (PairCPO (PairCPO X Dom) Dom) Dom)
    (rec_ : ContHom (PairCPO X Dom) Dom) : ContHom (PairCPO X Dom) Dom where
  fn p := match unfoldD p.2 with
    | .atom .zero => base.fn p.1
    | .tag1 .succ k => step.fn ((p.1, k), rec_.fn (p.1, k))
    | _ => botD
  mono {p q} h := by
    have hs : RawF.le (unfoldD p.2) (unfoldD q.2) := unfoldHom.mono h.2
    cases h1 : unfoldD p.2 <;> cases h2 : unfoldD q.2 <;>
      rw [h1, h2] at hs <;> dsimp only [RawF.le] at hs
    all_goals first
      | exact Dom.bot_le _
      | exact False.elim hs
      | (subst hs; rename_i t; cases t <;> first | exact Dom.bot_le _ | exact base.mono h.1)
      | (obtain ⟨rfl, hk⟩ := hs; rename_i t _ _
         cases t <;> first | exact Dom.bot_le _ | exact step.mono ⟨⟨h.1, hk⟩, rec_.mono ⟨h.1, hk⟩⟩)
  cont s hs := by
    have h1 : X.Chain (fun k => (s k).1) := fun k => (hs k).1
    have h2 : Dom.Chain (fun k => (s k).2) := fun k => (hs k).2
    have huf : (F Dom).Chain (fun k => unfoldD (s k).2) := fun k => unfoldHom.mono (h2 k)
    have hch : Dom.Chain (fun k => match unfoldD (s k).2 with
        | .atom .zero => base.fn (s k).1
        | .tag1 .succ n => step.fn (((s k).1, n), rec_.fn ((s k).1, n))
        | _ => botD) := fun k => by
      have hle : RawF.le (unfoldD (s k).2) (unfoldD (s (k + 1)).2) := huf k
      dsimp only
      cases ha : unfoldD (s k).2 <;> cases hb : unfoldD (s (k + 1)).2 <;>
        rw [ha, hb] at hle <;> dsimp only [RawF.le] at hle
      all_goals first
        | exact Dom.bot_le _
        | exact False.elim hle
        | (subst hle; rename_i t; cases t <;> first | exact Dom.bot_le _ | exact base.mono (h1 k))
        | (obtain ⟨rfl, hn⟩ := hle; rename_i t _ _
           cases t <;> first | exact Dom.bot_le _ | exact step.mono ⟨⟨h1 k, hn⟩, rec_.mono ⟨h1 k, hn⟩⟩)
    change (match unfoldD (Dom.sup (fun k => (s k).2)) with
      | .atom .zero => base.fn (X.sup (fun k => (s k).1))
      | .tag1 .succ n => step.fn ((X.sup (fun k => (s k).1), n), rec_.fn (X.sup (fun k => (s k).1), n))
      | _ => botD) = _
    rw [unfoldD_sup h2]
    apply Dom.le_antisymm
    · classical
      change Dom.le (match RawF.sup (fun k => unfoldD (s k).2) with
        | .atom .zero => base.fn (X.sup (fun k => (s k).1))
        | .tag1 .succ n => step.fn ((X.sup (fun k => (s k).1), n), rec_.fn (X.sup (fun k => (s k).1), n))
        | _ => botD) _
      unfold RawF.sup
      have huf' : ∀ k, (unfoldD (s k).2).le (unfoldD (s (k + 1)).2) := huf
      rw [dite_eq_left huf']
      by_cases hne : ∃ k, unfoldD (s k).2 ≠ .bot
      · rw [dite_eq_left hne]; dsimp only
        let k0 := Classical.choose hne
        have hk0 : unfoldD (s k0).2 ≠ .bot := Classical.choose_spec hne
        cases hsk0 : unfoldD (s k0).2 with
        | bot => exact absurd hsk0 hk0
        | atom t =>
          cases t with
          | zero =>
            rw [base.cont _ h1]
            apply Dom.sup_le _ _ (fun k => base.mono (h1 k))
            intro k
            let m := max k k0
            have hle0 := OmegaCPO.chain_le_of_le (C := F Dom) huf (Nat.le_max_right k k0)
            rw [hsk0] at hle0
            cases hsm : unfoldD (s m).2 with
            | atom tm =>
              rw [hsm] at hle0; subst hle0
              have hb := base.mono (OmegaCPO.chain_le_of_le h1 (Nat.le_max_left k k0))
              have hls := Dom.le_sup _ hch m
              simp only [hsm] at hls
              exact Dom.le_trans hb hls
            | _ => rw [hsm] at hle0; exact False.elim hle0
          | _ => exact Dom.bot_le _
        | tag1 t a0 =>
          cases t with
          | succ =>
            let argChain : Nat → (PairCPO X Dom).α := fun k => ((s k).1, RawF.projTag1 (unfoldD (s k).2))
            have hcha : (PairCPO X Dom).Chain argChain := fun k => ⟨h1 k, RawF.projTag1_mono (huf k)⟩
            have hch3 : (PairCPO (PairCPO X Dom) Dom).Chain (fun k => (argChain k, rec_.fn (argChain k))) :=
              fun k => ⟨hcha k, rec_.mono (hcha k)⟩
            have hc := step.cont _ hch3
            have hsupa : (PairCPO X Dom).sup argChain = (X.sup (fun k => (s k).1), Dom.sup (fun k => RawF.projTag1 (unfoldD (s k).2))) := rfl
            have hsupr : Dom.sup (fun k => rec_.fn (argChain k)) = rec_.fn ((PairCPO X Dom).sup argChain) :=
              (rec_.cont argChain hcha).symm
            change step.fn ((PairCPO X Dom).sup argChain, Dom.sup (fun k => rec_.fn (argChain k))) = _ at hc
            rw [hsupr, hsupa] at hc
            change Dom.le (step.fn ((X.sup (fun k => (s k).1), Dom.sup (fun k => RawF.projTag1 (unfoldD (s k).2))),
              rec_.fn (X.sup (fun k => (s k).1), Dom.sup (fun k => RawF.projTag1 (unfoldD (s k).2))))) _
            rw [hc]
            apply Dom.sup_le _ _ (fun k => step.mono (hch3 k))
            intro k
            let m := max k k0
            have hle0 := OmegaCPO.chain_le_of_le (C := F Dom) huf (Nat.le_max_right k k0)
            rw [hsk0] at hle0
            cases hsm : unfoldD (s m).2 with
            | tag1 tm nm =>
              rw [hsm] at hle0; obtain ⟨rfl, _⟩ := hle0
              have hle_a : (PairCPO X Dom).le (argChain k) ((s m).1, nm) := by
                have hkm := Nat.le_max_left k k0
                refine ⟨OmegaCPO.chain_le_of_le h1 hkm, ?_⟩
                have hpt : Dom.le (RawF.projTag1 (unfoldD (s k).2)) (RawF.projTag1 (unfoldD (s m).2)) :=
                  RawF.projTag1_mono (huf.le_of_le hkm)
                rw [hsm] at hpt; exact hpt
              have hst := step.mono (show (PairCPO (PairCPO X Dom) Dom).le (argChain k, rec_.fn (argChain k)) (((s m).1, nm), rec_.fn ((s m).1, nm)) from
                ⟨hle_a, rec_.mono hle_a⟩)
              have hls := Dom.le_sup _ hch m
              simp only [hsm] at hls
              exact Dom.le_trans hst hls
            | _ => rw [hsm] at hle0; exact False.elim hle0
          | _ => exact Dom.bot_le _
        | lam _ _ => dsimp only; rcases RawF.mkLam_eq_bot_or_lam _ with h | ⟨_, h⟩ <;> (rw [h]; exact Dom.bot_le _)
        | pair _ _ _ => dsimp only; rcases RawF.mkPair_eq_bot_or_pair _ _ with h | ⟨_, h⟩ <;> (rw [h]; exact Dom.bot_le _)
        | _ => exact Dom.bot_le _
      · rw [dite_eq_right hne]; exact Dom.bot_le _
    · apply Dom.sup_le _ _ hch
      intro k
      have hle : RawF.le (unfoldD (s k).2) ((F Dom).sup (fun j => unfoldD (s j).2)) := (F Dom).le_sup _ huf k
      cases hsk : unfoldD (s k).2 <;>
        cases hsu : (F Dom).sup (fun j => unfoldD (s j).2) <;>
        rw [hsk, hsu] at hle <;> dsimp only [RawF.le] at hle
      all_goals first
        | exact Dom.bot_le _
        | exact False.elim hle
        | (subst hle; rename_i t; cases t <;> (first | exact Dom.bot_le _ | exact base.mono (X.le_sup _ h1 k)))
        | (obtain ⟨rfl, hn⟩ := hle; rename_i t _ _
           cases t <;> (first | exact Dom.bot_le _ | exact step.mono ⟨⟨X.le_sup _ h1 k, hn⟩, rec_.mono ⟨X.le_sup _ h1 k, hn⟩⟩))

noncomputable def elimNatHom_k {X : OmegaCPO}
    (base : ContHom X Dom) (step : ContHom (PairCPO (PairCPO X Dom) Dom) Dom) :
    Nat → ContHom (PairCPO X Dom) Dom
  | 0 => ContHom.bot (PairCPO X Dom) Dom
  | k + 1 => elimNatStep base step (elimNatHom_k base step k)

theorem elimNatHom_k_mono {X : OmegaCPO}
    (base : ContHom X Dom) (step : ContHom (PairCPO (PairCPO X Dom) Dom) Dom) :
    ∀ k p, Dom.le ((elimNatHom_k base step k).fn p) ((elimNatHom_k base step (k + 1)).fn p)
  | 0, _ => Dom.bot_le _
  | k + 1, p => by
    simp only [elimNatHom_k, elimNatStep]
    cases unfoldD p.2 with
    | atom t => cases t <;> exact Dom.le_refl _
    | tag1 t n =>
      cases t with
      | succ => exact step.mono ⟨⟨X.le_refl p.1, Dom.le_refl n⟩, elimNatHom_k_mono base step k (p.1, n)⟩
      | _ => exact Dom.bot_le _
    | _ => exact Dom.bot_le _

noncomputable def elimNatHom {X : OmegaCPO}
    (base : ContHom X Dom) (step : ContHom (PairCPO (PairCPO X Dom) Dom) Dom) :
    ContHom (PairCPO X Dom) Dom :=
  ContHom.sup (elimNatHom_k base step) (elimNatHom_k_mono base step)

theorem elimNatHom_unfold {X : OmegaCPO}
    (base : ContHom X Dom) (step : ContHom (PairCPO (PairCPO X Dom) Dom) Dom) (x : X.α) (n : D) :
    (elimNatHom base step).fn (x, n) =
      match unfoldD n with
      | .atom .zero => base.fn x
      | .tag1 .succ m => step.fn ((x, m), (elimNatHom base step).fn (x, m))
      | _ => botD := by
  have hsh := (OmegaCPO.sup_shift (fun k => elimNatHom_k_mono base step k (x, n))).symm
  change Dom.sup (fun k => (elimNatHom_k base step k).fn (x, n)) = _
  rw [hsh]
  cases hn : unfoldD n with
  | atom t =>
    cases t with
    | zero =>
      have hconst : (fun k => (elimNatHom_k base step (k + 1)).fn (x, n)) = fun _ => base.fn x := by
        funext k; simp [elimNatHom_k, elimNatStep, hn]
      rw [hconst, OmegaCPO.sup_const]
    | _ =>
      have hconst : (fun k => (elimNatHom_k base step (k + 1)).fn (x, n)) = fun _ => botD := by
        funext k; simp [elimNatHom_k, elimNatStep, hn]
      rw [hconst, OmegaCPO.sup_const]
  | tag1 t m =>
    cases t with
    | succ =>
      have heq : (fun k => (elimNatHom_k base step (k + 1)).fn (x, n)) =
          fun k => step.fn ((x, m), (elimNatHom_k base step k).fn (x, m)) := by
        funext k; simp [elimNatHom_k, elimNatStep, hn]
      rw [heq]
      have hch : (PairCPO (PairCPO X Dom) Dom).Chain (fun k => ((x, m), (elimNatHom_k base step k).fn (x, m))) :=
        fun k => ⟨⟨X.le_refl x, Dom.le_refl m⟩, elimNatHom_k_mono base step k (x, m)⟩
      have hc := step.cont _ hch
      have hsp : (PairCPO (PairCPO X Dom) Dom).sup (fun k => ((x, m), (elimNatHom_k base step k).fn (x, m))) =
          ((x, m), (elimNatHom base step).fn (x, m)) :=
        Prod.ext (Prod.ext (OmegaCPO.sup_const x) (OmegaCPO.sup_const m)) rfl
      rw [hsp] at hc
      exact hc.symm
    | _ =>
      have hconst : (fun k => (elimNatHom_k base step (k + 1)).fn (x, n)) = fun _ => botD := by
        funext k; simp [elimNatHom_k, elimNatStep, hn]
      rw [hconst, OmegaCPO.sup_const]
  | _ =>
    have hconst : (fun k => (elimNatHom_k base step (k + 1)).fn (x, n)) = fun _ => botD := by
      funext k; simp [elimNatHom_k, elimNatStep, hn]
    rw [hconst, OmegaCPO.sup_const]

theorem elimNatHom_zero {X : OmegaCPO}
    (base : ContHom X Dom) (step : ContHom (PairCPO (PairCPO X Dom) Dom) Dom) (x : X.α) :
    (elimNatHom base step).fn (x, zeroD) = base.fn x := by
  rw [elimNatHom_unfold]; simp [zeroD, unfold_fold]

theorem elimNatHom_succ {X : OmegaCPO}
    (base : ContHom X Dom) (step : ContHom (PairCPO (PairCPO X Dom) Dom) Dom) (x : X.α) (m : D) :
    (elimNatHom base step).fn (x, succD m) = step.fn ((x, m), (elimNatHom base step).fn (x, m)) := by
  rw [elimNatHom_unfold]; simp [succD, unfold_fold]

-- ---- `vecD`, `finD`, and `nthNoLen` ----

noncomputable def vecDHom (l : Level) : ContHom (PairCPO Dom Dom) Dom :=
  elimNatHom (ContHom.const Dom (unitD l))
    (famHom .sigma (ContHom.fst.comp ContHom.fst) (ContHom.snd.comp ContHom.fst))

noncomputable def vecD (l : Level) (elem len : D) : D := (vecDHom l).fn (elem, len)

theorem vecD_zero (l : Level) (elem : D) : vecD l elem zeroD = unitD l :=
  elimNatHom_zero _ _ elem

theorem vecD_succ (l : Level) (elem n : D) :
    vecD l elem (succD n) = sigmaD elem (ContHom.const Dom (vecD l elem n)) := by
  unfold vecD vecDHom
  rw [elimNatHom_succ]
  rfl

theorem vecD_bot (l : Level) (elem : D) : vecD l elem botD = botD := by
  unfold vecD vecDHom; rw [elimNatHom_unfold, unfold_bot]

private noncomputable def finBase : ContHom unitCPO Dom := ContHom.const unitCPO (emptyD 0)
private noncomputable def finStep : ContHom (PairCPO (PairCPO unitCPO Dom) Dom) Dom :=
  sumHom (ContHom.const (PairCPO (PairCPO unitCPO Dom) Dom) (unitD 0)) ContHom.snd

noncomputable def finDHom : ContHom Dom Dom :=
  (elimNatHom finBase finStep).comp ((ContHom.const Dom ()).pair (ContHom.id Dom))

noncomputable def finD (len : D) : D := finDHom.fn len

theorem finD_zero : finD zeroD = emptyD 0 := elimNatHom_zero finBase finStep ()
theorem finD_succ (n : D) : finD (succD n) = sumD (unitD 0) (finD n) := elimNatHom_succ finBase finStep () n
theorem finD_bot : finD botD = botD := by
  change (elimNatHom finBase finStep).fn ((), botD) = botD
  rw [elimNatHom_unfold finBase finStep () botD, unfold_bot]

noncomputable def nthNoLen_k : Nat → ContHom (PairCPO Dom Dom) Dom
  | 0 => ContHom.bot (PairCPO Dom Dom) Dom
  | k + 1 =>
    caseHom
      (fstDHom.comp (ContHom.fst.comp ContHom.fst))
      ((nthNoLen_k k).comp ((sndDHom.comp (ContHom.fst.comp ContHom.fst)).pair ContHom.snd))
      ContHom.snd

theorem nthNoLen_k_mono : ∀ k p, Dom.le ((nthNoLen_k k).fn p) ((nthNoLen_k (k + 1)).fn p)
  | 0, _ => Dom.bot_le _
  | k + 1, p => by
    simp only [nthNoLen_k, caseHom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd]
    cases unfoldD p.2 with
    | tag1 t a =>
      cases t with
      | inl => exact Dom.le_refl _
      | inr => exact nthNoLen_k_mono k (sndD p.1, a)
      | _ => exact Dom.bot_le _
    | _ => exact Dom.bot_le _

noncomputable def nthNoLenHom : ContHom (PairCPO Dom Dom) Dom :=
  ContHom.sup nthNoLen_k nthNoLen_k_mono

noncomputable def nthNoLen (cs idx : D) : D := nthNoLenHom.fn (cs, idx)

theorem nthNoLen_unfold (cs idx : D) :
    nthNoLen cs idx = match unfoldD idx with
      | .tag1 .inl _ => fstD cs
      | .tag1 .inr i => nthNoLen (sndD cs) i
      | _ => botD := by
  unfold nthNoLen nthNoLenHom
  change Dom.sup (fun k => (nthNoLen_k k).fn (cs, idx)) = _
  rw [← OmegaCPO.sup_shift (fun k => nthNoLen_k_mono k (cs, idx))]
  cases h : unfoldD idx with
  | tag1 t a =>
    cases t with
    | inl =>
      have heq : (fun k => (nthNoLen_k (k + 1)).fn (cs, idx)) = fun _ => fstD cs := by
        funext k; simp [nthNoLen_k, caseHom, h, ContHom.comp, ContHom.fst, ContHom.snd, fstDHom]
      rw [heq, OmegaCPO.sup_const]
    | inr =>
      have heq : (fun k => (nthNoLen_k (k + 1)).fn (cs, idx)) = fun k => (nthNoLen_k k).fn (sndD cs, a) := by
        funext k; simp [nthNoLen_k, caseHom, h, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, sndDHom]
      rw [heq]; rfl
    | _ =>
      have heq : (fun k => (nthNoLen_k (k + 1)).fn (cs, idx)) = fun _ => botD := by
        funext k; simp [nthNoLen_k, caseHom, h, ContHom.snd]
      rw [heq, OmegaCPO.sup_const]
  | _ =>
    have heq : (fun k => (nthNoLen_k (k + 1)).fn (cs, idx)) = fun _ => botD := by
      funext k; simp [nthNoLen_k, caseHom, h, ContHom.snd]
    rw [heq, OmegaCPO.sup_const]

theorem nthNoLen_bot_right (cs : D) : nthNoLen cs botD = botD := by
  rw [nthNoLen_unfold, unfold_bot]

theorem nthNoLen_bot_left (idx : D) : nthNoLen botD idx = botD := by
  apply Dom.le_antisymm _ (Dom.bot_le _)
  unfold nthNoLen nthNoLenHom
  apply Dom.sup_le _ botD (fun k => nthNoLen_k_mono k (botD, idx))
  intro k
  induction k generalizing idx with
  | zero => exact Dom.le_refl _
  | succ k ih =>
    simp only [nthNoLen_k, caseHom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, fstDHom, sndDHom]
    cases unfoldD idx with
    | tag1 t a =>
      cases t with
      | inl => rw [fstD_bot]; exact Dom.le_refl _
      | inr => rw [sndD_bot]; exact ih a
      | _ => exact Dom.le_refl _
    | _ => exact Dom.le_refl _

-- ---- `elimWHom` and `elimWfHom` ----

noncomputable def elimWStep {X : OmegaCPO}
    (step : ContHom (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom) Dom)
    (rec_ : ContHom (PairCPO X Dom) Dom) : ContHom (PairCPO X Dom) Dom where
  fn p := match unfoldD p.2 with
    | .fam .sup a f =>
      let fv := f.fn botD
      let ih := lamD (rec_.comp ((ContHom.const Dom p.1).pair (appDHom.curryLeft fv)))
      step.fn (((p.1, a), fv), ih)
    | _ => botD
  mono {p q} h := by
    have hs : RawF.le (unfoldD p.2) (unfoldD q.2) := unfoldHom.mono h.2
    cases h1 : unfoldD p.2 <;> cases h2 : unfoldD q.2 <;>
      rw [h1, h2] at hs <;> dsimp only [RawF.le] at hs
    all_goals first
      | exact Dom.bot_le _
      | exact False.elim hs
      | (obtain ⟨rfl, ha, hf⟩ := hs; rename_i t _ _ _ _
         cases t <;> first | exact Dom.bot_le _ |
         (have hfv := hf botD
          have hih : Dom.le
              (lamD (rec_.comp ((ContHom.const Dom p.1).pair (appDHom.curryLeft _))))
              (lamD (rec_.comp ((ContHom.const Dom q.1).pair (appDHom.curryLeft _)))) :=
            foldHom.mono (RawF.le_mkLam fun w => rec_.mono ⟨h.1, appDHom.mono ⟨hfv, Dom.le_refl w⟩⟩)
          exact step.mono ⟨⟨⟨h.1, ha⟩, hfv⟩, hih⟩))
  cont s hs := by
    have h1 : X.Chain (fun k => (s k).1) := fun k => (hs k).1
    have h2 : Dom.Chain (fun k => (s k).2) := fun k => (hs k).2
    have huf : (F Dom).Chain (fun k => unfoldD (s k).2) := fun k => unfoldHom.mono (h2 k)
    let evalK : Nat → D := fun k => match unfoldD (s k).2 with
      | .fam .sup a f =>
        step.fn ((((s k).1, a), f.fn botD),
          lamD (rec_.comp ((ContHom.const Dom (s k).1).pair (appDHom.curryLeft (f.fn botD)))))
      | _ => botD
    have hch : Dom.Chain evalK := fun k => by
      have hle : RawF.le (unfoldD (s k).2) (unfoldD (s (k + 1)).2) := huf k
      dsimp only [evalK]
      cases ha : unfoldD (s k).2 <;> cases hb : unfoldD (s (k + 1)).2 <;>
        rw [ha, hb] at hle <;> dsimp only [RawF.le] at hle
      all_goals first
        | exact Dom.bot_le _
        | exact False.elim hle
        | (obtain ⟨rfl, ha', hf'⟩ := hle; rename_i t _ _ _ _
           cases t <;> first | exact Dom.bot_le _ |
           (have hfv := hf' botD
            exact step.mono ⟨⟨⟨h1 k, ha'⟩, hfv⟩,
              foldHom.mono (RawF.le_mkLam fun w => rec_.mono ⟨h1 k, appDHom.mono ⟨hfv, Dom.le_refl w⟩⟩)⟩))
    change (match unfoldD (Dom.sup (fun k => (s k).2)) with
      | .fam .sup a f =>
        step.fn (((X.sup (fun k => (s k).1), a), f.fn botD),
          lamD (rec_.comp ((ContHom.const Dom (X.sup (fun k => (s k).1))).pair (appDHom.curryLeft (f.fn botD)))))
      | _ => botD) = Dom.sup evalK
    rw [unfoldD_sup h2]
    apply Dom.le_antisymm
    · classical
      change Dom.le (match RawF.sup (fun k => unfoldD (s k).2) with
        | .fam .sup a f =>
          step.fn (((X.sup (fun k => (s k).1), a), f.fn botD),
            lamD (rec_.comp ((ContHom.const Dom (X.sup (fun k => (s k).1))).pair (appDHom.curryLeft (f.fn botD)))))
        | _ => botD) (Dom.sup evalK)
      unfold RawF.sup
      have huf' : ∀ k, (unfoldD (s k).2).le (unfoldD (s (k + 1)).2) := huf
      rw [dite_eq_left huf']
      by_cases hne : ∃ k, unfoldD (s k).2 ≠ .bot
      · rw [dite_eq_left hne]; dsimp only
        let k0 := Classical.choose hne
        have hk0 : unfoldD (s k0).2 ≠ .bot := Classical.choose_spec hne
        cases hsk0 : unfoldD (s k0).2 with
        | bot => exact absurd hsk0 hk0
        | fam t a0 f0 =>
          cases t with
          | sup =>
            let aC : Nat → D := fun k => RawF.projFamA (unfoldD (s k).2)
            let fC : Nat → D := fun k => (RawF.projFamB (unfoldD (s k).2)).fn botD
            have haC : Dom.Chain aC := fun k => RawF.projFamA_mono (huf k)
            have hfC : Dom.Chain fC := fun k => RawF.projFamB_mono (huf k) botD
            let ihF : Nat → ContHom Dom Dom := fun k =>
              rec_.comp ((ContHom.const Dom (s k).1).pair (appDHom.curryLeft (fC k)))
            have hihF : ∀ k w, Dom.le ((ihF k).fn w) ((ihF (k + 1)).fn w) :=
              fun k w => rec_.mono ⟨h1 k, appDHom.mono ⟨hfC k, Dom.le_refl w⟩⟩
            have hsupIh : rec_.comp ((ContHom.const Dom (X.sup (fun k => (s k).1))).pair
                (appDHom.curryLeft (Dom.sup fC))) = ContHom.sup ihF hihF := by
              apply ContHom.ext; intro w
              have hchp : (PairCPO X Dom).Chain (fun k => ((s k).1, appD (fC k) w)) :=
                fun k => ⟨h1 k, appDHom.mono (show (PairCPO Dom Dom).le (fC k, w) (fC (k + 1), w) from ⟨hfC k, Dom.le_refl w⟩)⟩
              have hc := rec_.cont _ hchp
              have hap : Dom.sup (fun k => appD (fC k) w) = appD (Dom.sup fC) w := by
                have hca := appDHom.cont (fun k => (fC k, w)) (fun k => ⟨hfC k, Dom.le_refl w⟩)
                have hspa : (PairCPO Dom Dom).sup (fun k => (fC k, w)) = (Dom.sup fC, w) :=
                  Prod.ext rfl (OmegaCPO.sup_const (A := Dom) w)
                rw [hspa] at hca; exact hca.symm
              change rec_.fn (X.sup (fun k => (s k).1), appD (Dom.sup fC) w) = Dom.sup (fun k => (ihF k).fn w)
              rw [← hap]; exact hc
            have hlamSup : lamD (rec_.comp ((ContHom.const Dom (X.sup (fun k => (s k).1))).pair
                (appDHom.curryLeft (Dom.sup fC)))) = Dom.sup (fun k => lamD (ihF k)) := by
              rw [hsupIh]; unfold lamD
              rw [← rawF_sup_mkLam ihF hihF]
              exact foldD_sup _ (fun k => RawF.le_mkLam (hihF k))
            let argChain : Nat → (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom).α :=
              fun k => ((((s k).1, aC k), fC k), lamD (ihF k))
            have hcha : (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom).Chain argChain :=
              fun k => ⟨⟨⟨h1 k, haC k⟩, hfC k⟩, foldHom.mono (RawF.le_mkLam (hihF k))⟩
            have hc := step.cont argChain hcha
            have hsupArg : (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom).sup argChain =
                (((X.sup (fun k => (s k).1), Dom.sup aC), Dom.sup fC),
                  lamD (rec_.comp ((ContHom.const Dom (X.sup (fun k => (s k).1))).pair (appDHom.curryLeft (Dom.sup fC))))) := by
              rw [hlamSup]; rfl
            rw [hsupArg] at hc
            have hc' : step.fn (((X.sup (fun k => (s k).1), Dom.sup aC), Dom.sup fC),
              lamD (rec_.comp ((ContHom.const Dom (X.sup (fun k => (s k).1))).pair (appDHom.curryLeft (Dom.sup fC))))) =
              Dom.sup (fun k => step.fn (argChain k)) := hc
            change Dom.le (step.fn (((X.sup (fun k => (s k).1), Dom.sup aC), Dom.sup fC),
              lamD (rec_.comp ((ContHom.const Dom (X.sup (fun k => (s k).1))).pair (appDHom.curryLeft (Dom.sup fC)))))) _
            rw [hc']
            apply Dom.sup_le _ _ (fun k => step.mono (hcha k))
            intro k
            let m := max k k0
            have hle0 := OmegaCPO.chain_le_of_le (C := F Dom) huf (Nat.le_max_right k k0)
            rw [hsk0] at hle0
            cases hsm : unfoldD (s m).2 with
            | fam tm am fm =>
              rw [hsm] at hle0; obtain ⟨rfl, _, _⟩ := hle0
              have hkm := Nat.le_max_left k k0
              have hxm := OmegaCPO.chain_le_of_le h1 hkm
              have ham : Dom.le (aC k) am := by
                have hpt : Dom.le (RawF.projFamA (unfoldD (s k).2)) (RawF.projFamA (unfoldD (s m).2)) :=
                  RawF.projFamA_mono (huf.le_of_le hkm)
                rw [hsm] at hpt; exact hpt
              have hfm : Dom.le (fC k) (fm.fn botD) := by
                have hpt : Dom.le ((RawF.projFamB (unfoldD (s k).2)).fn botD) ((RawF.projFamB (unfoldD (s m).2)).fn botD) :=
                  RawF.projFamB_mono (huf.le_of_le hkm) botD
                rw [hsm] at hpt; exact hpt
              have hst := step.mono (show (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom).le (argChain k)
                ((((s m).1, am), fm.fn botD),
                  lamD (rec_.comp ((ContHom.const Dom (s m).1).pair (appDHom.curryLeft (fm.fn botD))))) from
                ⟨⟨⟨hxm, ham⟩, hfm⟩,
                  foldHom.mono (RawF.le_mkLam fun w => rec_.mono ⟨hxm, appDHom.mono ⟨hfm, Dom.le_refl w⟩⟩)⟩)
              have hls := Dom.le_sup evalK hch m
              simp only [evalK, hsm] at hls
              exact Dom.le_trans hst hls
            | _ => rw [hsm] at hle0; exact False.elim hle0
          | _ => exact Dom.bot_le _
        | lam _ _ => dsimp only; rcases RawF.mkLam_eq_bot_or_lam _ with h | ⟨_, h⟩ <;> (rw [h]; exact Dom.bot_le _)
        | pair _ _ _ => dsimp only; rcases RawF.mkPair_eq_bot_or_pair _ _ with h | ⟨_, h⟩ <;> (rw [h]; exact Dom.bot_le _)
        | _ => exact Dom.bot_le _
      · rw [dite_eq_right hne]; exact Dom.bot_le _
    · apply Dom.sup_le evalK _ hch
      intro k
      have hle : RawF.le (unfoldD (s k).2) ((F Dom).sup (fun j => unfoldD (s j).2)) := (F Dom).le_sup _ huf k
      dsimp only [evalK]
      cases hsk : unfoldD (s k).2 <;>
        cases hsu : (F Dom).sup (fun j => unfoldD (s j).2) <;>
        rw [hsk, hsu] at hle <;> dsimp only [RawF.le] at hle
      all_goals first
        | exact Dom.bot_le _
        | exact False.elim hle
        | (obtain ⟨rfl, ha, hf⟩ := hle; rename_i t _ _ _ _
           cases t <;> first | exact Dom.bot_le _ |
           exact step.mono ⟨⟨⟨X.le_sup _ h1 k, ha⟩, hf botD⟩,
             foldHom.mono (RawF.le_mkLam fun w => rec_.mono ⟨X.le_sup _ h1 k, appDHom.mono ⟨hf botD, Dom.le_refl w⟩⟩)⟩)

noncomputable def elimWHom_k {X : OmegaCPO}
    (step : ContHom (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom) Dom) :
    Nat → ContHom (PairCPO X Dom) Dom
  | 0 => ContHom.bot (PairCPO X Dom) Dom
  | k + 1 => elimWStep step (elimWHom_k step k)

theorem elimWHom_k_mono {X : OmegaCPO}
    (step : ContHom (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom) Dom) :
    ∀ k p, Dom.le ((elimWHom_k step k).fn p) ((elimWHom_k step (k + 1)).fn p)
  | 0, _ => Dom.bot_le _
  | k + 1, p => by
    simp only [elimWHom_k, elimWStep]
    cases unfoldD p.2 with
    | fam t a f =>
      cases t with
      | sup =>
        exact step.mono ⟨⟨⟨X.le_refl p.1, Dom.le_refl a⟩, Dom.le_refl (f.fn botD)⟩,
          foldHom.mono (RawF.le_mkLam fun w => elimWHom_k_mono step k (p.1, appD (f.fn botD) w))⟩
      | _ => exact Dom.bot_le _
    | _ => exact Dom.bot_le _

noncomputable def elimWHom {X : OmegaCPO}
    (step : ContHom (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom) Dom) :
    ContHom (PairCPO X Dom) Dom :=
  ContHom.sup (elimWHom_k step) (elimWHom_k_mono step)

theorem elimWHom_sup {X : OmegaCPO}
    (step : ContHom (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom) Dom) (x : X.α) (a f : D) :
    (elimWHom step).fn (x, supD' a f) =
      step.fn (((x, a), f),
        lamD ((elimWHom step).comp ((ContHom.const Dom x).pair (appDHom.curryLeft f)))) := by
  change Dom.sup (fun k => (elimWHom_k step k).fn (x, supD' a f)) = _
  rw [← OmegaCPO.sup_shift (fun k => elimWHom_k_mono step k (x, supD' a f))]
  let ihF : Nat → ContHom Dom Dom := fun k =>
    (elimWHom_k step k).comp ((ContHom.const Dom x).pair (appDHom.curryLeft f))
  have hihF : ∀ k w, Dom.le ((ihF k).fn w) ((ihF (k + 1)).fn w) :=
    fun k w => elimWHom_k_mono step k (x, appD f w)
  have heq : (fun k => (elimWHom_k step (k + 1)).fn (x, supD' a f)) =
      fun k => step.fn (((x, a), f), lamD (ihF k)) := by
    funext k; simp [elimWHom_k, elimWStep, supD', unfold_fold, ContHom.const, ihF]
  rw [heq]
  have hch : (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom).Chain (fun k => (((x, a), f), lamD (ihF k))) :=
    fun k => ⟨⟨⟨X.le_refl x, Dom.le_refl a⟩, Dom.le_refl f⟩, foldHom.mono (RawF.le_mkLam (hihF k))⟩
  have hc := step.cont _ hch
  have hlamSup : Dom.sup (fun k => lamD (ihF k)) =
      lamD ((elimWHom step).comp ((ContHom.const Dom x).pair (appDHom.curryLeft f))) := by
    unfold lamD
    rw [← foldD_sup _ (fun k => RawF.le_mkLam (hihF k)), rawF_sup_mkLam ihF hihF]
    rfl
  have hsupArg : (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom).sup (fun k => (((x, a), f), lamD (ihF k))) =
      (((x, a), f), lamD ((elimWHom step).comp ((ContHom.const Dom x).pair (appDHom.curryLeft f)))) := by
    refine Prod.ext (Prod.ext (Prod.ext (OmegaCPO.sup_const x) (OmegaCPO.sup_const a)) (OmegaCPO.sup_const f)) hlamSup
  rw [hsupArg] at hc
  exact hc.symm

-- ---- `elimWfHom` (using `nthNoLen`) ----

noncomputable def elimWfStep {X : OmegaCPO}
    (step : ContHom (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom) Dom)
    (rec_ : ContHom (PairCPO X Dom) Dom) : ContHom (PairCPO X Dom) Dom where
  fn p := match unfoldD p.2 with
    | .tri .supf _ a cs =>
      let ih := lamD (rec_.comp ((ContHom.const Dom p.1).pair (nthNoLenHom.curryLeft cs)))
      step.fn (((p.1, a), cs), ih)
    | _ => botD
  mono {p q} h := by
    have hs : RawF.le (unfoldD p.2) (unfoldD q.2) := unfoldHom.mono h.2
    cases h1 : unfoldD p.2 with
    | tri t _ a1 cs1 =>
      cases t with
      | supf =>
        cases h2 : unfoldD q.2 with
        | tri t2 _ a2 cs2 =>
          rw [h1, h2] at hs; obtain ⟨rfl, _, ha, hcs⟩ := hs
          have hih : Dom.le
              (lamD (rec_.comp ((ContHom.const Dom p.1).pair (nthNoLenHom.curryLeft cs1))))
              (lamD (rec_.comp ((ContHom.const Dom q.1).pair (nthNoLenHom.curryLeft cs2)))) :=
            foldHom.mono (RawF.le_mkLam fun w => rec_.mono (show (PairCPO X Dom).le (p.1, nthNoLen cs1 w) (q.1, nthNoLen cs2 w) from
              ⟨h.1, nthNoLenHom.mono (show (PairCPO Dom Dom).le (cs1, w) (cs2, w) from ⟨hcs, Dom.le_refl w⟩)⟩))
          exact step.mono (show (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom).le _ _ from ⟨⟨⟨h.1, ha⟩, hcs⟩, hih⟩)
        | _ => rw [h1, h2] at hs; exact False.elim hs
      | _ => exact Dom.bot_le _
    | _ => exact Dom.bot_le _
  cont s hs := by
    have h1 : X.Chain (fun k => (s k).1) := fun k => (hs k).1
    have h2 : Dom.Chain (fun k => (s k).2) := fun k => (hs k).2
    have huf : (F Dom).Chain (fun k => unfoldD (s k).2) := fun k => unfoldHom.mono (h2 k)
    let evalK : Nat → D := fun k => match unfoldD (s k).2 with
      | .tri .supf _ a cs =>
        step.fn ((((s k).1, a), cs),
          lamD (rec_.comp ((ContHom.const Dom (s k).1).pair (nthNoLenHom.curryLeft cs))))
      | _ => botD
    have hch : Dom.Chain evalK := fun k => by
      have hle : RawF.le (unfoldD (s k).2) (unfoldD (s (k + 1)).2) := huf k
      dsimp only [evalK]
      cases ha : unfoldD (s k).2 with
      | tri t _ a1 cs1 =>
        cases t with
        | supf =>
          cases hb : unfoldD (s (k + 1)).2 with
          | tri t2 _ a2 cs2 =>
            rw [ha, hb] at hle; obtain ⟨rfl, _, ha', hcs'⟩ := hle
            have hih : Dom.le
                (lamD (rec_.comp ((ContHom.const Dom (s k).1).pair (nthNoLenHom.curryLeft cs1))))
                (lamD (rec_.comp ((ContHom.const Dom (s (k + 1)).1).pair (nthNoLenHom.curryLeft cs2)))) :=
              foldHom.mono (RawF.le_mkLam fun w => rec_.mono (show (PairCPO X Dom).le ((s k).1, nthNoLen cs1 w) ((s (k + 1)).1, nthNoLen cs2 w) from
                ⟨h1 k, nthNoLenHom.mono (show (PairCPO Dom Dom).le (cs1, w) (cs2, w) from ⟨hcs', Dom.le_refl w⟩)⟩))
            exact step.mono (show (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom).le _ _ from ⟨⟨⟨h1 k, ha'⟩, hcs'⟩, hih⟩)
          | _ => rw [ha, hb] at hle; exact False.elim hle
        | _ => exact Dom.bot_le _
      | _ => exact Dom.bot_le _
    change (match unfoldD (Dom.sup (fun k => (s k).2)) with
      | .tri .supf _ a cs =>
        step.fn (((X.sup (fun k => (s k).1), a), cs),
          lamD (rec_.comp ((ContHom.const Dom (X.sup (fun k => (s k).1))).pair (nthNoLenHom.curryLeft cs))))
      | _ => botD) = Dom.sup evalK
    rw [unfoldD_sup h2]
    apply Dom.le_antisymm
    · classical
      change Dom.le (match RawF.sup (fun k => unfoldD (s k).2) with
        | .tri .supf _ a cs =>
          step.fn (((X.sup (fun k => (s k).1), a), cs),
            lamD (rec_.comp ((ContHom.const Dom (X.sup (fun k => (s k).1))).pair (nthNoLenHom.curryLeft cs))))
        | _ => botD) (Dom.sup evalK)
      unfold RawF.sup
      have huf' : ∀ k, (unfoldD (s k).2).le (unfoldD (s (k + 1)).2) := huf
      rw [dite_eq_left huf']
      by_cases hne : ∃ k, unfoldD (s k).2 ≠ .bot
      · rw [dite_eq_left hne]; dsimp only
        let k0 := Classical.choose hne
        have hk0 : unfoldD (s k0).2 ≠ .bot := Classical.choose_spec hne
        cases hsk0 : unfoldD (s k0).2 with
        | bot => exact absurd hsk0 hk0
        | tri t _ _ _ =>
          cases t with
          | supf =>
            let aC : Nat → D := fun k => RawF.projTri2 (unfoldD (s k).2)
            let csC : Nat → D := fun k => RawF.projTri3 (unfoldD (s k).2)
            have haC : Dom.Chain aC := fun k => RawF.projTri2_mono (huf k)
            have hcsC : Dom.Chain csC := fun k => RawF.projTri3_mono (huf k)
            let ihF : Nat → ContHom Dom Dom := fun k =>
              rec_.comp ((ContHom.const Dom (s k).1).pair (nthNoLenHom.curryLeft (csC k)))
            have hihF : ∀ k w, Dom.le ((ihF k).fn w) ((ihF (k + 1)).fn w) :=
              fun k w => rec_.mono ⟨h1 k, nthNoLenHom.mono ⟨hcsC k, Dom.le_refl w⟩⟩
            have hsupIh : rec_.comp ((ContHom.const Dom (X.sup (fun k => (s k).1))).pair
                (nthNoLenHom.curryLeft (Dom.sup csC))) = ContHom.sup ihF hihF := by
              apply ContHom.ext; intro w
              have hchp : (PairCPO X Dom).Chain (fun k => ((s k).1, nthNoLen (csC k) w)) :=
                fun k => ⟨h1 k, nthNoLenHom.mono (show (PairCPO Dom Dom).le (csC k, w) (csC (k + 1), w) from ⟨hcsC k, Dom.le_refl w⟩)⟩
              have hc := rec_.cont _ hchp
              have hnt : Dom.sup (fun k => nthNoLen (csC k) w) = nthNoLen (Dom.sup csC) w := by
                have hcn := nthNoLenHom.cont (fun k => (csC k, w)) (fun k => ⟨hcsC k, Dom.le_refl w⟩)
                have hspn : (PairCPO Dom Dom).sup (fun k => (csC k, w)) = (Dom.sup csC, w) :=
                  Prod.ext rfl (OmegaCPO.sup_const (A := Dom) w)
                rw [hspn] at hcn; exact hcn.symm
              change rec_.fn (X.sup (fun k => (s k).1), nthNoLen (Dom.sup csC) w) = Dom.sup (fun k => (ihF k).fn w)
              rw [← hnt]; exact hc
            have hlamSup : lamD (rec_.comp ((ContHom.const Dom (X.sup (fun k => (s k).1))).pair
                (nthNoLenHom.curryLeft (Dom.sup csC)))) = Dom.sup (fun k => lamD (ihF k)) := by
              rw [hsupIh]; unfold lamD
              rw [← rawF_sup_mkLam ihF hihF]
              exact foldD_sup _ (fun k => RawF.le_mkLam (hihF k))
            let argChain : Nat → (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom).α :=
              fun k => ((((s k).1, aC k), csC k), lamD (ihF k))
            have hcha : (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom).Chain argChain :=
              fun k => ⟨⟨⟨h1 k, haC k⟩, hcsC k⟩, foldHom.mono (RawF.le_mkLam (hihF k))⟩
            have hc := step.cont argChain hcha
            have hsupArg : (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom).sup argChain =
                (((X.sup (fun k => (s k).1), Dom.sup aC), Dom.sup csC),
                  lamD (rec_.comp ((ContHom.const Dom (X.sup (fun k => (s k).1))).pair (nthNoLenHom.curryLeft (Dom.sup csC))))) := by
              rw [hlamSup]; rfl
            rw [hsupArg] at hc
            have hc' : step.fn (((X.sup (fun k => (s k).1), Dom.sup aC), Dom.sup csC),
              lamD (rec_.comp ((ContHom.const Dom (X.sup (fun k => (s k).1))).pair (nthNoLenHom.curryLeft (Dom.sup csC))))) =
              Dom.sup (fun k => step.fn (argChain k)) := hc
            change Dom.le (step.fn (((X.sup (fun k => (s k).1), Dom.sup aC), Dom.sup csC),
              lamD (rec_.comp ((ContHom.const Dom (X.sup (fun k => (s k).1))).pair (nthNoLenHom.curryLeft (Dom.sup csC)))))) _
            rw [hc']
            apply Dom.sup_le _ _ (fun k => step.mono (hcha k))
            intro k
            let m := max k k0
            have hle0 := OmegaCPO.chain_le_of_le (C := F Dom) huf (Nat.le_max_right k k0)
            rw [hsk0] at hle0
            cases hsm : unfoldD (s m).2 with
            | tri tm _ am csm =>
              rw [hsm] at hle0; obtain ⟨rfl, _, _, _⟩ := hle0
              have hkm := Nat.le_max_left k k0
              have hxm := OmegaCPO.chain_le_of_le h1 hkm
              have ham : Dom.le (aC k) am := by
                have hpt : Dom.le (RawF.projTri2 (unfoldD (s k).2)) (RawF.projTri2 (unfoldD (s m).2)) :=
                  RawF.projTri2_mono (huf.le_of_le hkm)
                rw [hsm] at hpt; exact hpt
              have hcsm : Dom.le (csC k) csm := by
                have hpt : Dom.le (RawF.projTri3 (unfoldD (s k).2)) (RawF.projTri3 (unfoldD (s m).2)) :=
                  RawF.projTri3_mono (huf.le_of_le hkm)
                rw [hsm] at hpt; exact hpt
              have hst := step.mono (show (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom).le (argChain k)
                ((((s m).1, am), csm),
                  lamD (rec_.comp ((ContHom.const Dom (s m).1).pair (nthNoLenHom.curryLeft csm)))) from
                ⟨⟨⟨hxm, ham⟩, hcsm⟩,
                  foldHom.mono (RawF.le_mkLam fun w => rec_.mono ⟨hxm, nthNoLenHom.mono ⟨hcsm, Dom.le_refl w⟩⟩)⟩)
              have hls := Dom.le_sup evalK hch m
              simp only [evalK, hsm] at hls
              exact Dom.le_trans hst hls
            | _ => rw [hsm] at hle0; exact False.elim hle0
          | _ => exact Dom.bot_le _
        | lam _ _ => dsimp only; rcases RawF.mkLam_eq_bot_or_lam _ with h | ⟨_, h⟩ <;> (rw [h]; exact Dom.bot_le _)
        | pair _ _ _ => dsimp only; rcases RawF.mkPair_eq_bot_or_pair _ _ with h | ⟨_, h⟩ <;> (rw [h]; exact Dom.bot_le _)
        | _ => exact Dom.bot_le _
      · rw [dite_eq_right hne]; exact Dom.bot_le _
    · apply Dom.sup_le evalK _ hch
      intro k
      have hle : RawF.le (unfoldD (s k).2) ((F Dom).sup (fun j => unfoldD (s j).2)) := (F Dom).le_sup _ huf k
      dsimp only [evalK]
      cases hsk : unfoldD (s k).2 with
      | tri t _ a1 cs1 =>
        cases t with
        | supf =>
          cases hsu : (F Dom).sup (fun j => unfoldD (s j).2) with
          | tri t2 _ a2 cs2 =>
            rw [hsk, hsu] at hle; obtain ⟨rfl, _, ha, hcs⟩ := hle
            have hih : Dom.le
                (lamD (rec_.comp ((ContHom.const Dom (s k).1).pair (nthNoLenHom.curryLeft cs1))))
                (lamD (rec_.comp ((ContHom.const Dom (X.sup (fun k => (s k).1))).pair (nthNoLenHom.curryLeft cs2)))) :=
              foldHom.mono (RawF.le_mkLam fun w => rec_.mono (show (PairCPO X Dom).le ((s k).1, nthNoLen cs1 w) (X.sup (fun k => (s k).1), nthNoLen cs2 w) from
                ⟨X.le_sup _ h1 k, nthNoLenHom.mono (show (PairCPO Dom Dom).le (cs1, w) (cs2, w) from ⟨hcs, Dom.le_refl w⟩)⟩))
            exact step.mono (show (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom).le _ _ from ⟨⟨⟨X.le_sup _ h1 k, ha⟩, hcs⟩, hih⟩)
          | _ => rw [hsk, hsu] at hle; exact False.elim hle
        | _ => exact Dom.bot_le _
      | _ => exact Dom.bot_le _

noncomputable def elimWfHom_k {X : OmegaCPO}
    (step : ContHom (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom) Dom) :
    Nat → ContHom (PairCPO X Dom) Dom
  | 0 => ContHom.bot (PairCPO X Dom) Dom
  | k + 1 => elimWfStep step (elimWfHom_k step k)

theorem elimWfHom_k_mono {X : OmegaCPO}
    (step : ContHom (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom) Dom) :
    ∀ k p, Dom.le ((elimWfHom_k step k).fn p) ((elimWfHom_k step (k + 1)).fn p)
  | 0, _ => Dom.bot_le _
  | k + 1, p => by
    simp only [elimWfHom_k, elimWfStep]
    cases unfoldD p.2 with
    | tri t _ a cs =>
      cases t with
      | supf =>
        exact step.mono ⟨⟨⟨X.le_refl p.1, Dom.le_refl a⟩, Dom.le_refl cs⟩,
          foldHom.mono (RawF.le_mkLam fun w => elimWfHom_k_mono step k (p.1, nthNoLen cs w))⟩
      | _ => exact Dom.bot_le _
    | _ => exact Dom.bot_le _

noncomputable def elimWfHom {X : OmegaCPO}
    (step : ContHom (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom) Dom) :
    ContHom (PairCPO X Dom) Dom :=
  ContHom.sup (elimWfHom_k step) (elimWfHom_k_mono step)

theorem elimWfHom_supf {X : OmegaCPO}
    (step : ContHom (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom) Dom) (x : X.α) (a cs : D) :
    (elimWfHom step).fn (x, supfD a cs) =
      step.fn (((x, a), cs),
        lamD ((elimWfHom step).comp ((ContHom.const Dom x).pair (nthNoLenHom.curryLeft cs)))) := by
  change Dom.sup (fun k => (elimWfHom_k step k).fn (x, supfD a cs)) = _
  rw [← OmegaCPO.sup_shift (fun k => elimWfHom_k_mono step k (x, supfD a cs))]
  let ihF : Nat → ContHom Dom Dom := fun k =>
    (elimWfHom_k step k).comp ((ContHom.const Dom x).pair (nthNoLenHom.curryLeft cs))
  have hihF : ∀ k w, Dom.le ((ihF k).fn w) ((ihF (k + 1)).fn w) :=
    fun k w => elimWfHom_k_mono step k (x, nthNoLen cs w)
  have heq : (fun k => (elimWfHom_k step (k + 1)).fn (x, supfD a cs)) =
      fun k => step.fn (((x, a), cs), lamD (ihF k)) := by
    funext k; simp [elimWfHom_k, elimWfStep, supfD, unfold_fold, ihF]
  rw [heq]
  have hch : (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom).Chain (fun k => (((x, a), cs), lamD (ihF k))) :=
    fun k => ⟨⟨⟨X.le_refl x, Dom.le_refl a⟩, Dom.le_refl cs⟩, foldHom.mono (RawF.le_mkLam (hihF k))⟩
  have hc := step.cont _ hch
  have hlamSup : Dom.sup (fun k => lamD (ihF k)) =
      lamD ((elimWfHom step).comp ((ContHom.const Dom x).pair (nthNoLenHom.curryLeft cs))) := by
    unfold lamD
    rw [← foldD_sup _ (fun k => RawF.le_mkLam (hihF k)), rawF_sup_mkLam ihF hihF]
    rfl
  have hsupArg : (PairCPO (PairCPO (PairCPO X Dom) Dom) Dom).sup (fun k => (((x, a), cs), lamD (ihF k))) =
      (((x, a), cs), lamD ((elimWfHom step).comp ((ContHom.const Dom x).pair (nthNoLenHom.curryLeft cs)))) :=
    Prod.ext (Prod.ext (Prod.ext (OmegaCPO.sup_const x) (OmegaCPO.sup_const a)) (OmegaCPO.sup_const cs)) hlamSup
  rw [hsupArg] at hc
  exact hc.symm

-- ---- Binary Meet `meetD : ContHom (PairCPO Dom Dom) Dom` ----

/-- Stage-by-stage continuous binary meet `meetRawF` lifting a meet on `A` to `F A`. -/
noncomputable def meetRawF {A : OmegaCPO} (mA : ContHom (PairCPO A A) A) :
    RawF A → RawF A → RawF A
  | .atom t1, .atom t2 => if t1 = t2 then .atom t1 else .bot
  | .tag1 t1 a1, .tag1 t2 a2 => if t1 = t2 then .tag1 t1 (mA.fn (a1, a2)) else .bot
  | .sum a1 b1, .sum a2 b2 => .sum (mA.fn (a1, a2)) (mA.fn (b1, b2))
  | .tri t1 a1 b1 c1, .tri t2 a2 b2 c2 =>
      if t1 = t2 then .tri t1 (mA.fn (a1, a2)) (mA.fn (b1, b2)) (mA.fn (c1, c2)) else .bot
  | .fam t1 a1 b1, .fam t2 a2 b2 =>
      if t1 = t2 then .fam t1 (mA.fn (a1, a2)) (mA.comp (b1.pair b2)) else .bot
  | .lam f1 _, .lam f2 _ => RawF.mkLam (mA.comp (f1.pair f2))
  | .pair a1 b1 _, .pair a2 b2 _ => RawF.mkPair (mA.fn (a1, a2)) (mA.fn (b1, b2))
  | _, _ => .bot

/-- Bundled binary meet with GLB property on an `OmegaCPO`. -/
structure MeetCPO (A : OmegaCPO) where
  meet : ContHom (PairCPO A A) A
  le_left : ∀ x y, A.le (meet.fn (x, y)) x
  le_right : ∀ x y, A.le (meet.fn (x, y)) y
  le_meet : ∀ z x y, A.le z x → A.le z y → A.le z (meet.fn (x, y))

noncomputable def meetUnit : MeetCPO unitCPO where
  meet := ContHom.const (PairCPO unitCPO unitCPO) ()
  le_left _ _ := trivial
  le_right _ _ := trivial
  le_meet _ _ _ _ _ := trivial

private theorem meetRawF_le_left {A : OmegaCPO} (M : MeetCPO A) (x y : RawF A) :
    RawF.le (meetRawF M.meet x y) x := by
  classical
  cases x with
  | bot => simp [meetRawF, RawF.le]
  | atom t1 => cases y with | atom t2 => simp only [meetRawF]; split <;> simp [RawF.le] | _ => simp [meetRawF, RawF.le]
  | tag1 t1 a1 => cases y with | tag1 t2 a2 => simp only [meetRawF]; split <;> simp [RawF.le, M.le_left] | _ => simp [meetRawF, RawF.le]
  | sum a1 b1 => cases y with | sum a2 b2 => exact ⟨M.le_left _ _, M.le_left _ _⟩ | _ => simp [meetRawF, RawF.le]
  | tri t1 a1 b1 c1 => cases y with | tri t2 a2 b2 c2 => simp only [meetRawF]; split <;> simp [RawF.le, M.le_left] | _ => simp [meetRawF, RawF.le]
  | fam t1 a1 b1 =>
    cases y with
    | fam t2 a2 b2 => simp only [meetRawF]; split <;> simp [RawF.le, ContHom.comp, ContHom.pair, M.le_left]
    | _ => simp [meetRawF, RawF.le]
  | lam f1 h1 =>
    cases y with
    | lam f2 h2 => simp only [meetRawF]; rw [← RawF.mkLam_eq_self f1 h1]; exact RawF.le_mkLam fun w => M.le_left _ _
    | _ => simp [meetRawF, RawF.le]
  | pair a1 b1 h1 =>
    cases y with
    | pair a2 b2 h2 => simp only [meetRawF]; rw [← RawF.mkPair_eq_self a1 b1 h1]; exact RawF.le_mkPair (M.le_left _ _) (M.le_left _ _)
    | _ => simp [meetRawF, RawF.le]

private theorem meetRawF_le_right {A : OmegaCPO} (M : MeetCPO A) (x y : RawF A) :
    RawF.le (meetRawF M.meet x y) y := by
  classical
  cases x with
  | bot => simp [meetRawF, RawF.le]
  | atom t1 => cases y with | atom t2 => simp only [meetRawF]; split <;> simp_all [RawF.le] | _ => simp [meetRawF, RawF.le]
  | tag1 t1 a1 => cases y with | tag1 t2 a2 => simp only [meetRawF]; split <;> simp_all [RawF.le, M.le_right] | _ => simp [meetRawF, RawF.le]
  | sum a1 b1 => cases y with | sum a2 b2 => exact ⟨M.le_right _ _, M.le_right _ _⟩ | _ => simp [meetRawF, RawF.le]
  | tri t1 a1 b1 c1 => cases y with | tri t2 a2 b2 c2 => simp only [meetRawF]; split <;> simp_all [RawF.le, M.le_right] | _ => simp [meetRawF, RawF.le]
  | fam t1 a1 b1 =>
    cases y with
    | fam t2 a2 b2 => simp only [meetRawF]; split <;> simp_all [RawF.le, ContHom.comp, ContHom.pair, M.le_right]
    | _ => simp [meetRawF, RawF.le]
  | lam f1 h1 =>
    cases y with
    | lam f2 h2 => simp only [meetRawF]; rw [← RawF.mkLam_eq_self f2 h2]; exact RawF.le_mkLam fun w => M.le_right _ _
    | _ => simp [meetRawF, RawF.le]
  | pair a1 b1 h1 =>
    cases y with
    | pair a2 b2 h2 => simp only [meetRawF]; rw [← RawF.mkPair_eq_self a2 b2 h2]; exact RawF.le_mkPair (M.le_right _ _) (M.le_right _ _)
    | _ => simp [meetRawF, RawF.le]

private theorem le_meetRawF {A : OmegaCPO} (M : MeetCPO A) (z x y : RawF A)
    (hx : RawF.le z x) (hy : RawF.le z y) : RawF.le z (meetRawF M.meet x y) := by
  classical
  cases z <;> cases x <;> cases y <;> simp only [meetRawF, RawF.le] at hx hy ⊢
  all_goals first
    | trivial
    | exact False.elim hx
    | exact False.elim hy
    | (subst hx; subst hy; simp)
    | (obtain ⟨rfl, hx1⟩ := hx; obtain ⟨rfl, hy1⟩ := hy; simp [M.le_meet _ _ _ hx1 hy1])
    | exact ⟨M.le_meet _ _ _ hx.1 hy.1, M.le_meet _ _ _ hx.2 hy.2⟩
    | (obtain ⟨rfl, hx1, hx2, hx3⟩ := hx; obtain ⟨rfl, hy1, hy2, hy3⟩ := hy
       simp [M.le_meet _ _ _ hx1 hy1, M.le_meet _ _ _ hx2 hy2, M.le_meet _ _ _ hx3 hy3])
    | (obtain ⟨rfl, hx1, hx2⟩ := hx; obtain ⟨rfl, hy1, hy2⟩ := hy
       simp [ContHom.comp, ContHom.pair, M.le_meet _ _ _ hx1 hy1, fun w => M.le_meet _ _ _ (hx2 w) (hy2 w)])
    | (rename_i fz hfz _ _ _ _; rw [← RawF.mkLam_eq_self fz hfz]
       exact RawF.le_mkLam fun w => M.le_meet _ _ _ (hx w) (hy w))
    | (rename_i az bz hzb _ _ _ _ _ _; rw [← RawF.mkPair_eq_self az bz hzb]
       exact RawF.le_mkPair (M.le_meet _ _ _ hx.1 hy.1) (M.le_meet _ _ _ hx.2 hy.2))

noncomputable def meetF {A : OmegaCPO} (M : MeetCPO A) : MeetCPO (F A) where
  meet := {
    fn p := meetRawF M.meet p.1 p.2
    mono h := le_meetRawF M _ _ _
      (RawF.le_trans (meetRawF_le_left M _ _) h.1)
      (RawF.le_trans (meetRawF_le_right M _ _) h.2)
    cont s hs := by
      have h1 : (F A).Chain (fun k => (s k).1) := fun k => (hs k).1
      have h2 : (F A).Chain (fun k => (s k).2) := fun k => (hs k).2
      have hch : (F A).Chain (fun k => meetRawF M.meet (s k).1 (s k).2) := fun k =>
        le_meetRawF M _ _ _
          (RawF.le_trans (meetRawF_le_left M _ _) (h1 k))
          (RawF.le_trans (meetRawF_le_right M _ _) (h2 k))
      apply (F A).le_antisymm
      · -- `meet (sup s1) (sup s2) ≤ sup (meet s1 s2)`
        classical
        change RawF.le (meetRawF M.meet (RawF.sup (fun k => (s k).1)) (RawF.sup (fun k => (s k).2)))
          (RawF.sup (fun k => meetRawF M.meet (s k).1 (s k).2))
        have hsup_ge : ∀ k, RawF.le (meetRawF M.meet (s k).1 (s k).2)
            (RawF.sup (fun j => meetRawF M.meet (s j).1 (s j).2)) :=
          fun k => RawF.le_sup _ hch k
        have h1' : ∀ k, ((s k).1).le ((s (k + 1)).1) := h1
        have h2' : ∀ k, ((s k).2).le ((s (k + 1)).2) := h2
        by_cases hne1 : ∃ k, (s k).1 ≠ .bot
        · by_cases hne2 : ∃ k, (s k).2 ≠ .bot
          · let k1 := Classical.choose hne1
            let k2 := Classical.choose hne2
            let k0 := max k1 k2
            have hk1 : (s k1).1 ≠ .bot := Classical.choose_spec hne1
            have hk2 : (s k2).2 ≠ .bot := Classical.choose_spec hne2
            have hle1 := OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_left k1 k2)
            have hle2 := OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_right k1 k2)
            have hs1_sup : RawF.sup (fun k => (s k).1) =
                match (s k1).1 with
                | .bot => .bot | .atom t => .atom t
                | .tag1 t _ => .tag1 t (A.sup fun k => RawF.projTag1 (s k).1)
                | .sum _ _ => .sum (A.sup fun k => RawF.projSumL (s k).1) (A.sup fun k => RawF.projSumR (s k).1)
                | .tri t _ _ _ => .tri t (A.sup fun k => RawF.projTri1 (s k).1)
                    (A.sup fun k => RawF.projTri2 (s k).1) (A.sup fun k => RawF.projTri3 (s k).1)
                | .fam t _ _ => .fam t (A.sup fun k => RawF.projFamA (s k).1)
                    (ContHom.sup (fun k => RawF.projFamB (s k).1) (fun k w => RawF.projFamB_mono (h1 k) w))
                | .lam _ _ => RawF.mkLam (ContHom.sup (fun k => RawF.projLamF (s k).1) (fun k w => RawF.projLamF_mono (h1 k) w))
                | .pair _ _ _ => RawF.mkPair (A.sup fun k => RawF.fstF (s k).1) (A.sup fun k => RawF.sndF (s k).1) := by
              unfold RawF.sup; exact (dite_eq_left h1').trans (dite_eq_left hne1)
            have hs2_sup : RawF.sup (fun k => (s k).2) =
                match (s k2).2 with
                | .bot => .bot | .atom t => .atom t
                | .tag1 t _ => .tag1 t (A.sup fun k => RawF.projTag1 (s k).2)
                | .sum _ _ => .sum (A.sup fun k => RawF.projSumL (s k).2) (A.sup fun k => RawF.projSumR (s k).2)
                | .tri t _ _ _ => .tri t (A.sup fun k => RawF.projTri1 (s k).2)
                    (A.sup fun k => RawF.projTri2 (s k).2) (A.sup fun k => RawF.projTri3 (s k).2)
                | .fam t _ _ => .fam t (A.sup fun k => RawF.projFamA (s k).2)
                    (ContHom.sup (fun k => RawF.projFamB (s k).2) (fun k w => RawF.projFamB_mono (h2 k) w))
                | .lam _ _ => RawF.mkLam (ContHom.sup (fun k => RawF.projLamF (s k).2) (fun k w => RawF.projLamF_mono (h2 k) w))
                | .pair _ _ _ => RawF.mkPair (A.sup fun k => RawF.fstF (s k).2) (A.sup fun k => RawF.sndF (s k).2) := by
              unfold RawF.sup; exact (dite_eq_left h2').trans (dite_eq_left hne2)
            rw [hs1_sup, hs2_sup]
            cases hsk1 : (s k1).1 <;> cases hsk2 : (s k2).2
            case tag1.tag1 =>
              dsimp only
              change RawF.le (if _ = _ then RawF.tag1 _ _ else RawF.bot) (RawF.sup fun j => meetRawF M.meet (s j).1 (s j).2)
              split
              · rename_i heq; subst heq
                have hk0m := hsup_ge k0
                rw [hsk1] at hle1; rw [hsk2] at hle2
                cases h1k : (s k0).1 <;> rw [h1k] at hle1 <;> try exact False.elim hle1
                cases h2k : (s k0).2 <;> rw [h2k] at hle2 <;> try exact False.elim hle2
                obtain ⟨rfl, _⟩ := hle1; obtain ⟨rfl, _⟩ := hle2
                cases hU : RawF.sup (fun j => meetRawF M.meet (s j).1 (s j).2) with
                | tag1 tu au =>
                  rw [h1k, h2k, hU] at hk0m; simp only [meetRawF, RawF.le] at hk0m
                  refine ⟨hk0m.1, ?_⟩
                  have hcp : (PairCPO A A).Chain (fun k => (RawF.projTag1 (s k).1, RawF.projTag1 (s k).2)) :=
                    fun k => ⟨RawF.projTag1_mono (h1 k), RawF.projTag1_mono (h2 k)⟩
                  have hc := M.meet.cont _ hcp
                  change M.meet.fn (A.sup (fun k => RawF.projTag1 (s k).1), A.sup (fun k => RawF.projTag1 (s k).2)) = _ at hc
                  rw [hc]; apply A.sup_le _ au (fun k => M.meet.mono (hcp k))
                  intro k
                  let m := max k k0
                  have h1m := OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_right k k0)
                  have h2m := OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_right k k0)
                  rw [h1k] at h1m; rw [h2k] at h2m
                  cases h1sm : (s m).1 with
                  | tag1 tm1 am1 =>
                    cases h2sm : (s m).2 with
                    | tag1 tm2 am2 =>
                      rw [h1sm] at h1m; rw [h2sm] at h2m; obtain ⟨rfl, _⟩ := h1m; obtain ⟨rfl, _⟩ := h2m
                      have hm1 : A.le (RawF.projTag1 (s k).1) am1 := by
                        have h := RawF.projTag1_mono (OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_left k k0))
                        rw [h1sm] at h; exact h
                      have hm2 : A.le (RawF.projTag1 (s k).2) am2 := by
                        have h := RawF.projTag1_mono (OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_left k k0))
                        rw [h2sm] at h; exact h
                      have hgm := hsup_ge m; rw [hU, h1sm, h2sm] at hgm; simp [meetRawF, RawF.le] at hgm
                      exact A.le_trans (M.meet.mono (show (PairCPO A A).le (RawF.projTag1 (s k).1, RawF.projTag1 (s k).2) (am1, am2) from ⟨hm1, hm2⟩)) hgm.2
                    | _ => rw [h2sm] at h2m; exact False.elim h2m
                  | _ => rw [h1sm] at h1m; exact False.elim h1m
                | _ => rw [h1k, h2k, hU] at hk0m; simp only [meetRawF, RawF.le] at hk0m; try exact False.elim hk0m
              · trivial
            case sum.sum =>
              dsimp only
              change RawF.le (RawF.sum _ _) (RawF.sup fun j => meetRawF M.meet (s j).1 (s j).2)
              have hk0m := hsup_ge k0
              rw [hsk1] at hle1; rw [hsk2] at hle2
              cases h1k : (s k0).1 <;> rw [h1k] at hle1 <;> try exact False.elim hle1
              cases h2k : (s k0).2 <;> rw [h2k] at hle2 <;> try exact False.elim hle2
              cases hU : RawF.sup (fun j => meetRawF M.meet (s j).1 (s j).2) with
              | sum au bu =>
                refine ⟨?_, ?_⟩
                · have hcp : (PairCPO A A).Chain (fun k => (RawF.projSumL (s k).1, RawF.projSumL (s k).2)) :=
                    fun k => ⟨RawF.projSumL_mono (h1 k), RawF.projSumL_mono (h2 k)⟩
                  have hc := M.meet.cont _ hcp
                  change M.meet.fn (A.sup _, A.sup _) = _ at hc
                  rw [hc]; apply A.sup_le _ au (fun k => M.meet.mono (hcp k)); intro k
                  let m := max k k0
                  have h1m := OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_right k k0)
                  have h2m := OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_right k k0)
                  rw [h1k] at h1m; rw [h2k] at h2m
                  cases h1sm : (s m).1 with
                  | sum am1 bm1 =>
                    cases h2sm : (s m).2 with
                    | sum am2 bm2 =>
                      have hm1 : A.le (RawF.projSumL (s k).1) am1 := by
                        have h := RawF.projSumL_mono (OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_left k k0))
                        rw [h1sm] at h; exact h
                      have hm2 : A.le (RawF.projSumL (s k).2) am2 := by
                        have h := RawF.projSumL_mono (OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_left k k0))
                        rw [h2sm] at h; exact h
                      have hgm := hsup_ge m; rw [hU, h1sm, h2sm] at hgm; simp only [meetRawF, RawF.le] at hgm
                      exact A.le_trans (M.meet.mono (show (PairCPO A A).le (RawF.projSumL (s k).1, RawF.projSumL (s k).2) (am1, am2) from ⟨hm1, hm2⟩)) hgm.1
                    | _ => rw [h2sm] at h2m; exact False.elim h2m
                  | _ => rw [h1sm] at h1m; exact False.elim h1m
                · have hcp : (PairCPO A A).Chain (fun k => (RawF.projSumR (s k).1, RawF.projSumR (s k).2)) :=
                    fun k => ⟨RawF.projSumR_mono (h1 k), RawF.projSumR_mono (h2 k)⟩
                  have hc := M.meet.cont _ hcp
                  change M.meet.fn (A.sup _, A.sup _) = _ at hc
                  rw [hc]; apply A.sup_le _ bu (fun k => M.meet.mono (hcp k)); intro k
                  let m := max k k0
                  have h1m := OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_right k k0)
                  have h2m := OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_right k k0)
                  rw [h1k] at h1m; rw [h2k] at h2m
                  cases h1sm : (s m).1 with
                  | sum am1 bm1 =>
                    cases h2sm : (s m).2 with
                    | sum am2 bm2 =>
                      have hm1 : A.le (RawF.projSumR (s k).1) bm1 := by
                        have h := RawF.projSumR_mono (OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_left k k0))
                        rw [h1sm] at h; exact h
                      have hm2 : A.le (RawF.projSumR (s k).2) bm2 := by
                        have h := RawF.projSumR_mono (OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_left k k0))
                        rw [h2sm] at h; exact h
                      have hgm := hsup_ge m; rw [hU, h1sm, h2sm] at hgm; simp only [meetRawF, RawF.le] at hgm
                      exact A.le_trans (M.meet.mono (show (PairCPO A A).le (RawF.projSumR (s k).1, RawF.projSumR (s k).2) (bm1, bm2) from ⟨hm1, hm2⟩)) hgm.2
                    | _ => rw [h2sm] at h2m; exact False.elim h2m
                  | _ => rw [h1sm] at h1m; exact False.elim h1m
              | _ => rw [h1k, h2k, hU] at hk0m; simp only [meetRawF, RawF.le] at hk0m; try exact False.elim hk0m
            all_goals first
              | exact absurd hsk1 hk1
              | exact absurd hsk2 hk2
              | (dsimp only; simp [meetRawF, RawF.le]; done)
              | (dsimp only; rcases RawF.mkLam_eq_bot_or_lam _ with h | ⟨_, h⟩ <;> (rw [h]; simp [meetRawF, RawF.le]); done)
              | (dsimp only; rcases RawF.mkPair_eq_bot_or_pair _ _ with h | ⟨_, h⟩ <;> (rw [h]; simp [meetRawF, RawF.le]); done)
              | (dsimp only; rcases RawF.mkLam_eq_bot_or_lam _ with h1 | ⟨_, h1⟩ <;> rcases RawF.mkPair_eq_bot_or_pair _ _ with h2 | ⟨_, h2⟩ <;> (rw [h1, h2]; simp [meetRawF, RawF.le]); done)
              | (dsimp only; simp only [meetRawF]; split
                 · rename_i heq; subst heq
                   have hk0m := hsup_ge k0
                   rw [hsk1] at hle1; rw [hsk2] at hle2
                   cases h1k : (s k0).1 <;> rw [h1k] at hle1 <;> try exact False.elim hle1
                   cases h2k : (s k0).2 <;> rw [h2k] at hle2 <;> try exact False.elim hle2
                   subst hle1; subst hle2; rw [h1k, h2k] at hk0m; simpa [meetRawF] using hk0m
                 · trivial)
              | (dsimp only
                 change RawF.le (if _ = _ then RawF.tri _ _ _ _ else RawF.bot) (RawF.sup fun j => meetRawF M.meet (s j).1 (s j).2)
                 split
                 · rename_i heq; subst heq
                   have hk0m := hsup_ge k0
                   rw [hsk1] at hle1; rw [hsk2] at hle2
                   cases h1k : (s k0).1 <;> rw [h1k] at hle1 <;> try exact False.elim hle1
                   cases h2k : (s k0).2 <;> rw [h2k] at hle2 <;> try exact False.elim hle2
                   obtain ⟨rfl, _⟩ := hle1; obtain ⟨rfl, _⟩ := hle2
                   cases hU : RawF.sup (fun j => meetRawF M.meet (s j).1 (s j).2) with
                   | tri tu au bu cu =>
                     rw [h1k, h2k, hU] at hk0m; simp only [meetRawF, RawF.le] at hk0m
                     refine ⟨hk0m.1, ?_, ?_, ?_⟩
                     · have hcp : (PairCPO A A).Chain (fun k => (RawF.projTri1 (s k).1, RawF.projTri1 (s k).2)) :=
                         fun k => ⟨RawF.projTri1_mono (h1 k), RawF.projTri1_mono (h2 k)⟩
                       have hc := M.meet.cont _ hcp; change M.meet.fn (A.sup _, A.sup _) = _ at hc
                       rw [hc]; apply A.sup_le _ au (fun k => M.meet.mono (hcp k)); intro k
                       let m := max k k0
                       have h1m := OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_right k k0)
                       have h2m := OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_right k k0)
                       rw [h1k] at h1m; rw [h2k] at h2m
                       cases h1sm : (s m).1 with
                       | tri _ am1 _ _ =>
                         cases h2sm : (s m).2 with
                         | tri _ am2 _ _ =>
                           rw [h1sm] at h1m; rw [h2sm] at h2m; obtain ⟨rfl, _⟩ := h1m; obtain ⟨rfl, _⟩ := h2m
                           have hm1 : A.le (RawF.projTri1 (s k).1) am1 := by
                             have h := RawF.projTri1_mono (OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_left k k0))
                             rw [h1sm] at h; exact h
                           have hm2 : A.le (RawF.projTri1 (s k).2) am2 := by
                             have h := RawF.projTri1_mono (OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_left k k0))
                             rw [h2sm] at h; exact h
                           have hgm := hsup_ge m; rw [hU, h1sm, h2sm] at hgm; simp [meetRawF, RawF.le] at hgm
                           exact A.le_trans (M.meet.mono (show (PairCPO A A).le (RawF.projTri1 (s k).1, RawF.projTri1 (s k).2) (am1, am2) from ⟨hm1, hm2⟩)) hgm.2.1
                         | _ => rw [h2sm] at h2m; exact False.elim h2m
                       | _ => rw [h1sm] at h1m; exact False.elim h1m
                     · have hcp : (PairCPO A A).Chain (fun k => (RawF.projTri2 (s k).1, RawF.projTri2 (s k).2)) :=
                         fun k => ⟨RawF.projTri2_mono (h1 k), RawF.projTri2_mono (h2 k)⟩
                       have hc := M.meet.cont _ hcp; change M.meet.fn (A.sup _, A.sup _) = _ at hc
                       rw [hc]; apply A.sup_le _ bu (fun k => M.meet.mono (hcp k)); intro k
                       let m := max k k0
                       have h1m := OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_right k k0)
                       have h2m := OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_right k k0)
                       rw [h1k] at h1m; rw [h2k] at h2m
                       cases h1sm : (s m).1 with
                       | tri _ _ bm1 _ =>
                         cases h2sm : (s m).2 with
                         | tri _ _ bm2 _ =>
                           rw [h1sm] at h1m; rw [h2sm] at h2m; obtain ⟨rfl, _⟩ := h1m; obtain ⟨rfl, _⟩ := h2m
                           have hm1 : A.le (RawF.projTri2 (s k).1) bm1 := by
                             have h := RawF.projTri2_mono (OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_left k k0))
                             rw [h1sm] at h; exact h
                           have hm2 : A.le (RawF.projTri2 (s k).2) bm2 := by
                             have h := RawF.projTri2_mono (OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_left k k0))
                             rw [h2sm] at h; exact h
                           have hgm := hsup_ge m; rw [hU, h1sm, h2sm] at hgm; simp [meetRawF, RawF.le] at hgm
                           exact A.le_trans (M.meet.mono (show (PairCPO A A).le (RawF.projTri2 (s k).1, RawF.projTri2 (s k).2) (bm1, bm2) from ⟨hm1, hm2⟩)) hgm.2.2.1
                         | _ => rw [h2sm] at h2m; exact False.elim h2m
                       | _ => rw [h1sm] at h1m; exact False.elim h1m
                     · have hcp : (PairCPO A A).Chain (fun k => (RawF.projTri3 (s k).1, RawF.projTri3 (s k).2)) :=
                         fun k => ⟨RawF.projTri3_mono (h1 k), RawF.projTri3_mono (h2 k)⟩
                       have hc := M.meet.cont _ hcp; change M.meet.fn (A.sup _, A.sup _) = _ at hc
                       rw [hc]; apply A.sup_le _ cu (fun k => M.meet.mono (hcp k)); intro k
                       let m := max k k0
                       have h1m := OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_right k k0)
                       have h2m := OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_right k k0)
                       rw [h1k] at h1m; rw [h2k] at h2m
                       cases h1sm : (s m).1 with
                       | tri _ _ _ cm1 =>
                         cases h2sm : (s m).2 with
                         | tri _ _ _ cm2 =>
                           rw [h1sm] at h1m; rw [h2sm] at h2m; obtain ⟨rfl, _⟩ := h1m; obtain ⟨rfl, _⟩ := h2m
                           have hm1 : A.le (RawF.projTri3 (s k).1) cm1 := by
                             have h := RawF.projTri3_mono (OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_left k k0))
                             rw [h1sm] at h; exact h
                           have hm2 : A.le (RawF.projTri3 (s k).2) cm2 := by
                             have h := RawF.projTri3_mono (OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_left k k0))
                             rw [h2sm] at h; exact h
                           have hgm := hsup_ge m; rw [hU, h1sm, h2sm] at hgm; simp [meetRawF, RawF.le] at hgm
                           exact A.le_trans (M.meet.mono (show (PairCPO A A).le (RawF.projTri3 (s k).1, RawF.projTri3 (s k).2) (cm1, cm2) from ⟨hm1, hm2⟩)) hgm.2.2.2
                         | _ => rw [h2sm] at h2m; exact False.elim h2m
                       | _ => rw [h1sm] at h1m; exact False.elim h1m
                   | _ => rw [h1k, h2k, hU] at hk0m; simp only [meetRawF, RawF.le] at hk0m; try exact False.elim hk0m
                 · trivial)
              | (dsimp only
                 change RawF.le (if _ = _ then RawF.fam _ _ _ else RawF.bot) (RawF.sup fun j => meetRawF M.meet (s j).1 (s j).2)
                 split
                 · rename_i heq; subst heq
                   have hk0m := hsup_ge k0
                   rw [hsk1] at hle1; rw [hsk2] at hle2
                   cases h1k : (s k0).1 <;> rw [h1k] at hle1 <;> try exact False.elim hle1
                   cases h2k : (s k0).2 <;> rw [h2k] at hle2 <;> try exact False.elim hle2
                   obtain ⟨rfl, _⟩ := hle1; obtain ⟨rfl, _⟩ := hle2
                   cases hU : RawF.sup (fun j => meetRawF M.meet (s j).1 (s j).2) with
                   | fam tu au bu =>
                     rw [h1k, h2k, hU] at hk0m; simp only [meetRawF, RawF.le] at hk0m
                     refine ⟨hk0m.1, ?_, ?_⟩
                     · have hcp : (PairCPO A A).Chain (fun k => (RawF.projFamA (s k).1, RawF.projFamA (s k).2)) :=
                         fun k => ⟨RawF.projFamA_mono (h1 k), RawF.projFamA_mono (h2 k)⟩
                       have hc := M.meet.cont _ hcp; change M.meet.fn (A.sup _, A.sup _) = _ at hc
                       rw [hc]; apply A.sup_le _ au (fun k => M.meet.mono (hcp k)); intro k
                       let m := max k k0
                       have h1m := OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_right k k0)
                       have h2m := OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_right k k0)
                       rw [h1k] at h1m; rw [h2k] at h2m
                       cases h1sm : (s m).1 with
                       | fam _ am1 _ =>
                         cases h2sm : (s m).2 with
                         | fam _ am2 _ =>
                           rw [h1sm] at h1m; rw [h2sm] at h2m; obtain ⟨rfl, _⟩ := h1m; obtain ⟨rfl, _⟩ := h2m
                           have hm1 : A.le (RawF.projFamA (s k).1) am1 := by
                             have h := RawF.projFamA_mono (OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_left k k0))
                             rw [h1sm] at h; exact h
                           have hm2 : A.le (RawF.projFamA (s k).2) am2 := by
                             have h := RawF.projFamA_mono (OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_left k k0))
                             rw [h2sm] at h; exact h
                           have hgm := hsup_ge m; rw [hU, h1sm, h2sm] at hgm; simp [meetRawF, RawF.le] at hgm
                           exact A.le_trans (M.meet.mono (show (PairCPO A A).le (RawF.projFamA (s k).1, RawF.projFamA (s k).2) (am1, am2) from ⟨hm1, hm2⟩)) hgm.2.1
                         | _ => rw [h2sm] at h2m; exact False.elim h2m
                       | _ => rw [h1sm] at h1m; exact False.elim h1m
                     · intro w
                       have hcp : (PairCPO A A).Chain (fun k => ((RawF.projFamB (s k).1).fn w, (RawF.projFamB (s k).2).fn w)) :=
                         fun k => ⟨RawF.projFamB_mono (h1 k) w, RawF.projFamB_mono (h2 k) w⟩
                       have hc := M.meet.cont _ hcp
                       change M.meet.fn (A.sup _, A.sup _) = _ at hc
                       change A.le (M.meet.fn (A.sup _, A.sup _)) (bu.fn w)
                       rw [hc]; apply A.sup_le _ (bu.fn w) (fun k => M.meet.mono (hcp k)); intro k
                       let m := max k k0
                       have h1m := OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_right k k0)
                       have h2m := OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_right k k0)
                       rw [h1k] at h1m; rw [h2k] at h2m
                       cases h1sm : (s m).1 with
                       | fam _ _ bm1 =>
                         cases h2sm : (s m).2 with
                         | fam _ _ bm2 =>
                           rw [h1sm] at h1m; rw [h2sm] at h2m; obtain ⟨rfl, _⟩ := h1m; obtain ⟨rfl, _⟩ := h2m
                           have hm1 : A.le ((RawF.projFamB (s k).1).fn w) (bm1.fn w) := by
                             have h := RawF.projFamB_mono (OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_left k k0)) w
                             rw [h1sm] at h; exact h
                           have hm2 : A.le ((RawF.projFamB (s k).2).fn w) (bm2.fn w) := by
                             have h := RawF.projFamB_mono (OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_left k k0)) w
                             rw [h2sm] at h; exact h
                           have hgm := hsup_ge m; rw [hU, h1sm, h2sm] at hgm; simp [meetRawF, RawF.le] at hgm
                           exact A.le_trans (M.meet.mono (show (PairCPO A A).le ((RawF.projFamB (s k).1).fn w, (RawF.projFamB (s k).2).fn w) (bm1.fn w, bm2.fn w) from ⟨hm1, hm2⟩)) (hgm.2.2 w)
                         | _ => rw [h2sm] at h2m; exact False.elim h2m
                       | _ => rw [h1sm] at h1m; exact False.elim h1m
                   | _ => rw [h1k, h2k, hU] at hk0m; simp only [meetRawF, RawF.le] at hk0m; try exact False.elim hk0m
                 · trivial)
              | (let F1 := ContHom.sup (fun k => RawF.projLamF (s k).1) (fun k w => RawF.projLamF_mono (h1 k) w)
                 let F2 := ContHom.sup (fun k => RawF.projLamF (s k).2) (fun k w => RawF.projLamF_mono (h2 k) w)
                 change RawF.le (meetRawF M.meet (RawF.mkLam F1) (RawF.mkLam F2)) (RawF.sup fun j => meetRawF M.meet (s j).1 (s j).2)
                 by_cases hne1' : F1.fn = fun _ => A.bot
                 · have : RawF.mkLam F1 = .bot := by simp [RawF.mkLam, hne1']
                   rw [this]; simp [meetRawF, RawF.le]
                 · by_cases hne2' : F2.fn = fun _ => A.bot
                   · have : RawF.mkLam F2 = .bot := by simp [RawF.mkLam, hne2']
                     rw [this]; cases RawF.mkLam F1 <;> simp [meetRawF, RawF.le]
                   · rw [RawF.mkLam_eq_self F1 hne1', RawF.mkLam_eq_self F2 hne2']
                     change RawF.le (RawF.mkLam (M.meet.comp (F1.pair F2))) (RawF.sup fun j => meetRawF M.meet (s j).1 (s j).2)
                     by_cases hneM : (M.meet.comp (F1.pair F2)).fn = fun _ => A.bot
                     · have : RawF.mkLam (M.meet.comp (F1.pair F2)) = .bot := by simp [RawF.mkLam, hneM]
                       rw [this]; trivial
                     · rw [RawF.mkLam_eq_self _ hneM]
                       have hex : ∃ m, meetRawF M.meet (s m).1 (s m).2 ≠ .bot :=
                         Classical.byContradiction fun hall => by
                           have hall' : ∀ m, meetRawF M.meet (s m).1 (s m).2 = .bot :=
                             fun m => Classical.byContradiction fun h => hall ⟨m, h⟩
                           apply hneM; funext w
                           have hcp : (PairCPO A A).Chain (fun k => ((RawF.projLamF (s k).1).fn w, (RawF.projLamF (s k).2).fn w)) :=
                             fun k => ⟨RawF.projLamF_mono (h1 k) w, RawF.projLamF_mono (h2 k) w⟩
                           have hc := M.meet.cont _ hcp
                           change M.meet.fn (A.sup _, A.sup _) = _ at hc
                           change M.meet.fn (A.sup _, A.sup _) = A.bot
                           rw [hc]; apply A.le_antisymm _ (A.bot_le _)
                           apply A.sup_le _ A.bot (fun k => M.meet.mono (hcp k)); intro k
                           let m := max k k0
                           have h1m := OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_right k k0)
                           have h2m := OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_right k k0)
                           rw [hsk1] at hle1; rw [hsk2] at hle2
                           cases h1k : (s k0).1 <;> rw [h1k] at hle1 <;> try exact False.elim hle1
                           cases h2k : (s k0).2 <;> rw [h2k] at hle2 <;> try exact False.elim hle2
                           rw [h1k] at h1m; rw [h2k] at h2m
                           cases h1sm : (s m).1 with
                           | lam fm1 _ =>
                             cases h2sm : (s m).2 with
                             | lam fm2 _ =>
                               have hm1 : A.le ((RawF.projLamF (s k).1).fn w) (fm1.fn w) := by
                                 have h := RawF.projLamF_mono (OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_left k k0)) w
                                 rw [h1sm] at h; exact h
                               have hm2 : A.le ((RawF.projLamF (s k).2).fn w) (fm2.fn w) := by
                                 have h := RawF.projLamF_mono (OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_left k k0)) w
                                 rw [h2sm] at h; exact h
                               have hbm := hall' m; rw [h1sm, h2sm] at hbm
                               simp only [meetRawF, RawF.mkLam] at hbm
                               split at hbm
                               · rename_i hfb; have hfw := congrFun hfb w
                                 dsimp [ContHom.comp, ContHom.pair] at hfw
                                 exact A.le_trans (M.meet.mono (show (PairCPO A A).le ((RawF.projLamF (s k).1).fn w, (RawF.projLamF (s k).2).fn w) (fm1.fn w, fm2.fn w) from ⟨hm1, hm2⟩)) (by rw [hfw]; exact A.le_refl _)
                               · cases hbm
                             | _ => rw [h2sm] at h2m; exact False.elim h2m
                           | _ => rw [h1sm] at h1m; exact False.elim h1m
                       obtain ⟨m0, hm0⟩ := hex
                       have hm0' : m0 ≤ max m0 k0 := Nat.le_max_left m0 k0
                       let m1 := max m0 k0
                       have h1m1 := OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_right m0 k0)
                       have h2m1 := OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_right m0 k0)
                       rw [hsk1] at hle1; rw [hsk2] at hle2
                       cases h1k : (s k0).1 <;> rw [h1k] at hle1 <;> try exact False.elim hle1
                       cases h2k : (s k0).2 <;> rw [h2k] at hle2 <;> try exact False.elim hle2
                       rw [h1k] at h1m1; rw [h2k] at h2m1
                       cases h1sm : (s m1).1 <;> rw [h1sm] at h1m1 <;> try exact False.elim h1m1
                       cases h2sm : (s m1).2 <;> rw [h2sm] at h2m1 <;> try exact False.elim h2m1
                       have hm1ne : meetRawF M.meet (s m1).1 (s m1).2 ≠ .bot := fun hbot => by
                         have hle := OmegaCPO.chain_le_of_le (C := F A) hch hm0'
                         rw [hbot] at hle
                         exact hm0 (RawF.le_antisymm hle trivial)
                       have h1sup := hsup_ge m1
                       rw [h1sm, h2sm] at hm1ne h1sup
                       cases hU : RawF.sup (fun j => meetRawF M.meet (s j).1 (s j).2) with
                       | lam fu hneu =>
                         change ∀ w, A.le (M.meet.fn (F1.fn w, F2.fn w)) (fu.fn w)
                         intro w
                         have hcp : (PairCPO A A).Chain (fun k => ((RawF.projLamF (s k).1).fn w, (RawF.projLamF (s k).2).fn w)) :=
                           fun k => ⟨RawF.projLamF_mono (h1 k) w, RawF.projLamF_mono (h2 k) w⟩
                         have hc := M.meet.cont _ hcp
                         change M.meet.fn (A.sup _, A.sup _) = _ at hc
                         change A.le (M.meet.fn (A.sup _, A.sup _)) (fu.fn w)
                         rw [hc]; apply A.sup_le _ (fu.fn w) (fun k => M.meet.mono (hcp k)); intro k
                         let m := max k k0
                         have h1m := OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_right k k0)
                         have h2m := OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_right k k0)
                         rw [h1k] at h1m; rw [h2k] at h2m
                         cases h1sm' : (s m).1 with
                         | lam fm1 _ =>
                           cases h2sm' : (s m).2 with
                           | lam fm2 _ =>
                             have hm1 : A.le ((RawF.projLamF (s k).1).fn w) (fm1.fn w) := by
                               have h := RawF.projLamF_mono (OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_left k k0)) w
                               rw [h1sm'] at h; exact h
                             have hm2 : A.le ((RawF.projLamF (s k).2).fn w) (fm2.fn w) := by
                               have h := RawF.projLamF_mono (OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_left k k0)) w
                               rw [h2sm'] at h; exact h
                             have hgm := hsup_ge m; rw [hU, h1sm', h2sm'] at hgm
                             simp only [meetRawF, RawF.mkLam] at hgm
                             split at hgm
                             · rename_i hfb; have hfw := congrFun hfb w
                               dsimp [ContHom.comp, ContHom.pair] at hfw
                               exact A.le_trans (M.meet.mono (show (PairCPO A A).le ((RawF.projLamF (s k).1).fn w, (RawF.projLamF (s k).2).fn w) (fm1.fn w, fm2.fn w) from ⟨hm1, hm2⟩)) (by rw [hfw]; exact A.bot_le _)
                             · exact A.le_trans (M.meet.mono (show (PairCPO A A).le ((RawF.projLamF (s k).1).fn w, (RawF.projLamF (s k).2).fn w) (fm1.fn w, fm2.fn w) from ⟨hm1, hm2⟩)) (hgm w)
                           | _ => rw [h2sm'] at h2m; exact False.elim h2m
                         | _ => rw [h1sm'] at h1m; exact False.elim h1m
                       | _ =>
                         rw [hU] at h1sup; simp only [meetRawF, RawF.mkLam] at h1sup hm1ne
                         split at h1sup
                         · rename_i hb; simp [hb] at hm1ne
                         · simp [RawF.le] at h1sup)
              | (let aS1 := A.sup fun k => RawF.fstF (s k).1
                 let bS1 := A.sup fun k => RawF.sndF (s k).1
                 let aS2 := A.sup fun k => RawF.fstF (s k).2
                 let bS2 := A.sup fun k => RawF.sndF (s k).2
                 change RawF.le (meetRawF M.meet (RawF.mkPair aS1 bS1) (RawF.mkPair aS2 bS2)) _
                 by_cases hne1' : aS1 = A.bot ∧ bS1 = A.bot
                 · have : RawF.mkPair aS1 bS1 = .bot := by simp [RawF.mkPair, hne1']
                   rw [this]; simp [meetRawF, RawF.le]
                 · by_cases hne2' : aS2 = A.bot ∧ bS2 = A.bot
                   · have : RawF.mkPair aS2 bS2 = .bot := by simp [RawF.mkPair, hne2']
                     rw [this]; cases RawF.mkPair aS1 bS1 <;> simp [meetRawF, RawF.le]
                   · have hp1 : aS1 ≠ A.bot ∨ bS1 ≠ A.bot :=
                       Classical.byContradiction fun h => hne1' ⟨Classical.byContradiction fun ha => h (Or.inl ha), Classical.byContradiction fun hb => h (Or.inr hb)⟩
                     have hp2 : aS2 ≠ A.bot ∨ bS2 ≠ A.bot :=
                       Classical.byContradiction fun h => hne2' ⟨Classical.byContradiction fun ha => h (Or.inl ha), Classical.byContradiction fun hb => h (Or.inr hb)⟩
                     rw [RawF.mkPair_eq_self aS1 bS1 hp1, RawF.mkPair_eq_self aS2 bS2 hp2]
                     change RawF.le (RawF.mkPair (M.meet.fn (aS1, aS2)) (M.meet.fn (bS1, bS2)))
                       (RawF.sup fun j => meetRawF M.meet (s j).1 (s j).2)
                     by_cases hneM : M.meet.fn (aS1, aS2) = A.bot ∧ M.meet.fn (bS1, bS2) = A.bot
                     · have : RawF.mkPair (M.meet.fn (aS1, aS2)) (M.meet.fn (bS1, bS2)) = .bot := by simp [RawF.mkPair, hneM]
                       rw [this]; trivial
                     · have hpM : M.meet.fn (aS1, aS2) ≠ A.bot ∨ M.meet.fn (bS1, bS2) ≠ A.bot :=
                         Classical.byContradiction fun h => hneM ⟨Classical.byContradiction fun ha => h (Or.inl ha), Classical.byContradiction fun hb => h (Or.inr hb)⟩
                       rw [RawF.mkPair_eq_self _ _ hpM]
                       have hex : ∃ m, meetRawF M.meet (s m).1 (s m).2 ≠ .bot :=
                         Classical.byContradiction fun hall => by
                           have hall' : ∀ m, meetRawF M.meet (s m).1 (s m).2 = .bot :=
                             fun m => Classical.byContradiction fun h => hall ⟨m, h⟩
                           apply hneM
                           have hfstBot : M.meet.fn (aS1, aS2) = A.bot := by
                             have hcp : (PairCPO A A).Chain (fun k => (RawF.fstF (s k).1, RawF.fstF (s k).2)) :=
                               fun k => ⟨RawF.fstF_mono (h1 k), RawF.fstF_mono (h2 k)⟩
                             have hc := M.meet.cont _ hcp; change M.meet.fn (aS1, aS2) = _ at hc
                             rw [hc]; apply A.le_antisymm _ (A.bot_le _)
                             apply A.sup_le _ A.bot (fun k => M.meet.mono (hcp k)); intro k
                             let m := max k k0
                             have h1m := OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_right k k0)
                             have h2m := OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_right k k0)
                             rw [hsk1] at hle1; rw [hsk2] at hle2
                             cases h1k : (s k0).1 <;> rw [h1k] at hle1 <;> try exact False.elim hle1
                             cases h2k : (s k0).2 <;> rw [h2k] at hle2 <;> try exact False.elim hle2
                             rw [h1k] at h1m; rw [h2k] at h2m
                             cases h1sm : (s m).1 with
                             | pair a1m b1m _ =>
                               cases h2sm : (s m).2 with
                               | pair a2m b2m _ =>
                                 have hm1 : A.le (RawF.fstF (s k).1) a1m := by
                                   have h := RawF.fstF_mono (OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_left k k0))
                                   rw [h1sm] at h; exact h
                                 have hm2 : A.le (RawF.fstF (s k).2) a2m := by
                                   have h := RawF.fstF_mono (OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_left k k0))
                                   rw [h2sm] at h; exact h
                                 have hbm := hall' m; rw [h1sm, h2sm] at hbm
                                 simp only [meetRawF, RawF.mkPair] at hbm
                                 split at hbm
                                 · rename_i hab
                                   exact A.le_trans (M.meet.mono (show (PairCPO A A).le (RawF.fstF (s k).1, RawF.fstF (s k).2) (a1m, a2m) from ⟨hm1, hm2⟩)) (by rw [hab.1]; exact A.le_refl _)
                                 · cases hbm
                               | _ => rw [h2sm] at h2m; exact False.elim h2m
                             | _ => rw [h1sm] at h1m; exact False.elim h1m
                           have hsndBot : M.meet.fn (bS1, bS2) = A.bot := by
                             have hcp : (PairCPO A A).Chain (fun k => (RawF.sndF (s k).1, RawF.sndF (s k).2)) :=
                               fun k => ⟨RawF.sndF_mono (h1 k), RawF.sndF_mono (h2 k)⟩
                             have hc := M.meet.cont _ hcp; change M.meet.fn (bS1, bS2) = _ at hc
                             rw [hc]; apply A.le_antisymm _ (A.bot_le _)
                             apply A.sup_le _ A.bot (fun k => M.meet.mono (hcp k)); intro k
                             let m := max k k0
                             have h1m := OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_right k k0)
                             have h2m := OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_right k k0)
                             rw [hsk1] at hle1; rw [hsk2] at hle2
                             cases h1k : (s k0).1 <;> rw [h1k] at hle1 <;> try exact False.elim hle1
                             cases h2k : (s k0).2 <;> rw [h2k] at hle2 <;> try exact False.elim hle2
                             rw [h1k] at h1m; rw [h2k] at h2m
                             cases h1sm : (s m).1 with
                             | pair a1m b1m _ =>
                               cases h2sm : (s m).2 with
                               | pair a2m b2m _ =>
                                 have hm1 : A.le (RawF.sndF (s k).1) b1m := by
                                   have h := RawF.sndF_mono (OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_left k k0))
                                   rw [h1sm] at h; exact h
                                 have hm2 : A.le (RawF.sndF (s k).2) b2m := by
                                   have h := RawF.sndF_mono (OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_left k k0))
                                   rw [h2sm] at h; exact h
                                 have hbm := hall' m; rw [h1sm, h2sm] at hbm
                                 simp only [meetRawF, RawF.mkPair] at hbm
                                 split at hbm
                                 · rename_i hab
                                   exact A.le_trans (M.meet.mono (show (PairCPO A A).le (RawF.sndF (s k).1, RawF.sndF (s k).2) (b1m, b2m) from ⟨hm1, hm2⟩)) (by rw [hab.2]; exact A.le_refl _)
                                 · cases hbm
                               | _ => rw [h2sm] at h2m; exact False.elim h2m
                             | _ => rw [h1sm] at h1m; exact False.elim h1m
                           exact ⟨hfstBot, hsndBot⟩
                       obtain ⟨m0, hm0⟩ := hex
                       let m1 := max m0 k0
                       have hm0' : m0 ≤ m1 := Nat.le_max_left m0 k0
                       have h1m1 := OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_right m0 k0)
                       have h2m1 := OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_right m0 k0)
                       rw [hsk1] at hle1; rw [hsk2] at hle2
                       cases h1k : (s k0).1 <;> rw [h1k] at hle1 <;> try exact False.elim hle1
                       cases h2k : (s k0).2 <;> rw [h2k] at hle2 <;> try exact False.elim hle2
                       rw [h1k] at h1m1; rw [h2k] at h2m1
                       cases h1sm : (s m1).1 <;> rw [h1sm] at h1m1 <;> try exact False.elim h1m1
                       cases h2sm : (s m1).2 <;> rw [h2sm] at h2m1 <;> try exact False.elim h2m1
                       have hm1ne : meetRawF M.meet (s m1).1 (s m1).2 ≠ .bot := fun hbot => by
                         have hle := OmegaCPO.chain_le_of_le (C := F A) hch hm0'
                         rw [hbot] at hle
                         exact hm0 (RawF.le_antisymm hle trivial)
                       have h1sup := hsup_ge m1
                       rw [h1sm, h2sm] at hm1ne h1sup
                       cases hU : RawF.sup (fun j => meetRawF M.meet (s j).1 (s j).2) with
                       | pair au bu hneu =>
                         change A.le (M.meet.fn (aS1, aS2)) au ∧ A.le (M.meet.fn (bS1, bS2)) bu
                         refine ⟨?_, ?_⟩
                         · have hcp : (PairCPO A A).Chain (fun k => (RawF.fstF (s k).1, RawF.fstF (s k).2)) :=
                             fun k => ⟨RawF.fstF_mono (h1 k), RawF.fstF_mono (h2 k)⟩
                           have hc := M.meet.cont _ hcp; change M.meet.fn (aS1, aS2) = _ at hc
                           rw [hc]; apply A.sup_le _ au (fun k => M.meet.mono (hcp k)); intro k
                           let m := max k k0
                           have h1m := OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_right k k0)
                           have h2m := OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_right k k0)
                           rw [h1k] at h1m; rw [h2k] at h2m
                           cases h1sm' : (s m).1 with
                           | pair a1m b1m _ =>
                             cases h2sm' : (s m).2 with
                             | pair a2m b2m _ =>
                               have hm1 : A.le (RawF.fstF (s k).1) a1m := by
                                 have h := RawF.fstF_mono (OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_left k k0))
                                 rw [h1sm'] at h; exact h
                               have hm2 : A.le (RawF.fstF (s k).2) a2m := by
                                 have h := RawF.fstF_mono (OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_left k k0))
                                 rw [h2sm'] at h; exact h
                               have hgm := hsup_ge m; rw [hU, h1sm', h2sm'] at hgm
                               simp only [meetRawF, RawF.mkPair] at hgm
                               split at hgm
                               · rename_i hab
                                 exact A.le_trans (M.meet.mono (show (PairCPO A A).le (RawF.fstF (s k).1, RawF.fstF (s k).2) (a1m, a2m) from ⟨hm1, hm2⟩)) (by rw [hab.1]; exact A.bot_le _)
                               · exact A.le_trans (M.meet.mono (show (PairCPO A A).le (RawF.fstF (s k).1, RawF.fstF (s k).2) (a1m, a2m) from ⟨hm1, hm2⟩)) hgm.1
                             | _ => rw [h2sm'] at h2m; exact False.elim h2m
                           | _ => rw [h1sm'] at h1m; exact False.elim h1m
                         · have hcp : (PairCPO A A).Chain (fun k => (RawF.sndF (s k).1, RawF.sndF (s k).2)) :=
                             fun k => ⟨RawF.sndF_mono (h1 k), RawF.sndF_mono (h2 k)⟩
                           have hc := M.meet.cont _ hcp; change M.meet.fn (bS1, bS2) = _ at hc
                           rw [hc]; apply A.sup_le _ bu (fun k => M.meet.mono (hcp k)); intro k
                           let m := max k k0
                           have h1m := OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_right k k0)
                           have h2m := OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_right k k0)
                           rw [h1k] at h1m; rw [h2k] at h2m
                           cases h1sm' : (s m).1 with
                           | pair a1m b1m _ =>
                             cases h2sm' : (s m).2 with
                             | pair a2m b2m _ =>
                               have hm1 : A.le (RawF.sndF (s k).1) b1m := by
                                 have h := RawF.sndF_mono (OmegaCPO.chain_le_of_le (C := F A) h1 (Nat.le_max_left k k0))
                                 rw [h1sm'] at h; exact h
                               have hm2 : A.le (RawF.sndF (s k).2) b2m := by
                                 have h := RawF.sndF_mono (OmegaCPO.chain_le_of_le (C := F A) h2 (Nat.le_max_left k k0))
                                 rw [h2sm'] at h; exact h
                               have hgm := hsup_ge m; rw [hU, h1sm', h2sm'] at hgm
                               simp only [meetRawF, RawF.mkPair] at hgm
                               split at hgm
                               · rename_i hab
                                 exact A.le_trans (M.meet.mono (show (PairCPO A A).le (RawF.sndF (s k).1, RawF.sndF (s k).2) (b1m, b2m) from ⟨hm1, hm2⟩)) (by rw [hab.2]; exact A.bot_le _)
                               · exact A.le_trans (M.meet.mono (show (PairCPO A A).le (RawF.sndF (s k).1, RawF.sndF (s k).2) (b1m, b2m) from ⟨hm1, hm2⟩)) hgm.2
                             | _ => rw [h2sm'] at h2m; exact False.elim h2m
                           | _ => rw [h1sm'] at h1m; exact False.elim h1m
                       | _ =>
                         rw [hU] at h1sup; simp only [meetRawF, RawF.mkPair] at h1sup hm1ne
                         split at h1sup
                         · rename_i hb; simp [hb] at hm1ne
                         · simp [RawF.le] at h1sup)
          · have hs2_bot : RawF.sup (fun k => (s k).2) = .bot := by
              unfold RawF.sup; exact (dite_eq_left h2').trans (dite_eq_right hne2)
            rw [hs2_bot]; cases RawF.sup (fun k => (s k).1) <;> simp [meetRawF, RawF.le]
        · have hs1_bot : RawF.sup (fun k => (s k).1) = .bot := by
            unfold RawF.sup; exact (dite_eq_left h1').trans (dite_eq_right hne1)
          rw [hs1_bot]; simp [meetRawF, RawF.le]
      · exact (F A).sup_le _ _ hch fun k =>
          le_meetRawF M _ _ _
            (RawF.le_trans (meetRawF_le_left M _ _) ((F A).le_sup _ h1 k))
            (RawF.le_trans (meetRawF_le_right M _ _) ((F A).le_sup _ h2 k))
  }
  le_left := meetRawF_le_left M
  le_right := meetRawF_le_right M
  le_meet := le_meetRawF M

noncomputable def meetDn : ∀ n, MeetCPO (Dn n)
  | 0 => meetUnit
  | n + 1 => meetF (meetDn n)

/-- Every EP projection `ep.p` preserves binary meets (it is right adjoint to `ep.e`). -/
theorem ep_p_preserves_meet {A B : OmegaCPO} (ep : EP A B) (MA : MeetCPO A) (MB : MeetCPO B)
    (x y : B.α) : ep.p.fn (MB.meet.fn (x, y)) = MA.meet.fn (ep.p.fn x, ep.p.fn y) := by
  apply A.le_antisymm
  · exact MA.le_meet _ _ _ (ep.p.mono (MB.le_left x y)) (ep.p.mono (MB.le_right x y))
  · have h1 : B.le (ep.e.fn (MA.meet.fn (ep.p.fn x, ep.p.fn y))) x :=
      B.le_trans (ep.e.mono (MA.le_left _ _)) (ep.ep x)
    have h2 : B.le (ep.e.fn (MA.meet.fn (ep.p.fn x, ep.p.fn y))) y :=
      B.le_trans (ep.e.mono (MA.le_right _ _)) (ep.ep y)
    have h3 : B.le (ep.e.fn (MA.meet.fn (ep.p.fn x, ep.p.fn y))) (MB.meet.fn (x, y)) :=
      MB.le_meet _ _ _ h1 h2
    have h4 := ep.p.mono h3
    rw [ep.pe] at h4
    exact h4

noncomputable def meetDom : MeetCPO Dom where
  meet := {
    fn p := ⟨fun n => (meetDn n).meet.fn (p.1.val n, p.2.val n), fun n => by
      rw [ep_p_preserves_meet (epDn n) (meetDn n) (meetDn (n + 1)), p.1.coh n, p.2.coh n]⟩
    mono h n := (meetDn n).meet.mono ⟨h.1 n, h.2 n⟩
    cont s hs := by
      apply ProjElem.ext; intro n
      have h1 : Dom.Chain (fun k => (s k).1) := fun k => (hs k).1
      have h2 : Dom.Chain (fun k => (s k).2) := fun k => (hs k).2
      have hch : Dom.Chain (fun k => ⟨fun m => (meetDn m).meet.fn ((s k).1.val m, (s k).2.val m), fun m => by
          rw [ep_p_preserves_meet (epDn m) (meetDn m) (meetDn (m + 1)), (s k).1.coh m, (s k).2.coh m]⟩) :=
        fun k m => (meetDn m).meet.mono ⟨h1 k m, h2 k m⟩
      have hs1 : (Dom.sup (fun k => (s k).1)).val n = (Dn n).sup (fun k => (s k).1.val n) :=
        projLimit_sup_val (T := Dn) (ep := epDn) h1 n
      have hs2 : (Dom.sup (fun k => (s k).2)).val n = (Dn n).sup (fun k => (s k).2.val n) :=
        projLimit_sup_val (T := Dn) (ep := epDn) h2 n
      have hsm := projLimit_sup_val (T := Dn) (ep := epDn) hch n
      change (meetDn n).meet.fn ((Dom.sup (fun k => (s k).1)).val n, (Dom.sup (fun k => (s k).2)).val n) =
        ((projLimit Dn epDn).sup _).val n
      rw [hs1, hs2, hsm]
      exact (meetDn n).meet.cont (fun k => ((s k).1.val n, (s k).2.val n)) (fun k => ⟨h1 k n, h2 k n⟩)
  }
  le_left x y n := (meetDn n).le_left (x.val n) (y.val n)
  le_right x y n := (meetDn n).le_right (x.val n) (y.val n)
  le_meet z x y hx hy n := (meetDn n).le_meet (z.val n) (x.val n) (y.val n) (hx n) (hy n)

noncomputable def meetDHom : ContHom (PairCPO Dom Dom) Dom := meetDom.meet
noncomputable def meetD (x y : D) : D := meetDHom.fn (x, y)

theorem meetD_le_left (x y : D) : Dom.le (meetD x y) x := meetDom.le_left x y
theorem meetD_le_right (x y : D) : Dom.le (meetD x y) y := meetDom.le_right x y
theorem le_meetD {z x y : D} (hx : Dom.le z x) (hy : Dom.le z y) : Dom.le z (meetD x y) :=
  meetDom.le_meet z x y hx hy

theorem meetD_eq_left_of_le {x y : D} (h : Dom.le x y) : meetD x y = x :=
  Dom.le_antisymm (meetD_le_left x y) (le_meetD (Dom.le_refl x) h)

theorem meetD_self (x : D) : meetD x x = x := meetD_eq_left_of_le (Dom.le_refl x)

-- ============================================================================
-- Section 5: Finitary Projector `pD : D → D → D` and Type Projector `pTy`
-- ============================================================================

/-- Diagonal evaluation of a sup of continuous homs at a sup of a chain. -/
theorem contHom_sup_apply {A B : OmegaCPO} (sf : Nat → ContHom A B)
    (hf : ∀ k a, B.le ((sf k).fn a) ((sf (k + 1)).fn a))
    (sa : Nat → A.α) (ha : A.Chain sa) :
    (ContHom.sup sf hf).fn (A.sup sa) = B.sup (fun k => (sf k).fn (sa k)) := by
  have hdiag : B.Chain (fun k => (sf k).fn (sa k)) :=
    fun k => B.le_trans (hf k (sa k)) ((sf (k + 1)).mono (ha k))
  have hmono_f : ∀ {i j}, i ≤ j → ∀ a, B.le ((sf i).fn a) ((sf j).fn a) := by
    intro i j hij a
    exact OmegaCPO.chain_le_of_le (C := B) (fun k => hf k a) hij
  apply B.le_antisymm
  · rw [(ContHom.sup sf hf).cont sa ha]
    apply B.sup_le _ _ (fun j => (ContHom.sup sf hf).mono (ha j))
    intro j
    apply B.sup_le _ _ (fun k => hf k (sa j))
    intro k
    let m := max k j
    exact B.le_trans (hmono_f (Nat.le_max_left k j) (sa j))
      (B.le_trans ((sf m).mono (OmegaCPO.chain_le_of_le ha (Nat.le_max_right k j)))
        (B.le_sup _ hdiag m))
  · apply B.sup_le _ _ hdiag
    intro k
    exact B.le_trans ((sf k).mono (A.le_sup sa ha k))
      (B.le_sup (fun j => (sf j).fn (A.sup sa)) (fun j => hf j (A.sup sa)) k)

/-- Pointwise evaluation of a binary `ContHom` at two sups. -/
theorem contHom_pair_sup {A B C : OmegaCPO} (f : ContHom (PairCPO A B) C)
    (sa : Nat → A.α) (ha : A.Chain sa) (sb : Nat → B.α) (hb : B.Chain sb) :
    f.fn (A.sup sa, B.sup sb) = C.sup (fun k => f.fn (sa k, sb k)) :=
  f.cont (fun k => (sa k, sb k)) (fun k => ⟨ha k, hb k⟩)

theorem lamD_const_bot : lamD (ContHom.bot Dom Dom) = botD := by
  classical
  simp [lamD, RawF.mkLam, ContHom.bot, ContHom.const, fold_bot]

theorem pairD_bot_bot : pairD botD botD = botD := by
  classical
  simp [pairD, RawF.mkPair, fold_bot]

theorem lamD_le_of_appD_le (f : ContHom Dom Dom) (x : D)
    (h : ∀ w, Dom.le (f.fn w) (appD x w)) : Dom.le (lamD f) x := by
  rw [← foldD_unfoldD x]
  apply foldHom.mono
  change RawF.le (RawF.mkLam f) (unfoldD x)
  cases hx : unfoldD x with
  | lam g hne =>
    have h' : ∀ w, Dom.le (f.fn w) (g.fn w) := fun w => by
      have hw := h w; simp [appD, hx, RawF.appF] at hw; exact hw
    rw [← RawF.mkLam_eq_self g hne]
    exact RawF.le_mkLam h'
  | _ =>
    have hbot : f.fn = fun _ => botD := by
      funext w
      have hw := h w; simp [appD, hx, RawF.appF] at hw
      exact Dom.le_antisymm hw (Dom.bot_le _)
    have : RawF.mkLam f = .bot := by classical simp [RawF.mkLam, hbot]
    rw [this]; trivial

theorem pairD_le_of_proj_le (a b x : D) (ha : Dom.le a (fstD x)) (hb : Dom.le b (sndD x)) :
    Dom.le (pairD a b) x := by
  rw [← foldD_unfoldD x]
  apply foldHom.mono
  change RawF.le (RawF.mkPair a b) (unfoldD x)
  cases hx : unfoldD x with
  | pair u v hne =>
    simp [fstD, hx, RawF.fstF] at ha
    simp [sndD, hx, RawF.sndF] at hb
    rw [← RawF.mkPair_eq_self u v hne]
    exact RawF.le_mkPair ha hb
  | _ =>
    simp [fstD, hx, RawF.fstF] at ha
    simp [sndD, hx, RawF.sndF] at hb
    have ha' := Dom.le_antisymm ha (Dom.bot_le _)
    have hb' := Dom.le_antisymm hb (Dom.bot_le _)
    have : RawF.mkPair a b = .bot := by classical simp [RawF.mkPair, ha', hb']
    rw [this]; trivial

/-- Generic continuous eliminator matching a single `Tag1` constructor on `scrut`. -/
noncomputable def matchTag1Hom {X : OmegaCPO} (tag : Tag1)
    (body : ContHom (PairCPO X Dom) Dom) (scrut : ContHom X Dom) : ContHom X Dom where
  fn x := match unfoldD (scrut.fn x) with
    | .tag1 t z => if t = tag then body.fn (x, z) else botD
    | _ => botD
  mono {x y} h := by
    have hs : RawF.le (unfoldD (scrut.fn x)) (unfoldD (scrut.fn y)) := unfoldHom.mono (scrut.mono h)
    cases h1 : unfoldD (scrut.fn x) <;> cases h2 : unfoldD (scrut.fn y) <;>
      rw [h1, h2] at hs <;> dsimp only [RawF.le] at hs
    all_goals first
      | exact Dom.bot_le _
      | exact False.elim hs
      | (obtain ⟨rfl, hz⟩ := hs; dsimp only; split
         · exact body.mono ⟨h, hz⟩
         · exact Dom.bot_le _)
  cont s hs := by
    have hsc : Dom.Chain (fun k => scrut.fn (s k)) := fun k => scrut.mono (hs k)
    have huf : (F Dom).Chain (fun k => unfoldD (scrut.fn (s k))) := fun k => unfoldHom.mono (hsc k)
    let evalK : Nat → D := fun k => match unfoldD (scrut.fn (s k)) with
      | .tag1 t z => if t = tag then body.fn (s k, z) else botD
      | _ => botD
    have hch : Dom.Chain evalK := fun k => by
      have hle : RawF.le (unfoldD (scrut.fn (s k))) (unfoldD (scrut.fn (s (k + 1)))) := huf k
      dsimp only [evalK]
      cases h1 : unfoldD (scrut.fn (s k)) <;> cases h2 : unfoldD (scrut.fn (s (k + 1))) <;>
        rw [h1, h2] at hle <;> dsimp only [RawF.le] at hle
      all_goals first
        | exact Dom.bot_le _
        | exact False.elim hle
        | (obtain ⟨rfl, hz⟩ := hle; dsimp only; split
           · exact body.mono ⟨hs k, hz⟩
           · exact Dom.bot_le _)
    change (match unfoldD (scrut.fn (X.sup s)) with
      | .tag1 t z => if t = tag then body.fn (X.sup s, z) else botD
      | _ => botD) = Dom.sup evalK
    rw [scrut.cont s hs, unfoldD_sup hsc]
    apply Dom.le_antisymm
    · classical
      change Dom.le (match RawF.sup (fun k => unfoldD (scrut.fn (s k))) with
        | .tag1 t z => if t = tag then body.fn (X.sup s, z) else botD
        | _ => botD) (Dom.sup evalK)
      unfold RawF.sup
      have huf' : ∀ k, (unfoldD (scrut.fn (s k))).le (unfoldD (scrut.fn (s (k + 1)))) := huf
      rw [dite_eq_left huf']
      by_cases hne : ∃ k, unfoldD (scrut.fn (s k)) ≠ .bot
      · rw [dite_eq_left hne]; dsimp only
        let k0 := Classical.choose hne
        have hk0 : unfoldD (scrut.fn (s k0)) ≠ .bot := Classical.choose_spec hne
        cases hsk0 : unfoldD (scrut.fn (s k0)) with
        | bot => exact absurd hsk0 hk0
        | tag1 t z0 =>
          dsimp only; split
          · rename_i heq; subst heq
            have hzc : Dom.Chain (fun k => RawF.projTag1 (unfoldD (scrut.fn (s k)))) :=
              fun k => RawF.projTag1_mono (huf k)
            rw [contHom_pair_sup body s hs _ hzc]
            apply Dom.sup_le _ _ (fun k => body.mono ⟨hs k, hzc k⟩)
            intro k
            let m := max k k0
            have hle0 := OmegaCPO.chain_le_of_le (C := F Dom) huf (Nat.le_max_right k k0)
            rw [hsk0] at hle0
            cases hsm : unfoldD (scrut.fn (s m)) with
            | tag1 tm zm =>
              rw [hsm] at hle0; obtain ⟨rfl, _⟩ := hle0
              have hkm := Nat.le_max_left k k0
              have hzm : Dom.le (RawF.projTag1 (unfoldD (scrut.fn (s k)))) zm := by
                have hpt := RawF.projTag1_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf hkm)
                rw [hsm] at hpt; exact hpt
              have hls := Dom.le_sup evalK hch m
              simp only [evalK, hsm] at hls
              exact Dom.le_trans (body.mono ⟨OmegaCPO.chain_le_of_le hs hkm, hzm⟩) hls
            | _ => rw [hsm] at hle0; exact False.elim hle0
          · exact Dom.bot_le _
        | lam _ _ => dsimp only; rcases RawF.mkLam_eq_bot_or_lam _ with h | ⟨_, h⟩ <;> (rw [h]; exact Dom.bot_le _)
        | pair _ _ _ => dsimp only; rcases RawF.mkPair_eq_bot_or_pair _ _ with h | ⟨_, h⟩ <;> (rw [h]; exact Dom.bot_le _)
        | _ => exact Dom.bot_le _
      · rw [dite_eq_right hne]; exact Dom.bot_le _
    · apply Dom.sup_le evalK _ hch
      intro k
      have hle : RawF.le (unfoldD (scrut.fn (s k))) ((F Dom).sup (fun j => unfoldD (scrut.fn (s j)))) :=
        (F Dom).le_sup _ huf k
      dsimp only [evalK]
      cases h1 : unfoldD (scrut.fn (s k)) <;>
        cases h2 : (F Dom).sup (fun j => unfoldD (scrut.fn (s j))) <;>
        rw [h1, h2] at hle <;> dsimp only [RawF.le] at hle
      all_goals first
        | exact Dom.bot_le _
        | exact False.elim hle
        | (obtain ⟨rfl, hz⟩ := hle; dsimp only; split
           · exact body.mono ⟨X.le_sup s hs k, hz⟩
           · exact Dom.bot_le _)

-- ---- One-step projector helpers ----

noncomputable def pNatStep (p : ContHom (PairCPO Dom Dom) Dom) : ContHom Dom Dom :=
  (elimNatStep (ContHom.const unitCPO zeroD)
    (tag1Hom .succ (p.comp ((ContHom.const (PairCPO (PairCPO unitCPO Dom) Dom) natD).pair
      (ContHom.snd.comp ContHom.fst))))
    (ContHom.bot (PairCPO unitCPO Dom) Dom)).comp
    ((ContHom.const Dom ()).pair (ContHom.id Dom))

noncomputable def pSumStep (p : ContHom (PairCPO Dom Dom) Dom) :
    ContHom (PairCPO (PairCPO Dom Dom) Dom) Dom :=
  caseHom
    (tag1Hom .inl (p.comp ((ContHom.fst.comp (ContHom.fst.comp ContHom.fst)).pair ContHom.snd)))
    (tag1Hom .inr (p.comp ((ContHom.snd.comp (ContHom.fst.comp ContHom.fst)).pair ContHom.snd)))
    ContHom.snd

noncomputable def pIdStep (p : ContHom (PairCPO Dom Dom) Dom) :
    ContHom (PairCPO (PairCPO (PairCPO Dom Dom) Dom) Dom) Dom :=
  matchTag1Hom .refl
    (tag1Hom .refl (p.comp
      ((ContHom.fst.comp (ContHom.fst.comp (ContHom.fst.comp ContHom.fst))).pair
       (meetDHom.comp (ContHom.snd.pair
         (meetDHom.comp ((ContHom.snd.comp (ContHom.fst.comp (ContHom.fst.comp ContHom.fst))).pair
           (ContHom.snd.comp (ContHom.fst.comp ContHom.fst)))))))))
    ContHom.snd

/-- One-step type projector `pTyStep p : Dom → Dom` (projects onto well-formed type codes). -/
noncomputable def pTyStep (p : ContHom (PairCPO Dom Dom) Dom) : ContHom Dom Dom where
  fn x := match unfoldD x with
    | .atom (.sort l) => sortD l
    | .atom (.unit l) => unitD l
    | .atom (.empty l) => emptyD l
    | .atom (.sEmpty l) => sEmptyD l
    | .atom .nat => natD
    | .atom .sEq => sEqD
    | .tag1 .squash a => squashD (p.fn (sortD 0, a))
    | .sum a b => sumD (p.fn (sortD 0, a)) (p.fn (sortD 0, b))
    | .tri .id t u v =>
      let t' := p.fn (sortD 0, t)
      idD t' (p.fn (t', u)) (p.fn (t', v))
    | .fam .pi a b =>
      let a' := p.fn (sortD 0, a)
      piD a' (p.comp ((ContHom.const Dom (sortD 0)).pair (b.comp (p.curryLeft a'))))
    | .fam .sigma a b =>
      let a' := p.fn (sortD 0, a)
      sigmaD a' (p.comp ((ContHom.const Dom (sortD 0)).pair (b.comp (p.curryLeft a'))))
    | .fam .w s f =>
      let s' := p.fn (sortD 0, s)
      wD s' (p.comp ((ContHom.const Dom (sortD 0)).pair (f.comp (p.curryLeft s'))))
    | .fam (.wf l) s n =>
      let s' := p.fn (sortD 0, s)
      wfD l s' (p.comp ((ContHom.const Dom natD).pair (n.comp (p.curryLeft s'))))
    | _ => botD
  mono {x y} h := by
    have hs : RawF.le (unfoldD x) (unfoldD y) := unfoldHom.mono h
    cases h1 : unfoldD x <;> cases h2 : unfoldD y <;>
      rw [h1, h2] at hs <;> dsimp only [RawF.le] at hs
    all_goals first
      | exact Dom.bot_le _
      | exact False.elim hs
      | (subst hs; rename_i t; cases t <;> exact Dom.le_refl _)
      | (obtain ⟨rfl, ha⟩ := hs; rename_i t _ _
         cases t <;> first | exact Dom.bot_le _ |
         exact foldHom.mono ⟨rfl, p.mono ⟨Dom.le_refl _, ha⟩⟩)
      | exact foldHom.mono ⟨p.mono ⟨Dom.le_refl _, hs.1⟩, p.mono ⟨Dom.le_refl _, hs.2⟩⟩
      | (obtain ⟨rfl, ht, hu, hv⟩ := hs; rename_i t t1 u1 v1 t2 u2 v2
         cases t <;> first | exact Dom.bot_le _ |
         (have ht' : Dom.le (p.fn (sortD 0, t1)) (p.fn (sortD 0, t2)) := p.mono ⟨Dom.le_refl _, ht⟩
          exact foldHom.mono ⟨rfl, ht', p.mono ⟨ht', hu⟩, p.mono ⟨ht', hv⟩⟩))
      | (obtain ⟨rfl, ha, hb⟩ := hs; rename_i t a1 b1 a2 b2
         cases t <;> first | exact Dom.bot_le _ |
         (have ha' : Dom.le (p.fn (sortD 0, a1)) (p.fn (sortD 0, a2)) := p.mono ⟨Dom.le_refl _, ha⟩
          exact foldHom.mono ⟨rfl, ha', fun w =>
            p.mono ⟨Dom.le_refl _, Dom.le_trans (hb (p.fn (p.fn (sortD 0, a1), w)))
              (b2.mono (p.mono ⟨ha', Dom.le_refl w⟩))⟩⟩))
  cont s hs := by
    have huf : (F Dom).Chain (fun k => unfoldD (s k)) := fun k => unfoldHom.mono (hs k)
    let evalK : Nat → D := fun k => match unfoldD (s k) with
      | .atom (.sort l) => sortD l
      | .atom (.unit l) => unitD l
      | .atom (.empty l) => emptyD l
      | .atom (.sEmpty l) => sEmptyD l
      | .atom .nat => natD
      | .atom .sEq => sEqD
      | .tag1 .squash a => squashD (p.fn (sortD 0, a))
      | .sum a b => sumD (p.fn (sortD 0, a)) (p.fn (sortD 0, b))
      | .tri .id t u v => let t' := p.fn (sortD 0, t); idD t' (p.fn (t', u)) (p.fn (t', v))
      | .fam .pi a b => let a' := p.fn (sortD 0, a); piD a' (p.comp ((ContHom.const Dom (sortD 0)).pair (b.comp (p.curryLeft a'))))
      | .fam .sigma a b => let a' := p.fn (sortD 0, a); sigmaD a' (p.comp ((ContHom.const Dom (sortD 0)).pair (b.comp (p.curryLeft a'))))
      | .fam .w s' f => let s0 := p.fn (sortD 0, s'); wD s0 (p.comp ((ContHom.const Dom (sortD 0)).pair (f.comp (p.curryLeft s0))))
      | .fam (.wf l) s' n => let s0 := p.fn (sortD 0, s'); wfD l s0 (p.comp ((ContHom.const Dom natD).pair (n.comp (p.curryLeft s0))))
      | _ => botD
    have hch : Dom.Chain evalK := fun k => by
      have hle : RawF.le (unfoldD (s k)) (unfoldD (s (k + 1))) := huf k
      dsimp only [evalK]
      cases h1 : unfoldD (s k) <;> cases h2 : unfoldD (s (k + 1)) <;>
        rw [h1, h2] at hle <;> dsimp only [RawF.le] at hle
      all_goals first
        | exact Dom.bot_le _
        | exact False.elim hle
        | (subst hle; rename_i t; cases t <;> exact Dom.le_refl _)
        | (obtain ⟨rfl, ha⟩ := hle; rename_i t _ _
           cases t <;> first | exact Dom.bot_le _ | exact foldHom.mono ⟨rfl, p.mono ⟨Dom.le_refl _, ha⟩⟩)
        | exact foldHom.mono ⟨p.mono ⟨Dom.le_refl _, hle.1⟩, p.mono ⟨Dom.le_refl _, hle.2⟩⟩
        | (obtain ⟨rfl, ht, hu, hv⟩ := hle; rename_i t t1 u1 v1 t2 u2 v2
           cases t <;> first | exact Dom.bot_le _ |
           (have ht' : Dom.le (p.fn (sortD 0, t1)) (p.fn (sortD 0, t2)) := p.mono ⟨Dom.le_refl _, ht⟩
            exact foldHom.mono ⟨rfl, ht', p.mono ⟨ht', hu⟩, p.mono ⟨ht', hv⟩⟩))
        | (obtain ⟨rfl, ha, hb⟩ := hle; rename_i t a1 b1 a2 b2
           cases t <;> first | exact Dom.bot_le _ |
           (have ha' : Dom.le (p.fn (sortD 0, a1)) (p.fn (sortD 0, a2)) := p.mono ⟨Dom.le_refl _, ha⟩
            exact foldHom.mono ⟨rfl, ha', fun w =>
              p.mono ⟨Dom.le_refl _, Dom.le_trans (hb (p.fn (p.fn (sortD 0, a1), w)))
                (b2.mono (p.mono ⟨ha', Dom.le_refl w⟩))⟩⟩))
    change (match unfoldD (Dom.sup s) with
      | .atom (.sort l) => sortD l
      | .atom (.unit l) => unitD l
      | .atom (.empty l) => emptyD l
      | .atom (.sEmpty l) => sEmptyD l
      | .atom .nat => natD
      | .atom .sEq => sEqD
      | .tag1 .squash a => squashD (p.fn (sortD 0, a))
      | .sum a b => sumD (p.fn (sortD 0, a)) (p.fn (sortD 0, b))
      | .tri .id t u v => let t' := p.fn (sortD 0, t); idD t' (p.fn (t', u)) (p.fn (t', v))
      | .fam .pi a b => let a' := p.fn (sortD 0, a); piD a' (p.comp ((ContHom.const Dom (sortD 0)).pair (b.comp (p.curryLeft a'))))
      | .fam .sigma a b => let a' := p.fn (sortD 0, a); sigmaD a' (p.comp ((ContHom.const Dom (sortD 0)).pair (b.comp (p.curryLeft a'))))
      | .fam .w s' f => let s0 := p.fn (sortD 0, s'); wD s0 (p.comp ((ContHom.const Dom (sortD 0)).pair (f.comp (p.curryLeft s0))))
      | .fam (.wf l) s' n => let s0 := p.fn (sortD 0, s'); wfD l s0 (p.comp ((ContHom.const Dom natD).pair (n.comp (p.curryLeft s0))))
      | _ => botD) = Dom.sup evalK
    rw [unfoldD_sup hs]
    apply Dom.le_antisymm
    · classical
      change Dom.le (match RawF.sup (fun k => unfoldD (s k)) with
        | .atom (.sort l) => sortD l
        | .atom (.unit l) => unitD l
        | .atom (.empty l) => emptyD l
        | .atom (.sEmpty l) => sEmptyD l
        | .atom .nat => natD
        | .atom .sEq => sEqD
        | .tag1 .squash a => squashD (p.fn (sortD 0, a))
        | .sum a b => sumD (p.fn (sortD 0, a)) (p.fn (sortD 0, b))
        | .tri .id t u v => let t' := p.fn (sortD 0, t); idD t' (p.fn (t', u)) (p.fn (t', v))
        | .fam .pi a b => let a' := p.fn (sortD 0, a); piD a' (p.comp ((ContHom.const Dom (sortD 0)).pair (b.comp (p.curryLeft a'))))
        | .fam .sigma a b => let a' := p.fn (sortD 0, a); sigmaD a' (p.comp ((ContHom.const Dom (sortD 0)).pair (b.comp (p.curryLeft a'))))
        | .fam .w s' f => let s0 := p.fn (sortD 0, s'); wD s0 (p.comp ((ContHom.const Dom (sortD 0)).pair (f.comp (p.curryLeft s0))))
        | .fam (.wf l) s' n => let s0 := p.fn (sortD 0, s'); wfD l s0 (p.comp ((ContHom.const Dom natD).pair (n.comp (p.curryLeft s0))))
        | _ => botD) (Dom.sup evalK)
      unfold RawF.sup
      have huf' : ∀ k, (unfoldD (s k)).le (unfoldD (s (k + 1))) := huf
      rw [dite_eq_left huf']
      by_cases hne : ∃ k, unfoldD (s k) ≠ .bot
      · rw [dite_eq_left hne]; dsimp only
        let k0 := Classical.choose hne
        have hk0 : unfoldD (s k0) ≠ .bot := Classical.choose_spec hne
        cases hsk0 : unfoldD (s k0) with
        | bot => exact absurd hsk0 hk0
        | atom t =>
          dsimp only; cases t
          all_goals first
            | exact Dom.bot_le _
            | (have hls := Dom.le_sup evalK hch k0; simp only [evalK, hsk0] at hls; exact hls)
        | tag1 t a0 =>
          dsimp only; cases t
          all_goals first
            | exact Dom.bot_le _
            | (have hac : Dom.Chain (fun k => RawF.projTag1 (unfoldD (s k))) := fun k => RawF.projTag1_mono (huf k)
               have hpa : p.fn (sortD 0, Dom.sup (fun k => RawF.projTag1 (unfoldD (s k)))) =
                   Dom.sup (fun k => p.fn (sortD 0, RawF.projTag1 (unfoldD (s k)))) := by
                 have hc := p.cont (fun k => (sortD 0, RawF.projTag1 (unfoldD (s k)))) (fun k => ⟨Dom.le_refl _, hac k⟩)
                 have hsp : (PairCPO Dom Dom).sup (fun k => (sortD 0, RawF.projTag1 (unfoldD (s k)))) =
                     (sortD 0, Dom.sup (fun k => RawF.projTag1 (unfoldD (s k)))) := Prod.ext (OmegaCPO.sup_const (A := Dom) _) rfl
                 rw [hsp] at hc; exact hc
               dsimp only; unfold squashD
               rw [hpa, ← rawF_sup_tag1 .squash _ (fun k => p.mono (pair_le (Dom.le_refl _) (hac k)))]
               rw [foldD_sup]
               · apply Dom.sup_le _ _ (fun k => foldHom.mono (show (F Dom).le (RawF.tag1 .squash _) (RawF.tag1 .squash _) from ⟨rfl, p.mono (pair_le (Dom.le_refl _) (hac k))⟩))
                 intro k; let m := max k k0
                 have hle0 := OmegaCPO.chain_le_of_le (C := F Dom) huf (Nat.le_max_right k k0); rw [hsk0] at hle0
                 cases hsm : unfoldD (s m) with
                 | tag1 tm am =>
                   rw [hsm] at hle0; obtain ⟨rfl, _⟩ := hle0
                   have hpt := RawF.projTag1_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf (Nat.le_max_left k k0))
                   rw [hsm] at hpt
                   have hls := Dom.le_sup evalK hch m; simp only [evalK, hsm] at hls
                   exact Dom.le_trans (foldHom.mono (show (F Dom).le (RawF.tag1 .squash _) (RawF.tag1 .squash _) from ⟨rfl, p.mono (pair_le (Dom.le_refl _) hpt)⟩)) hls
                 | _ => rw [hsm] at hle0; exact False.elim hle0
               · intro k; exact ⟨rfl, p.mono (pair_le (Dom.le_refl _) (hac k))⟩)
        | sum a0 b0 =>
          dsimp only
          have hac : Dom.Chain (fun k => RawF.projSumL (unfoldD (s k))) := fun k => RawF.projSumL_mono (huf k)
          have hbc : Dom.Chain (fun k => RawF.projSumR (unfoldD (s k))) := fun k => RawF.projSumR_mono (huf k)
          have hpa : p.fn (sortD 0, Dom.sup (fun k => RawF.projSumL (unfoldD (s k)))) =
              Dom.sup (fun k => p.fn (sortD 0, RawF.projSumL (unfoldD (s k)))) := by
            have hc := p.cont (fun k => (sortD 0, RawF.projSumL (unfoldD (s k)))) (fun k => ⟨Dom.le_refl _, hac k⟩)
            have hsp : (PairCPO Dom Dom).sup (fun k => (sortD 0, RawF.projSumL (unfoldD (s k)))) =
                (sortD 0, Dom.sup (fun k => RawF.projSumL (unfoldD (s k)))) := Prod.ext (OmegaCPO.sup_const (A := Dom) _) rfl
            rw [hsp] at hc; exact hc
          have hpb : p.fn (sortD 0, Dom.sup (fun k => RawF.projSumR (unfoldD (s k)))) =
              Dom.sup (fun k => p.fn (sortD 0, RawF.projSumR (unfoldD (s k)))) := by
            have hc := p.cont (fun k => (sortD 0, RawF.projSumR (unfoldD (s k)))) (fun k => ⟨Dom.le_refl _, hbc k⟩)
            have hsp : (PairCPO Dom Dom).sup (fun k => (sortD 0, RawF.projSumR (unfoldD (s k)))) =
                (sortD 0, Dom.sup (fun k => RawF.projSumR (unfoldD (s k)))) := Prod.ext (OmegaCPO.sup_const (A := Dom) _) rfl
            rw [hsp] at hc; exact hc
          unfold sumD
          rw [hpa, hpb, ← rawF_sup_sum _ _ (fun k => p.mono (pair_le (Dom.le_refl _) (hac k))) (fun k => p.mono (pair_le (Dom.le_refl _) (hbc k)))]
          rw [foldD_sup]
          · apply Dom.sup_le _ _ (fun k => foldHom.mono (show (F Dom).le (RawF.sum _ _) (RawF.sum _ _) from ⟨p.mono (pair_le (Dom.le_refl _) (hac k)), p.mono (pair_le (Dom.le_refl _) (hbc k))⟩))
            intro k; let m := max k k0
            have hle0 := OmegaCPO.chain_le_of_le (C := F Dom) huf (Nat.le_max_right k k0); rw [hsk0] at hle0
            cases hsm : unfoldD (s m) with
            | sum am bm =>
              have hkm := Nat.le_max_left k k0
              have hpt1 := RawF.projSumL_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf hkm); rw [hsm] at hpt1
              have hpt2 := RawF.projSumR_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf hkm); rw [hsm] at hpt2
              have hls := Dom.le_sup evalK hch m; simp only [evalK, hsm] at hls
              exact Dom.le_trans (foldHom.mono (show (F Dom).le (RawF.sum _ _) (RawF.sum _ _) from ⟨p.mono (pair_le (Dom.le_refl _) hpt1), p.mono (pair_le (Dom.le_refl _) hpt2)⟩)) hls
            | _ => rw [hsm] at hle0; exact False.elim hle0
          · intro k; exact ⟨p.mono (pair_le (Dom.le_refl _) (hac k)), p.mono (pair_le (Dom.le_refl _) (hbc k))⟩
        | tri t t0 u0 v0 =>
          dsimp only; cases t
          all_goals first
            | exact Dom.bot_le _
            | (have h1c : Dom.Chain (fun k => RawF.projTri1 (unfoldD (s k))) := fun k => RawF.projTri1_mono (huf k)
               have h2c : Dom.Chain (fun k => RawF.projTri2 (unfoldD (s k))) := fun k => RawF.projTri2_mono (huf k)
               have h3c : Dom.Chain (fun k => RawF.projTri3 (unfoldD (s k))) := fun k => RawF.projTri3_mono (huf k)
               let tC : Nat → D := fun k => p.fn (sortD 0, RawF.projTri1 (unfoldD (s k)))
               have htC : Dom.Chain tC := fun k => p.mono ⟨Dom.le_refl _, h1c k⟩
               have hpt : p.fn (sortD 0, Dom.sup (fun k => RawF.projTri1 (unfoldD (s k)))) = Dom.sup tC := by
                 have hc := p.cont (fun k => (sortD 0, RawF.projTri1 (unfoldD (s k)))) (fun k => ⟨Dom.le_refl _, h1c k⟩)
                 have hsp : (PairCPO Dom Dom).sup (fun k => (sortD 0, RawF.projTri1 (unfoldD (s k)))) =
                     (sortD 0, Dom.sup (fun k => RawF.projTri1 (unfoldD (s k)))) := Prod.ext (OmegaCPO.sup_const (A := Dom) _) rfl
                 rw [hsp] at hc; exact hc
               have hpu : p.fn (Dom.sup tC, Dom.sup (fun k => RawF.projTri2 (unfoldD (s k)))) =
                   Dom.sup (fun k => p.fn (tC k, RawF.projTri2 (unfoldD (s k)))) := contHom_pair_sup p tC htC _ h2c
               have hpv : p.fn (Dom.sup tC, Dom.sup (fun k => RawF.projTri3 (unfoldD (s k)))) =
                   Dom.sup (fun k => p.fn (tC k, RawF.projTri3 (unfoldD (s k)))) := contHom_pair_sup p tC htC _ h3c
               dsimp only; unfold idD
               rw [hpt, hpu, hpv, ← rawF_sup_tri .id _ _ _ htC (fun k => p.mono (pair_le (htC k) (h2c k))) (fun k => p.mono (pair_le (htC k) (h3c k)))]
               rw [foldD_sup]
               · apply Dom.sup_le _ _ (fun k => foldHom.mono (show (F Dom).le (RawF.tri .id _ _ _) (RawF.tri .id _ _ _) from ⟨rfl, htC k, p.mono (pair_le (htC k) (h2c k)), p.mono (pair_le (htC k) (h3c k))⟩))
                 intro k; let m := max k k0
                 have hle0 := OmegaCPO.chain_le_of_le (C := F Dom) huf (Nat.le_max_right k k0); rw [hsk0] at hle0
                 cases hsm : unfoldD (s m) with
                 | tri tm t1m u1m v1m =>
                   rw [hsm] at hle0; obtain ⟨rfl, _⟩ := hle0
                   have hkm := Nat.le_max_left k k0
                   have h1m := RawF.projTri1_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf hkm); rw [hsm] at h1m
                   have h2m := RawF.projTri2_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf hkm); rw [hsm] at h2m
                   have h3m := RawF.projTri3_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf hkm); rw [hsm] at h3m
                   have htm : Dom.le (tC k) (p.fn (sortD 0, t1m)) := p.mono ⟨Dom.le_refl _, h1m⟩
                   have hls := Dom.le_sup evalK hch m; simp only [evalK, hsm] at hls
                   exact Dom.le_trans (foldHom.mono (show (F Dom).le (RawF.tri .id _ _ _) (RawF.tri .id _ _ _) from ⟨rfl, htm, p.mono (pair_le htm h2m), p.mono (pair_le htm h3m)⟩)) hls
                 | _ => rw [hsm] at hle0; exact False.elim hle0
               · intro k; exact ⟨rfl, htC k, p.mono (pair_le (htC k) (h2c k)), p.mono (pair_le (htC k) (h3c k))⟩)
        | fam t a0 b0 =>
          dsimp only; cases t
          case sup => exact Dom.bot_le _
          all_goals (
            have hac : Dom.Chain (fun k => RawF.projFamA (unfoldD (s k))) := fun k => RawF.projFamA_mono (huf k)
            have hbc : ∀ k w, Dom.le ((RawF.projFamB (unfoldD (s k))).fn w) ((RawF.projFamB (unfoldD (s (k + 1)))).fn w) :=
              fun k w => RawF.projFamB_mono (huf k) w
            let aC : Nat → D := fun k => p.fn (sortD 0, RawF.projFamA (unfoldD (s k)))
            have haC : Dom.Chain aC := fun k => p.mono ⟨Dom.le_refl _, hac k⟩
            have hpa : p.fn (sortD 0, Dom.sup (fun k => RawF.projFamA (unfoldD (s k)))) = Dom.sup aC := by
              have hc := p.cont (fun k => (sortD 0, RawF.projFamA (unfoldD (s k)))) (fun k => ⟨Dom.le_refl _, hac k⟩)
              have hsp : (PairCPO Dom Dom).sup (fun k => (sortD 0, RawF.projFamA (unfoldD (s k)))) =
                  (sortD 0, Dom.sup (fun k => RawF.projFamA (unfoldD (s k)))) := Prod.ext (OmegaCPO.sup_const (A := Dom) _) rfl
              rw [hsp] at hc; exact hc
            let bC (tagD : D) : Nat → ContHom Dom Dom :=
              fun k => p.comp ((ContHom.const Dom tagD).pair ((RawF.projFamB (unfoldD (s k))).comp (p.curryLeft (aC k))))
            have hbC (tagD : D) : ∀ k w, Dom.le ((bC tagD k).fn w) ((bC tagD (k + 1)).fn w) :=
              fun k w => p.mono (pair_le (Dom.le_refl tagD) (Dom.le_trans (hbc k (p.fn (aC k, w)))
                ((RawF.projFamB (unfoldD (s (k + 1)))).mono (p.mono (pair_le (haC k) (Dom.le_refl w))))))
            have hbodyEq : ∀ (tagD : D),
                p.comp ((ContHom.const Dom tagD).pair
                  ((ContHom.sup (fun k => RawF.projFamB (unfoldD (s k))) hbc).comp (p.curryLeft (Dom.sup aC)))) =
                ContHom.sup (bC tagD) (hbC tagD) := fun tagD => by
              apply ContHom.ext; intro w
              have hpw : p.fn (Dom.sup aC, w) = Dom.sup (fun k => p.fn (aC k, w)) := by
                have hc := p.cont (fun k => (aC k, w)) (fun k => ⟨haC k, Dom.le_refl w⟩)
                have hsp : (PairCPO Dom Dom).sup (fun k => (aC k, w)) = (Dom.sup aC, w) := Prod.ext rfl (OmegaCPO.sup_const (A := Dom) w)
                rw [hsp] at hc; exact hc
              have hbw : (ContHom.sup (fun k => RawF.projFamB (unfoldD (s k))) hbc).fn (Dom.sup (fun k => p.fn (aC k, w))) =
                  Dom.sup (fun k => (RawF.projFamB (unfoldD (s k))).fn (p.fn (aC k, w))) :=
                contHom_sup_apply _ hbc _ (fun k => p.mono ⟨haC k, Dom.le_refl w⟩)
              have hchb : Dom.Chain (fun k => (RawF.projFamB (unfoldD (s k))).fn (p.fn (aC k, w))) :=
                fun k => Dom.le_trans (hbc k (p.fn (aC k, w)))
                  ((RawF.projFamB (unfoldD (s (k + 1)))).mono (p.mono ⟨haC k, Dom.le_refl w⟩))
              have hp2 : p.fn (tagD, Dom.sup (fun k => (RawF.projFamB (unfoldD (s k))).fn (p.fn (aC k, w)))) =
                  Dom.sup (fun k => p.fn (tagD, (RawF.projFamB (unfoldD (s k))).fn (p.fn (aC k, w)))) := by
                have hc := p.cont (fun k => (tagD, (RawF.projFamB (unfoldD (s k))).fn (p.fn (aC k, w))))
                  (fun k => ⟨Dom.le_refl _, hchb k⟩)
                have hsp : (PairCPO Dom Dom).sup (fun k => (tagD, (RawF.projFamB (unfoldD (s k))).fn (p.fn (aC k, w)))) =
                    (tagD, Dom.sup (fun k => (RawF.projFamB (unfoldD (s k))).fn (p.fn (aC k, w)))) :=
                  Prod.ext (OmegaCPO.sup_const (A := Dom) _) rfl
                rw [hsp] at hc; exact hc
              change p.fn (tagD, (ContHom.sup _ hbc).fn (p.fn (Dom.sup aC, w))) = _
              rw [hpw, hbw, hp2]; rfl
            dsimp only [piD, sigmaD, wD, wfD]
            rw [hpa, hbodyEq]
            first
              | rw [← rawF_sup_fam .pi aC (bC (sortD 0)) haC (hbC (sortD 0))]
              | rw [← rawF_sup_fam .sigma aC (bC (sortD 0)) haC (hbC (sortD 0))]
              | rw [← rawF_sup_fam .w aC (bC (sortD 0)) haC (hbC (sortD 0))]
              | rw [← rawF_sup_fam (.wf _) aC (bC natD) haC (hbC natD)]
            rw [foldD_sup]
            · apply Dom.sup_le _ _ (fun k => foldHom.mono (show (F Dom).le (RawF.fam _ (aC k) _) (RawF.fam _ (aC (k + 1)) _) from ⟨rfl, haC k, hbC _ k⟩))
              intro k; let m := max k k0
              have hle0 := OmegaCPO.chain_le_of_le (C := F Dom) huf (Nat.le_max_right k k0); rw [hsk0] at hle0
              cases hsm : unfoldD (s m) with
              | fam tm am bm =>
                rw [hsm] at hle0; obtain ⟨rfl, _⟩ := hle0
                have hkm := Nat.le_max_left k k0
                have h1m := RawF.projFamA_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf hkm); rw [hsm] at h1m
                have h2m : ∀ w, Dom.le ((RawF.projFamB (unfoldD (s k))).fn w) (bm.fn w) := fun w => by
                  have h := RawF.projFamB_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf hkm) w; rw [hsm] at h; exact h
                have ham : Dom.le (aC k) (p.fn (sortD 0, am)) := p.mono ⟨Dom.le_refl _, h1m⟩
                have hls := Dom.le_sup evalK hch m; simp only [evalK, hsm, piD, sigmaD, wD, wfD] at hls
                refine Dom.le_trans ?_ hls
                exact foldHom.mono ⟨rfl, ham, fun w =>
                  p.mono (pair_le (Dom.le_refl _) (Dom.le_trans (h2m (p.fn (aC k, w))) (bm.mono (p.mono (pair_le ham (Dom.le_refl w))))))⟩
              | _ => rw [hsm] at hle0; exact False.elim hle0
            · intro k; exact ⟨rfl, haC k, hbC _ k⟩)
        | lam _ _ => dsimp only; rcases RawF.mkLam_eq_bot_or_lam _ with h | ⟨_, h⟩ <;> (rw [h]; exact Dom.bot_le _)
        | pair _ _ _ => dsimp only; rcases RawF.mkPair_eq_bot_or_pair _ _ with h | ⟨_, h⟩ <;> (rw [h]; exact Dom.bot_le _)
      · rw [dite_eq_right hne]; exact Dom.bot_le _
    · apply Dom.sup_le evalK _ hch
      intro k
      have hle : RawF.le (unfoldD (s k)) ((F Dom).sup (fun j => unfoldD (s j))) := (F Dom).le_sup _ huf k
      dsimp only [evalK]
      cases h1 : unfoldD (s k) <;>
        cases h2 : (F Dom).sup (fun j => unfoldD (s j)) <;>
        rw [h1, h2] at hle <;> dsimp only [RawF.le] at hle
      all_goals first
        | exact Dom.bot_le _
        | exact False.elim hle
        | (subst hle; rename_i t; cases t <;> exact Dom.le_refl _)
        | (obtain ⟨rfl, ha⟩ := hle; rename_i t _ _
           cases t <;> first | exact Dom.bot_le _ | exact foldHom.mono ⟨rfl, p.mono ⟨Dom.le_refl _, ha⟩⟩)
        | exact foldHom.mono ⟨p.mono ⟨Dom.le_refl _, hle.1⟩, p.mono ⟨Dom.le_refl _, hle.2⟩⟩
        | (obtain ⟨rfl, ht, hu, hv⟩ := hle; rename_i t t1 u1 v1 t2 u2 v2
           cases t <;> first | exact Dom.bot_le _ |
           (have ht' : Dom.le (p.fn (sortD 0, t1)) (p.fn (sortD 0, t2)) := p.mono ⟨Dom.le_refl _, ht⟩
            exact foldHom.mono ⟨rfl, ht', p.mono ⟨ht', hu⟩, p.mono ⟨ht', hv⟩⟩))
        | (obtain ⟨rfl, ha, hb⟩ := hle; rename_i t a1 b1 a2 b2
           cases t <;> first | exact Dom.bot_le _ |
           (have ha' : Dom.le (p.fn (sortD 0, a1)) (p.fn (sortD 0, a2)) := p.mono ⟨Dom.le_refl _, ha⟩
            exact foldHom.mono ⟨rfl, ha', fun w =>
              p.mono ⟨Dom.le_refl _, Dom.le_trans (hb (p.fn (p.fn (sortD 0, a1), w)))
                (b2.mono (p.mono ⟨ha', Dom.le_refl w⟩))⟩⟩))

/-- One-step value/type projector `pDStep p : (D × D) → D`. -/
noncomputable def pDStep (p : ContHom (PairCPO Dom Dom) Dom) :
    ContHom (PairCPO Dom Dom) Dom where
  fn q := match unfoldD q.1 with
    | .atom (.sort _) => (pTyStep p).fn q.2
    | .atom .nat => (pNatStep p).fn q.2
    | .sum a b => (pSumStep p).fn ((a, b), q.2)
    | .tri .id t u v => (pIdStep p).fn (((t, u), v), q.2)
    | .fam .pi a b =>
      lamD (p.comp ((b.comp (p.curryLeft a)).pair ((appDHom.curryLeft q.2).comp (p.curryLeft a))))
    | .fam .sigma a b =>
      let a' := p.fn (a, fstD q.2)
      pairD a' (p.fn (b.fn a', sndD q.2))
    | .fam .w s f =>
      match unfoldD q.2 with
      | .fam .sup a g =>
        let a' := p.fn (s, a)
        let f' := lamD (p.comp ((ContHom.const Dom (wD s f)).pair
          ((appDHom.curryLeft (g.fn botD)).comp (p.curryLeft (f.fn a')))))
        supD' a' f'
      | _ => botD
    | .fam (.wf l) s n =>
      match unfoldD q.2 with
      | .tri .supf _ a cs =>
        let a' := p.fn (s, a)
        supfD a' (p.fn (vecD l (wfD l s n) (n.fn a'), cs))
      | _ => botD
    | _ => botD
  mono {q1 q2} h := by
    have h1 : RawF.le (unfoldD q1.1) (unfoldD q2.1) := unfoldHom.mono h.1
    have h2 : RawF.le (unfoldD q1.2) (unfoldD q2.2) := unfoldHom.mono h.2
    cases hu1 : unfoldD q1.1 <;> cases hu2 : unfoldD q2.1 <;>
      rw [hu1, hu2] at h1 <;> dsimp only [RawF.le] at h1
    all_goals first
      | exact Dom.bot_le _
      | exact False.elim h1
      | (subst h1; rename_i t; cases t <;> first | exact Dom.bot_le _ | exact (pTyStep p).mono h.2 | exact (pNatStep p).mono h.2)
      | exact (pSumStep p).mono ⟨⟨h1.1, h1.2⟩, h.2⟩
      | (obtain ⟨rfl, ht, hu, hv⟩ := h1; rename_i t _ _ _ _ _ _
         cases t <;> first | exact Dom.bot_le _ | exact (pIdStep p).mono ⟨⟨⟨ht, hu⟩, hv⟩, h.2⟩)
      | (obtain ⟨rfl, ha, hb⟩ := h1; rename_i t a1 b1 a2 b2
         cases t with
         | pi =>
           exact foldHom.mono (RawF.le_mkLam fun w =>
             p.mono ⟨Dom.le_trans (hb (p.fn (a1, w))) (b2.mono (p.mono ⟨ha, Dom.le_refl w⟩)),
               appDHom.mono ⟨h.2, p.mono ⟨ha, Dom.le_refl w⟩⟩⟩)
         | sigma =>
           have ha' := p.mono (pair_le ha (fstDHom.mono h.2))
           exact foldHom.mono (RawF.le_mkPair ha'
             (p.mono (pair_le (Dom.le_trans (hb _) (b2.mono ha')) (sndDHom.mono h.2))))
         | w =>
           cases hx1 : unfoldD q1.2 <;> cases hx2 : unfoldD q2.2 <;>
             rw [hx1, hx2] at h2 <;> dsimp only [RawF.le] at h2
           all_goals first
             | exact Dom.bot_le _
             | exact False.elim h2
             | (obtain ⟨rfl, hxa, hxg⟩ := h2; rename_i tx _ _ _ _
                cases tx <;> first | exact Dom.bot_le _ |
                (have ha' := p.mono (pair_le ha hxa)
                 have hwle : Dom.le (wD a1 b1) (wD a2 b2) := foldHom.mono ⟨rfl, ha, hb⟩
                 have hf' : Dom.le (b1.fn (p.fn (a1, _))) (b2.fn (p.fn (a2, _))) :=
                   Dom.le_trans (hb _) (b2.mono ha')
                 exact foldHom.mono ⟨rfl, ha', fun _ => foldHom.mono (RawF.le_mkLam fun w =>
                   p.mono (pair_le hwle (appDHom.mono (pair_le (hxg botD) (p.mono (pair_le hf' (Dom.le_refl w)))))))⟩))
         | wf l =>
           cases hx1 : unfoldD q1.2 with
           | tri tx _ xa1 xcs1 =>
             cases hx2 : unfoldD q2.2 with
             | tri tx2 _ xa2 xcs2 =>
               rw [hx1, hx2] at h2; obtain ⟨rfl, _, hxa, hxcs⟩ := h2
               cases tx with
               | supf =>
                 have ha' := p.mono (pair_le ha hxa)
                 have hwle : Dom.le (wfD l a1 b1) (wfD l a2 b2) := foldHom.mono ⟨rfl, ha, hb⟩
                 have hn' : Dom.le (b1.fn (p.fn (a1, xa1))) (b2.fn (p.fn (a2, xa2))) :=
                   Dom.le_trans (hb _) (b2.mono ha')
                 dsimp only [supfD, vecD]
                 exact foldHom.mono (show (F Dom).le (RawF.tri .supf botD _ _) (RawF.tri .supf botD _ _) from ⟨rfl, Dom.le_refl _, ha',
                   p.mono (pair_le ((vecDHom l).mono (pair_le hwle hn')) hxcs)⟩)
               | id => exact Dom.bot_le _
             | _ => rw [hx1, hx2] at h2; exact False.elim h2
           | _ => exact Dom.bot_le _
         | sup => exact Dom.bot_le _)
  cont s hs := by
    have h1 : Dom.Chain (fun k => (s k).1) := fun k => (hs k).1
    have h2 : Dom.Chain (fun k => (s k).2) := fun k => (hs k).2
    have huf1 : (F Dom).Chain (fun k => unfoldD (s k).1) := fun k => unfoldHom.mono (h1 k)
    have huf2 : (F Dom).Chain (fun k => unfoldD (s k).2) := fun k => unfoldHom.mono (h2 k)
    let evalK : Nat → D := fun k => match unfoldD (s k).1 with
      | .atom (.sort _) => (pTyStep p).fn (s k).2
      | .atom .nat => (pNatStep p).fn (s k).2
      | .sum a b => (pSumStep p).fn ((a, b), (s k).2)
      | .tri .id t u v => (pIdStep p).fn (((t, u), v), (s k).2)
      | .fam .pi a b =>
        lamD (p.comp ((b.comp (p.curryLeft a)).pair ((appDHom.curryLeft (s k).2).comp (p.curryLeft a))))
      | .fam .sigma a b =>
        let a' := p.fn (a, fstD (s k).2)
        pairD a' (p.fn (b.fn a', sndD (s k).2))
      | .fam .w s' f =>
        match unfoldD (s k).2 with
        | .fam .sup a g =>
          let a' := p.fn (s', a)
          let f' := lamD (p.comp ((ContHom.const Dom (wD s' f)).pair
            ((appDHom.curryLeft (g.fn botD)).comp (p.curryLeft (f.fn a')))))
          supD' a' f'
        | _ => botD
      | .fam (.wf l) s' n =>
        match unfoldD (s k).2 with
        | .tri .supf _ a cs =>
          let a' := p.fn (s', a)
          supfD a' (p.fn (vecD l (wfD l s' n) (n.fn a'), cs))
        | _ => botD
      | _ => botD
    have hch : Dom.Chain evalK := fun k => by
      have h1k : RawF.le (unfoldD (s k).1) (unfoldD (s (k + 1)).1) := huf1 k
      have h2k : RawF.le (unfoldD (s k).2) (unfoldD (s (k + 1)).2) := huf2 k
      dsimp only [evalK]
      cases hu1 : unfoldD (s k).1 <;> cases hu2 : unfoldD (s (k + 1)).1 <;>
        rw [hu1, hu2] at h1k <;> dsimp only [RawF.le] at h1k
      all_goals first
        | exact Dom.bot_le _
        | exact False.elim h1k
        | (subst h1k; rename_i t; cases t <;> first | exact Dom.bot_le _ | exact (pTyStep p).mono (h2 k) | exact (pNatStep p).mono (h2 k))
        | exact (pSumStep p).mono ⟨⟨h1k.1, h1k.2⟩, h2 k⟩
        | (obtain ⟨rfl, ht, hu, hv⟩ := h1k; rename_i t _ _ _ _ _ _
           cases t <;> first | exact Dom.bot_le _ | exact (pIdStep p).mono ⟨⟨⟨ht, hu⟩, hv⟩, h2 k⟩)
        | (obtain ⟨rfl, ha, hb⟩ := h1k; rename_i t a1 b1 a2 b2
           cases t with
           | pi =>
             exact foldHom.mono (RawF.le_mkLam fun w =>
               p.mono ⟨Dom.le_trans (hb (p.fn (a1, w))) (b2.mono (p.mono ⟨ha, Dom.le_refl w⟩)),
                 appDHom.mono ⟨h2 k, p.mono ⟨ha, Dom.le_refl w⟩⟩⟩)
           | sigma =>
             have ha' := p.mono (pair_le ha (fstDHom.mono (h2 k)))
             exact foldHom.mono (RawF.le_mkPair ha'
               (p.mono (pair_le (Dom.le_trans (hb _) (b2.mono ha')) (sndDHom.mono (h2 k)))))
           | w =>
             cases hx1 : unfoldD (s k).2 <;> cases hx2 : unfoldD (s (k + 1)).2 <;>
               rw [hx1, hx2] at h2k <;> dsimp only [RawF.le] at h2k
             all_goals first
               | exact Dom.bot_le _
               | exact False.elim h2k
               | (obtain ⟨rfl, hxa, hxg⟩ := h2k; rename_i tx _ _ _ _
                  cases tx <;> first | exact Dom.bot_le _ |
                  (have ha' := p.mono (pair_le ha hxa)
                   have hwle : Dom.le (wD a1 b1) (wD a2 b2) := foldHom.mono ⟨rfl, ha, hb⟩
                   have hf' : Dom.le (b1.fn (p.fn (a1, _))) (b2.fn (p.fn (a2, _))) :=
                     Dom.le_trans (hb _) (b2.mono ha')
                   exact foldHom.mono ⟨rfl, ha', fun _ => foldHom.mono (RawF.le_mkLam fun w =>
                     p.mono (pair_le hwle (appDHom.mono (pair_le (hxg botD) (p.mono (pair_le hf' (Dom.le_refl w)))))))⟩))
           | wf l =>
             cases hx1 : unfoldD (s k).2 with
             | tri tx _ xa1 xcs1 =>
               cases hx2 : unfoldD (s (k + 1)).2 with
               | tri tx2 _ xa2 xcs2 =>
                 rw [hx1, hx2] at h2k; obtain ⟨rfl, _, hxa, hxcs⟩ := h2k
                 cases tx with
                 | supf =>
                   have ha' := p.mono (pair_le ha hxa)
                   have hwle : Dom.le (wfD l a1 b1) (wfD l a2 b2) := foldHom.mono ⟨rfl, ha, hb⟩
                   have hn' : Dom.le (b1.fn (p.fn (a1, xa1))) (b2.fn (p.fn (a2, xa2))) :=
                     Dom.le_trans (hb _) (b2.mono ha')
                   dsimp only [supfD, vecD]
                   exact foldHom.mono (show (F Dom).le (RawF.tri .supf botD _ _) (RawF.tri .supf botD _ _) from ⟨rfl, Dom.le_refl _, ha',
                     p.mono (pair_le ((vecDHom l).mono (pair_le hwle hn')) hxcs)⟩)
                 | id => exact Dom.bot_le _
               | _ => rw [hx1, hx2] at h2k; exact False.elim h2k
             | _ => exact Dom.bot_le _
           | sup => exact Dom.bot_le _)
    change (match unfoldD (Dom.sup (fun k => (s k).1)) with
      | .atom (.sort _) => (pTyStep p).fn (Dom.sup (fun k => (s k).2))
      | .atom .nat => (pNatStep p).fn (Dom.sup (fun k => (s k).2))
      | .sum a b => (pSumStep p).fn ((a, b), Dom.sup (fun k => (s k).2))
      | .tri .id t u v => (pIdStep p).fn (((t, u), v), Dom.sup (fun k => (s k).2))
      | .fam .pi a b =>
        lamD (p.comp ((b.comp (p.curryLeft a)).pair ((appDHom.curryLeft (Dom.sup (fun k => (s k).2))).comp (p.curryLeft a))))
      | .fam .sigma a b =>
        let a' := p.fn (a, fstD (Dom.sup (fun k => (s k).2)))
        pairD a' (p.fn (b.fn a', sndD (Dom.sup (fun k => (s k).2))))
      | .fam .w s' f =>
        match unfoldD (Dom.sup (fun k => (s k).2)) with
        | .fam .sup a g =>
          let a' := p.fn (s', a)
          let f' := lamD (p.comp ((ContHom.const Dom (wD s' f)).pair
            ((appDHom.curryLeft (g.fn botD)).comp (p.curryLeft (f.fn a')))))
          supD' a' f'
        | _ => botD
      | .fam (.wf l) s' n =>
        match unfoldD (Dom.sup (fun k => (s k).2)) with
        | .tri .supf _ a cs =>
          let a' := p.fn (s', a)
          supfD a' (p.fn (vecD l (wfD l s' n) (n.fn a'), cs))
        | _ => botD
      | _ => botD) = Dom.sup evalK
    rw [unfoldD_sup h1, unfoldD_sup h2]
    apply Dom.le_antisymm
    · classical
      change Dom.le (match RawF.sup (fun k => unfoldD (s k).1) with
        | .atom (.sort _) => (pTyStep p).fn (Dom.sup (fun k => (s k).2))
        | .atom .nat => (pNatStep p).fn (Dom.sup (fun k => (s k).2))
        | .sum a b => (pSumStep p).fn ((a, b), Dom.sup (fun k => (s k).2))
        | .tri .id t u v => (pIdStep p).fn (((t, u), v), Dom.sup (fun k => (s k).2))
        | .fam .pi a b =>
          lamD (p.comp ((b.comp (p.curryLeft a)).pair ((appDHom.curryLeft (Dom.sup (fun k => (s k).2))).comp (p.curryLeft a))))
        | .fam .sigma a b =>
          let a' := p.fn (a, fstD (Dom.sup (fun k => (s k).2)))
          pairD a' (p.fn (b.fn a', sndD (Dom.sup (fun k => (s k).2))))
        | .fam .w s' f =>
          match RawF.sup (fun k => unfoldD (s k).2) with
          | .fam .sup a g =>
            let a' := p.fn (s', a)
            let f' := lamD (p.comp ((ContHom.const Dom (wD s' f)).pair
              ((appDHom.curryLeft (g.fn botD)).comp (p.curryLeft (f.fn a')))))
            supD' a' f'
          | _ => botD
        | .fam (.wf l) s' n =>
          match RawF.sup (fun k => unfoldD (s k).2) with
          | .tri .supf _ a cs =>
            let a' := p.fn (s', a)
            supfD a' (p.fn (vecD l (wfD l s' n) (n.fn a'), cs))
          | _ => botD
        | _ => botD) (Dom.sup evalK)
      have hs1_def : RawF.sup (fun k => unfoldD (s k).1) = RawF.sup (fun k => unfoldD (s k).1) := rfl
      by_cases hne1 : ∃ k, unfoldD (s k).1 ≠ .bot
      · let k1 := Classical.choose hne1
        have hk1 : unfoldD (s k1).1 ≠ .bot := Classical.choose_spec hne1
        have huf1' : ∀ k, (unfoldD (s k).1).le (unfoldD (s (k + 1)).1) := huf1
        have hs1 : RawF.sup (fun k => unfoldD (s k).1) =
            match unfoldD (s k1).1 with
            | .bot => .bot | .atom t => .atom t
            | .tag1 t _ => .tag1 t (Dom.sup fun k => RawF.projTag1 (unfoldD (s k).1))
            | .sum _ _ => .sum (Dom.sup fun k => RawF.projSumL (unfoldD (s k).1)) (Dom.sup fun k => RawF.projSumR (unfoldD (s k).1))
            | .tri t _ _ _ => .tri t (Dom.sup fun k => RawF.projTri1 (unfoldD (s k).1))
                (Dom.sup fun k => RawF.projTri2 (unfoldD (s k).1)) (Dom.sup fun k => RawF.projTri3 (unfoldD (s k).1))
            | .fam t _ _ => .fam t (Dom.sup fun k => RawF.projFamA (unfoldD (s k).1))
                (ContHom.sup (fun k => RawF.projFamB (unfoldD (s k).1)) (fun k w => RawF.projFamB_mono (huf1 k) w))
            | .lam _ _ => RawF.mkLam (ContHom.sup (fun k => RawF.projLamF (unfoldD (s k).1)) (fun k w => RawF.projLamF_mono (huf1 k) w))
            | .pair _ _ _ => RawF.mkPair (Dom.sup fun k => RawF.fstF (unfoldD (s k).1)) (Dom.sup fun k => RawF.sndF (unfoldD (s k).1)) := by
          unfold RawF.sup; rw [dite_eq_left huf1', dite_eq_left hne1]; dsimp only [k1]; cases unfoldD (s (Classical.choose hne1)).1 <;> rfl
        rw [hs1]
        cases hsk1 : unfoldD (s k1).1 with
        | bot => exact absurd hsk1 hk1
        | atom t =>
          dsimp only; cases t
          case sort l =>
            rw [(pTyStep p).cont _ h2]
            apply Dom.sup_le _ _ (fun k => (pTyStep p).mono (h2 k))
            intro k; let m := max k k1
            have hle0 := OmegaCPO.chain_le_of_le (C := F Dom) huf1 (Nat.le_max_right k k1); rw [hsk1] at hle0
            cases hsm : unfoldD (s m).1 with
            | atom tm =>
              rw [hsm] at hle0; subst hle0
              have hls := Dom.le_sup evalK hch m; simp only [evalK, hsm] at hls
              exact Dom.le_trans ((pTyStep p).mono (OmegaCPO.chain_le_of_le h2 (Nat.le_max_left k k1))) hls
            | _ => rw [hsm] at hle0; exact False.elim hle0
          case nat =>
            rw [(pNatStep p).cont _ h2]
            apply Dom.sup_le _ _ (fun k => (pNatStep p).mono (h2 k))
            intro k; let m := max k k1
            have hle0 := OmegaCPO.chain_le_of_le (C := F Dom) huf1 (Nat.le_max_right k k1); rw [hsk1] at hle0
            cases hsm : unfoldD (s m).1 with
            | atom tm =>
              rw [hsm] at hle0; subst hle0
              have hls := Dom.le_sup evalK hch m; simp only [evalK, hsm] at hls
              exact Dom.le_trans ((pNatStep p).mono (OmegaCPO.chain_le_of_le h2 (Nat.le_max_left k k1))) hls
            | _ => rw [hsm] at hle0; exact False.elim hle0
          all_goals exact Dom.bot_le _
        | sum a0 b0 =>
          dsimp only
          have hac : Dom.Chain (fun k => RawF.projSumL (unfoldD (s k).1)) := fun k => RawF.projSumL_mono (huf1 k)
          have hbc : Dom.Chain (fun k => RawF.projSumR (unfoldD (s k).1)) := fun k => RawF.projSumR_mono (huf1 k)
          have hcp : (PairCPO (PairCPO Dom Dom) Dom).Chain (fun k =>
              ((RawF.projSumL (unfoldD (s k).1), RawF.projSumR (unfoldD (s k).1)), (s k).2)) :=
            fun k => ⟨⟨hac k, hbc k⟩, h2 k⟩
          have hc := (pSumStep p).cont _ hcp
          change (pSumStep p).fn ((Dom.sup _, Dom.sup _), Dom.sup _) = _ at hc
          rw [hc]
          apply Dom.sup_le _ _ (fun k => (pSumStep p).mono (hcp k))
          intro k; let m := max k k1
          have hle0 := OmegaCPO.chain_le_of_le (C := F Dom) huf1 (Nat.le_max_right k k1); rw [hsk1] at hle0
          cases hsm : unfoldD (s m).1 with
          | sum am bm =>
            have hkm := Nat.le_max_left k k1
            have h1m := RawF.projSumL_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf1 hkm); rw [hsm] at h1m
            have h2m := RawF.projSumR_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf1 hkm); rw [hsm] at h2m
            have hls := Dom.le_sup evalK hch m; simp only [evalK, hsm] at hls
            exact Dom.le_trans ((pSumStep p).mono ⟨⟨h1m, h2m⟩, OmegaCPO.chain_le_of_le h2 hkm⟩) hls
          | _ => rw [hsm] at hle0; exact False.elim hle0
        | tri t t0 u0 v0 =>
          dsimp only; cases t
          case id =>
            have h1c : Dom.Chain (fun k => RawF.projTri1 (unfoldD (s k).1)) := fun k => RawF.projTri1_mono (huf1 k)
            have h2c : Dom.Chain (fun k => RawF.projTri2 (unfoldD (s k).1)) := fun k => RawF.projTri2_mono (huf1 k)
            have h3c : Dom.Chain (fun k => RawF.projTri3 (unfoldD (s k).1)) := fun k => RawF.projTri3_mono (huf1 k)
            have hcp : (PairCPO (PairCPO (PairCPO Dom Dom) Dom) Dom).Chain (fun k =>
                (((RawF.projTri1 (unfoldD (s k).1), RawF.projTri2 (unfoldD (s k).1)), RawF.projTri3 (unfoldD (s k).1)), (s k).2)) :=
              fun k => ⟨⟨⟨h1c k, h2c k⟩, h3c k⟩, h2 k⟩
            have hc := (pIdStep p).cont _ hcp
            change (pIdStep p).fn (((Dom.sup _, Dom.sup _), Dom.sup _), Dom.sup _) = _ at hc
            dsimp only; rw [hc]
            apply Dom.sup_le _ _ (fun k => (pIdStep p).mono (hcp k))
            intro k; let m := max k k1
            have hle0 := OmegaCPO.chain_le_of_le (C := F Dom) huf1 (Nat.le_max_right k k1); rw [hsk1] at hle0
            cases hsm : unfoldD (s m).1 with
            | tri tm t1m u1m v1m =>
              rw [hsm] at hle0; obtain ⟨rfl, _⟩ := hle0
              have hkm := Nat.le_max_left k k1
              have h1m := RawF.projTri1_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf1 hkm); rw [hsm] at h1m
              have h2m := RawF.projTri2_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf1 hkm); rw [hsm] at h2m
              have h3m := RawF.projTri3_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf1 hkm); rw [hsm] at h3m
              have hls := Dom.le_sup evalK hch m; simp only [evalK, hsm] at hls
              exact Dom.le_trans ((pIdStep p).mono ⟨⟨⟨h1m, h2m⟩, h3m⟩, OmegaCPO.chain_le_of_le h2 hkm⟩) hls
            | _ => rw [hsm] at hle0; exact False.elim hle0
          case supf => exact Dom.bot_le _
        | fam t a0 b0 =>
          dsimp only
          have hac : Dom.Chain (fun k => RawF.projFamA (unfoldD (s k).1)) := fun k => RawF.projFamA_mono (huf1 k)
          have hbc : ∀ k w, Dom.le ((RawF.projFamB (unfoldD (s k).1)).fn w) ((RawF.projFamB (unfoldD (s (k + 1)).1)).fn w) :=
            fun k w => RawF.projFamB_mono (huf1 k) w
          cases t with
          | pi =>
            let fnK : Nat → ContHom Dom Dom := fun k =>
              p.comp (((RawF.projFamB (unfoldD (s k).1)).comp (p.curryLeft (RawF.projFamA (unfoldD (s k).1)))).pair
                ((appDHom.curryLeft (s k).2).comp (p.curryLeft (RawF.projFamA (unfoldD (s k).1)))))
            have hfnK : ∀ k w, Dom.le ((fnK k).fn w) ((fnK (k + 1)).fn w) := fun k w =>
              p.mono ⟨Dom.le_trans (hbc k _) ((RawF.projFamB (unfoldD (s (k + 1)).1)).mono (p.mono ⟨hac k, Dom.le_refl w⟩)),
                appDHom.mono ⟨h2 k, p.mono ⟨hac k, Dom.le_refl w⟩⟩⟩
            have hEq : p.comp (((ContHom.sup (fun k => RawF.projFamB (unfoldD (s k).1)) hbc).comp
                  (p.curryLeft (Dom.sup (fun k => RawF.projFamA (unfoldD (s k).1))))).pair
                  ((appDHom.curryLeft (Dom.sup (fun k => (s k).2))).comp
                    (p.curryLeft (Dom.sup (fun k => RawF.projFamA (unfoldD (s k).1)))))) = ContHom.sup fnK hfnK := by
              apply ContHom.ext; intro w
              have hpw : p.fn (Dom.sup (fun k => RawF.projFamA (unfoldD (s k).1)), w) =
                  Dom.sup (fun k => p.fn (RawF.projFamA (unfoldD (s k).1), w)) := by
                have hc := p.cont (fun k => (RawF.projFamA (unfoldD (s k).1), w)) (fun k => ⟨hac k, Dom.le_refl w⟩)
                have hsp : (PairCPO Dom Dom).sup (fun k => (RawF.projFamA (unfoldD (s k).1), w)) =
                    (Dom.sup (fun k => RawF.projFamA (unfoldD (s k).1)), w) := Prod.ext rfl (OmegaCPO.sup_const (A := Dom) w)
                rw [hsp] at hc; exact hc
              have hchp : Dom.Chain (fun k => p.fn (RawF.projFamA (unfoldD (s k).1), w)) :=
                fun k => p.mono ⟨hac k, Dom.le_refl w⟩
              have hbw := contHom_sup_apply _ hbc _ hchp
              have hap := contHom_pair_sup appDHom (fun k => (s k).2) h2 _ hchp
              have hchb : Dom.Chain (fun k => (RawF.projFamB (unfoldD (s k).1)).fn (p.fn (RawF.projFamA (unfoldD (s k).1), w))) :=
                fun k => Dom.le_trans (hbc k _) ((RawF.projFamB (unfoldD (s (k + 1)).1)).mono (hchp k))
              have hcha : Dom.Chain (fun k => appD (s k).2 (p.fn (RawF.projFamA (unfoldD (s k).1), w))) :=
                fun k => appDHom.mono (pair_le (h2 k) (hchp k))
              change p.fn ((ContHom.sup _ hbc).fn (p.fn (Dom.sup _, w)), appD (Dom.sup _) (p.fn (Dom.sup _, w))) = _
              rw [hpw, hbw]; change p.fn (Dom.sup _, appDHom.fn (Dom.sup _, Dom.sup _)) = _
              rw [hap]; change p.fn (Dom.sup _, Dom.sup (fun k => appD (s k).2 (p.fn (RawF.projFamA (unfoldD (s k).1), w)))) = _
              rw [contHom_pair_sup p _ hchb _ hcha]; rfl
            dsimp only; rw [hEq]; unfold lamD
            rw [← rawF_sup_mkLam fnK hfnK]
            rw [foldD_sup _ (fun k => RawF.le_mkLam (hfnK k))]
            apply Dom.sup_le _ _ (fun k => foldHom.mono (RawF.le_mkLam (hfnK k)))
            intro k; let m := max k k1
            have hle0 := OmegaCPO.chain_le_of_le (C := F Dom) huf1 (Nat.le_max_right k k1); rw [hsk1] at hle0
            cases hsm : unfoldD (s m).1 with
            | fam tm am bm =>
              rw [hsm] at hle0; obtain ⟨rfl, _⟩ := hle0
              have hkm := Nat.le_max_left k k1
              have h1m := RawF.projFamA_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf1 hkm); rw [hsm] at h1m
              have h2m : ∀ w, Dom.le ((RawF.projFamB (unfoldD (s k).1)).fn w) (bm.fn w) := fun w => by
                have h := RawF.projFamB_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf1 hkm) w; rw [hsm] at h; exact h
              have hls := Dom.le_sup evalK hch m; simp only [evalK, hsm, lamD] at hls
              exact Dom.le_trans (foldHom.mono (RawF.le_mkLam fun w => by
                change Dom.le (p.fn (_, appDHom.fn _)) (p.fn (_, appDHom.fn _))
                exact p.mono (pair_le (Dom.le_trans (h2m _) (bm.mono (p.mono (pair_le h1m (Dom.le_refl w)))))
                  (appDHom.mono (pair_le (OmegaCPO.chain_le_of_le h2 hkm) (p.mono (pair_le h1m (Dom.le_refl w)))))))) hls
            | _ => rw [hsm] at hle0; exact False.elim hle0
          | sigma =>
            have hfst : fstD (Dom.sup (fun k => (s k).2)) = Dom.sup (fun k => fstD (s k).2) := fstDHom.cont _ h2
            have hsnd : sndD (Dom.sup (fun k => (s k).2)) = Dom.sup (fun k => sndD (s k).2) := sndDHom.cont _ h2
            let aC : Nat → D := fun k => p.fn (RawF.projFamA (unfoldD (s k).1), fstD (s k).2)
            have haC : Dom.Chain aC := fun k => p.mono ⟨hac k, fstDHom.mono (h2 k)⟩
            have hpa : p.fn (Dom.sup (fun k => RawF.projFamA (unfoldD (s k).1)), Dom.sup (fun k => fstD (s k).2)) = Dom.sup aC :=
              contHom_pair_sup p _ hac _ (fun k => fstDHom.mono (h2 k))
            have hba := contHom_sup_apply _ hbc aC haC
            have hchb : Dom.Chain (fun k => (RawF.projFamB (unfoldD (s k).1)).fn (aC k)) :=
              fun k => Dom.le_trans (hbc k (aC k)) ((RawF.projFamB (unfoldD (s (k + 1)).1)).mono (haC k))
            have hpb : p.fn (Dom.sup (fun k => (RawF.projFamB (unfoldD (s k).1)).fn (aC k)), Dom.sup (fun k => sndD (s k).2)) =
                Dom.sup (fun k => p.fn ((RawF.projFamB (unfoldD (s k).1)).fn (aC k), sndD (s k).2)) :=
              contHom_pair_sup p _ hchb _ (fun k => sndDHom.mono (h2 k))
            have hch2 : Dom.Chain (fun k => p.fn ((RawF.projFamB (unfoldD (s k).1)).fn (aC k), sndD (s k).2)) :=
              fun k => p.mono (pair_le (hchb k) (sndDHom.mono (h2 k)))
            dsimp only; unfold pairD
            rw [hfst, hsnd, hpa, hba, hpb]
            rw [← rawF_sup_mkPair aC _ haC hch2]
            rw [foldD_sup _ (fun k => RawF.le_mkPair (haC k) (hch2 k))]
            apply Dom.sup_le _ _ (fun k => foldHom.mono (RawF.le_mkPair (haC k) (hch2 k)))
            intro k; let m := max k k1
            have hle0 := OmegaCPO.chain_le_of_le (C := F Dom) huf1 (Nat.le_max_right k k1); rw [hsk1] at hle0
            cases hsm : unfoldD (s m).1 with
            | fam tm am bm =>
              rw [hsm] at hle0; obtain ⟨rfl, _⟩ := hle0
              have hkm := Nat.le_max_left k k1
              have h1m := RawF.projFamA_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf1 hkm); rw [hsm] at h1m
              have h2m : ∀ w, Dom.le ((RawF.projFamB (unfoldD (s k).1)).fn w) (bm.fn w) := fun w => by
                have h := RawF.projFamB_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf1 hkm) w; rw [hsm] at h; exact h
              have ham : Dom.le (aC k) (p.fn (am, fstD (s m).2)) :=
                p.mono ⟨h1m, fstDHom.mono (OmegaCPO.chain_le_of_le h2 hkm)⟩
              have hls := Dom.le_sup evalK hch m; simp only [evalK, hsm] at hls
              exact Dom.le_trans (foldHom.mono (RawF.le_mkPair ham
                (p.mono (pair_le (Dom.le_trans (h2m _) (bm.mono ham)) (sndDHom.mono (OmegaCPO.chain_le_of_le h2 hkm)))))) hls
            | _ => rw [hsm] at hle0; exact False.elim hle0
          | w =>
            by_cases hne2 : ∃ k, unfoldD (s k).2 ≠ .bot
            · let k2 := Classical.choose hne2
              have hk2 : unfoldD (s k2).2 ≠ .bot := Classical.choose_spec hne2
              have huf2' : ∀ k, (unfoldD (s k).2).le (unfoldD (s (k + 1)).2) := huf2
              have hs2 : RawF.sup (fun k => unfoldD (s k).2) =
                  match unfoldD (s k2).2 with
                  | .bot => .bot | .atom t => .atom t
                  | .tag1 t _ => .tag1 t (Dom.sup fun k => RawF.projTag1 (unfoldD (s k).2))
                  | .sum _ _ => .sum (Dom.sup fun k => RawF.projSumL (unfoldD (s k).2)) (Dom.sup fun k => RawF.projSumR (unfoldD (s k).2))
                  | .tri t _ _ _ => .tri t (Dom.sup fun k => RawF.projTri1 (unfoldD (s k).2))
                      (Dom.sup fun k => RawF.projTri2 (unfoldD (s k).2)) (Dom.sup fun k => RawF.projTri3 (unfoldD (s k).2))
                  | .fam t _ _ => .fam t (Dom.sup fun k => RawF.projFamA (unfoldD (s k).2))
                      (ContHom.sup (fun k => RawF.projFamB (unfoldD (s k).2)) (fun k w => RawF.projFamB_mono (huf2 k) w))
                  | .lam _ _ => RawF.mkLam (ContHom.sup (fun k => RawF.projLamF (unfoldD (s k).2)) (fun k w => RawF.projLamF_mono (huf2 k) w))
                  | .pair _ _ _ => RawF.mkPair (Dom.sup fun k => RawF.fstF (unfoldD (s k).2)) (Dom.sup fun k => RawF.sndF (unfoldD (s k).2)) := by
                unfold RawF.sup; rw [dite_eq_left huf2', dite_eq_left hne2]; dsimp only [k2]; cases unfoldD (s (Classical.choose hne2)).2 <;> rfl
              rw [hs2]
              cases hsk2 : unfoldD (s k2).2 with
              | bot => exact absurd hsk2 hk2
              | fam tx xa0 xg0 =>
                dsimp only; cases tx
                case sup =>
                  have hxac : Dom.Chain (fun k => RawF.projFamA (unfoldD (s k).2)) := fun k => RawF.projFamA_mono (huf2 k)
                  have hxgc : Dom.Chain (fun k => (RawF.projFamB (unfoldD (s k).2)).fn botD) :=
                    fun k => RawF.projFamB_mono (huf2 k) botD
                  let aC : Nat → D := fun k => p.fn (RawF.projFamA (unfoldD (s k).1), RawF.projFamA (unfoldD (s k).2))
                  have haC : Dom.Chain aC := fun k => p.mono ⟨hac k, hxac k⟩
                  have hpa : p.fn (Dom.sup (fun k => RawF.projFamA (unfoldD (s k).1)),
                      Dom.sup (fun k => RawF.projFamA (unfoldD (s k).2))) = Dom.sup aC :=
                    contHom_pair_sup p _ hac _ hxac
                  have hba := contHom_sup_apply _ hbc aC haC
                  have hchb : Dom.Chain (fun k => (RawF.projFamB (unfoldD (s k).1)).fn (aC k)) :=
                    fun k => Dom.le_trans (hbc k (aC k)) ((RawF.projFamB (unfoldD (s (k + 1)).1)).mono (haC k))
                  let wC : Nat → D := fun k => wD (RawF.projFamA (unfoldD (s k).1)) (RawF.projFamB (unfoldD (s k).1))
                  have hwC : Dom.Chain wC := fun k => foldHom.mono ⟨rfl, hac k, hbc k⟩
                  have hwSup : wD (Dom.sup (fun k => RawF.projFamA (unfoldD (s k).1)))
                      (ContHom.sup (fun k => RawF.projFamB (unfoldD (s k).1)) hbc) = Dom.sup wC := by
                    unfold wD; rw [← rawF_sup_fam .w _ _ hac hbc]; exact foldD_sup _ (fun k => ⟨rfl, hac k, hbc k⟩)
                  let fK : Nat → ContHom Dom Dom := fun k =>
                    p.comp ((ContHom.const Dom (wC k)).pair
                      ((appDHom.curryLeft ((RawF.projFamB (unfoldD (s k).2)).fn botD)).comp
                        (p.curryLeft ((RawF.projFamB (unfoldD (s k).1)).fn (aC k)))))
                  have hfK : ∀ k w, Dom.le ((fK k).fn w) ((fK (k + 1)).fn w) := fun k w =>
                    p.mono ⟨hwC k, appDHom.mono ⟨hxgc k, p.mono ⟨hchb k, Dom.le_refl w⟩⟩⟩
                  have hfEq : p.comp ((ContHom.const Dom (Dom.sup wC)).pair
                      ((appDHom.curryLeft (Dom.sup fun k => (RawF.projFamB (unfoldD (s k).2)).fn botD)).comp
                        (p.curryLeft (Dom.sup fun k => (RawF.projFamB (unfoldD (s k).1)).fn (aC k))))) =
                      ContHom.sup fK hfK := by
                    apply ContHom.ext; intro w
                    have hpw : p.fn (Dom.sup (fun k => (RawF.projFamB (unfoldD (s k).1)).fn (aC k)), w) =
                        Dom.sup (fun k => p.fn ((RawF.projFamB (unfoldD (s k).1)).fn (aC k), w)) := by
                      have hc := p.cont (fun k => ((RawF.projFamB (unfoldD (s k).1)).fn (aC k), w))
                        (fun k => ⟨hchb k, Dom.le_refl w⟩)
                      have hsp : (PairCPO Dom Dom).sup (fun k => ((RawF.projFamB (unfoldD (s k).1)).fn (aC k), w)) =
                          (Dom.sup (fun k => (RawF.projFamB (unfoldD (s k).1)).fn (aC k)), w) :=
                        Prod.ext rfl (OmegaCPO.sup_const (A := Dom) w)
                      rw [hsp] at hc; exact hc
                    have hchp : Dom.Chain (fun k => p.fn ((RawF.projFamB (unfoldD (s k).1)).fn (aC k), w)) :=
                      fun k => p.mono ⟨hchb k, Dom.le_refl w⟩
                    have hap := contHom_pair_sup appDHom _ hxgc _ hchp
                    have hcha : Dom.Chain (fun k => appD ((RawF.projFamB (unfoldD (s k).2)).fn botD)
                        (p.fn ((RawF.projFamB (unfoldD (s k).1)).fn (aC k), w))) :=
                      fun k => appDHom.mono (pair_le (hxgc k) (hchp k))
                    change p.fn (Dom.sup wC, appD (Dom.sup _) (p.fn (Dom.sup _, w))) = _
                    rw [hpw]; change p.fn (Dom.sup wC, appDHom.fn (Dom.sup _, Dom.sup _)) = _
                    rw [hap]; change p.fn (Dom.sup wC, Dom.sup (fun k => appD ((RawF.projFamB (unfoldD (s k).2)).fn botD) (p.fn ((RawF.projFamB (unfoldD (s k).1)).fn (aC k), w)))) = _
                    rw [contHom_pair_sup p wC hwC _ hcha]; rfl
                  have hlamSup : lamD (ContHom.sup fK hfK) = Dom.sup (fun k => lamD (fK k)) := by
                    unfold lamD; rw [← rawF_sup_mkLam fK hfK, foldD_sup _ (fun k => RawF.le_mkLam (hfK k))]
                  dsimp only; unfold supD'
                  rw [hpa, hba, hwSup]
                  change Dom.le (foldD (RawF.fam .sup (Dom.sup aC) (ContHom.const Dom (lamD (p.comp ((ContHom.const Dom (Dom.sup wC)).pair
                    ((appDHom.curryLeft (Dom.sup fun k => (RawF.projFamB (unfoldD (s k).2)).fn botD)).comp
                      (p.curryLeft (Dom.sup fun k => (RawF.projFamB (unfoldD (s k).1)).fn (aC k)))))))))) _
                  rw [hfEq, hlamSup]
                  have hcc : ∀ k w, Dom.le ((ContHom.const Dom (lamD (fK k))).fn w)
                      ((ContHom.const Dom (lamD (fK (k + 1)))).fn w) :=
                    fun k _ => foldHom.mono (RawF.le_mkLam (hfK k))
                  have hcs : ContHom.const Dom (Dom.sup (fun k => lamD (fK k))) =
                      ContHom.sup (fun k => ContHom.const Dom (lamD (fK k))) hcc := by
                    apply ContHom.ext; intro _; rfl
                  rw [hcs, ← rawF_sup_fam .sup aC _ haC hcc]
                  rw [foldD_sup]
                  · apply Dom.sup_le _ _ (fun k => foldHom.mono (show (F Dom).le (RawF.fam .sup _ _) (RawF.fam .sup _ _) from ⟨rfl, haC k, hcc k⟩))
                    intro k; let m := max k (max k1 k2)
                    have hk1m : k1 ≤ m := Nat.le_trans (Nat.le_max_left k1 k2) (Nat.le_max_right k (max k1 k2))
                    have hk2m : k2 ≤ m := Nat.le_trans (Nat.le_max_right k1 k2) (Nat.le_max_right k (max k1 k2))
                    have hkm : k ≤ m := Nat.le_max_left k (max k1 k2)
                    have hle1 := OmegaCPO.chain_le_of_le (C := F Dom) huf1 hk1m; rw [hsk1] at hle1
                    have hle2 := OmegaCPO.chain_le_of_le (C := F Dom) huf2 hk2m; rw [hsk2] at hle2
                    cases hsm1 : unfoldD (s m).1 with
                    | fam tm1 am1 bm1 =>
                      rw [hsm1] at hle1; obtain ⟨rfl, _⟩ := hle1
                      cases hsm2 : unfoldD (s m).2 with
                      | fam tm2 am2 gm2 =>
                        rw [hsm2] at hle2; obtain ⟨rfl, _⟩ := hle2
                        have h1m := RawF.projFamA_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf1 hkm); rw [hsm1] at h1m
                        have h2m : ∀ w, Dom.le ((RawF.projFamB (unfoldD (s k).1)).fn w) (bm1.fn w) := fun w => by
                          have h := RawF.projFamB_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf1 hkm) w; rw [hsm1] at h; exact h
                        have hx1m := RawF.projFamA_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf2 hkm); rw [hsm2] at hx1m
                        have hx2m := RawF.projFamB_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf2 hkm) botD; rw [hsm2] at hx2m
                        have ham : Dom.le (aC k) (p.fn (am1, am2)) := p.mono ⟨h1m, hx1m⟩
                        have hwm : Dom.le (wC k) (wD am1 bm1) := foldHom.mono ⟨rfl, h1m, h2m⟩
                        have hbm : Dom.le ((RawF.projFamB (unfoldD (s k).1)).fn (aC k)) (bm1.fn (p.fn (am1, am2))) :=
                          Dom.le_trans (h2m _) (bm1.mono ham)
                        have hls := Dom.le_sup evalK hch m; simp only [evalK, hsm1, hsm2, supD'] at hls
                        have hlamLe : Dom.le (lamD (fK k))
                            (lamD (p.comp ((ContHom.const Dom (wD am1 bm1)).pair
                              ((appDHom.curryLeft (gm2.fn botD)).comp (p.curryLeft (bm1.fn (p.fn (am1, am2)))))))) :=
                          foldHom.mono (RawF.le_mkLam fun w => by
                            change Dom.le (p.fn (_, appDHom.fn _)) (p.fn (_, appDHom.fn _))
                            exact p.mono (pair_le hwm (appDHom.mono (pair_le hx2m (p.mono (pair_le hbm (Dom.le_refl w)))))))
                        exact Dom.le_trans (foldHom.mono (show (F Dom).le (RawF.fam .sup (aC k) (ContHom.const Dom (lamD (fK k))))
                          (RawF.fam .sup (p.fn (am1, am2)) (ContHom.const Dom _)) from ⟨rfl, ham, fun _ => hlamLe⟩)) hls
                      | _ => rw [hsm2] at hle2; exact False.elim hle2
                    | _ => rw [hsm1] at hle1; exact False.elim hle1
                  · intro k; exact ⟨rfl, haC k, hcc k⟩
                all_goals exact Dom.bot_le _
              | lam _ _ => dsimp only; rcases RawF.mkLam_eq_bot_or_lam _ with h | ⟨_, h⟩ <;> (rw [h]; exact Dom.bot_le _)
              | pair _ _ _ => dsimp only; rcases RawF.mkPair_eq_bot_or_pair _ _ with h | ⟨_, h⟩ <;> (rw [h]; exact Dom.bot_le _)
              | _ => exact Dom.bot_le _
            · have hs2b : RawF.sup (fun k => unfoldD (s k).2) = .bot := by
                unfold RawF.sup; exact (dite_eq_left huf2).trans (dite_eq_right hne2)
              rw [hs2b]; exact Dom.bot_le _
          | wf l =>
            by_cases hne2 : ∃ k, unfoldD (s k).2 ≠ .bot
            · let k2 := Classical.choose hne2
              have hk2 : unfoldD (s k2).2 ≠ .bot := Classical.choose_spec hne2
              have huf2' : ∀ k, (unfoldD (s k).2).le (unfoldD (s (k + 1)).2) := huf2
              have hs2 : RawF.sup (fun k => unfoldD (s k).2) =
                  match unfoldD (s k2).2 with
                  | .bot => .bot | .atom t => .atom t
                  | .tag1 t _ => .tag1 t (Dom.sup fun k => RawF.projTag1 (unfoldD (s k).2))
                  | .sum _ _ => .sum (Dom.sup fun k => RawF.projSumL (unfoldD (s k).2)) (Dom.sup fun k => RawF.projSumR (unfoldD (s k).2))
                  | .tri t _ _ _ => .tri t (Dom.sup fun k => RawF.projTri1 (unfoldD (s k).2))
                      (Dom.sup fun k => RawF.projTri2 (unfoldD (s k).2)) (Dom.sup fun k => RawF.projTri3 (unfoldD (s k).2))
                  | .fam t _ _ => .fam t (Dom.sup fun k => RawF.projFamA (unfoldD (s k).2))
                      (ContHom.sup (fun k => RawF.projFamB (unfoldD (s k).2)) (fun k w => RawF.projFamB_mono (huf2 k) w))
                  | .lam _ _ => RawF.mkLam (ContHom.sup (fun k => RawF.projLamF (unfoldD (s k).2)) (fun k w => RawF.projLamF_mono (huf2 k) w))
                  | .pair _ _ _ => RawF.mkPair (Dom.sup fun k => RawF.fstF (unfoldD (s k).2)) (Dom.sup fun k => RawF.sndF (unfoldD (s k).2)) := by
                unfold RawF.sup; rw [dite_eq_left huf2', dite_eq_left hne2]; dsimp only [k2]; cases unfoldD (s (Classical.choose hne2)).2 <;> rfl
              rw [hs2]
              cases hsk2 : unfoldD (s k2).2 with
              | bot => exact absurd hsk2 hk2
              | tri tx _ xa0 xcs0 =>
                dsimp only; cases tx
                case supf =>
                  have hxac : Dom.Chain (fun k => RawF.projTri2 (unfoldD (s k).2)) := fun k => RawF.projTri2_mono (huf2 k)
                  have hxcsc : Dom.Chain (fun k => RawF.projTri3 (unfoldD (s k).2)) := fun k => RawF.projTri3_mono (huf2 k)
                  let aC : Nat → D := fun k => p.fn (RawF.projFamA (unfoldD (s k).1), RawF.projTri2 (unfoldD (s k).2))
                  have haC : Dom.Chain aC := fun k => p.mono ⟨hac k, hxac k⟩
                  have hpa : p.fn (Dom.sup (fun k => RawF.projFamA (unfoldD (s k).1)),
                      Dom.sup (fun k => RawF.projTri2 (unfoldD (s k).2))) = Dom.sup aC :=
                    contHom_pair_sup p _ hac _ hxac
                  have hba := contHom_sup_apply _ hbc aC haC
                  have hchb : Dom.Chain (fun k => (RawF.projFamB (unfoldD (s k).1)).fn (aC k)) :=
                    fun k => Dom.le_trans (hbc k (aC k)) ((RawF.projFamB (unfoldD (s (k + 1)).1)).mono (haC k))
                  let wfC : Nat → D := fun k => wfD l (RawF.projFamA (unfoldD (s k).1)) (RawF.projFamB (unfoldD (s k).1))
                  have hwfC : Dom.Chain wfC := fun k => foldHom.mono ⟨rfl, hac k, hbc k⟩
                  have hwfSup : wfD l (Dom.sup (fun k => RawF.projFamA (unfoldD (s k).1)))
                      (ContHom.sup (fun k => RawF.projFamB (unfoldD (s k).1)) hbc) = Dom.sup wfC := by
                    unfold wfD; rw [← rawF_sup_fam (.wf l) _ _ hac hbc]; exact foldD_sup _ (fun k => ⟨rfl, hac k, hbc k⟩)
                  have hvecSup : vecD l (Dom.sup wfC) (Dom.sup (fun k => (RawF.projFamB (unfoldD (s k).1)).fn (aC k))) =
                      Dom.sup (fun k => vecD l (wfC k) ((RawF.projFamB (unfoldD (s k).1)).fn (aC k))) :=
                    contHom_pair_sup (vecDHom l) wfC hwfC _ hchb
                  have hchv : Dom.Chain (fun k => vecD l (wfC k) ((RawF.projFamB (unfoldD (s k).1)).fn (aC k))) :=
                    fun k => (vecDHom l).mono ⟨hwfC k, hchb k⟩
                  have hpcs : p.fn (Dom.sup (fun k => vecD l (wfC k) ((RawF.projFamB (unfoldD (s k).1)).fn (aC k))),
                      Dom.sup (fun k => RawF.projTri3 (unfoldD (s k).2))) =
                      Dom.sup (fun k => p.fn (vecD l (wfC k) ((RawF.projFamB (unfoldD (s k).1)).fn (aC k)),
                        RawF.projTri3 (unfoldD (s k).2))) :=
                    contHom_pair_sup p _ hchv _ hxcsc
                  dsimp only; unfold supfD
                  rw [hpa, hba, hwfSup, hvecSup, hpcs]
                  rw [← OmegaCPO.sup_const (A := Dom) botD]
                  rw [← rawF_sup_tri .supf _ _ _ (fun _ => Dom.le_refl _) haC (fun k => p.mono (pair_le (hchv k) (hxcsc k)))]
                  rw [foldD_sup]
                  · apply Dom.sup_le _ _ (fun k => foldHom.mono (show (F Dom).le (RawF.tri .supf _ _ _) (RawF.tri .supf _ _ _) from ⟨rfl, Dom.le_refl _, haC k, p.mono (pair_le (hchv k) (hxcsc k))⟩))
                    intro k; let m := max k (max k1 k2)
                    have hk1m : k1 ≤ m := Nat.le_trans (Nat.le_max_left k1 k2) (Nat.le_max_right k (max k1 k2))
                    have hk2m : k2 ≤ m := Nat.le_trans (Nat.le_max_right k1 k2) (Nat.le_max_right k (max k1 k2))
                    have hkm : k ≤ m := Nat.le_max_left k (max k1 k2)
                    have hle1 := OmegaCPO.chain_le_of_le (C := F Dom) huf1 hk1m; rw [hsk1] at hle1
                    have hle2 := OmegaCPO.chain_le_of_le (C := F Dom) huf2 hk2m; rw [hsk2] at hle2
                    cases hsm1 : unfoldD (s m).1 with
                    | fam tm1 am1 bm1 =>
                      rw [hsm1] at hle1; obtain ⟨rfl, _⟩ := hle1
                      cases hsm2 : unfoldD (s m).2 with
                      | tri tm2 _ am2 csm2 =>
                        rw [hsm2] at hle2; obtain ⟨rfl, _⟩ := hle2
                        have h1m := RawF.projFamA_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf1 hkm); rw [hsm1] at h1m
                        have h2m : ∀ w, Dom.le ((RawF.projFamB (unfoldD (s k).1)).fn w) (bm1.fn w) := fun w => by
                          have h := RawF.projFamB_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf1 hkm) w; rw [hsm1] at h; exact h
                        have hx2m := RawF.projTri2_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf2 hkm); rw [hsm2] at hx2m
                        have hx3m := RawF.projTri3_mono (OmegaCPO.chain_le_of_le (C := F Dom) huf2 hkm); rw [hsm2] at hx3m
                        have ham : Dom.le (aC k) (p.fn (am1, am2)) := p.mono ⟨h1m, hx2m⟩
                        have hwfm : Dom.le (wfC k) (wfD l am1 bm1) := foldHom.mono ⟨rfl, h1m, h2m⟩
                        have hbm : Dom.le ((RawF.projFamB (unfoldD (s k).1)).fn (aC k)) (bm1.fn (p.fn (am1, am2))) :=
                          Dom.le_trans (h2m _) (bm1.mono ham)
                        have hls := Dom.le_sup evalK hch m; simp only [evalK, hsm1, hsm2, supfD, vecD] at hls
                        exact Dom.le_trans (foldHom.mono (show (F Dom).le (RawF.tri .supf botD _ _) (RawF.tri .supf botD _ _) from ⟨rfl, Dom.le_refl _, ham,
                          p.mono (pair_le ((vecDHom l).mono (pair_le hwfm hbm)) hx3m)⟩)) hls
                      | _ => rw [hsm2] at hle2; exact False.elim hle2
                    | _ => rw [hsm1] at hle1; exact False.elim hle1
                  · intro k; exact ⟨rfl, Dom.le_refl _, haC k, p.mono (pair_le (hchv k) (hxcsc k))⟩
                case id => exact Dom.bot_le _
              | lam _ _ => dsimp only; rcases RawF.mkLam_eq_bot_or_lam _ with h | ⟨_, h⟩ <;> (rw [h]; exact Dom.bot_le _)
              | pair _ _ _ => dsimp only; rcases RawF.mkPair_eq_bot_or_pair _ _ with h | ⟨_, h⟩ <;> (rw [h]; exact Dom.bot_le _)
              | _ => exact Dom.bot_le _
            · have hs2b : RawF.sup (fun k => unfoldD (s k).2) = .bot := by
                unfold RawF.sup; exact (dite_eq_left huf2).trans (dite_eq_right hne2)
              rw [hs2b]; exact Dom.bot_le _
          | sup => exact Dom.bot_le _
        | lam _ _ => dsimp only; rcases RawF.mkLam_eq_bot_or_lam _ with h | ⟨_, h⟩ <;> (rw [h]; exact Dom.bot_le _)
        | pair _ _ _ => dsimp only; rcases RawF.mkPair_eq_bot_or_pair _ _ with h | ⟨_, h⟩ <;> (rw [h]; exact Dom.bot_le _)
        | _ => exact Dom.bot_le _
      · have hs1b : RawF.sup (fun k => unfoldD (s k).1) = .bot := by
          unfold RawF.sup; exact (dite_eq_left huf1).trans (dite_eq_right hne1)
        rw [hs1b]; exact Dom.bot_le _
    · apply Dom.sup_le evalK _ hch
      intro k
      have hle1 : RawF.le (unfoldD (s k).1) ((F Dom).sup (fun j => unfoldD (s j).1)) := (F Dom).le_sup _ huf1 k
      have hle2 : RawF.le (unfoldD (s k).2) ((F Dom).sup (fun j => unfoldD (s j).2)) := (F Dom).le_sup _ huf2 k
      have h2k : Dom.le (s k).2 (Dom.sup (fun j => (s j).2)) := Dom.le_sup _ h2 k
      dsimp only [evalK]
      cases hu1 : unfoldD (s k).1 <;>
        cases hu2 : (F Dom).sup (fun j => unfoldD (s j).1) <;>
        rw [hu1, hu2] at hle1 <;> dsimp only [RawF.le] at hle1
      all_goals first
        | exact Dom.bot_le _
        | exact False.elim hle1
        | (subst hle1; rename_i t; cases t <;> first | exact Dom.bot_le _ | exact (pTyStep p).mono h2k | exact (pNatStep p).mono h2k)
        | exact (pSumStep p).mono ⟨⟨hle1.1, hle1.2⟩, h2k⟩
        | (obtain ⟨rfl, ht, hu, hv⟩ := hle1; rename_i t _ _ _ _ _ _
           cases t <;> first | exact Dom.bot_le _ | exact (pIdStep p).mono ⟨⟨⟨ht, hu⟩, hv⟩, h2k⟩)
        | (obtain ⟨rfl, ha, hb⟩ := hle1; rename_i t a1 b1 a2 b2
           cases t with
           | pi =>
             exact foldHom.mono (RawF.le_mkLam fun w =>
               p.mono ⟨Dom.le_trans (hb (p.fn (a1, w))) (b2.mono (p.mono ⟨ha, Dom.le_refl w⟩)),
                 appDHom.mono ⟨h2k, p.mono ⟨ha, Dom.le_refl w⟩⟩⟩)
           | sigma =>
             have ha' := p.mono (pair_le ha (fstDHom.mono h2k))
             exact foldHom.mono (RawF.le_mkPair ha'
               (p.mono (pair_le (Dom.le_trans (hb _) (b2.mono ha')) (sndDHom.mono h2k))))
           | w =>
             cases hx1 : unfoldD (s k).2 <;>
               cases hx2 : (F Dom).sup (fun j => unfoldD (s j).2) <;>
               rw [hx1, hx2] at hle2 <;> dsimp only [RawF.le] at hle2
             all_goals first
               | exact Dom.bot_le _
               | exact False.elim hle2
               | (obtain ⟨rfl, hxa, hxg⟩ := hle2; rename_i tx _ _ _ _
                  cases tx <;> first | exact Dom.bot_le _ |
                  (have ha' := p.mono (pair_le ha hxa)
                   have hwle : Dom.le (wD a1 b1) (wD a2 b2) := foldHom.mono ⟨rfl, ha, hb⟩
                   have hf' : Dom.le (b1.fn (p.fn (a1, _))) (b2.fn (p.fn (a2, _))) :=
                     Dom.le_trans (hb _) (b2.mono ha')
                   exact foldHom.mono ⟨rfl, ha', fun _ => foldHom.mono (RawF.le_mkLam fun w =>
                     p.mono (pair_le hwle (appDHom.mono (pair_le (hxg botD) (p.mono (pair_le hf' (Dom.le_refl w)))))))⟩))
           | wf l =>
             cases hx1 : unfoldD (s k).2 with
             | tri tx _ xa1 xcs1 =>
               cases hx2 : (F Dom).sup (fun j => unfoldD (s j).2) with
               | tri tx2 _ xa2 xcs2 =>
                 rw [hx1, hx2] at hle2; obtain ⟨rfl, _, hxa, hxcs⟩ := hle2
                 cases tx with
                 | supf =>
                   have ha' := p.mono (pair_le ha hxa)
                   have hwle : Dom.le (wfD l a1 b1) (wfD l a2 b2) := foldHom.mono ⟨rfl, ha, hb⟩
                   have hn' : Dom.le (b1.fn (p.fn (a1, xa1))) (b2.fn (p.fn (a2, xa2))) :=
                     Dom.le_trans (hb _) (b2.mono ha')
                   dsimp only [supfD, vecD]
                   exact foldHom.mono (show (F Dom).le (RawF.tri .supf botD _ _) (RawF.tri .supf botD _ _) from ⟨rfl, Dom.le_refl _, ha',
                     p.mono (pair_le ((vecDHom l).mono (pair_le hwle hn')) hxcs)⟩)
                 | id => exact Dom.bot_le _
               | _ => rw [hx1, hx2] at hle2; exact False.elim hle2
             | _ => exact Dom.bot_le _
           | sup => exact Dom.bot_le _)

private theorem pTyStep_mono_p {p1 p2 : ContHom (PairCPO Dom Dom) Dom}
    (hp : ∀ q, Dom.le (p1.fn q) (p2.fn q)) (x : D) :
    Dom.le ((pTyStep p1).fn x) ((pTyStep p2).fn x) := by
  simp only [pTyStep]
  cases unfoldD x with
  | atom t => cases t <;> exact Dom.le_refl _
  | tag1 t a => cases t <;> first | exact Dom.bot_le _ | exact foldHom.mono ⟨rfl, hp (sortD 0, a)⟩
  | sum a b => exact foldHom.mono ⟨hp (sortD 0, a), hp (sortD 0, b)⟩
  | tri t t0 u v =>
    cases t with
    | id =>
      have ht := hp (sortD 0, t0)
      exact foldHom.mono ⟨rfl, ht,
        Dom.le_trans (hp (_, u)) (p2.mono ⟨ht, Dom.le_refl u⟩),
        Dom.le_trans (hp (_, v)) (p2.mono ⟨ht, Dom.le_refl v⟩)⟩
    | supf => exact Dom.bot_le _
  | fam t a b =>
    cases t with
    | sup => exact Dom.bot_le _
    | _ =>
      have ha := hp (sortD 0, a)
      exact foldHom.mono ⟨rfl, ha, fun w =>
        Dom.le_trans (hp _) (p2.mono ⟨Dom.le_refl _, b.mono (Dom.le_trans (hp _) (p2.mono ⟨ha, Dom.le_refl w⟩))⟩)⟩
  | _ => exact Dom.bot_le _

private theorem pDStep_mono_p {p1 p2 : ContHom (PairCPO Dom Dom) Dom}
    (hp : ∀ q, Dom.le (p1.fn q) (p2.fn q)) (q : D × D) :
    Dom.le ((pDStep p1).fn q) ((pDStep p2).fn q) := by
  simp only [pDStep]
  cases unfoldD q.1 with
  | atom t =>
    cases t with
    | sort _ => exact pTyStep_mono_p hp q.2
    | nat =>
      simp only [pNatStep, elimNatStep, tag1Hom, ContHom.comp, ContHom.pair, ContHom.const, ContHom.id, ContHom.fst, ContHom.snd]
      cases unfoldD q.2 with
      | atom t2 => cases t2 <;> exact Dom.le_refl _
      | tag1 t2 m => cases t2 <;> first | exact Dom.bot_le _ | exact foldHom.mono ⟨rfl, hp (natD, m)⟩
      | _ => exact Dom.bot_le _
    | _ => exact Dom.bot_le _
  | sum a b =>
    simp only [pSumStep, caseHom, tag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd]
    cases unfoldD q.2 with
    | tag1 t2 u =>
      cases t2 with
      | inl => exact foldHom.mono ⟨rfl, hp (a, u)⟩
      | inr => exact foldHom.mono ⟨rfl, hp (b, u)⟩
      | _ => exact Dom.bot_le _
    | _ => exact Dom.bot_le _
  | tri t t0 u v =>
    cases t with
    | id =>
      simp only [pIdStep, matchTag1Hom, tag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, meetDHom]
      cases unfoldD q.2 with
      | tag1 t2 z =>
        cases t2 with
        | refl => exact foldHom.mono ⟨rfl, hp _⟩
        | _ => exact Dom.bot_le _
      | _ => exact Dom.bot_le _
    | supf => exact Dom.bot_le _
  | fam t a b =>
    cases t with
    | pi =>
      exact foldHom.mono (RawF.le_mkLam fun w =>
        Dom.le_trans (hp _) (p2.mono ⟨b.mono (hp (a, w)), appDHom.mono ⟨Dom.le_refl q.2, hp (a, w)⟩⟩))
    | sigma =>
      have ha := hp (a, fstD q.2)
      exact foldHom.mono (RawF.le_mkPair ha
        (Dom.le_trans (hp _) (p2.mono ⟨b.mono ha, Dom.le_refl (sndD q.2)⟩)))
    | w =>
      cases unfoldD q.2 with
      | fam tx xa xg =>
        cases tx with
        | sup =>
          have ha := hp (a, xa)
          exact foldHom.mono ⟨rfl, ha, fun _ =>
            foldHom.mono (RawF.le_mkLam fun w =>
              Dom.le_trans (hp _) (p2.mono ⟨Dom.le_refl _,
                appDHom.mono ⟨Dom.le_refl _, Dom.le_trans (hp _) (p2.mono ⟨b.mono ha, Dom.le_refl w⟩)⟩⟩))⟩
        | _ => exact Dom.bot_le _
      | _ => exact Dom.bot_le _
    | wf l =>
      cases unfoldD q.2 with
      | tri tx _ xa xcs =>
        cases tx with
        | supf =>
          have ha := hp (a, xa)
          exact foldHom.mono ⟨rfl, Dom.le_refl _, ha,
            Dom.le_trans (hp _) (p2.mono ⟨(vecDHom l).mono ⟨Dom.le_refl _, b.mono ha⟩, Dom.le_refl xcs⟩)⟩
        | _ => exact Dom.bot_le _
      | _ => exact Dom.bot_le _
    | sup => exact Dom.bot_le _
  | _ => exact Dom.bot_le _

/-- Finite-step approximants `pD_k k : (D × D) → D`. -/
noncomputable def pD_k : Nat → ContHom (PairCPO Dom Dom) Dom
  | 0 => ContHom.bot (PairCPO Dom Dom) Dom
  | k + 1 => pDStep (pD_k k)

theorem pD_k_mono_k : ∀ k q, Dom.le ((pD_k k).fn q) ((pD_k (k + 1)).fn q)
  | 0, _ => Dom.bot_le _
  | k + 1, q => pDStep_mono_p (pD_k_mono_k k) q

/-- The finitary projector `pDHom : (D × D) → D`, `pD a x`, and type projector `pTy x`. -/
noncomputable def pDHom : ContHom (PairCPO Dom Dom) Dom :=
  ContHom.sup pD_k pD_k_mono_k

noncomputable def pD (a x : D) : D := pDHom.fn (a, x)
noncomputable def pTy (x : D) : D := pD (sortD 0) x

theorem pD_k_le_pD (k : Nat) (a x : D) : Dom.le ((pD_k k).fn (a, x)) (pD a x) :=
  Dom.le_sup (fun j => (pD_k j).fn (a, x)) (fun j => pD_k_mono_k j (a, x)) k

theorem pD_k_mono_idx {i j : Nat} (h : i ≤ j) (q : D × D) :
    Dom.le ((pD_k i).fn q) ((pD_k j).fn q) :=
  OmegaCPO.chain_le_of_le (C := Dom) (fun k => pD_k_mono_k k q) h

/-- Every approximant `pD_k k` is deflationary: `pD_k k a x ≤ x`. -/
theorem pD_k_defl : ∀ k a x, Dom.le ((pD_k k).fn (a, x)) x
  | 0, _, _ => Dom.bot_le _
  | k + 1, a, x => by
    have ih := pD_k_defl k
    have ih_bot : ∀ t, (pD_k k).fn (t, botD) = botD :=
      fun t => Dom.le_antisymm (ih t botD) (Dom.bot_le _)
    simp only [pD_k, pDStep]
    cases unfoldD a with
    | atom t =>
      cases t with
      | sort _ =>
        simp only [pTyStep]
        cases hx : unfoldD x with
        | atom tx =>
          cases tx <;> first
            | exact Dom.bot_le _
            | (rw [← foldD_unfoldD x, hx]; exact Dom.le_refl _)
        | tag1 tx xa =>
          cases tx with
          | squash => rw [← foldD_unfoldD x, hx]; exact foldHom.mono ⟨rfl, ih (sortD 0) xa⟩
          | _ => exact Dom.bot_le _
        | sum xa xb =>
          rw [← foldD_unfoldD x, hx]; exact foldHom.mono ⟨ih (sortD 0) xa, ih (sortD 0) xb⟩
        | tri tx xt xu xv =>
          cases tx with
          | id => rw [← foldD_unfoldD x, hx]; exact foldHom.mono ⟨rfl, ih (sortD 0) xt, ih _ xu, ih _ xv⟩
          | supf => exact Dom.bot_le _
        | fam tx xa xb =>
          cases tx with
          | sup => exact Dom.bot_le _
          | _ =>
            rw [← foldD_unfoldD x, hx]
            exact foldHom.mono ⟨rfl, ih (sortD 0) xa, fun w =>
              Dom.le_trans (ih _ _) (xb.mono (ih _ w))⟩
        | _ => exact Dom.bot_le _
      | nat =>
        simp only [pNatStep, elimNatStep, tag1Hom, ContHom.comp, ContHom.pair, ContHom.const, ContHom.id, ContHom.fst, ContHom.snd]
        cases hx : unfoldD x with
        | atom tx => cases tx <;> first | exact Dom.bot_le _ | (rw [← foldD_unfoldD x, hx]; exact Dom.le_refl _)
        | tag1 tx xm =>
          cases tx with
          | succ => rw [← foldD_unfoldD x, hx]; exact foldHom.mono ⟨rfl, ih natD xm⟩
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
      | _ => exact Dom.bot_le _
    | sum ta tb =>
      simp only [pSumStep, caseHom, tag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd]
      cases hx : unfoldD x with
      | tag1 tx xu =>
        cases tx with
        | inl => rw [← foldD_unfoldD x, hx]; exact foldHom.mono ⟨rfl, ih ta xu⟩
        | inr => rw [← foldD_unfoldD x, hx]; exact foldHom.mono ⟨rfl, ih tb xu⟩
        | _ => exact Dom.bot_le _
      | _ => exact Dom.bot_le _
    | tri t tt tu tv =>
      cases t with
      | id =>
        simp only [pIdStep, matchTag1Hom, tag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, meetDHom]
        cases hx : unfoldD x with
        | tag1 tx xz =>
          cases tx with
          | refl =>
            rw [← foldD_unfoldD x, hx]
            exact foldHom.mono ⟨rfl, Dom.le_trans (ih tt _) (meetD_le_left xz _)⟩
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
      | supf => exact Dom.bot_le _
    | fam t ta tb =>
      cases t with
      | pi =>
        exact lamD_le_of_appD_le _ x fun w =>
          Dom.le_trans (ih _ _) (appDHom.mono (pair_le (Dom.le_refl x) (ih ta w)))
      | sigma =>
        exact pairD_le_of_proj_le _ _ x (ih ta (fstD x)) (ih _ (sndD x))
      | w =>
        cases hx : unfoldD x with
        | fam tx xa xg =>
          cases tx with
          | sup =>
            rw [← foldD_unfoldD x, hx]
            refine foldHom.mono ⟨rfl, ih ta xa, fun w => ?_⟩
            exact Dom.le_trans
              (lamD_le_of_appD_le _ (xg.fn botD) fun u =>
                Dom.le_trans (ih _ _) (appDHom.mono (pair_le (Dom.le_refl _) (ih _ u))))
              (xg.mono (Dom.bot_le w))
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
      | wf l =>
        cases hx : unfoldD x with
        | tri tx xd xa xcs =>
          cases tx with
          | supf =>
            rw [← foldD_unfoldD x, hx]
            exact foldHom.mono ⟨rfl, Dom.bot_le xd, ih ta xa, ih _ xcs⟩
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
      | sup => exact Dom.bot_le _
    | _ => exact Dom.bot_le _

theorem pD_defl (a x : D) : Dom.le (pD a x) x :=
  Dom.sup_le _ x (fun k => pD_k_mono_k k (a, x)) (fun k => pD_k_defl k a x)

theorem pD_bot_right (a : D) : pD a botD = botD :=
  Dom.le_antisymm (pD_defl a botD) (Dom.bot_le _)

theorem pD_bot_left (x : D) : pD botD x = botD := by
  apply Dom.le_antisymm _ (Dom.bot_le _)
  apply Dom.sup_le _ botD (fun k => pD_k_mono_k k (botD, x))
  intro k; cases k with
  | zero => exact Dom.le_refl _
  | succ k => simp [pD_k, pDStep, unfold_bot]; exact Dom.le_refl _

/-- Fixed-point unfolding equation: `pD a x = (pDStep pDHom).fn (a, x)`. -/
theorem pD_eq_pDStep (a x : D) : pD a x = (pDStep pDHom).fn (a, x) := by
  apply Dom.le_antisymm
  · apply Dom.sup_le _ _ (fun k => pD_k_mono_k k (a, x))
    intro k; cases k with
    | zero => exact Dom.bot_le _
    | succ k => exact pDStep_mono_p (fun q => pD_k_le_pD k q.1 q.2) (a, x)
  · have hle_step : ∀ k, Dom.le ((pDStep (pD_k k)).fn (a, x)) (pD a x) :=
      fun k => pD_k_le_pD (k + 1) a x
    simp only [pDStep]
    cases ha : unfoldD a with
    | atom t =>
      cases t with
      | sort _ =>
        simp only [pTyStep]
        cases hx : unfoldD x with
        | atom tx =>
          cases tx <;> first | exact Dom.bot_le _ |
            (have h := hle_step 0; simp only [pDStep, ha, pTyStep, hx] at h; exact h)
        | tag1 tx xa =>
          cases tx with
          | squash =>
            dsimp only; unfold squashD
            rw [show pDHom.fn (sortD 0, xa) = Dom.sup (fun k => (pD_k k).fn (sortD 0, xa)) from rfl,
              ← rawF_sup_tag1 .squash _ (fun k => pD_k_mono_k k (sortD 0, xa))]
            rw [foldD_sup]
            · apply Dom.sup_le _ _ (fun k => foldHom.mono (show (F Dom).le (RawF.tag1 .squash _) (RawF.tag1 .squash _) from ⟨rfl, pD_k_mono_k k (sortD 0, xa)⟩))
              intro k; have h := hle_step k; simp only [pDStep, ha, pTyStep, hx, squashD] at h; exact h
            · intro k; exact ⟨rfl, pD_k_mono_k k (sortD 0, xa)⟩
          | _ => exact Dom.bot_le _
        | sum xa xb =>
          dsimp only; unfold sumD
          rw [show pDHom.fn (sortD 0, xa) = Dom.sup (fun k => (pD_k k).fn (sortD 0, xa)) from rfl,
            show pDHom.fn (sortD 0, xb) = Dom.sup (fun k => (pD_k k).fn (sortD 0, xb)) from rfl,
            ← rawF_sup_sum _ _ (fun k => pD_k_mono_k k (sortD 0, xa)) (fun k => pD_k_mono_k k (sortD 0, xb))]
          rw [foldD_sup]
          · apply Dom.sup_le _ _ (fun k => foldHom.mono (show (F Dom).le (RawF.sum _ _) (RawF.sum _ _) from ⟨pD_k_mono_k k (sortD 0, xa), pD_k_mono_k k (sortD 0, xb)⟩))
            intro k; have h := hle_step k; simp only [pDStep, ha, pTyStep, hx, sumD] at h; exact h
          · intro k; exact ⟨pD_k_mono_k k (sortD 0, xa), pD_k_mono_k k (sortD 0, xb)⟩
        | tri tx xt xu xv =>
          cases tx with
          | id =>
            let tC : Nat → D := fun k => (pD_k k).fn (sortD 0, xt)
            have htC : Dom.Chain tC := fun k => pD_k_mono_k k (sortD 0, xt)
            have hpu : pD (Dom.sup tC) xu = Dom.sup (fun k => (pD_k k).fn (tC k, xu)) := by
              have hc : pDHom.fn (Dom.sup tC, xu) = Dom.sup (fun k => pDHom.fn (tC k, xu)) := by
                have hc' := pDHom.cont (fun k => (tC k, xu)) (fun k => ⟨htC k, Dom.le_refl xu⟩)
                have hsp : (PairCPO Dom Dom).sup (fun k => (tC k, xu)) = (Dom.sup tC, xu) :=
                  Prod.ext rfl (OmegaCPO.sup_const (A := Dom) xu)
                rw [hsp] at hc'; exact hc'
              apply Dom.le_antisymm
              · change Dom.le (pDHom.fn (Dom.sup tC, xu)) _; rw [hc]
                apply Dom.sup_le _ _ (fun k => pDHom.mono ⟨htC k, Dom.le_refl xu⟩); intro k
                apply Dom.sup_le _ _ (fun j => pD_k_mono_k j (tC k, xu)); intro j
                let m := max k j
                exact Dom.le_trans (pD_k_mono_idx (Nat.le_max_right k j) (tC k, xu))
                  (Dom.le_trans ((pD_k m).mono ⟨OmegaCPO.chain_le_of_le htC (Nat.le_max_left k j), Dom.le_refl xu⟩)
                    (Dom.le_sup _ (fun i => Dom.le_trans (pD_k_mono_k i (tC i, xu)) ((pD_k (i + 1)).mono ⟨htC i, Dom.le_refl xu⟩)) m))
              · apply Dom.sup_le _ _ (fun i => Dom.le_trans (pD_k_mono_k i (tC i, xu)) ((pD_k (i + 1)).mono ⟨htC i, Dom.le_refl xu⟩))
                intro k; exact Dom.le_trans (pD_k_le_pD k (tC k) xu) (pDHom.mono ⟨Dom.le_sup tC htC k, Dom.le_refl xu⟩)
            have hpv : pD (Dom.sup tC) xv = Dom.sup (fun k => (pD_k k).fn (tC k, xv)) := by
              have hc : pDHom.fn (Dom.sup tC, xv) = Dom.sup (fun k => pDHom.fn (tC k, xv)) := by
                have hc' := pDHom.cont (fun k => (tC k, xv)) (fun k => ⟨htC k, Dom.le_refl xv⟩)
                have hsp : (PairCPO Dom Dom).sup (fun k => (tC k, xv)) = (Dom.sup tC, xv) :=
                  Prod.ext rfl (OmegaCPO.sup_const (A := Dom) xv)
                rw [hsp] at hc'; exact hc'
              apply Dom.le_antisymm
              · change Dom.le (pDHom.fn (Dom.sup tC, xv)) _; rw [hc]
                apply Dom.sup_le _ _ (fun k => pDHom.mono ⟨htC k, Dom.le_refl xv⟩); intro k
                apply Dom.sup_le _ _ (fun j => pD_k_mono_k j (tC k, xv)); intro j
                let m := max k j
                exact Dom.le_trans (pD_k_mono_idx (Nat.le_max_right k j) (tC k, xv))
                  (Dom.le_trans ((pD_k m).mono ⟨OmegaCPO.chain_le_of_le htC (Nat.le_max_left k j), Dom.le_refl xv⟩)
                    (Dom.le_sup _ (fun i => Dom.le_trans (pD_k_mono_k i (tC i, xv)) ((pD_k (i + 1)).mono ⟨htC i, Dom.le_refl xv⟩)) m))
              · apply Dom.sup_le _ _ (fun i => Dom.le_trans (pD_k_mono_k i (tC i, xv)) ((pD_k (i + 1)).mono ⟨htC i, Dom.le_refl xv⟩))
                intro k; exact Dom.le_trans (pD_k_le_pD k (tC k) xv) (pDHom.mono ⟨Dom.le_sup tC htC k, Dom.le_refl xv⟩)
            have hchu : Dom.Chain (fun k => (pD_k k).fn (tC k, xu)) :=
              fun k => Dom.le_trans (pD_k_mono_k k (tC k, xu)) ((pD_k (k + 1)).mono ⟨htC k, Dom.le_refl xu⟩)
            have hchv : Dom.Chain (fun k => (pD_k k).fn (tC k, xv)) :=
              fun k => Dom.le_trans (pD_k_mono_k k (tC k, xv)) ((pD_k (k + 1)).mono ⟨htC k, Dom.le_refl xv⟩)
            dsimp only; unfold idD
            change Dom.le (foldD (RawF.tri .id (Dom.sup tC) (pD (Dom.sup tC) xu) (pD (Dom.sup tC) xv))) _
            rw [hpu, hpv, ← rawF_sup_tri .id tC _ _ htC hchu hchv]
            rw [foldD_sup]
            · apply Dom.sup_le _ _ (fun k => foldHom.mono (show (F Dom).le (RawF.tri .id _ _ _) (RawF.tri .id _ _ _) from ⟨rfl, htC k, hchu k, hchv k⟩))
              intro k; have h := hle_step k; simp only [pDStep, ha, pTyStep, hx, idD] at h; exact h
            · intro k; exact ⟨rfl, htC k, hchu k, hchv k⟩
          | supf => exact Dom.bot_le _
        | fam tx xa xb =>
          cases tx
          case sup => exact Dom.bot_le _
          all_goals (
            let aC : Nat → D := fun k => (pD_k k).fn (sortD 0, xa)
            have haC : Dom.Chain aC := fun k => pD_k_mono_k k (sortD 0, xa)
            have hbody : ∀ (tagD : D),
                pDHom.comp ((ContHom.const Dom tagD).pair (xb.comp (pDHom.curryLeft (Dom.sup aC)))) =
                ContHom.sup
                  (fun k => (pD_k k).comp ((ContHom.const Dom tagD).pair (xb.comp ((pD_k k).curryLeft (aC k)))))
                  (fun k w => Dom.le_trans (pD_k_mono_k k _)
                    ((pD_k (k + 1)).mono ⟨Dom.le_refl _, xb.mono (Dom.le_trans (pD_k_mono_k k _) ((pD_k (k + 1)).mono ⟨haC k, Dom.le_refl w⟩))⟩)) := fun tagD => by
              apply ContHom.ext; intro w
              have hch1 : Dom.Chain (fun k => (pD_k k).fn (aC k, w)) :=
                fun k => Dom.le_trans (pD_k_mono_k k (aC k, w)) ((pD_k (k + 1)).mono ⟨haC k, Dom.le_refl w⟩)
              have hch2 : Dom.Chain (fun k => (pD_k k).fn (tagD, xb.fn ((pD_k k).fn (aC k, w)))) :=
                fun k => Dom.le_trans (pD_k_mono_k k _) ((pD_k (k + 1)).mono ⟨Dom.le_refl _, xb.mono (hch1 k)⟩)
              have hpw : pDHom.fn (Dom.sup aC, w) = Dom.sup (fun k => (pD_k k).fn (aC k, w)) := by
                have hc := pDHom.cont (fun k => (aC k, w)) (fun k => ⟨haC k, Dom.le_refl w⟩)
                have hsp : (PairCPO Dom Dom).sup (fun k => (aC k, w)) = (Dom.sup aC, w) := Prod.ext rfl (OmegaCPO.sup_const (A := Dom) w)
                rw [hsp] at hc
                apply Dom.le_antisymm
                · rw [hc]; apply Dom.sup_le _ _ (fun k => pDHom.mono ⟨haC k, Dom.le_refl w⟩); intro k
                  apply Dom.sup_le _ _ (fun j => pD_k_mono_k j (aC k, w)); intro j
                  let m := max k j
                  exact Dom.le_trans (pD_k_mono_idx (Nat.le_max_right k j) (aC k, w))
                    (Dom.le_trans ((pD_k m).mono ⟨OmegaCPO.chain_le_of_le haC (Nat.le_max_left k j), Dom.le_refl w⟩)
                      (Dom.le_sup _ hch1 m))
                · apply Dom.sup_le _ _ hch1; intro k
                  exact Dom.le_trans (pD_k_le_pD k (aC k) w) (pDHom.mono ⟨Dom.le_sup aC haC k, Dom.le_refl w⟩)
              change pDHom.fn (tagD, xb.fn (pDHom.fn (Dom.sup aC, w))) = Dom.sup _
              rw [hpw, xb.cont _ hch1]
              have hc2 := pDHom.cont (fun k => (tagD, xb.fn ((pD_k k).fn (aC k, w)))) (fun k => ⟨Dom.le_refl _, xb.mono (hch1 k)⟩)
              have hsp2 : (PairCPO Dom Dom).sup (fun k => (tagD, xb.fn ((pD_k k).fn (aC k, w)))) =
                  (tagD, Dom.sup (fun k => xb.fn ((pD_k k).fn (aC k, w)))) := Prod.ext (OmegaCPO.sup_const (A := Dom) _) rfl
              rw [hsp2] at hc2
              apply Dom.le_antisymm
              · rw [hc2]; apply Dom.sup_le (fun k => pDHom.fn (tagD, xb.fn ((pD_k k).fn (aC k, w)))) _
                  (fun k => pDHom.mono ⟨Dom.le_refl _, xb.mono (hch1 k)⟩); intro k
                apply Dom.sup_le _ _ (fun j => pD_k_mono_k j _); intro j
                let m := max k j
                exact Dom.le_trans (pD_k_mono_idx (Nat.le_max_right k j) _)
                  (Dom.le_trans ((pD_k m).mono (pair_le (Dom.le_refl _) (xb.mono (OmegaCPO.chain_le_of_le hch1 (Nat.le_max_left k j)))))
                    (Dom.le_sup _ hch2 m))
              · apply Dom.sup_le _ _ hch2; intro k
                exact Dom.le_trans (pD_k_le_pD k _ _) (pDHom.mono ⟨Dom.le_refl _, Dom.le_sup (fun j => xb.fn ((pD_k j).fn (aC j, w))) (fun j => xb.mono (hch1 j)) k⟩)
            dsimp only
            first | unfold piD | unfold sigmaD | unfold wD | unfold wfD
            change Dom.le (foldD (RawF.fam _ (Dom.sup aC) (pDHom.comp ((ContHom.const Dom _).pair (xb.comp (pDHom.curryLeft (Dom.sup aC))))))) _
            rw [hbody, ← rawF_sup_fam _ aC _ haC _]
            rw [foldD_sup]
            · apply Dom.sup_le _ _ (fun k => foldHom.mono (show (F Dom).le (RawF.fam _ (aC k) _) (RawF.fam _ (aC (k + 1)) _) from
                ⟨rfl, haC k, fun w => Dom.le_trans (pD_k_mono_k k _)
                  ((pD_k (k + 1)).mono (pair_le (Dom.le_refl _) (xb.mono (Dom.le_trans (pD_k_mono_k k _) ((pD_k (k + 1)).mono (pair_le (haC k) (Dom.le_refl w)))))))⟩))
              intro k; have h := hle_step k
              first | simp only [pDStep, ha, pTyStep, hx, piD] at h | simp only [pDStep, ha, pTyStep, hx, sigmaD] at h |
                      simp only [pDStep, ha, pTyStep, hx, wD] at h | simp only [pDStep, ha, pTyStep, hx, wfD] at h
              exact h
            · intro k; exact ⟨rfl, haC k, fun w => Dom.le_trans (pD_k_mono_k k _)
                ((pD_k (k + 1)).mono (pair_le (Dom.le_refl _) (xb.mono (Dom.le_trans (pD_k_mono_k k _) ((pD_k (k + 1)).mono (pair_le (haC k) (Dom.le_refl w)))))))⟩)
        | _ => exact Dom.bot_le _
      | nat =>
        simp only [pNatStep, elimNatStep, tag1Hom, ContHom.comp, ContHom.pair, ContHom.const, ContHom.id, ContHom.fst, ContHom.snd]
        cases hx : unfoldD x with
        | atom tx =>
          cases tx with
          | zero => have h := hle_step 0; simp only [pDStep, ha, pNatStep, elimNatStep, hx, ContHom.comp, ContHom.pair, ContHom.const, ContHom.id] at h; exact h
          | _ => exact Dom.bot_le _
        | tag1 tx xm =>
          cases tx with
          | succ =>
            dsimp only
            rw [show pDHom.fn (natD, xm) = Dom.sup (fun k => (pD_k k).fn (natD, xm)) from rfl,
              ← rawF_sup_tag1 .succ _ (fun k => pD_k_mono_k k (natD, xm))]
            rw [foldD_sup]
            · apply Dom.sup_le _ _ (fun k => foldHom.mono (show (F Dom).le (RawF.tag1 .succ _) (RawF.tag1 .succ _) from ⟨rfl, pD_k_mono_k k (natD, xm)⟩))
              intro k; have h := hle_step k
              simp only [pDStep, ha, pNatStep, elimNatStep, tag1Hom, hx, ContHom.comp, ContHom.pair, ContHom.const, ContHom.id, ContHom.fst, ContHom.snd] at h
              exact h
            · intro k; exact ⟨rfl, pD_k_mono_k k (natD, xm)⟩
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
      | _ => exact Dom.bot_le _
    | sum ta tb =>
      simp only [pSumStep, caseHom, tag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd]
      cases hx : unfoldD x with
      | tag1 tx xu =>
        cases tx with
        | inl =>
          dsimp only
          rw [show pDHom.fn (ta, xu) = Dom.sup (fun k => (pD_k k).fn (ta, xu)) from rfl,
            ← rawF_sup_tag1 .inl _ (fun k => pD_k_mono_k k (ta, xu))]
          rw [foldD_sup]
          · apply Dom.sup_le _ _ (fun k => foldHom.mono (show (F Dom).le (RawF.tag1 .inl _) (RawF.tag1 .inl _) from ⟨rfl, pD_k_mono_k k (ta, xu)⟩))
            intro k; have h := hle_step k
            simp only [pDStep, ha, pSumStep, caseHom, tag1Hom, hx, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd] at h; exact h
          · intro k; exact ⟨rfl, pD_k_mono_k k (ta, xu)⟩
        | inr =>
          dsimp only
          rw [show pDHom.fn (tb, xu) = Dom.sup (fun k => (pD_k k).fn (tb, xu)) from rfl,
            ← rawF_sup_tag1 .inr _ (fun k => pD_k_mono_k k (tb, xu))]
          rw [foldD_sup]
          · apply Dom.sup_le _ _ (fun k => foldHom.mono (show (F Dom).le (RawF.tag1 .inr _) (RawF.tag1 .inr _) from ⟨rfl, pD_k_mono_k k (tb, xu)⟩))
            intro k; have h := hle_step k
            simp only [pDStep, ha, pSumStep, caseHom, tag1Hom, hx, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd] at h; exact h
          · intro k; exact ⟨rfl, pD_k_mono_k k (tb, xu)⟩
        | _ => exact Dom.bot_le _
      | _ => exact Dom.bot_le _
    | tri t tt tu tv =>
      cases t with
      | id =>
        simp only [pIdStep, matchTag1Hom, tag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, meetDHom]
        cases hx : unfoldD x with
        | tag1 tx xz =>
          cases tx with
          | refl =>
            dsimp only; rw [ite_eq_self_eq]
            rw [show pDHom.fn (tt, meetDom.meet.fn (xz, meetDom.meet.fn (tu, tv))) =
                Dom.sup (fun k => (pD_k k).fn (tt, meetDom.meet.fn (xz, meetDom.meet.fn (tu, tv)))) from rfl,
              ← rawF_sup_tag1 .refl _ (fun k => pD_k_mono_k k (tt, meetDom.meet.fn (xz, meetDom.meet.fn (tu, tv))))]
            rw [foldD_sup]
            · apply Dom.sup_le _ _ (fun k => foldHom.mono (show (F Dom).le (RawF.tag1 .refl _) (RawF.tag1 .refl _) from ⟨rfl, pD_k_mono_k k _⟩))
              intro k; have h := hle_step k
              simp only [pDStep, ha, pIdStep, matchTag1Hom, tag1Hom, hx, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, meetDHom] at h
              exact h
            · intro k; exact ⟨rfl, pD_k_mono_k k _⟩
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
      | supf => exact Dom.bot_le _
    | fam t ta tb =>
      cases t with
      | pi =>
        let fnK : Nat → ContHom Dom Dom := fun k =>
          (pD_k k).comp ((tb.comp ((pD_k k).curryLeft ta)).pair ((appDHom.curryLeft x).comp ((pD_k k).curryLeft ta)))
        have hfnK : ∀ k w, Dom.le ((fnK k).fn w) ((fnK (k + 1)).fn w) := fun k w =>
          Dom.le_trans (pD_k_mono_k k _)
            ((pD_k (k + 1)).mono ⟨tb.mono (pD_k_mono_k k (ta, w)), appDHom.mono ⟨Dom.le_refl x, pD_k_mono_k k (ta, w)⟩⟩)
        have hEq : pDHom.comp ((tb.comp (pDHom.curryLeft ta)).pair ((appDHom.curryLeft x).comp (pDHom.curryLeft ta))) =
            ContHom.sup fnK hfnK := by
          apply ContHom.ext; intro w
          have hchp : Dom.Chain (fun k => (pD_k k).fn (ta, w)) := fun k => pD_k_mono_k k (ta, w)
          have hchb : Dom.Chain (fun k => tb.fn ((pD_k k).fn (ta, w))) := fun k => tb.mono (hchp k)
          have hcha : Dom.Chain (fun k => appD x ((pD_k k).fn (ta, w))) := fun k => appDHom.mono (pair_le (Dom.le_refl x) (hchp k))
          have hchf : Dom.Chain (fun k => (fnK k).fn w) := fun k => hfnK k w
          have hap : appD x (Dom.sup (fun k => (pD_k k).fn (ta, w))) = Dom.sup (fun k => appD x ((pD_k k).fn (ta, w))) := by
            have hc := appDHom.cont (fun k => (x, (pD_k k).fn (ta, w))) (fun k => ⟨Dom.le_refl x, hchp k⟩)
            have hsp : (PairCPO Dom Dom).sup (fun k => (x, (pD_k k).fn (ta, w))) = (x, Dom.sup (fun k => (pD_k k).fn (ta, w))) :=
              Prod.ext (OmegaCPO.sup_const (A := Dom) x) rfl
            rw [hsp] at hc; exact hc
          change pDHom.fn (tb.fn (Dom.sup _), appD x (Dom.sup _)) = Dom.sup _
          rw [tb.cont _ hchp, hap, contHom_pair_sup pDHom _ hchb _ hcha]
          apply Dom.le_antisymm
          · apply Dom.sup_le _ _ (fun k => pDHom.mono ⟨hchb k, hcha k⟩); intro k
            apply Dom.sup_le _ _ (fun j => pD_k_mono_k j _); intro j
            let m := max k j
            exact Dom.le_trans (pD_k_mono_idx (Nat.le_max_right k j) _)
              (Dom.le_trans ((pD_k m).mono ⟨OmegaCPO.chain_le_of_le hchb (Nat.le_max_left k j),
                OmegaCPO.chain_le_of_le hcha (Nat.le_max_left k j)⟩)
                (Dom.le_sup _ hchf m))
          · apply Dom.sup_le _ _ hchf; intro k
            exact Dom.le_trans (pD_k_le_pD k _ _)
              (Dom.le_sup (fun j => pDHom.fn (tb.fn ((pD_k j).fn (ta, w)), appD x ((pD_k j).fn (ta, w))))
                (fun j => pDHom.mono ⟨hchb j, hcha j⟩) k)
        dsimp only; rw [hEq]; unfold lamD
        rw [← rawF_sup_mkLam fnK hfnK, foldD_sup _ (fun k => RawF.le_mkLam (hfnK k))]
        apply Dom.sup_le _ _ (fun k => foldHom.mono (RawF.le_mkLam (hfnK k)))
        intro k; have h := hle_step k; simp only [pDStep, ha, lamD] at h; exact h
      | sigma =>
        let aC : Nat → D := fun k => (pD_k k).fn (ta, fstD x)
        have haC : Dom.Chain aC := fun k => pD_k_mono_k k (ta, fstD x)
        have hchb : Dom.Chain (fun k => tb.fn (aC k)) := fun k => tb.mono (haC k)
        have hch2 : Dom.Chain (fun k => (pD_k k).fn (tb.fn (aC k), sndD x)) :=
          fun k => Dom.le_trans (pD_k_mono_k k _) ((pD_k (k + 1)).mono ⟨hchb k, Dom.le_refl (sndD x)⟩)
        have hpb : pDHom.fn (tb.fn (Dom.sup aC), sndD x) = Dom.sup (fun k => (pD_k k).fn (tb.fn (aC k), sndD x)) := by
          rw [tb.cont aC haC]
          have hc := pDHom.cont (fun k => (tb.fn (aC k), sndD x)) (fun k => ⟨hchb k, Dom.le_refl (sndD x)⟩)
          have hsp : (PairCPO Dom Dom).sup (fun k => (tb.fn (aC k), sndD x)) = (Dom.sup (fun k => tb.fn (aC k)), sndD x) :=
            Prod.ext rfl (OmegaCPO.sup_const (A := Dom) _)
          rw [hsp] at hc
          apply Dom.le_antisymm
          · rw [hc]; apply Dom.sup_le (fun k => pDHom.fn (tb.fn (aC k), sndD x)) _ (fun k => pDHom.mono (pair_le (hchb k) (Dom.le_refl _))); intro k
            apply Dom.sup_le _ _ (fun j => pD_k_mono_k j _); intro j
            let m := max k j
            exact Dom.le_trans (pD_k_mono_idx (Nat.le_max_right k j) _)
              (Dom.le_trans ((pD_k m).mono (pair_le (OmegaCPO.chain_le_of_le hchb (Nat.le_max_left k j)) (Dom.le_refl _)))
                (Dom.le_sup _ hch2 m))
          · apply Dom.sup_le _ _ hch2; intro k
            exact Dom.le_trans (pD_k_le_pD k _ _)
              (pDHom.mono ⟨Dom.le_sup (fun j => tb.fn (aC j)) hchb k, Dom.le_refl _⟩)
        dsimp only; unfold pairD
        change Dom.le (foldD (RawF.mkPair (Dom.sup aC) (pDHom.fn (tb.fn (Dom.sup aC), sndD x)))) _
        rw [hpb, ← rawF_sup_mkPair aC _ haC hch2, foldD_sup _ (fun k => RawF.le_mkPair (haC k) (hch2 k))]
        apply Dom.sup_le _ _ (fun k => foldHom.mono (RawF.le_mkPair (haC k) (hch2 k)))
        intro k; have h := hle_step k; simp only [pDStep, ha, pairD] at h; exact h
      | w =>
        cases hx : unfoldD x with
        | fam tx xa xg =>
          cases tx with
          | sup =>
            let aC : Nat → D := fun k => (pD_k k).fn (ta, xa)
            have haC : Dom.Chain aC := fun k => pD_k_mono_k k (ta, xa)
            have hchb : Dom.Chain (fun k => tb.fn (aC k)) := fun k => tb.mono (haC k)
            let fK : Nat → ContHom Dom Dom := fun k =>
              (pD_k k).comp ((ContHom.const Dom (wD ta tb)).pair
                ((appDHom.curryLeft (xg.fn botD)).comp ((pD_k k).curryLeft (tb.fn (aC k)))))
            have hfK : ∀ k w, Dom.le ((fK k).fn w) ((fK (k + 1)).fn w) := fun k w =>
              Dom.le_trans (pD_k_mono_k k _)
                ((pD_k (k + 1)).mono ⟨Dom.le_refl _, appDHom.mono ⟨Dom.le_refl _,
                  Dom.le_trans (pD_k_mono_k k _) ((pD_k (k + 1)).mono ⟨hchb k, Dom.le_refl w⟩)⟩⟩)
            have hfEq : pDHom.comp ((ContHom.const Dom (wD ta tb)).pair
                ((appDHom.curryLeft (xg.fn botD)).comp (pDHom.curryLeft (tb.fn (Dom.sup aC))))) = ContHom.sup fK hfK := by
              apply ContHom.ext; intro w
              have hch1 : Dom.Chain (fun k => (pD_k k).fn (tb.fn (aC k), w)) :=
                fun k => Dom.le_trans (pD_k_mono_k k _) ((pD_k (k + 1)).mono ⟨hchb k, Dom.le_refl w⟩)
              have hpw : pDHom.fn (tb.fn (Dom.sup aC), w) = Dom.sup (fun k => (pD_k k).fn (tb.fn (aC k), w)) := by
                rw [tb.cont aC haC]
                have hc := pDHom.cont (fun k => (tb.fn (aC k), w)) (fun k => ⟨hchb k, Dom.le_refl w⟩)
                have hsp : (PairCPO Dom Dom).sup (fun k => (tb.fn (aC k), w)) = (Dom.sup (fun k => tb.fn (aC k)), w) :=
                  Prod.ext rfl (OmegaCPO.sup_const (A := Dom) w)
                rw [hsp] at hc
                apply Dom.le_antisymm
                · rw [hc]; apply Dom.sup_le _ _ (fun k => pDHom.mono ⟨hchb k, Dom.le_refl w⟩); intro k
                  apply Dom.sup_le _ _ (fun j => pD_k_mono_k j _); intro j
                  let m := max k j
                  exact Dom.le_trans (pD_k_mono_idx (Nat.le_max_right k j) _)
                    (Dom.le_trans ((pD_k m).mono ⟨OmegaCPO.chain_le_of_le hchb (Nat.le_max_left k j), Dom.le_refl w⟩)
                      (Dom.le_sup _ hch1 m))
                · apply Dom.sup_le _ _ hch1; intro k
                  exact Dom.le_trans (pD_k_le_pD k _ _)
                    (pDHom.mono ⟨Dom.le_sup (fun j => tb.fn (aC j)) hchb k, Dom.le_refl w⟩)
              have hap : appD (xg.fn botD) (Dom.sup (fun k => (pD_k k).fn (tb.fn (aC k), w))) =
                  Dom.sup (fun k => appD (xg.fn botD) ((pD_k k).fn (tb.fn (aC k), w))) := by
                have hc := appDHom.cont (fun k => (xg.fn botD, (pD_k k).fn (tb.fn (aC k), w)))
                  (fun k => ⟨Dom.le_refl _, hch1 k⟩)
                have hsp : (PairCPO Dom Dom).sup (fun k => (xg.fn botD, (pD_k k).fn (tb.fn (aC k), w))) =
                    (xg.fn botD, Dom.sup (fun k => (pD_k k).fn (tb.fn (aC k), w))) := Prod.ext (OmegaCPO.sup_const (A := Dom) _) rfl
                rw [hsp] at hc; exact hc
              have hcha : Dom.Chain (fun k => appD (xg.fn botD) ((pD_k k).fn (tb.fn (aC k), w))) :=
                fun k => appDHom.mono (pair_le (Dom.le_refl _) (hch1 k))
              change pDHom.fn (wD ta tb, appD (xg.fn botD) (pDHom.fn (tb.fn (Dom.sup aC), w))) = Dom.sup (fun k => (fK k).fn w)
              rw [hpw, hap]
              have hc2 := pDHom.cont (fun k => (wD ta tb, appD (xg.fn botD) ((pD_k k).fn (tb.fn (aC k), w))))
                (fun k => ⟨Dom.le_refl _, hcha k⟩)
              have hsp2 : (PairCPO Dom Dom).sup (fun k => (wD ta tb, appD (xg.fn botD) ((pD_k k).fn (tb.fn (aC k), w)))) =
                  (wD ta tb, Dom.sup (fun k => appD (xg.fn botD) ((pD_k k).fn (tb.fn (aC k), w)))) :=
                Prod.ext (OmegaCPO.sup_const (A := Dom) _) rfl
              rw [hsp2] at hc2
              apply Dom.le_antisymm
              · rw [hc2]; apply Dom.sup_le (fun k => pDHom.fn (wD ta tb, appD (xg.fn botD) ((pD_k k).fn (tb.fn (aC k), w)))) _
                  (fun k => pDHom.mono (pair_le (Dom.le_refl _) (hcha k))); intro k
                apply Dom.sup_le _ _ (fun j => pD_k_mono_k j _); intro j
                let m := max k j
                exact Dom.le_trans (pD_k_mono_idx (Nat.le_max_right k j) _)
                  (Dom.le_trans ((pD_k m).mono (pair_le (Dom.le_refl _) (OmegaCPO.chain_le_of_le hcha (Nat.le_max_left k j))))
                    (Dom.le_sup (fun i => (fK i).fn w) (fun i => hfK i w) m))
              · apply Dom.sup_le (fun i => (fK i).fn w) _ (fun i => hfK i w); intro k
                exact Dom.le_trans (pD_k_le_pD k _ _)
                  (pDHom.mono ⟨Dom.le_refl _, Dom.le_sup _ hcha k⟩)
            have hlamSup : lamD (ContHom.sup fK hfK) = Dom.sup (fun k => lamD (fK k)) := by
              unfold lamD; rw [← rawF_sup_mkLam fK hfK, foldD_sup _ (fun k => RawF.le_mkLam (hfK k))]
            have hcc : ∀ k w, Dom.le ((ContHom.const Dom (lamD (fK k))).fn w)
                ((ContHom.const Dom (lamD (fK (k + 1)))).fn w) :=
              fun k _ => foldHom.mono (RawF.le_mkLam (hfK k))
            have hcs : ContHom.const Dom (Dom.sup (fun k => lamD (fK k))) =
                ContHom.sup (fun k => ContHom.const Dom (lamD (fK k))) hcc := by
              apply ContHom.ext; intro _; rfl
            dsimp only; unfold supD'
            change Dom.le (foldD (RawF.fam .sup (Dom.sup aC) (ContHom.const Dom (lamD (pDHom.comp ((ContHom.const Dom (wD ta tb)).pair
                ((appDHom.curryLeft (xg.fn botD)).comp (pDHom.curryLeft (tb.fn (Dom.sup aC)))))))))) _
            rw [hfEq, hlamSup, hcs, ← rawF_sup_fam .sup aC _ haC hcc]
            rw [foldD_sup]
            · apply Dom.sup_le _ _ (fun k => foldHom.mono (show (F Dom).le (RawF.fam .sup _ _) (RawF.fam .sup _ _) from ⟨rfl, haC k, hcc k⟩))
              intro k; have h := hle_step k; simp only [pDStep, ha, hx, supD'] at h; exact h
            · intro k; exact ⟨rfl, haC k, hcc k⟩
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
      | wf l =>
        cases hx : unfoldD x with
        | tri tx _ xa xcs =>
          cases tx with
          | supf =>
            let aC : Nat → D := fun k => (pD_k k).fn (ta, xa)
            have haC : Dom.Chain aC := fun k => pD_k_mono_k k (ta, xa)
            have hchb : Dom.Chain (fun k => tb.fn (aC k)) := fun k => tb.mono (haC k)
            have hchv : Dom.Chain (fun k => vecD l (wfD l ta tb) (tb.fn (aC k))) :=
              fun k => (vecDHom l).mono ⟨Dom.le_refl _, hchb k⟩
            have hch2 : Dom.Chain (fun k => (pD_k k).fn (vecD l (wfD l ta tb) (tb.fn (aC k)), xcs)) :=
              fun k => Dom.le_trans (pD_k_mono_k k _) ((pD_k (k + 1)).mono ⟨hchv k, Dom.le_refl xcs⟩)
            have hvec : vecD l (wfD l ta tb) (tb.fn (Dom.sup aC)) =
                Dom.sup (fun k => vecD l (wfD l ta tb) (tb.fn (aC k))) := by
              rw [tb.cont aC haC]
              have hc := (vecDHom l).cont (fun k => (wfD l ta tb, tb.fn (aC k))) (fun k => ⟨Dom.le_refl _, hchb k⟩)
              have hsp : (PairCPO Dom Dom).sup (fun k => (wfD l ta tb, tb.fn (aC k))) =
                  (wfD l ta tb, Dom.sup (fun k => tb.fn (aC k))) := Prod.ext (OmegaCPO.sup_const (A := Dom) _) rfl
              rw [hsp] at hc; exact hc
            have hpcs : pDHom.fn (vecD l (wfD l ta tb) (tb.fn (Dom.sup aC)), xcs) =
                Dom.sup (fun k => (pD_k k).fn (vecD l (wfD l ta tb) (tb.fn (aC k)), xcs)) := by
              rw [hvec]
              have hc := pDHom.cont (fun k => (vecD l (wfD l ta tb) (tb.fn (aC k)), xcs))
                (fun k => ⟨hchv k, Dom.le_refl xcs⟩)
              have hsp : (PairCPO Dom Dom).sup (fun k => (vecD l (wfD l ta tb) (tb.fn (aC k)), xcs)) =
                  (Dom.sup (fun k => vecD l (wfD l ta tb) (tb.fn (aC k))), xcs) := Prod.ext rfl (OmegaCPO.sup_const (A := Dom) _)
              rw [hsp] at hc
              apply Dom.le_antisymm
              · rw [hc]; apply Dom.sup_le _ _ (fun k => pDHom.mono ⟨hchv k, Dom.le_refl xcs⟩); intro k
                apply Dom.sup_le _ _ (fun j => pD_k_mono_k j _); intro j
                let m := max k j
                exact Dom.le_trans (pD_k_mono_idx (Nat.le_max_right k j) _)
                  (Dom.le_trans ((pD_k m).mono ⟨OmegaCPO.chain_le_of_le hchv (Nat.le_max_left k j), Dom.le_refl xcs⟩)
                    (Dom.le_sup _ hch2 m))
              · apply Dom.sup_le _ _ hch2; intro k
                exact Dom.le_trans (pD_k_le_pD k _ _)
                  (pDHom.mono ⟨Dom.le_sup _ hchv k, Dom.le_refl xcs⟩)
            dsimp only; unfold supfD
            change Dom.le (foldD (RawF.tri .supf botD (Dom.sup aC) (pDHom.fn (vecD l (wfD l ta tb) (tb.fn (Dom.sup aC)), xcs)))) _
            rw [hpcs, ← OmegaCPO.sup_const (A := Dom) botD,
              ← rawF_sup_tri .supf _ aC _ (fun _ => Dom.le_refl _) haC hch2]
            rw [foldD_sup]
            · apply Dom.sup_le _ _ (fun k => foldHom.mono (show (F Dom).le (RawF.tri .supf _ _ _) (RawF.tri .supf _ _ _) from ⟨rfl, Dom.le_refl _, haC k, hch2 k⟩))
              intro k; have h := hle_step k; simp only [pDStep, ha, hx, supfD] at h; exact h
            · intro k; exact ⟨rfl, Dom.le_refl _, haC k, hch2 k⟩
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
      | sup => exact Dom.bot_le _
    | _ => exact Dom.bot_le _

-- ---- Clean unfolding equations for `pD` and `pTy` ----

theorem pD_sort (l : Level) (x : D) : pD (sortD l) x = pTy x := by
  rw [pD_eq_pDStep (sortD l), pTy, pD_eq_pDStep (sortD 0)]
  simp [pDStep, sortD, unfold_fold]

theorem pD_unit (l : Level) (x : D) : pD (unitD l) x = botD := by
  rw [pD_eq_pDStep]; simp [pDStep, unitD, unfold_fold]

theorem pD_empty (l : Level) (x : D) : pD (emptyD l) x = botD := by
  rw [pD_eq_pDStep]; simp [pDStep, emptyD, unfold_fold]

theorem pD_sEmpty (l : Level) (x : D) : pD (sEmptyD l) x = botD := by
  rw [pD_eq_pDStep]; simp [pDStep, sEmptyD, unfold_fold]

theorem pD_sEq (x : D) : pD sEqD x = botD := by
  rw [pD_eq_pDStep]; simp [pDStep, sEqD, unfold_fold]

theorem pD_squash (a x : D) : pD (squashD a) x = botD := by
  rw [pD_eq_pDStep]; simp [pDStep, squashD, unfold_fold]

theorem pD_nat_zero : pD natD zeroD = zeroD := by
  rw [pD_eq_pDStep]; simp [pDStep, pNatStep, elimNatStep, natD, zeroD, unfold_fold, ContHom.comp, ContHom.pair, ContHom.const, ContHom.id]

theorem pD_nat_succ (m : D) : pD natD (succD m) = succD (pD natD m) := by
  rw [pD_eq_pDStep]
  simp [pDStep, pNatStep, elimNatStep, tag1Hom, natD, succD, pD, unfold_fold, ContHom.comp, ContHom.pair, ContHom.const, ContHom.id, ContHom.fst, ContHom.snd]

theorem pD_sum_inl (a b u : D) : pD (sumD a b) (inlD u) = inlD (pD a u) := by
  rw [pD_eq_pDStep]
  simp [pDStep, pSumStep, caseHom, tag1Hom, sumD, inlD, pD, unfold_fold, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd]

theorem pD_sum_inr (a b v : D) : pD (sumD a b) (inrD v) = inrD (pD b v) := by
  rw [pD_eq_pDStep]
  simp [pDStep, pSumStep, caseHom, tag1Hom, sumD, inrD, pD, unfold_fold, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd]

theorem pD_id_refl (t u v z : D) : pD (idD t u v) (reflD z) = reflD (pD t (meetD z (meetD u v))) := by
  rw [pD_eq_pDStep]
  simp [pDStep, pIdStep, matchTag1Hom, tag1Hom, idD, reflD, pD, meetD, meetDHom, unfold_fold, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd]

theorem pD_pi (a : D) (b : ContHom Dom Dom) (x : D) :
    pD (piD a b) x = lamD (pDHom.comp ((b.comp (pDHom.curryLeft a)).pair ((appDHom.curryLeft x).comp (pDHom.curryLeft a)))) := by
  rw [pD_eq_pDStep]; simp [pDStep, piD, unfold_fold]

theorem pD_sigma (a : D) (b : ContHom Dom Dom) (x : D) :
    pD (sigmaD a b) x = pairD (pD a (fstD x)) (pD (b.fn (pD a (fstD x))) (sndD x)) := by
  rw [pD_eq_pDStep]; simp [pDStep, sigmaD, pD, unfold_fold]

theorem pD_w_sup (s : D) (p : ContHom Dom Dom) (a f : D) :
    pD (wD s p) (supD' a f) =
      supD' (pD s a) (lamD (pDHom.comp ((ContHom.const Dom (wD s p)).pair
        ((appDHom.curryLeft f).comp (pDHom.curryLeft (p.fn (pD s a))))))) := by
  rw [pD_eq_pDStep]; simp [pDStep, wD, supD', pD, unfold_fold, ContHom.const]

theorem pD_wf_supf (l : Level) (s : D) (n : ContHom Dom Dom) (a cs : D) :
    pD (wfD l s n) (supfD a cs) = supfD (pD s a) (pD (vecD l (wfD l s n) (n.fn (pD s a))) cs) := by
  rw [pD_eq_pDStep]; simp [pDStep, wfD, supfD, pD, unfold_fold]

theorem pTy_sort (l : Level) : pTy (sortD l) = sortD l := by
  rw [pTy, pD_eq_pDStep]; simp [pDStep, pTyStep, sortD, unfold_fold]

theorem pTy_unit (l : Level) : pTy (unitD l) = unitD l := by
  rw [pTy, pD_eq_pDStep]; simp [pDStep, pTyStep, sortD, unitD, unfold_fold]

theorem pTy_empty (l : Level) : pTy (emptyD l) = emptyD l := by
  rw [pTy, pD_eq_pDStep]; simp [pDStep, pTyStep, sortD, emptyD, unfold_fold]

theorem pTy_sEmpty (l : Level) : pTy (sEmptyD l) = sEmptyD l := by
  rw [pTy, pD_eq_pDStep]; simp [pDStep, pTyStep, sortD, sEmptyD, unfold_fold]

theorem pTy_nat : pTy natD = natD := by
  rw [pTy, pD_eq_pDStep]; simp [pDStep, pTyStep, sortD, natD, unfold_fold]

theorem pTy_sEq : pTy sEqD = sEqD := by
  rw [pTy, pD_eq_pDStep]; simp [pDStep, pTyStep, sortD, sEqD, unfold_fold]

theorem pTy_squash (a : D) : pTy (squashD a) = squashD (pTy a) := by
  rw [pTy, pD_eq_pDStep]; simp [pDStep, pTyStep, sortD, squashD, pTy, pD, unfold_fold]

theorem pTy_sum (a b : D) : pTy (sumD a b) = sumD (pTy a) (pTy b) := by
  rw [pTy, pD_eq_pDStep]; simp [pDStep, pTyStep, sortD, sumD, pTy, pD, unfold_fold]

theorem pTy_id (t u v : D) : pTy (idD t u v) = idD (pTy t) (pD (pTy t) u) (pD (pTy t) v) := by
  rw [pTy, pD_eq_pDStep]; simp [pDStep, pTyStep, sortD, idD, pTy, pD, unfold_fold]

theorem pTy_pi (a : D) (b : ContHom Dom Dom) :
    pTy (piD a b) = piD (pTy a) (pDHom.comp ((ContHom.const Dom (sortD 0)).pair (b.comp (pDHom.curryLeft (pTy a))))) := by
  rw [pTy, pD_eq_pDStep]; simp [pDStep, pTyStep, sortD, piD, pTy, pD, unfold_fold]

theorem pTy_sigma (a : D) (b : ContHom Dom Dom) :
    pTy (sigmaD a b) = sigmaD (pTy a) (pDHom.comp ((ContHom.const Dom (sortD 0)).pair (b.comp (pDHom.curryLeft (pTy a))))) := by
  rw [pTy, pD_eq_pDStep]; simp [pDStep, pTyStep, sortD, sigmaD, pTy, pD, unfold_fold]

theorem pTy_w (s : D) (p : ContHom Dom Dom) :
    pTy (wD s p) = wD (pTy s) (pDHom.comp ((ContHom.const Dom (sortD 0)).pair (p.comp (pDHom.curryLeft (pTy s))))) := by
  rw [pTy, pD_eq_pDStep]; simp [pDStep, pTyStep, sortD, wD, pTy, pD, unfold_fold]

theorem pTy_wf (l : Level) (s : D) (n : ContHom Dom Dom) :
    pTy (wfD l s n) = wfD l (pTy s) (pDHom.comp ((ContHom.const Dom natD).pair (n.comp (pDHom.curryLeft (pTy s))))) := by
  rw [pTy, pD_eq_pDStep]; simp [pDStep, pTyStep, sortD, wfD, pTy, pD, unfold_fold]

-- ---- Idempotence and commutativity of `pD` ----

private theorem pD_k_le_pD_pD : ∀ k a x, Dom.le ((pD_k k).fn (a, x)) (pD a (pD a x))
  | 0, _, _ => Dom.bot_le _
  | k + 1, a, x => by
    have ih := pD_k_le_pD_pD k
    have hkl : ∀ u v, Dom.le ((pD_k k).fn (u, v)) (pD u v) := pD_k_le_pD k
    have hstep : pD a (pD a x) = (pDStep pDHom).fn (a, pD a x) := pD_eq_pDStep a (pD a x)
    have hinner : pD a x = (pDStep pDHom).fn (a, x) := pD_eq_pDStep a x
    simp only [pD_k, pDStep]
    cases ha : unfoldD a with
    | atom t =>
      cases t with
      | sort l =>
        rw [hstep, hinner]; simp only [pDStep, ha, pTyStep]
        cases hx : unfoldD x with
        | atom tx =>
          cases tx <;> first | exact Dom.bot_le _ |
            (simp only [sortD, unitD, emptyD, sEmptyD, natD, sEqD, unfold_fold]; exact Dom.le_refl _)
        | tag1 tx xa =>
          cases tx with
          | squash =>
            simp only [squashD, unfold_fold]
            exact foldHom.mono ⟨rfl, ih (sortD 0) xa⟩
          | _ => exact Dom.bot_le _
        | sum xa xb =>
          simp only [sumD, unfold_fold]
          exact foldHom.mono ⟨ih (sortD 0) xa, ih (sortD 0) xb⟩
        | tri tx xt xu xv =>
          cases tx with
          | id =>
            simp only [idD, unfold_fold]
            have ht1 := hkl (sortD 0) xt
            have ht2 := ih (sortD 0) xt
            refine foldHom.mono ⟨rfl, ht2, ?_, ?_⟩
            · exact Dom.le_trans (ih ((pD_k k).fn (sortD 0, xt)) xu)
                (pDHom.mono ⟨ht2, pDHom.mono ⟨ht1, Dom.le_refl xu⟩⟩)
            · exact Dom.le_trans (ih ((pD_k k).fn (sortD 0, xt)) xv)
                (pDHom.mono ⟨ht2, pDHom.mono ⟨ht1, Dom.le_refl xv⟩⟩)
          | supf => exact Dom.bot_le _
        | fam tx xa xb =>
          cases tx
          case sup => exact Dom.bot_le _
          all_goals (
            simp only [piD, sigmaD, wD, wfD, unfold_fold]
            have ha1 := hkl (sortD 0) xa
            have ha2 := ih (sortD 0) xa
            refine foldHom.mono (show (F Dom).le (RawF.fam _ _ _) (RawF.fam _ _ _) from ⟨rfl, ha2, fun w => ?_⟩)
            have hw : Dom.le ((pD_k k).fn ((pD_k k).fn (sortD 0, xa), w))
                (pD (pD (sortD 0) xa) (pD (pD (sortD 0) (pD (sortD 0) xa)) w)) :=
              Dom.le_trans (ih ((pD_k k).fn (sortD 0, xa)) w)
                (pDHom.mono ⟨ha1, pDHom.mono ⟨ha2, Dom.le_refl w⟩⟩)
            exact Dom.le_trans (ih _ (xb.fn ((pD_k k).fn ((pD_k k).fn (sortD 0, xa), w))))
              (pDHom.mono ⟨Dom.le_refl _, pDHom.mono ⟨Dom.le_refl _, xb.mono hw⟩⟩))
        | _ => exact Dom.bot_le _
      | nat =>
        rw [hstep, hinner]
        simp only [pDStep, ha, pNatStep, elimNatStep, tag1Hom, ContHom.comp, ContHom.pair, ContHom.const, ContHom.id, ContHom.fst, ContHom.snd]
        cases hx : unfoldD x with
        | atom tx => cases tx <;> first | exact Dom.bot_le _ | (simp only [zeroD, unfold_fold]; exact Dom.le_refl _)
        | tag1 tx xm =>
          cases tx with
          | succ => simp only [unfold_fold]; exact foldHom.mono ⟨rfl, ih natD xm⟩
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
      | _ => exact Dom.bot_le _
    | sum ta tb =>
      rw [hstep, hinner]
      simp only [pDStep, ha, pSumStep, caseHom, tag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd]
      cases hx : unfoldD x with
      | tag1 tx xu =>
        cases tx with
        | inl => simp only [unfold_fold]; exact foldHom.mono ⟨rfl, ih ta xu⟩
        | inr => simp only [unfold_fold]; exact foldHom.mono ⟨rfl, ih tb xu⟩
        | _ => exact Dom.bot_le _
      | _ => exact Dom.bot_le _
    | tri t tt tu tv =>
      cases t with
      | id =>
        rw [hstep, hinner]
        simp only [pDStep, ha, pIdStep, matchTag1Hom, tag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, meetDHom]
        cases hx : unfoldD x with
        | tag1 tx xz =>
          cases tx with
          | refl =>
            simp only [↓reduceIte, unfold_fold]
            have hmle : Dom.le (pD tt (meetD xz (meetD tu tv))) (meetD tu tv) :=
              Dom.le_trans (pD_defl tt _) (meetD_le_right xz _)
            change Dom.le (foldD (RawF.tag1 .refl ((pD_k k).fn (tt, meetD xz (meetD tu tv)))))
              (foldD (RawF.tag1 .refl (pD tt (meetD (pD tt (meetD xz (meetD tu tv))) (meetD tu tv)))))
            rw [meetD_eq_left_of_le hmle]
            exact foldHom.mono ⟨rfl, ih tt (meetD xz (meetD tu tv))⟩
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
      | supf => exact Dom.bot_le _
    | fam t ta tb =>
      cases t with
      | pi =>
        rw [hstep, hinner]; simp only [pDStep, ha]
        apply foldHom.mono; apply RawF.le_mkLam; intro w
        change Dom.le ((pD_k k).fn (tb.fn ((pD_k k).fn (ta, w)), appD x ((pD_k k).fn (ta, w))))
          (pD (tb.fn (pD ta w)) (appD (lamD _) (pD ta w)))
        rw [appD_lamD]
        have hw1 := hkl ta w
        have hw2 := ih ta w
        exact Dom.le_trans (ih (tb.fn ((pD_k k).fn (ta, w))) (appD x ((pD_k k).fn (ta, w))))
          (pDHom.mono (pair_le (tb.mono hw1) (pDHom.mono (pair_le (tb.mono hw2) (appDHom.mono (pair_le (Dom.le_refl x) hw2))))))
      | sigma =>
        rw [hstep, hinner]; simp only [pDStep, ha]
        rw [fstD_pairD, sndD_pairD]
        have ha1 := hkl ta (fstD x)
        have ha2 := ih ta (fstD x)
        exact foldHom.mono (RawF.le_mkPair ha2
          (Dom.le_trans (ih (tb.fn ((pD_k k).fn (ta, fstD x))) (sndD x))
            (pDHom.mono ⟨tb.mono ha2, pDHom.mono ⟨tb.mono ha1, Dom.le_refl (sndD x)⟩⟩)))
      | w =>
        rw [hstep, hinner]; simp only [pDStep, ha]
        cases hx : unfoldD x with
        | fam tx xa xg =>
          cases tx with
          | sup =>
            dsimp only; simp only [supD', unfold_fold, ContHom.const]
            have ha1 := hkl ta xa
            have ha2 := ih ta xa
            refine foldHom.mono ⟨rfl, ha2, fun _ => foldHom.mono (RawF.le_mkLam fun w => ?_)⟩
            change Dom.le ((pD_k k).fn (wD ta tb, appD (xg.fn botD) ((pD_k k).fn (tb.fn ((pD_k k).fn (ta, xa)), w))))
              (pD (wD ta tb) (appD (lamD _) (pD (tb.fn (pD ta (pD ta xa))) w)))
            rw [appD_lamD]
            have hw : Dom.le ((pD_k k).fn (tb.fn ((pD_k k).fn (ta, xa)), w))
                (pD (tb.fn (pD ta xa)) (pD (tb.fn (pD ta (pD ta xa))) w)) :=
              Dom.le_trans (ih (tb.fn ((pD_k k).fn (ta, xa))) w)
                (pDHom.mono ⟨tb.mono ha1, pDHom.mono ⟨tb.mono ha2, Dom.le_refl w⟩⟩)
            exact Dom.le_trans (ih (wD ta tb) (appD (xg.fn botD) ((pD_k k).fn (tb.fn ((pD_k k).fn (ta, xa)), w))))
              (pDHom.mono (pair_le (Dom.le_refl _) (pDHom.mono (pair_le (Dom.le_refl _) (appDHom.mono (pair_le (Dom.le_refl _) hw))))))
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
      | wf l =>
        rw [hstep, hinner]; simp only [pDStep, ha]
        cases hx : unfoldD x with
        | tri tx _ xa xcs =>
          cases tx with
          | supf =>
            dsimp only; simp only [supfD, unfold_fold]
            have ha1 := hkl ta xa
            have ha2 := ih ta xa
            refine foldHom.mono ⟨rfl, Dom.le_refl _, ha2, ?_⟩
            exact Dom.le_trans (ih (vecD l (wfD l ta tb) (tb.fn ((pD_k k).fn (ta, xa)))) xcs)
              (pDHom.mono ⟨(vecDHom l).mono ⟨Dom.le_refl _, tb.mono ha2⟩,
                pDHom.mono ⟨(vecDHom l).mono ⟨Dom.le_refl _, tb.mono ha1⟩, Dom.le_refl xcs⟩⟩)
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
      | sup => exact Dom.bot_le _
    | _ => exact Dom.bot_le _

theorem pD_idem (a x : D) : pD a (pD a x) = pD a x :=
  Dom.le_antisymm (pD_defl a (pD a x))
    (Dom.sup_le _ _ (fun k => pD_k_mono_k k (a, x)) (fun k => pD_k_le_pD_pD k a x))

theorem pTy_idem (x : D) : pTy (pTy x) = pTy x := pD_idem (sortD 0) x

theorem pD_k_idem : ∀ k a x, (pD_k k).fn (a, (pD_k k).fn (a, x)) = (pD_k k).fn (a, x)
  | 0, _, _ => rfl
  | k + 1, a, x => by
    have ih := pD_k_idem k
    simp only [pD_k, pDStep]
    cases ha : unfoldD a with
    | atom t =>
      cases t with
      | sort l =>
        simp only [pTyStep]
        cases hx : unfoldD x with
        | atom tx =>
          cases tx with
          | zero => simp [botD, unfold_bot]
          | _ => simp [sortD, unitD, emptyD, sEmptyD, natD, sEqD, unfold_fold]
        | tag1 tx xa =>
          cases tx with
          | squash => simp only [squashD, unfold_fold, ih]
          | _ => simp [botD, unfold_bot]
        | sum xa xb =>
          simp only [sumD, unfold_fold, ih]
        | tri tx xt xu xv =>
          cases tx with
          | id => simp only [idD, unfold_fold, ih]
          | supf => simp [botD, unfold_bot]
        | fam tx xa xb =>
          cases tx
          case sup => simp [botD, unfold_bot]
          all_goals (
            simp only [piD, sigmaD, wD, wfD, unfold_fold]
            congr 1; congr 1
            · exact ih (sortD 0) xa
            · apply ContHom.ext; intro w
              simp only [ContHom.comp, ContHom.pair, ContHom.const, ContHom.curryLeft, ih])
        | _ => simp [botD, unfold_bot]
      | nat =>
        simp only [pNatStep, elimNatStep, tag1Hom, ContHom.comp, ContHom.pair, ContHom.const, ContHom.id, ContHom.fst, ContHom.snd]
        cases hx : unfoldD x with
        | atom tx =>
          cases tx with
          | zero => simp [zeroD, unfold_fold]
          | _ => simp [botD, unfold_bot]
        | tag1 tx xm =>
          cases tx with
          | succ => simp only [unfold_fold, ih]
          | _ => simp [botD, unfold_bot]
        | _ => simp [botD, unfold_bot]
      | _ => rfl
    | sum ta tb =>
      simp only [pSumStep, caseHom, tag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd]
      cases hx : unfoldD x with
      | tag1 tx xu =>
        cases tx with
        | inl => simp only [unfold_fold, ih]
        | inr => simp only [unfold_fold, ih]
        | _ => simp [botD, unfold_bot]
      | _ => simp [botD, unfold_bot]
    | tri t tt tu tv =>
      cases t with
      | id =>
        simp only [pIdStep, matchTag1Hom, tag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, meetDHom]
        cases hx : unfoldD x with
        | tag1 tx xz =>
          cases tx with
          | refl =>
            simp only [↓reduceIte, unfold_fold]
            have hmle : Dom.le ((pD_k k).fn (tt, meetD xz (meetD tu tv))) (meetD tu tv) :=
              Dom.le_trans (pD_k_defl k tt _) (meetD_le_right xz _)
            change foldD (RawF.tag1 .refl ((pD_k k).fn (tt, meetD ((pD_k k).fn (tt, meetD xz (meetD tu tv))) (meetD tu tv)))) =
              foldD (RawF.tag1 .refl ((pD_k k).fn (tt, meetD xz (meetD tu tv))))
            rw [meetD_eq_left_of_le hmle, ih]
          | _ => simp [botD, unfold_bot]
        | _ => simp [botD, unfold_bot]
      | supf => rfl
    | fam t ta tb =>
      cases t with
      | pi =>
        apply congrArg lamD; apply ContHom.ext; intro w
        change (pD_k k).fn (tb.fn ((pD_k k).fn (ta, w)), appD (lamD _) ((pD_k k).fn (ta, w))) = _
        rw [appD_lamD]
        change (pD_k k).fn (tb.fn ((pD_k k).fn (ta, w)),
          (pD_k k).fn (tb.fn ((pD_k k).fn (ta, (pD_k k).fn (ta, w))),
            appD x ((pD_k k).fn (ta, (pD_k k).fn (ta, w))))) = _
        rw [ih, ih]; rfl
      | sigma =>
        dsimp only; rw [fstD_pairD, sndD_pairD, ih, ih]
      | w =>
        cases hx : unfoldD x with
        | fam tx xa xg =>
          cases tx with
          | sup =>
            dsimp only; simp only [supD', unfold_fold, ContHom.const]
            rw [ih]
            congr 1; congr 1; apply ContHom.ext; intro _
            apply congrArg lamD; apply ContHom.ext; intro w
            change (pD_k k).fn (wD ta tb, appD (lamD _) ((pD_k k).fn (tb.fn ((pD_k k).fn (ta, xa)), w))) = _
            rw [appD_lamD]
            change (pD_k k).fn (wD ta tb, (pD_k k).fn (wD ta tb,
              appD (xg.fn botD) ((pD_k k).fn (tb.fn ((pD_k k).fn (ta, xa)),
                (pD_k k).fn (tb.fn ((pD_k k).fn (ta, xa)), w))))) = _
            rw [ih, ih]; rfl
          | _ => simp [botD, unfold_bot]
        | _ => simp [botD, unfold_bot]
      | wf l =>
        cases hx : unfoldD x with
        | tri tx _ xa xcs =>
          cases tx with
          | supf =>
            dsimp only; simp only [supfD, unfold_fold, ih]
          | _ => simp [botD, unfold_bot]
        | _ => simp [botD, unfold_bot]
      | sup => rfl
    | _ => rfl

/-- Key 2-line projector commutativity lemmas: when `a ≤ b`, `pD a` and `pD b` absorb into `pD a`. -/
theorem pD_le_left {a b : D} (h : Dom.le a b) (x : D) : pD a (pD b x) = pD a x :=
  Dom.le_antisymm (pDHom.mono ⟨Dom.le_refl a, pD_defl b x⟩)
    (by rw [← pD_idem a x]; exact pDHom.mono ⟨Dom.le_refl a, pDHom.mono ⟨h, Dom.le_refl x⟩⟩)

theorem pD_le_right {a b : D} (h : Dom.le a b) (x : D) : pD b (pD a x) = pD a x :=
  Dom.le_antisymm (pD_defl b (pD a x))
    (by
      have h1 : Dom.le (pD a (pD a x)) (pD b (pD a x)) := pDHom.mono (pair_le h (Dom.le_refl (pD a x)))
      rw [pD_idem] at h1; exact h1)

-- ---- Interaction of `pD`/`pTy` with `vecD`, `finD`, `nthNoLen` ----

theorem vecD_pD_nat (l : Level) (elem n : D) : vecD l elem (pD natD n) = vecD l elem n := by
  apply Dom.le_antisymm ((vecDHom l).mono (pair_le (Dom.le_refl elem) (pD_defl natD n)))
  change Dom.le (Dom.sup (fun k => (elimNatHom_k (ContHom.const Dom (unitD l))
    (famHom .sigma (ContHom.fst.comp ContHom.fst) (ContHom.snd.comp ContHom.fst)) k).fn (elem, n)))
    (vecD l elem (pD natD n))
  apply Dom.sup_le _ _ (fun k => elimNatHom_k_mono _ _ k (elem, n))
  intro k
  induction k generalizing n with
  | zero => exact Dom.bot_le _
  | succ k ih =>
    simp only [elimNatHom_k, elimNatStep]
    cases hn : unfoldD n with
    | atom t =>
      cases t with
      | zero =>
        have hz : n = zeroD := by rw [← foldD_unfoldD n, hn]; rfl
        rw [hz, pD_nat_zero, vecD_zero]; exact Dom.le_refl _
      | _ => exact Dom.bot_le _
    | tag1 t m =>
      cases t with
      | succ =>
        have hs : n = succD m := by rw [← foldD_unfoldD n, hn]; rfl
        rw [hs, pD_nat_succ, vecD_succ]
        exact foldHom.mono ⟨rfl, Dom.le_refl elem, fun _ => ih m⟩
      | _ => exact Dom.bot_le _
    | _ => exact Dom.bot_le _

theorem pTy_vecD (l : Level) (elem n : D) : pTy (vecD l elem n) = vecD l (pTy elem) n := by
  apply Dom.le_antisymm
  · rw [show vecD l elem n = Dom.sup (fun k => (elimNatHom_k (ContHom.const Dom (unitD l))
        (famHom .sigma (ContHom.fst.comp ContHom.fst) (ContHom.snd.comp ContHom.fst)) k).fn (elem, n)) from rfl]
    have hch : Dom.Chain (fun k => (elimNatHom_k (ContHom.const Dom (unitD l))
        (famHom .sigma (ContHom.fst.comp ContHom.fst) (ContHom.snd.comp ContHom.fst)) k).fn (elem, n)) :=
      fun k => elimNatHom_k_mono _ _ k (elem, n)
    have hc := pDHom.cont (fun k => (sortD 0, (elimNatHom_k (ContHom.const Dom (unitD l))
        (famHom .sigma (ContHom.fst.comp ContHom.fst) (ContHom.snd.comp ContHom.fst)) k).fn (elem, n)))
      (fun k => ⟨Dom.le_refl _, hch k⟩)
    have hsp : (PairCPO Dom Dom).sup (fun k => (sortD 0, (elimNatHom_k (ContHom.const Dom (unitD l))
        (famHom .sigma (ContHom.fst.comp ContHom.fst) (ContHom.snd.comp ContHom.fst)) k).fn (elem, n))) =
        (sortD 0, Dom.sup _) := Prod.ext (OmegaCPO.sup_const (A := Dom) _) rfl
    rw [hsp] at hc
    change Dom.le (pDHom.fn (sortD 0, Dom.sup _)) _
    rw [hc]
    apply Dom.sup_le _ _ (fun k => pDHom.mono (pair_le (Dom.le_refl _) (hch k)))
    clear hch hc hsp
    intro k
    induction k generalizing n with
    | zero => simp [elimNatHom_k, ContHom.bot, ContHom.const]; rw [show pDHom.fn (sortD 0, botD) = botD from pD_bot_right _]; exact Dom.bot_le _
    | succ k ih =>
      simp only [elimNatHom_k, elimNatStep]
      cases hn : unfoldD n with
      | atom t =>
        cases t with
        | zero =>
          have hz : n = zeroD := by rw [← foldD_unfoldD n, hn]; rfl
          rw [hz, vecD_zero]; change Dom.le (pTy (unitD l)) _; rw [pTy_unit]; exact Dom.le_refl _
        | _ => change Dom.le (pD (sortD 0) botD) _; rw [pD_bot_right]; exact Dom.bot_le _
      | tag1 t m =>
        cases t with
        | succ =>
          have hs : n = succD m := by rw [← foldD_unfoldD n, hn]; rfl
          rw [hs, vecD_succ]
          change Dom.le (pTy (sigmaD elem (ContHom.const Dom _))) _
          rw [pTy_sigma]
          exact foldHom.mono ⟨rfl, Dom.le_refl _, fun _ => by exact ih m⟩
        | _ => change Dom.le (pD (sortD 0) botD) _; rw [pD_bot_right]; exact Dom.bot_le _
      | _ => change Dom.le (pD (sortD 0) botD) _; rw [pD_bot_right]; exact Dom.bot_le _
  · change Dom.le (Dom.sup (fun k => (elimNatHom_k (ContHom.const Dom (unitD l))
      (famHom .sigma (ContHom.fst.comp ContHom.fst) (ContHom.snd.comp ContHom.fst)) k).fn (pTy elem, n)))
      (pTy (vecD l elem n))
    apply Dom.sup_le _ _ (fun k => elimNatHom_k_mono _ _ k (pTy elem, n))
    intro k
    induction k generalizing n with
    | zero => exact Dom.bot_le _
    | succ k ih =>
      simp only [elimNatHom_k, elimNatStep]
      cases hn : unfoldD n with
      | atom t =>
        cases t with
        | zero =>
          have hz : n = zeroD := by rw [← foldD_unfoldD n, hn]; rfl
          rw [hz, vecD_zero, pTy_unit]; exact Dom.le_refl _
        | _ => exact Dom.bot_le _
      | tag1 t m =>
        cases t with
        | succ =>
          have hs : n = succD m := by rw [← foldD_unfoldD n, hn]; rfl
          rw [hs, vecD_succ, pTy_sigma]
          exact foldHom.mono ⟨rfl, Dom.le_refl _, fun _ => ih m⟩
        | _ => exact Dom.bot_le _
      | _ => exact Dom.bot_le _

/-- `pD (pTy a) x = pD a x` for all `a, x : D`. -/
private theorem pD_k_le_pD_pTy : ∀ k a x, Dom.le ((pD_k k).fn (a, x)) (pD (pTy a) x)
  | 0, _, _ => Dom.bot_le _
  | k + 1, a, x => by
    have ih := pD_k_le_pD_pTy k
    simp only [pD_k, pDStep]
    cases ha : unfoldD a with
    | atom t =>
      cases t with
      | sort l =>
        have ha' : a = sortD l := by rw [← foldD_unfoldD a, ha]; rfl
        rw [ha', pTy_sort, pD_sort, pTy, pD_eq_pDStep]
        simp only [pDStep, sortD, unfold_fold]
        exact pTyStep_mono_p (fun q => pD_k_le_pD k q.1 q.2) x
      | nat =>
        have ha' : a = natD := by rw [← foldD_unfoldD a, ha]; rfl
        rw [ha', pTy_nat, pD_eq_pDStep]
        simp only [pDStep, natD, unfold_fold]
        simp only [pNatStep, elimNatStep, tag1Hom, ContHom.comp, ContHom.pair, ContHom.const, ContHom.id, ContHom.fst, ContHom.snd]
        cases unfoldD x with
        | atom tx => cases tx <;> exact Dom.le_refl _
        | tag1 tx xm => cases tx <;> first | exact Dom.bot_le _ | exact foldHom.mono ⟨rfl, pD_k_le_pD k natD xm⟩
        | _ => exact Dom.bot_le _
      | _ => exact Dom.bot_le _
    | sum ta tb =>
      have ha' : a = sumD ta tb := by rw [← foldD_unfoldD a, ha]; rfl
      rw [ha', pTy_sum, pD_eq_pDStep]
      simp only [pDStep, sumD, unfold_fold, pSumStep, caseHom, tag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd]
      cases unfoldD x with
      | tag1 tx xu =>
        cases tx with
        | inl => exact foldHom.mono ⟨rfl, ih ta xu⟩
        | inr => exact foldHom.mono ⟨rfl, ih tb xu⟩
        | _ => exact Dom.bot_le _
      | _ => exact Dom.bot_le _
    | tri t tt tu tv =>
      cases t with
      | id =>
        have ha' : a = idD tt tu tv := by rw [← foldD_unfoldD a, ha]; rfl
        rw [ha', pTy_id]
        simp only [pIdStep, matchTag1Hom, tag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, meetDHom]
        cases hx : unfoldD x with
        | tag1 tx xz =>
          cases tx with
          | refl =>
            have hx' : x = reflD xz := by rw [← foldD_unfoldD x, hx]; rfl
            rw [hx', pD_id_refl]
            let w := pD (pTy tt) (meetD xz (meetD tu tv))
            have h1 : Dom.le ((pD_k k).fn (tt, meetD xz (meetD tu tv))) w := ih tt _
            have h2 : Dom.le w xz := Dom.le_trans (pD_defl _ _) (meetD_le_left xz _)
            have h3 : Dom.le w (pD (pTy tt) tu) :=
              pDHom.mono ⟨Dom.le_refl _, Dom.le_trans (meetD_le_right xz _) (meetD_le_left tu tv)⟩
            have h4 : Dom.le w (pD (pTy tt) tv) :=
              pDHom.mono ⟨Dom.le_refl _, Dom.le_trans (meetD_le_right xz _) (meetD_le_right tu tv)⟩
            have h5 : Dom.le w (pD (pTy tt) (meetD xz (meetD (pD (pTy tt) tu) (pD (pTy tt) tv)))) := by
              change Dom.le (pD (pTy tt) (meetD xz (meetD tu tv))) _
              rw [← pD_idem (pTy tt) (meetD xz (meetD tu tv))]
              exact pDHom.mono (pair_le (Dom.le_refl _) (le_meetD h2 (le_meetD h3 h4)))
            exact foldHom.mono ⟨rfl, Dom.le_trans h1 h5⟩
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
      | supf => exact Dom.bot_le _
    | fam t ta tb =>
      cases t with
      | pi =>
        have ha' : a = piD ta tb := by rw [← foldD_unfoldD a, ha]; rfl
        rw [ha', pTy_pi, pD_pi]
        apply foldHom.mono; apply RawF.le_mkLam; intro w
        have hw := ih ta w
        change Dom.le ((pD_k k).fn (tb.fn ((pD_k k).fn (ta, w)), appD x ((pD_k k).fn (ta, w))))
          (pD (pTy (tb.fn (pD (pTy ta) (pD (pTy ta) w)))) (appD x (pD (pTy ta) w)))
        rw [pD_idem]
        exact Dom.le_trans (ih (tb.fn ((pD_k k).fn (ta, w))) (appD x ((pD_k k).fn (ta, w))))
          (pDHom.mono (pair_le (pDHom.mono (pair_le (Dom.le_refl _) (tb.mono hw))) (appDHom.mono (pair_le (Dom.le_refl x) hw))))
      | sigma =>
        have ha' : a = sigmaD ta tb := by rw [← foldD_unfoldD a, ha]; rfl
        rw [ha', pTy_sigma, pD_sigma]
        have ha1 := ih ta (fstD x)
        dsimp only
        change Dom.le (pairD _ _) (pairD (pD (pTy ta) (fstD x)) (pD (pTy (tb.fn (pD (pTy ta) (pD (pTy ta) (fstD x))))) (sndD x)))
        rw [pD_idem]
        exact foldHom.mono (RawF.le_mkPair ha1
          (Dom.le_trans (ih (tb.fn ((pD_k k).fn (ta, fstD x))) (sndD x))
            (pDHom.mono ⟨pDHom.mono ⟨Dom.le_refl _, tb.mono ha1⟩, Dom.le_refl (sndD x)⟩)))
      | w =>
        have ha' : a = wD ta tb := by rw [← foldD_unfoldD a, ha]; rfl
        rw [ha', pTy_w]
        cases hx : unfoldD x with
        | fam tx xa xg =>
          cases tx with
          | sup =>
            have h1 := ih ta xa
            rw [pD_eq_pDStep]; simp only [pDStep, wD, unfold_fold, hx]
            refine foldHom.mono ⟨rfl, h1, fun _ => foldHom.mono (RawF.le_mkLam fun w => ?_)⟩
            have hpw : wD (pTy ta) (pDHom.comp ((ContHom.const Dom (sortD 0)).pair (tb.comp (pDHom.curryLeft (pTy ta))))) = pTy (wD ta tb) := (pTy_w ta tb).symm
            change Dom.le ((pD_k k).fn (wD ta tb, appD (xg.fn botD) ((pD_k k).fn (tb.fn ((pD_k k).fn (ta, xa)), w))))
              (pD (wD (pTy ta) _) (appD (xg.fn botD) (pD (pTy (tb.fn (pD (pTy ta) (pD (pTy ta) xa)))) w)))
            rw [hpw, pD_idem]
            exact Dom.le_trans (ih (wD ta tb) _)
              (pDHom.mono (pair_le (Dom.le_refl _) (appDHom.mono (pair_le (Dom.le_refl _)
                (Dom.le_trans (ih (tb.fn ((pD_k k).fn (ta, xa))) w)
                  (pDHom.mono (pair_le (pDHom.mono (pair_le (Dom.le_refl _) (tb.mono h1))) (Dom.le_refl w))))))))
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
      | wf l =>
        have ha' : a = wfD l ta tb := by rw [← foldD_unfoldD a, ha]; rfl
        rw [ha', pTy_wf]
        cases hx : unfoldD x with
        | tri tx _ xa xcs =>
          cases tx with
          | supf =>
            have h1 := ih ta xa
            rw [pD_eq_pDStep]; simp only [pDStep, wfD, unfold_fold, hx]
            refine foldHom.mono ⟨rfl, Dom.le_refl _, h1, ?_⟩
            have hpwf : wfD l (pTy ta) (pDHom.comp ((ContHom.const Dom natD).pair (tb.comp (pDHom.curryLeft (pTy ta))))) = pTy (wfD l ta tb) := (pTy_wf l ta tb).symm
            change Dom.le ((pD_k k).fn (vecD l (wfD l ta tb) (tb.fn ((pD_k k).fn (ta, xa))), xcs))
              (pD (vecD l (wfD l (pTy ta) _) (pD natD (tb.fn (pD (pTy ta) (pD (pTy ta) xa))))) xcs)
            rw [hpwf, pD_idem, vecD_pD_nat, ← pTy_vecD]
            exact Dom.le_trans (ih (vecD l (wfD l ta tb) (tb.fn ((pD_k k).fn (ta, xa)))) xcs)
              (pDHom.mono (pair_le (pDHom.mono (pair_le (Dom.le_refl _) ((vecDHom l).mono (pair_le (Dom.le_refl _) (tb.mono h1))))) (Dom.le_refl xcs)))
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
      | sup => exact Dom.bot_le _
    | _ => exact Dom.bot_le _

theorem pD_pTy (a x : D) : pD (pTy a) x = pD a x :=
  Dom.le_antisymm (pDHom.mono ⟨pD_defl (sortD 0) a, Dom.le_refl x⟩)
    (Dom.sup_le _ _ (fun k => pD_k_mono_k k (a, x)) (fun k => pD_k_le_pD_pTy k a x))

/-- Crucial lemma for `Wf`: when `cs` is projected by `vecD l elem n`, `nthNoLen cs` ignores
    out-of-bounds indices (equivalently, `nthNoLen cs (pD (finD n) idx) = nthNoLen cs idx`). -/
theorem nthNoLen_pD_finD (l : Level) (elem n cs idx : D)
    (hcs : pD (vecD l elem n) cs = cs) :
    nthNoLen cs (pD (finD n) idx) = nthNoLen cs idx := by
  apply Dom.le_antisymm (nthNoLenHom.mono (pair_le (Dom.le_refl cs) (pD_defl (finD n) idx)))
  change Dom.le (Dom.sup (fun k => (nthNoLen_k k).fn (cs, idx))) (nthNoLen cs (pD (finD n) idx))
  apply Dom.sup_le _ _ (fun k => nthNoLen_k_mono k (cs, idx))
  intro k
  induction k generalizing n cs idx with
  | zero => exact Dom.bot_le _
  | succ k ih =>
    simp only [nthNoLen_k, caseHom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, fstDHom, sndDHom]
    cases hn : unfoldD n with
    | atom t =>
      cases t with
      | zero =>
        have hz : n = zeroD := by rw [← foldD_unfoldD n, hn]; rfl
        rw [hz, vecD_zero, pD_unit] at hcs
        rw [← hcs]; cases unfoldD idx with
        | tag1 tx xa =>
          cases tx with
          | inl => rw [fstD_bot]; exact Dom.bot_le _
          | inr => rw [sndD_bot]; exact Dom.le_trans (Dom.le_sup (fun j => (nthNoLen_k j).fn (botD, xa)) (fun j => nthNoLen_k_mono j (botD, xa)) k) (by rw [show Dom.sup _ = nthNoLen botD xa from rfl, nthNoLen_bot_left]; exact Dom.bot_le _)
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
      | _ =>
        have hv : vecD l elem n = botD := by
          unfold vecD vecDHom; rw [elimNatHom_unfold, hn]
        rw [hv, pD_bot_left] at hcs; rw [← hcs]
        cases unfoldD idx with
        | tag1 tx xa =>
          cases tx with
          | inl => rw [fstD_bot]; exact Dom.bot_le _
          | inr => rw [sndD_bot]; exact Dom.le_trans (Dom.le_sup (fun j => (nthNoLen_k j).fn (botD, xa)) (fun j => nthNoLen_k_mono j (botD, xa)) k) (by rw [show Dom.sup _ = nthNoLen botD xa from rfl, nthNoLen_bot_left]; exact Dom.bot_le _)
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
    | tag1 t m =>
      cases t with
      | succ =>
        have hs : n = succD m := by rw [← foldD_unfoldD n, hn]; rfl
        rw [hs, vecD_succ, pD_sigma] at hcs
        have hsnd : pD (vecD l elem m) (sndD cs) = sndD cs := by
          have h := congrArg sndD hcs; simp only [sndD_pairD, ContHom.const] at h; exact h
        rw [hs, finD_succ]
        cases hidx : unfoldD idx with
        | tag1 tx xa =>
          cases tx with
          | inl =>
            have hi : idx = inlD xa := by rw [← foldD_unfoldD idx, hidx]; rfl
            rw [hi, pD_sum_inl, nthNoLen_unfold]; simp [inlD, unfold_fold]; exact Dom.le_refl _
          | inr =>
            have hi : idx = inrD xa := by rw [← foldD_unfoldD idx, hidx]; rfl
            rw [hi, pD_sum_inr, nthNoLen_unfold]; simp only [inrD, unfold_fold]
            exact ih m (sndD cs) xa hsnd
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
      | _ =>
        have hv : vecD l elem n = botD := by
          unfold vecD vecDHom; rw [elimNatHom_unfold, hn]
        rw [hv, pD_bot_left] at hcs; rw [← hcs]
        cases unfoldD idx with
        | tag1 tx xa =>
          cases tx with
          | inl => rw [fstD_bot]; exact Dom.bot_le _
          | inr => rw [sndD_bot]; exact Dom.le_trans (Dom.le_sup (fun j => (nthNoLen_k j).fn (botD, xa)) (fun j => nthNoLen_k_mono j (botD, xa)) k) (by rw [show Dom.sup _ = nthNoLen botD xa from rfl, nthNoLen_bot_left]; exact Dom.bot_le _)
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
    | _ =>
      have hv : vecD l elem n = botD := by unfold vecD vecDHom; rw [elimNatHom_unfold, hn]
      rw [hv, pD_bot_left] at hcs; rw [← hcs]
      cases unfoldD idx with
      | tag1 tx xa =>
        cases tx with
        | inl => rw [fstD_bot]; exact Dom.bot_le _
        | inr => rw [sndD_bot]; exact Dom.le_trans (Dom.le_sup (fun j => (nthNoLen_k j).fn (botD, xa)) (fun j => nthNoLen_k_mono j (botD, xa)) k) (by rw [show Dom.sup _ = nthNoLen botD xa from rfl, nthNoLen_bot_left]; exact Dom.bot_le _)
        | _ => exact Dom.bot_le _
      | _ => exact Dom.bot_le _

/-- `pD (vecD l elem n) cs = cs` implies `pD elem (nthNoLen cs idx) = nthNoLen cs idx`. -/
theorem pD_nthNoLen (l : Level) (elem n cs idx : D)
    (hcs : pD (vecD l elem n) cs = cs) :
    pD elem (nthNoLen cs idx) = nthNoLen cs idx := by
  apply Dom.le_antisymm (pD_defl elem _)
  change Dom.le (Dom.sup (fun k => (nthNoLen_k k).fn (cs, idx))) (pD elem (nthNoLen cs idx))
  apply Dom.sup_le _ _ (fun k => nthNoLen_k_mono k (cs, idx))
  intro k
  induction k generalizing n cs idx with
  | zero => exact Dom.bot_le _
  | succ k ih =>
    simp only [nthNoLen_k, caseHom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, fstDHom, sndDHom]
    cases hn : unfoldD n with
    | atom t =>
      cases t with
      | zero =>
        have hz : n = zeroD := by rw [← foldD_unfoldD n, hn]; rfl
        rw [hz, vecD_zero, pD_unit] at hcs; rw [← hcs]
        cases unfoldD idx with
        | tag1 tx xa =>
          cases tx with
          | inl => rw [fstD_bot]; exact Dom.bot_le _
          | inr => rw [sndD_bot]; exact Dom.le_trans (Dom.le_sup (fun j => (nthNoLen_k j).fn (botD, xa)) (fun j => nthNoLen_k_mono j (botD, xa)) k) (by rw [show Dom.sup _ = nthNoLen botD xa from rfl, nthNoLen_bot_left]; exact Dom.bot_le _)
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
      | _ =>
        have hv : vecD l elem n = botD := by
          unfold vecD vecDHom; rw [elimNatHom_unfold, hn]
        rw [hv, pD_bot_left] at hcs; rw [← hcs]
        cases unfoldD idx with
        | tag1 tx xa =>
          cases tx with
          | inl => rw [fstD_bot]; exact Dom.bot_le _
          | inr => rw [sndD_bot]; exact Dom.le_trans (Dom.le_sup (fun j => (nthNoLen_k j).fn (botD, xa)) (fun j => nthNoLen_k_mono j (botD, xa)) k) (by rw [show Dom.sup _ = nthNoLen botD xa from rfl, nthNoLen_bot_left]; exact Dom.bot_le _)
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
    | tag1 t m =>
      cases t with
      | succ =>
        have hs : n = succD m := by rw [← foldD_unfoldD n, hn]; rfl
        rw [hs, vecD_succ, pD_sigma] at hcs
        have hfst : pD elem (fstD cs) = fstD cs := by
          have h := congrArg fstD hcs; simp only [fstD_pairD] at h; exact h
        have hsnd : pD (vecD l elem m) (sndD cs) = sndD cs := by
          have h := congrArg sndD hcs; simp only [sndD_pairD, ContHom.const] at h; exact h
        cases hidx : unfoldD idx with
        | tag1 tx xa =>
          cases tx with
          | inl =>
            have hi : idx = inlD xa := by rw [← foldD_unfoldD idx, hidx]; rfl
            rw [hi, nthNoLen_unfold]; simp only [inlD, unfold_fold, hfst]; exact Dom.le_refl _
          | inr =>
            have hi : idx = inrD xa := by rw [← foldD_unfoldD idx, hidx]; rfl
            rw [hi, nthNoLen_unfold]; simp only [inrD, unfold_fold]
            exact ih m (sndD cs) xa hsnd
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
      | _ =>
        have hv : vecD l elem n = botD := by
          unfold vecD vecDHom; rw [elimNatHom_unfold, hn]
        rw [hv, pD_bot_left] at hcs; rw [← hcs]
        cases unfoldD idx with
        | tag1 tx xa =>
          cases tx with
          | inl => rw [fstD_bot]; exact Dom.bot_le _
          | inr => rw [sndD_bot]; exact Dom.le_trans (Dom.le_sup (fun j => (nthNoLen_k j).fn (botD, xa)) (fun j => nthNoLen_k_mono j (botD, xa)) k) (by rw [show Dom.sup _ = nthNoLen botD xa from rfl, nthNoLen_bot_left]; exact Dom.bot_le _)
          | _ => exact Dom.bot_le _
        | _ => exact Dom.bot_le _
    | _ =>
      have hv : vecD l elem n = botD := by unfold vecD vecDHom; rw [elimNatHom_unfold, hn]
      rw [hv, pD_bot_left] at hcs; rw [← hcs]
      cases unfoldD idx with
      | tag1 tx xa =>
        cases tx with
        | inl => rw [fstD_bot]; exact Dom.bot_le _
        | inr => rw [sndD_bot]; exact Dom.le_trans (Dom.le_sup (fun j => (nthNoLen_k j).fn (botD, xa)) (fun j => nthNoLen_k_mono j (botD, xa)) k) (by rw [show Dom.sup _ = nthNoLen botD xa from rfl, nthNoLen_bot_left]; exact Dom.bot_le _)
        | _ => exact Dom.bot_le _
      | _ => exact Dom.bot_le _

-- ============================================================================
-- Section 6: Continuous Denotational Semantics `evalHom` and `deltaInf`
-- ============================================================================

noncomputable abbrev EnvCPO : OmegaCPO :=
  { α := Nat → D
    bot := (FunCPO Nat Dom).bot
    le := (FunCPO Nat Dom).le
    sup := (FunCPO Nat Dom).sup
    le_refl := (FunCPO Nat Dom).le_refl
    le_trans := (FunCPO Nat Dom).le_trans
    le_antisymm := (FunCPO Nat Dom).le_antisymm
    bot_le := (FunCPO Nat Dom).bot_le
    le_sup := (FunCPO Nat Dom).le_sup
    sup_le := (FunCPO Nat Dom).sup_le }

noncomputable abbrev ConstCPO : OmegaCPO :=
  { α := UInt32 → D
    bot := (FunCPO UInt32 Dom).bot
    le := (FunCPO UInt32 Dom).le
    sup := (FunCPO UInt32 Dom).sup
    le_refl := (FunCPO UInt32 Dom).le_refl
    le_trans := (FunCPO UInt32 Dom).le_trans
    le_antisymm := (FunCPO UInt32 Dom).le_antisymm
    bot_le := (FunCPO UInt32 Dom).bot_le
    le_sup := (FunCPO UInt32 Dom).le_sup
    sup_le := (FunCPO UInt32 Dom).sup_le }

noncomputable abbrev EvalCtx : OmegaCPO :=
  { α := (UInt32 → D) × (Nat → D)
    bot := (PairCPO ConstCPO EnvCPO).bot
    le := (PairCPO ConstCPO EnvCPO).le
    sup := (PairCPO ConstCPO EnvCPO).sup
    le_refl := (PairCPO ConstCPO EnvCPO).le_refl
    le_trans := (PairCPO ConstCPO EnvCPO).le_trans
    le_antisymm := (PairCPO ConstCPO EnvCPO).le_antisymm
    bot_le := (PairCPO ConstCPO EnvCPO).bot_le
    le_sup := (PairCPO ConstCPO EnvCPO).le_sup
    sup_le := (PairCPO ConstCPO EnvCPO).sup_le }

private theorem appD_bot_left (x : D) : appD botD x = botD := by
  simp [appD, unfold_bot, RawF.appF]

private theorem finD_unfold_bot {n : D}
    (h : match unfoldD n with | .atom .zero => False | .tag1 .succ _ => False | _ => True) :
    finD n = botD := by
  have h0 : finD n = (elimNatHom finBase finStep).fn ((), n) := rfl
  rw [h0, elimNatHom_unfold finBase finStep () n]
  cases hn : unfoldD n with
  | atom t => cases t <;> simp_all
  | tag1 t _ => cases t <;> simp_all
  | _ => rfl

noncomputable def botEnv : EnvCPO.α := fun _ => botD

def consEnv (v : D) (ρ : Nat → D) : Nat → D
  | 0 => v
  | i + 1 => ρ i

noncomputable def consEnvHom : ContHom (PairCPO EnvCPO Dom) EnvCPO where
  fn p := consEnv p.2 p.1
  mono h i := by cases i with | zero => exact h.2 | succ j => exact h.1 j
  cont s hs := by
    funext i
    cases i with
    | zero => rfl
    | succ j => rfl

noncomputable def extRawHom : ContHom (PairCPO EvalCtx Dom) EvalCtx where
  fn p := (p.1.1, consEnv p.2 p.1.2)
  mono h := ⟨h.1.1, fun i => by cases i with | zero => exact h.2 | succ j => exact h.1.2 j⟩
  cont s hs := Prod.ext rfl (by funext i; cases i <;> rfl)

noncomputable def extEnvHom (f : ContHom EvalCtx Dom) : ContHom (PairCPO EvalCtx Dom) EvalCtx where
  fn p := (p.1.1, consEnv (pD (f.fn p.1) p.2) p.1.2)
  mono h := ⟨h.1.1, fun i => by
    cases i with
    | zero => exact pDHom.mono (pair_le (f.mono h.1) h.2)
    | succ j => exact h.1.2 j⟩
  cont s hs := Prod.ext rfl (by
    funext i; cases i with
    | zero =>
      have h1 : Dom.Chain (fun k => f.fn (s k).1) := fun k => f.mono (hs k).1
      have h2 : Dom.Chain (fun k => (s k).2) := fun k => (hs k).2
      have hcf := f.cont (fun k => (s k).1) (fun k => (hs k).1)
      have hcp := pDHom.cont (fun k => (f.fn (s k).1, (s k).2)) (fun k => ⟨h1 k, h2 k⟩)
      change pDHom.fn (f.fn (EvalCtx.sup (fun k => (s k).1)), Dom.sup (fun k => (s k).2)) = _
      rw [hcf]; exact hcp
    | succ j => rfl)

noncomputable def evalVarHom (i : Nat) : ContHom EvalCtx Dom where
  fn p := p.2 i
  mono h := h.2 i
  cont _ _ := rfl

noncomputable def evalConstHom (id : UInt32) : ContHom EvalCtx Dom where
  fn p := p.1 id
  mono h := h.1 id
  cont _ _ := rfl

/-- Continuous denotational interpretation `evalHom e : (ConstEnv × VarEnv) → D`
    for all 38 constructors of `K0`. -/
noncomputable def evalHom : Expr → ContHom EvalCtx Dom
  | .var i => evalVarHom i
  | .const id => evalConstHom id
  | .sort l => ContHom.const EvalCtx (sortD l)
  | .pi a b => famHom .pi (evalHom a) ((evalHom b).comp (extEnvHom (evalHom a)))
  | .lam a b => lamHom ((evalHom b).comp (extEnvHom (evalHom a)))
  | .app f a => appDHom.comp ((evalHom f).pair (evalHom a))
  | .sigma a b => famHom .sigma (evalHom a) ((evalHom b).comp (extEnvHom (evalHom a)))
  | .pair _ _ a b => pairHom (evalHom a) (evalHom b)
  | .fst p => fstDHom.comp (evalHom p)
  | .snd p => sndDHom.comp (evalHom p)
  | .unit l => ContHom.const EvalCtx (unitD l)
  | .triv _ => ContHom.bot EvalCtx Dom
  | .empty l => ContHom.const EvalCtx (emptyD l)
  | .elimEmpty _ _ => ContHom.bot EvalCtx Dom
  | .sum a b => sumHom (evalHom a) (evalHom b)
  | .inl _ _ x => tag1Hom .inl (evalHom x)
  | .inr _ _ y => tag1Hom .inr (evalHom y)
  | .case _ cl cr s =>
      caseHom ((evalHom cl).comp extRawHom) ((evalHom cr).comp extRawHom) (evalHom s)
  | .nat => ContHom.const EvalCtx natD
  | .zero => ContHom.const EvalCtx zeroD
  | .natLit n => ContHom.const EvalCtx (natLitD n)
  | .succ n => tag1Hom .succ (evalHom n)
  | .elimNat _ b st s =>
      (elimNatHom (evalHom b)
        ((evalHom st).comp (extRawHom.comp ((extRawHom.comp ContHom.fst).pair ContHom.snd)))).comp
        ((ContHom.id EvalCtx).pair (evalHom s))
  | .id t a b => triHom .id (evalHom t) (evalHom a) (evalHom b)
  | .refl _ a => tag1Hom .refl (evalHom a)
  | .j m b eq =>
      matchTag1Hom .refl
        (pDHom.comp
          (((evalHom m).comp (extRawHom.comp ((extRawHom.comp (ContHom.fst.pair ContHom.snd)).pair
            (tag1Hom .refl ContHom.snd)))).pair
           ((evalHom b).comp ContHom.fst)))
        (evalHom eq)
  | .sEq _ _ _ => ContHom.const EvalCtx sEqD
  | .sRefl _ _ => ContHom.bot EvalCtx Dom
  | .sEmpty l => ContHom.const EvalCtx (sEmptyD l)
  | .elimSEmpty _ _ => ContHom.bot EvalCtx Dom
  | .squash a => tag1Hom .squash (evalHom a)
  | .mkSquash _ _ => ContHom.bot EvalCtx Dom
  | .elimSquash _ _ _ => ContHom.bot EvalCtx Dom
  | .unsquashEmpty _ => ContHom.bot EvalCtx Dom
  | .w s p => famHom .w (evalHom s) ((evalHom p).comp (extEnvHom (evalHom s)))
  | .sup _ _ a f => famHom .sup (evalHom a) ((evalHom f).comp ContHom.fst)
  | .elimW _ st s =>
      (elimWHom ((evalHom st).comp
        (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
          (ContHom.snd.comp ContHom.fst))).pair ContHom.snd)))).comp
        ((ContHom.id EvalCtx).pair (evalHom s))
  | .wf l s n => famHom (.wf l) (evalHom s) ((evalHom n).comp (extEnvHom (evalHom s)))
  | .supf _ _ _ a cs => triHom .supf (ContHom.bot EvalCtx Dom) (evalHom a) (evalHom cs)
  | .elimWf _ st s =>
      (elimWfHom ((evalHom st).comp
        (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
          (ContHom.snd.comp ContHom.fst))).pair ContHom.snd)))).comp
        ((ContHom.id EvalCtx).pair (evalHom s))

-- ---- Environment operations for `lift`, `substAt`, and `looseBvars` ----

def dropAt (c k : Nat) (ρ : Nat → D) : Nat → D :=
  fun i => if i < c then ρ i else ρ (i + k)

def insertAt (c : Nat) (v : D) (ρ : Nat → D) : Nat → D :=
  fun i => if i < c then ρ i else if i = c then v else ρ (i - 1)

private theorem consEnv_dropAt (c k : Nat) (v : D) (ρ : Nat → D) :
    consEnv v (dropAt c k ρ) = dropAt (c + 1) k (consEnv v ρ) := by
  funext i
  cases i with
  | zero => simp [consEnv, dropAt]
  | succ j =>
    simp only [consEnv, dropAt]
    by_cases hj : j < c
    · have h1 : j + 1 < c + 1 := Nat.succ_lt_succ hj
      simp [hj, h1]
    · have h1 : ¬ (j + 1 < c + 1) := fun h => hj (Nat.lt_of_succ_lt_succ h)
      have h2 : j + 1 + k = j + k + 1 := by omega
      simp [hj, h1, h2]

private theorem consEnv_insertAt (c : Nat) (u v : D) (ρ : Nat → D) :
    consEnv v (insertAt c u ρ) = insertAt (c + 1) u (consEnv v ρ) := by
  funext i
  cases i with
  | zero => simp [consEnv, insertAt]
  | succ j =>
    simp only [consEnv, insertAt]
    by_cases hj : j < c
    · have h1 : j + 1 < c + 1 := Nat.succ_lt_succ hj
      simp [hj, h1]
    · have h1 : ¬ (j + 1 < c + 1) := fun h => hj (Nat.lt_of_succ_lt_succ h)
      by_cases heq : j = c
      · subst heq; simp [hj, h1]
      · have h2 : j + 1 ≠ c + 1 := fun h => heq (Nat.succ.inj h)
        simp only [hj, h1, heq, h2, ↓reduceIte, Nat.add_sub_cancel]
        cases j with
        | zero => omega
        | succ m => rfl

private theorem dropAt_zero_consEnv (c : Nat) (v : D) (ρ : Nat → D) :
    dropAt 0 (c + 1) (consEnv v ρ) = dropAt 0 c ρ := by
  funext i
  simp only [dropAt, Nat.not_lt_zero, ↓reduceIte]
  have h : i + (c + 1) = (i + c) + 1 := by omega
  rw [h]; rfl

private theorem dropAt_zero_zero (ρ : Nat → D) : dropAt 0 0 ρ = ρ := by
  funext i; simp [dropAt]

private theorem insertAt_zero (v : D) (ρ : Nat → D) : insertAt 0 v ρ = consEnv v ρ := by
  funext i; cases i <;> simp [insertAt, consEnv]

/-- Denotational semantics commutes with de Bruijn `lift`. -/
theorem eval_lift (e : Expr) : ∀ (k c : Nat) (δ : ConstCPO.α) (ρ : EnvCPO.α),
    (evalHom (lift e k c)).fn (δ, ρ) = (evalHom e).fn (δ, dropAt c k ρ) := by
  induction e with
  | var i =>
    intro k c δ ρ
    unfold lift
    by_cases hk : (k == 0) = true
    · have hk0 : k = 0 := beq_iff_eq.mp hk
      subst hk0; simp [evalHom, evalVarHom, dropAt]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : i ≥ c
      · have hnl : ¬ (i < c) := by omega
        simp [hi, hnl, evalHom, evalVarHom, dropAt]
      · have hl : i < c := by omega
        simp [hi, hl, evalHom, evalVarHom, dropAt]
  | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
    intro k c δ ρ; unfold lift; split <;> rfl
  | pi a b iha ihb | sigma a b iha ihb | w a b iha ihb | wf _ a b iha ihb =>
    intro k c δ ρ
    unfold lift; by_cases hk : (k == 0) = true
    · have hk0 : k = 0 := beq_iff_eq.mp hk; subst hk0
      simp only [beq_self_eq_true, ↓reduceIte]
      have hd : dropAt c 0 ρ = ρ := by funext j; simp [dropAt]
      rw [hd]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      simp only [evalHom, famHom]
      apply congrArg foldD
      congr 1
      · exact iha k c δ ρ
      · apply ContHom.ext; intro w
        change (evalHom (lift b k (c + 1))).fn (δ, consEnv (pD ((evalHom (lift a k c)).fn (δ, ρ)) w) ρ) =
          (evalHom b).fn (δ, consEnv (pD ((evalHom a).fn (δ, dropAt c k ρ)) w) (dropAt c k ρ))
        rw [iha k c δ ρ, ihb k (c + 1) δ _, consEnv_dropAt]
  | lam a b iha ihb =>
    intro k c δ ρ
    unfold lift; by_cases hk : (k == 0) = true
    · have hk0 : k = 0 := beq_iff_eq.mp hk; subst hk0
      simp only [beq_self_eq_true, ↓reduceIte]
      have hd : dropAt c 0 ρ = ρ := by funext j; simp [dropAt]
      rw [hd]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      simp only [evalHom, lamHom]
      apply congrArg (fun f => foldD (RawF.mkLam f))
      apply ContHom.ext; intro w
      change (evalHom (lift b k (c + 1))).fn (δ, consEnv (pD ((evalHom (lift a k c)).fn (δ, ρ)) w) ρ) =
        (evalHom b).fn (δ, consEnv (pD ((evalHom a).fn (δ, dropAt c k ρ)) w) (dropAt c k ρ))
      rw [iha k c δ ρ, ihb k (c + 1) δ _, consEnv_dropAt]
  | app f a ihf iha =>
    intro k c δ ρ
    unfold lift; by_cases hk : (k == 0) = true
    · have hk0 : k = 0 := beq_iff_eq.mp hk; subst hk0
      simp only [beq_self_eq_true, ↓reduceIte]
      have hd : dropAt c 0 ρ = ρ := by funext j; simp [dropAt]
      rw [hd]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, evalHom, ContHom.comp, ContHom.pair]
      rw [ihf k c δ ρ, iha k c δ ρ]
  | pair _ _ a b _ _ iha ihb =>
    intro k c δ ρ
    unfold lift; by_cases hk : (k == 0) = true
    · have hk0 : k = 0 := beq_iff_eq.mp hk; subst hk0
      simp only [beq_self_eq_true, ↓reduceIte]
      have hd : dropAt c 0 ρ = ρ := by funext j; simp [dropAt]
      rw [hd]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, evalHom, pairHom]
      rw [iha k c δ ρ, ihb k c δ ρ]
  | fst p ihp | snd p ihp | succ p ihp | squash p ihp =>
    intro k c δ ρ
    unfold lift; by_cases hk : (k == 0) = true
    · have hk0 : k = 0 := beq_iff_eq.mp hk; subst hk0
      simp only [beq_self_eq_true, ↓reduceIte]
      have hd : dropAt c 0 ρ = ρ := by funext j; simp [dropAt]
      rw [hd]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, evalHom, ContHom.comp, tag1Hom]
      rw [ihp k c δ ρ]
  | elimEmpty _ _ _ _ | sEq _ _ _ _ _ _ | sRefl _ _ _ _ | elimSEmpty _ _ _ _
  | mkSquash _ _ _ _ | elimSquash _ _ _ _ _ _ | unsquashEmpty _ _ =>
    intro k c δ ρ; unfold lift; split <;> rfl
  | sum a b iha ihb =>
    intro k c δ ρ
    unfold lift; by_cases hk : (k == 0) = true
    · have hk0 : k = 0 := beq_iff_eq.mp hk; subst hk0
      simp only [beq_self_eq_true, ↓reduceIte]
      have hd : dropAt c 0 ρ = ρ := by funext j; simp [dropAt]
      rw [hd]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, evalHom, sumHom]
      rw [iha k c δ ρ, ihb k c δ ρ]
  | inl _ _ x _ _ ihx | inr _ _ x _ _ ihx | refl _ x _ ihx =>
    intro k c δ ρ
    unfold lift; by_cases hk : (k == 0) = true
    · have hk0 : k = 0 := beq_iff_eq.mp hk; subst hk0
      simp only [beq_self_eq_true, ↓reduceIte]
      have hd : dropAt c 0 ρ = ρ := by funext j; simp [dropAt]
      rw [hd]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, evalHom, tag1Hom]
      rw [ihx k c δ ρ]
  | case _ cl cr s _ ihcl ihcr ihs =>
    intro k c δ ρ
    unfold lift; by_cases hk : (k == 0) = true
    · have hk0 : k = 0 := beq_iff_eq.mp hk; subst hk0
      simp only [beq_self_eq_true, ↓reduceIte]
      have hd : dropAt c 0 ρ = ρ := by funext j; simp [dropAt]
      rw [hd]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, evalHom, caseHom, ContHom.comp, extRawHom]
      rw [ihs k c δ ρ]
      cases unfoldD ((evalHom s).fn (δ, dropAt c k ρ)) with
      | tag1 t v =>
        cases t with
        | inl => dsimp only; rw [ihcl k (c + 1) δ _, consEnv_dropAt]
        | inr => dsimp only; rw [ihcr k (c + 1) δ _, consEnv_dropAt]
        | _ => rfl
      | _ => rfl
  | elimNat _ b st s _ ihb ihst ihs =>
    intro k c δ ρ
    unfold lift; by_cases hk : (k == 0) = true
    · have hk0 : k = 0 := beq_iff_eq.mp hk; subst hk0
      simp only [beq_self_eq_true, ↓reduceIte]
      have hd : dropAt c 0 ρ = ρ := by funext j; simp [dropAt]
      rw [hd]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, evalHom, ContHom.comp, ContHom.pair, ContHom.id]
      rw [ihs k c δ ρ]
      suffices hstep : ∀ n u,
          (elimNatHom_k (evalHom (lift b k c))
            ((evalHom (lift st k (c + 2))).comp (extRawHom.comp ((extRawHom.comp ContHom.fst).pair ContHom.snd))) n).fn ((δ, ρ), u) =
          (elimNatHom_k (evalHom b)
            ((evalHom st).comp (extRawHom.comp ((extRawHom.comp ContHom.fst).pair ContHom.snd))) n).fn ((δ, dropAt c k ρ), u) by
        change Dom.sup _ = Dom.sup _
        exact congrArg Dom.sup (funext fun n => hstep n _)
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ihn =>
        intro u
        simp only [elimNatHom_k, elimNatStep]
        cases unfoldD u with
        | atom t => cases t <;> first | rfl | exact ihb k c δ ρ
        | tag1 t m =>
          cases t with
          | succ =>
            change (evalHom (lift st k (c + 2))).fn (δ, consEnv ((elimNatHom_k (X := EvalCtx) _ _ n).fn ((δ, ρ), m)) (consEnv m ρ)) =
              (evalHom st).fn (δ, consEnv ((elimNatHom_k (X := EvalCtx) _ _ n).fn ((δ, dropAt c k ρ), m)) (consEnv m (dropAt c k ρ)))
            rw [ihn m, ihst k (c + 2) δ _, consEnv_dropAt, consEnv_dropAt]
          | _ => rfl
        | _ => rfl
  | id t a b iht iha ihb =>
    intro k c δ ρ
    unfold lift; by_cases hk : (k == 0) = true
    · have hk0 : k = 0 := beq_iff_eq.mp hk; subst hk0
      simp only [beq_self_eq_true, ↓reduceIte]
      have hd : dropAt c 0 ρ = ρ := by funext j; simp [dropAt]
      rw [hd]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, evalHom, triHom]
      rw [iht k c δ ρ, iha k c δ ρ, ihb k c δ ρ]
  | j m b eq ihm ihb iheq =>
    intro k c δ ρ
    unfold lift; by_cases hk : (k == 0) = true
    · have hk0 : k = 0 := beq_iff_eq.mp hk; subst hk0
      simp only [beq_self_eq_true, ↓reduceIte]
      have hd : dropAt c 0 ρ = ρ := by funext j; simp [dropAt]
      rw [hd]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, evalHom, matchTag1Hom, ContHom.comp, ContHom.pair,
        ContHom.fst, ContHom.snd, extRawHom, tag1Hom]
      rw [iheq k c δ ρ]
      cases unfoldD ((evalHom eq).fn (δ, dropAt c k ρ)) with
      | tag1 t z =>
        cases t with
        | refl =>
          simp only [↓reduceIte]
          rw [ihb k c δ ρ, ihm k (c + 2) δ _, consEnv_dropAt, consEnv_dropAt]
        | _ => rfl
      | _ => rfl
  | sup _ _ a f _ _ iha ihf =>
    intro k c δ ρ
    unfold lift; by_cases hk : (k == 0) = true
    · have hk0 : k = 0 := beq_iff_eq.mp hk; subst hk0
      simp only [beq_self_eq_true, ↓reduceIte]
      have hd : dropAt c 0 ρ = ρ := by funext j; simp [dropAt]
      rw [hd]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, evalHom, famHom]
      apply congrArg foldD
      congr 1
      · exact iha k c δ ρ
      · apply ContHom.ext; intro _; exact ihf k c δ ρ
  | elimW _ st s _ ihst ihs =>
    intro k c δ ρ
    unfold lift; by_cases hk : (k == 0) = true
    · have hk0 : k = 0 := beq_iff_eq.mp hk; subst hk0
      simp only [beq_self_eq_true, ↓reduceIte]
      have hd : dropAt c 0 ρ = ρ := by funext j; simp [dropAt]
      rw [hd]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, evalHom, ContHom.comp, ContHom.pair, ContHom.id]
      rw [ihs k c δ ρ]
      suffices hstep : ∀ n u,
          (elimWHom_k ((evalHom (lift st k (c + 3))).comp
            (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
              (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) n).fn ((δ, ρ), u) =
          (elimWHom_k ((evalHom st).comp
            (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
              (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) n).fn ((δ, dropAt c k ρ), u) by
        change Dom.sup _ = Dom.sup _
        exact congrArg Dom.sup (funext fun n => hstep n _)
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ihn =>
        intro u
        simp only [elimWHom_k, elimWStep]
        cases unfoldD u with
        | fam t a g =>
          cases t with
          | sup =>
            have hih : lamD ((elimWHom_k ((evalHom (lift st k (c + 3))).comp
                (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
                  (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) n).comp
                ((ContHom.const Dom (δ, ρ)).pair (appDHom.curryLeft (g.fn botD)))) =
              lamD ((elimWHom_k ((evalHom st).comp
                (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
                  (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) n).comp
                ((ContHom.const Dom (δ, dropAt c k ρ)).pair (appDHom.curryLeft (g.fn botD)))) := by
              apply congrArg lamD; apply ContHom.ext; intro w; exact ihn (appD (g.fn botD) w)
            change (evalHom (lift st k (c + 3))).fn (δ, consEnv (lamD _) (consEnv (g.fn botD) (consEnv a ρ))) =
              (evalHom st).fn (δ, consEnv (lamD _) (consEnv (g.fn botD) (consEnv a (dropAt c k ρ))))
            rw [hih, ihst k (c + 3) δ _, consEnv_dropAt, consEnv_dropAt, consEnv_dropAt]
          | _ => rfl
        | _ => rfl
  | supf _ _ _ a cs _ _ iha ihcs =>
    intro k c δ ρ
    unfold lift; by_cases hk : (k == 0) = true
    · have hk0 : k = 0 := beq_iff_eq.mp hk; subst hk0
      simp only [beq_self_eq_true, ↓reduceIte]
      have hd : dropAt c 0 ρ = ρ := by funext j; simp [dropAt]
      rw [hd]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, evalHom, triHom, ContHom.bot, ContHom.const]
      rw [iha k c δ ρ, ihcs k c δ ρ]
  | elimWf _ st s _ ihst ihs =>
    intro k c δ ρ
    unfold lift; by_cases hk : (k == 0) = true
    · have hk0 : k = 0 := beq_iff_eq.mp hk; subst hk0
      simp only [beq_self_eq_true, ↓reduceIte]
      have hd : dropAt c 0 ρ = ρ := by funext j; simp [dropAt]
      rw [hd]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, evalHom, ContHom.comp, ContHom.pair, ContHom.id]
      rw [ihs k c δ ρ]
      suffices hstep : ∀ n u,
          (elimWfHom_k ((evalHom (lift st k (c + 3))).comp
            (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
              (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) n).fn ((δ, ρ), u) =
          (elimWfHom_k ((evalHom st).comp
            (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
              (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) n).fn ((δ, dropAt c k ρ), u) by
        change Dom.sup _ = Dom.sup _
        exact congrArg Dom.sup (funext fun n => hstep n _)
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ihn =>
        intro u
        simp only [elimWfHom_k, elimWfStep]
        cases unfoldD u with
        | tri t _ a cs =>
          cases t with
          | supf =>
            have hih : lamD ((elimWfHom_k ((evalHom (lift st k (c + 3))).comp
                (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
                  (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) n).comp
                ((ContHom.const Dom (δ, ρ)).pair (nthNoLenHom.curryLeft cs))) =
              lamD ((elimWfHom_k ((evalHom st).comp
                (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
                  (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) n).comp
                ((ContHom.const Dom (δ, dropAt c k ρ)).pair (nthNoLenHom.curryLeft cs))) := by
              apply congrArg lamD; apply ContHom.ext; intro w; exact ihn (nthNoLen cs w)
            change (evalHom (lift st k (c + 3))).fn (δ, consEnv (lamD _) (consEnv cs (consEnv a ρ))) =
              (evalHom st).fn (δ, consEnv (lamD _) (consEnv cs (consEnv a (dropAt c k ρ))))
            rw [hih, ihst k (c + 3) δ _, consEnv_dropAt, consEnv_dropAt, consEnv_dropAt]
          | _ => rfl
        | _ => rfl

theorem eval_lift1 (e : Expr) (δ : ConstCPO.α) (v : D) (ρ : EnvCPO.α) :
    (evalHom (lift e 1 0)).fn (δ, consEnv v ρ) = (evalHom e).fn (δ, ρ) := by
  rw [eval_lift]
  exact congrArg (fun ρ' => (evalHom e).fn (δ, ρ')) (funext fun i => by simp [dropAt, consEnv])

/-- Denotational semantics commutes with de Bruijn `substAt`. -/
theorem eval_substAt (e : Expr) : ∀ (val : Expr) (c : Nat) (δ : ConstCPO.α) (ρ : EnvCPO.α),
    (evalHom (substAt e val c)).fn (δ, ρ) =
      (evalHom e).fn (δ, insertAt c ((evalHom val).fn (δ, dropAt 0 c ρ)) ρ) := by
  induction e with
  | var i =>
    intro val c δ ρ
    simp only [substAt]
    by_cases heq : i = c
    · subst heq
      have hnl : ¬ (i < i) := Nat.lt_irrefl i
      simp only [beq_self_eq_true, ↓reduceIte, evalHom, evalVarHom, insertAt, hnl]
      exact eval_lift val i 0 δ ρ
    · have hne : (i == c) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      by_cases hgt : i > c
      · have hnl : ¬ (i < c) := by omega
        simp [hgt, hnl, heq, evalHom, evalVarHom, insertAt]
      · have hlt : i < c := by omega
        simp [hgt, hlt, evalHom, evalVarHom, insertAt]
  | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
    intro _ _ _ _; rfl
  | pi a b iha ihb | sigma a b iha ihb | w a b iha ihb | wf _ a b iha ihb =>
    intro val c δ ρ
    simp only [substAt, evalHom, famHom]
    apply congrArg foldD
    congr 1
    · exact iha val c δ ρ
    · apply ContHom.ext; intro w
      change (evalHom (substAt b val (c + 1))).fn (δ, consEnv (pD ((evalHom (substAt a val c)).fn (δ, ρ)) w) ρ) =
        (evalHom b).fn (δ, consEnv (pD ((evalHom a).fn (δ, insertAt c ((evalHom val).fn (δ, dropAt 0 c ρ)) ρ)) w)
          (insertAt c ((evalHom val).fn (δ, dropAt 0 c ρ)) ρ))
      rw [iha val c δ ρ, ihb val (c + 1) δ _, dropAt_zero_consEnv, consEnv_insertAt]
  | lam a b iha ihb =>
    intro val c δ ρ
    simp only [substAt, evalHom, lamHom]
    apply congrArg (fun f => foldD (RawF.mkLam f))
    apply ContHom.ext; intro w
    change (evalHom (substAt b val (c + 1))).fn (δ, consEnv (pD ((evalHom (substAt a val c)).fn (δ, ρ)) w) ρ) =
      (evalHom b).fn (δ, consEnv (pD ((evalHom a).fn (δ, insertAt c ((evalHom val).fn (δ, dropAt 0 c ρ)) ρ)) w)
        (insertAt c ((evalHom val).fn (δ, dropAt 0 c ρ)) ρ))
    rw [iha val c δ ρ, ihb val (c + 1) δ _, dropAt_zero_consEnv, consEnv_insertAt]
  | app f a ihf iha =>
    intro val c δ ρ; simp only [substAt, evalHom, ContHom.comp, ContHom.pair]
    rw [ihf val c δ ρ, iha val c δ ρ]
  | pair _ _ a b _ _ iha ihb =>
    intro val c δ ρ; simp only [substAt, evalHom, pairHom]
    rw [iha val c δ ρ, ihb val c δ ρ]
  | fst p ihp | snd p ihp | succ p ihp | squash p ihp =>
    intro val c δ ρ; simp only [substAt, evalHom, ContHom.comp, tag1Hom]
    rw [ihp val c δ ρ]
  | elimEmpty _ _ _ _ | sEq _ _ _ _ _ _ | sRefl _ _ _ _ | elimSEmpty _ _ _ _
  | mkSquash _ _ _ _ | elimSquash _ _ _ _ _ _ | unsquashEmpty _ _ =>
    intro _ _ _ _; rfl
  | sum a b iha ihb =>
    intro val c δ ρ; simp only [substAt, evalHom, sumHom]
    rw [iha val c δ ρ, ihb val c δ ρ]
  | inl _ _ x _ _ ihx | inr _ _ x _ _ ihx | refl _ x _ ihx =>
    intro val c δ ρ; simp only [substAt, evalHom, tag1Hom]
    rw [ihx val c δ ρ]
  | case _ cl cr s _ ihcl ihcr ihs =>
    intro val c δ ρ
    simp only [substAt, evalHom, caseHom, ContHom.comp, extRawHom]
    rw [ihs val c δ ρ]
    cases unfoldD ((evalHom s).fn (δ, insertAt c ((evalHom val).fn (δ, dropAt 0 c ρ)) ρ)) with
    | tag1 t v =>
      cases t with
      | inl => dsimp only; rw [ihcl val (c + 1) δ _, dropAt_zero_consEnv, consEnv_insertAt]
      | inr => dsimp only; rw [ihcr val (c + 1) δ _, dropAt_zero_consEnv, consEnv_insertAt]
      | _ => rfl
    | _ => rfl
  | elimNat _ b st s _ ihb ihst ihs =>
    intro val c δ ρ
    simp only [substAt, evalHom, ContHom.comp, ContHom.pair, ContHom.id]
    rw [ihs val c δ ρ]
    suffices hstep : ∀ n u,
        (elimNatHom_k (evalHom (substAt b val c))
          ((evalHom (substAt st val (c + 2))).comp (extRawHom.comp ((extRawHom.comp ContHom.fst).pair ContHom.snd))) n).fn ((δ, ρ), u) =
        (elimNatHom_k (evalHom b)
          ((evalHom st).comp (extRawHom.comp ((extRawHom.comp ContHom.fst).pair ContHom.snd))) n).fn
            ((δ, insertAt c ((evalHom val).fn (δ, dropAt 0 c ρ)) ρ), u) by
      change Dom.sup _ = Dom.sup _
      exact congrArg Dom.sup (funext fun n => hstep n _)
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ihn =>
      intro u
      simp only [elimNatHom_k, elimNatStep]
      cases unfoldD u with
      | atom t => cases t <;> first | rfl | exact ihb val c δ ρ
      | tag1 t m =>
        cases t with
        | succ =>
          change (evalHom (substAt st val (c + 2))).fn (δ, consEnv ((elimNatHom_k (X := EvalCtx) _ _ n).fn ((δ, ρ), m)) (consEnv m ρ)) =
            (evalHom st).fn (δ, consEnv ((elimNatHom_k (X := EvalCtx) _ _ n).fn ((δ, insertAt c ((evalHom val).fn (δ, dropAt 0 c ρ)) ρ), m))
              (consEnv m (insertAt c ((evalHom val).fn (δ, dropAt 0 c ρ)) ρ)))
          rw [ihn m, ihst val (c + 2) δ _, dropAt_zero_consEnv, dropAt_zero_consEnv, consEnv_insertAt, consEnv_insertAt]
        | _ => rfl
      | _ => rfl
  | id t a b iht iha ihb =>
    intro val c δ ρ; simp only [substAt, evalHom, triHom]
    rw [iht val c δ ρ, iha val c δ ρ, ihb val c δ ρ]
  | j m b eq ihm ihb iheq =>
    intro val c δ ρ
    simp only [substAt, evalHom, matchTag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, extRawHom, tag1Hom]
    rw [iheq val c δ ρ]
    cases unfoldD ((evalHom eq).fn (δ, insertAt c ((evalHom val).fn (δ, dropAt 0 c ρ)) ρ)) with
    | tag1 t z =>
      cases t with
      | refl =>
        simp only [↓reduceIte]
        rw [ihb val c δ ρ, ihm val (c + 2) δ _, dropAt_zero_consEnv, dropAt_zero_consEnv, consEnv_insertAt, consEnv_insertAt]
      | _ => rfl
    | _ => rfl
  | sup _ _ a f _ _ iha ihf =>
    intro val c δ ρ; simp only [substAt, evalHom, famHom]
    apply congrArg foldD
    congr 1
    · exact iha val c δ ρ
    · apply ContHom.ext; intro _; exact ihf val c δ ρ
  | elimW _ st s _ ihst ihs =>
    intro val c δ ρ
    simp only [substAt, evalHom, ContHom.comp, ContHom.pair, ContHom.id]
    rw [ihs val c δ ρ]
    suffices hstep : ∀ n u,
        (elimWHom_k ((evalHom (substAt st val (c + 3))).comp
          (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
            (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) n).fn ((δ, ρ), u) =
        (elimWHom_k ((evalHom st).comp
          (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
            (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) n).fn
            ((δ, insertAt c ((evalHom val).fn (δ, dropAt 0 c ρ)) ρ), u) by
      change Dom.sup _ = Dom.sup _
      exact congrArg Dom.sup (funext fun n => hstep n _)
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ihn =>
      intro u
      simp only [elimWHom_k, elimWStep]
      cases unfoldD u with
      | fam t a g =>
        cases t with
        | sup =>
          have hih : lamD ((elimWHom_k ((evalHom (substAt st val (c + 3))).comp
              (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
                (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) n).comp
              ((ContHom.const Dom (δ, ρ)).pair (appDHom.curryLeft (g.fn botD)))) =
            lamD ((elimWHom_k ((evalHom st).comp
              (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
                (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) n).comp
              ((ContHom.const Dom (δ, insertAt c ((evalHom val).fn (δ, dropAt 0 c ρ)) ρ)).pair (appDHom.curryLeft (g.fn botD)))) := by
            apply congrArg lamD; apply ContHom.ext; intro w; exact ihn (appD (g.fn botD) w)
          change (evalHom (substAt st val (c + 3))).fn (δ, consEnv (lamD _) (consEnv (g.fn botD) (consEnv a ρ))) =
            (evalHom st).fn (δ, consEnv (lamD _) (consEnv (g.fn botD) (consEnv a (insertAt c ((evalHom val).fn (δ, dropAt 0 c ρ)) ρ))))
          rw [hih, ihst val (c + 3) δ _, dropAt_zero_consEnv, dropAt_zero_consEnv, dropAt_zero_consEnv,
            consEnv_insertAt, consEnv_insertAt, consEnv_insertAt]
        | _ => rfl
      | _ => rfl
  | supf _ _ _ a cs _ _ iha ihcs =>
    intro val c δ ρ; simp only [substAt, evalHom, triHom, ContHom.bot, ContHom.const]
    rw [iha val c δ ρ, ihcs val c δ ρ]
  | elimWf _ st s _ ihst ihs =>
    intro val c δ ρ
    simp only [substAt, evalHom, ContHom.comp, ContHom.pair, ContHom.id]
    rw [ihs val c δ ρ]
    suffices hstep : ∀ n u,
        (elimWfHom_k ((evalHom (substAt st val (c + 3))).comp
          (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
            (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) n).fn ((δ, ρ), u) =
        (elimWfHom_k ((evalHom st).comp
          (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
            (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) n).fn
            ((δ, insertAt c ((evalHom val).fn (δ, dropAt 0 c ρ)) ρ), u) by
      change Dom.sup _ = Dom.sup _
      exact congrArg Dom.sup (funext fun n => hstep n _)
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ihn =>
      intro u
      simp only [elimWfHom_k, elimWfStep]
      cases unfoldD u with
      | tri t _ a cs =>
        cases t with
        | supf =>
          have hih : lamD ((elimWfHom_k ((evalHom (substAt st val (c + 3))).comp
              (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
                (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) n).comp
              ((ContHom.const Dom (δ, ρ)).pair (nthNoLenHom.curryLeft cs))) =
            lamD ((elimWfHom_k ((evalHom st).comp
              (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
                (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) n).comp
              ((ContHom.const Dom (δ, insertAt c ((evalHom val).fn (δ, dropAt 0 c ρ)) ρ)).pair (nthNoLenHom.curryLeft cs))) := by
            apply congrArg lamD; apply ContHom.ext; intro w; exact ihn (nthNoLen cs w)
          change (evalHom (substAt st val (c + 3))).fn (δ, consEnv (lamD _) (consEnv cs (consEnv a ρ))) =
            (evalHom st).fn (δ, consEnv (lamD _) (consEnv cs (consEnv a (insertAt c ((evalHom val).fn (δ, dropAt 0 c ρ)) ρ))))
          rw [hih, ihst val (c + 3) δ _, dropAt_zero_consEnv, dropAt_zero_consEnv, dropAt_zero_consEnv,
            consEnv_insertAt, consEnv_insertAt, consEnv_insertAt]
        | _ => rfl
      | _ => rfl

theorem eval_subst (e val : Expr) (δ : ConstCPO.α) (ρ : EnvCPO.α) :
    (evalHom (subst e val)).fn (δ, ρ) = (evalHom e).fn (δ, consEnv ((evalHom val).fn (δ, ρ)) ρ) := by
  unfold subst; rw [eval_substAt, dropAt_zero_zero, insertAt_zero]

theorem eval_subst2 (e v1 v0 : Expr) (δ : ConstCPO.α) (ρ : EnvCPO.α) :
    (evalHom (subst2 e v1 v0)).fn (δ, ρ) =
      (evalHom e).fn (δ, consEnv ((evalHom v0).fn (δ, ρ)) (consEnv ((evalHom v1).fn (δ, ρ)) ρ)) := by
  unfold subst2
  rw [eval_subst, eval_substAt, dropAt_zero_consEnv, dropAt_zero_zero, ← consEnv_insertAt, insertAt_zero]

theorem eval_subst3 (e v2 v1 v0 : Expr) (δ : ConstCPO.α) (ρ : EnvCPO.α) :
    (evalHom (subst3 e v2 v1 v0)).fn (δ, ρ) =
      (evalHom e).fn (δ, consEnv ((evalHom v0).fn (δ, ρ))
        (consEnv ((evalHom v1).fn (δ, ρ)) (consEnv ((evalHom v2).fn (δ, ρ)) ρ))) := by
  unfold subst3
  rw [eval_subst, eval_substAt, eval_substAt]
  apply congrArg (fun ρ' => (evalHom e).fn (δ, ρ'))
  funext i
  cases i with
  | zero => simp [insertAt, consEnv]
  | succ j =>
    cases j with
    | zero =>
      simp only [insertAt, consEnv]
      have h1 : dropAt 0 1 (consEnv ((evalHom v0).fn (δ, ρ)) ρ) = ρ := by
        funext k; simp [dropAt, consEnv]
      simp [h1]
    | succ k =>
      cases k with
      | zero =>
        simp only [insertAt, consEnv]
        have h2 : dropAt 0 2 (insertAt 1 ((evalHom v1).fn (δ, dropAt 0 1 (consEnv ((evalHom v0).fn (δ, ρ)) ρ))) (consEnv ((evalHom v0).fn (δ, ρ)) ρ)) = ρ := by
          funext m; simp [dropAt, insertAt, consEnv]
        simp [h2]
      | succ m =>
        have h1 : ¬ (m + 3 < 2) := by omega
        have h2 : ¬ (m + 3 = 2) := by omega
        have h3 : ¬ (m + 2 < 1) := by omega
        have h4 : ¬ (m + 2 = 1) := by omega
        simp [insertAt, consEnv, h1, h2, h3, h4]

/-- Irrelevance of variables beyond `looseBvars e`. -/
theorem eval_looseBvars_irrel (e : Expr) : ∀ {n : Nat} {δ : ConstCPO.α} {ρ1 ρ2 : EnvCPO.α},
    looseBvars e ≤ n → (∀ i, i < n → ρ1 i = ρ2 i) →
    (evalHom e).fn (δ, ρ1) = (evalHom e).fn (δ, ρ2) := by
  have hcons : ∀ {n : Nat} {ρ1 ρ2 : EnvCPO.α} (v : D),
      (∀ i, i < n → ρ1 i = ρ2 i) → (∀ i, i < n + 1 → consEnv v ρ1 i = consEnv v ρ2 i) := by
    intro n ρ1 ρ2 v h i hi
    cases i with | zero => rfl | succ j => exact h j (Nat.lt_of_succ_lt_succ hi)
  induction e with
  | var i =>
    intro n δ ρ1 ρ2 hle h; exact h i hle
  | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _
  | elimEmpty _ _ | sEq _ _ _ | sRefl _ _ | elimSEmpty _ _ | mkSquash _ _
  | elimSquash _ _ _ | unsquashEmpty _ =>
    intro _ _ _ _ _ _; rfl
  | pi a b iha ihb | sigma a b iha ihb | w a b iha ihb | wf _ a b iha ihb =>
    intro n δ ρ1 ρ2 hle h
    simp only [looseBvars] at hle
    have ha : looseBvars a ≤ n := by omega
    have hb : looseBvars b ≤ n + 1 := by omega
    simp only [evalHom, famHom]
    apply congrArg foldD
    congr 1
    · exact iha ha h
    · apply ContHom.ext; intro w
      change (evalHom b).fn (δ, consEnv (pD ((evalHom a).fn (δ, ρ1)) w) ρ1) =
        (evalHom b).fn (δ, consEnv (pD ((evalHom a).fn (δ, ρ2)) w) ρ2)
      rw [iha ha h]; exact ihb hb (hcons _ h)
  | lam a b iha ihb =>
    intro n δ ρ1 ρ2 hle h
    simp only [looseBvars] at hle
    have ha : looseBvars a ≤ n := by omega
    have hb : looseBvars b ≤ n + 1 := by omega
    simp only [evalHom, lamHom]
    apply congrArg (fun f => foldD (RawF.mkLam f))
    apply ContHom.ext; intro w
    change (evalHom b).fn (δ, consEnv (pD ((evalHom a).fn (δ, ρ1)) w) ρ1) =
      (evalHom b).fn (δ, consEnv (pD ((evalHom a).fn (δ, ρ2)) w) ρ2)
    rw [iha ha h]; exact ihb hb (hcons _ h)
  | app a b iha ihb | sum a b iha ihb =>
    intro n δ ρ1 ρ2 hle h
    simp only [looseBvars] at hle
    simp only [evalHom, ContHom.comp, ContHom.pair, sumHom]
    rw [iha (by omega) h, ihb (by omega) h]
  | pair _ _ a b _ _ iha ihb =>
    intro n δ ρ1 ρ2 hle h
    simp only [looseBvars] at hle
    simp only [evalHom, pairHom]
    rw [iha (by omega) h, ihb (by omega) h]
  | fst p ihp | snd p ihp | succ p ihp | squash p ihp =>
    intro n δ ρ1 ρ2 hle h
    simp only [looseBvars] at hle
    simp only [evalHom, ContHom.comp, tag1Hom]
    rw [ihp hle h]
  | inl _ _ x _ _ ihx | inr _ _ x _ _ ihx | refl _ x _ ihx =>
    intro n δ ρ1 ρ2 hle h
    simp only [looseBvars] at hle
    simp only [evalHom, tag1Hom]
    rw [ihx (by omega) h]
  | case _ cl cr s _ ihcl ihcr ihs =>
    intro n δ ρ1 ρ2 hle h
    simp only [looseBvars] at hle
    simp only [evalHom, caseHom, ContHom.comp, extRawHom]
    rw [ihs (by omega) h]
    cases unfoldD ((evalHom s).fn (δ, ρ2)) with
    | tag1 t v =>
      cases t with
      | inl => exact ihcl (by omega) (hcons v h)
      | inr => exact ihcr (by omega) (hcons v h)
      | _ => rfl
    | _ => rfl
  | elimNat _ b st s _ ihb ihst ihs =>
    intro n δ ρ1 ρ2 hle h
    simp only [looseBvars] at hle
    simp only [evalHom, ContHom.comp, ContHom.pair, ContHom.id]
    rw [ihs (by omega) h]
    suffices hstep : ∀ k u,
        (elimNatHom_k (evalHom b) ((evalHom st).comp (extRawHom.comp ((extRawHom.comp ContHom.fst).pair ContHom.snd))) k).fn ((δ, ρ1), u) =
        (elimNatHom_k (evalHom b) ((evalHom st).comp (extRawHom.comp ((extRawHom.comp ContHom.fst).pair ContHom.snd))) k).fn ((δ, ρ2), u) by
      change Dom.sup _ = Dom.sup _
      exact congrArg Dom.sup (funext fun k => hstep k _)
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ihk =>
      intro u; simp only [elimNatHom_k, elimNatStep]
      cases unfoldD u with
      | atom t => cases t <;> first | rfl | exact ihb (by omega) h
      | tag1 t m =>
        cases t with
        | succ =>
          change (evalHom st).fn (δ, consEnv ((elimNatHom_k (X := EvalCtx) _ _ k).fn ((δ, ρ1), m)) (consEnv m ρ1)) =
            (evalHom st).fn (δ, consEnv ((elimNatHom_k (X := EvalCtx) _ _ k).fn ((δ, ρ2), m)) (consEnv m ρ2))
          rw [ihk m]; exact ihst (by omega) (hcons _ (hcons m h))
        | _ => rfl
      | _ => rfl
  | id t a b iht iha ihb =>
    intro n δ ρ1 ρ2 hle h
    simp only [looseBvars] at hle
    simp only [evalHom, triHom]
    rw [iht (by omega) h, iha (by omega) h, ihb (by omega) h]
  | j m b eq ihm ihb iheq =>
    intro n δ ρ1 ρ2 hle h
    simp only [looseBvars] at hle
    simp only [evalHom, matchTag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, extRawHom, tag1Hom]
    rw [iheq (by omega) h]
    cases unfoldD ((evalHom eq).fn (δ, ρ2)) with
    | tag1 t z =>
      cases t with
      | refl =>
        simp only [↓reduceIte]
        rw [ihb (by omega) h, ihm (by omega) (hcons _ (hcons z h))]
      | _ => rfl
    | _ => rfl
  | sup _ _ a f _ _ iha ihf =>
    intro n δ ρ1 ρ2 hle h
    simp only [looseBvars] at hle
    simp only [evalHom, famHom]
    apply congrArg foldD
    congr 1
    · exact iha (by omega) h
    · apply ContHom.ext; intro _; exact ihf (by omega) h
  | elimW _ st s _ ihst ihs =>
    intro n δ ρ1 ρ2 hle h
    simp only [looseBvars] at hle
    simp only [evalHom, ContHom.comp, ContHom.pair, ContHom.id]
    rw [ihs (by omega) h]
    suffices hstep : ∀ k u,
        (elimWHom_k ((evalHom st).comp (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
          (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) k).fn ((δ, ρ1), u) =
        (elimWHom_k ((evalHom st).comp (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
          (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) k).fn ((δ, ρ2), u) by
      change Dom.sup _ = Dom.sup _
      exact congrArg Dom.sup (funext fun k => hstep k _)
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ihk =>
      intro u; simp only [elimWHom_k, elimWStep]
      cases unfoldD u with
      | fam t a g =>
        cases t with
        | sup =>
          have hih : lamD ((elimWHom_k ((evalHom st).comp (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
              (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) k).comp ((ContHom.const Dom (δ, ρ1)).pair (appDHom.curryLeft (g.fn botD)))) =
            lamD ((elimWHom_k ((evalHom st).comp (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
              (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) k).comp ((ContHom.const Dom (δ, ρ2)).pair (appDHom.curryLeft (g.fn botD)))) := by
            apply congrArg lamD; apply ContHom.ext; intro w; exact ihk (appD (g.fn botD) w)
          change (evalHom st).fn (δ, consEnv (lamD _) (consEnv (g.fn botD) (consEnv a ρ1))) =
            (evalHom st).fn (δ, consEnv (lamD _) (consEnv (g.fn botD) (consEnv a ρ2)))
          rw [hih]; exact ihst (by omega) (hcons _ (hcons _ (hcons a h)))
        | _ => rfl
      | _ => rfl
  | supf _ _ _ a cs _ _ iha ihcs =>
    intro n δ ρ1 ρ2 hle h
    simp only [looseBvars] at hle
    simp only [evalHom, triHom, ContHom.bot, ContHom.const]
    rw [iha (by omega) h, ihcs (by omega) h]
  | elimWf _ st s _ ihst ihs =>
    intro n δ ρ1 ρ2 hle h
    simp only [looseBvars] at hle
    simp only [evalHom, ContHom.comp, ContHom.pair, ContHom.id]
    rw [ihs (by omega) h]
    suffices hstep : ∀ k u,
        (elimWfHom_k ((evalHom st).comp (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
          (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) k).fn ((δ, ρ1), u) =
        (elimWfHom_k ((evalHom st).comp (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
          (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) k).fn ((δ, ρ2), u) by
      change Dom.sup _ = Dom.sup _
      exact congrArg Dom.sup (funext fun k => hstep k _)
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ihk =>
      intro u; simp only [elimWfHom_k, elimWfStep]
      cases unfoldD u with
      | tri t _ a cs =>
        cases t with
        | supf =>
          have hih : lamD ((elimWfHom_k ((evalHom st).comp (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
              (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) k).comp ((ContHom.const Dom (δ, ρ1)).pair (nthNoLenHom.curryLeft cs))) =
            lamD ((elimWfHom_k ((evalHom st).comp (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
              (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))) k).comp ((ContHom.const Dom (δ, ρ2)).pair (nthNoLenHom.curryLeft cs))) := by
            apply congrArg lamD; apply ContHom.ext; intro w; exact ihk (nthNoLen cs w)
          change (evalHom st).fn (δ, consEnv (lamD _) (consEnv cs (consEnv a ρ1))) =
            (evalHom st).fn (δ, consEnv (lamD _) (consEnv cs (consEnv a ρ2)))
          rw [hih]; exact ihst (by omega) (hcons _ (hcons cs (hcons a h)))
        | _ => rfl
      | _ => rfl

theorem eval_closed {e : Expr} (h : looseBvars e = 0) (δ : ConstCPO.α) (ρ : EnvCPO.α) :
    (evalHom e).fn (δ, ρ) = (evalHom e).fn (δ, botEnv) :=
  eval_looseBvars_irrel e (Nat.le_of_eq h) (fun _ hi => absurd hi (Nat.not_lt_zero _))

-- ---- Denotation of `mkVec`, `mkFin`, and `mkNth` ----

theorem eval_mkVec (l : Level) (elem len : Expr) (δ : ConstCPO.α) (ρ : EnvCPO.α) :
    (evalHom (mkVec l elem len)).fn (δ, ρ) =
      vecD l ((evalHom elem).fn (δ, ρ)) ((evalHom len).fn (δ, ρ)) := by
  unfold mkVec vecD vecDHom
  simp only [evalHom, ContHom.comp, ContHom.pair, ContHom.id]
  suffices hstep : ∀ k u,
      (elimNatHom_k (ContHom.const EvalCtx (unitD l))
        ((famHom .sigma (evalHom (lift elem 2 0)) ((evalVarHom 1).comp (extEnvHom (evalHom (lift elem 2 0))))).comp
          (extRawHom.comp ((extRawHom.comp ContHom.fst).pair ContHom.snd))) k).fn ((δ, ρ), u) =
      (elimNatHom_k (ContHom.const Dom (unitD l))
        (famHom .sigma (ContHom.fst.comp ContHom.fst) (ContHom.snd.comp ContHom.fst)) k).fn
        ((evalHom elem).fn (δ, ρ), u) by
    change Dom.sup _ = Dom.sup _
    exact congrArg Dom.sup (funext fun k => hstep k _)
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro u; simp only [elimNatHom_k, elimNatStep]
    cases unfoldD u with
    | atom t => cases t <;> rfl
    | tag1 t m =>
      cases t with
      | succ =>
        simp only [ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, extRawHom, famHom, evalVarHom, extEnvHom]
        apply congrArg foldD
        have hel : ∀ v, (evalHom (lift elem 2 0)).fn (δ, consEnv v (consEnv m ρ)) = (evalHom elem).fn (δ, ρ) := by
          intro v; rw [eval_lift]
          exact congrArg (fun ρ' => (evalHom elem).fn (δ, ρ')) (funext fun i => by simp [dropAt, consEnv])
        congr 1
        · exact hel _
        · apply ContHom.ext; intro w; exact ih m
      | _ => rfl
    | _ => rfl

theorem eval_mkFin (len : Expr) (δ : ConstCPO.α) (ρ : EnvCPO.α) :
    (evalHom (mkFin len)).fn (δ, ρ) = finD ((evalHom len).fn (δ, ρ)) := by
  unfold mkFin finD finDHom
  simp only [evalHom, ContHom.comp, ContHom.pair, ContHom.id, ContHom.const]
  suffices hstep : ∀ k u,
      (elimNatHom_k (ContHom.const EvalCtx (emptyD 0))
        ((sumHom (ContHom.const EvalCtx (unitD 0)) (evalVarHom 0)).comp
          (extRawHom.comp ((extRawHom.comp ContHom.fst).pair ContHom.snd))) k).fn ((δ, ρ), u) =
      (elimNatHom_k finBase finStep k).fn ((), u) by
    change Dom.sup _ = Dom.sup _
    exact congrArg Dom.sup (funext fun k => hstep k _)
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro u; simp only [elimNatHom_k, elimNatStep]
    cases unfoldD u with
    | atom t => cases t <;> rfl
    | tag1 t m =>
      cases t with
      | succ =>
        change sumD (unitD 0) ((elimNatHom_k (X := EvalCtx) _ _ k).fn ((δ, ρ), m)) =
          sumD (unitD 0) ((elimNatHom_k finBase finStep k).fn ((), m))
        rw [ih m]
      | _ => rfl
    | _ => rfl

theorem eval_mkNth_eq_nthNoLen (l : Level) (elem len cs idx : Expr) (δ : ConstCPO.α) (ρ : EnvCPO.α)
    (hcs : pD (vecD l ((evalHom elem).fn (δ, ρ)) ((evalHom len).fn (δ, ρ))) ((evalHom cs).fn (δ, ρ)) =
      (evalHom cs).fn (δ, ρ)) :
    (evalHom (mkNth l elem len cs idx)).fn (δ, ρ) =
      nthNoLen ((evalHom cs).fn (δ, ρ)) ((evalHom idx).fn (δ, ρ)) := by
  let baseE : Expr := .lam (mkVec l elem .zero) (.lam (mkFin .zero) (.elimEmpty (lift elem 3 0) (.var 0)))
  let stepE : Expr := .lam (mkVec l (lift elem 2 0) (.succ (.var 1)))
    (.lam (mkFin (.succ (.var 2)))
      (.case (lift elem 5 0) (.fst (.var 2)) (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0)))
  let recHom : ContHom (PairCPO EvalCtx Dom) Dom :=
    elimNatHom (evalHom baseE)
      ((evalHom stepE).comp (extRawHom.comp ((extRawHom.comp ContHom.fst).pair ContHom.snd)))
  let recHom_k (k : Nat) : ContHom (PairCPO EvalCtx Dom) Dom :=
    elimNatHom_k (evalHom baseE)
      ((evalHom stepE).comp (extRawHom.comp ((extRawHom.comp ContHom.fst).pair ContHom.snd))) k
  have hmk : (evalHom (mkNth l elem len cs idx)).fn (δ, ρ) =
      appD (appD (recHom.fn ((δ, ρ), (evalHom len).fn (δ, ρ))) ((evalHom cs).fn (δ, ρ))) ((evalHom idx).fn (δ, ρ)) := rfl
  have hstep_app : ∀ (f m c i : D),
      appD (appD ((evalHom stepE).fn (δ, consEnv f (consEnv m ρ))) c) i =
        match unfoldD (pD (sumD (unitD 0) (finD m)) i) with
        | .tag1 .inl _ => fstD (pD (vecD l ((evalHom elem).fn (δ, ρ)) (succD m)) c)
        | .tag1 .inr j => appD (appD f (sndD (pD (vecD l ((evalHom elem).fn (δ, ρ)) (succD m)) c))) j
        | _ => botD := by
    intro f m c i
    have hv1 : (evalHom (mkVec l (lift elem 2 0) (.succ (.var 1)))).fn (δ, consEnv f (consEnv m ρ)) =
        vecD l ((evalHom elem).fn (δ, ρ)) (succD m) := by
      rw [eval_mkVec]
      have h1 : (evalHom (lift elem 2 0)).fn (δ, consEnv f (consEnv m ρ)) = (evalHom elem).fn (δ, ρ) := by
        rw [eval_lift]; exact congrArg (fun ρ' => (evalHom elem).fn (δ, ρ')) (funext fun j => by simp [dropAt, consEnv])
      have h2 : (evalHom (.succ (.var 1))).fn (δ, consEnv f (consEnv m ρ)) = succD m := rfl
      rw [h1, h2]
    have hf1 : ∀ v, (evalHom (mkFin (.succ (.var 2)))).fn (δ, consEnv v (consEnv f (consEnv m ρ))) =
        sumD (unitD 0) (finD m) := by
      intro v; rw [eval_mkFin]
      have : (evalHom (.succ (.var 2))).fn (δ, consEnv v (consEnv f (consEnv m ρ))) = succD m := rfl
      rw [this, finD_succ]
    change appD (appD (lamD _) c) i = _
    rw [appD_lamD]
    change appD (lamD _) i = _
    rw [appD_lamD]
    change (match unfoldD (pD ((evalHom (mkFin (.succ (.var 2)))).fn (δ, consEnv (pD ((evalHom (mkVec l (lift elem 2 0) (.succ (.var 1)))).fn (δ, consEnv f (consEnv m ρ))) c) (consEnv f (consEnv m ρ)))) i) with
      | .tag1 .inl _ => fstD (pD ((evalHom (mkVec l (lift elem 2 0) (.succ (.var 1)))).fn (δ, consEnv f (consEnv m ρ))) c)
      | .tag1 .inr j => appD (appD f (sndD (pD ((evalHom (mkVec l (lift elem 2 0) (.succ (.var 1)))).fn (δ, consEnv f (consEnv m ρ))) c))) j
      | _ => botD) = _
    rw [hv1, hf1]
  have hbase_app : ∀ (c i : D), appD (appD ((evalHom baseE).fn (δ, ρ)) c) i = botD := by
    intro c i
    change appD (appD (lamD _) c) i = botD
    rw [appD_lamD]
    change appD (lamD _) i = botD
    rw [appD_lamD]; rfl
  rw [hmk]
  apply Dom.le_antisymm
  · -- `eval (mkNth ...) ≤ nthNoLen cs idx`
    rw [← nthNoLen_pD_finD l ((evalHom elem).fn (δ, ρ)) ((evalHom len).fn (δ, ρ)) ((evalHom cs).fn (δ, ρ)) ((evalHom idx).fn (δ, ρ)) hcs]
    have hsup1 : appD (appD (recHom.fn ((δ, ρ), (evalHom len).fn (δ, ρ))) ((evalHom cs).fn (δ, ρ))) ((evalHom idx).fn (δ, ρ)) =
        Dom.sup (fun k => appD (appD ((recHom_k k).fn ((δ, ρ), (evalHom len).fn (δ, ρ))) ((evalHom cs).fn (δ, ρ))) ((evalHom idx).fn (δ, ρ))) := by
      have hch0 : Dom.Chain (fun k => (recHom_k k).fn ((δ, ρ), (evalHom len).fn (δ, ρ))) :=
        fun k => elimNatHom_k_mono (evalHom baseE) _ k (((δ, ρ) : EvalCtx.α), (evalHom len).fn (δ, ρ))
      have hc1 := appDHom.cont (fun k => ((recHom_k k).fn ((δ, ρ), (evalHom len).fn (δ, ρ)), (evalHom cs).fn (δ, ρ)))
        (fun k => ⟨hch0 k, Dom.le_refl _⟩)
      have hsp1 : (PairCPO Dom Dom).sup (fun k => ((recHom_k k).fn ((δ, ρ), (evalHom len).fn (δ, ρ)), (evalHom cs).fn (δ, ρ))) =
          (recHom.fn ((δ, ρ), (evalHom len).fn (δ, ρ)), (evalHom cs).fn (δ, ρ)) :=
        Prod.ext rfl (OmegaCPO.sup_const (A := Dom) _)
      rw [hsp1] at hc1
      have hch1 : Dom.Chain (fun k => appD ((recHom_k k).fn ((δ, ρ), (evalHom len).fn (δ, ρ))) ((evalHom cs).fn (δ, ρ))) :=
        fun k => appDHom.mono (pair_le (hch0 k) (Dom.le_refl _))
      have hc2 := appDHom.cont (fun k => (appD ((recHom_k k).fn ((δ, ρ), (evalHom len).fn (δ, ρ))) ((evalHom cs).fn (δ, ρ)), (evalHom idx).fn (δ, ρ)))
        (fun k => ⟨hch1 k, Dom.le_refl _⟩)
      have hsp2 : (PairCPO Dom Dom).sup (fun k => (appD ((recHom_k k).fn ((δ, ρ), (evalHom len).fn (δ, ρ))) ((evalHom cs).fn (δ, ρ)), (evalHom idx).fn (δ, ρ))) =
          (Dom.sup (fun k => appD ((recHom_k k).fn ((δ, ρ), (evalHom len).fn (δ, ρ))) ((evalHom cs).fn (δ, ρ))), (evalHom idx).fn (δ, ρ)) :=
        Prod.ext rfl (OmegaCPO.sup_const (A := Dom) _)
      rw [hsp2] at hc2
      exact (congrArg (fun d => appD d ((evalHom idx).fn (δ, ρ))) hc1).trans hc2
    rw [hsup1]
    have hch_app : Dom.Chain (fun k => appD (appD ((recHom_k k).fn ((δ, ρ), (evalHom len).fn (δ, ρ))) ((evalHom cs).fn (δ, ρ))) ((evalHom idx).fn (δ, ρ))) :=
      fun k => appDHom.mono (pair_le (appDHom.mono (pair_le (elimNatHom_k_mono (evalHom baseE) _ k (((δ, ρ) : EvalCtx.α), (evalHom len).fn (δ, ρ))) (Dom.le_refl _))) (Dom.le_refl _))
    apply Dom.sup_le _ _ hch_app
    intro k
    suffices hle : ∀ k (n c i : D),
        Dom.le (appD (appD ((recHom_k k).fn ((δ, ρ), n)) c) i) (nthNoLen c (pD (finD n) i)) from
      hle k ((evalHom len).fn (δ, ρ)) ((evalHom cs).fn (δ, ρ)) ((evalHom idx).fn (δ, ρ))
    intro k; induction k with
    | zero =>
      intro n c i
      have hb : (recHom_k 0).fn ((δ, ρ), n) = botD := rfl
      rw [hb, appD_bot_left, appD_bot_left]; exact Dom.bot_le _
    | succ k ih =>
      intro n c i
      simp only [recHom_k, elimNatHom_k, elimNatStep]
      cases hn : unfoldD n with
      | atom t =>
        cases t with
        | zero => rw [hbase_app]; exact Dom.bot_le _
        | _ => rw [appD_bot_left, appD_bot_left]; exact Dom.bot_le _
      | tag1 t m =>
        cases t with
        | succ =>
          have hs : n = succD m := by rw [← foldD_unfoldD n, hn]; rfl
          rw [hs, finD_succ]
          simp only [ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, extRawHom]
          rw [hstep_app]
          rw [nthNoLen_unfold]
          cases hp : unfoldD (pD (sumD (unitD 0) (finD m)) i) with
          | tag1 tx z =>
            cases tx with
            | inl => exact fstDHom.mono (pD_defl _ c)
            | inr =>
              have hle1 := ih m (sndD (pD (vecD l ((evalHom elem).fn (δ, ρ)) (succD m)) c)) z
              exact Dom.le_trans hle1 (nthNoLenHom.mono (pair_le (sndDHom.mono (pD_defl _ c)) (pD_defl _ z)))
            | _ => exact Dom.bot_le _
          | _ => exact Dom.bot_le _
        | _ => rw [appD_bot_left, appD_bot_left]; exact Dom.bot_le _
      | _ => rw [appD_bot_left, appD_bot_left]; exact Dom.bot_le _
  · -- `nthNoLen cs idx ≤ eval (mkNth ...)`
    rw [← nthNoLen_pD_finD l ((evalHom elem).fn (δ, ρ)) ((evalHom len).fn (δ, ρ)) ((evalHom cs).fn (δ, ρ)) ((evalHom idx).fn (δ, ρ)) hcs]
    change Dom.le (Dom.sup (fun k => (nthNoLen_k k).fn ((evalHom cs).fn (δ, ρ), pD (finD ((evalHom len).fn (δ, ρ))) ((evalHom idx).fn (δ, ρ))))) _
    apply Dom.sup_le _ _ (fun k => nthNoLen_k_mono k _)
    intro k
    suffices hge : ∀ k (n c i : D),
        pD (vecD l ((evalHom elem).fn (δ, ρ)) n) c = c →
        Dom.le ((nthNoLen_k k).fn (c, pD (finD n) i)) (appD (appD (recHom.fn ((δ, ρ), n)) c) i) from
      hge k ((evalHom len).fn (δ, ρ)) ((evalHom cs).fn (δ, ρ)) ((evalHom idx).fn (δ, ρ)) hcs
    intro k; induction k with
    | zero => intro _ _ _ _; exact Dom.bot_le _
    | succ k ih =>
      intro n c i hc
      simp only [nthNoLen_k, caseHom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, fstDHom, sndDHom]
      cases hn : unfoldD n with
      | tag1 t m =>
        cases t with
        | succ =>
          have hs : n = succD m := by rw [← foldD_unfoldD n, hn]; rfl
          rw [hs, finD_succ]
          have hrec : recHom.fn ((δ, ρ), succD m) =
              (evalHom stepE).fn (δ, consEnv (recHom.fn ((δ, ρ), m)) (consEnv m ρ)) := by
            unfold recHom; rw [elimNatHom_succ]; rfl
          rw [hrec, hstep_app, ← hs, hc]
          have hsnd : pD (vecD l ((evalHom elem).fn (δ, ρ)) m) (sndD c) = sndD c := by
            rw [hs, vecD_succ, pD_sigma] at hc
            have h := congrArg sndD hc; simp only [sndD_pairD, ContHom.const] at h; exact h
          cases hp : unfoldD (pD (sumD (unitD 0) (finD m)) i) with
          | tag1 tx z =>
            cases tx with
            | inl => exact Dom.le_refl _
            | inr =>
              have hzp : pD (finD m) z = z := by
                have hid : pD (sumD (unitD 0) (finD m)) (pD (sumD (unitD 0) (finD m)) i) = pD (sumD (unitD 0) (finD m)) i :=
                  pD_idem _ _
                have hi' : pD (sumD (unitD 0) (finD m)) i = inrD z := by
                  rw [← foldD_unfoldD (pD (sumD (unitD 0) (finD m)) i), hp]; rfl
                rw [hi', pD_sum_inr] at hid
                have h := congrArg (fun d => RawF.projTag1 (unfoldD d)) hid
                simp [inrD, unfold_fold] at h; exact h
              have h1 := ih m (sndD c) z hsnd
              rw [hzp] at h1; exact h1
            | _ => exact Dom.bot_le _
          | _ => exact Dom.bot_le _
        | _ =>
          have hf : finD n = botD := finD_unfold_bot (by rw [hn]; trivial)
          rw [hf, pD_bot_left, unfold_bot]; exact Dom.bot_le _
      | atom t =>
        cases t with
        | zero =>
          have hz : n = zeroD := by rw [← foldD_unfoldD n, hn]; rfl
          rw [hz, finD_zero, pD_empty, unfold_bot]; exact Dom.bot_le _
        | _ =>
          have hf : finD n = botD := finD_unfold_bot (by rw [hn]; trivial)
          rw [hf, pD_bot_left, unfold_bot]; exact Dom.bot_le _
      | _ =>
        have hf : finD n = botD := finD_unfold_bot (by rw [hn]; trivial)
        rw [hf, pD_bot_left, unfold_bot]; exact Dom.bot_le _

-- ---- Global constant environment least fixed point `deltaInf` ----

noncomputable def deltaStep (env : Env) (δ : ConstCPO.α) : ConstCPO.α :=
  fun id => match env.get id with
    | some d => match d.body with
      | some b => pD ((evalHom d.ty).fn (δ, botEnv)) ((evalHom b).fn (δ, botEnv))
      | none => botD
    | none => botD

private theorem deltaStep_mono (env : Env) {δ1 δ2 : ConstCPO.α} (h : ConstCPO.le δ1 δ2) :
    ConstCPO.le (deltaStep env δ1) (deltaStep env δ2) := by
  intro id; simp only [deltaStep]
  cases hget : env.get id with
  | none => exact Dom.le_refl _
  | some d =>
    cases hbody : d.body with
    | none => simp only [hbody]; exact Dom.le_refl _
    | some b =>
      simp only [hbody]
      exact pDHom.mono (pair_le ((evalHom d.ty).mono ⟨h, EnvCPO.le_refl botEnv⟩)
        ((evalHom b).mono ⟨h, EnvCPO.le_refl botEnv⟩))

noncomputable def delta_k (env : Env) : Nat → ConstCPO.α
  | 0 => fun _ => botD
  | k + 1 => deltaStep env (delta_k env k)

theorem delta_k_mono (env : Env) : ∀ k, ConstCPO.le (delta_k env k) (delta_k env (k + 1))
  | 0 => fun _ => Dom.bot_le _
  | k + 1 => deltaStep_mono env (delta_k_mono env k)

noncomputable def deltaInf (env : Env) : ConstCPO.α :=
  ConstCPO.sup (delta_k env)

theorem deltaInf_unfold (env : Env) (id : UInt32) :
    deltaInf env id = deltaStep env (deltaInf env) id := by
  change Dom.sup (fun k => delta_k env k id) = _
  rw [← OmegaCPO.sup_shift (fun k => delta_k_mono env k id)]
  simp only [delta_k, deltaStep]
  cases hget : env.get id with
  | none => exact OmegaCPO.sup_const (A := Dom) botD
  | some d =>
    cases hbody : d.body with
    | none => simp only [hbody]; exact OmegaCPO.sup_const (A := Dom) botD
    | some b =>
      simp only [hbody]
      have hchC : EvalCtx.Chain (fun k => (delta_k env k, botEnv)) :=
        fun k => ⟨delta_k_mono env k, EnvCPO.le_refl botEnv⟩
      have hspC : EvalCtx.sup (fun k => (delta_k env k, botEnv)) = (deltaInf env, botEnv) :=
        Prod.ext rfl (OmegaCPO.sup_const (A := EnvCPO) botEnv)
      have hcty := (evalHom d.ty).cont _ hchC; rw [hspC] at hcty
      have hcb := (evalHom b).cont _ hchC; rw [hspC] at hcb
      have hc := pDHom.cont (fun k => ((evalHom d.ty).fn (delta_k env k, botEnv), (evalHom b).fn (delta_k env k, botEnv)))
        (fun k => ⟨(evalHom d.ty).mono (hchC k), (evalHom b).mono (hchC k)⟩)
      change pDHom.fn (Dom.sup _, Dom.sup _) = _ at hc
      rw [← hcty, ← hcb] at hc
      exact hc.symm

theorem pD_deltaInf (env : Env) {id : UInt32} {d : Decl} (hget : env.get id = some d) :
    pD ((evalHom d.ty).fn (deltaInf env, botEnv)) (deltaInf env id) = deltaInf env id := by
  rw [deltaInf_unfold]; simp only [deltaStep, hget]
  cases d.body with
  | none => exact pD_bot_right _
  | some b => exact pD_idem _ _

noncomputable def eval (env : Env) (ρ : EnvCPO.α) (e : Expr) : D :=
  (evalHom e).fn (deltaInf env, ρ)

-- ============================================================================
-- Section 7: Model Soundness, Type-Former Injectivities, Disjointness, Non-Vacuity
-- ============================================================================

/-- Semantic context satisfaction: every variable `i : ty` in `ctx` is a fixed point of `pD ⟦ty⟧`. -/
def EnvSat (env : Env) (ctx : Ctx) (ρ : EnvCPO.α) : Prop :=
  ∀ i ty, ctx.lookup i = some ty → pD (eval env ρ ty) (ρ i) = ρ i

theorem envSat_bot (env : Env) (ctx : Ctx) : EnvSat env ctx botEnv :=
  fun _ _ _ => pD_bot_right _

theorem envSat_cons {env : Env} {ctx : Ctx} {ρ : EnvCPO.α} {a : Expr} {v : D}
    (hρ : EnvSat env ctx ρ) (hv : pD (eval env ρ a) v = v) :
    EnvSat env (ctx.push a) (consEnv v ρ) := by
  intro i ty hlk
  cases i with
  | zero =>
    rw [ctx_lookup_push_zero] at hlk
    injection hlk with hty; subst hty
    unfold eval; rw [eval_lift1]; exact hv
  | succ j =>
    rw [ctx_lookup_push_succ] at hlk
    cases hlj : ctx.lookup j with
    | none => simp [hlj] at hlk
    | some ty0 =>
      simp only [hlj, Option.map_some, Option.some.injEq] at hlk; subst hlk
      unfold eval; rw [eval_lift1]; exact hρ j ty0 hlj

theorem pD_natLitD_nat : ∀ k, pD natD (natLitD_nat k) = natLitD_nat k
  | 0 => pD_nat_zero
  | k + 1 => by simp only [natLitD_nat, pD_nat_succ, pD_natLitD_nat k]

theorem pD_natLitD (n : UInt64) : pD natD (natLitD n) = natLitD n :=
  pD_natLitD_nat n.toNat

private theorem eval_natLit_succ {n : UInt64} (hn : n ≠ 0) (env : Env) (ρ : EnvCPO.α) :
    eval env ρ (.natLit n) = eval env ρ (.succ (if n == 1 then .zero else .natLit (n - 1))) := by
  have hpos : n.toNat ≥ 1 := by
    have : n.toNat ≠ 0 := fun h0 => hn (UInt64.toNat_inj.mp h0)
    omega
  by_cases h1 : n = 1
  · subst h1; rfl
  · have hne : (n == 1) = false := beq_false_of_ne h1
    have hsub : (n - 1).toNat + 1 = n.toNat := by
      have hle : (1 : UInt64) ≤ n := by
        show (1 : Nat) ≤ n.toNat; exact hpos
      rw [UInt64.toNat_sub_of_le n 1 hle]
      change n.toNat - 1 + 1 = n.toNat; omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte, eval, evalHom, tag1Hom, ContHom.const, natLitD]
    rw [← hsub]; rfl

private theorem pD_pi_eq_self_iff (a : D) (b : ContHom Dom Dom) (f : D) :
    pD (piD a b) f = f → ∀ w, pD (b.fn (pD a w)) (appD f (pD a w)) = appD f w := by
  intro hf w
  have h := congrArg (fun d => appD d w) hf
  rw [pD_pi, appD_lamD] at h
  exact h

private theorem eval_sup_eq (env : Env) (ρ : EnvCPO.α) (s p a f : Expr) :
    eval env ρ (.sup s p a f) = supD' (eval env ρ a) (eval env ρ f) := by
  simp only [eval, evalHom, famHom, supD']
  apply congrArg foldD; apply congrArg (RawF.fam .sup _)
  apply ContHom.ext; intro _; rfl

private theorem pD_elimNat_sound (env : Env) (ctx : Ctx) (m b st s : Expr) (ρ : EnvCPO.α)
    (hρ : EnvSat env ctx ρ)
    (ihs : pD natD (eval env ρ s) = eval env ρ s)
    (ihb : pD (eval env ρ (subst m .zero)) (eval env ρ b) = eval env ρ b)
    (hst : ∀ {ρ'}, EnvSat env ((ctx.push .nat).push m) ρ' →
      pD (eval env ρ' (subst (lift m 2 1) (.succ (.var 1)))) (eval env ρ' st) = eval env ρ' st) :
    pD (eval env ρ (subst m s)) (eval env ρ (.elimNat m b st s)) = eval env ρ (.elimNat m b st s) := by
  unfold eval at ihb; rw [eval_subst] at ihb
  unfold eval; rw [eval_subst]
  let stHom := (evalHom st).comp (extRawHom.comp ((extRawHom.comp ContHom.fst).pair ContHom.snd))
  have hstep : ∀ k u, pD natD u = u →
      pD ((evalHom m).fn (deltaInf env, consEnv u ρ)) ((elimNatHom_k (evalHom b) stHom k).fn ((deltaInf env, ρ), u)) =
        (elimNatHom_k (evalHom b) stHom k).fn ((deltaInf env, ρ), u) := by
    intro k; induction k with
    | zero => intro _ _; exact pD_bot_right _
    | succ k ihk =>
      intro u hu
      simp only [elimNatHom_k, elimNatStep]
      cases hu' : unfoldD u with
      | atom t =>
        cases t with
        | zero =>
          have hz : u = zeroD := by rw [← foldD_unfoldD u, hu']; rfl
          rw [hz]; exact ihb
        | _ => exact pD_bot_right _
      | tag1 t v =>
        cases t with
        | succ =>
          have hsu : u = succD v := by rw [← foldD_unfoldD u, hu']; rfl
          rw [hsu, pD_nat_succ] at hu
          have hv : pD natD v = v := by
            have h := congrArg (fun d => RawF.projTag1 (unfoldD d)) hu
            simp [succD, unfold_fold] at h; exact h
          have hrec := ihk v hv
          have hsat : EnvSat env ((ctx.push .nat).push m)
              (consEnv ((elimNatHom_k (evalHom b) stHom k).fn ((deltaInf env, ρ), v)) (consEnv v ρ)) :=
            envSat_cons (envSat_cons hρ hv) hrec
          have ihst := hst hsat
          unfold eval at ihst; rw [eval_subst, eval_lift] at ihst
          have hmt : (evalHom m).fn (deltaInf env, dropAt 1 2 (consEnv (foldD (RawF.tag1 .succ v)) (consEnv ((elimNatHom_k (evalHom b) stHom k).fn ((deltaInf env, ρ), v)) (consEnv v ρ)))) =
              (evalHom m).fn (deltaInf env, consEnv u ρ) := by
            apply congrArg (fun ρ' => (evalHom m).fn (deltaInf env, ρ')); funext i; cases i with
            | zero => exact hsu.symm
            | succ j => simp [dropAt, consEnv]
          simp only [evalHom, tag1Hom, evalVarHom, consEnv] at ihst
          rw [hmt] at ihst; exact ihst
        | _ => exact pD_bot_right _
      | _ => exact pD_bot_right _
  have hch : Dom.Chain (fun k => (elimNatHom_k (evalHom b) stHom k).fn ((deltaInf env, ρ), (evalHom s).fn (deltaInf env, ρ))) :=
    fun k => elimNatHom_k_mono _ _ k _
  have hc := pDHom.cont (fun k => ((evalHom m).fn (deltaInf env, consEnv ((evalHom s).fn (deltaInf env, ρ)) ρ),
    (elimNatHom_k (evalHom b) stHom k).fn ((deltaInf env, ρ), (evalHom s).fn (deltaInf env, ρ))))
    (fun k => ⟨Dom.le_refl _, hch k⟩)
  have hsp : (PairCPO Dom Dom).sup (fun k => ((evalHom m).fn (deltaInf env, consEnv ((evalHom s).fn (deltaInf env, ρ)) ρ),
    (elimNatHom_k (evalHom b) stHom k).fn ((deltaInf env, ρ), (evalHom s).fn (deltaInf env, ρ)))) =
    ((evalHom m).fn (deltaInf env, consEnv ((evalHom s).fn (deltaInf env, ρ)) ρ),
      (evalHom (.elimNat m b st s)).fn (deltaInf env, ρ)) :=
    Prod.ext (OmegaCPO.sup_const (A := Dom) _) rfl
  rw [hsp] at hc
  change pDHom.fn _ = _; rw [hc]
  exact congrArg Dom.sup (funext fun k => hstep k _ ihs)

private theorem pD_elimW_sound (env : Env) (ctx : Ctx) (m st s shape pos : Expr) (ρ : EnvCPO.α)
    (hρ : EnvSat env ctx ρ)
    (ihs : pD (eval env ρ (.w shape pos)) (eval env ρ s) = eval env ρ s)
    (hst : ∀ {ρ'}, EnvSat env (((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
        (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0))))) ρ' →
      pD (eval env ρ' (subst (lift m 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1)))) (eval env ρ' st) =
        eval env ρ' st) :
    pD (eval env ρ (subst m s)) (eval env ρ (.elimW m st s)) = eval env ρ (.elimW m st s) := by
  let stHom := (evalHom st).comp (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
    (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))
  have hstep : ∀ k u, pD (eval env ρ (.w shape pos)) u = u →
      pD ((evalHom m).fn (deltaInf env, consEnv u ρ)) ((elimWHom_k stHom k).fn ((deltaInf env, ρ), u)) =
        (elimWHom_k stHom k).fn ((deltaInf env, ρ), u) := by
    intro k; induction k with
    | zero => intro _ _; exact pD_bot_right _
    | succ k ihk =>
      intro u hu
      simp only [elimWHom_k, elimWStep]
      cases hu' : unfoldD u with
      | fam t a g =>
        cases t with
        | sup =>
          have hsu : u = foldD (.fam .sup a g) := by rw [← foldD_unfoldD u, hu']
          change pD (wD (eval env ρ shape) _) u = u at hu
          rw [pD_eq_pDStep] at hu; simp only [pDStep, wD, unfold_fold, hu'] at hu
          have hunf := congrArg unfoldD hu
          rw [hu'] at hunf; simp only [supD', unfold_fold] at hunf
          injection hunf with _ ha hge0
          change pD (eval env ρ shape) a = a at ha
          have hge : g = ContHom.const Dom (lamD (pDHom.comp ((ContHom.const Dom (eval env ρ (.w shape pos))).pair
              ((appDHom.curryLeft (g.fn botD)).comp (pDHom.curryLeft ((evalHom pos).fn (deltaInf env, consEnv a ρ))))))) := by
            have hge1 : ContHom.const Dom (lamD (pDHom.comp ((ContHom.const Dom (eval env ρ (.w shape pos))).pair
                ((appDHom.curryLeft (g.fn botD)).comp (pDHom.curryLeft ((evalHom pos).fn (deltaInf env, consEnv a ρ))))))) = g := by
              refine Eq.trans ?_ hge0
              apply congrArg (ContHom.const Dom); apply congrArg lamD; apply ContHom.ext; intro w
              change pD (eval env ρ (.w shape pos)) (appD (g.fn botD) (pD ((evalHom pos).fn (deltaInf env, consEnv a ρ)) w)) =
                pD (eval env ρ (.w shape pos)) (appD (g.fn botD) (pD ((evalHom pos).fn (deltaInf env, consEnv (pD (eval env ρ shape) (pD (eval env ρ shape) a)) ρ)) w))
              rw [ha, ha]
            exact hge1.symm
          have hfv : g.fn botD = lamD (pDHom.comp ((ContHom.const Dom (eval env ρ (.w shape pos))).pair
              ((appDHom.curryLeft (g.fn botD)).comp (pDHom.curryLeft ((evalHom pos).fn (deltaInf env, consEnv a ρ)))))) :=
            congrArg (fun (h : ContHom Dom Dom) => h.fn botD) hge
          have hf_sat : pD (eval env (consEnv a ρ) (.pi pos (lift (.w shape pos) 2 0))) (g.fn botD) = g.fn botD := by
            have hpi : eval env (consEnv a ρ) (.pi pos (lift (.w shape pos) 2 0)) =
                piD ((evalHom pos).fn (deltaInf env, consEnv a ρ)) (ContHom.const Dom (eval env ρ (.w shape pos))) := by
              unfold eval; simp only [evalHom, famHom]; apply congrArg foldD
              congr 1; apply ContHom.ext; intro w
              change (evalHom (lift (.w shape pos) 2 0)).fn (deltaInf env, consEnv _ (consEnv a ρ)) = _
              rw [eval_lift]
              exact congrArg (fun ρ' => (evalHom (.w shape pos)).fn (deltaInf env, ρ')) (funext fun i => by simp [dropAt, consEnv])
            rw [hpi, pD_pi]; exact hfv.symm
          have hpos_app : ∀ w, appD (g.fn botD) (pD ((evalHom pos).fn (deltaInf env, consEnv a ρ)) w) = appD (g.fn botD) w ∧
              pD (eval env ρ (.w shape pos)) (appD (g.fn botD) w) = appD (g.fn botD) w := by
            intro w
            have h1 : appD (g.fn botD) w = pD (eval env ρ (.w shape pos)) (appD (g.fn botD) (pD ((evalHom pos).fn (deltaInf env, consEnv a ρ)) w)) := by
              have h := congrArg (fun f => appD f w) hfv
              rw [appD_lamD] at h; exact h
            have h2 : pD (eval env ρ (.w shape pos)) (appD (g.fn botD) w) = appD (g.fn botD) w := by
              rw [h1, pD_idem]
            have h3 : appD (g.fn botD) (pD ((evalHom pos).fn (deltaInf env, consEnv a ρ)) w) = appD (g.fn botD) w := by
              have h := congrArg (fun f => appD f (pD ((evalHom pos).fn (deltaInf env, consEnv a ρ)) w)) hfv
              rw [appD_lamD] at h
              change appD (g.fn botD) (pD _ w) = pD (eval env ρ (.w shape pos)) (appD (g.fn botD) (pD _ (pD _ w))) at h
              rw [pD_idem] at h; exact h.trans h1.symm
            exact ⟨h3, h2⟩
          let ihV := lamD ((elimWHom_k stHom k).comp ((ContHom.const Dom (deltaInf env, ρ)).pair (appDHom.curryLeft (g.fn botD))))
          have hih_sat : pD (eval env (consEnv (g.fn botD) (consEnv a ρ))
              (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0))))) ihV = ihV := by
            change pD (piD _ _) ihV = ihV; rw [pD_pi]
            apply congrArg lamD; apply ContHom.ext; intro w
            have hdom : (evalHom (lift pos 1 0)).fn (deltaInf env, consEnv (g.fn botD) (consEnv a ρ)) =
                (evalHom pos).fn (deltaInf env, consEnv a ρ) := eval_lift1 pos _ _ _
            change pD ((evalHom (subst (lift m 3 1) (.app (.var 1) (.var 0)))).fn (deltaInf env, consEnv (pD _ (pD _ w)) (consEnv (g.fn botD) (consEnv a ρ))))
              (appD ihV (pD _ w)) = _
            rw [hdom, pD_idem, appD_lamD]
            have hcod : (evalHom (subst (lift m 3 1) (.app (.var 1) (.var 0)))).fn
                (deltaInf env, consEnv (pD ((evalHom pos).fn (deltaInf env, consEnv a ρ)) w) (consEnv (g.fn botD) (consEnv a ρ))) =
                (evalHom m).fn (deltaInf env, consEnv (appD (g.fn botD) w) ρ) := by
              rw [eval_subst, eval_lift]
              apply congrArg (fun ρ' => (evalHom m).fn (deltaInf env, ρ')); funext i; cases i with
              | zero =>
                simp only [dropAt, consEnv, evalHom, ContHom.comp, ContHom.pair, evalVarHom]
                exact (hpos_app w).1
              | succ j => simp [dropAt, consEnv]
            rw [hcod]
            change pD _ ((elimWHom_k stHom k).fn ((deltaInf env, ρ), appD (g.fn botD) (pD _ w))) = _
            rw [(hpos_app w).1]
            exact ihk (appD (g.fn botD) w) (hpos_app w).2
          have hsat := envSat_cons (envSat_cons (envSat_cons hρ ha) hf_sat) hih_sat
          have ihst := hst hsat
          unfold eval at ihst; rw [eval_subst, eval_lift] at ihst
          have hmt : (evalHom m).fn (deltaInf env, dropAt 1 3 (consEnv ((evalHom (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))).fn
              (deltaInf env, consEnv ihV (consEnv (g.fn botD) (consEnv a ρ)))) (consEnv ihV (consEnv (g.fn botD) (consEnv a ρ))))) =
              (evalHom m).fn (deltaInf env, consEnv u ρ) := by
            apply congrArg (fun ρ' => (evalHom m).fn (deltaInf env, ρ')); funext i; cases i with
            | zero =>
              simp only [dropAt, consEnv]
              have : (evalHom (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))).fn
                  (deltaInf env, consEnv ihV (consEnv (g.fn botD) (consEnv a ρ))) = supD' a (g.fn botD) :=
                eval_sup_eq env (consEnv ihV (consEnv (g.fn botD) (consEnv a ρ))) _ _ _ _
              rw [this, hsu]; unfold supD'; apply congrArg foldD; congr 1
              have hg' : ContHom.const Dom (g.fn botD) = g := by rw [hfv]; exact hge.symm
              exact hg'
            | succ j => simp [dropAt, consEnv]
          rw [hmt] at ihst; exact ihst
        | _ => exact pD_bot_right _
      | _ => exact pD_bot_right _
  unfold eval; rw [eval_subst]
  have hch : Dom.Chain (fun k => (elimWHom_k stHom k).fn ((deltaInf env, ρ), (evalHom s).fn (deltaInf env, ρ))) :=
    fun k => elimWHom_k_mono _ k _
  have hc := pDHom.cont (fun k => ((evalHom m).fn (deltaInf env, consEnv ((evalHom s).fn (deltaInf env, ρ)) ρ),
    (elimWHom_k stHom k).fn ((deltaInf env, ρ), (evalHom s).fn (deltaInf env, ρ))))
    (fun k => ⟨Dom.le_refl _, hch k⟩)
  have hsp : (PairCPO Dom Dom).sup (fun k => ((evalHom m).fn (deltaInf env, consEnv ((evalHom s).fn (deltaInf env, ρ)) ρ),
    (elimWHom_k stHom k).fn ((deltaInf env, ρ), (evalHom s).fn (deltaInf env, ρ)))) =
    ((evalHom m).fn (deltaInf env, consEnv ((evalHom s).fn (deltaInf env, ρ)) ρ),
      (evalHom (.elimW m st s)).fn (deltaInf env, ρ)) :=
    Prod.ext (OmegaCPO.sup_const (A := Dom) _) rfl
  rw [hsp] at hc
  change pDHom.fn _ = _; rw [hc]
  exact congrArg Dom.sup (funext fun k => hstep k _ ihs)

private theorem pD_elimWf_sound (env : Env) (ctx : Ctx) (l : Level) (m st s shape arity : Expr) (ρ : EnvCPO.α)
    (hρ : EnvSat env ctx ρ)
    (ihs : pD (eval env ρ (.wf l shape arity)) (eval env ρ s) = eval env ρ s)
    (hst : ∀ {ρ'}, EnvSat env (((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
        (.pi (mkFin (lift arity 1 0))
          (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0))))) ρ' →
      pD (eval env ρ' (subst (lift m 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1)))) (eval env ρ' st) =
        eval env ρ' st) :
    pD (eval env ρ (subst m s)) (eval env ρ (.elimWf m st s)) = eval env ρ (.elimWf m st s) := by
  let stHom := (evalHom st).comp (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
    (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))
  have hstep : ∀ k u, pD (eval env ρ (.wf l shape arity)) u = u →
      pD ((evalHom m).fn (deltaInf env, consEnv u ρ)) ((elimWfHom_k stHom k).fn ((deltaInf env, ρ), u)) =
        (elimWfHom_k stHom k).fn ((deltaInf env, ρ), u) := by
    intro k; induction k with
    | zero => intro _ _; exact pD_bot_right _
    | succ k ihk =>
      intro u hu
      simp only [elimWfHom_k, elimWfStep]
      cases hu' : unfoldD u with
      | tri t d a cs =>
        cases t with
        | supf =>
          change pD (wfD l (eval env ρ shape) _) u = u at hu
          rw [pD_eq_pDStep] at hu; simp only [pDStep, wfD, unfold_fold, hu'] at hu
          have hunf := congrArg unfoldD hu
          rw [hu'] at hunf; simp only [supfD, unfold_fold] at hunf
          injection hunf with _ hd ha hcs0
          change pD (eval env ρ shape) a = a at ha
          have hsu : u = supfD a cs := by rw [← foldD_unfoldD u, hu', ← hd]; rfl
          have hcs : pD (vecD l (eval env ρ (.wf l shape arity)) ((evalHom arity).fn (deltaInf env, consEnv a ρ))) cs = cs := by
            change pD (vecD l (eval env ρ (.wf l shape arity)) ((evalHom arity).fn (deltaInf env, consEnv (pD (eval env ρ shape) (pD (eval env ρ shape) a)) ρ))) cs = cs at hcs0
            rw [ha, ha] at hcs0; exact hcs0
          have hcs_sat : pD (eval env (consEnv a ρ) (mkVec l (lift (.wf l shape arity) 1 0) arity)) cs = cs := by
            unfold eval; rw [eval_mkVec, eval_lift1]; exact hcs
          let ihV := lamD ((elimWfHom_k stHom k).comp ((ContHom.const Dom (deltaInf env, ρ)).pair (nthNoLenHom.curryLeft cs)))
          have hih_sat : pD (eval env (consEnv cs (consEnv a ρ))
              (.pi (mkFin (lift arity 1 0))
                (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0))))) ihV = ihV := by
            change pD (piD _ _) ihV = ihV; rw [pD_pi]
            apply congrArg lamD; apply ContHom.ext; intro w
            have hdom : (evalHom (mkFin (lift arity 1 0))).fn (deltaInf env, consEnv cs (consEnv a ρ)) =
                finD ((evalHom arity).fn (deltaInf env, consEnv a ρ)) := by
              rw [eval_mkFin, eval_lift1]
            change pD ((evalHom (subst (lift m 3 1) _)).fn (deltaInf env, consEnv (pD _ (pD _ w)) (consEnv cs (consEnv a ρ))))
              (appD ihV (pD _ w)) = _
            rw [hdom, pD_idem, appD_lamD]
            have hnth : (evalHom (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0))).fn
                (deltaInf env, consEnv (pD (finD ((evalHom arity).fn (deltaInf env, consEnv a ρ))) w) (consEnv cs (consEnv a ρ))) =
                nthNoLen cs w := by
              have hcs_l : pD (vecD l ((evalHom (lift (.wf l shape arity) 3 0)).fn (deltaInf env, consEnv (pD (finD ((evalHom arity).fn (deltaInf env, consEnv a ρ))) w) (consEnv cs (consEnv a ρ))))
                  ((evalHom (lift arity 2 0)).fn (deltaInf env, consEnv (pD (finD ((evalHom arity).fn (deltaInf env, consEnv a ρ))) w) (consEnv cs (consEnv a ρ))))) cs = cs := by
                rw [eval_lift, eval_lift]
                have h1 : dropAt 0 3 (consEnv (pD (finD ((evalHom arity).fn (deltaInf env, consEnv a ρ))) w) (consEnv cs (consEnv a ρ))) = ρ := by
                  funext i; simp [dropAt, consEnv]
                have h2 : dropAt 0 2 (consEnv (pD (finD ((evalHom arity).fn (deltaInf env, consEnv a ρ))) w) (consEnv cs (consEnv a ρ))) = consEnv a ρ := by
                  funext i; cases i <;> simp [dropAt, consEnv]
                rw [h1, h2]; exact hcs
              rw [eval_mkNth_eq_nthNoLen l _ _ _ _ _ _ hcs_l]
              exact nthNoLen_pD_finD l _ _ cs w hcs
            have hcod : (evalHom (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))).fn
                (deltaInf env, consEnv (pD (finD ((evalHom arity).fn (deltaInf env, consEnv a ρ))) w) (consEnv cs (consEnv a ρ))) =
                (evalHom m).fn (deltaInf env, consEnv (nthNoLen cs w) ρ) := by
              rw [eval_subst, eval_lift, hnth]
              congr 2; funext i; cases i with
              | zero => rfl
              | succ j => simp [dropAt, consEnv]
            rw [hcod]
            change pD _ ((elimWfHom_k stHom k).fn ((deltaInf env, ρ), nthNoLen cs (pD (finD ((evalHom arity).fn (deltaInf env, consEnv a ρ))) w))) = _
            rw [nthNoLen_pD_finD l _ _ cs w hcs]
            exact ihk (nthNoLen cs w) (pD_nthNoLen l _ _ cs w hcs)
          have hsat := envSat_cons (envSat_cons (envSat_cons hρ ha) hcs_sat) hih_sat
          have ihst := hst hsat
          unfold eval at ihst; rw [eval_subst, eval_lift] at ihst
          have hmt : (evalHom m).fn (deltaInf env, dropAt 1 3 (consEnv ((evalHom (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))).fn
              (deltaInf env, consEnv ihV (consEnv cs (consEnv a ρ)))) (consEnv ihV (consEnv cs (consEnv a ρ))))) =
              (evalHom m).fn (deltaInf env, consEnv u ρ) := by
            congr 2; funext i; cases i with
            | zero => simp only [dropAt, consEnv, evalHom, triHom, ContHom.bot, ContHom.const, evalVarHom]; exact hsu.symm
            | succ j => simp [dropAt, consEnv]
          rw [hmt] at ihst; exact ihst
        | _ => exact pD_bot_right _
      | _ => exact pD_bot_right _
  unfold eval; rw [eval_subst]
  have hch : Dom.Chain (fun k => (elimWfHom_k stHom k).fn ((deltaInf env, ρ), (evalHom s).fn (deltaInf env, ρ))) :=
    fun k => elimWfHom_k_mono _ k _
  have hc := pDHom.cont (fun k => ((evalHom m).fn (deltaInf env, consEnv ((evalHom s).fn (deltaInf env, ρ)) ρ),
    (elimWfHom_k stHom k).fn ((deltaInf env, ρ), (evalHom s).fn (deltaInf env, ρ))))
    (fun k => ⟨Dom.le_refl _, hch k⟩)
  have hsp : (PairCPO Dom Dom).sup (fun k => ((evalHom m).fn (deltaInf env, consEnv ((evalHom s).fn (deltaInf env, ρ)) ρ),
    (elimWfHom_k stHom k).fn ((deltaInf env, ρ), (evalHom s).fn (deltaInf env, ρ)))) =
    ((evalHom m).fn (deltaInf env, consEnv ((evalHom s).fn (deltaInf env, ρ)) ρ),
      (evalHom (.elimWf m st s)).fn (deltaInf env, ρ)) :=
    Prod.ext (OmegaCPO.sup_const (A := Dom) _) rfl
  rw [hsp] at hc
  change pDHom.fn _ = _; rw [hc]
  exact congrArg Dom.sup (funext fun k => hstep k _ ihs)

/-! Four-way mutual Model Soundness for typed declarative `K0` under `EnvClosed env`:
    - `HasType env ctx e T` → `pD ⟦T⟧ ⟦e⟧ = ⟦e⟧`
    - `DefEqTy env ctx A B` → `pTy ⟦A⟧ = ⟦A⟧ ∧ pTy ⟦B⟧ = ⟦B⟧ ∧ ⟦A⟧ = ⟦B⟧`
    - `DefEq env ctx T a b` → `pD ⟦T⟧ ⟦a⟧ = ⟦a⟧ ∧ pD ⟦T⟧ ⟦b⟧ = ⟦b⟧ ∧ ⟦a⟧ = ⟦b⟧`
    for every `EnvSat env ctx ρ`. -/
mutual

theorem eval_sound_ctxWF {env : Env} (hClosed : EnvClosed env) {ctx : Ctx}
    (h : CtxWF env ctx) : True :=
  match h with
  | .nil => by trivial
  | .cons hwf hty => by
    have _ := eval_sound_ctxWF hClosed hwf
    have _ := eval_sound_hasType hClosed hty (envSat_bot env _)
    trivial
termination_by structural h

theorem eval_sound_hasType {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {e ty : Expr}
    (h : HasType env ctx e ty) {ρ : EnvCPO.α} (hρ : EnvSat env ctx ρ) :
      pD (eval env ρ ty) (eval env ρ e) = eval env ρ e :=
  match h with
  | .var _ hlk => by
    exact hρ _ _ hlk
  | .const _ hget => by
    have hct := (hClosed _ _ hget).1
    unfold eval; rw [eval_closed hct]
    exact pD_deltaInf env hget
  | .sort _ _ => by
    simp only [eval, evalHom, ContHom.const, pD_sort, pTy_sort]
  | @HasType.pi _ _ dom _ _ _ ha hb => by
    have iha := eval_sound_hasType hClosed ha hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at iha
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort]
    change pTy (piD (eval env ρ _) _) = piD (eval env ρ _) _
    rw [pTy_pi, iha]; apply congrArg (piD _); apply ContHom.ext; intro w
    have hv : pD (eval env ρ dom) (pD (eval env ρ dom) w) = pD (eval env ρ dom) w := pD_idem _ _
    have ihb := eval_sound_hasType hClosed hb (envSat_cons hρ hv)
    rw [show eval env _ (.sort _) = sortD _ from rfl, pD_sort] at ihb
    change pTy ((evalHom _).fn (deltaInf env, consEnv (pD (eval env ρ dom) (pD (eval env ρ dom) w)) ρ)) = _
    rw [pD_idem]; exact ihb
  | @HasType.lam _ _ dom body cod _ _ hb => by
    rw [show eval env ρ (.pi dom cod) = piD (eval env ρ dom) _ from rfl, pD_pi]
    apply congrArg lamD; apply ContHom.ext; intro w
    change pD (eval env (consEnv (pD (eval env ρ dom) (pD (eval env ρ dom) w)) ρ) cod) (appD (lamD _) (pD (eval env ρ dom) w)) = _
    rw [pD_idem, appD_lamD]
    have hv : pD (eval env ρ dom) (pD (eval env ρ dom) w) = pD (eval env ρ dom) w := pD_idem _ _
    have ihb := eval_sound_hasType hClosed hb (envSat_cons hρ hv)
    change pD (eval env (consEnv (pD (eval env ρ dom) w) ρ) cod)
      (eval env (consEnv (pD (eval env ρ dom) (pD (eval env ρ dom) w)) ρ) body) = _
    rw [pD_idem]; exact ihb
  | @HasType.app _ _ f a dom cod hf ha => by
    have ihf := eval_sound_hasType hClosed hf hρ
    have iha := eval_sound_hasType hClosed ha hρ
    have hpi := pD_pi_eq_self_iff _ _ _ ihf (eval env ρ a)
    unfold eval; rw [eval_subst]
    change pD (eval env (consEnv (eval env ρ a) ρ) cod) (appD (eval env ρ f) (eval env ρ a)) = _
    have hpi' : pD (eval env (consEnv (pD (eval env ρ dom) (pD (eval env ρ dom) (eval env ρ a))) ρ) cod)
        (appD (eval env ρ f) (pD (eval env ρ dom) (eval env ρ a))) = appD (eval env ρ f) (eval env ρ a) := hpi
    rw [pD_idem, iha] at hpi'; exact hpi'
  | @HasType.sigma _ _ a _ _ _ ha hb => by
    have iha := eval_sound_hasType hClosed ha hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at iha
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort]
    change pTy (sigmaD (eval env ρ _) _) = sigmaD (eval env ρ _) _
    rw [pTy_sigma, iha]; apply congrArg (sigmaD _); apply ContHom.ext; intro w
    have hv : pD (eval env ρ a) (pD (eval env ρ a) w) = pD (eval env ρ a) w := pD_idem _ _
    have ihb := eval_sound_hasType hClosed hb (envSat_cons hρ hv)
    rw [show eval env _ (.sort _) = sortD _ from rfl, pD_sort] at ihb
    change pTy ((evalHom _).fn (deltaInf env, consEnv (pD (eval env ρ a) (pD (eval env ρ a) w)) ρ)) = _
    rw [pD_idem]; exact ihb
  | .pair _ _ ha hb => by
    have iha := eval_sound_hasType hClosed ha hρ
    have ihb := eval_sound_hasType hClosed hb hρ
    unfold eval at ihb; rw [eval_subst] at ihb
    change pD (sigmaD (eval env ρ _) _) (pairD (eval env ρ _) (eval env ρ _)) = _
    rw [pD_sigma, fstD_pairD, sndD_pairD, iha]
    change pairD (eval env ρ _) (pD (eval env (consEnv (pD (eval env ρ _) (eval env ρ _)) ρ) _) (eval env ρ _)) = _
    rw [iha]; exact congrArg (pairD _) ihb
  | .fst hp => by
    have ihp := eval_sound_hasType hClosed hp hρ
    change pD (sigmaD _ _) _ = _ at ihp
    rw [pD_sigma] at ihp
    have h := congrArg fstD ihp; simp only [fstD_pairD] at h; exact h
  | @HasType.snd _ _ p aT bT hp => by
    have ihp := eval_sound_hasType hClosed hp hρ
    change pD (sigmaD (eval env ρ aT) _) (eval env ρ p) = eval env ρ p at ihp
    rw [pD_sigma] at ihp
    have hfst : pD (eval env ρ aT) (fstD (eval env ρ p)) = fstD (eval env ρ p) := by
      have h := congrArg fstD ihp; simp only [fstD_pairD] at h; exact h
    have hsnd := congrArg sndD ihp; simp only [sndD_pairD] at hsnd
    unfold eval; rw [eval_subst]
    change pD (eval env (consEnv (pD (eval env ρ aT) (pD (eval env ρ aT) (fstD (eval env ρ p)))) ρ) bT) (sndD (eval env ρ p)) = sndD (eval env ρ p) at hsnd
    rw [hfst, hfst] at hsnd; exact hsnd
  | .unit _ => by simp only [eval, evalHom, ContHom.const, pD_sort, pTy_unit]
  | .triv _ => by simp only [eval, evalHom, ContHom.const, ContHom.bot, pD_unit]
  | .empty _ => by simp only [eval, evalHom, ContHom.const, pD_sort, pTy_empty]
  | .elimEmpty _ _ => by exact pD_bot_right _
  | .sum ha hb => by
    have iha := eval_sound_hasType hClosed ha hρ
    have ihb := eval_sound_hasType hClosed hb hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at iha ihb
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort]
    change pTy (sumD (eval env ρ _) (eval env ρ _)) = sumD (eval env ρ _) (eval env ρ _); rw [pTy_sum, iha, ihb]
  | .inl _ _ hx => by
    have ihx := eval_sound_hasType hClosed hx hρ
    change pD (sumD (eval env ρ _) (eval env ρ _)) (inlD (eval env ρ _)) = inlD (eval env ρ _)
    rw [pD_sum_inl, ihx]
  | .inr _ _ hy => by
    have ihy := eval_sound_hasType hClosed hy hρ
    change pD (sumD (eval env ρ _) (eval env ρ _)) (inrD (eval env ρ _)) = inrD (eval env ρ _)
    rw [pD_sum_inr, ihy]
  | @HasType.case _ _ m cl cr s lTy rTy _ hs _ hcl hcr => by
    have ihs := eval_sound_hasType hClosed hs hρ
    change pD (sumD (eval env ρ lTy) (eval env ρ rTy)) (eval env ρ s) = eval env ρ s at ihs
    unfold eval; rw [eval_subst]
    simp only [evalHom, caseHom, ContHom.comp, extRawHom]
    cases hu : unfoldD ((evalHom s).fn (deltaInf env, ρ)) with
    | tag1 t v =>
      cases t with
      | inl =>
        have hs' : eval env ρ s = inlD v := by unfold eval; rw [← foldD_unfoldD ((evalHom s).fn (deltaInf env, ρ)), hu]; rfl
        rw [hs', pD_sum_inl] at ihs
        have hv : pD (eval env ρ lTy) v = v := by
          have h := congrArg (fun d => RawF.projTag1 (unfoldD d)) ihs
          simp [inlD, unfold_fold] at h; exact h
        have ihcl := eval_sound_hasType hClosed hcl (envSat_cons hρ hv)
        unfold eval at ihcl; rw [eval_subst, eval_lift] at ihcl
        simp only [evalHom, tag1Hom, evalVarHom, consEnv] at ihcl
        have hmt : (evalHom m).fn (deltaInf env, dropAt 1 1 (consEnv (foldD (RawF.tag1 .inl v)) (consEnv v ρ))) =
            (evalHom m).fn (deltaInf env, consEnv ((evalHom s).fn (deltaInf env, ρ)) ρ) := by
          apply congrArg (fun ρ' => (evalHom m).fn (deltaInf env, ρ')); funext i; cases i with
          | zero => exact hs'.symm
          | succ j => simp [dropAt, consEnv]
        rw [hmt] at ihcl; exact ihcl
      | inr =>
        have hs' : eval env ρ s = inrD v := by unfold eval; rw [← foldD_unfoldD ((evalHom s).fn (deltaInf env, ρ)), hu]; rfl
        rw [hs', pD_sum_inr] at ihs
        have hv : pD (eval env ρ rTy) v = v := by
          have h := congrArg (fun d => RawF.projTag1 (unfoldD d)) ihs
          simp [inrD, unfold_fold] at h; exact h
        have ihcr := eval_sound_hasType hClosed hcr (envSat_cons hρ hv)
        unfold eval at ihcr; rw [eval_subst, eval_lift] at ihcr
        simp only [evalHom, tag1Hom, evalVarHom, consEnv] at ihcr
        have hmt : (evalHom m).fn (deltaInf env, dropAt 1 1 (consEnv (foldD (RawF.tag1 .inr v)) (consEnv v ρ))) =
            (evalHom m).fn (deltaInf env, consEnv ((evalHom s).fn (deltaInf env, ρ)) ρ) := by
          apply congrArg (fun ρ' => (evalHom m).fn (deltaInf env, ρ')); funext i; cases i with
          | zero => exact hs'.symm
          | succ j => simp [dropAt, consEnv]
        rw [hmt] at ihcr; exact ihcr
      | _ => exact pD_bot_right _
    | _ => exact pD_bot_right _
  | .nat _ => by simp only [eval, evalHom, ContHom.const, pD_sort, pTy_nat]
  | .zero _ => by exact pD_nat_zero
  | .natLit _ => by exact pD_natLitD _
  | .succ hn => by
    have ihn := eval_sound_hasType hClosed hn hρ
    change pD natD (eval env ρ _) = eval env ρ _ at ihn
    change pD natD (succD (eval env ρ _)) = succD (eval env ρ _); rw [pD_nat_succ, ihn]
  | @HasType.elimNat _ _ m b st s _ _ hb hst hs => by
    exact pD_elimNat_sound env ctx m b st s ρ hρ
      (eval_sound_hasType hClosed hs hρ)
      (eval_sound_hasType hClosed hb hρ)
      (fun hsat => eval_sound_hasType hClosed hst hsat)
  | .id ht hl hr => by
    have iht := eval_sound_hasType hClosed ht hρ
    have ihl := eval_sound_hasType hClosed hl hρ
    have ihr := eval_sound_hasType hClosed hr hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at iht
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort]
    change pTy (idD (eval env ρ _) (eval env ρ _) (eval env ρ _)) = idD (eval env ρ _) (eval env ρ _) (eval env ρ _)
    rw [pTy_id, iht, ihl, ihr]
  | .refl _ ha => by
    have iha := eval_sound_hasType hClosed ha hρ
    change pD (idD (eval env ρ _) (eval env ρ _) (eval env ρ _)) (reflD (eval env ρ _)) = reflD (eval env ρ _)
    rw [pD_id_refl, meetD_self, meetD_self, iha]
  | @HasType.j _ _ m b eq aTy lhs rhs _ heq _ _ => by
    have iheq := eval_sound_hasType hClosed heq hρ
    change pD (idD (eval env ρ aTy) (eval env ρ lhs) (eval env ρ rhs)) (eval env ρ eq) = eval env ρ eq at iheq
    unfold eval; rw [eval_subst2]
    simp only [evalHom, matchTag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, extRawHom, tag1Hom]
    cases hu : unfoldD ((evalHom eq).fn (deltaInf env, ρ)) with
    | tag1 t z =>
      cases t with
      | refl =>
        simp only [↓reduceIte]
        have heq' : eval env ρ eq = reflD z := by unfold eval; rw [← foldD_unfoldD ((evalHom eq).fn (deltaInf env, ρ)), hu]; rfl
        rw [heq', pD_id_refl] at iheq
        have hz : pD (eval env ρ aTy) (meetD z (meetD (eval env ρ lhs) (eval env ρ rhs))) = z := by
          have h := congrArg (fun d => RawF.projTag1 (unfoldD d)) iheq
          simp [reflD, unfold_fold] at h; exact h
        have hzr : Dom.le z (eval env ρ rhs) := by
          rw [← hz]
          exact Dom.le_trans (pD_defl _ _) (Dom.le_trans (meetD_le_right z _) (meetD_le_right _ _))
        have hmle : Dom.le ((evalHom m).fn (deltaInf env, consEnv (reflD z) (consEnv z ρ)))
            ((evalHom m).fn (deltaInf env, consEnv ((evalHom eq).fn (deltaInf env, ρ)) (consEnv ((evalHom rhs).fn (deltaInf env, ρ)) ρ))) := by
          apply (evalHom m).mono; refine ⟨ConstCPO.le_refl _, fun i => ?_⟩
          cases i with
          | zero => rw [← heq']; exact Dom.le_refl _
          | succ j => cases j with | zero => exact hzr | succ k => exact Dom.le_refl _
        exact pD_le_right hmle _
      | _ => exact pD_bot_right _
    | _ => exact pD_bot_right _
  | .sEq _ _ _ => by simp only [eval, evalHom, ContHom.const, pD_sort, pTy_sEq]
  | .sRefl _ _ => by simp only [eval, evalHom, ContHom.const, ContHom.bot, pD_sEq]
  | .sEmpty _ => by simp only [eval, evalHom, ContHom.const, pD_sort, pTy_sEmpty]
  | .elimSEmpty _ _ => by exact pD_bot_right _
  | .squash ha => by
    have iha := eval_sound_hasType hClosed ha hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at iha
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort]
    change pTy (squashD (eval env ρ _)) = squashD (eval env ρ _); rw [pTy_squash, iha]
  | .mkSquash _ _ => by exact pD_bot_right _
  | .elimSquash _ _ _ => by exact pD_bot_right _
  | .unsquashEmpty _ => by exact pD_bot_right _
  | @HasType.w _ _ shape _ _ _ hs hp => by
    have ihs := eval_sound_hasType hClosed hs hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at ihs
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort]
    change pTy (wD (eval env ρ _) _) = wD (eval env ρ _) _
    rw [pTy_w, ihs]; apply congrArg (wD _); apply ContHom.ext; intro w
    have hv : pD (eval env ρ shape) (pD (eval env ρ shape) w) = pD (eval env ρ shape) w := pD_idem _ _
    have ihp := eval_sound_hasType hClosed hp (envSat_cons hρ hv)
    rw [show eval env _ (.sort _) = sortD _ from rfl, pD_sort] at ihp
    change pTy ((evalHom _).fn (deltaInf env, consEnv (pD (eval env ρ shape) (pD (eval env ρ shape) w)) ρ)) = _
    rw [pD_idem]; exact ihp
  | @HasType.sup _ _ shape pos a f _ _ _ _ ha hf => by
    have iha := eval_sound_hasType hClosed ha hρ
    have ihf := eval_sound_hasType hClosed hf hρ
    rw [eval_sup_eq]
    change pD (wD (eval env ρ shape) _) (supD' (eval env ρ a) (eval env ρ f)) = _
    rw [pD_w_sup, iha]
    apply congrArg (supD' _)
    have hpi : eval env ρ (.pi (subst pos a) (lift (.w shape pos) 1 0)) =
        piD (eval env (consEnv (pD (eval env ρ shape) (eval env ρ a)) ρ) pos) (ContHom.const Dom (eval env ρ (.w shape pos))) := by
      unfold eval; simp only [evalHom, famHom]; apply congrArg foldD
      congr 1
      · rw [eval_subst]
        change (evalHom pos).fn (deltaInf env, consEnv (eval env ρ a) ρ) =
          (evalHom pos).fn (deltaInf env, consEnv (pD (eval env ρ shape) (eval env ρ a)) ρ)
        rw [iha]
      · apply ContHom.ext; intro w
        change (evalHom (lift (.w shape pos) 1 0)).fn (deltaInf env, consEnv _ ρ) = _
        exact eval_lift1 _ _ _ _
    rw [hpi, pD_pi] at ihf
    exact ihf
  | @HasType.elimW _ _ m st s shape pos _ hs _ hst => by
    exact pD_elimW_sound env ctx m st s shape pos ρ hρ
      (eval_sound_hasType hClosed hs hρ)
      (fun hsat => eval_sound_hasType hClosed hst hsat)
  | @HasType.wf _ _ _ shape _ _ hs hn => by
    have ihs := eval_sound_hasType hClosed hs hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at ihs
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort]
    change pTy (wfD _ (eval env ρ _) _) = wfD _ (eval env ρ _) _
    rw [pTy_wf, ihs]; apply congrArg (wfD _ _); apply ContHom.ext; intro w
    have hv : pD (eval env ρ shape) (pD (eval env ρ shape) w) = pD (eval env ρ shape) w := pD_idem _ _
    have ihn := eval_sound_hasType hClosed hn (envSat_cons hρ hv)
    change pD natD ((evalHom _).fn (deltaInf env, consEnv (pD (eval env ρ shape) w) ρ)) = _ at ihn
    change pD natD ((evalHom _).fn (deltaInf env, consEnv (pD (eval env ρ shape) (pD (eval env ρ shape) w)) ρ)) = _
    rw [pD_idem]; exact ihn
  | .supf _ _ _ ha hcs => by
    have iha := eval_sound_hasType hClosed ha hρ
    have ihcs := eval_sound_hasType hClosed hcs hρ
    unfold eval at ihcs; rw [eval_mkVec, eval_subst] at ihcs
    change pD (wfD _ (eval env ρ _) _) (supfD (eval env ρ _) (eval env ρ _)) = _
    rw [pD_wf_supf, iha]
    apply congrArg (supfD _)
    change pD (vecD _ (eval env ρ (.wf _ _ _)) ((evalHom _).fn (deltaInf env, consEnv (pD (eval env ρ _) (eval env ρ _)) ρ))) _ = _
    rw [iha]; exact ihcs
  | @HasType.elimWf _ _ l m st s shape arity _ hs _ hst => by
    exact pD_elimWf_sound env ctx l m st s shape arity ρ hρ
      (eval_sound_hasType hClosed hs hρ)
      (fun hsat => eval_sound_hasType hClosed hst hsat)
  | .conv he hty => by
    have ihe := eval_sound_hasType hClosed he hρ
    have ⟨_, _, heq⟩ := eval_sound_defEqTy hClosed hty hρ
    rw [← heq]; exact ihe
termination_by structural h

theorem eval_sound_defEqTy {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {a b : Expr}
    (h : DefEqTy env ctx a b) {ρ : EnvCPO.α} (hρ : EnvSat env ctx ρ) :
      pTy (eval env ρ a) = eval env ρ a ∧ pTy (eval env ρ b) = eval env ρ b ∧ eval env ρ a = eval env ρ b :=
  match h with
  | .ofSort h1 => by
    have ⟨ha, hb, hab⟩ := eval_sound_defEq hClosed h1 hρ
    simp only [eval, evalHom, ContHom.const, pD_sort] at ha hb
    exact ⟨ha, hb, hab⟩
  | .topSort _ => by
    exact ⟨pTy_sort _, pTy_sort _, rfl⟩
  | @DefEqTy.topPi _ _ _ d1 d2 c1 c2 hd hc1 _ => by
    have ⟨hd1, _, hdeq⟩ := eval_sound_defEq hClosed hd hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at hd1
    have hpeq : eval env ρ (.pi d1 c1) = eval env ρ (.pi d2 c2) := by
      change piD (eval env ρ d1) _ = piD (eval env ρ d2) _
      rw [hdeq]; apply congrArg (piD _); apply ContHom.ext; intro w
      have hv : pD (eval env ρ d1) (pD (eval env ρ d1) w) = pD (eval env ρ d1) w := pD_idem _ _
      have ⟨_, _, hceq⟩ := eval_sound_defEqTy hClosed hc1 (envSat_cons hρ hv)
      change eval env (consEnv (pD (eval env ρ d1) w) ρ) c1 = eval env (consEnv (pD (eval env ρ d2) w) ρ) c2
      rw [← hdeq]; exact hceq
    have hpty1 : pTy (eval env ρ (.pi d1 c1)) = eval env ρ (.pi d1 c1) := by
      change pTy (piD (eval env ρ d1) _) = piD (eval env ρ d1) _
      rw [pTy_pi, hd1]; apply congrArg (piD _); apply ContHom.ext; intro w
      have hv : pD (eval env ρ d1) (pD (eval env ρ d1) w) = pD (eval env ρ d1) w := pD_idem _ _
      have ⟨hc1p, _, _⟩ := eval_sound_defEqTy hClosed hc1 (envSat_cons hρ hv)
      change pTy (eval env (consEnv (pD (eval env ρ d1) (pD (eval env ρ d1) w)) ρ) c1) = _
      rw [pD_idem]; exact hc1p
    exact ⟨hpty1, by rw [← hpeq]; exact hpty1, hpeq⟩
  | .symm h1 => by
    have ⟨ha, hb, hab⟩ := eval_sound_defEqTy hClosed h1 hρ
    exact ⟨hb, ha, hab.symm⟩
  | .trans h1 h2 => by
    have ⟨ha, _, hab⟩ := eval_sound_defEqTy hClosed h1 hρ
    have ⟨_, hc, hbc⟩ := eval_sound_defEqTy hClosed h2 hρ
    exact ⟨ha, hc, hab.trans hbc⟩
termination_by structural h

theorem eval_sound_defEq {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {ty a b : Expr}
    (h : DefEq env ctx ty a b) {ρ : EnvCPO.α} (hρ : EnvSat env ctx ρ) :
      pD (eval env ρ ty) (eval env ρ a) = eval env ρ a ∧
      pD (eval env ρ ty) (eval env ρ b) = eval env ρ b ∧
      eval env ρ a = eval env ρ b :=
  match h with
  | .refl ha => by
    have iha := eval_sound_hasType hClosed ha hρ; exact ⟨iha, iha, rfl⟩
  | .symm h1 => by
    have ⟨ha, hb, hab⟩ := eval_sound_defEq hClosed h1 hρ; exact ⟨hb, ha, hab.symm⟩
  | .trans h1 h2 => by
    have ⟨ha, _, hab⟩ := eval_sound_defEq hClosed h1 hρ
    have ⟨_, hc, hbc⟩ := eval_sound_defEq hClosed h2 hρ
    exact ⟨ha, hc, hab.trans hbc⟩
  | .conv h1 hty => by
    have ⟨ha, hb, hab⟩ := eval_sound_defEq hClosed h1 hρ
    have ⟨_, _, hteq⟩ := eval_sound_defEqTy hClosed hty hρ
    rw [← hteq]; exact ⟨ha, hb, hab⟩
  | @DefEq.delta _ _ id d body _ hget hbody htb => by
    have hct := (hClosed _ _ hget).1
    have hcb := (hClosed _ _ hget).2 _ hbody
    have ihb := eval_sound_hasType hClosed htb (envSat_bot env #[])
    have hcid : eval env ρ (.const id) = eval env ρ body := by
      unfold eval; rw [eval_closed hcb]
      change deltaInf env id = _
      rw [deltaInf_unfold]; simp only [deltaStep, hget, hbody]
      exact ihb
    have h1 : pD (eval env ρ d.ty) (eval env ρ (.const id)) = eval env ρ (.const id) := by
      unfold eval; rw [eval_closed hct]; exact pD_deltaInf env hget
    exact ⟨h1, by rw [← hcid]; exact h1, hcid⟩
  | @DefEq.betaApp _ _ dom body arg cod _ _ hb ha => by
    have iha := eval_sound_hasType hClosed ha hρ
    have ihb := eval_sound_hasType hClosed hb (envSat_cons hρ iha)
    have heq : eval env ρ (.app (.lam dom body) arg) = eval env ρ (subst body arg) := by
      unfold eval; rw [eval_subst]
      change appD (lamD _) (eval env ρ arg) = _
      rw [appD_lamD]
      change (evalHom body).fn (deltaInf env, consEnv (pD (eval env ρ dom) (eval env ρ arg)) ρ) =
        (evalHom body).fn (deltaInf env, consEnv (eval env ρ arg) ρ)
      rw [iha]
    have h2 : pD (eval env ρ (subst cod arg)) (eval env ρ (subst body arg)) = eval env ρ (subst body arg) := by
      unfold eval; rw [eval_subst, eval_subst]; exact ihb
    exact ⟨by rw [heq]; exact h2, h2, heq⟩
  | .betaFst _ _ ha _ => by
    have iha := eval_sound_hasType hClosed ha hρ
    suffices heq : _ = _ from ⟨by rw [heq]; exact iha, iha, heq⟩
    exact fstD_pairD _ _
  | .betaSnd _ _ _ hb => by
    have ihb := eval_sound_hasType hClosed hb hρ
    suffices heq : _ = _ from ⟨by rw [heq]; exact ihb, ihb, heq⟩
    exact sndD_pairD _ _
  | .natLitZero _ => by
    exact ⟨pD_nat_zero, pD_nat_zero, rfl⟩
  | @DefEq.natLitSucc _ _ n hn _ => by
    have h1 : pD natD (eval env ρ (.natLit n)) = eval env ρ (.natLit n) := pD_natLitD n
    suffices heq : _ = _ from ⟨h1, by rw [← heq]; exact h1, heq⟩
    exact eval_natLit_succ hn env ρ
  | .iotaNatZero _ hb _ => by
    have ihb := eval_sound_hasType hClosed hb hρ
    suffices heq : _ = _ from ⟨by rw [heq]; exact ihb, ihb, heq⟩
    exact elimNatHom_zero _ _ _
  | .iotaNatLitZero _ hb _ => by
    have ihb := eval_sound_hasType hClosed hb hρ
    have hty : ∀ m, eval env ρ (subst m (.natLit 0)) = eval env ρ (subst m .zero) :=
      fun m => by unfold eval; rw [eval_subst, eval_subst]; rfl
    rw [hty]
    suffices heq : _ = _ from ⟨by rw [heq]; exact ihb, ihb, heq⟩
    exact elimNatHom_zero _ _ _
  | @DefEq.iotaNatLitSucc _ _ m b st _ n hn _ hb hst => by
    let kE := if n == 1 then Expr.zero else Expr.natLit (n - 1)
    have hns : eval env ρ (.natLit n) = succD (eval env ρ kE) := eval_natLit_succ hn env ρ
    have heq : eval env ρ (.elimNat m b st (.natLit n)) = eval env ρ (subst2 st kE (.elimNat m b st kE)) := by
      unfold eval; rw [eval_subst2]
      change (elimNatHom (X := EvalCtx) _ _).fn ((deltaInf env, ρ), eval env ρ (.natLit n)) = _
      rw [hns, elimNatHom_succ]; rfl
    have h1 := pD_elimNat_sound env ctx m b st (.natLit n) ρ hρ (pD_natLitD n)
      (eval_sound_hasType hClosed hb hρ) (fun hsat => eval_sound_hasType hClosed hst hsat)
    exact ⟨h1, by rw [← heq]; exact h1, heq⟩
  | @DefEq.iotaNatSucc _ _ m b st k _ _ hb hst hk => by
    have heq : eval env ρ (.elimNat m b st (.succ k)) = eval env ρ (subst2 st k (.elimNat m b st k)) := by
      unfold eval; rw [eval_subst2]
      change (elimNatHom (X := EvalCtx) _ _).fn ((deltaInf env, ρ), succD (eval env ρ k)) = _
      rw [elimNatHom_succ]; rfl
    have hsk : pD natD (eval env ρ (.succ k)) = eval env ρ (.succ k) := by
      have ihk := eval_sound_hasType hClosed hk hρ
      change pD natD (eval env ρ k) = eval env ρ k at ihk
      change pD natD (succD (eval env ρ k)) = succD (eval env ρ k); rw [pD_nat_succ, ihk]
    have h1 := pD_elimNat_sound env ctx m b st (.succ k) ρ hρ hsk
      (eval_sound_hasType hClosed hb hρ) (fun hsat => eval_sound_hasType hClosed hst hsat)
    exact ⟨h1, by rw [← heq]; exact h1, heq⟩
  | @DefEq.iotaCaseInl _ _ m cl cr aT bT a _ _ _ _ _ ha _ hcl _ => by
    have iha := eval_sound_hasType hClosed ha hρ
    have ihcl := eval_sound_hasType hClosed hcl (envSat_cons hρ iha)
    have heq : eval env ρ (.case m cl cr (.inl aT bT a)) = eval env ρ (subst cl a) := by
      unfold eval; rw [eval_subst]
      simp [evalHom, caseHom, tag1Hom, unfold_fold, ContHom.comp, extRawHom]
    have h2 : pD (eval env ρ (subst m (.inl aT bT a))) (eval env ρ (subst cl a)) = eval env ρ (subst cl a) := by
      unfold eval at ihcl ⊢; rw [eval_subst, eval_lift] at ihcl; rw [eval_subst, eval_subst]
      have hmt : (evalHom m).fn (deltaInf env, dropAt 1 1 (consEnv (foldD (RawF.tag1 .inl ((evalHom a).fn (deltaInf env, ρ)))) (consEnv ((evalHom a).fn (deltaInf env, ρ)) ρ))) =
          (evalHom m).fn (deltaInf env, consEnv (inlD ((evalHom a).fn (deltaInf env, ρ))) ρ) := by
        apply congrArg (fun ρ' => (evalHom m).fn (deltaInf env, ρ')); funext i; cases i <;> simp [dropAt, consEnv, inlD]
      simp only [evalHom, tag1Hom, evalVarHom, consEnv] at ihcl
      rw [hmt] at ihcl; exact ihcl
    exact ⟨by rw [heq]; exact h2, h2, heq⟩
  | @DefEq.iotaCaseInr _ _ m cl cr aT bT b _ _ _ _ _ hb _ _ hcr => by
    have ihb := eval_sound_hasType hClosed hb hρ
    have ihcr := eval_sound_hasType hClosed hcr (envSat_cons hρ ihb)
    have heq : eval env ρ (.case m cl cr (.inr aT bT b)) = eval env ρ (subst cr b) := by
      unfold eval; rw [eval_subst]
      simp [evalHom, caseHom, tag1Hom, unfold_fold, ContHom.comp, extRawHom]
    have h2 : pD (eval env ρ (subst m (.inr aT bT b))) (eval env ρ (subst cr b)) = eval env ρ (subst cr b) := by
      unfold eval at ihcr ⊢; rw [eval_subst, eval_lift] at ihcr; rw [eval_subst, eval_subst]
      have hmt : (evalHom m).fn (deltaInf env, dropAt 1 1 (consEnv (foldD (RawF.tag1 .inr ((evalHom b).fn (deltaInf env, ρ)))) (consEnv ((evalHom b).fn (deltaInf env, ρ)) ρ))) =
          (evalHom m).fn (deltaInf env, consEnv (inrD ((evalHom b).fn (deltaInf env, ρ))) ρ) := by
        apply congrArg (fun ρ' => (evalHom m).fn (deltaInf env, ρ')); funext i; cases i <;> simp [dropAt, consEnv, inrD]
      simp only [evalHom, tag1Hom, evalVarHom, consEnv] at ihcr
      rw [hmt] at ihcr; exact ihcr
    exact ⟨by rw [heq]; exact h2, h2, heq⟩
  | .iotaJ _ _ _ hb => by
    have ihb := eval_sound_hasType hClosed hb hρ
    suffices heq : _ = _ from ⟨by rw [heq]; exact ihb, ihb, heq⟩
    unfold eval at ihb ⊢; rw [eval_subst2] at ihb
    simp only [evalHom, matchTag1Hom, tag1Hom, unfold_fold, ↓reduceIte, ContHom.comp, ContHom.pair,
      ContHom.fst, ContHom.snd, extRawHom]
    exact ihb
  | .iotaUnsquashEmpty ha => by
    have iha := eval_sound_hasType hClosed ha hρ
    exact ⟨pD_bot_right _, iha, (pD_empty _ _).symm.trans iha⟩
  | @DefEq.iotaW _ _ m st shape pos a f _ _ _ _ _ ha hf _ hst => by
    have iha := eval_sound_hasType hClosed ha hρ
    have ihf := eval_sound_hasType hClosed hf hρ
    have hsup_sat : pD (eval env ρ (.w shape pos)) (eval env ρ (.sup shape pos a f)) = eval env ρ (.sup shape pos a f) := by
      rw [eval_sup_eq]
      change pD (wD (eval env ρ shape) _) (supD' (eval env ρ a) (eval env ρ f)) = _
      rw [pD_w_sup, iha]; apply congrArg (supD' _)
      have hpi : eval env ρ (.pi (subst pos a) (lift (.w shape pos) 1 0)) =
          piD (eval env (consEnv (pD (eval env ρ shape) (eval env ρ a)) ρ) pos) (ContHom.const Dom (eval env ρ (.w shape pos))) := by
        unfold eval; simp only [evalHom, famHom]; apply congrArg foldD
        congr 1
        · rw [eval_subst]
          change (evalHom pos).fn (deltaInf env, consEnv (eval env ρ a) ρ) =
            (evalHom pos).fn (deltaInf env, consEnv (pD (eval env ρ shape) (eval env ρ a)) ρ)
          rw [iha]
        · apply ContHom.ext; intro u
          change (evalHom (lift (.w shape pos) 1 0)).fn (deltaInf env, consEnv _ ρ) = _
          exact eval_lift1 _ _ _ _
      rw [hpi, pD_pi] at ihf; exact ihf
    have h1 := pD_elimW_sound env ctx m st (.sup shape pos a f) shape pos ρ hρ hsup_sat
      (fun hsat => eval_sound_hasType hClosed hst hsat)
    have hdom_f : ∀ w, appD (eval env ρ f) (pD (eval env ρ (subst pos a)) w) = appD (eval env ρ f) w := by
      intro w
      have hpi : eval env ρ (.pi (subst pos a) (lift (.w shape pos) 1 0)) =
          piD (eval env ρ (subst pos a)) (ContHom.const Dom (eval env ρ (.w shape pos))) := by
        unfold eval; simp only [evalHom, famHom]; apply congrArg foldD
        congr 1; apply ContHom.ext; intro u
        change (evalHom (lift (.w shape pos) 1 0)).fn (deltaInf env, consEnv _ ρ) = _
        exact eval_lift1 _ _ _ _
      rw [hpi] at ihf
      have h := pD_pi_eq_self_iff _ _ _ ihf w
      have h' := pD_pi_eq_self_iff _ _ _ ihf (pD (eval env ρ (subst pos a)) w)
      simp only [ContHom.const, pD_idem] at h h'
      exact h'.symm.trans h
    have heq : eval env ρ (.elimW m st (.sup shape pos a f)) =
        eval env ρ (subst3 st a f (.lam (subst pos a) (.elimW (lift m 1 1) (lift st 1 3) (.app (lift f 1 0) (.var 0))))) := by
      unfold eval; rw [eval_subst3]
      let stH := (evalHom st).comp (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
        (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))
      let stHl := (evalHom (lift st 1 3)).comp (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
        (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))
      have hsup : (evalHom (.sup shape pos a f)).fn (deltaInf env, ρ) = supD' (eval env ρ a) (eval env ρ f) :=
        eval_sup_eq env ρ shape pos a f
      change (elimWHom stH).fn ((deltaInf env, ρ), (evalHom (.sup shape pos a f)).fn (deltaInf env, ρ)) = _
      rw [hsup, elimWHom_sup]
      change (evalHom st).fn (deltaInf env, consEnv (lamD _) (consEnv (eval env ρ f) (consEnv (eval env ρ a) ρ))) = _
      apply congrArg (fun ρ' => (evalHom st).fn (deltaInf env, ρ'))
      apply congrArg (fun d => consEnv d _); apply congrArg lamD; apply ContHom.ext; intro w
      have hlift : ∀ u,
          (elimWHom stHl).fn ((deltaInf env, consEnv (pD (eval env ρ (subst pos a)) w) ρ), u) =
          (elimWHom stH).fn ((deltaInf env, ρ), u) := by
        intro u
        suffices hs : ∀ k u,
            (elimWHom_k stHl k).fn ((deltaInf env, consEnv (pD (eval env ρ (subst pos a)) w) ρ), u) =
            (elimWHom_k stH k).fn ((deltaInf env, ρ), u) by
          change Dom.sup _ = Dom.sup _
          exact congrArg Dom.sup (funext fun k => hs k u)
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro u0; simp only [elimWHom_k, elimWStep]
          cases unfoldD u0 with
          | fam t a0 g0 =>
            cases t with
            | sup =>
              have hih : lamD ((elimWHom_k stHl k).comp ((ContHom.const Dom (deltaInf env, consEnv (pD (eval env ρ (subst pos a)) w) ρ)).pair (appDHom.curryLeft (g0.fn botD)))) =
                  lamD ((elimWHom_k stH k).comp ((ContHom.const Dom (deltaInf env, ρ)).pair (appDHom.curryLeft (g0.fn botD)))) := by
                apply congrArg lamD; apply ContHom.ext; intro u1; exact ihk (appD (g0.fn botD) u1)
              change (evalHom (lift st 1 3)).fn (deltaInf env, consEnv (lamD _) (consEnv (g0.fn botD) (consEnv a0 (consEnv (pD (eval env ρ (subst pos a)) w) ρ)))) =
                (evalHom st).fn (deltaInf env, consEnv (lamD _) (consEnv (g0.fn botD) (consEnv a0 ρ)))
              rw [hih, eval_lift]
              apply congrArg (fun ρ' => (evalHom st).fn (deltaInf env, ρ')); funext i
              cases i with
              | zero => rfl
              | succ j => cases j with | zero => rfl | succ j' => cases j' with | zero => rfl | succ j'' =>
                have hlt : ¬ (j'' + 3 < 3) := by omega
                simp [dropAt, consEnv, hlt]
            | _ => rfl
          | _ => rfl
      change (elimWHom stH).fn ((deltaInf env, ρ), appD (eval env ρ f) w) =
        (elimWHom stHl).fn ((deltaInf env, consEnv (pD (eval env ρ (subst pos a)) w) ρ),
          appD ((evalHom (lift f 1 0)).fn (deltaInf env, consEnv (pD (eval env ρ (subst pos a)) w) ρ)) (pD (eval env ρ (subst pos a)) w))
      rw [hlift]
      apply congrArg (fun d => (elimWHom stH).fn ((deltaInf env, ρ), d))
      rw [eval_lift1]
      exact (hdom_f w).symm
    exact ⟨h1, by rw [← heq]; exact h1, heq⟩
  | @DefEq.iotaWf _ _ l m st shape arity a cs _ _ _ _ ha hcs _ hst => by
    have iha := eval_sound_hasType hClosed ha hρ
    have ihcs := eval_sound_hasType hClosed hcs hρ
    unfold eval at ihcs; rw [eval_mkVec, eval_subst] at ihcs
    have hsupf_sat : pD (eval env ρ (.wf l shape arity)) (eval env ρ (.supf l shape arity a cs)) = eval env ρ (.supf l shape arity a cs) := by
      change pD (wfD l (eval env ρ shape) _) (supfD (eval env ρ a) (eval env ρ cs)) = _
      rw [pD_wf_supf, iha]; apply congrArg (supfD _)
      change pD (vecD l (eval env ρ (.wf l shape arity)) ((evalHom arity).fn (deltaInf env, consEnv (pD (eval env ρ shape) (eval env ρ a)) ρ))) _ = _
      rw [iha]; exact ihcs
    have h1 := pD_elimWf_sound env ctx l m st (.supf l shape arity a cs) shape arity ρ hρ hsupf_sat
      (fun hsat => eval_sound_hasType hClosed hst hsat)
    have heq : eval env ρ (.elimWf m st (.supf l shape arity a cs)) =
        eval env ρ (subst3 st a cs (.lam (mkFin (subst arity a))
          (.elimWf (lift m 1 1) (lift st 1 3) (mkNth l (lift (.wf l shape arity) 1 0) (lift (subst arity a) 1 0) (lift cs 1 0) (.var 0))))) := by
      unfold eval; rw [eval_subst3]
      let stH := (evalHom st).comp (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
        (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))
      let stHl := (evalHom (lift st 1 3)).comp (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
        (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))
      change (elimWfHom stH).fn ((deltaInf env, ρ), supfD (eval env ρ a) (eval env ρ cs)) = _
      rw [elimWfHom_supf]
      change (evalHom st).fn (deltaInf env, consEnv (lamD _) (consEnv (eval env ρ cs) (consEnv (eval env ρ a) ρ))) = _
      apply congrArg (fun ρ' => (evalHom st).fn (deltaInf env, ρ'))
      apply congrArg (fun d => consEnv d _); apply congrArg lamD; apply ContHom.ext; intro w
      have hfin : (evalHom (mkFin (subst arity a))).fn (deltaInf env, ρ) = finD ((evalHom arity).fn (deltaInf env, consEnv (eval env ρ a) ρ)) := by
        rw [eval_mkFin, eval_subst]; rfl
      have hlift : ∀ u,
          (elimWfHom stHl).fn ((deltaInf env, consEnv (pD (finD ((evalHom arity).fn (deltaInf env, consEnv (eval env ρ a) ρ))) w) ρ), u) =
          (elimWfHom stH).fn ((deltaInf env, ρ), u) := by
        intro u
        suffices hs : ∀ k u,
            (elimWfHom_k stHl k).fn ((deltaInf env, consEnv (pD (finD ((evalHom arity).fn (deltaInf env, consEnv (eval env ρ a) ρ))) w) ρ), u) =
            (elimWfHom_k stH k).fn ((deltaInf env, ρ), u) by
          change Dom.sup _ = Dom.sup _
          exact congrArg Dom.sup (funext fun k => hs k u)
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro u0; simp only [elimWfHom_k, elimWfStep]
          cases unfoldD u0 with
          | tri t _ a0 cs0 =>
            cases t with
            | supf =>
              have hih : lamD ((elimWfHom_k stHl k).comp ((ContHom.const Dom (deltaInf env, consEnv (pD (finD ((evalHom arity).fn (deltaInf env, consEnv (eval env ρ a) ρ))) w) ρ)).pair (nthNoLenHom.curryLeft cs0))) =
                  lamD ((elimWfHom_k stH k).comp ((ContHom.const Dom (deltaInf env, ρ)).pair (nthNoLenHom.curryLeft cs0))) := by
                apply congrArg lamD; apply ContHom.ext; intro u1; exact ihk (nthNoLen cs0 u1)
              change (evalHom (lift st 1 3)).fn (deltaInf env, consEnv (lamD _) (consEnv cs0 (consEnv a0 (consEnv (pD (finD ((evalHom arity).fn (deltaInf env, consEnv (eval env ρ a) ρ))) w) ρ)))) =
                (evalHom st).fn (deltaInf env, consEnv (lamD _) (consEnv cs0 (consEnv a0 ρ)))
              rw [hih, eval_lift]
              apply congrArg (fun ρ' => (evalHom st).fn (deltaInf env, ρ')); funext i
              cases i with
              | zero => rfl
              | succ j => cases j with | zero => rfl | succ j' => cases j' with | zero => rfl | succ j'' =>
                have hlt : ¬ (j'' + 3 < 3) := by omega
                simp [dropAt, consEnv, hlt]
            | _ => rfl
          | _ => rfl
      change (elimWfHom stH).fn ((deltaInf env, ρ), nthNoLen (eval env ρ cs) w) =
        (elimWfHom stHl).fn ((deltaInf env, consEnv (pD ((evalHom (mkFin (subst arity a))).fn (deltaInf env, ρ)) w) ρ),
          (evalHom (mkNth l (lift (.wf l shape arity) 1 0) (lift (subst arity a) 1 0) (lift cs 1 0) (.var 0))).fn
            (deltaInf env, consEnv (pD ((evalHom (mkFin (subst arity a))).fn (deltaInf env, ρ)) w) ρ))
      rw [hfin, hlift]
      have hcs_l : pD (vecD l ((evalHom (lift (.wf l shape arity) 1 0)).fn (deltaInf env, consEnv (pD (finD ((evalHom arity).fn (deltaInf env, consEnv (eval env ρ a) ρ))) w) ρ))
          ((evalHom (lift (subst arity a) 1 0)).fn (deltaInf env, consEnv (pD (finD ((evalHom arity).fn (deltaInf env, consEnv (eval env ρ a) ρ))) w) ρ)))
          ((evalHom (lift cs 1 0)).fn (deltaInf env, consEnv (pD (finD ((evalHom arity).fn (deltaInf env, consEnv (eval env ρ a) ρ))) w) ρ)) =
          (evalHom (lift cs 1 0)).fn (deltaInf env, consEnv (pD (finD ((evalHom arity).fn (deltaInf env, consEnv (eval env ρ a) ρ))) w) ρ) := by
        rw [eval_lift1, eval_lift1, eval_lift1, eval_subst]; exact ihcs
      rw [eval_mkNth_eq_nthNoLen l _ _ _ _ _ _ hcs_l, eval_lift1]
      apply congrArg (fun d => (elimWfHom stH).fn ((deltaInf env, ρ), d))
      exact (nthNoLen_pD_finD l _ _ (eval env ρ cs) w ihcs).symm
    exact ⟨h1, by rw [← heq]; exact h1, heq⟩
  | .unitEta ha hb => by
    have iha := eval_sound_hasType hClosed ha hρ
    have ihb := eval_sound_hasType hClosed hb hρ
    simp only [eval, evalHom, ContHom.const, pD_unit] at iha ihb
    exact ⟨by simp [eval, evalHom, ContHom.const, pD_unit, iha], by simp [eval, evalHom, ContHom.const, pD_unit, ihb], iha.symm.trans ihb⟩
  | .sEqIrr ha hb => by
    have iha := eval_sound_hasType hClosed ha hρ
    have ihb := eval_sound_hasType hClosed hb hρ
    simp only [eval, evalHom, ContHom.const, pD_sEq] at iha ihb
    exact ⟨by simp [eval, evalHom, ContHom.const, pD_sEq, iha], by simp [eval, evalHom, ContHom.const, pD_sEq, ihb], iha.symm.trans ihb⟩
  | .sEmptyIrr ha hb => by
    have iha := eval_sound_hasType hClosed ha hρ
    have ihb := eval_sound_hasType hClosed hb hρ
    simp only [eval, evalHom, ContHom.const, pD_sEmpty] at iha ihb
    exact ⟨by simp [eval, evalHom, ContHom.const, pD_sEmpty, iha], by simp [eval, evalHom, ContHom.const, pD_sEmpty, ihb], iha.symm.trans ihb⟩
  | .squashIrr ha hb => by
    have iha := eval_sound_hasType hClosed ha hρ
    have ihb := eval_sound_hasType hClosed hb hρ
    simp only [eval, evalHom, tag1Hom] at iha ihb
    rw [show foldD (RawF.tag1 .squash _) = squashD _ from rfl, pD_squash] at iha ihb
    exact ⟨by change pD (squashD _) _ = _; rw [pD_squash]; exact iha,
           by change pD (squashD _) _ = _; rw [pD_squash]; exact ihb,
           iha.symm.trans ihb⟩
  | @DefEq.piEta _ _ f g dom cod _ _ hf hg hbody => by
    have ihf := eval_sound_hasType hClosed hf hρ
    have ihg := eval_sound_hasType hClosed hg hρ
    refine ⟨ihf, ihg, ?_⟩
    rw [← ihf, ← ihg]
    change pD (piD (eval env ρ dom) _) (eval env ρ f) = pD (piD (eval env ρ dom) _) (eval env ρ g)
    rw [pD_pi, pD_pi]; apply congrArg lamD; apply ContHom.ext; intro w
    have hv : pD (eval env ρ dom) (pD (eval env ρ dom) w) = pD (eval env ρ dom) w := pD_idem _ _
    have ⟨_, _, hbeq⟩ := eval_sound_defEq hClosed hbody (envSat_cons hρ hv)
    simp only [eval, evalHom, ContHom.comp, ContHom.pair, evalVarHom, consEnv] at hbeq
    rw [eval_lift1, eval_lift1] at hbeq
    exact congrArg (pD _) hbeq
  | @DefEq.sigmaEta _ _ p q fstTy sndTy _ _ _ _ hp hq hfst hsnd => by
    have ihp := eval_sound_hasType hClosed hp hρ
    have ihq := eval_sound_hasType hClosed hq hρ
    have ⟨_, _, hfsteq⟩ := eval_sound_defEq hClosed hfst hρ
    have ⟨_, _, hsndeq⟩ := eval_sound_defEq hClosed hsnd hρ
    refine ⟨ihp, ihq, ?_⟩
    rw [← ihp, ← ihq]
    change pD (sigmaD (eval env ρ fstTy) _) (eval env ρ p) = pD (sigmaD (eval env ρ fstTy) _) (eval env ρ q)
    rw [pD_sigma, pD_sigma]
    change pairD (pD (eval env ρ fstTy) (eval env ρ (.fst p)))
        (pD ((evalHom sndTy).fn (deltaInf env, consEnv (pD (eval env ρ fstTy) (pD (eval env ρ fstTy) (eval env ρ (.fst p)))) ρ)) (eval env ρ (.snd p))) =
      pairD (pD (eval env ρ fstTy) (eval env ρ (.fst q)))
        (pD ((evalHom sndTy).fn (deltaInf env, consEnv (pD (eval env ρ fstTy) (pD (eval env ρ fstTy) (eval env ρ (.fst q)))) ρ)) (eval env ρ (.snd q)))
    rw [hfsteq, hsndeq]
  | @DefEq.congPi _ _ d1 d2 c1 c2 l1 l2 hd hc _ => by
    have ⟨hd1, _, hdeq⟩ := eval_sound_defEq hClosed hd hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at hd1
    have heq : eval env ρ (.pi d1 c1) = eval env ρ (.pi d2 c2) := by
      change piD (eval env ρ d1) _ = piD (eval env ρ d2) _
      rw [hdeq]; apply congrArg (piD _); apply ContHom.ext; intro w
      have hv : pD (eval env ρ d1) (pD (eval env ρ d1) w) = pD (eval env ρ d1) w := pD_idem _ _
      have ⟨_, _, hceq⟩ := eval_sound_defEq hClosed hc (envSat_cons hρ hv)
      change eval env (consEnv (pD (eval env ρ d1) w) ρ) c1 = eval env (consEnv (pD (eval env ρ d2) w) ρ) c2
      rw [← hdeq]; exact hceq
    have hp1 : pD (eval env ρ (.sort (max l1 l2))) (eval env ρ (.pi d1 c1)) = eval env ρ (.pi d1 c1) := by
      rw [show eval env ρ (.sort (max l1 l2)) = sortD (max l1 l2) from rfl, pD_sort]
      change pTy (piD (eval env ρ d1) _) = piD (eval env ρ d1) _; rw [pTy_pi, hd1]
      apply congrArg (piD _); apply ContHom.ext; intro w
      have hv : pD (eval env ρ d1) (pD (eval env ρ d1) w) = pD (eval env ρ d1) w := pD_idem _ _
      have ⟨hcp1, _, _⟩ := eval_sound_defEq hClosed hc (envSat_cons hρ hv)
      rw [show eval env _ (.sort _) = sortD _ from rfl, pD_sort] at hcp1
      change pTy (eval env (consEnv (pD (eval env ρ d1) (pD (eval env ρ d1) w)) ρ) c1) = _; rw [pD_idem]; exact hcp1
    exact ⟨hp1, by rw [← heq]; exact hp1, heq⟩
  | @DefEq.congSigma _ _ d1 d2 c1 c2 l1 l2 hd hc _ => by
    have ⟨hd1, _, hdeq⟩ := eval_sound_defEq hClosed hd hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at hd1
    have heq : eval env ρ (.sigma d1 c1) = eval env ρ (.sigma d2 c2) := by
      change sigmaD (eval env ρ d1) _ = sigmaD (eval env ρ d2) _
      rw [hdeq]; apply congrArg (sigmaD _); apply ContHom.ext; intro w
      have hv : pD (eval env ρ d1) (pD (eval env ρ d1) w) = pD (eval env ρ d1) w := pD_idem _ _
      have ⟨_, _, hceq⟩ := eval_sound_defEq hClosed hc (envSat_cons hρ hv)
      change eval env (consEnv (pD (eval env ρ d1) w) ρ) c1 = eval env (consEnv (pD (eval env ρ d2) w) ρ) c2
      rw [← hdeq]; exact hceq
    have hp1 : pD (eval env ρ (.sort (max l1 l2))) (eval env ρ (.sigma d1 c1)) = eval env ρ (.sigma d1 c1) := by
      rw [show eval env ρ (.sort (max l1 l2)) = sortD (max l1 l2) from rfl, pD_sort]
      change pTy (sigmaD (eval env ρ d1) _) = sigmaD (eval env ρ d1) _; rw [pTy_sigma, hd1]
      apply congrArg (sigmaD _); apply ContHom.ext; intro w
      have hv : pD (eval env ρ d1) (pD (eval env ρ d1) w) = pD (eval env ρ d1) w := pD_idem _ _
      have ⟨hcp1, _, _⟩ := eval_sound_defEq hClosed hc (envSat_cons hρ hv)
      rw [show eval env _ (.sort _) = sortD _ from rfl, pD_sort] at hcp1
      change pTy (eval env (consEnv (pD (eval env ρ d1) (pD (eval env ρ d1) w)) ρ) c1) = _; rw [pD_idem]; exact hcp1
    exact ⟨hp1, by rw [← heq]; exact hp1, heq⟩
  | @DefEq.congW _ _ d1 d2 c1 c2 l1 l2 hd hc _ => by
    have ⟨hd1, _, hdeq⟩ := eval_sound_defEq hClosed hd hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at hd1
    have heq : eval env ρ (.w d1 c1) = eval env ρ (.w d2 c2) := by
      change wD (eval env ρ d1) _ = wD (eval env ρ d2) _
      rw [hdeq]; apply congrArg (wD _); apply ContHom.ext; intro w
      have hv : pD (eval env ρ d1) (pD (eval env ρ d1) w) = pD (eval env ρ d1) w := pD_idem _ _
      have ⟨_, _, hceq⟩ := eval_sound_defEq hClosed hc (envSat_cons hρ hv)
      change eval env (consEnv (pD (eval env ρ d1) w) ρ) c1 = eval env (consEnv (pD (eval env ρ d2) w) ρ) c2
      rw [← hdeq]; exact hceq
    have hp1 : pD (eval env ρ (.sort (max l1 l2))) (eval env ρ (.w d1 c1)) = eval env ρ (.w d1 c1) := by
      rw [show eval env ρ (.sort (max l1 l2)) = sortD (max l1 l2) from rfl, pD_sort]
      change pTy (wD (eval env ρ d1) _) = wD (eval env ρ d1) _; rw [pTy_w, hd1]
      apply congrArg (wD _); apply ContHom.ext; intro w
      have hv : pD (eval env ρ d1) (pD (eval env ρ d1) w) = pD (eval env ρ d1) w := pD_idem _ _
      have ⟨hcp1, _, _⟩ := eval_sound_defEq hClosed hc (envSat_cons hρ hv)
      rw [show eval env _ (.sort _) = sortD _ from rfl, pD_sort] at hcp1
      change pTy (eval env (consEnv (pD (eval env ρ d1) (pD (eval env ρ d1) w)) ρ) c1) = _; rw [pD_idem]; exact hcp1
    exact ⟨hp1, by rw [← heq]; exact hp1, heq⟩
  | @DefEq.congSum _ _ a1 a2 b1 b2 l1 l2 ha hb => by
    have ⟨ha1, _, haeq⟩ := eval_sound_defEq hClosed ha hρ
    have ⟨hb1, _, hbeq⟩ := eval_sound_defEq hClosed hb hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at ha1 hb1
    have heq : eval env ρ (.sum a1 b1) = eval env ρ (.sum a2 b2) := by
      change sumD (eval env ρ a1) (eval env ρ b1) = sumD (eval env ρ a2) (eval env ρ b2); rw [haeq, hbeq]
    have hp1 : pD (eval env ρ (.sort (max l1 l2))) (eval env ρ (.sum a1 b1)) = eval env ρ (.sum a1 b1) := by
      rw [show eval env ρ (.sort (max l1 l2)) = sortD (max l1 l2) from rfl, pD_sort]
      change pTy (sumD (eval env ρ a1) (eval env ρ b1)) = sumD (eval env ρ a1) (eval env ρ b1); rw [pTy_sum, ha1, hb1]
    exact ⟨hp1, by rw [← heq]; exact hp1, heq⟩
  | @DefEq.congId _ _ t1 t2 l1 l2 r1 r2 lv ht hl hr => by
    have ⟨ht1, _, hteq⟩ := eval_sound_defEq hClosed ht hρ
    have ⟨hl1, _, hleq⟩ := eval_sound_defEq hClosed hl hρ
    have ⟨hr1, _, hreq⟩ := eval_sound_defEq hClosed hr hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at ht1
    have heq : eval env ρ (.id t1 l1 r1) = eval env ρ (.id t2 l2 r2) := by
      change idD (eval env ρ t1) (eval env ρ l1) (eval env ρ r1) = idD (eval env ρ t2) (eval env ρ l2) (eval env ρ r2)
      rw [hteq, hleq, hreq]
    have hp1 : pD (eval env ρ (.sort lv)) (eval env ρ (.id t1 l1 r1)) = eval env ρ (.id t1 l1 r1) := by
      rw [show eval env ρ (.sort lv) = sortD lv from rfl, pD_sort]
      change pTy (idD (eval env ρ t1) (eval env ρ l1) (eval env ρ r1)) = idD (eval env ρ t1) (eval env ρ l1) (eval env ρ r1)
      rw [pTy_id, ht1, hl1, hr1]
    exact ⟨hp1, by rw [← heq]; exact hp1, heq⟩
  | .congSEq _ _ _ => by
    simp [eval, evalHom, ContHom.const, pD_sort, pTy_sEq]
  | @DefEq.congSquash _ _ t1 t2 lv ht => by
    have ⟨ht1, _, hteq⟩ := eval_sound_defEq hClosed ht hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at ht1
    have heq : eval env ρ (.squash t1) = eval env ρ (.squash t2) := congrArg squashD hteq
    have hp1 : pD (eval env ρ (.sort lv)) (eval env ρ (.squash t1)) = eval env ρ (.squash t1) := by
      rw [show eval env ρ (.sort lv) = sortD lv from rfl, pD_sort]
      change pTy (squashD (eval env ρ t1)) = squashD (eval env ρ t1); rw [pTy_squash, ht1]
    exact ⟨hp1, by rw [← heq]; exact hp1, heq⟩
  | @DefEq.congWf _ _ l s1 s2 n1 n2 _ hs hn _ => by
    have ⟨hs1, _, hseq⟩ := eval_sound_defEq hClosed hs hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at hs1
    have heq : eval env ρ (.wf l s1 n1) = eval env ρ (.wf l s2 n2) := by
      change wfD l (eval env ρ s1) _ = wfD l (eval env ρ s2) _
      rw [hseq]; apply congrArg (wfD l _); apply ContHom.ext; intro w
      have hv : pD (eval env ρ s1) (pD (eval env ρ s1) w) = pD (eval env ρ s1) w := pD_idem _ _
      have ⟨_, _, hneq⟩ := eval_sound_defEq hClosed hn (envSat_cons hρ hv)
      change eval env (consEnv (pD (eval env ρ s1) w) ρ) n1 = eval env (consEnv (pD (eval env ρ s2) w) ρ) n2
      rw [← hseq]; exact hneq
    have hp1 : pD (eval env ρ (.sort l)) (eval env ρ (.wf l s1 n1)) = eval env ρ (.wf l s1 n1) := by
      rw [show eval env ρ (.sort l) = sortD l from rfl, pD_sort]
      change pTy (wfD l (eval env ρ s1) _) = wfD l (eval env ρ s1) _; rw [pTy_wf, hs1]
      apply congrArg (wfD l _); apply ContHom.ext; intro w
      have hv : pD (eval env ρ s1) (pD (eval env ρ s1) w) = pD (eval env ρ s1) w := pD_idem _ _
      have ⟨hnp1, _, _⟩ := eval_sound_defEq hClosed hn (envSat_cons hρ hv)
      change pD natD (eval env (consEnv (pD (eval env ρ s1) w) ρ) n1) = _ at hnp1
      change pD natD (eval env (consEnv (pD (eval env ρ s1) (pD (eval env ρ s1) w)) ρ) n1) = _; rw [pD_idem]; exact hnp1
    exact ⟨hp1, by rw [← heq]; exact hp1, heq⟩
  | @DefEq.congApp _ _ f1 f2 a1 a2 dom cod hf ha _ => by
    have ⟨hf1, _, hfeq⟩ := eval_sound_defEq hClosed hf hρ
    have ⟨ha1, _, haeq⟩ := eval_sound_defEq hClosed ha hρ
    have heq : eval env ρ (.app f1 a1) = eval env ρ (.app f2 a2) := by
      change appD (eval env ρ f1) (eval env ρ a1) = appD (eval env ρ f2) (eval env ρ a2); rw [hfeq, haeq]
    have hp1 : pD (eval env ρ (subst cod a1)) (eval env ρ (.app f1 a1)) = eval env ρ (.app f1 a1) := by
      have hpi := pD_pi_eq_self_iff _ _ _ hf1 (eval env ρ a1)
      unfold eval; rw [eval_subst]
      have hpi' : pD (eval env (consEnv (pD (eval env ρ dom) (pD (eval env ρ dom) (eval env ρ a1))) ρ) cod)
          (appD (eval env ρ f1) (pD (eval env ρ dom) (eval env ρ a1))) = appD (eval env ρ f1) (eval env ρ a1) := hpi
      rw [pD_idem, ha1] at hpi'; exact hpi'
    exact ⟨hp1, by rw [← heq]; exact hp1, heq⟩
  | .congFst hp => by
    have ⟨hp1, _, hpeq⟩ := eval_sound_defEq hClosed hp hρ
    change pD (sigmaD _ _) _ = _ at hp1; rw [pD_sigma] at hp1
    have h1 := congrArg fstD hp1; simp only [fstD_pairD] at h1
    suffices heq : _ = _ from ⟨h1, by rw [← heq]; exact h1, heq⟩
    exact congrArg fstD hpeq
  | @DefEq.congSnd _ _ p1 p2 aT bT hp _ => by
    have ⟨hp1, _, hpeq⟩ := eval_sound_defEq hClosed hp hρ
    have heq : eval env ρ (.snd p1) = eval env ρ (.snd p2) := congrArg sndD hpeq
    change pD (sigmaD (eval env ρ aT) _) (eval env ρ p1) = eval env ρ p1 at hp1; rw [pD_sigma] at hp1
    have hfst : pD (eval env ρ aT) (fstD (eval env ρ p1)) = fstD (eval env ρ p1) := by
      have h := congrArg fstD hp1; simp only [fstD_pairD] at h; exact h
    have hsnd := congrArg sndD hp1; simp only [sndD_pairD] at hsnd
    have h1 : pD (eval env ρ (subst bT (.fst p1))) (eval env ρ (.snd p1)) = eval env ρ (.snd p1) := by
      unfold eval; rw [eval_subst]
      change pD (eval env (consEnv (pD (eval env ρ aT) (pD (eval env ρ aT) (fstD (eval env ρ p1)))) ρ) bT) (sndD (eval env ρ p1)) = sndD (eval env ρ p1) at hsnd
      rw [hfst, hfst] at hsnd; exact hsnd
    exact ⟨h1, by rw [← heq]; exact h1, heq⟩
  | @DefEq.congSucc _ _ x y hx => by
    have ⟨hx1, _, hxeq⟩ := eval_sound_defEq hClosed hx hρ
    have h1 : pD natD (succD (eval env ρ x)) = succD (eval env ρ x) := by
      change pD natD (eval env ρ x) = eval env ρ x at hx1
      rw [pD_nat_succ, hx1]
    suffices heq : _ = _ from ⟨h1, by rw [← heq]; exact h1, heq⟩
    exact congrArg succD hxeq
  | .congInl hx h1 _ => by
    have ⟨_, _, hxeq⟩ := eval_sound_defEq hClosed hx hρ
    have hp1 := eval_sound_hasType hClosed h1 hρ
    suffices heq : _ = _ from ⟨hp1, by rw [← heq]; exact hp1, heq⟩
    exact congrArg inlD hxeq
  | .congInr hy h1 _ => by
    have ⟨_, _, hyeq⟩ := eval_sound_defEq hClosed hy hρ
    have hp1 := eval_sound_hasType hClosed h1 hρ
    suffices heq : _ = _ from ⟨hp1, by rw [← heq]; exact hp1, heq⟩
    exact congrArg inrD hyeq
  | .congRefl hx h1 _ => by
    have ⟨_, _, hxeq⟩ := eval_sound_defEq hClosed hx hρ
    have hp1 := eval_sound_hasType hClosed h1 hρ
    suffices heq : _ = _ from ⟨hp1, by rw [← heq]; exact hp1, heq⟩
    exact congrArg reflD hxeq
  | .congSup ha hf h1 _ => by
    have ⟨_, _, haeq⟩ := eval_sound_defEq hClosed ha hρ
    have ⟨_, _, hfeq⟩ := eval_sound_defEq hClosed hf hρ
    have hp1 := eval_sound_hasType hClosed h1 hρ
    suffices heq : _ = _ from ⟨hp1, by rw [← heq]; exact hp1, heq⟩
    rw [eval_sup_eq, eval_sup_eq, haeq, hfeq]
  | .congSupf ha hcs h1 _ => by
    have ⟨_, _, haeq⟩ := eval_sound_defEq hClosed ha hρ
    have ⟨_, _, hcseq⟩ := eval_sound_defEq hClosed hcs hρ
    have hp1 := eval_sound_hasType hClosed h1 hρ
    suffices heq : _ = _ from ⟨hp1, by rw [← heq]; exact hp1, heq⟩
    change supfD (eval env ρ _) (eval env ρ _) = supfD (eval env ρ _) (eval env ρ _); rw [haeq, hcseq]
  | .congElimEmpty _ _ _ => by exact ⟨pD_bot_right _, pD_bot_right _, rfl⟩
  | .congElimSEmpty _ _ _ _ => by exact ⟨pD_bot_right _, pD_bot_right _, rfl⟩
  | .congUnsquashEmpty _ _ => by exact ⟨pD_bot_right _, pD_bot_right _, rfl⟩
  | @DefEq.congCase _ _ m1 cl1 cr1 s1 m2 cl2 cr2 s2 lTy rTy _ _ _ _ _ hs _ hcl hcr h2 => by
    have ⟨hs1, _, hseq⟩ := eval_sound_defEq hClosed hs hρ
    have hp2 := eval_sound_hasType hClosed h2 hρ
    change pD (sumD (eval env ρ lTy) (eval env ρ rTy)) (eval env ρ s1) = eval env ρ s1 at hs1
    have heq : eval env ρ (.case m1 cl1 cr1 s1) = eval env ρ (.case m2 cl2 cr2 s2) := by
      simp only [eval, evalHom, caseHom, ContHom.comp, extRawHom]
      have hs21 : (evalHom s2).fn (deltaInf env, ρ) = (evalHom s1).fn (deltaInf env, ρ) := hseq.symm
      rw [hs21]
      cases hu : unfoldD ((evalHom s1).fn (deltaInf env, ρ)) with
      | tag1 t v =>
        cases t with
        | inl =>
          have hs' : eval env ρ s1 = inlD v := by unfold eval; rw [← foldD_unfoldD ((evalHom s1).fn (deltaInf env, ρ)), hu]; rfl
          rw [hs', pD_sum_inl] at hs1
          have hv : pD (eval env ρ lTy) v = v := by
            have h := congrArg (fun d => RawF.projTag1 (unfoldD d)) hs1; simp [inlD, unfold_fold] at h; exact h
          exact (eval_sound_defEq hClosed hcl (envSat_cons hρ hv)).2.2
        | inr =>
          have hs' : eval env ρ s1 = inrD v := by unfold eval; rw [← foldD_unfoldD ((evalHom s1).fn (deltaInf env, ρ)), hu]; rfl
          rw [hs', pD_sum_inr] at hs1
          have hv : pD (eval env ρ rTy) v = v := by
            have h := congrArg (fun d => RawF.projTag1 (unfoldD d)) hs1; simp [inrD, unfold_fold] at h; exact h
          exact (eval_sound_defEq hClosed hcr (envSat_cons hρ hv)).2.2
        | _ => rfl
      | _ => rfl
    exact ⟨by rw [heq]; exact hp2, hp2, heq⟩
  | @DefEq.congElimNat _ _ m1 b1 st1 s1 m2 b2 st2 s2 _ hs _ hb hst h2 => by
    have ⟨hs1, _, hseq⟩ := eval_sound_defEq hClosed hs hρ
    have ⟨hb1, _, hbeq⟩ := eval_sound_defEq hClosed hb hρ
    have hp2 := eval_sound_hasType hClosed h2 hρ
    let stHom1 := (evalHom st1).comp (extRawHom.comp ((extRawHom.comp ContHom.fst).pair ContHom.snd))
    let stHom2 := (evalHom st2).comp (extRawHom.comp ((extRawHom.comp ContHom.fst).pair ContHom.snd))
    have hstep : ∀ k u, pD natD u = u →
        pD ((evalHom m1).fn (deltaInf env, consEnv u ρ)) ((elimNatHom_k (evalHom b1) stHom1 k).fn ((deltaInf env, ρ), u)) =
          (elimNatHom_k (evalHom b1) stHom1 k).fn ((deltaInf env, ρ), u) ∧
        (elimNatHom_k (evalHom b1) stHom1 k).fn ((deltaInf env, ρ), u) =
          (elimNatHom_k (evalHom b2) stHom2 k).fn ((deltaInf env, ρ), u) := by
      intro k; induction k with
      | zero => intro _ _; exact ⟨pD_bot_right _, rfl⟩
      | succ k ihk =>
        intro u hu
        simp only [elimNatHom_k, elimNatStep]
        cases hu' : unfoldD u with
        | atom t =>
          cases t with
          | zero =>
            have hz : u = zeroD := by rw [← foldD_unfoldD u, hu']; rfl
            unfold eval at hb1; rw [eval_subst] at hb1
            rw [hz]; exact ⟨hb1, hbeq⟩
          | _ => exact ⟨pD_bot_right _, rfl⟩
        | tag1 t v =>
          cases t with
          | succ =>
            have hsu : u = succD v := by rw [← foldD_unfoldD u, hu']; rfl
            rw [hsu, pD_nat_succ] at hu
            have hv : pD (eval env ρ .nat) v = v := by
              have h := congrArg (fun d => RawF.projTag1 (unfoldD d)) hu; simp [succD, unfold_fold] at h; exact h
            have ⟨hrec1, hreceq⟩ := ihk v hv
            have hsat := envSat_cons (envSat_cons hρ hv) hrec1
            have ⟨hstp1, _, hsteq⟩ := eval_sound_defEq hClosed hst hsat
            unfold eval at hstp1; rw [eval_subst, eval_lift] at hstp1
            have hmt : (evalHom m1).fn (deltaInf env, dropAt 1 2 (consEnv (foldD (RawF.tag1 .succ v)) (consEnv ((elimNatHom_k (evalHom b1) stHom1 k).fn ((deltaInf env, ρ), v)) (consEnv v ρ)))) =
                (evalHom m1).fn (deltaInf env, consEnv u ρ) := by
              apply congrArg (fun ρ' => (evalHom m1).fn (deltaInf env, ρ')); funext i; cases i with
              | zero => exact hsu.symm
              | succ j => simp [dropAt, consEnv]
            simp only [evalHom, tag1Hom, evalVarHom, consEnv] at hstp1
            rw [hmt] at hstp1
            change pD _ (eval env (consEnv ((elimNatHom_k (evalHom b1) stHom1 k).fn ((deltaInf env, ρ), v)) (consEnv v ρ)) st1) = _ ∧
              eval env (consEnv ((elimNatHom_k (evalHom b1) stHom1 k).fn ((deltaInf env, ρ), v)) (consEnv v ρ)) st1 =
              eval env (consEnv ((elimNatHom_k (evalHom b2) stHom2 k).fn ((deltaInf env, ρ), v)) (consEnv v ρ)) st2
            rw [← hreceq]
            exact ⟨hstp1, hsteq⟩
          | _ => exact ⟨pD_bot_right _, rfl⟩
        | _ => exact ⟨pD_bot_right _, rfl⟩
    have heq : eval env ρ (.elimNat m1 b1 st1 s1) = eval env ρ (.elimNat m2 b2 st2 s2) := by
      change Dom.sup (fun k => (elimNatHom_k (evalHom b1) stHom1 k).fn ((deltaInf env, ρ), eval env ρ s1)) =
        Dom.sup (fun k => (elimNatHom_k (evalHom b2) stHom2 k).fn ((deltaInf env, ρ), eval env ρ s2))
      rw [← hseq]; exact congrArg Dom.sup (funext fun k => (hstep k _ hs1).2)
    exact ⟨by rw [heq]; exact hp2, hp2, heq⟩
  | @DefEq.congJ _ _ m1 c1 eq1 m2 c2 eq2 aTy lhs rhs _ _ _ _ heq hm hc h2 => by
    have ⟨heq1, _, heqeq⟩ := eval_sound_defEq hClosed heq hρ
    have ⟨_, _, hceq⟩ := eval_sound_defEq hClosed hc hρ
    have hp2 := eval_sound_hasType hClosed h2 hρ
    change pD (idD (eval env ρ aTy) (eval env ρ lhs) (eval env ρ rhs)) (eval env ρ eq1) = eval env ρ eq1 at heq1
    have hjEq : eval env ρ (.j m1 c1 eq1) = eval env ρ (.j m2 c2 eq2) := by
      simp only [eval, evalHom, matchTag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, extRawHom, tag1Hom]
      have hq : (evalHom eq2).fn (deltaInf env, ρ) = (evalHom eq1).fn (deltaInf env, ρ) := heqeq.symm
      rw [hq]
      cases hu : unfoldD ((evalHom eq1).fn (deltaInf env, ρ)) with
      | tag1 t z =>
        cases t with
        | refl =>
          simp only [↓reduceIte]
          have heq' : eval env ρ eq1 = reflD z := by unfold eval; rw [← foldD_unfoldD ((evalHom eq1).fn (deltaInf env, ρ)), hu]; rfl
          rw [heq', pD_id_refl] at heq1
          have hz : pD (eval env ρ aTy) (meetD z (meetD (eval env ρ lhs) (eval env ρ rhs))) = z := by
            have h := congrArg (fun d => RawF.projTag1 (unfoldD d)) heq1; simp [reflD, unfold_fold] at h; exact h
          have hza : pD (eval env ρ aTy) z = z := by rw [← hz, pD_idem]
          have hzl : Dom.le z (eval env ρ lhs) := by
            rw [← hz]; exact Dom.le_trans (pD_defl _ _) (Dom.le_trans (meetD_le_right z _) (meetD_le_left _ _))
          have hrefl_sat : pD (eval env (consEnv z ρ) (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0))) (reflD z) = reflD z := by
            change pD (idD ((evalHom (lift aTy 1 0)).fn (deltaInf env, consEnv z ρ)) ((evalHom (lift lhs 1 0)).fn (deltaInf env, consEnv z ρ)) z) (reflD z) = _
            rw [eval_lift1, eval_lift1, pD_id_refl]
            have hm1 : meetD (eval env ρ lhs) z = z :=
              Dom.le_antisymm (meetD_le_right _ _) (le_meetD hzl (Dom.le_refl z))
            change reflD (pD (eval env ρ aTy) (meetD z (meetD (eval env ρ lhs) z))) = reflD z
            rw [hm1, meetD_self, hza]
          have hsat := envSat_cons (envSat_cons hρ hza) hrefl_sat
          have ⟨_, _, hmeq⟩ := eval_sound_defEq hClosed hm hsat
          change pD (eval env (consEnv (reflD z) (consEnv z ρ)) m1) (eval env ρ c1) =
            pD (eval env (consEnv (reflD z) (consEnv z ρ)) m2) (eval env ρ c2)
          rw [hmeq, hceq]
        | _ => rfl
      | _ => rfl
    exact ⟨by rw [hjEq]; exact hp2, hp2, hjEq⟩
  | @DefEq.congElimW _ _ m1 st1 s1 m2 st2 s2 shape pos _ _ _ _ _ hs _ hst h2 => by
    have ⟨hs1, _, hseq⟩ := eval_sound_defEq hClosed hs hρ
    have hp2 := eval_sound_hasType hClosed h2 hρ
    let stHom1 := (evalHom st1).comp (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
      (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))
    let stHom2 := (evalHom st2).comp (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
      (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))
    have hstep : ∀ k u, pD (eval env ρ (.w shape pos)) u = u →
        pD ((evalHom m1).fn (deltaInf env, consEnv u ρ)) ((elimWHom_k stHom1 k).fn ((deltaInf env, ρ), u)) =
          (elimWHom_k stHom1 k).fn ((deltaInf env, ρ), u) ∧
        (elimWHom_k stHom1 k).fn ((deltaInf env, ρ), u) =
          (elimWHom_k stHom2 k).fn ((deltaInf env, ρ), u) := by
      intro k; induction k with
      | zero => intro _ _; exact ⟨pD_bot_right _, rfl⟩
      | succ k ihk =>
        intro u hu
        simp only [elimWHom_k, elimWStep]
        cases hu' : unfoldD u with
        | fam t a g =>
          cases t with
          | sup =>
            have hsu : u = foldD (.fam .sup a g) := by rw [← foldD_unfoldD u, hu']
            change pD (wD (eval env ρ shape) _) u = u at hu
            rw [pD_eq_pDStep] at hu; simp only [pDStep, wD, unfold_fold, hu'] at hu
            have hunf := congrArg unfoldD hu
            rw [hu'] at hunf; simp only [supD', unfold_fold] at hunf
            injection hunf with _ ha hge0
            change pD (eval env ρ shape) a = a at ha
            have hge : g = ContHom.const Dom (lamD (pDHom.comp ((ContHom.const Dom (eval env ρ (.w shape pos))).pair
                ((appDHom.curryLeft (g.fn botD)).comp (pDHom.curryLeft ((evalHom pos).fn (deltaInf env, consEnv a ρ))))))) := by
              have hge1 : ContHom.const Dom (lamD (pDHom.comp ((ContHom.const Dom (eval env ρ (.w shape pos))).pair
                  ((appDHom.curryLeft (g.fn botD)).comp (pDHom.curryLeft ((evalHom pos).fn (deltaInf env, consEnv a ρ))))))) = g := by
                refine Eq.trans ?_ hge0
                apply congrArg (ContHom.const Dom); apply congrArg lamD; apply ContHom.ext; intro w
                change pD (eval env ρ (.w shape pos)) (appD (g.fn botD) (pD ((evalHom pos).fn (deltaInf env, consEnv a ρ)) w)) =
                  pD (eval env ρ (.w shape pos)) (appD (g.fn botD) (pD ((evalHom pos).fn (deltaInf env, consEnv (pD (eval env ρ shape) (pD (eval env ρ shape) a)) ρ)) w))
                rw [ha, ha]
              exact hge1.symm
            have hfv : g.fn botD = lamD (pDHom.comp ((ContHom.const Dom (eval env ρ (.w shape pos))).pair
                ((appDHom.curryLeft (g.fn botD)).comp (pDHom.curryLeft ((evalHom pos).fn (deltaInf env, consEnv a ρ)))))) :=
              congrArg (fun (h : ContHom Dom Dom) => h.fn botD) hge
            have hf_sat : pD (eval env (consEnv a ρ) (.pi pos (lift (.w shape pos) 2 0))) (g.fn botD) = g.fn botD := by
              have hpi : eval env (consEnv a ρ) (.pi pos (lift (.w shape pos) 2 0)) =
                  piD ((evalHom pos).fn (deltaInf env, consEnv a ρ)) (ContHom.const Dom (eval env ρ (.w shape pos))) := by
                unfold eval; simp only [evalHom, famHom]; apply congrArg foldD
                congr 1; apply ContHom.ext; intro w
                change (evalHom (lift (.w shape pos) 2 0)).fn (deltaInf env, consEnv _ (consEnv a ρ)) = _
                rw [eval_lift]
                exact congrArg (fun ρ' => (evalHom (.w shape pos)).fn (deltaInf env, ρ')) (funext fun i => by simp [dropAt, consEnv])
              rw [hpi, pD_pi]; exact hfv.symm
            have hpos_app : ∀ w, appD (g.fn botD) (pD ((evalHom pos).fn (deltaInf env, consEnv a ρ)) w) = appD (g.fn botD) w ∧
                pD (eval env ρ (.w shape pos)) (appD (g.fn botD) w) = appD (g.fn botD) w := by
              intro w
              have h1 : appD (g.fn botD) w = pD (eval env ρ (.w shape pos)) (appD (g.fn botD) (pD ((evalHom pos).fn (deltaInf env, consEnv a ρ)) w)) := by
                have h := congrArg (fun f => appD f w) hfv
                rw [appD_lamD] at h; exact h
              have h2 : pD (eval env ρ (.w shape pos)) (appD (g.fn botD) w) = appD (g.fn botD) w := by rw [h1, pD_idem]
              have h3 : appD (g.fn botD) (pD ((evalHom pos).fn (deltaInf env, consEnv a ρ)) w) = appD (g.fn botD) w := by
                have h := congrArg (fun f => appD f (pD ((evalHom pos).fn (deltaInf env, consEnv a ρ)) w)) hfv
                rw [appD_lamD] at h
                change appD (g.fn botD) (pD _ w) = pD (eval env ρ (.w shape pos)) (appD (g.fn botD) (pD _ (pD _ w))) at h
                rw [pD_idem] at h; exact h.trans h1.symm
              exact ⟨h3, h2⟩
            let ihV1 := lamD ((elimWHom_k stHom1 k).comp ((ContHom.const Dom (deltaInf env, ρ)).pair (appDHom.curryLeft (g.fn botD))))
            let ihV2 := lamD ((elimWHom_k stHom2 k).comp ((ContHom.const Dom (deltaInf env, ρ)).pair (appDHom.curryLeft (g.fn botD))))
            have hihEq : ihV1 = ihV2 := by
              apply congrArg lamD; apply ContHom.ext; intro w
              exact (ihk (appD (g.fn botD) w) (hpos_app w).2).2
            have hih_sat : pD (eval env (consEnv (g.fn botD) (consEnv a ρ))
                (.pi (lift pos 1 0) (subst (lift m1 3 1) (.app (.var 1) (.var 0))))) ihV1 = ihV1 := by
              change pD (piD _ _) ihV1 = ihV1; rw [pD_pi]
              apply congrArg lamD; apply ContHom.ext; intro w
              have hdom : (evalHom (lift pos 1 0)).fn (deltaInf env, consEnv (g.fn botD) (consEnv a ρ)) =
                  (evalHom pos).fn (deltaInf env, consEnv a ρ) := eval_lift1 pos _ _ _
              change pD ((evalHom (subst (lift m1 3 1) (.app (.var 1) (.var 0)))).fn (deltaInf env, consEnv (pD _ (pD _ w)) (consEnv (g.fn botD) (consEnv a ρ))))
                (appD ihV1 (pD _ w)) = _
              rw [hdom, pD_idem, appD_lamD]
              have hcod : (evalHom (subst (lift m1 3 1) (.app (.var 1) (.var 0)))).fn
                  (deltaInf env, consEnv (pD ((evalHom pos).fn (deltaInf env, consEnv a ρ)) w) (consEnv (g.fn botD) (consEnv a ρ))) =
                  (evalHom m1).fn (deltaInf env, consEnv (appD (g.fn botD) w) ρ) := by
                rw [eval_subst, eval_lift]
                apply congrArg (fun ρ' => (evalHom m1).fn (deltaInf env, ρ')); funext i; cases i with
                | zero => simp only [dropAt, consEnv, evalHom, ContHom.comp, ContHom.pair, evalVarHom]; exact (hpos_app w).1
                | succ j => simp [dropAt, consEnv]
              rw [hcod]
              change pD _ ((elimWHom_k stHom1 k).fn ((deltaInf env, ρ), appD (g.fn botD) (pD _ w))) = _
              rw [(hpos_app w).1]
              exact (ihk (appD (g.fn botD) w) (hpos_app w).2).1
            have hsat := envSat_cons (envSat_cons (envSat_cons hρ ha) hf_sat) hih_sat
            have ⟨hstp1, _, hsteq⟩ := eval_sound_defEq hClosed hst hsat
            unfold eval at hstp1; rw [eval_subst, eval_lift] at hstp1
            have hmt : (evalHom m1).fn (deltaInf env, dropAt 1 3 (consEnv ((evalHom (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))).fn
                (deltaInf env, consEnv ihV1 (consEnv (g.fn botD) (consEnv a ρ)))) (consEnv ihV1 (consEnv (g.fn botD) (consEnv a ρ))))) =
                (evalHom m1).fn (deltaInf env, consEnv u ρ) := by
              apply congrArg (fun ρ' => (evalHom m1).fn (deltaInf env, ρ')); funext i; cases i with
              | zero =>
                simp only [dropAt, consEnv]
                have : (evalHom (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))).fn
                    (deltaInf env, consEnv ihV1 (consEnv (g.fn botD) (consEnv a ρ))) = supD' a (g.fn botD) :=
                  eval_sup_eq env (consEnv ihV1 (consEnv (g.fn botD) (consEnv a ρ))) _ _ _ _
                rw [this, hsu]; unfold supD'; apply congrArg foldD; congr 1
                have hg' : ContHom.const Dom (g.fn botD) = g := by rw [hfv]; exact hge.symm
                exact hg'
              | succ j => simp [dropAt, consEnv]
            rw [hmt] at hstp1
            change pD _ (eval env (consEnv ihV1 (consEnv (g.fn botD) (consEnv a ρ))) st1) = _ ∧
              eval env (consEnv ihV1 (consEnv (g.fn botD) (consEnv a ρ))) st1 =
              eval env (consEnv ihV2 (consEnv (g.fn botD) (consEnv a ρ))) st2
            rw [← hihEq]
            exact ⟨hstp1, hsteq⟩
          | _ => exact ⟨pD_bot_right _, rfl⟩
        | _ => exact ⟨pD_bot_right _, rfl⟩
    have heq : eval env ρ (.elimW m1 st1 s1) = eval env ρ (.elimW m2 st2 s2) := by
      change Dom.sup (fun k => (elimWHom_k stHom1 k).fn ((deltaInf env, ρ), eval env ρ s1)) =
        Dom.sup (fun k => (elimWHom_k stHom2 k).fn ((deltaInf env, ρ), eval env ρ s2))
      rw [← hseq]; exact congrArg Dom.sup (funext fun k => (hstep k _ hs1).2)
    exact ⟨by rw [heq]; exact hp2, hp2, heq⟩
  | @DefEq.congElimWf _ _ l m1 st1 s1 m2 st2 s2 shape arity _ _ _ _ hs _ hst h2 => by
    have ⟨hs1, _, hseq⟩ := eval_sound_defEq hClosed hs hρ
    have hp2 := eval_sound_hasType hClosed h2 hρ
    let stHom1 := (evalHom st1).comp (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
      (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))
    let stHom2 := (evalHom st2).comp (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
      (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))
    have hstep : ∀ k u, pD (eval env ρ (.wf l shape arity)) u = u →
        pD ((evalHom m1).fn (deltaInf env, consEnv u ρ)) ((elimWfHom_k stHom1 k).fn ((deltaInf env, ρ), u)) =
          (elimWfHom_k stHom1 k).fn ((deltaInf env, ρ), u) ∧
        (elimWfHom_k stHom1 k).fn ((deltaInf env, ρ), u) =
          (elimWfHom_k stHom2 k).fn ((deltaInf env, ρ), u) := by
      intro k; induction k with
      | zero => intro _ _; exact ⟨pD_bot_right _, rfl⟩
      | succ k ihk =>
        intro u hu
        simp only [elimWfHom_k, elimWfStep]
        cases hu' : unfoldD u with
        | tri t d a cs =>
          cases t with
          | supf =>
            change pD (wfD l (eval env ρ shape) _) u = u at hu
            rw [pD_eq_pDStep] at hu; simp only [pDStep, wfD, unfold_fold, hu'] at hu
            have hunf := congrArg unfoldD hu
            rw [hu'] at hunf; simp only [supfD, unfold_fold] at hunf
            injection hunf with _ hd ha hcs0
            change pD (eval env ρ shape) a = a at ha
            have hsu : u = supfD a cs := by rw [← foldD_unfoldD u, hu', ← hd]; rfl
            have hcs : pD (vecD l (eval env ρ (.wf l shape arity)) ((evalHom arity).fn (deltaInf env, consEnv a ρ))) cs = cs := by
              change pD (vecD l (eval env ρ (.wf l shape arity)) ((evalHom arity).fn (deltaInf env, consEnv (pD (eval env ρ shape) (pD (eval env ρ shape) a)) ρ))) cs = cs at hcs0
              rw [ha, ha] at hcs0; exact hcs0
            have hcs_sat : pD (eval env (consEnv a ρ) (mkVec l (lift (.wf l shape arity) 1 0) arity)) cs = cs := by
              unfold eval; rw [eval_mkVec, eval_lift1]; exact hcs
            let ihV1 := lamD ((elimWfHom_k stHom1 k).comp ((ContHom.const Dom (deltaInf env, ρ)).pair (nthNoLenHom.curryLeft cs)))
            let ihV2 := lamD ((elimWfHom_k stHom2 k).comp ((ContHom.const Dom (deltaInf env, ρ)).pair (nthNoLenHom.curryLeft cs)))
            have hihEq : ihV1 = ihV2 := by
              apply congrArg lamD; apply ContHom.ext; intro w
              exact (ihk (nthNoLen cs w) (pD_nthNoLen l _ _ cs w hcs)).2
            have hih_sat : pD (eval env (consEnv cs (consEnv a ρ))
                (.pi (mkFin (lift arity 1 0))
                  (subst (lift m1 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0))))) ihV1 = ihV1 := by
              change pD (piD _ _) ihV1 = ihV1; rw [pD_pi]
              apply congrArg lamD; apply ContHom.ext; intro w
              have hdom : (evalHom (mkFin (lift arity 1 0))).fn (deltaInf env, consEnv cs (consEnv a ρ)) =
                  finD ((evalHom arity).fn (deltaInf env, consEnv a ρ)) := by rw [eval_mkFin, eval_lift1]
              change pD ((evalHom (subst (lift m1 3 1) _)).fn (deltaInf env, consEnv (pD _ (pD _ w)) (consEnv cs (consEnv a ρ))))
                (appD ihV1 (pD _ w)) = _
              rw [hdom, pD_idem, appD_lamD]
              have hnth : (evalHom (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0))).fn
                  (deltaInf env, consEnv (pD (finD ((evalHom arity).fn (deltaInf env, consEnv a ρ))) w) (consEnv cs (consEnv a ρ))) =
                  nthNoLen cs w := by
                have hcs_l : pD (vecD l ((evalHom (lift (.wf l shape arity) 3 0)).fn (deltaInf env, consEnv (pD (finD ((evalHom arity).fn (deltaInf env, consEnv a ρ))) w) (consEnv cs (consEnv a ρ))))
                    ((evalHom (lift arity 2 0)).fn (deltaInf env, consEnv (pD (finD ((evalHom arity).fn (deltaInf env, consEnv a ρ))) w) (consEnv cs (consEnv a ρ))))) cs = cs := by
                  rw [eval_lift, eval_lift]
                  have h1 : dropAt 0 3 (consEnv (pD (finD ((evalHom arity).fn (deltaInf env, consEnv a ρ))) w) (consEnv cs (consEnv a ρ))) = ρ := by
                    funext i; simp [dropAt, consEnv]
                  have h2 : dropAt 0 2 (consEnv (pD (finD ((evalHom arity).fn (deltaInf env, consEnv a ρ))) w) (consEnv cs (consEnv a ρ))) = consEnv a ρ := by
                    funext i; cases i <;> simp [dropAt, consEnv]
                  rw [h1, h2]; exact hcs
                rw [eval_mkNth_eq_nthNoLen l _ _ _ _ _ _ hcs_l]
                exact nthNoLen_pD_finD l _ _ cs w hcs
              have hcod : (evalHom (subst (lift m1 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))).fn
                  (deltaInf env, consEnv (pD (finD ((evalHom arity).fn (deltaInf env, consEnv a ρ))) w) (consEnv cs (consEnv a ρ))) =
                  (evalHom m1).fn (deltaInf env, consEnv (nthNoLen cs w) ρ) := by
                rw [eval_subst, eval_lift, hnth]
                congr 2; funext i; cases i with | zero => rfl | succ j => simp [dropAt, consEnv]
              rw [hcod]
              change pD _ ((elimWfHom_k stHom1 k).fn ((deltaInf env, ρ), nthNoLen cs (pD (finD ((evalHom arity).fn (deltaInf env, consEnv a ρ))) w))) = _
              rw [nthNoLen_pD_finD l _ _ cs w hcs]
              exact (ihk (nthNoLen cs w) (pD_nthNoLen l _ _ cs w hcs)).1
            have hsat := envSat_cons (envSat_cons (envSat_cons hρ ha) hcs_sat) hih_sat
            have ⟨hstp1, _, hsteq⟩ := eval_sound_defEq hClosed hst hsat
            unfold eval at hstp1; rw [eval_subst, eval_lift] at hstp1
            have hmt : (evalHom m1).fn (deltaInf env, dropAt 1 3 (consEnv ((evalHom (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))).fn
                (deltaInf env, consEnv ihV1 (consEnv cs (consEnv a ρ)))) (consEnv ihV1 (consEnv cs (consEnv a ρ))))) =
                (evalHom m1).fn (deltaInf env, consEnv u ρ) := by
              congr 2; funext i; cases i with
              | zero => simp only [dropAt, consEnv, evalHom, triHom, ContHom.bot, ContHom.const, evalVarHom]; exact hsu.symm
              | succ j => simp [dropAt, consEnv]
            rw [hmt] at hstp1
            change pD _ (eval env (consEnv ihV1 (consEnv cs (consEnv a ρ))) st1) = _ ∧
              eval env (consEnv ihV1 (consEnv cs (consEnv a ρ))) st1 =
              eval env (consEnv ihV2 (consEnv cs (consEnv a ρ))) st2
            rw [← hihEq]
            exact ⟨hstp1, hsteq⟩
          | _ => exact ⟨pD_bot_right _, rfl⟩
        | _ => exact ⟨pD_bot_right _, rfl⟩
    have heq : eval env ρ (.elimWf m1 st1 s1) = eval env ρ (.elimWf m2 st2 s2) := by
      change Dom.sup (fun k => (elimWfHom_k stHom1 k).fn ((deltaInf env, ρ), eval env ρ s1)) =
        Dom.sup (fun k => (elimWfHom_k stHom2 k).fn ((deltaInf env, ρ), eval env ρ s2))
      rw [← hseq]; exact congrArg Dom.sup (funext fun k => (hstep k _ hs1).2)
    exact ⟨by rw [heq]; exact hp2, hp2, heq⟩
termination_by structural h

end

-- ---- Immediate Model-Theoretic Corollaries (Level Injectivities, Disjointness, Non-Vacuity) ----

/-- Soundness of typed type-conversion in the domain model (at `ρ = botEnv`, valid for ANY `ctx`). -/
theorem defEqTy_eval_eq {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {a b : Expr}
    (h : DefEqTy env ctx a b) : eval env botEnv a = eval env botEnv b :=
  (eval_sound_defEqTy hClosed h (envSat_bot env ctx)).2.2

/-- Universe-level injectivity for `Sort` under full typed `DefEqTy` (with `η`, `δ`, irrelevance). -/
theorem defEqTy_sort_inj {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {l1 l2 : Level}
    (h : DefEqTy env ctx (.sort l1) (.sort l2)) : l1 = l2 := by
  have heq := congrArg unfoldD (defEqTy_eval_eq hClosed h)
  simp only [eval, evalHom, ContHom.const, sortD, unfold_fold] at heq
  injection heq with hatom; injection hatom

/-- Universe-level injectivity for `Empty` under full typed `DefEqTy`. -/
theorem defEqTy_empty_inj {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {l1 l2 : Level}
    (h : DefEqTy env ctx (.empty l1) (.empty l2)) : l1 = l2 := by
  have heq := congrArg unfoldD (defEqTy_eval_eq hClosed h)
  simp only [eval, evalHom, ContHom.const, emptyD, unfold_fold] at heq
  injection heq with hatom; injection hatom

/-- Universe-level injectivity for `SEmpty` under full typed `DefEqTy`. -/
theorem defEqTy_sEmpty_inj {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {l1 l2 : Level}
    (h : DefEqTy env ctx (.sEmpty l1) (.sEmpty l2)) : l1 = l2 := by
  have heq := congrArg unfoldD (defEqTy_eval_eq hClosed h)
  simp only [eval, evalHom, ContHom.const, sEmptyD, unfold_fold] at heq
  injection heq with hatom; injection hatom

/-- Universe-level injectivity for `Unit` under full typed `DefEqTy`. -/
theorem defEqTy_unit_inj {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {l1 l2 : Level}
    (h : DefEqTy env ctx (.unit l1) (.unit l2)) : l1 = l2 := by
  have heq := congrArg unfoldD (defEqTy_eval_eq hClosed h)
  simp only [eval, evalHom, ContHom.const, unitD, unfold_fold] at heq
  injection heq with hatom; injection hatom

/-- Level component of `Wf` injectivity under full typed `DefEqTy`. -/
theorem defEqTy_wf_level_inj {env : Env} (hClosed : EnvClosed env) {ctx : Ctx}
    {l1 l2 : Level} {s1 n1 s2 n2 : Expr}
    (h : DefEqTy env ctx (.wf l1 s1 n1) (.wf l2 s2 n2)) : l1 = l2 := by
  have heq := congrArg unfoldD (defEqTy_eval_eq hClosed h)
  simp only [eval, evalHom, famHom, unfold_fold] at heq
  injection heq with htag _; injection htag

/-- Non-vacuity / consistency of typed declarative `K0`: `Sort 0 ≢ Sort 1` in the empty environment. -/
theorem not_defEqTy_sort0_sort1 : ¬ DefEqTy {} #[] (.sort 0) (.sort 1) := by
  intro h
  have hClosed : EnvClosed {} := fun id d hget => by
    simp [Env.get] at hget
  have h01 : (0 : Level) = 1 := defEqTy_sort_inj hClosed h
  exact absurd h01 (by decide)

/-- Closed-term consistency: no closed term has type `Empty l` in the empty environment?
    (And even stronger, `0 ≢ 1 : Nat` in the empty environment!) -/
theorem not_defEq_zero_succ_zero : ¬ DefEq {} #[] .nat .zero (.succ .zero) := by
  intro h
  have hClosed : EnvClosed {} := fun id d hget => by
    simp [Env.get] at hget
  have heq := congrArg unfoldD (eval_sound_defEq hClosed h (envSat_bot {} #[])).2.2
  simp [eval, evalHom, ContHom.const, tag1Hom, zeroD, unfold_fold] at heq

end CoreKernel.Spec.DomainModel
