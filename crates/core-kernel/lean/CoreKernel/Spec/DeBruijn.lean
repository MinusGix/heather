import CoreKernel.Expr
import CoreKernel.Subst
import CoreKernel.Spec.Reduction

/-!
Unconditional de Bruijn algebra and reduction equivariance for `K0`:

1. `looseBvars : Expr → Nat`: strict upper bound on free de Bruijn indices
   (exact mirror of Rust's `node_loose_bvars`), with `lift_noop` and
   `substAt_noop` formally proving Rust's O(1) `loose_bvars` short-circuit sound.
2. Complete unconditional `lift`/`substAt` algebra (`lift_lift`, `lift_lift_comm`,
   `lift_substAt_le`, `lift_substAt_ge`, `substAt_lift_same`, `substAt_lift_ge`,
   `substAt_lift_var`, `substAt_substAt`), discharging all 5 de Bruijn laws
   (`etaCancel`, `substLift3Var2`, `liftComposeW`, `liftComposeWf`, `substLift1`).
3. Derived-former equivariance (`lift_mkVec`, `lift_mkFin`, `lift_mkNth`,
   `substAt_mkVec`, `substAt_mkFin`, `substAt_mkNth`).
4. Reduction equivariance (`lift_step`, `lift_reduces`, `substAt_step`,
   `substAt_reduces`) under `EnvClosed env`.
-/

namespace CoreKernel.Spec

-- ============================================================================
-- Section 1: `looseBvars` and closed environments
-- ============================================================================

/-- Strict upper bound on free de Bruijn indices in `e` (`0` means closed).
    Exact mirror of Rust's `node_loose_bvars`. -/
def looseBvars : Expr → Nat
  | .var i => i + 1
  | .const _ | .sort _ | .unit _ | .triv _ | .empty _
  | .nat | .zero | .natLit _ | .sEmpty _ => 0
  | .pi a b | .lam a b | .sigma a b | .w a b | .wf _ a b =>
      max (looseBvars a) (looseBvars b - 1)
  | .app a b | .sum a b | .refl a b | .sRefl a b | .mkSquash a b =>
      max (looseBvars a) (looseBvars b)
  | .pair at_ bt a b | .sup at_ bt a b | .supf _ at_ bt a b =>
      max (max (looseBvars at_) (looseBvars bt - 1)) (max (looseBvars a) (looseBvars b))
  | .fst p | .snd p | .succ p | .squash p | .unsquashEmpty p =>
      looseBvars p
  | .elimEmpty m s | .elimSEmpty m s =>
      max (looseBvars m - 1) (looseBvars s)
  | .inl a b c | .inr a b c | .id a b c | .sEq a b c =>
      max (max (looseBvars a) (looseBvars b)) (looseBvars c)
  | .case m cl cr s =>
      max (max (looseBvars m - 1) (looseBvars cl - 1)) (max (looseBvars cr - 1) (looseBvars s))
  | .elimNat m b st s =>
      max (max (looseBvars m - 1) (looseBvars b)) (max (looseBvars st - 2) (looseBvars s))
  | .j m b eq =>
      max (max (looseBvars m - 2) (looseBvars b)) (looseBvars eq)
  | .elimSquash m c s =>
      max (max (looseBvars m - 1) (looseBvars c - 1)) (looseBvars s)
  | .elimW m st s | .elimWf m st s =>
      max (max (looseBvars m - 1) (looseBvars st - 3)) (looseBvars s)

/-- Every declaration stored in `env` has closed type and closed body. -/
def EnvClosed (env : Env) : Prop :=
  ∀ id d, env.get id = some d →
    looseBvars d.ty = 0 ∧ (∀ b, d.body = some b → looseBvars b = 0)

theorem EnvClosed.body_closed {env : Env} (h : EnvClosed env) {id : UInt32} {b : Expr}
    (hb : env.body id = some b) : looseBvars b = 0 := by
  simp only [Env.body] at hb
  cases hg : env.get id with
  | none => simp [hg] at hb
  | some d =>
    simp only [hg, Option.bind_some] at hb
    exact (h id d hg).2 b hb

-- ============================================================================
-- Section 2: `looseBvars` short-circuit soundness (justifying Rust's optimization)
-- ============================================================================

theorem lift_noop (e : Expr) (k c : Nat) (h : looseBvars e ≤ c) :
    lift e k c = e := by
  by_cases hk : k = 0
  · subst hk; exact lift_zero e c
  · induction e generalizing c with
    | var i =>
      simp only [looseBvars] at h
      have hne : (k == 0) = false := by simp [hk]
      have hlt : ¬ (i ≥ c) := by omega
      simp [lift, hne, hlt]
    | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
      simp [lift]
    | _ =>
      simp only [looseBvars, Nat.max_le] at h
      have hne : (k == 0) = false := by simp [hk]
      unfold lift
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      all_goals congr 1 <;> first | (apply_assumption; omega) | rfl

theorem substAt_noop (e val : Expr) (d : Nat) (h : looseBvars e ≤ d) :
    substAt e val d = e := by
  induction e generalizing d with
  | var i =>
    simp only [looseBvars] at h
    have hne : (i == d) = false := by simp; omega
    have hgt : ¬ (i > d) := by omega
    simp [substAt, hne, hgt]
  | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
    simp [substAt]
  | _ =>
    simp only [looseBvars, Nat.max_le] at h
    unfold substAt
    all_goals congr 1 <;> first | (apply_assumption; omega) | rfl

-- ============================================================================
-- Section 3: Unconditional `lift` / `substAt` algebra
-- ============================================================================

theorem lift_var (i k c : Nat) :
    lift (.var i) k c = if i ≥ c then .var (i + k) else .var i := by
  by_cases hk : k = 0
  · subst hk; simp [lift_zero]
  · have hne : (k == 0) = false := by simp [hk]
    simp [lift, hne]

theorem lift_lift (e : Expr) (a b c1 c2 : Nat) (h1 : c1 ≤ c2) (h2 : c2 ≤ c1 + a) :
    lift (lift e a c1) b c2 = lift e (a + b) c1 := by
  by_cases ha : a = 0
  · subst ha
    have hc : c2 = c1 := by omega
    subst hc
    simp [lift_zero]
  · by_cases hb : b = 0
    · subst hb; simp [lift_zero]
    · have hna : (a == 0) = false := by simp; omega
      have hnb : (b == 0) = false := by simp; omega
      have hnab : (a + b == 0) = false := by simp; omega
      induction e generalizing c1 c2 with
      | var i =>
        simp only [lift_var]
        by_cases hi : i ≥ c1
        · have hi2 : i + a ≥ c2 := by omega
          simp [hi, hi2, lift_var, Nat.add_assoc]
        · have hi2 : ¬ (i ≥ c2) := by omega
          simp [hi, hi2, lift_var]
      | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
        simp [lift]
      | _ =>
        simp only [lift, hna, hnb, hnab, Bool.false_eq_true, ↓reduceIte]
        all_goals congr 1 <;> first | (apply_assumption <;> omega) | rfl

theorem lift_lift_comm (e : Expr) (a b c1 c2 : Nat) (h : c1 ≤ c2) :
    lift (lift e a c1) b (c2 + a) = lift (lift e b c2) a c1 := by
  by_cases ha : a = 0
  · subst ha; simp [lift_zero]
  · by_cases hb : b = 0
    · subst hb; simp [lift_zero]
    · have hna : (a == 0) = false := by simp; omega
      have hnb : (b == 0) = false := by simp; omega
      induction e generalizing c1 c2 with
      | var i =>
        simp only [lift_var]
        by_cases h1 : i ≥ c2
        · have h2 : i ≥ c1 := by omega
          have h3 : i + a ≥ c2 + a := by omega
          have h4 : i + b ≥ c1 := by omega
          simp [h1, h2, h3, h4, lift_var, Nat.add_right_comm]
        · by_cases h2 : i ≥ c1
          · have h3 : ¬ (i + a ≥ c2 + a) := by omega
            simp [h1, h2, h3, lift_var]
          · have h3 : ¬ (i ≥ c2 + a) := by omega
            simp [h1, h2, h3, lift_var]
      | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
        simp [lift]
      | _ =>
        simp only [lift, hna, hnb, Bool.false_eq_true, ↓reduceIte]
        all_goals
          congr 1 <;>
          first
            | (try rw [show c2 + a + 1 = (c2 + 1) + a by omega];
               try rw [show c2 + a + 2 = (c2 + 2) + a by omega];
               try rw [show c2 + a + 3 = (c2 + 3) + a by omega];
               apply_assumption; omega)
            | rfl

theorem lift_substAt_le (e val : Expr) (k c d : Nat) (h : c ≤ d) :
    lift (substAt e val d) k c = substAt (lift e k c) val (d + k) := by
  by_cases hk : k = 0
  · subst hk; simp [lift_zero]
  · have hnk : (k == 0) = false := by simp; omega
    induction e generalizing c d with
    | var i =>
      simp only [lift_var, substAt]
      by_cases heq : i = d
      · subst heq
        have hge : i ≥ c := by omega
        simp only [beq_self_eq_true, ↓reduceIte, hge, substAt]
        exact lift_lift val i k 0 c (Nat.zero_le c) (by omega)
      · by_cases hgt : i > d
        · have hne1 : (i == d) = false := by simp [heq]
          have hge1 : i - 1 ≥ c := by omega
          have hge2 : i ≥ c := by omega
          have hne2 : (i + k == d + k) = false := by simp; omega
          have hgt2 : i + k > d + k := by omega
          simp only [hne1, Bool.false_eq_true, ↓reduceIte, hgt, lift_var, hge1, hge2, substAt,
            hne2, hgt2]
          congr 1; omega
        · have hne1 : (i == d) = false := by simp [heq]
          simp only [hne1, Bool.false_eq_true, ↓reduceIte, hgt]
          by_cases hge : i ≥ c
          · have hne2 : (i + k == d + k) = false := by simp; omega
            have hgt2 : ¬ (i + k > d + k) := by omega
            simp [lift_var, hge, substAt, hne2, hgt2]
          · have hne2 : (i == d + k) = false := by simp; omega
            have hgt2 : ¬ (i > d + k) := by omega
            simp [lift_var, hge, substAt, hne2, hgt2]
    | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
      simp [lift, substAt]
    | _ =>
      simp only [lift, substAt, hnk, Bool.false_eq_true, ↓reduceIte]
      all_goals
        congr 1 <;>
        first
          | (try rw [show d + k + 1 = (d + 1) + k by omega];
             try rw [show d + k + 2 = (d + 2) + k by omega];
             try rw [show d + k + 3 = (d + 3) + k by omega];
             apply_assumption; omega)
          | rfl

theorem lift_substAt_ge (e val : Expr) (k c d : Nat) (h : d ≤ c) :
    lift (substAt e val d) k c = substAt (lift e k (c + 1)) (lift val k (c - d)) d := by
  by_cases hk : k = 0
  · subst hk; simp [lift_zero]
  · have hnk : (k == 0) = false := by simp; omega
    induction e generalizing c d with
    | var i =>
      simp only [lift_var, substAt]
      by_cases heq : i = d
      · subst heq
        have hlt : ¬ (i ≥ c + 1) := by omega
        simp only [beq_self_eq_true, ↓reduceIte, hlt, substAt]
        have hcomm := lift_lift_comm val i k 0 (c - i) (Nat.zero_le _)
        have hsum : c - i + i = c := by omega
        rwa [hsum] at hcomm
      · by_cases hgt : i > d
        · have hne1 : (i == d) = false := by simp [heq]
          simp only [hne1, Bool.false_eq_true, ↓reduceIte, hgt, lift_var]
          by_cases hc : i ≥ c + 1
          · have hc1 : i - 1 ≥ c := by omega
            have hne2 : (i + k == d) = false := by simp; omega
            have hgt2 : i + k > d := by omega
            simp only [hc, hc1, ↓reduceIte, substAt, hne2, Bool.false_eq_true, hgt2]
            congr 1; omega
          · have hc1 : ¬ (i - 1 ≥ c) := by omega
            simp [hc, hc1, substAt, hne1, hgt]
        · have hne1 : (i == d) = false := by simp [heq]
          have hc1 : ¬ (i ≥ c) := by omega
          have hc2 : ¬ (i ≥ c + 1) := by omega
          simp [hne1, hgt, lift_var, hc1, hc2, substAt]
    | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
      simp [lift, substAt]
    | _ =>
      simp only [lift, substAt, hnk, Bool.false_eq_true, ↓reduceIte]
      all_goals
        congr 1 <;>
        first
          | (apply_assumption; omega)
          | (rw [show c + 1 + 1 = (c + 1) + 1 by omega, show c - d = (c + 1) - (d + 1) by omega]; apply_assumption; omega)
          | (rw [show c + 1 + 2 = (c + 2) + 1 by omega, show c - d = (c + 2) - (d + 2) by omega]; apply_assumption; omega)
          | (rw [show c + 1 + 3 = (c + 3) + 1 by omega, show c - d = (c + 3) - (d + 3) by omega]; apply_assumption; omega)
          | rfl

theorem substAt_lift_same (e val : Expr) (k d c : Nat) (h1 : c ≤ d) (h2 : d < c + k) :
    substAt (lift e k c) val d = lift e (k - 1) c := by
  have hnk : (k == 0) = false := by simp; omega
  induction e generalizing d c with
  | var i =>
    simp only [lift_var]
    by_cases hi : i ≥ c
    · have hne : (i + k == d) = false := by simp; omega
      have hgt : i + k > d := by omega
      simp only [hi, ↓reduceIte, substAt, hne, Bool.false_eq_true, hgt]
      congr 1; omega
    · have hne : (i == d) = false := by simp; omega
      have hgt : ¬ (i > d) := by omega
      simp [hi, substAt, hne, hgt]
  | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
    simp [lift, substAt]
  | _ =>
    by_cases hk1 : k = 1
    · subst hk1
      simp only [Nat.sub_self, lift_zero] at *
      simp only [lift, substAt, hnk, Bool.false_eq_true, ↓reduceIte]
      all_goals congr 1 <;> first | (apply_assumption <;> omega) | rfl
    · have hnk1 : (k - 1 == 0) = false := by simp; omega
      simp only [lift, substAt, hnk, hnk1, Bool.false_eq_true, ↓reduceIte]
      all_goals congr 1 <;> first | (apply_assumption <;> omega) | rfl

theorem substAt_lift_ge (e val : Expr) (k c d : Nat) (h : c + k ≤ d) :
    substAt (lift e k c) val d = lift (substAt e val (d - k)) k c := by
  by_cases hk : k = 0
  · subst hk; simp [lift_zero]
  · have hnk : (k == 0) = false := by simp; omega
    induction e generalizing c d with
    | var i =>
      simp only [lift_var, substAt]
      by_cases hi : i ≥ c
      · by_cases heq : i = d - k
        · have heq2 : i + k = d := by omega
          have h1 : (i + k == d) = true := by simp [heq2]
          have h2 : (i == d - k) = true := by simp [heq]
          simp only [hi, ↓reduceIte, substAt, h1, h2]
          rw [lift_lift val (d - k) k 0 c (Nat.zero_le c) (by omega)]
          have : d - k + k = d := by omega
          rw [this]
        · have hne1 : (i + k == d) = false := by simp; omega
          have hne2 : (i == d - k) = false := by simp [heq]
          by_cases hgt : i > d - k
          · have hgt2 : i + k > d := by omega
            have hge1 : i - 1 ≥ c := by omega
            simp only [hi, ↓reduceIte, substAt, hne1, hne2, Bool.false_eq_true, hgt, hgt2,
              lift_var, hge1]
            congr 1; omega
          · have hgt2 : ¬ (i + k > d) := by omega
            simp [hi, substAt, hne1, hne2, hgt, hgt2, lift_var]
      · have hne1 : (i == d) = false := by simp; omega
        have hgt1 : ¬ (i > d) := by omega
        have hne2 : (i == d - k) = false := by simp; omega
        have hgt2 : ¬ (i > d - k) := by omega
        simp [hi, substAt, hne1, hgt1, hne2, hgt2, lift_var]
    | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
      simp [lift, substAt]
    | _ =>
      simp only [lift, substAt, hnk, Bool.false_eq_true, ↓reduceIte]
      all_goals
        congr 1 <;>
        first
          | (try rw [show d - k + 1 = (d + 1) - k by omega];
             try rw [show d - k + 2 = (d + 2) - k by omega];
             try rw [show d - k + 3 = (d + 3) - k by omega];
             apply_assumption; omega)
          | rfl

theorem substAt_lift_var (e : Expr) (k d : Nat) :
    substAt (lift e (k + 1) (d + 1)) (.var k) d = lift e k d := by
  have hnk1 : (k + 1 == 0) = false := by simp
  induction e generalizing d with
  | var i =>
    simp only [lift_var]
    by_cases hi : i ≥ d + 1
    · have hi' : i ≥ d := by omega
      have hne : (i + (k + 1) == d) = false := by simp; omega
      have hgt : i + (k + 1) > d := by omega
      simp only [hi, hi', ↓reduceIte, substAt, hne, Bool.false_eq_true, hgt]
      rfl
    · by_cases heq : i = d
      · subst heq
        simp [hi, substAt, lift_var, Nat.add_comm]
      · have hne : (i == d) = false := by simp [heq]
        have hgt : ¬ (i > d) := by omega
        have hge : ¬ (i ≥ d) := by omega
        simp [hi, substAt, hne, hgt, hge]
  | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
    simp [lift, substAt]
  | _ =>
    by_cases hk : k = 0
    · subst hk
      simp only [lift_zero] at *
      simp only [lift, substAt, hnk1, Bool.false_eq_true, ↓reduceIte]
      all_goals
        congr 1 <;>
        first
          | apply_assumption
          | (rw [show d + 1 + 1 = (d + 1) + 1 by omega]; apply_assumption)
          | (rw [show d + 1 + 2 = (d + 2) + 1 by omega]; apply_assumption)
          | (rw [show d + 1 + 3 = (d + 3) + 1 by omega]; apply_assumption)
          | rfl
    · have hnk : (k == 0) = false := by simp; omega
      simp only [lift, substAt, hnk1, hnk, Bool.false_eq_true, ↓reduceIte]
      all_goals
        congr 1 <;>
        first
          | (try rw [show d + 1 + 1 = (d + 1) + 1 by omega];
             try rw [show d + 1 + 2 = (d + 2) + 1 by omega];
             try rw [show d + 1 + 3 = (d + 3) + 1 by omega];
             apply_assumption)
          | rfl

theorem substAt_substAt (e u v : Expr) (d1 d2 : Nat) (h : d1 ≤ d2) :
    substAt (substAt e u d1) v d2 = substAt (substAt e v (d2 + 1)) (substAt u v (d2 - d1)) d1 := by
  induction e generalizing d1 d2 with
  | var i =>
    simp only [substAt]
    by_cases h1 : i = d1
    · subst h1
      have hne : (i == d2 + 1) = false := by simp; omega
      have hgt : ¬ (i > d2 + 1) := by omega
      simp only [beq_self_eq_true, ↓reduceIte, hne, Bool.false_eq_true, hgt, substAt]
      exact substAt_lift_ge u v i 0 d2 (by omega)
    · by_cases h2 : i = d2 + 1
      · subst h2
        have hne1 : (d2 + 1 == d1) = false := by simp; omega
        have hgt1 : d2 + 1 > d1 := by omega
        simp only [hne1, Bool.false_eq_true, ↓reduceIte, hgt1, Nat.add_sub_cancel,
          beq_self_eq_true, substAt]
        rw [substAt_lift_same v (substAt u v (d2 - d1)) (d2 + 1) d1 0 (Nat.zero_le _) (by omega)]
        simp
      · have hne1 : (i == d1) = false := by simp [h1]
        have hne2 : (i == d2 + 1) = false := by simp [h2]
        by_cases hgt2 : i > d2 + 1
        · have hgt1 : i > d1 := by omega
          have hne3 : (i - 1 == d2) = false := by simp; omega
          have hgt3 : i - 1 > d2 := by omega
          have hne4 : (i - 1 == d1) = false := by simp; omega
          have hgt4 : i - 1 > d1 := by omega
          simp [hne1, hne2, hgt1, hgt2, hne3, hgt3, hne4, hgt4, substAt]
        · by_cases hgt1 : i > d1
          · have hne3 : (i - 1 == d2) = false := by simp; omega
            have hgt3 : ¬ (i - 1 > d2) := by omega
            simp [hne1, hne2, hgt1, hgt2, hne3, hgt3, substAt]
          · have hne3 : (i == d2) = false := by simp; omega
            have hgt3 : ¬ (i > d2) := by omega
            simp [hne1, hne2, hgt1, hgt2, hne3, hgt3, substAt]
  | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
    simp [substAt]
  | _ =>
    simp only [substAt]
    all_goals
      congr 1 <;>
      first
        | (apply_assumption; omega)
        | (rw [show d2 + 1 + 1 = (d2 + 1) + 1 by omega, show d2 - d1 = (d2 + 1) - (d1 + 1) by omega]; apply_assumption; omega)
        | (rw [show d2 + 1 + 2 = (d2 + 2) + 1 by omega, show d2 - d1 = (d2 + 2) - (d1 + 2) by omega]; apply_assumption; omega)
        | (rw [show d2 + 1 + 3 = (d2 + 3) + 1 by omega, show d2 - d1 = (d2 + 3) - (d1 + 3) by omega]; apply_assumption; omega)
        | rfl

-- ============================================================================
-- Section 4: Direct corollaries discharging the 5 `SoundnessMeta` de Bruijn laws
-- ============================================================================

theorem etaCancel_uncond (e : Expr) : subst (lift e 1 1) (.var 0) = e := by
  simpa [subst, lift_zero] using substAt_lift_var e 0 0

theorem substLift3Var2_uncond (e : Expr) : subst (lift e 3 1) (.var 2) = lift e 2 0 := by
  simpa [subst] using substAt_lift_var e 2 0

theorem liftComposeW_uncond (e : Expr) : lift (lift e 2 0) 2 1 = lift (lift e 3 0) 1 0 := by
  rw [lift_lift e 2 2 0 1 (by omega) (by omega), lift_lift e 3 1 0 0 (by omega) (by omega)]

theorem liftComposeWf_uncond (e : Expr) :
    lift (lift (lift e 1 0) 2 0) 2 2 = lift (lift e 3 0) 2 0 := by
  rw [lift_lift e 1 2 0 0 (by omega) (by omega),
      lift_lift e 3 2 0 2 (by omega) (by omega),
      lift_lift e 3 2 0 0 (by omega) (by omega)]

theorem substLift1_uncond (e v : Expr) : subst (lift e 1 0) v = e := by
  simpa [subst, lift_zero] using substAt_lift_same e v 1 0 0 (by omega) (by omega)

-- ============================================================================
-- Section 5: Interaction with `mkVec`, `mkFin`, `mkNth`, `subst`, `subst2`, `subst3`
-- ============================================================================

theorem lift_subst (e val : Expr) (k c : Nat) :
    lift (subst e val) k c = subst (lift e k (c + 1)) (lift val k c) := by
  simpa [subst] using lift_substAt_ge e val k c 0 (Nat.zero_le c)

theorem lift_subst2 (e v1 v0 : Expr) (k c : Nat) :
    lift (subst2 e v1 v0) k c = subst2 (lift e k (c + 2)) (lift v1 k c) (lift v0 k c) := by
  unfold subst2
  rw [lift_subst, lift_substAt_ge e v1 k (c + 1) 1 (by omega)]
  simp

theorem lift_subst3 (e v2 v1 v0 : Expr) (k c : Nat) :
    lift (subst3 e v2 v1 v0) k c =
      subst3 (lift e k (c + 3)) (lift v2 k c) (lift v1 k c) (lift v0 k c) := by
  unfold subst3
  rw [lift_subst, lift_substAt_ge _ v1 k (c + 1) 1 (by omega),
      lift_substAt_ge e v2 k (c + 2) 2 (by omega)]
  simp

theorem substAt_subst (e u v : Expr) (d : Nat) :
    substAt (subst e u) v d = subst (substAt e v (d + 1)) (substAt u v d) := by
  simpa [subst] using substAt_substAt e u v 0 d (Nat.zero_le d)

theorem substAt_subst2 (e u1 u0 v : Expr) (d : Nat) :
    substAt (subst2 e u1 u0) v d =
      subst2 (substAt e v (d + 2)) (substAt u1 v d) (substAt u0 v d) := by
  unfold subst2
  rw [substAt_subst, substAt_substAt e u1 v 1 (d + 1) (by omega)]
  simp

theorem substAt_subst3 (e u2 u1 u0 v : Expr) (d : Nat) :
    substAt (subst3 e u2 u1 u0) v d =
      subst3 (substAt e v (d + 3)) (substAt u2 v d) (substAt u1 v d) (substAt u0 v d) := by
  unfold subst3
  rw [substAt_subst, substAt_substAt _ u1 v 1 (d + 1) (by omega),
      substAt_substAt e u2 v 2 (d + 2) (by omega)]
  simp

theorem lift_mkVec (l : Level) (elem len : Expr) (k c : Nat) :
    lift (mkVec l elem len) k c = mkVec l (lift elem k c) (lift len k c) := by
  by_cases hk : k = 0
  · subst hk; simp [lift_zero]
  · have hnk : (k == 0) = false := by simp; omega
    unfold mkVec
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
    have hv1 : ¬ (1 ≥ c + 2 + 1) := by omega
    simp only [hv1, ↓reduceIte]
    congr 1
    congr 1
    exact lift_lift_comm elem 2 k 0 c (Nat.zero_le c)

theorem lift_mkFin (len : Expr) (k c : Nat) :
    lift (mkFin len) k c = mkFin (lift len k c) := by
  by_cases hk : k = 0
  · subst hk; simp [lift_zero]
  · have hnk : (k == 0) = false := by simp; omega
    unfold mkFin
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
    have hv0 : ¬ (0 ≥ c + 2) := by omega
    simp [hv0]

theorem lift_mkNth (l : Level) (elem len cs idx : Expr) (k c : Nat) :
    lift (mkNth l elem len cs idx) k c =
      mkNth l (lift elem k c) (lift len k c) (lift cs k c) (lift idx k c) := by
  by_cases hk : k = 0
  · subst hk; simp [lift_zero]
  · have hnk : (k == 0) = false := by simp; omega
    unfold mkNth
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_mkVec, lift_mkFin]
    have h0_1 : ¬ (0 ≥ c + 1) := by omega
    have h1_2 : ¬ (1 ≥ c + 2) := by omega
    have h0_2 : ¬ (0 ≥ c + 2) := by omega
    have h2_3 : ¬ (2 ≥ c + 3) := by omega
    have h0_4 : ¬ (0 ≥ c + 4) := by omega
    have h2_5 : ¬ (2 ≥ c + 5) := by omega
    have h3_5 : ¬ (3 ≥ c + 5) := by omega
    have h0_5 : ¬ (0 ≥ c + 5) := by omega
    have he1 : lift (lift elem 1 0) k (c + 1) = lift (lift elem k c) 1 0 :=
      lift_lift_comm elem 1 k 0 c (Nat.zero_le c)
    have he2 : lift (lift elem 2 0) k (c + 2) = lift (lift elem k c) 2 0 :=
      lift_lift_comm elem 2 k 0 c (Nat.zero_le c)
    have he3 : lift (lift elem 3 0) k (c + 3) = lift (lift elem k c) 3 0 :=
      lift_lift_comm elem 3 k 0 c (Nat.zero_le c)
    have he5 : lift (lift elem 5 0) k (c + 5) = lift (lift elem k c) 5 0 :=
      lift_lift_comm elem 5 k 0 c (Nat.zero_le c)
    simp only [↓reduceIte,
      h0_1, h1_2, h0_2, h2_3, h0_4, h2_5, h3_5, h0_5,
      show c + 1 + 1 = c + 2 by omega,
      show c + 1 + 2 = c + 3 by omega,
      show c + 2 + 2 = c + 4 by omega,
      show c + 2 + 1 + 1 + 1 = c + 5 by omega,
      he1, he2, he3, he5]

theorem substAt_mkVec (l : Level) (elem len val : Expr) (d : Nat) :
    substAt (mkVec l elem len) val d = mkVec l (substAt elem val d) (substAt len val d) := by
  unfold mkVec
  simp only [substAt]
  have h1 : (1 == d + 2 + 1) = false := by simp
  have h2 : ¬ (1 > d + 2 + 1) := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
  congr 1
  congr 1
  have hge := substAt_lift_ge elem val 2 0 (d + 2) (by omega)
  simpa using hge

theorem substAt_mkFin (len val : Expr) (d : Nat) :
    substAt (mkFin len) val d = mkFin (substAt len val d) := by
  unfold mkFin
  simp only [substAt]
  have h1 : (0 == d + 2) = false := by simp
  have h2 : ¬ (0 > d + 2) := by omega
  simp [h1, h2]

theorem substAt_mkNth (l : Level) (elem len cs idx val : Expr) (d : Nat) :
    substAt (mkNth l elem len cs idx) val d =
      mkNth l (substAt elem val d) (substAt len val d) (substAt cs val d) (substAt idx val d) := by
  unfold mkNth
  simp only [substAt, substAt_mkVec, substAt_mkFin]
  have he1 : substAt (lift elem 1 0) val (d + 1) = lift (substAt elem val d) 1 0 := by
    simpa using substAt_lift_ge elem val 1 0 (d + 1) (by omega)
  have he2 : substAt (lift elem 2 0) val (d + 2) = lift (substAt elem val d) 2 0 := by
    simpa using substAt_lift_ge elem val 2 0 (d + 2) (by omega)
  have he3 : substAt (lift elem 3 0) val (d + 3) = lift (substAt elem val d) 3 0 := by
    simpa using substAt_lift_ge elem val 3 0 (d + 3) (by omega)
  have he5 : substAt (lift elem 5 0) val (d + 5) = lift (substAt elem val d) 5 0 := by
    simpa using substAt_lift_ge elem val 5 0 (d + 5) (by omega)
  have h01 : (0 == d + 1) = false := by simp
  have g01 : ¬ (0 > d + 1) := by omega
  have h12 : (1 == d + 2) = false := by simp
  have g12 : ¬ (1 > d + 2) := by omega
  have h02 : (0 == d + 2) = false := by simp
  have g02 : ¬ (0 > d + 2) := by omega
  have h23 : (2 == d + 3) = false := by simp
  have g23 : ¬ (2 > d + 3) := by omega
  have h04 : (0 == d + 4) = false := by simp
  have g04 : ¬ (0 > d + 4) := by omega
  have h25 : (2 == d + 5) = false := by simp
  have g25 : ¬ (2 > d + 5) := by omega
  have h35 : (3 == d + 5) = false := by simp
  have g35 : ¬ (3 > d + 5) := by omega
  have h05 : (0 == d + 5) = false := by simp
  have g05 : ¬ (0 > d + 5) := by omega
  simp only [
    show d + 1 + 1 = d + 2 by omega,
    show d + 1 + 2 = d + 3 by omega,
    show d + 2 + 2 = d + 4 by omega,
    show d + 2 + 1 + 1 + 1 = d + 5 by omega,
    h01, g01, h12, g12, h02, g02, h23, g23, h04, g04, h25, g25, h35, g35, h05, g05,
    Bool.false_eq_true, ↓reduceIte, he1, he2, he3, he5]

-- ============================================================================
-- Section 6: Reduction equivariance under `lift` and `substAt`
-- ============================================================================

theorem lift_step {env : Env} (hClosed : EnvClosed env) {a b : Expr}
    (h : Step env a b) (k c : Nat) : Step env (lift a k c) (lift b k c) := by
  by_cases hk : k = 0
  · subst hk; simpa [lift_zero] using h
  · have hnk : (k == 0) = false := by simp; omega
    induction h generalizing c with
    | @delta id body hb =>
      have hbc : looseBvars body = 0 := hClosed.body_closed hb
      rw [lift_noop body k c (by omega)]
      simpa [lift, hnk] using Step.delta hb
    | betaApp =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst]
      exact .betaApp
    | betaFst =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
      exact .betaFst
    | betaSnd =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
      exact .betaSnd
    | iotaNatZero =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
      exact .iotaNatZero
    | iotaNatLitZero =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
      exact .iotaNatLitZero
    | @iotaNatLitSucc m b st n hn =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst2]
      have hkLift : lift (if n == 1 then .zero else .natLit (n - 1)) k c =
          (if n == 1 then .zero else .natLit (n - 1)) := by split <;> simp [lift]
      rw [hkLift]
      exact .iotaNatLitSucc hn
    | iotaNatSucc =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst2]
      exact .iotaNatSucc
    | iotaCaseInl =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst]
      exact .iotaCaseInl
    | iotaCaseInr =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst]
      exact .iotaCaseInr
    | iotaJ =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
      exact .iotaJ
    | iotaSquash =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst]
      exact .iotaSquash
    | iotaUnsquashEmpty =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
      exact .iotaUnsquashEmpty
    | @iotaW m st shape pos a f =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst3, lift_subst]
      have hv0 : ¬ (0 ≥ c + 1) := by omega
      have hml := lift_lift_comm m 1 k 1 (c + 1) (by omega)
      have hsl := lift_lift_comm st 1 k 3 (c + 3) (by omega)
      have hfl := lift_lift_comm f 1 k 0 c (Nat.zero_le c)
      simp only [hv0, ↓reduceIte,
        show c + 1 + 1 = c + 2 by omega,
        show c + 3 + 1 = c + 4 by omega] at hml hsl hfl ⊢
      rw [hml, hsl, hfl]
      exact .iotaW
    | @iotaWf l m st shape arity a cs =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst3, lift_subst,
        lift_mkFin, lift_mkNth]
      have hv0 : ¬ (0 ≥ c + 1) := by omega
      have hml := lift_lift_comm m 1 k 1 (c + 1) (by omega)
      have hsl := lift_lift_comm st 1 k 3 (c + 3) (by omega)
      have hfl := lift_lift_comm cs 1 k 0 c (Nat.zero_le c)
      have hshl := lift_lift_comm shape 1 k 0 c (Nat.zero_le c)
      have harl := lift_lift_comm arity 1 k 1 (c + 1) (by omega)
      have hal := lift_lift_comm a 1 k 0 c (Nat.zero_le c)
      simp only [hv0, ↓reduceIte,
        show c + 1 + 1 = c + 2 by omega,
        show c + 3 + 1 = c + 4 by omega] at hml hsl hfl hshl harl hal ⊢
      rw [hml, hsl, hfl]
      have h10 : (1 == 0) = false := rfl
      simp only [h10, Bool.false_eq_true, ↓reduceIte, lift, hnk, Nat.zero_add,
        show c + 1 + 1 = c + 2 by omega, hshl, harl, hal]
      have hwf : Expr.wf l (lift (lift shape k c) 1 0) (lift (lift arity k (c + 1)) 1 1) =
          lift (.wf l (lift shape k c) (lift arity k (c + 1))) 1 0 := by
        simp [lift]
      have hna : subst (lift (lift arity k (c + 1)) 1 1) (lift (lift a k c) 1 0) =
          lift (subst (lift arity k (c + 1)) (lift a k c)) 1 0 := by
        rw [lift_subst]
      rw [hwf, hna]
      exact .iotaWf
    | congApp _ ih =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
      exact .congApp (ih c)
    | congFst _ ih =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
      exact .congFst (ih c)
    | congSnd _ ih =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
      exact .congSnd (ih c)
    | congElimEmpty _ ih =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
      exact .congElimEmpty (ih c)
    | congElimSEmpty _ ih =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
      exact .congElimSEmpty (ih c)
    | congElimNat _ ih =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
      exact .congElimNat (ih c)
    | congCase _ ih =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
      exact .congCase (ih c)
    | congJ _ ih =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
      exact .congJ (ih c)
    | congElimSquash _ ih =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
      exact .congElimSquash (ih c)
    | congUnsquashEmpty _ ih =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
      exact .congUnsquashEmpty (ih c)
    | congElimW _ ih =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
      exact .congElimW (ih c)
    | congElimWf _ ih =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
      exact .congElimWf (ih c)

theorem lift_reduces {env : Env} (hClosed : EnvClosed env) {a b : Expr}
    (h : Reduces env a b) (k c : Nat) : Reduces env (lift a k c) (lift b k c) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (lift_step hClosed hs k c) ih

theorem substAt_step {env : Env} (hClosed : EnvClosed env) {a b : Expr}
    (h : Step env a b) (val : Expr) (d : Nat) :
    Step env (substAt a val d) (substAt b val d) := by
  induction h generalizing d with
  | @delta id body hb =>
    have hbc : looseBvars body = 0 := hClosed.body_closed hb
    rw [substAt_noop body val d (by omega)]
    simpa [substAt] using Step.delta hb
  | betaApp =>
    simp only [substAt, substAt_subst]
    exact .betaApp
  | betaFst =>
    simp only [substAt]
    exact .betaFst
  | betaSnd =>
    simp only [substAt]
    exact .betaSnd
  | iotaNatZero =>
    simp only [substAt]
    exact .iotaNatZero
  | iotaNatLitZero =>
    simp only [substAt]
    exact .iotaNatLitZero
  | @iotaNatLitSucc m b st n hn =>
    simp only [substAt, substAt_subst2]
    have hkSub : substAt (if n == 1 then .zero else .natLit (n - 1)) val d =
        (if n == 1 then .zero else .natLit (n - 1)) := by split <;> simp [substAt]
    rw [hkSub]
    exact .iotaNatLitSucc hn
  | iotaNatSucc =>
    simp only [substAt, substAt_subst2]
    exact .iotaNatSucc
  | iotaCaseInl =>
    simp only [substAt, substAt_subst]
    exact .iotaCaseInl
  | iotaCaseInr =>
    simp only [substAt, substAt_subst]
    exact .iotaCaseInr
  | iotaJ =>
    simp only [substAt]
    exact .iotaJ
  | iotaSquash =>
    simp only [substAt, substAt_subst]
    exact .iotaSquash
  | iotaUnsquashEmpty =>
    simp only [substAt]
    exact .iotaUnsquashEmpty
  | @iotaW m st shape pos a f =>
    simp only [substAt, substAt_subst3, substAt_subst]
    have h01 : (0 == d + 1) = false := by simp
    have g01 : ¬ (0 > d + 1) := by omega
    have hms := substAt_lift_ge m val 1 1 (d + 2) (by omega)
    have hss := substAt_lift_ge st val 1 3 (d + 4) (by omega)
    have hfs := substAt_lift_ge f val 1 0 (d + 1) (by omega)
    simp only [show d + 2 - 1 = d + 1 by omega, show d + 4 - 1 = d + 3 by omega,
      Nat.add_sub_cancel] at hms hss hfs
    simp only [h01, g01, Bool.false_eq_true, ↓reduceIte,
      show d + 1 + 1 = d + 2 by omega,
      show d + 3 + 1 = d + 4 by omega,
      hms, hss, hfs]
    exact .iotaW
  | @iotaWf l m st shape arity a cs =>
    simp only [substAt, substAt_subst3, substAt_subst, substAt_mkFin, substAt_mkNth]
    have h01 : (0 == d + 1) = false := by simp
    have g01 : ¬ (0 > d + 1) := by omega
    have hms := substAt_lift_ge m val 1 1 (d + 2) (by omega)
    have hss := substAt_lift_ge st val 1 3 (d + 4) (by omega)
    have hfs := substAt_lift_ge cs val 1 0 (d + 1) (by omega)
    simp only [show d + 2 - 1 = d + 1 by omega, show d + 4 - 1 = d + 3 by omega,
      Nat.add_sub_cancel] at hms hss hfs
    have hwf : substAt (lift (.wf l shape arity) 1 0) val (d + 1) =
        lift (.wf l (substAt shape val d) (substAt arity val (d + 1))) 1 0 := by
      have h := substAt_lift_ge (.wf l shape arity) val 1 0 (d + 1) (by omega)
      simpa [substAt] using h
    have hna : substAt (lift (subst arity a) 1 0) val (d + 1) =
        lift (subst (substAt arity val (d + 1)) (substAt a val d)) 1 0 := by
      have h := substAt_lift_ge (subst arity a) val 1 0 (d + 1) (by omega)
      simpa [substAt_subst] using h
    simp only [h01, g01, Bool.false_eq_true, ↓reduceIte,
      show d + 1 + 1 = d + 2 by omega,
      show d + 3 + 1 = d + 4 by omega,
      hms, hss, hfs, hwf, hna]
    exact .iotaWf
  | congApp _ ih => simp only [substAt]; exact .congApp (ih d)
  | congFst _ ih => simp only [substAt]; exact .congFst (ih d)
  | congSnd _ ih => simp only [substAt]; exact .congSnd (ih d)
  | congElimEmpty _ ih => simp only [substAt]; exact .congElimEmpty (ih d)
  | congElimSEmpty _ ih => simp only [substAt]; exact .congElimSEmpty (ih d)
  | congElimNat _ ih => simp only [substAt]; exact .congElimNat (ih d)
  | congCase _ ih => simp only [substAt]; exact .congCase (ih d)
  | congJ _ ih => simp only [substAt]; exact .congJ (ih d)
  | congElimSquash _ ih => simp only [substAt]; exact .congElimSquash (ih d)
  | congUnsquashEmpty _ ih => simp only [substAt]; exact .congUnsquashEmpty (ih d)
  | congElimW _ ih => simp only [substAt]; exact .congElimW (ih d)
  | congElimWf _ ih => simp only [substAt]; exact .congElimWf (ih d)

theorem substAt_reduces {env : Env} (hClosed : EnvClosed env) {a b : Expr}
    (h : Reduces env a b) (val : Expr) (d : Nat) :
    Reduces env (substAt a val d) (substAt b val d) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (substAt_step hClosed hs val d) ih

end CoreKernel.Spec
