import CoreKernel.Spec.DomainModel
import CoreKernel.Spec.Metatheory
import CoreKernel.Spec.Reduction
import CoreKernel.Spec.DeBruijn

/-!
Definitional inversion (injectivity of all 7 remaining structural type formers:
`Pi`, `Sigma`, `Sum`, `Id`, `Squash`, `W`, `Wf`) under full typed `DefEqTy` / `DefEq`
(including `δ`, `β`, `ι`, `Π-η`, `Σ-η`, `Unit-η`, and proof irrelevance).

Architecture (Carneiro et al., *Definitional Inversion, Without Normalisation*,
adapted to our Scott `D_∞` inverse-limit domain model in `DomainModel.lean`):

1. Determinism of weak-head reduction `Step`, plus typed head reduction `TypedReduces*`.
2. Parallel substitutions `substs` and syntactic substitution soundness via `Metatheory.lean`.
3. Stage-`n` binary logical relations `RelTy n` / `RelTm n` on `(Dn n).α` by structural
   recursion on `n : Nat`, proved downward-closed, ω-admissible, and `epDn`-invariant.
4. Limit logical relations `RelTyInf` / `RelTmInf` on `D = Dom.α`, with exact `iff`
   unfolding laws for every domain constructor and simultaneous `pD_k`-indexed
   type-conversion / symmetry / transitivity (closed via `pD_k_idem` and `Dom.sup`).
5. Fundamental Lemma (`fund_hasType`, `fund_defEqTy`, `fund_defEq`) and immediate
   extraction of all 7 structural injectivities at `γ = Expr.var`, `ρ = botEnv`, `n = 1`.

Zero `sorry`, zero custom axioms.
-/

namespace CoreKernel.Spec.Inversion

open CoreKernel
open CoreKernel.Spec
open CoreKernel.Spec.DomainModel

-- ============================================================================
-- Section 1: Weak-Head Reduction Determinism & Typed Head Reduction
-- ============================================================================

theorem step_det {env : Env} {a b1 b2 : Expr}
    (h1 : Step env a b1) (h2 : Step env a b2) : b1 = b2 := by
  induction h1 generalizing b2 with
  | delta hb1 =>
    cases h2 with
    | delta hb2 => rw [hb1] at hb2; injection hb2
  | betaApp =>
    cases h2 with
    | betaApp => rfl
    | congApp hf => cases hf
  | betaFst =>
    cases h2 with
    | betaFst => rfl
    | congFst hp => cases hp
  | betaSnd =>
    cases h2 with
    | betaSnd => rfl
    | congSnd hp => cases hp
  | iotaNatZero =>
    cases h2 with
    | iotaNatZero => rfl
    | congElimNat hs => cases hs
  | iotaNatLitZero =>
    cases h2 with
    | iotaNatLitZero => rfl
    | iotaNatLitSucc hn => exact absurd rfl hn
    | congElimNat hs => cases hs
  | iotaNatLitSucc hn =>
    cases h2 with
    | iotaNatLitZero => exact absurd rfl hn
    | iotaNatLitSucc _ => rfl
    | congElimNat hs => cases hs
  | iotaNatSucc =>
    cases h2 with
    | iotaNatSucc => rfl
    | congElimNat hs => cases hs
  | iotaCaseInl =>
    cases h2 with
    | iotaCaseInl => rfl
    | congCase hs => cases hs
  | iotaCaseInr =>
    cases h2 with
    | iotaCaseInr => rfl
    | congCase hs => cases hs
  | iotaJ =>
    cases h2 with
    | iotaJ => rfl
    | congJ hs => cases hs
  | iotaSquash =>
    cases h2 with
    | iotaSquash => rfl
    | congElimSquash hs => cases hs
  | iotaUnsquashEmpty =>
    cases h2 with
    | iotaUnsquashEmpty => rfl
    | congUnsquashEmpty hs => cases hs
  | iotaW =>
    cases h2 with
    | iotaW => rfl
    | congElimW hs => cases hs
  | iotaWf =>
    cases h2 with
    | iotaWf => rfl
    | congElimWf hs => cases hs
  | congApp hs ih =>
    cases h2 with
    | betaApp => cases hs
    | congApp hs2 => rw [ih hs2]
  | congFst hs ih =>
    cases h2 with
    | betaFst => cases hs
    | congFst hs2 => rw [ih hs2]
  | congSnd hs ih =>
    cases h2 with
    | betaSnd => cases hs
    | congSnd hs2 => rw [ih hs2]
  | congElimEmpty hs ih =>
    cases h2 with
    | congElimEmpty hs2 => rw [ih hs2]
  | congElimSEmpty hs ih =>
    cases h2 with
    | congElimSEmpty hs2 => rw [ih hs2]
  | congElimNat hs ih =>
    cases h2 with
    | iotaNatZero => cases hs
    | iotaNatLitZero => cases hs
    | iotaNatLitSucc _ => cases hs
    | iotaNatSucc => cases hs
    | congElimNat hs2 => rw [ih hs2]
  | congCase hs ih =>
    cases h2 with
    | iotaCaseInl => cases hs
    | iotaCaseInr => cases hs
    | congCase hs2 => rw [ih hs2]
  | congJ hs ih =>
    cases h2 with
    | iotaJ => cases hs
    | congJ hs2 => rw [ih hs2]
  | congElimSquash hs ih =>
    cases h2 with
    | iotaSquash => cases hs
    | congElimSquash hs2 => rw [ih hs2]
  | congUnsquashEmpty hs ih =>
    cases h2 with
    | iotaUnsquashEmpty => cases hs
    | congUnsquashEmpty hs2 => rw [ih hs2]
  | congElimW hs ih =>
    cases h2 with
    | iotaW => cases hs
    | congElimW hs2 => rw [ih hs2]
  | congElimWf hs ih =>
    cases h2 with
    | iotaWf => cases hs
    | congElimWf hs2 => rw [ih hs2]

/-- A term with no outgoing `Step` is a unique target of `Reduces`. -/
theorem reduces_nostep_eq {env : Env} {a b : Expr}
    (hno : ∀ x, ¬ Step env a x) (h : Reduces env a b) : a = b := by
  cases h with
  | refl => rfl
  | step hs _ => exact absurd hs (hno _)

theorem reduces_det {env : Env} {a v1 v2 : Expr}
    (hno1 : ∀ x, ¬ Step env v1 x) (hno2 : ∀ x, ¬ Step env v2 x)
    (h1 : Reduces env a v1) (h2 : Reduces env a v2) : v1 = v2 := by
  induction h1 with
  | refl => exact reduces_nostep_eq hno1 h2
  | step hs _ ih =>
    cases h2 with
    | refl => exact absurd hs (hno2 _)
    | step hs2 h2' =>
      have heq := step_det hs hs2
      subst heq
      exact ih hno1 h2'

/-- Lifting preserves weak-head `Step` (for closed environments). -/
theorem step_lift {env : Env} (hClosed : EnvClosed env) {a b : Expr} (k c : Nat)
    (h : Step env a b) : Step env (lift a k c) (lift b k c) := by
  by_cases hk : k = 0
  · subst hk; simpa [lift_zero] using h
  · induction h with
    | @delta id body hb =>
      simp only [Env.body] at hb
      cases hget : env.get id with
      | none => rw [hget] at hb; cases hb
      | some d =>
        rw [hget] at hb; dsimp only [Option.bind] at hb
        have hcl := (hClosed id d hget).2 body hb
        have hlb : lift body k c = body := lift_noop body k c (by omega)
        have hlc : lift (.const id) k c = .const id := by simp [lift, hk]
        rw [hlc, hlb]
        exact .delta (by simp [Env.body, hget, hb])
    | betaApp =>
      simp only [lift, hk, beq_iff_eq, ↓reduceIte]
      rw [lift_subst]
      exact .betaApp
    | betaFst =>
      simp only [lift, hk, beq_iff_eq, ↓reduceIte]; exact .betaFst
    | betaSnd =>
      simp only [lift, hk, beq_iff_eq, ↓reduceIte]; exact .betaSnd
    | iotaNatZero =>
      simp only [lift, hk, beq_iff_eq, ↓reduceIte]; exact .iotaNatZero
    | iotaNatLitZero =>
      simp only [lift, hk, beq_iff_eq, ↓reduceIte]; exact .iotaNatLitZero
    | @iotaNatLitSucc m b st n hn =>
      have hlk : lift (if n == 1 then Expr.zero else Expr.natLit (n - 1)) k c =
          (if n == 1 then Expr.zero else Expr.natLit (n - 1)) := by
        split <;> simp [lift, hk]
      have hstep := Step.iotaNatLitSucc (env := env) (m := lift m k (c + 1)) (b := lift b k c)
        (st := lift st k (c + 2)) hn
      have hrhs : lift (subst2 st (if n == 1 then .zero else .natLit (n - 1))
          (.elimNat m b st (if n == 1 then .zero else .natLit (n - 1)))) k c =
          subst2 (lift st k (c + 2)) (if n == 1 then .zero else .natLit (n - 1))
            (.elimNat (lift m k (c + 1)) (lift b k c) (lift st k (c + 2))
              (if n == 1 then .zero else .natLit (n - 1))) := by
        rw [lift_subst2]
        have hlk' : lift (if n = 1 then Expr.zero else Expr.natLit (n - 1)) k c =
            (if n = 1 then Expr.zero else Expr.natLit (n - 1)) := by
          split <;> simp [lift, hk]
        simp only [lift, hk, beq_iff_eq, ↓reduceIte, hlk']
      have hL : lift (.elimNat m b st (.natLit n)) k c =
          .elimNat (lift m k (c + 1)) (lift b k c) (lift st k (c + 2)) (.natLit n) := by
        simp [lift, hk]
      rw [hL]
      dsimp only
      rw [hrhs]; exact hstep
    | @iotaNatSucc m b st n =>
      have hL : lift (.elimNat m b st (.succ n)) k c =
          .elimNat (lift m k (c + 1)) (lift b k c) (lift st k (c + 2)) (.succ (lift n k c)) := by
        simp [lift, hk]
      have hrhs : lift (subst2 st n (.elimNat m b st n)) k c =
          subst2 (lift st k (c + 2)) (lift n k c)
            (.elimNat (lift m k (c + 1)) (lift b k c) (lift st k (c + 2)) (lift n k c)) := by
        rw [lift_subst2]; simp [lift, hk]
      rw [hL, hrhs]; exact .iotaNatSucc
    | iotaCaseInl =>
      simp only [lift, hk, beq_iff_eq, ↓reduceIte]
      rw [lift_subst]; exact .iotaCaseInl
    | iotaCaseInr =>
      simp only [lift, hk, beq_iff_eq, ↓reduceIte]
      rw [lift_subst]; exact .iotaCaseInr
    | iotaJ =>
      simp only [lift, hk, beq_iff_eq, ↓reduceIte]; exact .iotaJ
    | iotaSquash =>
      simp only [lift, hk, beq_iff_eq, ↓reduceIte]
      rw [lift_subst]; exact .iotaSquash
    | iotaUnsquashEmpty =>
      simp only [lift, hk, beq_iff_eq, ↓reduceIte]; exact .iotaUnsquashEmpty
    | @iotaW m st shape pos a f =>
      have hL : lift (.elimW m st (.sup shape pos a f)) k c =
          .elimW (lift m k (c + 1)) (lift st k (c + 3))
            (.sup (lift shape k c) (lift pos k (c + 1)) (lift a k c) (lift f k c)) := by
        simp [lift, hk]
      have hrhs : lift (subst3 st a f (.lam (subst pos a) (.elimW (lift m 1 1) (lift st 1 3) (.app (lift f 1 0) (.var 0))))) k c =
          subst3 (lift st k (c + 3)) (lift a k c) (lift f k c)
            (.lam (subst (lift pos k (c + 1)) (lift a k c))
              (.elimW (lift (lift m k (c + 1)) 1 1) (lift (lift st k (c + 3)) 1 3)
                (.app (lift (lift f k c) 1 0) (.var 0)))) := by
        rw [lift_subst3]
        simp only [lift, hk, beq_iff_eq, ↓reduceIte, Nat.not_le_of_lt (Nat.zero_lt_succ c), lift_subst]
        congr 2; congr 1
        · exact lift_lift_comm m 1 k 1 (c + 1) (by omega)
        · exact lift_lift_comm st 1 k 3 (c + 3) (by omega)
        · congr 1; exact lift_lift_comm f 1 k 0 c (by omega)
      rw [hL]; dsimp only; rw [hrhs]; exact .iotaW
    | @iotaWf l m st shape arity a cs =>
      have hL : lift (.elimWf m st (.supf l shape arity a cs)) k c =
          .elimWf (lift m k (c + 1)) (lift st k (c + 3))
            (.supf l (lift shape k c) (lift arity k (c + 1)) (lift a k c) (lift cs k c)) := by
        simp [lift, hk]
      have hrhs : lift (subst3 st a cs
          (.lam (mkFin (subst arity a))
            (.elimWf (lift m 1 1) (lift st 1 3)
              (mkNth l (lift (.wf l shape arity) 1 0) (lift (subst arity a) 1 0) (lift cs 1 0) (.var 0))))) k c =
          subst3 (lift st k (c + 3)) (lift a k c) (lift cs k c)
            (.lam (mkFin (subst (lift arity k (c + 1)) (lift a k c)))
              (.elimWf (lift (lift m k (c + 1)) 1 1) (lift (lift st k (c + 3)) 1 3)
                (mkNth l (lift (.wf l (lift shape k c) (lift arity k (c + 1))) 1 0)
                  (lift (subst (lift arity k (c + 1)) (lift a k c)) 1 0)
                  (lift (lift cs k c) 1 0) (.var 0)))) := by
        rw [lift_subst3]
        simp only [lift, hk, beq_iff_eq, ↓reduceIte, lift_mkFin, lift_mkNth, lift_subst]
        congr 2; congr 1
        · exact lift_lift_comm m 1 k 1 (c + 1) (by omega)
        · exact lift_lift_comm st 1 k 3 (c + 3) (by omega)
        · congr 1
          · have h1 := lift_lift_comm (.wf l shape arity) 1 k 0 c (by omega)
            simp only [lift, hk, beq_iff_eq, ↓reduceIte] at h1
            exact h1
          · rw [lift_lift_comm arity 1 k 1 (c + 1) (by omega),
                lift_lift_comm a 1 k 0 c (by omega)]
          · exact lift_lift_comm cs 1 k 0 c (by omega)
      rw [hL]; dsimp only; rw [hrhs]; exact .iotaWf
    | congApp _ ih => simp only [lift, hk, beq_iff_eq, ↓reduceIte]; exact .congApp ih
    | congFst _ ih => simp only [lift, hk, beq_iff_eq, ↓reduceIte]; exact .congFst ih
    | congSnd _ ih => simp only [lift, hk, beq_iff_eq, ↓reduceIte]; exact .congSnd ih
    | congElimEmpty _ ih => simp only [lift, hk, beq_iff_eq, ↓reduceIte]; exact .congElimEmpty ih
    | congElimSEmpty _ ih => simp only [lift, hk, beq_iff_eq, ↓reduceIte]; exact .congElimSEmpty ih
    | congElimNat _ ih => simp only [lift, hk, beq_iff_eq, ↓reduceIte]; exact .congElimNat ih
    | congCase _ ih => simp only [lift, hk, beq_iff_eq, ↓reduceIte]; exact .congCase ih
    | congJ _ ih => simp only [lift, hk, beq_iff_eq, ↓reduceIte]; exact .congJ ih
    | congElimSquash _ ih => simp only [lift, hk, beq_iff_eq, ↓reduceIte]; exact .congElimSquash ih
    | congUnsquashEmpty _ ih => simp only [lift, hk, beq_iff_eq, ↓reduceIte]; exact .congUnsquashEmpty ih
    | congElimW _ ih => simp only [lift, hk, beq_iff_eq, ↓reduceIte]; exact .congElimW ih
    | congElimWf _ ih => simp only [lift, hk, beq_iff_eq, ↓reduceIte]; exact .congElimWf ih

theorem reduces_lift {env : Env} (hClosed : EnvClosed env) {a b : Expr} (k c : Nat)
    (h : Reduces env a b) : Reduces env (lift a k c) (lift b k c) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (step_lift hClosed k c hs) ih

-- ---- Typed head reduction predicates ----

def TypedReducesTy (env : Env) (ctx : Ctx) (A B : Expr) : Prop :=
  Reduces env A B ∧ DefEqTy env ctx A B

def TypedReduces (env : Env) (ctx : Ctx) (T a b : Expr) : Prop :=
  Reduces env a b ∧ DefEq env ctx T a b

def TypedReducesToZero (env : Env) (ctx : Ctx) (t : Expr) : Prop :=
  (Reduces env t .zero ∨ Reduces env t (.natLit 0)) ∧ DefEq env ctx .nat t .zero

def TypedReducesToSucc (env : Env) (ctx : Ctx) (t k : Expr) : Prop :=
  (Reduces env t (.succ k) ∨
    ∃ m : UInt64, m ≠ 0 ∧ Reduces env t (.natLit m) ∧
      k = (if m == 1 then .zero else .natLit (m - 1))) ∧
  DefEq env ctx .nat t (.succ k)

theorem typedReducesToSucc_det {env : Env} {ctx : Ctx} {t k1 k2 : Expr}
    (h1 : TypedReducesToSucc env ctx t k1) (h2 : TypedReducesToSucc env ctx t k2) : k1 = k2 := by
  rcases h1.1 with hr1 | ⟨m1, _, hr1, rfl⟩ <;> rcases h2.1 with hr2 | ⟨m2, _, hr2, rfl⟩
  · have := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1 hr2
    injection this
  · have := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1 hr2
    cases this
  · have := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1 hr2
    cases this
  · have := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1 hr2
    injection this with hm; subst hm; rfl

theorem typedReducesTy_weaken {env : Env} (hClosed : EnvClosed env) {ctx ctx' : Ctx} {k : Nat}
    (hExt : ExtCtx ctx k ctx') (hwf : CtxWF env ctx') {A B : Expr}
    (h : TypedReducesTy env ctx A B) :
    TypedReducesTy env ctx' (lift A k 0) (lift B k 0) :=
  ⟨reduces_lift hClosed k 0 h.1, liftCongTy_ext hClosed hExt hwf h.2⟩

theorem typedReduces_weaken {env : Env} (hClosed : EnvClosed env) {ctx ctx' : Ctx} {k : Nat}
    (hExt : ExtCtx ctx k ctx') (hwf : CtxWF env ctx') {T a b : Expr}
    (h : TypedReduces env ctx T a b) :
    TypedReduces env ctx' (lift T k 0) (lift a k 0) (lift b k 0) :=
  ⟨reduces_lift hClosed k 0 h.1, liftCong_ext hClosed hExt hwf h.2⟩

theorem typedReducesToZero_weaken {env : Env} (hClosed : EnvClosed env) {ctx ctx' : Ctx} {k : Nat}
    (hExt : ExtCtx ctx k ctx') (hwf : CtxWF env ctx') {t : Expr}
    (h : TypedReducesToZero env ctx t) :
    TypedReducesToZero env ctx' (lift t k 0) := by
  refine ⟨?_, ?_⟩
  · rcases h.1 with h0 | h1
    · left; have := reduces_lift hClosed k 0 h0; by_cases hk : k = 0 <;> simpa [lift, hk] using this
    · right; have := reduces_lift hClosed k 0 h1; by_cases hk : k = 0 <;> simpa [lift, hk] using this
  · have := liftCong_ext hClosed hExt hwf h.2
    by_cases hk : k = 0 <;> simpa [lift, hk] using this

theorem typedReducesToSucc_weaken {env : Env} (hClosed : EnvClosed env) {ctx ctx' : Ctx} {k : Nat}
    (hExt : ExtCtx ctx k ctx') (hwf : CtxWF env ctx') {t n : Expr}
    (h : TypedReducesToSucc env ctx t n) :
    TypedReducesToSucc env ctx' (lift t k 0) (lift n k 0) := by
  by_cases hk : k = 0
  · subst hk; simp only [lift_zero]
    refine ⟨h.1, ?_⟩
    have := liftCong_ext hClosed hExt hwf h.2
    simpa [lift_zero] using this
  · refine ⟨?_, ?_⟩
    · rcases h.1 with hs | ⟨m, hm, hr, rfl⟩
      · left; have := reduces_lift hClosed k 0 hs; simpa [lift, hk] using this
      · right; refine ⟨m, hm, ?_, ?_⟩
        · have := reduces_lift hClosed k 0 hr; simpa [lift, hk] using this
        · by_cases h1 : (m == 1) = true <;> simp [h1, lift, hk]
    · have := liftCong_ext hClosed hExt hwf h.2
      simpa [lift, hk] using this

theorem typedReducesTy_step {env : Env} {ctx : Ctx} {A0 A B : Expr}
    (hs : Step env A0 A) (heq : DefEqTy env ctx A0 A) (h : TypedReducesTy env ctx A B) :
    TypedReducesTy env ctx A0 B :=
  ⟨.step hs h.1, .trans heq h.2⟩

theorem typedReducesTy_reduces {env : Env} {ctx : Ctx} {A0 A B : Expr}
    (hr : Reduces env A0 A) (heq : DefEqTy env ctx A0 A) (h : TypedReducesTy env ctx A B) :
    TypedReducesTy env ctx A0 B :=
  ⟨hr.trans h.1, .trans heq h.2⟩

theorem typedReduces_reduces {env : Env} {ctx : Ctx} {T a0 a b : Expr}
    (hr : Reduces env a0 a) (heq : DefEq env ctx T a0 a) (h : TypedReduces env ctx T a b) :
    TypedReduces env ctx T a0 b :=
  ⟨hr.trans h.1, .trans heq h.2⟩

theorem typedReducesToZero_reduces {env : Env} {ctx : Ctx} {t0 t : Expr}
    (hr : Reduces env t0 t) (heq : DefEq env ctx .nat t0 t) (h : TypedReducesToZero env ctx t) :
    TypedReducesToZero env ctx t0 :=
  ⟨h.1.elim (fun h0 => Or.inl (hr.trans h0)) (fun h1 => Or.inr (hr.trans h1)), .trans heq h.2⟩

theorem typedReducesToSucc_reduces {env : Env} {ctx : Ctx} {t0 t k : Expr}
    (hr : Reduces env t0 t) (heq : DefEq env ctx .nat t0 t) (h : TypedReducesToSucc env ctx t k) :
    TypedReducesToSucc env ctx t0 k :=
  ⟨h.1.elim (fun h0 => Or.inl (hr.trans h0)) (fun ⟨m, hm, h1, hk⟩ => Or.inr ⟨m, hm, hr.trans h1, hk⟩),
   .trans heq h.2⟩

-- ============================================================================
-- Section 2: Parallel Substitutions & Syntactic Soundness via `Metatheory`
-- ============================================================================

def liftSubst (k : Nat) (γ : Nat → Expr) : Nat → Expr :=
  fun i => lift (γ i) k 0

def consSubst (v : Expr) (γ : Nat → Expr) : Nat → Expr
  | 0 => v
  | i + 1 => γ i

def upSubst (γ : Nat → Expr) : Nat → Expr :=
  consSubst (.var 0) (liftSubst 1 γ)

def upSubstN : Nat → (Nat → Expr) → (Nat → Expr)
  | 0, γ => γ
  | n + 1, γ => upSubst (upSubstN n γ)

/-- Parallel substitution of all local variables via `γ : Nat → Expr`. -/
def substs (e : Expr) (γ : Nat → Expr) : Expr :=
  match e with
  | .var i => γ i
  | .const _ | .sort _ | .unit _ | .triv _ | .empty _ | .nat | .zero | .natLit _ | .sEmpty _ => e
  | .pi a b => .pi (substs a γ) (substs b (upSubst γ))
  | .lam a b => .lam (substs a γ) (substs b (upSubst γ))
  | .app f a => .app (substs f γ) (substs a γ)
  | .sigma a b => .sigma (substs a γ) (substs b (upSubst γ))
  | .pair at_ bt a b => .pair (substs at_ γ) (substs bt (upSubst γ)) (substs a γ) (substs b γ)
  | .fst p => .fst (substs p γ)
  | .snd p => .snd (substs p γ)
  | .elimEmpty m s => .elimEmpty (substs m (upSubst γ)) (substs s γ)
  | .sum a b => .sum (substs a γ) (substs b γ)
  | .inl a b x => .inl (substs a γ) (substs b γ) (substs x γ)
  | .inr a b y => .inr (substs a γ) (substs b γ) (substs y γ)
  | .case m cl cr s => .case (substs m (upSubst γ)) (substs cl (upSubst γ)) (substs cr (upSubst γ)) (substs s γ)
  | .succ n => .succ (substs n γ)
  | .elimNat m b st s => .elimNat (substs m (upSubst γ)) (substs b γ) (substs st (upSubst (upSubst γ))) (substs s γ)
  | .id t a b => .id (substs t γ) (substs a γ) (substs b γ)
  | .refl t a => .refl (substs t γ) (substs a γ)
  | .j m b eq => .j (substs m (upSubst (upSubst γ))) (substs b γ) (substs eq γ)
  | .sEq t a b => .sEq (substs t γ) (substs a γ) (substs b γ)
  | .sRefl t a => .sRefl (substs t γ) (substs a γ)
  | .elimSEmpty m s => .elimSEmpty (substs m (upSubst γ)) (substs s γ)
  | .squash a => .squash (substs a γ)
  | .mkSquash t a => .mkSquash (substs t γ) (substs a γ)
  | .elimSquash m c s => .elimSquash (substs m (upSubst γ)) (substs c (upSubst γ)) (substs s γ)
  | .unsquashEmpty s => .unsquashEmpty (substs s γ)
  | .w s p => .w (substs s γ) (substs p (upSubst γ))
  | .sup s p a cs => .sup (substs s γ) (substs p (upSubst γ)) (substs a γ) (substs cs γ)
  | .elimW m st s => .elimW (substs m (upSubst γ)) (substs st (upSubst (upSubst (upSubst γ)))) (substs s γ)
  | .wf l s n => .wf l (substs s γ) (substs n (upSubst γ))
  | .supf l s n a cs => .supf l (substs s γ) (substs n (upSubst γ)) (substs a γ) (substs cs γ)
  | .elimWf m st s => .elimWf (substs m (upSubst γ)) (substs st (upSubst (upSubst (upSubst γ)))) (substs s γ)

theorem upSubst_var : upSubst Expr.var = Expr.var := by
  funext i; cases i <;> simp [upSubst, consSubst, liftSubst, lift]

theorem substs_ext {e : Expr} {γ1 γ2 : Nat → Expr} (h : ∀ i, γ1 i = γ2 i) :
    substs e γ1 = substs e γ2 := by
  have : γ1 = γ2 := funext h; subst this; rfl

theorem substs_var (e : Expr) : substs e Expr.var = e := by
  induction e <;> simp [substs, upSubst_var, *]

theorem substs_eq_of_looseBvars {e : Expr} {γ1 γ2 : Nat → Expr} {n : Nat}
    (h : looseBvars e ≤ n) (heq : ∀ i < n, γ1 i = γ2 i) :
    substs e γ1 = substs e γ2 := by
  have hup : ∀ {m : Nat} {γ1 γ2 : Nat → Expr}, (∀ i < m, γ1 i = γ2 i) →
      ∀ i < m + 1, upSubst γ1 i = upSubst γ2 i := by
    intro m γ1 γ2 hm i hi
    cases i with
    | zero => rfl
    | succ j => simp [upSubst, consSubst, liftSubst, hm j (by omega)]
  induction e generalizing n γ1 γ2 with
  | var i =>
    simp only [looseBvars] at h
    exact heq i (by omega)
  | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ => rfl
  | pi a b iha ihb | lam a b iha ihb | sigma a b iha ihb | w a b iha ihb | wf _ a b iha ihb =>
    simp only [looseBvars, Nat.max_le] at h
    simp only [substs]
    rw [iha h.1 heq, ihb (by omega) (hup heq)]
  | app a b iha ihb | sum a b iha ihb =>
    simp only [looseBvars, Nat.max_le] at h
    simp only [substs]; rw [iha h.1 heq, ihb h.2 heq]
  | fst a iha | snd a iha | succ a iha | squash a iha | unsquashEmpty a iha =>
    simp only [looseBvars] at h; simp only [substs]; rw [iha h heq]
  | elimEmpty m s ihm ihs | elimSEmpty m s ihm ihs =>
    simp only [looseBvars, Nat.max_le] at h
    simp only [substs]; rw [ihm (by omega) (hup heq), ihs h.2 heq]
  | inl a b c iha ihb ihc | inr a b c iha ihb ihc | id a b c iha ihb ihc | sEq a b c iha ihb ihc =>
    simp only [looseBvars, Nat.max_le] at h
    simp only [substs]; rw [iha h.1.1 heq, ihb h.1.2 heq, ihc h.2 heq]
  | refl a b iha ihb | sRefl a b iha ihb | mkSquash a b iha ihb =>
    simp only [looseBvars, Nat.max_le] at h
    simp only [substs]; rw [iha h.1 heq, ihb h.2 heq]
  | pair a b c d iha ihb ihc ihd | sup a b c d iha ihb ihc ihd | supf _ a b c d iha ihb ihc ihd =>
    simp only [looseBvars, Nat.max_le] at h
    simp only [substs]; rw [iha h.1.1 heq, ihb (by omega) (hup heq), ihc h.2.1 heq, ihd h.2.2 heq]
  | case m cl cr s ihm ihcl ihcr ihs =>
    simp only [looseBvars, Nat.max_le] at h
    simp only [substs]
    rw [ihm (by omega) (hup heq), ihcl (by omega) (hup heq), ihcr (by omega) (hup heq), ihs h.2.2 heq]
  | elimNat m b st s ihm ihb ihst ihs =>
    simp only [looseBvars, Nat.max_le] at h
    simp only [substs]
    rw [ihm (by omega) (hup heq), ihb h.1.2 heq, ihst (by omega) (hup (hup heq)), ihs h.2.2 heq]
  | j m b eq ihm ihb iheq =>
    simp only [looseBvars, Nat.max_le] at h
    simp only [substs]
    rw [ihm (by omega) (hup (hup heq)), ihb h.1.2 heq, iheq h.2 heq]
  | elimSquash m c s ihm ihc ihs =>
    simp only [looseBvars, Nat.max_le] at h
    simp only [substs]
    rw [ihm (by omega) (hup heq), ihc (by omega) (hup heq), ihs h.2 heq]
  | elimW m st s ihm ihst ihs | elimWf m st s ihm ihst ihs =>
    simp only [looseBvars, Nat.max_le] at h
    simp only [substs]
    rw [ihm (by omega) (hup heq), ihst (by omega) (hup (hup (hup heq))), ihs h.2 heq]

theorem substs_closed {e : Expr} (h : looseBvars e = 0) (γ : Nat → Expr) : substs e γ = e := by
  rw [substs_eq_of_looseBvars (n := 0) (by omega) (fun i hi => absurd hi (Nat.not_lt_zero i)), substs_var]

/-- Lifting under `c` binders commutes with `substs` via a shifted substitution. -/
def liftSubstAt (k c : Nat) (γ : Nat → Expr) : Nat → Expr :=
  fun i => lift (γ i) k c

theorem upSubst_liftSubstAt (k c : Nat) (γ : Nat → Expr) :
    upSubst (liftSubstAt k c γ) = liftSubstAt k (c + 1) (upSubst γ) := by
  funext i; cases i with
  | zero => by_cases hk : k = 0 <;> simp [upSubst, consSubst, liftSubstAt, lift, hk]
  | succ j =>
    simp only [upSubst, consSubst, liftSubst, liftSubstAt]
    exact (lift_lift_comm (γ j) 1 k 0 c (Nat.zero_le c)).symm

theorem lift_substs (e : Expr) (γ : Nat → Expr) (k c : Nat) :
    lift (substs e γ) k c = substs e (liftSubstAt k c γ) := by
  by_cases hk : k = 0
  · subst hk
    have hl0 : ∀ x, lift x 0 c = x := fun x => by unfold lift; rfl
    have h1 : liftSubstAt 0 c γ = γ := by funext i; exact hl0 (γ i)
    rw [hl0, h1]
  · induction e generalizing γ c with
    | var i => rfl
    | _ => simp [substs, lift, upSubst_liftSubstAt, *]

private theorem upSubst_shift (k c : Nat) (γ : Nat → Expr) :
    (fun i => if i >= c + 1 then upSubst γ (i + k) else upSubst γ i) =
    upSubst (fun i => if i >= c then γ (i + k) else γ i) := by
  funext i; cases i with
  | zero => simp [upSubst, consSubst]
  | succ j =>
    have hadd : j + 1 + k = (j + k) + 1 := by omega
    by_cases hj : j >= c
    · have h1 : j + 1 >= c + 1 := by omega
      simp [upSubst, consSubst, liftSubst, hj, h1, hadd]
    · have h1 : ¬ (j + 1 >= c + 1) := by omega
      simp [upSubst, consSubst, liftSubst, hj, h1]

theorem substs_lift (e : Expr) (k c : Nat) (γ : Nat → Expr) :
    substs (lift e k c) γ = substs e (fun i => if i >= c then γ (i + k) else γ i) := by
  by_cases hk : k = 0
  · subst hk; simp [lift_zero]
  · induction e generalizing c γ with
    | var i =>
      simp only [lift, hk, beq_iff_eq, ↓reduceIte]
      by_cases hi : i >= c <;> simp [hi, substs]
    | _ => simp [lift, substs, upSubst_shift, *]

theorem substs_lift1_cons (e v : Expr) (γ : Nat → Expr) :
    substs (lift e 1 0) (consSubst v γ) = substs e γ := by
  rw [substs_lift]; apply substs_ext; intro i; simp [consSubst]

theorem substs_lift1_up (e : Expr) (γ : Nat → Expr) :
    substs (lift e 1 0) (upSubst γ) = lift (substs e γ) 1 0 := by
  rw [substs_lift, lift_substs]; apply substs_ext; intro i
  simp [upSubst, consSubst, liftSubst, liftSubstAt]

/-- Composition of parallel substitutions. -/
theorem substs_comp (e : Expr) (γ1 γ2 : Nat → Expr) :
    substs (substs e γ1) γ2 = substs e (fun i => substs (γ1 i) γ2) := by
  have hup : ∀ (γ1 γ2 : Nat → Expr),
      (fun i => substs (upSubst γ1 i) (upSubst γ2)) =
      upSubst (fun i => substs (γ1 i) γ2) := by
    intro γ1 γ2; funext i; cases i with
    | zero => rfl
    | succ j =>
      simp only [upSubst, consSubst, liftSubst]
      exact substs_lift1_up (γ1 j) γ2
  induction e generalizing γ1 γ2 <;> simp [substs, *]

/-- Single `substAt` as a parallel substitution. -/
def singleSubstAt (val : Expr) (depth : Nat) : Nat → Expr :=
  fun i =>
    if i == depth then lift val depth 0
    else if i > depth then .var (i - 1)
    else .var i

theorem upSubst_singleSubstAt (val : Expr) (depth : Nat) :
    upSubst (singleSubstAt val depth) = singleSubstAt val (depth + 1) := by
  funext i; cases i with
  | zero => simp [upSubst, consSubst, singleSubstAt]
  | succ j =>
    simp only [upSubst, consSubst, liftSubst, singleSubstAt]
    by_cases h1 : j = depth
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte]
      exact lift_lift val j 1 0 0 (by omega) (by omega)
    · by_cases h2 : j > depth
      · have h2' : j + 1 > depth + 1 := by omega
        have h3 : j - 1 + 1 = j := by omega
        simp [h1, h2, h2', lift, h3]
      · have h2' : ¬ (j + 1 > depth + 1) := by omega
        simp [h1, h2, h2', lift]

theorem substAt_eq_substs (e val : Expr) (depth : Nat) :
    substAt e val depth = substs e (singleSubstAt val depth) := by
  induction e generalizing depth <;> simp [substAt, substs, singleSubstAt, upSubst_singleSubstAt, *]

theorem subst_eq_substs (e val : Expr) :
    subst e val = substs e (consSubst val Expr.var) := by
  rw [subst, substAt_eq_substs]
  apply substs_ext; intro i; cases i <;> simp [singleSubstAt, consSubst, lift_zero]

theorem substs_subst (e val : Expr) (γ : Nat → Expr) :
    substs (subst e val) γ = subst (substs e (upSubst γ)) (substs val γ) := by
  rw [subst_eq_substs e val, subst_eq_substs _ (substs val γ), substs_comp, substs_comp]
  apply substs_ext; intro i; cases i with
  | zero => simp [consSubst, upSubst, substs]
  | succ j =>
    simp only [consSubst, upSubst, liftSubst, substs]
    rw [substs_lift1_cons, substs_var]

theorem subst_substs_up (e val : Expr) (γ : Nat → Expr) :
    subst (substs e (upSubst γ)) val = substs e (consSubst val γ) := by
  rw [subst_eq_substs, substs_comp]
  apply substs_ext; intro i; cases i with
  | zero => simp [upSubst, consSubst, substs]
  | succ j => simp [upSubst, consSubst, liftSubst, substs_lift1_cons, substs_var]

theorem subst2_substs_up2 (e v1 v0 : Expr) (γ : Nat → Expr) :
    subst2 (substs e (upSubst (upSubst γ))) v1 v0 = substs e (consSubst v0 (consSubst v1 γ)) := by
  rw [subst2, substAt_eq_substs _ v1 1, subst_eq_substs _ v0, substs_comp, substs_comp]
  apply substs_ext; intro i
  cases i with
  | zero => simp [upSubst, consSubst, singleSubstAt, substs]
  | succ j =>
    cases j with
    | zero =>
      simp only [upSubst, consSubst, liftSubst, singleSubstAt, lift]
      change substs (lift v1 1 0) (consSubst v0 Expr.var) = v1
      rw [substs_lift1_cons, substs_var]
    | succ k =>
      simp only [upSubst, consSubst, liftSubst]
      have hll : lift (lift (γ k) 1 0) 1 0 = lift (γ k) 2 0 :=
        lift_lift (γ k) 1 1 0 0 (by omega) (by omega)
      rw [hll, ← substs_comp, ← substAt_eq_substs,
          substAt_lift_same (γ k) v1 2 1 0 (by omega) (by omega),
          substs_lift1_cons, substs_var]

theorem subst3_substs_up3 (e v2 v1 v0 : Expr) (γ : Nat → Expr) :
    subst3 (substs e (upSubst (upSubst (upSubst γ)))) v2 v1 v0 =
      substs e (consSubst v0 (consSubst v1 (consSubst v2 γ))) := by
  rw [subst3, substAt_eq_substs _ v2 2, substAt_eq_substs _ v1 1, subst_eq_substs _ v0,
      substs_comp, substs_comp, substs_comp]
  apply substs_ext; intro i
  cases i with
  | zero => simp [upSubst, consSubst, singleSubstAt, substs]
  | succ j =>
    cases j with
    | zero =>
      simp only [upSubst, consSubst, liftSubst, singleSubstAt, lift]
      change substs (lift v1 1 0) (consSubst v0 Expr.var) = v1
      rw [substs_lift1_cons, substs_var]
    | succ k =>
      cases k with
      | zero =>
        simp only [upSubst, consSubst, liftSubst, singleSubstAt, lift]
        have h1 : substs (lift v2 2 0) (fun i => substs (singleSubstAt v1 1 i) (consSubst v0 Expr.var)) = v2 := by
          rw [← substs_comp, ← substAt_eq_substs,
              substAt_lift_same v2 v1 2 1 0 (by omega) (by omega),
              substs_lift1_cons, substs_var]
        exact h1
      | succ m =>
        simp only [upSubst, consSubst, liftSubst]
        have hll : lift (lift (lift (γ m) 1 0) 1 0) 1 0 = lift (γ m) 3 0 := by
          rw [lift_lift (γ m) 1 1 0 0 (by omega) (by omega),
              lift_lift (γ m) 2 1 0 0 (by omega) (by omega)]
        rw [hll]
        have h1 : substs (lift (γ m) 3 0)
            (fun i => substs (singleSubstAt v2 2 i)
              (fun i => substs (singleSubstAt v1 1 i) (consSubst v0 Expr.var))) = γ m := by
          rw [← substs_comp, ← substAt_eq_substs,
              substAt_lift_same (γ m) v2 3 2 0 (by omega) (by omega),
              ← substs_comp, ← substAt_eq_substs,
              substAt_lift_same (γ m) v1 2 1 0 (by omega) (by omega),
              substs_lift1_cons, substs_var]
        exact h1

theorem substs_mkVec (l : Level) (elem len : Expr) (γ : Nat → Expr) :
    substs (mkVec l elem len) γ = mkVec l (substs elem γ) (substs len γ) := by
  simp only [mkVec, substs, upSubst, consSubst, liftSubst]
  congr 1; congr 1
  rw [substs_lift, lift_substs]
  apply substs_ext; intro i
  simp [consSubst, liftSubst, liftSubstAt, lift_lift _ 1 1 0 0 (by omega) (by omega)]

theorem substs_mkFin (len : Expr) (γ : Nat → Expr) :
    substs (mkFin len) γ = mkFin (substs len γ) := by
  simp [mkFin, substs, upSubst, consSubst]

theorem substs_mkNth (l : Level) (elem len cs idx : Expr) (γ : Nat → Expr) :
    substs (mkNth l elem len cs idx) γ =
      mkNth l (substs elem γ) (substs len γ) (substs cs γ) (substs idx γ) := by
  have hl1 : ∀ e, substs (lift e 1 0) (upSubst γ) = lift (substs e γ) 1 0 := fun e => substs_lift1_up e γ
  have hl2 : ∀ e, substs (lift e 2 0) (upSubst (upSubst γ)) = lift (substs e γ) 2 0 := fun e => by
    rw [substs_lift, lift_substs]; apply substs_ext; intro i
    simp [upSubst, consSubst, liftSubst, liftSubstAt, lift_lift _ 1 1 0 0 (by omega) (by omega)]
  have hl3 : ∀ e, substs (lift e 3 0) (upSubst (upSubst (upSubst γ))) = lift (substs e γ) 3 0 := fun e => by
    rw [substs_lift, lift_substs]; apply substs_ext; intro i
    simp [upSubst, consSubst, liftSubst, liftSubstAt,
          lift_lift _ 1 1 0 0 (by omega) (by omega),
          lift_lift _ 2 1 0 0 (by omega) (by omega)]
  have hl4 : ∀ e, substs (lift e 4 0) (upSubst (upSubst (upSubst (upSubst γ)))) = lift (substs e γ) 4 0 := fun e => by
    rw [substs_lift, lift_substs]; apply substs_ext; intro i
    simp [upSubst, consSubst, liftSubst, liftSubstAt,
          lift_lift _ 1 1 0 0 (by omega) (by omega),
          lift_lift _ 2 1 0 0 (by omega) (by omega),
          lift_lift _ 3 1 0 0 (by omega) (by omega)]
  have hl5 : ∀ e, substs (lift e 5 0) (upSubst (upSubst (upSubst (upSubst (upSubst γ))))) = lift (substs e γ) 5 0 := fun e => by
    rw [substs_lift, lift_substs]; apply substs_ext; intro i
    simp [upSubst, consSubst, liftSubst, liftSubstAt,
          lift_lift _ 1 1 0 0 (by omega) (by omega),
          lift_lift _ 2 1 0 0 (by omega) (by omega),
          lift_lift _ 3 1 0 0 (by omega) (by omega),
          lift_lift _ 4 1 0 0 (by omega) (by omega)]
  simp only [mkNth, substs, substs_mkVec, substs_mkFin, hl1, hl2, hl3, hl5]
  rfl

private theorem eval_upSubst (env : Env) (ρ : Nat → D) (w : D) (γ : Nat → Expr) :
    (fun i => eval env (consEnv w ρ) (upSubst γ i)) = consEnv w (fun i => eval env ρ (γ i)) := by
  funext i; cases i with
  | zero => rfl
  | succ j =>
    simp only [upSubst, consSubst, liftSubst, consEnv]
    unfold eval; exact eval_lift1 (γ j) (deltaInf env) w ρ

/-- Semantic soundness of parallel substitution: `eval env ρ (substs e γ) = eval env (fun i => eval env ρ (γ i)) e`. -/
theorem eval_substs (env : Env) (ρ : Nat → D) (e : Expr) (γ : Nat → Expr) :
    eval env ρ (substs e γ) = eval env (fun i => eval env ρ (γ i)) e := by
  induction e generalizing ρ γ with
  | var i => rfl
  | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ => rfl
  | pi a b iha ihb =>
    simp only [substs, eval, evalHom, famHom, ContHom.comp, ContHom.curryLeft, extEnvHom]
    congr 1; congr 1
    · exact iha ρ γ
    · apply ContHom.ext; intro w
      change eval env (consEnv (pD (eval env ρ (substs a γ)) w) ρ) (substs b (upSubst γ)) =
        eval env (consEnv (pD (eval env (fun i => eval env ρ (γ i)) a) w) (fun i => eval env ρ (γ i))) b
      rw [ihb _ (upSubst γ), eval_upSubst, iha ρ γ]
  | sigma a b iha ihb =>
    simp only [substs, eval, evalHom, famHom, ContHom.comp, ContHom.curryLeft, extEnvHom]
    congr 1; congr 1
    · exact iha ρ γ
    · apply ContHom.ext; intro w
      change eval env (consEnv (pD (eval env ρ (substs a γ)) w) ρ) (substs b (upSubst γ)) =
        eval env (consEnv (pD (eval env (fun i => eval env ρ (γ i)) a) w) (fun i => eval env ρ (γ i))) b
      rw [ihb _ (upSubst γ), eval_upSubst, iha ρ γ]
  | w a b iha ihb =>
    simp only [substs, eval, evalHom, famHom, ContHom.comp, ContHom.curryLeft, extEnvHom]
    congr 1; congr 1
    · exact iha ρ γ
    · apply ContHom.ext; intro w
      change eval env (consEnv (pD (eval env ρ (substs a γ)) w) ρ) (substs b (upSubst γ)) =
        eval env (consEnv (pD (eval env (fun i => eval env ρ (γ i)) a) w) (fun i => eval env ρ (γ i))) b
      rw [ihb _ (upSubst γ), eval_upSubst, iha ρ γ]
  | wf l a b iha ihb =>
    simp only [substs, eval, evalHom, famHom, ContHom.comp, ContHom.curryLeft, extEnvHom]
    congr 1; congr 1
    · exact iha ρ γ
    · apply ContHom.ext; intro w
      change eval env (consEnv (pD (eval env ρ (substs a γ)) w) ρ) (substs b (upSubst γ)) =
        eval env (consEnv (pD (eval env (fun i => eval env ρ (γ i)) a) w) (fun i => eval env ρ (γ i))) b
      rw [ihb _ (upSubst γ), eval_upSubst, iha ρ γ]
  | lam a b iha ihb =>
    simp only [substs, eval, evalHom, lamHom, ContHom.comp, ContHom.curryLeft, extEnvHom]
    apply congrArg lamD; apply ContHom.ext; intro w
    change eval env (consEnv (pD (eval env ρ (substs a γ)) w) ρ) (substs b (upSubst γ)) =
      eval env (consEnv (pD (eval env (fun i => eval env ρ (γ i)) a) w) (fun i => eval env ρ (γ i))) b
    rw [ihb _ (upSubst γ), eval_upSubst, iha ρ γ]
  | app f a ihf iha =>
    simp only [substs, eval, evalHom, appDHom, ContHom.comp, ContHom.pair]
    change appD (eval env ρ (substs f γ)) (eval env ρ (substs a γ)) =
      appD (eval env (fun i => eval env ρ (γ i)) f) (eval env (fun i => eval env ρ (γ i)) a)
    rw [ihf ρ γ, iha ρ γ]
  | pair _ _ a b _ _ iha ihb =>
    simp only [substs, eval, evalHom, pairHom]
    change pairD (eval env ρ (substs a γ)) (eval env ρ (substs b γ)) =
      pairD (eval env (fun i => eval env ρ (γ i)) a) (eval env (fun i => eval env ρ (γ i)) b)
    rw [iha ρ γ, ihb ρ γ]
  | fst p ihp =>
    simp only [substs, eval, evalHom, fstDHom, ContHom.comp]; exact congrArg fstD (ihp ρ γ)
  | snd p ihp =>
    simp only [substs, eval, evalHom, sndDHom, ContHom.comp]; exact congrArg sndD (ihp ρ γ)
  | elimEmpty _ _ _ _ | elimSEmpty _ _ _ _ | sEq _ _ _ _ _ _ | sRefl _ _ _ _
  | mkSquash _ _ _ _ | elimSquash _ _ _ _ _ _ | unsquashEmpty _ _ => rfl
  | sum a b iha ihb =>
    simp only [substs, eval, evalHom, sumHom]
    change sumD (eval env ρ (substs a γ)) (eval env ρ (substs b γ)) =
      sumD (eval env (fun i => eval env ρ (γ i)) a) (eval env (fun i => eval env ρ (γ i)) b)
    rw [iha ρ γ, ihb ρ γ]
  | inl _ _ x _ _ ihx =>
    simp only [substs, eval, evalHom, tag1Hom]; exact congrArg inlD (ihx ρ γ)
  | inr _ _ y _ _ ihy =>
    simp only [substs, eval, evalHom, tag1Hom]; exact congrArg inrD (ihy ρ γ)
  | succ n ihn =>
    simp only [substs, eval, evalHom, tag1Hom]; exact congrArg succD (ihn ρ γ)
  | squash a iha =>
    simp only [substs, eval, evalHom, tag1Hom]; exact congrArg squashD (iha ρ γ)
  | refl _ a _ iha =>
    simp only [substs, eval, evalHom, tag1Hom]; exact congrArg reflD (iha ρ γ)
  | id t a b iht iha ihb =>
    simp only [substs, eval, evalHom, triHom]
    change idD (eval env ρ (substs t γ)) (eval env ρ (substs a γ)) (eval env ρ (substs b γ)) =
      idD (eval env (fun i => eval env ρ (γ i)) t) (eval env (fun i => eval env ρ (γ i)) a)
        (eval env (fun i => eval env ρ (γ i)) b)
    rw [iht ρ γ, iha ρ γ, ihb ρ γ]
  | sup _ _ a f _ _ iha ihf =>
    simp only [substs, eval, evalHom, famHom, ContHom.comp, ContHom.curryLeft, ContHom.fst]
    congr 1; congr 1
    · exact iha ρ γ
    · apply ContHom.ext; intro _; exact ihf ρ γ
  | supf _ _ _ a cs _ _ iha ihcs =>
    simp only [substs, eval, evalHom, triHom, ContHom.bot, ContHom.const]
    change supfD (eval env ρ (substs a γ)) (eval env ρ (substs cs γ)) =
      supfD (eval env (fun i => eval env ρ (γ i)) a) (eval env (fun i => eval env ρ (γ i)) cs)
    rw [iha ρ γ, ihcs ρ γ]
  | case _ cl cr s _ ihcl ihcr ihs =>
    unfold eval; simp only [substs, evalHom, caseHom]
    have hs := ihs ρ γ; unfold eval at hs; rw [hs]
    generalize (evalHom s).fn (deltaInf env, fun i => (evalHom (γ i)).fn (deltaInf env, ρ)) = sv
    cases unfoldD sv with
    | tag1 t v =>
      cases t with
      | inl =>
        change eval env (consEnv v ρ) (substs cl (upSubst γ)) =
          eval env (consEnv v (fun i => eval env ρ (γ i))) cl
        rw [ihcl (consEnv v ρ) (upSubst γ), eval_upSubst]
      | inr =>
        change eval env (consEnv v ρ) (substs cr (upSubst γ)) =
          eval env (consEnv v (fun i => eval env ρ (γ i))) cr
        rw [ihcr (consEnv v ρ) (upSubst γ), eval_upSubst]
      | _ => rfl
    | _ => rfl
  | j m b eq ihm ihb iheq =>
    unfold eval; simp only [substs, evalHom, matchTag1Hom]
    have heq := iheq ρ γ; unfold eval at heq; rw [heq]
    generalize (evalHom eq).fn (deltaInf env, fun i => (evalHom (γ i)).fn (deltaInf env, ρ)) = eqv
    cases unfoldD eqv with
    | tag1 t v =>
      cases t with
      | refl =>
        simp only [↓reduceIte]
        change pD (eval env (consEnv (reflD v) (consEnv v ρ)) (substs m (upSubst (upSubst γ))))
            (eval env ρ (substs b γ)) =
          pD (eval env (consEnv (reflD v) (consEnv v (fun i => eval env ρ (γ i)))) m)
            (eval env (fun i => eval env ρ (γ i)) b)
        rw [ihm _ (upSubst (upSubst γ)), eval_upSubst, eval_upSubst, ihb ρ γ]
      | _ => simp
    | _ => rfl
  | elimNat _ b st s _ ihb ihst ihs =>
    change Dom.sup (fun k => (elimNatHom_k (X := EvalCtx) _ _ k).fn ((deltaInf env, ρ), eval env ρ (substs s γ))) =
      Dom.sup (fun k => (elimNatHom_k (X := EvalCtx) _ _ k).fn ((deltaInf env, fun i => eval env ρ (γ i)), eval env (fun i => eval env ρ (γ i)) s))
    rw [ihs ρ γ]
    apply congrArg Dom.sup; funext k
    generalize eval env (fun i => eval env ρ (γ i)) s = sv
    induction k generalizing sv with
    | zero => rfl
    | succ k ihk =>
      simp only [elimNatHom_k, elimNatStep]
      cases unfoldD sv with
      | atom t =>
        cases t with
        | zero => exact ihb ρ γ
        | _ => rfl
      | tag1 t v =>
        cases t with
        | succ =>
          change eval env (consEnv ((elimNatHom_k (X := EvalCtx) _ _ k).fn ((deltaInf env, ρ), v)) (consEnv v ρ))
              (substs st (upSubst (upSubst γ))) =
            eval env (consEnv ((elimNatHom_k (X := EvalCtx) _ _ k).fn ((deltaInf env, fun i => eval env ρ (γ i)), v))
              (consEnv v (fun i => eval env ρ (γ i)))) st
          rw [ihst _ (upSubst (upSubst γ)), eval_upSubst, eval_upSubst, ihk v]
        | _ => rfl
      | _ => rfl
  | elimW _ st s _ ihst ihs =>
    let mkSt (e : Expr) := (evalHom e).comp
      (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
        (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))
    change Dom.sup (fun k => (elimWHom_k (mkSt (substs st (upSubst (upSubst (upSubst γ))))) k).fn ((deltaInf env, ρ), eval env ρ (substs s γ))) =
      Dom.sup (fun k => (elimWHom_k (mkSt st) k).fn ((deltaInf env, fun i => eval env ρ (γ i)), eval env (fun i => eval env ρ (γ i)) s))
    rw [ihs ρ γ]
    apply congrArg Dom.sup; funext k
    generalize eval env (fun i => eval env ρ (γ i)) s = sv
    induction k generalizing sv with
    | zero => rfl
    | succ k ihk =>
      simp only [elimWHom_k, elimWStep]
      cases unfoldD sv with
      | fam t a g =>
        cases t with
        | sup =>
          change eval env (consEnv _ (consEnv (g.fn botD) (consEnv a ρ))) (substs st (upSubst (upSubst (upSubst γ)))) = _
          rw [ihst _ (upSubst (upSubst (upSubst γ))), eval_upSubst, eval_upSubst, eval_upSubst]
          have hih : lamD ((elimWHom_k (mkSt (substs st (upSubst (upSubst (upSubst γ))))) k).comp ((ContHom.const Dom (deltaInf env, ρ)).pair ((appDHom.curryLeft (g.fn botD))))) =
              lamD ((elimWHom_k (mkSt st) k).comp ((ContHom.const Dom (deltaInf env, fun i => eval env ρ (γ i))).pair ((appDHom.curryLeft (g.fn botD))))) := by
            apply congrArg lamD; apply ContHom.ext; intro w; exact ihk (appD (g.fn botD) w)
          rw [hih]; rfl
        | _ => rfl
      | _ => rfl
  | elimWf _ st s _ ihst ihs =>
    let mkSt (e : Expr) := (evalHom e).comp
      (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
        (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))
    change Dom.sup (fun k => (elimWfHom_k (mkSt (substs st (upSubst (upSubst (upSubst γ))))) k).fn ((deltaInf env, ρ), eval env ρ (substs s γ))) =
      Dom.sup (fun k => (elimWfHom_k (mkSt st) k).fn ((deltaInf env, fun i => eval env ρ (γ i)), eval env (fun i => eval env ρ (γ i)) s))
    rw [ihs ρ γ]
    apply congrArg Dom.sup; funext k
    generalize eval env (fun i => eval env ρ (γ i)) s = sv
    induction k generalizing sv with
    | zero => rfl
    | succ k ihk =>
      simp only [elimWfHom_k, elimWfStep]
      cases unfoldD sv with
      | tri t _ a cs =>
        cases t with
        | supf =>
          change eval env (consEnv _ (consEnv cs (consEnv a ρ))) (substs st (upSubst (upSubst (upSubst γ)))) = _
          rw [ihst _ (upSubst (upSubst (upSubst γ))), eval_upSubst, eval_upSubst, eval_upSubst]
          have hih : lamD ((elimWfHom_k (mkSt (substs st (upSubst (upSubst (upSubst γ))))) k).comp ((ContHom.const Dom (deltaInf env, ρ)).pair (nthNoLenHom.curryLeft cs))) =
              lamD ((elimWfHom_k (mkSt st) k).comp ((ContHom.const Dom (deltaInf env, fun i => eval env ρ (γ i))).pair (nthNoLenHom.curryLeft cs))) := by
            apply congrArg lamD; apply ContHom.ext; intro w; exact ihk (nthNoLen cs w)
          rw [hih]; rfl
        | _ => rfl
      | _ => rfl

-- ---- Syntactic parallel substitution soundness (via Metatheory single-variable lemmas) ----

/-- Convertible parallel substitutions from `Γ` into `Δ`. -/
inductive SubstConv (env : Env) (Δ : Ctx) : Ctx → (Nat → Expr) → (Nat → Expr) → Prop where
  | nil (hwf : CtxWF env Δ) (γ1 γ2 : Nat → Expr) : SubstConv env Δ #[] γ1 γ2
  | cons {Γ : Ctx} {A : Expr} {γ1 γ2 : Nat → Expr} {u1 u2 : Expr} :
      SubstConv env Δ Γ γ1 γ2 →
      DefEq env Δ (substs A γ1) u1 u2 →
      SubstConv env Δ (Γ.push A) (consSubst u1 γ1) (consSubst u2 γ2)

theorem SubstConv.ctxWF_target {env : Env} {Δ Γ : Ctx} {γ1 γ2 : Nat → Expr}
    (h : SubstConv env Δ Γ γ1 γ2) : CtxWF env Δ := by
  induction h with
  | nil hwf _ _ => exact hwf
  | cons _ _ ih => exact ih

/-- Appending a telescope of types (stored oldest-first) onto a context. -/
def pushList (ctx : Ctx) : List Expr → Ctx
  | [] => ctx
  | a :: as => pushList (ctx.push a) as

/-- Substitute a telescope of types using `γ`, shifting `upSubst` as each binder is entered. -/
def substsList (γ : Nat → Expr) : List Expr → List Expr
  | [] => []
  | a :: as => substs a γ :: substsList (upSubst γ) as

theorem substsList_length (γ : Nat → Expr) (Ξ : List Expr) :
    (substsList γ Ξ).length = Ξ.length := by
  induction Ξ generalizing γ with
  | nil => rfl
  | cons a as ih => simp [substsList, ih]

theorem pushList_size (ctx : Ctx) (Ξ : List Expr) :
    (pushList ctx Ξ).size = ctx.size + Ξ.length := by
  induction Ξ generalizing ctx with
  | nil => simp [pushList]
  | cons a as ih => simp [pushList, ih]; omega

theorem pushList_append (ctx : Ctx) (Ξ1 Ξ2 : List Expr) :
    pushList ctx (Ξ1 ++ Ξ2) = pushList (pushList ctx Ξ1) Ξ2 := by
  induction Ξ1 generalizing ctx with
  | nil => rfl
  | cons a as ih => exact ih (ctx.push a)

theorem pushList_snoc (ctx : Ctx) (Ξ : List Expr) (a : Expr) :
    pushList ctx (Ξ ++ [a]) = (pushList ctx Ξ).push a := by
  rw [pushList_append]; rfl

private theorem upSubstN_succ_right (n : Nat) (γ : Nat → Expr) :
    upSubstN (n + 1) γ = upSubstN n (upSubst γ) := by
  induction n generalizing γ with
  | zero => rfl
  | succ k ih => exact congrArg upSubst (ih γ)

theorem substsList_snoc (γ : Nat → Expr) (Ξ : List Expr) (a : Expr) :
    substsList γ (Ξ ++ [a]) = substsList γ Ξ ++ [substs a (upSubstN Ξ.length γ)] := by
  induction Ξ generalizing γ with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, substsList, ih, List.length_cons, upSubstN_succ_right]

private theorem upSubstN_var (n : Nat) : upSubstN n Expr.var = Expr.var := by
  induction n with
  | zero => rfl
  | succ k ih => simp [upSubstN, ih, upSubst_var]

private theorem substsList_var (Ξ : List Expr) : substsList Expr.var Ξ = Ξ := by
  induction Ξ with
  | nil => rfl
  | cons a as ih => simp [substsList, substs_var, upSubst_var, ih]

private theorem list_snoc_rec {α : Type _} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ l x, P l → P (l ++ [x])) : ∀ l, P l := by
  intro l
  have hrev : ∀ (r : List α), P r.reverse := by
    intro r
    induction r with
    | nil => exact hnil
    | cons x xs ih => simpa [List.reverse_cons] using hsnoc xs.reverse x ih
  simpa [List.reverse_reverse] using hrev l.reverse

/-- Inserting `Δ` beneath a telescope `Ξ` is an `InsertCtx` at cutoff `Ξ.length`. -/
private theorem insertCtx_pushList {env : Env} {Δ : Ctx} (hwfΔ : CtxWF env Δ) :
    ∀ (Ξ : List Expr),
      CtxWF env (pushList #[] Ξ) →
      InsertCtx env Δ.size Ξ.length (pushList #[] Ξ) (pushList Δ Ξ) := by
  refine list_snoc_rec (fun _ => .zero (extCtx_empty Δ) hwfΔ) (fun Ξ a ih hwf => ?_)
  rw [pushList_snoc] at hwf ⊢
  have hwf' := (ctxWF_push_inv hwf).1
  have hIns := ih hwf'
  have hcl : looseBvars a ≤ Ξ.length := by
    obtain ⟨_, hT⟩ := (ctxWF_push_inv hwf).2
    have := hasType_looseBvars hT
    simpa [pushList_size] using this
  have hla : lift a Δ.size Ξ.length = a := lift_noop a Δ.size Ξ.length hcl
  have hRes := InsertCtx.push a hIns
  rw [hla] at hRes
  rw [pushList_snoc]
  simpa [List.length_append] using hRes

private theorem substAt_substs_upN (n : Nat) (e val : Expr) (γ : Nat → Expr) :
    substAt (substs e (upSubstN n (upSubst γ))) val n =
      substs e (upSubstN n (consSubst val γ)) := by
  rw [substAt_eq_substs, substs_comp]
  apply substs_ext; intro i
  induction n generalizing i with
  | zero =>
    simp only [upSubstN]
    cases i with
    | zero => simp [upSubst, consSubst, singleSubstAt, lift_zero, substs]
    | succ j =>
      simp only [upSubst, consSubst, liftSubst]
      rw [← substAt_eq_substs]; exact substLift1_uncond (γ j) val
  | succ m ihm =>
    simp only [upSubstN]
    cases i with
    | zero => simp [upSubst, consSubst, singleSubstAt, substs]
    | succ j =>
      simp only [upSubst, consSubst, liftSubst]
      rw [← substAt_eq_substs]
      have h1 := ihm j
      rw [← substAt_eq_substs] at h1
      rw [← h1]
      exact (lift_substAt_le _ val 1 0 m (Nat.zero_le m)).symm

/-- Peeling one variable `a` from beneath a telescope `Ξ` yields a `SubstCtx` at depth `Ξ.length`. -/
private theorem substCtx_pushList {Δ : Ctx} {val a : Expr} :
    ∀ (Ξ : List Expr) (γ : Nat → Expr),
      SubstCtx Δ val a Ξ.length
        (pushList (Δ.push a) (substsList (upSubst γ) Ξ))
        (pushList Δ (substsList (consSubst val γ) Ξ)) := by
  refine list_snoc_rec (fun _ => .zero) (fun Ξ x ih γ => ?_)
  rw [substsList_snoc, substsList_snoc, pushList_snoc, pushList_snoc, List.length_append, List.length_singleton]
  rw [← substAt_substs_upN Ξ.length x val γ]
  exact .push (substs x (upSubstN Ξ.length (upSubst γ))) (ih γ)

private theorem looseBvars_lift_le (e : Expr) (k c n : Nat) (h : looseBvars e ≤ n) :
    looseBvars (lift e k c) ≤ n + k := by
  by_cases hk : k = 0
  · subst hk; simpa [lift_zero] using h
  · induction e generalizing c n with
    | var i =>
      simp only [looseBvars] at h
      simp only [lift, hk, beq_iff_eq, ↓reduceIte]
      split <;> simp [looseBvars] <;> omega
    | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
      simp [lift, hk, looseBvars]
    | pi a b iha ihb | lam a b iha ihb | sigma a b iha ihb | w a b iha ihb | wf _ a b iha ihb =>
      simp only [looseBvars, Nat.max_le] at h
      simp only [lift, hk, beq_iff_eq, ↓reduceIte, looseBvars, Nat.max_le]
      have h1 := iha c n h.1
      have h2 := ihb (c + 1) (n + 1) (by omega)
      omega
    | app a b iha ihb | sum a b iha ihb | refl a b iha ihb | sRefl a b iha ihb | mkSquash a b iha ihb =>
      simp only [looseBvars, Nat.max_le] at h
      simp only [lift, hk, beq_iff_eq, ↓reduceIte, looseBvars, Nat.max_le]
      exact ⟨iha c n h.1, ihb c n h.2⟩
    | fst a iha | snd a iha | succ a iha | squash a iha | unsquashEmpty a iha =>
      simp only [looseBvars] at h
      simp only [lift, hk, beq_iff_eq, ↓reduceIte, looseBvars]
      exact iha c n h
    | elimEmpty m s ihm ihs | elimSEmpty m s ihm ihs =>
      simp only [looseBvars, Nat.max_le] at h
      simp only [lift, hk, beq_iff_eq, ↓reduceIte, looseBvars, Nat.max_le]
      have h1 := ihm (c + 1) (n + 1) (by omega)
      exact ⟨by omega, ihs c n h.2⟩
    | inl a b d iha ihb ihd | inr a b d iha ihb ihd | id a b d iha ihb ihd | sEq a b d iha ihb ihd =>
      simp only [looseBvars, Nat.max_le] at h
      simp only [lift, hk, beq_iff_eq, ↓reduceIte, looseBvars, Nat.max_le]
      exact ⟨⟨iha c n h.1.1, ihb c n h.1.2⟩, ihd c n h.2⟩
    | pair a b d f iha ihb ihd ihf | sup a b d f iha ihb ihd ihf | supf _ a b d f iha ihb ihd ihf =>
      simp only [looseBvars, Nat.max_le] at h
      simp only [lift, hk, beq_iff_eq, ↓reduceIte, looseBvars, Nat.max_le]
      have hb := ihb (c + 1) (n + 1) (by omega)
      exact ⟨⟨iha c n h.1.1, by omega⟩, ihd c n h.2.1, ihf c n h.2.2⟩
    | case m cl cr s ihm ihcl ihcr ihs =>
      simp only [looseBvars, Nat.max_le] at h
      simp only [lift, hk, beq_iff_eq, ↓reduceIte, looseBvars, Nat.max_le]
      have h1 := ihm (c + 1) (n + 1) (by omega)
      have h2 := ihcl (c + 1) (n + 1) (by omega)
      have h3 := ihcr (c + 1) (n + 1) (by omega)
      exact ⟨⟨by omega, by omega⟩, by omega, ihs c n h.2.2⟩
    | elimNat m b st s ihm ihb ihst ihs =>
      simp only [looseBvars, Nat.max_le] at h
      simp only [lift, hk, beq_iff_eq, ↓reduceIte, looseBvars, Nat.max_le]
      have h1 := ihm (c + 1) (n + 1) (by omega)
      have h3 := ihst (c + 2) (n + 2) (by omega)
      exact ⟨⟨by omega, ihb c n h.1.2⟩, by omega, ihs c n h.2.2⟩
    | j m b eq ihm ihb iheq =>
      simp only [looseBvars, Nat.max_le] at h
      simp only [lift, hk, beq_iff_eq, ↓reduceIte, looseBvars, Nat.max_le]
      have h1 := ihm (c + 2) (n + 2) (by omega)
      exact ⟨⟨by omega, ihb c n h.1.2⟩, iheq c n h.2⟩
    | elimSquash m d s ihm ihd ihs =>
      simp only [looseBvars, Nat.max_le] at h
      simp only [lift, hk, beq_iff_eq, ↓reduceIte, looseBvars, Nat.max_le]
      have h1 := ihm (c + 1) (n + 1) (by omega)
      have h2 := ihd (c + 1) (n + 1) (by omega)
      exact ⟨⟨by omega, by omega⟩, ihs c n h.2⟩
    | elimW m st s ihm ihst ihs | elimWf m st s ihm ihst ihs =>
      simp only [looseBvars, Nat.max_le] at h
      simp only [lift, hk, beq_iff_eq, ↓reduceIte, looseBvars, Nat.max_le]
      have h1 := ihm (c + 1) (n + 1) (by omega)
      have h2 := ihst (c + 3) (n + 3) (by omega)
      exact ⟨⟨by omega, by omega⟩, ihs c n h.2⟩

private theorem looseBvars_substAt_le (e val : Expr) (d n : Nat)
    (he : looseBvars e ≤ n + d + 1) (hv : looseBvars val ≤ n) :
    looseBvars (substAt e val d) ≤ n + d := by
  induction e generalizing d with
  | var i =>
    simp only [looseBvars] at he
    simp only [substAt]
    by_cases h1 : i == d
    · simp only [h1, ↓reduceIte]
      exact looseBvars_lift_le val d 0 n hv
    · have hne : i ≠ d := fun h => h1 (beq_iff_eq.mpr h)
      by_cases h2 : i > d <;> simp [h1, h2, looseBvars] <;> omega
  | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
    simp [substAt, looseBvars]
  | pi a b iha ihb | lam a b iha ihb | sigma a b iha ihb | w a b iha ihb | wf _ a b iha ihb =>
    simp only [looseBvars, Nat.max_le] at he
    simp only [substAt, looseBvars, Nat.max_le]
    have hb := ihb (d + 1) (by omega)
    exact ⟨iha d he.1, by omega⟩
  | app a b iha ihb | sum a b iha ihb | refl a b iha ihb | sRefl a b iha ihb | mkSquash a b iha ihb =>
    simp only [looseBvars, Nat.max_le] at he
    simp only [substAt, looseBvars, Nat.max_le]
    exact ⟨iha d he.1, ihb d he.2⟩
  | fst a iha | snd a iha | succ a iha | squash a iha | unsquashEmpty a iha =>
    simp only [looseBvars] at he
    simp only [substAt, looseBvars]
    exact iha d he
  | elimEmpty m s ihm ihs | elimSEmpty m s ihm ihs =>
    simp only [looseBvars, Nat.max_le] at he
    simp only [substAt, looseBvars, Nat.max_le]
    have hm := ihm (d + 1) (by omega)
    exact ⟨by omega, ihs d he.2⟩
  | inl a b c iha ihb ihc | inr a b c iha ihb ihc | id a b c iha ihb ihc | sEq a b c iha ihb ihc =>
    simp only [looseBvars, Nat.max_le] at he
    simp only [substAt, looseBvars, Nat.max_le]
    exact ⟨⟨iha d he.1.1, ihb d he.1.2⟩, ihc d he.2⟩
  | pair a b c f iha ihb ihc ihf | sup a b c f iha ihb ihc ihf | supf _ a b c f iha ihb ihc ihf =>
    simp only [looseBvars, Nat.max_le] at he
    simp only [substAt, looseBvars, Nat.max_le]
    have hb := ihb (d + 1) (by omega)
    exact ⟨⟨iha d he.1.1, by omega⟩, ihc d he.2.1, ihf d he.2.2⟩
  | case m cl cr s ihm ihcl ihcr ihs =>
    simp only [looseBvars, Nat.max_le] at he
    simp only [substAt, looseBvars, Nat.max_le]
    have h1 := ihm (d + 1) (by omega)
    have h2 := ihcl (d + 1) (by omega)
    have h3 := ihcr (d + 1) (by omega)
    exact ⟨⟨by omega, by omega⟩, by omega, ihs d he.2.2⟩
  | elimNat m b st s ihm ihb ihst ihs =>
    simp only [looseBvars, Nat.max_le] at he
    simp only [substAt, looseBvars, Nat.max_le]
    have h1 := ihm (d + 1) (by omega)
    have h3 := ihst (d + 2) (by omega)
    exact ⟨⟨by omega, ihb d he.1.2⟩, by omega, ihs d he.2.2⟩
  | j m b eq ihm ihb iheq =>
    simp only [looseBvars, Nat.max_le] at he
    simp only [substAt, looseBvars, Nat.max_le]
    have h1 := ihm (d + 2) (by omega)
    exact ⟨⟨by omega, ihb d he.1.2⟩, iheq d he.2⟩
  | elimSquash m c s ihm ihc ihs =>
    simp only [looseBvars, Nat.max_le] at he
    simp only [substAt, looseBvars, Nat.max_le]
    have h1 := ihm (d + 1) (by omega)
    have h2 := ihc (d + 1) (by omega)
    exact ⟨⟨by omega, by omega⟩, ihs d he.2⟩
  | elimW m st s ihm ihst ihs | elimWf m st s ihm ihst ihs =>
    simp only [looseBvars, Nat.max_le] at he
    simp only [substAt, looseBvars, Nat.max_le]
    have h1 := ihm (d + 1) (by omega)
    have h2 := ihst (d + 3) (by omega)
    exact ⟨⟨by omega, by omega⟩, ihs d he.2⟩

private theorem looseBvars_subst_le {e val : Expr} {n : Nat}
    (he : looseBvars e ≤ n + 1) (hv : looseBvars val ≤ n) :
    looseBvars (subst e val) ≤ n := by
  simpa [subst] using looseBvars_substAt_le e val 0 n he hv

private theorem looseBvars_subst2_le {e v1 v0 : Expr} {n : Nat}
    (he : looseBvars e ≤ n + 2) (hv1 : looseBvars v1 ≤ n) (hv0 : looseBvars v0 ≤ n) :
    looseBvars (subst2 e v1 v0) ≤ n :=
  looseBvars_subst_le (looseBvars_substAt_le e v1 1 n he hv1) hv0

mutual

private theorem hasType_ty_looseBvars {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {e ty : Expr}
    (h : HasType env ctx e ty) : looseBvars ty ≤ ctx.size := by
  match h with
  | .var hwf hlk =>
    obtain ⟨_, hT⟩ := ctxWF_lookup_hasType hClosed hwf hlk
    exact hasType_looseBvars hT
  | .const _ hget =>
    have hcl := (hClosed _ _ hget).1; omega
  | .sort _ _ | .pi _ _ | .sigma _ _ | .unit _ | .triv _ | .empty _ | .sum _ _
  | .nat _ | .zero _ | .natLit _ | .succ _ | .id _ _ _ | .sEq _ _ _ | .sEmpty _
  | .squash _ | .w _ _ | .wf _ _ _ =>
    simp [looseBvars]
  | .lam ha hb =>
    have h1 := hasType_looseBvars ha
    have h2 := hasType_ty_looseBvars hClosed hb
    simp only [looseBvars, Array.size_push] at h2 ⊢; omega
  | .app hf ha =>
    have h1 := hasType_ty_looseBvars hClosed hf
    simp only [looseBvars, Nat.max_le] at h1
    exact looseBvars_subst_le (by omega) (hasType_looseBvars ha)
  | .pair ha hb _ _ =>
    have h1 := hasType_looseBvars ha
    have h2 := hasType_looseBvars hb
    simp only [looseBvars, Array.size_push] at h2 ⊢; omega
  | .fst hp =>
    have h1 := hasType_ty_looseBvars hClosed hp
    simp only [looseBvars, Nat.max_le] at h1; exact h1.1
  | .snd hp =>
    have h1 := hasType_ty_looseBvars hClosed hp
    simp only [looseBvars, Nat.max_le] at h1
    exact looseBvars_subst_le (by omega) (by simpa [looseBvars] using hasType_looseBvars hp)
  | .elimEmpty hs hm | .elimSEmpty hs hm | .elimNat hm _ _ hs | .case hs hm _ _ | .elimW hs hm _ | .elimWf hs hm _ =>
    have h1 := hasType_looseBvars hm
    simp only [Array.size_push] at h1
    exact looseBvars_subst_le h1 (hasType_looseBvars hs)
  | .inl hl hr _ | .inr hl hr _ =>
    have h1 := hasType_looseBvars hl
    have h2 := hasType_looseBvars hr
    simp only [looseBvars, Nat.max_le]; exact ⟨h1, h2⟩
  | .refl ha hx | .sRefl ha hx =>
    have h1 := hasType_looseBvars ha
    have h2 := hasType_looseBvars hx
    simp only [looseBvars, Nat.max_le]; exact ⟨⟨h1, h2⟩, h2⟩
  | .j heq hm _ =>
    have h1 := hasType_ty_looseBvars hClosed heq
    simp only [looseBvars, Nat.max_le] at h1
    have h2 := hasType_looseBvars hm
    simp only [Array.size_push] at h2
    exact looseBvars_subst2_le h2 h1.2 (hasType_looseBvars heq)
  | .mkSquash ha _ =>
    simpa [looseBvars] using hasType_looseBvars ha
  | .elimSquash hs hm _ =>
    have h1 := hasType_looseBvars hm
    simp only [Array.size_push] at h1
    simpa [looseBvars] using looseBvars_subst_le h1 (hasType_looseBvars hs)
  | .unsquashEmpty _ => simp [looseBvars]
  | .sup hsh hp _ _ | .supf _ hsh hp _ _ =>
    have h1 := hasType_looseBvars hsh
    have h2 := hasType_looseBvars hp
    simp only [looseBvars, Array.size_push] at h2 ⊢; omega
  | .conv _ hEq =>
    exact (defEqTy_looseBvars hClosed hEq).2
termination_by structural h

private theorem defEqTy_looseBvars {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {A B : Expr}
    (h : DefEqTy env ctx A B) : looseBvars A ≤ ctx.size ∧ looseBvars B ≤ ctx.size := by
  match h with
  | .ofSort heq =>
    have ⟨h1, h2⟩ := defEq_reg hClosed heq
    exact ⟨hasType_looseBvars h1, hasType_looseBvars h2⟩
  | .topSort _ => simp [looseBvars]
  | .topPi hd hc _ =>
    have ⟨hd1, hd2⟩ := defEq_reg hClosed hd
    have ⟨hc1, hc2⟩ := defEqTy_looseBvars hClosed hc
    simp only [looseBvars, Array.size_push] at hc1 hc2 ⊢
    have h1 := hasType_looseBvars hd1
    have h2 := hasType_looseBvars hd2
    omega
  | .symm h1 =>
    have ⟨a, b⟩ := defEqTy_looseBvars hClosed h1; exact ⟨b, a⟩
  | .trans h1 h2 =>
    exact ⟨(defEqTy_looseBvars hClosed h1).1, (defEqTy_looseBvars hClosed h2).2⟩

end

/-- Telescopic syntactic substitution for `CtxWF`, `HasType`, `DefEqTy`, `DefEq`. -/
private theorem substs_tele {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx} {γ1 γ2 : Nat → Expr}
    (hSub : SubstConv env Δ Γ γ1 γ2) :
    ∀ (Ξ : List Expr),
      (CtxWF env (pushList Γ Ξ) →
        CtxWF env (pushList Δ (substsList γ1 Ξ))) ∧
      (∀ {e ty : Expr}, HasType env (pushList Γ Ξ) e ty →
        HasType env (pushList Δ (substsList γ1 Ξ)) (substs e (upSubstN Ξ.length γ1)) (substs ty (upSubstN Ξ.length γ1))) ∧
      (∀ {e ty : Expr}, HasType env (pushList Γ Ξ) e ty → IsType env (pushList Γ Ξ) ty →
        DefEq env (pushList Δ (substsList γ1 Ξ)) (substs ty (upSubstN Ξ.length γ1))
          (substs e (upSubstN Ξ.length γ1)) (substs e (upSubstN Ξ.length γ2))) ∧
      (∀ {A B : Expr}, DefEqTy env (pushList Γ Ξ) A B →
        DefEqTy env (pushList Δ (substsList γ1 Ξ))
          (substs A (upSubstN Ξ.length γ1)) (substs B (upSubstN Ξ.length γ2))) ∧
      (∀ {T a b : Expr}, DefEq env (pushList Γ Ξ) T a b →
        DefEq env (pushList Δ (substsList γ1 Ξ)) (substs T (upSubstN Ξ.length γ1))
          (substs a (upSubstN Ξ.length γ1)) (substs b (upSubstN Ξ.length γ1))) ∧
      (∀ {T a b : Expr}, DefEq env (pushList Γ Ξ) T a b → IsType env (pushList Γ Ξ) T →
        DefEq env (pushList Δ (substsList γ1 Ξ)) (substs T (upSubstN Ξ.length γ1))
          (substs a (upSubstN Ξ.length γ1)) (substs b (upSubstN Ξ.length γ2))) := by
  induction hSub with
  | nil hwfΔ γ1 γ2 =>
    intro Ξ
    have hcl_expr : ∀ {m : Nat} {e : Expr} (he : looseBvars e ≤ m) (γ : Nat → Expr),
        substs e (upSubstN m γ) = e := by
      intro m e he γ
      rw [substs_eq_of_looseBvars he (γ2 := Expr.var) (by
        intro i hi
        clear he
        induction m generalizing i with
        | zero => exact absurd hi (Nat.not_lt_zero i)
        | succ n ihn =>
          cases i with
          | zero => rfl
          | succ j => simp [upSubstN, upSubst, consSubst, liftSubst, ihn j (by omega), lift]),
        substs_var]
    have hcl_list : ∀ (L : List Expr), CtxWF env (pushList #[] L) → ∀ γ, substsList γ L = L :=
      list_snoc_rec (fun _ _ => rfl) (fun L x ih hwf γ => by
        rw [pushList_snoc] at hwf
        have hwf' := (ctxWF_push_inv hwf).1
        obtain ⟨_, hxT⟩ := (ctxWF_push_inv hwf).2
        have hlb : looseBvars x ≤ L.length := by simpa [pushList_size] using hasType_looseBvars hxT
        rw [substsList_snoc, ih hwf' γ, hcl_expr hlb γ])
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hwf
      rw [hcl_list Ξ hwf γ1]
      exact weaken_ctxWF hClosed hwf (insertCtx_pushList hwfΔ Ξ hwf)
    · intro e ty ht
      have hwf := hasType_ctxWF ht
      have heB : looseBvars e ≤ Ξ.length := by simpa [pushList_size] using hasType_looseBvars ht
      have htB : looseBvars ty ≤ Ξ.length := by simpa [pushList_size] using hasType_ty_looseBvars hClosed ht
      rw [hcl_list Ξ hwf γ1, hcl_expr heB γ1, hcl_expr htB γ1]
      have hwk := weaken_hasType hClosed ht (insertCtx_pushList hwfΔ Ξ hwf)
      rwa [lift_noop e Δ.size Ξ.length heB, lift_noop ty Δ.size Ξ.length htB] at hwk
    · intro e ty ht _
      have hwf := hasType_ctxWF ht
      have heB : looseBvars e ≤ Ξ.length := by simpa [pushList_size] using hasType_looseBvars ht
      have htB : looseBvars ty ≤ Ξ.length := by simpa [pushList_size] using hasType_ty_looseBvars hClosed ht
      rw [hcl_list Ξ hwf γ1, hcl_expr heB γ1, hcl_expr heB γ2, hcl_expr htB γ1]
      have hwk := weaken_hasType hClosed ht (insertCtx_pushList hwfΔ Ξ hwf)
      rw [lift_noop e Δ.size Ξ.length heB, lift_noop ty Δ.size Ξ.length htB] at hwk
      exact .refl hwk
    · intro A B hT
      have hwf := defEqTy_ctxWF hT
      have ⟨hA, hB⟩ := defEqTy_looseBvars hClosed hT
      simp only [pushList_size, Array.size_empty, Nat.zero_add] at hA hB
      rw [hcl_list Ξ hwf γ1, hcl_expr hA γ1, hcl_expr hB γ2]
      have hwk := weaken_defEqTy hClosed hT (insertCtx_pushList hwfΔ Ξ hwf)
      rwa [lift_noop A Δ.size Ξ.length hA, lift_noop B Δ.size Ξ.length hB] at hwk
    · intro T a b hEq
      have hwf := defEq_ctxWF hEq
      have ⟨ha, hb⟩ := defEq_reg hClosed hEq
      have haB : looseBvars a ≤ Ξ.length := by simpa [pushList_size] using hasType_looseBvars ha
      have hbB : looseBvars b ≤ Ξ.length := by simpa [pushList_size] using hasType_looseBvars hb
      have hTB : looseBvars T ≤ Ξ.length := by simpa [pushList_size] using hasType_ty_looseBvars hClosed ha
      rw [hcl_list Ξ hwf γ1, hcl_expr haB γ1, hcl_expr hbB γ1, hcl_expr hTB γ1]
      have hwk := weaken_defEq hClosed hEq (insertCtx_pushList hwfΔ Ξ hwf)
      rwa [lift_noop a Δ.size Ξ.length haB, lift_noop b Δ.size Ξ.length hbB, lift_noop T Δ.size Ξ.length hTB] at hwk
    · intro T a b hEq _
      have hwf := defEq_ctxWF hEq
      have ⟨ha, hb⟩ := defEq_reg hClosed hEq
      have haB : looseBvars a ≤ Ξ.length := by simpa [pushList_size] using hasType_looseBvars ha
      have hbB : looseBvars b ≤ Ξ.length := by simpa [pushList_size] using hasType_looseBvars hb
      have hTB : looseBvars T ≤ Ξ.length := by simpa [pushList_size] using hasType_ty_looseBvars hClosed ha
      rw [hcl_list Ξ hwf γ1, hcl_expr haB γ1, hcl_expr hbB γ2, hcl_expr hTB γ1]
      have hwk := weaken_defEq hClosed hEq (insertCtx_pushList hwfΔ Ξ hwf)
      rwa [lift_noop a Δ.size Ξ.length haB, lift_noop b Δ.size Ξ.length hbB, lift_noop T Δ.size Ξ.length hTB] at hwk
  | @cons Γ A γ1 γ2 u1 u2 hSub' hu ih =>
    intro Ξ
    have ⟨hu1, hu2⟩ := defEq_reg hClosed hu
    have hsub1 : SubstCtx Δ u1 (substs A γ1) Ξ.length
        (pushList (Δ.push (substs A γ1)) (substsList (upSubst γ1) Ξ))
        (pushList Δ (substsList (consSubst u1 γ1) Ξ)) := substCtx_pushList Ξ γ1
    have hsub2 : SubstCtx Δ u2 (substs A γ1) Ξ.length
        (pushList (Δ.push (substs A γ1)) (substsList (upSubst γ1) Ξ))
        (pushList Δ (substsList (consSubst u2 γ1) Ξ)) := substCtx_pushList Ξ γ1
    have hCtxA : pushList (Γ.push A) Ξ = pushList Γ (A :: Ξ) := rfl
    have ⟨ihWF, ihHT, ihHTc, ihTy, ihEq1, ihEq2⟩ := ih (A :: Ξ)
    have hCtxL1 : pushList Δ (substsList γ1 (A :: Ξ)) = pushList (Δ.push (substs A γ1)) (substsList (upSubst γ1) Ξ) := rfl
    have hupLen : ∀ γ, upSubstN (A :: Ξ).length γ = upSubstN Ξ.length (upSubst γ) := fun γ => by
      simp only [List.length_cons, upSubstN_succ_right]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hwfG
      rw [hCtxA] at hwfG
      have hwf1 := ihWF hwfG
      rw [hCtxL1] at hwf1
      exact substAt_ctxWF hClosed hu1 hwf1 hsub1
    · intro e ty ht
      rw [hCtxA] at ht
      have hUp := ihHT ht
      rw [hCtxL1, hupLen] at hUp
      have h1 := substAt_hasType hClosed hu1 hUp hsub1
      rwa [substAt_substs_upN Ξ.length e u1 γ1, substAt_substs_upN Ξ.length ty u1 γ1] at h1
    · intro e ty ht hty
      rw [hCtxA] at ht hty
      have hEqUp := ihHTc ht hty
      have hTyUp := ihTy hty
      rw [hCtxL1, hupLen, hupLen] at hEqUp
      rw [hCtxL1, hupLen, hupLen] at hTyUp
      have h1 := substAt_defEq hClosed hu1 hEqUp hsub1
      have hty_v := (substAtValCong_defEqTy hClosed hu hsub1 hsub2 hTyUp.isType_left).1
      have h2 := substAtValCong_gen hClosed hu1 hu2 hu hsub1 hsub2 (defEq_reg hClosed hEqUp).2 (.symm hty_v)
      have h3 := DefEq.trans h1 h2
      rwa [substAt_substs_upN Ξ.length ty u1 γ1, substAt_substs_upN Ξ.length e u1 γ1,
           substAt_substs_upN Ξ.length e u2 γ2] at h3
    · intro A' B' hT
      rw [hCtxA] at hT
      have hTUp := ihTy hT
      rw [hCtxL1, hupLen, hupLen] at hTUp
      have h1 := substAt_defEqTy hClosed hu1 hTUp hsub1
      have h2 := (substAtValCong_defEqTy hClosed hu hsub1 hsub2 hTUp).2
      have h3 := DefEqTy.trans h1 h2
      rwa [substAt_substs_upN Ξ.length A' u1 γ1, substAt_substs_upN Ξ.length B' u2 γ2] at h3
    · intro T a b hEq
      rw [hCtxA] at hEq
      have hEqUp := ihEq1 hEq
      rw [hCtxL1, hupLen] at hEqUp
      have h1 := substAt_defEq hClosed hu1 hEqUp hsub1
      rwa [substAt_substs_upN Ξ.length T u1 γ1, substAt_substs_upN Ξ.length a u1 γ1,
           substAt_substs_upN Ξ.length b u1 γ1] at h1
    · intro T a b hEq hT
      rw [hCtxA] at hEq hT
      have hEqUp := ihEq2 hEq hT
      have hTyUp := ihTy hT
      rw [hCtxL1, hupLen, hupLen] at hEqUp
      rw [hCtxL1, hupLen, hupLen] at hTyUp
      have h1 := substAt_defEq hClosed hu1 hEqUp hsub1
      have hty_v := (substAtValCong_defEqTy hClosed hu hsub1 hsub2 hTyUp.isType_left).1
      have h2 := substAtValCong_gen hClosed hu1 hu2 hu hsub1 hsub2 (defEq_reg hClosed hEqUp).2 (.symm hty_v)
      have h3 := DefEq.trans h1 h2
      rwa [substAt_substs_upN Ξ.length T u1 γ1, substAt_substs_upN Ξ.length a u1 γ1,
           substAt_substs_upN Ξ.length b u2 γ2] at h3

theorem substs_hasType {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx} {γ1 γ2 : Nat → Expr}
    (hSub : SubstConv env Δ Γ γ1 γ2) {e ty : Expr} (h : HasType env Γ e ty) :
    HasType env Δ (substs e γ1) (substs ty γ1) :=
  (substs_tele hClosed hSub []).2.1 h

theorem substs_hasType_conv {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx} {γ1 γ2 : Nat → Expr}
    (hSub : SubstConv env Δ Γ γ1 γ2) {e ty : Expr} (h : HasType env Γ e ty) (hty : IsType env Γ ty) :
    DefEq env Δ (substs ty γ1) (substs e γ1) (substs e γ2) :=
  (substs_tele hClosed hSub []).2.2.1 h hty

theorem substs_defEqTy {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx} {γ1 γ2 : Nat → Expr}
    (hSub : SubstConv env Δ Γ γ1 γ2) {A B : Expr} (h : DefEqTy env Γ A B) :
    DefEqTy env Δ (substs A γ1) (substs B γ2) :=
  (substs_tele hClosed hSub []).2.2.2.1 h

theorem substs_defEq_left {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx} {γ1 γ2 : Nat → Expr}
    (hSub : SubstConv env Δ Γ γ1 γ2) {T a b : Expr} (h : DefEq env Γ T a b) :
    DefEq env Δ (substs T γ1) (substs a γ1) (substs b γ1) :=
  (substs_tele hClosed hSub []).2.2.2.2.1 h

theorem substs_defEq {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx} {γ1 γ2 : Nat → Expr}
    (hSub : SubstConv env Δ Γ γ1 γ2) {T a b : Expr} (h : DefEq env Γ T a b) (hT : IsType env Γ T) :
    DefEq env Δ (substs T γ1) (substs a γ1) (substs b γ2) :=
  (substs_tele hClosed hSub []).2.2.2.2.2 h hT

theorem SubstConv.weaken {env : Env} (hClosed : EnvClosed env) {Δ Δ' Γ : Ctx} {k : Nat}
    {γ1 γ2 : Nat → Expr} (hSub : SubstConv env Δ Γ γ1 γ2)
    (hExt : ExtCtx Δ k Δ') (hwf' : CtxWF env Δ') :
    SubstConv env Δ' Γ (liftSubst k γ1) (liftSubst k γ2) := by
  induction hSub with
  | nil _ _ _ => exact .nil hwf' _ _
  | @cons Γ' A γ1' γ2' u1 u2 hSub' hu ih =>
    have h1 := liftCong_ext hClosed hExt hwf' hu
    have h2 : lift (substs A γ1') k 0 = substs A (liftSubst k γ1') := lift_substs A γ1' k 0
    rw [h2] at h1
    have hcons : ∀ u γ, liftSubst k (consSubst u γ) = consSubst (lift u k 0) (liftSubst k γ) := by
      intro u γ; funext i; cases i <;> rfl
    rw [hcons, hcons]
    exact .cons ih h1

theorem SubstConv.up {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx} {A : Expr} {l : Level}
    {γ1 γ2 : Nat → Expr} (hSub : SubstConv env Δ Γ γ1 γ2)
    (hA : HasType env Γ A (.sort l)) :
    SubstConv env (Δ.push (substs A γ1)) (Γ.push A) (upSubst γ1) (upSubst γ2) := by
  have hA1 : HasType env Δ (substs A γ1) (.sort l) := substs_hasType hClosed hSub hA
  have hwf' : CtxWF env (Δ.push (substs A γ1)) := .cons hSub.ctxWF_target hA1
  have hWk := hSub.weaken hClosed (.push (substs A γ1) .zero) hwf'
  have hv0 : DefEq env (Δ.push (substs A γ1)) (substs A (liftSubst 1 γ1)) (.var 0) (.var 0) := by
    have hls : liftSubst 1 γ1 = liftSubstAt 1 0 γ1 := rfl
    rw [hls, ← lift_substs A γ1 1 0]
    exact .refl (.var hwf' (ctx_lookup_push_zero Δ (substs A γ1)))
  exact .cons hWk hv0

theorem SubstConv.symm {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx} {γ1 γ2 : Nat → Expr}
    (hSub : SubstConv env Δ Γ γ1 γ2) (hwfΓ : CtxWF env Γ) :
    SubstConv env Δ Γ γ2 γ1 := by
  induction hSub with
  | nil hwfΔ _ _ => exact .nil hwfΔ _ _
  | @cons Γ' A γ1' γ2' u1 u2 hSub' hu ih =>
    have ⟨hwfΓ', ⟨l, hA⟩⟩ := ctxWF_push_inv hwfΓ
    have hAEq : DefEq env Δ (.sort l) (substs A γ1') (substs A γ2') :=
      substs_hasType_conv hClosed hSub' hA (isType_sort hwfΓ' l)
    exact .cons (ih hwfΓ') (.symm (.conv hu (.ofSort hAEq)))

theorem SubstConv.left_refl {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx} {γ1 γ2 : Nat → Expr}
    (hSub : SubstConv env Δ Γ γ1 γ2) :
    SubstConv env Δ Γ γ1 γ1 := by
  induction hSub with
  | nil hwfΔ _ _ => exact .nil hwfΔ _ _
  | cons _ hu ih => exact .cons ih (.refl (defEq_reg hClosed hu).1)

theorem SubstConv.id {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} (hwf : CtxWF env ctx) :
    SubstConv env ctx ctx Expr.var Expr.var :=
  match hwf with
  | .nil => .nil .nil _ _
  | .cons hwf' ha => by
    have hup := (SubstConv.id hClosed hwf').up hClosed ha
    rwa [substs_var, upSubst_var] at hup
termination_by structural hwf

-- ---- Transitivity of `ExtCtx` ----

theorem extCtx_trans {ctx1 ctx2 ctx3 : Ctx} {k1 k2 : Nat}
    (h1 : ExtCtx ctx1 k1 ctx2) (h2 : ExtCtx ctx2 k2 ctx3) :
    ExtCtx ctx1 (k1 + k2) ctx3 := by
  induction h2 with
  | zero => exact h1
  | push a _ ih => exact .push a ih

theorem lift_lift_zero (e : Expr) (k1 k2 : Nat) :
    lift (lift e k1 0) k2 0 = lift e (k1 + k2) 0 := by
  by_cases h1 : k1 = 0
  · subst h1; simp [lift_zero]
  · by_cases h2 : k2 = 0
    · subst h2; simp [lift_zero]
    · exact lift_lift e k1 k2 0 0 (by omega) (by omega)

theorem lift_lift_one (e : Expr) (k1 k2 : Nat) :
    lift (lift e k1 1) k2 1 = lift e (k1 + k2) 1 := by
  by_cases h1 : k1 = 0
  · subst h1
    have hl0 : ∀ x, lift x 0 1 = x := fun x => by unfold lift; rfl
    simp [hl0]
  · by_cases h2 : k2 = 0
    · subst h2
      have hl0 : ∀ x, lift x 0 1 = x := fun x => by unfold lift; rfl
      simp [hl0]
    · exact lift_lift e k1 k2 1 1 (Nat.le_refl 1) (by omega)

-- ============================================================================
-- Section 3: Stage-`n` Logical Relations `RelTy` / `RelTm` on `(Dn n).α`
-- ============================================================================

/-- `DomPiEq env ctx d1 d2`: `d1` and `d2` are definitionally equal domain types
(under any context extension) admitting `Pi`-congruence over ANY codomain `c`.
Implied by `DefEq env ctx (.sort l) d1 d2`, and closed under symmetry, transitivity,
and weakening without requiring level equality `l1 = l2`. -/
def DomPiEq (env : Env) (ctx : Ctx) (d1 d2 : Expr) : Prop :=
  ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
    (∃ l, HasType env ctx' (lift d1 k 0) (.sort l)) ∧
    (∃ l, HasType env ctx' (lift d2 k 0) (.sort l)) ∧
    DefEqTy env ctx' (lift d1 k 0) (lift d2 k 0) ∧
    (∀ c, IsType env (ctx'.push (lift d1 k 0)) c →
      DefEqTy env ctx' (.pi (lift d1 k 0) c) (.pi (lift d2 k 0) c))

theorem domPiEq_weaken {env : Env} {ctx ctx' : Ctx} {k : Nat} {d1 d2 : Expr}
    (hExt : ExtCtx ctx k ctx') (h : DomPiEq env ctx d1 d2) :
    DomPiEq env ctx' (lift d1 k 0) (lift d2 k 0) := by
  intro k2 ctx2 hExt2 hwf2
  rw [lift_lift_zero, lift_lift_zero]
  exact h (extCtx_trans hExt hExt2) hwf2

private theorem chain_mono_le {A : OmegaCPO} {s : Nat → A.α} (hs : A.Chain s) {i j : Nat} (hij : i ≤ j) :
    A.le (s i) (s j) := by
  induction hij with
  | refl => exact A.le_refl _
  | @step j' _ ih => exact A.le_trans ih (hs j')

private theorem fstF_mono' {A : OmegaCPO} {x y : RawF A} (h : RawF.le x y) :
    A.le (RawF.fstF x) (RawF.fstF y) := by
  cases x with
  | pair _ _ _ => cases y with | pair _ _ _ => exact h.1 | _ => exact False.elim h
  | _ => exact A.bot_le _

private theorem sndF_mono' {A : OmegaCPO} {x y : RawF A} (h : RawF.le x y) :
    A.le (RawF.sndF x) (RawF.sndF y) := by
  cases x with
  | pair _ _ _ => cases y with | pair _ _ _ => exact h.2 | _ => exact False.elim h
  | _ => exact A.bot_le _

private noncomputable def succDHom : ContHom Dom Dom :=
  tag1Hom .succ (ContHom.id Dom)

/-- Stage-`n` continuous vector-length approximation on `(Dn n).α`:
    maps `.pair _ rest _` to `.tag1 .succ (vecLenDn n rest)` and everything else to `.bot`. -/
noncomputable def vecLenDn : (n : Nat) → ContHom (Dn n) (Dn n)
  | 0 => ContHom.id (Dn 0)
  | n + 1 =>
    { fn := fun x => match x with
        | .pair _ rest _ => .tag1 .succ ((vecLenDn n).fn rest)
        | _ => .bot
      mono := fun {x y} hxy => by
        cases x with
        | pair a1 b1 h1 =>
          cases y with
          | pair a2 b2 h2 => exact ⟨rfl, (vecLenDn n).mono hxy.2⟩
          | _ => exact False.elim hxy
        | _ => exact (Dn (n + 1)).bot_le _
      cont := fun s hs => by
        have hch : (Dn (n + 1)).Chain (fun k => match s k with
            | .pair _ rest _ => .tag1 .succ ((vecLenDn n).fn rest)
            | _ => .bot) := fun k => by
          have hk : RawF.le (s k) (s (k + 1)) := hs k
          dsimp only
          cases h1 : s k <;> cases h2 : s (k + 1) <;> rw [h1, h2] at hk
          case pair.pair => exact ⟨rfl, (vecLenDn n).mono hk.2⟩
          all_goals first | exact (Dn (n + 1)).bot_le _ | exact False.elim hk
        apply (Dn (n + 1)).le_antisymm
        · cases hsup : (Dn (n + 1)).sup s with
          | pair a b hne =>
            have hne_s : ∃ k, s k ≠ .bot :=
              Classical.byContradiction fun hall => by
                have hbot : (Dn (n + 1)).sup s = .bot :=
                  (Dn (n + 1)).le_antisymm ((Dn (n + 1)).sup_le s .bot hs fun k => by
                    have hk : s k = .bot := Classical.byContradiction fun h => hall ⟨k, h⟩
                    rw [hk]; exact (Dn (n + 1)).le_refl _) ((Dn (n + 1)).bot_le _)
                rw [hsup] at hbot; cases hbot
            obtain ⟨k0, hk0⟩ := hne_s
            have hle0 := (Dn (n + 1)).le_sup s hs k0
            rw [hsup] at hle0
            cases hsk0 : s k0 with
            | bot => exact absurd hsk0 hk0
            | pair a0 b0 hne0 =>
              have hs_pair : ∀ k, k0 ≤ k → ∃ ak bk hnek, s k = .pair ak bk hnek := fun k hle => by
                have hm : RawF.le (s k0) (s k) := chain_mono_le (A := Dn (n + 1)) hs hle
                rw [hsk0] at hm
                cases hsk : s k <;> rw [hsk] at hm
                case pair => exact ⟨_, _, _, rfl⟩
                all_goals exact False.elim hm
              have hrb : ∀ k, (Dn n).le (RawF.sndF (s k)) b := fun k => by
                have hk := (Dn (n + 1)).le_sup s hs k
                rw [hsup] at hk
                cases hsk : s k <;> rw [hsk] at hk
                case pair => exact hk.2
                all_goals exact (Dn n).bot_le _
              have hb_le : (Dn n).le b ((Dn n).sup (fun k => RawF.sndF (s k))) := by
                have h1 : (Dn (n + 1)).le ((Dn (n + 1)).sup s)
                    (RawF.mkPair ((Dn n).sup (fun k => RawF.fstF (s k))) ((Dn n).sup (fun k => RawF.sndF (s k)))) :=
                  (Dn (n + 1)).sup_le s _ hs (fun k => by
                    cases hsk : s k with
                    | bot => exact (Dn (n + 1)).bot_le _
                    | pair ak bk hnek =>
                      rw [← RawF.mkPair_eq_self ak bk hnek]
                      exact RawF.le_mkPair
                        (by simpa [RawF.fstF, hsk] using (Dn n).le_sup (fun j => RawF.fstF (s j)) (fun j => fstF_mono' (hs j)) k)
                        (by simpa [RawF.sndF, hsk] using (Dn n).le_sup (fun j => RawF.sndF (s j)) (fun j => sndF_mono' (hs j)) k)
                    | _ =>
                      have hk := (Dn (n + 1)).le_sup s hs k
                      rw [hsup, hsk] at hk; exact False.elim hk)
                rw [hsup] at h1
                have h2 := sndF_mono' h1
                rw [RawF.sndF_mkPair] at h2; exact h2
              have hb_eq : b = (Dn n).sup (fun k => RawF.sndF (s k)) :=
                (Dn n).le_antisymm hb_le ((Dn n).sup_le _ b (fun j => sndF_mono' (hs j)) hrb)
              have hv_eq : (vecLenDn n).fn b = (Dn n).sup (fun k => (vecLenDn n).fn (RawF.sndF (s k))) := by
                rw [hb_eq]; exact (vecLenDn n).cont _ (fun j => sndF_mono' (hs j))
              have htag_le : ∀ k, (Dn (n + 1)).le
                  (.tag1 .succ ((vecLenDn n).fn (RawF.sndF (s (k0 + k)))))
                  ((Dn (n + 1)).sup (fun j => match s j with | .pair _ rest _ => .tag1 .succ ((vecLenDn n).fn rest) | _ => .bot)) := by
                intro k
                obtain ⟨ak, bk, hnek, hsk⟩ := hs_pair (k0 + k) (Nat.le_add_right k0 k)
                have hsupj := (Dn (n + 1)).le_sup _ hch (k0 + k)
                simpa [RawF.sndF, hsk] using hsupj
              have h0 := htag_le 0
              cases hsup2 : (Dn (n + 1)).sup (fun j => match s j with | .pair _ rest _ => .tag1 .succ ((vecLenDn n).fn rest) | _ => .bot) with
              | tag1 t2 v2 =>
                rw [hsup2] at h0; obtain ⟨rfl, _⟩ := h0
                refine ⟨rfl, ?_⟩
                rw [hv_eq]
                exact (Dn n).sup_le _ v2 (fun j => (vecLenDn n).mono (sndF_mono' (hs j))) (fun j => by
                  have hj := htag_le j; rw [hsup2] at hj
                  exact (Dn n).le_trans ((vecLenDn n).mono (sndF_mono' (chain_mono_le (A := Dn (n + 1)) hs (Nat.le_add_left j k0)))) hj.2)
              | _ => rw [hsup2] at h0; exact False.elim h0
            | _ => rw [hsk0] at hle0; exact False.elim hle0
          | _ => exact (Dn (n + 1)).bot_le _
        · exact (Dn (n + 1)).sup_le _ _ hch (fun k => by
            have hk : RawF.le (s k) ((Dn (n + 1)).sup s) := (Dn (n + 1)).le_sup s hs k
            cases h1 : s k <;> cases h2 : (Dn (n + 1)).sup s <;> rw [h1, h2] at hk
            case pair.pair => exact ⟨rfl, (vecLenDn n).mono hk.2⟩
            all_goals first | exact (Dn (n + 1)).bot_le _ | exact False.elim hk) }

theorem vecLenDn_p_le : ∀ (n : Nat) (x : (Dn (n + 1)).α),
    (Dn n).le ((vecLenDn n).fn ((epDn n).p.fn x)) ((epDn n).p.fn ((vecLenDn (n + 1)).fn x))
  | 0, _ => trivial
  | n + 1, x => by
    cases x with
    | pair a b hne =>
      simp only [epDn, F_ep, mapRawF, vecLenDn]
      unfold RawF.mkPair
      by_cases hb : (epDn n).p.fn a = (Dn n).bot ∧ (epDn n).p.fn b = (Dn n).bot
      · rw [dite_eq_left hb]; exact (Dn (n + 1)).bot_le _
      · rw [dite_eq_right hb]; exact ⟨rfl, vecLenDn_p_le n b⟩
    | lam f hne =>
      simp only [epDn, F_ep, mapRawF, vecLenDn]
      unfold RawF.mkLam
      by_cases hf : (((epDn n).p.comp f).comp (epDn n).e).fn = fun _ => (Dn n).bot
      · rw [dite_eq_left hf]; exact (Dn (n + 1)).bot_le _
      · rw [dite_eq_right hf]; exact (Dn (n + 1)).bot_le _
    | _ => simp only [epDn, F_ep, mapRawF, vecLenDn]; exact (Dn (n + 1)).bot_le _

theorem vecLenDn_e_eq : ∀ (n : Nat) (x : (Dn n).α),
    (epDn n).e.fn ((vecLenDn n).fn x) = (vecLenDn (n + 1)).fn ((epDn n).e.fn x)
  | 0, _ => rfl
  | n + 1, x => by
    cases x with
    | pair a b hne =>
      simp only [epDn, F_ep, mapRawF, vecLenDn]
      have hne' : ¬ ((epDn n).e.fn a = (Dn (n + 1)).bot ∧ (epDn n).e.fn b = (Dn (n + 1)).bot) := by
        rintro ⟨ha, hb⟩
        have hpa : a = (Dn n).bot := by
          have h := congrArg (epDn n).p.fn ha
          rw [(epDn n).pe, (epDn n).p_strict] at h; exact h
        have hpb : b = (Dn n).bot := by
          have h := congrArg (epDn n).p.fn hb
          rw [(epDn n).pe, (epDn n).p_strict] at h; exact h
        rcases hne with h | h <;> exact h (by assumption)
      unfold RawF.mkPair
      rw [dite_eq_right hne']
      exact congrArg (RawF.tag1 .succ) (vecLenDn_e_eq n b)
    | lam f hne =>
      simp only [epDn, F_ep, mapRawF, vecLenDn]
      unfold RawF.mkLam
      by_cases hf : (((epDn n).e.comp f).comp (epDn n).p).fn = fun _ => (Dn (n + 1)).bot
      · rw [dite_eq_left hf]
      · rw [dite_eq_right hf]
    | _ => simp only [epDn, F_ep, mapRawF, vecLenDn]; rfl

/-- Step-`k` continuous vector-length approximation on `Dom`. -/
noncomputable def vecLenD_k : Nat → ContHom Dom Dom
  | 0 => ContHom.bot Dom Dom
  | k + 1 =>
    { fn := fun x => match unfoldD x with
        | .pair _ rest _ => succD ((vecLenD_k k).fn rest)
        | _ => botD
      mono := fun {x y} hxy => by
        have h : RawF.le (unfoldD x) (unfoldD y) := unfoldHom.mono hxy
        cases hx : unfoldD x <;> cases hy : unfoldD y <;> rw [hx, hy] at h
        case pair.pair => exact succDHom.mono ((vecLenD_k k).mono h.2)
        all_goals first | exact Dom.bot_le _ | exact False.elim h
      cont := fun s hs => by
        have hch : Dom.Chain (fun j => match unfoldD (s j) with
            | .pair _ rest _ => succD ((vecLenD_k k).fn rest)
            | _ => botD) := fun j => by
          have hj : RawF.le (unfoldD (s j)) (unfoldD (s (j + 1))) := unfoldHom.mono (hs j)
          dsimp only
          cases h1 : unfoldD (s j) <;> cases h2 : unfoldD (s (j + 1)) <;> rw [h1, h2] at hj
          case pair.pair => exact succDHom.mono ((vecLenD_k k).mono hj.2)
          all_goals first | exact Dom.bot_le _ | exact False.elim hj
        apply Dom.le_antisymm
        · cases hsup : unfoldD (Dom.sup s) with
          | pair a b hne =>
            have hsup' : (F Dom).sup (fun j => unfoldD (s j)) = .pair a b hne := by
              rw [← unfoldHom.cont s hs]; exact hsup
            have hne_s : ∃ j, unfoldD (s j) ≠ .bot :=
              Classical.byContradiction fun hall => by
                have hbot : (F Dom).sup (fun j => unfoldD (s j)) = .bot :=
                  (F Dom).le_antisymm ((F Dom).sup_le _ .bot (fun j => unfoldHom.mono (hs j)) fun j => by
                    have hj : unfoldD (s j) = .bot := Classical.byContradiction fun h => hall ⟨j, h⟩
                    rw [hj]; exact (F Dom).le_refl _) ((F Dom).bot_le _)
                rw [hsup'] at hbot; cases hbot
            obtain ⟨j0, hj0⟩ := hne_s
            have hle0 : RawF.le (unfoldD (s j0)) ((F Dom).sup (fun j => unfoldD (s j))) :=
              (F Dom).le_sup (fun j => unfoldD (s j)) (fun j => unfoldHom.mono (hs j)) j0
            rw [hsup'] at hle0
            cases hsj0 : unfoldD (s j0) with
            | bot => exact absurd hsj0 hj0
            | pair a0 b0 hne0 =>
              have hs_pair : ∀ j, j0 ≤ j → ∃ aj bj hnej, unfoldD (s j) = .pair aj bj hnej := fun j hle => by
                have hm : RawF.le (unfoldD (s j0)) (unfoldD (s j)) := unfoldHom.mono (chain_mono_le (A := Dom) hs hle)
                rw [hsj0] at hm
                cases hsj : unfoldD (s j) <;> rw [hsj] at hm
                case pair => exact ⟨_, _, _, rfl⟩
                all_goals exact False.elim hm
              have hb_eq : b = Dom.sup (fun j => RawF.sndF (unfoldD (s j))) := by
                apply Dom.le_antisymm
                · have h1 : (F Dom).le ((F Dom).sup (fun j => unfoldD (s j)))
                      (RawF.mkPair (Dom.sup (fun j => RawF.fstF (unfoldD (s j)))) (Dom.sup (fun j => RawF.sndF (unfoldD (s j))))) :=
                    (F Dom).sup_le _ _ (fun j => unfoldHom.mono (hs j)) (fun j => by
                      cases hsj : unfoldD (s j) with
                      | bot => exact (F Dom).bot_le _
                      | pair aj bj hnej =>
                        rw [← RawF.mkPair_eq_self aj bj hnej]
                        exact RawF.le_mkPair
                          (by simpa [RawF.fstF, hsj] using Dom.le_sup (fun i => RawF.fstF (unfoldD (s i))) (fun i => fstF_mono' (unfoldHom.mono (hs i))) j)
                          (by simpa [RawF.sndF, hsj] using Dom.le_sup (fun i => RawF.sndF (unfoldD (s i))) (fun i => sndF_mono' (unfoldHom.mono (hs i))) j)
                      | _ =>
                        have hj : RawF.le (unfoldD (s j)) ((F Dom).sup (fun i => unfoldD (s i))) :=
                          (F Dom).le_sup (fun i => unfoldD (s i)) (fun i => unfoldHom.mono (hs i)) j
                        rw [hsup', hsj] at hj; exact False.elim hj)
                  rw [hsup'] at h1
                  have h2 := sndF_mono' h1
                  rw [RawF.sndF_mkPair] at h2; exact h2
                · exact Dom.sup_le _ b (fun j => sndF_mono' (unfoldHom.mono (hs j))) (fun j => by
                    have hj : RawF.le (unfoldD (s j)) ((F Dom).sup (fun i => unfoldD (s i))) :=
                      (F Dom).le_sup (fun i => unfoldD (s i)) (fun i => unfoldHom.mono (hs i)) j
                    rw [hsup'] at hj
                    cases hsj : unfoldD (s j) <;> rw [hsj] at hj
                    case pair => exact hj.2
                    all_goals exact Dom.bot_le _)
              have hcont : succD ((vecLenD_k k).fn b) =
                  Dom.sup (fun j => succD ((vecLenD_k k).fn (RawF.sndF (unfoldD (s j))))) := by
                rw [hb_eq, (vecLenD_k k).cont _ (fun j => sndF_mono' (unfoldHom.mono (hs j)))]
                exact succDHom.cont _ (fun j => (vecLenD_k k).mono (sndF_mono' (unfoldHom.mono (hs j))))
              dsimp only; rw [hcont]
              exact Dom.sup_le _ _ (fun j => succDHom.mono ((vecLenD_k k).mono (sndF_mono' (unfoldHom.mono (hs j))))) (fun j => by
                obtain ⟨aj, bj, hnej, hsj⟩ := hs_pair (j0 + j) (Nat.le_add_right j0 j)
                have hsupj := Dom.le_sup _ hch (j0 + j)
                have hmono : Dom.le (succD ((vecLenD_k k).fn (RawF.sndF (unfoldD (s j))))) (succD ((vecLenD_k k).fn bj)) := by
                  have h := succDHom.mono ((vecLenD_k k).mono (sndF_mono' (unfoldHom.mono (chain_mono_le (A := Dom) hs (Nat.le_add_left j j0)))))
                  simpa [RawF.sndF, hsj, succDHom, tag1Hom, ContHom.id, succD] using h
                exact Dom.le_trans hmono (by simpa [hsj] using hsupj))
            | _ => rw [hsj0] at hle0; exact False.elim hle0
          | _ => exact Dom.bot_le _
        · exact Dom.sup_le _ _ hch (fun j => by
            have hj : RawF.le (unfoldD (s j)) (unfoldD (Dom.sup s)) := unfoldHom.mono (Dom.le_sup s hs j)
            cases h1 : unfoldD (s j) <;> cases h2 : unfoldD (Dom.sup s) <;> rw [h1, h2] at hj
            case pair.pair => exact succDHom.mono ((vecLenD_k k).mono hj.2)
            all_goals first | exact Dom.bot_le _ | exact False.elim hj) }

theorem vecLenD_k_mono : ∀ k (x : D), Dom.le ((vecLenD_k k).fn x) ((vecLenD_k (k + 1)).fn x)
  | 0, _ => Dom.bot_le _
  | k + 1, x => by
    change Dom.le (match unfoldD x with | .pair _ rest _ => succD ((vecLenD_k k).fn rest) | _ => botD)
      (match unfoldD x with | .pair _ rest _ => succD ((vecLenD_k (k + 1)).fn rest) | _ => botD)
    cases unfoldD x with
    | pair _ rest _ => exact succDHom.mono (vecLenD_k_mono k rest)
    | _ => exact Dom.bot_le _

/-- Continuous vector-length approximation `vecLenD : ContHom Dom Dom`. -/
noncomputable def vecLenDHom : ContHom Dom Dom :=
  ContHom.sup vecLenD_k vecLenD_k_mono

noncomputable abbrev vecLenD (x : D) : D := vecLenDHom.fn x

theorem vecLenD_unfold (x : D) :
    vecLenD x = match unfoldD x with
      | .pair _ rest _ => succD (vecLenD rest)
      | _ => botD := by
  have hsup : vecLenD x = Dom.sup (fun k => (vecLenD_k (k + 1)).fn x) := by
    change Dom.sup (fun k => (vecLenD_k k).fn x) = _
    apply Dom.le_antisymm
    · exact Dom.sup_le _ _ (fun k => vecLenD_k_mono k x) (fun k =>
        Dom.le_trans (vecLenD_k_mono k x) (Dom.le_sup (fun j => (vecLenD_k (j + 1)).fn x) (fun j => vecLenD_k_mono (j + 1) x) k))
    · exact Dom.sup_le _ _ (fun k => vecLenD_k_mono (k + 1) x) (fun k =>
        Dom.le_sup (fun j => (vecLenD_k j).fn x) (fun j => vecLenD_k_mono j x) (k + 1))
  rw [hsup]
  cases hx : unfoldD x with
  | pair _ rest _ =>
    have hfn : (fun k => (vecLenD_k (k + 1)).fn x) = (fun k => succD ((vecLenD_k k).fn rest)) := by
      funext k; simp [vecLenD_k, hx]
    rw [hfn]
    exact (succDHom.cont (fun k => (vecLenD_k k).fn rest) (fun k => vecLenD_k_mono k rest)).symm
  | _ =>
    have hfn : (fun k => (vecLenD_k (k + 1)).fn x) = (fun _ => botD) := by
      funext k; simp [vecLenD_k, hx]
    rw [hfn]
    exact Dom.le_antisymm (Dom.sup_le _ botD (fun _ => Dom.le_refl _) (fun _ => Dom.le_refl _)) (Dom.bot_le _)

theorem vecLenDn_val_le_vecLenD : ∀ (n : Nat) (x : D),
    (Dn n).le ((vecLenDn n).fn (x.val n)) ((vecLenD x).val n)
  | 0, _ => trivial
  | n + 1, x => by
    have hxv : x.val (n + 1) = (F_ep (epDom n)).p.fn (unfoldD x) := by
      have h := congrArg (fun d : D => d.val (n + 1)) (fold_unfold x)
      exact h.symm
    rw [hxv, vecLenD_unfold x]
    cases hx : unfoldD x with
    | pair a rest hne =>
      simp only [F_ep, mapRawF, vecLenDn]
      have hval_succ : (succD (vecLenD rest)).val (n + 1) = .tag1 .succ ((vecLenD rest).val n) := rfl
      rw [hval_succ]
      unfold RawF.mkPair
      by_cases hb : (epDom n).p.fn a = (Dn n).bot ∧ (epDom n).p.fn rest = (Dn n).bot
      · rw [dite_eq_left hb]; exact (Dn (n + 1)).bot_le _
      · rw [dite_eq_right hb]; exact ⟨rfl, vecLenDn_val_le_vecLenD n rest⟩
    | lam f hne =>
      simp only [F_ep, mapRawF, vecLenDn]
      unfold RawF.mkLam
      by_cases hf : (((epDom n).p.comp f).comp (epDom n).e).fn = fun _ => (Dn n).bot
      · rw [dite_eq_left hf]; exact (Dn (n + 1)).bot_le _
      · rw [dite_eq_right hf]; exact (Dn (n + 1)).bot_le _
    | _ => simp only [F_ep, mapRawF, vecLenDn]; exact (Dn (n + 1)).bot_le _

private theorem vecD_eq_bot_of_ne (l : Level) (vA vn : D)
    (h : match unfoldD vn with | .atom .zero => False | .tag1 .succ _ => False | _ => True) :
    vecD l vA vn = botD := by
  unfold vecD vecDHom
  rw [elimNatHom_unfold]
  cases hvn : unfoldD vn with
  | atom t => cases t <;> simp_all
  | tag1 t _ => cases t <;> simp_all
  | _ => rfl

theorem vecLenD_pD_k_vecD_le (l : Level) :
    ∀ k (vA vn x : D), Dom.le (vecLenD ((pD_k k).fn (vecD l vA vn, x))) vn
  | 0, _, _, _ => by
    change Dom.le (vecLenD botD) _
    rw [vecLenD_unfold, unfold_bot]; exact Dom.bot_le _
  | k + 1, vA, vn, x => by
    cases hvn : unfoldD vn with
    | tag1 t vm =>
      cases t with
      | succ =>
        have hvnS : vn = succD vm := by rw [← foldD_unfoldD vn, hvn]; rfl
        subst hvnS
        rw [vecD_succ]
        have hp : (pD_k (k + 1)).fn (sigmaD vA (ContHom.const Dom (vecD l vA vm)), x) =
            pairD ((pD_k k).fn (vA, fstD x)) ((pD_k k).fn (vecD l vA vm, sndD x)) := by
          simp only [pD_k, pDStep, sigmaD, unfold_fold, ContHom.const]
        rw [hp, vecLenD_unfold]
        have hu_pair : unfoldD (pairD ((pD_k k).fn (vA, fstD x)) ((pD_k k).fn (vecD l vA vm, sndD x))) =
            RawF.mkPair ((pD_k k).fn (vA, fstD x)) ((pD_k k).fn (vecD l vA vm, sndD x)) := unfold_fold _
        rw [hu_pair]; unfold RawF.mkPair
        by_cases hb : (pD_k k).fn (vA, fstD x) = Dom.bot ∧ (pD_k k).fn (vecD l vA vm, sndD x) = Dom.bot
        · rw [dite_eq_left hb]; exact Dom.bot_le _
        · rw [dite_eq_right hb]; exact succDHom.mono (vecLenD_pD_k_vecD_le l k vA vm (sndD x))
      | _ =>
        rw [vecD_eq_bot_of_ne l vA vn (by rw [hvn]; trivial)]
        have hp : (pD_k (k + 1)).fn (botD, x) = botD := by simp [pD_k, pDStep, unfold_bot]
        rw [hp, vecLenD_unfold, unfold_bot]; exact Dom.bot_le _
    | atom t =>
      cases t with
      | zero =>
        have hvnZ : vn = zeroD := by rw [← foldD_unfoldD vn, hvn]; rfl
        subst hvnZ
        rw [vecD_zero]
        have hp : (pD_k (k + 1)).fn (unitD l, x) = botD := by simp [pD_k, pDStep, unitD, unfold_fold]
        rw [hp, vecLenD_unfold, unfold_bot]; exact Dom.bot_le _
      | _ =>
        rw [vecD_eq_bot_of_ne l vA vn (by rw [hvn]; trivial)]
        have hp : (pD_k (k + 1)).fn (botD, x) = botD := by simp [pD_k, pDStep, unfold_bot]
        rw [hp, vecLenD_unfold, unfold_bot]; exact Dom.bot_le _
    | _ =>
      rw [vecD_eq_bot_of_ne l vA vn (by rw [hvn]; trivial)]
      have hp : (pD_k (k + 1)).fn (botD, x) = botD := by simp [pD_k, pDStep, unfold_bot]
      rw [hp, vecLenD_unfold, unfold_bot]; exact Dom.bot_le _

theorem vecLenD_pD_vecD_le (l : Level) (vA vn x : D) :
    Dom.le (vecLenD (pD (vecD l vA vn) x)) vn := by
  change Dom.le (vecLenDHom.fn (Dom.sup (fun k => (pD_k k).fn (vecD l vA vn, x)))) vn
  rw [vecLenDHom.cont _ (fun k => pD_k_mono_k k (vecD l vA vn, x))]
  exact Dom.sup_le _ vn (fun k => vecLenDHom.mono (pD_k_mono_k k (vecD l vA vn, x)))
    (fun k => vecLenD_pD_k_vecD_le l k vA vn x)

/-- Stage-`n` pair of logical relations `(RelTy n, RelTm n)` defined by structural
    recursion on `n : Nat`.
    `RelTy n env ctx A B v` relates types `A, B` along `v : (Dn n).α`.
    `RelTm n env ctx T t1 t2 v` relates terms `t1, t2` of type `T` along `v : (Dn n).α`. -/
noncomputable def RelStage : (n : Nat) →
    (Env → Ctx → Expr → Expr → (Dn n).α → Prop) ×
    (Env → Ctx → Expr → Expr → Expr → (Dn n).α → Prop)
  | 0 => (fun _ _ _ _ _ => True, fun _ _ _ _ _ _ => True)
  | n + 1 =>
    let relTyPrev := (RelStage n).1
    let relTmPrev := (RelStage n).2
    let relTyCurr : Env → Ctx → Expr → Expr → (Dn (n + 1)).α → Prop :=
      fun env ctx A B v =>
        match v with
        | .bot => True
        | .atom (.sort l) =>
            TypedReducesTy env ctx A (.sort l) ∧ TypedReducesTy env ctx B (.sort l)
        | .atom (.unit l) =>
            TypedReducesTy env ctx A (.unit l) ∧ TypedReducesTy env ctx B (.unit l)
        | .atom (.empty l) =>
            TypedReducesTy env ctx A (.empty l) ∧ TypedReducesTy env ctx B (.empty l)
        | .atom (.sEmpty l) =>
            TypedReducesTy env ctx A (.sEmpty l) ∧ TypedReducesTy env ctx B (.sEmpty l)
        | .atom .nat =>
            TypedReducesTy env ctx A .nat ∧ TypedReducesTy env ctx B .nat
        | .atom .sEq => True
        | .tag1 .squash a =>
            ∃ a1 a2,
              TypedReducesTy env ctx A (.squash a1) ∧
              TypedReducesTy env ctx B (.squash a2) ∧
              DefEqTy env ctx a1 a2 ∧
              relTyPrev env ctx a1 a2 a
        | .sum a b =>
            ∃ a1 b1 a2 b2,
              TypedReducesTy env ctx A (.sum a1 b1) ∧
              TypedReducesTy env ctx B (.sum a2 b2) ∧
              DefEqTy env ctx A B ∧
              DefEqTy env ctx a1 a2 ∧
              DefEqTy env ctx b1 b2 ∧
              relTyPrev env ctx a1 a2 a ∧
              relTyPrev env ctx b1 b2 b
        | .tri .id a x y =>
            ∃ a1 x1 y1 a2 x2 y2,
              TypedReducesTy env ctx A (.id a1 x1 y1) ∧
              TypedReducesTy env ctx B (.id a2 x2 y2) ∧
              DefEqTy env ctx A B ∧
              DefEqTy env ctx a1 a2 ∧
              DefEq env ctx a1 x1 x2 ∧
              DefEq env ctx a1 y1 y2 ∧
              relTyPrev env ctx a1 a2 a ∧
              relTmPrev env ctx a1 x1 x2 x ∧
              relTmPrev env ctx a1 y1 y2 y
        | .fam .pi a b =>
            ∃ d1 c1 d2 c2,
              TypedReducesTy env ctx A (.pi d1 c1) ∧
              TypedReducesTy env ctx B (.pi d2 c2) ∧
              DefEqTy env ctx A B ∧
              DefEqTy env ctx d1 d2 ∧
              DefEqTy env (ctx.push d1) c1 c2 ∧
              relTyPrev env ctx d1 d2 a ∧
              ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
                ∀ u1 u2 w,
                  DefEq env ctx' (lift d1 k 0) u1 u2 →
                  relTmPrev env ctx' (lift d1 k 0) u1 u2 w →
                  relTyPrev env ctx' (subst (lift c1 k 1) u1) (subst (lift c2 k 1) u2) (b.fn w)
        | .fam .sigma a b =>
            ∃ d1 c1 d2 c2,
              TypedReducesTy env ctx A (.sigma d1 c1) ∧
              TypedReducesTy env ctx B (.sigma d2 c2) ∧
              DefEqTy env ctx A B ∧
              DefEqTy env ctx d1 d2 ∧
              DefEqTy env (ctx.push d1) c1 c2 ∧
              relTyPrev env ctx d1 d2 a ∧
              ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
                ∀ u1 u2 w,
                  DefEq env ctx' (lift d1 k 0) u1 u2 →
                  relTmPrev env ctx' (lift d1 k 0) u1 u2 w →
                  relTyPrev env ctx' (subst (lift c1 k 1) u1) (subst (lift c2 k 1) u2) (b.fn w)
        | .fam .w a b =>
            ∃ s1 p1 s2 p2,
              TypedReducesTy env ctx A (.w s1 p1) ∧
              TypedReducesTy env ctx B (.w s2 p2) ∧
              DefEqTy env ctx A B ∧
              DefEqTy env ctx s1 s2 ∧
              DefEqTy env (ctx.push s1) p1 p2 ∧
              (∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
                ∀ u1 u2, DefEq env ctx' (lift s1 k 0) u1 u2 →
                  DefEqTy env ctx'
                    (.pi (subst (lift p1 k 1) u1) (lift (.w (lift s1 k 0) (lift p1 k 1)) 1 0))
                    (.pi (subst (lift p2 k 1) u2) (lift (.w (lift s2 k 0) (lift p2 k 1)) 1 0))) ∧
              (∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
                ∀ u1 u2, DefEq env ctx' (lift s1 k 0) u1 u2 →
                  DomPiEq env ctx' (subst (lift p1 k 1) u1) (subst (lift p2 k 1) u2)) ∧
              relTyPrev env ctx s1 s2 a ∧
              ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
                ∀ u1 u2 w,
                  DefEq env ctx' (lift s1 k 0) u1 u2 →
                  relTmPrev env ctx' (lift s1 k 0) u1 u2 w →
                  relTyPrev env ctx' (subst (lift p1 k 1) u1) (subst (lift p2 k 1) u2) (b.fn w)
        | .fam (.wf l) a b =>
            ∃ s1 n1 s2 n2,
              l ≠ UInt64.size.toUInt64 - 1 ∧
              TypedReducesTy env ctx A (.wf l s1 n1) ∧
              TypedReducesTy env ctx B (.wf l s2 n2) ∧
              DefEq env ctx (.sort l) s1 s2 ∧
              DefEq env (ctx.push s1) .nat n1 n2 ∧
              relTyPrev env ctx s1 s2 a ∧
              ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
                ∀ u1 u2 w,
                  DefEq env ctx' (lift s1 k 0) u1 u2 →
                  relTmPrev env ctx' (lift s1 k 0) u1 u2 w →
                  relTmPrev env ctx' .nat (subst (lift n1 k 1) u1) (subst (lift n2 k 1) u2) (b.fn w)
        | _ => False
    let relTmCurr : Env → Ctx → Expr → Expr → Expr → (Dn (n + 1)).α → Prop :=
      fun env ctx T t1 t2 v =>
        match v with
        | .bot => True
        -- Type-former values: `RelTm` coincides with `RelTy`
        | .atom (.sort _) | .atom (.unit _) | .atom (.empty _) | .atom (.sEmpty _)
        | .atom .nat | .atom .sEq | .tag1 .squash _ | .sum _ _ | .tri .id _ _ _
        | .fam .pi _ _ | .fam .sigma _ _ | .fam .w _ _ | .fam (.wf _) _ _ =>
            relTyCurr env ctx t1 t2 v
        -- Term values
        | .atom .zero =>
            TypedReducesToZero env ctx t1 ∧ TypedReducesToZero env ctx t2
        | .tag1 .succ k =>
            ∃ k1 k2,
              TypedReducesToSucc env ctx t1 k1 ∧
              TypedReducesToSucc env ctx t2 k2 ∧
              DefEq env ctx .nat k1 k2 ∧
              relTmPrev env ctx .nat k1 k2 k
        | .tag1 .inl a =>
            ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
              ∀ lTy rTy, TypedReducesTy env ctx' (lift T k 0) (.sum lTy rTy) →
                ∃ a1 b1 x1 a2 b2 x2,
                  TypedReduces env ctx' (.sum lTy rTy) (lift t1 k 0) (.inl a1 b1 x1) ∧
                  TypedReduces env ctx' (.sum lTy rTy) (lift t2 k 0) (.inl a2 b2 x2) ∧
                  DefEq env ctx' lTy x1 x2 ∧
                  relTmPrev env ctx' lTy x1 x2 a
        | .tag1 .inr b =>
            ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
              ∀ lTy rTy, TypedReducesTy env ctx' (lift T k 0) (.sum lTy rTy) →
                ∃ a1 b1 y1 a2 b2 y2,
                  TypedReduces env ctx' (.sum lTy rTy) (lift t1 k 0) (.inr a1 b1 y1) ∧
                  TypedReduces env ctx' (.sum lTy rTy) (lift t2 k 0) (.inr a2 b2 y2) ∧
                  DefEq env ctx' rTy y1 y2 ∧
                  relTmPrev env ctx' rTy y1 y2 b
        | .tag1 .refl a =>
            ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
              ∀ aTy x y, TypedReducesTy env ctx' (lift T k 0) (.id aTy x y) →
                ∃ t1' x1 t2' x2,
                  TypedReduces env ctx' (.id aTy x y) (lift t1 k 0) (.refl t1' x1) ∧
                  TypedReduces env ctx' (.id aTy x y) (lift t2 k 0) (.refl t2' x2) ∧
                  DefEq env ctx' aTy x1 x2 ∧
                  DefEq env ctx' aTy x x1 ∧
                  DefEq env ctx' aTy y x1 ∧
                  relTmPrev env ctx' aTy x1 x2 a ∧
                  relTmPrev env ctx' aTy x x1 a ∧
                  relTmPrev env ctx' aTy y x1 a
        | .lam f _ =>
            ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
              ∀ d c, TypedReducesTy env ctx' (lift T k 0) (.pi d c) →
                ∀ u1 u2 w,
                  DefEq env ctx' d u1 u2 →
                  relTmPrev env ctx' d u1 u2 w →
                  relTmPrev env ctx' (subst c u1) (.app (lift t1 k 0) u1) (.app (lift t2 k 0) u2) (f.fn w)
        | .pair a b _ =>
            ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
              ∀ d c, TypedReducesTy env ctx' (lift T k 0) (.sigma d c) →
                relTmPrev env ctx' d (.fst (lift t1 k 0)) (.fst (lift t2 k 0)) a ∧
                relTmPrev env ctx' (subst c (.fst (lift t1 k 0))) (.snd (lift t1 k 0)) (.snd (lift t2 k 0)) b
        | .fam .sup a g =>
            ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
              ∀ shape pos, TypedReducesTy env ctx' (lift T k 0) (.w shape pos) →
                ∃ sh1 p1 x1 f1 sh2 p2 x2 f2,
                  TypedReduces env ctx' (.w shape pos) (lift t1 k 0) (.sup sh1 p1 x1 f1) ∧
                  TypedReduces env ctx' (.w shape pos) (lift t2 k 0) (.sup sh2 p2 x2 f2) ∧
                  DefEq env ctx' shape x1 x2 ∧
                  DefEq env ctx' (.pi (subst pos x1) (lift (.w shape pos) 1 0)) f1 f2 ∧
                  DomPiEq env ctx' (subst p1 x1) (subst pos x1) ∧
                  DomPiEq env ctx' (subst p2 x2) (subst pos x2) ∧
                  relTmPrev env ctx' shape x1 x2 a ∧
                  relTmPrev env ctx' (.pi (subst pos x1) (lift (.w shape pos) 1 0)) f1 f2 (g.fn (Dn n).bot)
        | .tri .supf _ a cs =>
            ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
              ∀ l shape arity, TypedReducesTy env ctx' (lift T k 0) (.wf l shape arity) →
                ∃ sh1 ar1 x1 cs1 sh2 ar2 x2 cs2,
                  TypedReduces env ctx' (.wf l shape arity) (lift t1 k 0) (.supf l sh1 ar1 x1 cs1) ∧
                  TypedReduces env ctx' (.wf l shape arity) (lift t2 k 0) (.supf l sh2 ar2 x2 cs2) ∧
                  DefEq env ctx' shape x1 x2 ∧
                  DefEq env ctx' (mkVec l (.wf l shape arity) (subst arity x1)) cs1 cs2 ∧
                  DefEq env ctx' (.sort l) sh1 shape ∧
                  DefEq env (ctx'.push shape) .nat ar1 arity ∧
                  DefEq env ctx' (.sort l) sh2 shape ∧
                  DefEq env (ctx'.push shape) .nat ar2 arity ∧
                  relTmPrev env ctx' .nat (subst ar1 x1) (subst arity x1) ((vecLenDn n).fn cs) ∧
                  relTmPrev env ctx' .nat (subst ar2 x2) (subst arity x2) ((vecLenDn n).fn cs) ∧
                  relTmPrev env ctx' shape x1 x2 a ∧
                  relTmPrev env ctx' (mkVec l (.wf l shape arity) (subst arity x1)) cs1 cs2 cs
    (relTyCurr, relTmCurr)

noncomputable abbrev RelTy (n : Nat) : Env → Ctx → Expr → Expr → (Dn n).α → Prop :=
  (RelStage n).1

noncomputable abbrev RelTm (n : Nat) : Env → Ctx → Expr → Expr → Expr → (Dn n).α → Prop :=
  (RelStage n).2

-- ---- Downward closure (monotonicity in `v : (Dn n).α`) ----

theorem relStage_mono : ∀ (n : Nat),
    (∀ {env ctx A B} {v1 v2 : (Dn n).α}, (Dn n).le v1 v2 → RelTy n env ctx A B v2 → RelTy n env ctx A B v1) ∧
    (∀ {env ctx T t1 t2} {v1 v2 : (Dn n).α}, (Dn n).le v1 v2 → RelTm n env ctx T t1 t2 v2 → RelTm n env ctx T t1 t2 v1)
  | 0 => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  | n + 1 => by
    have ⟨ihTy, ihTm⟩ := relStage_mono n
    have hTy : ∀ {env ctx A B} {v1 v2 : (Dn (n + 1)).α},
        (Dn (n + 1)).le v1 v2 → RelTy (n + 1) env ctx A B v2 → RelTy (n + 1) env ctx A B v1 := by
      intro env ctx A B v1 v2 hle h2
      cases v1 with
      | bot => trivial
      | atom t1 =>
        cases v2 with
        | atom t2 =>
          have ht : t1 = t2 := hle; subst ht; exact h2
        | _ => exact False.elim hle
      | tag1 t1 a1 =>
        cases v2 with
        | tag1 t2 a2 =>
          obtain ⟨rfl, ha⟩ := hle
          cases t1 with
          | squash =>
            obtain ⟨x1, x2, hr1, hr2, heq, hrel⟩ := h2
            exact ⟨x1, x2, hr1, hr2, heq, ihTy ha hrel⟩
          | _ => exact h2
        | _ => exact False.elim hle
      | sum a1 b1 =>
        cases v2 with
        | sum a2 b2 =>
          obtain ⟨ha, hb⟩ := hle
          obtain ⟨x1, y1, x2, y2, hr1, hr2, hAB, he1, he2, hra, hrb⟩ := h2
          exact ⟨x1, y1, x2, y2, hr1, hr2, hAB, he1, he2, ihTy ha hra, ihTy hb hrb⟩
        | _ => exact False.elim hle
      | tri t1 a1 x1 y1 =>
        cases v2 with
        | tri t2 a2 x2 y2 =>
          obtain ⟨rfl, ha, hx, hy⟩ := hle
          cases t1 with
          | id =>
            obtain ⟨ta1, xa1, ya1, ta2, xa2, ya2, hr1, hr2, hAB, he1, he2, he3, hra, hrx, hry⟩ := h2
            exact ⟨ta1, xa1, ya1, ta2, xa2, ya2, hr1, hr2, hAB, he1, he2, he3, ihTy ha hra, ihTm hx hrx, ihTm hy hry⟩
          | supf => exact h2
        | _ => exact False.elim hle
      | fam t1 a1 b1 =>
        cases v2 with
        | fam t2 a2 b2 =>
          obtain ⟨rfl, ha, hb⟩ := hle
          cases t1 with
          | pi | sigma =>
            obtain ⟨d1, c1, d2, c2, hr1, hr2, hAB, he1, he2, hra, hrb⟩ := h2
            exact ⟨d1, c1, d2, c2, hr1, hr2, hAB, he1, he2, ihTy ha hra,
              fun hExt hwf u1 u2 w hu hru => ihTy (hb w) (hrb hExt hwf u1 u2 w hu hru)⟩
          | w =>
            obtain ⟨s1, p1, s2, p2, hr1, hr2, hAB, he1, he2, hwPi, hdp, hra, hrb⟩ := h2
            exact ⟨s1, p1, s2, p2, hr1, hr2, hAB, he1, he2, hwPi, hdp, ihTy ha hra,
              fun hExt hwf u1 u2 w hu hru => ihTy (hb w) (hrb hExt hwf u1 u2 w hu hru)⟩
          | wf l =>
            obtain ⟨s1, n1, s2, n2, hl, hr1, hr2, he1, he2, hra, hrb⟩ := h2
            exact ⟨s1, n1, s2, n2, hl, hr1, hr2, he1, he2, ihTy ha hra,
              fun hExt hwf u1 u2 w hu hru => ihTm (hb w) (hrb hExt hwf u1 u2 w hu hru)⟩
          | sup => exact h2
        | _ => exact False.elim hle
      | lam _ _ =>
        cases v2 with
        | lam _ _ => exact h2
        | _ => exact False.elim hle
      | pair _ _ _ =>
        cases v2 with
        | pair _ _ _ => exact h2
        | _ => exact False.elim hle
    refine ⟨hTy, ?_⟩
    intro env ctx T t1 t2 v1 v2 hle h2
    cases v1 with
    | bot => trivial
    | atom tx1 =>
      cases v2 with
      | atom tx2 => have ht : tx1 = tx2 := hle; subst ht; exact h2
      | _ => exact False.elim hle
    | tag1 tx1 a1 =>
      cases v2 with
      | tag1 tx2 a2 =>
        obtain ⟨rfl, ha⟩ := hle
        cases tx1 with
        | squash => exact hTy (v1 := .tag1 .squash a1) (v2 := .tag1 .squash a2) ⟨rfl, ha⟩ h2
        | succ =>
          obtain ⟨k1, k2, hr1, hr2, heq, hrk⟩ := h2
          exact ⟨k1, k2, hr1, hr2, heq, ihTm ha hrk⟩
        | inl | inr =>
          intro k ctx' hExt hwf lTy rTy hred
          obtain ⟨x1, y1, z1, x2, y2, z2, hr1, hr2, heq, hrz⟩ := h2 hExt hwf lTy rTy hred
          exact ⟨x1, y1, z1, x2, y2, z2, hr1, hr2, heq, ihTm ha hrz⟩
        | refl =>
          intro k ctx' hExt hwf aTy x y hred
          obtain ⟨x1, z1, x2, z2, hr1, hr2, heq, hlx, hry, hrz, hrl, hrr⟩ := h2 hExt hwf aTy x y hred
          exact ⟨x1, z1, x2, z2, hr1, hr2, heq, hlx, hry, ihTm ha hrz, ihTm ha hrl, ihTm ha hrr⟩
      | _ => exact False.elim hle
    | sum a1 b1 =>
      cases v2 with
      | sum a2 b2 => exact hTy (v1 := .sum a1 b1) (v2 := .sum a2 b2) hle h2
      | _ => exact False.elim hle
    | tri tx1 a1 x1 y1 =>
      cases v2 with
      | tri tx2 a2 x2 y2 =>
        obtain ⟨rfl, ha, hx, hy⟩ := hle
        cases tx1 with
        | id => exact hTy (v1 := .tri .id a1 x1 y1) (v2 := .tri .id a2 x2 y2) ⟨rfl, ha, hx, hy⟩ h2
        | supf =>
          intro k ctx' hExt hwf l sh ar hred
          obtain ⟨s1, ar1, u1, cs1, s2, ar2, u2, cs2, hr1, hr2, he1, he2, hs1, ha1, hs2, ha2, hrn1, hrn2, hru, hrcs⟩ := h2 hExt hwf l sh ar hred
          exact ⟨s1, ar1, u1, cs1, s2, ar2, u2, cs2, hr1, hr2, he1, he2, hs1, ha1, hs2, ha2,
            ihTm ((vecLenDn n).mono hy) hrn1, ihTm ((vecLenDn n).mono hy) hrn2, ihTm hx hru, ihTm hy hrcs⟩
      | _ => exact False.elim hle
    | fam tx1 a1 b1 =>
      cases v2 with
      | fam tx2 a2 b2 =>
        obtain ⟨rfl, ha, hb⟩ := hle
        cases tx1 with
        | sup =>
          intro k ctx' hExt hwf sh pos hred
          obtain ⟨s1, p1, u1, f1, s2, p2, u2, f2, hr1, hr2, he1, he2, hdp1, hdp2, hru, hrf⟩ := h2 hExt hwf sh pos hred
          exact ⟨s1, p1, u1, f1, s2, p2, u2, f2, hr1, hr2, he1, he2, hdp1, hdp2, ihTm ha hru, ihTm (hb _) hrf⟩
        | pi => exact hTy (v1 := .fam .pi a1 b1) (v2 := .fam .pi a2 b2) ⟨rfl, ha, hb⟩ h2
        | sigma => exact hTy (v1 := .fam .sigma a1 b1) (v2 := .fam .sigma a2 b2) ⟨rfl, ha, hb⟩ h2
        | w => exact hTy (v1 := .fam .w a1 b1) (v2 := .fam .w a2 b2) ⟨rfl, ha, hb⟩ h2
        | wf l => exact hTy (v1 := .fam (.wf l) a1 b1) (v2 := .fam (.wf l) a2 b2) ⟨rfl, ha, hb⟩ h2
      | _ => exact False.elim hle
    | lam f1 _ =>
      cases v2 with
      | lam f2 _ =>
        intro k ctx' hExt hwf d c hred u1 u2 w hu hru
        exact ihTm (hle w) (h2 hExt hwf d c hred u1 u2 w hu hru)
      | _ => exact False.elim hle
    | pair a1 b1 _ =>
      cases v2 with
      | pair a2 b2 _ =>
        intro k ctx' hExt hwf d c hred
        have ⟨h1, h2'⟩ := h2 hExt hwf d c hred
        exact ⟨ihTm hle.1 h1, ihTm hle.2 h2'⟩
      | _ => exact False.elim hle

theorem relTy_mono {n : Nat} {env : Env} {ctx : Ctx} {A B : Expr} {v1 v2 : (Dn n).α}
    (hle : (Dn n).le v1 v2) (h : RelTy n env ctx A B v2) : RelTy n env ctx A B v1 :=
  (relStage_mono n).1 hle h

theorem relTm_mono {n : Nat} {env : Env} {ctx : Ctx} {T t1 t2 : Expr} {v1 v2 : (Dn n).α}
    (hle : (Dn n).le v1 v2) (h : RelTm n env ctx T t1 t2 v2) : RelTm n env ctx T t1 t2 v1 :=
  (relStage_mono n).2 hle h

-- ---- Admissibility (closure under ω-chains in `(Dn n).α`) ----

private theorem chain_mono {A : OmegaCPO} {s : Nat → A.α} (hs : A.Chain s)
    {i j : Nat} (hij : i ≤ j) : A.le (s i) (s j) := by
  induction hij with
  | refl => exact A.le_refl _
  | @step k _ ih => exact A.le_trans ih (hs k)

private theorem sup_shift {A : OmegaCPO} (s : Nat → A.α) (hs : A.Chain s) (k0 : Nat) :
    A.sup (fun m => s (k0 + m)) = A.sup s := by
  have hsh : A.Chain (fun m => s (k0 + m)) := fun m => by
    change A.le (s (k0 + m)) (s (k0 + (m + 1)))
    rw [show k0 + (m + 1) = k0 + m + 1 by omega]; exact hs (k0 + m)
  exact A.le_antisymm
    (A.sup_le _ _ hsh (fun m => A.le_sup s hs (k0 + m)))
    (A.sup_le _ _ hs (fun m => A.le_trans (chain_mono hs (Nat.le_add_left m k0)) (A.le_sup _ hsh m)))

/-- Every non-bot element of a chain in `F A` pins the constructor tag of `sup` and all later elements. -/
private theorem rawF_sup_shape {A : OmegaCPO} (s : Nat → RawF A) (hs : (F A).Chain s) :
    ((F A).sup s = .bot) ∨
    (∃ t k0, s k0 = .atom t ∧ (F A).sup s = .atom t) ∨
    (∃ (t : Tag1) (k0 : Nat) (a : Nat → A.α), A.Chain a ∧ (∀ k, s (k0 + k) = .tag1 t (a k)) ∧ (F A).sup s = .tag1 t (A.sup a)) ∨
    (∃ (k0 : Nat) (a b : Nat → A.α), A.Chain a ∧ A.Chain b ∧ (∀ k, s (k0 + k) = .sum (a k) (b k)) ∧
      (F A).sup s = .sum (A.sup a) (A.sup b)) ∨
    (∃ (t : Tag3) (k0 : Nat) (a b c : Nat → A.α), A.Chain a ∧ A.Chain b ∧ A.Chain c ∧
      (∀ k, s (k0 + k) = .tri t (a k) (b k) (c k)) ∧
      (F A).sup s = .tri t (A.sup a) (A.sup b) (A.sup c)) ∨
    (∃ (t : FamTag) (k0 : Nat) (a : Nat → A.α) (b : Nat → ContHom A A), ∃ (hb_ch : ∀ k w, A.le ((b k).fn w) ((b (k + 1)).fn w)),
      A.Chain a ∧ (∀ k, s (k0 + k) = .fam t (a k) (b k)) ∧
      (F A).sup s = .fam t (A.sup a) (ContHom.sup b hb_ch)) ∨
    (∃ (k0 : Nat) (f : Nat → ContHom A A), ∃ (hf_ch : ∀ k w, A.le ((f k).fn w) ((f (k + 1)).fn w)),
      ∃ (hne : ∀ k, (f k).fn ≠ fun _ => A.bot),
      ∃ (hneS : (ContHom.sup f hf_ch).fn ≠ fun _ => A.bot),
      (∀ k, s (k0 + k) = .lam (f k) (hne k)) ∧
      (F A).sup s = .lam (ContHom.sup f hf_ch) hneS) ∨
    (∃ (k0 : Nat) (a b : Nat → A.α), ∃ (hne : ∀ k, a k ≠ A.bot ∨ b k ≠ A.bot),
      ∃ (hneS : A.sup a ≠ A.bot ∨ A.sup b ≠ A.bot),
      A.Chain a ∧ A.Chain b ∧
      (∀ k, s (k0 + k) = .pair (a k) (b k) (hne k)) ∧
      (F A).sup s = .pair (A.sup a) (A.sup b) hneS) := by
  classical
  have hmono : ∀ {i j : Nat}, i ≤ j → RawF.le (s i) (s j) := fun hij => chain_mono (A := F A) hs hij
  by_cases hall : ∀ k, s k = .bot
  · left
    apply (F A).le_antisymm
    · exact (F A).sup_le s .bot hs (fun k => by rw [hall k]; trivial)
    · exact (F A).bot_le _
  · have ⟨k0, hne0⟩ : ∃ k0, s k0 ≠ .bot :=
      Classical.byContradiction fun h => hall fun k =>
        Classical.byContradiction fun hk => h ⟨k, hk⟩
    cases hk0 : s k0 with
    | bot => exact absurd hk0 hne0
    | atom t =>
      right; left; refine ⟨t, k0, hk0, ?_⟩
      apply (F A).le_antisymm
      · exact (F A).sup_le s (.atom t) hs (fun k => by
          by_cases hle : k ≤ k0
          · have h := hmono hle; rw [hk0] at h; exact h
          · have h := hmono (by omega : k0 ≤ k); rw [hk0] at h
            cases hsk : s k <;> rw [hsk] at h <;> simp only [RawF.le] at h
            case atom => subst h; rfl
            all_goals exact False.elim h)
      · rw [← hk0]; exact (F A).le_sup s hs k0
    | tag1 t a0 =>
      have htag : ∀ k, ∃ ak, s (k0 + k) = .tag1 t ak := fun k => by
        have h := hmono (Nat.le_add_right k0 k); rw [hk0] at h
        cases hsk : s (k0 + k) <;> rw [hsk] at h <;> simp only [RawF.le] at h
        case tag1 => obtain ⟨rfl, _⟩ := h; exact ⟨_, rfl⟩
        all_goals exact False.elim h
      let a : Nat → A.α := fun k => Classical.choose (htag k)
      have ha_eq : ∀ k, s (k0 + k) = .tag1 t (a k) := fun k => Classical.choose_spec (htag k)
      have ha_ch : A.Chain a := fun k => by
        have h := hs (k0 + k)
        rw [ha_eq k, show k0 + k + 1 = k0 + (k + 1) by omega, ha_eq (k + 1)] at h
        exact h.2
      right; right; left
      refine ⟨t, k0, a, ha_ch, ha_eq, ?_⟩
      apply (F A).le_antisymm
      · exact (F A).sup_le s (.tag1 t (A.sup a)) hs (fun k => by
          by_cases hle : k ≤ k0
          · have h1 := hmono hle; rw [hk0] at h1
            have h2 : RawF.le (.tag1 t a0) (.tag1 t (A.sup a)) := by
              have h0 := ha_eq 0; rw [Nat.add_zero, hk0] at h0; injection h0 with _ ha0; subst ha0
              exact ⟨rfl, A.le_sup a ha_ch 0⟩
            exact RawF.le_trans h1 h2
          · obtain ⟨j, rfl⟩ : ∃ j, k = k0 + j := ⟨k - k0, by omega⟩
            rw [ha_eq j]; exact ⟨rfl, A.le_sup a ha_ch j⟩)
      · have hle_k : ∀ j, RawF.le (.tag1 t (a j)) ((F A).sup s) := fun j => by
          rw [← ha_eq j]; exact (F A).le_sup s hs (k0 + j)
        cases hsup : (F A).sup s with
        | tag1 ts vs =>
          have h0 := hle_k 0; rw [hsup] at h0; obtain ⟨rfl, _⟩ := h0
          exact ⟨rfl, A.sup_le a vs ha_ch (fun j => by have hj := hle_k j; rw [hsup] at hj; exact hj.2)⟩
        | _ => have h0 := hle_k 0; rw [hsup] at h0; exact False.elim h0
    | sum a0 b0 =>
      have htag : ∀ k, ∃ ak bk, s (k0 + k) = .sum ak bk := fun k => by
        have h := hmono (Nat.le_add_right k0 k); rw [hk0] at h
        cases hsk : s (k0 + k) <;> rw [hsk] at h <;> simp only [RawF.le] at h
        case sum => exact ⟨_, _, rfl⟩
        all_goals exact False.elim h
      let a : Nat → A.α := fun k => Classical.choose (htag k)
      let b : Nat → A.α := fun k => Classical.choose (Classical.choose_spec (htag k))
      have hab_eq : ∀ k, s (k0 + k) = .sum (a k) (b k) := fun k => Classical.choose_spec (Classical.choose_spec (htag k))
      have ha_ch : A.Chain a := fun k => by
        have h := hs (k0 + k); rw [hab_eq k, show k0 + k + 1 = k0 + (k + 1) by omega, hab_eq (k + 1)] at h; exact h.1
      have hb_ch : A.Chain b := fun k => by
        have h := hs (k0 + k); rw [hab_eq k, show k0 + k + 1 = k0 + (k + 1) by omega, hab_eq (k + 1)] at h; exact h.2
      right; right; right; left
      refine ⟨k0, a, b, ha_ch, hb_ch, hab_eq, ?_⟩
      apply (F A).le_antisymm
      · exact (F A).sup_le s (.sum (A.sup a) (A.sup b)) hs (fun k => by
          by_cases hle : k ≤ k0
          · have h1 := hmono hle; rw [hk0] at h1
            have h0 := hab_eq 0; rw [Nat.add_zero, hk0] at h0; injection h0 with ha0 hb0; subst ha0; subst hb0
            exact RawF.le_trans h1 ⟨A.le_sup a ha_ch 0, A.le_sup b hb_ch 0⟩
          · obtain ⟨j, rfl⟩ : ∃ j, k = k0 + j := ⟨k - k0, by omega⟩
            rw [hab_eq j]; exact ⟨A.le_sup a ha_ch j, A.le_sup b hb_ch j⟩)
      · have hle_k : ∀ j, RawF.le (.sum (a j) (b j)) ((F A).sup s) := fun j => by
          rw [← hab_eq j]; exact (F A).le_sup s hs (k0 + j)
        cases hsup : (F A).sup s with
        | sum va vb =>
          exact ⟨A.sup_le a va ha_ch (fun j => by have hj := hle_k j; rw [hsup] at hj; exact hj.1),
                 A.sup_le b vb hb_ch (fun j => by have hj := hle_k j; rw [hsup] at hj; exact hj.2)⟩
        | _ => have h0 := hle_k 0; rw [hsup] at h0; exact False.elim h0
    | tri t a0 b0 c0 =>
      have htag : ∀ k, ∃ ak bk ck, s (k0 + k) = .tri t ak bk ck := fun k => by
        have h := hmono (Nat.le_add_right k0 k); rw [hk0] at h
        cases hsk : s (k0 + k) <;> rw [hsk] at h <;> simp only [RawF.le] at h
        case tri => obtain ⟨rfl, _⟩ := h; exact ⟨_, _, _, rfl⟩
        all_goals exact False.elim h
      let a : Nat → A.α := fun k => Classical.choose (htag k)
      let b : Nat → A.α := fun k => Classical.choose (Classical.choose_spec (htag k))
      let c : Nat → A.α := fun k => Classical.choose (Classical.choose_spec (Classical.choose_spec (htag k)))
      have habc_eq : ∀ k, s (k0 + k) = .tri t (a k) (b k) (c k) :=
        fun k => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (htag k)))
      have ha_ch : A.Chain a := fun k => by
        have h := hs (k0 + k); rw [habc_eq k, show k0 + k + 1 = k0 + (k + 1) by omega, habc_eq (k + 1)] at h; exact h.2.1
      have hb_ch : A.Chain b := fun k => by
        have h := hs (k0 + k); rw [habc_eq k, show k0 + k + 1 = k0 + (k + 1) by omega, habc_eq (k + 1)] at h; exact h.2.2.1
      have hc_ch : A.Chain c := fun k => by
        have h := hs (k0 + k); rw [habc_eq k, show k0 + k + 1 = k0 + (k + 1) by omega, habc_eq (k + 1)] at h; exact h.2.2.2
      right; right; right; right; left
      refine ⟨t, k0, a, b, c, ha_ch, hb_ch, hc_ch, habc_eq, ?_⟩
      apply (F A).le_antisymm
      · exact (F A).sup_le s (.tri t (A.sup a) (A.sup b) (A.sup c)) hs (fun k => by
          by_cases hle : k ≤ k0
          · have h1 := hmono hle; rw [hk0] at h1
            have h0 := habc_eq 0; rw [Nat.add_zero, hk0] at h0; injection h0 with _ ha0 hb0 hc0; subst ha0; subst hb0; subst hc0
            exact RawF.le_trans h1 ⟨rfl, A.le_sup a ha_ch 0, A.le_sup b hb_ch 0, A.le_sup c hc_ch 0⟩
          · obtain ⟨j, rfl⟩ : ∃ j, k = k0 + j := ⟨k - k0, by omega⟩
            rw [habc_eq j]; exact ⟨rfl, A.le_sup a ha_ch j, A.le_sup b hb_ch j, A.le_sup c hc_ch j⟩)
      · have hle_k : ∀ j, RawF.le (.tri t (a j) (b j) (c j)) ((F A).sup s) := fun j => by
          rw [← habc_eq j]; exact (F A).le_sup s hs (k0 + j)
        cases hsup : (F A).sup s with
        | tri ts va vb vc =>
          have h0 := hle_k 0; rw [hsup] at h0; obtain ⟨rfl, _⟩ := h0
          exact ⟨rfl,
            A.sup_le a va ha_ch (fun j => by have hj := hle_k j; rw [hsup] at hj; exact hj.2.1),
            A.sup_le b vb hb_ch (fun j => by have hj := hle_k j; rw [hsup] at hj; exact hj.2.2.1),
            A.sup_le c vc hc_ch (fun j => by have hj := hle_k j; rw [hsup] at hj; exact hj.2.2.2)⟩
        | _ => have h0 := hle_k 0; rw [hsup] at h0; exact False.elim h0
    | fam t a0 b0 =>
      have htag : ∀ k, ∃ ak bk, s (k0 + k) = .fam t ak bk := fun k => by
        have h := hmono (Nat.le_add_right k0 k); rw [hk0] at h
        cases hsk : s (k0 + k) <;> rw [hsk] at h <;> simp only [RawF.le] at h
        case fam => obtain ⟨rfl, _⟩ := h; exact ⟨_, _, rfl⟩
        all_goals exact False.elim h
      let a : Nat → A.α := fun k => Classical.choose (htag k)
      let b : Nat → ContHom A A := fun k => Classical.choose (Classical.choose_spec (htag k))
      have hab_eq : ∀ k, s (k0 + k) = .fam t (a k) (b k) := fun k => Classical.choose_spec (Classical.choose_spec (htag k))
      have ha_ch : A.Chain a := fun k => by
        have h := hs (k0 + k); rw [hab_eq k, show k0 + k + 1 = k0 + (k + 1) by omega, hab_eq (k + 1)] at h; exact h.2.1
      have hb_ch : ∀ k w, A.le ((b k).fn w) ((b (k + 1)).fn w) := fun k w => by
        have h := hs (k0 + k); rw [hab_eq k, show k0 + k + 1 = k0 + (k + 1) by omega, hab_eq (k + 1)] at h; exact h.2.2 w
      right; right; right; right; right; left
      refine ⟨t, k0, a, b, hb_ch, ha_ch, hab_eq, ?_⟩
      apply (F A).le_antisymm
      · exact (F A).sup_le s (.fam t (A.sup a) (ContHom.sup b hb_ch)) hs (fun k => by
          by_cases hle : k ≤ k0
          · have h1 := hmono hle; rw [hk0] at h1
            have h0 := hab_eq 0; rw [Nat.add_zero, hk0] at h0; injection h0 with _ ha0 hb0; subst ha0; subst hb0
            exact RawF.le_trans h1 ⟨rfl, A.le_sup a ha_ch 0, fun w => A.le_sup _ (fun j => hb_ch j w) 0⟩
          · obtain ⟨j, rfl⟩ : ∃ j, k = k0 + j := ⟨k - k0, by omega⟩
            rw [hab_eq j]; exact ⟨rfl, A.le_sup a ha_ch j, fun w => A.le_sup _ (fun m => hb_ch m w) j⟩)
      · have hle_k : ∀ j, RawF.le (.fam t (a j) (b j)) ((F A).sup s) := fun j => by
          rw [← hab_eq j]; exact (F A).le_sup s hs (k0 + j)
        cases hsup : (F A).sup s with
        | fam ts va vb =>
          have h0 := hle_k 0; rw [hsup] at h0; obtain ⟨rfl, _⟩ := h0
          exact ⟨rfl,
            A.sup_le a va ha_ch (fun j => by have hj := hle_k j; rw [hsup] at hj; exact hj.2.1),
            fun w => A.sup_le _ (vb.fn w) (fun j => hb_ch j w) (fun j => by have hj := hle_k j; rw [hsup] at hj; exact hj.2.2 w)⟩
        | _ => have h0 := hle_k 0; rw [hsup] at h0; exact False.elim h0
    | lam f0 hne0 =>
      have htag : ∀ k, ∃ fk hnek, s (k0 + k) = .lam fk hnek := fun k => by
        have h := hmono (Nat.le_add_right k0 k); rw [hk0] at h
        cases hsk : s (k0 + k) <;> rw [hsk] at h <;> simp only [RawF.le] at h
        case lam => exact ⟨_, _, rfl⟩
        all_goals exact False.elim h
      let f : Nat → ContHom A A := fun k => Classical.choose (htag k)
      have hne : ∀ k, (f k).fn ≠ fun _ => A.bot := fun k => Classical.choose (Classical.choose_spec (htag k))
      have hf_eq : ∀ k, s (k0 + k) = .lam (f k) (hne k) := fun k => Classical.choose_spec (Classical.choose_spec (htag k))
      have hf_ch : ∀ k w, A.le ((f k).fn w) ((f (k + 1)).fn w) := fun k w => by
        have h := hs (k0 + k); rw [hf_eq k, show k0 + k + 1 = k0 + (k + 1) by omega, hf_eq (k + 1)] at h; exact h w
      have hneS : (ContHom.sup f hf_ch).fn ≠ fun _ => A.bot := by
        intro heq; apply hne 0; funext w
        have hle := A.le_sup (fun j => (f j).fn w) (fun j => hf_ch j w) 0
        have hw : (ContHom.sup f hf_ch).fn w = A.bot := congrFun heq w
        exact A.le_antisymm (hw ▸ hle) (A.bot_le _)
      right; right; right; right; right; right; left
      refine ⟨k0, f, hf_ch, hne, hneS, hf_eq, ?_⟩
      apply (F A).le_antisymm
      · exact (F A).sup_le s (.lam (ContHom.sup f hf_ch) hneS) hs (fun k => by
          by_cases hle : k ≤ k0
          · have h1 := hmono hle; rw [hk0] at h1
            have h0 := hf_eq 0; rw [Nat.add_zero, hk0] at h0; injection h0 with hf0; subst hf0
            exact RawF.le_trans h1 (fun w => A.le_sup _ (fun j => hf_ch j w) 0)
          · obtain ⟨j, rfl⟩ : ∃ j, k = k0 + j := ⟨k - k0, by omega⟩
            rw [hf_eq j]; exact fun w => A.le_sup _ (fun m => hf_ch m w) j)
      · have hle_k : ∀ j, RawF.le (.lam (f j) (hne j)) ((F A).sup s) := fun j => by
          rw [← hf_eq j]; exact (F A).le_sup s hs (k0 + j)
        cases hsup : (F A).sup s with
        | lam vf _ =>
          exact fun w => A.sup_le _ (vf.fn w) (fun j => hf_ch j w) (fun j => by have hj := hle_k j; rw [hsup] at hj; exact hj w)
        | _ => have h0 := hle_k 0; rw [hsup] at h0; exact False.elim h0
    | pair a0 b0 hne0 =>
      have htag : ∀ k, ∃ ak bk hnek, s (k0 + k) = .pair ak bk hnek := fun k => by
        have h := hmono (Nat.le_add_right k0 k); rw [hk0] at h
        cases hsk : s (k0 + k) <;> rw [hsk] at h <;> simp only [RawF.le] at h
        case pair => exact ⟨_, _, _, rfl⟩
        all_goals exact False.elim h
      let a : Nat → A.α := fun k => Classical.choose (htag k)
      let b : Nat → A.α := fun k => Classical.choose (Classical.choose_spec (htag k))
      have hne : ∀ k, a k ≠ A.bot ∨ b k ≠ A.bot := fun k => Classical.choose (Classical.choose_spec (Classical.choose_spec (htag k)))
      have hab_eq : ∀ k, s (k0 + k) = .pair (a k) (b k) (hne k) :=
        fun k => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (htag k)))
      have ha_ch : A.Chain a := fun k => by
        have h := hs (k0 + k); rw [hab_eq k, show k0 + k + 1 = k0 + (k + 1) by omega, hab_eq (k + 1)] at h; exact h.1
      have hb_ch : A.Chain b := fun k => by
        have h := hs (k0 + k); rw [hab_eq k, show k0 + k + 1 = k0 + (k + 1) by omega, hab_eq (k + 1)] at h; exact h.2
      have hneS : A.sup a ≠ A.bot ∨ A.sup b ≠ A.bot := by
        rcases hne 0 with ha0 | hb0
        · left; intro heq; exact ha0 (A.le_antisymm (heq ▸ A.le_sup a ha_ch 0) (A.bot_le _))
        · right; intro heq; exact hb0 (A.le_antisymm (heq ▸ A.le_sup b hb_ch 0) (A.bot_le _))
      right; right; right; right; right; right; right
      refine ⟨k0, a, b, hne, hneS, ha_ch, hb_ch, hab_eq, ?_⟩
      apply (F A).le_antisymm
      · exact (F A).sup_le s (.pair (A.sup a) (A.sup b) hneS) hs (fun k => by
          by_cases hle : k ≤ k0
          · have h1 := hmono hle; rw [hk0] at h1
            have h0 := hab_eq 0; rw [Nat.add_zero, hk0] at h0; injection h0 with ha0 hb0; subst ha0; subst hb0
            exact RawF.le_trans h1 ⟨A.le_sup a ha_ch 0, A.le_sup b hb_ch 0⟩
          · obtain ⟨j, rfl⟩ : ∃ j, k = k0 + j := ⟨k - k0, by omega⟩
            rw [hab_eq j]; exact ⟨A.le_sup a ha_ch j, A.le_sup b hb_ch j⟩)
      · have hle_k : ∀ j, RawF.le (.pair (a j) (b j) (hne j)) ((F A).sup s) := fun j => by
          rw [← hab_eq j]; exact (F A).le_sup s hs (k0 + j)
        cases hsup : (F A).sup s with
        | pair va vb _ =>
          exact ⟨A.sup_le a va ha_ch (fun j => by have hj := hle_k j; rw [hsup] at hj; exact hj.1),
                 A.sup_le b vb hb_ch (fun j => by have hj := hle_k j; rw [hsup] at hj; exact hj.2)⟩
        | _ => have h0 := hle_k 0; rw [hsup] at h0; exact False.elim h0

theorem relStage_sup : ∀ (n : Nat),
    (∀ {env ctx A B} (s : Nat → (Dn n).α), (Dn n).Chain s →
      (∀ k, RelTy n env ctx A B (s k)) → RelTy n env ctx A B ((Dn n).sup s)) ∧
    (∀ {env ctx T t1 t2} (s : Nat → (Dn n).α), (Dn n).Chain s →
      (∀ k, RelTm n env ctx T t1 t2 (s k)) → RelTm n env ctx T t1 t2 ((Dn n).sup s))
  | 0 => ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩
  | n + 1 => by
    have ⟨ihTy, ihTm⟩ := relStage_sup n
    have hTy : ∀ {env ctx A B} (s : Nat → (Dn (n + 1)).α), (Dn (n + 1)).Chain s →
        (∀ k, RelTy (n + 1) env ctx A B (s k)) → RelTy (n + 1) env ctx A B ((Dn (n + 1)).sup s) := by
      intro env ctx A B s hs hall
      rcases rawF_sup_shape s hs with
        hbot | ⟨t, k0, hk0, hsup⟩ | ⟨t, k0, a, ha_ch, ha_eq, hsup⟩ |
        ⟨k0, a, b, ha_ch, hb_ch, hab_eq, hsup⟩ | ⟨t, k0, a, b, c, ha_ch, hb_ch, hc_ch, habc_eq, hsup⟩ |
        ⟨t, k0, a, b, hb_ch, ha_ch, hab_eq, hsup⟩ | ⟨k0, f, _, hne, hneS, hf_eq, hsup⟩ |
        ⟨k0, a, b, hne, hneS, _, _, hab_eq, hsup⟩
      · change RelTy (n + 1) env ctx A B ((F (Dn n)).sup s); rw [hbot]; trivial
      · change RelTy (n + 1) env ctx A B ((F (Dn n)).sup s); rw [hsup]
        have h0 := hall k0; rw [hk0] at h0; exact h0
      · change RelTy (n + 1) env ctx A B ((F (Dn n)).sup s); rw [hsup]
        cases t with
        | squash =>
          have h0 := hall (k0 + 0); rw [ha_eq 0] at h0
          obtain ⟨a1, a2, hr1, hr2, heq, _⟩ := h0
          refine ⟨a1, a2, hr1, hr2, heq, ihTy a ha_ch (fun k => ?_)⟩
          have hk := hall (k0 + k); rw [ha_eq k] at hk
          obtain ⟨a1', a2', hr1', hr2', _, hrel⟩ := hk
          have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
          have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection h1 with h1; injection h2 with h2; subst h1; subst h2; exact hrel
        | _ => have h0 := hall (k0 + 0); rw [ha_eq 0] at h0; exact h0
      · change RelTy (n + 1) env ctx A B ((F (Dn n)).sup s); rw [hsup]
        have h0 := hall (k0 + 0); rw [hab_eq 0] at h0
        obtain ⟨a1, b1, a2, b2, hr1, hr2, hAB, he1, he2, _, _⟩ := h0
        refine ⟨a1, b1, a2, b2, hr1, hr2, hAB, he1, he2, ihTy a ha_ch (fun k => ?_), ihTy b hb_ch (fun k => ?_)⟩
        · have hk := hall (k0 + k); rw [hab_eq k] at hk
          obtain ⟨a1', b1', a2', b2', hr1', hr2', _, _, _, hra, _⟩ := hk
          have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
          have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection h1 with h1 _; injection h2 with h2 _; subst h1; subst h2; exact hra
        · have hk := hall (k0 + k); rw [hab_eq k] at hk
          obtain ⟨a1', b1', a2', b2', hr1', hr2', _, _, _, _, hrb⟩ := hk
          have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
          have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection h1 with _ h1; injection h2 with _ h2; subst h1; subst h2; exact hrb
      · change RelTy (n + 1) env ctx A B ((F (Dn n)).sup s); rw [hsup]
        cases t with
        | id =>
          have h0 := hall (k0 + 0); rw [habc_eq 0] at h0
          obtain ⟨a1, x1, y1, a2, x2, y2, hr1, hr2, hAB, he1, he2, he3, _, _, _⟩ := h0
          refine ⟨a1, x1, y1, a2, x2, y2, hr1, hr2, hAB, he1, he2, he3,
            ihTy a ha_ch (fun k => ?_), ihTm b hb_ch (fun k => ?_), ihTm c hc_ch (fun k => ?_)⟩
          · have hk := hall (k0 + k); rw [habc_eq k] at hk
            obtain ⟨a1', x1', y1', a2', x2', y2', hr1', hr2', _, _, _, _, hra, _, _⟩ := hk
            have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
            have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
            injection h1 with h1 _ _; injection h2 with h2 _ _; subst h1; subst h2; exact hra
          · have hk := hall (k0 + k); rw [habc_eq k] at hk
            obtain ⟨a1', x1', y1', a2', x2', y2', hr1', hr2', _, _, _, _, _, hrx, _⟩ := hk
            have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
            have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
            injection h1 with h1a h1x _; injection h2 with _ h2x _; subst h1a; subst h1x; subst h2x; exact hrx
          · have hk := hall (k0 + k); rw [habc_eq k] at hk
            obtain ⟨a1', x1', y1', a2', x2', y2', hr1', hr2', _, _, _, _, _, _, hry⟩ := hk
            have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
            have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
            injection h1 with h1a _ h1y; injection h2 with _ _ h2y; subst h1a; subst h1y; subst h2y; exact hry
        | supf => have h0 := hall (k0 + 0); rw [habc_eq 0] at h0; exact h0
      · change RelTy (n + 1) env ctx A B ((F (Dn n)).sup s); rw [hsup]
        cases t with
        | pi | sigma =>
          have h0 := hall (k0 + 0); rw [hab_eq 0] at h0
          obtain ⟨d1, c1, d2, c2, hr1, hr2, hAB, he1, he2, _, _⟩ := h0
          refine ⟨d1, c1, d2, c2, hr1, hr2, hAB, he1, he2, ihTy a ha_ch (fun k => ?_),
            fun hExt hwf u1 u2 w hu hru => ihTy (fun k => (b k).fn w) (fun k => hb_ch k w) (fun k => ?_)⟩
          · have hk := hall (k0 + k); rw [hab_eq k] at hk
            obtain ⟨d1', c1', d2', c2', hr1', hr2', _, _, _, hra, _⟩ := hk
            have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
            have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
            injection h1 with h1 _; injection h2 with h2 _; subst h1; subst h2; exact hra
          · have hk := hall (k0 + k); rw [hab_eq k] at hk
            obtain ⟨d1', c1', d2', c2', hr1', hr2', _, _, _, _, hrb⟩ := hk
            have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
            have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
            injection h1 with h1a h1b; injection h2 with _ h2b; subst h1a; subst h1b; subst h2b
            exact hrb hExt hwf u1 u2 w hu hru
        | w =>
          have h0 := hall (k0 + 0); rw [hab_eq 0] at h0
          obtain ⟨s1, p1, s2, p2, hr1, hr2, hAB, he1, he2, hwPi, hdp, _, _⟩ := h0
          refine ⟨s1, p1, s2, p2, hr1, hr2, hAB, he1, he2, hwPi, hdp, ihTy a ha_ch (fun k => ?_),
            fun hExt hwf u1 u2 w hu hru => ihTy (fun k => (b k).fn w) (fun k => hb_ch k w) (fun k => ?_)⟩
          · have hk := hall (k0 + k); rw [hab_eq k] at hk
            obtain ⟨s1', p1', s2', p2', hr1', hr2', _, _, _, _, _, hra, _⟩ := hk
            have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
            have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
            injection h1 with h1 _; injection h2 with h2 _; subst h1; subst h2; exact hra
          · have hk := hall (k0 + k); rw [hab_eq k] at hk
            obtain ⟨s1', p1', s2', p2', hr1', hr2', _, _, _, _, _, _, hrb⟩ := hk
            have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
            have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
            injection h1 with h1a h1b; injection h2 with _ h2b; subst h1a; subst h1b; subst h2b
            exact hrb hExt hwf u1 u2 w hu hru
        | wf l =>
          have h0 := hall (k0 + 0); rw [hab_eq 0] at h0
          obtain ⟨s1, n1, s2, n2, hl, hr1, hr2, he1, he2, _, _⟩ := h0
          refine ⟨s1, n1, s2, n2, hl, hr1, hr2, he1, he2, ihTy a ha_ch (fun k => ?_),
            fun hExt hwf u1 u2 w hu hru => ihTm (fun k => (b k).fn w) (fun k => hb_ch k w) (fun k => ?_)⟩
          · have hk := hall (k0 + k); rw [hab_eq k] at hk
            obtain ⟨s1', n1', s2', n2', _, hr1', hr2', _, _, hra, _⟩ := hk
            have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
            have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
            injection h1 with _ h1 _; injection h2 with _ h2 _; subst h1; subst h2; exact hra
          · have hk := hall (k0 + k); rw [hab_eq k] at hk
            obtain ⟨s1', n1', s2', n2', _, hr1', hr2', _, _, _, hrb⟩ := hk
            have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
            have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
            injection h1 with _ h1a h1b; injection h2 with _ _ h2b; subst h1a; subst h1b; subst h2b
            exact hrb hExt hwf u1 u2 w hu hru
        | sup => have h0 := hall (k0 + 0); rw [hab_eq 0] at h0; exact h0
      · change RelTy (n + 1) env ctx A B ((F (Dn n)).sup s); rw [hsup]
        have h0 := hall (k0 + 0); rw [hf_eq 0] at h0; exact h0
      · change RelTy (n + 1) env ctx A B ((F (Dn n)).sup s); rw [hsup]
        have h0 := hall (k0 + 0); rw [hab_eq 0] at h0; exact h0
    refine ⟨hTy, ?_⟩
    intro env ctx T t1 t2 s hs hall
    rcases rawF_sup_shape s hs with
      hbot | ⟨t, k0, hk0, hsup⟩ | ⟨t, k0, a, ha_ch, ha_eq, hsup⟩ |
      ⟨k0, a, b, ha_ch, hb_ch, hab_eq, hsup⟩ | ⟨t, k0, a, b, c, ha_ch, hb_ch, hc_ch, habc_eq, hsup⟩ |
      ⟨t, k0, a, b, hb_ch, ha_ch, hab_eq, hsup⟩ | ⟨k0, f, hf_ch, hne, hneS, hf_eq, hsup⟩ |
      ⟨k0, a, b, hne, hneS, ha_ch, hb_ch, hab_eq, hsup⟩
    · change RelTm (n + 1) env ctx T t1 t2 ((F (Dn n)).sup s); rw [hbot]; trivial
    · change RelTm (n + 1) env ctx T t1 t2 ((F (Dn n)).sup s); rw [hsup]
      have h0 := hall k0; rw [hk0] at h0; exact h0
    · change RelTm (n + 1) env ctx T t1 t2 ((F (Dn n)).sup s); rw [hsup]
      cases t with
      | squash =>
        have hty : ∀ k, RelTy (n + 1) env ctx t1 t2 (s (k0 + k)) := fun k => by
          have hk := hall (k0 + k); rw [ha_eq k] at hk ⊢; exact hk
        have h0 := hty 0; rw [ha_eq 0] at h0
        obtain ⟨a1, a2, hr1, hr2, heq, _⟩ := h0
        refine ⟨a1, a2, hr1, hr2, heq, ihTy a ha_ch (fun k => ?_)⟩
        have hk := hty k; rw [ha_eq k] at hk
        obtain ⟨a1', a2', hr1', hr2', _, hra⟩ := hk
        have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
        have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
        injection h1 with h1; injection h2 with h2; subst h1; subst h2; exact hra
      | succ =>
        have h0 := hall (k0 + 0); rw [ha_eq 0] at h0
        obtain ⟨j1, j2, hr1, hr2, heq, _⟩ := h0
        refine ⟨j1, j2, hr1, hr2, heq, ihTm a ha_ch (fun k => ?_)⟩
        have hk := hall (k0 + k); rw [ha_eq k] at hk
        obtain ⟨j1', j2', hr1', hr2', _, hrj⟩ := hk
        have h1 := typedReducesToSucc_det hr1 hr1'
        have h2 := typedReducesToSucc_det hr2 hr2'
        subst h1; subst h2; exact hrj
      | inl =>
        intro k ctx' hExt hwf lTy rTy hred
        have h0 := hall (k0 + 0); rw [ha_eq 0] at h0
        obtain ⟨a1, b1, x1, a2, b2, x2, hr1, hr2, heq, _⟩ := h0 hExt hwf lTy rTy hred
        refine ⟨a1, b1, x1, a2, b2, x2, hr1, hr2, heq, ihTm a ha_ch (fun m => ?_)⟩
        have hm := hall (k0 + m); rw [ha_eq m] at hm
        obtain ⟨a1', b1', x1', a2', b2', x2', hr1', hr2', _, hrx⟩ := hm hExt hwf lTy rTy hred
        have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
        have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
        injection h1 with _ _ h1; injection h2 with _ _ h2; subst h1; subst h2; exact hrx
      | inr =>
        intro k ctx' hExt hwf lTy rTy hred
        have h0 := hall (k0 + 0); rw [ha_eq 0] at h0
        obtain ⟨a1, b1, y1, a2, b2, y2, hr1, hr2, heq, _⟩ := h0 hExt hwf lTy rTy hred
        refine ⟨a1, b1, y1, a2, b2, y2, hr1, hr2, heq, ihTm a ha_ch (fun m => ?_)⟩
        have hm := hall (k0 + m); rw [ha_eq m] at hm
        obtain ⟨a1', b1', y1', a2', b2', y2', hr1', hr2', _, hry⟩ := hm hExt hwf lTy rTy hred
        have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
        have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
        injection h1 with _ _ h1; injection h2 with _ _ h2; subst h1; subst h2; exact hry
      | refl =>
        intro k ctx' hExt hwf aTy x y hred
        have h0 := hall (k0 + 0); rw [ha_eq 0] at h0
        obtain ⟨t1', x1, t2', x2, hr1, hr2, heq, hlx, hry, _, _, _⟩ := h0 hExt hwf aTy x y hred
        refine ⟨t1', x1, t2', x2, hr1, hr2, heq, hlx, hry,
          ihTm a ha_ch (fun m => ?_), ihTm a ha_ch (fun m => ?_), ihTm a ha_ch (fun m => ?_)⟩
        · have hm := hall (k0 + m); rw [ha_eq m] at hm
          obtain ⟨t1'', x1', t2'', x2', hr1', hr2', _, _, _, hrx, _, _⟩ := hm hExt hwf aTy x y hred
          have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
          have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection h1 with _ h1; injection h2 with _ h2; subst h1; subst h2; exact hrx
        · have hm := hall (k0 + m); rw [ha_eq m] at hm
          obtain ⟨t1'', x1', t2'', x2', hr1', hr2', _, _, _, _, hrl, _⟩ := hm hExt hwf aTy x y hred
          have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
          injection h1 with _ h1; subst h1; exact hrl
        · have hm := hall (k0 + m); rw [ha_eq m] at hm
          obtain ⟨t1'', x1', t2'', x2', hr1', hr2', _, _, _, _, _, hrr⟩ := hm hExt hwf aTy x y hred
          have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
          injection h1 with _ h1; subst h1; exact hrr
    · have hsh : (Dn (n + 1)).Chain (fun m => s (k0 + m)) := fun m => by
        change (Dn (n + 1)).le (s (k0 + m)) (s (k0 + (m + 1)))
        rw [show k0 + (m + 1) = k0 + m + 1 by omega]; exact hs (k0 + m)
      have hty : RelTy (n + 1) env ctx t1 t2 ((F (Dn n)).sup (fun m => s (k0 + m))) :=
        hTy (fun m => s (k0 + m)) hsh
          (fun m => by have hm := hall (k0 + m); rw [hab_eq m] at hm ⊢; exact hm)
      rw [sup_shift (A := F (Dn n)) s hs k0, hsup] at hty
      change RelTm (n + 1) env ctx T t1 t2 ((F (Dn n)).sup s); rw [hsup]; exact hty
    · change RelTm (n + 1) env ctx T t1 t2 ((F (Dn n)).sup s); rw [hsup]
      cases t with
      | id =>
        have hsh : (Dn (n + 1)).Chain (fun m => s (k0 + m)) := fun m => by
          change (Dn (n + 1)).le (s (k0 + m)) (s (k0 + (m + 1)))
          rw [show k0 + (m + 1) = k0 + m + 1 by omega]; exact hs (k0 + m)
        have hty : RelTy (n + 1) env ctx t1 t2 ((F (Dn n)).sup (fun m => s (k0 + m))) :=
          hTy (fun m => s (k0 + m)) hsh
            (fun m => by have hm := hall (k0 + m); rw [habc_eq m] at hm ⊢; exact hm)
        rw [sup_shift (A := F (Dn n)) s hs k0, hsup] at hty; exact hty
      | supf =>
        intro k ctx' hExt hwf l sh ar hred
        have h0 := hall (k0 + 0); rw [habc_eq 0] at h0
        obtain ⟨s1, ar1, u1, cs1, s2, ar2, u2, cs2, hr1, hr2, he1, he2, hs1, ha1, hs2, ha2, _, _, _, _⟩ := h0 hExt hwf l sh ar hred
        refine ⟨s1, ar1, u1, cs1, s2, ar2, u2, cs2, hr1, hr2, he1, he2, hs1, ha1, hs2, ha2,
          ?_, ?_, ihTm b hb_ch (fun m => ?_), ihTm c hc_ch (fun m => ?_)⟩
        · rw [(vecLenDn n).cont c hc_ch]
          refine ihTm (fun m => (vecLenDn n).fn (c m)) (fun m => (vecLenDn n).mono (hc_ch m)) (fun m => ?_)
          have hm := hall (k0 + m); rw [habc_eq m] at hm
          obtain ⟨s1', ar1', u1', cs1', s2', ar2', u2', cs2', hr1', hr2', _, _, _, _, _, _, hrn1, _, _, _⟩ := hm hExt hwf l sh ar hred
          have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
          injection h1 with _ _ h1a h1u _; subst h1a; subst h1u; exact hrn1
        · rw [(vecLenDn n).cont c hc_ch]
          refine ihTm (fun m => (vecLenDn n).fn (c m)) (fun m => (vecLenDn n).mono (hc_ch m)) (fun m => ?_)
          have hm := hall (k0 + m); rw [habc_eq m] at hm
          obtain ⟨s1', ar1', u1', cs1', s2', ar2', u2', cs2', hr1', hr2', _, _, _, _, _, _, _, hrn2, _, _⟩ := hm hExt hwf l sh ar hred
          have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection h2 with _ _ h2a h2u _; subst h2a; subst h2u; exact hrn2
        · have hm := hall (k0 + m); rw [habc_eq m] at hm
          obtain ⟨s1', ar1', u1', cs1', s2', ar2', u2', cs2', hr1', hr2', _, _, _, _, _, _, _, _, hru, _⟩ := hm hExt hwf l sh ar hred
          have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
          have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection h1 with _ _ _ h1 _; injection h2 with _ _ _ h2 _; subst h1; subst h2; exact hru
        · have hm := hall (k0 + m); rw [habc_eq m] at hm
          obtain ⟨s1', ar1', u1', cs1', s2', ar2', u2', cs2', hr1', hr2', _, _, _, _, _, _, _, _, _, hrcs⟩ := hm hExt hwf l sh ar hred
          have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
          have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection h1 with _ _ _ h1u h1c; injection h2 with _ _ _ _ h2c; subst h1u; subst h1c; subst h2c; exact hrcs
    · change RelTm (n + 1) env ctx T t1 t2 ((F (Dn n)).sup s); rw [hsup]
      cases t with
      | sup =>
        intro k ctx' hExt hwf sh pos hred
        have h0 := hall (k0 + 0); rw [hab_eq 0] at h0
        obtain ⟨s1, p1, u1, f1, s2, p2, u2, f2, hr1, hr2, he1, he2, hdp1, hdp2, _, _⟩ := h0 hExt hwf sh pos hred
        refine ⟨s1, p1, u1, f1, s2, p2, u2, f2, hr1, hr2, he1, he2, hdp1, hdp2,
          ihTm a ha_ch (fun m => ?_), ihTm (fun m => (b m).fn (Dn n).bot) (fun m => hb_ch m _) (fun m => ?_)⟩
        · have hm := hall (k0 + m); rw [hab_eq m] at hm
          obtain ⟨s1', p1', u1', f1', s2', p2', u2', f2', hr1', hr2', _, _, _, _, hru, _⟩ := hm hExt hwf sh pos hred
          have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
          have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection h1 with _ _ h1 _; injection h2 with _ _ h2 _; subst h1; subst h2; exact hru
        · have hm := hall (k0 + m); rw [hab_eq m] at hm
          obtain ⟨s1', p1', u1', f1', s2', p2', u2', f2', hr1', hr2', _, _, _, _, _, hrf⟩ := hm hExt hwf sh pos hred
          have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
          have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection h1 with _ _ h1u h1f; injection h2 with _ _ _ h2f; subst h1u; subst h1f; subst h2f; exact hrf
      | _ =>
        have hsh : (Dn (n + 1)).Chain (fun m => s (k0 + m)) := fun m => by
          change (Dn (n + 1)).le (s (k0 + m)) (s (k0 + (m + 1)))
          rw [show k0 + (m + 1) = k0 + m + 1 by omega]; exact hs (k0 + m)
        have hty : RelTy (n + 1) env ctx t1 t2 ((F (Dn n)).sup (fun m => s (k0 + m))) :=
          hTy (fun m => s (k0 + m)) hsh
            (fun m => by have hm := hall (k0 + m); rw [hab_eq m] at hm ⊢; exact hm)
        rw [sup_shift (A := F (Dn n)) s hs k0, hsup] at hty; exact hty
    · change RelTm (n + 1) env ctx T t1 t2 ((F (Dn n)).sup s); rw [hsup]
      intro k ctx' hExt hwf d c hred u1 u2 w hu hru
      exact ihTm (fun m => (f m).fn w) (fun m => hf_ch m w) (fun m => by
        have hm := hall (k0 + m); rw [hf_eq m] at hm
        exact hm hExt hwf d c hred u1 u2 w hu hru)
    · change RelTm (n + 1) env ctx T t1 t2 ((F (Dn n)).sup s); rw [hsup]
      intro k ctx' hExt hwf d c hred
      refine ⟨ihTm a ha_ch (fun m => ?_), ihTm b hb_ch (fun m => ?_)⟩
      · have hm := hall (k0 + m); rw [hab_eq m] at hm; exact (hm hExt hwf d c hred).1
      · have hm := hall (k0 + m); rw [hab_eq m] at hm; exact (hm hExt hwf d c hred).2

theorem relTy_sup {n : Nat} {env : Env} {ctx : Ctx} {A B : Expr} (s : Nat → (Dn n).α)
    (hs : (Dn n).Chain s) (h : ∀ k, RelTy n env ctx A B (s k)) : RelTy n env ctx A B ((Dn n).sup s) :=
  (relStage_sup n).1 s hs h

theorem relTm_sup {n : Nat} {env : Env} {ctx : Ctx} {T t1 t2 : Expr} (s : Nat → (Dn n).α)
    (hs : (Dn n).Chain s) (h : ∀ k, RelTm n env ctx T t1 t2 (s k)) : RelTm n env ctx T t1 t2 ((Dn n).sup s) :=
  (relStage_sup n).2 s hs h

-- ---- EP-invariance (`(epDn n).p` and `(epDn n).e`) ----

theorem relStage_ep : ∀ (n : Nat),
    (∀ {env ctx A B} {v : (Dn (n + 1)).α}, RelTy (n + 1) env ctx A B v → RelTy n env ctx A B ((epDn n).p.fn v)) ∧
    (∀ {env ctx A B} {v : (Dn n).α}, RelTy n env ctx A B v → RelTy (n + 1) env ctx A B ((epDn n).e.fn v)) ∧
    (∀ {env ctx T t1 t2} {v : (Dn (n + 1)).α}, RelTm (n + 1) env ctx T t1 t2 v → RelTm n env ctx T t1 t2 ((epDn n).p.fn v)) ∧
    (∀ {env ctx T t1 t2} {v : (Dn n).α}, RelTm n env ctx T t1 t2 v → RelTm (n + 1) env ctx T t1 t2 ((epDn n).e.fn v))
  | 0 => ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
  | n + 1 => by
    have ⟨ihTyP, ihTyE, ihTmP, ihTmE⟩ := relStage_ep n
    have hTyP : ∀ {env ctx A B} {v : (Dn (n + 2)).α},
        RelTy (n + 2) env ctx A B v → RelTy (n + 1) env ctx A B ((epDn (n + 1)).p.fn v) := by
      intro env ctx A B v hv
      cases v with
      | bot => trivial
      | atom t => cases t <;> exact hv
      | tag1 t a =>
        cases t with
        | squash =>
          obtain ⟨a1, a2, hr1, hr2, heq, hra⟩ := hv
          exact ⟨a1, a2, hr1, hr2, heq, ihTyP hra⟩
        | _ => exact hv
      | sum a b =>
        obtain ⟨a1, b1, a2, b2, hr1, hr2, hAB, he1, he2, hra, hrb⟩ := hv
        exact ⟨a1, b1, a2, b2, hr1, hr2, hAB, he1, he2, ihTyP hra, ihTyP hrb⟩
      | tri t a x y =>
        cases t with
        | id =>
          obtain ⟨a1, x1, y1, a2, x2, y2, hr1, hr2, hAB, he1, he2, he3, hra, hrx, hry⟩ := hv
          exact ⟨a1, x1, y1, a2, x2, y2, hr1, hr2, hAB, he1, he2, he3, ihTyP hra, ihTmP hrx, ihTmP hry⟩
        | supf => exact hv
      | fam t a b =>
        cases t with
        | pi | sigma =>
          obtain ⟨d1, c1, d2, c2, hr1, hr2, hAB, he1, he2, hra, hrb⟩ := hv
          exact ⟨d1, c1, d2, c2, hr1, hr2, hAB, he1, he2, ihTyP hra,
            fun hExt hwf u1 u2 w hu hru => ihTyP (hrb hExt hwf u1 u2 _ hu (ihTmE hru))⟩
        | w =>
          obtain ⟨s1, p1, s2, p2, hr1, hr2, hAB, he1, he2, hwPi, hdp, hra, hrb⟩ := hv
          exact ⟨s1, p1, s2, p2, hr1, hr2, hAB, he1, he2, hwPi, hdp, ihTyP hra,
            fun hExt hwf u1 u2 w hu hru => ihTyP (hrb hExt hwf u1 u2 _ hu (ihTmE hru))⟩
        | wf l =>
          obtain ⟨s1, n1, s2, n2, hl, hr1, hr2, he1, he2, hra, hrb⟩ := hv
          exact ⟨s1, n1, s2, n2, hl, hr1, hr2, he1, he2, ihTyP hra,
            fun hExt hwf u1 u2 w hu hru => ihTmP (hrb hExt hwf u1 u2 _ hu (ihTmE hru))⟩
        | sup => exact hv
      | lam _ _ => exact False.elim hv
      | pair _ _ _ => exact False.elim hv
    have hTyE : ∀ {env ctx A B} {v : (Dn (n + 1)).α},
        RelTy (n + 1) env ctx A B v → RelTy (n + 2) env ctx A B ((epDn (n + 1)).e.fn v) := by
      intro env ctx A B v hv
      cases v with
      | bot => trivial
      | atom t => cases t <;> exact hv
      | tag1 t a =>
        cases t with
        | squash =>
          obtain ⟨a1, a2, hr1, hr2, heq, hra⟩ := hv
          exact ⟨a1, a2, hr1, hr2, heq, ihTyE hra⟩
        | _ => exact hv
      | sum a b =>
        obtain ⟨a1, b1, a2, b2, hr1, hr2, hAB, he1, he2, hra, hrb⟩ := hv
        exact ⟨a1, b1, a2, b2, hr1, hr2, hAB, he1, he2, ihTyE hra, ihTyE hrb⟩
      | tri t a x y =>
        cases t with
        | id =>
          obtain ⟨a1, x1, y1, a2, x2, y2, hr1, hr2, hAB, he1, he2, he3, hra, hrx, hry⟩ := hv
          exact ⟨a1, x1, y1, a2, x2, y2, hr1, hr2, hAB, he1, he2, he3, ihTyE hra, ihTmE hrx, ihTmE hry⟩
        | supf => exact hv
      | fam t a b =>
        cases t with
        | pi | sigma =>
          obtain ⟨d1, c1, d2, c2, hr1, hr2, hAB, he1, he2, hra, hrb⟩ := hv
          exact ⟨d1, c1, d2, c2, hr1, hr2, hAB, he1, he2, ihTyE hra,
            fun hExt hwf u1 u2 w hu hru => ihTyE (hrb hExt hwf u1 u2 _ hu (ihTmP hru))⟩
        | w =>
          obtain ⟨s1, p1, s2, p2, hr1, hr2, hAB, he1, he2, hwPi, hdp, hra, hrb⟩ := hv
          exact ⟨s1, p1, s2, p2, hr1, hr2, hAB, he1, he2, hwPi, hdp, ihTyE hra,
            fun hExt hwf u1 u2 w hu hru => ihTyE (hrb hExt hwf u1 u2 _ hu (ihTmP hru))⟩
        | wf l =>
          obtain ⟨s1, n1, s2, n2, hl, hr1, hr2, he1, he2, hra, hrb⟩ := hv
          exact ⟨s1, n1, s2, n2, hl, hr1, hr2, he1, he2, ihTyE hra,
            fun hExt hwf u1 u2 w hu hru => ihTmE (hrb hExt hwf u1 u2 _ hu (ihTmP hru))⟩
        | sup => exact hv
      | lam _ _ => exact False.elim hv
      | pair _ _ _ => exact False.elim hv
    refine ⟨hTyP, hTyE, ?_, ?_⟩
    · intro env ctx T t1 t2 v hv
      cases v with
      | bot => trivial
      | atom t => cases t <;> exact hv
      | tag1 t a =>
        cases t with
        | squash => exact hTyP (v := .tag1 .squash a) hv
        | succ =>
          obtain ⟨k1, k2, hr1, hr2, heq, hrk⟩ := hv
          exact ⟨k1, k2, hr1, hr2, heq, ihTmP hrk⟩
        | inl | inr =>
          intro k ctx' hExt hwf lTy rTy hred
          obtain ⟨a1, b1, x1, a2, b2, x2, hr1, hr2, heq, hrx⟩ := hv hExt hwf lTy rTy hred
          exact ⟨a1, b1, x1, a2, b2, x2, hr1, hr2, heq, ihTmP hrx⟩
        | refl =>
          intro k ctx' hExt hwf aTy x y hred
          obtain ⟨t1', x1, t2', x2, hr1, hr2, heq, hlx, hry, hrx, hrl, hrr⟩ := hv hExt hwf aTy x y hred
          exact ⟨t1', x1, t2', x2, hr1, hr2, heq, hlx, hry, ihTmP hrx, ihTmP hrl, ihTmP hrr⟩
      | sum a b => exact hTyP (v := .sum a b) hv
      | tri t a x y =>
        cases t with
        | id => exact hTyP (v := .tri .id a x y) hv
        | supf =>
          intro k ctx' hExt hwf l sh ar hred
          obtain ⟨s1, ar1, u1, cs1, s2, ar2, u2, cs2, hr1, hr2, he1, he2, hs1, ha1, hs2, ha2, hrn1, hrn2, hru, hrcs⟩ := hv hExt hwf l sh ar hred
          exact ⟨s1, ar1, u1, cs1, s2, ar2, u2, cs2, hr1, hr2, he1, he2, hs1, ha1, hs2, ha2,
            (relStage_mono n).2 (vecLenDn_p_le n y) (ihTmP hrn1),
            (relStage_mono n).2 (vecLenDn_p_le n y) (ihTmP hrn2),
            ihTmP hru, ihTmP hrcs⟩
      | fam t a b =>
        cases t with
        | sup =>
          intro k ctx' hExt hwf sh pos hred
          obtain ⟨s1, p1, u1, f1, s2, p2, u2, f2, hr1, hr2, he1, he2, hdp1, hdp2, hru, hrf⟩ := hv hExt hwf sh pos hred
          refine ⟨s1, p1, u1, f1, s2, p2, u2, f2, hr1, hr2, he1, he2, hdp1, hdp2, ihTmP hru, ?_⟩
          change RelTm n env ctx' _ f1 f2 ((epDn n).p.fn (b.fn ((epDn n).e.fn (Dn n).bot)))
          rw [(epDn n).e_strict]; exact ihTmP hrf
        | pi => exact hTyP (v := .fam .pi a b) hv
        | sigma => exact hTyP (v := .fam .sigma a b) hv
        | w => exact hTyP (v := .fam .w a b) hv
        | wf l => exact hTyP (v := .fam (.wf l) a b) hv
      | lam f _ =>
        change RelTm (n + 1) env ctx T t1 t2 (RawF.mkLam (((epDn n).p.comp f).comp (epDn n).e))
        unfold RawF.mkLam
        split
        · trivial
        · intro k ctx' hExt hwf d c hred u1 u2 w hu hru
          exact ihTmP (hv hExt hwf d c hred u1 u2 _ hu (ihTmE hru))
      | pair a b _ =>
        change RelTm (n + 1) env ctx T t1 t2 (RawF.mkPair ((epDn n).p.fn a) ((epDn n).p.fn b))
        unfold RawF.mkPair
        split
        · trivial
        · intro k ctx' hExt hwf d c hred
          have ⟨h1, h2⟩ := hv hExt hwf d c hred
          exact ⟨ihTmP h1, ihTmP h2⟩
    · intro env ctx T t1 t2 v hv
      cases v with
      | bot => trivial
      | atom t => cases t <;> exact hv
      | tag1 t a =>
        cases t with
        | squash => exact hTyE (v := .tag1 .squash a) hv
        | succ =>
          obtain ⟨k1, k2, hr1, hr2, heq, hrk⟩ := hv
          exact ⟨k1, k2, hr1, hr2, heq, ihTmE hrk⟩
        | inl | inr =>
          intro k ctx' hExt hwf lTy rTy hred
          obtain ⟨a1, b1, x1, a2, b2, x2, hr1, hr2, heq, hrx⟩ := hv hExt hwf lTy rTy hred
          exact ⟨a1, b1, x1, a2, b2, x2, hr1, hr2, heq, ihTmE hrx⟩
        | refl =>
          intro k ctx' hExt hwf aTy x y hred
          obtain ⟨t1', x1, t2', x2, hr1, hr2, heq, hlx, hry, hrx, hrl, hrr⟩ := hv hExt hwf aTy x y hred
          exact ⟨t1', x1, t2', x2, hr1, hr2, heq, hlx, hry, ihTmE hrx, ihTmE hrl, ihTmE hrr⟩
      | sum a b => exact hTyE (v := .sum a b) hv
      | tri t a x y =>
        cases t with
        | id => exact hTyE (v := .tri .id a x y) hv
        | supf =>
          intro k ctx' hExt hwf l sh ar hred
          obtain ⟨s1, ar1, u1, cs1, s2, ar2, u2, cs2, hr1, hr2, he1, he2, hs1, ha1, hs2, ha2, hrn1, hrn2, hru, hrcs⟩ := hv hExt hwf l sh ar hred
          exact ⟨s1, ar1, u1, cs1, s2, ar2, u2, cs2, hr1, hr2, he1, he2, hs1, ha1, hs2, ha2,
            vecLenDn_e_eq n y ▸ ihTmE hrn1, vecLenDn_e_eq n y ▸ ihTmE hrn2,
            ihTmE hru, ihTmE hrcs⟩
      | fam t a b =>
        cases t with
        | sup =>
          intro k ctx' hExt hwf sh pos hred
          obtain ⟨s1, p1, u1, f1, s2, p2, u2, f2, hr1, hr2, he1, he2, hdp1, hdp2, hru, hrf⟩ := hv hExt hwf sh pos hred
          refine ⟨s1, p1, u1, f1, s2, p2, u2, f2, hr1, hr2, he1, he2, hdp1, hdp2, ihTmE hru, ?_⟩
          change RelTm (n + 1) env ctx' _ f1 f2 ((epDn n).e.fn (b.fn ((epDn n).p.fn (Dn (n + 1)).bot)))
          rw [(epDn n).p_strict]; exact ihTmE hrf
        | pi => exact hTyE (v := .fam .pi a b) hv
        | sigma => exact hTyE (v := .fam .sigma a b) hv
        | w => exact hTyE (v := .fam .w a b) hv
        | wf l => exact hTyE (v := .fam (.wf l) a b) hv
      | lam f _ =>
        change RelTm (n + 2) env ctx T t1 t2 (RawF.mkLam (((epDn n).e.comp f).comp (epDn n).p))
        unfold RawF.mkLam
        split
        · trivial
        · intro k ctx' hExt hwf d c hred u1 u2 w hu hru
          exact ihTmE (hv hExt hwf d c hred u1 u2 _ hu (ihTmP hru))
      | pair a b _ =>
        change RelTm (n + 2) env ctx T t1 t2 (RawF.mkPair ((epDn n).e.fn a) ((epDn n).e.fn b))
        unfold RawF.mkPair
        split
        · trivial
        · intro k ctx' hExt hwf d c hred
          have ⟨h1, h2⟩ := hv hExt hwf d c hred
          exact ⟨ihTmE h1, ihTmE h2⟩

private theorem relTy_epTo_p {env : Env} {ctx : Ctx} {A B : Expr} {m n : Nat}
    (hge : m ≤ n) {v : (Dn n).α} (h : RelTy n env ctx A B v) :
    RelTy m env ctx A B ((epTo Dn epDn m n hge).p.fn v) := by
  induction hge with
  | refl => rw [epTo_refl]; exact h
  | @step j hj ih =>
    rw [epTo_step Dn epDn hj (Nat.le_succ_of_le hj)]
    exact ih ((relStage_ep j).1 h)

private theorem relTm_epTo_p {env : Env} {ctx : Ctx} {T t1 t2 : Expr} {m n : Nat}
    (hge : m ≤ n) {v : (Dn n).α} (h : RelTm n env ctx T t1 t2 v) :
    RelTm m env ctx T t1 t2 ((epTo Dn epDn m n hge).p.fn v) := by
  induction hge with
  | refl => rw [epTo_refl]; exact h
  | @step j hj ih =>
    rw [epTo_step Dn epDn hj (Nat.le_succ_of_le hj)]
    exact ih ((relStage_ep j).2.2.1 h)

theorem relTy_towerMap {env : Env} {ctx : Ctx} {A B : Expr} {n m : Nat} {v : (Dn n).α}
    (h : RelTy n env ctx A B v) : RelTy m env ctx A B ((towerMap Dn epDn n m).fn v) := by
  unfold towerMap
  split
  · rename_i hle
    induction hle with
    | refl => rw [epTo_refl]; exact h
    | @step j hj ih =>
      rw [epTo_step Dn epDn hj (Nat.le_succ_of_le hj)]
      exact (relStage_ep j).2.1 ih
  · rename_i hlt
    exact relTy_epTo_p (Nat.le_of_not_le hlt) h

theorem relTm_towerMap {env : Env} {ctx : Ctx} {T t1 t2 : Expr} {n m : Nat} {v : (Dn n).α}
    (h : RelTm n env ctx T t1 t2 v) : RelTm m env ctx T t1 t2 ((towerMap Dn epDn n m).fn v) := by
  unfold towerMap
  split
  · rename_i hle
    induction hle with
    | refl => rw [epTo_refl]; exact h
    | @step j hj ih =>
      rw [epTo_step Dn epDn hj (Nat.le_succ_of_le hj)]
      exact (relStage_ep j).2.2.2 ih
  · rename_i hlt
    exact relTm_epTo_p (Nat.le_of_not_le hlt) h

-- ---- Weakening of `RelTy` / `RelTm` along `ExtCtx` ----

theorem relStage_weaken {env : Env} (hClosed : EnvClosed env) : ∀ (n : Nat),
    (∀ {ctx ctx' k A B} {v : (Dn n).α}, ExtCtx ctx k ctx' → CtxWF env ctx' →
      RelTy n env ctx A B v → RelTy n env ctx' (lift A k 0) (lift B k 0) v) ∧
    (∀ {ctx ctx' k T t1 t2} {v : (Dn n).α}, ExtCtx ctx k ctx' → CtxWF env ctx' →
      RelTm n env ctx T t1 t2 v → RelTm n env ctx' (lift T k 0) (lift t1 k 0) (lift t2 k 0) v)
  | 0 => ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩
  | n + 1 => by
    have ⟨ihTy, ihTm⟩ := relStage_weaken hClosed n
    have hTy : ∀ {ctx ctx' k A B} {v : (Dn (n + 1)).α}, ExtCtx ctx k ctx' → CtxWF env ctx' →
        RelTy (n + 1) env ctx A B v → RelTy (n + 1) env ctx' (lift A k 0) (lift B k 0) v := by
      intro ctx ctx' k A B v hExt hwf hv
      by_cases hk : k = 0
      · subst hk
        have hEq : ctx = ctx' := by cases hExt; rfl
        subst hEq; simpa [lift_zero] using hv
      · cases v with
        | bot => trivial
        | atom t =>
          cases t with
          | sEq => trivial
          | zero => exact hv
          | sort l =>
            have h1 := typedReducesTy_weaken hClosed hExt hwf hv.1
            have h2 := typedReducesTy_weaken hClosed hExt hwf hv.2
            exact ⟨by simpa [lift, hk] using h1, by simpa [lift, hk] using h2⟩
          | unit l =>
            have h1 := typedReducesTy_weaken hClosed hExt hwf hv.1
            have h2 := typedReducesTy_weaken hClosed hExt hwf hv.2
            exact ⟨by simpa [lift, hk] using h1, by simpa [lift, hk] using h2⟩
          | empty l =>
            have h1 := typedReducesTy_weaken hClosed hExt hwf hv.1
            have h2 := typedReducesTy_weaken hClosed hExt hwf hv.2
            exact ⟨by simpa [lift, hk] using h1, by simpa [lift, hk] using h2⟩
          | sEmpty l =>
            have h1 := typedReducesTy_weaken hClosed hExt hwf hv.1
            have h2 := typedReducesTy_weaken hClosed hExt hwf hv.2
            exact ⟨by simpa [lift, hk] using h1, by simpa [lift, hk] using h2⟩
          | nat =>
            have h1 := typedReducesTy_weaken hClosed hExt hwf hv.1
            have h2 := typedReducesTy_weaken hClosed hExt hwf hv.2
            exact ⟨by simpa [lift, hk] using h1, by simpa [lift, hk] using h2⟩
        | tag1 t a =>
          cases t with
          | squash =>
            obtain ⟨a1, a2, hr1, hr2, heq, hra⟩ := hv
            refine ⟨lift a1 k 0, lift a2 k 0,
              by simpa [lift, hk] using typedReducesTy_weaken hClosed hExt hwf hr1,
              by simpa [lift, hk] using typedReducesTy_weaken hClosed hExt hwf hr2,
              liftCongTy_ext hClosed hExt hwf heq,
              ihTy hExt hwf hra⟩
          | _ => exact hv
        | sum a b =>
          obtain ⟨a1, b1, a2, b2, hr1, hr2, hAB, he1, he2, hra, hrb⟩ := hv
          refine ⟨lift a1 k 0, lift b1 k 0, lift a2 k 0, lift b2 k 0,
            by simpa [lift, hk] using typedReducesTy_weaken hClosed hExt hwf hr1,
            by simpa [lift, hk] using typedReducesTy_weaken hClosed hExt hwf hr2,
            liftCongTy_ext hClosed hExt hwf hAB,
            liftCongTy_ext hClosed hExt hwf he1,
            liftCongTy_ext hClosed hExt hwf he2,
            ihTy hExt hwf hra, ihTy hExt hwf hrb⟩
        | tri t a x y =>
          cases t with
          | id =>
            obtain ⟨a1, x1, y1, a2, x2, y2, hr1, hr2, hAB, he1, he2, he3, hra, hrx, hry⟩ := hv
            refine ⟨lift a1 k 0, lift x1 k 0, lift y1 k 0, lift a2 k 0, lift x2 k 0, lift y2 k 0,
              by simpa [lift, hk] using typedReducesTy_weaken hClosed hExt hwf hr1,
              by simpa [lift, hk] using typedReducesTy_weaken hClosed hExt hwf hr2,
              liftCongTy_ext hClosed hExt hwf hAB,
              liftCongTy_ext hClosed hExt hwf he1,
              liftCong_ext hClosed hExt hwf he2,
              liftCong_ext hClosed hExt hwf he3,
              ihTy hExt hwf hra, ihTm hExt hwf hrx, ihTm hExt hwf hry⟩
          | supf => exact hv
        | fam t a b =>
          cases t with
          | pi =>
            obtain ⟨d1, c1, d2, c2, hr1, hr2, hAB, he1, he2, hra, hrb⟩ := hv
            refine ⟨lift d1 k 0, lift c1 k 1, lift d2 k 0, lift c2 k 1,
              by simpa [lift, hk] using typedReducesTy_weaken hClosed hExt hwf hr1,
              by simpa [lift, hk] using typedReducesTy_weaken hClosed hExt hwf hr2,
              liftCongTy_ext hClosed hExt hwf hAB,
              liftCongTy_ext hClosed hExt hwf he1,
              liftCongTy_ext_under1 hClosed hExt hwf he2,
              ihTy hExt hwf hra,
              fun {k2 ctx2} hExt2 hwf2 u1 u2 w hu hru => ?_⟩
            rw [lift_lift_zero] at hu hru
            rw [lift_lift_one, lift_lift_one]
            exact hrb (extCtx_trans hExt hExt2) hwf2 u1 u2 w hu hru
          | sigma =>
            obtain ⟨d1, c1, d2, c2, hr1, hr2, hAB, he1, he2, hra, hrb⟩ := hv
            refine ⟨lift d1 k 0, lift c1 k 1, lift d2 k 0, lift c2 k 1,
              by simpa [lift, hk] using typedReducesTy_weaken hClosed hExt hwf hr1,
              by simpa [lift, hk] using typedReducesTy_weaken hClosed hExt hwf hr2,
              liftCongTy_ext hClosed hExt hwf hAB,
              liftCongTy_ext hClosed hExt hwf he1,
              liftCongTy_ext_under1 hClosed hExt hwf he2,
              ihTy hExt hwf hra,
              fun {k2 ctx2} hExt2 hwf2 u1 u2 w hu hru => ?_⟩
            rw [lift_lift_zero] at hu hru
            rw [lift_lift_one, lift_lift_one]
            exact hrb (extCtx_trans hExt hExt2) hwf2 u1 u2 w hu hru
          | w =>
            obtain ⟨s1, p1, s2, p2, hr1, hr2, hAB, he1, he2, hwPi, hdp, hra, hrb⟩ := hv
            refine ⟨lift s1 k 0, lift p1 k 1, lift s2 k 0, lift p2 k 1,
              by simpa [lift, hk] using typedReducesTy_weaken hClosed hExt hwf hr1,
              by simpa [lift, hk] using typedReducesTy_weaken hClosed hExt hwf hr2,
              liftCongTy_ext hClosed hExt hwf hAB,
              liftCongTy_ext hClosed hExt hwf he1,
              liftCongTy_ext_under1 hClosed hExt hwf he2,
              fun {k2 ctx2} hExt2 hwf2 u1 u2 hu => ?_,
              fun {k2 ctx2} hExt2 hwf2 u1 u2 hu => ?_,
              ihTy hExt hwf hra,
              fun {k2 ctx2} hExt2 hwf2 u1 u2 w hu hru => ?_⟩
            · rw [lift_lift_zero] at hu
              rw [lift_lift_zero, lift_lift_zero, lift_lift_one, lift_lift_one]
              exact hwPi (extCtx_trans hExt hExt2) hwf2 u1 u2 hu
            · rw [lift_lift_zero] at hu
              rw [lift_lift_one, lift_lift_one]
              exact hdp (extCtx_trans hExt hExt2) hwf2 u1 u2 hu
            · rw [lift_lift_zero] at hu hru
              rw [lift_lift_one, lift_lift_one]
              exact hrb (extCtx_trans hExt hExt2) hwf2 u1 u2 w hu hru
          | wf l =>
            obtain ⟨s1, n1, s2, n2, hl, hr1, hr2, he1, he2, hra, hrb⟩ := hv
            refine ⟨lift s1 k 0, lift n1 k 1, lift s2 k 0, lift n2 k 1, hl,
              by simpa [lift, hk] using typedReducesTy_weaken hClosed hExt hwf hr1,
              by simpa [lift, hk] using typedReducesTy_weaken hClosed hExt hwf hr2,
              by simpa [lift, hk] using liftCong_ext hClosed hExt hwf he1,
              by simpa [lift, hk] using liftCong_ext_under1 hClosed hExt hwf he2,
              ihTy hExt hwf hra,
              fun {k2 ctx2} hExt2 hwf2 u1 u2 w hu hru => ?_⟩
            rw [lift_lift_zero] at hu hru
            rw [lift_lift_one, lift_lift_one]
            exact hrb (extCtx_trans hExt hExt2) hwf2 u1 u2 w hu hru
          | sup => exact hv
        | lam _ _ => exact hv
        | pair _ _ _ => exact hv
    refine ⟨hTy, ?_⟩
    intro ctx ctx' k T t1 t2 v hExt hwf hv
    by_cases hk : k = 0
    · subst hk
      have hEq : ctx = ctx' := by cases hExt; rfl
      subst hEq; simpa [lift_zero] using hv
    · cases v with
      | bot => trivial
      | atom t =>
        cases t with
        | zero => exact ⟨typedReducesToZero_weaken hClosed hExt hwf hv.1, typedReducesToZero_weaken hClosed hExt hwf hv.2⟩
        | sort l => exact hTy (v := .atom (.sort l)) hExt hwf hv
        | unit l => exact hTy (v := .atom (.unit l)) hExt hwf hv
        | empty l => exact hTy (v := .atom (.empty l)) hExt hwf hv
        | sEmpty l => exact hTy (v := .atom (.sEmpty l)) hExt hwf hv
        | nat => exact hTy (v := .atom .nat) hExt hwf hv
        | sEq => trivial
      | tag1 t a =>
        cases t with
        | squash => exact hTy (v := .tag1 .squash a) hExt hwf hv
        | succ =>
          obtain ⟨j1, j2, hr1, hr2, heq, hrj⟩ := hv
          exact ⟨lift j1 k 0, lift j2 k 0,
            typedReducesToSucc_weaken hClosed hExt hwf hr1,
            typedReducesToSucc_weaken hClosed hExt hwf hr2,
            by simpa [lift, hk] using liftCong_ext hClosed hExt hwf heq,
            by simpa [lift, hk] using ihTm hExt hwf hrj⟩
        | inl | inr =>
          intro k2 ctx2 hExt2 hwf2 lTy rTy hred
          simp only [lift_lift_zero] at hred ⊢
          exact hv (extCtx_trans hExt hExt2) hwf2 lTy rTy hred
        | refl =>
          intro k2 ctx2 hExt2 hwf2 aTy x y hred
          simp only [lift_lift_zero] at hred ⊢
          exact hv (extCtx_trans hExt hExt2) hwf2 aTy x y hred
      | sum a b => exact hTy (v := .sum a b) hExt hwf hv
      | tri t a b c =>
        cases t with
        | id => exact hTy (v := .tri .id a b c) hExt hwf hv
        | supf =>
          intro k2 ctx2 hExt2 hwf2 l sh ar hred
          simp only [lift_lift_zero] at hred ⊢
          exact hv (extCtx_trans hExt hExt2) hwf2 l sh ar hred
      | fam t a b =>
        cases t with
        | sup =>
          intro k2 ctx2 hExt2 hwf2 sh pos hred
          simp only [lift_lift_zero] at hred ⊢
          exact hv (extCtx_trans hExt hExt2) hwf2 sh pos hred
        | pi => exact hTy (v := .fam .pi a b) hExt hwf hv
        | sigma => exact hTy (v := .fam .sigma a b) hExt hwf hv
        | w => exact hTy (v := .fam .w a b) hExt hwf hv
        | wf l => exact hTy (v := .fam (.wf l) a b) hExt hwf hv
      | lam _ _ =>
        intro k2 ctx2 hExt2 hwf2 d c hred u1 u2 w hu hru
        simp only [lift_lift_zero] at hred ⊢
        exact hv (extCtx_trans hExt hExt2) hwf2 d c hred u1 u2 w hu hru
      | pair _ _ _ =>
        intro k2 ctx2 hExt2 hwf2 d c hred
        simp only [lift_lift_zero] at hred ⊢
        exact hv (extCtx_trans hExt hExt2) hwf2 d c hred

-- ============================================================================
-- Section 4: Limit Logical Relations `RelTyInf` / `RelTmInf` on `D = Dom.α`
-- ============================================================================

/-- Limit logical relation for types on full `D = Dom.α`. -/
def RelTyInf (env : Env) (ctx : Ctx) (A B : Expr) (v : D) : Prop :=
  ∀ n, RelTy n env ctx A B (v.val n)

/-- Limit logical relation for terms on full `D = Dom.α`. -/
def RelTmInf (env : Env) (ctx : Ctx) (T t1 t2 : Expr) (v : D) : Prop :=
  ∀ n, RelTm n env ctx T t1 t2 (v.val n)

theorem relTyInf_bot (env : Env) (ctx : Ctx) (A B : Expr) : RelTyInf env ctx A B botD := fun n => by
  cases n with | zero => trivial | succ k => trivial

theorem relTmInf_bot (env : Env) (ctx : Ctx) (T t1 t2 : Expr) : RelTmInf env ctx T t1 t2 botD := fun n => by
  cases n with | zero => trivial | succ k => trivial

theorem relTyInf_mono {env : Env} {ctx : Ctx} {A B : Expr} {v1 v2 : D}
    (hle : Dom.le v1 v2) (h : RelTyInf env ctx A B v2) : RelTyInf env ctx A B v1 :=
  fun n => relTy_mono (hle n) (h n)

theorem relTmInf_mono {env : Env} {ctx : Ctx} {T t1 t2 : Expr} {v1 v2 : D}
    (hle : Dom.le v1 v2) (h : RelTmInf env ctx T t1 t2 v2) : RelTmInf env ctx T t1 t2 v1 :=
  fun n => relTm_mono (hle n) (h n)

theorem relTyInf_sup {env : Env} {ctx : Ctx} {A B : Expr} (s : Nat → D) (hs : Dom.Chain s)
    (h : ∀ k, RelTyInf env ctx A B (s k)) : RelTyInf env ctx A B (Dom.sup s) := fun n => by
  change RelTy n env ctx A B (((projLimit Dn epDn).sup s).val n)
  rw [projLimit_sup_val (T := Dn) (ep := epDn) hs n]
  exact relTy_sup (fun k => (s k).val n) (fun k => hs k n) (fun k => h k n)

theorem relTmInf_sup {env : Env} {ctx : Ctx} {T t1 t2 : Expr} (s : Nat → D) (hs : Dom.Chain s)
    (h : ∀ k, RelTmInf env ctx T t1 t2 (s k)) : RelTmInf env ctx T t1 t2 (Dom.sup s) := fun n => by
  change RelTm n env ctx T t1 t2 (((projLimit Dn epDn).sup s).val n)
  rw [projLimit_sup_val (T := Dn) (ep := epDn) hs n]
  exact relTm_sup (fun k => (s k).val n) (fun k => hs k n) (fun k => h k n)

theorem relTyInf_weaken {env : Env} (hClosed : EnvClosed env) {ctx ctx' : Ctx} {k : Nat}
    {A B : Expr} {v : D} (hExt : ExtCtx ctx k ctx') (hwf : CtxWF env ctx')
    (h : RelTyInf env ctx A B v) : RelTyInf env ctx' (lift A k 0) (lift B k 0) v :=
  fun n => (relStage_weaken hClosed n).1 hExt hwf (h n)

theorem relTmInf_weaken {env : Env} (hClosed : EnvClosed env) {ctx ctx' : Ctx} {k : Nat}
    {T t1 t2 : Expr} {v : D} (hExt : ExtCtx ctx k ctx') (hwf : CtxWF env ctx')
    (h : RelTmInf env ctx T t1 t2 v) :
    RelTmInf env ctx' (lift T k 0) (lift t1 k 0) (lift t2 k 0) v :=
  fun n => (relStage_weaken hClosed n).2 hExt hwf (h n)

theorem relTyInf_embDom {env : Env} {ctx : Ctx} {A B : Expr} {n : Nat} {v : (Dn n).α}
    (h : RelTy n env ctx A B v) : RelTyInf env ctx A B ((epDom n).e.fn v) :=
  fun _ => relTy_towerMap h

theorem relTmInf_embDom {env : Env} {ctx : Ctx} {T t1 t2 : Expr} {n : Nat} {v : (Dn n).α}
    (h : RelTm n env ctx T t1 t2 v) : RelTmInf env ctx T t1 t2 ((epDom n).e.fn v) :=
  fun _ => relTm_towerMap h

private theorem epTo_p_val (x : D) {n k : Nat} (hle : n ≤ k) :
    (epTo Dn epDn n k hle).p.fn (x.val k) = x.val n := by
  induction hle with
  | refl => rw [epTo_refl]; rfl
  | @step j hj ih =>
    rw [epTo_step Dn epDn hj (Nat.le_succ_of_le hj)]
    change (epTo Dn epDn n j hj).p.fn ((epDn j).p.fn (x.val (j + 1))) = _
    rw [x.coh j]; exact ih

/-- Helper: passing a continuous function `b : ContHom Dom Dom` across `epDom`. -/
private theorem relTyInf_of_approx {env : Env} {ctx : Ctx} {A B : Expr}
    (b : ContHom Dom Dom) (w : D)
    (h : ∀ k, RelTy k env ctx A B ((b.fn ((epDom k).e.fn (w.val k))).val k)) :
    RelTyInf env ctx A B (b.fn w) := by
  have hch : Dom.Chain (fun k => (epDom k).e.fn (w.val k)) := fun k => epInf_mono Dn epDn k w
  have hsup : Dom.sup (fun k => (epDom k).e.fn (w.val k)) = w := epInf_sup_id Dn epDn w
  rw [← hsup, b.cont _ hch]
  exact relTyInf_sup _ (fun k => b.mono (hch k)) (fun k => by
    intro n
    by_cases hle : n ≤ k
    · have := relTy_epTo_p hle (h k)
      rwa [epTo_p_val _ hle] at this
    · have hge : k ≤ n := Nat.le_of_not_le hle
      have hle' : Dom.le (b.fn ((epDom k).e.fn (w.val k))) (b.fn ((epDom n).e.fn (w.val n))) :=
        b.mono (chain_mono hch hge)
      exact relTy_mono (hle' n) (h n))

private theorem relTmInf_of_approx {env : Env} {ctx : Ctx} {T t1 t2 : Expr}
    (b : ContHom Dom Dom) (w : D)
    (h : ∀ k, RelTm k env ctx T t1 t2 ((b.fn ((epDom k).e.fn (w.val k))).val k)) :
    RelTmInf env ctx T t1 t2 (b.fn w) := by
  have hch : Dom.Chain (fun k => (epDom k).e.fn (w.val k)) := fun k => epInf_mono Dn epDn k w
  have hsup : Dom.sup (fun k => (epDom k).e.fn (w.val k)) = w := epInf_sup_id Dn epDn w
  rw [← hsup, b.cont _ hch]
  exact relTmInf_sup _ (fun k => b.mono (hch k)) (fun k => by
    intro n
    by_cases hle : n ≤ k
    · have := relTm_epTo_p hle (h k)
      rwa [epTo_p_val _ hle] at this
    · have hge : k ≤ n := Nat.le_of_not_le hle
      have hle' : Dom.le (b.fn ((epDom k).e.fn (w.val k))) (b.fn ((epDom n).e.fn (w.val n))) :=
        b.mono (chain_mono hch hge)
      exact relTm_mono (hle' n) (h n))

-- ---- Exact unfolding laws for `RelTyInf` ----

theorem relTyInf_sort_iff {env : Env} {ctx : Ctx} {A B : Expr} {l : Level} :
    RelTyInf env ctx A B (sortD l) ↔
      TypedReducesTy env ctx A (.sort l) ∧ TypedReducesTy env ctx B (.sort l) :=
  ⟨fun h => h 1, fun h n => match n with | 0 => trivial | _ + 1 => h⟩

theorem relTyInf_unit_iff {env : Env} {ctx : Ctx} {A B : Expr} {l : Level} :
    RelTyInf env ctx A B (unitD l) ↔
      TypedReducesTy env ctx A (.unit l) ∧ TypedReducesTy env ctx B (.unit l) :=
  ⟨fun h => h 1, fun h n => match n with | 0 => trivial | _ + 1 => h⟩

theorem relTyInf_empty_iff {env : Env} {ctx : Ctx} {A B : Expr} {l : Level} :
    RelTyInf env ctx A B (emptyD l) ↔
      TypedReducesTy env ctx A (.empty l) ∧ TypedReducesTy env ctx B (.empty l) :=
  ⟨fun h => h 1, fun h n => match n with | 0 => trivial | _ + 1 => h⟩

theorem relTyInf_sEmpty_iff {env : Env} {ctx : Ctx} {A B : Expr} {l : Level} :
    RelTyInf env ctx A B (sEmptyD l) ↔
      TypedReducesTy env ctx A (.sEmpty l) ∧ TypedReducesTy env ctx B (.sEmpty l) :=
  ⟨fun h => h 1, fun h n => match n with | 0 => trivial | _ + 1 => h⟩

theorem relTyInf_nat_iff {env : Env} {ctx : Ctx} {A B : Expr} :
    RelTyInf env ctx A B natD ↔
      TypedReducesTy env ctx A .nat ∧ TypedReducesTy env ctx B .nat :=
  ⟨fun h => h 1, fun h n => match n with | 0 => trivial | _ + 1 => h⟩

theorem relTyInf_sEq (env : Env) (ctx : Ctx) (A B : Expr) :
    RelTyInf env ctx A B sEqD := fun n => match n with | 0 => trivial | _ + 1 => trivial

theorem relTyInf_squash_iff {env : Env} {ctx : Ctx} {A B : Expr} {a : D} :
    RelTyInf env ctx A B (squashD a) ↔
      ∃ a1 a2,
        TypedReducesTy env ctx A (.squash a1) ∧
        TypedReducesTy env ctx B (.squash a2) ∧
        DefEqTy env ctx a1 a2 ∧
        RelTyInf env ctx a1 a2 a := by
  constructor
  · intro h
    obtain ⟨a1, a2, hr1, hr2, heq, _⟩ := h 1
    refine ⟨a1, a2, hr1, hr2, heq, fun n => ?_⟩
    obtain ⟨a1', a2', hr1', hr2', _, hra⟩ := h (n + 1)
    have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
    have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
    injection h1 with h1; injection h2 with h2; subst h1; subst h2; exact hra
  · rintro ⟨a1, a2, hr1, hr2, heq, hra⟩ n
    cases n with
    | zero => trivial
    | succ k => exact ⟨a1, a2, hr1, hr2, heq, hra k⟩

theorem relTyInf_sum_iff {env : Env} {ctx : Ctx} {A B : Expr} {a b : D} :
    RelTyInf env ctx A B (sumD a b) ↔
      ∃ a1 b1 a2 b2,
        TypedReducesTy env ctx A (.sum a1 b1) ∧
        TypedReducesTy env ctx B (.sum a2 b2) ∧
        DefEqTy env ctx A B ∧
        DefEqTy env ctx a1 a2 ∧
        DefEqTy env ctx b1 b2 ∧
        RelTyInf env ctx a1 a2 a ∧
        RelTyInf env ctx b1 b2 b := by
  constructor
  · intro h
    obtain ⟨a1, b1, a2, b2, hr1, hr2, hAB, he1, he2, _, _⟩ := h 1
    refine ⟨a1, b1, a2, b2, hr1, hr2, hAB, he1, he2, fun n => ?_, fun n => ?_⟩
    · obtain ⟨a1', b1', a2', b2', hr1', hr2', _, _, _, hra, _⟩ := h (n + 1)
      have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
      have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
      injection h1 with h1 _; injection h2 with h2 _; subst h1; subst h2; exact hra
    · obtain ⟨a1', b1', a2', b2', hr1', hr2', _, _, _, _, hrb⟩ := h (n + 1)
      have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
      have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
      injection h1 with _ h1; injection h2 with _ h2; subst h1; subst h2; exact hrb
  · rintro ⟨a1, b1, a2, b2, hr1, hr2, hAB, he1, he2, hra, hrb⟩ n
    cases n with
    | zero => trivial
    | succ k => exact ⟨a1, b1, a2, b2, hr1, hr2, hAB, he1, he2, hra k, hrb k⟩

theorem relTyInf_id_iff {env : Env} {ctx : Ctx} {A B : Expr} {a x y : D} :
    RelTyInf env ctx A B (idD a x y) ↔
      ∃ a1 x1 y1 a2 x2 y2,
        TypedReducesTy env ctx A (.id a1 x1 y1) ∧
        TypedReducesTy env ctx B (.id a2 x2 y2) ∧
        DefEqTy env ctx A B ∧
        DefEqTy env ctx a1 a2 ∧
        DefEq env ctx a1 x1 x2 ∧
        DefEq env ctx a1 y1 y2 ∧
        RelTyInf env ctx a1 a2 a ∧
        RelTmInf env ctx a1 x1 x2 x ∧
        RelTmInf env ctx a1 y1 y2 y := by
  constructor
  · intro h
    obtain ⟨a1, x1, y1, a2, x2, y2, hr1, hr2, hAB, he1, he2, he3, _, _, _⟩ := h 1
    refine ⟨a1, x1, y1, a2, x2, y2, hr1, hr2, hAB, he1, he2, he3, fun n => ?_, fun n => ?_, fun n => ?_⟩
    · obtain ⟨a1', x1', y1', a2', x2', y2', hr1', hr2', _, _, _, _, hra, _, _⟩ := h (n + 1)
      have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
      have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
      injection h1 with h1 _ _; injection h2 with h2 _ _; subst h1; subst h2; exact hra
    · obtain ⟨a1', x1', y1', a2', x2', y2', hr1', hr2', _, _, _, _, _, hrx, _⟩ := h (n + 1)
      have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
      have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
      injection h1 with h1a h1x _; injection h2 with _ h2x _; subst h1a; subst h1x; subst h2x; exact hrx
    · obtain ⟨a1', x1', y1', a2', x2', y2', hr1', hr2', _, _, _, _, _, _, hry⟩ := h (n + 1)
      have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
      have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
      injection h1 with h1a _ h1y; injection h2 with _ _ h2y; subst h1a; subst h1y; subst h2y; exact hry
  · rintro ⟨a1, x1, y1, a2, x2, y2, hr1, hr2, hAB, he1, he2, he3, hra, hrx, hry⟩ n
    cases n with
    | zero => trivial
    | succ k => exact ⟨a1, x1, y1, a2, x2, y2, hr1, hr2, hAB, he1, he2, he3, hra k, hrx k, hry k⟩

theorem relTyInf_pi_iff {env : Env} {ctx : Ctx} {A B : Expr} {a : D} {b : ContHom Dom Dom} :
    RelTyInf env ctx A B (piD a b) ↔
      ∃ d1 c1 d2 c2,
        TypedReducesTy env ctx A (.pi d1 c1) ∧
        TypedReducesTy env ctx B (.pi d2 c2) ∧
        DefEqTy env ctx A B ∧
        DefEqTy env ctx d1 d2 ∧
        DefEqTy env (ctx.push d1) c1 c2 ∧
        RelTyInf env ctx d1 d2 a ∧
        ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
          ∀ u1 u2 (w : D),
            DefEq env ctx' (lift d1 k 0) u1 u2 →
            RelTmInf env ctx' (lift d1 k 0) u1 u2 w →
            RelTyInf env ctx' (subst (lift c1 k 1) u1) (subst (lift c2 k 1) u2) (b.fn w) := by
  constructor
  · intro h
    obtain ⟨d1, c1, d2, c2, hr1, hr2, hAB, he1, he2, _, _⟩ := h 1
    refine ⟨d1, c1, d2, c2, hr1, hr2, hAB, he1, he2, fun n => ?_, fun hExt hwf u1 u2 w hu hru => ?_⟩
    · obtain ⟨d1', c1', d2', c2', hr1', hr2', _, _, _, hra, _⟩ := h (n + 1)
      have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
      have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
      injection h1 with h1 _; injection h2 with h2 _; subst h1; subst h2; exact hra
    · refine relTyInf_of_approx b w (fun n => ?_)
      obtain ⟨d1', c1', d2', c2', hr1', hr2', _, _, _, _, hrb⟩ := h (n + 1)
      have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
      have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
      injection h1 with h1a h1b; injection h2 with _ h2b; subst h1a; subst h1b; subst h2b
      exact hrb hExt hwf u1 u2 (w.val n) hu (hru n)
  · rintro ⟨d1, c1, d2, c2, hr1, hr2, hAB, he1, he2, hra, hrb⟩ n
    cases n with
    | zero => trivial
    | succ k =>
      exact ⟨d1, c1, d2, c2, hr1, hr2, hAB, he1, he2, hra k,
        fun hExt hwf u1 u2 w hu hru => hrb hExt hwf u1 u2 ((epDom k).e.fn w) hu (relTmInf_embDom hru) k⟩

theorem relTyInf_sigma_iff {env : Env} {ctx : Ctx} {A B : Expr} {a : D} {b : ContHom Dom Dom} :
    RelTyInf env ctx A B (sigmaD a b) ↔
      ∃ d1 c1 d2 c2,
        TypedReducesTy env ctx A (.sigma d1 c1) ∧
        TypedReducesTy env ctx B (.sigma d2 c2) ∧
        DefEqTy env ctx A B ∧
        DefEqTy env ctx d1 d2 ∧
        DefEqTy env (ctx.push d1) c1 c2 ∧
        RelTyInf env ctx d1 d2 a ∧
        ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
          ∀ u1 u2 (w : D),
            DefEq env ctx' (lift d1 k 0) u1 u2 →
            RelTmInf env ctx' (lift d1 k 0) u1 u2 w →
            RelTyInf env ctx' (subst (lift c1 k 1) u1) (subst (lift c2 k 1) u2) (b.fn w) := by
  constructor
  · intro h
    obtain ⟨d1, c1, d2, c2, hr1, hr2, hAB, he1, he2, _, _⟩ := h 1
    refine ⟨d1, c1, d2, c2, hr1, hr2, hAB, he1, he2, fun n => ?_, fun hExt hwf u1 u2 w hu hru => ?_⟩
    · obtain ⟨d1', c1', d2', c2', hr1', hr2', _, _, _, hra, _⟩ := h (n + 1)
      have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
      have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
      injection h1 with h1 _; injection h2 with h2 _; subst h1; subst h2; exact hra
    · refine relTyInf_of_approx b w (fun n => ?_)
      obtain ⟨d1', c1', d2', c2', hr1', hr2', _, _, _, _, hrb⟩ := h (n + 1)
      have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
      have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
      injection h1 with h1a h1b; injection h2 with _ h2b; subst h1a; subst h1b; subst h2b
      exact hrb hExt hwf u1 u2 (w.val n) hu (hru n)
  · rintro ⟨d1, c1, d2, c2, hr1, hr2, hAB, he1, he2, hra, hrb⟩ n
    cases n with
    | zero => trivial
    | succ k =>
      exact ⟨d1, c1, d2, c2, hr1, hr2, hAB, he1, he2, hra k,
        fun hExt hwf u1 u2 w hu hru => hrb hExt hwf u1 u2 ((epDom k).e.fn w) hu (relTmInf_embDom hru) k⟩

theorem relTyInf_w_iff {env : Env} {ctx : Ctx} {A B : Expr} {a : D} {b : ContHom Dom Dom} :
    RelTyInf env ctx A B (wD a b) ↔
      ∃ s1 p1 s2 p2,
        TypedReducesTy env ctx A (.w s1 p1) ∧
        TypedReducesTy env ctx B (.w s2 p2) ∧
        DefEqTy env ctx A B ∧
        DefEqTy env ctx s1 s2 ∧
        DefEqTy env (ctx.push s1) p1 p2 ∧
        (∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
          ∀ u1 u2, DefEq env ctx' (lift s1 k 0) u1 u2 →
            DefEqTy env ctx'
              (.pi (subst (lift p1 k 1) u1) (lift (.w (lift s1 k 0) (lift p1 k 1)) 1 0))
              (.pi (subst (lift p2 k 1) u2) (lift (.w (lift s2 k 0) (lift p2 k 1)) 1 0))) ∧
        (∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
          ∀ u1 u2, DefEq env ctx' (lift s1 k 0) u1 u2 →
            DomPiEq env ctx' (subst (lift p1 k 1) u1) (subst (lift p2 k 1) u2)) ∧
        RelTyInf env ctx s1 s2 a ∧
        ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
          ∀ u1 u2 (w : D),
            DefEq env ctx' (lift s1 k 0) u1 u2 →
            RelTmInf env ctx' (lift s1 k 0) u1 u2 w →
            RelTyInf env ctx' (subst (lift p1 k 1) u1) (subst (lift p2 k 1) u2) (b.fn w) := by
  constructor
  · intro h
    obtain ⟨s1, p1, s2, p2, hr1, hr2, hAB, he1, he2, hwPi, hdp, _, _⟩ := h 1
    refine ⟨s1, p1, s2, p2, hr1, hr2, hAB, he1, he2, hwPi, hdp, fun n => ?_, fun hExt hwf u1 u2 w hu hru => ?_⟩
    · obtain ⟨s1', p1', s2', p2', hr1', hr2', _, _, _, _, _, hra, _⟩ := h (n + 1)
      have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
      have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
      injection h1 with h1 _; injection h2 with h2 _; subst h1; subst h2; exact hra
    · refine relTyInf_of_approx b w (fun n => ?_)
      obtain ⟨s1', p1', s2', p2', hr1', hr2', _, _, _, _, _, _, hrb⟩ := h (n + 1)
      have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
      have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
      injection h1 with h1a h1b; injection h2 with _ h2b; subst h1a; subst h1b; subst h2b
      exact hrb hExt hwf u1 u2 (w.val n) hu (hru n)
  · rintro ⟨s1, p1, s2, p2, hr1, hr2, hAB, he1, he2, hwPi, hdp, hra, hrb⟩ n
    cases n with
    | zero => trivial
    | succ k =>
      exact ⟨s1, p1, s2, p2, hr1, hr2, hAB, he1, he2, hwPi, hdp, hra k,
        fun hExt hwf u1 u2 w hu hru => hrb hExt hwf u1 u2 ((epDom k).e.fn w) hu (relTmInf_embDom hru) k⟩

theorem relTyInf_wf_iff {env : Env} {ctx : Ctx} {A B : Expr} {l : Level} {a : D} {b : ContHom Dom Dom} :
    RelTyInf env ctx A B (wfD l a b) ↔
      ∃ s1 n1 s2 n2,
        l ≠ UInt64.size.toUInt64 - 1 ∧
        TypedReducesTy env ctx A (.wf l s1 n1) ∧
        TypedReducesTy env ctx B (.wf l s2 n2) ∧
        DefEq env ctx (.sort l) s1 s2 ∧
        DefEq env (ctx.push s1) .nat n1 n2 ∧
        RelTyInf env ctx s1 s2 a ∧
        ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
          ∀ u1 u2 (w : D),
            DefEq env ctx' (lift s1 k 0) u1 u2 →
            RelTmInf env ctx' (lift s1 k 0) u1 u2 w →
            RelTmInf env ctx' .nat (subst (lift n1 k 1) u1) (subst (lift n2 k 1) u2) (b.fn w) := by
  constructor
  · intro h
    obtain ⟨s1, n1, s2, n2, hl, hr1, hr2, he1, he2, _, _⟩ := h 1
    refine ⟨s1, n1, s2, n2, hl, hr1, hr2, he1, he2, fun n => ?_, fun hExt hwf u1 u2 w hu hru => ?_⟩
    · obtain ⟨s1', n1', s2', n2', _, hr1', hr2', _, _, hra, _⟩ := h (n + 1)
      have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
      have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
      injection h1 with _ h1 _; injection h2 with _ h2 _; subst h1; subst h2; exact hra
    · refine relTmInf_of_approx b w (fun n => ?_)
      obtain ⟨s1', n1', s2', n2', _, hr1', hr2', _, _, _, hrb⟩ := h (n + 1)
      have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
      have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
      injection h1 with _ h1a h1b; injection h2 with _ _ h2b; subst h1a; subst h1b; subst h2b
      exact hrb hExt hwf u1 u2 (w.val n) hu (hru n)
  · rintro ⟨s1, n1, s2, n2, hl, hr1, hr2, he1, he2, hra, hrb⟩ n
    cases n with
    | zero => trivial
    | succ k =>
      exact ⟨s1, n1, s2, n2, hl, hr1, hr2, he1, he2, hra k,
        fun hExt hwf u1 u2 w hu hru => hrb hExt hwf u1 u2 ((epDom k).e.fn w) hu (relTmInf_embDom hru) k⟩

-- ---- Coincidence of `RelTmInf` and `RelTyInf` on type values (`pTy v = v`) ----

theorem relTmInf_iff_relTyInf_of_pTy {env : Env} {ctx : Ctx} {T t1 t2 : Expr} {v : D}
    (hp : pTy v = v) :
    RelTmInf env ctx T t1 t2 v ↔ RelTyInf env ctx t1 t2 v := by
  have hv_eq : v = foldD (unfoldD v) := (foldD_unfoldD v).symm
  have hp_unfold : unfoldD v = unfoldD ((pTyStep pDHom).fn v) := by
    have h1 : pTy v = (pTyStep pDHom).fn v := by
      rw [pTy, pD_eq_pDStep]
      simp [pDStep, sortD, unfold_fold]
    exact congrArg unfoldD (hp.symm.trans h1)
  cases hu : unfoldD v with
  | bot =>
    have hb : v = botD := by rw [hv_eq, hu, fold_bot]
    subst hb; exact ⟨fun _ => relTyInf_bot _ _ _ _, fun _ => relTmInf_bot _ _ _ _ _⟩
  | atom t =>
    cases t with
    | zero =>
      rw [hu] at hp_unfold; simp [pTyStep, hu, botD, unfold_bot] at hp_unfold
    | sort l | unit l | empty l | sEmpty l | nat | sEq =>
      constructor <;> intro h n <;> cases n with
      | zero => trivial
      | succ k =>
        have hval : v.val (k + 1) = mapRawF (epDom k).p (epDom k).e (unfoldD v) :=
          congrArg (fun x => x.val (k + 1)) hv_eq
        rw [hu] at hval; simp only [mapRawF] at hval
        have hk := h (k + 1); rw [hval] at hk ⊢; exact hk
  | tag1 t a =>
    cases t with
    | squash =>
      constructor <;> intro h n <;> cases n with
      | zero => trivial
      | succ k =>
        have hval : v.val (k + 1) = .tag1 .squash (a.val k) := by rw [hv_eq, hu]; rfl
        have hk := h (k + 1); rw [hval] at hk ⊢; exact hk
    | _ => rw [hu] at hp_unfold; simp [pTyStep, hu, botD, unfold_bot] at hp_unfold
  | sum a b =>
    constructor <;> intro h n <;> cases n with
    | zero => trivial
    | succ k =>
      have hval : v.val (k + 1) = .sum (a.val k) (b.val k) := by rw [hv_eq, hu]; rfl
      have hk := h (k + 1); rw [hval] at hk ⊢; exact hk
  | tri t a x y =>
    cases t with
    | id =>
      constructor <;> intro h n <;> cases n with
      | zero => trivial
      | succ k =>
        have hval : v.val (k + 1) = .tri .id (a.val k) (x.val k) (y.val k) := by rw [hv_eq, hu]; rfl
        have hk := h (k + 1); rw [hval] at hk ⊢; exact hk
    | supf => rw [hu] at hp_unfold; simp [pTyStep, hu, botD, unfold_bot] at hp_unfold
  | fam t a b =>
    cases t with
    | sup => rw [hu] at hp_unfold; simp [pTyStep, hu, botD, unfold_bot] at hp_unfold
    | pi | sigma | w | wf _ =>
      constructor <;> intro h n <;> cases n with
      | zero => trivial
      | succ k =>
        have hval : v.val (k + 1) = mapRawF (epDom k).p (epDom k).e (unfoldD v) :=
          congrArg (fun x => x.val (k + 1)) hv_eq
        rw [hu] at hval; simp only [mapRawF] at hval
        have hk := h (k + 1); rw [hval] at hk ⊢; exact hk
  | lam _ _ => rw [hu] at hp_unfold; simp [pTyStep, hu, botD, unfold_bot] at hp_unfold
  | pair _ _ _ => rw [hu] at hp_unfold; simp [pTyStep, hu, botD, unfold_bot] at hp_unfold

-- ---- Exact unfolding laws for `RelTmInf` on term constructors ----

theorem relTmInf_zero_iff {env : Env} {ctx : Ctx} {T t1 t2 : Expr} :
    RelTmInf env ctx T t1 t2 zeroD ↔
      TypedReducesToZero env ctx t1 ∧ TypedReducesToZero env ctx t2 :=
  ⟨fun h => h 1, fun h n => match n with | 0 => trivial | _ + 1 => h⟩

theorem relTmInf_succ_iff {env : Env} {ctx : Ctx} {T t1 t2 : Expr} {k : D} :
    RelTmInf env ctx T t1 t2 (succD k) ↔
      ∃ k1 k2,
        TypedReducesToSucc env ctx t1 k1 ∧
        TypedReducesToSucc env ctx t2 k2 ∧
        DefEq env ctx .nat k1 k2 ∧
        RelTmInf env ctx .nat k1 k2 k := by
  constructor
  · intro h
    obtain ⟨k1, k2, hr1, hr2, heq, _⟩ := h 1
    refine ⟨k1, k2, hr1, hr2, heq, fun n => ?_⟩
    obtain ⟨k1', k2', hr1', hr2', _, hrk⟩ := h (n + 1)
    have h1 := typedReducesToSucc_det hr1 hr1'
    have h2 := typedReducesToSucc_det hr2 hr2'
    subst h1; subst h2; exact hrk
  · rintro ⟨k1, k2, hr1, hr2, heq, hrk⟩ n
    cases n with
    | zero => trivial
    | succ m => exact ⟨k1, k2, hr1, hr2, heq, hrk m⟩

theorem relTmInf_inl_iff {env : Env} {ctx : Ctx} {T t1 t2 : Expr} {a : D} :
    RelTmInf env ctx T t1 t2 (inlD a) ↔
      ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
        ∀ lTy rTy, TypedReducesTy env ctx' (lift T k 0) (.sum lTy rTy) →
          ∃ a1 b1 x1 a2 b2 x2,
            TypedReduces env ctx' (.sum lTy rTy) (lift t1 k 0) (.inl a1 b1 x1) ∧
            TypedReduces env ctx' (.sum lTy rTy) (lift t2 k 0) (.inl a2 b2 x2) ∧
            DefEq env ctx' lTy x1 x2 ∧
            RelTmInf env ctx' lTy x1 x2 a := by
  constructor
  · intro h k ctx' hExt hwf lTy rTy hred
    obtain ⟨a1, b1, x1, a2, b2, x2, hr1, hr2, heq, _⟩ := h 1 hExt hwf lTy rTy hred
    refine ⟨a1, b1, x1, a2, b2, x2, hr1, hr2, heq, fun n => ?_⟩
    obtain ⟨a1', b1', x1', a2', b2', x2', hr1', hr2', _, hrx⟩ := h (n + 1) hExt hwf lTy rTy hred
    have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
    have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
    injection h1 with _ _ h1; injection h2 with _ _ h2; subst h1; subst h2; exact hrx
  · intro h n
    cases n with
    | zero => trivial
    | succ m =>
      intro k ctx' hExt hwf lTy rTy hred
      obtain ⟨a1, b1, x1, a2, b2, x2, hr1, hr2, heq, hrx⟩ := h hExt hwf lTy rTy hred
      exact ⟨a1, b1, x1, a2, b2, x2, hr1, hr2, heq, hrx m⟩

theorem relTmInf_inr_iff {env : Env} {ctx : Ctx} {T t1 t2 : Expr} {b : D} :
    RelTmInf env ctx T t1 t2 (inrD b) ↔
      ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
        ∀ lTy rTy, TypedReducesTy env ctx' (lift T k 0) (.sum lTy rTy) →
          ∃ a1 b1 y1 a2 b2 y2,
            TypedReduces env ctx' (.sum lTy rTy) (lift t1 k 0) (.inr a1 b1 y1) ∧
            TypedReduces env ctx' (.sum lTy rTy) (lift t2 k 0) (.inr a2 b2 y2) ∧
            DefEq env ctx' rTy y1 y2 ∧
            RelTmInf env ctx' rTy y1 y2 b := by
  constructor
  · intro h k ctx' hExt hwf lTy rTy hred
    obtain ⟨a1, b1, y1, a2, b2, y2, hr1, hr2, heq, _⟩ := h 1 hExt hwf lTy rTy hred
    refine ⟨a1, b1, y1, a2, b2, y2, hr1, hr2, heq, fun n => ?_⟩
    obtain ⟨a1', b1', y1', a2', b2', y2', hr1', hr2', _, hry⟩ := h (n + 1) hExt hwf lTy rTy hred
    have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
    have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
    injection h1 with _ _ h1; injection h2 with _ _ h2; subst h1; subst h2; exact hry
  · intro h n
    cases n with
    | zero => trivial
    | succ m =>
      intro k ctx' hExt hwf lTy rTy hred
      obtain ⟨a1, b1, y1, a2, b2, y2, hr1, hr2, heq, hry⟩ := h hExt hwf lTy rTy hred
      exact ⟨a1, b1, y1, a2, b2, y2, hr1, hr2, heq, hry m⟩

theorem relTmInf_refl_iff {env : Env} {ctx : Ctx} {T t1 t2 : Expr} {a : D} :
    RelTmInf env ctx T t1 t2 (reflD a) ↔
      ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
        ∀ aTy x y, TypedReducesTy env ctx' (lift T k 0) (.id aTy x y) →
          ∃ t1' x1 t2' x2,
            TypedReduces env ctx' (.id aTy x y) (lift t1 k 0) (.refl t1' x1) ∧
            TypedReduces env ctx' (.id aTy x y) (lift t2 k 0) (.refl t2' x2) ∧
            DefEq env ctx' aTy x1 x2 ∧
            DefEq env ctx' aTy x x1 ∧
            DefEq env ctx' aTy y x1 ∧
            RelTmInf env ctx' aTy x1 x2 a ∧
            RelTmInf env ctx' aTy x x1 a ∧
            RelTmInf env ctx' aTy y x1 a := by
  constructor
  · intro h k ctx' hExt hwf aTy x y hred
    obtain ⟨t1', x1, t2', x2, hr1, hr2, heq, hlx, hry, _, _, _⟩ := h 1 hExt hwf aTy x y hred
    refine ⟨t1', x1, t2', x2, hr1, hr2, heq, hlx, hry, fun n => ?_, fun n => ?_, fun n => ?_⟩
    · obtain ⟨t1'', x1', t2'', x2', hr1', hr2', _, _, _, hrx, _, _⟩ := h (n + 1) hExt hwf aTy x y hred
      have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
      have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
      injection h1 with _ h1; injection h2 with _ h2; subst h1; subst h2; exact hrx
    · obtain ⟨t1'', x1', t2'', x2', hr1', hr2', _, _, _, _, hrl, _⟩ := h (n + 1) hExt hwf aTy x y hred
      have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
      injection h1 with _ h1; subst h1; exact hrl
    · obtain ⟨t1'', x1', t2'', x2', hr1', hr2', _, _, _, _, _, hrr⟩ := h (n + 1) hExt hwf aTy x y hred
      have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
      injection h1 with _ h1; subst h1; exact hrr
  · intro h n
    cases n with
    | zero => trivial
    | succ m =>
      intro k ctx' hExt hwf aTy x y hred
      obtain ⟨t1', x1, t2', x2, hr1, hr2, heq, hlx, hry, hrx, hrl, hrr⟩ := h hExt hwf aTy x y hred
      exact ⟨t1', x1, t2', x2, hr1, hr2, heq, hlx, hry, hrx m, hrl m, hrr m⟩

theorem relTmInf_lam_iff {env : Env} {ctx : Ctx} {T t1 t2 : Expr} {f : ContHom Dom Dom} :
    RelTmInf env ctx T t1 t2 (lamD f) ↔
      ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
        ∀ d c, TypedReducesTy env ctx' (lift T k 0) (.pi d c) →
          ∀ u1 u2 (w : D),
            DefEq env ctx' d u1 u2 →
            RelTmInf env ctx' d u1 u2 w →
            RelTmInf env ctx' (subst c u1) (.app (lift t1 k 0) u1) (.app (lift t2 k 0) u2) (f.fn w) := by
  constructor
  · intro h k ctx' hExt hwf d c hred u1 u2 w hu hru
    refine relTmInf_of_approx f w (fun n => ?_)
    have hn := h (n + 1)
    have hval : (lamD f).val (n + 1) = RawF.mkLam (((epDom n).p.comp f).comp (epDom n).e) := by
      change mapRawF (epDom n).p (epDom n).e (RawF.mkLam f) = _
      exact mapRawF_mkLam (epDom n).p (epDom n).e f (epDom n).p_strict
    rw [hval] at hn
    unfold RawF.mkLam at hn
    split at hn
    · rename_i hbot
      have h0 : (f.fn ((epDom n).e.fn (w.val n))).val n = (Dn n).bot := congrFun hbot (w.val n)
      rw [h0]; cases n with | zero => trivial | succ _ => trivial
    · exact hn hExt hwf d c hred u1 u2 (w.val n) hu (hru n)
  · intro h n
    cases n with
    | zero => trivial
    | succ m =>
      have hval : (lamD f).val (m + 1) = RawF.mkLam (((epDom m).p.comp f).comp (epDom m).e) := by
        change mapRawF (epDom m).p (epDom m).e (RawF.mkLam f) = _
        exact mapRawF_mkLam (epDom m).p (epDom m).e f (epDom m).p_strict
      rw [hval]
      unfold RawF.mkLam
      split
      · trivial
      · intro k ctx' hExt hwf d c hred u1 u2 w hu hru
        exact h hExt hwf d c hred u1 u2 ((epDom m).e.fn w) hu (relTmInf_embDom hru) m

theorem relTmInf_pair_iff {env : Env} {ctx : Ctx} {T t1 t2 : Expr} {a b : D} :
    RelTmInf env ctx T t1 t2 (pairD a b) ↔
      ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
        ∀ d c, TypedReducesTy env ctx' (lift T k 0) (.sigma d c) →
          RelTmInf env ctx' d (.fst (lift t1 k 0)) (.fst (lift t2 k 0)) a ∧
          RelTmInf env ctx' (subst c (.fst (lift t1 k 0))) (.snd (lift t1 k 0)) (.snd (lift t2 k 0)) b := by
  constructor
  · intro h k ctx' hExt hwf d c hred
    constructor <;> intro n
    · have hn := h (n + 1)
      have hval : (pairD a b).val (n + 1) = RawF.mkPair (a.val n) (b.val n) := by
        change mapRawF (epDom n).p (epDom n).e (RawF.mkPair a b) = _
        exact mapRawF_mkPair (epDom n).p (epDom n).e a b (epDom n).p_strict
      rw [hval] at hn; unfold RawF.mkPair at hn
      split at hn
      · rename_i hbot; rw [hbot.1]; cases n with | zero => trivial | succ _ => trivial
      · exact (hn hExt hwf d c hred).1
    · have hn := h (n + 1)
      have hval : (pairD a b).val (n + 1) = RawF.mkPair (a.val n) (b.val n) := by
        change mapRawF (epDom n).p (epDom n).e (RawF.mkPair a b) = _
        exact mapRawF_mkPair (epDom n).p (epDom n).e a b (epDom n).p_strict
      rw [hval] at hn; unfold RawF.mkPair at hn
      split at hn
      · rename_i hbot; rw [hbot.2]; cases n with | zero => trivial | succ _ => trivial
      · exact (hn hExt hwf d c hred).2
  · intro h n
    cases n with
    | zero => trivial
    | succ m =>
      have hval : (pairD a b).val (m + 1) = RawF.mkPair (a.val m) (b.val m) := by
        change mapRawF (epDom m).p (epDom m).e (RawF.mkPair a b) = _
        exact mapRawF_mkPair (epDom m).p (epDom m).e a b (epDom m).p_strict
      rw [hval]; unfold RawF.mkPair
      split
      · trivial
      · intro k ctx' hExt hwf d c hred
        have ⟨h1, h2⟩ := h hExt hwf d c hred
        exact ⟨h1 m, h2 m⟩

theorem relTmInf_sup_iff {env : Env} {ctx : Ctx} {T t1 t2 : Expr} {a f : D} :
    RelTmInf env ctx T t1 t2 (supD' a f) ↔
      ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
        ∀ shape pos, TypedReducesTy env ctx' (lift T k 0) (.w shape pos) →
          ∃ sh1 p1 x1 f1 sh2 p2 x2 f2,
            TypedReduces env ctx' (.w shape pos) (lift t1 k 0) (.sup sh1 p1 x1 f1) ∧
            TypedReduces env ctx' (.w shape pos) (lift t2 k 0) (.sup sh2 p2 x2 f2) ∧
            DefEq env ctx' shape x1 x2 ∧
            DefEq env ctx' (.pi (subst pos x1) (lift (.w shape pos) 1 0)) f1 f2 ∧
            DomPiEq env ctx' (subst p1 x1) (subst pos x1) ∧
            DomPiEq env ctx' (subst p2 x2) (subst pos x2) ∧
            RelTmInf env ctx' shape x1 x2 a ∧
            RelTmInf env ctx' (.pi (subst pos x1) (lift (.w shape pos) 1 0)) f1 f2 f := by
  constructor
  · intro h k ctx' hExt hwf sh pos hred
    obtain ⟨s1, p1, x1, f1, s2, p2, x2, f2, hr1, hr2, he1, he2, hdp1, hdp2, _, _⟩ := h 1 hExt hwf sh pos hred
    refine ⟨s1, p1, x1, f1, s2, p2, x2, f2, hr1, hr2, he1, he2, hdp1, hdp2, fun n => ?_, fun n => ?_⟩
    · obtain ⟨s1', p1', x1', f1', s2', p2', x2', f2', hr1', hr2', _, _, _, _, hrx, _⟩ := h (n + 1) hExt hwf sh pos hred
      have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
      have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
      injection h1 with _ _ h1 _; injection h2 with _ _ h2 _; subst h1; subst h2; exact hrx
    · obtain ⟨s1', p1', x1', f1', s2', p2', x2', f2', hr1', hr2', _, _, _, _, _, hrf⟩ := h (n + 1) hExt hwf sh pos hred
      have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
      have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
      injection h1 with _ _ h1x h1f; injection h2 with _ _ _ h2f; subst h1x; subst h1f; subst h2f; exact hrf
  · intro h n
    cases n with
    | zero => trivial
    | succ m =>
      intro k ctx' hExt hwf sh pos hred
      obtain ⟨s1, p1, x1, f1, s2, p2, x2, f2, hr1, hr2, he1, he2, hdp1, hdp2, hrx, hrf⟩ := h hExt hwf sh pos hred
      exact ⟨s1, p1, x1, f1, s2, p2, x2, f2, hr1, hr2, he1, he2, hdp1, hdp2, hrx m, hrf m⟩

theorem relTmInf_vecLenD_iff {env : Env} {ctx : Ctx} {t1 t2 : Expr} {cs : D} :
    (∀ n, RelTm n env ctx .nat t1 t2 ((vecLenDn n).fn (cs.val n))) ↔
      RelTmInf env ctx .nat t1 t2 (vecLenD cs) := by
  constructor
  · intro hall
    change RelTmInf env ctx .nat t1 t2 (Dom.sup (fun k => (vecLenD_k k).fn cs))
    refine relTmInf_sup _ (fun k => vecLenD_k_mono k cs) (fun k => ?_)
    revert t1 t2 cs
    induction k with
    | zero => intro _ _ _ _; exact relTmInf_bot _ _ _ _ _
    | succ k ih =>
      intro t1 t2 cs hall
      change RelTmInf env ctx .nat t1 t2
        (match unfoldD cs with | .pair _ rest _ => succD ((vecLenD_k k).fn rest) | _ => botD)
      cases hcs : unfoldD cs with
      | pair a rest hne =>
        have hne_m : ∃ m0, a.val m0 ≠ (Dn m0).bot ∨ rest.val m0 ≠ (Dn m0).bot :=
          Classical.byContradiction fun h => by
            have ha : a = botD := by
              apply ProjElem.ext; intro m
              exact Classical.byContradiction fun hneA => h ⟨m, Or.inl hneA⟩
            have hr : rest = botD := by
              apply ProjElem.ext; intro m
              exact Classical.byContradiction fun hneR => h ⟨m, Or.inr hneR⟩
            rcases hne with h1 | h1
            · exact h1 ha
            · exact h1 hr
        obtain ⟨m0, hm0⟩ := hne_m
        have hpair_ge : ∀ m, m0 ≤ m →
            (vecLenDn (m + 1)).fn (cs.val (m + 1)) = .tag1 .succ ((vecLenDn m).fn (rest.val m)) := by
          intro m hle
          have hval : cs.val (m + 1) = RawF.mkPair (a.val m) (rest.val m) := by
            have h1 : cs.val (m + 1) = (F_ep (epDom m)).p.fn (unfoldD cs) :=
              (congrArg (fun d : D => d.val (m + 1)) (fold_unfold cs)).symm
            rw [h1, hcs]; rfl
          have hne_m' : ¬ (a.val m = (Dn m).bot ∧ rest.val m = (Dn m).bot) := by
            rintro ⟨ham, hrm⟩
            have hproj_bot : ∀ {i j : Nat} (hij : i ≤ j) (x : D), x.val j = (Dn j).bot → x.val i = (Dn i).bot := by
              intro i j hij x hx
              induction hij with
              | refl => exact hx
              | @step j' _ ihj =>
                apply ihj
                rw [← x.coh j', hx, (epDn j').p_strict]
            rcases hm0 with h1 | h1
            · exact h1 (hproj_bot hle a ham)
            · exact h1 (hproj_bot hle rest hrm)
          rw [hval]; unfold RawF.mkPair; rw [dite_eq_right hne_m']; simp only [vecLenDn]; rfl
        have h0 := hall (m0 + 1)
        rw [hpair_ge m0 (Nat.le_refl m0)] at h0
        obtain ⟨k1, k2, hr1, hr2, heq, _⟩ := h0
        apply relTmInf_succ_iff.mpr
        refine ⟨k1, k2, hr1, hr2, heq, ih fun m => ?_⟩
        let m' := max m m0
        have hm' := hall (m' + 1)
        rw [hpair_ge m' (Nat.le_max_right m m0)] at hm'
        obtain ⟨k1', k2', hr1', hr2', _, hrk'⟩ := hm'
        have hd1 := typedReducesToSucc_det hr1 hr1'
        have hd2 := typedReducesToSucc_det hr2 hr2'
        subst hd1; subst hd2
        have hdown : ∀ {i j : Nat} (hij : i ≤ j),
            RelTm j env ctx .nat k1 k2 ((vecLenDn j).fn (rest.val j)) →
            RelTm i env ctx .nat k1 k2 ((vecLenDn i).fn (rest.val i)) := by
          intro i j hij hrel
          induction hij with
          | refl => exact hrel
          | @step j' _ ihj =>
            apply ihj
            have hp := (relStage_ep j').2.2.1 hrel
            rw [← rest.coh j']
            exact (relStage_mono j').2 (vecLenDn_p_le j' (rest.val (j' + 1))) hp
        exact hdown (Nat.le_max_left m m0) hrk'
      | _ => exact relTmInf_bot _ _ _ _ _
  · intro h n
    exact (relStage_mono n).2 (vecLenDn_val_le_vecLenD n cs) (h n)

theorem relTmInf_trans_vecLenD {env : Env} {ctx : Ctx} {t1 t2 t3 : Expr} {cs : D}
    (h12 : RelTmInf env ctx .nat t1 t2 (vecLenD cs))
    (h23 : RelTmInf env ctx .nat t2 t3 (vecLenD cs)) :
    RelTmInf env ctx .nat t1 t3 (vecLenD cs) := by
  change RelTmInf env ctx .nat t1 t3 (Dom.sup (fun k => (vecLenD_k k).fn cs))
  refine relTmInf_sup _ (fun k => vecLenD_k_mono k cs) (fun k => ?_)
  suffices h : ∀ k {a b c : Expr} {x : D},
      RelTmInf env ctx .nat a b ((vecLenD_k k).fn x) →
      RelTmInf env ctx .nat b c ((vecLenD_k k).fn x) →
      RelTmInf env ctx .nat a c ((vecLenD_k k).fn x) from
    h k (relTmInf_mono (Dom.le_sup (fun j => (vecLenD_k j).fn cs) (fun j => vecLenD_k_mono j cs) k) h12)
        (relTmInf_mono (Dom.le_sup (fun j => (vecLenD_k j).fn cs) (fun j => vecLenD_k_mono j cs) k) h23)
  intro k; induction k with
  | zero => intro _ _ _ _ _ _; exact relTmInf_bot _ _ _ _ _
  | succ k ih =>
    intro a b c x h12k h23k
    change RelTmInf env ctx .nat a c
      (match unfoldD x with | .pair _ rest _ => succD ((vecLenD_k k).fn rest) | _ => botD)
    cases hx : unfoldD x with
    | pair _ rest _ =>
      change RelTmInf env ctx .nat a b (match unfoldD x with | .pair _ r _ => succD ((vecLenD_k k).fn r) | _ => botD) at h12k
      change RelTmInf env ctx .nat b c (match unfoldD x with | .pair _ r _ => succD ((vecLenD_k k).fn r) | _ => botD) at h23k
      rw [hx] at h12k h23k
      obtain ⟨k1, k2, hr1, hr2, he12, hk12⟩ := relTmInf_succ_iff.mp h12k
      obtain ⟨k2', k3, hr2', hr3, he23, hk23⟩ := relTmInf_succ_iff.mp h23k
      have hdet := typedReducesToSucc_det hr2 hr2'; subst hdet
      exact relTmInf_succ_iff.mpr ⟨k1, k3, hr1, hr3, .trans he12 he23, ih hk12 hk23⟩
    | _ => exact relTmInf_bot _ _ _ _ _

theorem relTmInf_supf_iff {env : Env} {ctx : Ctx} {T t1 t2 : Expr} {a cs : D} :
    RelTmInf env ctx T t1 t2 (supfD a cs) ↔
      ∀ {k ctx'}, ExtCtx ctx k ctx' → CtxWF env ctx' →
        ∀ l shape arity, TypedReducesTy env ctx' (lift T k 0) (.wf l shape arity) →
          ∃ sh1 ar1 x1 cs1 sh2 ar2 x2 cs2,
            TypedReduces env ctx' (.wf l shape arity) (lift t1 k 0) (.supf l sh1 ar1 x1 cs1) ∧
            TypedReduces env ctx' (.wf l shape arity) (lift t2 k 0) (.supf l sh2 ar2 x2 cs2) ∧
            DefEq env ctx' shape x1 x2 ∧
            DefEq env ctx' (mkVec l (.wf l shape arity) (subst arity x1)) cs1 cs2 ∧
            DefEq env ctx' (.sort l) sh1 shape ∧
            DefEq env (ctx'.push shape) .nat ar1 arity ∧
            DefEq env ctx' (.sort l) sh2 shape ∧
            DefEq env (ctx'.push shape) .nat ar2 arity ∧
            RelTmInf env ctx' .nat (subst ar1 x1) (subst arity x1) (vecLenD cs) ∧
            RelTmInf env ctx' .nat (subst ar2 x2) (subst arity x2) (vecLenD cs) ∧
            RelTmInf env ctx' shape x1 x2 a ∧
            RelTmInf env ctx' (mkVec l (.wf l shape arity) (subst arity x1)) cs1 cs2 cs := by
  constructor
  · intro h k ctx' hExt hwf l sh ar hred
    obtain ⟨s1, ar1, x1, cs1, s2, ar2, x2, cs2, hr1, hr2, he1, he2, hs1, ha1, hs2, ha2, _, _, _, _⟩ := h 1 hExt hwf l sh ar hred
    refine ⟨s1, ar1, x1, cs1, s2, ar2, x2, cs2, hr1, hr2, he1, he2, hs1, ha1, hs2, ha2,
      relTmInf_vecLenD_iff.mp fun n => ?_, relTmInf_vecLenD_iff.mp fun n => ?_, fun n => ?_, fun n => ?_⟩
    · obtain ⟨s1', ar1', x1', cs1', s2', ar2', x2', cs2', hr1', hr2', _, _, _, _, _, _, hrn1, _, _, _⟩ := h (n + 1) hExt hwf l sh ar hred
      have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
      injection h1 with _ _ h1a h1x _; subst h1a; subst h1x; exact hrn1
    · obtain ⟨s1', ar1', x1', cs1', s2', ar2', x2', cs2', hr1', hr2', _, _, _, _, _, _, _, hrn2, _, _⟩ := h (n + 1) hExt hwf l sh ar hred
      have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
      injection h2 with _ _ h2a h2x _; subst h2a; subst h2x; exact hrn2
    · obtain ⟨s1', ar1', x1', cs1', s2', ar2', x2', cs2', hr1', hr2', _, _, _, _, _, _, _, _, hrx, _⟩ := h (n + 1) hExt hwf l sh ar hred
      have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
      have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
      injection h1 with _ _ _ h1 _; injection h2 with _ _ _ h2 _; subst h1; subst h2; exact hrx
    · obtain ⟨s1', ar1', x1', cs1', s2', ar2', x2', cs2', hr1', hr2', _, _, _, _, _, _, _, _, _, hrc⟩ := h (n + 1) hExt hwf l sh ar hred
      have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
      have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
      injection h1 with _ _ _ h1x h1c; injection h2 with _ _ _ _ h2c; subst h1x; subst h1c; subst h2c; exact hrc
  · intro h n
    cases n with
    | zero => trivial
    | succ m =>
      intro k ctx' hExt hwf l sh ar hred
      obtain ⟨s1, ar1, x1, cs1, s2, ar2, x2, cs2, hr1, hr2, he1, he2, hs1, ha1, hs2, ha2, hrn1, hrn2, hrx, hrc⟩ := h hExt hwf l sh ar hred
      exact ⟨s1, ar1, x1, cs1, s2, ar2, x2, cs2, hr1, hr2, he1, he2, hs1, ha1, hs2, ha2,
        relTmInf_vecLenD_iff.mpr hrn1 m, relTmInf_vecLenD_iff.mpr hrn2 m, hrx m, hrc m⟩

-- ---- General `appD`, `fstD`, `sndD` elimination on `RelTmInf` ----

theorem relTmInf_appD {env : Env} {ctx : Ctx} {T t1 t2 d c u1 u2 : Expr} {v w : D}
    (hwf : CtxWF env ctx)
    (ht : RelTmInf env ctx T t1 t2 v)
    (hred : TypedReducesTy env ctx T (.pi d c))
    (hu : DefEq env ctx d u1 u2)
    (hru : RelTmInf env ctx d u1 u2 w) :
    RelTmInf env ctx (subst c u1) (.app t1 u1) (.app t2 u2) (appD v w) := by
  have hv_eq : v = foldD (unfoldD v) := (foldD_unfoldD v).symm
  cases h : unfoldD v with
  | lam f hne =>
    have hlam : v = lamD f := by rw [hv_eq, h, lamD, RawF.mkLam_eq_self f hne]
    rw [hlam] at ht ⊢
    rw [appD_lamD]
    have h1 := (relTmInf_lam_iff.mp ht) .zero hwf d c (by simpa [lift_zero] using hred) u1 u2 w hu hru
    simpa [lift_zero] using h1
  | _ =>
    have hb : appD v w = botD := by simp [appD, RawF.appF, h]
    rw [hb]; exact relTmInf_bot _ _ _ _ _

theorem relTmInf_fstD {env : Env} {ctx : Ctx} {T t1 t2 d c : Expr} {v : D}
    (hwf : CtxWF env ctx)
    (ht : RelTmInf env ctx T t1 t2 v)
    (hred : TypedReducesTy env ctx T (.sigma d c)) :
    RelTmInf env ctx d (.fst t1) (.fst t2) (fstD v) := by
  have hv_eq : v = foldD (unfoldD v) := (foldD_unfoldD v).symm
  cases h : unfoldD v with
  | pair a b hne =>
    have hp : v = pairD a b := by rw [hv_eq, h, pairD, RawF.mkPair_eq_self a b hne]
    rw [hp] at ht ⊢
    rw [fstD_pairD]
    have h1 := ((relTmInf_pair_iff.mp ht) .zero hwf d c (by simpa [lift_zero] using hred)).1
    simpa [lift_zero] using h1
  | _ =>
    have hb : fstD v = botD := by simp [fstD, RawF.fstF, h]
    rw [hb]; exact relTmInf_bot _ _ _ _ _

theorem relTmInf_sndD {env : Env} {ctx : Ctx} {T t1 t2 d c : Expr} {v : D}
    (hwf : CtxWF env ctx)
    (ht : RelTmInf env ctx T t1 t2 v)
    (hred : TypedReducesTy env ctx T (.sigma d c)) :
    RelTmInf env ctx (subst c (.fst t1)) (.snd t1) (.snd t2) (sndD v) := by
  have hv_eq : v = foldD (unfoldD v) := (foldD_unfoldD v).symm
  cases h : unfoldD v with
  | pair a b hne =>
    have hp : v = pairD a b := by rw [hv_eq, h, pairD, RawF.mkPair_eq_self a b hne]
    rw [hp] at ht ⊢
    rw [sndD_pairD]
    have h1 := ((relTmInf_pair_iff.mp ht) .zero hwf d c (by simpa [lift_zero] using hred)).2
    simpa [lift_zero] using h1
  | _ =>
    have hb : sndD v = botD := by simp [sndD, RawF.sndF, h]
    rw [hb]; exact relTmInf_bot _ _ _ _ _

-- ---- Head-expansion for `RelTyInf` ----

theorem relTy_reduces_left {n : Nat} {env : Env} {ctx : Ctx} {A0 A B : Expr} {v : (Dn n).α}
    (hr : Reduces env A0 A) (heq : DefEqTy env ctx A0 A)
    (h : RelTy n env ctx A B v) : RelTy n env ctx A0 B v := by
  cases n with
  | zero => trivial
  | succ k =>
    cases v with
    | bot => trivial
    | atom t =>
      cases t with
      | sEq => trivial
      | zero => exact h
      | _ => exact ⟨typedReducesTy_reduces hr heq h.1, h.2⟩
    | tag1 t a =>
      cases t with
      | squash =>
        obtain ⟨a1, a2, hr1, hr2, he, hra⟩ := h
        exact ⟨a1, a2, typedReducesTy_reduces hr heq hr1, hr2, he, hra⟩
      | _ => exact h
    | sum a b =>
      obtain ⟨a1, b1, a2, b2, hr1, hr2, hAB, he1, he2, hra, hrb⟩ := h
      exact ⟨a1, b1, a2, b2, typedReducesTy_reduces hr heq hr1, hr2, .trans heq hAB, he1, he2, hra, hrb⟩
    | tri t a x y =>
      cases t with
      | id =>
        obtain ⟨a1, x1, y1, a2, x2, y2, hr1, hr2, hAB, he1, he2, he3, hra, hrx, hry⟩ := h
        exact ⟨a1, x1, y1, a2, x2, y2, typedReducesTy_reduces hr heq hr1, hr2, .trans heq hAB, he1, he2, he3, hra, hrx, hry⟩
      | supf => exact h
    | fam t a b =>
      cases t with
      | pi | sigma =>
        obtain ⟨d1, c1, d2, c2, hr1, hr2, hAB, he1, he2, hra, hrb⟩ := h
        exact ⟨d1, c1, d2, c2, typedReducesTy_reduces hr heq hr1, hr2, .trans heq hAB, he1, he2, hra, hrb⟩
      | w =>
        obtain ⟨s1, p1, s2, p2, hr1, hr2, hAB, he1, he2, hwPi, hdp, hra, hrb⟩ := h
        exact ⟨s1, p1, s2, p2, typedReducesTy_reduces hr heq hr1, hr2, .trans heq hAB, he1, he2, hwPi, hdp, hra, hrb⟩
      | wf l =>
        obtain ⟨s1, n1, s2, n2, hl, hr1, hr2, he1, he2, hra, hrb⟩ := h
        exact ⟨s1, n1, s2, n2, hl, typedReducesTy_reduces hr heq hr1, hr2, he1, he2, hra, hrb⟩
      | sup => exact h
    | lam _ _ | pair _ _ _ => exact h

theorem relTy_reduces_right {n : Nat} {env : Env} {ctx : Ctx} {A B0 B : Expr} {v : (Dn n).α}
    (hr : Reduces env B0 B) (heq : DefEqTy env ctx B0 B)
    (h : RelTy n env ctx A B v) : RelTy n env ctx A B0 v := by
  cases n with
  | zero => trivial
  | succ k =>
    cases v with
    | bot => trivial
    | atom t =>
      cases t with
      | sEq => trivial
      | zero => exact h
      | _ => exact ⟨h.1, typedReducesTy_reduces hr heq h.2⟩
    | tag1 t a =>
      cases t with
      | squash =>
        obtain ⟨a1, a2, hr1, hr2, he, hra⟩ := h
        exact ⟨a1, a2, hr1, typedReducesTy_reduces hr heq hr2, he, hra⟩
      | _ => exact h
    | sum a b =>
      obtain ⟨a1, b1, a2, b2, hr1, hr2, hAB, he1, he2, hra, hrb⟩ := h
      exact ⟨a1, b1, a2, b2, hr1, typedReducesTy_reduces hr heq hr2, .trans hAB (.symm heq), he1, he2, hra, hrb⟩
    | tri t a x y =>
      cases t with
      | id =>
        obtain ⟨a1, x1, y1, a2, x2, y2, hr1, hr2, hAB, he1, he2, he3, hra, hrx, hry⟩ := h
        exact ⟨a1, x1, y1, a2, x2, y2, hr1, typedReducesTy_reduces hr heq hr2, .trans hAB (.symm heq), he1, he2, he3, hra, hrx, hry⟩
      | supf => exact h
    | fam t a b =>
      cases t with
      | pi | sigma =>
        obtain ⟨d1, c1, d2, c2, hr1, hr2, hAB, he1, he2, hra, hrb⟩ := h
        exact ⟨d1, c1, d2, c2, hr1, typedReducesTy_reduces hr heq hr2, .trans hAB (.symm heq), he1, he2, hra, hrb⟩
      | w =>
        obtain ⟨s1, p1, s2, p2, hr1, hr2, hAB, he1, he2, hwPi, hdp, hra, hrb⟩ := h
        exact ⟨s1, p1, s2, p2, hr1, typedReducesTy_reduces hr heq hr2, .trans hAB (.symm heq), he1, he2, hwPi, hdp, hra, hrb⟩
      | wf l =>
        obtain ⟨s1, n1, s2, n2, hl, hr1, hr2, he1, he2, hra, hrb⟩ := h
        exact ⟨s1, n1, s2, n2, hl, hr1, typedReducesTy_reduces hr heq hr2, he1, he2, hra, hrb⟩
      | sup => exact h
    | lam _ _ | pair _ _ _ => exact h

theorem relTyInf_reduces_left {env : Env} {ctx : Ctx} {A0 A B : Expr} {v : D}
    (hr : Reduces env A0 A) (heq : DefEqTy env ctx A0 A)
    (h : RelTyInf env ctx A B v) : RelTyInf env ctx A0 B v :=
  fun n => relTy_reduces_left hr heq (h n)

theorem relTyInf_reduces_right {env : Env} {ctx : Ctx} {A B0 B : Expr} {v : D}
    (hr : Reduces env B0 B) (heq : DefEqTy env ctx B0 B)
    (h : RelTyInf env ctx A B v) : RelTyInf env ctx A B0 v :=
  fun n => relTy_reduces_right hr heq (h n)

-- ---- Unconditional `defEq_mkVec` and `relTyInf_mkVec` ----

theorem defEq_mkVec_uncond {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {l : Level}
    {e1 e2 n1 n2 : Expr}
    (hl : l ≠ UInt64.size.toUInt64 - 1)
    (he : DefEq env ctx (.sort l) e1 e2) (hn : DefEq env ctx .nat n1 n2) :
    DefEq env ctx (.sort l) (mkVec l e1 n1) (mkVec l e2 n2) := by
  have ⟨he1, he2⟩ := defEq_reg hClosed he
  have ⟨hn1, hn2⟩ := defEq_reg hClosed hn
  have hwf0 := hasType_ctxWF he1
  have hwf1 : CtxWF env (ctx.push .nat) := .cons hwf0 (.nat hwf0)
  have hm : HasType env (ctx.push .nat) (.sort l) (.sort (l + 1)) := .sort hwf1 hl
  have hwf2 : CtxWF env ((ctx.push .nat).push (.sort l)) := .cons hwf1 hm
  have hext2 : ExtCtx ctx 2 ((ctx.push .nat).push (.sort l)) := .push _ (.push _ .zero)
  have he2_2 : HasType env ((ctx.push .nat).push (.sort l)) (lift e2 2 0) (.sort l) := by
    simpa [lift] using weaken_ext hClosed hext2 hwf2 he2
  have hwf3_2 : CtxWF env (((ctx.push .nat).push (.sort l)).push (lift e2 2 0)) := .cons hwf2 he2_2
  have hv1_2 : HasType env (((ctx.push .nat).push (.sort l)).push (lift e2 2 0)) (.var 1) (.sort l) :=
    .var hwf3_2 (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
  have he1_2 : HasType env ((ctx.push .nat).push (.sort l)) (lift e1 2 0) (.sort l) := by
    simpa [lift] using weaken_ext hClosed hext2 hwf2 he1
  have hwf3_1 : CtxWF env (((ctx.push .nat).push (.sort l)).push (lift e1 2 0)) := .cons hwf2 he1_2
  have hv1_1 : HasType env (((ctx.push .nat).push (.sort l)).push (lift e1 2 0)) (.var 1) (.sort l) :=
    .var hwf3_1 (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
  have hst : DefEq env ((ctx.push .nat).push (.sort l)) (.sort l)
      (.sigma (lift e1 2 0) (.var 1)) (.sigma (lift e2 2 0) (.var 1)) := by
    have hmax : max l l = l := by simp [max]
    have h := DefEq.congSigma
      (by simpa [lift] using liftCong_ext hClosed hext2 hwf2 he)
      (.refl hv1_1) hv1_2
    rwa [hmax] at h
  have h1 := DefEq.congElimNat hn (.refl hm) (.refl (.unit hwf0)) hst
    (hasType_mkVec hClosed hl he2 hn2)
  simpa [mkVec, subst, substAt] using h1

theorem relTyInf_mkVec {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {l : Level}
    {A1 A2 n1 n2 : Expr} {vA vn : D}
    (hl : l ≠ UInt64.size.toUInt64 - 1)
    (hAEq : DefEq env ctx (.sort l) A1 A2)
    (hnEq : DefEq env ctx .nat n1 n2)
    (hRA : RelTyInf env ctx A1 A2 vA)
    (hRn : RelTmInf env ctx .nat n1 n2 vn) :
    RelTyInf env ctx (mkVec l A1 n1) (mkVec l A2 n2) (vecD l vA vn) := by
  have ⟨hA1, hA2⟩ := defEq_reg hClosed hAEq
  have hwf0 := hasType_ctxWF hA1
  have hwf1 : CtxWF env (ctx.push .nat) := .cons hwf0 (.nat hwf0)
  have hm : HasType env (ctx.push .nat) (.sort l) (.sort (l + 1)) := .sort hwf1 hl
  have hwf2 : CtxWF env ((ctx.push .nat).push (.sort l)) := .cons hwf1 hm
  have hext2 : ExtCtx ctx 2 ((ctx.push .nat).push (.sort l)) := .push _ (.push _ .zero)
  have hst : ∀ {A : Expr}, HasType env ctx A (.sort l) →
      HasType env ((ctx.push .nat).push (.sort l)) (.sigma (lift A 2 0) (.var 1)) (subst (lift (.sort l) 2 1) (.succ (.var 1))) := by
    intro A hA
    have hA_2 : HasType env ((ctx.push .nat).push (.sort l)) (lift A 2 0) (.sort l) := by
      simpa [lift] using weaken_ext hClosed hext2 hwf2 hA
    have hwf3 : CtxWF env (((ctx.push .nat).push (.sort l)).push (lift A 2 0)) := .cons hwf2 hA_2
    have hv1 : HasType env (((ctx.push .nat).push (.sort l)).push (lift A 2 0)) (.var 1) (.sort l) :=
      .var hwf3 (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
    have hmax : max l l = l := by simp [max]
    simpa [subst, substAt, lift, hmax] using HasType.sigma hA_2 hv1
  have hsubSig : ∀ (A k : Expr),
      subst2 (.sigma (lift A 2 0) (.var 1)) k (mkVec l A k) = .sigma A (lift (mkVec l A k) 1 0) := by
    intro A k
    simp only [subst2, subst, substAt]
    rw [substAt_lift_same A k 2 1 0 (by omega) (by omega)]
    change (subst (lift A 1 0) (mkVec l A k)).sigma (lift (mkVec l A k) 1 0) = _
    rw [substLift1_uncond A (mkVec l A k)]
  -- Unfold `vecD l vA vn = Dom.sup_k (elimNatHom_k ... k)`
  change RelTyInf env ctx (mkVec l A1 n1) (mkVec l A2 n2)
    (Dom.sup (fun k => (elimNatHom_k (ContHom.const Dom (unitD l))
      (famHom .sigma (ContHom.fst.comp ContHom.fst) (ContHom.snd.comp ContHom.fst)) k).fn (vA, vn)))
  refine relTyInf_sup _ (fun k => elimNatHom_k_mono _ _ k (vA, vn)) (fun k => ?_)
  revert n1 n2 vn hnEq hRn
  induction k with
  | zero => intro _ _ _ _ _; exact relTyInf_bot _ _ _ _
  | succ k ih =>
    intro n1 n2 vn hnEq hRn
    have ⟨hn1, hn2⟩ := defEq_reg hClosed hnEq
    simp only [elimNatHom_k, elimNatStep]
    cases hvn : unfoldD vn with
    | atom t =>
      cases t with
      | zero =>
        have hvnZ : vn = zeroD := by rw [← foldD_unfoldD vn, hvn]; rfl
        rw [hvnZ] at hRn
        obtain ⟨hz1, hz2⟩ := relTmInf_zero_iff.mp hRn
        dsimp only [ContHom.const]
        apply relTyInf_unit_iff.mpr
        constructor
        · refine ⟨?_, .ofSort (l := l) ?_⟩
          · rcases hz1.1 with hr | hr
            · exact (Reduces.congElimNat hr).trans (.single .iotaNatZero)
            · exact (Reduces.congElimNat hr).trans (.single .iotaNatLitZero)
          · have h1 := defEq_mkVec_uncond hClosed hl (.refl hA1) hz1.2
            have h2 : DefEq env ctx (.sort l) (mkVec l A1 .zero) (.unit l) := by
              simpa [mkVec, subst, substAt] using DefEq.iotaNatZero hm (.unit hwf0) (hst hA1)
            exact .trans h1 h2
        · refine ⟨?_, .ofSort (l := l) ?_⟩
          · rcases hz2.1 with hr | hr
            · exact (Reduces.congElimNat hr).trans (.single .iotaNatZero)
            · exact (Reduces.congElimNat hr).trans (.single .iotaNatLitZero)
          · have h1 := defEq_mkVec_uncond hClosed hl (.refl hA2) hz2.2
            have h2 : DefEq env ctx (.sort l) (mkVec l A2 .zero) (.unit l) := by
              simpa [mkVec, subst, substAt] using DefEq.iotaNatZero hm (.unit hwf0) (hst hA2)
            exact .trans h1 h2
      | _ => exact relTyInf_bot _ _ _ _
    | tag1 t vp =>
      cases t with
      | succ =>
        have hvnS : vn = succD vp := by rw [← foldD_unfoldD vn, hvn]; rfl
        rw [hvnS] at hRn
        obtain ⟨k1, k2, hs1, hs2, hkEq, hrk⟩ := relTmInf_succ_iff.mp hRn
        have ⟨hk1, hk2⟩ := defEq_reg hClosed hkEq
        have hih := ih hkEq hrk
        have hred1 : TypedReducesTy env ctx (mkVec l A1 n1) (.sigma A1 (lift (mkVec l A1 k1) 1 0)) := by
          refine ⟨?_, .ofSort (l := l) ?_⟩
          · rcases hs1.1 with hr | ⟨m, hm0, hr, rfl⟩
            · exact (Reduces.congElimNat hr).trans (by rw [← hsubSig A1 k1]; exact .single .iotaNatSucc)
            · exact (Reduces.congElimNat hr).trans (by rw [← hsubSig A1 _]; exact .single (.iotaNatLitSucc hm0))
          · have h1 := defEq_mkVec_uncond hClosed hl (.refl hA1) hs1.2
            have h2 : DefEq env ctx (.sort l) (mkVec l A1 (.succ k1)) (.sigma A1 (lift (mkVec l A1 k1) 1 0)) := by
              have hi := DefEq.iotaNatSucc hm (.unit hwf0) (hst hA1) hk1
              change DefEq env ctx (.sort l) (mkVec l A1 (.succ k1))
                (subst2 (.sigma (lift A1 2 0) (.var 1)) k1 (mkVec l A1 k1)) at hi
              rwa [hsubSig A1 k1] at hi
            exact .trans h1 h2
        have hred2 : TypedReducesTy env ctx (mkVec l A2 n2) (.sigma A2 (lift (mkVec l A2 k2) 1 0)) := by
          refine ⟨?_, .ofSort (l := l) ?_⟩
          · rcases hs2.1 with hr | ⟨m, hm0, hr, rfl⟩
            · exact (Reduces.congElimNat hr).trans (by rw [← hsubSig A2 k2]; exact .single .iotaNatSucc)
            · exact (Reduces.congElimNat hr).trans (by rw [← hsubSig A2 _]; exact .single (.iotaNatLitSucc hm0))
          · have h1 := defEq_mkVec_uncond hClosed hl (.refl hA2) hs2.2
            have h2 : DefEq env ctx (.sort l) (mkVec l A2 (.succ k2)) (.sigma A2 (lift (mkVec l A2 k2) 1 0)) := by
              have hi := DefEq.iotaNatSucc hm (.unit hwf0) (hst hA2) hk2
              change DefEq env ctx (.sort l) (mkVec l A2 (.succ k2))
                (subst2 (.sigma (lift A2 2 0) (.var 1)) k2 (mkVec l A2 k2)) at hi
              rwa [hsubSig A2 k2] at hi
            exact .trans h1 h2
        have hvecEq : DefEq env ctx (.sort l) (mkVec l A1 k1) (mkVec l A2 k2) :=
          defEq_mkVec_uncond hClosed hl hAEq hkEq
        have hvecEq1 : DefEq env (ctx.push A1) (.sort l) (lift (mkVec l A1 k1) 1 0) (lift (mkVec l A2 k2) 1 0) := by
          simpa [lift] using liftCong_ext hClosed (.push A1 .zero) (.cons hwf0 hA1) hvecEq
        change RelTyInf env ctx (mkVec l A1 n1) (mkVec l A2 n2)
          (sigmaD vA (ContHom.const Dom ((elimNatHom_k _ _ k).fn (vA, vp))))
        apply relTyInf_sigma_iff.mpr
        refine ⟨A1, lift (mkVec l A1 k1) 1 0, A2, lift (mkVec l A2 k2) 1 0,
          hred1, hred2, .ofSort (defEq_mkVec_uncond hClosed hl hAEq hnEq),
          .ofSort hAEq, .ofSort hvecEq1, hRA, fun {k' ctx'} hExt hwf' u1 u2 w _ _ => ?_⟩
        have hls : ∀ e u, subst (lift (lift e 1 0) k' 1) u = lift e k' 0 := fun e u => by
          rw [lift_lift_comm e 1 k' 0 0 (Nat.le_refl 0)]
          exact substLift1_uncond (lift e k' 0) u
        rw [hls (mkVec l A1 k1) u1, hls (mkVec l A2 k2) u2]
        exact relTyInf_weaken hClosed hExt hwf' hih
      | _ => exact relTyInf_bot _ _ _ _
    | _ => exact relTyInf_bot _ _ _ _

-- ============================================================================
-- Section 4b: Conversion, Symmetry, Transitivity, and Term Head-Expansion
-- ============================================================================

/-- Type-shaped values in `RawF Dom` (those on which `RelTmInf` and `RelTyInf` coincide). -/
private def IsTypeShape : RawF Dom → Prop
  | .bot | .atom (.sort _) | .atom (.unit _) | .atom (.empty _) | .atom (.sEmpty _)
  | .atom .nat | .atom .sEq | .tag1 .squash _ | .sum _ _ | .tri .id _ _ _
  | .fam .pi _ _ | .fam .sigma _ _ | .fam .w _ _ | .fam (.wf _) _ _ => True
  | _ => False

private theorem relTmInf_iff_relTyInf_of_isTypeShape {env : Env} {ctx : Ctx} {T t1 t2 : Expr} {v : D}
    (hs : IsTypeShape (unfoldD v)) :
    RelTmInf env ctx T t1 t2 v ↔ RelTyInf env ctx t1 t2 v := by
  have hv_eq : v = foldD (unfoldD v) := (foldD_unfoldD v).symm
  cases hu : unfoldD v with
  | bot =>
    have hb : v = botD := by rw [hv_eq, hu, fold_bot]
    subst hb; exact ⟨fun _ => relTyInf_bot _ _ _ _, fun _ => relTmInf_bot _ _ _ _ _⟩
  | atom t =>
    cases t with
    | zero => rw [hu] at hs; exact False.elim hs
    | sort _ | unit _ | empty _ | sEmpty _ | nat | sEq =>
      constructor <;> intro h n <;> cases n with
      | zero => trivial
      | succ k =>
        have hval : v.val (k + 1) = mapRawF (epDom k).p (epDom k).e (unfoldD v) :=
          congrArg (fun x => x.val (k + 1)) hv_eq
        rw [hu] at hval; simp only [mapRawF] at hval
        have hk := h (k + 1); rw [hval] at hk ⊢; exact hk
  | tag1 t a =>
    cases t with
    | squash =>
      constructor <;> intro h n <;> cases n with
      | zero => trivial
      | succ k =>
        have hval : v.val (k + 1) = .tag1 .squash (a.val k) := by rw [hv_eq, hu]; rfl
        have hk := h (k + 1); rw [hval] at hk ⊢; exact hk
    | _ => rw [hu] at hs; exact False.elim hs
  | sum a b =>
    constructor <;> intro h n <;> cases n with
    | zero => trivial
    | succ k =>
      have hval : v.val (k + 1) = .sum (a.val k) (b.val k) := by rw [hv_eq, hu]; rfl
      have hk := h (k + 1); rw [hval] at hk ⊢; exact hk
  | tri t a x y =>
    cases t with
    | id =>
      constructor <;> intro h n <;> cases n with
      | zero => trivial
      | succ k =>
        have hval : v.val (k + 1) = .tri .id (a.val k) (x.val k) (y.val k) := by rw [hv_eq, hu]; rfl
        have hk := h (k + 1); rw [hval] at hk ⊢; exact hk
    | supf => rw [hu] at hs; exact False.elim hs
  | fam t a b =>
    cases t with
    | sup => rw [hu] at hs; exact False.elim hs
    | pi | sigma | w | wf _ =>
      constructor <;> intro h n <;> cases n with
      | zero => trivial
      | succ k =>
        have hval : v.val (k + 1) = mapRawF (epDom k).p (epDom k).e (unfoldD v) :=
          congrArg (fun x => x.val (k + 1)) hv_eq
        rw [hu] at hval; simp only [mapRawF] at hval
        have hk := h (k + 1); rw [hval] at hk ⊢; exact hk
  | lam _ _ => rw [hu] at hs; exact False.elim hs
  | pair _ _ _ => rw [hu] at hs; exact False.elim hs

private theorem isTypeShape_pTyStep (p : ContHom (PairCPO Dom Dom) Dom) (v : D) :
    IsTypeShape (unfoldD ((pTyStep p).fn v)) := by
  simp only [pTyStep]
  cases unfoldD v with
  | atom t =>
    cases t with
    | zero => simp [unfold_bot, IsTypeShape]
    | _ => simp [sortD, unitD, emptyD, sEmptyD, natD, sEqD, unfold_fold, IsTypeShape]
  | tag1 t a =>
    cases t with
    | squash => simp [squashD, unfold_fold, IsTypeShape]
    | _ => simp [unfold_bot, IsTypeShape]
  | sum a b => simp [sumD, unfold_fold, IsTypeShape]
  | tri t _ _ _ =>
    cases t with
    | id => simp [idD, unfold_fold, IsTypeShape]
    | supf => simp [unfold_bot, IsTypeShape]
  | fam t _ _ =>
    cases t with
    | sup => simp [unfold_bot, IsTypeShape]
    | pi => simp [piD, unfold_fold, IsTypeShape]
    | sigma => simp [sigmaD, unfold_fold, IsTypeShape]
    | w => simp [wD, unfold_fold, IsTypeShape]
    | wf _ => simp [wfD, unfold_fold, IsTypeShape]
  | _ => simp [unfold_bot, IsTypeShape]

private theorem pTyStep_eq_bot_of_not_isTypeShape (p : ContHom (PairCPO Dom Dom) Dom) {v : D}
    (h : ¬ IsTypeShape (unfoldD v)) : (pTyStep p).fn v = botD := by
  simp only [pTyStep]
  cases hu : unfoldD v with
  | bot => rfl
  | atom t =>
    cases t with
    | zero => rfl
    | _ => rw [hu] at h; exact absurd trivial h
  | tag1 t _ =>
    cases t with
    | squash => rw [hu] at h; exact absurd trivial h
    | _ => rfl
  | sum _ _ => rw [hu] at h; exact absurd trivial h
  | tri t _ _ _ =>
    cases t with
    | id => rw [hu] at h; exact absurd trivial h
    | supf => rfl
  | fam t _ _ =>
    cases t with
    | sup => rfl
    | _ => rw [hu] at h; exact absurd trivial h
  | lam _ _ | pair _ _ _ => rfl

/-- Simultaneous 5-way invariant at projector depth `k`. -/
private def RelInvAt (env : Env) (k : Nat) : Prop :=
  -- (1) conv
  (∀ {ctx T1 T2 t1 t2} {tv v : D},
    RelTyInf env ctx T1 T2 tv →
    RelTyInf env ctx T2 T1 tv →
    RelTyInf env ctx T1 T1 tv →
    RelTyInf env ctx T2 T2 tv →
    DefEq env ctx T1 t1 t2 →
    RelTmInf env ctx T1 t1 t2 v →
    RelTmInf env ctx T2 t1 t2 ((pD_k k).fn (tv, v))) ∧
  -- (2) conv_symm
  (∀ {ctx T1 T2 t1 t2} {tv v : D},
    RelTyInf env ctx T1 T2 tv →
    RelTyInf env ctx T2 T1 tv →
    RelTyInf env ctx T1 T1 tv →
    RelTyInf env ctx T2 T2 tv →
    DefEq env ctx T1 t1 t2 →
    RelTmInf env ctx T1 t1 t2 v →
    RelTmInf env ctx T2 t2 t1 ((pD_k k).fn (tv, v))) ∧
  -- (3) symmTy
  (∀ {ctx A B} {v : D},
    RelTyInf env ctx A B v →
    RelTyInf env ctx B A ((pD_k k).fn (sortD 0, v))) ∧
  -- (4) transTy
  (∀ {ctx A B C} {v : D},
    RelTyInf env ctx A B v →
    RelTyInf env ctx B C v →
    RelTyInf env ctx A C ((pD_k k).fn (sortD 0, v))) ∧
  -- (5) transTm
  (∀ {ctx T t1 t2 t3} {tv v : D},
    RelTyInf env ctx T T tv →
    DefEq env ctx T t1 t2 →
    DefEq env ctx T t2 t3 →
    RelTmInf env ctx T t1 t2 v →
    RelTmInf env ctx T t2 t3 v →
    RelTmInf env ctx T t1 t3 ((pD_k k).fn (tv, v)))

private theorem hasType_binder_dom_wf {env : Env} {ctx : Ctx} {e T : Expr}
    (h : HasType env ctx e T) {d c : Expr}
    (he : e = .pi d c ∨ e = .sigma d c ∨ e = .w d c) : CtxWF env (ctx.push d) :=
  match h with
  | .pi h1 _ => by rcases he with he | he | he <;> cases he; exact .cons (hasType_ctxWF h1) h1
  | .sigma h1 _ => by rcases he with he | he | he <;> cases he; exact .cons (hasType_ctxWF h1) h1
  | .w h1 _ => by rcases he with he | he | he <;> cases he; exact .cons (hasType_ctxWF h1) h1
  | .conv h1 _ => hasType_binder_dom_wf h1 he
  | .var _ _ | .const _ _ | .sort _ _ | .lam _ _ | .app _ _ | .pair _ _ _ _ | .fst _ | .snd _
  | .unit _ | .triv _ | .empty _ | .elimEmpty _ _ | .sum _ _ | .inl _ _ _ | .inr _ _ _
  | .case _ _ _ _ | .nat _ | .zero _ | .natLit _ | .succ _ | .elimNat _ _ _ _
  | .id _ _ _ | .refl _ _ | .j _ _ _ | .sEq _ _ _ | .sRefl _ _ | .sEmpty _ | .elimSEmpty _ _
  | .squash _ | .mkSquash _ _ | .elimSquash _ _ _ | .unsquashEmpty _ | .sup _ _ _ _
  | .elimW _ _ _ | .wf _ _ _ | .supf _ _ _ _ _ | .elimWf _ _ _ =>
      by rcases he with he | he | he <;> cases he
termination_by structural h

private theorem defEqTy_binder_dom_wf {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {A B : Expr}
    (h : DefEqTy env ctx A B) :
    (∀ {d c}, (A = .pi d c ∨ A = .sigma d c ∨ A = .w d c) → CtxWF env (ctx.push d)) ∧
    (∀ {d c}, (B = .pi d c ∨ B = .sigma d c ∨ B = .w d c) → CtxWF env (ctx.push d)) :=
  match h with
  | .ofSort h1 =>
    let ⟨hA, hB⟩ := defEq_reg hClosed h1
    ⟨fun he => hasType_binder_dom_wf hA he, fun he => hasType_binder_dom_wf hB he⟩
  | .topSort _ =>
    ⟨(fun he => by rcases he with he | he | he <;> cases he),
     (fun he => by rcases he with he | he | he <;> cases he)⟩
  | .topPi hd _ _ =>
    let ⟨hd1, hd2⟩ := defEq_reg hClosed hd
    ⟨(fun he => by rcases he with he | he | he <;> cases he; exact .cons (hasType_ctxWF hd1) hd1),
     (fun he => by rcases he with he | he | he <;> cases he; exact .cons (hasType_ctxWF hd2) hd2)⟩
  | .symm h1 =>
    let ih := defEqTy_binder_dom_wf hClosed h1
    ⟨ih.2, ih.1⟩
  | .trans h1 h2 =>
    let ih1 := defEqTy_binder_dom_wf hClosed h1
    let ih2 := defEqTy_binder_dom_wf hClosed h2
    ⟨ih1.1, ih2.2⟩
termination_by structural h

private theorem ctxConv_defEqTy_head {env : Env} (hClosed : EnvClosed env) {ctx : Ctx}
    {d1 d2 c1 c2 : Expr}
    (hd : DefEqTy env ctx d1 d2) (hwf2 : CtxWF env (ctx.push d2))
    (hc : DefEqTy env (ctx.push d1) c1 c2) :
    DefEqTy env (ctx.push d2) c1 c2 := by
  have hwf0 : CtxWF env ctx := defEqTy_ctxWF hd
  have hSub0 : SubstConv env (ctx.push d2) ctx (liftSubst 1 Expr.var) (liftSubst 1 Expr.var) :=
    (SubstConv.id hClosed hwf0).weaken hClosed (.push d2 .zero) hwf2
  have hv0 : HasType env (ctx.push d2) (.var 0) (lift d2 1 0) :=
    .var hwf2 (by rw [ctx_lookup_push_zero])
  have hv0_d1 : DefEq env (ctx.push d2) (substs d1 (liftSubst 1 Expr.var)) (.var 0) (.var 0) := by
    have hls : substs d1 (liftSubst 1 Expr.var) = lift d1 1 0 := by
      have h := (lift_substs d1 Expr.var 1 0).symm
      rw [substs_var] at h; exact h
    rw [hls]
    exact .refl (.conv hv0 (liftCongTy_ext hClosed (.push d2 .zero) hwf2 (.symm hd)))
  have hSub : SubstConv env (ctx.push d2) (ctx.push d1)
      (consSubst (.var 0) (liftSubst 1 Expr.var)) (consSubst (.var 0) (liftSubst 1 Expr.var)) :=
    .cons hSub0 hv0_d1
  have h1 := substs_defEqTy hClosed hSub hc
  have hid : consSubst (.var 0) (liftSubst 1 Expr.var) = Expr.var := by
    funext i; cases i <;> simp [consSubst, liftSubst, lift]
  rwa [hid, substs_var, substs_var] at h1

theorem domPiEq_of_sort {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {l : Level} {d1 d2 : Expr}
    (h : DefEq env ctx (.sort l) d1 d2) : DomPiEq env ctx d1 d2 := by
  intro k ctx' hExt hwf'
  have h' : DefEq env ctx' (.sort l) (lift d1 k 0) (lift d2 k 0) := by
    simpa [lift] using liftCong_ext hClosed hExt hwf' h
  have ⟨hd1, hd2⟩ := defEq_reg hClosed h'
  exact ⟨⟨l, hd1⟩, ⟨l, hd2⟩, .ofSort h',
    fun c hc => .topPi h' hc (ctxConv_defEqTy_head hClosed (.ofSort h') (.cons hwf' hd2) hc)⟩

theorem domPiEq_symm {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {d1 d2 : Expr}
    (h : DomPiEq env ctx d1 d2) : DomPiEq env ctx d2 d1 := by
  intro k ctx' hExt hwf'
  obtain ⟨⟨l1, hd1⟩, ⟨l2, hd2⟩, heq, hpi⟩ := h hExt hwf'
  exact ⟨⟨l2, hd2⟩, ⟨l1, hd1⟩, .symm heq,
    fun c hc => .symm (hpi c (ctxConv_defEqTy_head hClosed (.symm heq) (.cons hwf' hd1) hc))⟩

theorem domPiEq_trans {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {d1 d2 d3 : Expr}
    (h12 : DomPiEq env ctx d1 d2) (h23 : DomPiEq env ctx d2 d3) : DomPiEq env ctx d1 d3 := by
  intro k ctx' hExt hwf'
  obtain ⟨⟨l1, hd1⟩, ⟨l2, hd2⟩, heq12, hpi12⟩ := h12 hExt hwf'
  obtain ⟨_, ⟨l3, hd3⟩, heq23, hpi23⟩ := h23 hExt hwf'
  exact ⟨⟨l1, hd1⟩, ⟨l3, hd3⟩, .trans heq12 heq23,
    fun c hc => .trans (hpi12 c hc) (hpi23 c (ctxConv_defEqTy_head hClosed heq12 (.cons hwf' hd2) hc))⟩

private theorem relTyInf_nat_refl {env : Env} {ctx : Ctx} (hwf : CtxWF env ctx) :
    RelTyInf env ctx .nat .nat natD :=
  relTyInf_nat_iff.mpr ⟨⟨.refl _, .ofSort (.refl (.nat hwf))⟩, ⟨.refl _, .ofSort (.refl (.nat hwf))⟩⟩

private theorem relInv_mkFour {env : Env} {k : Nat} (ih : RelInvAt env k)
    {ctx : Ctx} {A B : Expr} {a : D} (h : RelTyInf env ctx A B a) :
    RelTyInf env ctx A B ((pD_k k).fn (sortD 0, a)) ∧
    RelTyInf env ctx B A ((pD_k k).fn (sortD 0, a)) ∧
    RelTyInf env ctx A A ((pD_k k).fn (sortD 0, a)) ∧
    RelTyInf env ctx B B ((pD_k k).fn (sortD 0, a)) := by
  have h12 := relTyInf_mono (pD_k_defl k (sortD 0) a) h
  have h21 := ih.2.2.1 h
  have h11 : RelTyInf env ctx A A ((pD_k k).fn (sortD 0, a)) := by
    rw [← pD_k_idem k (sortD 0) a]; exact ih.2.2.2.1 h12 h21
  have h22 : RelTyInf env ctx B B ((pD_k k).fn (sortD 0, a)) := by
    rw [← pD_k_idem k (sortD 0) a]; exact ih.2.2.2.1 h21 h12
  exact ⟨h12, h21, h11, h22⟩

private theorem relInv_symmTy_step {env : Env} (hClosed : EnvClosed env) {k : Nat}
    (ih : RelInvAt env k) {ctx : Ctx} {A B : Expr} {v : D}
    (h : RelTyInf env ctx A B v) :
    RelTyInf env ctx B A ((pD_k (k + 1)).fn (sortD 0, v)) := by
      have ⟨_, ihConvSymm, ihSymmTy, _, _⟩ := ih
      have mkFour := fun {ctx A B} {a : D} h => relInv_mkFour ih (ctx := ctx) (A := A) (B := B) (a := a) h
      have hv_eq : v = foldD (unfoldD v) := (foldD_unfoldD v).symm
      simp only [pD_k, pDStep, sortD, unfold_fold]
      simp only [pTyStep]
      cases hu : unfoldD v with
      | atom t =>
        cases t with
        | zero => exact relTyInf_bot _ _ _ _
        | sort l =>
          have hv : v = sortD l := by rw [hv_eq, hu]; rfl
          rw [hv] at h; have ⟨h1, h2⟩ := relTyInf_sort_iff.mp h
          exact relTyInf_sort_iff.mpr ⟨h2, h1⟩
        | unit l =>
          have hv : v = unitD l := by rw [hv_eq, hu]; rfl
          rw [hv] at h; have ⟨h1, h2⟩ := relTyInf_unit_iff.mp h
          exact relTyInf_unit_iff.mpr ⟨h2, h1⟩
        | empty l =>
          have hv : v = emptyD l := by rw [hv_eq, hu]; rfl
          rw [hv] at h; have ⟨h1, h2⟩ := relTyInf_empty_iff.mp h
          exact relTyInf_empty_iff.mpr ⟨h2, h1⟩
        | sEmpty l =>
          have hv : v = sEmptyD l := by rw [hv_eq, hu]; rfl
          rw [hv] at h; have ⟨h1, h2⟩ := relTyInf_sEmpty_iff.mp h
          exact relTyInf_sEmpty_iff.mpr ⟨h2, h1⟩
        | nat =>
          have hv : v = natD := by rw [hv_eq, hu]; rfl
          rw [hv] at h; have ⟨h1, h2⟩ := relTyInf_nat_iff.mp h
          exact relTyInf_nat_iff.mpr ⟨h2, h1⟩
        | sEq => exact relTyInf_sEq env ctx B A
      | tag1 t a =>
        cases t with
        | squash =>
          have hv : v = squashD a := by rw [hv_eq, hu]; rfl
          rw [hv] at h
          obtain ⟨a1, a2, hr1, hr2, heq, hra⟩ := relTyInf_squash_iff.mp h
          exact relTyInf_squash_iff.mpr ⟨a2, a1, hr2, hr1, .symm heq, ihSymmTy hra⟩
        | _ => exact relTyInf_bot _ _ _ _
      | sum a b =>
        have hv : v = sumD a b := by rw [hv_eq, hu]; rfl
        rw [hv] at h
        obtain ⟨a1, b1, a2, b2, hr1, hr2, hAB, he1, he2, hra, hrb⟩ := relTyInf_sum_iff.mp h
        exact relTyInf_sum_iff.mpr ⟨a2, b2, a1, b1, hr2, hr1, .symm hAB, .symm he1, .symm he2,
          ihSymmTy hra, ihSymmTy hrb⟩
      | tri t a x y =>
        cases t with
        | id =>
          have hv : v = idD a x y := by rw [hv_eq, hu]; rfl
          rw [hv] at h
          obtain ⟨a1, x1, y1, a2, x2, y2, hr1, hr2, hAB, heA, heX, heY, hra, hrx, hry⟩ := relTyInf_id_iff.mp h
          have ⟨ha12, ha21, ha11, ha22⟩ := mkFour hra
          exact relTyInf_id_iff.mpr ⟨a2, x2, y2, a1, x1, y1, hr2, hr1, .symm hAB, .symm heA,
            .symm (.conv heX heA), .symm (.conv heY heA), ha21,
            ihConvSymm ha12 ha21 ha11 ha22 heX hrx,
            ihConvSymm ha12 ha21 ha11 ha22 heY hry⟩
        | supf => exact relTyInf_bot _ _ _ _
      | fam t a b =>
        cases t with
        | sup => exact relTyInf_bot _ _ _ _
        | pi =>
          have hv : v = piD a b := by rw [hv_eq, hu]; rfl
          rw [hv] at h
          obtain ⟨d1, c1, d2, c2, hr1, hr2, hAB, hdEq, hcEq, hra, hrb⟩ := relTyInf_pi_iff.mp h
          have ⟨ha12, ha21, ha11, ha22⟩ := mkFour hra
          apply relTyInf_pi_iff.mpr
          refine ⟨d2, c2, d1, c1, hr2, hr1, .symm hAB, .symm hdEq,
            .symm (ctxConv_defEqTy_head hClosed hdEq ((defEqTy_binder_dom_wf hClosed hr2.2).2 (Or.inl rfl)) hcEq), ha21,
            fun {k' ctx'} hExt hwf' u1 u2 w hu_d2 hru_d2 => ?_⟩
          have hdEq' := liftCongTy_ext hClosed hExt hwf' hdEq
          have hu_d1 : DefEq env ctx' (lift d1 k' 0) u2 u1 := .symm (.conv hu_d2 (.symm hdEq'))
          have hru_d1 := ihConvSymm
            (relTyInf_weaken hClosed hExt hwf' ha21) (relTyInf_weaken hClosed hExt hwf' ha12)
            (relTyInf_weaken hClosed hExt hwf' ha22) (relTyInf_weaken hClosed hExt hwf' ha11)
            hu_d2 hru_d2
          exact ihSymmTy (hrb hExt hwf' u2 u1 _ hu_d1 hru_d1)
        | sigma =>
          have hv : v = sigmaD a b := by rw [hv_eq, hu]; rfl
          rw [hv] at h
          obtain ⟨d1, c1, d2, c2, hr1, hr2, hAB, hdEq, hcEq, hra, hrb⟩ := relTyInf_sigma_iff.mp h
          have ⟨ha12, ha21, ha11, ha22⟩ := mkFour hra
          apply relTyInf_sigma_iff.mpr
          refine ⟨d2, c2, d1, c1, hr2, hr1, .symm hAB, .symm hdEq,
            .symm (ctxConv_defEqTy_head hClosed hdEq ((defEqTy_binder_dom_wf hClosed hr2.2).2 (Or.inr (Or.inl rfl))) hcEq), ha21,
            fun {k' ctx'} hExt hwf' u1 u2 w hu_d2 hru_d2 => ?_⟩
          have hdEq' := liftCongTy_ext hClosed hExt hwf' hdEq
          have hu_d1 : DefEq env ctx' (lift d1 k' 0) u2 u1 := .symm (.conv hu_d2 (.symm hdEq'))
          have hru_d1 := ihConvSymm
            (relTyInf_weaken hClosed hExt hwf' ha21) (relTyInf_weaken hClosed hExt hwf' ha12)
            (relTyInf_weaken hClosed hExt hwf' ha22) (relTyInf_weaken hClosed hExt hwf' ha11)
            hu_d2 hru_d2
          exact ihSymmTy (hrb hExt hwf' u2 u1 _ hu_d1 hru_d1)
        | w =>
          have hv : v = wD a b := by rw [hv_eq, hu]; rfl
          rw [hv] at h
          obtain ⟨s1, p1, s2, p2, hr1, hr2, hAB, hsEq, hpEq, hwPi, hdp, hra, hrb⟩ := relTyInf_w_iff.mp h
          have ⟨ha12, ha21, ha11, ha22⟩ := mkFour hra
          apply relTyInf_w_iff.mpr
          refine ⟨s2, p2, s1, p1, hr2, hr1, .symm hAB, .symm hsEq,
            .symm (ctxConv_defEqTy_head hClosed hsEq ((defEqTy_binder_dom_wf hClosed hr2.2).2 (Or.inr (Or.inr rfl))) hpEq),
            fun {k' ctx'} hExt hwf' u1 u2 hu_s2 =>
              .symm (hwPi hExt hwf' u2 u1 (.symm (.conv hu_s2 (.symm (liftCongTy_ext hClosed hExt hwf' hsEq))))),
            fun {k' ctx'} hExt hwf' u1 u2 hu_s2 =>
              domPiEq_symm hClosed (hdp hExt hwf' u2 u1 (.symm (.conv hu_s2 (.symm (liftCongTy_ext hClosed hExt hwf' hsEq))))),
            ha21,
            fun {k' ctx'} hExt hwf' u1 u2 w hu_s2 hru_s2 => ?_⟩
          have hsEq' := liftCongTy_ext hClosed hExt hwf' hsEq
          have hu_s1 : DefEq env ctx' (lift s1 k' 0) u2 u1 := .symm (.conv hu_s2 (.symm hsEq'))
          have hru_s1 := ihConvSymm
            (relTyInf_weaken hClosed hExt hwf' ha21) (relTyInf_weaken hClosed hExt hwf' ha12)
            (relTyInf_weaken hClosed hExt hwf' ha22) (relTyInf_weaken hClosed hExt hwf' ha11)
            hu_s2 hru_s2
          exact ihSymmTy (hrb hExt hwf' u2 u1 _ hu_s1 hru_s1)
        | wf l =>
          have hv : v = wfD l a b := by rw [hv_eq, hu]; rfl
          rw [hv] at h
          obtain ⟨s1, n1, s2, n2, hl, hr1, hr2, hsEq, hnEq, hra, hrb⟩ := relTyInf_wf_iff.mp h
          have ⟨ha12, ha21, ha11, ha22⟩ := mkFour hra
          apply relTyInf_wf_iff.mpr
          refine ⟨s2, n2, s1, n1, hl, hr2, hr1, .symm hsEq,
            .symm (ctxConv_defEq hClosed (.push (.refl ctx) (defEq_reg hClosed hsEq).2 (.symm hsEq)) hnEq), ha21,
            fun {k' ctx'} hExt hwf' u1 u2 w hu_s2 hru_s2 => ?_⟩
          have hsEq' : DefEq env ctx' (.sort l) (lift s1 k' 0) (lift s2 k' 0) := by
            simpa [lift] using liftCong_ext hClosed hExt hwf' hsEq
          have hu_s1 : DefEq env ctx' (lift s1 k' 0) u2 u1 := .symm (.conv hu_s2 (.symm (.ofSort hsEq')))
          have hru_s1 := ihConvSymm
            (relTyInf_weaken hClosed hExt hwf' ha21) (relTyInf_weaken hClosed hExt hwf' ha12)
            (relTyInf_weaken hClosed hExt hwf' ha22) (relTyInf_weaken hClosed hExt hwf' ha11)
            hu_s2 hru_s2
          have hnEq' : DefEq env (ctx'.push (lift s1 k' 0)) .nat (lift n1 k' 1) (lift n2 k' 1) := by
            simpa [lift] using liftCong_ext_under1 hClosed hExt hwf' hnEq
          have hwf_p : CtxWF env (ctx'.push (lift s1 k' 0)) := hasType_ctxWF (defEq_reg hClosed hnEq').1
          have hnSub : DefEq env ctx' .nat (subst (lift n1 k' 1) u2) (subst (lift n2 k' 1) u1) := by
            simpa [subst, substAt] using substCong hClosed hnEq' (.ofSort (.refl (.nat hwf_p))) hu_s1
          have hnat := relTyInf_nat_refl hwf'
          exact ihConvSymm hnat hnat hnat hnat hnSub (hrb hExt hwf' u2 u1 _ hu_s1 hru_s1)
      | _ => exact relTyInf_bot _ _ _ _

private theorem relInv_transTy_step {env : Env} (hClosed : EnvClosed env) {k : Nat}
    (ih : RelInvAt env k) {ctx : Ctx} {A B C : Expr} {v : D}
    (h1 : RelTyInf env ctx A B v) (h2 : RelTyInf env ctx B C v) :
    RelTyInf env ctx A C ((pD_k (k + 1)).fn (sortD 0, v)) := by
      have ⟨ihConv, ihConvSymm, _, ihTransTy, ihTransTm⟩ := ih
      have mkFour := fun {ctx A B} {a : D} h => relInv_mkFour ih (ctx := ctx) (A := A) (B := B) (a := a) h
      have hv_eq : v = foldD (unfoldD v) := (foldD_unfoldD v).symm
      simp only [pD_k, pDStep, sortD, unfold_fold]
      simp only [pTyStep]
      cases hu : unfoldD v with
      | atom t =>
        cases t with
        | zero => exact relTyInf_bot _ _ _ _
        | sort l =>
          have hv : v = sortD l := by rw [hv_eq, hu]; rfl
          rw [hv] at h1 h2
          exact relTyInf_sort_iff.mpr ⟨(relTyInf_sort_iff.mp h1).1, (relTyInf_sort_iff.mp h2).2⟩
        | unit l =>
          have hv : v = unitD l := by rw [hv_eq, hu]; rfl
          rw [hv] at h1 h2
          exact relTyInf_unit_iff.mpr ⟨(relTyInf_unit_iff.mp h1).1, (relTyInf_unit_iff.mp h2).2⟩
        | empty l =>
          have hv : v = emptyD l := by rw [hv_eq, hu]; rfl
          rw [hv] at h1 h2
          exact relTyInf_empty_iff.mpr ⟨(relTyInf_empty_iff.mp h1).1, (relTyInf_empty_iff.mp h2).2⟩
        | sEmpty l =>
          have hv : v = sEmptyD l := by rw [hv_eq, hu]; rfl
          rw [hv] at h1 h2
          exact relTyInf_sEmpty_iff.mpr ⟨(relTyInf_sEmpty_iff.mp h1).1, (relTyInf_sEmpty_iff.mp h2).2⟩
        | nat =>
          have hv : v = natD := by rw [hv_eq, hu]; rfl
          rw [hv] at h1 h2
          exact relTyInf_nat_iff.mpr ⟨(relTyInf_nat_iff.mp h1).1, (relTyInf_nat_iff.mp h2).2⟩
        | sEq => exact relTyInf_sEq env ctx A C
      | tag1 t a =>
        cases t with
        | squash =>
          have hv : v = squashD a := by rw [hv_eq, hu]; rfl
          rw [hv] at h1 h2
          obtain ⟨a1, a2, hr1, hr2, he12, hra12⟩ := relTyInf_squash_iff.mp h1
          obtain ⟨a2', a3, hr2', hr3, he23, hra23⟩ := relTyInf_squash_iff.mp h2
          have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection hdet with hdet; subst hdet
          exact relTyInf_squash_iff.mpr ⟨a1, a3, hr1, hr3, .trans he12 he23, ihTransTy hra12 hra23⟩
        | _ => exact relTyInf_bot _ _ _ _
      | sum a b =>
        have hv : v = sumD a b := by rw [hv_eq, hu]; rfl
        rw [hv] at h1 h2
        obtain ⟨a1, b1, a2, b2, hr1, hr2, hAB, heA12, heB12, hra12, hrb12⟩ := relTyInf_sum_iff.mp h1
        obtain ⟨a2', b2', a3, b3, hr2', hr3, hBC, heA23, heB23, hra23, hrb23⟩ := relTyInf_sum_iff.mp h2
        have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
        injection hdet with ha2 hb2; subst ha2; subst hb2
        exact relTyInf_sum_iff.mpr ⟨a1, b1, a3, b3, hr1, hr3, .trans hAB hBC,
          .trans heA12 heA23, .trans heB12 heB23, ihTransTy hra12 hra23, ihTransTy hrb12 hrb23⟩
      | tri t a x y =>
        cases t with
        | id =>
          have hv : v = idD a x y := by rw [hv_eq, hu]; rfl
          rw [hv] at h1 h2
          obtain ⟨a1, x1, y1, a2, x2, y2, hr1, hr2, hAB, heA12, heX12, heY12, hra12, hrx12, hry12⟩ := relTyInf_id_iff.mp h1
          obtain ⟨a2', x2', y2', a3, x3, y3, hr2', hr3, hBC, heA23, heX23, heY23, hra23, hrx23, hry23⟩ := relTyInf_id_iff.mp h2
          have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection hdet with ha2 hx2 hy2; subst ha2; subst hx2; subst hy2
          have ⟨ha12, ha21, ha11, ha22⟩ := mkFour hra12
          have hrx23_a1 := ihConv ha21 ha12 ha22 ha11 heX23 hrx23
          have hrx12_a1 := relTmInf_mono (pD_k_defl k ((pD_k k).fn (sortD 0, a)) x) hrx12
          have hrx13 : RelTmInf env ctx a1 x1 x3 ((pD_k k).fn ((pD_k k).fn (sortD 0, a), x)) := by
            rw [← pD_k_idem k ((pD_k k).fn (sortD 0, a)) x]
            exact ihTransTm ha11 heX12 (.conv heX23 (.symm heA12)) hrx12_a1 hrx23_a1
          have hry23_a1 := ihConv ha21 ha12 ha22 ha11 heY23 hry23
          have hry12_a1 := relTmInf_mono (pD_k_defl k ((pD_k k).fn (sortD 0, a)) y) hry12
          have hry13 : RelTmInf env ctx a1 y1 y3 ((pD_k k).fn ((pD_k k).fn (sortD 0, a), y)) := by
            rw [← pD_k_idem k ((pD_k k).fn (sortD 0, a)) y]
            exact ihTransTm ha11 heY12 (.conv heY23 (.symm heA12)) hry12_a1 hry23_a1
          exact relTyInf_id_iff.mpr ⟨a1, x1, y1, a3, x3, y3, hr1, hr3, .trans hAB hBC,
            .trans heA12 heA23, .trans heX12 (.conv heX23 (.symm heA12)),
            .trans heY12 (.conv heY23 (.symm heA12)), ihTransTy hra12 hra23, hrx13, hry13⟩
        | supf => exact relTyInf_bot _ _ _ _
      | fam t a b =>
        cases t with
        | sup => exact relTyInf_bot _ _ _ _
        | pi =>
          have hv : v = piD a b := by rw [hv_eq, hu]; rfl
          rw [hv] at h1 h2
          obtain ⟨d1, c1, d2, c2, hr1, hr2, hAB, hd12, hc12, hra12, hrb12⟩ := relTyInf_pi_iff.mp h1
          obtain ⟨d2', c2', d3, c3, hr2', hr3, hBC, hd23, hc23, hra23, hrb23⟩ := relTyInf_pi_iff.mp h2
          have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection hdet with hd2 hc2; subst hd2; subst hc2
          have ⟨ha12, ha21, ha11, ha22⟩ := mkFour hra12
          apply relTyInf_pi_iff.mpr
          refine ⟨d1, c1, d3, c3, hr1, hr3, .trans hAB hBC, .trans hd12 hd23,
            .trans hc12 (ctxConv_defEqTy_head hClosed (.symm hd12) ((defEqTy_binder_dom_wf hClosed hr1.2).2 (Or.inl rfl)) hc23),
            ihTransTy hra12 hra23,
            fun {k' ctx'} hExt hwf' u1 u2 w hu hru => ?_⟩
          have hd12' := liftCongTy_ext hClosed hExt hwf' hd12
          have hu12_d2 : DefEq env ctx' (lift d2 k' 0) u1 u2 := .conv hu hd12'
          have hu22_d2 : DefEq env ctx' (lift d2 k' 0) u2 u2 := .refl (defEq_reg hClosed hu12_d2).2
          have hru12_d2 := ihConv
            (relTyInf_weaken hClosed hExt hwf' ha12) (relTyInf_weaken hClosed hExt hwf' ha21)
            (relTyInf_weaken hClosed hExt hwf' ha11) (relTyInf_weaken hClosed hExt hwf' ha22) hu hru
          have hru21_d2 := ihConvSymm
            (relTyInf_weaken hClosed hExt hwf' ha12) (relTyInf_weaken hClosed hExt hwf' ha21)
            (relTyInf_weaken hClosed hExt hwf' ha11) (relTyInf_weaken hClosed hExt hwf' ha22) hu hru
          have hru22_d2 : RelTmInf env ctx' (lift d2 k' 0) u2 u2 ((pD_k k).fn ((pD_k k).fn (sortD 0, a), w)) := by
            rw [← pD_k_idem k ((pD_k k).fn (sortD 0, a)) w]
            exact ihTransTm (relTyInf_weaken hClosed hExt hwf' ha22) (.symm hu12_d2) hu12_d2 hru21_d2 hru12_d2
          have hru_d1 := relTmInf_mono (pD_k_defl k ((pD_k k).fn (sortD 0, a)) w) hru
          exact ihTransTy (hrb12 hExt hwf' u1 u2 _ hu hru_d1) (hrb23 hExt hwf' u2 u2 _ hu22_d2 hru22_d2)
        | sigma =>
          have hv : v = sigmaD a b := by rw [hv_eq, hu]; rfl
          rw [hv] at h1 h2
          obtain ⟨d1, c1, d2, c2, hr1, hr2, hAB, hd12, hc12, hra12, hrb12⟩ := relTyInf_sigma_iff.mp h1
          obtain ⟨d2', c2', d3, c3, hr2', hr3, hBC, hd23, hc23, hra23, hrb23⟩ := relTyInf_sigma_iff.mp h2
          have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection hdet with hd2 hc2; subst hd2; subst hc2
          have ⟨ha12, ha21, ha11, ha22⟩ := mkFour hra12
          apply relTyInf_sigma_iff.mpr
          refine ⟨d1, c1, d3, c3, hr1, hr3, .trans hAB hBC, .trans hd12 hd23,
            .trans hc12 (ctxConv_defEqTy_head hClosed (.symm hd12) ((defEqTy_binder_dom_wf hClosed hr1.2).2 (Or.inr (Or.inl rfl))) hc23),
            ihTransTy hra12 hra23,
            fun {k' ctx'} hExt hwf' u1 u2 w hu hru => ?_⟩
          have hd12' := liftCongTy_ext hClosed hExt hwf' hd12
          have hu12_d2 : DefEq env ctx' (lift d2 k' 0) u1 u2 := .conv hu hd12'
          have hu22_d2 : DefEq env ctx' (lift d2 k' 0) u2 u2 := .refl (defEq_reg hClosed hu12_d2).2
          have hru12_d2 := ihConv
            (relTyInf_weaken hClosed hExt hwf' ha12) (relTyInf_weaken hClosed hExt hwf' ha21)
            (relTyInf_weaken hClosed hExt hwf' ha11) (relTyInf_weaken hClosed hExt hwf' ha22) hu hru
          have hru21_d2 := ihConvSymm
            (relTyInf_weaken hClosed hExt hwf' ha12) (relTyInf_weaken hClosed hExt hwf' ha21)
            (relTyInf_weaken hClosed hExt hwf' ha11) (relTyInf_weaken hClosed hExt hwf' ha22) hu hru
          have hru22_d2 : RelTmInf env ctx' (lift d2 k' 0) u2 u2 ((pD_k k).fn ((pD_k k).fn (sortD 0, a), w)) := by
            rw [← pD_k_idem k ((pD_k k).fn (sortD 0, a)) w]
            exact ihTransTm (relTyInf_weaken hClosed hExt hwf' ha22) (.symm hu12_d2) hu12_d2 hru21_d2 hru12_d2
          have hru_d1 := relTmInf_mono (pD_k_defl k ((pD_k k).fn (sortD 0, a)) w) hru
          exact ihTransTy (hrb12 hExt hwf' u1 u2 _ hu hru_d1) (hrb23 hExt hwf' u2 u2 _ hu22_d2 hru22_d2)
        | w =>
          have hv : v = wD a b := by rw [hv_eq, hu]; rfl
          rw [hv] at h1 h2
          obtain ⟨s1, p1, s2, p2, hr1, hr2, hAB, hs12, hp12, hwPi12, hdp12, hra12, hrb12⟩ := relTyInf_w_iff.mp h1
          obtain ⟨s2', p2', s3, p3, hr2', hr3, hBC, hs23, hp23, hwPi23, hdp23, hra23, hrb23⟩ := relTyInf_w_iff.mp h2
          have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection hdet with hs2 hp2; subst hs2; subst hp2
          have ⟨ha12, ha21, ha11, ha22⟩ := mkFour hra12
          apply relTyInf_w_iff.mpr
          refine ⟨s1, p1, s3, p3, hr1, hr3, .trans hAB hBC, .trans hs12 hs23,
            .trans hp12 (ctxConv_defEqTy_head hClosed (.symm hs12) ((defEqTy_binder_dom_wf hClosed hr1.2).2 (Or.inr (Or.inr rfl))) hp23),
            fun {k' ctx'} hExt hwf' u1 u2 hu =>
              .trans (hwPi12 hExt hwf' u1 u2 hu)
                (hwPi23 hExt hwf' u2 u2 (.refl (defEq_reg hClosed (.conv hu (liftCongTy_ext hClosed hExt hwf' hs12))).2)),
            fun {k' ctx'} hExt hwf' u1 u2 hu =>
              domPiEq_trans hClosed (hdp12 hExt hwf' u1 u2 hu)
                (hdp23 hExt hwf' u2 u2 (.refl (defEq_reg hClosed (.conv hu (liftCongTy_ext hClosed hExt hwf' hs12))).2)),
            ihTransTy hra12 hra23,
            fun {k' ctx'} hExt hwf' u1 u2 w hu hru => ?_⟩
          have hs12' := liftCongTy_ext hClosed hExt hwf' hs12
          have hu12_s2 : DefEq env ctx' (lift s2 k' 0) u1 u2 := .conv hu hs12'
          have hu22_s2 : DefEq env ctx' (lift s2 k' 0) u2 u2 := .refl (defEq_reg hClosed hu12_s2).2
          have hru12_s2 := ihConv
            (relTyInf_weaken hClosed hExt hwf' ha12) (relTyInf_weaken hClosed hExt hwf' ha21)
            (relTyInf_weaken hClosed hExt hwf' ha11) (relTyInf_weaken hClosed hExt hwf' ha22) hu hru
          have hru21_s2 := ihConvSymm
            (relTyInf_weaken hClosed hExt hwf' ha12) (relTyInf_weaken hClosed hExt hwf' ha21)
            (relTyInf_weaken hClosed hExt hwf' ha11) (relTyInf_weaken hClosed hExt hwf' ha22) hu hru
          have hru22_s2 : RelTmInf env ctx' (lift s2 k' 0) u2 u2 ((pD_k k).fn ((pD_k k).fn (sortD 0, a), w)) := by
            rw [← pD_k_idem k ((pD_k k).fn (sortD 0, a)) w]
            exact ihTransTm (relTyInf_weaken hClosed hExt hwf' ha22) (.symm hu12_s2) hu12_s2 hru21_s2 hru12_s2
          have hru_s1 := relTmInf_mono (pD_k_defl k ((pD_k k).fn (sortD 0, a)) w) hru
          exact ihTransTy (hrb12 hExt hwf' u1 u2 _ hu hru_s1) (hrb23 hExt hwf' u2 u2 _ hu22_s2 hru22_s2)
        | wf l =>
          have hv : v = wfD l a b := by rw [hv_eq, hu]; rfl
          rw [hv] at h1 h2
          obtain ⟨s1, n1, s2, n2, hl, hr1, hr2, hs12, hn12, hra12, hrb12⟩ := relTyInf_wf_iff.mp h1
          obtain ⟨s2', n2', s3, n3, _, hr2', hr3, hs23, hn23, hra23, hrb23⟩ := relTyInf_wf_iff.mp h2
          have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection hdet with _ hs2 hn2; subst hs2; subst hn2
          have ⟨ha12, ha21, ha11, ha22⟩ := mkFour hra12
          apply relTyInf_wf_iff.mpr
          refine ⟨s1, n1, s3, n3, hl, hr1, hr3, .trans hs12 hs23,
            .trans hn12 (ctxConv_defEq hClosed (.push (.refl ctx) (defEq_reg hClosed hs12).1 hs12) hn23),
            ihTransTy hra12 hra23,
            fun {k' ctx'} hExt hwf' u1 u2 w hu hru => ?_⟩
          have hs12' : DefEq env ctx' (.sort l) (lift s1 k' 0) (lift s2 k' 0) := by
            simpa [lift] using liftCong_ext hClosed hExt hwf' hs12
          have hu12_s2 : DefEq env ctx' (lift s2 k' 0) u1 u2 := .conv hu (.ofSort hs12')
          have hu22_s2 : DefEq env ctx' (lift s2 k' 0) u2 u2 := .refl (defEq_reg hClosed hu12_s2).2
          have hru12_s2 := ihConv
            (relTyInf_weaken hClosed hExt hwf' ha12) (relTyInf_weaken hClosed hExt hwf' ha21)
            (relTyInf_weaken hClosed hExt hwf' ha11) (relTyInf_weaken hClosed hExt hwf' ha22) hu hru
          have hru21_s2 := ihConvSymm
            (relTyInf_weaken hClosed hExt hwf' ha12) (relTyInf_weaken hClosed hExt hwf' ha21)
            (relTyInf_weaken hClosed hExt hwf' ha11) (relTyInf_weaken hClosed hExt hwf' ha22) hu hru
          have hru22_s2 : RelTmInf env ctx' (lift s2 k' 0) u2 u2 ((pD_k k).fn ((pD_k k).fn (sortD 0, a), w)) := by
            rw [← pD_k_idem k ((pD_k k).fn (sortD 0, a)) w]
            exact ihTransTm (relTyInf_weaken hClosed hExt hwf' ha22) (.symm hu12_s2) hu12_s2 hru21_s2 hru12_s2
          have hru_s1 := relTmInf_mono (pD_k_defl k ((pD_k k).fn (sortD 0, a)) w) hru
          have hn12' : DefEq env (ctx'.push (lift s1 k' 0)) .nat (lift n1 k' 1) (lift n2 k' 1) := by
            simpa [lift] using liftCong_ext_under1 hClosed hExt hwf' hn12
          have hn23' : DefEq env (ctx'.push (lift s2 k' 0)) .nat (lift n2 k' 1) (lift n3 k' 1) := by
            simpa [lift] using liftCong_ext_under1 hClosed hExt hwf' hn23
          have hnSub12 : DefEq env ctx' .nat (subst (lift n1 k' 1) u1) (subst (lift n2 k' 1) u2) := by
            simpa [subst, substAt] using substCong hClosed hn12' (.ofSort (.refl (.nat (hasType_ctxWF (defEq_reg hClosed hn12').1)))) hu
          have hnSub23 : DefEq env ctx' .nat (subst (lift n2 k' 1) u2) (subst (lift n3 k' 1) u2) := by
            simpa [subst, substAt] using substCong hClosed hn23' (.ofSort (.refl (.nat (hasType_ctxWF (defEq_reg hClosed hn23').1)))) hu22_s2
          exact ihTransTm (relTyInf_nat_refl hwf') hnSub12 hnSub23
            (hrb12 hExt hwf' u1 u2 _ hu hru_s1) (hrb23 hExt hwf' u2 u2 _ hu22_s2 hru22_s2)
      | _ => exact relTyInf_bot _ _ _ _

private theorem relInv_conv_step {env : Env} (hClosed : EnvClosed env) {k : Nat}
    (ih : RelInvAt env k) {ctx : Ctx} {T1 T2 t1 t2 : Expr} {tv v : D}
    (hT12 : RelTyInf env ctx T1 T2 tv) (hT21 : RelTyInf env ctx T2 T1 tv)
    (hT11 : RelTyInf env ctx T1 T1 tv) (hT22 : RelTyInf env ctx T2 T2 tv)
    (hEq : DefEq env ctx T1 t1 t2) (ht : RelTmInf env ctx T1 t1 t2 v) :
    RelTmInf env ctx T2 t1 t2 ((pD_k (k + 1)).fn (tv, v)) := by
      have ⟨ihConv, ihConvSymm, _, _, ihTransTm⟩ := ih
      have htv_eq : tv = foldD (unfoldD tv) := (foldD_unfoldD tv).symm
      have hv_eq : v = foldD (unfoldD v) := (foldD_unfoldD v).symm
      simp only [pD_k, pDStep]
      cases htv : unfoldD tv with
      | atom t =>
        cases t with
        | sort _ =>
          by_cases hs : IsTypeShape (unfoldD v)
          · have hty : RelTyInf env ctx t1 t2 v := (relTmInf_iff_relTyInf_of_isTypeShape hs).mp ht
            have hty' : RelTyInf env ctx t1 t2 ((pTyStep (pD_k k)).fn v) :=
              relTyInf_mono (by have h := pD_k_defl (k + 1) (sortD 0) v; simp only [pD_k, pDStep, sortD, unfold_fold] at h; exact h) hty
            exact (relTmInf_iff_relTyInf_of_isTypeShape (isTypeShape_pTyStep (pD_k k) v)).mpr hty'
          · rw [pTyStep_eq_bot_of_not_isTypeShape (pD_k k) hs]; exact relTmInf_bot _ _ _ _ _
        | nat =>
          simp only [pNatStep, elimNatStep, tag1Hom, ContHom.comp, ContHom.pair, ContHom.const, ContHom.id, ContHom.fst, ContHom.snd]
          cases hv : unfoldD v with
          | atom tv' =>
            cases tv' with
            | zero =>
              have hvv : v = zeroD := by rw [hv_eq, hv]; rfl
              rw [hvv] at ht; exact relTmInf_zero_iff.mpr (relTmInf_zero_iff.mp ht)
            | _ => exact relTmInf_bot _ _ _ _ _
          | tag1 tv' m =>
            cases tv' with
            | succ =>
              have hvv : v = succD m := by rw [hv_eq, hv]; rfl
              rw [hvv] at ht
              obtain ⟨k1, k2, hr1, hr2, hkEq, hrm⟩ := relTmInf_succ_iff.mp ht
              exact relTmInf_succ_iff.mpr ⟨k1, k2, hr1, hr2, hkEq, relTmInf_mono (pD_k_defl k natD m) hrm⟩
            | _ => exact relTmInf_bot _ _ _ _ _
          | _ => exact relTmInf_bot _ _ _ _ _
        | _ => exact relTmInf_bot _ _ _ _ _
      | sum a b =>
        have htvs : tv = sumD a b := by rw [htv_eq, htv]; rfl
        rw [htvs] at hT12 hT21 hT11 hT22
        obtain ⟨a1, b1, a2, b2, hr1, hr2, hAB, heA, heB, hra12, hrb12⟩ := relTyInf_sum_iff.mp hT12
        obtain ⟨a2', b2', a1', b1', hr2', hr1', _, _, _, hra21, hrb21⟩ := relTyInf_sum_iff.mp hT21
        have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
        have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
        injection hdet1 with ha1 hb1; injection hdet2 with ha2 hb2; subst ha1; subst hb1; subst ha2; subst hb2
        obtain ⟨a1a, b1a, a1b, b1b, hr1a, hr1b, _, _, _, hra11, hrb11⟩ := relTyInf_sum_iff.mp hT11
        have hd1a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1a.1
        have hd1b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1b.1
        injection hd1a with h1 h2; injection hd1b with h3 h4; subst h1; subst h2; subst h3; subst h4
        obtain ⟨a2a, b2a, a2b, b2b, hr2a, hr2b, _, _, _, hra22, hrb22⟩ := relTyInf_sum_iff.mp hT22
        have hd2a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2a.1
        have hd2b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2b.1
        injection hd2a with h1 h2; injection hd2b with h3 h4; subst h1; subst h2; subst h3; subst h4
        have hSumEq : DefEqTy env ctx (.sum a1 b1) (.sum a2 b2) := .trans (.symm hr1.2) (.trans hAB hr2.2)
        simp only [pSumStep, caseHom, tag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd]
        cases hv : unfoldD v with
        | tag1 tv' x =>
          cases tv' with
          | inl =>
            have hvv : v = inlD x := by rw [hv_eq, hv]; rfl
            rw [hvv] at ht
            apply relTmInf_inl_iff.mpr
            intro k' ctx' hExt hwf' lTy rTy hred2
            have hr2w := typedReducesTy_weaken hClosed hExt hwf' hr2
            have hlift : lift (.sum a2 b2) k' 0 = .sum (lift a2 k' 0) (lift b2 k' 0) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
            rw [hlift] at hr2w
            have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred2.1 hr2w.1
            injection hdet with hl hr; subst hl; subst hr
            have hr1w : TypedReducesTy env ctx' (lift T1 k' 0) (.sum (lift a1 k' 0) (lift b1 k' 0)) := by
              have h := typedReducesTy_weaken hClosed hExt hwf' hr1
              have hl1 : lift (.sum a1 b1) k' 0 = .sum (lift a1 k' 0) (lift b1 k' 0) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
              rwa [hl1] at h
            obtain ⟨x1a, x1b, u1, x2a, x2b, u2, hru1, hru2, heU, hru⟩ := relTmInf_inl_iff.mp ht hExt hwf' _ _ hr1w
            have hSumEq' : DefEqTy env ctx' (.sum (lift a1 k' 0) (lift b1 k' 0)) (.sum (lift a2 k' 0) (lift b2 k' 0)) := by
              have h := liftCongTy_ext hClosed hExt hwf' hSumEq
              have hl1 : lift (.sum a1 b1) k' 0 = .sum (lift a1 k' 0) (lift b1 k' 0) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
              rwa [hl1, hlift] at h
            exact ⟨x1a, x1b, u1, x2a, x2b, u2,
              ⟨hru1.1, .conv hru1.2 hSumEq'⟩, ⟨hru2.1, .conv hru2.2 hSumEq'⟩,
              .conv heU (liftCongTy_ext hClosed hExt hwf' heA),
              ihConv (relTyInf_weaken hClosed hExt hwf' hra12) (relTyInf_weaken hClosed hExt hwf' hra21)
                (relTyInf_weaken hClosed hExt hwf' hra11) (relTyInf_weaken hClosed hExt hwf' hra22) heU hru⟩
          | inr =>
            have hvv : v = inrD x := by rw [hv_eq, hv]; rfl
            rw [hvv] at ht
            apply relTmInf_inr_iff.mpr
            intro k' ctx' hExt hwf' lTy rTy hred2
            have hr2w := typedReducesTy_weaken hClosed hExt hwf' hr2
            have hlift : lift (.sum a2 b2) k' 0 = .sum (lift a2 k' 0) (lift b2 k' 0) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
            rw [hlift] at hr2w
            have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred2.1 hr2w.1
            injection hdet with hl hr; subst hl; subst hr
            have hr1w : TypedReducesTy env ctx' (lift T1 k' 0) (.sum (lift a1 k' 0) (lift b1 k' 0)) := by
              have h := typedReducesTy_weaken hClosed hExt hwf' hr1
              have hl1 : lift (.sum a1 b1) k' 0 = .sum (lift a1 k' 0) (lift b1 k' 0) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
              rwa [hl1] at h
            obtain ⟨x1a, x1b, u1, x2a, x2b, u2, hru1, hru2, heU, hru⟩ := relTmInf_inr_iff.mp ht hExt hwf' _ _ hr1w
            have hSumEq' : DefEqTy env ctx' (.sum (lift a1 k' 0) (lift b1 k' 0)) (.sum (lift a2 k' 0) (lift b2 k' 0)) := by
              have h := liftCongTy_ext hClosed hExt hwf' hSumEq
              have hl1 : lift (.sum a1 b1) k' 0 = .sum (lift a1 k' 0) (lift b1 k' 0) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
              rwa [hl1, hlift] at h
            exact ⟨x1a, x1b, u1, x2a, x2b, u2,
              ⟨hru1.1, .conv hru1.2 hSumEq'⟩, ⟨hru2.1, .conv hru2.2 hSumEq'⟩,
              .conv heU (liftCongTy_ext hClosed hExt hwf' heB),
              ihConv (relTyInf_weaken hClosed hExt hwf' hrb12) (relTyInf_weaken hClosed hExt hwf' hrb21)
                (relTyInf_weaken hClosed hExt hwf' hrb11) (relTyInf_weaken hClosed hExt hwf' hrb22) heU hru⟩
          | _ => exact relTmInf_bot _ _ _ _ _
        | _ => exact relTmInf_bot _ _ _ _ _
      | tri t a x y =>
        cases t with
        | id =>
          have htvi : tv = idD a x y := by rw [htv_eq, htv]; rfl
          rw [htvi] at hT12 hT21 hT11 hT22
          obtain ⟨a1, x1, y1, a2, x2, y2, hr1, hr2, hAB, heA, heX, heY, hra12, hrx12, hry12⟩ := relTyInf_id_iff.mp hT12
          obtain ⟨a2', x2', y2', a1', x1', y1', hr2', hr1', _, _, _, _, hra21, _, _⟩ := relTyInf_id_iff.mp hT21
          have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
          have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection hdet1 with h1 h2 h3; injection hdet2 with h4 h5 h6
          subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
          obtain ⟨a1a, _, _, a1b, _, _, hr1a, hr1b, _, _, _, _, hra11, _, _⟩ := relTyInf_id_iff.mp hT11
          have hd1a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1a.1
          have hd1b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1b.1
          injection hd1a with h1 _ _; injection hd1b with h2 _ _; subst h1; subst h2
          obtain ⟨a2a, _, _, a2b, _, _, hr2a, hr2b, _, _, _, _, hra22, _, _⟩ := relTyInf_id_iff.mp hT22
          have hd2a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2a.1
          have hd2b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2b.1
          injection hd2a with h1 _ _; injection hd2b with h2 _ _; subst h1; subst h2
          have hIdEq : DefEqTy env ctx (.id a1 x1 y1) (.id a2 x2 y2) := .trans (.symm hr1.2) (.trans hAB hr2.2)
          simp only [pIdStep, matchTag1Hom, tag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, meetDHom]
          cases hv : unfoldD v with
          | tag1 tv' z =>
            cases tv' with
            | refl =>
              have hvv : v = reflD z := by rw [hv_eq, hv]; rfl
              rw [hvv] at ht
              apply relTmInf_refl_iff.mpr
              intro k' ctx' hExt hwf' aTy lTy rTy hred2
              have hr2w := typedReducesTy_weaken hClosed hExt hwf' hr2
              have hlift2 : lift (.id a2 x2 y2) k' 0 = .id (lift a2 k' 0) (lift x2 k' 0) (lift y2 k' 0) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
              rw [hlift2] at hr2w
              have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred2.1 hr2w.1
              injection hdet with ha hl hr; subst ha; subst hl; subst hr
              have hlift1 : lift (.id a1 x1 y1) k' 0 = .id (lift a1 k' 0) (lift x1 k' 0) (lift y1 k' 0) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
              have hr1w : TypedReducesTy env ctx' (lift T1 k' 0) (.id (lift a1 k' 0) (lift x1 k' 0) (lift y1 k' 0)) := by
                have h := typedReducesTy_weaken hClosed hExt hwf' hr1; rwa [hlift1] at h
              obtain ⟨t1', u1, t2', u2, hru1, hru2, heU, heLx, heRy, hru, hrl, hrr⟩ := relTmInf_refl_iff.mp ht hExt hwf' _ _ _ hr1w
              have hIdEq' : DefEqTy env ctx' (.id (lift a1 k' 0) (lift x1 k' 0) (lift y1 k' 0))
                  (.id (lift a2 k' 0) (lift x2 k' 0) (lift y2 k' 0)) := by
                have h := liftCongTy_ext hClosed hExt hwf' hIdEq; rwa [hlift1, hlift2] at h
              have heA' := liftCongTy_ext hClosed hExt hwf' heA
              have heX' := liftCong_ext hClosed hExt hwf' heX
              have heY' := liftCong_ext hClosed hExt hwf' heY
              have hra12' := relTyInf_weaken hClosed hExt hwf' hra12
              have hra21' := relTyInf_weaken hClosed hExt hwf' hra21
              have hra11' := relTyInf_weaken hClosed hExt hwf' hra11
              have hra22' := relTyInf_weaken hClosed hExt hwf' hra22
              have hle_z : Dom.le (meetD z (meetD x y)) z := meetD_le_left z _
              have hle_x : Dom.le (meetD z (meetD x y)) x := Dom.le_trans (meetD_le_right z _) (meetD_le_left x y)
              have hle_y : Dom.le (meetD z (meetD x y)) y := Dom.le_trans (meetD_le_right z _) (meetD_le_right x y)
              have hrl21 := ihConvSymm hra12' hra21' hra11' hra22' heX' (relTmInf_mono hle_x (relTmInf_weaken hClosed hExt hwf' hrx12))
              have hrl1u := ihConv hra12' hra21' hra11' hra22' heLx (relTmInf_mono hle_z hrl)
              have hrr21 := ihConvSymm hra12' hra21' hra11' hra22' heY' (relTmInf_mono hle_y (relTmInf_weaken hClosed hExt hwf' hry12))
              have hrr1u := ihConv hra12' hra21' hra11' hra22' heRy (relTmInf_mono hle_z hrr)
              exact ⟨t1', u1, t2', u2,
                ⟨hru1.1, .conv hru1.2 hIdEq'⟩, ⟨hru2.1, .conv hru2.2 hIdEq'⟩,
                .conv heU heA',
                .trans (.symm (.conv heX' heA')) (.conv heLx heA'),
                .trans (.symm (.conv heY' heA')) (.conv heRy heA'),
                ihConv hra12' hra21' hra11' hra22' heU (relTmInf_mono hle_z hru),
                by change RelTmInf _ _ _ _ _ ((pD_k k).fn (a, meetD z (meetD x y))); rw [← pD_k_idem k a (meetD z (meetD x y))]; exact ihTransTm hra22' (.symm (.conv heX' heA')) (.conv heLx heA') hrl21 hrl1u,
                by change RelTmInf _ _ _ _ _ ((pD_k k).fn (a, meetD z (meetD x y))); rw [← pD_k_idem k a (meetD z (meetD x y))]; exact ihTransTm hra22' (.symm (.conv heY' heA')) (.conv heRy heA') hrr21 hrr1u⟩
            | _ => exact relTmInf_bot _ _ _ _ _
          | _ => exact relTmInf_bot _ _ _ _ _
        | supf => exact relTmInf_bot _ _ _ _ _
      | fam t a b =>
        cases t with
        | pi =>
          have htvp : tv = piD a b := by rw [htv_eq, htv]; rfl
          rw [htvp] at hT12 hT21 hT11 hT22
          obtain ⟨d1, c1, d2, c2, hr1, hr2, _, hdEq, hcEq, hra12, hrb12⟩ := relTyInf_pi_iff.mp hT12
          obtain ⟨d2', c2', d1', c1', hr2', hr1', _, _, _, hra21, hrb21⟩ := relTyInf_pi_iff.mp hT21
          have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
          have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection hdet1 with h1 h2; injection hdet2 with h3 h4; subst h1; subst h2; subst h3; subst h4
          obtain ⟨d1a, c1a, d1b, c1b, hr1a, hr1b, _, _, _, hra11, hrb11⟩ := relTyInf_pi_iff.mp hT11
          have hd1a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1a.1
          have hd1b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1b.1
          injection hd1a with h1 h2; injection hd1b with h3 h4; subst h1; subst h2; subst h3; subst h4
          obtain ⟨d2a, c2a, d2b, c2b, hr2a, hr2b, _, _, _, hra22, hrb22⟩ := relTyInf_pi_iff.mp hT22
          have hd2a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2a.1
          have hd2b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2b.1
          injection hd2a with h1 h2; injection hd2b with h3 h4; subst h1; subst h2; subst h3; subst h4
          apply relTmInf_lam_iff.mpr
          intro k' ctx' hExt hwf' d c hred2 u1 u2 w hu_d2 hru_d2
          have hr2w := typedReducesTy_weaken hClosed hExt hwf' hr2
          have hlift2 : lift (.pi d2 c2) k' 0 = .pi (lift d2 k' 0) (lift c2 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
          rw [hlift2] at hr2w
          have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred2.1 hr2w.1
          injection hdet with hd hc; subst hd; subst hc
          have hlift1 : lift (.pi d1 c1) k' 0 = .pi (lift d1 k' 0) (lift c1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
          have hr1w : TypedReducesTy env ctx' (lift T1 k' 0) (.pi (lift d1 k' 0) (lift c1 k' 1)) := by
            have h := typedReducesTy_weaken hClosed hExt hwf' hr1; rwa [hlift1] at h
          have hdEq' := liftCongTy_ext hClosed hExt hwf' hdEq
          have hu_d1 : DefEq env ctx' (lift d1 k' 0) u1 u2 := .conv hu_d2 (.symm hdEq')
          have hu11_d1 : DefEq env ctx' (lift d1 k' 0) u1 u1 := .refl (defEq_reg hClosed hu_d1).1
          have hu11_d2 : DefEq env ctx' (lift d2 k' 0) u1 u1 := .refl (defEq_reg hClosed hu_d2).1
          have hra12' := relTyInf_weaken hClosed hExt hwf' hra12
          have hra21' := relTyInf_weaken hClosed hExt hwf' hra21
          have hra11' := relTyInf_weaken hClosed hExt hwf' hra11
          have hra22' := relTyInf_weaken hClosed hExt hwf' hra22
          have hru12_d1 := ihConv hra21' hra12' hra22' hra11' hu_d2 hru_d2
          have hru21_d1 := ihConvSymm hra21' hra12' hra22' hra11' hu_d2 hru_d2
          have hru11_d1 : RelTmInf env ctx' (lift d1 k' 0) u1 u1 ((pD_k k).fn (a, w)) := by
            rw [← pD_k_idem k a w]; exact ihTransTm hra11' hu_d1 (.symm hu_d1) hru12_d1 hru21_d1
          have hru12_d2 := relTmInf_mono (pD_k_defl k a w) hru_d2
          have hru21_d2 := ihConvSymm hra22' hra22' hra22' hra22' hu_d2 hru_d2
          have hru11_d2 : RelTmInf env ctx' (lift d2 k' 0) u1 u1 ((pD_k k).fn (a, w)) := by
            rw [← pD_k_idem k a w]; exact ihTransTm hra22' hu_d2 (.symm hu_d2) hru12_d2 hru21_d2
          have hc12' := hrb12 hExt hwf' u1 u1 _ hu11_d1 hru11_d1
          have hc21' := hrb21 hExt hwf' u1 u1 _ hu11_d2 hru11_d2
          have hc11' := hrb11 hExt hwf' u1 u1 _ hu11_d1 hru11_d1
          have hc22' := hrb22 hExt hwf' u1 u1 _ hu11_d2 hru11_d2
          have ht' := relTmInf_weaken hClosed hExt hwf' ht
          have happ := relTmInf_appD hwf' ht' hr1w hu_d1 hru12_d1
          have hEq' : DefEq env ctx' (.pi (lift d1 k' 0) (lift c1 k' 1)) (lift t1 k' 0) (lift t2 k' 0) :=
            .conv (liftCong_ext hClosed hExt hwf' hEq) hr1w.2
          have hc1_is : IsType env (ctx'.push (lift d1 k' 0)) (lift c1 k' 1) :=
            (liftCongTy_ext_under1 hClosed hExt hwf' hcEq).isType_left
          have happEq : DefEq env ctx' (subst (lift c1 k' 1) u1) (.app (lift t1 k' 0) u1) (.app (lift t2 k' 0) u2) :=
            .congApp hEq' hu_d1 (.symm (substValCongTy hClosed hc1_is hu_d1))
          exact ihConv hc12' hc21' hc11' hc22' happEq happ
        | sigma =>
          have htvs : tv = sigmaD a b := by rw [htv_eq, htv]; rfl
          rw [htvs] at hT12 hT21 hT11 hT22
          obtain ⟨d1, c1, d2, c2, hr1, hr2, _, hdEq, hcEq, hra12, hrb12⟩ := relTyInf_sigma_iff.mp hT12
          obtain ⟨d2', c2', d1', c1', hr2', hr1', _, _, _, hra21, hrb21⟩ := relTyInf_sigma_iff.mp hT21
          have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
          have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection hdet1 with h1 h2; injection hdet2 with h3 h4; subst h1; subst h2; subst h3; subst h4
          obtain ⟨d1a, c1a, d1b, c1b, hr1a, hr1b, _, _, _, hra11, hrb11⟩ := relTyInf_sigma_iff.mp hT11
          have hd1a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1a.1
          have hd1b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1b.1
          injection hd1a with h1 h2; injection hd1b with h3 h4; subst h1; subst h2; subst h3; subst h4
          obtain ⟨d2a, c2a, d2b, c2b, hr2a, hr2b, _, _, _, hra22, hrb22⟩ := relTyInf_sigma_iff.mp hT22
          have hd2a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2a.1
          have hd2b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2b.1
          injection hd2a with h1 h2; injection hd2b with h3 h4; subst h1; subst h2; subst h3; subst h4
          apply relTmInf_pair_iff.mpr
          intro k' ctx' hExt hwf' d c hred2
          have hr2w := typedReducesTy_weaken hClosed hExt hwf' hr2
          have hlift2 : lift (.sigma d2 c2) k' 0 = .sigma (lift d2 k' 0) (lift c2 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
          rw [hlift2] at hr2w
          have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred2.1 hr2w.1
          injection hdet with hd hc; subst hd; subst hc
          have hlift1 : lift (.sigma d1 c1) k' 0 = .sigma (lift d1 k' 0) (lift c1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
          have hr1w : TypedReducesTy env ctx' (lift T1 k' 0) (.sigma (lift d1 k' 0) (lift c1 k' 1)) := by
            have h := typedReducesTy_weaken hClosed hExt hwf' hr1; rwa [hlift1] at h
          have hdEq' := liftCongTy_ext hClosed hExt hwf' hdEq
          have hEq' : DefEq env ctx' (.sigma (lift d1 k' 0) (lift c1 k' 1)) (lift t1 k' 0) (lift t2 k' 0) :=
            .conv (liftCong_ext hClosed hExt hwf' hEq) hr1w.2
          have hfstEq_d1 : DefEq env ctx' (lift d1 k' 0) (.fst (lift t1 k' 0)) (.fst (lift t2 k' 0)) := .congFst hEq'
          have hfst11_d1 : DefEq env ctx' (lift d1 k' 0) (.fst (lift t1 k' 0)) (.fst (lift t1 k' 0)) :=
            .refl (defEq_reg hClosed hfstEq_d1).1
          have hfstEq_d2 : DefEq env ctx' (lift d2 k' 0) (.fst (lift t1 k' 0)) (.fst (lift t2 k' 0)) := .conv hfstEq_d1 hdEq'
          have hfst11_d2 : DefEq env ctx' (lift d2 k' 0) (.fst (lift t1 k' 0)) (.fst (lift t1 k' 0)) :=
            .refl (defEq_reg hClosed hfstEq_d2).1
          have hra12' := relTyInf_weaken hClosed hExt hwf' hra12
          have hra21' := relTyInf_weaken hClosed hExt hwf' hra21
          have hra11' := relTyInf_weaken hClosed hExt hwf' hra11
          have hra22' := relTyInf_weaken hClosed hExt hwf' hra22
          have ht' := relTmInf_weaken hClosed hExt hwf' ht
          have hfst_r := relTmInf_fstD hwf' ht' hr1w
          have hsnd_r := relTmInf_sndD hwf' ht' hr1w
          have hfst12_d2 := ihConv hra12' hra21' hra11' hra22' hfstEq_d1 hfst_r
          refine ⟨hfst12_d2, ?_⟩
          have hfst12_d1 := relTmInf_mono (pD_k_defl k a (fstD v)) hfst_r
          have hfst21_d1 := ihConvSymm hra11' hra11' hra11' hra11' hfstEq_d1 hfst_r
          have hfst11_r1 : RelTmInf env ctx' (lift d1 k' 0) (.fst (lift t1 k' 0)) (.fst (lift t1 k' 0)) ((pD_k k).fn (a, fstD v)) := by
            rw [← pD_k_idem k a (fstD v)]; exact ihTransTm hra11' hfstEq_d1 (.symm hfstEq_d1) hfst12_d1 hfst21_d1
          have hfst21_d2 := ihConvSymm hra12' hra21' hra11' hra22' hfstEq_d1 hfst_r
          have hfst11_r2 : RelTmInf env ctx' (lift d2 k' 0) (.fst (lift t1 k' 0)) (.fst (lift t1 k' 0)) ((pD_k k).fn (a, fstD v)) := by
            rw [← pD_k_idem k a (fstD v)]; exact ihTransTm hra22' hfstEq_d2 (.symm hfstEq_d2) hfst12_d2 hfst21_d2
          have hc12' := hrb12 hExt hwf' _ _ _ hfst11_d1 hfst11_r1
          have hc21' := hrb21 hExt hwf' _ _ _ hfst11_d2 hfst11_r2
          have hc11' := hrb11 hExt hwf' _ _ _ hfst11_d1 hfst11_r1
          have hc22' := hrb22 hExt hwf' _ _ _ hfst11_d2 hfst11_r2
          have hc1_is : IsType env (ctx'.push (lift d1 k' 0)) (lift c1 k' 1) :=
            (liftCongTy_ext_under1 hClosed hExt hwf' hcEq).isType_left
          have hsndEq : DefEq env ctx' (subst (lift c1 k' 1) (.fst (lift t1 k' 0))) (.snd (lift t1 k' 0)) (.snd (lift t2 k' 0)) :=
            .congSnd hEq' (.symm (substValCongTy hClosed hc1_is hfstEq_d1))
          exact ihConv hc12' hc21' hc11' hc22' hsndEq hsnd_r
        | w =>
          have htvw : tv = wD a b := by rw [htv_eq, htv]; rfl
          rw [htvw] at hT12 hT21 hT11 hT22
          obtain ⟨s1, p1, s2, p2, hr1, hr2, hAB, hsEq, hpEq, hwPi12, hdp12, hra12, hrb12⟩ := relTyInf_w_iff.mp hT12
          obtain ⟨s2', p2', s1', p1', hr2', hr1', _, _, _, _, _, hra21, hrb21⟩ := relTyInf_w_iff.mp hT21
          have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
          have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection hdet1 with h1 h2; injection hdet2 with h3 h4; subst h1; subst h2; subst h3; subst h4
          obtain ⟨s1a, p1a, s1b, p1b, hr1a, hr1b, _, _, _, _, _, hra11, hrb11⟩ := relTyInf_w_iff.mp hT11
          have hd1a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1a.1
          have hd1b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1b.1
          injection hd1a with h1 h2; injection hd1b with h3 h4; subst h1; subst h2; subst h3; subst h4
          obtain ⟨s2a, p2a, s2b, p2b, hr2a, hr2b, _, _, _, _, _, hra22, hrb22⟩ := relTyInf_w_iff.mp hT22
          have hd2a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2a.1
          have hd2b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2b.1
          injection hd2a with h1 h2; injection hd2b with h3 h4; subst h1; subst h2; subst h3; subst h4
          have hWEq : DefEqTy env ctx (.w s1 p1) (.w s2 p2) := .trans (.symm hr1.2) (.trans hAB hr2.2)
          cases hv : unfoldD v with
          | fam tx xa xg =>
            cases tx with
            | sup =>
              have hle_sup : Dom.le (supD' xa (xg.fn botD)) v := by
                rw [hv_eq, hv]; exact foldHom.mono ⟨rfl, Dom.le_refl _, fun w => xg.mono (Dom.bot_le w)⟩
              have ht_sup : RelTmInf env ctx T1 t1 t2 (supD' xa (xg.fn botD)) := relTmInf_mono hle_sup ht
              apply relTmInf_sup_iff.mpr
              intro k' ctx' hExt hwf' sh pos hred2
              have hr2w := typedReducesTy_weaken hClosed hExt hwf' hr2
              have hlift2 : lift (.w s2 p2) k' 0 = .w (lift s2 k' 0) (lift p2 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
              rw [hlift2] at hr2w
              have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred2.1 hr2w.1
              injection hdet with hsh hpos; subst hsh; subst hpos
              have hlift1 : lift (.w s1 p1) k' 0 = .w (lift s1 k' 0) (lift p1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
              have hr1w : TypedReducesTy env ctx' (lift T1 k' 0) (.w (lift s1 k' 0) (lift p1 k' 1)) := by
                have h := typedReducesTy_weaken hClosed hExt hwf' hr1; rwa [hlift1] at h
              obtain ⟨sh1, pm1, x1, f1, sh2, pm2, x2, f2, hrx1, hrx2, heX, heF, hdp_x1, hdp_x2, hrx, hrf⟩ :=
                relTmInf_sup_iff.mp ht_sup hExt hwf' _ _ hr1w
              have hWEq' : DefEqTy env ctx' (.w (lift s1 k' 0) (lift p1 k' 1)) (.w (lift s2 k' 0) (lift p2 k' 1)) := by
                have h := liftCongTy_ext hClosed hExt hwf' hWEq; rwa [hlift1, hlift2] at h
              have hsEq' := liftCongTy_ext hClosed hExt hwf' hsEq
              have heX_s2 : DefEq env ctx' (lift s2 k' 0) x1 x2 := .conv heX hsEq'
              have hx11_s1 : DefEq env ctx' (lift s1 k' 0) x1 x1 := .refl (defEq_reg hClosed heX).1
              have hx11_s2 : DefEq env ctx' (lift s2 k' 0) x1 x1 := .refl (defEq_reg hClosed heX_s2).1
              have hra12' := relTyInf_weaken hClosed hExt hwf' hra12
              have hra21' := relTyInf_weaken hClosed hExt hwf' hra21
              have hra11' := relTyInf_weaken hClosed hExt hwf' hra11
              have hra22' := relTyInf_weaken hClosed hExt hwf' hra22
              have hrx12_s2 := ihConv hra12' hra21' hra11' hra22' heX hrx
              have hwPi_x1 := hwPi12 hExt hwf' x1 x1 hx11_s1
              refine ⟨sh1, pm1, x1, f1, sh2, pm2, x2, f2,
                ⟨hrx1.1, .conv hrx1.2 hWEq'⟩, ⟨hrx2.1, .conv hrx2.2 hWEq'⟩,
                heX_s2, .conv heF hwPi_x1,
                domPiEq_trans hClosed hdp_x1 (hdp12 hExt hwf' x1 x1 hx11_s1),
                domPiEq_trans hClosed hdp_x2 (hdp12 hExt hwf' x2 x2 (.refl (defEq_reg hClosed heX).2)),
                hrx12_s2, ?_⟩
              -- Prove `RelTmInf ... (lamD ...)` for the child function `f1, f2`
              have hrx12_s1 := relTmInf_mono (pD_k_defl k a xa) hrx
              have hrx21_s1 := ihConvSymm hra11' hra11' hra11' hra11' heX hrx
              have hrx11_s1 : RelTmInf env ctx' (lift s1 k' 0) x1 x1 ((pD_k k).fn (a, xa)) := by
                rw [← pD_k_idem k a xa]; exact ihTransTm hra11' heX (.symm heX) hrx12_s1 hrx21_s1
              have hrx21_s2 := ihConvSymm hra12' hra21' hra11' hra22' heX hrx
              have hrx11_s2 : RelTmInf env ctx' (lift s2 k' 0) x1 x1 ((pD_k k).fn (a, xa)) := by
                rw [← pD_k_idem k a xa]; exact ihTransTm hra22' heX_s2 (.symm heX_s2) hrx12_s2 hrx21_s2
              have hp12 := hrb12 hExt hwf' x1 x1 _ hx11_s1 hrx11_s1
              have hp21 := hrb21 hExt hwf' x1 x1 _ hx11_s2 hrx11_s2
              have hp11 := hrb11 hExt hwf' x1 x1 _ hx11_s1 hrx11_s1
              have hp22 := hrb22 hExt hwf' x1 x1 _ hx11_s2 hrx11_s2
              have hpEq_x1 : DefEqTy env ctx' (subst (lift p1 k' 1) x1) (subst (lift p2 k' 1) x1) :=
                subst_defEqTy hClosed (liftCongTy_ext_under1 hClosed hExt hwf' hpEq) (defEq_reg hClosed heX).1
              apply relTmInf_lam_iff.mpr
              intro k2 ctx2 hExt2 hwf2 d c hred_pi u1 u2 w hu hru
              have hlift_pi2 : lift (.pi (subst (lift p2 k' 1) x1) (lift (.w (lift s2 k' 0) (lift p2 k' 1)) 1 0)) k2 0 =
                  .pi (lift (subst (lift p2 k' 1) x1) k2 0) (lift (lift (.w (lift s2 k' 0) (lift p2 k' 1)) 1 0) k2 1) := by
                cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift]
              have hred_pi' := hred_pi.1; rw [hlift_pi2] at hred_pi'
              have hdet_pi := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred_pi' (.refl _)
              injection hdet_pi with hd hc; subst hd; subst hc
              have hpEq_x1' := liftCongTy_ext hClosed hExt2 hwf2 hpEq_x1
              have hu_p1 : DefEq env ctx2 (lift (subst (lift p1 k' 1) x1) k2 0) u1 u2 := .conv hu (.symm hpEq_x1')
              have hru_p1 := ihConv
                (relTyInf_weaken hClosed hExt2 hwf2 hp21) (relTyInf_weaken hClosed hExt2 hwf2 hp12)
                (relTyInf_weaken hClosed hExt2 hwf2 hp22) (relTyInf_weaken hClosed hExt2 hwf2 hp11) hu hru
              have hrf2 := relTmInf_weaken hClosed hExt2 hwf2 hrf
              have hpi1_is : IsType env ctx' (.pi (subst (lift p1 k' 1) x1) (lift (.w (lift s1 k' 0) (lift p1 k' 1)) 1 0)) :=
                hwPi_x1.isType_left
              have hlift_pi1 : lift (.pi (subst (lift p1 k' 1) x1) (lift (.w (lift s1 k' 0) (lift p1 k' 1)) 1 0)) k2 0 =
                  .pi (lift (subst (lift p1 k' 1) x1) k2 0) (lift (lift (.w (lift s1 k' 0) (lift p1 k' 1)) 1 0) k2 1) := by
                cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift]
              have hred_pi1 : TypedReducesTy env ctx2
                  (lift (.pi (subst (lift p1 k' 1) x1) (lift (.w (lift s1 k' 0) (lift p1 k' 1)) 1 0)) k2 0)
                  (.pi (lift (subst (lift p1 k' 1) x1) k2 0) (lift (lift (.w (lift s1 k' 0) (lift p1 k' 1)) 1 0) k2 1)) := by
                rw [hlift_pi1]; exact ⟨.refl _, by rw [← hlift_pi1]; exact liftCongTy_ext hClosed hExt2 hwf2 hpi1_is⟩
              have happ := relTmInf_appD hwf2 hrf2 hred_pi1 hu_p1 hru_p1
              have hsub_lift : ∀ e u, subst (lift (lift e 1 0) k2 1) u = lift e k2 0 := fun e u => by
                rw [lift_lift_comm e 1 k2 0 0 (Nat.le_refl 0)]; exact substLift1_uncond (lift e k2 0) u
              rw [hsub_lift _ u1] at happ ⊢
              have hheF2 : DefEq env ctx2
                  (.pi (lift (subst (lift p1 k' 1) x1) k2 0) (lift (lift (.w (lift s1 k' 0) (lift p1 k' 1)) 1 0) k2 1))
                  (lift f1 k2 0) (lift f2 k2 0) := by
                have h := liftCong_ext hClosed hExt2 hwf2 heF; rwa [hlift_pi1] at h
              have happEq : DefEq env ctx2 (lift (.w (lift s1 k' 0) (lift p1 k' 1)) k2 0)
                  (.app (lift f1 k2 0) u1) (.app (lift f2 k2 0) u2) := by
                have h := DefEq.congApp hheF2 hu_p1 (by
                  rw [hsub_lift _ u2, hsub_lift _ u1]
                  exact liftCongTy_ext hClosed hExt2 hwf2 hWEq'.isType_left)
                rwa [hsub_lift _ u1] at h
              have hW12 : RelTyInf env ctx2 (lift (.w (lift s1 k' 0) (lift p1 k' 1)) k2 0)
                  (lift (.w (lift s2 k' 0) (lift p2 k' 1)) k2 0) (wD a b) := by
                have h12w : RelTyInf env ctx (.w s1 p1) (.w s2 p2) (wD a b) :=
                  relTyInf_w_iff.mpr ⟨s1, p1, s2, p2, ⟨.refl _, hr1.2.isType_right⟩, ⟨.refl _, hr2.2.isType_right⟩,
                    hWEq, hsEq, hpEq, hwPi12, hdp12, hra12, hrb12⟩
                have h := relTyInf_weaken hClosed hExt2 hwf2 (relTyInf_weaken hClosed hExt hwf' h12w)
                rwa [hlift1, hlift2] at h
              have hW21 : RelTyInf env ctx2 (lift (.w (lift s2 k' 0) (lift p2 k' 1)) k2 0)
                  (lift (.w (lift s1 k' 0) (lift p1 k' 1)) k2 0) (wD a b) := by
                have h21w : RelTyInf env ctx (.w s2 p2) (.w s1 p1) (wD a b) := by
                  obtain ⟨s2x, p2x, s1x, p1x, hr2x, hr1x, hBAx, hs21, hp21, hwPi21, hdp21, hra21x, hrb21x⟩ := relTyInf_w_iff.mp hT21
                  have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2x.1
                  have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1x.1
                  injection h1 with h1a h1b; injection h2 with h2a h2b; subst h1a; subst h1b; subst h2a; subst h2b
                  exact relTyInf_w_iff.mpr ⟨s2, p2, s1, p1, ⟨.refl _, hr2.2.isType_right⟩, ⟨.refl _, hr1.2.isType_right⟩,
                    .symm hWEq, hs21, hp21, hwPi21, hdp21, hra21x, hrb21x⟩
                have h := relTyInf_weaken hClosed hExt2 hwf2 (relTyInf_weaken hClosed hExt hwf' h21w)
                rwa [hlift1, hlift2] at h
              have hW11 : RelTyInf env ctx2 (lift (.w (lift s1 k' 0) (lift p1 k' 1)) k2 0)
                  (lift (.w (lift s1 k' 0) (lift p1 k' 1)) k2 0) (wD a b) := by
                have h11w : RelTyInf env ctx (.w s1 p1) (.w s1 p1) (wD a b) := by
                  obtain ⟨s1x, p1x, s1y, p1y, hr1x, hr1y, _, hs11, hp11, hwPi11, hdp11, hra11x, hrb11x⟩ := relTyInf_w_iff.mp hT11
                  have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1x.1
                  have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1y.1
                  injection h1 with h1a h1b; injection h2 with h2a h2b; subst h1a; subst h1b; subst h2a; subst h2b
                  exact relTyInf_w_iff.mpr ⟨s1, p1, s1, p1, ⟨.refl _, hr1.2.isType_right⟩, ⟨.refl _, hr1.2.isType_right⟩,
                    hr1.2.isType_right, hs11, hp11, hwPi11, hdp11, hra11x, hrb11x⟩
                have h := relTyInf_weaken hClosed hExt2 hwf2 (relTyInf_weaken hClosed hExt hwf' h11w)
                rwa [hlift1] at h
              have hW22 : RelTyInf env ctx2 (lift (.w (lift s2 k' 0) (lift p2 k' 1)) k2 0)
                  (lift (.w (lift s2 k' 0) (lift p2 k' 1)) k2 0) (wD a b) := by
                have h22w : RelTyInf env ctx (.w s2 p2) (.w s2 p2) (wD a b) := by
                  obtain ⟨s2x, p2x, s2y, p2y, hr2x, hr2y, _, hs22, hp22, hwPi22, hdp22, hra22x, hrb22x⟩ := relTyInf_w_iff.mp hT22
                  have h1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2x.1
                  have h2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2y.1
                  injection h1 with h1a h1b; injection h2 with h2a h2b; subst h1a; subst h1b; subst h2a; subst h2b
                  exact relTyInf_w_iff.mpr ⟨s2, p2, s2, p2, ⟨.refl _, hr2.2.isType_right⟩, ⟨.refl _, hr2.2.isType_right⟩,
                    hr2.2.isType_right, hs22, hp22, hwPi22, hdp22, hra22x, hrb22x⟩
                have h := relTyInf_weaken hClosed hExt2 hwf2 (relTyInf_weaken hClosed hExt hwf' h22w)
                rwa [hlift2] at h
              exact ihConv hW12 hW21 hW11 hW22 happEq happ
            | _ => exact relTmInf_bot _ _ _ _ _
          | _ => exact relTmInf_bot _ _ _ _ _
        | wf l =>
          have htvwf : tv = wfD l a b := by rw [htv_eq, htv]; rfl
          rw [htvwf] at hT12 hT21 hT11 hT22
          obtain ⟨s1, n1, s2, n2, hl, hr1, hr2, hsEq, hnEq, hra12, hrb12⟩ := relTyInf_wf_iff.mp hT12
          obtain ⟨s2', n2', s1', n1', _, hr2', hr1', hs21, hn21, hra21, hrb21⟩ := relTyInf_wf_iff.mp hT21
          have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
          have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection hdet1 with _ h1 h2; injection hdet2 with _ h3 h4; subst h1; subst h2; subst h3; subst h4
          obtain ⟨s1a, n1a, s1b, n1b, _, hr1a, hr1b, hs11, hn11, hra11, hrb11⟩ := relTyInf_wf_iff.mp hT11
          have hd1a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1a.1
          have hd1b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1b.1
          injection hd1a with _ h1 h2; injection hd1b with _ h3 h4; subst h1; subst h2; subst h3; subst h4
          obtain ⟨s2a, n2a, s2b, n2b, _, hr2a, hr2b, hs22, hn22, hra22, hrb22⟩ := relTyInf_wf_iff.mp hT22
          have hd2a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2a.1
          have hd2b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2b.1
          injection hd2a with _ h1 h2; injection hd2b with _ h3 h4; subst h1; subst h2; subst h3; subst h4
          have hWf12 : DefEq env ctx (.sort l) (.wf l s1 n1) (.wf l s2 n2) :=
            .congWf hl hsEq hnEq (defEq_reg hClosed hn22).1
          have hWf21 : DefEq env ctx (.sort l) (.wf l s2 n2) (.wf l s1 n1) := .symm hWf12
          have hWf11 : DefEq env ctx (.sort l) (.wf l s1 n1) (.wf l s1 n1) := .refl (defEq_reg hClosed hWf12).1
          have hWf22 : DefEq env ctx (.sort l) (.wf l s2 n2) (.wf l s2 n2) := .refl (defEq_reg hClosed hWf12).2
          cases hv : unfoldD v with
          | tri tx xd xa xcs =>
            cases tx with
            | supf =>
              have hle_supf : Dom.le (supfD xa xcs) v := by
                rw [hv_eq, hv]; exact foldHom.mono ⟨rfl, Dom.bot_le xd, Dom.le_refl _, Dom.le_refl _⟩
              have ht_supf : RelTmInf env ctx T1 t1 t2 (supfD xa xcs) := relTmInf_mono hle_supf ht
              apply relTmInf_supf_iff.mpr
              intro k' ctx' hExt hwf' l' sh ar hred2
              have hr2w := typedReducesTy_weaken hClosed hExt hwf' hr2
              have hlift2 : lift (.wf l s2 n2) k' 0 = .wf l (lift s2 k' 0) (lift n2 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
              rw [hlift2] at hr2w
              have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred2.1 hr2w.1
              injection hdet with hl' hsh har; rcases hl'.symm with rfl; subst hsh; subst har
              have hlift1 : lift (.wf l s1 n1) k' 0 = .wf l (lift s1 k' 0) (lift n1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
              have hr1w : TypedReducesTy env ctx' (lift T1 k' 0) (.wf l (lift s1 k' 0) (lift n1 k' 1)) := by
                have h := typedReducesTy_weaken hClosed hExt hwf' hr1; rwa [hlift1] at h
              obtain ⟨sh1, ar1, x1, cs1, sh2, ar2, x2, cs2, hrx1, hrx2, heX, heCs, hsh1, har1, hsh2, har2, hrn1, hrn2, hrx, hrcs⟩ :=
                relTmInf_supf_iff.mp ht_supf hExt hwf' _ _ _ hr1w
              have hsEq' : DefEq env ctx' (.sort l) (lift s1 k' 0) (lift s2 k' 0) := by
                simpa [lift] using liftCong_ext hClosed hExt hwf' hsEq
              have hWf12' : DefEq env ctx' (.sort l) (.wf l (lift s1 k' 0) (lift n1 k' 1)) (.wf l (lift s2 k' 0) (lift n2 k' 1)) := by
                have h := liftCong_ext hClosed hExt hwf' hWf12; rw [hlift1, hlift2] at h; simpa [lift] using h
              have heX_s2 : DefEq env ctx' (lift s2 k' 0) x1 x2 := .conv heX (.ofSort hsEq')
              have hx11_s1 : DefEq env ctx' (lift s1 k' 0) x1 x1 := .refl (defEq_reg hClosed heX).1
              have hx22_s1 : DefEq env ctx' (lift s1 k' 0) x2 x2 := .refl (defEq_reg hClosed heX).2
              have hx11_s2 : DefEq env ctx' (lift s2 k' 0) x1 x1 := .refl (defEq_reg hClosed heX_s2).1
              have hra12' := relTyInf_weaken hClosed hExt hwf' hra12
              have hra21' := relTyInf_weaken hClosed hExt hwf' hra21
              have hra11' := relTyInf_weaken hClosed hExt hwf' hra11
              have hra22' := relTyInf_weaken hClosed hExt hwf' hra22
              have hrx12_s2 := ihConv hra12' hra21' hra11' hra22' heX hrx
              have hrx12_s1 := relTmInf_mono (pD_k_defl k a xa) hrx
              have hrx21_s1 := ihConvSymm hra11' hra11' hra11' hra11' heX hrx
              have hrx11_s1 : RelTmInf env ctx' (lift s1 k' 0) x1 x1 ((pD_k k).fn (a, xa)) := by
                rw [← pD_k_idem k a xa]; exact ihTransTm hra11' heX (.symm heX) hrx12_s1 hrx21_s1
              have hrx22_s1 : RelTmInf env ctx' (lift s1 k' 0) x2 x2 ((pD_k k).fn (a, xa)) := by
                rw [← pD_k_idem k a xa]; exact ihTransTm hra11' (.symm heX) heX hrx21_s1 hrx12_s1
              have hrx21_s2 := ihConvSymm hra12' hra21' hra11' hra22' heX hrx
              have hrx11_s2 : RelTmInf env ctx' (lift s2 k' 0) x1 x1 ((pD_k k).fn (a, xa)) := by
                rw [← pD_k_idem k a xa]; exact ihTransTm hra22' heX_s2 (.symm heX_s2) hrx12_s2 hrx21_s2
              have hnEq' : DefEq env (ctx'.push (lift s1 k' 0)) .nat (lift n1 k' 1) (lift n2 k' 1) := by
                simpa [lift] using liftCong_ext_under1 hClosed hExt hwf' hnEq
              have hn12_x1 : DefEq env ctx' .nat (subst (lift n1 k' 1) x1) (subst (lift n2 k' 1) x1) := by
                simpa [subst, substAt] using subst_defEq hClosed hnEq' (defEq_reg hClosed heX).1
              have hvecEq12 : DefEq env ctx' (.sort l)
                  (mkVec l (.wf l (lift s1 k' 0) (lift n1 k' 1)) (subst (lift n1 k' 1) x1))
                  (mkVec l (.wf l (lift s2 k' 0) (lift n2 k' 1)) (subst (lift n2 k' 1) x1)) :=
                defEq_mkVec_uncond hClosed hl hWf12' hn12_x1
              have hWfR12 : RelTyInf env ctx' (.wf l (lift s1 k' 0) (lift n1 k' 1)) (.wf l (lift s2 k' 0) (lift n2 k' 1)) (wfD l a b) := by
                have h := relTyInf_weaken hClosed hExt hwf' (relTyInf_wf_iff.mpr ⟨s1, n1, s2, n2, hl,
                  ⟨.refl _, hr1.2.isType_right⟩, ⟨.refl _, hr2.2.isType_right⟩, hsEq, hnEq, hra12, hrb12⟩)
                rwa [hlift1, hlift2] at h
              have hWfR21 : RelTyInf env ctx' (.wf l (lift s2 k' 0) (lift n2 k' 1)) (.wf l (lift s1 k' 0) (lift n1 k' 1)) (wfD l a b) := by
                have h := relTyInf_weaken hClosed hExt hwf' (relTyInf_wf_iff.mpr ⟨s2, n2, s1, n1, hl,
                  ⟨.refl _, hr2.2.isType_right⟩, ⟨.refl _, hr1.2.isType_right⟩, hs21, hn21, hra21, hrb21⟩)
                rwa [hlift1, hlift2] at h
              have hWfR11 : RelTyInf env ctx' (.wf l (lift s1 k' 0) (lift n1 k' 1)) (.wf l (lift s1 k' 0) (lift n1 k' 1)) (wfD l a b) := by
                have h := relTyInf_weaken hClosed hExt hwf' (relTyInf_wf_iff.mpr ⟨s1, n1, s1, n1, hl,
                  ⟨.refl _, hr1.2.isType_right⟩, ⟨.refl _, hr1.2.isType_right⟩, hs11, hn11, hra11, hrb11⟩)
                rwa [hlift1] at h
              have hWfR22 : RelTyInf env ctx' (.wf l (lift s2 k' 0) (lift n2 k' 1)) (.wf l (lift s2 k' 0) (lift n2 k' 1)) (wfD l a b) := by
                have h := relTyInf_weaken hClosed hExt hwf' (relTyInf_wf_iff.mpr ⟨s2, n2, s2, n2, hl,
                  ⟨.refl _, hr2.2.isType_right⟩, ⟨.refl _, hr2.2.isType_right⟩, hs22, hn22, hra22, hrb22⟩)
                rwa [hlift2] at h
              have hVec12 := relTyInf_mkVec hClosed hl hWf12' hn12_x1 hWfR12 (hrb12 hExt hwf' x1 x1 _ hx11_s1 hrx11_s1)
              have hVec21 := relTyInf_mkVec hClosed hl (.symm hWf12') (.symm hn12_x1) hWfR21 (hrb21 hExt hwf' x1 x1 _ hx11_s2 hrx11_s2)
              have hVec11 := relTyInf_mkVec hClosed hl (.refl (defEq_reg hClosed hWf12').1) (.refl (defEq_reg hClosed hn12_x1).1) hWfR11 (hrb11 hExt hwf' x1 x1 _ hx11_s1 hrx11_s1)
              have hVec22 := relTyInf_mkVec hClosed hl (.refl (defEq_reg hClosed hWf12').2) (.refl (defEq_reg hClosed hn12_x1).2) hWfR22 (hrb22 hExt hwf' x1 x1 _ hx11_s2 hrx11_s2)
              have hlen_le_xcs : Dom.le (vecLenD ((pD_k k).fn (vecD l (wfD l a b) (b.fn ((pD_k k).fn (a, xa))), xcs))) (vecLenD xcs) :=
                vecLenDHom.mono (pD_k_defl k _ xcs)
              have hlen_le_b : Dom.le (vecLenD ((pD_k k).fn (vecD l (wfD l a b) (b.fn ((pD_k k).fn (a, xa))), xcs))) (b.fn ((pD_k k).fn (a, xa))) :=
                vecLenD_pD_k_vecD_le l k (wfD l a b) (b.fn ((pD_k k).fn (a, xa))) xcs
              exact ⟨sh1, ar1, x1, cs1, sh2, ar2, x2, cs2,
                ⟨hrx1.1, .conv hrx1.2 (.ofSort hWf12')⟩, ⟨hrx2.1, .conv hrx2.2 (.ofSort hWf12')⟩,
                heX_s2, .conv heCs (.ofSort hvecEq12),
                .trans hsh1 hsEq', ctxConv_defEq hClosed (.push (.refl ctx') (defEq_reg hClosed hsEq').2 (.symm hsEq')) (.trans har1 hnEq'),
                .trans hsh2 hsEq', ctxConv_defEq hClosed (.push (.refl ctx') (defEq_reg hClosed hsEq').2 (.symm hsEq')) (.trans har2 hnEq'),
                relTmInf_trans_vecLenD (relTmInf_mono hlen_le_xcs hrn1) (relTmInf_mono hlen_le_b (hrb12 hExt hwf' x1 x1 _ hx11_s1 hrx11_s1)),
                relTmInf_trans_vecLenD (relTmInf_mono hlen_le_xcs hrn2) (relTmInf_mono hlen_le_b (hrb12 hExt hwf' x2 x2 _ hx22_s1 hrx22_s1)),
                hrx12_s2, ihConv hVec12 hVec21 hVec11 hVec22 heCs hrcs⟩
            | _ => exact relTmInf_bot _ _ _ _ _
          | _ => exact relTmInf_bot _ _ _ _ _
        | sup => exact relTmInf_bot _ _ _ _ _
      | _ => exact relTmInf_bot _ _ _ _ _

private theorem relInv_convSymm_step {env : Env} (hClosed : EnvClosed env) {k : Nat}
    (ih : RelInvAt env k) {ctx : Ctx} {T1 T2 t1 t2 : Expr} {tv v : D}
    (hT12 : RelTyInf env ctx T1 T2 tv) (hT21 : RelTyInf env ctx T2 T1 tv)
    (hT11 : RelTyInf env ctx T1 T1 tv) (hT22 : RelTyInf env ctx T2 T2 tv)
    (hEq : DefEq env ctx T1 t1 t2) (ht : RelTmInf env ctx T1 t1 t2 v) :
    RelTmInf env ctx T2 t2 t1 ((pD_k (k + 1)).fn (tv, v)) := by
      have ⟨ihConv, ihConvSymm, _, _, ihTransTm⟩ := ih
      have hSymmTy := fun {ctx A B} {v : D} h => relInv_symmTy_step hClosed ih (ctx := ctx) (A := A) (B := B) (v := v) h
      have htv_eq : tv = foldD (unfoldD tv) := (foldD_unfoldD tv).symm
      have hv_eq : v = foldD (unfoldD v) := (foldD_unfoldD v).symm
      simp only [pD_k, pDStep]
      cases htv : unfoldD tv with
      | atom t =>
        cases t with
        | sort _ =>
          by_cases hs : IsTypeShape (unfoldD v)
          · have hty : RelTyInf env ctx t1 t2 v := (relTmInf_iff_relTyInf_of_isTypeShape hs).mp ht
            have hty' : RelTyInf env ctx t2 t1 ((pTyStep (pD_k k)).fn v) := by
              have h := hSymmTy hty; simp only [pD_k, pDStep, sortD, unfold_fold] at h; exact h
            exact (relTmInf_iff_relTyInf_of_isTypeShape (isTypeShape_pTyStep (pD_k k) v)).mpr hty'
          · rw [pTyStep_eq_bot_of_not_isTypeShape (pD_k k) hs]; exact relTmInf_bot _ _ _ _ _
        | nat =>
          simp only [pNatStep, elimNatStep, tag1Hom, ContHom.comp, ContHom.pair, ContHom.const, ContHom.id, ContHom.fst, ContHom.snd]
          cases hv : unfoldD v with
          | atom tv' =>
            cases tv' with
            | zero =>
              have hvv : v = zeroD := by rw [hv_eq, hv]; rfl
              rw [hvv] at ht; have ⟨hz1, hz2⟩ := relTmInf_zero_iff.mp ht
              exact relTmInf_zero_iff.mpr ⟨hz2, hz1⟩
            | _ => exact relTmInf_bot _ _ _ _ _
          | tag1 tv' m =>
            cases tv' with
            | succ =>
              have hvv : v = succD m := by rw [hv_eq, hv]; rfl
              rw [hvv] at ht
              obtain ⟨k1, k2, hr1, hr2, hkEq, hrm⟩ := relTmInf_succ_iff.mp ht
              have hnat := relTyInf_nat_refl (hasType_ctxWF (defEq_reg hClosed hkEq).1)
              exact relTmInf_succ_iff.mpr ⟨k2, k1, hr2, hr1, .symm hkEq,
                ihConvSymm hnat hnat hnat hnat hkEq hrm⟩
            | _ => exact relTmInf_bot _ _ _ _ _
          | _ => exact relTmInf_bot _ _ _ _ _
        | _ => exact relTmInf_bot _ _ _ _ _
      | sum a b =>
        have htvs : tv = sumD a b := by rw [htv_eq, htv]; rfl
        rw [htvs] at hT12 hT21 hT11 hT22
        obtain ⟨a1, b1, a2, b2, hr1, hr2, hAB, heA, heB, hra12, hrb12⟩ := relTyInf_sum_iff.mp hT12
        obtain ⟨a2', b2', a1', b1', hr2', hr1', _, _, _, hra21, hrb21⟩ := relTyInf_sum_iff.mp hT21
        have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
        have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
        injection hdet1 with ha1 hb1; injection hdet2 with ha2 hb2; subst ha1; subst hb1; subst ha2; subst hb2
        obtain ⟨a1a, b1a, a1b, b1b, hr1a, hr1b, _, _, _, hra11, hrb11⟩ := relTyInf_sum_iff.mp hT11
        have hd1a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1a.1
        have hd1b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1b.1
        injection hd1a with h1 h2; injection hd1b with h3 h4; subst h1; subst h2; subst h3; subst h4
        obtain ⟨a2a, b2a, a2b, b2b, hr2a, hr2b, _, _, _, hra22, hrb22⟩ := relTyInf_sum_iff.mp hT22
        have hd2a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2a.1
        have hd2b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2b.1
        injection hd2a with h1 h2; injection hd2b with h3 h4; subst h1; subst h2; subst h3; subst h4
        have hSumEq : DefEqTy env ctx (.sum a1 b1) (.sum a2 b2) := .trans (.symm hr1.2) (.trans hAB hr2.2)
        simp only [pSumStep, caseHom, tag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd]
        cases hv : unfoldD v with
        | tag1 tv' x =>
          cases tv' with
          | inl =>
            have hvv : v = inlD x := by rw [hv_eq, hv]; rfl
            rw [hvv] at ht
            apply relTmInf_inl_iff.mpr
            intro k' ctx' hExt hwf' lTy rTy hred2
            have hr2w := typedReducesTy_weaken hClosed hExt hwf' hr2
            have hlift2 : lift (.sum a2 b2) k' 0 = .sum (lift a2 k' 0) (lift b2 k' 0) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
            rw [hlift2] at hr2w
            have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred2.1 hr2w.1
            injection hdet with hl hr; subst hl; subst hr
            have hlift1 : lift (.sum a1 b1) k' 0 = .sum (lift a1 k' 0) (lift b1 k' 0) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
            have hr1w : TypedReducesTy env ctx' (lift T1 k' 0) (.sum (lift a1 k' 0) (lift b1 k' 0)) := by
              have h := typedReducesTy_weaken hClosed hExt hwf' hr1; rwa [hlift1] at h
            obtain ⟨x1a, x1b, u1, x2a, x2b, u2, hru1, hru2, heU, hru⟩ := relTmInf_inl_iff.mp ht hExt hwf' _ _ hr1w
            have hSumEq' : DefEqTy env ctx' (.sum (lift a1 k' 0) (lift b1 k' 0)) (.sum (lift a2 k' 0) (lift b2 k' 0)) := by
              have h := liftCongTy_ext hClosed hExt hwf' hSumEq; rwa [hlift1, hlift2] at h
            exact ⟨x2a, x2b, u2, x1a, x1b, u1,
              ⟨hru2.1, .conv hru2.2 hSumEq'⟩, ⟨hru1.1, .conv hru1.2 hSumEq'⟩,
              .symm (.conv heU (liftCongTy_ext hClosed hExt hwf' heA)),
              ihConvSymm (relTyInf_weaken hClosed hExt hwf' hra12) (relTyInf_weaken hClosed hExt hwf' hra21)
                (relTyInf_weaken hClosed hExt hwf' hra11) (relTyInf_weaken hClosed hExt hwf' hra22) heU hru⟩
          | inr =>
            have hvv : v = inrD x := by rw [hv_eq, hv]; rfl
            rw [hvv] at ht
            apply relTmInf_inr_iff.mpr
            intro k' ctx' hExt hwf' lTy rTy hred2
            have hr2w := typedReducesTy_weaken hClosed hExt hwf' hr2
            have hlift2 : lift (.sum a2 b2) k' 0 = .sum (lift a2 k' 0) (lift b2 k' 0) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
            rw [hlift2] at hr2w
            have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred2.1 hr2w.1
            injection hdet with hl hr; subst hl; subst hr
            have hlift1 : lift (.sum a1 b1) k' 0 = .sum (lift a1 k' 0) (lift b1 k' 0) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
            have hr1w : TypedReducesTy env ctx' (lift T1 k' 0) (.sum (lift a1 k' 0) (lift b1 k' 0)) := by
              have h := typedReducesTy_weaken hClosed hExt hwf' hr1; rwa [hlift1] at h
            obtain ⟨x1a, x1b, u1, x2a, x2b, u2, hru1, hru2, heU, hru⟩ := relTmInf_inr_iff.mp ht hExt hwf' _ _ hr1w
            have hSumEq' : DefEqTy env ctx' (.sum (lift a1 k' 0) (lift b1 k' 0)) (.sum (lift a2 k' 0) (lift b2 k' 0)) := by
              have h := liftCongTy_ext hClosed hExt hwf' hSumEq; rwa [hlift1, hlift2] at h
            exact ⟨x2a, x2b, u2, x1a, x1b, u1,
              ⟨hru2.1, .conv hru2.2 hSumEq'⟩, ⟨hru1.1, .conv hru1.2 hSumEq'⟩,
              .symm (.conv heU (liftCongTy_ext hClosed hExt hwf' heB)),
              ihConvSymm (relTyInf_weaken hClosed hExt hwf' hrb12) (relTyInf_weaken hClosed hExt hwf' hrb21)
                (relTyInf_weaken hClosed hExt hwf' hrb11) (relTyInf_weaken hClosed hExt hwf' hrb22) heU hru⟩
          | _ => exact relTmInf_bot _ _ _ _ _
        | _ => exact relTmInf_bot _ _ _ _ _
      | tri t a x y =>
        cases t with
        | id =>
          have htvi : tv = idD a x y := by rw [htv_eq, htv]; rfl
          rw [htvi] at hT12 hT21 hT11 hT22
          obtain ⟨a1, x1, y1, a2, x2, y2, hr1, hr2, hAB, heA, heX, heY, hra12, hrx12, hry12⟩ := relTyInf_id_iff.mp hT12
          obtain ⟨a2', x2', y2', a1', x1', y1', hr2', hr1', _, _, _, _, hra21, _, _⟩ := relTyInf_id_iff.mp hT21
          have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
          have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection hdet1 with h1 h2 h3; injection hdet2 with h4 h5 h6
          subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
          obtain ⟨a1a, _, _, a1b, _, _, hr1a, hr1b, _, _, _, _, hra11, _, _⟩ := relTyInf_id_iff.mp hT11
          have hd1a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1a.1
          have hd1b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1b.1
          injection hd1a with h1 _ _; injection hd1b with h2 _ _; subst h1; subst h2
          obtain ⟨a2a, _, _, a2b, _, _, hr2a, hr2b, _, _, _, _, hra22, _, _⟩ := relTyInf_id_iff.mp hT22
          have hd2a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2a.1
          have hd2b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2b.1
          injection hd2a with h1 _ _; injection hd2b with h2 _ _; subst h1; subst h2
          have hIdEq : DefEqTy env ctx (.id a1 x1 y1) (.id a2 x2 y2) := .trans (.symm hr1.2) (.trans hAB hr2.2)
          simp only [pIdStep, matchTag1Hom, tag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, meetDHom]
          cases hv : unfoldD v with
          | tag1 tv' z =>
            cases tv' with
            | refl =>
              have hvv : v = reflD z := by rw [hv_eq, hv]; rfl
              rw [hvv] at ht
              apply relTmInf_refl_iff.mpr
              intro k' ctx' hExt hwf' aTy lTy rTy hred2
              have hr2w := typedReducesTy_weaken hClosed hExt hwf' hr2
              have hlift2 : lift (.id a2 x2 y2) k' 0 = .id (lift a2 k' 0) (lift x2 k' 0) (lift y2 k' 0) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
              rw [hlift2] at hr2w
              have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred2.1 hr2w.1
              injection hdet with ha hl hr; subst ha; subst hl; subst hr
              have hlift1 : lift (.id a1 x1 y1) k' 0 = .id (lift a1 k' 0) (lift x1 k' 0) (lift y1 k' 0) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
              have hr1w : TypedReducesTy env ctx' (lift T1 k' 0) (.id (lift a1 k' 0) (lift x1 k' 0) (lift y1 k' 0)) := by
                have h := typedReducesTy_weaken hClosed hExt hwf' hr1; rwa [hlift1] at h
              obtain ⟨t1', u1, t2', u2, hru1, hru2, heU, heLx, heRy, hru, hrl, hrr⟩ := relTmInf_refl_iff.mp ht hExt hwf' _ _ _ hr1w
              have hIdEq' : DefEqTy env ctx' (.id (lift a1 k' 0) (lift x1 k' 0) (lift y1 k' 0))
                  (.id (lift a2 k' 0) (lift x2 k' 0) (lift y2 k' 0)) := by
                have h := liftCongTy_ext hClosed hExt hwf' hIdEq; rwa [hlift1, hlift2] at h
              have heA' := liftCongTy_ext hClosed hExt hwf' heA
              have heX' := liftCong_ext hClosed hExt hwf' heX
              have heY' := liftCong_ext hClosed hExt hwf' heY
              have hra12' := relTyInf_weaken hClosed hExt hwf' hra12
              have hra21' := relTyInf_weaken hClosed hExt hwf' hra21
              have hra11' := relTyInf_weaken hClosed hExt hwf' hra11
              have hra22' := relTyInf_weaken hClosed hExt hwf' hra22
              have hle_z : Dom.le (meetD z (meetD x y)) z := meetD_le_left z _
              have hle_x : Dom.le (meetD z (meetD x y)) x := Dom.le_trans (meetD_le_right z _) (meetD_le_left x y)
              have hle_y : Dom.le (meetD z (meetD x y)) y := Dom.le_trans (meetD_le_right z _) (meetD_le_right x y)
              have hru12_a2 := ihConv hra12' hra21' hra11' hra22' heU (relTmInf_mono hle_z hru)
              have hrl21 := ihConvSymm hra12' hra21' hra11' hra22' heX' (relTmInf_mono hle_x (relTmInf_weaken hClosed hExt hwf' hrx12))
              have hrl1u := ihConv hra12' hra21' hra11' hra22' heLx (relTmInf_mono hle_z hrl)
              have hrl2u1 : RelTmInf env ctx' (lift a2 k' 0) (lift x2 k' 0) u1 ((pD_k k).fn (a, meetD z (meetD x y))) := by
                rw [← pD_k_idem k a (meetD z (meetD x y))]; exact ihTransTm hra22' (.symm (.conv heX' heA')) (.conv heLx heA') hrl21 hrl1u
              have hrr21 := ihConvSymm hra12' hra21' hra11' hra22' heY' (relTmInf_mono hle_y (relTmInf_weaken hClosed hExt hwf' hry12))
              have hrr1u := ihConv hra12' hra21' hra11' hra22' heRy (relTmInf_mono hle_z hrr)
              have hrr2u1 : RelTmInf env ctx' (lift a2 k' 0) (lift y2 k' 0) u1 ((pD_k k).fn (a, meetD z (meetD x y))) := by
                rw [← pD_k_idem k a (meetD z (meetD x y))]; exact ihTransTm hra22' (.symm (.conv heY' heA')) (.conv heRy heA') hrr21 hrr1u
              exact ⟨t2', u2, t1', u1,
                ⟨hru2.1, .conv hru2.2 hIdEq'⟩, ⟨hru1.1, .conv hru1.2 hIdEq'⟩,
                .symm (.conv heU heA'),
                .trans (.trans (.symm (.conv heX' heA')) (.conv heLx heA')) (.conv heU heA'),
                .trans (.trans (.symm (.conv heY' heA')) (.conv heRy heA')) (.conv heU heA'),
                ihConvSymm hra12' hra21' hra11' hra22' heU (relTmInf_mono hle_z hru),
                by change RelTmInf _ _ _ _ _ ((pD_k k).fn (a, meetD z (meetD x y))); rw [← pD_k_idem k a (meetD z (meetD x y))]; exact ihTransTm hra22' (.trans (.symm (.conv heX' heA')) (.conv heLx heA')) (.conv heU heA') hrl2u1 hru12_a2,
                by change RelTmInf _ _ _ _ _ ((pD_k k).fn (a, meetD z (meetD x y))); rw [← pD_k_idem k a (meetD z (meetD x y))]; exact ihTransTm hra22' (.trans (.symm (.conv heY' heA')) (.conv heRy heA')) (.conv heU heA') hrr2u1 hru12_a2⟩
            | _ => exact relTmInf_bot _ _ _ _ _
          | _ => exact relTmInf_bot _ _ _ _ _
        | supf => exact relTmInf_bot _ _ _ _ _
      | fam t a b =>
        cases t with
        | pi =>
          have htvp : tv = piD a b := by rw [htv_eq, htv]; rfl
          rw [htvp] at hT12 hT21 hT11 hT22
          obtain ⟨d1, c1, d2, c2, hr1, hr2, _, hdEq, hcEq, hra12, hrb12⟩ := relTyInf_pi_iff.mp hT12
          obtain ⟨d2', c2', d1', c1', hr2', hr1', _, _, _, hra21, hrb21⟩ := relTyInf_pi_iff.mp hT21
          have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
          have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection hdet1 with h1 h2; injection hdet2 with h3 h4; subst h1; subst h2; subst h3; subst h4
          obtain ⟨d1a, c1a, d1b, c1b, hr1a, hr1b, _, _, _, hra11, hrb11⟩ := relTyInf_pi_iff.mp hT11
          have hd1a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1a.1
          have hd1b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1b.1
          injection hd1a with h1 h2; injection hd1b with h3 h4; subst h1; subst h2; subst h3; subst h4
          obtain ⟨d2a, c2a, d2b, c2b, hr2a, hr2b, _, _, _, hra22, hrb22⟩ := relTyInf_pi_iff.mp hT22
          have hd2a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2a.1
          have hd2b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2b.1
          injection hd2a with h1 h2; injection hd2b with h3 h4; subst h1; subst h2; subst h3; subst h4
          apply relTmInf_lam_iff.mpr
          intro k' ctx' hExt hwf' d c hred2 u1 u2 w hu_d2 hru_d2
          have hr2w := typedReducesTy_weaken hClosed hExt hwf' hr2
          have hlift2 : lift (.pi d2 c2) k' 0 = .pi (lift d2 k' 0) (lift c2 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
          rw [hlift2] at hr2w
          have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred2.1 hr2w.1
          injection hdet with hd hc; subst hd; subst hc
          have hlift1 : lift (.pi d1 c1) k' 0 = .pi (lift d1 k' 0) (lift c1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
          have hr1w : TypedReducesTy env ctx' (lift T1 k' 0) (.pi (lift d1 k' 0) (lift c1 k' 1)) := by
            have h := typedReducesTy_weaken hClosed hExt hwf' hr1; rwa [hlift1] at h
          have hdEq' := liftCongTy_ext hClosed hExt hwf' hdEq
          have hu12_d1 : DefEq env ctx' (lift d1 k' 0) u1 u2 := .conv hu_d2 (.symm hdEq')
          have hu21_d1 : DefEq env ctx' (lift d1 k' 0) u2 u1 := .symm hu12_d1
          have hu22_d1 : DefEq env ctx' (lift d1 k' 0) u2 u2 := .refl (defEq_reg hClosed hu12_d1).2
          have hu11_d2 : DefEq env ctx' (lift d2 k' 0) u1 u1 := .refl (defEq_reg hClosed hu_d2).1
          have hra12' := relTyInf_weaken hClosed hExt hwf' hra12
          have hra21' := relTyInf_weaken hClosed hExt hwf' hra21
          have hra11' := relTyInf_weaken hClosed hExt hwf' hra11
          have hra22' := relTyInf_weaken hClosed hExt hwf' hra22
          have hru12_d1 := ihConv hra21' hra12' hra22' hra11' hu_d2 hru_d2
          have hru21_d1 := ihConvSymm hra21' hra12' hra22' hra11' hu_d2 hru_d2
          have hru22_d1 : RelTmInf env ctx' (lift d1 k' 0) u2 u2 ((pD_k k).fn (a, w)) := by
            rw [← pD_k_idem k a w]; exact ihTransTm hra11' hu21_d1 hu12_d1 hru21_d1 hru12_d1
          have hru12_d2 := relTmInf_mono (pD_k_defl k a w) hru_d2
          have hru21_d2 := ihConvSymm hra22' hra22' hra22' hra22' hu_d2 hru_d2
          have hru11_d2 : RelTmInf env ctx' (lift d2 k' 0) u1 u1 ((pD_k k).fn (a, w)) := by
            rw [← pD_k_idem k a w]; exact ihTransTm hra22' hu_d2 (.symm hu_d2) hru12_d2 hru21_d2
          have hc12' := hrb12 hExt hwf' u2 u1 _ hu21_d1 hru21_d1
          have hc21' := hrb21 hExt hwf' u1 u2 _ hu_d2 hru12_d2
          have hc11' := hrb11 hExt hwf' u2 u2 _ hu22_d1 hru22_d1
          have hc22' := hrb22 hExt hwf' u1 u1 _ hu11_d2 hru11_d2
          have ht' := relTmInf_weaken hClosed hExt hwf' ht
          have happ := relTmInf_appD hwf' ht' hr1w hu21_d1 hru21_d1
          have hEq' : DefEq env ctx' (.pi (lift d1 k' 0) (lift c1 k' 1)) (lift t1 k' 0) (lift t2 k' 0) :=
            .conv (liftCong_ext hClosed hExt hwf' hEq) hr1w.2
          have hc1_is : IsType env (ctx'.push (lift d1 k' 0)) (lift c1 k' 1) :=
            (liftCongTy_ext_under1 hClosed hExt hwf' hcEq).isType_left
          have happEq : DefEq env ctx' (subst (lift c1 k' 1) u2) (.app (lift t1 k' 0) u2) (.app (lift t2 k' 0) u1) :=
            .congApp hEq' hu21_d1 (.symm (substValCongTy hClosed hc1_is hu21_d1))
          exact ihConvSymm hc12' hc21' hc11' hc22' happEq happ
        | sigma =>
          have htvs : tv = sigmaD a b := by rw [htv_eq, htv]; rfl
          rw [htvs] at hT12 hT21 hT11 hT22
          obtain ⟨d1, c1, d2, c2, hr1, hr2, _, hdEq, hcEq, hra12, hrb12⟩ := relTyInf_sigma_iff.mp hT12
          obtain ⟨d2', c2', d1', c1', hr2', hr1', _, _, _, hra21, hrb21⟩ := relTyInf_sigma_iff.mp hT21
          have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
          have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection hdet1 with h1 h2; injection hdet2 with h3 h4; subst h1; subst h2; subst h3; subst h4
          obtain ⟨d1a, c1a, d1b, c1b, hr1a, hr1b, _, _, _, hra11, hrb11⟩ := relTyInf_sigma_iff.mp hT11
          have hd1a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1a.1
          have hd1b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1b.1
          injection hd1a with h1 h2; injection hd1b with h3 h4; subst h1; subst h2; subst h3; subst h4
          obtain ⟨d2a, c2a, d2b, c2b, hr2a, hr2b, _, _, _, hra22, hrb22⟩ := relTyInf_sigma_iff.mp hT22
          have hd2a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2a.1
          have hd2b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2b.1
          injection hd2a with h1 h2; injection hd2b with h3 h4; subst h1; subst h2; subst h3; subst h4
          apply relTmInf_pair_iff.mpr
          intro k' ctx' hExt hwf' d c hred2
          have hr2w := typedReducesTy_weaken hClosed hExt hwf' hr2
          have hlift2 : lift (.sigma d2 c2) k' 0 = .sigma (lift d2 k' 0) (lift c2 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
          rw [hlift2] at hr2w
          have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred2.1 hr2w.1
          injection hdet with hd hc; subst hd; subst hc
          have hlift1 : lift (.sigma d1 c1) k' 0 = .sigma (lift d1 k' 0) (lift c1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
          have hr1w : TypedReducesTy env ctx' (lift T1 k' 0) (.sigma (lift d1 k' 0) (lift c1 k' 1)) := by
            have h := typedReducesTy_weaken hClosed hExt hwf' hr1; rwa [hlift1] at h
          have hdEq' := liftCongTy_ext hClosed hExt hwf' hdEq
          have hEq' : DefEq env ctx' (.sigma (lift d1 k' 0) (lift c1 k' 1)) (lift t1 k' 0) (lift t2 k' 0) :=
            .conv (liftCong_ext hClosed hExt hwf' hEq) hr1w.2
          have hfstEq_d1 : DefEq env ctx' (lift d1 k' 0) (.fst (lift t1 k' 0)) (.fst (lift t2 k' 0)) := .congFst hEq'
          have hfst11_d1 : DefEq env ctx' (lift d1 k' 0) (.fst (lift t1 k' 0)) (.fst (lift t1 k' 0)) :=
            .refl (defEq_reg hClosed hfstEq_d1).1
          have hfstEq_d2 : DefEq env ctx' (lift d2 k' 0) (.fst (lift t1 k' 0)) (.fst (lift t2 k' 0)) := .conv hfstEq_d1 hdEq'
          have hfst21_d2 : DefEq env ctx' (lift d2 k' 0) (.fst (lift t2 k' 0)) (.fst (lift t1 k' 0)) := .symm hfstEq_d2
          have hfst22_d2 : DefEq env ctx' (lift d2 k' 0) (.fst (lift t2 k' 0)) (.fst (lift t2 k' 0)) :=
            .refl (defEq_reg hClosed hfstEq_d2).2
          have hra12' := relTyInf_weaken hClosed hExt hwf' hra12
          have hra21' := relTyInf_weaken hClosed hExt hwf' hra21
          have hra11' := relTyInf_weaken hClosed hExt hwf' hra11
          have hra22' := relTyInf_weaken hClosed hExt hwf' hra22
          have ht' := relTmInf_weaken hClosed hExt hwf' ht
          have hfst_r := relTmInf_fstD hwf' ht' hr1w
          have hsnd_r := relTmInf_sndD hwf' ht' hr1w
          have hfst21_r2 := ihConvSymm hra12' hra21' hra11' hra22' hfstEq_d1 hfst_r
          refine ⟨hfst21_r2, ?_⟩
          have hfst12_r1 := relTmInf_mono (pD_k_defl k a (fstD v)) hfst_r
          have hfst21_r1 := ihConvSymm hra11' hra11' hra11' hra11' hfstEq_d1 hfst_r
          have hfst11_r1 : RelTmInf env ctx' (lift d1 k' 0) (.fst (lift t1 k' 0)) (.fst (lift t1 k' 0)) ((pD_k k).fn (a, fstD v)) := by
            rw [← pD_k_idem k a (fstD v)]; exact ihTransTm hra11' hfstEq_d1 (.symm hfstEq_d1) hfst12_r1 hfst21_r1
          have hfst12_r2 := ihConv hra12' hra21' hra11' hra22' hfstEq_d1 hfst_r
          have hfst22_r2 : RelTmInf env ctx' (lift d2 k' 0) (.fst (lift t2 k' 0)) (.fst (lift t2 k' 0)) ((pD_k k).fn (a, fstD v)) := by
            rw [← pD_k_idem k a (fstD v)]; exact ihTransTm hra22' hfst21_d2 hfstEq_d2 hfst21_r2 hfst12_r2
          have hc12' := hrb12 hExt hwf' _ _ _ hfstEq_d1 hfst12_r1
          have hc21' := hrb21 hExt hwf' _ _ _ hfst21_d2 hfst21_r2
          have hc11' := hrb11 hExt hwf' _ _ _ hfst11_d1 hfst11_r1
          have hc22' := hrb22 hExt hwf' _ _ _ hfst22_d2 hfst22_r2
          have hc1_is : IsType env (ctx'.push (lift d1 k' 0)) (lift c1 k' 1) :=
            (liftCongTy_ext_under1 hClosed hExt hwf' hcEq).isType_left
          have hsndEq : DefEq env ctx' (subst (lift c1 k' 1) (.fst (lift t1 k' 0))) (.snd (lift t1 k' 0)) (.snd (lift t2 k' 0)) :=
            .congSnd hEq' (.symm (substValCongTy hClosed hc1_is hfstEq_d1))
          exact ihConvSymm hc12' hc21' hc11' hc22' hsndEq hsnd_r
        | w =>
          have htvw : tv = wD a b := by rw [htv_eq, htv]; rfl
          rw [htvw] at hT12 hT21 hT11 hT22
          obtain ⟨s1, p1, s2, p2, hr1, hr2, hAB, hsEq, hpEq, hwPi12, hdp12, hra12, hrb12⟩ := relTyInf_w_iff.mp hT12
          obtain ⟨s2', p2', s1', p1', hr2', hr1', _, hs21, hpEq21, hwPi21, hdp21, hra21, hrb21⟩ := relTyInf_w_iff.mp hT21
          have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
          have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection hdet1 with h1 h2; injection hdet2 with h3 h4; subst h1; subst h2; subst h3; subst h4
          obtain ⟨s1a, p1a, s1b, p1b, hr1a, hr1b, _, hs11, hpEq11, hwPi11, hdp11, hra11, hrb11⟩ := relTyInf_w_iff.mp hT11
          have hd1a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1a.1
          have hd1b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1b.1
          injection hd1a with h1 h2; injection hd1b with h3 h4; subst h1; subst h2; subst h3; subst h4
          obtain ⟨s2a, p2a, s2b, p2b, hr2a, hr2b, _, hs22, hpEq22, hwPi22, hdp22, hra22, hrb22⟩ := relTyInf_w_iff.mp hT22
          have hd2a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2a.1
          have hd2b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2b.1
          injection hd2a with h1 h2; injection hd2b with h3 h4; subst h1; subst h2; subst h3; subst h4
          have hWEq : DefEqTy env ctx (.w s1 p1) (.w s2 p2) := .trans (.symm hr1.2) (.trans hAB hr2.2)
          cases hv : unfoldD v with
          | fam tx xa xg =>
            cases tx with
            | sup =>
              have hle_sup : Dom.le (supD' xa (xg.fn botD)) v := by
                rw [hv_eq, hv]; exact foldHom.mono ⟨rfl, Dom.le_refl _, fun w => xg.mono (Dom.bot_le w)⟩
              have ht_sup : RelTmInf env ctx T1 t1 t2 (supD' xa (xg.fn botD)) := relTmInf_mono hle_sup ht
              apply relTmInf_sup_iff.mpr
              intro k' ctx' hExt hwf' sh pos hred2
              have hr2w := typedReducesTy_weaken hClosed hExt hwf' hr2
              have hlift2 : lift (.w s2 p2) k' 0 = .w (lift s2 k' 0) (lift p2 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
              rw [hlift2] at hr2w
              have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred2.1 hr2w.1
              injection hdet with hsh hpos; subst hsh; subst hpos
              have hlift1 : lift (.w s1 p1) k' 0 = .w (lift s1 k' 0) (lift p1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
              have hr1w : TypedReducesTy env ctx' (lift T1 k' 0) (.w (lift s1 k' 0) (lift p1 k' 1)) := by
                have h := typedReducesTy_weaken hClosed hExt hwf' hr1; rwa [hlift1] at h
              obtain ⟨sh1, pm1, x1, f1, sh2, pm2, x2, f2, hrx1, hrx2, heX, heF, hdp_x1, hdp_x2, hrx, hrf⟩ :=
                relTmInf_sup_iff.mp ht_sup hExt hwf' _ _ hr1w
              have hWEq' : DefEqTy env ctx' (.w (lift s1 k' 0) (lift p1 k' 1)) (.w (lift s2 k' 0) (lift p2 k' 1)) := by
                have h := liftCongTy_ext hClosed hExt hwf' hWEq; rwa [hlift1, hlift2] at h
              have hsEq' := liftCongTy_ext hClosed hExt hwf' hsEq
              have heX_s2 : DefEq env ctx' (lift s2 k' 0) x1 x2 := .conv heX hsEq'
              have hx11_s1 : DefEq env ctx' (lift s1 k' 0) x1 x1 := .refl (defEq_reg hClosed heX).1
              have hx22_s2 : DefEq env ctx' (lift s2 k' 0) x2 x2 := .refl (defEq_reg hClosed heX_s2).2
              have hra12' := relTyInf_weaken hClosed hExt hwf' hra12
              have hra21' := relTyInf_weaken hClosed hExt hwf' hra21
              have hra11' := relTyInf_weaken hClosed hExt hwf' hra11
              have hra22' := relTyInf_weaken hClosed hExt hwf' hra22
              have hrx21_s2 := ihConvSymm hra12' hra21' hra11' hra22' heX hrx
              have hwPi_x12 := hwPi12 hExt hwf' x1 x2 heX
              refine ⟨sh2, pm2, x2, f2, sh1, pm1, x1, f1,
                ⟨hrx2.1, .conv hrx2.2 hWEq'⟩, ⟨hrx1.1, .conv hrx1.2 hWEq'⟩,
                .symm heX_s2, .symm (.conv heF hwPi_x12),
                domPiEq_trans hClosed hdp_x2 (hdp12 hExt hwf' x2 x2 (.refl (defEq_reg hClosed heX).2)),
                domPiEq_trans hClosed hdp_x1 (hdp12 hExt hwf' x1 x1 hx11_s1),
                hrx21_s2, ?_⟩
              have hrx12_s1 := relTmInf_mono (pD_k_defl k a xa) hrx
              have hrx21_s1 := ihConvSymm hra11' hra11' hra11' hra11' heX hrx
              have hrx11_s1 : RelTmInf env ctx' (lift s1 k' 0) x1 x1 ((pD_k k).fn (a, xa)) := by
                rw [← pD_k_idem k a xa]; exact ihTransTm hra11' heX (.symm heX) hrx12_s1 hrx21_s1
              have hrx12_s2 := ihConv hra12' hra21' hra11' hra22' heX hrx
              have hrx22_s2 : RelTmInf env ctx' (lift s2 k' 0) x2 x2 ((pD_k k).fn (a, xa)) := by
                rw [← pD_k_idem k a xa]; exact ihTransTm hra22' (.symm heX_s2) heX_s2 hrx21_s2 hrx12_s2
              have hp12 := hrb12 hExt hwf' x1 x2 _ heX hrx12_s1
              have hp21 := hrb21 hExt hwf' x2 x1 _ (.symm heX_s2) hrx21_s2
              have hp11 := hrb11 hExt hwf' x1 x1 _ hx11_s1 hrx11_s1
              have hp22 := hrb22 hExt hwf' x2 x2 _ hx22_s2 hrx22_s2
              have hpEq_x12 : DefEqTy env ctx' (subst (lift p1 k' 1) x1) (subst (lift p2 k' 1) x2) :=
                substCongTy hClosed (liftCongTy_ext_under1 hClosed hExt hwf' hpEq) heX
              apply relTmInf_lam_iff.mpr
              intro k2 ctx2 hExt2 hwf2 d c hred_pi u1 u2 w hu hru
              have hlift_pi2 : lift (.pi (subst (lift p2 k' 1) x2) (lift (.w (lift s2 k' 0) (lift p2 k' 1)) 1 0)) k2 0 =
                  .pi (lift (subst (lift p2 k' 1) x2) k2 0) (lift (lift (.w (lift s2 k' 0) (lift p2 k' 1)) 1 0) k2 1) := by
                cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift]
              have hred_pi' := hred_pi.1; rw [hlift_pi2] at hred_pi'
              have hdet_pi := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred_pi' (.refl _)
              injection hdet_pi with hd hc; subst hd; subst hc
              have hpEq_x12' := liftCongTy_ext hClosed hExt2 hwf2 hpEq_x12
              have hu21_p1 : DefEq env ctx2 (lift (subst (lift p1 k' 1) x1) k2 0) u2 u1 := .symm (.conv hu (.symm hpEq_x12'))
              have hru21_p1 := ihConvSymm
                (relTyInf_weaken hClosed hExt2 hwf2 hp21) (relTyInf_weaken hClosed hExt2 hwf2 hp12)
                (relTyInf_weaken hClosed hExt2 hwf2 hp22) (relTyInf_weaken hClosed hExt2 hwf2 hp11) hu hru
              have hrf2 := relTmInf_weaken hClosed hExt2 hwf2 hrf
              have hpi1_is : IsType env ctx' (.pi (subst (lift p1 k' 1) x1) (lift (.w (lift s1 k' 0) (lift p1 k' 1)) 1 0)) :=
                hwPi_x12.isType_left
              have hlift_pi1 : lift (.pi (subst (lift p1 k' 1) x1) (lift (.w (lift s1 k' 0) (lift p1 k' 1)) 1 0)) k2 0 =
                  .pi (lift (subst (lift p1 k' 1) x1) k2 0) (lift (lift (.w (lift s1 k' 0) (lift p1 k' 1)) 1 0) k2 1) := by
                cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift]
              have hred_pi1 : TypedReducesTy env ctx2
                  (lift (.pi (subst (lift p1 k' 1) x1) (lift (.w (lift s1 k' 0) (lift p1 k' 1)) 1 0)) k2 0)
                  (.pi (lift (subst (lift p1 k' 1) x1) k2 0) (lift (lift (.w (lift s1 k' 0) (lift p1 k' 1)) 1 0) k2 1)) := by
                rw [hlift_pi1]; exact ⟨.refl _, by rw [← hlift_pi1]; exact liftCongTy_ext hClosed hExt2 hwf2 hpi1_is⟩
              have happ := relTmInf_appD hwf2 hrf2 hred_pi1 hu21_p1 hru21_p1
              have hsub_lift : ∀ e u, subst (lift (lift e 1 0) k2 1) u = lift e k2 0 := fun e u => by
                rw [lift_lift_comm e 1 k2 0 0 (Nat.le_refl 0)]; exact substLift1_uncond (lift e k2 0) u
              rw [hsub_lift _ u2] at happ; rw [hsub_lift _ u1]
              have hheF2 : DefEq env ctx2
                  (.pi (lift (subst (lift p1 k' 1) x1) k2 0) (lift (lift (.w (lift s1 k' 0) (lift p1 k' 1)) 1 0) k2 1))
                  (lift f1 k2 0) (lift f2 k2 0) := by
                have h := liftCong_ext hClosed hExt2 hwf2 heF; rwa [hlift_pi1] at h
              have happEq : DefEq env ctx2 (lift (.w (lift s1 k' 0) (lift p1 k' 1)) k2 0)
                  (.app (lift f1 k2 0) u2) (.app (lift f2 k2 0) u1) := by
                have h := DefEq.congApp hheF2 hu21_p1 (by
                  rw [hsub_lift _ u1, hsub_lift _ u2]
                  exact liftCongTy_ext hClosed hExt2 hwf2 hWEq'.isType_left)
                rwa [hsub_lift _ u2] at h
              have hW12 : RelTyInf env ctx2 (lift (.w (lift s1 k' 0) (lift p1 k' 1)) k2 0)
                  (lift (.w (lift s2 k' 0) (lift p2 k' 1)) k2 0) (wD a b) := by
                have h := relTyInf_weaken hClosed hExt2 hwf2 (relTyInf_weaken hClosed hExt hwf'
                  (relTyInf_w_iff.mpr ⟨s1, p1, s2, p2, ⟨.refl _, hr1.2.isType_right⟩, ⟨.refl _, hr2.2.isType_right⟩,
                    hWEq, hsEq, hpEq, hwPi12, hdp12, hra12, hrb12⟩))
                rwa [hlift1, hlift2] at h
              have hW21 : RelTyInf env ctx2 (lift (.w (lift s2 k' 0) (lift p2 k' 1)) k2 0)
                  (lift (.w (lift s1 k' 0) (lift p1 k' 1)) k2 0) (wD a b) := by
                have h := relTyInf_weaken hClosed hExt2 hwf2 (relTyInf_weaken hClosed hExt hwf'
                  (relTyInf_w_iff.mpr ⟨s2, p2, s1, p1, ⟨.refl _, hr2.2.isType_right⟩, ⟨.refl _, hr1.2.isType_right⟩,
                    .symm hWEq, hs21, hpEq21, hwPi21, hdp21, hra21, hrb21⟩))
                rwa [hlift1, hlift2] at h
              have hW11 : RelTyInf env ctx2 (lift (.w (lift s1 k' 0) (lift p1 k' 1)) k2 0)
                  (lift (.w (lift s1 k' 0) (lift p1 k' 1)) k2 0) (wD a b) := by
                have h := relTyInf_weaken hClosed hExt2 hwf2 (relTyInf_weaken hClosed hExt hwf'
                  (relTyInf_w_iff.mpr ⟨s1, p1, s1, p1, ⟨.refl _, hr1.2.isType_right⟩, ⟨.refl _, hr1.2.isType_right⟩,
                    hr1.2.isType_right, hs11, hpEq11, hwPi11, hdp11, hra11, hrb11⟩))
                rwa [hlift1] at h
              have hW22 : RelTyInf env ctx2 (lift (.w (lift s2 k' 0) (lift p2 k' 1)) k2 0)
                  (lift (.w (lift s2 k' 0) (lift p2 k' 1)) k2 0) (wD a b) := by
                have h := relTyInf_weaken hClosed hExt2 hwf2 (relTyInf_weaken hClosed hExt hwf'
                  (relTyInf_w_iff.mpr ⟨s2, p2, s2, p2, ⟨.refl _, hr2.2.isType_right⟩, ⟨.refl _, hr2.2.isType_right⟩,
                    hr2.2.isType_right, hs22, hpEq22, hwPi22, hdp22, hra22, hrb22⟩))
                rwa [hlift2] at h
              exact ihConvSymm hW12 hW21 hW11 hW22 happEq happ
            | _ => exact relTmInf_bot _ _ _ _ _
          | _ => exact relTmInf_bot _ _ _ _ _
        | wf l =>
          have htvwf : tv = wfD l a b := by rw [htv_eq, htv]; rfl
          rw [htvwf] at hT12 hT21 hT11 hT22
          obtain ⟨s1, n1, s2, n2, hl, hr1, hr2, hsEq, hnEq, hra12, hrb12⟩ := relTyInf_wf_iff.mp hT12
          obtain ⟨s2', n2', s1', n1', _, hr2', hr1', hs21, hn21, hra21, hrb21⟩ := relTyInf_wf_iff.mp hT21
          have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1'.1
          have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2'.1
          injection hdet1 with _ h1 h2; injection hdet2 with _ h3 h4; subst h1; subst h2; subst h3; subst h4
          obtain ⟨s1a, n1a, s1b, n1b, _, hr1a, hr1b, hs11, hn11, hra11, hrb11⟩ := relTyInf_wf_iff.mp hT11
          have hd1a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1a.1
          have hd1b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr1b.1
          injection hd1a with _ h1 h2; injection hd1b with _ h3 h4; subst h1; subst h2; subst h3; subst h4
          obtain ⟨s2a, n2a, s2b, n2b, _, hr2a, hr2b, hs22, hn22, hra22, hrb22⟩ := relTyInf_wf_iff.mp hT22
          have hd2a := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2a.1
          have hd2b := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 hr2b.1
          injection hd2a with _ h1 h2; injection hd2b with _ h3 h4; subst h1; subst h2; subst h3; subst h4
          have hWf12 : DefEq env ctx (.sort l) (.wf l s1 n1) (.wf l s2 n2) :=
            .congWf hl hsEq hnEq (defEq_reg hClosed hn22).1
          cases hv : unfoldD v with
          | tri tx xd xa xcs =>
            cases tx with
            | supf =>
              have hle_supf : Dom.le (supfD xa xcs) v := by
                rw [hv_eq, hv]; exact foldHom.mono ⟨rfl, Dom.bot_le xd, Dom.le_refl _, Dom.le_refl _⟩
              have ht_supf : RelTmInf env ctx T1 t1 t2 (supfD xa xcs) := relTmInf_mono hle_supf ht
              apply relTmInf_supf_iff.mpr
              intro k' ctx' hExt hwf' l' sh ar hred2
              have hr2w := typedReducesTy_weaken hClosed hExt hwf' hr2
              have hlift2 : lift (.wf l s2 n2) k' 0 = .wf l (lift s2 k' 0) (lift n2 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
              rw [hlift2] at hr2w
              have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred2.1 hr2w.1
              injection hdet with hl' hsh har; rcases hl'.symm with rfl; subst hsh; subst har
              have hlift1 : lift (.wf l s1 n1) k' 0 = .wf l (lift s1 k' 0) (lift n1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
              have hr1w : TypedReducesTy env ctx' (lift T1 k' 0) (.wf l (lift s1 k' 0) (lift n1 k' 1)) := by
                have h := typedReducesTy_weaken hClosed hExt hwf' hr1; rwa [hlift1] at h
              obtain ⟨sh1, ar1, x1, cs1, sh2, ar2, x2, cs2, hrx1, hrx2, heX, heCs, hsh1, har1, hsh2, har2, hrn1, hrn2, hrx, hrcs⟩ :=
                relTmInf_supf_iff.mp ht_supf hExt hwf' _ _ _ hr1w
              have hsEq' : DefEq env ctx' (.sort l) (lift s1 k' 0) (lift s2 k' 0) := by
                simpa [lift] using liftCong_ext hClosed hExt hwf' hsEq
              have hWf12' : DefEq env ctx' (.sort l) (.wf l (lift s1 k' 0) (lift n1 k' 1)) (.wf l (lift s2 k' 0) (lift n2 k' 1)) := by
                have h := liftCong_ext hClosed hExt hwf' hWf12; rw [hlift1, hlift2] at h; simpa [lift] using h
              have heX_s2 : DefEq env ctx' (lift s2 k' 0) x1 x2 := .conv heX (.ofSort hsEq')
              have hx11_s1 : DefEq env ctx' (lift s1 k' 0) x1 x1 := .refl (defEq_reg hClosed heX).1
              have hx22_s1 : DefEq env ctx' (lift s1 k' 0) x2 x2 := .refl (defEq_reg hClosed heX).2
              have hx22_s2 : DefEq env ctx' (lift s2 k' 0) x2 x2 := .refl (defEq_reg hClosed heX_s2).2
              have hra12' := relTyInf_weaken hClosed hExt hwf' hra12
              have hra21' := relTyInf_weaken hClosed hExt hwf' hra21
              have hra11' := relTyInf_weaken hClosed hExt hwf' hra11
              have hra22' := relTyInf_weaken hClosed hExt hwf' hra22
              have hrx21_s2 := ihConvSymm hra12' hra21' hra11' hra22' heX hrx
              have hrx12_s1 := relTmInf_mono (pD_k_defl k a xa) hrx
              have hrx21_s1 := ihConvSymm hra11' hra11' hra11' hra11' heX hrx
              have hrx11_s1 : RelTmInf env ctx' (lift s1 k' 0) x1 x1 ((pD_k k).fn (a, xa)) := by
                rw [← pD_k_idem k a xa]; exact ihTransTm hra11' heX (.symm heX) hrx12_s1 hrx21_s1
              have hrx22_s1 : RelTmInf env ctx' (lift s1 k' 0) x2 x2 ((pD_k k).fn (a, xa)) := by
                rw [← pD_k_idem k a xa]; exact ihTransTm hra11' (.symm heX) heX hrx21_s1 hrx12_s1
              have hrx12_s2 := ihConv hra12' hra21' hra11' hra22' heX hrx
              have hrx22_s2 : RelTmInf env ctx' (lift s2 k' 0) x2 x2 ((pD_k k).fn (a, xa)) := by
                rw [← pD_k_idem k a xa]; exact ihTransTm hra22' (.symm heX_s2) heX_s2 hrx21_s2 hrx12_s2
              have hnEq' : DefEq env (ctx'.push (lift s1 k' 0)) .nat (lift n1 k' 1) (lift n2 k' 1) := by
                simpa [lift] using liftCong_ext_under1 hClosed hExt hwf' hnEq
              have hn12_x12 : DefEq env ctx' .nat (subst (lift n1 k' 1) x1) (subst (lift n2 k' 1) x2) := by
                simpa [subst, substAt] using substCong hClosed hnEq' (.ofSort (.refl (.nat (hasType_ctxWF (defEq_reg hClosed hnEq').1)))) heX
              have hvecEq12 : DefEq env ctx' (.sort l)
                  (mkVec l (.wf l (lift s1 k' 0) (lift n1 k' 1)) (subst (lift n1 k' 1) x1))
                  (mkVec l (.wf l (lift s2 k' 0) (lift n2 k' 1)) (subst (lift n2 k' 1) x2)) :=
                defEq_mkVec_uncond hClosed hl hWf12' hn12_x12
              have hWfR12 : RelTyInf env ctx' (.wf l (lift s1 k' 0) (lift n1 k' 1)) (.wf l (lift s2 k' 0) (lift n2 k' 1)) (wfD l a b) := by
                have h := relTyInf_weaken hClosed hExt hwf' (relTyInf_wf_iff.mpr ⟨s1, n1, s2, n2, hl,
                  ⟨.refl _, hr1.2.isType_right⟩, ⟨.refl _, hr2.2.isType_right⟩, hsEq, hnEq, hra12, hrb12⟩)
                rwa [hlift1, hlift2] at h
              have hWfR21 : RelTyInf env ctx' (.wf l (lift s2 k' 0) (lift n2 k' 1)) (.wf l (lift s1 k' 0) (lift n1 k' 1)) (wfD l a b) := by
                have h := relTyInf_weaken hClosed hExt hwf' (relTyInf_wf_iff.mpr ⟨s2, n2, s1, n1, hl,
                  ⟨.refl _, hr2.2.isType_right⟩, ⟨.refl _, hr1.2.isType_right⟩, hs21, hn21, hra21, hrb21⟩)
                rwa [hlift1, hlift2] at h
              have hWfR11 : RelTyInf env ctx' (.wf l (lift s1 k' 0) (lift n1 k' 1)) (.wf l (lift s1 k' 0) (lift n1 k' 1)) (wfD l a b) := by
                have h := relTyInf_weaken hClosed hExt hwf' (relTyInf_wf_iff.mpr ⟨s1, n1, s1, n1, hl,
                  ⟨.refl _, hr1.2.isType_right⟩, ⟨.refl _, hr1.2.isType_right⟩, hs11, hn11, hra11, hrb11⟩)
                rwa [hlift1] at h
              have hWfR22 : RelTyInf env ctx' (.wf l (lift s2 k' 0) (lift n2 k' 1)) (.wf l (lift s2 k' 0) (lift n2 k' 1)) (wfD l a b) := by
                have h := relTyInf_weaken hClosed hExt hwf' (relTyInf_wf_iff.mpr ⟨s2, n2, s2, n2, hl,
                  ⟨.refl _, hr2.2.isType_right⟩, ⟨.refl _, hr2.2.isType_right⟩, hs22, hn22, hra22, hrb22⟩)
                rwa [hlift2] at h
              have hVec12 := relTyInf_mkVec hClosed hl hWf12' hn12_x12 hWfR12 (hrb12 hExt hwf' x1 x2 _ heX hrx12_s1)
              have hVec21 := relTyInf_mkVec hClosed hl (.symm hWf12') (.symm hn12_x12) hWfR21 (hrb21 hExt hwf' x2 x1 _ (.symm heX_s2) hrx21_s2)
              have hVec11 := relTyInf_mkVec hClosed hl (.refl (defEq_reg hClosed hWf12').1) (.refl (defEq_reg hClosed hn12_x12).1) hWfR11 (hrb11 hExt hwf' x1 x1 _ hx11_s1 hrx11_s1)
              have hVec22 := relTyInf_mkVec hClosed hl (.refl (defEq_reg hClosed hWf12').2) (.refl (defEq_reg hClosed hn12_x12).2) hWfR22 (hrb22 hExt hwf' x2 x2 _ hx22_s2 hrx22_s2)
              have hlen_le_xcs : Dom.le (vecLenD ((pD_k k).fn (vecD l (wfD l a b) (b.fn ((pD_k k).fn (a, xa))), xcs))) (vecLenD xcs) :=
                vecLenDHom.mono (pD_k_defl k _ xcs)
              have hlen_le_b : Dom.le (vecLenD ((pD_k k).fn (vecD l (wfD l a b) (b.fn ((pD_k k).fn (a, xa))), xcs))) (b.fn ((pD_k k).fn (a, xa))) :=
                vecLenD_pD_k_vecD_le l k (wfD l a b) (b.fn ((pD_k k).fn (a, xa))) xcs
              exact ⟨sh2, ar2, x2, cs2, sh1, ar1, x1, cs1,
                ⟨hrx2.1, .conv hrx2.2 (.ofSort hWf12')⟩, ⟨hrx1.1, .conv hrx1.2 (.ofSort hWf12')⟩,
                .symm heX_s2, .symm (.conv heCs (.ofSort hvecEq12)),
                .trans hsh2 hsEq', ctxConv_defEq hClosed (.push (.refl ctx') (defEq_reg hClosed hsEq').2 (.symm hsEq')) (.trans har2 hnEq'),
                .trans hsh1 hsEq', ctxConv_defEq hClosed (.push (.refl ctx') (defEq_reg hClosed hsEq').2 (.symm hsEq')) (.trans har1 hnEq'),
                relTmInf_trans_vecLenD (relTmInf_mono hlen_le_xcs hrn2) (relTmInf_mono hlen_le_b (hrb12 hExt hwf' x2 x2 _ hx22_s1 hrx22_s1)),
                relTmInf_trans_vecLenD (relTmInf_mono hlen_le_xcs hrn1) (relTmInf_mono hlen_le_b (hrb12 hExt hwf' x1 x1 _ hx11_s1 hrx11_s1)),
                hrx21_s2, ihConvSymm hVec12 hVec21 hVec11 hVec22 heCs hrcs⟩
            | _ => exact relTmInf_bot _ _ _ _ _
          | _ => exact relTmInf_bot _ _ _ _ _
        | sup => exact relTmInf_bot _ _ _ _ _
      | _ => exact relTmInf_bot _ _ _ _ _

private theorem relInv_transTm_step {env : Env} (hClosed : EnvClosed env) {k : Nat}
    (ih : RelInvAt env k) {ctx : Ctx} {T t1 t2 t3 : Expr} {tv v : D}
    (hTT : RelTyInf env ctx T T tv)
    (hEq12 : DefEq env ctx T t1 t2) (hEq23 : DefEq env ctx T t2 t3)
    (h12 : RelTmInf env ctx T t1 t2 v) (h23 : RelTmInf env ctx T t2 t3 v) :
    RelTmInf env ctx T t1 t3 ((pD_k (k + 1)).fn (tv, v)) := by
      have ⟨ihConv, ihConvSymm, _, _, ihTransTm⟩ := ih
      have hTransTy := fun {ctx A B C} {v : D} h1 h2 => relInv_transTy_step hClosed ih (ctx := ctx) (A := A) (B := B) (C := C) (v := v) h1 h2
      have htv_eq : tv = foldD (unfoldD tv) := (foldD_unfoldD tv).symm
      have hv_eq : v = foldD (unfoldD v) := (foldD_unfoldD v).symm
      simp only [pD_k, pDStep]
      cases htv : unfoldD tv with
      | atom t =>
        cases t with
        | sort _ =>
          by_cases hs : IsTypeShape (unfoldD v)
          · have hty12 : RelTyInf env ctx t1 t2 v := (relTmInf_iff_relTyInf_of_isTypeShape hs).mp h12
            have hty23 : RelTyInf env ctx t2 t3 v := (relTmInf_iff_relTyInf_of_isTypeShape hs).mp h23
            exact (relTmInf_iff_relTyInf_of_isTypeShape (isTypeShape_pTyStep (pD_k k) v)).mpr (by
              have h := hTransTy hty12 hty23; simp only [pD_k, pDStep, sortD, unfold_fold] at h; exact h)
          · rw [pTyStep_eq_bot_of_not_isTypeShape (pD_k k) hs]; exact relTmInf_bot _ _ _ _ _
        | nat =>
          simp only [pNatStep, elimNatStep, tag1Hom, ContHom.comp, ContHom.pair, ContHom.const, ContHom.id, ContHom.fst, ContHom.snd]
          cases hv : unfoldD v with
          | atom tv' =>
            cases tv' with
            | zero =>
              have hvv : v = zeroD := by rw [hv_eq, hv]; rfl
              rw [hvv] at h12 h23
              exact relTmInf_zero_iff.mpr ⟨(relTmInf_zero_iff.mp h12).1, (relTmInf_zero_iff.mp h23).2⟩
            | _ => exact relTmInf_bot _ _ _ _ _
          | tag1 tv' m =>
            cases tv' with
            | succ =>
              have hvv : v = succD m := by rw [hv_eq, hv]; rfl
              rw [hvv] at h12 h23
              obtain ⟨k1, k2, hr1, hr2, hk12, hrm12⟩ := relTmInf_succ_iff.mp h12
              obtain ⟨k2', k3, hr2', hr3, hk23, hrm23⟩ := relTmInf_succ_iff.mp h23
              have hkdet := typedReducesToSucc_det hr2 hr2'; subst hkdet
              have hnat := relTyInf_nat_refl (hasType_ctxWF (defEq_reg hClosed hk12).1)
              exact relTmInf_succ_iff.mpr ⟨k1, k3, hr1, hr3, .trans hk12 hk23,
                ihTransTm hnat hk12 hk23 hrm12 hrm23⟩
            | _ => exact relTmInf_bot _ _ _ _ _
          | _ => exact relTmInf_bot _ _ _ _ _
        | _ => exact relTmInf_bot _ _ _ _ _
      | sum a b =>
        have htvs : tv = sumD a b := by rw [htv_eq, htv]; rfl
        rw [htvs] at hTT
        obtain ⟨a1, b1, a2, b2, hr1, hr2, _, _, _, hra, hrb⟩ := relTyInf_sum_iff.mp hTT
        have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr2.1
        injection hdet with ha hb; subst ha; subst hb
        simp only [pSumStep, caseHom, tag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd]
        cases hv : unfoldD v with
        | tag1 tv' x =>
          cases tv' with
          | inl =>
            have hvv : v = inlD x := by rw [hv_eq, hv]; rfl
            rw [hvv] at h12 h23
            apply relTmInf_inl_iff.mpr
            intro k' ctx' hExt hwf' lTy rTy hred
            have hrw := typedReducesTy_weaken hClosed hExt hwf' hr1
            have hlift : lift (.sum a1 b1) k' 0 = .sum (lift a1 k' 0) (lift b1 k' 0) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
            rw [hlift] at hrw
            have hdet' := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred.1 hrw.1
            injection hdet' with hl hr; subst hl; subst hr
            obtain ⟨x1a, x1b, u1, x2a, x2b, u2, hr1', hr2', he12, hru12⟩ := relTmInf_inl_iff.mp h12 hExt hwf' _ _ hred
            obtain ⟨x2a', x2b', u2', x3a, x3b, u3, hr2'', hr3', he23, hru23⟩ := relTmInf_inl_iff.mp h23 hExt hwf' _ _ hred
            have hdu := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2'.1 hr2''.1
            injection hdu with _ _ hdu; subst hdu
            exact ⟨x1a, x1b, u1, x3a, x3b, u3, hr1', hr3', .trans he12 he23,
              ihTransTm (relTyInf_weaken hClosed hExt hwf' hra) he12 he23 hru12 hru23⟩
          | inr =>
            have hvv : v = inrD x := by rw [hv_eq, hv]; rfl
            rw [hvv] at h12 h23
            apply relTmInf_inr_iff.mpr
            intro k' ctx' hExt hwf' lTy rTy hred
            have hrw := typedReducesTy_weaken hClosed hExt hwf' hr1
            have hlift : lift (.sum a1 b1) k' 0 = .sum (lift a1 k' 0) (lift b1 k' 0) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
            rw [hlift] at hrw
            have hdet' := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred.1 hrw.1
            injection hdet' with hl hr; subst hl; subst hr
            obtain ⟨x1a, x1b, u1, x2a, x2b, u2, hr1', hr2', he12, hru12⟩ := relTmInf_inr_iff.mp h12 hExt hwf' _ _ hred
            obtain ⟨x2a', x2b', u2', x3a, x3b, u3, hr2'', hr3', he23, hru23⟩ := relTmInf_inr_iff.mp h23 hExt hwf' _ _ hred
            have hdu := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2'.1 hr2''.1
            injection hdu with _ _ hdu; subst hdu
            exact ⟨x1a, x1b, u1, x3a, x3b, u3, hr1', hr3', .trans he12 he23,
              ihTransTm (relTyInf_weaken hClosed hExt hwf' hrb) he12 he23 hru12 hru23⟩
          | _ => exact relTmInf_bot _ _ _ _ _
        | _ => exact relTmInf_bot _ _ _ _ _
      | tri t a x y =>
        cases t with
        | id =>
          have htvi : tv = idD a x y := by rw [htv_eq, htv]; rfl
          rw [htvi] at hTT
          obtain ⟨a1, x1, y1, a2, x2, y2, hr1, hr2, _, _, _, _, hra, _, _⟩ := relTyInf_id_iff.mp hTT
          have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr2.1
          injection hdet with ha hx hy; subst ha; subst hx; subst hy
          simp only [pIdStep, matchTag1Hom, tag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, meetDHom]
          cases hv : unfoldD v with
          | tag1 tv' z =>
            cases tv' with
            | refl =>
              have hvv : v = reflD z := by rw [hv_eq, hv]; rfl
              rw [hvv] at h12 h23
              apply relTmInf_refl_iff.mpr
              intro k' ctx' hExt hwf' aTy lTy rTy hred
              have hrw := typedReducesTy_weaken hClosed hExt hwf' hr1
              have hlift : lift (.id a1 x1 y1) k' 0 = .id (lift a1 k' 0) (lift x1 k' 0) (lift y1 k' 0) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
              rw [hlift] at hrw
              have hdet' := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred.1 hrw.1
              injection hdet' with ha hl hr; subst ha; subst hl; subst hr
              obtain ⟨t1', u1, t2', u2, hr1', hr2', he12, heLx, heRy, hru12, hrl12, hrr12⟩ := relTmInf_refl_iff.mp h12 hExt hwf' _ _ _ hred
              obtain ⟨t2'', u2', t3', u3, hr2'', hr3', he23, _, _, hru23, _, _⟩ := relTmInf_refl_iff.mp h23 hExt hwf' _ _ _ hred
              have hdu := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2'.1 hr2''.1
              injection hdu with _ hdu; subst hdu
              have hle_z := Dom.le_trans (pD_k_defl k a (meetD z (meetD x y))) (meetD_le_left z _)
              exact ⟨t1', u1, t3', u3, hr1', hr3', .trans he12 he23, heLx, heRy,
                ihTransTm (relTyInf_weaken hClosed hExt hwf' hra) he12 he23
                  (relTmInf_mono (meetD_le_left z _) hru12) (relTmInf_mono (meetD_le_left z _) hru23),
                relTmInf_mono hle_z hrl12,
                relTmInf_mono hle_z hrr12⟩
            | _ => exact relTmInf_bot _ _ _ _ _
          | _ => exact relTmInf_bot _ _ _ _ _
        | supf => exact relTmInf_bot _ _ _ _ _
      | fam t a b =>
        cases t with
        | pi =>
          have htvp : tv = piD a b := by rw [htv_eq, htv]; rfl
          rw [htvp] at hTT
          obtain ⟨d1, c1, d2, c2, hr1, hr2, _, _, hcEq, hra, hrb⟩ := relTyInf_pi_iff.mp hTT
          have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr2.1
          injection hdet with hd hc; subst hd; subst hc
          apply relTmInf_lam_iff.mpr
          intro k' ctx' hExt hwf' d c hred u1 u2 w hu hru
          have hrw := typedReducesTy_weaken hClosed hExt hwf' hr1
          have hlift : lift (.pi d1 c1) k' 0 = .pi (lift d1 k' 0) (lift c1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
          rw [hlift] at hrw
          have hdet' := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred.1 hrw.1
          injection hdet' with hd' hc'; subst hd'; subst hc'
          have hra' := relTyInf_weaken hClosed hExt hwf' hra
          have hu11 : DefEq env ctx' (lift d1 k' 0) u1 u1 := .refl (defEq_reg hClosed hu).1
          have hu22 : DefEq env ctx' (lift d1 k' 0) u2 u2 := .refl (defEq_reg hClosed hu).2
          have hru12 := relTmInf_mono (pD_k_defl k a w) hru
          have hru21 := ihConvSymm hra' hra' hra' hra' hu hru
          have hru11 : RelTmInf env ctx' (lift d1 k' 0) u1 u1 ((pD_k k).fn (a, w)) := by
            rw [← pD_k_idem k a w]; exact ihTransTm hra' hu (.symm hu) hru12 hru21
          have hru22 : RelTmInf env ctx' (lift d1 k' 0) u2 u2 ((pD_k k).fn (a, w)) := by
            rw [← pD_k_idem k a w]; exact ihTransTm hra' (.symm hu) hu hru21 hru12
          have happ12 := relTmInf_appD hwf' (relTmInf_weaken hClosed hExt hwf' h12) hred hu hru12
          have happ23 := relTmInf_appD hwf' (relTmInf_weaken hClosed hExt hwf' h23) hred hu22 hru22
          have hEq12' : DefEq env ctx' (.pi (lift d1 k' 0) (lift c1 k' 1)) (lift t1 k' 0) (lift t2 k' 0) :=
            .conv (liftCong_ext hClosed hExt hwf' hEq12) hred.2
          have hEq23' : DefEq env ctx' (.pi (lift d1 k' 0) (lift c1 k' 1)) (lift t2 k' 0) (lift t3 k' 0) :=
            .conv (liftCong_ext hClosed hExt hwf' hEq23) hred.2
          have hc1_is : IsType env (ctx'.push (lift d1 k' 0)) (lift c1 k' 1) :=
            (liftCongTy_ext_under1 hClosed hExt hwf' hcEq).isType_left
          have happEq12 : DefEq env ctx' (subst (lift c1 k' 1) u1) (.app (lift t1 k' 0) u1) (.app (lift t2 k' 0) u2) :=
            .congApp hEq12' hu (.symm (substValCongTy hClosed hc1_is hu))
          have happEq23 : DefEq env ctx' (subst (lift c1 k' 1) u2) (.app (lift t2 k' 0) u2) (.app (lift t3 k' 0) u2) :=
            .congApp hEq23' hu22 (subst_defEqTy hClosed hc1_is (defEq_reg hClosed hu22).1)
          have hc12 := hrb hExt hwf' u1 u2 _ hu hru12
          have hc21 := hrb hExt hwf' u2 u1 _ (.symm hu) hru21
          have hc11 := hrb hExt hwf' u1 u1 _ hu11 hru11
          have hc22 := hrb hExt hwf' u2 u2 _ hu22 hru22
          have happ23_u1 := ihConv hc21 hc12 hc22 hc11 happEq23 happ23
          have happ12_p := relTmInf_mono (pD_k_defl k (b.fn ((pD_k k).fn (a, w))) (appD v ((pD_k k).fn (a, w)))) happ12
          change RelTmInf env ctx' (subst (lift c1 k' 1) u1) (.app (lift t1 k' 0) u1) (.app (lift t3 k' 0) u2)
            ((pD_k k).fn (b.fn ((pD_k k).fn (a, w)), appD v ((pD_k k).fn (a, w))))
          rw [← pD_k_idem k (b.fn ((pD_k k).fn (a, w))) (appD v ((pD_k k).fn (a, w)))]
          exact ihTransTm hc11 happEq12 (.conv happEq23 (.symm (substValCongTy hClosed hc1_is hu))) happ12_p happ23_u1
        | sigma =>
          have htvs : tv = sigmaD a b := by rw [htv_eq, htv]; rfl
          rw [htvs] at hTT
          obtain ⟨d1, c1, d2, c2, hr1, hr2, _, _, hcEq, hra, hrb⟩ := relTyInf_sigma_iff.mp hTT
          have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr2.1
          injection hdet with hd hc; subst hd; subst hc
          apply relTmInf_pair_iff.mpr
          intro k' ctx' hExt hwf' d c hred
          have hrw := typedReducesTy_weaken hClosed hExt hwf' hr1
          have hlift : lift (.sigma d1 c1) k' 0 = .sigma (lift d1 k' 0) (lift c1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
          rw [hlift] at hrw
          have hdet' := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred.1 hrw.1
          injection hdet' with hd' hc'; subst hd'; subst hc'
          have hra' := relTyInf_weaken hClosed hExt hwf' hra
          have hEq12' : DefEq env ctx' (.sigma (lift d1 k' 0) (lift c1 k' 1)) (lift t1 k' 0) (lift t2 k' 0) :=
            .conv (liftCong_ext hClosed hExt hwf' hEq12) hred.2
          have hEq23' : DefEq env ctx' (.sigma (lift d1 k' 0) (lift c1 k' 1)) (lift t2 k' 0) (lift t3 k' 0) :=
            .conv (liftCong_ext hClosed hExt hwf' hEq23) hred.2
          have hfst12_eq : DefEq env ctx' (lift d1 k' 0) (.fst (lift t1 k' 0)) (.fst (lift t2 k' 0)) := .congFst hEq12'
          have hfst23_eq : DefEq env ctx' (lift d1 k' 0) (.fst (lift t2 k' 0)) (.fst (lift t3 k' 0)) := .congFst hEq23'
          have hfst12 := relTmInf_fstD hwf' (relTmInf_weaken hClosed hExt hwf' h12) hred
          have hfst23 := relTmInf_fstD hwf' (relTmInf_weaken hClosed hExt hwf' h23) hred
          have hsnd12 := relTmInf_sndD hwf' (relTmInf_weaken hClosed hExt hwf' h12) hred
          have hsnd23 := relTmInf_sndD hwf' (relTmInf_weaken hClosed hExt hwf' h23) hred
          refine ⟨ihTransTm hra' hfst12_eq hfst23_eq hfst12 hfst23, ?_⟩
          have hfst12_p := relTmInf_mono (pD_k_defl k a (fstD v)) hfst12
          have hfst21_p := ihConvSymm hra' hra' hra' hra' hfst12_eq hfst12
          have hfst11_p : RelTmInf env ctx' (lift d1 k' 0) (.fst (lift t1 k' 0)) (.fst (lift t1 k' 0)) ((pD_k k).fn (a, fstD v)) := by
            rw [← pD_k_idem k a (fstD v)]; exact ihTransTm hra' hfst12_eq (.symm hfst12_eq) hfst12_p hfst21_p
          have hfst22_p : RelTmInf env ctx' (lift d1 k' 0) (.fst (lift t2 k' 0)) (.fst (lift t2 k' 0)) ((pD_k k).fn (a, fstD v)) := by
            rw [← pD_k_idem k a (fstD v)]; exact ihTransTm hra' (.symm hfst12_eq) hfst12_eq hfst21_p hfst12_p
          have hc12 := hrb hExt hwf' _ _ _ hfst12_eq hfst12_p
          have hc21 := hrb hExt hwf' _ _ _ (.symm hfst12_eq) hfst21_p
          have hc11 := hrb hExt hwf' _ _ _ (.refl (defEq_reg hClosed hfst12_eq).1) hfst11_p
          have hc22 := hrb hExt hwf' _ _ _ (.refl (defEq_reg hClosed hfst12_eq).2) hfst22_p
          have hc1_is : IsType env (ctx'.push (lift d1 k' 0)) (lift c1 k' 1) :=
            (liftCongTy_ext_under1 hClosed hExt hwf' hcEq).isType_left
          have hsndEq12 : DefEq env ctx' (subst (lift c1 k' 1) (.fst (lift t1 k' 0))) (.snd (lift t1 k' 0)) (.snd (lift t2 k' 0)) :=
            .congSnd hEq12' (.symm (substValCongTy hClosed hc1_is hfst12_eq))
          have hsndEq23 : DefEq env ctx' (subst (lift c1 k' 1) (.fst (lift t2 k' 0))) (.snd (lift t2 k' 0)) (.snd (lift t3 k' 0)) :=
            .congSnd hEq23' (.symm (substValCongTy hClosed hc1_is hfst23_eq))
          have hsnd23_1 := ihConv hc21 hc12 hc22 hc11 hsndEq23 hsnd23
          have hsnd12_p := relTmInf_mono (pD_k_defl k (b.fn ((pD_k k).fn (a, fstD v))) (sndD v)) hsnd12
          rw [← pD_k_idem k (b.fn ((pD_k k).fn (a, fstD v))) (sndD v)]
          exact ihTransTm hc11 hsndEq12 (.conv hsndEq23 (.symm (substValCongTy hClosed hc1_is hfst12_eq))) hsnd12_p hsnd23_1
        | w =>
          have htvw : tv = wD a b := by rw [htv_eq, htv]; rfl
          rw [htvw] at hTT
          obtain ⟨s1, p1, s2, p2, hr1, hr2, _, hsEq, hpEq, hwPi, hdp, hra, hrb⟩ := relTyInf_w_iff.mp hTT
          have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr2.1
          injection hdet with hs hp; subst hs; subst hp
          cases hv : unfoldD v with
          | fam tx xa xg =>
            cases tx with
            | sup =>
              have hle_sup : Dom.le (supD' xa (xg.fn botD)) v := by
                rw [hv_eq, hv]; exact foldHom.mono ⟨rfl, Dom.le_refl _, fun w => xg.mono (Dom.bot_le w)⟩
              have h12s := relTmInf_mono hle_sup h12
              have h23s := relTmInf_mono hle_sup h23
              apply relTmInf_sup_iff.mpr
              intro k' ctx' hExt hwf' sh pos hred
              have hrw := typedReducesTy_weaken hClosed hExt hwf' hr1
              have hlift : lift (.w s1 p1) k' 0 = .w (lift s1 k' 0) (lift p1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
              rw [hlift] at hrw
              have hdet' := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred.1 hrw.1
              injection hdet' with hsh hpos; subst hsh; subst hpos
              obtain ⟨sh1, pm1, x1, f1, sh2, pm2, x2, f2, hr1', hr2', heX12, heF12, hdp_x1, _, hrx12, hrf12⟩ :=
                relTmInf_sup_iff.mp h12s hExt hwf' _ _ hred
              obtain ⟨sh2', pm2', x2', f2', sh3, pm3, x3, f3, hr2'', hr3', heX23, heF23, _, hdp_x3, hrx23, hrf23⟩ :=
                relTmInf_sup_iff.mp h23s hExt hwf' _ _ hred
              have hdu := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2'.1 hr2''.1
              injection hdu with _ _ hdx hdf; subst hdx; subst hdf
              have hra' := relTyInf_weaken hClosed hExt hwf' hra
              have hwPi_x12 := hwPi hExt hwf' x1 x2 heX12
              refine ⟨sh1, pm1, x1, f1, sh3, pm3, x3, f3, hr1', hr3',
                .trans heX12 heX23, .trans heF12 (.conv heF23 (.symm hwPi_x12)),
                hdp_x1, hdp_x3, ihTransTm hra' heX12 heX23 hrx12 hrx23, ?_⟩
              -- Prove `RelTmInf ... (lamD ...)` for `f1, f3`
              have hrx12_p := relTmInf_mono (pD_k_defl k a xa) hrx12
              have hrx21_p := ihConvSymm hra' hra' hra' hra' heX12 hrx12
              have hrx11_p : RelTmInf env ctx' (lift s1 k' 0) x1 x1 ((pD_k k).fn (a, xa)) := by
                rw [← pD_k_idem k a xa]; exact ihTransTm hra' heX12 (.symm heX12) hrx12_p hrx21_p
              have hrx22_p : RelTmInf env ctx' (lift s1 k' 0) x2 x2 ((pD_k k).fn (a, xa)) := by
                rw [← pD_k_idem k a xa]; exact ihTransTm hra' (.symm heX12) heX12 hrx21_p hrx12_p
              have hp12 := hrb hExt hwf' x1 x2 _ heX12 hrx12_p
              have hp21 := hrb hExt hwf' x2 x1 _ (.symm heX12) hrx21_p
              have hp11 := hrb hExt hwf' x1 x1 _ (.refl (defEq_reg hClosed heX12).1) hrx11_p
              have hp22 := hrb hExt hwf' x2 x2 _ (.refl (defEq_reg hClosed heX12).2) hrx22_p
              have hpEq_x12 : DefEqTy env ctx' (subst (lift p1 k' 1) x1) (subst (lift p1 k' 1) x2) :=
                substValCongTy hClosed (liftCongTy_ext_under1 hClosed hExt hwf' hpEq).isType_left heX12
              apply relTmInf_lam_iff.mpr
              intro k2 ctx2 hExt2 hwf2 d c hred_pi u1 u2 w hu hru
              have hlift_pi1 : lift (.pi (subst (lift p1 k' 1) x1) (lift (.w (lift s1 k' 0) (lift p1 k' 1)) 1 0)) k2 0 =
                  .pi (lift (subst (lift p1 k' 1) x1) k2 0) (lift (lift (.w (lift s1 k' 0) (lift p1 k' 1)) 1 0) k2 1) := by
                cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift]
              have hred_pi' := hred_pi.1; rw [hlift_pi1] at hred_pi'
              have hdet_pi := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred_pi' (.refl _)
              injection hdet_pi with hd hc; subst hd; subst hc
              have hpEq_x12' := liftCongTy_ext hClosed hExt2 hwf2 hpEq_x12
              have hu12_p2 : DefEq env ctx2 (lift (subst (lift p1 k' 1) x2) k2 0) u1 u2 := .conv hu hpEq_x12'
              have hu22_p2 : DefEq env ctx2 (lift (subst (lift p1 k' 1) x2) k2 0) u2 u2 := .refl (defEq_reg hClosed hu12_p2).2
              have hp12' := relTyInf_weaken hClosed hExt2 hwf2 hp12
              have hp21' := relTyInf_weaken hClosed hExt2 hwf2 hp21
              have hp11' := relTyInf_weaken hClosed hExt2 hwf2 hp11
              have hp22' := relTyInf_weaken hClosed hExt2 hwf2 hp22
              have hru12_p1 := relTmInf_mono (pD_k_defl k (b.fn ((pD_k k).fn (a, xa))) w) hru
              have hru12_p2 := ihConv hp12' hp21' hp11' hp22' hu hru
              have hru21_p2 := ihConvSymm hp12' hp21' hp11' hp22' hu hru
              have hru22_p2 : RelTmInf env ctx2 (lift (subst (lift p1 k' 1) x2) k2 0) u2 u2
                  ((pD_k k).fn (b.fn ((pD_k k).fn (a, xa)), w)) := by
                rw [← pD_k_idem k (b.fn ((pD_k k).fn (a, xa))) w]
                exact ihTransTm hp22' (.symm hu12_p2) hu12_p2 hru21_p2 hru12_p2
              have hsub_lift : ∀ e u, subst (lift (lift e 1 0) k2 1) u = lift e k2 0 := fun e u => by
                rw [lift_lift_comm e 1 k2 0 0 (Nat.le_refl 0)]; exact substLift1_uncond (lift e k2 0) u
              have happ12 := relTmInf_appD hwf2 (relTmInf_weaken hClosed hExt2 hwf2 hrf12) hred_pi hu hru12_p1
              have hlift_pi2 : lift (.pi (subst (lift p1 k' 1) x2) (lift (.w (lift s1 k' 0) (lift p1 k' 1)) 1 0)) k2 0 =
                  .pi (lift (subst (lift p1 k' 1) x2) k2 0) (lift (lift (.w (lift s1 k' 0) (lift p1 k' 1)) 1 0) k2 1) := by
                cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift]
              have hred_pi2 : TypedReducesTy env ctx2
                  (lift (.pi (subst (lift p1 k' 1) x2) (lift (.w (lift s1 k' 0) (lift p1 k' 1)) 1 0)) k2 0)
                  (.pi (lift (subst (lift p1 k' 1) x2) k2 0) (lift (lift (.w (lift s1 k' 0) (lift p1 k' 1)) 1 0) k2 1)) := by
                rw [hlift_pi2]; exact ⟨.refl _, by rw [← hlift_pi2]; exact liftCongTy_ext hClosed hExt2 hwf2 hwPi_x12.isType_right⟩
              have happ23 := relTmInf_appD hwf2 (relTmInf_weaken hClosed hExt2 hwf2 hrf23) hred_pi2 hu22_p2 hru22_p2
              rw [hsub_lift _ u1] at happ12 ⊢
              rw [hsub_lift _ u2] at happ23
              have hheF12 : DefEq env ctx2
                  (.pi (lift (subst (lift p1 k' 1) x1) k2 0) (lift (lift (.w (lift s1 k' 0) (lift p1 k' 1)) 1 0) k2 1))
                  (lift f1 k2 0) (lift f2 k2 0) := by
                have h := liftCong_ext hClosed hExt2 hwf2 heF12; rwa [hlift_pi1] at h
              have hheF23 : DefEq env ctx2
                  (.pi (lift (subst (lift p1 k' 1) x2) k2 0) (lift (lift (.w (lift s1 k' 0) (lift p1 k' 1)) 1 0) k2 1))
                  (lift f2 k2 0) (lift f3 k2 0) := by
                have h := liftCong_ext hClosed hExt2 hwf2 heF23; rwa [hlift_pi2] at h
              have happEq12 : DefEq env ctx2 (lift (.w (lift s1 k' 0) (lift p1 k' 1)) k2 0)
                  (.app (lift f1 k2 0) u1) (.app (lift f2 k2 0) u2) := by
                have h := DefEq.congApp hheF12 hu (by
                  rw [hsub_lift _ u2, hsub_lift _ u1]
                  exact liftCongTy_ext hClosed hExt2 hwf2 hred.2.isType_right)
                rwa [hsub_lift _ u1] at h
              have happEq23 : DefEq env ctx2 (lift (.w (lift s1 k' 0) (lift p1 k' 1)) k2 0)
                  (.app (lift f2 k2 0) u2) (.app (lift f3 k2 0) u2) := by
                have h := DefEq.congApp hheF23 hu22_p2 (by
                  rw [hsub_lift _ u2]
                  exact liftCongTy_ext hClosed hExt2 hwf2 hred.2.isType_right)
                rwa [hsub_lift _ u2] at h
              have hW11 : RelTyInf env ctx2 (lift (.w (lift s1 k' 0) (lift p1 k' 1)) k2 0)
                  (lift (.w (lift s1 k' 0) (lift p1 k' 1)) k2 0) (wD a b) := by
                have h := relTyInf_weaken hClosed hExt2 hwf2 (relTyInf_weaken hClosed hExt hwf'
                  (relTyInf_w_iff.mpr ⟨s1, p1, s1, p1, ⟨.refl _, hr1.2.isType_right⟩, ⟨.refl _, hr1.2.isType_right⟩,
                    hr1.2.isType_right, hsEq, hpEq, hwPi, hdp, hra, hrb⟩))
                rwa [hlift] at h
              exact ihTransTm hW11 happEq12 happEq23 happ12 happ23
            | _ => exact relTmInf_bot _ _ _ _ _
          | _ => exact relTmInf_bot _ _ _ _ _
        | wf l =>
          have htvwf : tv = wfD l a b := by rw [htv_eq, htv]; rfl
          rw [htvwf] at hTT
          obtain ⟨s1, n1, s2, n2, hl, hr1, hr2, hsEq, hnEq, hra, hrb⟩ := relTyInf_wf_iff.mp hTT
          have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr2.1
          injection hdet with _ hs hn; subst hs; subst hn
          have hWf11 : DefEq env ctx (.sort l) (.wf l s1 n1) (.wf l s1 n1) :=
            .congWf hl hsEq hnEq (defEq_reg hClosed hnEq).1
          cases hv : unfoldD v with
          | tri tx xd xa xcs =>
            cases tx with
            | supf =>
              have hle_supf : Dom.le (supfD xa xcs) v := by
                rw [hv_eq, hv]; exact foldHom.mono ⟨rfl, Dom.bot_le xd, Dom.le_refl _, Dom.le_refl _⟩
              have h12s := relTmInf_mono hle_supf h12
              have h23s := relTmInf_mono hle_supf h23
              apply relTmInf_supf_iff.mpr
              intro k' ctx' hExt hwf' l' sh ar hred
              have hrw := typedReducesTy_weaken hClosed hExt hwf' hr1
              have hlift : lift (.wf l s1 n1) k' 0 = .wf l (lift s1 k' 0) (lift n1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
              rw [hlift] at hrw
              have hdet' := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred.1 hrw.1
              injection hdet' with hl' hsh har; rcases hl'.symm with rfl; subst hsh; subst har
              obtain ⟨sh1, ar1, x1, cs1, sh2, ar2, x2, cs2, hr1', hr2', heX12, heCs12, hsh1, har1, _, _, hrn1, _, hrx12, hrcs12⟩ :=
                relTmInf_supf_iff.mp h12s hExt hwf' _ _ _ hred
              obtain ⟨sh2', ar2', x2', cs2', sh3, ar3, x3, cs3, hr2'', hr3', heX23, heCs23, _, _, hsh3, har3, _, hrn3, hrx23, hrcs23⟩ :=
                relTmInf_supf_iff.mp h23s hExt hwf' _ _ _ hred
              have hdu := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2'.1 hr2''.1
              injection hdu with _ _ _ hdx hdc; subst hdx; subst hdc
              have hra' := relTyInf_weaken hClosed hExt hwf' hra
              have hnEq' : DefEq env (ctx'.push (lift s1 k' 0)) .nat (lift n1 k' 1) (lift n1 k' 1) := by
                simpa [lift] using liftCong_ext_under1 hClosed hExt hwf' hnEq
              have hn_x12 : DefEq env ctx' .nat (subst (lift n1 k' 1) x1) (subst (lift n1 k' 1) x2) := by
                simpa [subst, substAt] using substValCong hClosed (defEq_reg hClosed hnEq').1
                  (.ofSort (.refl (.nat (hasType_ctxWF (defEq_reg hClosed hnEq').1)))) heX12
              have hWf11' : DefEq env ctx' (.sort l) (.wf l (lift s1 k' 0) (lift n1 k' 1)) (.wf l (lift s1 k' 0) (lift n1 k' 1)) := by
                have h := liftCong_ext hClosed hExt hwf' hWf11; rw [hlift] at h; simpa [lift] using h
              have hvec_x12 : DefEq env ctx' (.sort l)
                  (mkVec l (.wf l (lift s1 k' 0) (lift n1 k' 1)) (subst (lift n1 k' 1) x1))
                  (mkVec l (.wf l (lift s1 k' 0) (lift n1 k' 1)) (subst (lift n1 k' 1) x2)) :=
                defEq_mkVec_uncond hClosed hl hWf11' hn_x12
              refine ⟨sh1, ar1, x1, cs1, sh3, ar3, x3, cs3, hr1', hr3',
                .trans heX12 heX23, .trans heCs12 (.conv heCs23 (.symm (.ofSort hvec_x12))),
                hsh1, har1, hsh3, har3,
                relTmInf_mono (vecLenDHom.mono (pD_k_defl k _ xcs)) hrn1,
                relTmInf_mono (vecLenDHom.mono (pD_k_defl k _ xcs)) hrn3,
                ihTransTm hra' heX12 heX23 hrx12 hrx23, ?_⟩
              have hrx12_p := relTmInf_mono (pD_k_defl k a xa) hrx12
              have hrx21_p := ihConvSymm hra' hra' hra' hra' heX12 hrx12
              have hrx11_p : RelTmInf env ctx' (lift s1 k' 0) x1 x1 ((pD_k k).fn (a, xa)) := by
                rw [← pD_k_idem k a xa]; exact ihTransTm hra' heX12 (.symm heX12) hrx12_p hrx21_p
              have hrx22_p : RelTmInf env ctx' (lift s1 k' 0) x2 x2 ((pD_k k).fn (a, xa)) := by
                rw [← pD_k_idem k a xa]; exact ihTransTm hra' (.symm heX12) heX12 hrx21_p hrx12_p
              have hWfR11 : RelTyInf env ctx' (.wf l (lift s1 k' 0) (lift n1 k' 1)) (.wf l (lift s1 k' 0) (lift n1 k' 1)) (wfD l a b) := by
                have h := relTyInf_weaken hClosed hExt hwf' (relTyInf_wf_iff.mpr ⟨s1, n1, s1, n1, hl,
                  ⟨.refl _, hr1.2.isType_right⟩, ⟨.refl _, hr1.2.isType_right⟩, hsEq, hnEq, hra, hrb⟩)
                rwa [hlift] at h
              have hVec12 := relTyInf_mkVec hClosed hl hWf11' hn_x12 hWfR11 (hrb hExt hwf' x1 x2 _ heX12 hrx12_p)
              have hVec21 := relTyInf_mkVec hClosed hl hWf11' (.symm hn_x12) hWfR11 (hrb hExt hwf' x2 x1 _ (.symm heX12) hrx21_p)
              have hVec11 := relTyInf_mkVec hClosed hl hWf11' (.refl (defEq_reg hClosed hn_x12).1) hWfR11 (hrb hExt hwf' x1 x1 _ (.refl (defEq_reg hClosed heX12).1) hrx11_p)
              have hVec22 := relTyInf_mkVec hClosed hl hWf11' (.refl (defEq_reg hClosed hn_x12).2) hWfR11 (hrb hExt hwf' x2 x2 _ (.refl (defEq_reg hClosed heX12).2) hrx22_p)
              have hrcs23_1 := ihConv hVec21 hVec12 hVec22 hVec11 heCs23 hrcs23
              have hrcs12_p := relTmInf_mono (pD_k_defl k (vecD l (wfD l a b) (b.fn ((pD_k k).fn (a, xa)))) xcs) hrcs12
              rw [← pD_k_idem k (vecD l (wfD l a b) (b.fn ((pD_k k).fn (a, xa)))) xcs]
              exact ihTransTm hVec11 heCs12 (.conv heCs23 (.symm (.ofSort hvec_x12))) hrcs12_p hrcs23_1
            | _ => exact relTmInf_bot _ _ _ _ _
          | _ => exact relTmInf_bot _ _ _ _ _
        | sup => exact relTmInf_bot _ _ _ _ _
      | _ => exact relTmInf_bot _ _ _ _ _

private theorem relInf_conv_symm_trans_k {env : Env} (hClosed : EnvClosed env) :
    ∀ k, RelInvAt env k
  | 0 =>
    ⟨fun _ _ _ _ _ _ => relTmInf_bot _ _ _ _ _,
     fun _ _ _ _ _ _ => relTmInf_bot _ _ _ _ _,
     fun _ => relTyInf_bot _ _ _ _,
     fun _ _ => relTyInf_bot _ _ _ _,
     fun _ _ _ _ _ => relTmInf_bot _ _ _ _ _⟩
  | k + 1 =>
    let ih := relInf_conv_symm_trans_k hClosed k
    ⟨relInv_conv_step hClosed ih,
     relInv_convSymm_step hClosed ih,
     relInv_symmTy_step hClosed ih,
     relInv_transTy_step hClosed ih,
     relInv_transTm_step hClosed ih⟩

-- ---- Full-`D` corollaries of `relInf_conv_symm_trans_k` ----

theorem relTyInf_symm {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {A B : Expr} {v : D}
    (hp : pTy v = v) (h : RelTyInf env ctx A B v) : RelTyInf env ctx B A v := by
  rw [← hp]
  exact relTyInf_sup (fun k => (pD_k k).fn (sortD 0, v)) (fun k => pD_k_mono_k k (sortD 0, v))
    (fun k => (relInf_conv_symm_trans_k hClosed k).2.2.1 h)

theorem relTyInf_trans {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {A B C : Expr} {v : D}
    (hp : pTy v = v) (h1 : RelTyInf env ctx A B v) (h2 : RelTyInf env ctx B C v) :
    RelTyInf env ctx A C v := by
  rw [← hp]
  exact relTyInf_sup (fun k => (pD_k k).fn (sortD 0, v)) (fun k => pD_k_mono_k k (sortD 0, v))
    (fun k => (relInf_conv_symm_trans_k hClosed k).2.2.2.1 h1 h2)

theorem relTyInf_left_refl {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {A B : Expr} {v : D}
    (hp : pTy v = v) (h : RelTyInf env ctx A B v) : RelTyInf env ctx A A v :=
  relTyInf_trans hClosed hp h (relTyInf_symm hClosed hp h)

theorem relTyInf_right_refl {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {A B : Expr} {v : D}
    (hp : pTy v = v) (h : RelTyInf env ctx A B v) : RelTyInf env ctx B B v :=
  relTyInf_trans hClosed hp (relTyInf_symm hClosed hp h) h

theorem relTmInf_conv {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {T1 T2 t1 t2 : Expr} {tv v : D}
    (hpT : pTy tv = tv) (hpV : pD tv v = v)
    (hT : RelTyInf env ctx T1 T2 tv) (hEq : DefEq env ctx T1 t1 t2)
    (ht : RelTmInf env ctx T1 t1 t2 v) : RelTmInf env ctx T2 t1 t2 v := by
  have hT21 := relTyInf_symm hClosed hpT hT
  have hT11 := relTyInf_left_refl hClosed hpT hT
  have hT22 := relTyInf_right_refl hClosed hpT hT
  rw [← hpV]
  exact relTmInf_sup (fun k => (pD_k k).fn (tv, v)) (fun k => pD_k_mono_k k (tv, v))
    (fun k => (relInf_conv_symm_trans_k hClosed k).1 hT hT21 hT11 hT22 hEq ht)

theorem relTmInf_conv_symm {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {T1 T2 t1 t2 : Expr} {tv v : D}
    (hpT : pTy tv = tv) (hpV : pD tv v = v)
    (hT : RelTyInf env ctx T1 T2 tv) (hEq : DefEq env ctx T1 t1 t2)
    (ht : RelTmInf env ctx T1 t1 t2 v) : RelTmInf env ctx T2 t2 t1 v := by
  have hT21 := relTyInf_symm hClosed hpT hT
  have hT11 := relTyInf_left_refl hClosed hpT hT
  have hT22 := relTyInf_right_refl hClosed hpT hT
  rw [← hpV]
  exact relTmInf_sup (fun k => (pD_k k).fn (tv, v)) (fun k => pD_k_mono_k k (tv, v))
    (fun k => (relInf_conv_symm_trans_k hClosed k).2.1 hT hT21 hT11 hT22 hEq ht)

theorem relTmInf_symm {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {T t1 t2 : Expr} {tv v : D}
    (hpT : pTy tv = tv) (hpV : pD tv v = v)
    (hT : RelTyInf env ctx T T tv) (hEq : DefEq env ctx T t1 t2)
    (ht : RelTmInf env ctx T t1 t2 v) : RelTmInf env ctx T t2 t1 v :=
  relTmInf_conv_symm hClosed hpT hpV hT hEq ht

theorem relTmInf_trans {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {T t1 t2 t3 : Expr} {tv v : D}
    (hpV : pD tv v = v)
    (hT : RelTyInf env ctx T T tv)
    (hEq12 : DefEq env ctx T t1 t2) (hEq23 : DefEq env ctx T t2 t3)
    (h12 : RelTmInf env ctx T t1 t2 v) (h23 : RelTmInf env ctx T t2 t3 v) :
    RelTmInf env ctx T t1 t3 v := by
  rw [← hpV]
  exact relTmInf_sup (fun k => (pD_k k).fn (tv, v)) (fun k => pD_k_mono_k k (tv, v))
    (fun k => (relInf_conv_symm_trans_k hClosed k).2.2.2.2 hT hEq12 hEq23 h12 h23)

-- ---- Term head-expansion (`relTmInf_reduces_left` and `relTmInf_reduces_right`) ----

private theorem relTmInf_reduces_left_k {env : Env} (hClosed : EnvClosed env) :
    ∀ k {ctx T t0 t1 t2} {tv v : D},
      RelTyInf env ctx T T tv →
      Reduces env t0 t1 →
      DefEq env ctx T t0 t1 →
      DefEq env ctx T t1 t2 →
      RelTmInf env ctx T t1 t2 v →
      RelTmInf env ctx T t0 t2 ((pD_k k).fn (tv, v))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => relTmInf_bot _ _ _ _ _
  | k + 1, ctx, T, t0, t1, t2, tv, v, hTT, hr01, hEq01, hEq12, h12 => by
    have htv_eq : tv = foldD (unfoldD tv) := (foldD_unfoldD tv).symm
    have hv_eq : v = foldD (unfoldD v) := (foldD_unfoldD v).symm
    simp only [pD_k, pDStep]
    cases htv : unfoldD tv with
    | atom t =>
      cases t with
      | sort l =>
        have htvs : tv = sortD l := by rw [htv_eq, htv]; rfl
        rw [htvs] at hTT
        have hrT := (relTyInf_sort_iff.mp hTT).1
        by_cases hs : IsTypeShape (unfoldD v)
        · have hty : RelTyInf env ctx t1 t2 v := (relTmInf_iff_relTyInf_of_isTypeShape hs).mp h12
          have hty0 : RelTyInf env ctx t0 t2 v :=
            relTyInf_reduces_left hr01 (.ofSort (.conv hEq01 hrT.2)) hty
          exact (relTmInf_iff_relTyInf_of_isTypeShape (isTypeShape_pTyStep (pD_k k) v)).mpr
            (relTyInf_mono (by have h := pD_k_defl (k + 1) (sortD 0) v; simp only [pD_k, pDStep, sortD, unfold_fold] at h; exact h) hty0)
        · rw [pTyStep_eq_bot_of_not_isTypeShape (pD_k k) hs]; exact relTmInf_bot _ _ _ _ _
      | nat =>
        have htvn : tv = natD := by rw [htv_eq, htv]; rfl
        rw [htvn] at hTT
        have hrT := (relTyInf_nat_iff.mp hTT).1
        have hEq01_nat : DefEq env ctx .nat t0 t1 := .conv hEq01 hrT.2
        simp only [pNatStep, elimNatStep, tag1Hom, ContHom.comp, ContHom.pair, ContHom.const, ContHom.id, ContHom.fst, ContHom.snd]
        cases hv : unfoldD v with
        | atom tv' =>
          cases tv' with
          | zero =>
            have hvv : v = zeroD := by rw [hv_eq, hv]; rfl
            rw [hvv] at h12; have ⟨hz1, hz2⟩ := relTmInf_zero_iff.mp h12
            exact relTmInf_zero_iff.mpr ⟨typedReducesToZero_reduces hr01 hEq01_nat hz1, hz2⟩
          | _ => exact relTmInf_bot _ _ _ _ _
        | tag1 tv' m =>
          cases tv' with
          | succ =>
            have hvv : v = succD m := by rw [hv_eq, hv]; rfl
            rw [hvv] at h12
            obtain ⟨k1, k2, hr1, hr2, hkEq, hrm⟩ := relTmInf_succ_iff.mp h12
            exact relTmInf_succ_iff.mpr ⟨k1, k2, typedReducesToSucc_reduces hr01 hEq01_nat hr1, hr2, hkEq,
              relTmInf_mono (pD_k_defl k natD m) hrm⟩
          | _ => exact relTmInf_bot _ _ _ _ _
        | _ => exact relTmInf_bot _ _ _ _ _
      | _ => exact relTmInf_bot _ _ _ _ _
    | sum a b =>
      have htvs : tv = sumD a b := by rw [htv_eq, htv]; rfl
      rw [htvs] at hTT
      obtain ⟨a1, b1, a2, b2, hr1, hr2, _, _, _, _, _⟩ := relTyInf_sum_iff.mp hTT
      simp only [pSumStep, caseHom, tag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd]
      cases hv : unfoldD v with
      | tag1 tv' x =>
        cases tv' with
        | inl =>
          have hvv : v = inlD x := by rw [hv_eq, hv]; rfl
          rw [hvv] at h12
          apply relTmInf_inl_iff.mpr
          intro k' ctx' hExt hwf' lTy rTy hred
          obtain ⟨x1a, x1b, u1, x2a, x2b, u2, hru1, hru2, heU, hru⟩ := relTmInf_inl_iff.mp h12 hExt hwf' lTy rTy hred
          have hEq01' : DefEq env ctx' (.sum lTy rTy) (lift t0 k' 0) (lift t1 k' 0) :=
            .conv (liftCong_ext hClosed hExt hwf' hEq01) hred.2
          exact ⟨x1a, x1b, u1, x2a, x2b, u2,
            typedReduces_reduces (reduces_lift hClosed k' 0 hr01) hEq01' hru1, hru2, heU,
            relTmInf_mono (pD_k_defl k a x) hru⟩
        | inr =>
          have hvv : v = inrD x := by rw [hv_eq, hv]; rfl
          rw [hvv] at h12
          apply relTmInf_inr_iff.mpr
          intro k' ctx' hExt hwf' lTy rTy hred
          obtain ⟨x1a, x1b, u1, x2a, x2b, u2, hru1, hru2, heU, hru⟩ := relTmInf_inr_iff.mp h12 hExt hwf' lTy rTy hred
          have hEq01' : DefEq env ctx' (.sum lTy rTy) (lift t0 k' 0) (lift t1 k' 0) :=
            .conv (liftCong_ext hClosed hExt hwf' hEq01) hred.2
          exact ⟨x1a, x1b, u1, x2a, x2b, u2,
            typedReduces_reduces (reduces_lift hClosed k' 0 hr01) hEq01' hru1, hru2, heU,
            relTmInf_mono (pD_k_defl k b x) hru⟩
        | _ => exact relTmInf_bot _ _ _ _ _
      | _ => exact relTmInf_bot _ _ _ _ _
    | tri t a x y =>
      cases t with
      | id =>
        simp only [pIdStep, matchTag1Hom, tag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, meetDHom]
        cases hv : unfoldD v with
        | tag1 tv' z =>
          cases tv' with
          | refl =>
            have hvv : v = reflD z := by rw [hv_eq, hv]; rfl
            rw [hvv] at h12
            apply relTmInf_refl_iff.mpr
            intro k' ctx' hExt hwf' aTy lTy rTy hred
            obtain ⟨t1', u1, t2', u2, hru1, hru2, heU, heLx, heRy, hru, hrl, hrr⟩ := relTmInf_refl_iff.mp h12 hExt hwf' aTy lTy rTy hred
            have hEq01' : DefEq env ctx' (.id aTy lTy rTy) (lift t0 k' 0) (lift t1 k' 0) :=
              .conv (liftCong_ext hClosed hExt hwf' hEq01) hred.2
            have hle_z : Dom.le ((pD_k k).fn (a, meetD z (meetD x y))) z :=
              Dom.le_trans (pD_k_defl k a (meetD z (meetD x y))) (meetD_le_left z (meetD x y))
            exact ⟨t1', u1, t2', u2,
              typedReduces_reduces (reduces_lift hClosed k' 0 hr01) hEq01' hru1, hru2, heU, heLx, heRy,
              relTmInf_mono hle_z hru, relTmInf_mono hle_z hrl, relTmInf_mono hle_z hrr⟩
          | _ => exact relTmInf_bot _ _ _ _ _
        | _ => exact relTmInf_bot _ _ _ _ _
      | supf => exact relTmInf_bot _ _ _ _ _
    | fam t a b =>
      cases t with
      | pi =>
        have htvp : tv = piD a b := by rw [htv_eq, htv]; rfl
        rw [htvp] at hTT
        obtain ⟨d1, c1, d2, c2, hr1, hr2, _, _, hcEq, hra, hrb⟩ := relTyInf_pi_iff.mp hTT
        have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr2.1
        injection hdet with hd hc; subst hd; subst hc
        apply relTmInf_lam_iff.mpr
        intro k' ctx' hExt hwf' d c hred u1 u2 w hu hru
        have hrw := typedReducesTy_weaken hClosed hExt hwf' hr1
        have hlift : lift (.pi d1 c1) k' 0 = .pi (lift d1 k' 0) (lift c1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
        rw [hlift] at hrw
        have hdet' := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred.1 hrw.1
        injection hdet' with hd' hc'; subst hd'; subst hc'
        have hra' := relTyInf_weaken hClosed hExt hwf' hra
        have hru12 := relTmInf_mono (pD_k_defl k a w) hru
        have hru21 := (relInf_conv_symm_trans_k hClosed k).2.1 hra' hra' hra' hra' hu hru
        have hru11 : RelTmInf env ctx' (lift d1 k' 0) u1 u1 ((pD_k k).fn (a, w)) := by
          rw [← pD_k_idem k a w]
          exact (relInf_conv_symm_trans_k hClosed k).2.2.2.2 hra' hu (.symm hu) hru12 hru21
        have hc11 := hrb hExt hwf' u1 u1 _ (.refl (defEq_reg hClosed hu).1) hru11
        have happ12 := relTmInf_appD hwf' (relTmInf_weaken hClosed hExt hwf' h12) hred hu hru12
        have hEq01' : DefEq env ctx' (.pi (lift d1 k' 0) (lift c1 k' 1)) (lift t0 k' 0) (lift t1 k' 0) :=
          .conv (liftCong_ext hClosed hExt hwf' hEq01) hred.2
        have hEq12' : DefEq env ctx' (.pi (lift d1 k' 0) (lift c1 k' 1)) (lift t1 k' 0) (lift t2 k' 0) :=
          .conv (liftCong_ext hClosed hExt hwf' hEq12) hred.2
        have hc1_is : IsType env (ctx'.push (lift d1 k' 0)) (lift c1 k' 1) :=
          (liftCongTy_ext_under1 hClosed hExt hwf' hcEq).isType_left
        have happEq01 : DefEq env ctx' (subst (lift c1 k' 1) u1) (.app (lift t0 k' 0) u1) (.app (lift t1 k' 0) u1) :=
          .congApp hEq01' (.refl (defEq_reg hClosed hu).1) (subst_defEqTy hClosed hc1_is (defEq_reg hClosed hu).1)
        have happEq12 : DefEq env ctx' (subst (lift c1 k' 1) u1) (.app (lift t1 k' 0) u1) (.app (lift t2 k' 0) u2) :=
          .congApp hEq12' hu (.symm (substValCongTy hClosed hc1_is hu))
        exact relTmInf_reduces_left_k hClosed k hc11 (Reduces.congApp (reduces_lift hClosed k' 0 hr01))
          happEq01 happEq12 happ12
      | sigma =>
        have htvs : tv = sigmaD a b := by rw [htv_eq, htv]; rfl
        rw [htvs] at hTT
        obtain ⟨d1, c1, d2, c2, hr1, hr2, _, _, hcEq, hra, hrb⟩ := relTyInf_sigma_iff.mp hTT
        have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr2.1
        injection hdet with hd hc; subst hd; subst hc
        apply relTmInf_pair_iff.mpr
        intro k' ctx' hExt hwf' d c hred
        have hrw := typedReducesTy_weaken hClosed hExt hwf' hr1
        have hlift : lift (.sigma d1 c1) k' 0 = .sigma (lift d1 k' 0) (lift c1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
        rw [hlift] at hrw
        have hdet' := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred.1 hrw.1
        injection hdet' with hd' hc'; subst hd'; subst hc'
        have hra' := relTyInf_weaken hClosed hExt hwf' hra
        have hEq01' : DefEq env ctx' (.sigma (lift d1 k' 0) (lift c1 k' 1)) (lift t0 k' 0) (lift t1 k' 0) :=
          .conv (liftCong_ext hClosed hExt hwf' hEq01) hred.2
        have hEq12' : DefEq env ctx' (.sigma (lift d1 k' 0) (lift c1 k' 1)) (lift t1 k' 0) (lift t2 k' 0) :=
          .conv (liftCong_ext hClosed hExt hwf' hEq12) hred.2
        have hfst01_eq : DefEq env ctx' (lift d1 k' 0) (.fst (lift t0 k' 0)) (.fst (lift t1 k' 0)) := .congFst hEq01'
        have hfst12_eq : DefEq env ctx' (lift d1 k' 0) (.fst (lift t1 k' 0)) (.fst (lift t2 k' 0)) := .congFst hEq12'
        have hfst12 := relTmInf_fstD hwf' (relTmInf_weaken hClosed hExt hwf' h12) hred
        have hsnd12 := relTmInf_sndD hwf' (relTmInf_weaken hClosed hExt hwf' h12) hred
        have hfst02 := relTmInf_reduces_left_k hClosed k hra' (Reduces.congFst (reduces_lift hClosed k' 0 hr01))
          hfst01_eq hfst12_eq hfst12
        refine ⟨hfst02, ?_⟩
        -- Convert `hsnd12` from `subst c1 (.fst t1)` to `subst c1 (.fst t0)`, then head-expand `.snd t0 ↠ .snd t1`
        have hfst12_p := relTmInf_mono (pD_k_defl k a (fstD v)) hfst12
        have hfst21_p := (relInf_conv_symm_trans_k hClosed k).2.1 hra' hra' hra' hra' hfst12_eq hfst12
        have hfst11_p : RelTmInf env ctx' (lift d1 k' 0) (.fst (lift t1 k' 0)) (.fst (lift t1 k' 0)) ((pD_k k).fn (a, fstD v)) := by
          rw [← pD_k_idem k a (fstD v)]
          exact (relInf_conv_symm_trans_k hClosed k).2.2.2.2 hra' hfst12_eq (.symm hfst12_eq) hfst12_p hfst21_p
        have hfst01_p : RelTmInf env ctx' (lift d1 k' 0) (.fst (lift t0 k' 0)) (.fst (lift t1 k' 0)) ((pD_k k).fn (a, fstD v)) := by
          rw [← pD_k_idem k a (fstD v)]
          exact relTmInf_reduces_left_k hClosed k hra' (Reduces.congFst (reduces_lift hClosed k' 0 hr01))
            hfst01_eq (.refl (defEq_reg hClosed hfst01_eq).2) hfst11_p
        have hfst10_p : RelTmInf env ctx' (lift d1 k' 0) (.fst (lift t1 k' 0)) (.fst (lift t0 k' 0)) ((pD_k k).fn (a, fstD v)) := by
          rw [← pD_k_idem k a (fstD v)]
          exact (relInf_conv_symm_trans_k hClosed k).2.1 hra' hra' hra' hra' hfst01_eq hfst01_p
        have hfst00_p : RelTmInf env ctx' (lift d1 k' 0) (.fst (lift t0 k' 0)) (.fst (lift t0 k' 0)) ((pD_k k).fn (a, fstD v)) := by
          rw [← pD_k_idem k a (fstD v)]
          exact (relInf_conv_symm_trans_k hClosed k).2.2.2.2 hra' hfst01_eq (.symm hfst01_eq) hfst01_p hfst10_p
        have hc01 := hrb hExt hwf' _ _ _ hfst01_eq hfst01_p
        have hc10 := hrb hExt hwf' _ _ _ (.symm hfst01_eq) hfst10_p
        have hc00 := hrb hExt hwf' _ _ _ (.refl (defEq_reg hClosed hfst01_eq).1) hfst00_p
        have hc11 := hrb hExt hwf' _ _ _ (.refl (defEq_reg hClosed hfst01_eq).2) hfst11_p
        have hc1_is : IsType env (ctx'.push (lift d1 k' 0)) (lift c1 k' 1) :=
          (liftCongTy_ext_under1 hClosed hExt hwf' hcEq).isType_left
        have hsndEq12 : DefEq env ctx' (subst (lift c1 k' 1) (.fst (lift t1 k' 0))) (.snd (lift t1 k' 0)) (.snd (lift t2 k' 0)) :=
          .congSnd hEq12' (.symm (substValCongTy hClosed hc1_is hfst12_eq))
        have hsnd12_0 := (relInf_conv_symm_trans_k hClosed k).1 hc10 hc01 hc11 hc00 hsndEq12 hsnd12
        have hsndEq01 : DefEq env ctx' (subst (lift c1 k' 1) (.fst (lift t0 k' 0))) (.snd (lift t0 k' 0)) (.snd (lift t1 k' 0)) :=
          .congSnd hEq01' (.symm (substValCongTy hClosed hc1_is hfst01_eq))
        rw [← pD_k_idem k (b.fn ((pD_k k).fn (a, fstD v))) (sndD v)]
        exact relTmInf_reduces_left_k hClosed k hc00 (Reduces.congSnd (reduces_lift hClosed k' 0 hr01))
          hsndEq01 (.conv hsndEq12 (.symm (substValCongTy hClosed hc1_is hfst01_eq))) hsnd12_0
      | w =>
        cases hv : unfoldD v with
        | fam tx xa xg =>
          cases tx with
          | sup =>
            have hle_sup : Dom.le (supD' xa (xg.fn botD)) v := by
              rw [hv_eq, hv]; exact foldHom.mono ⟨rfl, Dom.le_refl _, fun w => xg.mono (Dom.bot_le w)⟩
            have h12s := relTmInf_mono hle_sup h12
            apply relTmInf_sup_iff.mpr
            intro k' ctx' hExt hwf' sh pos hred
            obtain ⟨sh1, pm1, x1, f1, sh2, pm2, x2, f2, hrx1, hrx2, heX, heF, hdp1, hdp2, hrx, hrf⟩ :=
              relTmInf_sup_iff.mp h12s hExt hwf' sh pos hred
            have hEq01' : DefEq env ctx' (.w sh pos) (lift t0 k' 0) (lift t1 k' 0) :=
              .conv (liftCong_ext hClosed hExt hwf' hEq01) hred.2
            refine ⟨sh1, pm1, x1, f1, sh2, pm2, x2, f2,
              typedReduces_reduces (reduces_lift hClosed k' 0 hr01) hEq01' hrx1, hrx2, heX, heF, hdp1, hdp2,
              relTmInf_mono (pD_k_defl k a xa) hrx, ?_⟩
            have hle_lam : Dom.le
                (lamD ((pD_k k).comp ((ContHom.const Dom (wD a b)).pair
                  ((appDHom.curryLeft (xg.fn botD)).comp ((pD_k k).curryLeft (b.fn ((pD_k k).fn (a, xa))))))))
                (xg.fn botD) :=
              lamD_le_of_appD_le _ (xg.fn botD) fun w =>
                Dom.le_trans (pD_k_defl k (wD a b) _)
                  (appDHom.mono (show (PairCPO Dom Dom).le (xg.fn botD, (pD_k k).fn (b.fn ((pD_k k).fn (a, xa)), w)) (xg.fn botD, w) from
                    ⟨Dom.le_refl _, pD_k_defl k _ w⟩))
            exact relTmInf_mono hle_lam hrf
          | _ => exact relTmInf_bot _ _ _ _ _
        | _ => exact relTmInf_bot _ _ _ _ _
      | wf l =>
        cases hv : unfoldD v with
        | tri tx xd xa xcs =>
          cases tx with
          | supf =>
            have hle_supf : Dom.le (supfD xa xcs) v := by
              rw [hv_eq, hv]; exact foldHom.mono ⟨rfl, Dom.bot_le xd, Dom.le_refl _, Dom.le_refl _⟩
            have h12s := relTmInf_mono hle_supf h12
            apply relTmInf_supf_iff.mpr
            intro k' ctx' hExt hwf' l' sh ar hred
            obtain ⟨sh1, ar1, x1, cs1, sh2, ar2, x2, cs2, hrx1, hrx2, heX, heCs, hsh1, har1, hsh2, har2, hrn1, hrn2, hrx, hrcs⟩ :=
              relTmInf_supf_iff.mp h12s hExt hwf' l' sh ar hred
            have hEq01' : DefEq env ctx' (.wf l' sh ar) (lift t0 k' 0) (lift t1 k' 0) :=
              .conv (liftCong_ext hClosed hExt hwf' hEq01) hred.2
            exact ⟨sh1, ar1, x1, cs1, sh2, ar2, x2, cs2,
              typedReduces_reduces (reduces_lift hClosed k' 0 hr01) hEq01' hrx1, hrx2, heX, heCs,
              hsh1, har1, hsh2, har2,
              relTmInf_mono (vecLenDHom.mono (pD_k_defl k _ xcs)) hrn1,
              relTmInf_mono (vecLenDHom.mono (pD_k_defl k _ xcs)) hrn2,
              relTmInf_mono (pD_k_defl k a xa) hrx,
              relTmInf_mono (pD_k_defl k _ xcs) hrcs⟩
          | _ => exact relTmInf_bot _ _ _ _ _
        | _ => exact relTmInf_bot _ _ _ _ _
      | sup => exact relTmInf_bot _ _ _ _ _
    | _ => exact relTmInf_bot _ _ _ _ _

theorem relTmInf_reduces_left {env : Env} (hClosed : EnvClosed env) {ctx : Ctx}
    {T t0 t1 t2 : Expr} {tv v : D}
    (hpV : pD tv v = v)
    (hTT : RelTyInf env ctx T T tv)
    (hr01 : Reduces env t0 t1)
    (hEq01 : DefEq env ctx T t0 t1)
    (hEq12 : DefEq env ctx T t1 t2)
    (h12 : RelTmInf env ctx T t1 t2 v) :
    RelTmInf env ctx T t0 t2 v := by
  rw [← hpV]
  exact relTmInf_sup (fun k => (pD_k k).fn (tv, v)) (fun k => pD_k_mono_k k (tv, v))
    (fun k => relTmInf_reduces_left_k hClosed k hTT hr01 hEq01 hEq12 h12)

theorem relTmInf_reduces_right {env : Env} (hClosed : EnvClosed env) {ctx : Ctx}
    {T t1 t0 t2 : Expr} {tv v : D}
    (hpT : pTy tv = tv) (hpV : pD tv v = v)
    (hTT : RelTyInf env ctx T T tv)
    (hr02 : Reduces env t0 t2)
    (hEq02 : DefEq env ctx T t0 t2)
    (hEq12 : DefEq env ctx T t1 t2)
    (h12 : RelTmInf env ctx T t1 t2 v) :
    RelTmInf env ctx T t1 t0 v := by
  have h21 := relTmInf_symm hClosed hpT hpV hTT hEq12 h12
  have h01 := relTmInf_reduces_left hClosed hpV hTT hr02 hEq02 (.symm hEq12) h21
  exact relTmInf_symm hClosed hpT hpV hTT (.trans hEq02 (.symm hEq12)) h01

-- ---- Unconditional `defEq_mkFin`, `relTyInf_mkFin`, `defEq_mkNth`, and `relTmInf_mkNth` ----

theorem defEq_mkFin_uncond {env : Env} (hClosed : EnvClosed env) {ctx : Ctx}
    {n1 n2 : Expr} (hn : DefEq env ctx .nat n1 n2) :
    DefEq env ctx (.sort 0) (mkFin n1) (mkFin n2) := by
  have ⟨hn1, hn2⟩ := defEq_reg hClosed hn
  have hwf0 := hasType_ctxWF hn1
  have hwf1 : CtxWF env (ctx.push .nat) := .cons hwf0 (.nat hwf0)
  have hm : HasType env (ctx.push .nat) (.sort 0) (.sort (0 + 1)) := .sort hwf1 (by decide)
  have hwf2 : CtxWF env ((ctx.push .nat).push (.sort 0)) := .cons hwf1 hm
  have hv0 : HasType env ((ctx.push .nat).push (.sort 0)) (.var 0) (.sort 0) :=
    .var hwf2 (by rw [ctx_lookup_push_zero]; rfl)
  have hst : HasType env ((ctx.push .nat).push (.sort 0)) (.sum (.unit 0) (.var 0))
      (subst (lift (.sort 0) 2 1) (.succ (.var 1))) := by
    have hmax : max (0 : Level) 0 = 0 := rfl
    simpa [subst, substAt, lift, hmax] using HasType.sum (.unit hwf2 (l := 0)) hv0
  have h1 := DefEq.congElimNat hn (.refl hm) (.refl (.empty hwf0 (l := 0))) (.refl hst)
    (hasType_mkFin hn2)
  simpa [mkFin, subst, substAt] using h1

theorem relTyInf_mkFin {env : Env} (hClosed : EnvClosed env) {ctx : Ctx}
    {n1 n2 : Expr} {vn : D}
    (hnEq : DefEq env ctx .nat n1 n2)
    (hRn : RelTmInf env ctx .nat n1 n2 vn) :
    RelTyInf env ctx (mkFin n1) (mkFin n2) (finD vn) := by
  have hwf0 := hasType_ctxWF (defEq_reg hClosed hnEq).1
  have hwf1 : CtxWF env (ctx.push .nat) := .cons hwf0 (.nat hwf0)
  have hm : HasType env (ctx.push .nat) (.sort 0) (.sort (0 + 1)) := .sort hwf1 (by decide)
  have hwf2 : CtxWF env ((ctx.push .nat).push (.sort 0)) := .cons hwf1 hm
  have hv0 : HasType env ((ctx.push .nat).push (.sort 0)) (.var 0) (.sort 0) :=
    .var hwf2 (by rw [ctx_lookup_push_zero]; rfl)
  have hst : HasType env ((ctx.push .nat).push (.sort 0)) (.sum (.unit 0) (.var 0))
      (subst (lift (.sort 0) 2 1) (.succ (.var 1))) := by
    have hmax : max (0 : Level) 0 = 0 := rfl
    simpa [subst, substAt, lift, hmax] using HasType.sum (.unit hwf2 (l := 0)) hv0
  have hsubSum : ∀ (k : Expr),
      subst2 (.sum (.unit 0) (.var 0)) k (mkFin k) = .sum (.unit 0) (mkFin k) := by
    intro k; simp [subst2, subst, substAt, lift_zero]
  -- Unfold `finD vn`
  change RelTyInf env ctx (mkFin n1) (mkFin n2) (Dom.sup (fun k => (elimNatHom_k
      (ContHom.const unitCPO (emptyD 0))
      (sumHom (ContHom.const (PairCPO (PairCPO unitCPO Dom) Dom) (unitD 0)) ContHom.snd) k).fn ((), vn)))
  refine relTyInf_sup _ (fun k => elimNatHom_k_mono
      (ContHom.const unitCPO (emptyD 0))
      (sumHom (ContHom.const (PairCPO (PairCPO unitCPO Dom) Dom) (unitD 0)) ContHom.snd) k ((), vn)) (fun k => ?_)
  revert n1 n2 vn hnEq hRn
  induction k with
  | zero => intro _ _ _ _ _; exact relTyInf_bot _ _ _ _
  | succ k ih =>
    intro n1 n2 vn hnEq hRn
    simp only [elimNatHom_k, elimNatStep]
    cases hvn : unfoldD vn with
    | atom t =>
      cases t with
      | zero =>
        have hvnZ : vn = zeroD := by rw [← foldD_unfoldD vn, hvn]; rfl
        rw [hvnZ] at hRn
        obtain ⟨hz1, hz2⟩ := relTmInf_zero_iff.mp hRn
        dsimp only [ContHom.const]
        apply relTyInf_empty_iff.mpr
        constructor
        · refine ⟨?_, .ofSort (l := 0) ?_⟩
          · rcases hz1.1 with hr | hr
            · exact (Reduces.congElimNat hr).trans (.single .iotaNatZero)
            · exact (Reduces.congElimNat hr).trans (.single .iotaNatLitZero)
          · have h1 := defEq_mkFin_uncond hClosed hz1.2
            have h2 : DefEq env ctx (.sort 0) (mkFin .zero) (.empty 0) := by
              simpa [mkFin, subst, substAt] using DefEq.iotaNatZero hm (.empty hwf0 (l := 0)) hst
            exact .trans h1 h2
        · refine ⟨?_, .ofSort (l := 0) ?_⟩
          · rcases hz2.1 with hr | hr
            · exact (Reduces.congElimNat hr).trans (.single .iotaNatZero)
            · exact (Reduces.congElimNat hr).trans (.single .iotaNatLitZero)
          · have h1 := defEq_mkFin_uncond hClosed hz2.2
            have h2 : DefEq env ctx (.sort 0) (mkFin .zero) (.empty 0) := by
              simpa [mkFin, subst, substAt] using DefEq.iotaNatZero hm (.empty hwf0 (l := 0)) hst
            exact .trans h1 h2
      | _ => exact relTyInf_bot _ _ _ _
    | tag1 t vp =>
      cases t with
      | succ =>
        have hvnS : vn = succD vp := by rw [← foldD_unfoldD vn, hvn]; rfl
        rw [hvnS] at hRn
        obtain ⟨k1, k2, hs1, hs2, hkEq, hrk⟩ := relTmInf_succ_iff.mp hRn
        have ⟨hk1, hk2⟩ := defEq_reg hClosed hkEq
        have hih := ih hkEq hrk
        have hred1 : TypedReducesTy env ctx (mkFin n1) (.sum (.unit 0) (mkFin k1)) := by
          refine ⟨?_, .ofSort (l := 0) ?_⟩
          · rcases hs1.1 with hr | ⟨m, hm0, hr, rfl⟩
            · exact (Reduces.congElimNat hr).trans (by rw [← hsubSum k1]; exact .single .iotaNatSucc)
            · exact (Reduces.congElimNat hr).trans (by rw [← hsubSum _]; exact .single (.iotaNatLitSucc hm0))
          · have h1 := defEq_mkFin_uncond hClosed hs1.2
            have h2 : DefEq env ctx (.sort 0) (mkFin (.succ k1)) (.sum (.unit 0) (mkFin k1)) := by
              have hi := DefEq.iotaNatSucc hm (.empty hwf0 (l := 0)) hst hk1
              change DefEq env ctx (.sort 0) (mkFin (.succ k1)) (subst2 (.sum (.unit 0) (.var 0)) k1 (mkFin k1)) at hi
              rwa [hsubSum k1] at hi
            exact .trans h1 h2
        have hred2 : TypedReducesTy env ctx (mkFin n2) (.sum (.unit 0) (mkFin k2)) := by
          refine ⟨?_, .ofSort (l := 0) ?_⟩
          · rcases hs2.1 with hr | ⟨m, hm0, hr, rfl⟩
            · exact (Reduces.congElimNat hr).trans (by rw [← hsubSum k2]; exact .single .iotaNatSucc)
            · exact (Reduces.congElimNat hr).trans (by rw [← hsubSum _]; exact .single (.iotaNatLitSucc hm0))
          · have h1 := defEq_mkFin_uncond hClosed hs2.2
            have h2 : DefEq env ctx (.sort 0) (mkFin (.succ k2)) (.sum (.unit 0) (mkFin k2)) := by
              have hi := DefEq.iotaNatSucc hm (.empty hwf0 (l := 0)) hst hk2
              change DefEq env ctx (.sort 0) (mkFin (.succ k2)) (subst2 (.sum (.unit 0) (.var 0)) k2 (mkFin k2)) at hi
              rwa [hsubSum k2] at hi
            exact .trans h1 h2
        change RelTyInf env ctx (mkFin n1) (mkFin n2)
          (sumD (unitD 0) ((elimNatHom_k
            (ContHom.const unitCPO (emptyD 0))
            (sumHom (ContHom.const (PairCPO (PairCPO unitCPO Dom) Dom) (unitD 0)) ContHom.snd) k).fn ((), vp)))
        exact relTyInf_sum_iff.mpr ⟨.unit 0, mkFin k1, .unit 0, mkFin k2,
          hred1, hred2, .ofSort (defEq_mkFin_uncond hClosed hnEq),
          .ofSort (.refl (.unit hwf0)), .ofSort (defEq_mkFin_uncond hClosed hkEq),
          relTyInf_unit_iff.mpr ⟨⟨.refl _, .ofSort (.refl (.unit hwf0))⟩, ⟨.refl _, .ofSort (.refl (.unit hwf0))⟩⟩,
          hih⟩
      | _ => exact relTyInf_bot _ _ _ _
    | _ => exact relTyInf_bot _ _ _ _

theorem defEq_mkNth_uncond {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {l : Level}
    {e1 e2 n1 n2 c1 c2 i1 i2 : Expr}
    (hl : l ≠ UInt64.size.toUInt64 - 1)
    (he : DefEq env ctx (.sort l) e1 e2) (hn : DefEq env ctx .nat n1 n2)
    (hc : DefEq env ctx (mkVec l e1 n1) c1 c2) (hi : DefEq env ctx (mkFin n1) i1 i2) :
    DefEq env ctx e1 (mkNth l e1 n1 c1 i1) (mkNth l e2 n2 c2 i2) := by
  have ⟨he1, _⟩ := defEq_reg hClosed he
  have hwf0 := hasType_ctxWF he1
  -- Build a 4-variable context `Γ₀ = [sort l, nat, mkVec l (var 1) (var 0), mkFin (var 1)]`
  have hwf_e : CtxWF env #[] := .nil
  have hwf_1 : CtxWF env (#[].push (.sort l)) := .cons hwf_e (.sort hwf_e hl)
  have hwf_2 : CtxWF env ((#[].push (.sort l)).push .nat) := .cons hwf_1 (.nat hwf_1)
  have hv1_2 : HasType env ((#[].push (.sort l)).push .nat) (.var 1) (.sort l) :=
    .var hwf_2 (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
  have hv0_2 : HasType env ((#[].push (.sort l)).push .nat) (.var 0) .nat :=
    .var hwf_2 (by rw [ctx_lookup_push_zero]; rfl)
  have hvec_2 := hasType_mkVec hClosed hl hv1_2 hv0_2
  have hwf_3 : CtxWF env (((#[].push (.sort l)).push .nat).push (mkVec l (.var 1) (.var 0))) :=
    .cons hwf_2 hvec_2
  have hv1_3 : HasType env (((#[].push (.sort l)).push .nat).push (mkVec l (.var 1) (.var 0))) (.var 1) .nat :=
    .var hwf_3 (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
  have hfin_3 := hasType_mkFin hv1_3
  let ctx4 := (((#[].push (.sort l)).push .nat).push (mkVec l (.var 1) (.var 0))).push (mkFin (.var 1))
  have hwf_4 : CtxWF env ctx4 := .cons hwf_3 hfin_3
  have hv3_4 : HasType env ctx4 (.var 3) (.sort l) :=
    .var hwf_4 (by rw [ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
  have hv2_4 : HasType env ctx4 (.var 2) .nat :=
    .var hwf_4 (by rw [ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
  have hv1_4 : HasType env ctx4 (.var 1) (mkVec l (.var 3) (.var 2)) := by
    apply HasType.var hwf_4
    dsimp only [ctx4]
    rw [ctx_lookup_push_succ, ctx_lookup_push_zero]
    simp [lift_mkVec, lift]
  have hv0_4 : HasType env ctx4 (.var 0) (mkFin (.var 2)) := by
    apply HasType.var hwf_4
    dsimp only [ctx4]
    rw [ctx_lookup_push_zero]
    simp [lift_mkFin, lift]
  have hNth := hasType_mkNth hClosed hl hv3_4 hv2_4 hv1_4 hv0_4
  -- Substitute `γ1 = [i1, c1, n1, e1]`, `γ2 = [i2, c2, n2, e2]`
  have hSub1 : SubstConv env ctx (#[].push (.sort l))
      (consSubst e1 Expr.var) (consSubst e2 Expr.var) :=
    .cons (.nil hwf0 Expr.var Expr.var) (by simpa [substs] using he)
  have hSub2 : SubstConv env ctx ((#[].push (.sort l)).push .nat)
      (consSubst n1 (consSubst e1 Expr.var)) (consSubst n2 (consSubst e2 Expr.var)) :=
    .cons hSub1 (by simpa [substs] using hn)
  have hSub3 : SubstConv env ctx (((#[].push (.sort l)).push .nat).push (mkVec l (.var 1) (.var 0)))
      (consSubst c1 (consSubst n1 (consSubst e1 Expr.var)))
      (consSubst c2 (consSubst n2 (consSubst e2 Expr.var))) :=
    .cons hSub2 (by simpa [substs_mkVec, substs, consSubst] using hc)
  have hSub4 : SubstConv env ctx ((((#[].push (.sort l)).push .nat).push (mkVec l (.var 1) (.var 0))).push (mkFin (.var 1)))
      (consSubst i1 (consSubst c1 (consSubst n1 (consSubst e1 Expr.var))))
      (consSubst i2 (consSubst c2 (consSubst n2 (consSubst e2 Expr.var)))) :=
    .cons hSub3 (by simpa [substs_mkFin, substs, consSubst] using hi)
  have hEq := substs_defEq hClosed hSub4 (.refl hNth) hv3_4.isType
  simpa [substs_mkNth, substs, consSubst] using hEq

/-- Untyped reduction of `mkNth` on `succ m` + `inl` / `inr`. -/
private theorem mkNth_reduces_step {env : Env} (l : Level) (elem m cs idx : Expr) :
    Reduces env (mkNth l elem (.succ m) cs idx)
      (.case (lift elem 1 0)
        (.fst (lift cs 1 0))
        (.app (.app (lift (.elimNat
          (.pi (mkVec l (lift elem 1 0) (.var 0)) (.pi (mkFin (.var 1)) (lift elem 3 0)))
          (.lam (mkVec l elem .zero) (.lam (mkFin .zero) (.elimEmpty (lift elem 3 0) (.var 0))))
          (.lam (mkVec l (lift elem 2 0) (.succ (.var 1)))
            (.lam (mkFin (.succ (.var 2)))
              (.case (lift elem 5 0) (.fst (.var 2)) (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0))))
          m) 1 0) (.snd (lift cs 1 0))) (.var 0))
        idx) := by
  let motive := Expr.pi (mkVec l (lift elem 1 0) (.var 0)) (.pi (mkFin (.var 1)) (lift elem 3 0))
  let base := Expr.lam (mkVec l elem .zero) (.lam (mkFin .zero) (.elimEmpty (lift elem 3 0) (.var 0)))
  let step := Expr.lam (mkVec l (lift elem 2 0) (.succ (.var 1)))
    (.lam (mkFin (.succ (.var 2)))
      (.case (lift elem 5 0) (.fst (.var 2)) (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0)))
  let recE := Expr.elimNat motive base step m
  have h1 : Reduces env (.app (.app (.elimNat motive base step (.succ m)) cs) idx)
      (.app (.app (subst2 step m recE) cs) idx) :=
    Reduces.congApp (Reduces.congApp (.single .iotaNatSucc))
  -- Compute `subst2 step m recE`
  have hs1 : substAt (lift elem 5 0) m 4 = lift elem 4 0 := substAt_lift_same elem m 5 4 0 (by omega) (by omega)
  have hs2 : substAt (lift elem 4 0) recE 3 = lift elem 3 0 := substAt_lift_same elem recE 4 3 0 (by omega) (by omega)
  have hstep_sub : subst2 step m recE =
      .lam (subst2 (mkVec l (lift elem 2 0) (.succ (.var 1))) m recE)
        (.lam (substAt (substAt (mkFin (.succ (.var 2))) m 2) recE 1)
          (.case (lift elem 3 0) (.fst (.var 2)) (.app (.app (lift recE 3 0) (.snd (.var 2))) (.var 0)) (.var 0))) := by
    simp only [step, subst2, subst, substAt, hs1, hs2]
    rfl
  have h2 : Reduces env (.app (.app (subst2 step m recE) cs) idx)
      (.app (subst (.lam (substAt (substAt (mkFin (.succ (.var 2))) m 2) recE 1)
          (.case (lift elem 3 0) (.fst (.var 2)) (.app (.app (lift recE 3 0) (.snd (.var 2))) (.var 0)) (.var 0))) cs) idx) := by
    rw [hstep_sub]; exact Reduces.congApp (.single .betaApp)
  have hs3 : substAt (lift elem 3 0) cs 2 = lift elem 2 0 := substAt_lift_same elem cs 3 2 0 (by omega) (by omega)
  have hs4 : substAt (lift recE 3 0) cs 2 = lift recE 2 0 := substAt_lift_same recE cs 3 2 0 (by omega) (by omega)
  have hsub_cs : subst (.lam (substAt (substAt (mkFin (.succ (.var 2))) m 2) recE 1)
      (.case (lift elem 3 0) (.fst (.var 2)) (.app (.app (lift recE 3 0) (.snd (.var 2))) (.var 0)) (.var 0))) cs =
      .lam (subst (substAt (substAt (mkFin (.succ (.var 2))) m 2) recE 1) cs)
        (.case (lift elem 2 0) (.fst (lift cs 2 0)) (.app (.app (lift recE 2 0) (.snd (lift cs 2 0))) (.var 0)) (.var 0)) := by
    simp only [subst, substAt, hs3, hs4]
    rfl
  have h3 : Reduces env (.app (.lam (subst (substAt (substAt (mkFin (.succ (.var 2))) m 2) recE 1) cs)
        (.case (lift elem 2 0) (.fst (lift cs 2 0)) (.app (.app (lift recE 2 0) (.snd (lift cs 2 0))) (.var 0)) (.var 0))) idx)
      (.case (lift elem 1 0) (.fst (lift cs 1 0)) (.app (.app (lift recE 1 0) (.snd (lift cs 1 0))) (.var 0)) idx) := by
    have h4 : subst (.case (lift elem 2 0) (.fst (lift cs 2 0)) (.app (.app (lift recE 2 0) (.snd (lift cs 2 0))) (.var 0)) (.var 0)) idx =
        .case (lift elem 1 0) (.fst (lift cs 1 0)) (.app (.app (lift recE 1 0) (.snd (lift cs 1 0))) (.var 0)) idx := by
      simp only [subst, substAt, lift_zero,
        substAt_lift_same elem idx 2 1 0 (by omega) (by omega),
        substAt_lift_same cs idx 2 1 0 (by omega) (by omega),
        substAt_lift_same recE idx 2 1 0 (by omega) (by omega)]
      rfl
    rw [← h4]; exact .single .betaApp
  rw [hsub_cs] at h2
  exact h1.trans (h2.trans h3)

private theorem mkNth_reduces_inl {env : Env} (l : Level) {elem n m cs idx a b x : Expr}
    (hrn : Reduces env n (.succ m) ∨ ∃ k : UInt64, k ≠ 0 ∧ Reduces env n (.natLit k) ∧ m = (if k == 1 then .zero else .natLit (k - 1)))
    (hri : Reduces env idx (.inl a b x)) :
    Reduces env (mkNth l elem n cs idx) (.fst cs) := by
  let motive := Expr.pi (mkVec l (lift elem 1 0) (.var 0)) (.pi (mkFin (.var 1)) (lift elem 3 0))
  let base := Expr.lam (mkVec l elem .zero) (.lam (mkFin .zero) (.elimEmpty (lift elem 3 0) (.var 0)))
  let step := Expr.lam (mkVec l (lift elem 2 0) (.succ (.var 1)))
    (.lam (mkFin (.succ (.var 2)))
      (.case (lift elem 5 0) (.fst (.var 2)) (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0)))
  have hn_step : Reduces env (mkNth l elem n cs idx)
      (.case (lift elem 1 0) (.fst (lift cs 1 0))
        (.app (.app (lift (.elimNat motive base step m) 1 0) (.snd (lift cs 1 0))) (.var 0)) idx) := by
    rcases hrn with hr | ⟨k, hk0, hr, rfl⟩
    · exact (Reduces.congApp (Reduces.congApp (Reduces.congElimNat hr))).trans (mkNth_reduces_step l elem m cs idx)
    · have hlit : Reduces env (mkNth l elem n cs idx)
          (.app (.app (subst2 step (if k == 1 then .zero else .natLit (k - 1))
            (.elimNat motive base step (if k == 1 then .zero else .natLit (k - 1)))) cs) idx) :=
        (Reduces.congApp (Reduces.congApp (Reduces.congElimNat hr))).trans
          (Reduces.congApp (Reduces.congApp (.single (.iotaNatLitSucc hk0))))
      -- Same beta steps as `mkNth_reduces_step`
      let m0 : Expr := if k == 1 then .zero else .natLit (k - 1)
      let recE := Expr.elimNat motive base step m0
      have hs1 : substAt (lift elem 5 0) m0 4 = lift elem 4 0 := substAt_lift_same elem m0 5 4 0 (by omega) (by omega)
      have hs2 : substAt (lift elem 4 0) recE 3 = lift elem 3 0 := substAt_lift_same elem recE 4 3 0 (by omega) (by omega)
      have hstep_sub : subst2 step m0 recE =
          .lam (subst2 (mkVec l (lift elem 2 0) (.succ (.var 1))) m0 recE)
            (.lam (substAt (substAt (mkFin (.succ (.var 2))) m0 2) recE 1)
              (.case (lift elem 3 0) (.fst (.var 2)) (.app (.app (lift recE 3 0) (.snd (.var 2))) (.var 0)) (.var 0))) := by
        simp only [step, subst2, subst, substAt, hs1, hs2]; rfl
      have h2 : Reduces env (.app (.app (subst2 step m0 recE) cs) idx)
          (.app (.lam (subst (substAt (substAt (mkFin (.succ (.var 2))) m0 2) recE 1) cs)
            (.case (lift elem 2 0) (.fst (lift cs 2 0)) (.app (.app (lift recE 2 0) (.snd (lift cs 2 0))) (.var 0)) (.var 0))) idx) := by
        rw [hstep_sub]
        have hs3 : substAt (lift elem 3 0) cs 2 = lift elem 2 0 := substAt_lift_same elem cs 3 2 0 (by omega) (by omega)
        have hs4 : substAt (lift recE 3 0) cs 2 = lift recE 2 0 := substAt_lift_same recE cs 3 2 0 (by omega) (by omega)
        have hsub : subst (.lam (substAt (substAt (mkFin (.succ (.var 2))) m0 2) recE 1)
            (.case (lift elem 3 0) (.fst (.var 2)) (.app (.app (lift recE 3 0) (.snd (.var 2))) (.var 0)) (.var 0))) cs =
            .lam (subst (substAt (substAt (mkFin (.succ (.var 2))) m0 2) recE 1) cs)
              (.case (lift elem 2 0) (.fst (lift cs 2 0)) (.app (.app (lift recE 2 0) (.snd (lift cs 2 0))) (.var 0)) (.var 0)) := by
          simp only [subst, substAt, hs3, hs4]; rfl
        rw [← hsub]; exact Reduces.congApp (.single .betaApp)
      have h3 : Reduces env (.app (.lam (subst (substAt (substAt (mkFin (.succ (.var 2))) m0 2) recE 1) cs)
            (.case (lift elem 2 0) (.fst (lift cs 2 0)) (.app (.app (lift recE 2 0) (.snd (lift cs 2 0))) (.var 0)) (.var 0))) idx)
          (.case (lift elem 1 0) (.fst (lift cs 1 0)) (.app (.app (lift recE 1 0) (.snd (lift cs 1 0))) (.var 0)) idx) := by
        have h4 : subst (.case (lift elem 2 0) (.fst (lift cs 2 0)) (.app (.app (lift recE 2 0) (.snd (lift cs 2 0))) (.var 0)) (.var 0)) idx =
            .case (lift elem 1 0) (.fst (lift cs 1 0)) (.app (.app (lift recE 1 0) (.snd (lift cs 1 0))) (.var 0)) idx := by
          simp only [subst, substAt, lift_zero,
            substAt_lift_same elem idx 2 1 0 (by omega) (by omega),
            substAt_lift_same cs idx 2 1 0 (by omega) (by omega),
            substAt_lift_same recE idx 2 1 0 (by omega) (by omega)]
          rfl
        rw [← h4]; exact .single .betaApp
      exact hlit.trans (h2.trans h3)
  have hcase : Reduces env (.case (lift elem 1 0) (.fst (lift cs 1 0))
        (.app (.app (lift (.elimNat motive base step m) 1 0) (.snd (lift cs 1 0))) (.var 0)) idx)
      (.fst cs) := by
    have hsub : subst (.fst (lift cs 1 0)) x = .fst cs := by
      simp only [subst, substAt]
      exact congrArg Expr.fst (substLift1_uncond cs x)
    exact (Reduces.congCase hri).trans (by rw [← hsub]; exact .single .iotaCaseInl)
  exact hn_step.trans hcase

private theorem mkNth_reduces_inr {env : Env} (l : Level) {elem n m cs idx a b j : Expr}
    (hrn : Reduces env n (.succ m) ∨ ∃ k : UInt64, k ≠ 0 ∧ Reduces env n (.natLit k) ∧ m = (if k == 1 then .zero else .natLit (k - 1)))
    (hri : Reduces env idx (.inr a b j)) :
    Reduces env (mkNth l elem n cs idx) (mkNth l elem m (.snd cs) j) := by
  let motive := Expr.pi (mkVec l (lift elem 1 0) (.var 0)) (.pi (mkFin (.var 1)) (lift elem 3 0))
  let base := Expr.lam (mkVec l elem .zero) (.lam (mkFin .zero) (.elimEmpty (lift elem 3 0) (.var 0)))
  let step := Expr.lam (mkVec l (lift elem 2 0) (.succ (.var 1)))
    (.lam (mkFin (.succ (.var 2)))
      (.case (lift elem 5 0) (.fst (.var 2)) (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0)))
  have hn_step : Reduces env (mkNth l elem n cs idx)
      (.case (lift elem 1 0) (.fst (lift cs 1 0))
        (.app (.app (lift (.elimNat motive base step m) 1 0) (.snd (lift cs 1 0))) (.var 0)) idx) := by
    rcases hrn with hr | ⟨k, hk0, hr, rfl⟩
    · exact (Reduces.congApp (Reduces.congApp (Reduces.congElimNat hr))).trans (mkNth_reduces_step l elem m cs idx)
    · have hlit : Reduces env (mkNth l elem n cs idx)
          (.app (.app (subst2 step (if k == 1 then .zero else .natLit (k - 1))
            (.elimNat motive base step (if k == 1 then .zero else .natLit (k - 1)))) cs) idx) :=
        (Reduces.congApp (Reduces.congApp (Reduces.congElimNat hr))).trans
          (Reduces.congApp (Reduces.congApp (.single (.iotaNatLitSucc hk0))))
      let m0 : Expr := if k == 1 then .zero else .natLit (k - 1)
      let recE := Expr.elimNat motive base step m0
      have hs1 : substAt (lift elem 5 0) m0 4 = lift elem 4 0 := substAt_lift_same elem m0 5 4 0 (by omega) (by omega)
      have hs2 : substAt (lift elem 4 0) recE 3 = lift elem 3 0 := substAt_lift_same elem recE 4 3 0 (by omega) (by omega)
      have hstep_sub : subst2 step m0 recE =
          .lam (subst2 (mkVec l (lift elem 2 0) (.succ (.var 1))) m0 recE)
            (.lam (substAt (substAt (mkFin (.succ (.var 2))) m0 2) recE 1)
              (.case (lift elem 3 0) (.fst (.var 2)) (.app (.app (lift recE 3 0) (.snd (.var 2))) (.var 0)) (.var 0))) := by
        simp only [step, subst2, subst, substAt, hs1, hs2]; rfl
      have h2 : Reduces env (.app (.app (subst2 step m0 recE) cs) idx)
          (.app (.lam (subst (substAt (substAt (mkFin (.succ (.var 2))) m0 2) recE 1) cs)
            (.case (lift elem 2 0) (.fst (lift cs 2 0)) (.app (.app (lift recE 2 0) (.snd (lift cs 2 0))) (.var 0)) (.var 0))) idx) := by
        rw [hstep_sub]
        have hs3 : substAt (lift elem 3 0) cs 2 = lift elem 2 0 := substAt_lift_same elem cs 3 2 0 (by omega) (by omega)
        have hs4 : substAt (lift recE 3 0) cs 2 = lift recE 2 0 := substAt_lift_same recE cs 3 2 0 (by omega) (by omega)
        have hsub : subst (.lam (substAt (substAt (mkFin (.succ (.var 2))) m0 2) recE 1)
            (.case (lift elem 3 0) (.fst (.var 2)) (.app (.app (lift recE 3 0) (.snd (.var 2))) (.var 0)) (.var 0))) cs =
            .lam (subst (substAt (substAt (mkFin (.succ (.var 2))) m0 2) recE 1) cs)
              (.case (lift elem 2 0) (.fst (lift cs 2 0)) (.app (.app (lift recE 2 0) (.snd (lift cs 2 0))) (.var 0)) (.var 0)) := by
          simp only [subst, substAt, hs3, hs4]; rfl
        rw [← hsub]; exact Reduces.congApp (.single .betaApp)
      have h3 : Reduces env (.app (.lam (subst (substAt (substAt (mkFin (.succ (.var 2))) m0 2) recE 1) cs)
            (.case (lift elem 2 0) (.fst (lift cs 2 0)) (.app (.app (lift recE 2 0) (.snd (lift cs 2 0))) (.var 0)) (.var 0))) idx)
          (.case (lift elem 1 0) (.fst (lift cs 1 0)) (.app (.app (lift recE 1 0) (.snd (lift cs 1 0))) (.var 0)) idx) := by
        have h4 : subst (.case (lift elem 2 0) (.fst (lift cs 2 0)) (.app (.app (lift recE 2 0) (.snd (lift cs 2 0))) (.var 0)) (.var 0)) idx =
            .case (lift elem 1 0) (.fst (lift cs 1 0)) (.app (.app (lift recE 1 0) (.snd (lift cs 1 0))) (.var 0)) idx := by
          simp only [subst, substAt, lift_zero,
            substAt_lift_same elem idx 2 1 0 (by omega) (by omega),
            substAt_lift_same cs idx 2 1 0 (by omega) (by omega),
            substAt_lift_same recE idx 2 1 0 (by omega) (by omega)]
          rfl
        rw [← h4]; exact .single .betaApp
      exact hlit.trans (h2.trans h3)
  have hcase : Reduces env (.case (lift elem 1 0) (.fst (lift cs 1 0))
        (.app (.app (lift (.elimNat motive base step m) 1 0) (.snd (lift cs 1 0))) (.var 0)) idx)
      (mkNth l elem m (.snd cs) j) := by
    have hsub : subst (.app (.app (lift (.elimNat motive base step m) 1 0) (.snd (lift cs 1 0))) (.var 0)) j =
        mkNth l elem m (.snd cs) j := by
      simp only [subst, substAt, lift_zero]
      change Expr.app (Expr.app (subst (lift (.elimNat motive base step m) 1 0) j) (.snd (subst (lift cs 1 0) j))) j = _
      rw [substLift1_uncond, substLift1_uncond]; rfl
    exact (Reduces.congCase hri).trans (by rw [← hsub]; exact .single .iotaCaseInr)
  exact hn_step.trans hcase

/-- Typed `DefEq` for `mkNth` stepping on `succ m` + `inl` or `inr`. -/
private theorem mkNth_defEq_step {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {l : Level}
    {elem m cs idx : Expr}
    (hl : l ≠ UInt64.size.toUInt64 - 1)
    (he : HasType env ctx elem (.sort l))
    (hm_nat : HasType env ctx m .nat)
    (hcs : HasType env ctx cs (mkVec l elem (.succ m)))
    (hidx : HasType env ctx idx (mkFin (.succ m))) :
    let motive := Expr.pi (mkVec l (lift elem 1 0) (.var 0)) (.pi (mkFin (.var 1)) (lift elem 3 0))
    let base := Expr.lam (mkVec l elem .zero) (.lam (mkFin .zero) (.elimEmpty (lift elem 3 0) (.var 0)))
    let step := Expr.lam (mkVec l (lift elem 2 0) (.succ (.var 1)))
      (.lam (mkFin (.succ (.var 2)))
        (.case (lift elem 5 0) (.fst (.var 2)) (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0)))
    DefEq env ctx elem (mkNth l elem (.succ m) cs idx)
      (.case (lift elem 1 0) (.fst (lift cs 1 0))
        (.app (.app (lift (.elimNat motive base step m) 1 0) (.snd (lift cs 1 0))) (.var 0)) idx) := by
  -- Use `substs_defEq` from a 4-var template? Even simpler: prove it at `Γ₀` for `.var 3, .var 2, .var 1, .var 0`?
  -- Direct proof in `ctx` takes ~55 lines (using `iotaNatSucc` + `betaApp` + `betaApp`)!
  intro motive base step
  have hwf0 : CtxWF env ctx := hasType_ctxWF he
  have hwf1 : CtxWF env (ctx.push .nat) := .cons hwf0 (.nat hwf0)
  have hm : HasType env (ctx.push .nat) motive (.sort l) := by
    have hv0 : HasType env (ctx.push .nat) (.var 0) .nat := .var hwf1 (by rw [ctx_lookup_push_zero]; rfl)
    have he1 : HasType env (ctx.push .nat) (lift elem 1 0) (.sort l) := by
      simpa [lift] using weaken_ext hClosed (.push .nat .zero) hwf1 he
    have hvec := hasType_mkVec hClosed hl he1 hv0
    have hwf1v : CtxWF env ((ctx.push .nat).push (mkVec l (lift elem 1 0) (.var 0))) := .cons hwf1 hvec
    have hv1 : HasType env ((ctx.push .nat).push (mkVec l (lift elem 1 0) (.var 0))) (.var 1) .nat :=
      .var hwf1v (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
    have hfin := hasType_mkFin hv1
    have hwf1f : CtxWF env (((ctx.push .nat).push (mkVec l (lift elem 1 0) (.var 0))).push (mkFin (.var 1))) :=
      .cons hwf1v hfin
    have he3 : HasType env (((ctx.push .nat).push (mkVec l (lift elem 1 0) (.var 0))).push (mkFin (.var 1)))
        (lift elem 3 0) (.sort l) := by
      simpa [lift] using weaken_ext hClosed (.push _ (.push _ (.push .nat .zero))) hwf1f he
    have hmax : max l (max 0 l) = l := by simp [max]
    simpa [motive, hmax] using HasType.pi hvec (.pi hfin he3)
  have hsubM : ∀ n, subst motive n = .pi (mkVec l elem n) (.pi (mkFin (lift n 1 0)) (lift elem 2 0)) := by
    intro n
    simp [motive, subst, substAt, substAt_mkVec, substAt_mkFin,
      substAt_lift_same elem n 1 0 0 (by omega) (by omega),
      substAt_lift_same elem n 3 2 0 (by omega) (by omega), lift_zero]
  have hbase : HasType env ctx base (subst motive .zero) := by
    rw [hsubM .zero]; simp only [lift]
    have hvec0 := hasType_mkVec hClosed hl he (.zero hwf0)
    have hwfV0 : CtxWF env (ctx.push (mkVec l elem .zero)) := .cons hwf0 hvec0
    have hfin0 := hasType_mkFin (.zero hwfV0)
    have hwfF0 : CtxWF env ((ctx.push (mkVec l elem .zero)).push (mkFin .zero)) := .cons hwfV0 hfin0
    have hv0 : HasType env ((ctx.push (mkVec l elem .zero)).push (mkFin .zero)) (.var 0) (.empty 0) := by
      have hv : HasType env ((ctx.push (mkVec l elem .zero)).push (mkFin .zero)) (.var 0) (mkFin .zero) := by
        apply HasType.var hwfF0; rw [ctx_lookup_push_zero, lift_mkFin]; rfl
      have hwfFn : CtxWF env (((ctx.push (mkVec l elem .zero)).push (mkFin .zero)).push .nat) := .cons hwfF0 (.nat hwfF0)
      have hmF : HasType env (((ctx.push (mkVec l elem .zero)).push (mkFin .zero)).push .nat) (.sort 0) (.sort (0 + 1)) :=
        .sort hwfFn (by decide)
      have hwfFns : CtxWF env ((((ctx.push (mkVec l elem .zero)).push (mkFin .zero)).push .nat).push (.sort 0)) := .cons hwfFn hmF
      have hv0F : HasType env ((((ctx.push (mkVec l elem .zero)).push (mkFin .zero)).push .nat).push (.sort 0)) (.var 0) (.sort 0) :=
        .var hwfFns (by rw [ctx_lookup_push_zero]; rfl)
      have hstF : HasType env ((((ctx.push (mkVec l elem .zero)).push (mkFin .zero)).push .nat).push (.sort 0))
          (.sum (.unit 0) (.var 0)) (subst (lift (.sort 0) 2 1) (.succ (.var 1))) := by
        have hmax : max (0 : Level) 0 = 0 := rfl
        simpa [subst, substAt, lift, hmax] using HasType.sum (.unit hwfFns (l := 0)) hv0F
      exact .conv hv (.ofSort (by simpa [mkFin, subst, substAt] using DefEq.iotaNatZero hmF (.empty hwfF0 (l := 0)) hstF))
    have hwfE0 : CtxWF env (((ctx.push (mkVec l elem .zero)).push (mkFin .zero)).push (.empty 0)) :=
      .cons hwfF0 (.empty hwfF0)
    have he3 : HasType env (((ctx.push (mkVec l elem .zero)).push (mkFin .zero)).push (.empty 0)) (lift elem 3 0) (.sort l) := by
      simpa [lift] using weaken_ext hClosed (.push _ (.push _ (.push _ .zero))) hwfE0 he
    have helim : HasType env ((ctx.push (mkVec l elem .zero)).push (mkFin .zero)) (.elimEmpty (lift elem 3 0) (.var 0)) (lift elem 2 0) := by
      have h := HasType.elimEmpty hv0 he3
      have hsub : subst (lift elem 3 0) (.var 0) = lift elem 2 0 :=
        substAt_lift_same elem (.var 0) 3 0 0 (by omega) (by omega)
      rwa [hsub] at h
    exact .lam hvec0 (.lam hfin0 helim)
  have hsubStep : subst (lift motive 2 1) (.succ (.var 1)) =
      .pi (mkVec l (lift elem 2 0) (.succ (.var 1))) (.pi (mkFin (.succ (.var 2))) (lift elem 4 0)) := by
    have h1 : lift (lift elem 1 0) 2 1 = lift elem 3 0 := lift_lift elem 1 2 0 1 (by omega) (by omega)
    have h1s : substAt (lift elem 3 0) (.succ (.var 1)) 0 = lift elem 2 0 := substAt_lift_same elem _ 3 0 0 (by omega) (by omega)
    have h3 : lift (lift elem 3 0) 2 3 = lift elem 5 0 := lift_lift elem 3 2 0 3 (by omega) (by omega)
    have h3s : substAt (lift elem 5 0) (.succ (.var 1)) 2 = lift elem 4 0 := substAt_lift_same elem _ 5 2 0 (by omega) (by omega)
    have h2ne : (2 == 0) = false := rfl
    simp only [motive, lift, h2ne, Bool.false_eq_true, ↓reduceIte, lift_mkVec, lift_mkFin,
      show (1 : Nat) + 1 + 1 = 3 by omega, h1, h3]
    simp only [subst, substAt, substAt_mkVec, substAt_mkFin, h1s, h3s]; rfl
  -- Extract `hstep` from `hasType_mkNth` on `m`? Even simpler: construct `hstep` using `subst2` directly!
  -- Wait: we can prove `hstep` once in `ctx2 = (ctx.push .nat).push motive`!
  let ctx2 := (ctx.push .nat).push motive
  let vecS := mkVec l (lift elem 2 0) (.succ (.var 1))
  let ctx3 := ctx2.push vecS
  let finS := mkFin (.succ (.var 2))
  let ctx4 := ctx3.push finS
  have hwf2 : CtxWF env ctx2 := .cons hwf1 hm
  have hv1_2 : HasType env ctx2 (.var 1) .nat := .var hwf2 (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
  have he2 : HasType env ctx2 (lift elem 2 0) (.sort l) := by
    simpa [lift] using weaken_ext hClosed (.push _ (.push .nat .zero)) hwf2 he
  have hvecS : HasType env ctx2 vecS (.sort l) := hasType_mkVec hClosed hl he2 (.succ hv1_2)
  have hwf3 : CtxWF env ctx3 := .cons hwf2 hvecS
  have hv2_3 : HasType env ctx3 (.var 2) .nat :=
    .var hwf3 (by rw [ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
  have hfinS : HasType env ctx3 finS (.sort 0) := hasType_mkFin (.succ hv2_3)
  have hwf4 : CtxWF env ctx4 := .cons hwf3 hfinS
  have hcase : HasType env ctx4 (.case (lift elem 5 0) (.fst (.var 2)) (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0)) (lift elem 4 0) := by
    have hv3_4 : HasType env ctx4 (.var 3) .nat :=
      .var hwf4 (by rw [ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
    have hfinS_eq : DefEq env ctx4 (.sort 0) (mkFin (.succ (.var 3))) (.sum (.unit 0) (mkFin (.var 3))) := by
      have hwf4n : CtxWF env (ctx4.push .nat) := .cons hwf4 (.nat hwf4)
      have hmF : HasType env (ctx4.push .nat) (.sort 0) (.sort (0 + 1)) := .sort hwf4n (by decide)
      have hwf4ns : CtxWF env ((ctx4.push .nat).push (.sort 0)) := .cons hwf4n hmF
      have hv0F : HasType env ((ctx4.push .nat).push (.sort 0)) (.var 0) (.sort 0) := .var hwf4ns (by rw [ctx_lookup_push_zero]; rfl)
      have hstF : HasType env ((ctx4.push .nat).push (.sort 0)) (.sum (.unit 0) (.var 0))
          (subst (lift (.sort 0) 2 1) (.succ (.var 1))) := by
        have hmax : max (0 : Level) 0 = 0 := rfl
        simpa [subst, substAt, lift, hmax] using HasType.sum (.unit hwf4ns (l := 0)) hv0F
      have hi := DefEq.iotaNatSucc hmF (.empty hwf4 (l := 0)) hstF hv3_4
      simpa [mkFin, subst2, subst, substAt, lift_zero] using hi
    have hv0_4 : HasType env ctx4 (.var 0) (.sum (.unit 0) (mkFin (.var 3))) := by
      have hv : HasType env ctx4 (.var 0) (mkFin (.succ (.var 3))) := by
        apply HasType.var hwf4; rw [ctx_lookup_push_zero, lift_mkFin]; rfl
      exact .conv hv (.ofSort hfinS_eq)
    have hfin3 : HasType env ctx4 (mkFin (.var 3)) (.sort 0) := hasType_mkFin hv3_4
    have hwf4s : CtxWF env (ctx4.push (.sum (.unit 0) (mkFin (.var 3)))) := .cons hwf4 (.sum (.unit hwf4) hfin3)
    have hm5 : HasType env (ctx4.push (.sum (.unit 0) (mkFin (.var 3)))) (lift elem 5 0) (.sort l) := by
      simpa [lift] using weaken_ext hClosed (.push _ (.push _ (.push _ (.push _ (.push .nat .zero))))) hwf4s he
    have hsub5 : ∀ u, subst (lift (lift elem 5 0) 1 1) u = lift elem 5 0 := fun u => by
      rw [lift_lift elem 5 1 0 1 (by omega) (by omega)]
      exact substAt_lift_same elem u 6 0 0 (by omega) (by omega)
    have hwf4l : CtxWF env (ctx4.push (.unit 0)) := .cons hwf4 (.unit hwf4)
    have hwf4r : CtxWF env (ctx4.push (mkFin (.var 3))) := .cons hwf4 hfin3
    have hmkPairTy : ∀ {c : Ctx} (hwfc : CtxWF env c) (heC : HasType env c (lift elem 5 0) (.sort l))
        (hnC : HasType env c (.var 4) .nat),
        DefEq env c (.sort l) (mkVec l (lift elem 5 0) (.succ (.var 4)))
          (.sigma (lift elem 5 0) (lift (mkVec l (lift elem 5 0) (.var 4)) 1 0)) := by
      intro c hwfc heC hnC
      have hwfcn : CtxWF env (c.push .nat) := .cons hwfc (.nat hwfc)
      have hmV : HasType env (c.push .nat) (.sort l) (.sort (l + 1)) := .sort hwfcn hl
      have hwfcns : CtxWF env ((c.push .nat).push (.sort l)) := .cons hwfcn hmV
      have heC2 : HasType env ((c.push .nat).push (.sort l)) (lift (lift elem 5 0) 2 0) (.sort l) := by
        simpa [lift] using weaken_ext hClosed (.push _ (.push .nat .zero)) hwfcns heC
      have hwfcnsA : CtxWF env (((c.push .nat).push (.sort l)).push (lift (lift elem 5 0) 2 0)) := .cons hwfcns heC2
      have hv1V : HasType env (((c.push .nat).push (.sort l)).push (lift (lift elem 5 0) 2 0)) (.var 1) (.sort l) :=
        .var hwfcnsA (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
      have hstV : HasType env ((c.push .nat).push (.sort l)) (.sigma (lift (lift elem 5 0) 2 0) (.var 1))
          (subst (lift (.sort l) 2 1) (.succ (.var 1))) := by
        have hmax : max l l = l := by simp [max]
        simpa [subst, substAt, lift, hmax] using HasType.sigma heC2 hv1V
      have hi := DefEq.iotaNatSucc hmV (.unit hwfc) hstV hnC
      have hsub : subst2 (.sigma (lift (lift elem 5 0) 2 0) (.var 1)) (.var 4) (mkVec l (lift elem 5 0) (.var 4)) =
          .sigma (lift elem 5 0) (lift (mkVec l (lift elem 5 0) (.var 4)) 1 0) := by
        simp only [subst2, subst, substAt]
        rw [substAt_lift_same (lift elem 5 0) (.var 4) 2 1 0 (by omega) (by omega)]
        change (subst (lift (lift elem 5 0) 1 0) (mkVec l (lift elem 5 0) (.var 4))).sigma
          (lift (mkVec l (lift elem 5 0) (.var 4)) 1 0) = _
        rw [substLift1_uncond]
      change DefEq env c (.sort l) (mkVec l (lift elem 5 0) (.succ (.var 4)))
        (subst2 (.sigma (lift (lift elem 5 0) 2 0) (.var 1)) (.var 4) (mkVec l (lift elem 5 0) (.var 4))) at hi
      rwa [hsub] at hi
    have hcl : HasType env (ctx4.push (.unit 0)) (.fst (.var 2))
        (subst (lift (lift elem 5 0) 1 1) (.inl (lift (.unit 0) 1 0) (lift (mkFin (.var 3)) 1 0) (.var 0))) := by
      rw [hsub5]
      have he5l : HasType env (ctx4.push (.unit 0)) (lift elem 5 0) (.sort l) := by
        simpa [lift] using weaken_ext hClosed (.push _ (.push _ (.push _ (.push _ (.push .nat .zero))))) hwf4l he
      have hn4l : HasType env (ctx4.push (.unit 0)) (.var 4) .nat :=
        .var hwf4l (by rw [ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
      have hv2l : HasType env (ctx4.push (.unit 0)) (.var 2) (mkVec l (lift elem 5 0) (.succ (.var 4))) := by
        apply HasType.var hwf4l
        simp only [ctx4, ctx3, ctx_lookup_push_succ, ctx_lookup_push_zero, Option.map_some]
        rw [lift_lift vecS 1 1 0 0 (by omega) (by omega), lift_lift vecS 2 1 0 0 (by omega) (by omega)]
        simp [vecS, lift_mkVec, lift, lift_lift elem 2 3 0 0 (by omega) (by omega)]
      exact .fst (.conv hv2l (.ofSort (hmkPairTy hwf4l he5l hn4l)))
    have hcr : HasType env (ctx4.push (mkFin (.var 3))) (.app (.app (.var 3) (.snd (.var 2))) (.var 0))
        (subst (lift (lift elem 5 0) 1 1) (.inr (lift (.unit 0) 1 0) (lift (mkFin (.var 3)) 1 0) (.var 0))) := by
      rw [hsub5]
      have he5r : HasType env (ctx4.push (mkFin (.var 3))) (lift elem 5 0) (.sort l) := by
        simpa [lift] using weaken_ext hClosed (.push _ (.push _ (.push _ (.push _ (.push .nat .zero))))) hwf4r he
      have hn4r : HasType env (ctx4.push (mkFin (.var 3))) (.var 4) .nat :=
        .var hwf4r (by rw [ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
      have hv2r : HasType env (ctx4.push (mkFin (.var 3))) (.var 2) (mkVec l (lift elem 5 0) (.succ (.var 4))) := by
        apply HasType.var hwf4r
        simp only [ctx4, ctx3, ctx_lookup_push_succ, ctx_lookup_push_zero, Option.map_some]
        rw [lift_lift vecS 1 1 0 0 (by omega) (by omega), lift_lift vecS 2 1 0 0 (by omega) (by omega)]
        simp [vecS, lift_mkVec, lift, lift_lift elem 2 3 0 0 (by omega) (by omega)]
      have hsnd : HasType env (ctx4.push (mkFin (.var 3))) (.snd (.var 2)) (mkVec l (lift elem 5 0) (.var 4)) := by
        have h := HasType.snd (.conv hv2r (.ofSort (hmkPairTy hwf4r he5r hn4r)))
        rwa [substLift1_uncond] at h
      have hv3r : HasType env (ctx4.push (mkFin (.var 3))) (.var 3)
          (.pi (mkVec l (lift elem 5 0) (.var 4)) (.pi (mkFin (.var 5)) (lift elem 7 0))) := by
        apply HasType.var hwf4r
        simp only [ctx4, ctx3, ctx2, ctx_lookup_push_succ, ctx_lookup_push_zero, Option.map_some]
        rw [lift_lift motive 1 1 0 0 (by omega) (by omega),
          lift_lift motive 2 1 0 0 (by omega) (by omega),
          lift_lift motive 3 1 0 0 (by omega) (by omega)]
        simp [motive, lift, lift_mkVec, lift_mkFin,
          lift_lift elem 1 4 0 0 (by omega) (by omega),
          lift_lift elem 3 4 0 2 (by omega) (by omega)]
      have happ1 : HasType env (ctx4.push (mkFin (.var 3))) (.app (.var 3) (.snd (.var 2)))
          (.pi (mkFin (.var 4)) (lift elem 6 0)) := by
        have h := HasType.app hv3r hsnd
        have hsub : subst (.pi (mkFin (.var 5)) (lift elem 7 0)) (.snd (.var 2)) =
            .pi (mkFin (.var 4)) (lift elem 6 0) := by
          simp only [subst, substAt, substAt_mkFin,
            substAt_lift_same elem (.snd (.var 2)) 7 1 0 (by omega) (by omega)]
          rfl
        rwa [hsub] at h
      have hv0r : HasType env (ctx4.push (mkFin (.var 3))) (.var 0) (mkFin (.var 4)) := by
        apply HasType.var hwf4r; rw [ctx_lookup_push_zero, lift_mkFin]; rfl
      have happ2 := HasType.app happ1 hv0r
      have hsub : subst (lift elem 6 0) (.var 0) = lift elem 5 0 :=
        substAt_lift_same elem (.var 0) 6 0 0 (by omega) (by omega)
      rwa [hsub] at happ2
    have h := HasType.case hv0_4 hm5 hcl hcr
    have hsub : subst (lift elem 5 0) (.var 0) = lift elem 4 0 :=
      substAt_lift_same elem (.var 0) 5 0 0 (by omega) (by omega)
    rwa [hsub] at h
  have hstep : HasType env ctx2 step (subst (lift motive 2 1) (.succ (.var 1))) := by
    rw [hsubStep]; exact .lam hvecS (.lam hfinS hcase)
  -- Now apply `iotaNatSucc` + `betaApp` + `betaApp`!
  let recE := Expr.elimNat motive base step m
  have hrecTy : HasType env ctx recE (subst motive m) := .elimNat hm hbase hstep hm_nat
  have hiota : DefEq env ctx (subst motive (.succ m)) (.elimNat motive base step (.succ m)) (subst2 step m recE) :=
    .iotaNatSucc hm hbase hstep hm_nat
  rw [hsubM (.succ m)] at hiota
  have hsub2_step : subst2 step m recE =
      .lam (mkVec l elem (.succ m))
        (.lam (mkFin (.succ (lift m 1 0)))
          (.case (lift elem 3 0) (.fst (.var 2)) (.app (.app (lift recE 3 0) (.snd (.var 2))) (.var 0)) (.var 0))) := by
    have hs1 : substAt (lift elem 5 0) m 4 = lift elem 4 0 := substAt_lift_same elem m 5 4 0 (by omega) (by omega)
    have hs2 : substAt (lift elem 4 0) recE 3 = lift elem 3 0 := substAt_lift_same elem recE 4 3 0 (by omega) (by omega)
    have hsd1 : subst2 (mkVec l (lift elem 2 0) (.succ (.var 1))) m recE = mkVec l elem (.succ m) := by
      simp only [subst2, subst, substAt_mkVec, substAt,
        substAt_lift_same elem m 2 1 0 (by omega) (by omega)]
      change mkVec l (subst (lift elem 1 0) recE) (.succ (subst (lift m 1 0) recE)) = _
      rw [substLift1_uncond, substLift1_uncond]
    have hsd2 : substAt (substAt (mkFin (.succ (.var 2))) m 2) recE 1 = mkFin (.succ (lift m 1 0)) := by
      simp only [substAt_mkFin, substAt]
      change mkFin (.succ (substAt (lift m 2 0) recE 1)) = _
      rw [substAt_lift_same m recE 2 1 0 (by omega) (by omega)]
    simp only [step, subst2, subst, substAt, hs1, hs2]
    change Expr.lam (subst2 (mkVec l (lift elem 2 0) (.succ (.var 1))) m recE)
        (Expr.lam (substAt (substAt (mkFin (.succ (.var 2))) m 2) recE 1)
          (.case (lift elem 3 0) (.fst (.var 2)) (.app (.app (lift recE 3 0) (.snd (.var 2))) (.var 0)) (.var 0))) = _
    rw [hsd1, hsd2]
  have hvecSm : HasType env ctx (mkVec l elem (.succ m)) (.sort l) := hasType_mkVec hClosed hl he (.succ hm_nat)
  have hwfV : CtxWF env (ctx.push (mkVec l elem (.succ m))) := .cons hwf0 hvecSm
  have hfinSm : HasType env ctx (mkFin (.succ m)) (.sort 0) := hasType_mkFin (.succ hm_nat)
  have hwfF : CtxWF env (ctx.push (mkFin (.succ m))) := .cons hwf0 hfinSm
  -- Build substitution `γ_step = [recE, m, var 0, var 1, ...]` from `ctx2` to `ctx`
  have hSub2 : SubstConv env ctx ctx2 (consSubst recE (consSubst m Expr.var)) (consSubst recE (consSubst m Expr.var)) := by
    have h1 : SubstConv env ctx (ctx.push .nat) (consSubst m Expr.var) (consSubst m Expr.var) :=
      .cons (SubstConv.id hClosed hwf0) (by simpa [substs] using DefEq.refl hm_nat)
    refine .cons h1 (by rw [← subst_eq_substs]; exact .refl hrecTy)
  have hup_var : upSubst Expr.var = Expr.var := by funext i; cases i <;> rfl
  have hvecS_sub : substs vecS (consSubst recE (consSubst m Expr.var)) = mkVec l elem (.succ m) := by
    rw [← subst2_substs_up2, hup_var, hup_var, substs_var]
    simp only [vecS, subst2, subst, substAt_mkVec, substAt,
      substAt_lift_same elem m 2 1 0 (by omega) (by omega)]
    change mkVec l (subst (lift elem 1 0) recE) (.succ (subst (lift m 1 0) recE)) = _
    rw [substLift1_uncond, substLift1_uncond]
  -- Lift `hSub2` by 1 under `vecS` to substitute into `.lam finS (.case ...)`
  have hlam1_ty : HasType env (ctx.push (mkVec l elem (.succ m)))
      (.lam (mkFin (.succ (lift m 1 0)))
        (.case (lift elem 3 0) (.fst (.var 2)) (.app (.app (lift recE 3 0) (.snd (.var 2))) (.var 0)) (.var 0)))
      (.pi (mkFin (.succ (lift m 1 0))) (lift elem 2 0)) := by
    have hSub3 := hSub2.up hClosed hvecS
    have h := substs_hasType hClosed hSub3 (.lam hfinS hcase)
    have hterm : substs (.lam finS (.case (lift elem 5 0) (.fst (.var 2)) (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0)))
        (upSubst (consSubst recE (consSubst m Expr.var))) =
        .lam (mkFin (.succ (lift m 1 0)))
          (.case (lift elem 3 0) (.fst (.var 2)) (.app (.app (lift recE 3 0) (.snd (.var 2))) (.var 0)) (.var 0)) := by
      have h0 : subst2 step m recE = substs step (consSubst recE (consSubst m Expr.var)) := by
        rw [← subst2_substs_up2, hup_var, hup_var, substs_var]
      rw [hsub2_step] at h0
      simp only [step, substs] at h0
      injection h0 with _ hbody
      exact hbody.symm
    have hty : substs (.pi finS (lift elem 4 0)) (upSubst (consSubst recE (consSubst m Expr.var))) =
        .pi (mkFin (.succ (lift m 1 0))) (lift elem 2 0) := by
      have h1 : substs (lift elem 4 0) (upSubst (upSubst (consSubst recE (consSubst m Expr.var)))) = lift elem 2 0 := by
        rw [substs_lift]
        have hfn : (fun i => if i ≥ 0 then upSubst (upSubst (consSubst recE (consSubst m Expr.var))) (i + 4)
            else upSubst (upSubst (consSubst recE (consSubst m Expr.var))) i) = liftSubst 2 Expr.var := by
          funext i; simp [upSubst, consSubst, liftSubst, lift]
        rw [hfn]; change substs elem (liftSubstAt 2 0 Expr.var) = _
        rw [← lift_substs elem Expr.var 2 0, substs_var]
      have h2 : substs finS (upSubst (consSubst recE (consSubst m Expr.var))) = mkFin (.succ (lift m 1 0)) := by
        simp [finS, substs_mkFin, substs, upSubst, consSubst, liftSubst]
      simp only [substs, h1, h2]
    rwa [hvecS_sub, hterm, hty] at h
  -- First application (`cs`)
  have hbeta1 : DefEq env ctx (.pi (mkFin (.succ m)) (lift elem 1 0))
      (.app (subst2 step m recE) cs)
      (.lam (mkFin (.succ m)) (.case (lift elem 2 0) (.fst (lift cs 2 0)) (.app (.app (lift recE 2 0) (.snd (lift cs 2 0))) (.var 0)) (.var 0))) := by
    rw [hsub2_step]
    have h := DefEq.betaApp hvecSm hlam1_ty hcs
    have hsubT : subst (.pi (mkFin (.succ (lift m 1 0))) (lift elem 2 0)) cs = .pi (mkFin (.succ m)) (lift elem 1 0) := by
      simp [subst, substAt, substAt_mkFin, lift_zero,
        substAt_lift_same m cs 1 0 0 (by omega) (by omega),
        substAt_lift_same elem cs 2 1 0 (by omega) (by omega)]
    have hsubB : subst (.lam (mkFin (.succ (lift m 1 0)))
        (.case (lift elem 3 0) (.fst (.var 2)) (.app (.app (lift recE 3 0) (.snd (.var 2))) (.var 0)) (.var 0))) cs =
        .lam (mkFin (.succ m)) (.case (lift elem 2 0) (.fst (lift cs 2 0)) (.app (.app (lift recE 2 0) (.snd (lift cs 2 0))) (.var 0)) (.var 0)) := by
      simp [subst, substAt, substAt_mkFin, lift_zero,
        substAt_lift_same m cs 1 0 0 (by omega) (by omega),
        substAt_lift_same elem cs 3 2 0 (by omega) (by omega),
        substAt_lift_same recE cs 3 2 0 (by omega) (by omega)]
    rwa [hsubT, hsubB] at h
  have happ1_eq : DefEq env ctx (.pi (mkFin (.succ m)) (lift elem 1 0))
      (.app (.elimNat motive base step (.succ m)) cs)
      (.lam (mkFin (.succ m)) (.case (lift elem 2 0) (.fst (lift cs 2 0)) (.app (.app (lift recE 2 0) (.snd (lift cs 2 0))) (.var 0)) (.var 0))) := by
    have hsub : subst (.pi (mkFin (lift (.succ m) 1 0)) (lift elem 2 0)) cs = .pi (mkFin (.succ m)) (lift elem 1 0) := by
      simp [subst, substAt, substAt_mkFin, lift_zero,
        substAt_lift_same (.succ m) cs 1 0 0 (by omega) (by omega),
        substAt_lift_same elem cs 2 1 0 (by omega) (by omega)]
    have h1 := DefEq.congApp hiota (.refl hcs) (by
      rw [hsub]
      have h1_elem : HasType env (ctx.push (mkFin (.succ m))) (lift elem 1 0) (.sort l) := by
        simpa [lift] using weaken_ext hClosed (.push _ .zero) hwfF he
      exact (HasType.pi hfinSm h1_elem).isType)
    rw [hsub] at h1
    exact .trans h1 hbeta1
  -- Second application (`idx`): obtain typing of the inner `case` body by substituting `cs` into `hcase`
  have hcase_ty : HasType env (ctx.push (mkFin (.succ m)))
      (.case (lift elem 2 0) (.fst (lift cs 2 0)) (.app (.app (lift recE 2 0) (.snd (lift cs 2 0))) (.var 0)) (.var 0))
      (lift elem 1 0) := by
    have hSub3 : SubstConv env ctx ctx3 (consSubst cs (consSubst recE (consSubst m Expr.var)))
        (consSubst cs (consSubst recE (consSubst m Expr.var))) := by
      refine .cons hSub2 ?_
      rw [hvecS_sub]; exact .refl hcs
    have hfin_eq : substs finS (consSubst cs (consSubst recE (consSubst m Expr.var))) = mkFin (.succ m) := by
      simp [finS, substs_mkFin, substs, consSubst]
    have hSub4 := hSub3.up hClosed hfinS
    have h := substs_hasType hClosed hSub4 hcase
    have hterm : substs (.case (lift elem 5 0) (.fst (.var 2)) (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0))
        (upSubst (consSubst cs (consSubst recE (consSubst m Expr.var)))) =
        .case (lift elem 2 0) (.fst (lift cs 2 0)) (.app (.app (lift recE 2 0) (.snd (lift cs 2 0))) (.var 0)) (.var 0) := by
      have h5 : substs (lift elem 5 0) (upSubst (upSubst (consSubst cs (consSubst recE (consSubst m Expr.var))))) = lift elem 2 0 := by
        rw [substs_lift]
        have hfn : (fun i => if i ≥ 0 then upSubst (upSubst (consSubst cs (consSubst recE (consSubst m Expr.var)))) (i + 5)
            else upSubst (upSubst (consSubst cs (consSubst recE (consSubst m Expr.var)))) i) = liftSubst 2 Expr.var := by
          funext i; simp [upSubst, consSubst, liftSubst, lift]
        rw [hfn]; change substs elem (liftSubstAt 2 0 Expr.var) = _
        rw [← lift_substs elem Expr.var 2 0, substs_var]
      simp only [substs]
      rw [h5]
      simp [upSubst, consSubst, liftSubst, lift_lift _ 1 1 0 0 (by omega) (by omega)]
    have hty : substs (lift elem 4 0) (upSubst (consSubst cs (consSubst recE (consSubst m Expr.var)))) = lift elem 1 0 := by
      rw [substs_lift]
      have hfn : (fun i => if i ≥ 0 then upSubst (consSubst cs (consSubst recE (consSubst m Expr.var))) (i + 4)
          else upSubst (consSubst cs (consSubst recE (consSubst m Expr.var))) i) = liftSubst 1 Expr.var := by
        funext i; simp [upSubst, consSubst, liftSubst, lift]
      rw [hfn]; change substs elem (liftSubstAt 1 0 Expr.var) = _
      rw [← lift_substs elem Expr.var 1 0, substs_var]
    rwa [hfin_eq, hterm, hty] at h
  have hbeta2 : DefEq env ctx elem
      (.app (.lam (mkFin (.succ m)) (.case (lift elem 2 0) (.fst (lift cs 2 0)) (.app (.app (lift recE 2 0) (.snd (lift cs 2 0))) (.var 0)) (.var 0))) idx)
      (.case (lift elem 1 0) (.fst (lift cs 1 0)) (.app (.app (lift recE 1 0) (.snd (lift cs 1 0))) (.var 0)) idx) := by
    have h := DefEq.betaApp hfinSm hcase_ty hidx
    have hsubT : subst (lift elem 1 0) idx = elem := substLift1_uncond elem idx
    have hsubB : subst (.case (lift elem 2 0) (.fst (lift cs 2 0)) (.app (.app (lift recE 2 0) (.snd (lift cs 2 0))) (.var 0)) (.var 0)) idx =
        .case (lift elem 1 0) (.fst (lift cs 1 0)) (.app (.app (lift recE 1 0) (.snd (lift cs 1 0))) (.var 0)) idx := by
      simp only [subst, substAt, lift_zero,
        substAt_lift_same elem idx 2 1 0 (by omega) (by omega),
        substAt_lift_same cs idx 2 1 0 (by omega) (by omega),
        substAt_lift_same recE idx 2 1 0 (by omega) (by omega)]
      rfl
    rwa [hsubT, hsubB] at h
  have happ2_eq : DefEq env ctx elem
      (.app (.app (.elimNat motive base step (.succ m)) cs) idx)
      (.app (.lam (mkFin (.succ m)) (.case (lift elem 2 0) (.fst (lift cs 2 0)) (.app (.app (lift recE 2 0) (.snd (lift cs 2 0))) (.var 0)) (.var 0))) idx) := by
    have h := DefEq.congApp happ1_eq (.refl hidx) (by rw [substLift1_uncond]; exact he.isType)
    rwa [substLift1_uncond] at h
  exact .trans happ2_eq hbeta2

private theorem mkNth_defEq_inl_inr {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {l : Level}
    {elem m cs : Expr}
    (hl : l ≠ UInt64.size.toUInt64 - 1)
    (he : HasType env ctx elem (.sort l))
    (hm_nat : HasType env ctx m .nat)
    (hcs : HasType env ctx cs (mkVec l elem (.succ m))) :
    (∀ {a b x}, HasType env ctx (.inl a b x) (.sum (.unit 0) (mkFin m)) →
      HasType env ctx x (.unit 0) →
      DefEq env ctx elem (mkNth l elem (.succ m) cs (.inl a b x)) (.fst cs)) ∧
    (∀ {a b j}, HasType env ctx (.inr a b j) (.sum (.unit 0) (mkFin m)) →
      HasType env ctx j (mkFin m) →
      DefEq env ctx elem (mkNth l elem (.succ m) cs (.inr a b j)) (mkNth l elem m (.snd cs) j)) := by
  have hwf0 := hasType_ctxWF he
  have hfin_eq : DefEq env ctx (.sort 0) (mkFin (.succ m)) (.sum (.unit 0) (mkFin m)) := by
    have hwf1 : CtxWF env (ctx.push .nat) := .cons hwf0 (.nat hwf0)
    have hmF : HasType env (ctx.push .nat) (.sort 0) (.sort (0 + 1)) := .sort hwf1 (by decide)
    have hwf2 : CtxWF env ((ctx.push .nat).push (.sort 0)) := .cons hwf1 hmF
    have hv0 : HasType env ((ctx.push .nat).push (.sort 0)) (.var 0) (.sort 0) := .var hwf2 (by rw [ctx_lookup_push_zero]; rfl)
    have hst : HasType env ((ctx.push .nat).push (.sort 0)) (.sum (.unit 0) (.var 0))
        (subst (lift (.sort 0) 2 1) (.succ (.var 1))) := by
      have hmax : max (0 : Level) 0 = 0 := rfl
      simpa [subst, substAt, lift, hmax] using HasType.sum (.unit hwf2 (l := 0)) hv0
    simpa [mkFin, subst2, subst, substAt, lift_zero] using DefEq.iotaNatSucc hmF (.empty hwf0 (l := 0)) hst hm_nat
  have hvec_eq : DefEq env ctx (.sort l) (mkVec l elem (.succ m)) (.sigma elem (lift (mkVec l elem m) 1 0)) := by
    have hwf1 : CtxWF env (ctx.push .nat) := .cons hwf0 (.nat hwf0)
    have hmV : HasType env (ctx.push .nat) (.sort l) (.sort (l + 1)) := .sort hwf1 hl
    have hwf2 : CtxWF env ((ctx.push .nat).push (.sort l)) := .cons hwf1 hmV
    have he2 : HasType env ((ctx.push .nat).push (.sort l)) (lift elem 2 0) (.sort l) := by
      simpa [lift] using weaken_ext hClosed (.push _ (.push .nat .zero)) hwf2 he
    have hwf3 : CtxWF env (((ctx.push .nat).push (.sort l)).push (lift elem 2 0)) := .cons hwf2 he2
    have hv1 : HasType env (((ctx.push .nat).push (.sort l)).push (lift elem 2 0)) (.var 1) (.sort l) :=
      .var hwf3 (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
    have hst : HasType env ((ctx.push .nat).push (.sort l)) (.sigma (lift elem 2 0) (.var 1))
        (subst (lift (.sort l) 2 1) (.succ (.var 1))) := by
      have hmax : max l l = l := by simp [max]
      simpa [subst, substAt, lift, hmax] using HasType.sigma he2 hv1
    have hi := DefEq.iotaNatSucc hmV (.unit hwf0) hst hm_nat
    have hsub : subst2 (.sigma (lift elem 2 0) (.var 1)) m (mkVec l elem m) = .sigma elem (lift (mkVec l elem m) 1 0) := by
      simp only [subst2, subst, substAt]
      rw [substAt_lift_same elem m 2 1 0 (by omega) (by omega)]
      change (subst (lift elem 1 0) (mkVec l elem m)).sigma (lift (mkVec l elem m) 1 0) = _
      rw [substLift1_uncond]
    change DefEq env ctx (.sort l) (mkVec l elem (.succ m)) (subst2 (.sigma (lift elem 2 0) (.var 1)) m (mkVec l elem m)) at hi
    rwa [hsub] at hi
  have hfinm := hasType_mkFin hm_nat
  have hunit0 : HasType env ctx (.unit 0) (.sort 0) := .unit hwf0
  have hwfS : CtxWF env (ctx.push (.sum (.unit 0) (mkFin m))) := .cons hwf0 (.sum hunit0 hfinm)
  have hwfL : CtxWF env (ctx.push (.unit 0)) := .cons hwf0 hunit0
  have hwfR : CtxWF env (ctx.push (mkFin m)) := .cons hwf0 hfinm
  have hm_case : HasType env (ctx.push (.sum (.unit 0) (mkFin m))) (lift elem 1 0) (.sort l) := by
    simpa [lift] using weaken_ext hClosed (.push _ .zero) hwfS he
  have hsub1 : ∀ u, subst (lift (lift elem 1 0) 1 1) u = lift elem 1 0 := fun u => by
    rw [lift_lift elem 1 1 0 1 (by omega) (by omega)]
    exact substAt_lift_same elem u 2 0 0 (by omega) (by omega)
  have hcs_sig : HasType env ctx cs (.sigma elem (lift (mkVec l elem m) 1 0)) := .conv hcs (.ofSort hvec_eq)
  have hcl : HasType env (ctx.push (.unit 0)) (.fst (lift cs 1 0))
      (subst (lift (lift elem 1 0) 1 1) (.inl (lift (.unit 0) 1 0) (lift (mkFin m) 1 0) (.var 0))) := by
    rw [hsub1]
    have h := weaken_ext hClosed (.push _ .zero) hwfL (HasType.fst hcs_sig)
    simpa [lift] using h
  let motive := Expr.pi (mkVec l (lift elem 1 0) (.var 0)) (.pi (mkFin (.var 1)) (lift elem 3 0))
  let base := Expr.lam (mkVec l elem .zero) (.lam (mkFin .zero) (.elimEmpty (lift elem 3 0) (.var 0)))
  let step := Expr.lam (mkVec l (lift elem 2 0) (.succ (.var 1)))
    (.lam (mkFin (.succ (.var 2)))
      (.case (lift elem 5 0) (.fst (.var 2)) (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0)))
  let recE := Expr.elimNat motive base step m
  have hcr : HasType env (ctx.push (mkFin m))
      (.app (.app (lift recE 1 0) (.snd (lift cs 1 0))) (.var 0))
      (subst (lift (lift elem 1 0) 1 1) (.inr (lift (.unit 0) 1 0) (lift (mkFin m) 1 0) (.var 0))) := by
    rw [hsub1]
    have he1 : HasType env (ctx.push (mkFin m)) (lift elem 1 0) (.sort l) := by
      simpa [lift] using weaken_ext hClosed (.push _ .zero) hwfR he
    have hm1 : HasType env (ctx.push (mkFin m)) (lift m 1 0) .nat := by
      simpa [lift] using weaken_ext hClosed (.push _ .zero) hwfR hm_nat
    have hsnd : HasType env ctx (.snd cs) (mkVec l elem m) := by
      have h := HasType.snd hcs_sig; rwa [substLift1_uncond] at h
    have hsnd1 : HasType env (ctx.push (mkFin m)) (.snd (lift cs 1 0)) (mkVec l (lift elem 1 0) (lift m 1 0)) := by
      have h := weaken_ext hClosed (.push _ .zero) hwfR hsnd
      simpa [lift, lift_mkVec] using h
    have hv0 : HasType env (ctx.push (mkFin m)) (.var 0) (mkFin (lift m 1 0)) := by
      apply HasType.var hwfR; rw [ctx_lookup_push_zero, lift_mkFin]
    have hnth := hasType_mkNth hClosed hl he1 hm1 hsnd1 hv0
    have hlift_rec : lift recE 1 0 = .elimNat
        (.pi (mkVec l (lift (lift elem 1 0) 1 0) (.var 0)) (.pi (mkFin (.var 1)) (lift (lift elem 1 0) 3 0)))
        (.lam (mkVec l (lift elem 1 0) .zero) (.lam (mkFin .zero) (.elimEmpty (lift (lift elem 1 0) 3 0) (.var 0))))
        (.lam (mkVec l (lift (lift elem 1 0) 2 0) (.succ (.var 1)))
          (.lam (mkFin (.succ (.var 2)))
            (.case (lift (lift elem 1 0) 5 0) (.fst (.var 2)) (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0))))
        (lift m 1 0) := by
      have h1ne : (1 == 0) = false := rfl
      simp only [recE, motive, base, step, lift, h1ne, Bool.false_eq_true, ↓reduceIte,
        lift_mkVec, lift_mkFin,
        lift_lift elem 1 1 0 1 (by omega) (by omega),
        lift_lift elem 1 1 0 0 (by omega) (by omega),
        lift_lift elem 3 1 0 3 (by omega) (by omega),
        lift_lift elem 2 1 0 2 (by omega) (by omega),
        lift_lift elem 5 1 0 5 (by omega) (by omega),
        lift_lift elem 1 3 0 0 (by omega) (by omega),
        lift_lift elem 1 2 0 0 (by omega) (by omega),
        lift_lift elem 1 5 0 0 (by omega) (by omega)]
      rfl
    simpa [mkNth, hlift_rec] using hnth
  constructor
  · intro a b x hinl hx
    have hidx : HasType env ctx (.inl a b x) (mkFin (.succ m)) := .conv hinl (.symm (.ofSort hfin_eq))
    have hstep := mkNth_defEq_step hClosed hl he hm_nat hcs hidx
    have hbridge : DefEq env ctx (.sum (.unit 0) (mkFin m)) (.inl a b x) (.inl (.unit 0) (mkFin m) x) :=
      .congInl (.refl hx) hinl (.inl hunit0 hfinm hx)
    have hcase_eq : DefEq env ctx elem
        (.case (lift elem 1 0) (.fst (lift cs 1 0)) (.app (.app (lift recE 1 0) (.snd (lift cs 1 0))) (.var 0)) (.inl a b x))
        (.case (lift elem 1 0) (.fst (lift cs 1 0)) (.app (.app (lift recE 1 0) (.snd (lift cs 1 0))) (.var 0)) (.inl (.unit 0) (mkFin m) x)) := by
      have h := DefEq.congCase hunit0 hfinm hbridge (.refl hm_case) (.refl hcl) (.refl hcr) (by
        rw [substLift1_uncond]
        have h2 := HasType.case (.inl hunit0 hfinm hx) hm_case hcl hcr
        rwa [substLift1_uncond] at h2)
      rwa [substLift1_uncond] at h
    have hiota : DefEq env ctx elem
        (.case (lift elem 1 0) (.fst (lift cs 1 0)) (.app (.app (lift recE 1 0) (.snd (lift cs 1 0))) (.var 0)) (.inl (.unit 0) (mkFin m) x))
        (.fst cs) := by
      have h := DefEq.iotaCaseInl hunit0 hfinm hx hm_case hcl hcr
      have hsub : subst (.fst (lift cs 1 0)) x = .fst cs := by
        simp only [subst, substAt]; exact congrArg Expr.fst (substLift1_uncond cs x)
      rwa [substLift1_uncond, hsub] at h
    exact .trans hstep (.trans hcase_eq hiota)
  · intro a b j hinr hj
    have hidx : HasType env ctx (.inr a b j) (mkFin (.succ m)) := .conv hinr (.symm (.ofSort hfin_eq))
    have hstep := mkNth_defEq_step hClosed hl he hm_nat hcs hidx
    have hbridge : DefEq env ctx (.sum (.unit 0) (mkFin m)) (.inr a b j) (.inr (.unit 0) (mkFin m) j) :=
      .congInr (.refl hj) hinr (.inr hunit0 hfinm hj)
    have hcase_eq : DefEq env ctx elem
        (.case (lift elem 1 0) (.fst (lift cs 1 0)) (.app (.app (lift recE 1 0) (.snd (lift cs 1 0))) (.var 0)) (.inr a b j))
        (.case (lift elem 1 0) (.fst (lift cs 1 0)) (.app (.app (lift recE 1 0) (.snd (lift cs 1 0))) (.var 0)) (.inr (.unit 0) (mkFin m) j)) := by
      have h := DefEq.congCase hunit0 hfinm hbridge (.refl hm_case) (.refl hcl) (.refl hcr) (by
        rw [substLift1_uncond]
        have h2 := HasType.case (.inr hunit0 hfinm hj) hm_case hcl hcr
        rwa [substLift1_uncond] at h2)
      rwa [substLift1_uncond] at h
    have hiota : DefEq env ctx elem
        (.case (lift elem 1 0) (.fst (lift cs 1 0)) (.app (.app (lift recE 1 0) (.snd (lift cs 1 0))) (.var 0)) (.inr (.unit 0) (mkFin m) j))
        (mkNth l elem m (.snd cs) j) := by
      have h := DefEq.iotaCaseInr hunit0 hfinm hj hm_case hcl hcr
      have hsub : subst (.app (.app (lift recE 1 0) (.snd (lift cs 1 0))) (.var 0)) j = mkNth l elem m (.snd cs) j := by
        simp only [subst, substAt, lift_zero]
        change Expr.app (Expr.app (subst (lift recE 1 0) j) (.snd (subst (lift cs 1 0) j))) j = _
        rw [substLift1_uncond, substLift1_uncond]; rfl
      rwa [substLift1_uncond, hsub] at h
    exact .trans hstep (.trans hcase_eq hiota)

private theorem finD_eq_bot_of_ne {vn : D}
    (h : match unfoldD vn with | .atom .zero => False | .tag1 .succ _ => False | _ => True) :
    finD vn = botD := by
  let u : unitCPO.α := ()
  have h0 : finD vn = (elimNatHom (X := unitCPO) (ContHom.const unitCPO (emptyD 0))
      (sumHom (ContHom.const (PairCPO (PairCPO unitCPO Dom) Dom) (unitD 0)) ContHom.snd)).fn (u, vn) := rfl
  rw [h0, elimNatHom_unfold (X := unitCPO)]
  cases hvn : unfoldD vn with
  | atom t => cases t <;> simp_all
  | tag1 t _ => cases t <;> simp_all
  | _ => rfl

private theorem pD_sum_unfold (a b x : D) :
    pD (sumD a b) x = (pSumStep pDHom).fn ((a, b), x) := by
  rw [pD_eq_pDStep]; simp only [pDStep, sumD, unfold_fold]

private theorem pD_nthNoLen_k (l : Level) :
    ∀ k (vA vn v_cs v_i : D),
      pD (vecD l vA vn) v_cs = v_cs →
      pD vA ((nthNoLen_k k).fn (v_cs, pD (finD vn) v_i)) = (nthNoLen_k k).fn (v_cs, pD (finD vn) v_i)
  | 0, _, _, _, _, _ => pD_bot_right _
  | k + 1, vA, vn, v_cs, v_i, hpCs => by
    cases hvn : unfoldD vn with
    | tag1 t vm =>
      cases t with
      | succ =>
        have hvnS : vn = succD vm := by rw [← foldD_unfoldD vn, hvn]; rfl
        subst hvnS
        rw [finD_succ, pD_sum_unfold]
        rw [vecD_succ, pD_sigma] at hpCs
        have hfst : pD vA (fstD v_cs) = fstD v_cs := by
          have h := congrArg fstD hpCs; simpa [fstD_pairD] using h
        have hsnd : pD (vecD l vA vm) (sndD v_cs) = sndD v_cs := by
          have h := congrArg sndD hpCs; simpa [sndD_pairD, ContHom.const] using h
        cases hvi : unfoldD v_i with
        | tag1 ti x =>
          cases ti with
          | inl =>
            have h1 : (pSumStep pDHom).fn ((unitD 0, finD vm), v_i) = inlD (pD (unitD 0) x) := by
              simp [pSumStep, caseHom, tag1Hom, hvi, inlD, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, pD]
            rw [h1]
            simp only [nthNoLen_k, caseHom, inlD, unfold_fold, ContHom.comp, ContHom.fst, ContHom.snd, fstDHom]
            exact hfst
          | inr =>
            have h1 : (pSumStep pDHom).fn ((unitD 0, finD vm), v_i) = inrD (pD (finD vm) x) := by
              simp [pSumStep, caseHom, tag1Hom, hvi, inrD, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, pD]
            rw [h1]
            simp only [nthNoLen_k, caseHom, inrD, unfold_fold, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, sndDHom]
            exact pD_nthNoLen_k l k vA vm (sndD v_cs) x hsnd
          | _ =>
            have h1 : (pSumStep pDHom).fn ((unitD 0, finD vm), v_i) = botD := by
              simp [pSumStep, caseHom, ContHom.snd, hvi]
            rw [h1]; simp only [nthNoLen_k, caseHom, ContHom.snd, unfold_bot]; exact pD_bot_right vA
        | _ =>
          have h1 : (pSumStep pDHom).fn ((unitD 0, finD vm), v_i) = botD := by
            simp [pSumStep, caseHom, ContHom.snd, hvi]
          rw [h1]; simp only [nthNoLen_k, caseHom, ContHom.snd, unfold_bot]; exact pD_bot_right vA
      | _ =>
        have hfb : finD vn = botD := finD_eq_bot_of_ne (by rw [hvn]; trivial)
        rw [hfb, pD_bot_left]; simp only [nthNoLen_k, caseHom, ContHom.snd, unfold_bot]; exact pD_bot_right vA
    | atom t =>
      cases t with
      | zero =>
        have hvnZ : vn = zeroD := by rw [← foldD_unfoldD vn, hvn]; rfl
        subst hvnZ; rw [finD_zero, pD_empty]; simp only [nthNoLen_k, caseHom, ContHom.snd, unfold_bot]; exact pD_bot_right vA
      | _ =>
        have hfb : finD vn = botD := finD_eq_bot_of_ne (by rw [hvn]; trivial)
        rw [hfb, pD_bot_left]; simp only [nthNoLen_k, caseHom, ContHom.snd, unfold_bot]; exact pD_bot_right vA
    | _ =>
      have hfb : finD vn = botD := finD_eq_bot_of_ne (by rw [hvn]; trivial)
      rw [hfb, pD_bot_left]; simp only [nthNoLen_k, caseHom, ContHom.snd, unfold_bot]; exact pD_bot_right vA

theorem relTmInf_mkNth {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {l : Level}
    {A1 A2 n1 n2 cs1 cs2 i1 i2 : Expr} {vA vn v_cs v_i : D}
    (hl : l ≠ UInt64.size.toUInt64 - 1)
    (hpA : pTy vA = vA) (hpCs : pD (vecD l vA vn) v_cs = v_cs)
    (hAEq : DefEq env ctx (.sort l) A1 A2)
    (hnEq : DefEq env ctx .nat n1 n2)
    (hcsEq : DefEq env ctx (mkVec l A1 n1) cs1 cs2)
    (hiEq : DefEq env ctx (mkFin n1) i1 i2)
    (hRA : RelTyInf env ctx A1 A2 vA)
    (hRn : RelTmInf env ctx .nat n1 n2 vn)
    (hRcs : RelTmInf env ctx (mkVec l A1 n1) cs1 cs2 v_cs)
    (hRi : RelTmInf env ctx (mkFin n1) i1 i2 v_i) :
    RelTmInf env ctx A1 (mkNth l A1 n1 cs1 i1) (mkNth l A2 n2 cs2 i2) (nthNoLen v_cs v_i) := by
  have ⟨hA1, hA2⟩ := defEq_reg hClosed hAEq
  have hwf0 := hasType_ctxWF hA1
  have hRA11 := relTyInf_left_refl hClosed hpA hRA
  rw [← nthNoLen_pD_finD l vA vn v_cs v_i hpCs]
  change RelTmInf env ctx A1 (mkNth l A1 n1 cs1 i1) (mkNth l A2 n2 cs2 i2)
    (Dom.sup (fun k => (nthNoLen_k k).fn (v_cs, pD (finD vn) v_i)))
  refine relTmInf_sup _ (fun k => nthNoLen_k_mono k (v_cs, pD (finD vn) v_i)) (fun k => ?_)
  revert n1 n2 cs1 cs2 i1 i2 vn v_cs v_i
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact relTmInf_bot _ _ _ _ _
  | succ k ih =>
    intro n1 n2 cs1 cs2 i1 i2 vn v_cs v_i hpCs hnEq hcsEq hiEq hRn hRcs hRi
    have ⟨hn1, hn2⟩ := defEq_reg hClosed hnEq
    have ⟨hcs1, hcs2⟩ := defEq_reg hClosed hcsEq
    have ⟨hi1, hi2⟩ := defEq_reg hClosed hiEq
    cases hvn : unfoldD vn with
    | tag1 t vm =>
      cases t with
      | succ =>
        have hvnS : vn = succD vm := by rw [← foldD_unfoldD vn, hvn]; rfl
        subst hvnS
        obtain ⟨k1, k2, hs1, hs2, hkEq, hrk⟩ := relTmInf_succ_iff.mp hRn
        have ⟨hk1, hk2⟩ := defEq_reg hClosed hkEq
        rw [finD_succ, pD_sum_unfold]
        rw [vecD_succ, pD_sigma] at hpCs
        have hfst_p : pD vA (fstD v_cs) = fstD v_cs := by
          have h := congrArg fstD hpCs; simpa [fstD_pairD] using h
        have hsnd_p : pD (vecD l vA vm) (sndD v_cs) = sndD v_cs := by
          have h := congrArg sndD hpCs; simpa [sndD_pairD, ContHom.const] using h
        -- Build `TypedReducesTy` for `mkFin n1 ↠ .sum (.unit 0) (mkFin k1)` and `mkVec l A1 n1 ↠ .sigma A1 (lift (mkVec l A1 k1) 1 0)`
        have hfin_red1 : TypedReducesTy env ctx (mkFin n1) (.sum (.unit 0) (mkFin k1)) := by
          have h := relTyInf_mkFin hClosed hnEq hRn
          rw [finD_succ] at h
          obtain ⟨_, _, _, _, hr1, _, _, _, _, _, _⟩ := relTyInf_sum_iff.mp h
          have hfin_sub : ∀ k, subst2 (.sum (.unit 0) (.var 0)) k (mkFin k) = .sum (.unit 0) (mkFin k) :=
            fun k => by simp [subst2, subst, substAt, lift_zero]
          have hwf1 : CtxWF env (ctx.push .nat) := .cons hwf0 (.nat hwf0)
          have hmF : HasType env (ctx.push .nat) (.sort 0) (.sort (0 + 1)) := .sort hwf1 (by decide)
          have hwf2 : CtxWF env ((ctx.push .nat).push (.sort 0)) := .cons hwf1 hmF
          have hv0 : HasType env ((ctx.push .nat).push (.sort 0)) (.var 0) (.sort 0) := .var hwf2 (by rw [ctx_lookup_push_zero]; rfl)
          have hstF : HasType env ((ctx.push .nat).push (.sort 0)) (.sum (.unit 0) (.var 0))
              (subst (lift (.sort 0) 2 1) (.succ (.var 1))) := by
            have hmax : max (0 : Level) 0 = 0 := rfl
            simpa [subst, substAt, lift, hmax] using HasType.sum (.unit hwf2 (l := 0)) hv0
          refine ⟨?_, .ofSort (l := 0) ?_⟩
          · rcases hs1.1 with hr | ⟨m, hm0, hr, rfl⟩
            · exact (Reduces.congElimNat hr).trans (by rw [← hfin_sub k1]; exact .single .iotaNatSucc)
            · exact (Reduces.congElimNat hr).trans (by rw [← hfin_sub _]; exact .single (.iotaNatLitSucc hm0))
          · exact .trans (defEq_mkFin_uncond hClosed hs1.2)
              (by simpa [mkFin, subst2, subst, substAt, lift_zero] using DefEq.iotaNatSucc hmF (.empty hwf0 (l := 0)) hstF hk1)
        have hvec_red1 : TypedReducesTy env ctx (mkVec l A1 n1) (.sigma A1 (lift (mkVec l A1 k1) 1 0)) := by
          have hwf1 : CtxWF env (ctx.push .nat) := .cons hwf0 (.nat hwf0)
          have hmV : HasType env (ctx.push .nat) (.sort l) (.sort (l + 1)) := .sort hwf1 hl
          have hwf2 : CtxWF env ((ctx.push .nat).push (.sort l)) := .cons hwf1 hmV
          have hA1_2 : HasType env ((ctx.push .nat).push (.sort l)) (lift A1 2 0) (.sort l) := by
            simpa [lift] using weaken_ext hClosed (.push _ (.push .nat .zero)) hwf2 hA1
          have hwf3 : CtxWF env (((ctx.push .nat).push (.sort l)).push (lift A1 2 0)) := .cons hwf2 hA1_2
          have hv1 : HasType env (((ctx.push .nat).push (.sort l)).push (lift A1 2 0)) (.var 1) (.sort l) :=
            .var hwf3 (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
          have hstV : HasType env ((ctx.push .nat).push (.sort l)) (.sigma (lift A1 2 0) (.var 1))
              (subst (lift (.sort l) 2 1) (.succ (.var 1))) := by
            have hmax : max l l = l := by simp [max]
            simpa [subst, substAt, lift, hmax] using HasType.sigma hA1_2 hv1
          have hsub : subst2 (.sigma (lift A1 2 0) (.var 1)) k1 (mkVec l A1 k1) = .sigma A1 (lift (mkVec l A1 k1) 1 0) := by
            simp only [subst2, subst, substAt]
            rw [substAt_lift_same A1 k1 2 1 0 (by omega) (by omega)]
            change (subst (lift A1 1 0) (mkVec l A1 k1)).sigma (lift (mkVec l A1 k1) 1 0) = _
            rw [substLift1_uncond]
          refine ⟨?_, .ofSort (l := l) ?_⟩
          · rcases hs1.1 with hr | ⟨m, hm0, hr, rfl⟩
            · exact (Reduces.congElimNat hr).trans (by rw [← hsub]; exact .single .iotaNatSucc)
            · exact (Reduces.congElimNat hr).trans (by rw [← hsub]; exact .single (.iotaNatLitSucc hm0))
          · have hi := DefEq.iotaNatSucc hmV (.unit hwf0) hstV hk1
            change DefEq env ctx (.sort l) (mkVec l A1 (.succ k1)) (subst2 (.sigma (lift A1 2 0) (.var 1)) k1 (mkVec l A1 k1)) at hi
            rw [hsub] at hi
            exact .trans (defEq_mkVec_uncond hClosed hl (.refl hA1) hs1.2) hi
        have hfin_eq2 : DefEq env ctx (.sort 0) (mkFin (.succ k2)) (.sum (.unit 0) (mkFin k2)) := by
          have hwf1 : CtxWF env (ctx.push .nat) := .cons hwf0 (.nat hwf0)
          have hmF : HasType env (ctx.push .nat) (.sort 0) (.sort (0 + 1)) := .sort hwf1 (by decide)
          have hwf2 : CtxWF env ((ctx.push .nat).push (.sort 0)) := .cons hwf1 hmF
          have hv0 : HasType env ((ctx.push .nat).push (.sort 0)) (.var 0) (.sort 0) := .var hwf2 (by rw [ctx_lookup_push_zero]; rfl)
          have hstF : HasType env ((ctx.push .nat).push (.sort 0)) (.sum (.unit 0) (.var 0))
              (subst (lift (.sort 0) 2 1) (.succ (.var 1))) := by
            have hmax : max (0 : Level) 0 = 0 := rfl
            simpa [subst, substAt, lift, hmax] using HasType.sum (.unit hwf2 (l := 0)) hv0
          simpa [mkFin, subst2, subst, substAt, lift_zero] using DefEq.iotaNatSucc hmF (.empty hwf0 (l := 0)) hstF hk2
        have hvec_eq2 : DefEq env ctx (.sort l) (mkVec l A2 (.succ k2)) (.sigma A2 (lift (mkVec l A2 k2) 1 0)) := by
          have hwf1 : CtxWF env (ctx.push .nat) := .cons hwf0 (.nat hwf0)
          have hmV : HasType env (ctx.push .nat) (.sort l) (.sort (l + 1)) := .sort hwf1 hl
          have hwf2 : CtxWF env ((ctx.push .nat).push (.sort l)) := .cons hwf1 hmV
          have hA2_2 : HasType env ((ctx.push .nat).push (.sort l)) (lift A2 2 0) (.sort l) := by
            simpa [lift] using weaken_ext hClosed (.push _ (.push .nat .zero)) hwf2 hA2
          have hwf3 : CtxWF env (((ctx.push .nat).push (.sort l)).push (lift A2 2 0)) := .cons hwf2 hA2_2
          have hv1 : HasType env (((ctx.push .nat).push (.sort l)).push (lift A2 2 0)) (.var 1) (.sort l) :=
            .var hwf3 (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
          have hstV : HasType env ((ctx.push .nat).push (.sort l)) (.sigma (lift A2 2 0) (.var 1))
              (subst (lift (.sort l) 2 1) (.succ (.var 1))) := by
            have hmax : max l l = l := by simp [max]
            simpa [subst, substAt, lift, hmax] using HasType.sigma hA2_2 hv1
          have hi := DefEq.iotaNatSucc hmV (.unit hwf0) hstV hk2
          have hsub : subst2 (.sigma (lift A2 2 0) (.var 1)) k2 (mkVec l A2 k2) = .sigma A2 (lift (mkVec l A2 k2) 1 0) := by
            simp only [subst2, subst, substAt]
            rw [substAt_lift_same A2 k2 2 1 0 (by omega) (by omega)]
            change (subst (lift A2 1 0) (mkVec l A2 k2)).sigma (lift (mkVec l A2 k2) 1 0) = _
            rw [substLift1_uncond]
          change DefEq env ctx (.sort l) (mkVec l A2 (.succ k2)) (subst2 (.sigma (lift A2 2 0) (.var 1)) k2 (mkVec l A2 k2)) at hi
          rwa [hsub] at hi
        cases hvi : unfoldD v_i with
        | tag1 ti x =>
          cases ti with
          | inl =>
            have h1 : (pSumStep pDHom).fn ((unitD 0, finD vm), v_i) = inlD (pD (unitD 0) x) := by
              simp [pSumStep, caseHom, tag1Hom, hvi, inlD, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, pD]
            rw [h1]
            simp only [nthNoLen_k, caseHom, inlD, unfold_fold, ContHom.comp, ContHom.fst, ContHom.snd, fstDHom]
            have hvi_eq : v_i = inlD x := by rw [← foldD_unfoldD v_i, hvi]; rfl
            rw [hvi_eq] at hRi
            obtain ⟨a1, b1, x1, a2, b2, x2, hri1, hri2, hxEq, _⟩ :=
              relTmInf_inl_iff.mp hRi .zero hwf0 _ _ (by simpa [lift_zero] using hfin_red1)
            simp only [lift_zero] at hri1 hri2
            have hfst_rel : RelTmInf env ctx A1 (.fst cs1) (.fst cs2) (fstD v_cs) :=
              relTmInf_fstD hwf0 hRcs hvec_red1
            have hfst_eq : DefEq env ctx A1 (.fst cs1) (.fst cs2) :=
              .congFst (.conv hcsEq hvec_red1.2)
            have hcs1_s : HasType env ctx cs1 (mkVec l A1 (.succ k1)) :=
              .conv hcs1 (.ofSort (defEq_mkVec_uncond hClosed hl (.refl hA1) hs1.2))
            have hcs2_s : HasType env ctx cs2 (mkVec l A2 (.succ k2)) :=
              .conv hcs2 (.ofSort (defEq_mkVec_uncond hClosed hl hAEq (.trans hnEq hs2.2)))
            have heq1 : DefEq env ctx A1 (mkNth l A1 n1 cs1 i1) (.fst cs1) := by
              have h1a := defEq_mkNth_uncond hClosed hl (.refl hA1) hs1.2 (.refl hcs1)
                (.conv hri1.2 (.symm hfin_red1.2))
              have h1b := (mkNth_defEq_inl_inr hClosed hl hA1 hk1 hcs1_s).1 (defEq_reg hClosed hri1.2).2 (defEq_reg hClosed hxEq).1
              exact .trans h1a h1b
            have heq2 : DefEq env ctx A1 (mkNth l A2 n2 cs2 i2) (.fst cs2) := by
              have hfin12 : DefEq env ctx (.sort 0) (mkFin n1) (mkFin (.succ k2)) :=
                defEq_mkFin_uncond hClosed (.trans hnEq hs2.2)
              have hri2_2 : DefEq env ctx (.sum (.unit 0) (mkFin k2)) i2 (.inl a2 b2 x2) :=
                .conv hri2.2 (.trans (.symm hfin_red1.2) (.trans (.ofSort hfin12) (.ofSort hfin_eq2)))
              have h2a := defEq_mkNth_uncond hClosed hl (.refl hA2) hs2.2 (.refl (.conv hcs2 (.ofSort (defEq_mkVec_uncond hClosed hl hAEq hnEq))))
                (.conv hri2_2 (.symm (.ofSort (.trans (defEq_mkFin_uncond hClosed hs2.2) hfin_eq2))))
              have h2b := (mkNth_defEq_inl_inr hClosed hl hA2 hk2 hcs2_s).1 (defEq_reg hClosed hri2_2).2 (defEq_reg hClosed hxEq).2
              exact .conv (.trans h2a h2b) (.symm (.ofSort hAEq))
            have hL := relTmInf_reduces_left hClosed hfst_p hRA11
              (mkNth_reduces_inl l hs1.1 hri1.1) heq1 hfst_eq hfst_rel
            exact relTmInf_reduces_right hClosed hpA hfst_p hRA11
              (mkNth_reduces_inl l hs2.1 hri2.1) heq2 (.trans heq1 hfst_eq) hL
          | inr =>
            have h1 : (pSumStep pDHom).fn ((unitD 0, finD vm), v_i) = inrD (pD (finD vm) x) := by
              simp [pSumStep, caseHom, tag1Hom, hvi, inrD, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, pD]
            rw [h1]
            simp only [nthNoLen_k, caseHom, inrD, unfold_fold, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, sndDHom]
            have hvi_eq : v_i = inrD x := by rw [← foldD_unfoldD v_i, hvi]; rfl
            rw [hvi_eq] at hRi
            obtain ⟨a1, b1, j1, a2, b2, j2, hri1, hri2, hjEq, hrj⟩ :=
              relTmInf_inr_iff.mp hRi .zero hwf0 _ _ (by simpa [lift_zero] using hfin_red1)
            simp only [lift_zero] at hri1 hri2
            have hsnd_rel : RelTmInf env ctx (mkVec l A1 k1) (.snd cs1) (.snd cs2) (sndD v_cs) := by
              have h := relTmInf_sndD hwf0 hRcs hvec_red1
              rwa [substLift1_uncond] at h
            have hsnd_eq : DefEq env ctx (mkVec l A1 k1) (.snd cs1) (.snd cs2) := by
              have h := DefEq.congSnd (.conv hcsEq hvec_red1.2) (by
                rw [substLift1_uncond, substLift1_uncond]
                exact (hasType_mkVec hClosed hl hA1 hk1).isType)
              rwa [substLift1_uncond] at h
            have hih := ih hsnd_p hkEq hsnd_eq hjEq hrk hsnd_rel hrj
            have hih_eq : DefEq env ctx A1 (mkNth l A1 k1 (.snd cs1) j1) (mkNth l A2 k2 (.snd cs2) j2) :=
              defEq_mkNth_uncond hClosed hl hAEq hkEq hsnd_eq hjEq
            have hcs1_s : HasType env ctx cs1 (mkVec l A1 (.succ k1)) :=
              .conv hcs1 (.ofSort (defEq_mkVec_uncond hClosed hl (.refl hA1) hs1.2))
            have hcs2_s : HasType env ctx cs2 (mkVec l A2 (.succ k2)) :=
              .conv hcs2 (.ofSort (defEq_mkVec_uncond hClosed hl hAEq (.trans hnEq hs2.2)))
            have heq1 : DefEq env ctx A1 (mkNth l A1 n1 cs1 i1) (mkNth l A1 k1 (.snd cs1) j1) := by
              have h1a := defEq_mkNth_uncond hClosed hl (.refl hA1) hs1.2 (.refl hcs1)
                (.conv hri1.2 (.symm hfin_red1.2))
              have h1b := (mkNth_defEq_inl_inr hClosed hl hA1 hk1 hcs1_s).2 (defEq_reg hClosed hri1.2).2 (defEq_reg hClosed hjEq).1
              exact .trans h1a h1b
            have heq2 : DefEq env ctx A1 (mkNth l A2 n2 cs2 i2) (mkNth l A2 k2 (.snd cs2) j2) := by
              have hfin12 : DefEq env ctx (.sort 0) (mkFin n1) (mkFin (.succ k2)) :=
                defEq_mkFin_uncond hClosed (.trans hnEq hs2.2)
              have hri2_2 : DefEq env ctx (.sum (.unit 0) (mkFin k2)) i2 (.inr a2 b2 j2) :=
                .conv hri2.2 (.trans (.symm hfin_red1.2) (.trans (.ofSort hfin12) (.ofSort hfin_eq2)))
              have h2a := defEq_mkNth_uncond hClosed hl (.refl hA2) hs2.2 (.refl (.conv hcs2 (.ofSort (defEq_mkVec_uncond hClosed hl hAEq hnEq))))
                (.conv hri2_2 (.symm (.ofSort (.trans (defEq_mkFin_uncond hClosed hs2.2) hfin_eq2))))
              have hj2 : HasType env ctx j2 (mkFin k2) :=
                .conv (defEq_reg hClosed hjEq).2 (.ofSort (defEq_mkFin_uncond hClosed hkEq))
              have h2b := (mkNth_defEq_inl_inr hClosed hl hA2 hk2 hcs2_s).2 (defEq_reg hClosed hri2_2).2 hj2
              exact .conv (.trans h2a h2b) (.symm (.ofSort hAEq))
            have hp_ih := pD_nthNoLen_k l k vA vm (sndD v_cs) x hsnd_p
            have hL := relTmInf_reduces_left hClosed hp_ih hRA11
              (mkNth_reduces_inr l hs1.1 hri1.1) heq1 hih_eq hih
            exact relTmInf_reduces_right hClosed hpA hp_ih hRA11
              (mkNth_reduces_inr l hs2.1 hri2.1) heq2 (.trans heq1 hih_eq) hL
          | _ =>
            have h1 : (pSumStep pDHom).fn ((unitD 0, finD vm), v_i) = botD := by simp [pSumStep, caseHom, ContHom.snd, hvi]
            rw [h1]; simp only [nthNoLen_k, caseHom, ContHom.snd, unfold_bot]; exact relTmInf_bot _ _ _ _ _
        | _ =>
          have h1 : (pSumStep pDHom).fn ((unitD 0, finD vm), v_i) = botD := by simp [pSumStep, caseHom, ContHom.snd, hvi]
          rw [h1]; simp only [nthNoLen_k, caseHom, ContHom.snd, unfold_bot]; exact relTmInf_bot _ _ _ _ _
      | _ =>
        have hfb : finD vn = botD := finD_eq_bot_of_ne (by rw [hvn]; trivial)
        rw [hfb, pD_bot_left]; simp only [nthNoLen_k, caseHom, ContHom.snd, unfold_bot]; exact relTmInf_bot _ _ _ _ _
    | atom t =>
      cases t with
      | zero =>
        have hvnZ : vn = zeroD := by rw [← foldD_unfoldD vn, hvn]; rfl
        subst hvnZ; rw [finD_zero, pD_empty]; simp only [nthNoLen_k, caseHom, ContHom.snd, unfold_bot]; exact relTmInf_bot _ _ _ _ _
      | _ =>
        have hfb : finD vn = botD := finD_eq_bot_of_ne (by rw [hvn]; trivial)
        rw [hfb, pD_bot_left]; simp only [nthNoLen_k, caseHom, ContHom.snd, unfold_bot]; exact relTmInf_bot _ _ _ _ _
    | _ =>
      have hfb : finD vn = botD := finD_eq_bot_of_ne (by rw [hvn]; trivial)
      rw [hfb, pD_bot_left]; simp only [nthNoLen_k, caseHom, ContHom.snd, unfold_bot]; exact relTmInf_bot _ _ _ _ _

private theorem nthNoLen_k_bot_left : ∀ k (v_i : D), (nthNoLen_k k).fn (botD, v_i) = botD
  | 0, _ => rfl
  | k + 1, v_i => by
    simp only [nthNoLen_k, caseHom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, fstDHom, sndDHom]
    cases unfoldD v_i with
    | tag1 t x =>
      cases t with
      | inl => simp [fstD, RawF.fstF, unfold_bot]
      | inr =>
        have hs : sndD botD = botD := by simp [sndD, RawF.sndF, unfold_bot]
        rw [hs]; exact nthNoLen_k_bot_left k x
      | _ => rfl
    | _ => rfl

/-- Generalized `relTmInf_mkNth` allowing definitionally equal type/length annotations `A1', A2', n1', n2'`
    whose lengths are related to `n1, n2` up to `vecLenD v_cs` (as supplied by `relTmInf_supf_iff`). -/
theorem relTmInf_mkNth_annot {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {l : Level}
    {A1 A2 A1' A2' n1 n2 n1' n2' cs1 cs2 i1 i2 : Expr} {vA vn v_cs v_i : D}
    (hl : l ≠ UInt64.size.toUInt64 - 1)
    (hpA : pTy vA = vA) (hpCs : pD (vecD l vA vn) v_cs = v_cs)
    (hAEq : DefEq env ctx (.sort l) A1 A2)
    (hA1' : DefEq env ctx (.sort l) A1' A1)
    (hA2' : DefEq env ctx (.sort l) A2' A2)
    (hnEq : DefEq env ctx .nat n1 n2)
    (hn1' : DefEq env ctx .nat n1' n1)
    (hn2' : DefEq env ctx .nat n2' n2)
    (hcsEq : DefEq env ctx (mkVec l A1 n1) cs1 cs2)
    (hiEq : DefEq env ctx (mkFin n1) i1 i2)
    (hRA : RelTyInf env ctx A1 A2 vA)
    (hRn : RelTmInf env ctx .nat n1 n2 vn)
    (hRn1' : RelTmInf env ctx .nat n1' n1 (vecLenD v_cs))
    (hRn2' : RelTmInf env ctx .nat n2' n2 (vecLenD v_cs))
    (hRcs : RelTmInf env ctx (mkVec l A1 n1) cs1 cs2 v_cs)
    (hRi : RelTmInf env ctx (mkFin n1) i1 i2 v_i) :
    RelTmInf env ctx A1 (mkNth l A1' n1' cs1 i1) (mkNth l A2' n2' cs2 i2) (nthNoLen v_cs v_i) := by
  have ⟨hA1, hA2⟩ := defEq_reg hClosed hAEq
  have ⟨hA1'_ty, _⟩ := defEq_reg hClosed hA1'
  have ⟨hA2'_ty, _⟩ := defEq_reg hClosed hA2'
  have hwf0 := hasType_ctxWF hA1
  have hRA11 := relTyInf_left_refl hClosed hpA hRA
  rw [← nthNoLen_pD_finD l vA vn v_cs v_i hpCs]
  change RelTmInf env ctx A1 (mkNth l A1' n1' cs1 i1) (mkNth l A2' n2' cs2 i2)
    (Dom.sup (fun k => (nthNoLen_k k).fn (v_cs, pD (finD vn) v_i)))
  refine relTmInf_sup _ (fun k => nthNoLen_k_mono k (v_cs, pD (finD vn) v_i)) (fun k => ?_)
  revert n1 n2 n1' n2' cs1 cs2 i1 i2 vn v_cs v_i
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact relTmInf_bot _ _ _ _ _
  | succ k ih =>
    intro n1 n2 n1' n2' cs1 cs2 i1 i2 vn v_cs v_i hpCs hnEq hn1' hn2' hcsEq hiEq hRn hRn1' hRn2' hRcs hRi
    have ⟨hn1, hn2⟩ := defEq_reg hClosed hnEq
    have ⟨hcs1, hcs2⟩ := defEq_reg hClosed hcsEq
    have ⟨hi1, hi2⟩ := defEq_reg hClosed hiEq
    cases hvcs : unfoldD v_cs with
    | pair v_hd v_tl hne =>
      have hvlen : vecLenD v_cs = succD (vecLenD v_tl) := by rw [vecLenD_unfold, hvcs]
      rw [hvlen] at hRn1' hRn2'
      cases hvn : unfoldD vn with
      | tag1 t vm =>
        cases t with
        | succ =>
          have hvnS : vn = succD vm := by rw [← foldD_unfoldD vn, hvn]; rfl
          subst hvnS
          obtain ⟨k1, k2, hs1, hs2, hkEq, hrk⟩ := relTmInf_succ_iff.mp hRn
          obtain ⟨k1', k1a, hs1', hs1a, hk1', hrk1'⟩ := relTmInf_succ_iff.mp hRn1'
          obtain ⟨k2', k2a, hs2', hs2a, hk2', hrk2'⟩ := relTmInf_succ_iff.mp hRn2'
          have hdk1 := typedReducesToSucc_det hs1 hs1a; subst hdk1
          have hdk2 := typedReducesToSucc_det hs2 hs2a; subst hdk2
          have ⟨hk1, hk2⟩ := defEq_reg hClosed hkEq
          have ⟨hk1'_ty, _⟩ := defEq_reg hClosed hk1'
          have ⟨hk2'_ty, _⟩ := defEq_reg hClosed hk2'
          rw [finD_succ, pD_sum_unfold]
          rw [vecD_succ, pD_sigma] at hpCs
          have hfst_p : pD vA (fstD v_cs) = fstD v_cs := by
            have h := congrArg fstD hpCs; simpa [fstD_pairD] using h
          have hsnd_p : pD (vecD l vA vm) (sndD v_cs) = sndD v_cs := by
            have h := congrArg sndD hpCs; simpa [sndD_pairD, ContHom.const] using h
          have hsnd_eq_tl : sndD v_cs = v_tl := by simp [sndD, RawF.sndF, hvcs]
          have hfin_red1 : TypedReducesTy env ctx (mkFin n1) (.sum (.unit 0) (mkFin k1)) := by
            have hfin_sub : ∀ k, subst2 (.sum (.unit 0) (.var 0)) k (mkFin k) = .sum (.unit 0) (mkFin k) :=
              fun k => by simp [subst2, subst, substAt, lift_zero]
            have hwf1 : CtxWF env (ctx.push .nat) := .cons hwf0 (.nat hwf0)
            have hmF : HasType env (ctx.push .nat) (.sort 0) (.sort (0 + 1)) := .sort hwf1 (by decide)
            have hwf2 : CtxWF env ((ctx.push .nat).push (.sort 0)) := .cons hwf1 hmF
            have hv0 : HasType env ((ctx.push .nat).push (.sort 0)) (.var 0) (.sort 0) := .var hwf2 (by rw [ctx_lookup_push_zero]; rfl)
            have hstF : HasType env ((ctx.push .nat).push (.sort 0)) (.sum (.unit 0) (.var 0))
                (subst (lift (.sort 0) 2 1) (.succ (.var 1))) := by
              have hmax : max (0 : Level) 0 = 0 := rfl
              simpa [subst, substAt, lift, hmax] using HasType.sum (.unit hwf2 (l := 0)) hv0
            refine ⟨?_, .ofSort (l := 0) ?_⟩
            · rcases hs1.1 with hr | ⟨m, hm0, hr, rfl⟩
              · exact (Reduces.congElimNat hr).trans (by rw [← hfin_sub k1]; exact .single .iotaNatSucc)
              · exact (Reduces.congElimNat hr).trans (by rw [← hfin_sub _]; exact .single (.iotaNatLitSucc hm0))
            · exact .trans (defEq_mkFin_uncond hClosed hs1.2)
                (by simpa [mkFin, subst2, subst, substAt, lift_zero] using DefEq.iotaNatSucc hmF (.empty hwf0 (l := 0)) hstF hk1)
          have hvec_red1 : TypedReducesTy env ctx (mkVec l A1 n1) (.sigma A1 (lift (mkVec l A1 k1) 1 0)) := by
            have hwf1 : CtxWF env (ctx.push .nat) := .cons hwf0 (.nat hwf0)
            have hmV : HasType env (ctx.push .nat) (.sort l) (.sort (l + 1)) := .sort hwf1 hl
            have hwf2 : CtxWF env ((ctx.push .nat).push (.sort l)) := .cons hwf1 hmV
            have hA1_2 : HasType env ((ctx.push .nat).push (.sort l)) (lift A1 2 0) (.sort l) := by
              simpa [lift] using weaken_ext hClosed (.push _ (.push .nat .zero)) hwf2 hA1
            have hwf3 : CtxWF env (((ctx.push .nat).push (.sort l)).push (lift A1 2 0)) := .cons hwf2 hA1_2
            have hv1 : HasType env (((ctx.push .nat).push (.sort l)).push (lift A1 2 0)) (.var 1) (.sort l) :=
              .var hwf3 (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
            have hstV : HasType env ((ctx.push .nat).push (.sort l)) (.sigma (lift A1 2 0) (.var 1))
                (subst (lift (.sort l) 2 1) (.succ (.var 1))) := by
              have hmax : max l l = l := by simp [max]
              simpa [subst, substAt, lift, hmax] using HasType.sigma hA1_2 hv1
            have hsub : subst2 (.sigma (lift A1 2 0) (.var 1)) k1 (mkVec l A1 k1) = .sigma A1 (lift (mkVec l A1 k1) 1 0) := by
              simp only [subst2, subst, substAt]
              rw [substAt_lift_same A1 k1 2 1 0 (by omega) (by omega)]
              change (subst (lift A1 1 0) (mkVec l A1 k1)).sigma (lift (mkVec l A1 k1) 1 0) = _
              rw [substLift1_uncond]
            refine ⟨?_, .ofSort (l := l) ?_⟩
            · rcases hs1.1 with hr | ⟨m, hm0, hr, rfl⟩
              · exact (Reduces.congElimNat hr).trans (by rw [← hsub]; exact .single .iotaNatSucc)
              · exact (Reduces.congElimNat hr).trans (by rw [← hsub]; exact .single (.iotaNatLitSucc hm0))
            · have hi := DefEq.iotaNatSucc hmV (.unit hwf0) hstV hk1
              change DefEq env ctx (.sort l) (mkVec l A1 (.succ k1)) (subst2 (.sigma (lift A1 2 0) (.var 1)) k1 (mkVec l A1 k1)) at hi
              rw [hsub] at hi
              exact .trans (defEq_mkVec_uncond hClosed hl (.refl hA1) hs1.2) hi
          have hfin_eq2 : DefEq env ctx (.sort 0) (mkFin (.succ k2)) (.sum (.unit 0) (mkFin k2)) := by
            have hwf1 : CtxWF env (ctx.push .nat) := .cons hwf0 (.nat hwf0)
            have hmF : HasType env (ctx.push .nat) (.sort 0) (.sort (0 + 1)) := .sort hwf1 (by decide)
            have hwf2 : CtxWF env ((ctx.push .nat).push (.sort 0)) := .cons hwf1 hmF
            have hv0 : HasType env ((ctx.push .nat).push (.sort 0)) (.var 0) (.sort 0) := .var hwf2 (by rw [ctx_lookup_push_zero]; rfl)
            have hstF : HasType env ((ctx.push .nat).push (.sort 0)) (.sum (.unit 0) (.var 0))
                (subst (lift (.sort 0) 2 1) (.succ (.var 1))) := by
              have hmax : max (0 : Level) 0 = 0 := rfl
              simpa [subst, substAt, lift, hmax] using HasType.sum (.unit hwf2 (l := 0)) hv0
            simpa [mkFin, subst2, subst, substAt, lift_zero] using DefEq.iotaNatSucc hmF (.empty hwf0 (l := 0)) hstF hk2
          have hbridge1 : DefEq env ctx A1 (mkNth l A1' n1' cs1 i1) (mkNth l A1 n1 cs1 i1) :=
            .conv (defEq_mkNth_uncond hClosed hl hA1' hn1'
              (.refl (.conv hcs1 (.symm (.ofSort (defEq_mkVec_uncond hClosed hl hA1' hn1')))))
              (.refl (.conv hi1 (.symm (.ofSort (defEq_mkFin_uncond hClosed hn1'))))))
              (.ofSort hA1')
          have hbridge2 : DefEq env ctx A1 (mkNth l A2' n2' cs2 i2) (mkNth l A2 n2 cs2 i2) := by
            have hcs2_ty : HasType env ctx cs2 (mkVec l A2 n2) :=
              .conv hcs2 (.ofSort (defEq_mkVec_uncond hClosed hl hAEq hnEq))
            have hi2_ty : HasType env ctx i2 (mkFin n2) :=
              .conv hi2 (.ofSort (defEq_mkFin_uncond hClosed hnEq))
            have h := defEq_mkNth_uncond hClosed hl hA2' hn2'
              (.refl (.conv hcs2_ty (.symm (.ofSort (defEq_mkVec_uncond hClosed hl hA2' hn2')))))
              (.refl (.conv hi2_ty (.symm (.ofSort (defEq_mkFin_uncond hClosed hn2')))))
            exact .conv h (.trans (.ofSort hA2') (.symm (.ofSort hAEq)))
          cases hvi : unfoldD v_i with
          | tag1 ti x =>
            cases ti with
            | inl =>
              have h1 : (pSumStep pDHom).fn ((unitD 0, finD vm), v_i) = inlD (pD (unitD 0) x) := by
                simp [pSumStep, caseHom, tag1Hom, hvi, inlD, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, pD]
              rw [h1]
              simp only [nthNoLen_k, caseHom, inlD, unfold_fold, ContHom.comp, ContHom.fst, ContHom.snd, fstDHom]
              have hvi_eq : v_i = inlD x := by rw [← foldD_unfoldD v_i, hvi]; rfl
              rw [hvi_eq] at hRi
              obtain ⟨a1, b1, x1, a2, b2, x2, hri1, hri2, hxEq, _⟩ :=
                relTmInf_inl_iff.mp hRi .zero hwf0 _ _ (by simpa [lift_zero] using hfin_red1)
              simp only [lift_zero] at hri1 hri2
              have hfst_rel : RelTmInf env ctx A1 (.fst cs1) (.fst cs2) (fstD v_cs) :=
                relTmInf_fstD hwf0 hRcs hvec_red1
              have hfst_eq : DefEq env ctx A1 (.fst cs1) (.fst cs2) :=
                .congFst (.conv hcsEq hvec_red1.2)
              have hcs1_s : HasType env ctx cs1 (mkVec l A1 (.succ k1)) :=
                .conv hcs1 (.ofSort (defEq_mkVec_uncond hClosed hl (.refl hA1) hs1.2))
              have hcs2_s : HasType env ctx cs2 (mkVec l A2 (.succ k2)) :=
                .conv hcs2 (.ofSort (defEq_mkVec_uncond hClosed hl hAEq (.trans hnEq hs2.2)))
              have heq1 : DefEq env ctx A1 (mkNth l A1' n1' cs1 i1) (.fst cs1) := by
                have h1a := defEq_mkNth_uncond hClosed hl (.refl hA1) hs1.2 (.refl hcs1)
                  (.conv hri1.2 (.symm hfin_red1.2))
                have h1b := (mkNth_defEq_inl_inr hClosed hl hA1 hk1 hcs1_s).1 (defEq_reg hClosed hri1.2).2 (defEq_reg hClosed hxEq).1
                exact .trans hbridge1 (.trans h1a h1b)
              have heq2 : DefEq env ctx A1 (mkNth l A2' n2' cs2 i2) (.fst cs2) := by
                have hfin12 : DefEq env ctx (.sort 0) (mkFin n1) (mkFin (.succ k2)) :=
                  defEq_mkFin_uncond hClosed (.trans hnEq hs2.2)
                have hri2_2 : DefEq env ctx (.sum (.unit 0) (mkFin k2)) i2 (.inl a2 b2 x2) :=
                  .conv hri2.2 (.trans (.symm hfin_red1.2) (.trans (.ofSort hfin12) (.ofSort hfin_eq2)))
                have h2a := defEq_mkNth_uncond hClosed hl (.refl hA2) hs2.2 (.refl (.conv hcs2 (.ofSort (defEq_mkVec_uncond hClosed hl hAEq hnEq))))
                  (.conv hri2_2 (.symm (.ofSort (.trans (defEq_mkFin_uncond hClosed hs2.2) hfin_eq2))))
                have h2b := (mkNth_defEq_inl_inr hClosed hl hA2 hk2 hcs2_s).1 (defEq_reg hClosed hri2_2).2 (defEq_reg hClosed hxEq).2
                exact .trans hbridge2 (.conv (.trans h2a h2b) (.symm (.ofSort hAEq)))
              have hL := relTmInf_reduces_left hClosed hfst_p hRA11
                (mkNth_reduces_inl l hs1'.1 hri1.1) heq1 hfst_eq hfst_rel
              exact relTmInf_reduces_right hClosed hpA hfst_p hRA11
                (mkNth_reduces_inl l hs2'.1 hri2.1) heq2 (.trans heq1 hfst_eq) hL
            | inr =>
              have h1 : (pSumStep pDHom).fn ((unitD 0, finD vm), v_i) = inrD (pD (finD vm) x) := by
                simp [pSumStep, caseHom, tag1Hom, hvi, inrD, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, pD]
              rw [h1]
              simp only [nthNoLen_k, caseHom, inrD, unfold_fold, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, sndDHom]
              have hvi_eq : v_i = inrD x := by rw [← foldD_unfoldD v_i, hvi]; rfl
              rw [hvi_eq] at hRi
              obtain ⟨a1, b1, j1, a2, b2, j2, hri1, hri2, hjEq, hrj⟩ :=
                relTmInf_inr_iff.mp hRi .zero hwf0 _ _ (by simpa [lift_zero] using hfin_red1)
              simp only [lift_zero] at hri1 hri2
              have hsnd_rel : RelTmInf env ctx (mkVec l A1 k1) (.snd cs1) (.snd cs2) (sndD v_cs) := by
                have h := relTmInf_sndD hwf0 hRcs hvec_red1
                rwa [substLift1_uncond] at h
              have hsnd_eq : DefEq env ctx (mkVec l A1 k1) (.snd cs1) (.snd cs2) := by
                have h := DefEq.congSnd (.conv hcsEq hvec_red1.2) (by
                  rw [substLift1_uncond, substLift1_uncond]
                  exact (hasType_mkVec hClosed hl hA1 hk1).isType)
                rwa [substLift1_uncond] at h
              have hih := ih hsnd_p hkEq hk1' hk2' hsnd_eq hjEq hrk (by rwa [hsnd_eq_tl]) (by rwa [hsnd_eq_tl]) hsnd_rel hrj
              have hih_eq : DefEq env ctx A1 (mkNth l A1' k1' (.snd cs1) j1) (mkNth l A2' k2' (.snd cs2) j2) := by
                have hA12' : DefEq env ctx (.sort l) A1' A2' := .trans hA1' (.trans hAEq (.symm hA2'))
                have hk12' : DefEq env ctx .nat k1' k2' := .trans hk1' (.trans hkEq (.symm hk2'))
                have hcs_b : DefEq env ctx (mkVec l A1' k1') (.snd cs1) (.snd cs2) :=
                  .conv hsnd_eq (.symm (.ofSort (defEq_mkVec_uncond hClosed hl hA1' hk1')))
                have hj_b : DefEq env ctx (mkFin k1') j1 j2 :=
                  .conv hjEq (.symm (.ofSort (defEq_mkFin_uncond hClosed hk1')))
                exact .conv (defEq_mkNth_uncond hClosed hl hA12' hk12' hcs_b hj_b) (.ofSort hA1')
              have hcs1_s : HasType env ctx cs1 (mkVec l A1 (.succ k1)) :=
                .conv hcs1 (.ofSort (defEq_mkVec_uncond hClosed hl (.refl hA1) hs1.2))
              have hcs2_s : HasType env ctx cs2 (mkVec l A2 (.succ k2)) :=
                .conv hcs2 (.ofSort (defEq_mkVec_uncond hClosed hl hAEq (.trans hnEq hs2.2)))
              have heq1 : DefEq env ctx A1 (mkNth l A1' n1' cs1 i1) (mkNth l A1' k1' (.snd cs1) j1) := by
                have h1a := defEq_mkNth_uncond hClosed hl (.refl hA1) hs1.2 (.refl hcs1)
                  (.conv hri1.2 (.symm hfin_red1.2))
                have h1b := (mkNth_defEq_inl_inr hClosed hl hA1 hk1 hcs1_s).2 (defEq_reg hClosed hri1.2).2 (defEq_reg hClosed hjEq).1
                have h1c : DefEq env ctx A1 (mkNth l A1 k1 (.snd cs1) j1) (mkNth l A1' k1' (.snd cs1) j1) :=
                  defEq_mkNth_uncond hClosed hl (.symm hA1') (.symm hk1') (.refl (defEq_reg hClosed hsnd_eq).1) (.refl (defEq_reg hClosed hjEq).1)
                exact .trans hbridge1 (.trans h1a (.trans h1b h1c))
              have heq2 : DefEq env ctx A1 (mkNth l A2' n2' cs2 i2) (mkNth l A2' k2' (.snd cs2) j2) := by
                have hfin12 : DefEq env ctx (.sort 0) (mkFin n1) (mkFin (.succ k2)) :=
                  defEq_mkFin_uncond hClosed (.trans hnEq hs2.2)
                have hri2_2 : DefEq env ctx (.sum (.unit 0) (mkFin k2)) i2 (.inr a2 b2 j2) :=
                  .conv hri2.2 (.trans (.symm hfin_red1.2) (.trans (.ofSort hfin12) (.ofSort hfin_eq2)))
                have h2a := defEq_mkNth_uncond hClosed hl (.refl hA2) hs2.2 (.refl (.conv hcs2 (.ofSort (defEq_mkVec_uncond hClosed hl hAEq hnEq))))
                  (.conv hri2_2 (.symm (.ofSort (.trans (defEq_mkFin_uncond hClosed hs2.2) hfin_eq2))))
                have hj2 : HasType env ctx j2 (mkFin k2) :=
                  .conv (defEq_reg hClosed hjEq).2 (.ofSort (defEq_mkFin_uncond hClosed hkEq))
                have h2b := (mkNth_defEq_inl_inr hClosed hl hA2 hk2 hcs2_s).2 (defEq_reg hClosed hri2_2).2 hj2
                have hsnd2 : HasType env ctx (.snd cs2) (mkVec l A2 k2) :=
                  .conv (defEq_reg hClosed hsnd_eq).2 (.ofSort (defEq_mkVec_uncond hClosed hl hAEq hkEq))
                have h2c : DefEq env ctx A2 (mkNth l A2 k2 (.snd cs2) j2) (mkNth l A2' k2' (.snd cs2) j2) :=
                  defEq_mkNth_uncond hClosed hl (.symm hA2') (.symm hk2') (.refl hsnd2) (.refl hj2)
                exact .trans hbridge2 (.conv (.trans h2a (.trans h2b h2c)) (.symm (.ofSort hAEq)))
              have hp_ih := pD_nthNoLen_k l k vA vm (sndD v_cs) x hsnd_p
              have hL := relTmInf_reduces_left hClosed hp_ih hRA11
                (mkNth_reduces_inr l hs1'.1 hri1.1) heq1 hih_eq hih
              exact relTmInf_reduces_right hClosed hpA hp_ih hRA11
                (mkNth_reduces_inr l hs2'.1 hri2.1) heq2 (.trans heq1 hih_eq) hL
            | _ =>
              have h1 : (pSumStep pDHom).fn ((unitD 0, finD vm), v_i) = botD := by simp [pSumStep, caseHom, ContHom.snd, hvi]
              rw [h1]; simp only [nthNoLen_k, caseHom, ContHom.snd, unfold_bot]; exact relTmInf_bot _ _ _ _ _
          | _ =>
            have h1 : (pSumStep pDHom).fn ((unitD 0, finD vm), v_i) = botD := by simp [pSumStep, caseHom, ContHom.snd, hvi]
            rw [h1]; simp only [nthNoLen_k, caseHom, ContHom.snd, unfold_bot]; exact relTmInf_bot _ _ _ _ _
        | _ =>
          have hfb : finD vn = botD := finD_eq_bot_of_ne (by rw [hvn]; trivial)
          rw [hfb, pD_bot_left]; simp only [nthNoLen_k, caseHom, ContHom.snd, unfold_bot]; exact relTmInf_bot _ _ _ _ _
      | atom t =>
        cases t with
        | zero =>
          have hvnZ : vn = zeroD := by rw [← foldD_unfoldD vn, hvn]; rfl
          subst hvnZ; rw [finD_zero, pD_empty]; simp only [nthNoLen_k, caseHom, ContHom.snd, unfold_bot]; exact relTmInf_bot _ _ _ _ _
        | _ =>
          have hfb : finD vn = botD := finD_eq_bot_of_ne (by rw [hvn]; trivial)
          rw [hfb, pD_bot_left]; simp only [nthNoLen_k, caseHom, ContHom.snd, unfold_bot]; exact relTmInf_bot _ _ _ _ _
      | _ =>
        have hfb : finD vn = botD := finD_eq_bot_of_ne (by rw [hvn]; trivial)
        rw [hfb, pD_bot_left]; simp only [nthNoLen_k, caseHom, ContHom.snd, unfold_bot]; exact relTmInf_bot _ _ _ _ _
    | _ =>
      have hfstB : fstD v_cs = botD := by simp [fstD, RawF.fstF, hvcs]
      have hsndB : sndD v_cs = botD := by simp [sndD, RawF.sndF, hvcs]
      have hbot : (nthNoLen_k (k + 1)).fn (v_cs, pD (finD vn) v_i) = botD := by
        simp only [nthNoLen_k, caseHom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, fstDHom, sndDHom]
        cases unfoldD (pD (finD vn) v_i) with
        | tag1 t x =>
          cases t with
          | inl => exact hfstB
          | inr => rw [hsndB]; exact nthNoLen_k_bot_left k x
          | _ => rfl
        | _ => rfl
      rw [hbot]; exact relTmInf_bot _ _ _ _ _

end CoreKernel.Spec.Inversion
