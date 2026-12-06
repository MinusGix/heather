import CoreKernel.Expr
import CoreKernel.Subst
import CoreKernel.Spec.Reduction
import CoreKernel.Spec.DeBruijn

/-!
Full βιδ-confluence (Church-Rosser) for `K0` via parallel reduction (`ParRed`)
and Takahashi's complete development (`dev`):

1. `ParRed env a b`: parallel β/ι/δ/`natLit` reduction across all 38 AST forms.
2. Equivariance: `parRed_refl`, `parRed_lift`, `parRed_substAt`, `parRed_subst`,
   `parRed_subst2`, `parRed_subst3`, `parRed_mkVec`, `parRed_mkFin`, `parRed_mkNth`.
3. Takahashi's complete development `dev env : Expr → Expr` (100% structurally
   recursive) and the triangle property `parRed_triangle` under `EnvClosed env`.
4. Diamond property (`parRed_diamond`), full Church-Rosser (`parRedStar_confluence`,
   `reduces_confluence`), WHNF uniqueness (`reduces_whnf_unique`), and unconditional
   type-former injectivity & disjointness for βιδ-convertibility (`ConvPar`).

Note: `DefEq` additionally includes typed η (`unitEta`, `piEta`, `sigmaEta`) and
proof-irrelevance (`sEqIrr`, `sEmptyIrr`, `squashIrr`); untyped parallel reduction
gives full confluence for the βιδ core (`Step`/`Reduces`/`ConvPar`), whereas
injectivity for full typed `DefEq` requires a semantic/domain model (cf.
`docs/surveys/definitional-inversion-survey.md`). Zero `sorry`, zero extra axioms.
-/

namespace CoreKernel.Spec

-- ============================================================================
-- Section 1: Parallel βιδ-reduction (`ParRed`) and its reflexive-transitive closure
-- ============================================================================

/-- Parallel β/ι/δ/`natLit` reduction across all 38 constructors of `K0`. -/
inductive ParRed (env : Env) : Expr → Expr → Prop where
  -- Leaves & atomic forms
  | var (i : Nat) : ParRed env (.var i) (.var i)
  | const (id : UInt32) : ParRed env (.const id) (.const id)
  | delta {id : UInt32} {body : Expr} :
      env.body id = some body → ParRed env (.const id) body
  | sort (l : Level) : ParRed env (.sort l) (.sort l)
  | unit (l : Level) : ParRed env (.unit l) (.unit l)
  | triv (l : Level) : ParRed env (.triv l) (.triv l)
  | empty (l : Level) : ParRed env (.empty l) (.empty l)
  | nat : ParRed env .nat .nat
  | zero : ParRed env .zero .zero
  | natLit (n : UInt64) : ParRed env (.natLit n) (.natLit n)
  | natLitZero : ParRed env (.natLit 0) .zero
  | natLitSucc {n : UInt64} (hn : n ≠ 0) :
      ParRed env (.natLit n) (.succ (if n == 1 then .zero else .natLit (n - 1)))
  | sEmpty (l : Level) : ParRed env (.sEmpty l) (.sEmpty l)

  -- Structural congruences
  | pi {d d' c c' : Expr} :
      ParRed env d d' → ParRed env c c' → ParRed env (.pi d c) (.pi d' c')
  | lam {d d' b b' : Expr} :
      ParRed env d d' → ParRed env b b' → ParRed env (.lam d b) (.lam d' b')
  | app {f f' a a' : Expr} :
      ParRed env f f' → ParRed env a a' → ParRed env (.app f a) (.app f' a')
  | sigma {a a' b b' : Expr} :
      ParRed env a a' → ParRed env b b' → ParRed env (.sigma a b) (.sigma a' b')
  | pair {at_ at' bt bt' a a' b b' : Expr} :
      ParRed env at_ at' → ParRed env bt bt' → ParRed env a a' → ParRed env b b' →
      ParRed env (.pair at_ bt a b) (.pair at' bt' a' b')
  | fst {p p' : Expr} : ParRed env p p' → ParRed env (.fst p) (.fst p')
  | snd {p p' : Expr} : ParRed env p p' → ParRed env (.snd p) (.snd p')
  | elimEmpty {m m' s s' : Expr} :
      ParRed env m m' → ParRed env s s' → ParRed env (.elimEmpty m s) (.elimEmpty m' s')
  | sum {a a' b b' : Expr} :
      ParRed env a a' → ParRed env b b' → ParRed env (.sum a b) (.sum a' b')
  | inl {a a' b b' x x' : Expr} :
      ParRed env a a' → ParRed env b b' → ParRed env x x' →
      ParRed env (.inl a b x) (.inl a' b' x')
  | inr {a a' b b' y y' : Expr} :
      ParRed env a a' → ParRed env b b' → ParRed env y y' →
      ParRed env (.inr a b y) (.inr a' b' y')
  | case {m m' cl cl' cr cr' s s' : Expr} :
      ParRed env m m' → ParRed env cl cl' → ParRed env cr cr' → ParRed env s s' →
      ParRed env (.case m cl cr s) (.case m' cl' cr' s')
  | succ {n n' : Expr} : ParRed env n n' → ParRed env (.succ n) (.succ n')
  | elimNat {m m' b b' st st' s s' : Expr} :
      ParRed env m m' → ParRed env b b' → ParRed env st st' → ParRed env s s' →
      ParRed env (.elimNat m b st s) (.elimNat m' b' st' s')
  | id {t t' a a' b b' : Expr} :
      ParRed env t t' → ParRed env a a' → ParRed env b b' →
      ParRed env (.id t a b) (.id t' a' b')
  | refl {t t' a a' : Expr} :
      ParRed env t t' → ParRed env a a' → ParRed env (.refl t a) (.refl t' a')
  | j {m m' b b' eq eq' : Expr} :
      ParRed env m m' → ParRed env b b' → ParRed env eq eq' →
      ParRed env (.j m b eq) (.j m' b' eq')
  | sEq {t t' a a' b b' : Expr} :
      ParRed env t t' → ParRed env a a' → ParRed env b b' →
      ParRed env (.sEq t a b) (.sEq t' a' b')
  | sRefl {t t' a a' : Expr} :
      ParRed env t t' → ParRed env a a' → ParRed env (.sRefl t a) (.sRefl t' a')
  | elimSEmpty {m m' s s' : Expr} :
      ParRed env m m' → ParRed env s s' → ParRed env (.elimSEmpty m s) (.elimSEmpty m' s')
  | squash {a a' : Expr} : ParRed env a a' → ParRed env (.squash a) (.squash a')
  | mkSquash {t t' a a' : Expr} :
      ParRed env t t' → ParRed env a a' → ParRed env (.mkSquash t a) (.mkSquash t' a')
  | elimSquash {m m' c c' s s' : Expr} :
      ParRed env m m' → ParRed env c c' → ParRed env s s' →
      ParRed env (.elimSquash m c s) (.elimSquash m' c' s')
  | unsquashEmpty {s s' : Expr} :
      ParRed env s s' → ParRed env (.unsquashEmpty s) (.unsquashEmpty s')
  | w {s s' p p' : Expr} :
      ParRed env s s' → ParRed env p p' → ParRed env (.w s p) (.w s' p')
  | sup {s s' p p' a a' f f' : Expr} :
      ParRed env s s' → ParRed env p p' → ParRed env a a' → ParRed env f f' →
      ParRed env (.sup s p a f) (.sup s' p' a' f')
  | elimW {m m' st st' s s' : Expr} :
      ParRed env m m' → ParRed env st st' → ParRed env s s' →
      ParRed env (.elimW m st s) (.elimW m' st' s')
  | wf {l : Level} {s s' n n' : Expr} :
      ParRed env s s' → ParRed env n n' → ParRed env (.wf l s n) (.wf l s' n')
  | supf {l : Level} {s s' n n' a a' cs cs' : Expr} :
      ParRed env s s' → ParRed env n n' → ParRed env a a' → ParRed env cs cs' →
      ParRed env (.supf l s n a cs) (.supf l s' n' a' cs')
  | elimWf {m m' st st' s s' : Expr} :
      ParRed env m m' → ParRed env st st' → ParRed env s s' →
      ParRed env (.elimWf m st s) (.elimWf m' st' s')

  -- Parallel β / ι redexes
  | betaApp {dom body body' arg arg' : Expr} :
      ParRed env body body' → ParRed env arg arg' →
      ParRed env (.app (.lam dom body) arg) (subst body' arg')
  | betaFst {aT bT a a' b : Expr} :
      ParRed env a a' → ParRed env (.fst (.pair aT bT a b)) a'
  | betaSnd {aT bT a b b' : Expr} :
      ParRed env b b' → ParRed env (.snd (.pair aT bT a b)) b'
  | iotaNatZero {m b b' st : Expr} :
      ParRed env b b' → ParRed env (.elimNat m b st .zero) b'
  | iotaNatLitZero {m b b' st : Expr} :
      ParRed env b b' → ParRed env (.elimNat m b st (.natLit 0)) b'
  | iotaNatLitSucc {m m' b b' st st' : Expr} {n : UInt64} (hn : n ≠ 0) :
      ParRed env m m' → ParRed env b b' → ParRed env st st' →
      ParRed env (.elimNat m b st (.natLit n))
        (let k := if n == 1 then .zero else .natLit (n - 1)
         subst2 st' k (.elimNat m' b' st' k))
  | iotaNatSucc {m m' b b' st st' k k' : Expr} :
      ParRed env m m' → ParRed env b b' → ParRed env st st' → ParRed env k k' →
      ParRed env (.elimNat m b st (.succ k)) (subst2 st' k' (.elimNat m' b' st' k'))
  | iotaCaseInl {m cl cl' cr aT bT a a' : Expr} :
      ParRed env cl cl' → ParRed env a a' →
      ParRed env (.case m cl cr (.inl aT bT a)) (subst cl' a')
  | iotaCaseInr {m cl cr cr' aT bT b b' : Expr} :
      ParRed env cr cr' → ParRed env b b' →
      ParRed env (.case m cl cr (.inr aT bT b)) (subst cr' b')
  | iotaJ {m b b' aT a : Expr} :
      ParRed env b b' → ParRed env (.j m b (.refl aT a)) b'
  | iotaSquash {m c c' aT a a' : Expr} :
      ParRed env c c' → ParRed env a a' →
      ParRed env (.elimSquash m c (.mkSquash aT a)) (subst c' a')
  | iotaUnsquashEmpty {aT a a' : Expr} :
      ParRed env a a' → ParRed env (.unsquashEmpty (.mkSquash aT a)) a'
  | iotaW {m m' st st' shape pos pos' a a' f f' : Expr} :
      ParRed env m m' → ParRed env st st' → ParRed env pos pos' →
      ParRed env a a' → ParRed env f f' →
      ParRed env (.elimW m st (.sup shape pos a f))
        (let dom := subst pos' a'
         let ih := .lam dom (.elimW (lift m' 1 1) (lift st' 1 3) (.app (lift f' 1 0) (.var 0)))
         subst3 st' a' f' ih)
  | iotaWf {l : Level} {m m' st st' shape shape' arity arity' a a' cs cs' : Expr} :
      ParRed env m m' → ParRed env st st' → ParRed env shape shape' →
      ParRed env arity arity' → ParRed env a a' → ParRed env cs cs' →
      ParRed env (.elimWf m st (.supf l shape arity a cs))
        (let wfTy := .wf l shape' arity'
         let nA := subst arity' a'
         let child := mkNth l (lift wfTy 1 0) (lift nA 1 0) (lift cs' 1 0) (.var 0)
         let ih := .lam (mkFin nA) (.elimWf (lift m' 1 1) (lift st' 1 3) child)
         subst3 st' a' cs' ih)

/-- Reflexive-transitive closure of `ParRed`. -/
inductive ParRedStar (env : Env) : Expr → Expr → Prop where
  | refl (a : Expr) : ParRedStar env a a
  | step {a b c : Expr} : ParRed env a b → ParRedStar env b c → ParRedStar env a c

/-- βιδ-convertibility: equivalence closure of `ParRed`. -/
inductive ConvPar (env : Env) : Expr → Expr → Prop where
  | refl (a : Expr) : ConvPar env a a
  | step {a b : Expr} : ParRed env a b → ConvPar env a b
  | symm {a b : Expr} : ConvPar env a b → ConvPar env b a
  | trans {a b c : Expr} : ConvPar env a b → ConvPar env b c → ConvPar env a c

theorem parRed_refl (env : Env) (e : Expr) : ParRed env e e := by
  induction e with
  | var i => exact .var i
  | const id => exact .const id
  | sort l => exact .sort l
  | unit l => exact .unit l
  | triv l => exact .triv l
  | empty l => exact .empty l
  | nat => exact .nat
  | zero => exact .zero
  | natLit n => exact .natLit n
  | sEmpty l => exact .sEmpty l
  | pi _ _ ih1 ih2 => exact .pi ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | sigma _ _ ih1 ih2 => exact .sigma ih1 ih2
  | pair _ _ _ _ ih1 ih2 ih3 ih4 => exact .pair ih1 ih2 ih3 ih4
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | elimEmpty _ _ ih1 ih2 => exact .elimEmpty ih1 ih2
  | sum _ _ ih1 ih2 => exact .sum ih1 ih2
  | inl _ _ _ ih1 ih2 ih3 => exact .inl ih1 ih2 ih3
  | inr _ _ _ ih1 ih2 ih3 => exact .inr ih1 ih2 ih3
  | case _ _ _ _ ih1 ih2 ih3 ih4 => exact .case ih1 ih2 ih3 ih4
  | succ _ ih => exact .succ ih
  | elimNat _ _ _ _ ih1 ih2 ih3 ih4 => exact .elimNat ih1 ih2 ih3 ih4
  | id _ _ _ ih1 ih2 ih3 => exact .id ih1 ih2 ih3
  | refl _ _ ih1 ih2 => exact .refl ih1 ih2
  | j _ _ _ ih1 ih2 ih3 => exact .j ih1 ih2 ih3
  | sEq _ _ _ ih1 ih2 ih3 => exact .sEq ih1 ih2 ih3
  | sRefl _ _ ih1 ih2 => exact .sRefl ih1 ih2
  | elimSEmpty _ _ ih1 ih2 => exact .elimSEmpty ih1 ih2
  | squash _ ih => exact .squash ih
  | mkSquash _ _ ih1 ih2 => exact .mkSquash ih1 ih2
  | elimSquash _ _ _ ih1 ih2 ih3 => exact .elimSquash ih1 ih2 ih3
  | unsquashEmpty _ ih => exact .unsquashEmpty ih
  | w _ _ ih1 ih2 => exact .w ih1 ih2
  | sup _ _ _ _ ih1 ih2 ih3 ih4 => exact .sup ih1 ih2 ih3 ih4
  | elimW _ _ _ ih1 ih2 ih3 => exact .elimW ih1 ih2 ih3
  | wf _ _ _ ih1 ih2 => exact .wf ih1 ih2
  | supf _ _ _ _ _ ih1 ih2 ih3 ih4 => exact .supf ih1 ih2 ih3 ih4
  | elimWf _ _ _ ih1 ih2 ih3 => exact .elimWf ih1 ih2 ih3

theorem step_to_parRed {env : Env} {a b : Expr} (h : Step env a b) : ParRed env a b := by
  induction h with
  | delta hb => exact .delta hb
  | betaApp => exact .betaApp (parRed_refl _ _) (parRed_refl _ _)
  | betaFst => exact .betaFst (parRed_refl _ _)
  | betaSnd => exact .betaSnd (parRed_refl _ _)
  | iotaNatZero => exact .iotaNatZero (parRed_refl _ _)
  | iotaNatLitZero => exact .iotaNatLitZero (parRed_refl _ _)
  | iotaNatLitSucc hn => exact .iotaNatLitSucc hn (parRed_refl _ _) (parRed_refl _ _) (parRed_refl _ _)
  | iotaNatSucc => exact .iotaNatSucc (parRed_refl _ _) (parRed_refl _ _) (parRed_refl _ _) (parRed_refl _ _)
  | iotaCaseInl => exact .iotaCaseInl (parRed_refl _ _) (parRed_refl _ _)
  | iotaCaseInr => exact .iotaCaseInr (parRed_refl _ _) (parRed_refl _ _)
  | iotaJ => exact .iotaJ (parRed_refl _ _)
  | iotaSquash => exact .iotaSquash (parRed_refl _ _) (parRed_refl _ _)
  | iotaUnsquashEmpty => exact .iotaUnsquashEmpty (parRed_refl _ _)
  | iotaW => exact .iotaW (parRed_refl _ _) (parRed_refl _ _) (parRed_refl _ _) (parRed_refl _ _) (parRed_refl _ _)
  | iotaWf => exact .iotaWf (parRed_refl _ _) (parRed_refl _ _) (parRed_refl _ _) (parRed_refl _ _) (parRed_refl _ _) (parRed_refl _ _)
  | congApp _ ih => exact .app ih (parRed_refl _ _)
  | congFst _ ih => exact .fst ih
  | congSnd _ ih => exact .snd ih
  | congElimEmpty _ ih => exact .elimEmpty (parRed_refl _ _) ih
  | congElimSEmpty _ ih => exact .elimSEmpty (parRed_refl _ _) ih
  | congElimNat _ ih => exact .elimNat (parRed_refl _ _) (parRed_refl _ _) (parRed_refl _ _) ih
  | congCase _ ih => exact .case (parRed_refl _ _) (parRed_refl _ _) (parRed_refl _ _) ih
  | congJ _ ih => exact .j (parRed_refl _ _) (parRed_refl _ _) ih
  | congElimSquash _ ih => exact .elimSquash (parRed_refl _ _) (parRed_refl _ _) ih
  | congUnsquashEmpty _ ih => exact .unsquashEmpty ih
  | congElimW _ ih => exact .elimW (parRed_refl _ _) (parRed_refl _ _) ih
  | congElimWf _ ih => exact .elimWf (parRed_refl _ _) (parRed_refl _ _) ih

theorem reduces_to_parRedStar {env : Env} {a b : Expr} (h : Reduces env a b) :
    ParRedStar env a b := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (step_to_parRed hs) ih

-- ============================================================================
-- Section 2: Equivariance of `ParRed` under `lift`, `substAt`, `mkVec`/`mkFin`/`mkNth`
-- ============================================================================

theorem parRed_lift {env : Env} (hClosed : EnvClosed env) {a b : Expr}
    (h : ParRed env a b) (k c : Nat) : ParRed env (lift a k c) (lift b k c) := by
  by_cases hk : k = 0
  · subst hk; simpa [lift_zero] using h
  · have hnk : (k == 0) = false := by simp; omega
    induction h generalizing c with
    | var i => simp only [lift_var]; split <;> exact .var _
    | const id => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .const id
    | @delta id body hb =>
      have hbc : looseBvars body = 0 := hClosed.body_closed hb
      rw [lift_noop body k c (by omega)]
      simpa [lift, hnk] using ParRed.delta hb
    | sort l => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .sort l
    | unit l => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .unit l
    | triv l => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .triv l
    | empty l => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .empty l
    | nat => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .nat
    | zero => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .zero
    | natLit n => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .natLit n
    | natLitZero => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .natLitZero
    | @natLitSucc n hn =>
      have hif : lift (if n == 1 then .zero else .natLit (n - 1)) k c =
          (if n == 1 then .zero else .natLit (n - 1)) := by split <;> simp [lift]
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
      rw [hif]
      exact .natLitSucc hn
    | sEmpty l => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .sEmpty l
    | pi _ _ ih1 ih2 => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .pi (ih1 c) (ih2 (c + 1))
    | lam _ _ ih1 ih2 => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .lam (ih1 c) (ih2 (c + 1))
    | app _ _ ih1 ih2 => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .app (ih1 c) (ih2 c)
    | sigma _ _ ih1 ih2 => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .sigma (ih1 c) (ih2 (c + 1))
    | pair _ _ _ _ ih1 ih2 ih3 ih4 =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .pair (ih1 c) (ih2 (c + 1)) (ih3 c) (ih4 c)
    | fst _ ih => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .fst (ih c)
    | snd _ ih => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .snd (ih c)
    | elimEmpty _ _ ih1 ih2 => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .elimEmpty (ih1 (c + 1)) (ih2 c)
    | sum _ _ ih1 ih2 => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .sum (ih1 c) (ih2 c)
    | inl _ _ _ ih1 ih2 ih3 => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .inl (ih1 c) (ih2 c) (ih3 c)
    | inr _ _ _ ih1 ih2 ih3 => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .inr (ih1 c) (ih2 c) (ih3 c)
    | case _ _ _ _ ih1 ih2 ih3 ih4 =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .case (ih1 (c + 1)) (ih2 (c + 1)) (ih3 (c + 1)) (ih4 c)
    | succ _ ih => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .succ (ih c)
    | elimNat _ _ _ _ ih1 ih2 ih3 ih4 =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .elimNat (ih1 (c + 1)) (ih2 c) (ih3 (c + 2)) (ih4 c)
    | id _ _ _ ih1 ih2 ih3 => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .id (ih1 c) (ih2 c) (ih3 c)
    | refl _ _ ih1 ih2 => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .refl (ih1 c) (ih2 c)
    | j _ _ _ ih1 ih2 ih3 => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .j (ih1 (c + 2)) (ih2 c) (ih3 c)
    | sEq _ _ _ ih1 ih2 ih3 => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .sEq (ih1 c) (ih2 c) (ih3 c)
    | sRefl _ _ ih1 ih2 => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .sRefl (ih1 c) (ih2 c)
    | elimSEmpty _ _ ih1 ih2 => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .elimSEmpty (ih1 (c + 1)) (ih2 c)
    | squash _ ih => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .squash (ih c)
    | mkSquash _ _ ih1 ih2 => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .mkSquash (ih1 c) (ih2 c)
    | elimSquash _ _ _ ih1 ih2 ih3 =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .elimSquash (ih1 (c + 1)) (ih2 (c + 1)) (ih3 c)
    | unsquashEmpty _ ih => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .unsquashEmpty (ih c)
    | w _ _ ih1 ih2 => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .w (ih1 c) (ih2 (c + 1))
    | sup _ _ _ _ ih1 ih2 ih3 ih4 =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .sup (ih1 c) (ih2 (c + 1)) (ih3 c) (ih4 c)
    | elimW _ _ _ ih1 ih2 ih3 =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .elimW (ih1 (c + 1)) (ih2 (c + 3)) (ih3 c)
    | wf _ _ ih1 ih2 => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .wf (ih1 c) (ih2 (c + 1))
    | supf _ _ _ _ ih1 ih2 ih3 ih4 =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .supf (ih1 c) (ih2 (c + 1)) (ih3 c) (ih4 c)
    | elimWf _ _ _ ih1 ih2 ih3 =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .elimWf (ih1 (c + 1)) (ih2 (c + 3)) (ih3 c)
    | betaApp _ _ ih1 ih2 =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst]
      exact .betaApp (ih1 (c + 1)) (ih2 c)
    | betaFst _ ih => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .betaFst (ih c)
    | betaSnd _ ih => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .betaSnd (ih c)
    | iotaNatZero _ ih => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .iotaNatZero (ih c)
    | iotaNatLitZero _ ih => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .iotaNatLitZero (ih c)
    | @iotaNatLitSucc m m' b b' st st' n hn _ _ _ ihm ihb ihst =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst2]
      have hkLift : lift (if n == 1 then .zero else .natLit (n - 1)) k c =
          (if n == 1 then .zero else .natLit (n - 1)) := by split <;> simp [lift]
      rw [hkLift]
      exact .iotaNatLitSucc hn (ihm (c + 1)) (ihb c) (ihst (c + 2))
    | iotaNatSucc _ _ _ _ ihm ihb ihst ihk =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst2]
      exact .iotaNatSucc (ihm (c + 1)) (ihb c) (ihst (c + 2)) (ihk c)
    | iotaCaseInl _ _ ih1 ih2 =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst]
      exact .iotaCaseInl (ih1 (c + 1)) (ih2 c)
    | iotaCaseInr _ _ ih1 ih2 =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst]
      exact .iotaCaseInr (ih1 (c + 1)) (ih2 c)
    | iotaJ _ ih => simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .iotaJ (ih c)
    | iotaSquash _ _ ih1 ih2 =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst]
      exact .iotaSquash (ih1 (c + 1)) (ih2 c)
    | iotaUnsquashEmpty _ ih =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]; exact .iotaUnsquashEmpty (ih c)
    | @iotaW m m' st st' shape pos pos' a a' f f' _ _ _ _ _ ihm ihst ihp iha ihf =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst3, lift_subst]
      have hv0 : ¬ (0 ≥ c + 1) := by omega
      have hml := lift_lift_comm m' 1 k 1 (c + 1) (by omega)
      have hsl := lift_lift_comm st' 1 k 3 (c + 3) (by omega)
      have hfl := lift_lift_comm f' 1 k 0 c (Nat.zero_le c)
      simp only [hv0, ↓reduceIte,
        show c + 1 + 1 = c + 2 by omega,
        show c + 3 + 1 = c + 4 by omega] at hml hsl hfl ⊢
      rw [hml, hsl, hfl]
      exact .iotaW (ihm (c + 1)) (ihst (c + 3)) (ihp (c + 1)) (iha c) (ihf c)
    | @iotaWf l m m' st st' shape shape' arity arity' a a' cs cs' _ _ _ _ _ _ ihm ihst ihsh ihar iha ihcs =>
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst3, lift_subst,
        lift_mkFin, lift_mkNth]
      have hv0 : ¬ (0 ≥ c + 1) := by omega
      have hml := lift_lift_comm m' 1 k 1 (c + 1) (by omega)
      have hsl := lift_lift_comm st' 1 k 3 (c + 3) (by omega)
      have hfl := lift_lift_comm cs' 1 k 0 c (Nat.zero_le c)
      have hshl := lift_lift_comm shape' 1 k 0 c (Nat.zero_le c)
      have harl := lift_lift_comm arity' 1 k 1 (c + 1) (by omega)
      have hal := lift_lift_comm a' 1 k 0 c (Nat.zero_le c)
      simp only [hv0, ↓reduceIte,
        show c + 1 + 1 = c + 2 by omega,
        show c + 3 + 1 = c + 4 by omega] at hml hsl hfl hshl harl hal ⊢
      rw [hml, hsl, hfl]
      have h10 : (1 == 0) = false := rfl
      simp only [h10, Bool.false_eq_true, ↓reduceIte, lift, hnk, Nat.zero_add,
        show c + 1 + 1 = c + 2 by omega, hshl, harl, hal]
      have hwf : Expr.wf l (lift (lift shape' k c) 1 0) (lift (lift arity' k (c + 1)) 1 1) =
          lift (.wf l (lift shape' k c) (lift arity' k (c + 1))) 1 0 := by simp [lift]
      have hna : subst (lift (lift arity' k (c + 1)) 1 1) (lift (lift a' k c) 1 0) =
          lift (subst (lift arity' k (c + 1)) (lift a' k c)) 1 0 := by rw [lift_subst]
      rw [hwf, hna]
      exact .iotaWf (ihm (c + 1)) (ihst (c + 3)) (ihsh c) (ihar (c + 1)) (iha c) (ihcs c)

theorem parRed_mkVec {env : Env} (hClosed : EnvClosed env) {l : Level} {e1 e2 n1 n2 : Expr}
    (he : ParRed env e1 e2) (hn : ParRed env n1 n2) :
    ParRed env (mkVec l e1 n1) (mkVec l e2 n2) :=
  .elimNat (.sort l) (.unit l) (.sigma (parRed_lift hClosed he 2 0) (.var 1)) hn

theorem parRed_mkFin {env : Env} {n1 n2 : Expr} (hn : ParRed env n1 n2) :
    ParRed env (mkFin n1) (mkFin n2) :=
  .elimNat (.sort 0) (.empty 0) (.sum (.unit 0) (.var 0)) hn

theorem parRed_mkNth {env : Env} (hClosed : EnvClosed env) {l : Level}
    {e1 e2 n1 n2 c1 c2 i1 i2 : Expr}
    (he : ParRed env e1 e2) (hn : ParRed env n1 n2)
    (hc : ParRed env c1 c2) (hi : ParRed env i1 i2) :
    ParRed env (mkNth l e1 n1 c1 i1) (mkNth l e2 n2 c2 i2) := by
  unfold mkNth
  refine .app (.app (.elimNat ?_ ?_ ?_ hn) hc) hi
  · exact .pi (parRed_mkVec hClosed (parRed_lift hClosed he 1 0) (.var 0))
      (.pi (parRed_mkFin (.var 1)) (parRed_lift hClosed he 3 0))
  · exact .lam (parRed_mkVec hClosed he .zero)
      (.lam (parRed_mkFin .zero) (.elimEmpty (parRed_lift hClosed he 3 0) (.var 0)))
  · exact .lam (parRed_mkVec hClosed (parRed_lift hClosed he 2 0) (.succ (.var 1)))
      (.lam (parRed_mkFin (.succ (.var 2)))
        (.case (parRed_lift hClosed he 5 0) (.fst (.var 2))
          (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0)))

theorem parRed_substAt {env : Env} (hClosed : EnvClosed env) {e1 e2 v1 v2 : Expr}
    (he : ParRed env e1 e2) (hv : ParRed env v1 v2) (d : Nat) :
    ParRed env (substAt e1 v1 d) (substAt e2 v2 d) := by
  induction he generalizing d with
  | var i =>
    simp only [substAt]
    by_cases h1 : i = d
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte]; exact parRed_lift hClosed hv i 0
    · have hne : (i == d) = false := by simp [h1]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      split <;> exact .var _
  | const id => simp only [substAt]; exact .const id
  | @delta id body hb =>
    have hbc : looseBvars body = 0 := hClosed.body_closed hb
    rw [substAt_noop body v2 d (by omega)]
    simpa [substAt] using ParRed.delta hb
  | sort l => exact .sort l
  | unit l => exact .unit l
  | triv l => exact .triv l
  | empty l => exact .empty l
  | nat => exact .nat
  | zero => exact .zero
  | natLit n => exact .natLit n
  | natLitZero => exact .natLitZero
  | @natLitSucc n hn =>
    have hif : substAt (if n == 1 then .zero else .natLit (n - 1)) v2 d =
        (if n == 1 then .zero else .natLit (n - 1)) := by split <;> simp [substAt]
    simp only [substAt]; rw [hif]; exact .natLitSucc hn
  | sEmpty l => exact .sEmpty l
  | pi _ _ ih1 ih2 => exact .pi (ih1 d) (ih2 (d + 1))
  | lam _ _ ih1 ih2 => exact .lam (ih1 d) (ih2 (d + 1))
  | app _ _ ih1 ih2 => exact .app (ih1 d) (ih2 d)
  | sigma _ _ ih1 ih2 => exact .sigma (ih1 d) (ih2 (d + 1))
  | pair _ _ _ _ ih1 ih2 ih3 ih4 => exact .pair (ih1 d) (ih2 (d + 1)) (ih3 d) (ih4 d)
  | fst _ ih => exact .fst (ih d)
  | snd _ ih => exact .snd (ih d)
  | elimEmpty _ _ ih1 ih2 => exact .elimEmpty (ih1 (d + 1)) (ih2 d)
  | sum _ _ ih1 ih2 => exact .sum (ih1 d) (ih2 d)
  | inl _ _ _ ih1 ih2 ih3 => exact .inl (ih1 d) (ih2 d) (ih3 d)
  | inr _ _ _ ih1 ih2 ih3 => exact .inr (ih1 d) (ih2 d) (ih3 d)
  | case _ _ _ _ ih1 ih2 ih3 ih4 => exact .case (ih1 (d + 1)) (ih2 (d + 1)) (ih3 (d + 1)) (ih4 d)
  | succ _ ih => exact .succ (ih d)
  | elimNat _ _ _ _ ih1 ih2 ih3 ih4 => exact .elimNat (ih1 (d + 1)) (ih2 d) (ih3 (d + 2)) (ih4 d)
  | id _ _ _ ih1 ih2 ih3 => exact .id (ih1 d) (ih2 d) (ih3 d)
  | refl _ _ ih1 ih2 => exact .refl (ih1 d) (ih2 d)
  | j _ _ _ ih1 ih2 ih3 => exact .j (ih1 (d + 2)) (ih2 d) (ih3 d)
  | sEq _ _ _ ih1 ih2 ih3 => exact .sEq (ih1 d) (ih2 d) (ih3 d)
  | sRefl _ _ ih1 ih2 => exact .sRefl (ih1 d) (ih2 d)
  | elimSEmpty _ _ ih1 ih2 => exact .elimSEmpty (ih1 (d + 1)) (ih2 d)
  | squash _ ih => exact .squash (ih d)
  | mkSquash _ _ ih1 ih2 => exact .mkSquash (ih1 d) (ih2 d)
  | elimSquash _ _ _ ih1 ih2 ih3 => exact .elimSquash (ih1 (d + 1)) (ih2 (d + 1)) (ih3 d)
  | unsquashEmpty _ ih => exact .unsquashEmpty (ih d)
  | w _ _ ih1 ih2 => exact .w (ih1 d) (ih2 (d + 1))
  | sup _ _ _ _ ih1 ih2 ih3 ih4 => exact .sup (ih1 d) (ih2 (d + 1)) (ih3 d) (ih4 d)
  | elimW _ _ _ ih1 ih2 ih3 => exact .elimW (ih1 (d + 1)) (ih2 (d + 3)) (ih3 d)
  | wf _ _ ih1 ih2 => exact .wf (ih1 d) (ih2 (d + 1))
  | supf _ _ _ _ ih1 ih2 ih3 ih4 => exact .supf (ih1 d) (ih2 (d + 1)) (ih3 d) (ih4 d)
  | elimWf _ _ _ ih1 ih2 ih3 => exact .elimWf (ih1 (d + 1)) (ih2 (d + 3)) (ih3 d)
  | betaApp _ _ ih1 ih2 =>
    simp only [substAt, substAt_subst]
    exact .betaApp (ih1 (d + 1)) (ih2 d)
  | betaFst _ ih => exact .betaFst (ih d)
  | betaSnd _ ih => exact .betaSnd (ih d)
  | iotaNatZero _ ih => exact .iotaNatZero (ih d)
  | iotaNatLitZero _ ih => exact .iotaNatLitZero (ih d)
  | @iotaNatLitSucc m m' b b' st st' n hn _ _ _ ihm ihb ihst =>
    simp only [substAt, substAt_subst2]
    have hkSub : substAt (if n == 1 then .zero else .natLit (n - 1)) v2 d =
        (if n == 1 then .zero else .natLit (n - 1)) := by split <;> simp [substAt]
    rw [hkSub]
    exact .iotaNatLitSucc hn (ihm (d + 1)) (ihb d) (ihst (d + 2))
  | iotaNatSucc _ _ _ _ ihm ihb ihst ihk =>
    simp only [substAt, substAt_subst2]
    exact .iotaNatSucc (ihm (d + 1)) (ihb d) (ihst (d + 2)) (ihk d)
  | iotaCaseInl _ _ ih1 ih2 =>
    simp only [substAt, substAt_subst]
    exact .iotaCaseInl (ih1 (d + 1)) (ih2 d)
  | iotaCaseInr _ _ ih1 ih2 =>
    simp only [substAt, substAt_subst]
    exact .iotaCaseInr (ih1 (d + 1)) (ih2 d)
  | iotaJ _ ih => exact .iotaJ (ih d)
  | iotaSquash _ _ ih1 ih2 =>
    simp only [substAt, substAt_subst]
    exact .iotaSquash (ih1 (d + 1)) (ih2 d)
  | iotaUnsquashEmpty _ ih => exact .iotaUnsquashEmpty (ih d)
  | @iotaW m m' st st' shape pos pos' a a' f f' _ _ _ _ _ ihm ihst ihp iha ihf =>
    simp only [substAt, substAt_subst3, substAt_subst]
    have h01 : (0 == d + 1) = false := by simp
    have g01 : ¬ (0 > d + 1) := by omega
    have hms := substAt_lift_ge m' v2 1 1 (d + 2) (by omega)
    have hss := substAt_lift_ge st' v2 1 3 (d + 4) (by omega)
    have hfs := substAt_lift_ge f' v2 1 0 (d + 1) (by omega)
    simp only [show d + 2 - 1 = d + 1 by omega, show d + 4 - 1 = d + 3 by omega,
      Nat.add_sub_cancel] at hms hss hfs
    simp only [h01, g01, Bool.false_eq_true, ↓reduceIte,
      show d + 1 + 1 = d + 2 by omega, show d + 3 + 1 = d + 4 by omega, hms, hss, hfs]
    exact .iotaW (ihm (d + 1)) (ihst (d + 3)) (ihp (d + 1)) (iha d) (ihf d)
  | @iotaWf l m m' st st' shape shape' arity arity' a a' cs cs' _ _ _ _ _ _ ihm ihst ihsh ihar iha ihcs =>
    simp only [substAt, substAt_subst3, substAt_subst, substAt_mkFin, substAt_mkNth]
    have h01 : (0 == d + 1) = false := by simp
    have g01 : ¬ (0 > d + 1) := by omega
    have hms := substAt_lift_ge m' v2 1 1 (d + 2) (by omega)
    have hss := substAt_lift_ge st' v2 1 3 (d + 4) (by omega)
    have hfs := substAt_lift_ge cs' v2 1 0 (d + 1) (by omega)
    simp only [show d + 2 - 1 = d + 1 by omega, show d + 4 - 1 = d + 3 by omega,
      Nat.add_sub_cancel] at hms hss hfs
    have hwf : substAt (lift (.wf l shape' arity') 1 0) v2 (d + 1) =
        lift (.wf l (substAt shape' v2 d) (substAt arity' v2 (d + 1))) 1 0 := by
      have h := substAt_lift_ge (.wf l shape' arity') v2 1 0 (d + 1) (by omega)
      simpa [substAt] using h
    have hna : substAt (lift (subst arity' a') 1 0) v2 (d + 1) =
        lift (subst (substAt arity' v2 (d + 1)) (substAt a' v2 d)) 1 0 := by
      have h := substAt_lift_ge (subst arity' a') v2 1 0 (d + 1) (by omega)
      simpa [substAt_subst] using h
    simp only [h01, g01, Bool.false_eq_true, ↓reduceIte,
      show d + 1 + 1 = d + 2 by omega, show d + 3 + 1 = d + 4 by omega,
      hms, hss, hfs, hwf, hna]
    exact .iotaWf (ihm (d + 1)) (ihst (d + 3)) (ihsh d) (ihar (d + 1)) (iha d) (ihcs d)

theorem parRed_subst {env : Env} (hClosed : EnvClosed env) {e1 e2 v1 v2 : Expr}
    (he : ParRed env e1 e2) (hv : ParRed env v1 v2) :
    ParRed env (subst e1 v1) (subst e2 v2) :=
  parRed_substAt hClosed he hv 0

theorem parRed_subst2 {env : Env} (hClosed : EnvClosed env) {e1 e2 u1 u2 v1 v2 : Expr}
    (he : ParRed env e1 e2) (hu : ParRed env u1 u2) (hv : ParRed env v1 v2) :
    ParRed env (subst2 e1 u1 v1) (subst2 e2 u2 v2) :=
  parRed_subst hClosed (parRed_substAt hClosed he hu 1) hv

theorem parRed_subst3 {env : Env} (hClosed : EnvClosed env) {e1 e2 w1 w2 u1 u2 v1 v2 : Expr}
    (he : ParRed env e1 e2) (hw : ParRed env w1 w2)
    (hu : ParRed env u1 u2) (hv : ParRed env v1 v2) :
    ParRed env (subst3 e1 w1 u1 v1) (subst3 e2 w2 u2 v2) :=
  parRed_subst hClosed (parRed_substAt hClosed (parRed_substAt hClosed he hw 2) hu 1) hv

-- ============================================================================
-- Section 3: Takahashi's complete development (`dev`) and triangle property
-- ============================================================================

/-- Complete development `dev env e`: contracts every β/ι/δ/`natLit` redex
    syntactically present in `e` simultaneously. Structurally recursive on `e`. -/
def dev (env : Env) : Expr → Expr
  | .var i => .var i
  | .const id => (env.body id).getD (.const id)
  | .sort l => .sort l
  | .unit l => .unit l
  | .triv l => .triv l
  | .empty l => .empty l
  | .nat => .nat
  | .zero => .zero
  | .natLit n =>
      if n == 0 then .zero
      else .succ (if n == 1 then .zero else .natLit (n - 1))
  | .sEmpty l => .sEmpty l
  | .pi d c => .pi (dev env d) (dev env c)
  | .lam d b => .lam (dev env d) (dev env b)
  | .app (.lam _ body) arg => subst (dev env body) (dev env arg)
  | .app f a => .app (dev env f) (dev env a)
  | .sigma a b => .sigma (dev env a) (dev env b)
  | .pair aT bT a b => .pair (dev env aT) (dev env bT) (dev env a) (dev env b)
  | .fst (.pair _ _ a _) => dev env a
  | .fst p => .fst (dev env p)
  | .snd (.pair _ _ _ b) => dev env b
  | .snd p => .snd (dev env p)
  | .elimEmpty m s => .elimEmpty (dev env m) (dev env s)
  | .sum a b => .sum (dev env a) (dev env b)
  | .inl a b x => .inl (dev env a) (dev env b) (dev env x)
  | .inr a b y => .inr (dev env a) (dev env b) (dev env y)
  | .case _ cl _ (.inl _ _ a) => subst (dev env cl) (dev env a)
  | .case _ _ cr (.inr _ _ b) => subst (dev env cr) (dev env b)
  | .case m cl cr s => .case (dev env m) (dev env cl) (dev env cr) (dev env s)
  | .succ n => .succ (dev env n)
  | .elimNat _ b _ .zero => dev env b
  | .elimNat m b st (.natLit n) =>
      if n == 0 then dev env b
      else
        let k := if n == 1 then .zero else .natLit (n - 1)
        subst2 (dev env st) k (.elimNat (dev env m) (dev env b) (dev env st) k)
  | .elimNat m b st (.succ k) =>
      subst2 (dev env st) (dev env k) (.elimNat (dev env m) (dev env b) (dev env st) (dev env k))
  | .elimNat m b st s => .elimNat (dev env m) (dev env b) (dev env st) (dev env s)
  | .id t a b => .id (dev env t) (dev env a) (dev env b)
  | .refl t a => .refl (dev env t) (dev env a)
  | .j _ b (.refl _ _) => dev env b
  | .j m b eq => .j (dev env m) (dev env b) (dev env eq)
  | .sEq t a b => .sEq (dev env t) (dev env a) (dev env b)
  | .sRefl t a => .sRefl (dev env t) (dev env a)
  | .elimSEmpty m s => .elimSEmpty (dev env m) (dev env s)
  | .squash a => .squash (dev env a)
  | .mkSquash t a => .mkSquash (dev env t) (dev env a)
  | .elimSquash _ c (.mkSquash _ a) => subst (dev env c) (dev env a)
  | .elimSquash m c s => .elimSquash (dev env m) (dev env c) (dev env s)
  | .unsquashEmpty (.mkSquash _ a) => dev env a
  | .unsquashEmpty s => .unsquashEmpty (dev env s)
  | .w s p => .w (dev env s) (dev env p)
  | .sup s p a f => .sup (dev env s) (dev env p) (dev env a) (dev env f)
  | .elimW m st (.sup _ pos a f) =>
      let dom := subst (dev env pos) (dev env a)
      let ih := .lam dom
        (.elimW (lift (dev env m) 1 1) (lift (dev env st) 1 3)
          (.app (lift (dev env f) 1 0) (.var 0)))
      subst3 (dev env st) (dev env a) (dev env f) ih
  | .elimW m st s => .elimW (dev env m) (dev env st) (dev env s)
  | .wf l s n => .wf l (dev env s) (dev env n)
  | .supf l s n a cs => .supf l (dev env s) (dev env n) (dev env a) (dev env cs)
  | .elimWf m st (.supf l shape arity a cs) =>
      let wfTy := .wf l (dev env shape) (dev env arity)
      let nA := subst (dev env arity) (dev env a)
      let child := mkNth l (lift wfTy 1 0) (lift nA 1 0) (lift (dev env cs) 1 0) (.var 0)
      let ih := .lam (mkFin nA)
        (.elimWf (lift (dev env m) 1 1) (lift (dev env st) 1 3) child)
      subst3 (dev env st) (dev env a) (dev env cs) ih
  | .elimWf m st s => .elimWf (dev env m) (dev env st) (dev env s)

/-- Takahashi's triangle lemma: every single-step parallel reduction `a ⇒ b`
    completes in one parallel step to `dev env a`. -/
theorem parRed_triangle {env : Env} (hClosed : EnvClosed env) {a b : Expr}
    (h : ParRed env a b) : ParRed env b (dev env a) := by
  induction h with
  | var i => exact .var i
  | const id =>
    dsimp only [dev]
    cases hb : env.body id with
    | none => exact .const id
    | some body => exact .delta hb
  | @delta id body hb =>
    dsimp only [dev]; rw [hb]; exact parRed_refl env body
  | sort l => exact .sort l
  | unit l => exact .unit l
  | triv l => exact .triv l
  | empty l => exact .empty l
  | nat => exact .nat
  | zero => exact .zero
  | natLit n =>
    dsimp only [dev]
    by_cases hn : n = 0
    · subst hn; exact .natLitZero
    · have hne : (n == 0) = false := beq_false_of_ne hn
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact .natLitSucc hn
  | natLitZero => exact .zero
  | @natLitSucc n hn =>
    dsimp only [dev]
    have hne : (n == 0) = false := beq_false_of_ne hn
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact parRed_refl env _
  | sEmpty l => exact .sEmpty l
  | pi _ _ ih1 ih2 => exact .pi ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | @app f f' a a' hf ha ihf iha =>
    cases hf with
    | lam hd hb =>
      cases ihf with
      | lam _ ihb => exact .betaApp ihb iha
    | _ => exact .app ihf iha
  | sigma _ _ ih1 ih2 => exact .sigma ih1 ih2
  | pair _ _ _ _ ih1 ih2 ih3 ih4 => exact .pair ih1 ih2 ih3 ih4
  | @fst p p' hp ihp =>
    cases hp with
    | pair _ _ _ _ =>
      cases ihp with
      | pair _ _ iha _ => exact .betaFst iha
    | _ => exact .fst ihp
  | @snd p p' hp ihp =>
    cases hp with
    | pair _ _ _ _ =>
      cases ihp with
      | pair _ _ _ ihb => exact .betaSnd ihb
    | _ => exact .snd ihp
  | elimEmpty _ _ ih1 ih2 => exact .elimEmpty ih1 ih2
  | sum _ _ ih1 ih2 => exact .sum ih1 ih2
  | inl _ _ _ ih1 ih2 ih3 => exact .inl ih1 ih2 ih3
  | inr _ _ _ ih1 ih2 ih3 => exact .inr ih1 ih2 ih3
  | @case m m' cl cl' cr cr' s s' hm hcl hcr hs ihm ihcl ihcr ihs =>
    cases hs with
    | inl _ _ _ =>
      cases ihs with
      | inl _ _ iha => exact .iotaCaseInl ihcl iha
    | inr _ _ _ =>
      cases ihs with
      | inr _ _ ihb => exact .iotaCaseInr ihcr ihb
    | _ => exact .case ihm ihcl ihcr ihs
  | succ _ ih => exact .succ ih
  | @elimNat m m' b b' st st' s s' hm hb hst hs ihm ihb ihst ihs =>
    cases hs with
    | zero => exact .iotaNatZero ihb
    | natLit n =>
      dsimp only [dev]
      by_cases hn : n = 0
      · subst hn; exact .iotaNatLitZero ihb
      · have hne : (n == 0) = false := beq_false_of_ne hn
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact .iotaNatLitSucc hn ihm ihb ihst
    | natLitZero => exact .iotaNatZero ihb
    | @natLitSucc n hn =>
      dsimp only [dev]
      have hne : (n == 0) = false := beq_false_of_ne hn
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact .iotaNatSucc ihm ihb ihst (parRed_refl env _)
    | succ _ =>
      cases ihs with
      | succ ihk => exact .iotaNatSucc ihm ihb ihst ihk
    | _ => exact .elimNat ihm ihb ihst ihs
  | id _ _ _ ih1 ih2 ih3 => exact .id ih1 ih2 ih3
  | refl _ _ ih1 ih2 => exact .refl ih1 ih2
  | @j m m' b b' eq eq' hm hb heq ihm ihb iheq =>
    cases heq with
    | refl _ _ => exact .iotaJ ihb
    | _ => exact .j ihm ihb iheq
  | sEq _ _ _ ih1 ih2 ih3 => exact .sEq ih1 ih2 ih3
  | sRefl _ _ ih1 ih2 => exact .sRefl ih1 ih2
  | elimSEmpty _ _ ih1 ih2 => exact .elimSEmpty ih1 ih2
  | squash _ ih => exact .squash ih
  | mkSquash _ _ ih1 ih2 => exact .mkSquash ih1 ih2
  | @elimSquash m m' c c' s s' hm hc hs ihm ihc ihs =>
    cases hs with
    | mkSquash _ _ =>
      cases ihs with
      | mkSquash _ iha => exact .iotaSquash ihc iha
    | _ => exact .elimSquash ihm ihc ihs
  | @unsquashEmpty s s' hs ihs =>
    cases hs with
    | mkSquash _ _ =>
      cases ihs with
      | mkSquash _ iha => exact .iotaUnsquashEmpty iha
    | _ => exact .unsquashEmpty ihs
  | w _ _ ih1 ih2 => exact .w ih1 ih2
  | sup _ _ _ _ ih1 ih2 ih3 ih4 => exact .sup ih1 ih2 ih3 ih4
  | @elimW m m' st st' s s' hm hst hs ihm ihst ihs =>
    cases hs with
    | sup _ _ _ _ =>
      cases ihs with
      | sup _ ihp iha ihf => exact .iotaW ihm ihst ihp iha ihf
    | _ => exact .elimW ihm ihst ihs
  | wf _ _ ih1 ih2 => exact .wf ih1 ih2
  | supf _ _ _ _ ih1 ih2 ih3 ih4 => exact .supf ih1 ih2 ih3 ih4
  | @elimWf m m' st st' s s' hm hst hs ihm ihst ihs =>
    cases hs with
    | supf _ _ _ _ =>
      cases ihs with
      | supf ihsh ihar iha ihcs => exact .iotaWf ihm ihst ihsh ihar iha ihcs
    | _ => exact .elimWf ihm ihst ihs
  | betaApp _ _ ih1 ih2 => exact parRed_subst hClosed ih1 ih2
  | betaFst _ ih => exact ih
  | betaSnd _ ih => exact ih
  | iotaNatZero _ ih => exact ih
  | iotaNatLitZero _ ih => exact ih
  | @iotaNatLitSucc m m' b b' st st' n hn _ _ _ ihm ihb ihst =>
    dsimp only [dev]
    have hne : (n == 0) = false := beq_false_of_ne hn
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact parRed_subst2 hClosed ihst (parRed_refl env _)
      (.elimNat ihm ihb ihst (parRed_refl env _))
  | iotaNatSucc _ _ _ _ ihm ihb ihst ihk =>
    exact parRed_subst2 hClosed ihst ihk (.elimNat ihm ihb ihst ihk)
  | iotaCaseInl _ _ ih1 ih2 => exact parRed_subst hClosed ih1 ih2
  | iotaCaseInr _ _ ih1 ih2 => exact parRed_subst hClosed ih1 ih2
  | iotaJ _ ih => exact ih
  | iotaSquash _ _ ih1 ih2 => exact parRed_subst hClosed ih1 ih2
  | iotaUnsquashEmpty _ ih => exact ih
  | iotaW _ _ _ _ _ ihm ihst ihp iha ihf =>
    exact parRed_subst3 hClosed ihst iha ihf
      (.lam (parRed_subst hClosed ihp iha)
        (.elimW (parRed_lift hClosed ihm 1 1) (parRed_lift hClosed ihst 1 3)
          (.app (parRed_lift hClosed ihf 1 0) (.var 0))))
  | iotaWf _ _ _ _ _ _ ihm ihst ihsh ihar iha ihcs =>
    exact parRed_subst3 hClosed ihst iha ihcs
      (.lam (parRed_mkFin (parRed_subst hClosed ihar iha))
        (.elimWf (parRed_lift hClosed ihm 1 1) (parRed_lift hClosed ihst 1 3)
          (parRed_mkNth hClosed
            (parRed_lift hClosed (.wf ihsh ihar) 1 0)
            (parRed_lift hClosed (parRed_subst hClosed ihar iha) 1 0)
            (parRed_lift hClosed ihcs 1 0) (.var 0))))

-- ============================================================================
-- Section 4: Diamond property, Church-Rosser, and βιδ type-former injectivity
-- ============================================================================

theorem parRed_diamond {env : Env} (hClosed : EnvClosed env) {a b c : Expr}
    (hb : ParRed env a b) (hc : ParRed env a c) :
    ∃ d, ParRed env b d ∧ ParRed env c d :=
  ⟨dev env a, parRed_triangle hClosed hb, parRed_triangle hClosed hc⟩

theorem parRedStar_trans {env : Env} {a b c : Expr}
    (h1 : ParRedStar env a b) (h2 : ParRedStar env b c) : ParRedStar env a c := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem parRedStar_strip {env : Env} (hClosed : EnvClosed env) {a b c : Expr}
    (h1 : ParRed env a b) (h2 : ParRedStar env a c) :
    ∃ d, ParRedStar env b d ∧ ParRed env c d := by
  induction h2 generalizing b with
  | refl => exact ⟨b, .refl b, h1⟩
  | step hs _ ih =>
    obtain ⟨m, hm1, hm2⟩ := parRed_diamond hClosed h1 hs
    obtain ⟨d, hd1, hd2⟩ := ih hm2
    exact ⟨d, .step hm1 hd1, hd2⟩

/-- Full Church-Rosser confluence for `ParRedStar` under `EnvClosed env`. -/
theorem parRedStar_confluence {env : Env} (hClosed : EnvClosed env) {a b c : Expr}
    (h1 : ParRedStar env a b) (h2 : ParRedStar env a c) :
    ∃ d, ParRedStar env b d ∧ ParRedStar env c d := by
  induction h1 generalizing c with
  | refl => exact ⟨c, h2, .refl c⟩
  | step hs _ ih =>
    obtain ⟨m, hm1, hm2⟩ := parRedStar_strip hClosed hs h2
    obtain ⟨d, hd1, hd2⟩ := ih hm1
    exact ⟨d, hd1, parRedStar_trans (.step hm2 (.refl _)) hd2⟩

/-- Church-Rosser for `ConvPar`: convertible terms have a common `ParRedStar` reduct. -/
theorem convPar_churchRosser {env : Env} (hClosed : EnvClosed env) {a b : Expr}
    (h : ConvPar env a b) : ∃ c, ParRedStar env a c ∧ ParRedStar env b c := by
  induction h with
  | refl a => exact ⟨a, .refl a, .refl a⟩
  | step hs => exact ⟨_, .step hs (.refl _), .refl _⟩
  | symm _ ih => obtain ⟨c, h1, h2⟩ := ih; exact ⟨c, h2, h1⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨c1, ha, hb1⟩ := ih1
    obtain ⟨c2, hb2, hc⟩ := ih2
    obtain ⟨d, hd1, hd2⟩ := parRedStar_confluence hClosed hb1 hb2
    exact ⟨d, parRedStar_trans ha hd1, parRedStar_trans hc hd2⟩

/-- Confluence corollary for weak-head `Reduces`: any two reduction paths join
    under `ParRedStar`. -/
theorem reduces_confluence {env : Env} (hClosed : EnvClosed env) {a b c : Expr}
    (h1 : Reduces env a b) (h2 : Reduces env a c) :
    ∃ d, ParRedStar env b d ∧ ParRedStar env c d :=
  parRedStar_confluence hClosed (reduces_to_parRedStar h1) (reduces_to_parRedStar h2)

theorem parRedStar_to_convPar {env : Env} {a b : Expr} (h : ParRedStar env a b) :
    ConvPar env a b := by
  induction h with
  | refl a => exact .refl a
  | step hs _ ih => exact .trans (.step hs) ih

-- ---- Preservation of head constructors under `ParRedStar` ----

theorem parRedStar_sort {env : Env} {l : Level} {x : Expr}
    (h : ParRedStar env (.sort l) x) : x = .sort l := by
  suffices ∀ a, ParRedStar env a x → a = .sort l → x = .sort l from this _ h rfl
  intro a h'
  clear h
  induction h' with
  | refl => intro ha; exact ha
  | step hs _ ih => intro ha; subst ha; cases hs; exact ih rfl

theorem parRedStar_empty {env : Env} {l : Level} {x : Expr}
    (h : ParRedStar env (.empty l) x) : x = .empty l := by
  suffices ∀ a, ParRedStar env a x → a = .empty l → x = .empty l from this _ h rfl
  intro a h'
  clear h
  induction h' with
  | refl => intro ha; exact ha
  | step hs _ ih => intro ha; subst ha; cases hs; exact ih rfl

theorem parRedStar_sEmpty {env : Env} {l : Level} {x : Expr}
    (h : ParRedStar env (.sEmpty l) x) : x = .sEmpty l := by
  suffices ∀ a, ParRedStar env a x → a = .sEmpty l → x = .sEmpty l from this _ h rfl
  intro a h'
  clear h
  induction h' with
  | refl => intro ha; exact ha
  | step hs _ ih => intro ha; subst ha; cases hs; exact ih rfl

theorem parRedStar_pi {env : Env} {d c x : Expr}
    (h : ParRedStar env (.pi d c) x) :
    ∃ d' c', x = .pi d' c' ∧ ParRedStar env d d' ∧ ParRedStar env c c' := by
  generalize heq : Expr.pi d c = a at h
  induction h generalizing d c with
  | refl => exact ⟨d, c, heq.symm, .refl d, .refl c⟩
  | step hs _ ih =>
    subst heq
    cases hs with
    | pi hd hc =>
      obtain ⟨d', c', hx, hd', hc'⟩ := ih rfl
      exact ⟨d', c', hx, .step hd hd', .step hc hc'⟩

theorem parRedStar_sigma {env : Env} {a b x : Expr}
    (h : ParRedStar env (.sigma a b) x) :
    ∃ a' b', x = .sigma a' b' ∧ ParRedStar env a a' ∧ ParRedStar env b b' := by
  generalize heq : Expr.sigma a b = t at h
  induction h generalizing a b with
  | refl => exact ⟨a, b, heq.symm, .refl a, .refl b⟩
  | step hs _ ih =>
    subst heq
    cases hs with
    | sigma ha hb =>
      obtain ⟨a', b', hx, ha', hb'⟩ := ih rfl
      exact ⟨a', b', hx, .step ha ha', .step hb hb'⟩

theorem parRedStar_sum {env : Env} {a b x : Expr}
    (h : ParRedStar env (.sum a b) x) :
    ∃ a' b', x = .sum a' b' ∧ ParRedStar env a a' ∧ ParRedStar env b b' := by
  generalize heq : Expr.sum a b = t at h
  induction h generalizing a b with
  | refl => exact ⟨a, b, heq.symm, .refl a, .refl b⟩
  | step hs _ ih =>
    subst heq
    cases hs with
    | sum ha hb =>
      obtain ⟨a', b', hx, ha', hb'⟩ := ih rfl
      exact ⟨a', b', hx, .step ha ha', .step hb hb'⟩

theorem parRedStar_id {env : Env} {t l r x : Expr}
    (h : ParRedStar env (.id t l r) x) :
    ∃ t' l' r', x = .id t' l' r' ∧ ParRedStar env t t' ∧ ParRedStar env l l' ∧ ParRedStar env r r' := by
  generalize heq : Expr.id t l r = e at h
  induction h generalizing t l r with
  | refl => exact ⟨t, l, r, heq.symm, .refl t, .refl l, .refl r⟩
  | step hs _ ih =>
    subst heq
    cases hs with
    | id ht hl hr =>
      obtain ⟨t', l', r', hx, ht', hl', hr'⟩ := ih rfl
      exact ⟨t', l', r', hx, .step ht ht', .step hl hl', .step hr hr'⟩

theorem parRedStar_squash {env : Env} {a x : Expr}
    (h : ParRedStar env (.squash a) x) :
    ∃ a', x = .squash a' ∧ ParRedStar env a a' := by
  generalize heq : Expr.squash a = e at h
  induction h generalizing a with
  | refl => exact ⟨a, heq.symm, .refl a⟩
  | step hs _ ih =>
    subst heq
    cases hs with
    | squash ha =>
      obtain ⟨a', hx, ha'⟩ := ih rfl
      exact ⟨a', hx, .step ha ha'⟩

theorem parRedStar_w {env : Env} {s p x : Expr}
    (h : ParRedStar env (.w s p) x) :
    ∃ s' p', x = .w s' p' ∧ ParRedStar env s s' ∧ ParRedStar env p p' := by
  generalize heq : Expr.w s p = e at h
  induction h generalizing s p with
  | refl => exact ⟨s, p, heq.symm, .refl s, .refl p⟩
  | step hs _ ih =>
    subst heq
    cases hs with
    | w h1 h2 =>
      obtain ⟨s', p', hx, h1', h2'⟩ := ih rfl
      exact ⟨s', p', hx, .step h1 h1', .step h2 h2'⟩

theorem parRedStar_wf {env : Env} {l : Level} {s n x : Expr}
    (h : ParRedStar env (.wf l s n) x) :
    ∃ s' n', x = .wf l s' n' ∧ ParRedStar env s s' ∧ ParRedStar env n n' := by
  generalize heq : Expr.wf l s n = e at h
  induction h generalizing s n with
  | refl => exact ⟨s, n, heq.symm, .refl s, .refl n⟩
  | step hs _ ih =>
    subst heq
    cases hs with
    | wf h1 h2 =>
      obtain ⟨s', n', hx, h1', h2'⟩ := ih rfl
      exact ⟨s', n', hx, .step h1 h1', .step h2 h2'⟩

-- ---- Unconditional βιδ type-former injectivity & disjointness for `ConvPar` ----

theorem convPar_sort_inj {env : Env} (hClosed : EnvClosed env) {l1 l2 : Level}
    (h : ConvPar env (.sort l1) (.sort l2)) : l1 = l2 := by
  obtain ⟨c, h1, h2⟩ := convPar_churchRosser hClosed h
  rw [parRedStar_sort h1] at h2
  have := parRedStar_sort h2
  injection this

theorem convPar_empty_inj {env : Env} (hClosed : EnvClosed env) {l1 l2 : Level}
    (h : ConvPar env (.empty l1) (.empty l2)) : l1 = l2 := by
  obtain ⟨c, h1, h2⟩ := convPar_churchRosser hClosed h
  rw [parRedStar_empty h1] at h2
  have := parRedStar_empty h2
  injection this

theorem convPar_sEmpty_inj {env : Env} (hClosed : EnvClosed env) {l1 l2 : Level}
    (h : ConvPar env (.sEmpty l1) (.sEmpty l2)) : l1 = l2 := by
  obtain ⟨c, h1, h2⟩ := convPar_churchRosser hClosed h
  rw [parRedStar_sEmpty h1] at h2
  have := parRedStar_sEmpty h2
  injection this

theorem convPar_pi_inj {env : Env} (hClosed : EnvClosed env) {d1 c1 d2 c2 : Expr}
    (h : ConvPar env (.pi d1 c1) (.pi d2 c2)) :
    ConvPar env d1 d2 ∧ ConvPar env c1 c2 := by
  obtain ⟨x, h1, h2⟩ := convPar_churchRosser hClosed h
  obtain ⟨d1', c1', hx1, hd1, hc1⟩ := parRedStar_pi h1
  obtain ⟨d2', c2', hx2, hd2, hc2⟩ := parRedStar_pi h2
  rw [hx1] at hx2; cases hx2
  exact ⟨.trans (parRedStar_to_convPar hd1) (.symm (parRedStar_to_convPar hd2)),
         .trans (parRedStar_to_convPar hc1) (.symm (parRedStar_to_convPar hc2))⟩

theorem convPar_sigma_inj {env : Env} (hClosed : EnvClosed env) {a1 b1 a2 b2 : Expr}
    (h : ConvPar env (.sigma a1 b1) (.sigma a2 b2)) :
    ConvPar env a1 a2 ∧ ConvPar env b1 b2 := by
  obtain ⟨x, h1, h2⟩ := convPar_churchRosser hClosed h
  obtain ⟨a1', b1', hx1, ha1, hb1⟩ := parRedStar_sigma h1
  obtain ⟨a2', b2', hx2, ha2, hb2⟩ := parRedStar_sigma h2
  rw [hx1] at hx2; cases hx2
  exact ⟨.trans (parRedStar_to_convPar ha1) (.symm (parRedStar_to_convPar ha2)),
         .trans (parRedStar_to_convPar hb1) (.symm (parRedStar_to_convPar hb2))⟩

theorem convPar_sum_inj {env : Env} (hClosed : EnvClosed env) {a1 b1 a2 b2 : Expr}
    (h : ConvPar env (.sum a1 b1) (.sum a2 b2)) :
    ConvPar env a1 a2 ∧ ConvPar env b1 b2 := by
  obtain ⟨x, h1, h2⟩ := convPar_churchRosser hClosed h
  obtain ⟨a1', b1', hx1, ha1, hb1⟩ := parRedStar_sum h1
  obtain ⟨a2', b2', hx2, ha2, hb2⟩ := parRedStar_sum h2
  rw [hx1] at hx2; cases hx2
  exact ⟨.trans (parRedStar_to_convPar ha1) (.symm (parRedStar_to_convPar ha2)),
         .trans (parRedStar_to_convPar hb1) (.symm (parRedStar_to_convPar hb2))⟩

theorem convPar_id_inj {env : Env} (hClosed : EnvClosed env) {t1 l1 r1 t2 l2 r2 : Expr}
    (h : ConvPar env (.id t1 l1 r1) (.id t2 l2 r2)) :
    ConvPar env t1 t2 ∧ ConvPar env l1 l2 ∧ ConvPar env r1 r2 := by
  obtain ⟨x, h1, h2⟩ := convPar_churchRosser hClosed h
  obtain ⟨t1', l1', r1', hx1, ht1, hl1, hr1⟩ := parRedStar_id h1
  obtain ⟨t2', l2', r2', hx2, ht2, hl2, hr2⟩ := parRedStar_id h2
  rw [hx1] at hx2; cases hx2
  exact ⟨.trans (parRedStar_to_convPar ht1) (.symm (parRedStar_to_convPar ht2)),
         .trans (parRedStar_to_convPar hl1) (.symm (parRedStar_to_convPar hl2)),
         .trans (parRedStar_to_convPar hr1) (.symm (parRedStar_to_convPar hr2))⟩

theorem convPar_squash_inj {env : Env} (hClosed : EnvClosed env) {a1 a2 : Expr}
    (h : ConvPar env (.squash a1) (.squash a2)) : ConvPar env a1 a2 := by
  obtain ⟨x, h1, h2⟩ := convPar_churchRosser hClosed h
  obtain ⟨a1', hx1, ha1⟩ := parRedStar_squash h1
  obtain ⟨a2', hx2, ha2⟩ := parRedStar_squash h2
  rw [hx1] at hx2; cases hx2
  exact .trans (parRedStar_to_convPar ha1) (.symm (parRedStar_to_convPar ha2))

theorem convPar_w_inj {env : Env} (hClosed : EnvClosed env) {s1 p1 s2 p2 : Expr}
    (h : ConvPar env (.w s1 p1) (.w s2 p2)) :
    ConvPar env s1 s2 ∧ ConvPar env p1 p2 := by
  obtain ⟨x, h1, h2⟩ := convPar_churchRosser hClosed h
  obtain ⟨s1', p1', hx1, hs1, hp1⟩ := parRedStar_w h1
  obtain ⟨s2', p2', hx2, hs2, hp2⟩ := parRedStar_w h2
  rw [hx1] at hx2; cases hx2
  exact ⟨.trans (parRedStar_to_convPar hs1) (.symm (parRedStar_to_convPar hs2)),
         .trans (parRedStar_to_convPar hp1) (.symm (parRedStar_to_convPar hp2))⟩

theorem convPar_wf_inj {env : Env} (hClosed : EnvClosed env) {l1 l2 : Level} {s1 n1 s2 n2 : Expr}
    (h : ConvPar env (.wf l1 s1 n1) (.wf l2 s2 n2)) :
    l1 = l2 ∧ ConvPar env s1 s2 ∧ ConvPar env n1 n2 := by
  obtain ⟨x, h1, h2⟩ := convPar_churchRosser hClosed h
  obtain ⟨s1', n1', hx1, hs1, hn1⟩ := parRedStar_wf h1
  obtain ⟨s2', n2', hx2, hs2, hn2⟩ := parRedStar_wf h2
  rw [hx1] at hx2; cases hx2
  exact ⟨rfl,
         .trans (parRedStar_to_convPar hs1) (.symm (parRedStar_to_convPar hs2)),
         .trans (parRedStar_to_convPar hn1) (.symm (parRedStar_to_convPar hn2))⟩

theorem convPar_sort_ne_pi {env : Env} (hClosed : EnvClosed env) {l : Level} {d c : Expr}
    (h : ConvPar env (.sort l) (.pi d c)) : False := by
  obtain ⟨x, h1, h2⟩ := convPar_churchRosser hClosed h
  have hs := parRedStar_sort h1
  obtain ⟨d', c', hp, _, _⟩ := parRedStar_pi h2
  rw [hs] at hp; cases hp

end CoreKernel.Spec
