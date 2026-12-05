import CoreKernel.Expr
import CoreKernel.Subst
import CoreKernel.Reduce

/-!
Declarative small-step reduction (`Step`), multi-step reduction (`Reduces`),
soundness of executable `CoreKernel.whnf` and `CoreKernel.unfoldHeadOnce`,
and reduction laws for derived `mkVec` / `mkFin`.

Zero `sorry`, zero extra axioms.
-/

namespace CoreKernel.Spec

/-- Declarative one-step weak-head reduction (β, ι, δ, `natLit` peel, and
    elimination-head congruences). -/
inductive Step (env : Env) : Expr → Expr → Prop where
  -- δ-unfolding of defined globals
  | delta {id : UInt32} {body : Expr} :
      env.body id = some body →
      Step env (.const id) body
  -- β / ι rules
  | betaApp {dom body arg : Expr} :
      Step env (.app (.lam dom body) arg) (subst body arg)
  | betaFst {aT bT a b : Expr} :
      Step env (.fst (.pair aT bT a b)) a
  | betaSnd {aT bT a b : Expr} :
      Step env (.snd (.pair aT bT a b)) b
  | iotaNatZero {m b st : Expr} :
      Step env (.elimNat m b st .zero) b
  | iotaNatLitZero {m b st : Expr} :
      Step env (.elimNat m b st (.natLit 0)) b
  | iotaNatLitSucc {m b st : Expr} {n : UInt64} (hn : n ≠ 0) :
      Step env (.elimNat m b st (.natLit n))
        (let k := if n == 1 then .zero else .natLit (n - 1)
         subst2 st k (.elimNat m b st k))
  | iotaNatSucc {m b st k : Expr} :
      Step env (.elimNat m b st (.succ k)) (subst2 st k (.elimNat m b st k))
  | iotaCaseInl {m cl cr aT bT a : Expr} :
      Step env (.case m cl cr (.inl aT bT a)) (subst cl a)
  | iotaCaseInr {m cl cr aT bT b : Expr} :
      Step env (.case m cl cr (.inr aT bT b)) (subst cr b)
  | iotaJ {m b aT a : Expr} :
      Step env (.j m b (.refl aT a)) b
  | iotaSquash {m c aT a : Expr} :
      Step env (.elimSquash m c (.mkSquash aT a)) (subst c a)
  | iotaUnsquashEmpty {aT a : Expr} :
      Step env (.unsquashEmpty (.mkSquash aT a)) a
  | iotaW {m st shape pos a f : Expr} :
      Step env (.elimW m st (.sup shape pos a f))
        (let dom := subst pos a
         let ih := .lam dom (.elimW (lift m 1 1) (lift st 1 3) (.app (lift f 1 0) (.var 0)))
         subst3 st a f ih)
  | iotaWf {l : Level} {m st shape arity a cs : Expr} :
      Step env (.elimWf m st (.supf l shape arity a cs))
        (let wfTy := .wf l shape arity
         let nA := subst arity a
         let child := mkNth l (lift wfTy 1 0) (lift nA 1 0) (lift cs 1 0) (.var 0)
         let ih := .lam (mkFin nA) (.elimWf (lift m 1 1) (lift st 1 3) child)
         subst3 st a cs ih)
  -- Head-position congruences (evaluation contexts)
  | congApp {f f' a : Expr} :
      Step env f f' → Step env (.app f a) (.app f' a)
  | congFst {p p' : Expr} :
      Step env p p' → Step env (.fst p) (.fst p')
  | congSnd {p p' : Expr} :
      Step env p p' → Step env (.snd p) (.snd p')
  | congElimEmpty {m s s' : Expr} :
      Step env s s' → Step env (.elimEmpty m s) (.elimEmpty m s')
  | congElimSEmpty {m s s' : Expr} :
      Step env s s' → Step env (.elimSEmpty m s) (.elimSEmpty m s')
  | congElimNat {m b st s s' : Expr} :
      Step env s s' → Step env (.elimNat m b st s) (.elimNat m b st s')
  | congCase {m cl cr s s' : Expr} :
      Step env s s' → Step env (.case m cl cr s) (.case m cl cr s')
  | congJ {m b eq eq' : Expr} :
      Step env eq eq' → Step env (.j m b eq) (.j m b eq')
  | congElimSquash {m c s s' : Expr} :
      Step env s s' → Step env (.elimSquash m c s) (.elimSquash m c s')
  | congUnsquashEmpty {s s' : Expr} :
      Step env s s' → Step env (.unsquashEmpty s) (.unsquashEmpty s')
  | congElimW {m st s s' : Expr} :
      Step env s s' → Step env (.elimW m st s) (.elimW m st s')
  | congElimWf {m st s s' : Expr} :
      Step env s s' → Step env (.elimWf m st s) (.elimWf m st s')

/-- Reflexive-transitive closure of `Step`. -/
inductive Reduces (env : Env) : Expr → Expr → Prop where
  | refl (a : Expr) : Reduces env a a
  | step {a b c : Expr} : Step env a b → Reduces env b c → Reduces env a c

namespace Reduces

theorem single {env : Env} {a b : Expr} (h : Step env a b) : Reduces env a b :=
  .step h (.refl b)

theorem trans {env : Env} {a b c : Expr}
    (h1 : Reduces env a b) (h2 : Reduces env b c) : Reduces env a c := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem congApp {env : Env} {f f' a : Expr} (h : Reduces env f f') :
    Reduces env (.app f a) (.app f' a) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.congApp hs) ih

theorem congFst {env : Env} {p p' : Expr} (h : Reduces env p p') :
    Reduces env (.fst p) (.fst p') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.congFst hs) ih

theorem congSnd {env : Env} {p p' : Expr} (h : Reduces env p p') :
    Reduces env (.snd p) (.snd p') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.congSnd hs) ih

theorem congElimNat {env : Env} {m b st s s' : Expr} (h : Reduces env s s') :
    Reduces env (.elimNat m b st s) (.elimNat m b st s') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.congElimNat hs) ih

theorem congCase {env : Env} {m cl cr s s' : Expr} (h : Reduces env s s') :
    Reduces env (.case m cl cr s) (.case m cl cr s') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.congCase hs) ih

theorem congJ {env : Env} {m b eq eq' : Expr} (h : Reduces env eq eq') :
    Reduces env (.j m b eq) (.j m b eq') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.congJ hs) ih

theorem congElimSquash {env : Env} {m c s s' : Expr} (h : Reduces env s s') :
    Reduces env (.elimSquash m c s) (.elimSquash m c s') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.congElimSquash hs) ih

theorem congUnsquashEmpty {env : Env} {s s' : Expr} (h : Reduces env s s') :
    Reduces env (.unsquashEmpty s) (.unsquashEmpty s') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.congUnsquashEmpty hs) ih

theorem congElimW {env : Env} {m st s s' : Expr} (h : Reduces env s s') :
    Reduces env (.elimW m st s) (.elimW m st s') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.congElimW hs) ih

theorem congElimWf {env : Env} {m st s s' : Expr} (h : Reduces env s s') :
    Reduces env (.elimWf m st s) (.elimWf m st s') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.congElimWf hs) ih

end Reduces

-- ---- Soundness of executable `unfoldHeadOnce` ----

/-- Every single δ-lazy head unfolding step performed by `K0` is a valid
    declarative `Step`. -/
theorem unfoldHeadOnce_sound (env : Env) :
    ∀ {e e' : Expr}, unfoldHeadOnce env e = some e' → Step env e e'
  | .const id, _, h => .delta h
  | .app f a, _, h => by
      simp only [unfoldHeadOnce, Option.map_eq_some_iff] at h
      obtain ⟨f', hf, rfl⟩ := h
      exact .congApp (unfoldHeadOnce_sound env hf)
  | .fst p, _, h => by
      simp only [unfoldHeadOnce, Option.map_eq_some_iff] at h
      obtain ⟨p', hp, rfl⟩ := h
      exact .congFst (unfoldHeadOnce_sound env hp)
  | .snd p, _, h => by
      simp only [unfoldHeadOnce, Option.map_eq_some_iff] at h
      obtain ⟨p', hp, rfl⟩ := h
      exact .congSnd (unfoldHeadOnce_sound env hp)
  | .elimEmpty m s, _, h => by
      simp only [unfoldHeadOnce, Option.map_eq_some_iff] at h
      obtain ⟨s', hs, rfl⟩ := h
      exact .congElimEmpty (unfoldHeadOnce_sound env hs)
  | .elimSEmpty m s, _, h => by
      simp only [unfoldHeadOnce, Option.map_eq_some_iff] at h
      obtain ⟨s', hs, rfl⟩ := h
      exact .congElimSEmpty (unfoldHeadOnce_sound env hs)
  | .case m cl cr s, _, h => by
      simp only [unfoldHeadOnce, Option.map_eq_some_iff] at h
      obtain ⟨s', hs, rfl⟩ := h
      exact .congCase (unfoldHeadOnce_sound env hs)
  | .elimNat m b st s, _, h => by
      simp only [unfoldHeadOnce, Option.map_eq_some_iff] at h
      obtain ⟨s', hs, rfl⟩ := h
      exact .congElimNat (unfoldHeadOnce_sound env hs)
  | .j m b eq, _, h => by
      simp only [unfoldHeadOnce, Option.map_eq_some_iff] at h
      obtain ⟨eq', heq, rfl⟩ := h
      exact .congJ (unfoldHeadOnce_sound env heq)
  | .elimSquash m c s, _, h => by
      simp only [unfoldHeadOnce, Option.map_eq_some_iff] at h
      obtain ⟨s', hs, rfl⟩ := h
      exact .congElimSquash (unfoldHeadOnce_sound env hs)
  | .unsquashEmpty s, _, h => by
      simp only [unfoldHeadOnce, Option.map_eq_some_iff] at h
      obtain ⟨s', hs, rfl⟩ := h
      exact .congUnsquashEmpty (unfoldHeadOnce_sound env hs)
  | .elimW m st s, _, h => by
      simp only [unfoldHeadOnce, Option.map_eq_some_iff] at h
      obtain ⟨s', hs, rfl⟩ := h
      exact .congElimW (unfoldHeadOnce_sound env hs)
  | .elimWf m st s, _, h => by
      simp only [unfoldHeadOnce, Option.map_eq_some_iff] at h
      obtain ⟨s', hs, rfl⟩ := h
      exact .congElimWf (unfoldHeadOnce_sound env hs)
  | .var _, _, h | .sort _, _, h | .pi _ _, _, h | .lam _ _, _, h
  | .sigma _ _, _, h | .pair _ _ _ _, _, h | .unit _, _, h | .triv _, _, h
  | .empty _, _, h | .sum _ _, _, h | .inl _ _ _, _, h | .inr _ _ _, _, h
  | .nat, _, h | .zero, _, h | .natLit _, _, h | .succ _, _, h
  | .id _ _ _, _, h | .refl _ _, _, h | .sEq _ _ _, _, h | .sRefl _ _, _, h
  | .sEmpty _, _, h | .squash _, _, h | .mkSquash _ _, _, h
  | .w _ _, _, h | .sup _ _ _ _, _, h | .wf _ _ _, _, h | .supf _ _ _ _ _, _, h => by
      simp [unfoldHeadOnce] at h

-- ---- Soundness of executable `whnf` ----

private theorem liftRes_ok_iff {α : Type} {f1 f2 : Nat} {res : FuelRes α f1}
    {h : f1 ≤ f2} {a : α} {r : { r : Nat // r ≤ f2 }} :
    liftRes res h = .ok (a, r) → ∃ r' : { r' : Nat // r' ≤ f1 }, res = .ok (a, r') := by
  cases res with
  | error e => intro he; cases he
  | ok p =>
    rcases p with ⟨a', ⟨r', hr'⟩⟩
    intro he
    simp only [liftRes] at he
    cases he
    exact ⟨⟨r', hr'⟩, rfl⟩

/-- Every result returned by executable `CoreKernel.whnf` (whether δ-transparent
    or δ-opaque) is a valid multi-step declarative reduct of its input. -/
theorem whnf_sound (env : Env) (unfoldDelta : Bool) :
    ∀ (fuel : Nat) (e w : Expr) (rem : { r : Nat // r ≤ fuel }),
      whnf env e unfoldDelta fuel = .ok (w, rem) →
      Reduces env e w := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro e w rem h
    cases fuel with
    | zero => simp [whnf] at h
    | succ fuel' =>
      cases e with
      | const id =>
        simp only [whnf] at h
        split at h
        · split at h
          · rename_i body hbody
            obtain ⟨r', hr'⟩ := liftRes_ok_iff h
            exact .step (.delta hbody) (ih fuel' (by omega) body w r' hr')
          · cases h; exact .refl _
        · cases h; exact .refl _

      | app fun_ arg =>
        simp only [whnf] at h
        cases hf : whnf env fun_ unfoldDelta fuel' with
        | error err => rw [hf] at h; cases h
        | ok resF =>
          rcases resF with ⟨f, ⟨r1, hr1⟩⟩
          rw [hf] at h
          have redF := ih fuel' (by omega) fun_ f ⟨r1, hr1⟩ hf
          cases f with
          | lam dom body =>
            obtain ⟨r', hr'⟩ := liftRes_ok_iff h
            have redBody := ih r1 (by omega) (subst body arg) w r' hr'
            exact (redF.congApp).trans (.step .betaApp redBody)
          | _ =>
            cases h
            exact redF.congApp

      | fst p =>
        simp only [whnf] at h
        cases hp : whnf env p unfoldDelta fuel' with
        | error err => rw [hp] at h; cases h
        | ok resP =>
          rcases resP with ⟨pw, ⟨r1, hr1⟩⟩
          rw [hp] at h
          have redP := ih fuel' (by omega) p pw ⟨r1, hr1⟩ hp
          cases pw with
          | pair aT bT a b =>
            obtain ⟨r', hr'⟩ := liftRes_ok_iff h
            exact (redP.congFst).trans (.step .betaFst (ih r1 (by omega) a w r' hr'))
          | _ =>
            cases h; exact redP.congFst

      | snd p =>
        simp only [whnf] at h
        cases hp : whnf env p unfoldDelta fuel' with
        | error err => rw [hp] at h; cases h
        | ok resP =>
          rcases resP with ⟨pw, ⟨r1, hr1⟩⟩
          rw [hp] at h
          have redP := ih fuel' (by omega) p pw ⟨r1, hr1⟩ hp
          cases pw with
          | pair aT bT a b =>
            obtain ⟨r', hr'⟩ := liftRes_ok_iff h
            exact (redP.congSnd).trans (.step .betaSnd (ih r1 (by omega) b w r' hr'))
          | _ =>
            cases h; exact redP.congSnd

      | elimNat motive base step scrut =>
        simp only [whnf] at h
        cases hs : whnf env scrut unfoldDelta fuel' with
        | error err => rw [hs] at h; cases h
        | ok resS =>
          rcases resS with ⟨s, ⟨r1, hr1⟩⟩
          rw [hs] at h
          have redS := ih fuel' (by omega) scrut s ⟨r1, hr1⟩ hs
          cases s with
          | zero =>
            obtain ⟨r', hr'⟩ := liftRes_ok_iff h
            exact (redS.congElimNat).trans (.step .iotaNatZero (ih r1 (by omega) base w r' hr'))
          | natLit n =>
            simp only at h
            by_cases hn : n = 0
            · subst hn
              simp only [beq_self_eq_true, ↓reduceIte] at h
              obtain ⟨r', hr'⟩ := liftRes_ok_iff h
              exact (redS.congElimNat).trans (.step .iotaNatLitZero (ih r1 (by omega) base w r' hr'))
            · have hbeq : (n == 0) = false := beq_false_of_ne hn
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨r', hr'⟩ := liftRes_ok_iff h
              exact (redS.congElimNat).trans (.step (.iotaNatLitSucc hn) (ih r1 (by omega) _ w r' hr'))
          | succ k =>
            obtain ⟨r', hr'⟩ := liftRes_ok_iff h
            exact (redS.congElimNat).trans (.step .iotaNatSucc (ih r1 (by omega) _ w r' hr'))
          | _ =>
            cases h; exact redS.congElimNat

      | case motive caseL caseR scrut =>
        simp only [whnf] at h
        cases hs : whnf env scrut unfoldDelta fuel' with
        | error err => rw [hs] at h; cases h
        | ok resS =>
          rcases resS with ⟨s, ⟨r1, hr1⟩⟩
          rw [hs] at h
          have redS := ih fuel' (by omega) scrut s ⟨r1, hr1⟩ hs
          cases s with
          | inl aT bT a =>
            obtain ⟨r', hr'⟩ := liftRes_ok_iff h
            exact (redS.congCase).trans (.step .iotaCaseInl (ih r1 (by omega) _ w r' hr'))
          | inr aT bT b =>
            obtain ⟨r', hr'⟩ := liftRes_ok_iff h
            exact (redS.congCase).trans (.step .iotaCaseInr (ih r1 (by omega) _ w r' hr'))
          | _ =>
            cases h; exact redS.congCase

      | j motive base eq =>
        simp only [whnf] at h
        cases hs : whnf env eq unfoldDelta fuel' with
        | error err => rw [hs] at h; cases h
        | ok resS =>
          rcases resS with ⟨s, ⟨r1, hr1⟩⟩
          rw [hs] at h
          have redS := ih fuel' (by omega) eq s ⟨r1, hr1⟩ hs
          cases s with
          | refl aT a =>
            obtain ⟨r', hr'⟩ := liftRes_ok_iff h
            exact (redS.congJ).trans (.step .iotaJ (ih r1 (by omega) base w r' hr'))
          | _ =>
            cases h; exact redS.congJ

      | elimSquash motive case scrut =>
        simp only [whnf] at h
        cases hs : whnf env scrut unfoldDelta fuel' with
        | error err => rw [hs] at h; cases h
        | ok resS =>
          rcases resS with ⟨s, ⟨r1, hr1⟩⟩
          rw [hs] at h
          have redS := ih fuel' (by omega) scrut s ⟨r1, hr1⟩ hs
          cases s with
          | mkSquash aT a =>
            obtain ⟨r', hr'⟩ := liftRes_ok_iff h
            exact (redS.congElimSquash).trans (.step .iotaSquash (ih r1 (by omega) _ w r' hr'))
          | _ =>
            cases h; exact redS.congElimSquash

      | unsquashEmpty scrut =>
        simp only [whnf] at h
        cases hs : whnf env scrut unfoldDelta fuel' with
        | error err => rw [hs] at h; cases h
        | ok resS =>
          rcases resS with ⟨s, ⟨r1, hr1⟩⟩
          rw [hs] at h
          have redS := ih fuel' (by omega) scrut s ⟨r1, hr1⟩ hs
          cases s with
          | mkSquash aT a =>
            obtain ⟨r', hr'⟩ := liftRes_ok_iff h
            exact (redS.congUnsquashEmpty).trans (.step .iotaUnsquashEmpty (ih r1 (by omega) a w r' hr'))
          | _ =>
            cases h; exact redS.congUnsquashEmpty

      | elimW motive step scrut =>
        simp only [whnf] at h
        cases hs : whnf env scrut unfoldDelta fuel' with
        | error err => rw [hs] at h; cases h
        | ok resS =>
          rcases resS with ⟨s, ⟨r1, hr1⟩⟩
          rw [hs] at h
          have redS := ih fuel' (by omega) scrut s ⟨r1, hr1⟩ hs
          cases s with
          | sup shape pos a f =>
            obtain ⟨r', hr'⟩ := liftRes_ok_iff h
            exact (redS.congElimW).trans (.step .iotaW (ih r1 (by omega) _ w r' hr'))
          | _ =>
            cases h; exact redS.congElimW

      | elimWf motive step scrut =>
        simp only [whnf] at h
        cases hs : whnf env scrut unfoldDelta fuel' with
        | error err => rw [hs] at h; cases h
        | ok resS =>
          rcases resS with ⟨s, ⟨r1, hr1⟩⟩
          rw [hs] at h
          have redS := ih fuel' (by omega) scrut s ⟨r1, hr1⟩ hs
          cases s with
          | supf l shape arity a cs =>
            obtain ⟨r', hr'⟩ := liftRes_ok_iff h
            exact (redS.congElimWf).trans (.step .iotaWf (ih r1 (by omega) _ w r' hr'))
          | _ =>
            cases h; exact redS.congElimWf

      | var _ | sort _ | pi _ _ | lam _ _ | sigma _ _ | pair _ _ _ _
      | unit _ | triv _ | empty _ | elimEmpty _ _ | sum _ _ | inl _ _ _ | inr _ _ _
      | nat | zero | natLit _ | succ _ | id _ _ _ | refl _ _ | sEq _ _ _ | sRefl _ _
      | sEmpty _ | elimSEmpty _ _ | squash _ | mkSquash _ _ | w _ _ | sup _ _ _ _
      | wf _ _ _ | supf _ _ _ _ _ =>
        simp only [whnf, okFuel] at h
        cases h
        exact .refl _

-- ---- Derived Vec and Fin satisfy Heather's exact primitive reduction laws ----

/-- `Vec^l(T; 0) ⇝ Unit^l`. -/
theorem mkVec_zero_reduces (env : Env) (l : Level) (elem : Expr) :
    Step env (mkVec l elem .zero) (.unit l) :=
  .iotaNatZero

/-- `Fin(0) ⇝ Empty^0`. -/
theorem mkFin_zero_reduces (env : Env) :
    Step env (mkFin .zero) (.empty 0) :=
  .iotaNatZero

theorem lift_zero (e : Expr) (c : UInt32 := 0) : lift e 0 c = e := by
  unfold lift; rfl

/-- `Fin(S k) ⇝ Unit^0 + Fin(k)`. -/
theorem mkFin_succ_reduces (env : Env) (k : Expr) :
    Step env (mkFin (.succ k)) (.sum (.unit 0) (mkFin k)) := by
  have h : subst2 (.sum (.unit 0) (.var 0)) k (mkFin k) = .sum (.unit 0) (mkFin k) := by
    simp [subst2, subst, substAt, lift_zero]
  rw [← h]
  exact .iotaNatSucc

end CoreKernel.Spec
