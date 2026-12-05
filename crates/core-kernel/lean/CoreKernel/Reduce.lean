import CoreKernel.Expr
import CoreKernel.Subst
import CoreKernel.Fuel

/-!
Total, fuel-bounded weak-head reduction (`whnf`) for `K0`
(Lean 4 twin of `crates/core-kernel/src/reduce.rs`).
-/

namespace CoreKernel

/-- Weak-head normalize `e`, spending from `fuel` and returning remaining fuel `≤ fuel`.
    100% total (`termination_by fuel`). -/
def whnf (env : Env) (e : Expr) (unfoldDelta : Bool) (fuel : Nat) : FuelRes Expr fuel :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    match e with
    | .const id =>
      if unfoldDelta then
        match env.body id with
        | some b => liftRes (whnf env b unfoldDelta fuel')
        | none => okFuel e fuel'
      else
        okFuel e fuel'

    | .app fun_ arg =>
      match whnf env fun_ unfoldDelta fuel' with
      | .error err => .error err
      | .ok (f, ⟨r1, h1⟩) =>
        match f with
        | .lam _ body => liftRes (whnf env (subst body arg) unfoldDelta r1)
        | _ => okFuel (.app f arg) r1 (by omega)

    | .fst p =>
      match whnf env p unfoldDelta fuel' with
      | .error err => .error err
      | .ok (pw, ⟨r1, h1⟩) =>
        match pw with
        | .pair _ _ a _ => liftRes (whnf env a unfoldDelta r1)
        | _ => okFuel (.fst pw) r1 (by omega)

    | .snd p =>
      match whnf env p unfoldDelta fuel' with
      | .error err => .error err
      | .ok (pw, ⟨r1, h1⟩) =>
        match pw with
        | .pair _ _ _ b => liftRes (whnf env b unfoldDelta r1)
        | _ => okFuel (.snd pw) r1 (by omega)

    | .elimNat motive base step scrut =>
      match whnf env scrut unfoldDelta fuel' with
      | .error err => .error err
      | .ok (s, ⟨r1, h1⟩) =>
        match s with
        | .zero => liftRes (whnf env base unfoldDelta r1)
        | .natLit n =>
          if n == 0 then
            liftRes (whnf env base unfoldDelta r1)
          else
            let k := if n == 1 then .zero else .natLit (n - 1)
            let ih := .elimNat motive base step k
            liftRes (whnf env (subst2 step k ih) unfoldDelta r1)
        | .succ k =>
          let ih := .elimNat motive base step k
          liftRes (whnf env (subst2 step k ih) unfoldDelta r1)
        | _ => okFuel (.elimNat motive base step s) r1 (by omega)

    | .case motive caseL caseR scrut =>
      match whnf env scrut unfoldDelta fuel' with
      | .error err => .error err
      | .ok (s, ⟨r1, h1⟩) =>
        match s with
        | .inl _ _ a => liftRes (whnf env (subst caseL a) unfoldDelta r1)
        | .inr _ _ b => liftRes (whnf env (subst caseR b) unfoldDelta r1)
        | _ => okFuel (.case motive caseL caseR s) r1 (by omega)

    | .j motive base eq =>
      match whnf env eq unfoldDelta fuel' with
      | .error err => .error err
      | .ok (s, ⟨r1, h1⟩) =>
        match s with
        | .refl _ _ => liftRes (whnf env base unfoldDelta r1)
        | _ => okFuel (.j motive base s) r1 (by omega)

    | .elimSquash motive case scrut =>
      match whnf env scrut unfoldDelta fuel' with
      | .error err => .error err
      | .ok (s, ⟨r1, h1⟩) =>
        match s with
        | .mkSquash _ a => liftRes (whnf env (subst case a) unfoldDelta r1)
        | _ => okFuel (.elimSquash motive case s) r1 (by omega)

    | .unsquashEmpty scrut =>
      match whnf env scrut unfoldDelta fuel' with
      | .error err => .error err
      | .ok (s, ⟨r1, h1⟩) =>
        match s with
        | .mkSquash _ a => liftRes (whnf env a unfoldDelta r1)
        | _ => okFuel (.unsquashEmpty s) r1 (by omega)

    | .elimW motive step scrut =>
      match whnf env scrut unfoldDelta fuel' with
      | .error err => .error err
      | .ok (s, ⟨r1, h1⟩) =>
        match s with
        | .sup _ pos a f =>
          let dom := subst pos a
          let ihBody := .elimW (lift motive 1 1) (lift step 1 3) (.app (lift f 1 0) (.var 0))
          let ih := .lam dom ihBody
          liftRes (whnf env (subst3 step a f ih) unfoldDelta r1)
        | _ => okFuel (.elimW motive step s) r1 (by omega)

    | .elimWf motive step scrut =>
      match whnf env scrut unfoldDelta fuel' with
      | .error err => .error err
      | .ok (s, ⟨r1, h1⟩) =>
        match s with
        | .supf l shape arity a cs =>
          let wfTy := .wf l shape arity
          let nA := subst arity a
          let dom := mkFin nA
          let child := mkNth l (lift wfTy 1 0) (lift nA 1 0) (lift cs 1 0) (.var 0)
          let ihBody := .elimWf (lift motive 1 1) (lift step 1 3) child
          let ih := .lam dom ihBody
          liftRes (whnf env (subst3 step a cs ih) unfoldDelta r1)
        | _ => okFuel (.elimWf motive step s) r1 (by omega)

    | _ => okFuel e fuel'
termination_by fuel

/-- If `e` is a spine headed by a defined `const id`, return `some id`. -/
def deltaHead (env : Env) : Expr → Option UInt32
  | .const id => (env.body id).map (fun _ => id)
  | .app f _ => deltaHead env f
  | .fst p | .snd p => deltaHead env p
  | .elimEmpty _ s
  | .elimSEmpty _ s
  | .case _ _ _ s
  | .elimNat _ _ _ s
  | .j _ _ s
  | .elimSquash _ _ s
  | .unsquashEmpty s
  | .elimW _ _ s
  | .elimWf _ _ s => deltaHead env s
  | _ => none

/-- Replace the defined `const` at the head of `e`'s elimination spine with its body once. -/
def unfoldHeadOnce (env : Env) : Expr → Option Expr
  | .const id => env.body id
  | .app f a => (unfoldHeadOnce env f).map (fun f' => .app f' a)
  | .fst p => (unfoldHeadOnce env p).map .fst
  | .snd p => (unfoldHeadOnce env p).map .snd
  | .elimEmpty m s => (unfoldHeadOnce env s).map (.elimEmpty m)
  | .elimSEmpty m s => (unfoldHeadOnce env s).map (.elimSEmpty m)
  | .case m cl cr s => (unfoldHeadOnce env s).map (.case m cl cr)
  | .elimNat m b st s => (unfoldHeadOnce env s).map (.elimNat m b st)
  | .j m b s => (unfoldHeadOnce env s).map (.j m b)
  | .elimSquash m c s => (unfoldHeadOnce env s).map (.elimSquash m c)
  | .unsquashEmpty s => (unfoldHeadOnce env s).map .unsquashEmpty
  | .elimW m st s => (unfoldHeadOnce env s).map (.elimW m st)
  | .elimWf m st s => (unfoldHeadOnce env s).map (.elimWf m st)
  | _ => none

end CoreKernel
