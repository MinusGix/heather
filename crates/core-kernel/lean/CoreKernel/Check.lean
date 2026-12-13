import CoreKernel.Expr
import CoreKernel.Subst
import CoreKernel.Ctx
import CoreKernel.Fuel
import CoreKernel.Reduce

/-!
Total, fuel-bounded conversion (`isDefEqTy`, `isDefEq`, `eqNeutral`),
type synthesis (`infer`), and sound fuel-skipping environment checking
(`checkEnv`) for `K0` (Lean 4 twin of `conv.rs` and `check.rs`).

Every function here is 100% total (`termination_by fuel`, zero `partial`,
zero `sorry`), so metatheoretic soundness proofs can target them directly.
-/

namespace CoreKernel

/-- Sequential fuel-threading bind that preserves `r ≤ fuel` in the local
    context so `termination_by fuel` discharges automatically via `omega`. -/
macro "bindF " pat:term ", " r:ident " ← " e:term "; " rest:term : term =>
  `(match ($e) with
    | .error err => .error err
    | .ok ($pat, ⟨$r, _⟩) => liftRes ($rest) (by omega))

/-- Node-budgeted structural equality returning remaining budget on match. -/
def sameExprFuel (n : Nat) (a b : Expr) : Option { r : Nat // r ≤ n } :=
  match n with
  | 0 => none
  | n + 1 =>
    match a, b with
    | .var i, .var j => if i == j then some ⟨n, Nat.le_succ n⟩ else none
    | .const c1, .const c2 => if c1 == c2 then some ⟨n, Nat.le_succ n⟩ else none
    | .sort l1, .sort l2 => if l1 == l2 then some ⟨n, Nat.le_succ n⟩ else none
    | .unit l1, .unit l2 => if l1 == l2 then some ⟨n, Nat.le_succ n⟩ else none
    | .triv l1, .triv l2 => if l1 == l2 then some ⟨n, Nat.le_succ n⟩ else none
    | .empty l1, .empty l2 => if l1 == l2 then some ⟨n, Nat.le_succ n⟩ else none
    | .sEmpty l1, .sEmpty l2 => if l1 == l2 then some ⟨n, Nat.le_succ n⟩ else none
    | .nat, .nat => some ⟨n, Nat.le_succ n⟩
    | .zero, .zero => some ⟨n, Nat.le_succ n⟩
    | .natLit x, .natLit y => if x == y then some ⟨n, Nat.le_succ n⟩ else none
    | .fst x1, .fst x2
    | .snd x1, .snd x2
    | .succ x1, .succ x2
    | .squash x1, .squash x2
    | .unsquashEmpty x1, .unsquashEmpty x2 =>
      (sameExprFuel n x1 x2).map fun ⟨r, hr⟩ => ⟨r, by omega⟩
    | .pi a1 b1, .pi a2 b2
    | .lam a1 b1, .lam a2 b2
    | .app a1 b1, .app a2 b2
    | .sigma a1 b1, .sigma a2 b2
    | .elimEmpty a1 b1, .elimEmpty a2 b2
    | .sum a1 b1, .sum a2 b2
    | .refl a1 b1, .refl a2 b2
    | .sRefl a1 b1, .sRefl a2 b2
    | .elimSEmpty a1 b1, .elimSEmpty a2 b2
    | .mkSquash a1 b1, .mkSquash a2 b2
    | .w a1 b1, .w a2 b2 =>
      match sameExprFuel n a1 a2 with
      | some ⟨n1, _⟩ =>
        (sameExprFuel n1 b1 b2).map fun ⟨r, hr⟩ => ⟨r, by omega⟩
      | none => none
    | .inl a1 b1 c1, .inl a2 b2 c2
    | .inr a1 b1 c1, .inr a2 b2 c2
    | .id a1 b1 c1, .id a2 b2 c2
    | .j a1 b1 c1, .j a2 b2 c2
    | .sEq a1 b1 c1, .sEq a2 b2 c2
    | .elimSquash a1 b1 c1, .elimSquash a2 b2 c2
    | .elimW a1 b1 c1, .elimW a2 b2 c2
    | .elimWf a1 b1 c1, .elimWf a2 b2 c2 =>
      match sameExprFuel n a1 a2 with
      | some ⟨n1, _⟩ =>
        match sameExprFuel n1 b1 b2 with
        | some ⟨n2, _⟩ =>
          (sameExprFuel n2 c1 c2).map fun ⟨r, hr⟩ => ⟨r, by omega⟩
        | none => none
      | none => none
    | .pair a1 b1 c1 d1, .pair a2 b2 c2 d2
    | .case a1 b1 c1 d1, .case a2 b2 c2 d2
    | .elimNat a1 b1 c1 d1, .elimNat a2 b2 c2 d2
    | .sup a1 b1 c1 d1, .sup a2 b2 c2 d2 =>
      match sameExprFuel n a1 a2 with
      | some ⟨n1, _⟩ =>
        match sameExprFuel n1 b1 b2 with
        | some ⟨n2, _⟩ =>
          match sameExprFuel n2 c1 c2 with
          | some ⟨n3, _⟩ =>
            (sameExprFuel n3 d1 d2).map fun ⟨r, hr⟩ => ⟨r, by omega⟩
          | none => none
        | none => none
      | none => none
    | .wf l1 a1 b1, .wf l2 a2 b2 =>
      if l1 == l2 then
        match sameExprFuel n a1 a2 with
        | some ⟨n1, _⟩ =>
          (sameExprFuel n1 b1 b2).map fun ⟨r, hr⟩ => ⟨r, by omega⟩
        | none => none
      else none
    | .supf l1 a1 b1 c1 d1, .supf l2 a2 b2 c2 d2 =>
      if l1 == l2 then
        match sameExprFuel n a1 a2 with
        | some ⟨n1, _⟩ =>
          match sameExprFuel n1 b1 b2 with
          | some ⟨n2, _⟩ =>
            match sameExprFuel n2 c1 c2 with
            | some ⟨n3, _⟩ =>
              (sameExprFuel n3 d1 d2).map fun ⟨r, hr⟩ => ⟨r, by omega⟩
            | none => none
          | none => none
        | none => none
      else none
    | _, _ => none
termination_by n

/-- Bounded structural equality (at most 65536 nodes visited; safe on shared DAGs). -/
@[inline] def sameExpr (a b : Expr) : Bool :=
  (sameExprFuel 65536 a b).isSome

theorem sameExprFuel_eq : ∀ n {a b : Expr} {r : { r : Nat // r ≤ n }},
    sameExprFuel n a b = some r → a = b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => intro _ _ _ h; simp [sameExprFuel] at h
    | succ n =>
      intro a b r h
      unfold sameExprFuel at h
      dsimp only at h
      split at h
      all_goals
        try rfl
        try (cases h)
        try (simp only [Option.map_eq_some_iff, beq_iff_eq] at h;
             try (split at h <;> simp_all);
             try (rcases h with ⟨⟨_, _⟩, h1, _⟩; rw [ih n (Nat.lt_succ_self n) h1]))
      all_goals
        try (
          split at h
          · rename_i n1 hn1 h1
            simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨⟨_, _⟩, h2, _⟩
            exact ⟨ih n (Nat.lt_succ_self n) _ _ h1, ih n1 (by omega) _ _ h2⟩
          · cases h)
      all_goals
        try (
          split at h
          · rename_i n1 hn1 h1
            simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨⟨_, _⟩, h2, _⟩
            rw [ih n (Nat.lt_succ_self n) h1, ih n1 (by omega) h2]
          · cases h)
      all_goals
        try (
          split at h
          · rename_i n1 hn1 h1
            split at h
            · rename_i n2 hn2 h2
              simp only [Option.map_eq_some_iff] at h
              rcases h with ⟨⟨_, _⟩, h3, _⟩
              rw [ih n (Nat.lt_succ_self n) h1, ih n1 (by omega) h2, ih n2 (by omega) h3]
            · cases h
          · cases h)
      all_goals
        try (
          split at h
          · rename_i n1 hn1 h1
            split at h
            · rename_i n2 hn2 h2
              split at h
              · rename_i n3 hn3 h3
                simp only [Option.map_eq_some_iff] at h
                rcases h with ⟨⟨_, _⟩, h4, _⟩
                first
                  | exact ⟨ih n (Nat.lt_succ_self n) _ _ h1, ih n1 (by omega) _ _ h2,
                           ih n2 (by omega) _ _ h3, ih n3 (by omega) _ _ h4⟩
                  | rw [ih n (Nat.lt_succ_self n) h1, ih n1 (by omega) h2,
                        ih n2 (by omega) h3, ih n3 (by omega) h4]
              · cases h
            · cases h
          · cases h)

theorem sameExpr_eq {a b : Expr} (h : sameExpr a b = true) : a = b := by
  unfold sameExpr at h
  cases hsf : sameExprFuel 65536 a b with
  | none => rw [hsf] at h; cases h
  | some r => exact sameExprFuel_eq 65536 hsf

/-- True when any `IsType` / `SemIsType` judgment for `e` guarantees a small `Sort l`
    (i.e. `e` is neither a top `Sort` nor a top-level `Pi`). Used to soundly elide
    redundant `inferSort` when `infer` already returned the exact same expression. -/
@[inline] def isSmallTypeHead : Expr → Bool
  | .sort _ | .pi _ _ => false
  | _ => true

/-- True when `e` is an intro form for an η-expanded type (`Lam` or `Pair`). -/
@[inline] def isEtaIntro : Expr → Bool
  | .lam _ _ | .pair _ _ _ _ => true
  | _ => false

/-- True for canonical type formers and value constructors, which cannot meet a
    defined-`Const` head without full δ-reduction of the other side. -/
@[inline] def isCanonicalHead : Expr → Bool
  | .sort _ | .pi _ _ | .lam _ _ | .sigma _ _ | .pair _ _ _ _
  | .unit _ | .triv _ | .empty _ | .sum _ _ | .inl _ _ _ | .inr _ _ _
  | .nat | .zero | .natLit _ | .succ _
  | .id _ _ _ | .refl _ _ | .sEq _ _ _ | .sRefl _ _ | .sEmpty _
  | .squash _ | .mkSquash _ _
  | .w _ _ | .sup _ _ _ _ | .wf _ _ _ | .supf _ _ _ _ _ => true
  | _ => false

/-- Given a defined δ-head, look through applications for a projection or
    recursor. Unblocking a lookup can reveal the other side unchanged. -/
def underEliminator : Expr → Bool
  | .app f _ => underEliminator f
  | .const _ => false
  | _ => true

/-- Choose which side takes one δ-step. Equal heads still try congruence first. -/
def unfoldLeft (a b : Expr) (ca cb : UInt32) : Bool :=
  let left := underEliminator a
  if left == underEliminator b then decide (ca > cb) else left

mutual

/-- Compare two well-typed types `a` and `b` for definitional equality. -/
def isDefEqTy (env : Env) (ctx : Ctx) (a b : Expr) (fuel : Nat) : FuelRes Bool fuel :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    if sameExpr a b then okFuel true fuel' else
    bindF red, r1 ← reduceForEq env ctx a b fuel';
    match red with
    | none => okFuel true r1
    | some (a, b) =>
      match a, b with
      | .sort l1, .sort l2 => okFuel (l1 == l2) r1
      | .nat, .nat => okFuel true r1
      | .unit l1, .unit l2 => okFuel (l1 == l2) r1
      | .empty l1, .empty l2 => okFuel (l1 == l2) r1
      | .sEmpty l1, .sEmpty l2 => okFuel (l1 == l2) r1

      | .pi d1 c1, .pi d2 c2
      | .sigma d1 c1, .sigma d2 c2
      | .w d1 c1, .w d2 c2 =>
        bindF eqD, r2 ← isDefEqTy env ctx d1 d2 r1;
        if !eqD then okFuel false r2
        else isDefEqTy env (ctx.push d1) c1 c2 r2

      | .sum a1 b1, .sum a2 b2 =>
        bindF eqA, r2 ← isDefEqTy env ctx a1 a2 r1;
        if !eqA then okFuel false r2
        else isDefEqTy env ctx b1 b2 r2

      | .id t1 l1 x1, .id t2 l2 x2
      | .sEq t1 l1 x1, .sEq t2 l2 x2 =>
        bindF eqT, r2 ← isDefEqTy env ctx t1 t2 r1;
        if !eqT then okFuel false r2 else
        bindF eqL, r3 ← isDefEq env ctx l1 l2 t1 r2;
        if !eqL then okFuel false r3 else
        isDefEq env ctx x1 x2 t1 r3

      | .squash t1, .squash t2 => isDefEqTy env ctx t1 t2 r1

      | .wf l1 s1 n1, .wf l2 s2 n2 =>
        if l1 != l2 then okFuel false r1 else
        bindF eqS, r2 ← isDefEqTy env ctx s1 s2 r1;
        if !eqS then okFuel false r2 else
        isDefEq env (ctx.push s1) n1 n2 .nat r2

      | _, _ =>
        bindF ne, r2 ← eqNeutral env ctx a b r1;
        okFuel ne.isSome r2
termination_by fuel

/-- Compare two well-typed terms `a` and `b` at their common type `ty`. -/
def isDefEq (env : Env) (ctx : Ctx) (a b ty : Expr) (fuel : Nat) : FuelRes Bool fuel :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    if sameExpr a b then okFuel true fuel' else
    bindF tyW, r1 ← whnf env ty true fuel';
    match tyW with
    -- Proof-irrelevant types and Unit η: any two inhabitants convert.
    | .unit _ | .sEq .. | .sEmpty _ | .squash _ => okFuel true r1

    -- Universe elements: compare as types.
    | .sort _ => isDefEqTy env ctx a b r1

    -- Function η (with δ-head chase before expanding).
    | .pi dom cod =>
      bindF m, r2 ← tryMeetBeforeEta env ctx a b r1;
      match m with
      | none => okFuel true r2
      | some (a0, b0) =>
        let lhs := match a0 with | .lam _ body => body | _ => .app (lift a0 1 0) (.var 0)
        let rhs := match b0 with | .lam _ body => body | _ => .app (lift b0 1 0) (.var 0)
        isDefEq env (ctx.push dom) lhs rhs cod r2

    -- Pair η (with δ-head chase before projecting).
    | .sigma fstTy sndTy =>
      bindF m, r2 ← tryMeetBeforeEta env ctx a b r1;
      match m with
      | none => okFuel true r2
      | some (a0, b0) =>
        let fa := match a0 with | .pair _ _ x _ => x | _ => .fst a0
        let fb := match b0 with | .pair _ _ x _ => x | _ => .fst b0
        bindF eqF, r3 ← isDefEq env ctx fa fb fstTy r2;
        if !eqF then okFuel false r3 else
        let sa := match a0 with | .pair _ _ _ y => y | _ => .snd a0
        let sb := match b0 with | .pair _ _ _ y => y | _ => .snd b0
        isDefEq env ctx sa sb (subst sndTy fa) r3

    -- Positive and neutral types: reduce both sides and compare heads.
    | _ =>
      bindF red, r2 ← reduceForEq env ctx a b r1;
      match red with
      | none => okFuel true r2
      | some (a, b) =>
        match tyW with
        | .nat =>
          match a, b with
          | .zero, .zero => okFuel true r2
          | .zero, .natLit 0 | .natLit 0, .zero => okFuel true r2
          | .natLit x, .natLit y => okFuel (x == y) r2
          | .succ x, .succ y => isDefEq env ctx x y tyW r2
          | .natLit n, .succ y | .succ y, .natLit n =>
            if n > 0 then
              let pred := if n == 1 then .zero else .natLit (n - 1)
              isDefEq env ctx pred y tyW r2
            else
              okFuel false r2
          | _, _ =>
            bindF ne, r3 ← eqNeutral env ctx a b r2;
            okFuel ne.isSome r3

        | .sum lTy rTy =>
          match a, b with
          | .inl _ _ x, .inl _ _ y => isDefEq env ctx x y lTy r2
          | .inr _ _ x, .inr _ _ y => isDefEq env ctx x y rTy r2
          | _, _ =>
            bindF ne, r3 ← eqNeutral env ctx a b r2;
            okFuel ne.isSome r3

        | .id elemTy _ _ =>
          match a, b with
          | .refl _ x, .refl _ y => isDefEq env ctx x y elemTy r2
          | _, _ =>
            bindF ne, r3 ← eqNeutral env ctx a b r2;
            okFuel ne.isSome r3

        | .w shape pos =>
          match a, b with
          | .sup _ _ a1 f1, .sup _ _ a2 f2 =>
            bindF eqA, r3 ← isDefEq env ctx a1 a2 shape r2;
            if !eqA then okFuel false r3 else
            isDefEq env ctx f1 f2 (.pi (subst pos a1) (lift tyW 1 0)) r3
          | _, _ =>
            bindF ne, r3 ← eqNeutral env ctx a b r2;
            okFuel ne.isSome r3

        | .wf l shape arity =>
          match a, b with
          | .supf _ _ _ a1 cs1, .supf _ _ _ a2 cs2 =>
            bindF eqA, r3 ← isDefEq env ctx a1 a2 shape r2;
            if !eqA then okFuel false r3 else
            isDefEq env ctx cs1 cs2 (mkVec l tyW (subst arity a1)) r3
          | _, _ =>
            bindF ne, r3 ← eqNeutral env ctx a b r2;
            okFuel ne.isSome r3

        | _ =>
          bindF ne, r3 ← eqNeutral env ctx a b r2;
          okFuel ne.isSome r3
termination_by fuel

/-- Chase defined heads before η-expanding `Pi` or `Sigma`. -/
def tryMeetBeforeEta (env : Env) (ctx : Ctx) (a b : Expr) (fuel : Nat) :
    FuelRes (Option (Expr × Expr)) fuel :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    bindF a0, r1 ← whnf env a false fuel';
    bindF b0, r2 ← whnf env b false r1;
    tryMeetLoop env ctx a0 b0 r2
termination_by fuel

def tryMeetLoop (env : Env) (ctx : Ctx) (a b : Expr) (fuel : Nat) :
    FuelRes (Option (Expr × Expr)) fuel :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    if sameExpr a b then okFuel none fuel' else
    match deltaHead env a, deltaHead env b with
    | some ca, some cb =>
      if ca == cb then
        bindF ne, r1 ← eqNeutral env ctx a b fuel';
        if ne.isSome then okFuel none r1 else
        match unfoldHeadOnce env a, unfoldHeadOnce env b with
        | some aNext, some bNext =>
          bindF a1, r2 ← whnf env aNext false r1;
          bindF b1, r3 ← whnf env bNext false r2;
          tryMeetLoop env ctx a1 b1 r3
        | _, _ => okFuel (some (a, b)) r1
      else if unfoldLeft a b ca cb then
        match unfoldHeadOnce env a with
        | some aNext =>
          bindF a1, r1 ← whnf env aNext false fuel';
          tryMeetLoop env ctx a1 b r1
        | none => okFuel (some (a, b)) fuel'
      else
        match unfoldHeadOnce env b with
        | some bNext =>
          bindF b1, r1 ← whnf env bNext false fuel';
          tryMeetLoop env ctx a b1 r1
        | none => okFuel (some (a, b)) fuel'
    | some _, none =>
      if !isEtaIntro b then
        match unfoldHeadOnce env a with
        | some aNext =>
          bindF a1, r1 ← whnf env aNext false fuel';
          tryMeetLoop env ctx a1 b r1
        | none => okFuel (some (a, b)) fuel'
      else okFuel (some (a, b)) fuel'
    | none, some _ =>
      if !isEtaIntro a then
        match unfoldHeadOnce env b with
        | some bNext =>
          bindF b1, r1 ← whnf env bNext false fuel';
          tryMeetLoop env ctx a b1 r1
        | none => okFuel (some (a, b)) fuel'
      else okFuel (some (a, b)) fuel'
    | none, none =>
      if !isEtaIntro a && !isEtaIntro b then
        bindF ne, r1 ← eqNeutral env ctx a b fuel';
        if ne.isSome then okFuel none r1 else okFuel (some (a, b)) r1
      else okFuel (some (a, b)) fuel'
termination_by fuel

/-- δ-lazy reduction loop: attempts same-head structural meets before unfolding,
    unfolding the newer global (`higher id`) first. -/
def reduceForEq (env : Env) (ctx : Ctx) (a b : Expr) (fuel : Nat) :
    FuelRes (Option (Expr × Expr)) fuel :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    bindF a0, r1 ← whnf env a false fuel';
    bindF b0, r2 ← whnf env b false r1;
    reduceLoop env ctx a0 b0 r2
termination_by fuel

def reduceLoop (env : Env) (ctx : Ctx) (a b : Expr) (fuel : Nat) :
    FuelRes (Option (Expr × Expr)) fuel :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    if sameExpr a b then okFuel none fuel' else
    match deltaHead env a, deltaHead env b with
    | some ca, some cb =>
      if ca == cb then
        bindF ne, r1 ← eqNeutral env ctx a b fuel';
        if ne.isSome then okFuel none r1 else
        match unfoldHeadOnce env a, unfoldHeadOnce env b with
        | some aNext, some bNext =>
          bindF a1, r2 ← whnf env aNext false r1;
          bindF b1, r3 ← whnf env bNext false r2;
          reduceLoop env ctx a1 b1 r3
        | _, _ => okFuel (some (a, b)) r1
      else if ca > cb then
        match unfoldHeadOnce env a with
        | some aNext =>
          bindF a1, r1 ← whnf env aNext false fuel';
          reduceLoop env ctx a1 b r1
        | none => okFuel (some (a, b)) fuel'
      else
        match unfoldHeadOnce env b with
        | some bNext =>
          bindF b1, r1 ← whnf env bNext false fuel';
          reduceLoop env ctx a b1 r1
        | none => okFuel (some (a, b)) fuel'
    | some _, none =>
      if isCanonicalHead b then
        bindF a1, r1 ← whnf env a true fuel';
        if sameExpr a1 b then okFuel none r1 else okFuel (some (a1, b)) r1
      else
        match unfoldHeadOnce env a with
        | some aNext =>
          bindF a1, r1 ← whnf env aNext false fuel';
          reduceLoop env ctx a1 b r1
        | none => okFuel (some (a, b)) fuel'
    | none, some _ =>
      if isCanonicalHead a then
        bindF b1, r1 ← whnf env b true fuel';
        if sameExpr a b1 then okFuel none r1 else okFuel (some (a, b1)) r1
      else
        match unfoldHeadOnce env b with
        | some bNext =>
          bindF b1, r1 ← whnf env bNext false fuel';
          reduceLoop env ctx a b1 r1
        | none => okFuel (some (a, b)) fuel'
    | none, none => okFuel (some (a, b)) fuel'
termination_by fuel

/-- Structural comparison of two neutral terms, returning their inferred type on success. -/
def eqNeutral (env : Env) (ctx : Ctx) (a b : Expr) (fuel : Nat) :
    FuelRes (Option Expr) fuel :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    match a, b with
    | .var i, .var j =>
      if i == j then okFuel (ctx.lookup i) fuel' else okFuel none fuel'

    | .const c1, .const c2 =>
      if c1 == c2 then okFuel ((env.get c1).map (·.ty)) fuel' else okFuel none fuel'

    | .app f1 a1, .app f2 a2 =>
      bindF fTyOpt, r1 ← eqNeutral env ctx f1 f2 fuel';
      match fTyOpt with
      | none => okFuel none r1
      | some fTy =>
        bindF fTyW, r2 ← whnf env fTy true r1;
        match fTyW with
        | .pi dom cod =>
          bindF eqA, r3 ← isDefEq env ctx a1 a2 dom r2;
          okFuel (if eqA then some (subst cod a1) else none) r3
        | _ => okFuel none r2

    | .fst p1, .fst p2 =>
      bindF pTyOpt, r1 ← eqNeutral env ctx p1 p2 fuel';
      match pTyOpt with
      | none => okFuel none r1
      | some pTy =>
        bindF pTyW, r2 ← whnf env pTy true r1;
        match pTyW with
        | .sigma fstTy _ => okFuel (some fstTy) r2
        | _ => okFuel none r2

    | .snd p1, .snd p2 =>
      bindF pTyOpt, r1 ← eqNeutral env ctx p1 p2 fuel';
      match pTyOpt with
      | none => okFuel none r1
      | some pTy =>
        bindF pTyW, r2 ← whnf env pTy true r1;
        match pTyW with
        | .sigma _ sndTy => okFuel (some (subst sndTy (.fst p1))) r2
        | _ => okFuel none r2

    | .elimEmpty m1 s1, .elimEmpty m2 s2 =>
      bindF sTyOpt, r1 ← eqNeutral env ctx s1 s2 fuel';
      match sTyOpt with
      | none => okFuel none r1
      | some sTy =>
        bindF sTyW, r2 ← whnf env sTy true r1;
        match sTyW with
        | .empty _ =>
          bindF eqM, r3 ← isDefEqTy env (ctx.push sTyW) m1 m2 r2;
          okFuel (if eqM then some (subst m1 s1) else none) r3
        | _ => okFuel none r2

    | .elimSEmpty m1 s1, .elimSEmpty m2 s2 =>
      bindF t1, r1 ← infer env ctx s1 fuel';
      bindF t1W, r2 ← whnf env t1 true r1;
      bindF t2, r3 ← infer env ctx s2 r2;
      bindF t2W, r4 ← whnf env t2 true r3;
      match t1W, t2W with
      | .sEmpty l1, .sEmpty l2 =>
        if l1 != l2 then okFuel none r4 else
        bindF eqM, r5 ← isDefEqTy env (ctx.push t1W) m1 m2 r4;
        okFuel (if eqM then some (subst m1 s1) else none) r5
      | _, _ => okFuel none r4

    | .elimSquash m1 _ s1, .elimSquash m2 _ s2 =>
      bindF t1, r1 ← infer env ctx s1 fuel';
      bindF t1W, r2 ← whnf env t1 true r1;
      bindF t2, r3 ← infer env ctx s2 r2;
      bindF t2W, r4 ← whnf env t2 true r3;
      match t1W, t2W with
      | .squash a1, .squash a2 =>
        bindF eqA, r5 ← isDefEqTy env ctx a1 a2 r4;
        if !eqA then okFuel none r5 else
        bindF eqM, r6 ← isDefEqTy env (ctx.push t1W) m1 m2 r5;
        okFuel (if eqM then some (.squash (subst m1 s1)) else none) r6
      | _, _ => okFuel none r4

    | .unsquashEmpty s1, .unsquashEmpty s2 =>
      bindF t1, r1 ← infer env ctx s1 fuel';
      bindF t1W, r2 ← whnf env t1 true r1;
      bindF t2, r3 ← infer env ctx s2 r2;
      bindF t2W, r4 ← whnf env t2 true r3;
      match t1W, t2W with
      | .squash e1, .squash e2 =>
        bindF e1W, r5 ← whnf env e1 true r4;
        bindF e2W, r6 ← whnf env e2 true r5;
        match e1W, e2W with
        | .empty l1, .empty l2 => okFuel (if l1 == l2 then some e1W else none) r6
        | _, _ => okFuel none r6
      | _, _ => okFuel none r4

    | .case m1 cl1 cr1 s1, .case m2 cl2 cr2 s2 =>
      bindF sTyOpt, r1 ← eqNeutral env ctx s1 s2 fuel';
      match sTyOpt with
      | none => okFuel none r1
      | some sTy =>
        bindF sTyW, r2 ← whnf env sTy true r1;
        match sTyW with
        | .sum lTy rTy =>
          bindF eqM, r3 ← isDefEqTy env (ctx.push sTyW) m1 m2 r2;
          if !eqM then okFuel none r3 else
          let inlX := .inl (lift lTy 1 0) (lift rTy 1 0) (.var 0)
          let ml := subst (lift m1 1 1) inlX
          bindF eqL, r4 ← isDefEq env (ctx.push lTy) cl1 cl2 ml r3;
          if !eqL then okFuel none r4 else
          let inrY := .inr (lift lTy 1 0) (lift rTy 1 0) (.var 0)
          let mr := subst (lift m1 1 1) inrY
          bindF eqR, r5 ← isDefEq env (ctx.push rTy) cr1 cr2 mr r4;
          okFuel (if eqR then some (subst m1 s1) else none) r5
        | _ => okFuel none r2

    | .elimNat m1 b1 st1 s1, .elimNat m2 b2 st2 s2 =>
      bindF sTyOpt, r1 ← eqNeutral env ctx s1 s2 fuel';
      match sTyOpt with
      | none => okFuel none r1
      | some sTy =>
        bindF sTyW, r2 ← whnf env sTy true r1;
        match sTyW with
        | .nat =>
          bindF eqM, r3 ← isDefEqTy env (ctx.push .nat) m1 m2 r2;
          if !eqM then okFuel none r3 else
          bindF eqB, r4 ← isDefEq env ctx b1 b2 (subst m1 .zero) r3;
          if !eqB then okFuel none r4 else
          let stepTy := subst (lift m1 2 1) (.succ (.var 1))
          bindF eqSt, r5 ← isDefEq env ((ctx.push .nat).push m1) st1 st2 stepTy r4;
          okFuel (if eqSt then some (subst m1 s1) else none) r5
        | _ => okFuel none r2

    | .j m1 c1 eq1, .j m2 c2 eq2 =>
      bindF eqTyOpt, r1 ← eqNeutral env ctx eq1 eq2 fuel';
      match eqTyOpt with
      | none => okFuel none r1
      | some eqTy =>
        bindF eqTyW, r2 ← whnf env eqTy true r1;
        match eqTyW with
        | .id aTy lhs rhs =>
          let idAY := .id (lift aTy 1 0) (lift lhs 1 0) (.var 0)
          bindF eqM, r3 ← isDefEqTy env ((ctx.push aTy).push idAY) m1 m2 r2;
          if !eqM then okFuel none r3 else
          let baseTy := subst2 m1 lhs (.refl aTy lhs)
          bindF eqC, r4 ← isDefEq env ctx c1 c2 baseTy r3;
          okFuel (if eqC then some (subst2 m1 rhs eq1) else none) r4
        | _ => okFuel none r2

    | .elimW m1 st1 s1, .elimW m2 st2 s2 =>
      bindF sTyOpt, r1 ← eqNeutral env ctx s1 s2 fuel';
      match sTyOpt with
      | none => okFuel none r1
      | some sTy =>
        bindF sTyW, r2 ← whnf env sTy true r1;
        match sTyW with
        | .w shape pos =>
          bindF eqM, r3 ← isDefEqTy env (ctx.push sTyW) m1 m2 r2;
          if !eqM then okFuel none r3 else
          let fTy := .pi pos (lift sTyW 2 0)
          let ihCod := subst (lift m1 3 1) (.app (.var 1) (.var 0))
          let ihTy := .pi (lift pos 1 0) ihCod
          let supAf := .sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1)
          let stTy := subst (lift m1 3 1) supAf
          bindF eqSt, r4 ← isDefEq env (((ctx.push shape).push fTy).push ihTy) st1 st2 stTy r3;
          okFuel (if eqSt then some (subst m1 s1) else none) r4
        | _ => okFuel none r2

    | .elimWf m1 st1 s1, .elimWf m2 st2 s2 =>
      bindF sTyOpt, r1 ← eqNeutral env ctx s1 s2 fuel';
      match sTyOpt with
      | none => okFuel none r1
      | some sTy =>
        bindF sTyW, r2 ← whnf env sTy true r1;
        match sTyW with
        | .wf l shape arity =>
          bindF eqM, r3 ← isDefEqTy env (ctx.push sTyW) m1 m2 r2;
          if !eqM then okFuel none r3 else
          let csTy := mkVec l (lift sTyW 1 0) arity
          let nthCall := mkNth l (lift sTyW 3 0) (lift arity 2 0) (.var 1) (.var 0)
          let ihCod := subst (lift m1 3 1) nthCall
          let ihTy := .pi (mkFin (lift arity 1 0)) ihCod
          let supfAcs := .supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1)
          let stTy := subst (lift m1 3 1) supfAcs
          bindF eqSt, r4 ← isDefEq env (((ctx.push shape).push csTy).push ihTy) st1 st2 stTy r3;
          okFuel (if eqSt then some (subst m1 s1) else none) r4
        | _ => okFuel none r2

    | _, _ => okFuel none fuel'
termination_by fuel

/-- Infer the universe level of a type expression (`e : sort l`). -/
def inferSort (env : Env) (ctx : Ctx) (e : Expr) (fuel : Nat) : FuelRes Level fuel :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    bindF ty, r1 ← infer env ctx e fuel';
    bindF tyW, r2 ← whnf env ty true r1;
    match tyW with
    | .sort l => okFuel l r2
    | _ => .error .expectedSort
termination_by fuel

/-- Check that `e` has type `expected` (already well-formed). -/
def check (env : Env) (ctx : Ctx) (e expected : Expr) (fuel : Nat) : FuelRes Unit fuel :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    bindF got, r1 ← infer env ctx e fuel';
    bindF eq, r2 ← isDefEqTy env ctx got expected r1;
    if eq then okFuel () r2 else .error .typeMismatch
termination_by fuel

/-- Synthesize the unique type of `e` in `(env, ctx)`. -/
def infer (env : Env) (ctx : Ctx) (e : Expr) (fuel : Nat) : FuelRes Expr fuel :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    match e with
    | .var i =>
      match ctx.lookup i with
      | some ty => okFuel ty fuel'
      | none => .error (.unboundVar i)

    | .const id =>
      match env.get id with
      | some d => okFuel d.ty fuel'
      | none => .error (.unknownConst id)

    | .sort l =>
      if l == UInt64.size.toUInt64 - 1 then .error .levelOverflow
      else okFuel (.sort (l + 1)) fuel'

    -- Dependent functions
    | .pi dom cod =>
      bindF l1, r1 ← inferSort env ctx dom fuel';
      bindF l2, r2 ← inferSort env (ctx.push dom) cod r1;
      okFuel (.sort (max l1 l2)) r2

    | .lam dom body =>
      bindF _, r1 ← inferSort env ctx dom fuel';
      bindF cod, r2 ← infer env (ctx.push dom) body r1;
      okFuel (.pi dom cod) r2

    | .app fun_ arg =>
      bindF fTy, r1 ← infer env ctx fun_ fuel';
      bindF fTyW, r2 ← whnf env fTy true r1;
      match fTyW with
      | .pi dom cod =>
        bindF _, r3 ← check env ctx arg dom r2;
        okFuel (subst cod arg) r3
      | _ => .error (.expectedFormer "Pi")

    -- Dependent pairs
    | .sigma fstTy sndTy =>
      bindF l1, r1 ← inferSort env ctx fstTy fuel';
      bindF l2, r2 ← inferSort env (ctx.push fstTy) sndTy r1;
      okFuel (.sort (max l1 l2)) r2

    | .pair fstTy sndTy a b =>
      bindF gotA, r1 ← infer env ctx a fuel';
      if isSmallTypeHead fstTy && sameExpr gotA fstTy then
        bindF _, r2 ← inferSort env (ctx.push fstTy) sndTy r1;
        bindF _, r3 ← check env ctx b (subst sndTy a) r2;
        okFuel (.sigma fstTy sndTy) r3
      else
        bindF _, r2 ← inferSort env ctx fstTy r1;
        bindF eqA, r3 ← isDefEqTy env ctx gotA fstTy r2;
        if !eqA then .error .typeMismatch else
        bindF _, r4 ← inferSort env (ctx.push fstTy) sndTy r3;
        bindF _, r5 ← check env ctx b (subst sndTy a) r4;
        okFuel (.sigma fstTy sndTy) r5

    | .fst p =>
      bindF pTy, r1 ← infer env ctx p fuel';
      bindF pTyW, r2 ← whnf env pTy true r1;
      match pTyW with
      | .sigma fstTy _ => okFuel fstTy r2
      | _ => .error (.expectedFormer "Sigma")

    | .snd p =>
      bindF pTy, r1 ← infer env ctx p fuel';
      bindF pTyW, r2 ← whnf env pTy true r1;
      match pTyW with
      | .sigma _ sndTy => okFuel (subst sndTy (.fst p)) r2
      | _ => .error (.expectedFormer "Sigma")

    -- Unit and Empty
    | .unit l => okFuel (.sort l) fuel'
    | .triv l => okFuel (.unit l) fuel'
    | .empty l => okFuel (.sort l) fuel'

    | .elimEmpty motive scrut =>
      bindF sTy, r1 ← infer env ctx scrut fuel';
      bindF sTyW, r2 ← whnf env sTy true r1;
      match sTyW with
      | .empty _ =>
        bindF _, r3 ← inferSort env (ctx.push sTyW) motive r2;
        okFuel (subst motive scrut) r3
      | _ => .error (.expectedFormer "Empty")

    -- Binary sums
    | .sum a b =>
      bindF l1, r1 ← inferSort env ctx a fuel';
      bindF l2, r2 ← inferSort env ctx b r1;
      okFuel (.sort (max l1 l2)) r2

    | .inl a b x =>
      bindF got, r1 ← infer env ctx x fuel';
      if isSmallTypeHead a && sameExpr got a then
        bindF _, r2 ← inferSort env ctx b r1;
        okFuel (.sum a b) r2
      else
        bindF _, r2 ← inferSort env ctx a r1;
        bindF eqA, r3 ← isDefEqTy env ctx got a r2;
        if !eqA then .error .typeMismatch else
        bindF _, r4 ← inferSort env ctx b r3;
        okFuel (.sum a b) r4

    | .inr a b y =>
      bindF _, r1 ← inferSort env ctx a fuel';
      bindF got, r2 ← infer env ctx y r1;
      if isSmallTypeHead b && sameExpr got b then
        okFuel (.sum a b) r2
      else
        bindF _, r3 ← inferSort env ctx b r2;
        bindF eqB, r4 ← isDefEqTy env ctx got b r3;
        if !eqB then .error .typeMismatch else
        okFuel (.sum a b) r4

    | .case motive caseL caseR scrut =>
      bindF sTy, r1 ← infer env ctx scrut fuel';
      bindF sTyW, r2 ← whnf env sTy true r1;
      match sTyW with
      | .sum lTy rTy =>
        bindF _, r3 ← inferSort env (ctx.push sTyW) motive r2;
        let inlX := .inl (lift lTy 1 0) (lift rTy 1 0) (.var 0)
        let ml := subst (lift motive 1 1) inlX
        bindF _, r4 ← check env (ctx.push lTy) caseL ml r3;
        let inrY := .inr (lift lTy 1 0) (lift rTy 1 0) (.var 0)
        let mr := subst (lift motive 1 1) inrY
        bindF _, r5 ← check env (ctx.push rTy) caseR mr r4;
        okFuel (subst motive scrut) r5
      | _ => .error (.expectedFormer "Sum")

    -- Natural numbers
    | .nat => okFuel (.sort 0) fuel'
    | .zero | .natLit _ => okFuel .nat fuel'
    | .succ n =>
      bindF _, r1 ← check env ctx n .nat fuel';
      okFuel .nat r1

    | .elimNat motive base step scrut =>
      bindF _, r1 ← inferSort env (ctx.push .nat) motive fuel';
      bindF _, r2 ← check env ctx base (subst motive .zero) r1;
      let stepTy := subst (lift motive 2 1) (.succ (.var 1))
      bindF _, r3 ← check env ((ctx.push .nat).push motive) step stepTy r2;
      bindF _, r4 ← check env ctx scrut .nat r3;
      okFuel (subst motive scrut) r4

    -- Identity (Paulin-Mohring J, no K)
    | .id ty lhs rhs =>
      bindF l, r1 ← inferSort env ctx ty fuel';
      bindF _, r2 ← check env ctx lhs ty r1;
      bindF _, r3 ← check env ctx rhs ty r2;
      okFuel (.sort l) r3

    | .refl ty a =>
      bindF got, r1 ← infer env ctx a fuel';
      if isSmallTypeHead ty && sameExpr got ty then
        okFuel (.id ty a a) r1
      else
        bindF _, r2 ← inferSort env ctx ty r1;
        bindF eqT, r3 ← isDefEqTy env ctx got ty r2;
        if !eqT then .error .typeMismatch else
        okFuel (.id ty a a) r3

    | .j motive base eq =>
      bindF eqTy, r1 ← infer env ctx eq fuel';
      bindF eqTyW, r2 ← whnf env eqTy true r1;
      match eqTyW with
      | .id aTy lhs rhs =>
        let idAY := .id (lift aTy 1 0) (lift lhs 1 0) (.var 0)
        bindF _, r3 ← inferSort env ((ctx.push aTy).push idAY) motive r2;
        let baseTy := subst2 motive lhs (.refl aTy lhs)
        bindF _, r4 ← check env ctx base baseTy r3;
        okFuel (subst2 motive rhs eq) r4
      | _ => .error (.expectedFormer "Id")

    -- Irrelevant / strict formers
    | .sEq ty lhs rhs =>
      bindF l, r1 ← inferSort env ctx ty fuel';
      bindF _, r2 ← check env ctx lhs ty r1;
      bindF _, r3 ← check env ctx rhs ty r2;
      okFuel (.sort l) r3

    | .sRefl ty a =>
      bindF got, r1 ← infer env ctx a fuel';
      if isSmallTypeHead ty && sameExpr got ty then
        okFuel (.sEq ty a a) r1
      else
        bindF _, r2 ← inferSort env ctx ty r1;
        bindF eqT, r3 ← isDefEqTy env ctx got ty r2;
        if !eqT then .error .typeMismatch else
        okFuel (.sEq ty a a) r3

    | .sEmpty l => okFuel (.sort l) fuel'

    | .elimSEmpty motive scrut =>
      bindF sTy, r1 ← infer env ctx scrut fuel';
      bindF sTyW, r2 ← whnf env sTy true r1;
      match sTyW with
      | .sEmpty _ =>
        bindF _, r3 ← inferSort env (ctx.push sTyW) motive r2;
        okFuel (subst motive scrut) r3
      | _ => .error (.expectedFormer "SEmpty")

    | .squash ty =>
      bindF l, r1 ← inferSort env ctx ty fuel';
      okFuel (.sort l) r1

    | .mkSquash ty a =>
      bindF got, r1 ← infer env ctx a fuel';
      if isSmallTypeHead ty && sameExpr got ty then
        okFuel (.squash ty) r1
      else
        bindF _, r2 ← inferSort env ctx ty r1;
        bindF eqT, r3 ← isDefEqTy env ctx got ty r2;
        if !eqT then .error .typeMismatch else
        okFuel (.squash ty) r3

    | .elimSquash motive case scrut =>
      bindF sTy, r1 ← infer env ctx scrut fuel';
      bindF sTyW, r2 ← whnf env sTy true r1;
      match sTyW with
      | .squash srcTy =>
        bindF _, r3 ← inferSort env (ctx.push sTyW) motive r2;
        let packed := .mkSquash (lift srcTy 1 0) (.var 0)
        let caseTy := .squash (subst (lift motive 1 1) packed)
        bindF _, r4 ← check env (ctx.push srcTy) case caseTy r3;
        okFuel (.squash (subst motive scrut)) r4
      | _ => .error (.expectedFormer "Squash")

    | .unsquashEmpty scrut =>
      bindF sTy, r1 ← infer env ctx scrut fuel';
      bindF sTyW, r2 ← whnf env sTy true r1;
      match sTyW with
      | .squash inner =>
        bindF innerW, r3 ← whnf env inner true r2;
        match innerW with
        | .empty _ => okFuel innerW r3
        | _ => .error (.expectedFormer "Empty")
      | _ => .error (.expectedFormer "Squash(Empty)")

    -- Well-founded trees (W)
    | .w shape pos =>
      bindF l1, r1 ← inferSort env ctx shape fuel';
      bindF l2, r2 ← inferSort env (ctx.push shape) pos r1;
      okFuel (.sort (max l1 l2)) r2

    | .sup shape pos a f =>
      bindF _, r1 ← inferSort env ctx shape fuel';
      bindF _, r2 ← inferSort env (ctx.push shape) pos r1;
      bindF _, r3 ← check env ctx a shape r2;
      let wTy := .w shape pos
      let fExp := .pi (subst pos a) (lift wTy 1 0)
      bindF _, r4 ← check env ctx f fExp r3;
      okFuel wTy r4

    | .elimW motive step scrut =>
      bindF sTy, r1 ← infer env ctx scrut fuel';
      bindF sTyW, r2 ← whnf env sTy true r1;
      match sTyW with
      | .w shape pos =>
        bindF _, r3 ← inferSort env (ctx.push sTyW) motive r2;
        let fTy := .pi pos (lift sTyW 2 0)
        let ihCod := subst (lift motive 3 1) (.app (.var 1) (.var 0))
        let ihTy := .pi (lift pos 1 0) ihCod
        let supAf := .sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1)
        let stepTy := subst (lift motive 3 1) supAf
        bindF _, r4 ← check env (((ctx.push shape).push fTy).push ihTy) step stepTy r3;
        okFuel (subst motive scrut) r4
      | _ => .error (.expectedFormer "W")

    -- Finitary branching trees (Wf)
    | .wf l shape arity =>
      if l == UInt64.size.toUInt64 - 1 then .error .levelOverflow else
      bindF sl, r1 ← inferSort env ctx shape fuel';
      if sl != l then .error (.levelMismatch l sl) else
      bindF _, r2 ← check env (ctx.push shape) arity .nat r1;
      okFuel (.sort l) r2

    | .supf l shape arity a cs =>
      if l == UInt64.size.toUInt64 - 1 then .error .levelOverflow else
      bindF sl, r1 ← inferSort env ctx shape fuel';
      if sl != l then .error (.levelMismatch l sl) else
      bindF _, r2 ← check env (ctx.push shape) arity .nat r1;
      bindF _, r3 ← check env ctx a shape r2;
      let wfTy := .wf l shape arity
      let csExp := mkVec l wfTy (subst arity a)
      bindF _, r4 ← check env ctx cs csExp r3;
      okFuel wfTy r4

    | .elimWf motive step scrut =>
      bindF sTy, r1 ← infer env ctx scrut fuel';
      bindF sTyW, r2 ← whnf env sTy true r1;
      match sTyW with
      | .wf l shape arity =>
        bindF _, r3 ← inferSort env (ctx.push sTyW) motive r2;
        let csTy := mkVec l (lift sTyW 1 0) arity
        let nthCall := mkNth l (lift sTyW 3 0) (lift arity 2 0) (.var 1) (.var 0)
        let ihCod := subst (lift motive 3 1) nthCall
        let ihTy := .pi (mkFin (lift arity 1 0)) ihCod
        let supfAcs := .supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1)
        let stepTy := subst (lift motive 3 1) supfAcs
        bindF _, r4 ← check env (((ctx.push shape).push csTy).push ihTy) step stepTy r3;
        okFuel (subst motive scrut) r4
      | _ => .error (.expectedFormer "Wf")
termination_by fuel

end

-- ---- Environment checking with sound fuel-skipping ----

structure CheckConfig where
  fuelPerDecl : Nat := 5_000_000
  allowAxioms : Bool := false
  /-- Optional enclosing top universe sort bound (e.g. `some 3` restricts terms
      to levels `0..2` inside enclosing top sort `3`, matching `Consistency.lean`'s
      `ZFSet.{4}` model). `none` allows all `UInt64` levels up to `2^64 - 2`. -/
  maxLevel : Option Level := none

/-- True when every universe level syntactically occurring in `e` fits within
    enclosing top sort `maxLevel`: `sort`/`wf`/`supf` levels are `< maxLevel`
    and `unit`/`triv`/`empty`/`sEmpty` levels are `≤ maxLevel`. -/
def exprLevelsWithin (maxLevel : Level) : Expr → Bool
  | .sort l => l < maxLevel
  | .unit l | .triv l | .empty l | .sEmpty l => l ≤ maxLevel
  | .wf l a b => l < maxLevel && exprLevelsWithin maxLevel a && exprLevelsWithin maxLevel b
  | .supf l a b c d =>
      l < maxLevel && exprLevelsWithin maxLevel a && exprLevelsWithin maxLevel b &&
      exprLevelsWithin maxLevel c && exprLevelsWithin maxLevel d
  | .var _ | .const _ | .nat | .zero | .natLit _ => true
  | .fst a | .snd a | .succ a | .squash a | .unsquashEmpty a =>
      exprLevelsWithin maxLevel a
  | .pi a b | .lam a b | .app a b | .sigma a b | .elimEmpty a b | .sum a b
  | .refl a b | .sRefl a b | .elimSEmpty a b | .mkSquash a b | .w a b =>
      exprLevelsWithin maxLevel a && exprLevelsWithin maxLevel b
  | .inl a b c | .inr a b c | .id a b c | .j a b c | .sEq a b c
  | .elimSquash a b c | .elimW a b c | .elimWf a b c =>
      exprLevelsWithin maxLevel a && exprLevelsWithin maxLevel b && exprLevelsWithin maxLevel c
  | .pair a b c d | .case a b c d | .elimNat a b c d | .sup a b c d =>
      exprLevelsWithin maxLevel a && exprLevelsWithin maxLevel b &&
      exprLevelsWithin maxLevel c && exprLevelsWithin maxLevel d

/-- True when both `d.ty` and optional `d.body` fit within `maxLevel`. -/
def declLevelsWithin (maxLevel : Level) (d : Decl) : Bool :=
  exprLevelsWithin maxLevel d.ty &&
  match d.body with
  | none => true
  | some b => exprLevelsWithin maxLevel b

/-- True when `cfg.maxLevel` permits `d`. -/
def declAllowedByMaxLevel (cfg : CheckConfig) (d : Decl) : Bool :=
  match cfg.maxLevel with
  | none => true
  | some ml => declLevelsWithin ml d

inductive DeclStatus where
  | verified
  | axiom_
  | skippedFuel
  | skippedDependsOn (deps : Array UInt32)
  | rejected (err : Error)
  deriving Repr, BEq

structure CheckReport where
  env : Env
  statuses : Array DeclStatus

/-- Collect all `const id` references in `e` (bounded by tree walk; wire decoder caps depth). -/
def collectConsts (e : Expr) (acc : Array UInt32 := #[]) : Array UInt32 :=
  match e with
  | .const id => acc.push id
  | .var _ | .sort _ | .unit _ | .triv _ | .empty _ | .nat | .zero | .natLit _ | .sEmpty _ => acc
  | .pi a b | .lam a b | .app a b | .sigma a b | .elimEmpty a b | .sum a b
  | .refl a b | .sRefl a b | .elimSEmpty a b | .mkSquash a b | .w a b | .wf _ a b =>
      collectConsts b (collectConsts a acc)
  | .fst a | .snd a | .succ a | .squash a | .unsquashEmpty a =>
      collectConsts a acc
  | .inl a b c | .inr a b c | .id a b c | .j a b c | .sEq a b c
  | .elimSquash a b c | .elimW a b c | .elimWf a b c =>
      collectConsts c (collectConsts b (collectConsts a acc))
  | .pair a b c d | .case a b c d | .elimNat a b c d | .sup a b c d | .supf _ a b c d =>
      collectConsts d (collectConsts c (collectConsts b (collectConsts a acc)))

/-- All `const id` references appearing in a declaration's type and optional body. -/
def declRefs (d : Decl) : Array UInt32 :=
  let refs := collectConsts d.ty
  match d.body with
  | none => refs
  | some b => collectConsts b refs

/-- Scan `refs[k..]` against prefix `env` of length `idx`, reporting the first
    out-of-scope reference (`>= idx`) or collecting missing prefix dependencies. -/
def scanRefs (env : Env) (idx : Nat) (refs : Array UInt32) (k : Nat)
    (badDeps : Array UInt32) : Option UInt32 × Array UInt32 :=
  if hk : k < refs.size then
    let r := refs[k]
    if r.toNat >= idx then
      (some r, badDeps)
    else
      let badDeps' :=
        if (env.get r).isNone && !badDeps.contains r then badDeps.push r
        else badDeps
      scanRefs env idx refs (k + 1) badDeps'
  else
    (none, badDeps)
termination_by refs.size - k

/-- Check a single declaration in the verified prefix `env`. -/
def checkDecl (env : Env) (d : Decl) (fuel : Nat) : Except Error Unit :=
  match inferSort env #[] d.ty fuel with
  | .error err => .error err
  | .ok (_, ⟨r1, _⟩) =>
    match d.body with
    | none => .ok ()
    | some b =>
      match check env #[] b d.ty r1 with
      | .error err => .error err
      | .ok _ => .ok ()

/-- Compute the environment slot and status for declaration `d` against the
    verified prefix `env`, without touching the status array. -/
abbrev checkDeclStatus (cfg : CheckConfig) (env : Env) (d : Decl) :
    Option Decl × DeclStatus :=
  let idx := env.slots.size
  let refs := declRefs d
  let (outOfScope, badDeps) := scanRefs env idx refs 0 #[]
  match outOfScope with
  | some r => (none, .rejected (.unknownConst r))
  | none =>
    if !badDeps.isEmpty then
      (none, .skippedDependsOn badDeps)
    else if d.body.isNone && !cfg.allowAxioms then
      (none, .rejected (.axiomDisallowed d.name))
    else if !declAllowedByMaxLevel cfg d then
      (none, .rejected .levelOverflow)
    else
      match checkDecl env d cfg.fuelPerDecl with
      | .ok () =>
        (some d, if d.body.isSome then .verified else .axiom_)
      | .error .outOfFuel =>
        (none, .skippedFuel)
      | .error err =>
        (none, .rejected err)

/-- Single step of `checkEnv`: inspect dependencies and check declaration `d`
    against the verified prefix `env`. -/
def checkEnvStep (cfg : CheckConfig) (env : Env) (statuses : Array DeclStatus) (d : Decl) :
    Env × Array DeclStatus :=
  let (slot, st) := checkDeclStatus cfg env d
  (env.push slot, statuses.push st)

/-- Tail-recursive declaration checker over `decls[idx..]`. -/
def checkEnvLoop (decls : Array Decl) (cfg : CheckConfig) (idx : Nat)
    (env : Env) (statuses : Array DeclStatus) : CheckReport :=
  if h : idx < decls.size then
    let (env', statuses') := checkEnvStep cfg env statuses decls[idx]
    checkEnvLoop decls cfg (idx + 1) env' statuses'
  else
    { env, statuses }
termination_by decls.size - idx

/-- Check declarations `0..decls.size` in order with sound fuel-skipping. -/
def checkEnv (decls : Array Decl) (cfg : CheckConfig := {}) : CheckReport :=
  checkEnvLoop decls cfg 0 {} (Array.mkEmpty decls.size)

end CoreKernel
