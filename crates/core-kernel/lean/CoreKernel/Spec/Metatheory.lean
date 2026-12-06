import CoreKernel.Expr
import CoreKernel.Subst
import CoreKernel.Reduce
import CoreKernel.Check
import CoreKernel.Spec.Reduction
import CoreKernel.Spec.Declarative
import CoreKernel.Spec.DeBruijn

/-!
Mechanized structural metatheory for typed declarative `K0`
(`CtxWF`, `HasType`, `DefEqTy`, `DefEq`):

1. **Free-variable scoping** (`hasType_looseBvars`): every term well-typed in
   `ctx` has `looseBvars e ≤ ctx.size` (unconditional).
2. **Generalized weakening & lift-congruence** (`weaken_ctxWF`, `weaken_hasType`,
   `weaken_defEqTy`, `weaken_defEq`, with corollaries `weaken_ext`,
   `weaken_ext_under1`, `liftCong_ext`, `liftCong_ext_under1`,
   `liftCongTy_ext`, `liftCongTy_ext_under1`) under `EnvClosed env`.
3. **Context conversion** (`ctxConv_ctxWF`, `ctxConv_hasType`,
   `ctxConv_defEqTy`, `ctxConv_defEq`) under `EnvClosed env`.
4. **Generalized substitution typing & body-congruence** (`substAt_ctxWF`,
   `substAt_hasType`, `substAt_defEqTy`, `substAt_defEq`, with corollaries
   `subst_hasType`, `subst2_hasType`, `subst3_hasType`, `subst_defEqTy`,
   `subst2_defEqTy`, `subst_defEq`, `subst2_defEq`) under `EnvClosed env`.
5. **`EnvWellTyped` and `CtxWF` lookup typing** (`ctxWF_lookup_hasType`,
   `EnvWellTyped.envClosed`).

All proofs are 100% total, zero `sorry`, zero extra axioms.
-/

namespace CoreKernel.Spec

-- ============================================================================
-- Section 1: Context relations (`ExtCtx`, `InsertCtx`, `CtxDefEq`, `SubstCtx`)
-- ============================================================================

/-- `ExtCtx ctx k ctx'` means `ctx'` extends `ctx` by `k` binders on top. -/
inductive ExtCtx (ctx : Ctx) : Nat → Ctx → Prop where
  | zero : ExtCtx ctx 0 ctx
  | push {k : Nat} {ctx' : Ctx} (dom : Expr) :
      ExtCtx ctx k ctx' → ExtCtx ctx (k + 1) (ctx'.push dom)

/-- `InsertCtx env k c ctx ctx'` means `ctx'` inserts `k` binders at cutoff `c`
    below the top of `ctx`, lifting the `c` binders above the insertion point,
    with the base extended context at `c = 0` well-formed (`CtxWF`). -/
inductive InsertCtx (env : Env) (k : Nat) : Nat → Ctx → Ctx → Prop where
  | zero {ctx ctx' : Ctx} :
      ExtCtx ctx k ctx' → CtxWF env ctx' → InsertCtx env k 0 ctx ctx'
  | push {c : Nat} {ctx ctx' : Ctx} (dom : Expr) :
      InsertCtx env k c ctx ctx' →
      InsertCtx env k (c + 1) (ctx.push dom) (ctx'.push (lift dom k c))

/-- Pointwise definitional equality of typing contexts. -/
inductive CtxDefEq (env : Env) : Ctx → Ctx → Prop where
  | refl (ctx : Ctx) : CtxDefEq env ctx ctx
  | push {ctx1 ctx2 : Ctx} {a1 a2 : Expr} {l : Level} :
      CtxDefEq env ctx1 ctx2 →
      HasType env ctx1 a1 (.sort l) →
      DefEq env ctx1 (.sort l) a1 a2 →
      CtxDefEq env (ctx1.push a1) (ctx2.push a2)
  | pushSame {ctx1 ctx2 : Ctx} (dom : Expr) :
      CtxDefEq env ctx1 ctx2 →
      CtxDefEq env (ctx1.push dom) (ctx2.push dom)

/-- `SubstCtx base val a d ctx ctx'` means `ctx` has a binder of type `a` at
    depth `d` above `base`, and `ctx'` removes it and substitutes `val` into the
    `d` binders above it. -/
inductive SubstCtx (base : Ctx) (val a : Expr) : Nat → Ctx → Ctx → Prop where
  | zero : SubstCtx base val a 0 (base.push a) base
  | push {d : Nat} {ctx ctx' : Ctx} (dom : Expr) :
      SubstCtx base val a d ctx ctx' →
      SubstCtx base val a (d + 1) (ctx.push dom) (ctx'.push (substAt dom val d))

-- ---- Context lookup & `CtxWF` inversion lemmas ----

theorem ctx_lookup_push_zero (ctx : Ctx) (dom : Expr) :
    Ctx.lookup (ctx.push dom) 0 = some (lift dom 1 0) := by
  simp [Ctx.lookup]

theorem ctx_lookup_push_succ (ctx : Ctx) (dom : Expr) (i : Nat) :
    Ctx.lookup (ctx.push dom) (i + 1) = (ctx.lookup i).map (fun t => lift t 1 0) := by
  simp only [Ctx.lookup, Array.size_push]
  by_cases hi : i < ctx.size
  · have hi' : i + 1 < ctx.size + 1 := by omega
    simp only [hi, hi', ↓reduceDIte, Option.map_some]
    congr 1
    have hidx : ctx.size + 1 - 1 - (i + 1) = ctx.size - 1 - i := by omega
    have hlt : ctx.size - 1 - i < ctx.size := by omega
    have hget : (ctx.push dom)[ctx.size + 1 - 1 - (i + 1)]'(by simp [Array.size_push]; omega) =
        ctx[ctx.size - 1 - i]'hlt := by
      simp only [hidx]
      exact Array.getElem_push_lt hlt
    rw [hget]
    exact (lift_lift _ (i + 1) 1 0 0 (by omega) (by omega)).symm
  · have hi' : ¬ (i + 1 < ctx.size + 1) := by omega
    simp [hi, hi']

theorem ctx_push_ne_empty (ctx : Ctx) (a : Expr) : ctx.push a ≠ #[] := by
  intro h
  have := congrArg Array.size h
  simp at this

theorem ctx_push_inj {ctx1 ctx2 : Ctx} {a1 a2 : Expr}
    (h : ctx1.push a1 = ctx2.push a2) : ctx1 = ctx2 ∧ a1 = a2 := by
  have hsz : ctx1.size = ctx2.size := by
    have := congrArg Array.size h
    simp [Array.size_push] at this
    exact this
  have hget : ∀ (j : Nat) (hj1 : j < (ctx1.push a1).size) (hj2 : j < (ctx2.push a2).size),
      (ctx1.push a1)[j]'hj1 = (ctx2.push a2)[j]'hj2 := by
    intro j hj1 hj2
    have hEq := congrArg (fun arr : Array Expr => arr[j]?) h
    rw [Array.getElem?_eq_getElem hj1, Array.getElem?_eq_getElem hj2] at hEq
    exact Option.some.inj hEq
  have hctx : ctx1 = ctx2 := by
    apply Array.ext hsz
    intro i hi1 hi2
    have := hget i (by simp; omega) (by simp; omega)
    simpa [Array.getElem_push_lt hi1, Array.getElem_push_lt hi2] using this
  have ha : a1 = a2 := by
    have := hget ctx1.size (by simp) (by simp [hsz])
    rw [Array.getElem_push_eq] at this
    simpa [hsz, Array.getElem_push_eq] using this
  exact ⟨hctx, ha⟩

theorem ctxWF_push_inv {env : Env} {ctx : Ctx} {a : Expr}
    (h : CtxWF env (ctx.push a)) : CtxWF env ctx ∧ ∃ l, HasType env ctx a (.sort l) := by
  generalize heq : ctx.push a = ctx' at h
  cases h with
  | nil => exact absurd heq (ctx_push_ne_empty ctx a)
  | cons hwf0 hA0 =>
    obtain ⟨rfl, rfl⟩ := ctx_push_inj heq
    exact ⟨hwf0, _, hA0⟩

theorem InsertCtx.zero_eq {env : Env} {c : Nat} {ctx ctx' : Ctx} (h : InsertCtx env 0 c ctx ctx') :
    ctx' = ctx := by
  induction h with
  | zero hExt _ => cases hExt; rfl
  | push dom _ ih => simp [ih, lift_zero]

theorem ExtCtx.lookup {ctx ctx' : Ctx} {k i : Nat} {ty : Expr}
    (hExt : ExtCtx ctx k ctx') (hLk : ctx.lookup i = some ty) :
    ctx'.lookup (i + k) = some (lift ty k 0) := by
  induction hExt with
  | zero => simpa [lift_zero] using hLk
  | @push k' ctx' dom _ ih =>
    rw [show i + (k' + 1) = (i + k') + 1 by omega, ctx_lookup_push_succ, ih]
    simp only [Option.map_some]
    congr 1
    exact lift_lift ty k' 1 0 0 (by omega) (by omega)

theorem InsertCtx.lookup {env : Env} {k c : Nat} {ctx ctx' : Ctx} {i : Nat} {ty : Expr}
    (hIns : InsertCtx env k c ctx ctx') (hLk : ctx.lookup i = some ty) :
    ctx'.lookup (if i ≥ c then i + k else i) = some (lift ty k c) := by
  induction hIns generalizing i ty with
  | zero hExt _ =>
    simp only [Nat.zero_le, ↓reduceIte]
    exact hExt.lookup hLk
  | @push c ctx ctx' dom hIns ih =>
    cases i with
    | zero =>
      rw [ctx_lookup_push_zero] at hLk
      cases hLk
      have hlt : ¬ (0 ≥ c + 1) := by omega
      simp only [hlt, ↓reduceIte, ctx_lookup_push_zero]
      congr 1
      exact (lift_lift_comm dom 1 k 0 c (Nat.zero_le c)).symm
    | succ j =>
      rw [ctx_lookup_push_succ] at hLk
      cases hLk0 : ctx.lookup j with
      | none => simp [hLk0] at hLk
      | some ty0 =>
        simp only [hLk0, Option.map_some, Option.some.injEq] at hLk
        subst hLk
        have hih := ih hLk0
        by_cases hj : j ≥ c
        · have hj' : j + 1 ≥ c + 1 := by omega
          simp only [hj, ↓reduceIte] at hih
          simp only [hj', ↓reduceIte, show j + 1 + k = (j + k) + 1 by omega,
            ctx_lookup_push_succ, hih, Option.map_some]
          congr 1
          exact (lift_lift_comm ty0 1 k 0 c (Nat.zero_le c)).symm
        · have hj' : ¬ (j + 1 ≥ c + 1) := by omega
          simp only [hj, ↓reduceIte] at hih
          simp only [hj', ↓reduceIte, ctx_lookup_push_succ, hih, Option.map_some]
          congr 1
          exact (lift_lift_comm ty0 1 k 0 c (Nat.zero_le c)).symm

theorem SubstCtx.extCtx {base : Ctx} {val a : Expr} {d : Nat} {ctx ctx' : Ctx}
    (hSub : SubstCtx base val a d ctx ctx') : ExtCtx base d ctx' := by
  induction hSub with
  | zero => exact .zero
  | push dom _ ih => exact .push _ ih

theorem SubstCtx.lookup_eq {base : Ctx} {val a : Expr} {d : Nat} {ctx ctx' : Ctx} {ty : Expr}
    (hSub : SubstCtx base val a d ctx ctx') (hLk : ctx.lookup d = some ty) :
    ty = lift a (d + 1) 0 := by
  induction hSub generalizing ty with
  | zero =>
    rw [ctx_lookup_push_zero] at hLk
    cases hLk
    rfl
  | @push d' ctx ctx' dom _ ih =>
    rw [ctx_lookup_push_succ] at hLk
    cases hLk0 : ctx.lookup d' with
    | none => simp [hLk0] at hLk
    | some ty0 =>
      simp only [hLk0, Option.map_some, Option.some.injEq] at hLk
      subst hLk
      rw [ih hLk0, lift_lift a (d' + 1) 1 0 0 (by omega) (by omega)]

theorem SubstCtx.lookup_gt {base : Ctx} {val a : Expr} {d : Nat} {ctx ctx' : Ctx} {i : Nat} {ty : Expr}
    (hSub : SubstCtx base val a d ctx ctx') (hgt : i > d) (hLk : ctx.lookup i = some ty) :
    ctx'.lookup (i - 1) = some (substAt ty val d) := by
  induction hSub generalizing i ty with
  | zero =>
    cases i with
    | zero => omega
    | succ j =>
      rw [ctx_lookup_push_succ] at hLk
      cases hLk0 : base.lookup j with
      | none => simp [hLk0] at hLk
      | some ty0 =>
        simp only [hLk0, Option.map_some, Option.some.injEq] at hLk
        subst hLk
        simp only [Nat.add_sub_cancel]
        rw [hLk0]
        congr 1
        simpa [subst] using (substLift1_uncond ty0 val).symm
  | @push d ctx ctx' dom hSub ih =>
    cases i with
    | zero => omega
    | succ j =>
      rw [ctx_lookup_push_succ] at hLk
      cases hLk0 : ctx.lookup j with
      | none => simp [hLk0] at hLk
      | some ty0 =>
        simp only [hLk0, Option.map_some, Option.some.injEq] at hLk
        subst hLk
        have hih := ih (by omega) hLk0
        have hsub : j + 1 - 1 = (j - 1) + 1 := by omega
        rw [hsub, ctx_lookup_push_succ, hih]
        simp only [Option.map_some]
        congr 1
        have hge := substAt_lift_ge ty0 val 1 0 (d + 1) (by omega)
        simpa using hge.symm

theorem SubstCtx.lookup_lt {base : Ctx} {val a : Expr} {d : Nat} {ctx ctx' : Ctx} {i : Nat} {ty : Expr}
    (hSub : SubstCtx base val a d ctx ctx') (hlt : i < d) (hLk : ctx.lookup i = some ty) :
    ctx'.lookup i = some (substAt ty val d) := by
  induction hSub generalizing i ty with
  | zero => omega
  | @push d ctx ctx' dom hSub ih =>
    cases i with
    | zero =>
      rw [ctx_lookup_push_zero] at hLk
      cases hLk
      rw [ctx_lookup_push_zero]
      congr 1
      have hge := substAt_lift_ge dom val 1 0 (d + 1) (by omega)
      simpa using hge.symm
    | succ j =>
      rw [ctx_lookup_push_succ] at hLk
      cases hLk0 : ctx.lookup j with
      | none => simp [hLk0] at hLk
      | some ty0 =>
        simp only [hLk0, Option.map_some, Option.some.injEq] at hLk
        subst hLk
        have hih := ih (by omega) hLk0
        rw [ctx_lookup_push_succ, hih]
        simp only [Option.map_some]
        congr 1
        have hge := substAt_lift_ge ty0 val 1 0 (d + 1) (by omega)
        simpa using hge.symm

-- ============================================================================
-- Section 2: Unconditional free-variable scoping (`hasType_looseBvars`)
-- ============================================================================

theorem hasType_looseBvars {env : Env} {ctx : Ctx} {e ty : Expr}
    (h : HasType env ctx e ty) : looseBvars e ≤ ctx.size :=
  match h with
  | .var _ hLk => by
    simp only [Ctx.lookup] at hLk
    split at hLk
    · simp only [looseBvars]; omega
    · cases hLk
  | .const _ _ | .sort _ _ | .unit _ | .triv _ | .empty _
  | .nat _ | .zero _ | .natLit _ | .sEmpty _ => by
    simp [looseBvars]
  | .pi h1 h2 => by
    have := hasType_looseBvars h1; have := hasType_looseBvars h2
    simp only [looseBvars, Array.size_push] at *; omega
  | .lam h1 h2 => by
    have := hasType_looseBvars h1; have := hasType_looseBvars h2
    simp only [looseBvars, Array.size_push] at *; omega
  | .app h1 h2 => by
    have := hasType_looseBvars h1; have := hasType_looseBvars h2
    simp only [looseBvars] at *; omega
  | .sigma h1 h2 => by
    have := hasType_looseBvars h1; have := hasType_looseBvars h2
    simp only [looseBvars, Array.size_push] at *; omega
  | .pair h1 h2 h3 h4 => by
    have := hasType_looseBvars h1; have := hasType_looseBvars h2
    have := hasType_looseBvars h3; have := hasType_looseBvars h4
    simp only [looseBvars, Array.size_push] at *; omega
  | .fst h1 | .snd h1 | .succ h1 | .squash h1 | .unsquashEmpty h1 => by
    simpa [looseBvars] using hasType_looseBvars h1
  | .elimEmpty h1 h2 | .elimSEmpty h1 h2 => by
    have := hasType_looseBvars h1; have := hasType_looseBvars h2
    simp only [looseBvars, Array.size_push] at *; omega
  | .sum h1 h2 | .refl h1 h2 | .sRefl h1 h2 | .mkSquash h1 h2 => by
    have := hasType_looseBvars h1; have := hasType_looseBvars h2
    simp only [looseBvars] at *; omega
  | .inl h1 h2 h3 | .inr h1 h2 h3 | .id h1 h2 h3 | .sEq h1 h2 h3 => by
    have := hasType_looseBvars h1; have := hasType_looseBvars h2; have := hasType_looseBvars h3
    simp only [looseBvars] at *; omega
  | .case h1 h2 h3 h4 => by
    have := hasType_looseBvars h1; have := hasType_looseBvars h2
    have := hasType_looseBvars h3; have := hasType_looseBvars h4
    simp only [looseBvars, Array.size_push] at *; omega
  | .elimNat h1 h2 h3 h4 => by
    have := hasType_looseBvars h1; have := hasType_looseBvars h2
    have := hasType_looseBvars h3; have := hasType_looseBvars h4
    simp only [looseBvars, Array.size_push] at *; omega
  | .j h1 h2 h3 => by
    have := hasType_looseBvars h1; have := hasType_looseBvars h2; have := hasType_looseBvars h3
    simp only [looseBvars, Array.size_push] at *; omega
  | .elimSquash h1 h2 h3 => by
    have := hasType_looseBvars h1; have := hasType_looseBvars h2; have := hasType_looseBvars h3
    simp only [looseBvars, Array.size_push] at *; omega
  | .w h1 h2 | .wf _ h1 h2 => by
    have := hasType_looseBvars h1; have := hasType_looseBvars h2
    simp only [looseBvars, Array.size_push] at *; omega
  | .sup h1 h2 h3 h4 | .supf _ h1 h2 h3 h4 => by
    have := hasType_looseBvars h1; have := hasType_looseBvars h2
    have := hasType_looseBvars h3; have := hasType_looseBvars h4
    simp only [looseBvars, Array.size_push] at *; omega
  | .elimW h1 h2 h3 | .elimWf h1 h2 h3 => by
    have := hasType_looseBvars h1; have := hasType_looseBvars h2; have := hasType_looseBvars h3
    simp only [looseBvars, Array.size_push] at *; omega
  | .conv h1 _ => hasType_looseBvars h1

-- ============================================================================
-- Section 3: Generalized weakening (`weaken_ctxWF`, `weaken_hasType`,
--            `weaken_defEqTy`, `weaken_defEq`)
-- ============================================================================

private theorem lift_pi_ne (a b : Expr) (k c : Nat) (hnk : (k == 0) = false) :
    lift (.pi a b) k c = .pi (lift a k c) (lift b k (c + 1)) := by
  rw [lift]; simp [hnk]

theorem lift_elimW_step_ctx {shape pos m : Expr} {k c : Nat} :
    lift (.pi pos (lift (.w shape pos) 2 0)) k (c + 1) =
      .pi (lift pos k (c + 1)) (lift (.w (lift shape k c) (lift pos k (c + 1))) 2 0) ∧
    lift (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))) k (c + 2) =
      .pi (lift (lift pos k (c + 1)) 1 0)
        (subst (lift (lift m k (c + 1)) 3 1) (.app (.var 1) (.var 0))) ∧
    lift (subst (lift m 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) k (c + 3) =
      subst (lift (lift m k (c + 1)) 3 1)
        (.sup (lift (lift shape k c) 3 0) (lift (lift pos k (c + 1)) 3 1) (.var 2) (.var 1)) := by
  by_cases hk : k = 0
  · subst hk; simp [lift_zero]
  · have hnk : (k == 0) = false := by simp; omega
    have hw : lift (lift (.w shape pos) 2 0) k (c + 2) =
        lift (.w (lift shape k c) (lift pos k (c + 1))) 2 0 := by
      rw [lift_lift_comm (.w shape pos) 2 k 0 c (Nat.zero_le c)]
      simp [lift, hnk]
    have hp1 : lift (lift pos 1 0) k (c + 2) = lift (lift pos k (c + 1)) 1 0 :=
      lift_lift_comm pos 1 k 0 (c + 1) (Nat.zero_le _)
    have hm3 : lift (lift m 3 1) k (c + 4) = lift (lift m k (c + 1)) 3 1 := by
      have h := lift_lift_comm m 3 k 1 (c + 1) (by omega)
      simpa [show c + 1 + 3 = c + 4 by omega] using h
    have hs3 : lift (lift shape 3 0) k (c + 3) = lift (lift shape k c) 3 0 :=
      lift_lift_comm shape 3 k 0 c (Nat.zero_le c)
    have hp3 : lift (lift pos 3 1) k (c + 4) = lift (lift pos k (c + 1)) 3 1 := by
      have h := lift_lift_comm pos 3 k 1 (c + 1) (by omega)
      simpa [show c + 1 + 3 = c + 4 by omega] using h
    have h0 : ¬ (0 ≥ c + 3) := by omega
    have h1 : ¬ (1 ≥ c + 3) := by omega
    have h2 : ¬ (2 ≥ c + 3) := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [lift_pi_ne _ _ k (c + 1) hnk, show c + 1 + 1 = c + 2 by omega, hw]
    · rw [lift_pi_ne _ _ k (c + 2) hnk, show c + 2 + 1 = c + 3 by omega,
        hp1, lift_subst, show c + 3 + 1 = c + 4 by omega, hm3]
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, h0, h1]
    · simp only [lift_subst, show c + 3 + 1 = c + 4 by omega, hm3,
        lift, hnk, Bool.false_eq_true, ↓reduceIte, hs3, hp3, h1, h2]

theorem lift_elimWf_step_ctx {l : Level} {shape arity m : Expr} {k c : Nat} :
    lift (mkVec l (lift (.wf l shape arity) 1 0) arity) k (c + 1) =
      mkVec l (lift (.wf l (lift shape k c) (lift arity k (c + 1))) 1 0) (lift arity k (c + 1)) ∧
    lift (.pi (mkFin (lift arity 1 0))
        (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))) k (c + 2) =
      .pi (mkFin (lift (lift arity k (c + 1)) 1 0))
        (subst (lift (lift m k (c + 1)) 3 1)
          (mkNth l (lift (.wf l (lift shape k c) (lift arity k (c + 1))) 3 0)
            (lift (lift arity k (c + 1)) 2 0) (.var 1) (.var 0))) ∧
    lift (subst (lift m 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) k (c + 3) =
      subst (lift (lift m k (c + 1)) 3 1)
        (.supf l (lift (lift shape k c) 3 0) (lift (lift arity k (c + 1)) 3 1) (.var 2) (.var 1)) := by
  by_cases hk : k = 0
  · subst hk; simp [lift_zero]
  · have hnk : (k == 0) = false := by simp; omega
    have hwf1 : lift (lift (.wf l shape arity) 1 0) k (c + 1) =
        lift (.wf l (lift shape k c) (lift arity k (c + 1))) 1 0 := by
      rw [lift_lift_comm (.wf l shape arity) 1 k 0 c (Nat.zero_le c)]
      simp [lift, hnk]
    have hwf3 : lift (lift (.wf l shape arity) 3 0) k (c + 3) =
        lift (.wf l (lift shape k c) (lift arity k (c + 1))) 3 0 := by
      rw [lift_lift_comm (.wf l shape arity) 3 k 0 c (Nat.zero_le c)]
      simp [lift, hnk]
    have ha1 : lift (lift arity 1 0) k (c + 2) = lift (lift arity k (c + 1)) 1 0 :=
      lift_lift_comm arity 1 k 0 (c + 1) (Nat.zero_le _)
    have ha2 : lift (lift arity 2 0) k (c + 3) = lift (lift arity k (c + 1)) 2 0 :=
      lift_lift_comm arity 2 k 0 (c + 1) (Nat.zero_le _)
    have hm3 : lift (lift m 3 1) k (c + 4) = lift (lift m k (c + 1)) 3 1 := by
      have h := lift_lift_comm m 3 k 1 (c + 1) (by omega)
      simpa [show c + 1 + 3 = c + 4 by omega] using h
    have hs3 : lift (lift shape 3 0) k (c + 3) = lift (lift shape k c) 3 0 :=
      lift_lift_comm shape 3 k 0 c (Nat.zero_le c)
    have ha3 : lift (lift arity 3 1) k (c + 4) = lift (lift arity k (c + 1)) 3 1 := by
      have h := lift_lift_comm arity 3 k 1 (c + 1) (by omega)
      simpa [show c + 1 + 3 = c + 4 by omega] using h
    have h0 : ¬ (0 ≥ c + 3) := by omega
    have h1 : ¬ (1 ≥ c + 3) := by omega
    have h2 : ¬ (2 ≥ c + 3) := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [lift_mkVec, hwf1]
    · rw [lift_pi_ne _ _ k (c + 2) hnk, show c + 2 + 1 = c + 3 by omega, lift_mkFin, ha1,
        lift_subst, show c + 3 + 1 = c + 4 by omega, hm3, lift_mkNth, hwf3, ha2, lift_var, lift_var]
      simp only [h0, h1, ↓reduceIte]
    · simp only [lift_subst, show c + 3 + 1 = c + 4 by omega, hm3,
        lift, hnk, Bool.false_eq_true, ↓reduceIte, hs3, ha3, h1, h2]

private theorem lift_iotaW_rhs {m st pos a f : Expr} {k c : Nat} (hnk : (k == 0) = false) :
    lift (let dom := subst pos a
          let ih := .lam dom (.elimW (lift m 1 1) (lift st 1 3) (.app (lift f 1 0) (.var 0)))
          subst3 st a f ih) k c =
      (let dom := subst (lift pos k (c + 1)) (lift a k c)
       let ih := .lam dom (.elimW (lift (lift m k (c + 1)) 1 1) (lift (lift st k (c + 3)) 1 3)
          (.app (lift (lift f k c) 1 0) (.var 0)))
       subst3 (lift st k (c + 3)) (lift a k c) (lift f k c) ih) := by
  have hv0 : ¬ (0 ≥ c + 1) := by omega
  have hml := lift_lift_comm m 1 k 1 (c + 1) (by omega)
  have hsl := lift_lift_comm st 1 k 3 (c + 3) (by omega)
  have hfl := lift_lift_comm f 1 k 0 c (Nat.zero_le c)
  simp only [lift_subst3, lift_subst, lift, hnk, Bool.false_eq_true, ↓reduceIte, hv0,
    show c + 1 + 1 = c + 2 by omega, show c + 3 + 1 = c + 4 by omega] at hml hsl hfl ⊢
  rw [hml, hsl, hfl]

private theorem lift_iotaWf_rhs {l : Level} {m st shape arity a cs : Expr} {k c : Nat}
    (hnk : (k == 0) = false) :
    lift (let wfTy := .wf l shape arity
          let nA := subst arity a
          let child := mkNth l (lift wfTy 1 0) (lift nA 1 0) (lift cs 1 0) (.var 0)
          let ih := .lam (mkFin nA) (.elimWf (lift m 1 1) (lift st 1 3) child)
          subst3 st a cs ih) k c =
      (let wfTy := .wf l (lift shape k c) (lift arity k (c + 1))
       let nA := subst (lift arity k (c + 1)) (lift a k c)
       let child := mkNth l (lift wfTy 1 0) (lift nA 1 0) (lift (lift cs k c) 1 0) (.var 0)
       let ih := .lam (mkFin nA) (.elimWf (lift (lift m k (c + 1)) 1 1) (lift (lift st k (c + 3)) 1 3) child)
       subst3 (lift st k (c + 3)) (lift a k c) (lift cs k c) ih) := by
  dsimp only
  have hv0 : ¬ (0 ≥ c + 1) := by omega
  have hml := lift_lift_comm m 1 k 1 (c + 1) (by omega)
  have hsl := lift_lift_comm st 1 k 3 (c + 3) (by omega)
  have hcsl := lift_lift_comm cs 1 k 0 c (Nat.zero_le c)
  have hwf1 : lift (lift (.wf l shape arity) 1 0) k (c + 1) =
      lift (.wf l (lift shape k c) (lift arity k (c + 1))) 1 0 := by
    rw [lift_lift_comm (.wf l shape arity) 1 k 0 c (Nat.zero_le c)]
    simp [lift, hnk]
  have hna1 : lift (lift (subst arity a) 1 0) k (c + 1) =
      lift (subst (lift arity k (c + 1)) (lift a k c)) 1 0 := by
    rw [lift_lift_comm (subst arity a) 1 k 0 c (Nat.zero_le c), lift_subst]
  rw [lift_subst3]
  congr 1
  have hlam : lift (.lam (mkFin (subst arity a)) (.elimWf (lift m 1 1) (lift st 1 3)
      (mkNth l (lift (.wf l shape arity) 1 0) (lift (subst arity a) 1 0) (lift cs 1 0) (.var 0)))) k c =
      .lam (lift (mkFin (subst arity a)) k c) (lift (.elimWf (lift m 1 1) (lift st 1 3)
      (mkNth l (lift (.wf l shape arity) 1 0) (lift (subst arity a) 1 0) (lift cs 1 0) (.var 0))) k (c + 1)) := by
    rw [lift]; simp [hnk]
  have helim : ∀ e1 e2 e3, lift (.elimWf e1 e2 e3) k (c + 1) =
      .elimWf (lift e1 k (c + 1 + 1)) (lift e2 k (c + 1 + 3)) (lift e3 k (c + 1)) := by
    intro e1 e2 e3; rw [lift]; simp [hnk]
  rw [hlam, lift_mkFin, lift_subst, helim, lift_mkNth, lift_var,
    show (if 0 ≥ c + 1 then Expr.var (0 + k) else Expr.var 0) = Expr.var 0 from by simp [hv0],
    show c + 1 + 3 = c + 3 + 1 by omega, hml, hsl, hcsl, hwf1, hna1]

mutual

private theorem weaken_ctxWF_ne_aux {env : Env} (hClosed : EnvClosed env)
    {k c : Nat} (hnk : (k == 0) = false) {ctx ctx1 ctx' : Ctx}
    (h : CtxWF env ctx) (hIns : InsertCtx env k c ctx1 ctx') (heq : ctx = ctx1) :
    CtxWF env ctx' :=
  match h with
  | .nil => by
    cases hIns with
    | zero _ hwf' => exact hwf'
    | push dom _ => exact absurd heq.symm (ctx_push_ne_empty _ dom)
  | .cons hwf0 hDom => by
    cases hIns with
    | zero _ hwf' => exact hwf'
    | push dom hIns' =>
      obtain ⟨hctx, hdom⟩ := ctx_push_inj heq
      subst hctx; subst hdom
      have hwf0' := weaken_ctxWF_ne_aux hClosed hnk hwf0 hIns' rfl
      have hDom' := weaken_hasType_ne hClosed hnk hDom hIns'
      simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at hDom'
      exact .cons hwf0' hDom'
termination_by structural h

private theorem weaken_hasType_ne {env : Env} (hClosed : EnvClosed env)
    {k c : Nat} (hnk : (k == 0) = false) {ctx ctx' : Ctx} {e ty : Expr}
    (h : HasType env ctx e ty) (hIns : InsertCtx env k c ctx ctx') :
    HasType env ctx' (lift e k c) (lift ty k c) :=
  match h with
  | @HasType.var _ _ i ty hwf hLk => by
    rw [lift_var]
    have hwf' := weaken_ctxWF_ne_aux hClosed hnk hwf hIns rfl
    have hlk' := hIns.lookup hLk
    by_cases hi : i ≥ c <;> simp only [hi, ↓reduceIte] at hlk' ⊢ <;> exact .var hwf' hlk'
  | @HasType.const _ _ id d hwf hGet => by
    have hwf' := weaken_ctxWF_ne_aux hClosed hnk hwf hIns rfl
    have hcl : looseBvars d.ty = 0 := (hClosed id d hGet).1
    rw [lift_noop d.ty k c (by omega)]
    simpa [lift, hnk] using HasType.const hwf' hGet
  | .sort hwf hl => by
    simpa [lift, hnk] using HasType.sort (weaken_ctxWF_ne_aux hClosed hnk hwf hIns rfl) hl
  | .pi h1 h2 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ hIns)
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
    exact .pi h1' h2'
  | .lam h1 h2 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ hIns)
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' ⊢
    exact .lam h1' h2'
  | .app h1 h2 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' ⊢
    rw [lift_subst]
    exact .app h1' h2'
  | .sigma h1 h2 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ hIns)
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
    exact .sigma h1' h2'
  | .pair h1 h2 h3 h4 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    have h4' := weaken_hasType_ne hClosed hnk h4 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
    rw [lift_subst] at h4'
    exact .pair h1' h2' h3' h4'
  | .fst h1 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' ⊢
    exact .fst h1'
  | .snd h1 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' ⊢
    rw [lift_subst]
    simpa [lift, hnk] using HasType.snd h1'
  | .unit hwf => by simpa [lift, hnk] using HasType.unit (weaken_ctxWF_ne_aux hClosed hnk hwf hIns rfl)
  | .triv hwf => by simpa [lift, hnk] using HasType.triv (weaken_ctxWF_ne_aux hClosed hnk hwf hIns rfl)
  | .empty hwf => by simpa [lift, hnk] using HasType.empty (weaken_ctxWF_ne_aux hClosed hnk hwf hIns rfl)
  | .elimEmpty h1 h2 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ hIns)
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
    rw [lift_subst]
    exact .elimEmpty h1' h2'
  | .sum h1 h2 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
    exact .sum h1' h2'
  | .inl h1 h2 h3 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
    exact .inl h1' h2' h3'
  | .inr h1 h2 h3 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
    exact .inr h1' h2' h3'
  | @HasType.case _ _ m cl cr s lTy rTy lm h1 h2 h3 h4 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_hasType_ne hClosed hnk h3 (.push _ hIns)
    have h4' := weaken_hasType_ne hClosed hnk h4 (.push _ hIns)
    have hml : lift (lift m 1 1) k (c + 2) = lift (lift m k (c + 1)) 1 1 := by
      simpa [show c + 1 + 1 = c + 2 by omega] using lift_lift_comm m 1 k 1 (c + 1) (by omega)
    have hll : lift (lift lTy 1 0) k (c + 1) = lift (lift lTy k c) 1 0 :=
      lift_lift_comm lTy 1 k 0 c (Nat.zero_le c)
    have hrl : lift (lift rTy 1 0) k (c + 1) = lift (lift rTy k c) 1 0 :=
      lift_lift_comm rTy 1 k 0 c (Nat.zero_le c)
    have hv0 : ¬ (0 ≥ c + 1) := by omega
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
    rw [lift_subst] at h3' h4' ⊢
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, show c + 1 + 1 = c + 2 by omega,
      hml, hll, hrl, hv0] at h3' h4'
    exact .case h1' h2' h3' h4'
  | .nat hwf => by simpa [lift, hnk] using HasType.nat (weaken_ctxWF_ne_aux hClosed hnk hwf hIns rfl)
  | .zero hwf => by simpa [lift, hnk] using HasType.zero (weaken_ctxWF_ne_aux hClosed hnk hwf hIns rfl)
  | .natLit hwf => by simpa [lift, hnk] using HasType.natLit (weaken_ctxWF_ne_aux hClosed hnk hwf hIns rfl)
  | .succ h1 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' ⊢
    exact .succ h1'
  | @HasType.elimNat _ _ m b st s lm h1 h2 h3 h4 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 (.push _ hIns)
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_hasType_ne hClosed hnk h3 (.push _ (.push _ hIns))
    have h4' := weaken_hasType_ne hClosed hnk h4 hIns
    have hml : lift (lift m 2 1) k (c + 3) = lift (lift m k (c + 1)) 2 1 := by
      simpa [show c + 1 + 2 = c + 3 by omega] using lift_lift_comm m 2 k 1 (c + 1) (by omega)
    have hv1 : ¬ (1 ≥ c + 2) := by omega
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h4' ⊢
    rw [lift_subst] at h2' h3' ⊢
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, show c + 2 + 1 = c + 3 by omega,
      hml, hv1] at h2' h3'
    exact .elimNat h1' h2' h3' h4'
  | .id h1 h2 h3 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' ⊢
    exact .id h1' h2' h3'
  | .refl h1 h2 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' ⊢
    exact .refl h1' h2'
  | @HasType.j _ _ m b eq aTy lhs rhs lm h1 h2 h3 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ (.push _ hIns))
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    have hal : lift (lift aTy 1 0) k (c + 1) = lift (lift aTy k c) 1 0 :=
      lift_lift_comm aTy 1 k 0 c (Nat.zero_le c)
    have hll : lift (lift lhs 1 0) k (c + 1) = lift (lift lhs k c) 1 0 :=
      lift_lift_comm lhs 1 k 0 c (Nat.zero_le c)
    have hv0 : ¬ (0 ≥ c + 1) := by omega
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, hal, hll, hv0,
      show c + 1 + 1 = c + 2 by omega] at h1' h2' ⊢
    rw [lift_subst2] at h3' ⊢
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h3'
    exact .j h1' h2' h3'
  | .sEq h1 h2 h3 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' ⊢
    exact .sEq h1' h2' h3'
  | .sRefl h1 h2 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' ⊢
    exact .sRefl h1' h2'
  | .sEmpty hwf => by
    simpa [lift, hnk] using HasType.sEmpty (weaken_ctxWF_ne_aux hClosed hnk hwf hIns rfl)
  | .elimSEmpty h1 h2 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ hIns)
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
    rw [lift_subst]
    exact .elimSEmpty h1' h2'
  | .squash h1 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' ⊢
    exact .squash h1'
  | .mkSquash h1 h2 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' ⊢
    exact .mkSquash h1' h2'
  | @HasType.elimSquash _ _ m cc s srcTy lm h1 h2 h3 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_hasType_ne hClosed hnk h3 (.push _ hIns)
    have hml : lift (lift m 1 1) k (c + 2) = lift (lift m k (c + 1)) 1 1 := by
      simpa [show c + 1 + 1 = c + 2 by omega] using lift_lift_comm m 1 k 1 (c + 1) (by omega)
    have hsl : lift (lift srcTy 1 0) k (c + 1) = lift (lift srcTy k c) 1 0 :=
      lift_lift_comm srcTy 1 k 0 c (Nat.zero_le c)
    have hv0 : ¬ (0 ≥ c + 1) := by omega
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' h3' ⊢
    rw [lift_subst] at h3' ⊢
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, show c + 1 + 1 = c + 2 by omega,
      hml, hsl, hv0] at h3'
    exact .elimSquash h1' h2' h3'
  | .unsquashEmpty h1 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' ⊢
    exact .unsquashEmpty h1'
  | .w h1 h2 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ hIns)
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
    exact .w h1' h2'
  | @HasType.sup _ _ shape pos a f l1 l2 h1 h2 h3 h4 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    have h4' := weaken_hasType_ne hClosed hnk h4 hIns
    have hw : lift (lift (.w shape pos) 1 0) k (c + 1) =
        lift (.w (lift shape k c) (lift pos k (c + 1))) 1 0 := by
      rw [lift_lift_comm (.w shape pos) 1 k 0 c (Nat.zero_le c)]
      simp [lift, hnk]
    have hpi : lift (.pi (subst pos a) (lift (.w shape pos) 1 0)) k c =
        .pi (subst (lift pos k (c + 1)) (lift a k c))
          (lift (.w (lift shape k c) (lift pos k (c + 1))) 1 0) := by
      rw [lift_pi_ne _ _ k c hnk, lift_subst, hw]
    rw [hpi] at h4'
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
    exact .sup h1' h2' h3' h4'
  | @HasType.elimW _ _ m st s shape pos lm h1 h2 h3 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_hasType_ne hClosed hnk h3 (.push _ (.push _ (.push _ hIns)))
    obtain ⟨hb2, hb3, hret⟩ := @lift_elimW_step_ctx shape pos m k c
    simp only [show c + 1 + 1 = c + 2 by omega, show c + 1 + 1 + 1 = c + 3 by omega,
      hb2, hb3, hret] at h3'
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
    rw [lift_subst]
    exact .elimW h1' h2' h3'
  | .wf hl h1 h2 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ hIns)
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
    exact .wf hl h1' h2'
  | @HasType.supf _ _ l shape arity a cs hl h1 h2 h3 h4 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    have h4' := weaken_hasType_ne hClosed hnk h4 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_mkVec, lift_subst] at h1' h2' h4' ⊢
    exact .supf hl h1' h2' h3' h4'
  | @HasType.elimWf _ _ l m st s shape arity lm h1 h2 h3 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_hasType_ne hClosed hnk h3 (.push _ (.push _ (.push _ hIns)))
    obtain ⟨hb2, hb3, hret⟩ := @lift_elimWf_step_ctx l shape arity m k c
    simp only [show c + 1 + 1 = c + 2 by omega, show c + 1 + 1 + 1 = c + 3 by omega,
      hb2, hb3, hret] at h3'
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
    rw [lift_subst]
    exact .elimWf h1' h2' h3'
  | .conv h1 h2 =>
    .conv (weaken_hasType_ne hClosed hnk h1 hIns) (weaken_defEqTy_ne hClosed hnk h2 hIns)
termination_by structural h

private theorem weaken_defEqTy_ne {env : Env} (hClosed : EnvClosed env)
    {k c : Nat} (hnk : (k == 0) = false) {ctx ctx' : Ctx} {a b : Expr}
    (h : DefEqTy env ctx a b) (hIns : InsertCtx env k c ctx ctx') :
    DefEqTy env ctx' (lift a k c) (lift b k c) :=
  match h with
  | .ofSort h1 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1'
    exact .ofSort h1'
  | .topSort hwf => by
    simpa [lift, hnk] using DefEqTy.topSort (weaken_ctxWF_ne_aux hClosed hnk hwf hIns rfl)
  | .topPi h1 h2 h3 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_defEqTy_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_defEqTy_ne hClosed hnk h3 (.push _ hIns)
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' ⊢
    exact .topPi h1' h2' h3'
  | .symm h1 => .symm (weaken_defEqTy_ne hClosed hnk h1 hIns)
  | .trans h1 h2 =>
    .trans (weaken_defEqTy_ne hClosed hnk h1 hIns) (weaken_defEqTy_ne hClosed hnk h2 hIns)
termination_by structural h

private theorem weaken_defEq_ne {env : Env} (hClosed : EnvClosed env)
    {k c : Nat} (hnk : (k == 0) = false) {ctx ctx' : Ctx} {ty a b : Expr}
    (h : DefEq env ctx ty a b) (hIns : InsertCtx env k c ctx ctx') :
    DefEq env ctx' (lift ty k c) (lift a k c) (lift b k c) :=
  match h with
  | .refl h1 => .refl (weaken_hasType_ne hClosed hnk h1 hIns)
  | .symm h1 => .symm (weaken_defEq_ne hClosed hnk h1 hIns)
  | .trans h1 h2 =>
    .trans (weaken_defEq_ne hClosed hnk h1 hIns) (weaken_defEq_ne hClosed hnk h2 hIns)
  | .conv h1 h2 =>
    .conv (weaken_defEq_ne hClosed hnk h1 hIns) (weaken_defEqTy_ne hClosed hnk h2 hIns)
  | @DefEq.delta _ _ id d body hwf hGet hBody hty => by
    have hwf' := weaken_ctxWF_ne_aux hClosed hnk hwf hIns rfl
    have hclTy : looseBvars d.ty = 0 := (hClosed id d hGet).1
    have hclB : looseBvars body = 0 := (hClosed id d hGet).2 body hBody
    rw [lift_noop d.ty k c (by omega), lift_noop body k c (by omega)]
    simpa [lift, hnk] using DefEq.delta hwf' hGet hBody hty
  | .betaApp h1 h2 h3 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst] at h1' ⊢
    exact .betaApp h1' h2' h3'
  | .betaFst h1 h2 h3 h4 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    have h4' := weaken_hasType_ne hClosed hnk h4 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst] at h1' h2' h4' ⊢
    exact .betaFst h1' h2' h3' h4'
  | .betaSnd h1 h2 h3 h4 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    have h4' := weaken_hasType_ne hClosed hnk h4 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst] at h1' h2' h4' ⊢
    exact .betaSnd h1' h2' h3' h4'
  | .natLitZero hwf => by
    simpa [lift, hnk] using DefEq.natLitZero (weaken_ctxWF_ne_aux hClosed hnk hwf hIns rfl)
  | @DefEq.natLitSucc _ _ n hn hwf => by
    have hif : lift (if n == 1 then .zero else .natLit (n - 1)) k c =
        (if n == 1 then .zero else .natLit (n - 1)) := by split <;> simp [lift]
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
    rw [hif]
    exact DefEq.natLitSucc hn (weaken_ctxWF_ne_aux hClosed hnk hwf hIns rfl)
  | @DefEq.iotaNatZero _ _ m b st lm h1 h2 h3 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 (.push _ hIns)
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_hasType_ne hClosed hnk h3 (.push _ (.push _ hIns))
    have hml : lift (lift m 2 1) k (c + 3) = lift (lift m k (c + 1)) 2 1 := by
      simpa [show c + 1 + 2 = c + 3 by omega] using lift_lift_comm m 2 k 1 (c + 1) (by omega)
    have hv1 : ¬ (1 ≥ c + 2) := by omega
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst,
      show c + 2 + 1 = c + 3 by omega, hml, hv1] at h1' h2' h3' ⊢
    exact .iotaNatZero h1' h2' h3'
  | @DefEq.iotaNatLitZero _ _ m b st lm h1 h2 h3 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 (.push _ hIns)
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_hasType_ne hClosed hnk h3 (.push _ (.push _ hIns))
    have hml : lift (lift m 2 1) k (c + 3) = lift (lift m k (c + 1)) 2 1 := by
      simpa [show c + 1 + 2 = c + 3 by omega] using lift_lift_comm m 2 k 1 (c + 1) (by omega)
    have hv1 : ¬ (1 ≥ c + 2) := by omega
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst,
      show c + 2 + 1 = c + 3 by omega, hml, hv1] at h1' h2' h3' ⊢
    exact .iotaNatLitZero h1' h2' h3'
  | @DefEq.iotaNatLitSucc _ _ m b st lm n hn h1 h2 h3 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 (.push _ hIns)
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_hasType_ne hClosed hnk h3 (.push _ (.push _ hIns))
    have hml : lift (lift m 2 1) k (c + 3) = lift (lift m k (c + 1)) 2 1 := by
      simpa [show c + 1 + 2 = c + 3 by omega] using lift_lift_comm m 2 k 1 (c + 1) (by omega)
    have hv1 : ¬ (1 ≥ c + 2) := by omega
    have hif : lift (if n == 1 then .zero else .natLit (n - 1)) k c =
        (if n == 1 then .zero else .natLit (n - 1)) := by split <;> simp [lift]
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst, lift_subst2,
      show c + 2 + 1 = c + 3 by omega, hml, hv1] at h1' h2' h3' ⊢
    rw [hif]
    exact .iotaNatLitSucc hn h1' h2' h3'
  | @DefEq.iotaNatSucc _ _ m b st kk lm h1 h2 h3 h4 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 (.push _ hIns)
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_hasType_ne hClosed hnk h3 (.push _ (.push _ hIns))
    have h4' := weaken_hasType_ne hClosed hnk h4 hIns
    have hml : lift (lift m 2 1) k (c + 3) = lift (lift m k (c + 1)) 2 1 := by
      simpa [show c + 1 + 2 = c + 3 by omega] using lift_lift_comm m 2 k 1 (c + 1) (by omega)
    have hv1 : ¬ (1 ≥ c + 2) := by omega
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst, lift_subst2,
      show c + 2 + 1 = c + 3 by omega, hml, hv1] at h1' h2' h3' h4' ⊢
    exact .iotaNatSucc h1' h2' h3' h4'
  | @DefEq.iotaCaseInl _ _ m cl cr lTy rTy a l1 l2 lm h1 h2 h3 h4 h5 h6 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    have h4' := weaken_hasType_ne hClosed hnk h4 (.push _ hIns)
    have h5' := weaken_hasType_ne hClosed hnk h5 (.push _ hIns)
    have h6' := weaken_hasType_ne hClosed hnk h6 (.push _ hIns)
    have hml : lift (lift m 1 1) k (c + 2) = lift (lift m k (c + 1)) 1 1 := by
      simpa [show c + 1 + 1 = c + 2 by omega] using lift_lift_comm m 1 k 1 (c + 1) (by omega)
    have hll : lift (lift lTy 1 0) k (c + 1) = lift (lift lTy k c) 1 0 :=
      lift_lift_comm lTy 1 k 0 c (Nat.zero_le c)
    have hrl : lift (lift rTy 1 0) k (c + 1) = lift (lift rTy k c) 1 0 :=
      lift_lift_comm rTy 1 k 0 c (Nat.zero_le c)
    have hv0 : ¬ (0 ≥ c + 1) := by omega
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst,
      show c + 1 + 1 = c + 2 by omega, hml, hll, hrl, hv0] at h1' h2' h4' h5' h6' ⊢
    exact .iotaCaseInl h1' h2' h3' h4' h5' h6'
  | @DefEq.iotaCaseInr _ _ m cl cr lTy rTy b l1 l2 lm h1 h2 h3 h4 h5 h6 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    have h4' := weaken_hasType_ne hClosed hnk h4 (.push _ hIns)
    have h5' := weaken_hasType_ne hClosed hnk h5 (.push _ hIns)
    have h6' := weaken_hasType_ne hClosed hnk h6 (.push _ hIns)
    have hml : lift (lift m 1 1) k (c + 2) = lift (lift m k (c + 1)) 1 1 := by
      simpa [show c + 1 + 1 = c + 2 by omega] using lift_lift_comm m 1 k 1 (c + 1) (by omega)
    have hll : lift (lift lTy 1 0) k (c + 1) = lift (lift lTy k c) 1 0 :=
      lift_lift_comm lTy 1 k 0 c (Nat.zero_le c)
    have hrl : lift (lift rTy 1 0) k (c + 1) = lift (lift rTy k c) 1 0 :=
      lift_lift_comm rTy 1 k 0 c (Nat.zero_le c)
    have hv0 : ¬ (0 ≥ c + 1) := by omega
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst,
      show c + 1 + 1 = c + 2 by omega, hml, hll, hrl, hv0] at h1' h2' h4' h5' h6' ⊢
    exact .iotaCaseInr h1' h2' h3' h4' h5' h6'
  | @DefEq.iotaJ _ _ m b aTy a l lm h1 h2 h3 h4 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_hasType_ne hClosed hnk h3 (.push _ (.push _ hIns))
    have h4' := weaken_hasType_ne hClosed hnk h4 hIns
    have hal : lift (lift aTy 1 0) k (c + 1) = lift (lift aTy k c) 1 0 :=
      lift_lift_comm aTy 1 k 0 c (Nat.zero_le c)
    have hll : lift (lift a 1 0) k (c + 1) = lift (lift a k c) 1 0 :=
      lift_lift_comm a 1 k 0 c (Nat.zero_le c)
    have hv0 : ¬ (0 ≥ c + 1) := by omega
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, hal, hll, hv0,
      show c + 1 + 1 = c + 2 by omega, lift_subst2] at h1' h3' h4' ⊢
    exact .iotaJ h1' h2' h3' h4'
  | .iotaUnsquashEmpty h1 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' ⊢
    exact .iotaUnsquashEmpty h1'
  | @DefEq.iotaW _ _ m st shape pos a f l1 l2 lm h1 h2 h3 h4 h5 h6 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    have h4' := weaken_hasType_ne hClosed hnk h4 hIns
    have h5' := weaken_hasType_ne hClosed hnk h5 (.push _ hIns)
    have h6' := weaken_hasType_ne hClosed hnk h6 (.push _ (.push _ (.push _ hIns)))
    have hw : lift (lift (.w shape pos) 1 0) k (c + 1) =
        lift (.w (lift shape k c) (lift pos k (c + 1))) 1 0 := by
      rw [lift_lift_comm (.w shape pos) 1 k 0 c (Nat.zero_le c)]; simp [lift, hnk]
    have hpi : lift (.pi (subst pos a) (lift (.w shape pos) 1 0)) k c =
        .pi (subst (lift pos k (c + 1)) (lift a k c))
          (lift (.w (lift shape k c) (lift pos k (c + 1))) 1 0) := by
      rw [lift_pi_ne _ _ k c hnk, lift_subst, hw]
    rw [hpi] at h4'
    obtain ⟨hb2, hb3, hret⟩ := @lift_elimW_step_ctx shape pos m k c
    simp only [show c + 1 + 1 = c + 2 by omega, show c + 1 + 1 + 1 = c + 3 by omega,
      hb2, hb3, hret] at h6'
    rw [lift_iotaW_rhs hnk]
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst] at h1' h2' h5' ⊢
    exact .iotaW h1' h2' h3' h4' h5' h6'
  | @DefEq.iotaWf _ _ l m st shape arity a cs lm hl h1 h2 h3 h4 h5 h6 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    have h4' := weaken_hasType_ne hClosed hnk h4 hIns
    have h5' := weaken_hasType_ne hClosed hnk h5 (.push _ hIns)
    have h6' := weaken_hasType_ne hClosed hnk h6 (.push _ (.push _ (.push _ hIns)))
    obtain ⟨hb2, hb3, hret⟩ := @lift_elimWf_step_ctx l shape arity m k c
    simp only [show c + 1 + 1 = c + 2 by omega, show c + 1 + 1 + 1 = c + 3 by omega,
      hb2, hb3, hret] at h6'
    have hrhs := @lift_iotaWf_rhs l m st shape arity a cs k c hnk
    have hsupfL : lift (.supf l shape arity a cs) k c =
        .supf l (lift shape k c) (lift arity k (c + 1)) (lift a k c) (lift cs k c) := by
      rw [lift]; simp [hnk]
    have helimL : lift (.elimWf m st (.supf l shape arity a cs)) k c =
        .elimWf (lift m k (c + 1)) (lift st k (c + 3))
          (.supf l (lift shape k c) (lift arity k (c + 1)) (lift a k c) (lift cs k c)) := by
      rw [lift]; simp [hnk, hsupfL]
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_mkVec, lift_subst] at h1' h2' h4' h5'
    rw [lift_subst, hsupfL, helimL, hrhs]
    exact .iotaWf hl h1' h2' h3' h4' h5' h6'
  | .unitEta h1 h2 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
    exact .unitEta h1' h2'
  | .sEqIrr h1 h2 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
    exact .sEqIrr h1' h2'
  | .sEmptyIrr h1 h2 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
    exact .sEmptyIrr h1' h2'
  | .squashIrr h1 h2 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
    exact .squashIrr h1' h2'
  | @DefEq.piEta _ _ f g dom cod l1 h1 h2 h3 h4 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    have h4' := weaken_defEq_ne hClosed hnk h4 (.push _ hIns)
    have hfl := lift_lift_comm f 1 k 0 c (Nat.zero_le c)
    have hgl := lift_lift_comm g 1 k 0 c (Nat.zero_le c)
    have hv0 : ¬ (0 ≥ c + 1) := by omega
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, hfl, hgl, hv0] at h1' h2' h3' h4' ⊢
    exact .piEta h1' h2' h3' h4'
  | .sigmaEta h1 h2 h3 h4 h5 h6 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    have h4' := weaken_hasType_ne hClosed hnk h4 hIns
    have h5' := weaken_defEq_ne hClosed hnk h5 hIns
    have h6' := weaken_defEq_ne hClosed hnk h6 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst] at h1' h2' h3' h4' h5' h6' ⊢
    exact .sigmaEta h1' h2' h3' h4' h5' h6'
  | .congPi h1 h2 h3 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_defEq_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_hasType_ne hClosed hnk h3 (.push _ hIns)
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' h3' ⊢
    exact .congPi h1' h2' h3'
  | .congSigma h1 h2 h3 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_defEq_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_hasType_ne hClosed hnk h3 (.push _ hIns)
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' h3' ⊢
    exact .congSigma h1' h2' h3'
  | .congW h1 h2 h3 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_defEq_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_hasType_ne hClosed hnk h3 (.push _ hIns)
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' h3' ⊢
    exact .congW h1' h2' h3'
  | .congSum h1 h2 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_defEq_ne hClosed hnk h2 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
    exact .congSum h1' h2'
  | .congId h1 h2 h3 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_defEq_ne hClosed hnk h2 hIns
    have h3' := weaken_defEq_ne hClosed hnk h3 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' ⊢
    exact .congId h1' h2' h3'
  | .congSEq h1 h2 h3 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_defEq_ne hClosed hnk h2 hIns
    have h3' := weaken_defEq_ne hClosed hnk h3 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' ⊢
    exact .congSEq h1' h2' h3'
  | .congSquash h1 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' ⊢
    exact .congSquash h1'
  | .congWf hl h1 h2 h3 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_defEq_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_hasType_ne hClosed hnk h3 (.push _ hIns)
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' h3' ⊢
    exact .congWf hl h1' h2' h3'
  | .congApp h1 h2 h3 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_defEq_ne hClosed hnk h2 hIns
    have h3' := weaken_defEqTy_ne hClosed hnk h3 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst] at h1' h3' ⊢
    exact .congApp h1' h2' h3'
  | .congFst h1 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' ⊢
    exact .congFst h1'
  | .congSnd h1 h2 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_defEqTy_ne hClosed hnk h2 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst] at h1' h2' ⊢
    exact .congSnd h1' h2'
  | .congSucc h1 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' ⊢
    exact .congSucc h1'
  | .congInl h1 h2 h3 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h2' h3' ⊢
    exact .congInl h1' h2' h3'
  | .congInr h1 h2 h3 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h2' h3' ⊢
    exact .congInr h1' h2' h3'
  | .congRefl h1 h2 h3 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h2' h3' ⊢
    exact .congRefl h1' h2' h3'
  | @DefEq.congSup _ _ shape pos s1 p1 a1 f1 s2 p2 a2 f2 h1 h2 h3 h4 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_defEq_ne hClosed hnk h2 hIns
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    have h4' := weaken_hasType_ne hClosed hnk h4 hIns
    have hw : lift (lift (.w shape pos) 1 0) k (c + 1) =
        lift (.w (lift shape k c) (lift pos k (c + 1))) 1 0 := by
      rw [lift_lift_comm (.w shape pos) 1 k 0 c (Nat.zero_le c)]; simp [lift, hnk]
    have hpi : lift (.pi (subst pos a1) (lift (.w shape pos) 1 0)) k c =
        .pi (subst (lift pos k (c + 1)) (lift a1 k c))
          (lift (.w (lift shape k c) (lift pos k (c + 1))) 1 0) := by
      rw [lift_pi_ne _ _ k c hnk, lift_subst, hw]
    rw [hpi] at h2'
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h3' h4' ⊢
    exact .congSup h1' h2' h3' h4'
  | .congSupf h1 h2 h3 h4 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_defEq_ne hClosed hnk h2 hIns
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    have h4' := weaken_hasType_ne hClosed hnk h4 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_mkVec, lift_subst] at h2' h3' h4' ⊢
    exact .congSupf h1' h2' h3' h4'
  | .congElimEmpty h1 h2 h3 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_defEq_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_defEqTy_ne hClosed hnk h3 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst] at h1' h2' h3' ⊢
    exact .congElimEmpty h1' h2' h3'
  | .congElimSEmpty h1 h2 h3 h4 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_defEq_ne hClosed hnk h3 (.push _ hIns)
    have h4' := weaken_defEqTy_ne hClosed hnk h4 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst] at h1' h2' h3' h4' ⊢
    exact .congElimSEmpty h1' h2' h3' h4'
  | .congUnsquashEmpty h1 h2 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
    exact .congUnsquashEmpty h1' h2'
  | @DefEq.congCase _ _ m1 cl1 cr1 s1 m2 cl2 cr2 s2 lTy rTy l1 l2 lm h1 h2 h3 h4 h5 h6 h7 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_defEq_ne hClosed hnk h3 hIns
    have h4' := weaken_defEq_ne hClosed hnk h4 (.push _ hIns)
    have h5' := weaken_defEq_ne hClosed hnk h5 (.push _ hIns)
    have h6' := weaken_defEq_ne hClosed hnk h6 (.push _ hIns)
    have h7' := weaken_hasType_ne hClosed hnk h7 hIns
    have hml : lift (lift m1 1 1) k (c + 2) = lift (lift m1 k (c + 1)) 1 1 := by
      simpa [show c + 1 + 1 = c + 2 by omega] using lift_lift_comm m1 1 k 1 (c + 1) (by omega)
    have hll : lift (lift lTy 1 0) k (c + 1) = lift (lift lTy k c) 1 0 :=
      lift_lift_comm lTy 1 k 0 c (Nat.zero_le c)
    have hrl : lift (lift rTy 1 0) k (c + 1) = lift (lift rTy k c) 1 0 :=
      lift_lift_comm rTy 1 k 0 c (Nat.zero_le c)
    have hv0 : ¬ (0 ≥ c + 1) := by omega
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst,
      show c + 1 + 1 = c + 2 by omega, hml, hll, hrl, hv0] at h1' h2' h3' h4' h5' h6' h7' ⊢
    exact .congCase h1' h2' h3' h4' h5' h6' h7'
  | @DefEq.congElimNat _ _ m1 b1 st1 s1 m2 b2 st2 s2 lm h1 h2 h3 h4 h5 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_defEq_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_defEq_ne hClosed hnk h3 hIns
    have h4' := weaken_defEq_ne hClosed hnk h4 (.push _ (.push _ hIns))
    have h5' := weaken_hasType_ne hClosed hnk h5 hIns
    have hml : lift (lift m1 2 1) k (c + 3) = lift (lift m1 k (c + 1)) 2 1 := by
      simpa [show c + 1 + 2 = c + 3 by omega] using lift_lift_comm m1 2 k 1 (c + 1) (by omega)
    have hv1 : ¬ (1 ≥ c + 2) := by omega
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst,
      show c + 2 + 1 = c + 3 by omega, hml, hv1] at h1' h2' h3' h4' h5' ⊢
    exact .congElimNat h1' h2' h3' h4' h5'
  | @DefEq.congJ _ _ m1 c1 eq1 m2 c2 eq2 aTy lhs rhs la lm h1 h2 h3 h4 h5 h6 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_defEq_ne hClosed hnk h3 hIns
    have h4' := weaken_defEq_ne hClosed hnk h4 (.push _ (.push _ hIns))
    have h5' := weaken_defEq_ne hClosed hnk h5 hIns
    have h6' := weaken_hasType_ne hClosed hnk h6 hIns
    have hal : lift (lift aTy 1 0) k (c + 1) = lift (lift aTy k c) 1 0 :=
      lift_lift_comm aTy 1 k 0 c (Nat.zero_le c)
    have hll : lift (lift lhs 1 0) k (c + 1) = lift (lift lhs k c) 1 0 :=
      lift_lift_comm lhs 1 k 0 c (Nat.zero_le c)
    have hv0 : ¬ (0 ≥ c + 1) := by omega
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, hal, hll, hv0,
      show c + 1 + 1 = c + 2 by omega, lift_subst2] at h1' h3' h4' h5' h6' ⊢
    exact .congJ h1' h2' h3' h4' h5' h6'
  | @DefEq.congElimW _ _ m1 st1 s1 m2 st2 s2 shape pos l1 l2 lm h1 h2 h3 h4 h5 h6 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_defEq_ne hClosed hnk h3 hIns
    have h4' := weaken_defEq_ne hClosed hnk h4 (.push _ hIns)
    have h5' := weaken_defEq_ne hClosed hnk h5 (.push _ (.push _ (.push _ hIns)))
    have h6' := weaken_hasType_ne hClosed hnk h6 hIns
    obtain ⟨hb2, hb3, hret⟩ := @lift_elimW_step_ctx shape pos m1 k c
    simp only [show c + 1 + 1 = c + 2 by omega, show c + 1 + 1 + 1 = c + 3 by omega,
      hb2, hb3, hret] at h5'
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst] at h1' h2' h3' h4' h6' ⊢
    exact .congElimW h1' h2' h3' h4' h5' h6'
  | @DefEq.congElimWf _ _ l m1 st1 s1 m2 st2 s2 shape arity lm hl h1 h2 h3 h4 h5 h6 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_defEq_ne hClosed hnk h3 hIns
    have h4' := weaken_defEq_ne hClosed hnk h4 (.push _ hIns)
    have h5' := weaken_defEq_ne hClosed hnk h5 (.push _ (.push _ (.push _ hIns)))
    have h6' := weaken_hasType_ne hClosed hnk h6 hIns
    obtain ⟨hb2, hb3, hret⟩ := @lift_elimWf_step_ctx l shape arity m1 k c
    simp only [show c + 1 + 1 = c + 2 by omega, show c + 1 + 1 + 1 = c + 3 by omega,
      hb2, hb3, hret] at h5'
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, lift_subst] at h1' h2' h3' h4' h6' ⊢
    exact .congElimWf hl h1' h2' h3' h4' h5' h6'
termination_by structural h

end

theorem weaken_ctxWF {env : Env} (hClosed : EnvClosed env)
    {k c : Nat} {ctx ctx' : Ctx}
    (h : CtxWF env ctx) (hIns : InsertCtx env k c ctx ctx') :
    CtxWF env ctx' := by
  by_cases hk : k = 0
  · subst hk; rw [hIns.zero_eq]; exact h
  · exact weaken_ctxWF_ne_aux hClosed (by simp; omega) h hIns rfl

theorem weaken_hasType {env : Env} (hClosed : EnvClosed env)
    {k c : Nat} {ctx ctx' : Ctx} {e ty : Expr}
    (h : HasType env ctx e ty) (hIns : InsertCtx env k c ctx ctx') :
    HasType env ctx' (lift e k c) (lift ty k c) := by
  by_cases hk : k = 0
  · subst hk; rw [hIns.zero_eq]; simpa [lift_zero] using h
  · exact weaken_hasType_ne hClosed (by simp; omega) h hIns

theorem weaken_defEqTy {env : Env} (hClosed : EnvClosed env)
    {k c : Nat} {ctx ctx' : Ctx} {a b : Expr}
    (h : DefEqTy env ctx a b) (hIns : InsertCtx env k c ctx ctx') :
    DefEqTy env ctx' (lift a k c) (lift b k c) := by
  by_cases hk : k = 0
  · subst hk; rw [hIns.zero_eq]; simpa [lift_zero] using h
  · exact weaken_defEqTy_ne hClosed (by simp; omega) h hIns

theorem weaken_defEq {env : Env} (hClosed : EnvClosed env)
    {k c : Nat} {ctx ctx' : Ctx} {ty a b : Expr}
    (h : DefEq env ctx ty a b) (hIns : InsertCtx env k c ctx ctx') :
    DefEq env ctx' (lift ty k c) (lift a k c) (lift b k c) := by
  by_cases hk : k = 0
  · subst hk; rw [hIns.zero_eq]; simpa [lift_zero] using h
  · exact weaken_defEq_ne hClosed (by simp; omega) h hIns

-- Direct corollaries matching the weakening / lift-congruence rules:

theorem weaken_ext {env : Env} (hClosed : EnvClosed env)
    {ctx ctx' : Ctx} {k : Nat} {e ty : Expr}
    (hExt : ExtCtx ctx k ctx') (hwf' : CtxWF env ctx') (h : HasType env ctx e ty) :
    HasType env ctx' (lift e k 0) (lift ty k 0) :=
  weaken_hasType hClosed h (.zero hExt hwf')

theorem weaken_ext_under1 {env : Env} (hClosed : EnvClosed env)
    {ctx ctx' : Ctx} {k : Nat} {a e ty : Expr}
    (hExt : ExtCtx ctx k ctx') (hwf' : CtxWF env ctx') (h : HasType env (ctx.push a) e ty) :
    HasType env (ctx'.push (lift a k 0)) (lift e k 1) (lift ty k 1) :=
  weaken_hasType hClosed h (.push a (.zero hExt hwf'))

theorem liftCongTy_ext {env : Env} (hClosed : EnvClosed env)
    {ctx ctx' : Ctx} {k : Nat} {a b : Expr}
    (hExt : ExtCtx ctx k ctx') (hwf' : CtxWF env ctx') (h : DefEqTy env ctx a b) :
    DefEqTy env ctx' (lift a k 0) (lift b k 0) :=
  weaken_defEqTy hClosed h (.zero hExt hwf')

theorem liftCongTy_ext_under1 {env : Env} (hClosed : EnvClosed env)
    {ctx ctx' : Ctx} {k : Nat} {a e1 e2 : Expr}
    (hExt : ExtCtx ctx k ctx') (hwf' : CtxWF env ctx') (h : DefEqTy env (ctx.push a) e1 e2) :
    DefEqTy env (ctx'.push (lift a k 0)) (lift e1 k 1) (lift e2 k 1) :=
  weaken_defEqTy hClosed h (.push a (.zero hExt hwf'))

theorem liftCong_ext {env : Env} (hClosed : EnvClosed env)
    {ctx ctx' : Ctx} {k : Nat} {ty a b : Expr}
    (hExt : ExtCtx ctx k ctx') (hwf' : CtxWF env ctx') (h : DefEq env ctx ty a b) :
    DefEq env ctx' (lift ty k 0) (lift a k 0) (lift b k 0) :=
  weaken_defEq hClosed h (.zero hExt hwf')

theorem liftCong_ext_under1 {env : Env} (hClosed : EnvClosed env)
    {ctx ctx' : Ctx} {k : Nat} {a ty e1 e2 : Expr}
    (hExt : ExtCtx ctx k ctx') (hwf' : CtxWF env ctx') (h : DefEq env (ctx.push a) ty e1 e2) :
    DefEq env (ctx'.push (lift a k 0)) (lift ty k 1) (lift e1 k 1) (lift e2 k 1) :=
  weaken_defEq hClosed h (.push a (.zero hExt hwf'))

-- ============================================================================
-- Section 4: Context conversion (`ctxConv_ctxWF`, `ctxConv_hasType`,
--            `ctxConv_defEqTy`, `ctxConv_defEq`)
-- ============================================================================

private theorem ctxDefEq_lookup {env : Env} (hClosed : EnvClosed env)
    {ctx1 ctx2 : Ctx} (hCtx : CtxDefEq env ctx1 ctx2) (hwf1 : CtxWF env ctx1)
    {i : Nat} {ty2 : Expr} (hLk : ctx2.lookup i = some ty2) :
    ∃ ty1, ctx1.lookup i = some ty1 ∧ (ty1 = ty2 ∨ DefEqTy env ctx1 ty1 ty2) := by
  induction hCtx generalizing i ty2 with
  | refl ctx => exact ⟨ty2, hLk, Or.inl rfl⟩
  | @push ctx1 ctx2 a1 a2 l hCtx hA1 hEq ih =>
    have ⟨hwf1', _⟩ := ctxWF_push_inv hwf1
    cases i with
    | zero =>
      rw [ctx_lookup_push_zero] at hLk
      cases hLk
      refine ⟨lift a1 1 0, ctx_lookup_push_zero ctx1 a1, Or.inr ?_⟩
      exact liftCongTy_ext hClosed (.push a1 .zero) hwf1 (.ofSort hEq)
    | succ j =>
      rw [ctx_lookup_push_succ] at hLk
      cases hLk0 : ctx2.lookup j with
      | none => simp [hLk0] at hLk
      | some ty0 =>
        simp only [hLk0, Option.map_some, Option.some.injEq] at hLk
        subst hLk
        obtain ⟨ty1, hLk1, hRes⟩ := ih hwf1' hLk0
        refine ⟨lift ty1 1 0, by rw [ctx_lookup_push_succ, hLk1]; rfl, ?_⟩
        rcases hRes with rfl | hTy
        · exact Or.inl rfl
        · exact Or.inr (liftCongTy_ext hClosed (.push a1 .zero) hwf1 hTy)
  | @pushSame ctx1 ctx2 dom hCtx ih =>
    have ⟨hwf1', _⟩ := ctxWF_push_inv hwf1
    cases i with
    | zero =>
      rw [ctx_lookup_push_zero] at hLk
      cases hLk
      exact ⟨lift dom 1 0, ctx_lookup_push_zero ctx1 dom, Or.inl rfl⟩
    | succ j =>
      rw [ctx_lookup_push_succ] at hLk
      cases hLk0 : ctx2.lookup j with
      | none => simp [hLk0] at hLk
      | some ty0 =>
        simp only [hLk0, Option.map_some, Option.some.injEq] at hLk
        subst hLk
        obtain ⟨ty1, hLk1, hRes⟩ := ih hwf1' hLk0
        refine ⟨lift ty1 1 0, by rw [ctx_lookup_push_succ, hLk1]; rfl, ?_⟩
        rcases hRes with rfl | hTy
        · exact Or.inl rfl
        · exact Or.inr (liftCongTy_ext hClosed (.push dom .zero) hwf1 hTy)

mutual

private theorem ctxConv_ctxWF_aux {env : Env} (hClosed : EnvClosed env)
    {ctx1 ctx2 ctx2' : Ctx} (hCtx : CtxDefEq env ctx1 ctx2') (h : CtxWF env ctx2)
    (heq : ctx2 = ctx2') :
    CtxWF env ctx1 :=
  match h with
  | .nil => by
    cases hCtx with
    | refl => subst heq; exact .nil
    | push _ _ _ => exact absurd heq.symm (ctx_push_ne_empty _ _)
    | pushSame _ _ => exact absurd heq.symm (ctx_push_ne_empty _ _)
  | .cons hwf2 hDom2 => by
    cases hCtx with
    | refl => subst heq; exact .cons hwf2 hDom2
    | push _ hA1 _ => exact .cons (hasType_ctxWF hA1) hA1
    | pushSame dom hCtx' =>
      obtain ⟨hctx, hdom⟩ := ctx_push_inj heq
      subst hctx; subst hdom
      exact .cons (ctxConv_ctxWF_aux hClosed hCtx' hwf2 rfl) (ctxConv_hasType hClosed hCtx' hDom2)
termination_by structural h

theorem ctxConv_hasType {env : Env} (hClosed : EnvClosed env)
    {ctx1 ctx2 : Ctx} {e ty : Expr}
    (hCtx : CtxDefEq env ctx1 ctx2) (h : HasType env ctx2 e ty) :
    HasType env ctx1 e ty :=
  match h with
  | .var hwf hLk =>
    have hwf1 := ctxConv_ctxWF_aux hClosed hCtx hwf rfl
    let ⟨_, hLk1, hRes⟩ := ctxDefEq_lookup hClosed hCtx hwf1 hLk
    match hRes with
    | Or.inl rfl => .var hwf1 hLk1
    | Or.inr hEq => .conv (.var hwf1 hLk1) hEq
  | .const hwf hGet => .const (ctxConv_ctxWF_aux hClosed hCtx hwf rfl) hGet
  | .sort hwf hl => .sort (ctxConv_ctxWF_aux hClosed hCtx hwf rfl) hl
  | .pi h1 h2 =>
    .pi (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.pushSame _ hCtx) h2)
  | .lam h1 h2 =>
    .lam (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.pushSame _ hCtx) h2)
  | .app h1 h2 =>
    .app (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
  | .sigma h1 h2 =>
    .sigma (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.pushSame _ hCtx) h2)
  | .pair h1 h2 h3 h4 =>
    .pair (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.pushSame _ hCtx) h2)
      (ctxConv_hasType hClosed hCtx h3) (ctxConv_hasType hClosed hCtx h4)
  | .fst h1 => .fst (ctxConv_hasType hClosed hCtx h1)
  | .snd h1 => .snd (ctxConv_hasType hClosed hCtx h1)
  | .unit hwf => .unit (ctxConv_ctxWF_aux hClosed hCtx hwf rfl)
  | .triv hwf => .triv (ctxConv_ctxWF_aux hClosed hCtx hwf rfl)
  | .empty hwf => .empty (ctxConv_ctxWF_aux hClosed hCtx hwf rfl)
  | .elimEmpty h1 h2 =>
    .elimEmpty (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.pushSame _ hCtx) h2)
  | .sum h1 h2 =>
    .sum (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
  | .inl h1 h2 h3 =>
    .inl (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_hasType hClosed hCtx h3)
  | .inr h1 h2 h3 =>
    .inr (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_hasType hClosed hCtx h3)
  | .case h1 h2 h3 h4 =>
    .case (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.pushSame _ hCtx) h2)
      (ctxConv_hasType hClosed (.pushSame _ hCtx) h3)
      (ctxConv_hasType hClosed (.pushSame _ hCtx) h4)
  | .nat hwf => .nat (ctxConv_ctxWF_aux hClosed hCtx hwf rfl)
  | .zero hwf => .zero (ctxConv_ctxWF_aux hClosed hCtx hwf rfl)
  | .natLit hwf => .natLit (ctxConv_ctxWF_aux hClosed hCtx hwf rfl)
  | .succ h1 => .succ (ctxConv_hasType hClosed hCtx h1)
  | .elimNat h1 h2 h3 h4 =>
    .elimNat (ctxConv_hasType hClosed (.pushSame _ hCtx) h1)
      (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_hasType hClosed (.pushSame _ (.pushSame _ hCtx)) h3)
      (ctxConv_hasType hClosed hCtx h4)
  | .id h1 h2 h3 =>
    .id (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_hasType hClosed hCtx h3)
  | .refl h1 h2 =>
    .refl (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
  | .j h1 h2 h3 =>
    .j (ctxConv_hasType hClosed hCtx h1)
      (ctxConv_hasType hClosed (.pushSame _ (.pushSame _ hCtx)) h2)
      (ctxConv_hasType hClosed hCtx h3)
  | .sEq h1 h2 h3 =>
    .sEq (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_hasType hClosed hCtx h3)
  | .sRefl h1 h2 =>
    .sRefl (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
  | .sEmpty hwf => .sEmpty (ctxConv_ctxWF_aux hClosed hCtx hwf rfl)
  | .elimSEmpty h1 h2 =>
    .elimSEmpty (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.pushSame _ hCtx) h2)
  | .squash h1 => .squash (ctxConv_hasType hClosed hCtx h1)
  | .mkSquash h1 h2 =>
    .mkSquash (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
  | .elimSquash h1 h2 h3 =>
    .elimSquash (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.pushSame _ hCtx) h2)
      (ctxConv_hasType hClosed (.pushSame _ hCtx) h3)
  | .unsquashEmpty h1 => .unsquashEmpty (ctxConv_hasType hClosed hCtx h1)
  | .w h1 h2 =>
    .w (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.pushSame _ hCtx) h2)
  | .sup h1 h2 h3 h4 =>
    .sup (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.pushSame _ hCtx) h2)
      (ctxConv_hasType hClosed hCtx h3) (ctxConv_hasType hClosed hCtx h4)
  | .elimW h1 h2 h3 =>
    .elimW (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.pushSame _ hCtx) h2)
      (ctxConv_hasType hClosed (.pushSame _ (.pushSame _ (.pushSame _ hCtx))) h3)
  | .wf hl h1 h2 =>
    .wf hl (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.pushSame _ hCtx) h2)
  | .supf hl h1 h2 h3 h4 =>
    .supf hl (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.pushSame _ hCtx) h2)
      (ctxConv_hasType hClosed hCtx h3) (ctxConv_hasType hClosed hCtx h4)
  | .elimWf h1 h2 h3 =>
    .elimWf (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.pushSame _ hCtx) h2)
      (ctxConv_hasType hClosed (.pushSame _ (.pushSame _ (.pushSame _ hCtx))) h3)
  | .conv h1 h2 =>
    .conv (ctxConv_hasType hClosed hCtx h1) (ctxConv_defEqTy hClosed hCtx h2)
termination_by structural h

theorem ctxConv_defEqTy {env : Env} (hClosed : EnvClosed env)
    {ctx1 ctx2 : Ctx} {a b : Expr}
    (hCtx : CtxDefEq env ctx1 ctx2) (h : DefEqTy env ctx2 a b) :
    DefEqTy env ctx1 a b :=
  match h with
  | .ofSort h1 => .ofSort (ctxConv_defEq hClosed hCtx h1)
  | .topSort hwf => .topSort (ctxConv_ctxWF_aux hClosed hCtx hwf rfl)
  | .topPi h1 h2 h3 =>
    .topPi (ctxConv_defEq hClosed hCtx h1)
      (ctxConv_defEqTy hClosed (.pushSame _ hCtx) h2)
      (ctxConv_defEqTy hClosed (.pushSame _ hCtx) h3)
  | .symm h1 => .symm (ctxConv_defEqTy hClosed hCtx h1)
  | .trans h1 h2 =>
    .trans (ctxConv_defEqTy hClosed hCtx h1) (ctxConv_defEqTy hClosed hCtx h2)
termination_by structural h

theorem ctxConv_defEq {env : Env} (hClosed : EnvClosed env)
    {ctx1 ctx2 : Ctx} {ty a b : Expr}
    (hCtx : CtxDefEq env ctx1 ctx2) (h : DefEq env ctx2 ty a b) :
    DefEq env ctx1 ty a b :=
  match h with
  | .refl h1 => .refl (ctxConv_hasType hClosed hCtx h1)
  | .symm h1 => .symm (ctxConv_defEq hClosed hCtx h1)
  | .trans h1 h2 =>
    .trans (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed hCtx h2)
  | .conv h1 h2 =>
    .conv (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEqTy hClosed hCtx h2)
  | .delta hwf hGet hBody hty => .delta (ctxConv_ctxWF_aux hClosed hCtx hwf rfl) hGet hBody hty
  | .betaApp h1 h2 h3 =>
    .betaApp (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.pushSame _ hCtx) h2)
      (ctxConv_hasType hClosed hCtx h3)
  | .betaFst h1 h2 h3 h4 =>
    .betaFst (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.pushSame _ hCtx) h2)
      (ctxConv_hasType hClosed hCtx h3) (ctxConv_hasType hClosed hCtx h4)
  | .betaSnd h1 h2 h3 h4 =>
    .betaSnd (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.pushSame _ hCtx) h2)
      (ctxConv_hasType hClosed hCtx h3) (ctxConv_hasType hClosed hCtx h4)
  | .natLitZero hwf => .natLitZero (ctxConv_ctxWF_aux hClosed hCtx hwf rfl)
  | .natLitSucc hn hwf => .natLitSucc hn (ctxConv_ctxWF_aux hClosed hCtx hwf rfl)
  | .iotaNatZero h1 h2 h3 =>
    .iotaNatZero (ctxConv_hasType hClosed (.pushSame _ hCtx) h1)
      (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_hasType hClosed (.pushSame _ (.pushSame _ hCtx)) h3)
  | .iotaNatLitZero h1 h2 h3 =>
    .iotaNatLitZero (ctxConv_hasType hClosed (.pushSame _ hCtx) h1)
      (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_hasType hClosed (.pushSame _ (.pushSame _ hCtx)) h3)
  | .iotaNatLitSucc hn h1 h2 h3 =>
    .iotaNatLitSucc hn (ctxConv_hasType hClosed (.pushSame _ hCtx) h1)
      (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_hasType hClosed (.pushSame _ (.pushSame _ hCtx)) h3)
  | .iotaNatSucc h1 h2 h3 h4 =>
    .iotaNatSucc (ctxConv_hasType hClosed (.pushSame _ hCtx) h1)
      (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_hasType hClosed (.pushSame _ (.pushSame _ hCtx)) h3)
      (ctxConv_hasType hClosed hCtx h4)
  | .iotaCaseInl h1 h2 h3 h4 h5 h6 =>
    .iotaCaseInl (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_hasType hClosed hCtx h3) (ctxConv_hasType hClosed (.pushSame _ hCtx) h4)
      (ctxConv_hasType hClosed (.pushSame _ hCtx) h5)
      (ctxConv_hasType hClosed (.pushSame _ hCtx) h6)
  | .iotaCaseInr h1 h2 h3 h4 h5 h6 =>
    .iotaCaseInr (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_hasType hClosed hCtx h3) (ctxConv_hasType hClosed (.pushSame _ hCtx) h4)
      (ctxConv_hasType hClosed (.pushSame _ hCtx) h5)
      (ctxConv_hasType hClosed (.pushSame _ hCtx) h6)
  | .iotaJ h1 h2 h3 h4 =>
    .iotaJ (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_hasType hClosed (.pushSame _ (.pushSame _ hCtx)) h3)
      (ctxConv_hasType hClosed hCtx h4)
  | .iotaUnsquashEmpty h1 => .iotaUnsquashEmpty (ctxConv_hasType hClosed hCtx h1)
  | .iotaW h1 h2 h3 h4 h5 h6 =>
    .iotaW (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.pushSame _ hCtx) h2)
      (ctxConv_hasType hClosed hCtx h3) (ctxConv_hasType hClosed hCtx h4)
      (ctxConv_hasType hClosed (.pushSame _ hCtx) h5)
      (ctxConv_hasType hClosed (.pushSame _ (.pushSame _ (.pushSame _ hCtx))) h6)
  | .iotaWf hl h1 h2 h3 h4 h5 h6 =>
    .iotaWf hl (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.pushSame _ hCtx) h2)
      (ctxConv_hasType hClosed hCtx h3) (ctxConv_hasType hClosed hCtx h4)
      (ctxConv_hasType hClosed (.pushSame _ hCtx) h5)
      (ctxConv_hasType hClosed (.pushSame _ (.pushSame _ (.pushSame _ hCtx))) h6)
  | .unitEta h1 h2 =>
    .unitEta (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
  | .sEqIrr h1 h2 =>
    .sEqIrr (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
  | .sEmptyIrr h1 h2 =>
    .sEmptyIrr (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
  | .squashIrr h1 h2 =>
    .squashIrr (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
  | .piEta h1 h2 h3 h4 =>
    .piEta (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_hasType hClosed hCtx h3) (ctxConv_defEq hClosed (.pushSame _ hCtx) h4)
  | .sigmaEta h1 h2 h3 h4 h5 h6 =>
    .sigmaEta (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.pushSame _ hCtx) h2)
      (ctxConv_hasType hClosed hCtx h3) (ctxConv_hasType hClosed hCtx h4)
      (ctxConv_defEq hClosed hCtx h5) (ctxConv_defEq hClosed hCtx h6)
  | .congPi h1 h2 h3 =>
    .congPi (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed (.pushSame _ hCtx) h2)
      (ctxConv_hasType hClosed (.pushSame _ hCtx) h3)
  | .congSigma h1 h2 h3 =>
    .congSigma (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed (.pushSame _ hCtx) h2)
      (ctxConv_hasType hClosed (.pushSame _ hCtx) h3)
  | .congW h1 h2 h3 =>
    .congW (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed (.pushSame _ hCtx) h2)
      (ctxConv_hasType hClosed (.pushSame _ hCtx) h3)
  | .congSum h1 h2 =>
    .congSum (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed hCtx h2)
  | .congId h1 h2 h3 =>
    .congId (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed hCtx h2)
      (ctxConv_defEq hClosed hCtx h3)
  | .congSEq h1 h2 h3 =>
    .congSEq (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed hCtx h2)
      (ctxConv_defEq hClosed hCtx h3)
  | .congSquash h1 => .congSquash (ctxConv_defEq hClosed hCtx h1)
  | .congWf hl h1 h2 h3 =>
    .congWf hl (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed (.pushSame _ hCtx) h2)
      (ctxConv_hasType hClosed (.pushSame _ hCtx) h3)
  | .congApp h1 h2 h3 =>
    .congApp (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed hCtx h2)
      (ctxConv_defEqTy hClosed hCtx h3)
  | .congFst h1 => .congFst (ctxConv_defEq hClosed hCtx h1)
  | .congSnd h1 h2 =>
    .congSnd (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEqTy hClosed hCtx h2)
  | .congSucc h1 => .congSucc (ctxConv_defEq hClosed hCtx h1)
  | .congInl h1 h2 h3 =>
    .congInl (ctxConv_defEq hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_hasType hClosed hCtx h3)
  | .congInr h1 h2 h3 =>
    .congInr (ctxConv_defEq hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_hasType hClosed hCtx h3)
  | .congRefl h1 h2 h3 =>
    .congRefl (ctxConv_defEq hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_hasType hClosed hCtx h3)
  | .congSup h1 h2 h3 h4 =>
    .congSup (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed hCtx h2)
      (ctxConv_hasType hClosed hCtx h3) (ctxConv_hasType hClosed hCtx h4)
  | .congSupf h1 h2 h3 h4 =>
    .congSupf (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed hCtx h2)
      (ctxConv_hasType hClosed hCtx h3) (ctxConv_hasType hClosed hCtx h4)
  | .congElimEmpty h1 h2 h3 =>
    .congElimEmpty (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed (.pushSame _ hCtx) h2)
      (ctxConv_defEqTy hClosed hCtx h3)
  | .congElimSEmpty h1 h2 h3 h4 =>
    .congElimSEmpty (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_defEq hClosed (.pushSame _ hCtx) h3) (ctxConv_defEqTy hClosed hCtx h4)
  | .congUnsquashEmpty h1 h2 =>
    .congUnsquashEmpty (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
  | .congCase h1 h2 h3 h4 h5 h6 h7 =>
    .congCase (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_defEq hClosed hCtx h3) (ctxConv_defEq hClosed (.pushSame _ hCtx) h4)
      (ctxConv_defEq hClosed (.pushSame _ hCtx) h5)
      (ctxConv_defEq hClosed (.pushSame _ hCtx) h6)
      (ctxConv_hasType hClosed hCtx h7)
  | .congElimNat h1 h2 h3 h4 h5 =>
    .congElimNat (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed (.pushSame _ hCtx) h2)
      (ctxConv_defEq hClosed hCtx h3)
      (ctxConv_defEq hClosed (.pushSame _ (.pushSame _ hCtx)) h4)
      (ctxConv_hasType hClosed hCtx h5)
  | .congJ h1 h2 h3 h4 h5 h6 =>
    .congJ (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_defEq hClosed hCtx h3)
      (ctxConv_defEq hClosed (.pushSame _ (.pushSame _ hCtx)) h4)
      (ctxConv_defEq hClosed hCtx h5)
      (ctxConv_hasType hClosed hCtx h6)
  | .congElimW h1 h2 h3 h4 h5 h6 =>
    .congElimW (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.pushSame _ hCtx) h2)
      (ctxConv_defEq hClosed hCtx h3) (ctxConv_defEq hClosed (.pushSame _ hCtx) h4)
      (ctxConv_defEq hClosed (.pushSame _ (.pushSame _ (.pushSame _ hCtx))) h5)
      (ctxConv_hasType hClosed hCtx h6)
  | .congElimWf hl h1 h2 h3 h4 h5 h6 =>
    .congElimWf hl (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.pushSame _ hCtx) h2)
      (ctxConv_defEq hClosed hCtx h3) (ctxConv_defEq hClosed (.pushSame _ hCtx) h4)
      (ctxConv_defEq hClosed (.pushSame _ (.pushSame _ (.pushSame _ hCtx))) h5)
      (ctxConv_hasType hClosed hCtx h6)
termination_by structural h

end

theorem ctxConv_ctxWF {env : Env} (hClosed : EnvClosed env)
    {ctx1 ctx2 : Ctx} (hCtx : CtxDefEq env ctx1 ctx2) (h : CtxWF env ctx2) :
    CtxWF env ctx1 :=
  ctxConv_ctxWF_aux hClosed hCtx h rfl

-- ============================================================================
-- Section 5: Generalized substitution (`substAt_ctxWF`, `substAt_hasType`,
--            `substAt_defEqTy`, `substAt_defEq`)
-- ============================================================================

private theorem substAt_elimW_step_ctx {shape pos m val : Expr} {d : Nat} :
    substAt (.pi pos (lift (.w shape pos) 2 0)) val (d + 1) =
      .pi (substAt pos val (d + 1)) (lift (.w (substAt shape val d) (substAt pos val (d + 1))) 2 0) ∧
    substAt (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))) val (d + 2) =
      .pi (lift (substAt pos val (d + 1)) 1 0)
        (subst (lift (substAt m val (d + 1)) 3 1) (.app (.var 1) (.var 0))) ∧
    substAt (subst (lift m 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) val (d + 3) =
      subst (lift (substAt m val (d + 1)) 3 1)
        (.sup (lift (substAt shape val d) 3 0) (lift (substAt pos val (d + 1)) 3 1) (.var 2) (.var 1)) := by
  have hw : substAt (lift (.w shape pos) 2 0) val (d + 2) =
      lift (.w (substAt shape val d) (substAt pos val (d + 1))) 2 0 := by
    have h := substAt_lift_ge (.w shape pos) val 2 0 (d + 2) (by omega)
    simpa [substAt] using h
  have hp1 : substAt (lift pos 1 0) val (d + 2) = lift (substAt pos val (d + 1)) 1 0 := by
    have h := substAt_lift_ge pos val 1 0 (d + 2) (by omega)
    simpa [show d + 2 - 1 = d + 1 by omega] using h
  have hm3 : substAt (lift m 3 1) val (d + 4) = lift (substAt m val (d + 1)) 3 1 := by
    have h := substAt_lift_ge m val 3 1 (d + 4) (by omega)
    simpa [show d + 4 - 3 = d + 1 by omega] using h
  have hs3 : substAt (lift shape 3 0) val (d + 3) = lift (substAt shape val d) 3 0 := by
    have h := substAt_lift_ge shape val 3 0 (d + 3) (by omega)
    simpa using h
  have hp3 : substAt (lift pos 3 1) val (d + 4) = lift (substAt pos val (d + 1)) 3 1 := by
    have h := substAt_lift_ge pos val 3 1 (d + 4) (by omega)
    simpa [show d + 4 - 3 = d + 1 by omega] using h
  have h0e : (0 == d + 3) = false := by simp
  have h0g : ¬ (0 > d + 3) := by omega
  have h1e : (1 == d + 3) = false := by simp
  have h1g : ¬ (1 > d + 3) := by omega
  have h2e : (2 == d + 3) = false := by simp
  have h2g : ¬ (2 > d + 3) := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [substAt, show d + 1 + 1 = d + 2 by omega, hw]
  · simp only [substAt, show d + 2 + 1 = d + 3 by omega, substAt_subst,
      show d + 3 + 1 = d + 4 by omega, hp1, hm3, h0e, h0g, h1e, h1g, Bool.false_eq_true, ↓reduceIte]
  · simp only [substAt_subst, show d + 3 + 1 = d + 4 by omega, hm3, substAt,
      hs3, hp3, h1e, h1g, h2e, h2g, Bool.false_eq_true, ↓reduceIte]

private theorem substAt_elimWf_step_ctx {l : Level} {shape arity m val : Expr} {d : Nat} :
    substAt (mkVec l (lift (.wf l shape arity) 1 0) arity) val (d + 1) =
      mkVec l (lift (.wf l (substAt shape val d) (substAt arity val (d + 1))) 1 0)
        (substAt arity val (d + 1)) ∧
    substAt (.pi (mkFin (lift arity 1 0))
        (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))) val (d + 2) =
      .pi (mkFin (lift (substAt arity val (d + 1)) 1 0))
        (subst (lift (substAt m val (d + 1)) 3 1)
          (mkNth l (lift (.wf l (substAt shape val d) (substAt arity val (d + 1))) 3 0)
            (lift (substAt arity val (d + 1)) 2 0) (.var 1) (.var 0))) ∧
    substAt (subst (lift m 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) val (d + 3) =
      subst (lift (substAt m val (d + 1)) 3 1)
        (.supf l (lift (substAt shape val d) 3 0) (lift (substAt arity val (d + 1)) 3 1) (.var 2) (.var 1)) := by
  have hwf1 : substAt (lift (.wf l shape arity) 1 0) val (d + 1) =
      lift (.wf l (substAt shape val d) (substAt arity val (d + 1))) 1 0 := by
    have h := substAt_lift_ge (.wf l shape arity) val 1 0 (d + 1) (by omega)
    simpa [substAt] using h
  have hwf3 : substAt (lift (.wf l shape arity) 3 0) val (d + 3) =
      lift (.wf l (substAt shape val d) (substAt arity val (d + 1))) 3 0 := by
    have h := substAt_lift_ge (.wf l shape arity) val 3 0 (d + 3) (by omega)
    simpa [substAt] using h
  have ha1 : substAt (lift arity 1 0) val (d + 2) = lift (substAt arity val (d + 1)) 1 0 := by
    have h := substAt_lift_ge arity val 1 0 (d + 2) (by omega)
    simpa [show d + 2 - 1 = d + 1 by omega] using h
  have ha2 : substAt (lift arity 2 0) val (d + 3) = lift (substAt arity val (d + 1)) 2 0 := by
    have h := substAt_lift_ge arity val 2 0 (d + 3) (by omega)
    simpa [show d + 3 - 2 = d + 1 by omega] using h
  have hm3 : substAt (lift m 3 1) val (d + 4) = lift (substAt m val (d + 1)) 3 1 := by
    have h := substAt_lift_ge m val 3 1 (d + 4) (by omega)
    simpa [show d + 4 - 3 = d + 1 by omega] using h
  have hs3 : substAt (lift shape 3 0) val (d + 3) = lift (substAt shape val d) 3 0 := by
    have h := substAt_lift_ge shape val 3 0 (d + 3) (by omega)
    simpa using h
  have ha3 : substAt (lift arity 3 1) val (d + 4) = lift (substAt arity val (d + 1)) 3 1 := by
    have h := substAt_lift_ge arity val 3 1 (d + 4) (by omega)
    simpa [show d + 4 - 3 = d + 1 by omega] using h
  have h0e : (0 == d + 3) = false := by simp
  have h0g : ¬ (0 > d + 3) := by omega
  have h1e : (1 == d + 3) = false := by simp
  have h1g : ¬ (1 > d + 3) := by omega
  have h2e : (2 == d + 3) = false := by simp
  have h2g : ¬ (2 > d + 3) := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [substAt_mkVec, hwf1]
  · simp only [substAt, show d + 2 + 1 = d + 3 by omega, substAt_mkFin, ha1,
      substAt_subst, show d + 3 + 1 = d + 4 by omega, hm3, substAt_mkNth, hwf3, ha2,
      h0e, h0g, h1e, h1g, Bool.false_eq_true, ↓reduceIte]
  · simp only [substAt_subst, show d + 3 + 1 = d + 4 by omega, hm3, substAt,
      hs3, ha3, h1e, h1g, h2e, h2g, Bool.false_eq_true, ↓reduceIte]

private theorem substAt_iotaW_rhs {m st pos a f val : Expr} {d : Nat} :
    substAt (let dom := subst pos a
             let ih := .lam dom (.elimW (lift m 1 1) (lift st 1 3) (.app (lift f 1 0) (.var 0)))
             subst3 st a f ih) val d =
      (let dom := subst (substAt pos val (d + 1)) (substAt a val d)
       let ih := .lam dom (.elimW (lift (substAt m val (d + 1)) 1 1)
          (lift (substAt st val (d + 3)) 1 3) (.app (lift (substAt f val d) 1 0) (.var 0)))
       subst3 (substAt st val (d + 3)) (substAt a val d) (substAt f val d) ih) := by
  have h0e : (0 == d + 1) = false := by simp
  have h0g : ¬ (0 > d + 1) := by omega
  have hml : substAt (lift m 1 1) val (d + 2) = lift (substAt m val (d + 1)) 1 1 := by
    simpa [show d + 2 - 1 = d + 1 by omega] using substAt_lift_ge m val 1 1 (d + 2) (by omega)
  have hsl : substAt (lift st 1 3) val (d + 4) = lift (substAt st val (d + 3)) 1 3 := by
    simpa [show d + 4 - 1 = d + 3 by omega] using substAt_lift_ge st val 1 3 (d + 4) (by omega)
  have hfl : substAt (lift f 1 0) val (d + 1) = lift (substAt f val d) 1 0 := by
    simpa using substAt_lift_ge f val 1 0 (d + 1) (by omega)
  simp only [substAt_subst3, substAt_subst, substAt, h0e, h0g, Bool.false_eq_true, ↓reduceIte,
    show d + 1 + 1 = d + 2 by omega, show d + 1 + 3 = d + 4 by omega, hml, hsl, hfl]

private theorem substAt_iotaWf_rhs {l : Level} {m st shape arity a cs val : Expr} {d : Nat} :
    substAt (let wfTy := .wf l shape arity
             let nA := subst arity a
             let child := mkNth l (lift wfTy 1 0) (lift nA 1 0) (lift cs 1 0) (.var 0)
             let ih := .lam (mkFin nA) (.elimWf (lift m 1 1) (lift st 1 3) child)
             subst3 st a cs ih) val d =
      (let wfTy := .wf l (substAt shape val d) (substAt arity val (d + 1))
       let nA := subst (substAt arity val (d + 1)) (substAt a val d)
       let child := mkNth l (lift wfTy 1 0) (lift nA 1 0) (lift (substAt cs val d) 1 0) (.var 0)
       let ih := .lam (mkFin nA) (.elimWf (lift (substAt m val (d + 1)) 1 1)
          (lift (substAt st val (d + 3)) 1 3) child)
       subst3 (substAt st val (d + 3)) (substAt a val d) (substAt cs val d) ih) := by
  have h0e : (0 == d + 1) = false := by simp
  have h0g : ¬ (0 > d + 1) := by omega
  have hml : substAt (lift m 1 1) val (d + 2) = lift (substAt m val (d + 1)) 1 1 := by
    simpa [show d + 2 - 1 = d + 1 by omega] using substAt_lift_ge m val 1 1 (d + 2) (by omega)
  have hsl : substAt (lift st 1 3) val (d + 4) = lift (substAt st val (d + 3)) 1 3 := by
    simpa [show d + 4 - 1 = d + 3 by omega] using substAt_lift_ge st val 1 3 (d + 4) (by omega)
  have hcsl : substAt (lift cs 1 0) val (d + 1) = lift (substAt cs val d) 1 0 := by
    simpa using substAt_lift_ge cs val 1 0 (d + 1) (by omega)
  have hwf1 : substAt (lift (.wf l shape arity) 1 0) val (d + 1) =
      lift (.wf l (substAt shape val d) (substAt arity val (d + 1))) 1 0 := by
    simpa [substAt] using substAt_lift_ge (.wf l shape arity) val 1 0 (d + 1) (by omega)
  have hna1 : substAt (lift (subst arity a) 1 0) val (d + 1) =
      lift (subst (substAt arity val (d + 1)) (substAt a val d)) 1 0 := by
    have h := substAt_lift_ge (subst arity a) val 1 0 (d + 1) (by omega)
    simpa [substAt_subst] using h
  simp only [substAt_subst3, substAt_subst, substAt_mkFin, substAt_mkNth, substAt,
    h0e, h0g, Bool.false_eq_true, ↓reduceIte,
    show d + 1 + 1 = d + 2 by omega, show d + 1 + 3 = d + 4 by omega,
    hml, hsl, hcsl, hwf1, hna1]

mutual

private theorem substAt_ctxWF_aux {env : Env} (hClosed : EnvClosed env)
    {base : Ctx} {val a : Expr} (hVal : HasType env base val a)
    {d : Nat} {ctx ctx1 ctx' : Ctx}
    (h : CtxWF env ctx) (hSub : SubstCtx base val a d ctx1 ctx') (heq : ctx = ctx1) :
    CtxWF env ctx' :=
  match h with
  | .nil => by
    cases hSub with
    | zero => exact absurd heq.symm (ctx_push_ne_empty _ _)
    | push _ _ => exact absurd heq.symm (ctx_push_ne_empty _ _)
  | .cons hwf0 hDom => by
    cases hSub with
    | zero => exact hasType_ctxWF hVal
    | push dom hSub' =>
      obtain ⟨hctx, hdom⟩ := ctx_push_inj heq
      subst hctx; subst hdom
      exact .cons (substAt_ctxWF_aux hClosed hVal hwf0 hSub' rfl) (substAt_hasType hClosed hVal hDom hSub')
termination_by structural h

theorem substAt_hasType {env : Env} (hClosed : EnvClosed env)
    {base : Ctx} {val a : Expr} (hVal : HasType env base val a)
    {d : Nat} {ctx ctx' : Ctx} {e ty : Expr}
    (h : HasType env ctx e ty) (hSub : SubstCtx base val a d ctx ctx') :
    HasType env ctx' (substAt e val d) (substAt ty val d) :=
  match h with
  | @HasType.var _ _ i ty hwf hLk => by
    have hwf' := substAt_ctxWF_aux hClosed hVal hwf hSub rfl
    simp only [substAt]
    by_cases heq : i = d
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [hSub.lookup_eq hLk]
      have hsame := substAt_lift_same a val (i + 1) i 0 (Nat.zero_le _) (by omega)
      simp only [Nat.add_sub_cancel] at hsame
      rw [hsame]
      exact weaken_ext hClosed hSub.extCtx hwf' hVal
    · by_cases hgt : i > d
      · have hne : (i == d) = false := by simp [heq]
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hgt]
        exact .var hwf' (hSub.lookup_gt hgt hLk)
      · have hne : (i == d) = false := by simp [heq]
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hgt]
        exact .var hwf' (hSub.lookup_lt (by omega) hLk)
  | @HasType.const _ _ id decl hwf hGet => by
    have hwf' := substAt_ctxWF_aux hClosed hVal hwf hSub rfl
    have hcl : looseBvars decl.ty = 0 := (hClosed id decl hGet).1
    rw [substAt_noop decl.ty val d (by omega)]
    exact .const hwf' hGet
  | .sort hwf hl => .sort (substAt_ctxWF_aux hClosed hVal hwf hSub rfl) hl
  | .pi h1 h2 =>
    .pi (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 (.push _ hSub))
  | .lam h1 h2 =>
    .lam (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 (.push _ hSub))
  | .app h1 h2 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 hSub
    simp only [substAt] at h1' ⊢
    rw [substAt_subst]
    exact .app h1' h2'
  | .sigma h1 h2 =>
    .sigma (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 (.push _ hSub))
  | .pair h1 h2 h3 h4 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 (.push _ hSub)
    have h3' := substAt_hasType hClosed hVal h3 hSub
    have h4' := substAt_hasType hClosed hVal h4 hSub
    rw [substAt_subst] at h4'
    exact .pair h1' h2' h3' h4'
  | .fst h1 => .fst (substAt_hasType hClosed hVal h1 hSub)
  | .snd h1 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    simp only [substAt] at h1' ⊢
    rw [substAt_subst]
    exact .snd h1'
  | .unit hwf => .unit (substAt_ctxWF_aux hClosed hVal hwf hSub rfl)
  | .triv hwf => .triv (substAt_ctxWF_aux hClosed hVal hwf hSub rfl)
  | .empty hwf => .empty (substAt_ctxWF_aux hClosed hVal hwf hSub rfl)
  | .elimEmpty h1 h2 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 (.push _ hSub)
    simp only [substAt] at h1' h2' ⊢
    rw [substAt_subst]
    exact .elimEmpty h1' h2'
  | .sum h1 h2 =>
    .sum (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
  | .inl h1 h2 h3 =>
    .inl (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
      (substAt_hasType hClosed hVal h3 hSub)
  | .inr h1 h2 h3 =>
    .inr (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
      (substAt_hasType hClosed hVal h3 hSub)
  | @HasType.case _ _ m cl cr s lTy rTy lm h1 h2 h3 h4 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 (.push _ hSub)
    have h3' := substAt_hasType hClosed hVal h3 (.push _ hSub)
    have h4' := substAt_hasType hClosed hVal h4 (.push _ hSub)
    have hml : substAt (lift m 1 1) val (d + 2) = lift (substAt m val (d + 1)) 1 1 := by
      have h := substAt_lift_ge m val 1 1 (d + 2) (by omega)
      simpa [show d + 2 - 1 = d + 1 by omega] using h
    have hll : substAt (lift lTy 1 0) val (d + 1) = lift (substAt lTy val d) 1 0 := by
      simpa using substAt_lift_ge lTy val 1 0 (d + 1) (by omega)
    have hrl : substAt (lift rTy 1 0) val (d + 1) = lift (substAt rTy val d) 1 0 := by
      simpa using substAt_lift_ge rTy val 1 0 (d + 1) (by omega)
    have h0e : (0 == d + 1) = false := by simp
    have h0g : ¬ (0 > d + 1) := by omega
    simp only [substAt] at h1' h2' ⊢
    rw [substAt_subst] at h3' h4' ⊢
    simp only [substAt, show d + 1 + 1 = d + 2 by omega, hml, hll, hrl,
      h0e, h0g, Bool.false_eq_true, ↓reduceIte] at h3' h4'
    exact .case h1' h2' h3' h4'
  | .nat hwf => .nat (substAt_ctxWF_aux hClosed hVal hwf hSub rfl)
  | .zero hwf => .zero (substAt_ctxWF_aux hClosed hVal hwf hSub rfl)
  | .natLit hwf => .natLit (substAt_ctxWF_aux hClosed hVal hwf hSub rfl)
  | .succ h1 => .succ (substAt_hasType hClosed hVal h1 hSub)
  | @HasType.elimNat _ _ m b st s lm h1 h2 h3 h4 => by
    have h1' := substAt_hasType hClosed hVal h1 (.push _ hSub)
    have h2' := substAt_hasType hClosed hVal h2 hSub
    have h3' := substAt_hasType hClosed hVal h3 (.push _ (.push _ hSub))
    have h4' := substAt_hasType hClosed hVal h4 hSub
    have hml : substAt (lift m 2 1) val (d + 3) = lift (substAt m val (d + 1)) 2 1 := by
      have h := substAt_lift_ge m val 2 1 (d + 3) (by omega)
      simpa [show d + 3 - 2 = d + 1 by omega] using h
    have h1e : (1 == d + 2) = false := by simp
    have h1g : ¬ (1 > d + 2) := by omega
    simp only [substAt] at h1' h4' ⊢
    rw [substAt_subst] at h2' h3' ⊢
    simp only [substAt, show d + 2 + 1 = d + 3 by omega, hml,
      h1e, h1g, Bool.false_eq_true, ↓reduceIte] at h2' h3'
    exact .elimNat h1' h2' h3' h4'
  | .id h1 h2 h3 =>
    .id (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
      (substAt_hasType hClosed hVal h3 hSub)
  | .refl h1 h2 =>
    .refl (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
  | @HasType.j _ _ m b eq aTy lhs rhs lm h1 h2 h3 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 (.push _ (.push _ hSub))
    have h3' := substAt_hasType hClosed hVal h3 hSub
    have hal : substAt (lift aTy 1 0) val (d + 1) = lift (substAt aTy val d) 1 0 := by
      simpa using substAt_lift_ge aTy val 1 0 (d + 1) (by omega)
    have hll : substAt (lift lhs 1 0) val (d + 1) = lift (substAt lhs val d) 1 0 := by
      simpa using substAt_lift_ge lhs val 1 0 (d + 1) (by omega)
    have h0e : (0 == d + 1) = false := by simp
    have h0g : ¬ (0 > d + 1) := by omega
    simp only [substAt, hal, hll, h0e, h0g, Bool.false_eq_true, ↓reduceIte,
      show d + 1 + 1 = d + 2 by omega] at h1' h2' ⊢
    rw [substAt_subst2] at h3' ⊢
    simp only [substAt] at h3'
    exact .j h1' h2' h3'
  | .sEq h1 h2 h3 =>
    .sEq (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
      (substAt_hasType hClosed hVal h3 hSub)
  | .sRefl h1 h2 =>
    .sRefl (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
  | .sEmpty hwf => .sEmpty (substAt_ctxWF_aux hClosed hVal hwf hSub rfl)
  | .elimSEmpty h1 h2 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 (.push _ hSub)
    simp only [substAt] at h1' h2' ⊢
    rw [substAt_subst]
    exact .elimSEmpty h1' h2'
  | .squash h1 => .squash (substAt_hasType hClosed hVal h1 hSub)
  | .mkSquash h1 h2 =>
    .mkSquash (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
  | @HasType.elimSquash _ _ m cc s srcTy lm h1 h2 h3 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 (.push _ hSub)
    have h3' := substAt_hasType hClosed hVal h3 (.push _ hSub)
    have hml : substAt (lift m 1 1) val (d + 2) = lift (substAt m val (d + 1)) 1 1 := by
      have h := substAt_lift_ge m val 1 1 (d + 2) (by omega)
      simpa [show d + 2 - 1 = d + 1 by omega] using h
    have hsl : substAt (lift srcTy 1 0) val (d + 1) = lift (substAt srcTy val d) 1 0 := by
      simpa using substAt_lift_ge srcTy val 1 0 (d + 1) (by omega)
    have h0e : (0 == d + 1) = false := by simp
    have h0g : ¬ (0 > d + 1) := by omega
    simp only [substAt] at h1' h2' h3' ⊢
    rw [substAt_subst] at h3' ⊢
    simp only [substAt, show d + 1 + 1 = d + 2 by omega, hml, hsl,
      h0e, h0g, Bool.false_eq_true, ↓reduceIte] at h3'
    exact .elimSquash h1' h2' h3'
  | .unsquashEmpty h1 => .unsquashEmpty (substAt_hasType hClosed hVal h1 hSub)
  | .w h1 h2 =>
    .w (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 (.push _ hSub))
  | @HasType.sup _ _ shape pos a f l1 l2 h1 h2 h3 h4 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 (.push _ hSub)
    have h3' := substAt_hasType hClosed hVal h3 hSub
    have h4' := substAt_hasType hClosed hVal h4 hSub
    have hw : substAt (lift (.w shape pos) 1 0) val (d + 1) =
        lift (.w (substAt shape val d) (substAt pos val (d + 1))) 1 0 := by
      have h := substAt_lift_ge (.w shape pos) val 1 0 (d + 1) (by omega)
      simpa [substAt] using h
    simp only [substAt, substAt_subst, hw] at h1' h2' h4' ⊢
    exact .sup h1' h2' h3' h4'
  | @HasType.elimW _ _ m st s shape pos lm h1 h2 h3 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 (.push _ hSub)
    have h3' := substAt_hasType hClosed hVal h3 (.push _ (.push _ (.push _ hSub)))
    obtain ⟨hb2, hb3, hret⟩ := @substAt_elimW_step_ctx shape pos m val d
    simp only [show d + 1 + 1 = d + 2 by omega, show d + 1 + 1 + 1 = d + 3 by omega,
      hb2, hb3, hret] at h3'
    simp only [substAt] at h1' h2' ⊢
    rw [substAt_subst]
    exact .elimW h1' h2' h3'
  | .wf hl h1 h2 =>
    .wf hl (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 (.push _ hSub))
  | @HasType.supf _ _ l shape arity a cs hl h1 h2 h3 h4 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 (.push _ hSub)
    have h3' := substAt_hasType hClosed hVal h3 hSub
    have h4' := substAt_hasType hClosed hVal h4 hSub
    simp only [substAt, substAt_mkVec, substAt_subst] at h1' h2' h4' ⊢
    exact .supf hl h1' h2' h3' h4'
  | @HasType.elimWf _ _ l m st s shape arity lm h1 h2 h3 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 (.push _ hSub)
    have h3' := substAt_hasType hClosed hVal h3 (.push _ (.push _ (.push _ hSub)))
    obtain ⟨hb2, hb3, hret⟩ := @substAt_elimWf_step_ctx l shape arity m val d
    simp only [show d + 1 + 1 = d + 2 by omega, show d + 1 + 1 + 1 = d + 3 by omega,
      hb2, hb3, hret] at h3'
    simp only [substAt] at h1' h2' ⊢
    rw [substAt_subst]
    exact .elimWf h1' h2' h3'
  | .conv h1 h2 =>
    .conv (substAt_hasType hClosed hVal h1 hSub) (substAt_defEqTy hClosed hVal h2 hSub)
termination_by structural h

theorem substAt_defEqTy {env : Env} (hClosed : EnvClosed env)
    {base : Ctx} {val a : Expr} (hVal : HasType env base val a)
    {d : Nat} {ctx ctx' : Ctx} {e1 e2 : Expr}
    (h : DefEqTy env ctx e1 e2) (hSub : SubstCtx base val a d ctx ctx') :
    DefEqTy env ctx' (substAt e1 val d) (substAt e2 val d) :=
  match h with
  | .ofSort h1 => .ofSort (substAt_defEq hClosed hVal h1 hSub)
  | .topSort hwf => .topSort (substAt_ctxWF_aux hClosed hVal hwf hSub rfl)
  | .topPi h1 h2 h3 =>
    .topPi (substAt_defEq hClosed hVal h1 hSub)
      (substAt_defEqTy hClosed hVal h2 (.push _ hSub))
      (substAt_defEqTy hClosed hVal h3 (.push _ hSub))
  | .symm h1 => .symm (substAt_defEqTy hClosed hVal h1 hSub)
  | .trans h1 h2 =>
    .trans (substAt_defEqTy hClosed hVal h1 hSub) (substAt_defEqTy hClosed hVal h2 hSub)
termination_by structural h

theorem substAt_defEq {env : Env} (hClosed : EnvClosed env)
    {base : Ctx} {val a : Expr} (hVal : HasType env base val a)
    {d : Nat} {ctx ctx' : Ctx} {ty e1 e2 : Expr}
    (h : DefEq env ctx ty e1 e2) (hSub : SubstCtx base val a d ctx ctx') :
    DefEq env ctx' (substAt ty val d) (substAt e1 val d) (substAt e2 val d) :=
  match h with
  | .refl h1 => .refl (substAt_hasType hClosed hVal h1 hSub)
  | .symm h1 => .symm (substAt_defEq hClosed hVal h1 hSub)
  | .trans h1 h2 =>
    .trans (substAt_defEq hClosed hVal h1 hSub) (substAt_defEq hClosed hVal h2 hSub)
  | .conv h1 h2 =>
    .conv (substAt_defEq hClosed hVal h1 hSub) (substAt_defEqTy hClosed hVal h2 hSub)
  | @DefEq.delta _ _ id decl body hwf hGet hBody hty => by
    have hwf' := substAt_ctxWF_aux hClosed hVal hwf hSub rfl
    have hclTy : looseBvars decl.ty = 0 := (hClosed id decl hGet).1
    have hclB : looseBvars body = 0 := (hClosed id decl hGet).2 body hBody
    rw [substAt_noop decl.ty val d (by omega), substAt_noop body val d (by omega)]
    exact .delta hwf' hGet hBody hty
  | .betaApp h1 h2 h3 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 (.push _ hSub)
    have h3' := substAt_hasType hClosed hVal h3 hSub
    simp only [substAt, substAt_subst]
    exact .betaApp h1' h2' h3'
  | .betaFst h1 h2 h3 h4 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 (.push _ hSub)
    have h3' := substAt_hasType hClosed hVal h3 hSub
    have h4' := substAt_hasType hClosed hVal h4 hSub
    simp only [substAt, substAt_subst] at h4' ⊢
    exact .betaFst h1' h2' h3' h4'
  | .betaSnd h1 h2 h3 h4 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 (.push _ hSub)
    have h3' := substAt_hasType hClosed hVal h3 hSub
    have h4' := substAt_hasType hClosed hVal h4 hSub
    simp only [substAt, substAt_subst] at h4' ⊢
    exact .betaSnd h1' h2' h3' h4'
  | .natLitZero hwf => .natLitZero (substAt_ctxWF_aux hClosed hVal hwf hSub rfl)
  | @DefEq.natLitSucc _ _ n hn hwf => by
    have hif : substAt (if n == 1 then .zero else .natLit (n - 1)) val d =
        (if n == 1 then .zero else .natLit (n - 1)) := by split <;> simp [substAt]
    simp only [substAt]
    rw [hif]
    exact DefEq.natLitSucc hn (substAt_ctxWF_aux hClosed hVal hwf hSub rfl)
  | @DefEq.iotaNatZero _ _ m b st lm h1 h2 h3 => by
    have h1' := substAt_hasType hClosed hVal h1 (.push _ hSub)
    have h2' := substAt_hasType hClosed hVal h2 hSub
    have h3' := substAt_hasType hClosed hVal h3 (.push _ (.push _ hSub))
    have hml : substAt (lift m 2 1) val (d + 3) = lift (substAt m val (d + 1)) 2 1 := by
      simpa [show d + 3 - 2 = d + 1 by omega] using substAt_lift_ge m val 2 1 (d + 3) (by omega)
    have h1e : (1 == d + 2) = false := by simp
    have h1g : ¬ (1 > d + 2) := by omega
    simp only [substAt, substAt_subst, show d + 2 + 1 = d + 3 by omega, hml,
      h1e, h1g, Bool.false_eq_true, ↓reduceIte] at h1' h2' h3' ⊢
    exact .iotaNatZero h1' h2' h3'
  | @DefEq.iotaNatLitZero _ _ m b st lm h1 h2 h3 => by
    have h1' := substAt_hasType hClosed hVal h1 (.push _ hSub)
    have h2' := substAt_hasType hClosed hVal h2 hSub
    have h3' := substAt_hasType hClosed hVal h3 (.push _ (.push _ hSub))
    have hml : substAt (lift m 2 1) val (d + 3) = lift (substAt m val (d + 1)) 2 1 := by
      simpa [show d + 3 - 2 = d + 1 by omega] using substAt_lift_ge m val 2 1 (d + 3) (by omega)
    have h1e : (1 == d + 2) = false := by simp
    have h1g : ¬ (1 > d + 2) := by omega
    simp only [substAt, substAt_subst, show d + 2 + 1 = d + 3 by omega, hml,
      h1e, h1g, Bool.false_eq_true, ↓reduceIte] at h1' h2' h3' ⊢
    exact .iotaNatLitZero h1' h2' h3'
  | @DefEq.iotaNatLitSucc _ _ m b st lm n hn h1 h2 h3 => by
    have h1' := substAt_hasType hClosed hVal h1 (.push _ hSub)
    have h2' := substAt_hasType hClosed hVal h2 hSub
    have h3' := substAt_hasType hClosed hVal h3 (.push _ (.push _ hSub))
    have hml : substAt (lift m 2 1) val (d + 3) = lift (substAt m val (d + 1)) 2 1 := by
      simpa [show d + 3 - 2 = d + 1 by omega] using substAt_lift_ge m val 2 1 (d + 3) (by omega)
    have h1e : (1 == d + 2) = false := by simp
    have h1g : ¬ (1 > d + 2) := by omega
    have hif : substAt (if n == 1 then .zero else .natLit (n - 1)) val d =
        (if n == 1 then .zero else .natLit (n - 1)) := by split <;> simp [substAt]
    simp only [substAt, substAt_subst, substAt_subst2, show d + 2 + 1 = d + 3 by omega, hml,
      h1e, h1g, Bool.false_eq_true, ↓reduceIte] at h1' h2' h3' ⊢
    rw [hif]
    exact .iotaNatLitSucc hn h1' h2' h3'
  | @DefEq.iotaNatSucc _ _ m b st kk lm h1 h2 h3 h4 => by
    have h1' := substAt_hasType hClosed hVal h1 (.push _ hSub)
    have h2' := substAt_hasType hClosed hVal h2 hSub
    have h3' := substAt_hasType hClosed hVal h3 (.push _ (.push _ hSub))
    have h4' := substAt_hasType hClosed hVal h4 hSub
    have hml : substAt (lift m 2 1) val (d + 3) = lift (substAt m val (d + 1)) 2 1 := by
      simpa [show d + 3 - 2 = d + 1 by omega] using substAt_lift_ge m val 2 1 (d + 3) (by omega)
    have h1e : (1 == d + 2) = false := by simp
    have h1g : ¬ (1 > d + 2) := by omega
    simp only [substAt, substAt_subst, substAt_subst2, show d + 2 + 1 = d + 3 by omega, hml,
      h1e, h1g, Bool.false_eq_true, ↓reduceIte] at h1' h2' h3' h4' ⊢
    exact .iotaNatSucc h1' h2' h3' h4'
  | @DefEq.iotaCaseInl _ _ m cl cr lTy rTy aa l1 l2 lm h1 h2 h3 h4 h5 h6 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 hSub
    have h3' := substAt_hasType hClosed hVal h3 hSub
    have h4' := substAt_hasType hClosed hVal h4 (.push _ hSub)
    have h5' := substAt_hasType hClosed hVal h5 (.push _ hSub)
    have h6' := substAt_hasType hClosed hVal h6 (.push _ hSub)
    have hml : substAt (lift m 1 1) val (d + 2) = lift (substAt m val (d + 1)) 1 1 := by
      simpa [show d + 2 - 1 = d + 1 by omega] using substAt_lift_ge m val 1 1 (d + 2) (by omega)
    have hll : substAt (lift lTy 1 0) val (d + 1) = lift (substAt lTy val d) 1 0 := by
      simpa using substAt_lift_ge lTy val 1 0 (d + 1) (by omega)
    have hrl : substAt (lift rTy 1 0) val (d + 1) = lift (substAt rTy val d) 1 0 := by
      simpa using substAt_lift_ge rTy val 1 0 (d + 1) (by omega)
    have h0e : (0 == d + 1) = false := by simp
    have h0g : ¬ (0 > d + 1) := by omega
    simp only [substAt, substAt_subst, show d + 1 + 1 = d + 2 by omega, hml, hll, hrl,
      h0e, h0g, Bool.false_eq_true, ↓reduceIte] at h4' h5' h6' ⊢
    exact .iotaCaseInl h1' h2' h3' h4' h5' h6'
  | @DefEq.iotaCaseInr _ _ m cl cr lTy rTy bb l1 l2 lm h1 h2 h3 h4 h5 h6 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 hSub
    have h3' := substAt_hasType hClosed hVal h3 hSub
    have h4' := substAt_hasType hClosed hVal h4 (.push _ hSub)
    have h5' := substAt_hasType hClosed hVal h5 (.push _ hSub)
    have h6' := substAt_hasType hClosed hVal h6 (.push _ hSub)
    have hml : substAt (lift m 1 1) val (d + 2) = lift (substAt m val (d + 1)) 1 1 := by
      simpa [show d + 2 - 1 = d + 1 by omega] using substAt_lift_ge m val 1 1 (d + 2) (by omega)
    have hll : substAt (lift lTy 1 0) val (d + 1) = lift (substAt lTy val d) 1 0 := by
      simpa using substAt_lift_ge lTy val 1 0 (d + 1) (by omega)
    have hrl : substAt (lift rTy 1 0) val (d + 1) = lift (substAt rTy val d) 1 0 := by
      simpa using substAt_lift_ge rTy val 1 0 (d + 1) (by omega)
    have h0e : (0 == d + 1) = false := by simp
    have h0g : ¬ (0 > d + 1) := by omega
    simp only [substAt, substAt_subst, show d + 1 + 1 = d + 2 by omega, hml, hll, hrl,
      h0e, h0g, Bool.false_eq_true, ↓reduceIte] at h4' h5' h6' ⊢
    exact .iotaCaseInr h1' h2' h3' h4' h5' h6'
  | @DefEq.iotaJ _ _ m b aTy aa l lm h1 h2 h3 h4 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 hSub
    have h3' := substAt_hasType hClosed hVal h3 (.push _ (.push _ hSub))
    have h4' := substAt_hasType hClosed hVal h4 hSub
    have hal : substAt (lift aTy 1 0) val (d + 1) = lift (substAt aTy val d) 1 0 := by
      simpa using substAt_lift_ge aTy val 1 0 (d + 1) (by omega)
    have hll : substAt (lift aa 1 0) val (d + 1) = lift (substAt aa val d) 1 0 := by
      simpa using substAt_lift_ge aa val 1 0 (d + 1) (by omega)
    have h0e : (0 == d + 1) = false := by simp
    have h0g : ¬ (0 > d + 1) := by omega
    simp only [substAt, hal, hll, h0e, h0g, Bool.false_eq_true, ↓reduceIte,
      show d + 1 + 1 = d + 2 by omega, substAt_subst2] at h3' h4' ⊢
    exact .iotaJ h1' h2' h3' h4'
  | .iotaUnsquashEmpty h1 => .iotaUnsquashEmpty (substAt_hasType hClosed hVal h1 hSub)
  | @DefEq.iotaW _ _ m st shape pos aa f l1 l2 lm h1 h2 h3 h4 h5 h6 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 (.push _ hSub)
    have h3' := substAt_hasType hClosed hVal h3 hSub
    have h4' := substAt_hasType hClosed hVal h4 hSub
    have h5' := substAt_hasType hClosed hVal h5 (.push _ hSub)
    have h6' := substAt_hasType hClosed hVal h6 (.push _ (.push _ (.push _ hSub)))
    have hw : substAt (lift (.w shape pos) 1 0) val (d + 1) =
        lift (.w (substAt shape val d) (substAt pos val (d + 1))) 1 0 := by
      simpa [substAt] using substAt_lift_ge (.w shape pos) val 1 0 (d + 1) (by omega)
    obtain ⟨hb2, hb3, hret⟩ := @substAt_elimW_step_ctx shape pos m val d
    simp only [show d + 1 + 1 = d + 2 by omega, show d + 1 + 1 + 1 = d + 3 by omega,
      hb2, hb3, hret] at h6'
    rw [substAt_iotaW_rhs]
    simp only [substAt, substAt_subst, hw] at h4' h5' ⊢
    exact .iotaW h1' h2' h3' h4' h5' h6'
  | @DefEq.iotaWf _ _ l m st shape arity aa cs lm hl h1 h2 h3 h4 h5 h6 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 (.push _ hSub)
    have h3' := substAt_hasType hClosed hVal h3 hSub
    have h4' := substAt_hasType hClosed hVal h4 hSub
    have h5' := substAt_hasType hClosed hVal h5 (.push _ hSub)
    have h6' := substAt_hasType hClosed hVal h6 (.push _ (.push _ (.push _ hSub)))
    obtain ⟨hb2, hb3, hret⟩ := @substAt_elimWf_step_ctx l shape arity m val d
    simp only [show d + 1 + 1 = d + 2 by omega, show d + 1 + 1 + 1 = d + 3 by omega,
      hb2, hb3, hret] at h6'
    rw [substAt_iotaWf_rhs]
    simp only [substAt, substAt_mkVec, substAt_subst] at h4' h5' ⊢
    exact .iotaWf hl h1' h2' h3' h4' h5' h6'
  | .unitEta h1 h2 =>
    .unitEta (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
  | .sEqIrr h1 h2 =>
    .sEqIrr (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
  | .sEmptyIrr h1 h2 =>
    .sEmptyIrr (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
  | .squashIrr h1 h2 =>
    .squashIrr (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
  | @DefEq.piEta _ _ f g dom cod l1 h1 h2 h3 h4 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 hSub
    have h3' := substAt_hasType hClosed hVal h3 hSub
    have h4' := substAt_defEq hClosed hVal h4 (.push _ hSub)
    have hfl : substAt (lift f 1 0) val (d + 1) = lift (substAt f val d) 1 0 := by
      simpa using substAt_lift_ge f val 1 0 (d + 1) (by omega)
    have hgl : substAt (lift g 1 0) val (d + 1) = lift (substAt g val d) 1 0 := by
      simpa using substAt_lift_ge g val 1 0 (d + 1) (by omega)
    have h0e : (0 == d + 1) = false := by simp
    have h0g : ¬ (0 > d + 1) := by omega
    simp only [substAt, hfl, hgl, h0e, h0g, Bool.false_eq_true, ↓reduceIte] at h2' h3' h4' ⊢
    exact .piEta h1' h2' h3' h4'
  | .sigmaEta h1 h2 h3 h4 h5 h6 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 (.push _ hSub)
    have h3' := substAt_hasType hClosed hVal h3 hSub
    have h4' := substAt_hasType hClosed hVal h4 hSub
    have h5' := substAt_defEq hClosed hVal h5 hSub
    have h6' := substAt_defEq hClosed hVal h6 hSub
    simp only [substAt, substAt_subst] at h3' h4' h5' h6' ⊢
    exact .sigmaEta h1' h2' h3' h4' h5' h6'
  | .congPi h1 h2 h3 =>
    .congPi (substAt_defEq hClosed hVal h1 hSub) (substAt_defEq hClosed hVal h2 (.push _ hSub))
      (substAt_hasType hClosed hVal h3 (.push _ hSub))
  | .congSigma h1 h2 h3 =>
    .congSigma (substAt_defEq hClosed hVal h1 hSub) (substAt_defEq hClosed hVal h2 (.push _ hSub))
      (substAt_hasType hClosed hVal h3 (.push _ hSub))
  | .congW h1 h2 h3 =>
    .congW (substAt_defEq hClosed hVal h1 hSub) (substAt_defEq hClosed hVal h2 (.push _ hSub))
      (substAt_hasType hClosed hVal h3 (.push _ hSub))
  | .congSum h1 h2 =>
    .congSum (substAt_defEq hClosed hVal h1 hSub) (substAt_defEq hClosed hVal h2 hSub)
  | .congId h1 h2 h3 =>
    .congId (substAt_defEq hClosed hVal h1 hSub) (substAt_defEq hClosed hVal h2 hSub)
      (substAt_defEq hClosed hVal h3 hSub)
  | .congSEq h1 h2 h3 =>
    .congSEq (substAt_defEq hClosed hVal h1 hSub) (substAt_defEq hClosed hVal h2 hSub)
      (substAt_defEq hClosed hVal h3 hSub)
  | .congSquash h1 => .congSquash (substAt_defEq hClosed hVal h1 hSub)
  | .congWf hl h1 h2 h3 =>
    .congWf hl (substAt_defEq hClosed hVal h1 hSub) (substAt_defEq hClosed hVal h2 (.push _ hSub))
      (substAt_hasType hClosed hVal h3 (.push _ hSub))
  | .congApp h1 h2 h3 => by
    have h1' := substAt_defEq hClosed hVal h1 hSub
    have h2' := substAt_defEq hClosed hVal h2 hSub
    have h3' := substAt_defEqTy hClosed hVal h3 hSub
    simp only [substAt, substAt_subst] at h1' h3' ⊢
    exact .congApp h1' h2' h3'
  | .congFst h1 => .congFst (substAt_defEq hClosed hVal h1 hSub)
  | .congSnd h1 h2 => by
    have h1' := substAt_defEq hClosed hVal h1 hSub
    have h2' := substAt_defEqTy hClosed hVal h2 hSub
    simp only [substAt, substAt_subst] at h1' h2' ⊢
    exact .congSnd h1' h2'
  | .congSucc h1 => .congSucc (substAt_defEq hClosed hVal h1 hSub)
  | .congInl h1 h2 h3 =>
    .congInl (substAt_defEq hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
      (substAt_hasType hClosed hVal h3 hSub)
  | .congInr h1 h2 h3 =>
    .congInr (substAt_defEq hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
      (substAt_hasType hClosed hVal h3 hSub)
  | .congRefl h1 h2 h3 =>
    .congRefl (substAt_defEq hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
      (substAt_hasType hClosed hVal h3 hSub)
  | @DefEq.congSup _ _ shape pos s1 p1 a1 f1 s2 p2 a2 f2 h1 h2 h3 h4 => by
    have h1' := substAt_defEq hClosed hVal h1 hSub
    have h2' := substAt_defEq hClosed hVal h2 hSub
    have h3' := substAt_hasType hClosed hVal h3 hSub
    have h4' := substAt_hasType hClosed hVal h4 hSub
    have hw : substAt (lift (.w shape pos) 1 0) val (d + 1) =
        lift (.w (substAt shape val d) (substAt pos val (d + 1))) 1 0 := by
      simpa [substAt] using substAt_lift_ge (.w shape pos) val 1 0 (d + 1) (by omega)
    simp only [substAt, substAt_subst, hw] at h2' h3' h4' ⊢
    exact .congSup h1' h2' h3' h4'
  | .congSupf h1 h2 h3 h4 => by
    have h1' := substAt_defEq hClosed hVal h1 hSub
    have h2' := substAt_defEq hClosed hVal h2 hSub
    have h3' := substAt_hasType hClosed hVal h3 hSub
    have h4' := substAt_hasType hClosed hVal h4 hSub
    simp only [substAt, substAt_mkVec, substAt_subst] at h2' h3' h4' ⊢
    exact .congSupf h1' h2' h3' h4'
  | .congElimEmpty h1 h2 h3 => by
    have h1' := substAt_defEq hClosed hVal h1 hSub
    have h2' := substAt_defEq hClosed hVal h2 (.push _ hSub)
    have h3' := substAt_defEqTy hClosed hVal h3 hSub
    simp only [substAt, substAt_subst] at h1' h2' h3' ⊢
    exact .congElimEmpty h1' h2' h3'
  | .congElimSEmpty h1 h2 h3 h4 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 hSub
    have h3' := substAt_defEq hClosed hVal h3 (.push _ hSub)
    have h4' := substAt_defEqTy hClosed hVal h4 hSub
    simp only [substAt, substAt_subst] at h1' h2' h3' h4' ⊢
    exact .congElimSEmpty h1' h2' h3' h4'
  | .congUnsquashEmpty h1 h2 =>
    .congUnsquashEmpty (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
  | @DefEq.congCase _ _ m1 cl1 cr1 s1 m2 cl2 cr2 s2 lTy rTy l1 l2 lm h1 h2 h3 h4 h5 h6 h7 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 hSub
    have h3' := substAt_defEq hClosed hVal h3 hSub
    have h4' := substAt_defEq hClosed hVal h4 (.push _ hSub)
    have h5' := substAt_defEq hClosed hVal h5 (.push _ hSub)
    have h6' := substAt_defEq hClosed hVal h6 (.push _ hSub)
    have h7' := substAt_hasType hClosed hVal h7 hSub
    have hml : substAt (lift m1 1 1) val (d + 2) = lift (substAt m1 val (d + 1)) 1 1 := by
      simpa [show d + 2 - 1 = d + 1 by omega] using substAt_lift_ge m1 val 1 1 (d + 2) (by omega)
    have hll : substAt (lift lTy 1 0) val (d + 1) = lift (substAt lTy val d) 1 0 := by
      simpa using substAt_lift_ge lTy val 1 0 (d + 1) (by omega)
    have hrl : substAt (lift rTy 1 0) val (d + 1) = lift (substAt rTy val d) 1 0 := by
      simpa using substAt_lift_ge rTy val 1 0 (d + 1) (by omega)
    have h0e : (0 == d + 1) = false := by simp
    have h0g : ¬ (0 > d + 1) := by omega
    simp only [substAt, substAt_subst, show d + 1 + 1 = d + 2 by omega, hml, hll, hrl,
      h0e, h0g, Bool.false_eq_true, ↓reduceIte] at h3' h4' h5' h6' h7' ⊢
    exact .congCase h1' h2' h3' h4' h5' h6' h7'
  | @DefEq.congElimNat _ _ m1 b1 st1 s1 m2 b2 st2 s2 lm h1 h2 h3 h4 h5 => by
    have h1' := substAt_defEq hClosed hVal h1 hSub
    have h2' := substAt_defEq hClosed hVal h2 (.push _ hSub)
    have h3' := substAt_defEq hClosed hVal h3 hSub
    have h4' := substAt_defEq hClosed hVal h4 (.push _ (.push _ hSub))
    have h5' := substAt_hasType hClosed hVal h5 hSub
    have hml : substAt (lift m1 2 1) val (d + 3) = lift (substAt m1 val (d + 1)) 2 1 := by
      simpa [show d + 3 - 2 = d + 1 by omega] using substAt_lift_ge m1 val 2 1 (d + 3) (by omega)
    have h1e : (1 == d + 2) = false := by simp
    have h1g : ¬ (1 > d + 2) := by omega
    simp only [substAt, substAt_subst, show d + 2 + 1 = d + 3 by omega, hml,
      h1e, h1g, Bool.false_eq_true, ↓reduceIte] at h2' h3' h4' h5' ⊢
    exact .congElimNat h1' h2' h3' h4' h5'
  | @DefEq.congJ _ _ m1 c1 eq1 m2 c2 eq2 aTy lhs rhs la lm h1 h2 h3 h4 h5 h6 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 hSub
    have h3' := substAt_defEq hClosed hVal h3 hSub
    have h4' := substAt_defEq hClosed hVal h4 (.push _ (.push _ hSub))
    have h5' := substAt_defEq hClosed hVal h5 hSub
    have h6' := substAt_hasType hClosed hVal h6 hSub
    have hal : substAt (lift aTy 1 0) val (d + 1) = lift (substAt aTy val d) 1 0 := by
      simpa using substAt_lift_ge aTy val 1 0 (d + 1) (by omega)
    have hll : substAt (lift lhs 1 0) val (d + 1) = lift (substAt lhs val d) 1 0 := by
      simpa using substAt_lift_ge lhs val 1 0 (d + 1) (by omega)
    have h0e : (0 == d + 1) = false := by simp
    have h0g : ¬ (0 > d + 1) := by omega
    simp only [substAt, hal, hll, h0e, h0g, Bool.false_eq_true, ↓reduceIte,
      show d + 1 + 1 = d + 2 by omega, substAt_subst2] at h3' h4' h5' h6' ⊢
    exact .congJ h1' h2' h3' h4' h5' h6'
  | @DefEq.congElimW _ _ m1 st1 s1 m2 st2 s2 shape pos l1 l2 lm h1 h2 h3 h4 h5 h6 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 (.push _ hSub)
    have h3' := substAt_defEq hClosed hVal h3 hSub
    have h4' := substAt_defEq hClosed hVal h4 (.push _ hSub)
    have h5' := substAt_defEq hClosed hVal h5 (.push _ (.push _ (.push _ hSub)))
    have h6' := substAt_hasType hClosed hVal h6 hSub
    obtain ⟨hb2, hb3, hret⟩ := @substAt_elimW_step_ctx shape pos m1 val d
    simp only [show d + 1 + 1 = d + 2 by omega, show d + 1 + 1 + 1 = d + 3 by omega,
      hb2, hb3, hret] at h5'
    simp only [substAt, substAt_subst] at h3' h4' h6' ⊢
    exact .congElimW h1' h2' h3' h4' h5' h6'
  | @DefEq.congElimWf _ _ l m1 st1 s1 m2 st2 s2 shape arity lm hl h1 h2 h3 h4 h5 h6 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 (.push _ hSub)
    have h3' := substAt_defEq hClosed hVal h3 hSub
    have h4' := substAt_defEq hClosed hVal h4 (.push _ hSub)
    have h5' := substAt_defEq hClosed hVal h5 (.push _ (.push _ (.push _ hSub)))
    have h6' := substAt_hasType hClosed hVal h6 hSub
    obtain ⟨hb2, hb3, hret⟩ := @substAt_elimWf_step_ctx l shape arity m1 val d
    simp only [show d + 1 + 1 = d + 2 by omega, show d + 1 + 1 + 1 = d + 3 by omega,
      hb2, hb3, hret] at h5'
    simp only [substAt, substAt_subst] at h3' h4' h6' ⊢
    exact .congElimWf hl h1' h2' h3' h4' h5' h6'
termination_by structural h

end

theorem substAt_ctxWF {env : Env} (hClosed : EnvClosed env)
    {base : Ctx} {val a : Expr} (hVal : HasType env base val a)
    {d : Nat} {ctx ctx' : Ctx}
    (h : CtxWF env ctx) (hSub : SubstCtx base val a d ctx ctx') :
    CtxWF env ctx' :=
  substAt_ctxWF_aux hClosed hVal h hSub rfl

-- Direct substitution corollaries:

theorem subst_hasType {env : Env} (hClosed : EnvClosed env)
    {ctx : Ctx} {a e ty v : Expr}
    (he : HasType env (ctx.push a) e ty) (hv : HasType env ctx v a) :
    HasType env ctx (subst e v) (subst ty v) :=
  substAt_hasType hClosed hv he .zero

theorem subst2_hasType {env : Env} (hClosed : EnvClosed env)
    {ctx : Ctx} {a b e ty u v : Expr}
    (he : HasType env ((ctx.push a).push b) e ty)
    (hu : HasType env ctx u a) (hv : HasType env ctx v (subst b u)) :
    HasType env ctx (subst2 e u v) (subst2 ty u v) :=
  subst_hasType hClosed (substAt_hasType hClosed hu he (.push b .zero)) hv

theorem subst3_hasType {env : Env} (hClosed : EnvClosed env)
    {ctx : Ctx} {a b c e ty w u v : Expr}
    (he : HasType env (((ctx.push a).push b).push c) e ty)
    (hw : HasType env ctx w a)
    (hu : HasType env ctx u (subst b w))
    (hv : HasType env ctx v (subst2 c w u)) :
    HasType env ctx (subst3 e w u v) (subst3 ty w u v) :=
  subst_hasType hClosed
    (substAt_hasType hClosed hu
      (substAt_hasType hClosed hw he (.push c (.push b .zero)))
      (.push (substAt c w 1) .zero))
    hv

theorem subst_defEqTy {env : Env} (hClosed : EnvClosed env)
    {ctx : Ctx} {a e1 e2 v : Expr}
    (he : DefEqTy env (ctx.push a) e1 e2) (hv : HasType env ctx v a) :
    DefEqTy env ctx (subst e1 v) (subst e2 v) :=
  substAt_defEqTy hClosed hv he .zero

theorem subst2_defEqTy {env : Env} (hClosed : EnvClosed env)
    {ctx : Ctx} {a b e1 e2 u v : Expr}
    (he : DefEqTy env ((ctx.push a).push b) e1 e2)
    (hu : HasType env ctx u a) (hv : HasType env ctx v (subst b u)) :
    DefEqTy env ctx (subst2 e1 u v) (subst2 e2 u v) :=
  subst_defEqTy hClosed (substAt_defEqTy hClosed hu he (.push b .zero)) hv

theorem subst_defEq {env : Env} (hClosed : EnvClosed env)
    {ctx : Ctx} {a ty e1 e2 v : Expr}
    (he : DefEq env (ctx.push a) ty e1 e2) (hv : HasType env ctx v a) :
    DefEq env ctx (subst ty v) (subst e1 v) (subst e2 v) :=
  substAt_defEq hClosed hv he .zero

theorem subst2_defEq {env : Env} (hClosed : EnvClosed env)
    {ctx : Ctx} {a b ty e1 e2 u v : Expr}
    (he : DefEq env ((ctx.push a).push b) ty e1 e2)
    (hu : HasType env ctx u a) (hv : HasType env ctx v (subst b u)) :
    DefEq env ctx (subst2 ty u v) (subst2 e1 u v) (subst2 e2 u v) :=
  subst_defEq hClosed (substAt_defEq hClosed hu he (.push b .zero)) hv

/-- Every `ctx : Ctx` extends `#[]` by `ctx.size` binders. -/
theorem extCtx_empty (ctx : Ctx) : ExtCtx #[] ctx.size ctx := by
  induction hsz : ctx.size generalizing ctx with
  | zero =>
    have heq : ctx = #[] := Array.eq_empty_of_size_eq_zero hsz
    subst heq; exact .zero
  | succ n ih =>
    have hne : ctx.size > 0 := by omega
    have hpop : ctx.pop.push (ctx[ctx.size - 1]'(by omega)) = ctx := by
      apply Array.ext
      · simp [Array.size_pop]; omega
      · intro i hi1 hi2
        by_cases hlt : i < ctx.size - 1
        · rw [Array.getElem_push_lt (by simp [Array.size_pop]; omega), Array.getElem_pop]
        · have heq : i = ctx.size - 1 := by omega
          subst heq
          simp [Array.getElem_push, Array.size_pop]
    rw [← hpop]
    exact .push _ (ih ctx.pop (by simp [Array.size_pop]; omega))

/-- Every type looked up from a well-formed context `CtxWF env ctx` is a valid small type. -/
theorem ctxWF_lookup_hasType {env : Env} (hClosed : EnvClosed env)
    {ctx : Ctx} (hwf : CtxWF env ctx) {i : Nat} {ty : Expr}
    (hLk : ctx.lookup i = some ty) :
    ∃ l, HasType env ctx ty (.sort l) :=
  match hwf with
  | .nil => by simp [Ctx.lookup] at hLk
  | @CtxWF.cons _ ctx0 a l hwf0 hA =>
    match i with
    | 0 => by
      rw [ctx_lookup_push_zero] at hLk
      cases hLk
      exact ⟨l, by simpa [lift] using weaken_ext hClosed (.push a .zero) (.cons hwf0 hA) hA⟩
    | j + 1 => by
      rw [ctx_lookup_push_succ] at hLk
      cases hLk0 : ctx0.lookup j with
      | none => simp [hLk0] at hLk
      | some ty0 =>
        simp only [hLk0, Option.map_some, Option.some.injEq] at hLk
        subst hLk
        obtain ⟨l', hTy0⟩ := ctxWF_lookup_hasType hClosed hwf0 hLk0
        exact ⟨l', by simpa [lift] using weaken_ext hClosed (.push a .zero) (.cons hwf0 hA) hTy0⟩

/-- Every declaration stored in `env` has a well-typed type and (when defined)
    well-typed body in the empty context `#[]`. -/
def EnvWellTyped (env : Env) : Prop :=
  ∀ id d, env.get id = some d →
    (∃ l, HasType env #[] d.ty (.sort l)) ∧
    (∀ b, d.body = some b → HasType env #[] b d.ty)

/-- Well-typed global environments are automatically closed (`EnvClosed`). -/
theorem EnvWellTyped.envClosed {env : Env} (h : EnvWellTyped env) : EnvClosed env := by
  intro id d hGet
  obtain ⟨⟨_, hty⟩, hbody⟩ := h id d hGet
  exact ⟨Nat.eq_zero_of_le_zero (hasType_looseBvars hty),
    fun b hb => Nat.eq_zero_of_le_zero (hasType_looseBvars (hbody b hb))⟩

/-- The empty environment is unconditionally well-typed. -/
theorem envWellTyped_empty : EnvWellTyped {} := by
  intro id d hGet
  simp [Env.get] at hGet

-- ============================================================================
-- Section 6: Value-varying substitution congruence, `mkVec`/`mkFin`/`mkNth`
--            typing, and `DefEq` regularity (under `EnvClosed env` alone)
-- ============================================================================

private theorem ctxWF_subst_pair {env : Env} (hClosed : EnvClosed env)
    {base : Ctx} {a v1 v2 : Expr}
    (hv1 : HasType env base v1 a) (hv2 : HasType env base v2 a)
    (hv : DefEq env base a v1 v2)
    {k : Nat} {ctx ctx1 ctx2 : Ctx}
    (hSub1 : SubstCtx base v1 a k ctx ctx1)
    (hSub2 : SubstCtx base v2 a k ctx ctx2)
    (hwf : CtxWF env ctx) :
    CtxDefEq env ctx1 ctx2 ∧ CtxDefEq env ctx2 ctx1 ∧
    ∀ {e ty : Expr},
      HasType env ctx e ty →
      DefEqTy env ctx1 (substAt ty v2 k) (substAt ty v1 k) →
      DefEq env ctx1 (substAt ty v1 k) (substAt e v1 k) (substAt e v2 k) := by
  induction hSub1 generalizing ctx2 with
  | zero =>
    cases hSub2
    refine ⟨.refl base, .refl base, fun {e ty} he hty => ?_⟩
    obtain ⟨_, _, ha⟩ := ctxWF_push_inv hwf
    have hf : HasType env base (.lam a e) (.pi a ty) := .lam ha he
    have hb1 : DefEq env base (subst ty v1) (.app (.lam a e) v1) (subst e v1) :=
      .betaApp ha he hv1
    have hb2 : DefEq env base (subst ty v1) (.app (.lam a e) v2) (subst e v2) :=
      .conv (.betaApp ha he hv2) hty
    have hc : DefEq env base (subst ty v1) (.app (.lam a e) v1) (.app (.lam a e) v2) :=
      .congApp (.refl hf) hv hty
    exact .trans (.symm hb1) (.trans hc hb2)
  | @push k' ctx0 ctx1_0 dom hSub1' ih =>
    generalize hctxEq : ctx0.push dom = ctxP at hSub2
    cases hSub2 with
    | @push _ ctx0' ctx2_0 dom' hSub2' =>
      obtain ⟨rfl, rfl⟩ := ctx_push_inj hctxEq
      obtain ⟨hwf0, ld, hdom⟩ := ctxWF_push_inv hwf
      obtain ⟨hCtx12, hCtx21, hMain⟩ := ih hSub2' hwf0
      have hwf1_0 : CtxWF env ctx1_0 := substAt_ctxWF hClosed hv1 hwf0 hSub1'
      have hdom1 : HasType env ctx1_0 (substAt dom v1 k') (.sort ld) :=
        substAt_hasType hClosed hv1 hdom hSub1'
      have hdom2_in_2 : HasType env ctx2_0 (substAt dom v2 k') (.sort ld) :=
        substAt_hasType hClosed hv2 hdom hSub2'
      have hdom2 : HasType env ctx1_0 (substAt dom v2 k') (.sort ld) :=
        ctxConv_hasType hClosed hCtx12 hdom2_in_2
      have hdomEq : DefEq env ctx1_0 (.sort ld) (substAt dom v1 k') (substAt dom v2 k') := by
        simpa [substAt] using hMain hdom (isType_sort hwf1_0 ld)
      have hCtx12' : CtxDefEq env (ctx1_0.push (substAt dom v1 k')) (ctx2_0.push (substAt dom v2 k')) :=
        .push hCtx12 hdom1 hdomEq
      have hCtx21' : CtxDefEq env (ctx2_0.push (substAt dom v2 k')) (ctx1_0.push (substAt dom v1 k')) :=
        .push hCtx21 hdom2_in_2 (ctxConv_defEq hClosed hCtx21 (.symm hdomEq))
      refine ⟨hCtx12', hCtx21', fun {e ty} he hty => ?_⟩
      have hwf1 : CtxWF env (ctx1_0.push (substAt dom v1 k')) := .cons hwf1_0 hdom1
      have hty2_in_2 : DefEqTy env (ctx1_0.push (substAt dom v2 k'))
          (substAt ty v2 (k' + 1)) (substAt ty v2 (k' + 1)) :=
        ctxConv_defEqTy hClosed (.push (.refl ctx1_0) hdom2 (.symm hdomEq)) hty.isType_left
      have hpiTy : DefEqTy env ctx1_0
          (substAt (.pi dom ty) v2 k') (substAt (.pi dom ty) v1 k') := by
        simp only [substAt]
        exact .symm (.topPi hdomEq (.symm hty) hty2_in_2)
      have hfEq : DefEq env ctx1_0
          (.pi (substAt dom v1 k') (substAt ty v1 (k' + 1)))
          (.lam (substAt dom v1 k') (substAt e v1 (k' + 1)))
          (.lam (substAt dom v2 k') (substAt e v2 (k' + 1))) := by
        simpa [substAt] using hMain (.lam hdom he) hpiTy
      have hfEq1 : DefEq env (ctx1_0.push (substAt dom v1 k'))
          (.pi (lift (substAt dom v1 k') 1 0) (lift (substAt ty v1 (k' + 1)) 1 1))
          (.lam (lift (substAt dom v1 k') 1 0) (lift (substAt e v1 (k' + 1)) 1 1))
          (.lam (lift (substAt dom v2 k') 1 0) (lift (substAt e v2 (k' + 1)) 1 1)) := by
        simpa [lift] using liftCong_ext hClosed (.push _ .zero) hwf1 hfEq
      have hv0 : HasType env (ctx1_0.push (substAt dom v1 k')) (.var 0) (lift (substAt dom v1 k') 1 0) :=
        .var hwf1 (ctx_lookup_push_zero ctx1_0 _)
      have he1 : HasType env (ctx1_0.push (substAt dom v1 k'))
          (substAt e v1 (k' + 1)) (substAt ty v1 (k' + 1)) :=
        substAt_hasType hClosed hv1 he (.push dom hSub1')
      have he2_in_2 : HasType env (ctx2_0.push (substAt dom v2 k'))
          (substAt e v2 (k' + 1)) (substAt ty v2 (k' + 1)) :=
        substAt_hasType hClosed hv2 he (.push dom hSub2')
      have he2 : HasType env (ctx1_0.push (substAt dom v2 k'))
          (substAt e v2 (k' + 1)) (substAt ty v2 (k' + 1)) :=
        ctxConv_hasType hClosed (.pushSame _ hCtx12) he2_in_2
      have hdom1W : HasType env (ctx1_0.push (substAt dom v1 k')) (lift (substAt dom v1 k') 1 0) (.sort ld) := by
        simpa [lift] using weaken_ext hClosed (.push _ .zero) hwf1 hdom1
      have hdom2W : HasType env (ctx1_0.push (substAt dom v1 k')) (lift (substAt dom v2 k') 1 0) (.sort ld) := by
        simpa [lift] using weaken_ext hClosed (.push _ .zero) hwf1 hdom2
      have hdomEqW : DefEq env (ctx1_0.push (substAt dom v1 k')) (.sort ld)
          (lift (substAt dom v1 k') 1 0) (lift (substAt dom v2 k') 1 0) := by
        simpa [lift] using liftCong_ext hClosed (.push _ .zero) hwf1 hdomEq
      have he1W := weaken_ext_under1 hClosed (.push (substAt dom v1 k') .zero) hwf1 he1
      have he2W := weaken_ext_under1 hClosed (.push (substAt dom v1 k') .zero) hwf1 he2
      have happEq : DefEq env (ctx1_0.push (substAt dom v1 k')) (substAt ty v1 (k' + 1))
          (.app (.lam (lift (substAt dom v1 k') 1 0) (lift (substAt e v1 (k' + 1)) 1 1)) (.var 0))
          (.app (.lam (lift (substAt dom v2 k') 1 0) (lift (substAt e v2 (k' + 1)) 1 1)) (.var 0)) := by
        have h := DefEq.congApp hfEq1 (.refl hv0)
          (by rw [etaCancel_uncond]; exact hty.isType_right)
        rwa [etaCancel_uncond] at h
      have hb1 : DefEq env (ctx1_0.push (substAt dom v1 k')) (substAt ty v1 (k' + 1))
          (.app (.lam (lift (substAt dom v1 k') 1 0) (lift (substAt e v1 (k' + 1)) 1 1)) (.var 0))
          (substAt e v1 (k' + 1)) := by
        have h := DefEq.betaApp hdom1W he1W hv0
        rwa [etaCancel_uncond, etaCancel_uncond] at h
      have hb2 : DefEq env (ctx1_0.push (substAt dom v1 k')) (substAt ty v1 (k' + 1))
          (.app (.lam (lift (substAt dom v2 k') 1 0) (lift (substAt e v2 (k' + 1)) 1 1)) (.var 0))
          (substAt e v2 (k' + 1)) := by
        have h := DefEq.betaApp hdom2W he2W (.conv hv0 (.ofSort hdomEqW))
        rw [etaCancel_uncond, etaCancel_uncond] at h
        exact .conv h hty
      exact .trans (.symm hb1) (.trans happEq hb2)

/-- Value-varying substitution congruence at arbitrary depth `k` (needs ONLY `EnvClosed env`). -/
theorem substAtValCong_gen {env : Env} (hClosed : EnvClosed env)
    {base : Ctx} {a v1 v2 : Expr}
    (hv1 : HasType env base v1 a) (hv2 : HasType env base v2 a)
    (hv : DefEq env base a v1 v2)
    {k : Nat} {ctx ctx1 ctx2 : Ctx}
    (hSub1 : SubstCtx base v1 a k ctx ctx1)
    (hSub2 : SubstCtx base v2 a k ctx ctx2)
    {e ty : Expr}
    (he : HasType env ctx e ty)
    (hty : DefEqTy env ctx1 (substAt ty v2 k) (substAt ty v1 k)) :
    DefEq env ctx1 (substAt ty v1 k) (substAt e v1 k) (substAt e v2 k) :=
  (ctxWF_subst_pair hClosed hv1 hv2 hv hSub1 hSub2 (hasType_ctxWF he)).2.2 he hty

/-- Value-varying substitution congruence for small types (`e : Sort l`) at depth 0. -/
theorem substValCong_sort {env : Env} (hClosed : EnvClosed env)
    {ctx : Ctx} {a e v1 v2 : Expr} {l : Level}
    (hv1 : HasType env ctx v1 a) (hv2 : HasType env ctx v2 a)
    (hv : DefEq env ctx a v1 v2)
    (he : HasType env (ctx.push a) e (.sort l)) :
    DefEq env ctx (.sort l) (subst e v1) (subst e v2) := by
  simpa [subst, substAt] using
    substAtValCong_gen hClosed hv1 hv2 hv .zero .zero he (isType_sort (hasType_ctxWF hv1) l)

/-- Value-varying substitution congruence for `Nat`-valued families (`e : Nat`) at depth 0. -/
theorem substValCong_nat {env : Env} (hClosed : EnvClosed env)
    {ctx : Ctx} {a e v1 v2 : Expr}
    (hv1 : HasType env ctx v1 a) (hv2 : HasType env ctx v2 a)
    (hv : DefEq env ctx a v1 v2)
    (he : HasType env (ctx.push a) e .nat) :
    DefEq env ctx .nat (subst e v1) (subst e v2) := by
  simpa [subst, substAt] using
    substAtValCong_gen hClosed hv1 hv2 hv .zero .zero he (.ofSort (.refl (.nat (hasType_ctxWF hv1))))

/-- Two-variable value-varying substitution congruence for small types (`e : Sort l`). -/
theorem subst2ValCong_sort {env : Env} (hClosed : EnvClosed env)
    {ctx : Ctx} {a b e u1 u2 v1 v2 : Expr} {l : Level}
    (hu1 : HasType env ctx u1 a) (hu2 : HasType env ctx u2 a)
    (hu : DefEq env ctx a u1 u2)
    (hv1 : HasType env ctx v1 (subst b u1)) (hv2 : HasType env ctx v2 (subst b u1))
    (hv : DefEq env ctx (subst b u1) v1 v2)
    (he : HasType env ((ctx.push a).push b) e (.sort l)) :
    DefEq env ctx (.sort l) (subst2 e u1 v1) (subst2 e u2 v2) := by
  have he_u1 : HasType env (ctx.push (subst b u1)) (substAt e u1 1) (.sort l) :=
    substAt_hasType hClosed hu1 he (.push b .zero)
  have h1 : DefEq env ctx (.sort l) (subst2 e u1 v1) (subst2 e u1 v2) :=
    substValCong_sort hClosed hv1 hv2 hv he_u1
  have h2_open : DefEq env (ctx.push (subst b u1)) (.sort l) (substAt e u1 1) (substAt e u2 1) := by
    have hwf1 : CtxWF env (ctx.push (subst b u1)) := hasType_ctxWF he_u1
    simpa [subst, substAt] using
      substAtValCong_gen hClosed hu1 hu2 hu (.push b .zero) (.push b .zero) he (isType_sort hwf1 l)
  have h2 : DefEq env ctx (.sort l) (subst2 e u1 v2) (subst2 e u2 v2) := by
    simpa [subst2, subst, substAt] using subst_defEq hClosed h2_open hv2
  exact .trans h1 h2

-- ---- Typing of `mkVec`, `mkFin`, `mkNth` (under `EnvClosed env` alone) ----

theorem hasType_mkVec {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {l : Level} {elem len : Expr}
    (hl : l ≠ UInt64.size.toUInt64 - 1)
    (he : HasType env ctx elem (.sort l)) (hn : HasType env ctx len .nat) :
    HasType env ctx (mkVec l elem len) (.sort l) := by
  have hwf0 : CtxWF env ctx := hasType_ctxWF he
  have hwf1 : CtxWF env (ctx.push .nat) := .cons hwf0 (.nat hwf0)
  have hm : HasType env (ctx.push .nat) (.sort l) (.sort (l + 1)) := .sort hwf1 hl
  have hb : HasType env ctx (.unit l) (subst (.sort l) .zero) := .unit hwf0
  have hwf2 : CtxWF env ((ctx.push .nat).push (.sort l)) := .cons hwf1 hm
  have he2 : HasType env ((ctx.push .nat).push (.sort l)) (lift elem 2 0) (.sort l) := by
    simpa [lift] using weaken_ext hClosed (.push (.sort l) (.push .nat .zero)) hwf2 he
  have hwf3 : CtxWF env (((ctx.push .nat).push (.sort l)).push (lift elem 2 0)) := .cons hwf2 he2
  have hvar1 : HasType env (((ctx.push .nat).push (.sort l)).push (lift elem 2 0)) (.var 1) (.sort l) := by
    apply HasType.var hwf3
    rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl
  have hst : HasType env ((ctx.push .nat).push (.sort l))
      (.sigma (lift elem 2 0) (.var 1)) (subst (lift (.sort l) 2 1) (.succ (.var 1))) := by
    have hsig := HasType.sigma he2 hvar1
    have hmax : max l l = l := by simp [max]
    simpa [subst, substAt, lift, hmax] using hsig
  simpa [mkVec, subst, substAt] using HasType.elimNat hm hb hst hn

theorem hasType_mkFin {env : Env} {ctx : Ctx} {len : Expr}
    (hn : HasType env ctx len .nat) :
    HasType env ctx (mkFin len) (.sort 0) := by
  have hwf0 : CtxWF env ctx := hasType_ctxWF hn
  have hwf1 : CtxWF env (ctx.push .nat) := .cons hwf0 (.nat hwf0)
  have hm : HasType env (ctx.push .nat) (.sort 0) (.sort (0 + 1)) := .sort hwf1 (by decide)
  have hb : HasType env ctx (.empty 0) (subst (.sort 0) .zero) := .empty hwf0
  have hwf2 : CtxWF env ((ctx.push .nat).push (.sort 0)) := .cons hwf1 hm
  have hv0 : HasType env ((ctx.push .nat).push (.sort 0)) (.var 0) (.sort 0) := by
    apply HasType.var hwf2
    rw [ctx_lookup_push_zero]; rfl
  have hst : HasType env ((ctx.push .nat).push (.sort 0))
      (.sum (.unit 0) (.var 0)) (subst (lift (.sort 0) 2 1) (.succ (.var 1))) := by
    have hsum := HasType.sum (.unit hwf2 (l := 0)) hv0
    have hmax : max (0 : Level) 0 = 0 := rfl
    simpa [subst, substAt, lift, hmax] using hsum
  simpa [mkFin, subst, substAt] using HasType.elimNat hm hb hst hn

theorem hasType_mkNth {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {l : Level}
    {elem len cs idx : Expr}
    (hl : l ≠ UInt64.size.toUInt64 - 1)
    (he : HasType env ctx elem (.sort l))
    (hn : HasType env ctx len .nat)
    (hcs : HasType env ctx cs (mkVec l elem len))
    (hidx : HasType env ctx idx (mkFin len)) :
    HasType env ctx (mkNth l elem len cs idx) elem := by
  have hwf0 : CtxWF env ctx := hasType_ctxWF he
  have hwf1 : CtxWF env (ctx.push .nat) := .cons hwf0 (.nat hwf0)
  let motive := Expr.pi (mkVec l (lift elem 1 0) (.var 0))
    (.pi (mkFin (.var 1)) (lift elem 3 0))
  have hm : HasType env (ctx.push .nat) motive (.sort l) := by
    have hv0 : HasType env (ctx.push .nat) (.var 0) .nat := by
      apply HasType.var hwf1; rw [ctx_lookup_push_zero]; rfl
    have he1 : HasType env (ctx.push .nat) (lift elem 1 0) (.sort l) := by
      simpa [lift] using weaken_ext hClosed (.push .nat .zero) hwf1 he
    have hvec := hasType_mkVec hClosed hl he1 hv0
    have hwf1v : CtxWF env ((ctx.push .nat).push (mkVec l (lift elem 1 0) (.var 0))) := .cons hwf1 hvec
    have hv1 : HasType env ((ctx.push .nat).push (mkVec l (lift elem 1 0) (.var 0))) (.var 1) .nat := by
      apply HasType.var hwf1v
      rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl
    have hfin := hasType_mkFin hv1
    have hwf1f : CtxWF env (((ctx.push .nat).push (mkVec l (lift elem 1 0) (.var 0))).push (mkFin (.var 1))) :=
      .cons hwf1v hfin
    have he3 : HasType env (((ctx.push .nat).push (mkVec l (lift elem 1 0) (.var 0))).push (mkFin (.var 1)))
        (lift elem 3 0) (.sort l) := by
      simpa [lift] using weaken_ext hClosed (.push _ (.push _ (.push .nat .zero))) hwf1f he
    have hpi := HasType.pi hvec (.pi hfin he3)
    have hmax : max l (max 0 l) = l := by simp [max]
    simpa [motive, hmax] using hpi
  have hbase : HasType env ctx
      (.lam (mkVec l elem .zero) (.lam (mkFin .zero) (.elimEmpty (lift elem 3 0) (.var 0))))
      (subst motive .zero) := by
    have hsubM : subst motive .zero =
        .pi (mkVec l elem .zero) (.pi (mkFin .zero) (lift elem 2 0)) := by
      simp only [motive, subst, substAt, substAt_mkVec, substAt_mkFin,
        show substAt (lift elem 1 0) .zero 0 = elem from substLift1_uncond elem .zero,
        show substAt (lift elem 3 0) .zero 2 = lift elem 2 0 from
          substAt_lift_same elem .zero 3 2 0 (by omega) (by omega)]
      rfl
    rw [hsubM]
    have hvec0 := hasType_mkVec hClosed hl he (.zero hwf0)
    have hwfV0 : CtxWF env (ctx.push (mkVec l elem .zero)) := .cons hwf0 hvec0
    have hfin0 : HasType env (ctx.push (mkVec l elem .zero)) (mkFin .zero) (.sort 0) :=
      hasType_mkFin (.zero hwfV0)
    have hwfF0 : CtxWF env ((ctx.push (mkVec l elem .zero)).push (mkFin .zero)) := .cons hwfV0 hfin0
    have hv0 : HasType env ((ctx.push (mkVec l elem .zero)).push (mkFin .zero)) (.var 0) (.empty 0) := by
      have hv : HasType env ((ctx.push (mkVec l elem .zero)).push (mkFin .zero)) (.var 0) (mkFin .zero) := by
        apply HasType.var hwfF0
        rw [ctx_lookup_push_zero, lift_mkFin]; rfl
      have hwfF0n : CtxWF env (((ctx.push (mkVec l elem .zero)).push (mkFin .zero)).push .nat) :=
        .cons hwfF0 (.nat hwfF0)
      have hmF : HasType env (((ctx.push (mkVec l elem .zero)).push (mkFin .zero)).push .nat)
          (.sort 0) (.sort (0 + 1)) := .sort hwfF0n (by decide)
      have hwfF0ns : CtxWF env ((((ctx.push (mkVec l elem .zero)).push (mkFin .zero)).push .nat).push (.sort 0)) :=
        .cons hwfF0n hmF
      have hv0F : HasType env ((((ctx.push (mkVec l elem .zero)).push (mkFin .zero)).push .nat).push (.sort 0))
          (.var 0) (.sort 0) := .var hwfF0ns (by rw [ctx_lookup_push_zero]; rfl)
      have hstF : HasType env ((((ctx.push (mkVec l elem .zero)).push (mkFin .zero)).push .nat).push (.sort 0))
          (.sum (.unit 0) (.var 0)) (subst (lift (.sort 0) 2 1) (.succ (.var 1))) := by
        have hmax : max (0 : Level) 0 = 0 := rfl
        simpa [subst, substAt, lift, hmax] using HasType.sum (.unit hwfF0ns (l := 0)) hv0F
      have heqFin : DefEq env ((ctx.push (mkVec l elem .zero)).push (mkFin .zero)) (.sort 0)
          (mkFin .zero) (.empty 0) := by
        simpa [mkFin, subst, substAt] using DefEq.iotaNatZero hmF (.empty hwfF0) hstF
      exact .conv hv (.ofSort heqFin)
    have hwfE0 : CtxWF env (((ctx.push (mkVec l elem .zero)).push (mkFin .zero)).push (.empty 0)) :=
      .cons hwfF0 (.empty hwfF0)
    have he3 : HasType env (((ctx.push (mkVec l elem .zero)).push (mkFin .zero)).push (.empty 0))
        (lift elem 3 0) (.sort l) := by
      simpa [lift] using weaken_ext hClosed (.push _ (.push _ (.push _ .zero))) hwfE0 he
    have helim : HasType env ((ctx.push (mkVec l elem .zero)).push (mkFin .zero))
        (.elimEmpty (lift elem 3 0) (.var 0)) (lift elem 2 0) := by
      have h := HasType.elimEmpty hv0 he3
      have hsub : subst (lift elem 3 0) (.var 0) = lift elem 2 0 :=
        substAt_lift_same elem (.var 0) 3 0 0 (by omega) (by omega)
      rwa [hsub] at h
    exact .lam hvec0 (.lam hfin0 helim)
  have hstep : HasType env ((ctx.push .nat).push motive)
      (.lam (mkVec l (lift elem 2 0) (.succ (.var 1)))
        (.lam (mkFin (.succ (.var 2)))
          (.case (lift elem 5 0)
            (.fst (.var 2))
            (.app (.app (.var 3) (.snd (.var 2))) (.var 0))
            (.var 0))))
      (subst (lift motive 2 1) (.succ (.var 1))) := by
    have hsubM : subst (lift motive 2 1) (.succ (.var 1)) =
        .pi (mkVec l (lift elem 2 0) (.succ (.var 1)))
          (.pi (mkFin (.succ (.var 2))) (lift elem 4 0)) := by
      have h1 : lift (lift elem 1 0) 2 1 = lift elem 3 0 :=
        lift_lift elem 1 2 0 1 (by omega) (by omega)
      have h1s : substAt (lift elem 3 0) (.succ (.var 1)) 0 = lift elem 2 0 :=
        substAt_lift_same elem _ 3 0 0 (by omega) (by omega)
      have h3 : lift (lift elem 3 0) 2 3 = lift elem 5 0 :=
        lift_lift elem 3 2 0 3 (by omega) (by omega)
      have h3s : substAt (lift elem 5 0) (.succ (.var 1)) 2 = lift elem 4 0 :=
        substAt_lift_same elem _ 5 2 0 (by omega) (by omega)
      have h2ne : (2 == 0) = false := rfl
      simp only [motive, lift, h2ne, Bool.false_eq_true, ↓reduceIte, lift_mkVec, lift_mkFin,
        show (1 : Nat) + 1 + 1 = 3 by omega, h1, h3]
      simp only [subst, substAt, substAt_mkVec, substAt_mkFin, h1s, h3s]
      rfl
    rw [hsubM]
    let ctx2 := (ctx.push .nat).push motive
    let vecS := mkVec l (lift elem 2 0) (.succ (.var 1))
    let ctx3 := ctx2.push vecS
    let finS := mkFin (.succ (.var 2))
    let ctx4 := ctx3.push finS
    have hwf2 : CtxWF env ctx2 := .cons hwf1 hm
    have hv1_2 : HasType env ctx2 (.var 1) .nat := by
      apply HasType.var hwf2
      rw [show ctx2 = (ctx.push .nat).push motive from rfl,
        ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl
    have he2 : HasType env ctx2 (lift elem 2 0) (.sort l) := by
      simpa [lift] using weaken_ext hClosed (.push motive (.push .nat .zero)) hwf2 he
    have hvecS : HasType env ctx2 vecS (.sort l) := hasType_mkVec hClosed hl he2 (.succ hv1_2)
    have hwf3 : CtxWF env ctx3 := .cons hwf2 hvecS
    have hv2_3 : HasType env ctx3 (.var 2) .nat := by
      apply HasType.var hwf3
      rw [show ctx3 = ((ctx.push .nat).push motive).push vecS from rfl,
        ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl
    have hfinS : HasType env ctx3 finS (.sort 0) := hasType_mkFin (.succ hv2_3)
    have hwf4 : CtxWF env ctx4 := .cons hwf3 hfinS
    have hv3_4 : HasType env ctx4 (.var 3) .nat := by
      apply HasType.var hwf4
      rw [show ctx4 = (((ctx.push .nat).push motive).push vecS).push finS from rfl,
        ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl
    have hv0_4 : HasType env ctx4 (.var 0) (.sum (.unit 0) (mkFin (.var 3))) := by
      have hv : HasType env ctx4 (.var 0) (mkFin (.succ (.var 3))) := by
        apply HasType.var hwf4
        rw [show ctx4 = ctx3.push finS from rfl, ctx_lookup_push_zero]
        simp only [finS, lift_mkFin, lift]; rfl
      have hwf4n : CtxWF env (ctx4.push .nat) := .cons hwf4 (.nat hwf4)
      have hmF : HasType env (ctx4.push .nat) (.sort 0) (.sort (0 + 1)) := .sort hwf4n (by decide)
      have hwf4ns : CtxWF env ((ctx4.push .nat).push (.sort 0)) := .cons hwf4n hmF
      have hv0F : HasType env ((ctx4.push .nat).push (.sort 0)) (.var 0) (.sort 0) :=
        .var hwf4ns (by rw [ctx_lookup_push_zero]; rfl)
      have hstF : HasType env ((ctx4.push .nat).push (.sort 0))
          (.sum (.unit 0) (.var 0)) (subst (lift (.sort 0) 2 1) (.succ (.var 1))) := by
        have hmax : max (0 : Level) 0 = 0 := rfl
        simpa [subst, substAt, lift, hmax] using HasType.sum (.unit hwf4ns (l := 0)) hv0F
      have heqFin : DefEq env ctx4 (.sort 0) (mkFin (.succ (.var 3))) (.sum (.unit 0) (mkFin (.var 3))) := by
        have h1 := DefEq.iotaNatSucc hmF (.empty hwf4) hstF hv3_4
        have hsub : subst2 (.sum (.unit 0) (.var 0)) (.var 3) (mkFin (.var 3)) =
            .sum (.unit 0) (mkFin (.var 3)) := by
          simp [subst2, subst, substAt, lift_zero]
        change DefEq env ctx4 (.sort 0)
          (.elimNat (.sort 0) (.empty 0) (.sum (.unit 0) (.var 0)) (.succ (.var 3)))
          (.sum (.unit 0) (mkFin (.var 3)))
        rw [← hsub]
        simpa [mkFin, subst, substAt] using h1
      exact .conv hv (.ofSort heqFin)
    have hwf4s : CtxWF env (ctx4.push (.sum (.unit 0) (mkFin (.var 3)))) :=
      .cons hwf4 (HasType.sum (.unit hwf4 (l := 0)) (hasType_mkFin hv3_4))
    have hm5 : HasType env (ctx4.push (.sum (.unit 0) (mkFin (.var 3)))) (lift elem 5 0) (.sort l) := by
      simpa [lift] using weaken_ext hClosed
        (.push _ (.push finS (.push vecS (.push motive (.push .nat .zero))))) hwf4s he
    have he4 : HasType env ctx4 (lift elem 4 0) (.sort l) := by
      simpa [lift] using weaken_ext hClosed (.push finS (.push vecS (.push motive (.push .nat .zero)))) hwf4 he
    have hvar2_pair : HasType env ctx4 (.var 1)
        (.sigma (lift elem 4 0) (lift (mkVec l (lift elem 4 0) (.var 3)) 1 0)) := by
      have hv : HasType env ctx4 (.var 1) (mkVec l (lift elem 4 0) (.succ (.var 3))) := by
        apply HasType.var hwf4
        rw [show ctx4 = (ctx2.push vecS).push finS from rfl,
          ctx_lookup_push_succ, ctx_lookup_push_zero]
        simp only [Option.map_some]
        congr 1
        rw [lift_lift _ 1 1 0 0 (by omega) (by omega)]
        simp only [vecS, lift_mkVec, lift_lift elem 2 2 0 0 (by omega) (by omega), lift]
        rfl
      have hwf4n : CtxWF env (ctx4.push .nat) := .cons hwf4 (.nat hwf4)
      have hmV : HasType env (ctx4.push .nat) (.sort l) (.sort (l + 1)) := .sort hwf4n hl
      have hwf4ns : CtxWF env ((ctx4.push .nat).push (.sort l)) := .cons hwf4n hmV
      have he4_2 : HasType env ((ctx4.push .nat).push (.sort l)) (lift (lift elem 4 0) 2 0) (.sort l) := by
        simpa [lift] using weaken_ext hClosed (.push (.sort l) (.push .nat .zero)) hwf4ns he4
      have hwf4nse : CtxWF env (((ctx4.push .nat).push (.sort l)).push (lift (lift elem 4 0) 2 0)) :=
        .cons hwf4ns he4_2
      have hv1V : HasType env (((ctx4.push .nat).push (.sort l)).push (lift (lift elem 4 0) 2 0))
          (.var 1) (.sort l) :=
        .var hwf4nse (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
      have hstV : HasType env ((ctx4.push .nat).push (.sort l))
          (.sigma (lift (lift elem 4 0) 2 0) (.var 1)) (subst (lift (.sort l) 2 1) (.succ (.var 1))) := by
        have hmax : max l l = l := by simp [max]
        simpa [subst, substAt, lift, hmax] using HasType.sigma he4_2 hv1V
      have heqVec : DefEq env ctx4 (.sort l)
          (mkVec l (lift elem 4 0) (.succ (.var 3)))
          (.sigma (lift elem 4 0) (lift (mkVec l (lift elem 4 0) (.var 3)) 1 0)) := by
        have h1 := DefEq.iotaNatSucc hmV (.unit hwf4) hstV hv3_4
        have hsub : subst2 (.sigma (lift (lift elem 4 0) 2 0) (.var 1)) (.var 3)
            (mkVec l (lift elem 4 0) (.var 3)) =
            .sigma (lift elem 4 0) (lift (mkVec l (lift elem 4 0) (.var 3)) 1 0) := by
          have hs1 : substAt (lift (lift elem 4 0) 2 0) (.var 3) 1 = lift (lift elem 4 0) 1 0 :=
            substAt_lift_same (lift elem 4 0) (.var 3) 2 1 0 (by omega) (by omega)
          have hs2 : substAt (lift (lift elem 4 0) 1 0) (mkVec l (lift elem 4 0) (.var 3)) 0 =
              lift elem 4 0 := substLift1_uncond (lift elem 4 0) _
          simp only [subst2, subst, substAt, hs1, hs2]
          rfl
        change DefEq env ctx4 (.sort l)
          (.elimNat (.sort l) (.unit l) (.sigma (lift (lift elem 4 0) 2 0) (.var 1)) (.succ (.var 3)))
          (.sigma (lift elem 4 0) (lift (mkVec l (lift elem 4 0) (.var 3)) 1 0))
        rw [← hsub]
        simpa [mkVec, subst, substAt] using h1
      exact .conv hv (.ofSort heqVec)
    have hcaseL : HasType env (ctx4.push (.unit 0)) (.fst (.var 2))
        (subst (lift (lift elem 5 0) 1 1) (.inl (lift (.unit 0) 1 0) (lift (mkFin (.var 3)) 1 0) (.var 0))) := by
      have hsub : subst (lift (lift elem 5 0) 1 1)
          (.inl (lift (.unit 0) 1 0) (lift (mkFin (.var 3)) 1 0) (.var 0)) = lift elem 5 0 := by
        rw [lift_lift elem 5 1 0 1 (by omega) (by omega)]
        exact substAt_lift_same elem _ 6 0 0 (by omega) (by omega)
      rw [hsub]
      have hwf4u : CtxWF env (ctx4.push (.unit 0)) := .cons hwf4 (.unit hwf4)
      have hp := weaken_ext hClosed (.push (.unit 0) .zero) hwf4u hvar2_pair
      have hty : lift (.sigma (lift elem 4 0) (lift (mkVec l (lift elem 4 0) (.var 3)) 1 0)) 1 0 =
          .sigma (lift elem 5 0) (lift (mkVec l (lift elem 5 0) (.var 4)) 1 0) := by
        have h1 := lift_lift elem 4 1 0 0 (by omega) (by omega)
        have h2 := lift_lift_comm (mkVec l (lift elem 4 0) (.var 3)) 1 1 0 0 (by omega)
        simp only [lift, h1] at h2 ⊢
        rw [h2, lift_mkVec, h1]
        rfl
      rw [hty] at hp
      exact .fst (by simpa [lift] using hp)
    have hcaseR : HasType env (ctx4.push (mkFin (.var 3)))
        (.app (.app (.var 3) (.snd (.var 2))) (.var 0))
        (subst (lift (lift elem 5 0) 1 1) (.inr (lift (.unit 0) 1 0) (lift (mkFin (.var 3)) 1 0) (.var 0))) := by
      have hsub : subst (lift (lift elem 5 0) 1 1)
          (.inr (lift (.unit 0) 1 0) (lift (mkFin (.var 3)) 1 0) (.var 0)) = lift elem 5 0 := by
        rw [lift_lift elem 5 1 0 1 (by omega) (by omega)]
        exact substAt_lift_same elem _ 6 0 0 (by omega) (by omega)
      rw [hsub]
      have hwf4f : CtxWF env (ctx4.push (mkFin (.var 3))) := .cons hwf4 (hasType_mkFin hv3_4)
      have hp := weaken_ext hClosed (.push (mkFin (.var 3)) .zero) hwf4f hvar2_pair
      have hty : lift (.sigma (lift elem 4 0) (lift (mkVec l (lift elem 4 0) (.var 3)) 1 0)) 1 0 =
          .sigma (lift elem 5 0) (lift (mkVec l (lift elem 5 0) (.var 4)) 1 0) := by
        have h1 := lift_lift elem 4 1 0 0 (by omega) (by omega)
        have h2 := lift_lift_comm (mkVec l (lift elem 4 0) (.var 3)) 1 1 0 0 (by omega)
        simp only [lift, h1] at h2 ⊢
        rw [h2, lift_mkVec, h1]
        rfl
      rw [hty] at hp
      have hsnd : HasType env (ctx4.push (mkFin (.var 3))) (.snd (.var 2))
          (mkVec l (lift elem 5 0) (.var 4)) := by
        have h := HasType.snd (by simpa [lift] using hp)
        rwa [substLift1_uncond] at h
      have hih : HasType env (ctx4.push (mkFin (.var 3))) (.var 3)
          (.pi (mkVec l (lift elem 5 0) (.var 4)) (.pi (mkFin (.var 5)) (lift elem 7 0))) := by
        apply HasType.var hwf4f
        rw [show ctx4.push (mkFin (.var 3)) = ((((ctx.push .nat).push motive).push vecS).push finS).push (mkFin (.var 3)) from rfl,
          ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]
        simp only [Option.map_some]
        congr 1
        rw [lift_lift motive 1 1 0 0 (by omega) (by omega),
            lift_lift motive 2 1 0 0 (by omega) (by omega),
            lift_lift motive 3 1 0 0 (by omega) (by omega)]
        have h4 : (3 : Nat) + 1 = 4 := rfl
        rw [h4]
        simp only [motive, lift, lift_mkVec, lift_mkFin,
          show (4 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          lift_lift elem 1 4 0 0 (by omega) (by omega),
          lift_lift elem 3 4 0 2 (by omega) (by omega)]
        rfl
      have happ1 : HasType env (ctx4.push (mkFin (.var 3))) (.app (.var 3) (.snd (.var 2)))
          (.pi (mkFin (.var 4)) (lift elem 6 0)) := by
        have h := HasType.app hih hsnd
        simp only [subst, substAt, substAt_mkFin,
          substAt_lift_same elem (.snd (.var 2)) 7 1 0 (by omega) (by omega)] at h
        exact h
      have hv0 : HasType env (ctx4.push (mkFin (.var 3))) (.var 0) (mkFin (.var 4)) := by
        apply HasType.var hwf4f
        rw [ctx_lookup_push_zero, lift_mkFin]; rfl
      have happ2 := HasType.app happ1 hv0
      have hsub6 : subst (lift elem 6 0) (.var 0) = lift elem 5 0 :=
        substAt_lift_same elem (.var 0) 6 0 0 (by omega) (by omega)
      rwa [hsub6] at happ2
    have hcase := HasType.case hv0_4 hm5 hcaseL hcaseR
    have hsub5 : subst (lift elem 5 0) (.var 0) = lift elem 4 0 :=
      substAt_lift_same elem (.var 0) 5 0 0 (by omega) (by omega)
    rw [hsub5] at hcase
    exact .lam hvecS (.lam hfinS hcase)
  have helim := HasType.elimNat hm hbase hstep hn
  have hsubLen : subst motive len = .pi (mkVec l elem len) (.pi (mkFin (lift len 1 0)) (lift elem 2 0)) := by
    simp only [motive, subst, substAt, substAt_mkVec, substAt_mkFin,
      show substAt (lift elem 1 0) len 0 = elem from substLift1_uncond elem len,
      show substAt (lift elem 3 0) len 2 = lift elem 2 0 from
        substAt_lift_same elem len 3 2 0 (by omega) (by omega),
      beq_self_eq_true, ↓reduceIte, lift_zero]
  rw [hsubLen] at helim
  have happ1 := HasType.app helim hcs
  have hsub1 : subst (.pi (mkFin (lift len 1 0)) (lift elem 2 0)) cs =
      .pi (mkFin len) (lift elem 1 0) := by
    simp only [subst, substAt, substAt_mkFin,
      show substAt (lift len 1 0) cs 0 = len from substLift1_uncond len cs,
      show substAt (lift elem 2 0) cs 1 = lift elem 1 0 from
        substAt_lift_same elem cs 2 1 0 (by omega) (by omega)]
  rw [hsub1] at happ1
  have happ2 := HasType.app happ1 hidx
  rwa [substLift1_uncond] at happ2

-- ---- Regularity of typed `DefEq` (needs ONLY `EnvClosed env`!) ----

private theorem substAt_lift1_meta (e v : Expr) : substAt (lift e 1 0) v 0 = e :=
  substLift1_uncond e v

/-- Regularity of typed term conversion: every `DefEq env ctx ty a b` has both
    `a : ty` and `b : ty` in `env; ctx` (under `EnvClosed env` alone). -/
theorem defEq_reg {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {ty a b : Expr}
    (h : DefEq env ctx ty a b) : HasType env ctx a ty ∧ HasType env ctx b ty :=
  match h with
  | .refl ha => ⟨ha, ha⟩
  | .symm h1 =>
    let ⟨ha, hb⟩ := defEq_reg hClosed h1
    ⟨hb, ha⟩
  | .trans h1 h2 =>
    let ⟨ha, _⟩ := defEq_reg hClosed h1
    let ⟨_, hc⟩ := defEq_reg hClosed h2
    ⟨ha, hc⟩
  | .conv h1 hc =>
    let ⟨ha, hb⟩ := defEq_reg hClosed h1
    ⟨.conv ha hc, .conv hb hc⟩
  | .delta hwf hget hbody hWT => by
    have ⟨hTyCl, hBCl⟩ := hClosed _ _ hget
    have hWk := weaken_ext hClosed (extCtx_empty ctx) hwf hWT
    rw [lift_noop _ ctx.size 0 (by rw [hBCl _ hbody]; omega),
        lift_noop _ ctx.size 0 (by rw [hTyCl]; omega)] at hWk
    exact ⟨.const hwf hget, hWk⟩
  | .betaApp hdom hbody harg =>
    ⟨.app (.lam hdom hbody) harg, subst_hasType hClosed hbody harg⟩
  | .betaFst haT hbT ha hb =>
    ⟨.fst (.pair haT hbT ha hb), ha⟩
  | .betaSnd haT hbT ha hb => by
    have hpair := HasType.pair haT hbT ha hb
    have hbf := DefEq.betaFst haT hbT ha hb
    have htyEq := substValCong_sort hClosed (.fst hpair) ha hbf hbT
    exact ⟨.conv (.snd hpair) (.ofSort htyEq), hb⟩
  | .natLitZero hwf => ⟨.natLit hwf, .zero hwf⟩
  | .natLitSucc _ hwf => by
    refine ⟨.natLit hwf, .succ ?_⟩
    split
    · exact .zero hwf
    · exact .natLit hwf
  | .iotaNatZero hm hb hst =>
    ⟨.elimNat hm hb hst (.zero (hasType_ctxWF hb)), hb⟩
  | .iotaNatLitZero hm hb hst => by
    have hwf := hasType_ctxWF hb
    have htyEq := substValCong_sort hClosed (.zero hwf) (.natLit hwf) (.symm (.natLitZero hwf)) hm
    exact ⟨.elimNat hm hb hst (.natLit hwf), .conv hb (.ofSort htyEq)⟩
  | @DefEq.iotaNatLitSucc _ ctx m b st lm n hn hm hb hst => by
    have hwf := hasType_ctxWF hb
    let k : Expr := if n == 1 then .zero else .natLit (n - 1)
    have hk : HasType env ctx k .nat := by
      dsimp only [k]; split
      · exact .zero hwf
      · exact .natLit hwf
    have hih : HasType env ctx (.elimNat m b st k) (subst m k) := .elimNat hm hb hst hk
    have hsub := subst2_hasType hClosed hst hk hih
    have htyEq : subst2 (subst (lift m 2 1) (.succ (.var 1))) k (.elimNat m b st k) =
        subst m (.succ k) := by
      simp only [subst2, subst]
      rw [substAt_substAt (lift m 2 1) (.succ (.var 1)) k 0 1 (Nat.zero_le 1),
          substAt_substAt (substAt (lift m 2 1) k 2) (substAt (.succ (.var 1)) k 1)
            (.elimNat m b st k) 0 0 (Nat.le_refl 0),
          substAt_lift_same m k 2 2 1 (by omega) (by omega),
          substAt_lift_same m (.elimNat m b st k) 1 1 1 (by omega) (by omega)]
      simp only [Nat.sub_self, lift_zero, substAt, beq_self_eq_true, ↓reduceIte, substAt_lift1_meta]
    rw [htyEq] at hsub
    have htyConv := substValCong_sort hClosed (.succ hk) (.natLit hwf) (.symm (.natLitSucc hn hwf)) hm
    exact ⟨.elimNat hm hb hst (.natLit hwf), .conv hsub (.ofSort htyConv)⟩
  | @DefEq.iotaNatSucc _ ctx m b st k lm hm hb hst hk => by
    have hih : HasType env ctx (.elimNat m b st k) (subst m k) := .elimNat hm hb hst hk
    have hsub := subst2_hasType hClosed hst hk hih
    have htyEq : subst2 (subst (lift m 2 1) (.succ (.var 1))) k (.elimNat m b st k) =
        subst m (.succ k) := by
      simp only [subst2, subst]
      rw [substAt_substAt (lift m 2 1) (.succ (.var 1)) k 0 1 (Nat.zero_le 1),
          substAt_substAt (substAt (lift m 2 1) k 2) (substAt (.succ (.var 1)) k 1)
            (.elimNat m b st k) 0 0 (Nat.le_refl 0),
          substAt_lift_same m k 2 2 1 (by omega) (by omega),
          substAt_lift_same m (.elimNat m b st k) 1 1 1 (by omega) (by omega)]
      simp only [Nat.sub_self, lift_zero, substAt, beq_self_eq_true, ↓reduceIte, substAt_lift1_meta]
    rw [htyEq] at hsub
    exact ⟨.elimNat hm hb hst (.succ hk), hsub⟩
  | @DefEq.iotaCaseInl _ ctx m cl cr lTy rTy aa l1 l2 lm hl hr ha hm hcl hcr => by
    have hsub := subst_hasType hClosed hcl ha
    have htyEq : subst (subst (lift m 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) aa =
        subst m (.inl lTy rTy aa) := by
      simp only [subst]
      rw [substAt_substAt (lift m 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0)) aa 0 0 (Nat.le_refl 0),
          substAt_lift_same m aa 1 1 1 (by omega) (by omega)]
      simp only [Nat.sub_self, lift_zero, substAt, beq_self_eq_true, ↓reduceIte, substAt_lift1_meta]
    rw [htyEq] at hsub
    exact ⟨.case (.inl hl hr ha) hm hcl hcr, hsub⟩
  | @DefEq.iotaCaseInr _ ctx m cl cr lTy rTy bb l1 l2 lm hl hr hb hm hcl hcr => by
    have hsub := subst_hasType hClosed hcr hb
    have htyEq : subst (subst (lift m 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) bb =
        subst m (.inr lTy rTy bb) := by
      simp only [subst]
      rw [substAt_substAt (lift m 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0)) bb 0 0 (Nat.le_refl 0),
          substAt_lift_same m bb 1 1 1 (by omega) (by omega)]
      simp only [Nat.sub_self, lift_zero, substAt, beq_self_eq_true, ↓reduceIte, substAt_lift1_meta]
    rw [htyEq] at hsub
    exact ⟨.case (.inr hl hr hb) hm hcl hcr, hsub⟩
  | .iotaJ haT ha hm hb =>
    ⟨.j (.refl haT ha) hm hb, hb⟩
  | .iotaUnsquashEmpty ha =>
    ⟨.unsquashEmpty (.mkSquash (.empty (hasType_ctxWF ha)) ha), ha⟩
  | @DefEq.iotaW _ ctx m st shape pos aa f l1 l2 lm hsh hp ha hf hm hst => by
    have hwf := hasType_ctxWF hsh
    let dom := subst pos aa
    have hdomWT : HasType env ctx dom (.sort l2) := subst_hasType hClosed hp ha
    let ctx1 := ctx.push dom
    have hwf1 : CtxWF env ctx1 := .cons hwf hdomWT
    have hExt1 : ExtCtx ctx 1 ctx1 := .push dom .zero
    have hApp : HasType env ctx1 (.app (lift f 1 0) (.var 0))
        (.w (lift shape 1 0) (lift pos 1 1)) := by
      have hf1 : HasType env ctx1 (lift f 1 0)
          (.pi (lift dom 1 0) (lift (.w shape pos) 2 0)) := by
        have h := weaken_ext hClosed hExt1 hwf1 hf
        have hty : lift (.pi dom (lift (.w shape pos) 1 0)) 1 0 =
            .pi (lift dom 1 0) (lift (.w shape pos) 2 0) := by
          change Expr.pi (lift dom 1 0) (lift (lift (.w shape pos) 1 0) 1 1) = _
          rw [lift_lift (.w shape pos) 1 1 0 1 (by omega) (by omega)]
        rwa [hty] at h
      have hv0 : HasType env ctx1 (.var 0) (lift dom 1 0) :=
        .var hwf1 (ctx_lookup_push_zero ctx dom)
      have ha1 := HasType.app hf1 hv0
      have hsub : subst (lift (.w shape pos) 2 0) (.var 0) = lift (.w shape pos) 1 0 :=
        substAt_lift_same (.w shape pos) (.var 0) 2 0 0 (by omega) (by omega)
      rwa [hsub] at ha1
    have hm1 : HasType env (ctx1.push (.w (lift shape 1 0) (lift pos 1 1)))
        (lift m 1 1) (.sort lm) := by
      simpa [lift] using weaken_ext_under1 hClosed hExt1 hwf1 hm
    have hst1 : HasType env
        (((ctx1.push (lift shape 1 0)).push
            (.pi (lift pos 1 1) (lift (.w (lift shape 1 0) (lift pos 1 1)) 2 0))).push
          (.pi (lift (lift pos 1 1) 1 0) (subst (lift (lift m 1 1) 3 1) (.app (.var 1) (.var 0)))))
        (lift st 1 3)
        (subst (lift (lift m 1 1) 3 1)
          (.sup (lift (lift shape 1 0) 3 0) (lift (lift pos 1 1) 3 1) (.var 2) (.var 1))) := by
      have hIns : InsertCtx env 1 3
          (((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
            (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))))
          (((ctx1.push (lift shape 1 0)).push
            (lift (.pi pos (lift (.w shape pos) 2 0)) 1 1)).push
            (lift (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))) 1 2)) :=
        .push _ (.push _ (.push _ (.zero hExt1 hwf1)))
      have hWk := weaken_hasType hClosed hst hIns
      have ⟨he1, he2, he3⟩ := lift_elimW_step_ctx (shape := shape) (pos := pos) (m := m) (k := 1) (c := 0)
      rw [he1, he2, he3] at hWk
      exact hWk
    have hihBody : HasType env ctx1
        (.elimW (lift m 1 1) (lift st 1 3) (.app (lift f 1 0) (.var 0)))
        (subst (lift m 1 1) (.app (lift f 1 0) (.var 0))) :=
      .elimW hApp hm1 hst1
    have hf0 : HasType env ctx f (subst (.pi pos (lift (.w shape pos) 2 0)) aa) := by
      have hty : subst (.pi pos (lift (.w shape pos) 2 0)) aa =
          .pi (subst pos aa) (lift (.w shape pos) 1 0) := by
        simp only [subst, substAt, substAt_lift_same (.w shape pos) aa 2 1 0 (by omega) (by omega)]
      rwa [hty]
    have hih0 : HasType env ctx
        (.lam dom (.elimW (lift m 1 1) (lift st 1 3) (.app (lift f 1 0) (.var 0))))
        (subst2 (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))) aa f) := by
      have hty : subst2 (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))) aa f =
          .pi (subst pos aa) (subst (lift m 1 1) (.app (lift f 1 0) (.var 0))) := by
        simp only [subst2, subst, substAt]
        rw [substAt_lift_ge pos aa 1 0 1 (by omega),
            show (1 : Nat) - 1 = 0 from rfl,
            substAt_lift1_meta,
            substAt_substAt (lift m 3 1) (.app (.var 1) (.var 0)) aa 0 2 (Nat.zero_le 2),
            substAt_lift_same m aa 3 3 1 (by omega) (by omega),
            substAt_substAt (lift m 2 1) (substAt (.app (.var 1) (.var 0)) aa 2) f 0 1 (Nat.zero_le 1),
            substAt_lift_same m f 2 2 1 (by omega) (by omega)]
        simp [substAt]
      rw [hty]
      exact .lam hdomWT hihBody
    have hSub := subst3_hasType hClosed hst ha hf0 hih0
    have hResTy : subst3
        (subst (lift m 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1)))
        aa f (.lam dom (.elimW (lift m 1 1) (lift st 1 3) (.app (lift f 1 0) (.var 0)))) =
        subst m (.sup shape pos aa f) := by
      let ih := Expr.lam dom (.elimW (lift m 1 1) (lift st 1 3) (.app (lift f 1 0) (.var 0)))
      change substAt (substAt (substAt
        (substAt (lift m 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1)) 0)
        aa 2) f 1) ih 0 = substAt m (.sup shape pos aa f) 0
      rw [substAt_substAt (lift m 3 1) _ aa 0 2 (Nat.zero_le 2),
          substAt_lift_same m aa 3 3 1 (by omega) (by omega),
          substAt_substAt (lift m 2 1) _ f 0 1 (Nat.zero_le 1),
          substAt_lift_same m f 2 2 1 (by omega) (by omega),
          substAt_substAt (lift m 1 1) _ ih 0 0 (Nat.le_refl 0),
          substAt_lift_same m ih 1 1 1 (by omega) (by omega)]
      simp only [Nat.sub_zero, Nat.sub_self, lift_zero]
      congr 1
      simp only [substAt,
        substAt_lift_same shape aa 3 2 0 (by omega) (by omega),
        substAt_lift_same shape f 2 1 0 (by omega) (by omega),
        substAt_lift_same pos aa 3 3 1 (by omega) (by omega),
        substAt_lift_same pos f 2 2 1 (by omega) (by omega),
        substAt_lift_same pos ih 1 1 1 (by omega) (by omega),
        show (2 : Nat) - 1 = 1 from rfl,
        show (1 == 2) = false from rfl, show ¬ (1 > 2) from by omega, Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte,
        substAt_lift_same aa f 2 1 0 (by omega) (by omega),
        Nat.sub_self, lift_zero, substAt_lift1_meta]
    rw [hResTy] at hSub
    exact ⟨.elimW (.sup hsh hp ha hf) hm hst, hSub⟩
  | @DefEq.iotaWf _ ctx l m st shape arity aa cs lm hl hsh har ha hcs hm hst => by
    have hwf := hasType_ctxWF hsh
    let wfTy := Expr.wf l shape arity
    let nA := subst arity aa
    have hnAWT : HasType env ctx nA .nat := subst_hasType hClosed har ha
    have hFinWT : HasType env ctx (mkFin nA) (.sort 0) := hasType_mkFin hnAWT
    let ctx1 := ctx.push (mkFin nA)
    have hwf1 : CtxWF env ctx1 := .cons hwf hFinWT
    have hExt1 : ExtCtx ctx 1 ctx1 := .push (mkFin nA) .zero
    let child := mkNth l (lift wfTy 1 0) (lift nA 1 0) (lift cs 1 0) (.var 0)
    have hChild : HasType env ctx1 child (.wf l (lift shape 1 0) (lift arity 1 1)) := by
      have hwf1Ty : HasType env ctx1 (lift wfTy 1 0) (.sort l) :=
        weaken_ext hClosed hExt1 hwf1 (.wf hl hsh har)
      have hnA1 : HasType env ctx1 (lift nA 1 0) .nat :=
        weaken_ext hClosed hExt1 hwf1 hnAWT
      have hcs1 : HasType env ctx1 (lift cs 1 0) (mkVec l (lift wfTy 1 0) (lift nA 1 0)) := by
        simpa [lift_mkVec] using weaken_ext hClosed hExt1 hwf1 hcs
      have hv0 : HasType env ctx1 (.var 0) (mkFin (lift nA 1 0)) := by
        have hv : HasType env ctx1 (.var 0) (lift (mkFin nA) 1 0) :=
          .var hwf1 (ctx_lookup_push_zero ctx (mkFin nA))
        rwa [lift_mkFin] at hv
      exact hasType_mkNth hClosed hl hwf1Ty hnA1 hcs1 hv0
    have hm1 : HasType env (ctx1.push (.wf l (lift shape 1 0) (lift arity 1 1)))
        (lift m 1 1) (.sort lm) := by
      simpa [lift] using weaken_ext_under1 hClosed hExt1 hwf1 hm
    have hst1 : HasType env
        (((ctx1.push (lift shape 1 0)).push
            (mkVec l (lift (.wf l (lift shape 1 0) (lift arity 1 1)) 1 0) (lift arity 1 1))).push
          (.pi (mkFin (lift (lift arity 1 1) 1 0))
            (subst (lift (lift m 1 1) 3 1)
              (mkNth l (lift (.wf l (lift shape 1 0) (lift arity 1 1)) 3 0)
                (lift (lift arity 1 1) 2 0) (.var 1) (.var 0)))))
        (lift st 1 3)
        (subst (lift (lift m 1 1) 3 1)
          (.supf l (lift (lift shape 1 0) 3 0) (lift (lift arity 1 1) 3 1) (.var 2) (.var 1))) := by
      have hIns : InsertCtx env 1 3
          (((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
            (.pi (mkFin (lift arity 1 0))
              (subst (lift m 3 1)
                (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))))
          (((ctx1.push (lift shape 1 0)).push
            (lift (mkVec l (lift (.wf l shape arity) 1 0) arity) 1 1)).push
            (lift (.pi (mkFin (lift arity 1 0))
              (subst (lift m 3 1)
                (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))) 1 2)) :=
        .push _ (.push _ (.push _ (.zero hExt1 hwf1)))
      have hWk := weaken_hasType hClosed hst hIns
      have ⟨he1, he2, he3⟩ := lift_elimWf_step_ctx (l := l) (shape := shape) (arity := arity) (m := m) (k := 1) (c := 0)
      rw [he1, he2, he3] at hWk
      exact hWk
    have hihBody : HasType env ctx1
        (.elimWf (lift m 1 1) (lift st 1 3) child)
        (subst (lift m 1 1) child) :=
      .elimWf hChild hm1 hst1
    let ih := Expr.lam (mkFin nA) (.elimWf (lift m 1 1) (lift st 1 3) child)
    have hcs0 : HasType env ctx cs (subst (mkVec l (lift (.wf l shape arity) 1 0) arity) aa) := by
      have hty : subst (mkVec l (lift (.wf l shape arity) 1 0) arity) aa =
          mkVec l (.wf l shape arity) (subst arity aa) := by
        simp only [subst, substAt_mkVec, substAt_lift1_meta]
      rwa [hty]
    have hih0 : HasType env ctx ih
        (subst2 (.pi (mkFin (lift arity 1 0))
          (subst (lift m 3 1)
            (mkNth l (lift wfTy 3 0) (lift arity 2 0) (.var 1) (.var 0)))) aa cs) := by
      have hty : subst2 (.pi (mkFin (lift arity 1 0))
          (subst (lift m 3 1)
            (mkNth l (lift wfTy 3 0) (lift arity 2 0) (.var 1) (.var 0)))) aa cs =
          .pi (mkFin nA) (subst (lift m 1 1) child) := by
        simp only [subst2, subst, substAt, substAt_mkFin]
        rw [substAt_lift_ge arity aa 1 0 1 (by omega),
            show (1 : Nat) - 1 = 0 from rfl,
            substAt_lift1_meta,
            substAt_substAt (lift m 3 1) _ aa 0 2 (Nat.zero_le 2),
            substAt_lift_same m aa 3 3 1 (by omega) (by omega),
            substAt_substAt (lift m 2 1) _ cs 0 1 (Nat.zero_le 1),
            substAt_lift_same m cs 2 2 1 (by omega) (by omega)]
        congr 1
        simp only [Nat.sub_zero, show (2 : Nat) - 1 = 1 from rfl]
        congr 1
        simp only [child, substAt_mkNth,
          substAt_lift_same wfTy aa 3 2 0 (by omega) (by omega),
          substAt_lift_same wfTy cs 2 1 0 (by omega) (by omega),
          substAt_lift_ge arity aa 2 0 2 (by omega),
          Nat.sub_self,
          substAt_lift_same (substAt arity aa 0) cs 2 1 0 (by omega) (by omega),
          substAt]
        rfl
      rw [hty]
      exact .lam hFinWT hihBody
    have hSub := subst3_hasType hClosed hst ha hcs0 hih0
    have hResTy : subst3
        (subst (lift m 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1)))
        aa cs ih = subst m (.supf l shape arity aa cs) := by
      change substAt (substAt (substAt
        (substAt (lift m 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1)) 0)
        aa 2) cs 1) ih 0 = substAt m (.supf l shape arity aa cs) 0
      rw [substAt_substAt (lift m 3 1) _ aa 0 2 (Nat.zero_le 2),
          substAt_lift_same m aa 3 3 1 (by omega) (by omega),
          substAt_substAt (lift m 2 1) _ cs 0 1 (Nat.zero_le 1),
          substAt_lift_same m cs 2 2 1 (by omega) (by omega),
          substAt_substAt (lift m 1 1) _ ih 0 0 (Nat.le_refl 0),
          substAt_lift_same m ih 1 1 1 (by omega) (by omega)]
      simp only [Nat.sub_zero, Nat.sub_self, lift_zero]
      congr 1
      simp only [substAt,
        substAt_lift_same shape aa 3 2 0 (by omega) (by omega),
        substAt_lift_same shape cs 2 1 0 (by omega) (by omega),
        substAt_lift_same arity aa 3 3 1 (by omega) (by omega),
        substAt_lift_same arity cs 2 2 1 (by omega) (by omega),
        substAt_lift_same arity ih 1 1 1 (by omega) (by omega),
        show (2 : Nat) - 1 = 1 from rfl,
        show (1 == 2) = false from rfl, show ¬ (1 > 2) from by omega, Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte,
        substAt_lift_same aa cs 2 1 0 (by omega) (by omega),
        Nat.sub_self, lift_zero, substAt_lift1_meta]
    rw [hResTy] at hSub
    exact ⟨.elimWf (.supf hl hsh har ha hcs) hm hst, hSub⟩
  | .unitEta ha hb => ⟨ha, hb⟩
  | .sEqIrr ha hb => ⟨ha, hb⟩
  | .sEmptyIrr ha hb => ⟨ha, hb⟩
  | .squashIrr ha hb => ⟨ha, hb⟩
  | .piEta _ hf hg _ => ⟨hf, hg⟩
  | .sigmaEta _ _ hp hq _ _ => ⟨hp, hq⟩
  | .congPi h1 h2 h3 =>
    let ⟨hd1, hd2⟩ := defEq_reg hClosed h1
    let ⟨hc1, _⟩ := defEq_reg hClosed h2
    ⟨.pi hd1 hc1, .pi hd2 h3⟩
  | .congSigma h1 h2 h3 =>
    let ⟨hd1, hd2⟩ := defEq_reg hClosed h1
    let ⟨hc1, _⟩ := defEq_reg hClosed h2
    ⟨.sigma hd1 hc1, .sigma hd2 h3⟩
  | .congW h1 h2 h3 =>
    let ⟨hd1, hd2⟩ := defEq_reg hClosed h1
    let ⟨hc1, _⟩ := defEq_reg hClosed h2
    ⟨.w hd1 hc1, .w hd2 h3⟩
  | .congSum h1 h2 =>
    let ⟨ha1, ha2⟩ := defEq_reg hClosed h1
    let ⟨hb1, hb2⟩ := defEq_reg hClosed h2
    ⟨.sum ha1 hb1, .sum ha2 hb2⟩
  | .congId h1 h2 h3 =>
    let ⟨ht1, ht2⟩ := defEq_reg hClosed h1
    let ⟨hl1, hl2⟩ := defEq_reg hClosed h2
    let ⟨hr1, hr2⟩ := defEq_reg hClosed h3
    ⟨.id ht1 hl1 hr1, .id ht2 (.conv hl2 (.ofSort h1)) (.conv hr2 (.ofSort h1))⟩
  | .congSEq h1 h2 h3 =>
    let ⟨ht1, ht2⟩ := defEq_reg hClosed h1
    let ⟨hl1, hl2⟩ := defEq_reg hClosed h2
    let ⟨hr1, hr2⟩ := defEq_reg hClosed h3
    ⟨.sEq ht1 hl1 hr1, .sEq ht2 (.conv hl2 (.ofSort h1)) (.conv hr2 (.ofSort h1))⟩
  | .congSquash h1 =>
    let ⟨ht1, ht2⟩ := defEq_reg hClosed h1
    ⟨.squash ht1, .squash ht2⟩
  | .congWf hl h1 h2 h3 =>
    let ⟨hs1, hs2⟩ := defEq_reg hClosed h1
    let ⟨hn1, _⟩ := defEq_reg hClosed h2
    ⟨.wf hl hs1 hn1, .wf hl hs2 h3⟩
  | .congApp h1 h2 h3 =>
    let ⟨hf1, hf2⟩ := defEq_reg hClosed h1
    let ⟨ha1, ha2⟩ := defEq_reg hClosed h2
    ⟨.app hf1 ha1, .conv (.app hf2 ha2) h3⟩
  | .congFst h1 =>
    let ⟨hp1, hp2⟩ := defEq_reg hClosed h1
    ⟨.fst hp1, .fst hp2⟩
  | .congSnd h1 h2 =>
    let ⟨hp1, hp2⟩ := defEq_reg hClosed h1
    ⟨.snd hp1, .conv (.snd hp2) h2⟩
  | .congSucc h1 =>
    let ⟨hn1, hn2⟩ := defEq_reg hClosed h1
    ⟨.succ hn1, .succ hn2⟩
  | .congInl _ h2 h3 => ⟨h2, h3⟩
  | .congInr _ h2 h3 => ⟨h2, h3⟩
  | .congRefl _ h2 h3 => ⟨h2, h3⟩
  | .congSup _ _ h3 h4 => ⟨h3, h4⟩
  | .congSupf _ _ h3 h4 => ⟨h3, h4⟩
  | .congElimEmpty h1 h2 h3 =>
    let ⟨hs1, hs2⟩ := defEq_reg hClosed h1
    let ⟨hm1, hm2⟩ := defEq_reg hClosed h2
    ⟨.elimEmpty hs1 hm1, .conv (.elimEmpty hs2 hm2) h3⟩
  | .congElimSEmpty h1 h2 h3 h4 =>
    let ⟨hm1, hm2⟩ := defEq_reg hClosed h3
    ⟨.elimSEmpty h1 hm1, .conv (.elimSEmpty h2 hm2) h4⟩
  | .congUnsquashEmpty h1 h2 => ⟨.unsquashEmpty h1, .unsquashEmpty h2⟩
  | .congCase _ _ h3 h4 h5 h6 h7 =>
    let ⟨hs1, _⟩ := defEq_reg hClosed h3
    let ⟨hm1, _⟩ := defEq_reg hClosed h4
    let ⟨hcl1, _⟩ := defEq_reg hClosed h5
    let ⟨hcr1, _⟩ := defEq_reg hClosed h6
    ⟨.case hs1 hm1 hcl1 hcr1, h7⟩
  | .congElimNat h1 h2 h3 h4 h5 =>
    let ⟨hs1, _⟩ := defEq_reg hClosed h1
    let ⟨hm1, _⟩ := defEq_reg hClosed h2
    let ⟨hb1, _⟩ := defEq_reg hClosed h3
    let ⟨hst1, _⟩ := defEq_reg hClosed h4
    ⟨.elimNat hm1 hb1 hst1 hs1, h5⟩
  | .congJ _ _ h3 h4 h5 h6 =>
    let ⟨heq1, _⟩ := defEq_reg hClosed h3
    let ⟨hm1, _⟩ := defEq_reg hClosed h4
    let ⟨hc1, _⟩ := defEq_reg hClosed h5
    ⟨.j heq1 hm1 hc1, h6⟩
  | .congElimW _ _ h3 h4 h5 h6 =>
    let ⟨hs1, _⟩ := defEq_reg hClosed h3
    let ⟨hm1, _⟩ := defEq_reg hClosed h4
    let ⟨hst1, _⟩ := defEq_reg hClosed h5
    ⟨.elimW hs1 hm1 hst1, h6⟩
  | .congElimWf _ _ _ h3 h4 h5 h6 =>
    let ⟨hs1, _⟩ := defEq_reg hClosed h3
    let ⟨hm1, _⟩ := defEq_reg hClosed h4
    let ⟨hst1, _⟩ := defEq_reg hClosed h5
    ⟨.elimWf hs1 hm1 hst1, h6⟩

/-- Every type in `DefEqTy` is either small (`HasType A (.sort l)`), top sort, or a `Pi`. -/
theorem defEqTy_isSmall_or_top {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {A B : Expr}
    (h : DefEqTy env ctx A B) :
    ((∃ l, HasType env ctx A (.sort l)) ∨ A = .sort (UInt64.size.toUInt64 - 1) ∨ ∃ d c, A = .pi d c) ∧
    ((∃ l, HasType env ctx B (.sort l)) ∨ B = .sort (UInt64.size.toUInt64 - 1) ∨ ∃ d c, B = .pi d c) :=
  match h with
  | .ofSort h1 =>
    let ⟨ha, hb⟩ := defEq_reg hClosed h1
    ⟨Or.inl ⟨_, ha⟩, Or.inl ⟨_, hb⟩⟩
  | .topSort _ =>
    ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
  | .topPi _ _ _ =>
    ⟨Or.inr (Or.inr ⟨_, _, rfl⟩), Or.inr (Or.inr ⟨_, _, rfl⟩)⟩
  | .symm h1 =>
    let ⟨ha, hb⟩ := defEqTy_isSmall_or_top hClosed h1
    ⟨hb, ha⟩
  | .trans h1 h2 =>
    let ⟨ha, _⟩ := defEqTy_isSmall_or_top hClosed h1
    let ⟨_, hc⟩ := defEqTy_isSmall_or_top hClosed h2
    ⟨ha, hc⟩

/-- Value-varying substitution congruence for `DefEqTy` at arbitrary depth `k`. -/
theorem substAtValCong_defEqTy {env : Env} (hClosed : EnvClosed env)
    {base : Ctx} {a v1 v2 : Expr}
    (hv : DefEq env base a v1 v2)
    {k : Nat} {ctx ctx1 ctx2 : Ctx}
    (hSub1 : SubstCtx base v1 a k ctx ctx1)
    (hSub2 : SubstCtx base v2 a k ctx ctx2)
    {T1 T2 : Expr}
    (hT : DefEqTy env ctx T1 T2) :
    DefEqTy env ctx1 (substAt T1 v1 k) (substAt T1 v2 k) ∧
    DefEqTy env ctx1 (substAt T2 v1 k) (substAt T2 v2 k) :=
  match hT with
  | @DefEqTy.ofSort _ ctx l A B h1 => by
    have ⟨hv1, hv2⟩ := defEq_reg hClosed hv
    have ⟨hA, hB⟩ := defEq_reg hClosed h1
    have hwf1 : CtxWF env ctx1 := substAt_ctxWF hClosed hv1 (hasType_ctxWF hA) hSub1
    have eqA : DefEq env ctx1 (.sort l) (substAt A v1 k) (substAt A v2 k) := by
      simpa [substAt] using substAtValCong_gen hClosed hv1 hv2 hv hSub1 hSub2 hA (isType_sort hwf1 l)
    have eqB : DefEq env ctx1 (.sort l) (substAt B v1 k) (substAt B v2 k) := by
      simpa [substAt] using substAtValCong_gen hClosed hv1 hv2 hv hSub1 hSub2 hB (isType_sort hwf1 l)
    exact ⟨.ofSort eqA, .ofSort eqB⟩
  | .topSort hwf => by
    have ⟨hv1, _⟩ := defEq_reg hClosed hv
    have hwf1 : CtxWF env ctx1 := substAt_ctxWF hClosed hv1 hwf hSub1
    simp only [substAt]
    exact ⟨.topSort hwf1, .topSort hwf1⟩
  | @DefEqTy.topPi _ ctx l1 d1 d2 c1 c2 hd hc hc2 => by
    have ⟨hv1, hv2⟩ := defEq_reg hClosed hv
    have ⟨hd1, hd2⟩ := defEq_reg hClosed hd
    have hwf0 := hasType_ctxWF hd1
    have hwf1 : CtxWF env ctx1 := substAt_ctxWF hClosed hv1 hwf0 hSub1
    have ⟨hCtx12, _, _⟩ := ctxWF_subst_pair hClosed hv1 hv2 hv hSub1 hSub2 hwf0
    have hd1Eq : DefEq env ctx1 (.sort l1) (substAt d1 v1 k) (substAt d1 v2 k) := by
      simpa [substAt] using substAtValCong_gen hClosed hv1 hv2 hv hSub1 hSub2 hd1 (isType_sort hwf1 l1)
    have hd2Eq : DefEq env ctx1 (.sort l1) (substAt d2 v1 k) (substAt d2 v2 k) := by
      simpa [substAt] using substAtValCong_gen hClosed hv1 hv2 hv hSub1 hSub2 hd2 (isType_sort hwf1 l1)
    have hc1Eq := (substAtValCong_defEqTy hClosed hv (.push d1 hSub1) (.push d1 hSub2) hc).1
    have hc2Eq := (substAtValCong_defEqTy hClosed hv (.push d2 hSub1) (.push d2 hSub2) hc2).1
    have hc1v2 : DefEqTy env (ctx1.push (substAt d1 v2 k))
        (substAt c1 v2 (k + 1)) (substAt c1 v2 (k + 1)) :=
      ctxConv_defEqTy hClosed (.pushSame _ hCtx12)
        (substAt_defEqTy hClosed hv2 hc.isType_left (.push d1 hSub2))
    have hc2v2 : DefEqTy env (ctx1.push (substAt d2 v2 k))
        (substAt c2 v2 (k + 1)) (substAt c2 v2 (k + 1)) :=
      ctxConv_defEqTy hClosed (.pushSame _ hCtx12)
        (substAt_defEqTy hClosed hv2 hc2 (.push d2 hSub2))
    simp only [substAt]
    exact ⟨.topPi hd1Eq hc1Eq hc1v2, .topPi hd2Eq hc2Eq hc2v2⟩
  | .symm h1 =>
    let ⟨r1, r2⟩ := substAtValCong_defEqTy hClosed hv hSub1 hSub2 h1
    ⟨r2, r1⟩
  | .trans h1 h2 =>
    ⟨(substAtValCong_defEqTy hClosed hv hSub1 hSub2 h1).1,
     (substAtValCong_defEqTy hClosed hv hSub1 hSub2 h2).2⟩

/-- Value-varying substitution congruence for `IsType` at depth 0 (needs ONLY `EnvClosed env`). -/
theorem substValCongTy {env : Env} (hClosed : EnvClosed env)
    {ctx : Ctx} {a T v1 v2 : Expr}
    (hT : IsType env (ctx.push a) T)
    (hv : DefEq env ctx a v1 v2) :
    DefEqTy env ctx (subst T v1) (subst T v2) :=
  (substAtValCong_defEqTy hClosed hv .zero .zero hT).1

/-- Simultaneous body-and-value substitution congruence for `DefEqTy`. -/
theorem substCongTy {env : Env} (hClosed : EnvClosed env)
    {ctx : Ctx} {a T1 T2 v1 v2 : Expr}
    (hT : DefEqTy env (ctx.push a) T1 T2)
    (hv : DefEq env ctx a v1 v2) :
    DefEqTy env ctx (subst T1 v1) (subst T2 v2) :=
  let ⟨hv1, _⟩ := defEq_reg hClosed hv
  .trans (subst_defEqTy hClosed hT hv1) (substValCongTy hClosed hT.isType_right hv)

/-- Two-variable value-varying substitution congruence for `IsType`. -/
theorem subst2ValCongTy {env : Env} (hClosed : EnvClosed env)
    {ctx : Ctx} {a b T u1 u2 v1 v2 : Expr}
    (hT : IsType env ((ctx.push a).push b) T)
    (hu : DefEq env ctx a u1 u2)
    (hv : DefEq env ctx (subst b u1) v1 v2) :
    DefEqTy env ctx (subst2 T u1 v1) (subst2 T u2 v2) := by
  have ⟨hu1, _⟩ := defEq_reg hClosed hu
  have ⟨_, hv2⟩ := defEq_reg hClosed hv
  have hT_u1 : IsType env (ctx.push (subst b u1)) (substAt T u1 1) :=
    substAt_defEqTy hClosed hu1 hT (.push b .zero)
  have h1 : DefEqTy env ctx (subst2 T u1 v1) (subst2 T u1 v2) :=
    substValCongTy hClosed hT_u1 hv
  have h2_open : DefEqTy env (ctx.push (subst b u1)) (substAt T u1 1) (substAt T u2 1) :=
    (substAtValCong_defEqTy hClosed hu (.push b .zero) (.push b .zero) hT).1
  have h2 : DefEqTy env ctx (subst2 T u1 v2) (subst2 T u2 v2) :=
    subst_defEqTy hClosed h2_open hv2
  exact .trans h1 h2

/-- Simultaneous two-variable substitution congruence for `DefEqTy`. -/
theorem subst2CongTy {env : Env} (hClosed : EnvClosed env)
    {ctx : Ctx} {a b T1 T2 u1 u2 v1 v2 : Expr}
    (hT : DefEqTy env ((ctx.push a).push b) T1 T2)
    (hu : DefEq env ctx a u1 u2)
    (hv : DefEq env ctx (subst b u1) v1 v2) :
    DefEqTy env ctx (subst2 T1 u1 v1) (subst2 T2 u2 v2) :=
  let ⟨hu1, _⟩ := defEq_reg hClosed hu
  let ⟨hv1, _⟩ := defEq_reg hClosed hv
  .trans (subst2_defEqTy hClosed hT hu1 hv1) (subst2ValCongTy hClosed hT.isType_right hu hv)

/-- Full value-varying substitution congruence for typed terms (needs ONLY `EnvClosed env`!). -/
theorem substValCong {env : Env} (hClosed : EnvClosed env)
    {ctx : Ctx} {a e ty v1 v2 : Expr}
    (he : HasType env (ctx.push a) e ty)
    (hty : IsType env (ctx.push a) ty)
    (hv : DefEq env ctx a v1 v2) :
    DefEq env ctx (subst ty v1) (subst e v1) (subst e v2) :=
  let ⟨hv1, hv2⟩ := defEq_reg hClosed hv
  substAtValCong_gen hClosed hv1 hv2 hv .zero .zero he (.symm (substValCongTy hClosed hty hv))

/-- Simultaneous body-and-value substitution congruence for typed terms. -/
theorem substCong {env : Env} (hClosed : EnvClosed env)
    {ctx : Ctx} {a ty e1 e2 v1 v2 : Expr}
    (he : DefEq env (ctx.push a) ty e1 e2)
    (hty : IsType env (ctx.push a) ty)
    (hv : DefEq env ctx a v1 v2) :
    DefEq env ctx (subst ty v1) (subst e1 v1) (subst e2 v2) :=
  let ⟨hv1, _⟩ := defEq_reg hClosed hv
  let ⟨_, he2⟩ := defEq_reg hClosed he
  .trans (subst_defEq hClosed he hv1) (substValCong hClosed he2 hty hv)

end CoreKernel.Spec
