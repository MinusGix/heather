import CoreKernel.Expr
import CoreKernel.Subst
import CoreKernel.Reduce
import CoreKernel.Check
import CoreKernel.Spec.Reduction
import CoreKernel.Spec.Declarative
import CoreKernel.Spec.DeBruijn

/-!
Mechanized structural metatheory for declarative `K0` (`HasType` & `DefEq`):

1. **Free-variable scoping** (`hasType_looseBvars`): every term well-typed in
   `ctx` has `looseBvars e ≤ ctx.size` (unconditional).
2. **Generalized weakening & lift-congruence** (`weaken_hasType`, `weaken_defEq`,
   with corollaries `weaken_ext`, `weaken_ext_under1`, `liftCong_ext`,
   `liftCong_ext_under1`) under `EnvClosed env`.
3. **Context conversion** (`ctxConv_hasType`, `ctxConv_defEq`) under
   `EnvClosed env`.
4. **Generalized substitution typing & body-congruence** (`substAt_hasType`,
   `substAt_defEq`, with corollaries `subst_hasType`, `subst2_hasType`,
   `subst_defEq`, `subst2_defEq`) under `EnvClosed env`.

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

/-- `InsertCtx k c ctx ctx'` means `ctx'` inserts `k` binders at cutoff `c`
    below the top of `ctx`, lifting the `c` binders above the insertion point. -/
inductive InsertCtx (k : Nat) : Nat → Ctx → Ctx → Prop where
  | zero {ctx ctx' : Ctx} : ExtCtx ctx k ctx' → InsertCtx k 0 ctx ctx'
  | push {c : Nat} {ctx ctx' : Ctx} (dom : Expr) :
      InsertCtx k c ctx ctx' →
      InsertCtx k (c + 1) (ctx.push dom) (ctx'.push (lift dom k c))

/-- Pointwise definitional equality of typing contexts. -/
inductive CtxDefEq (env : Env) : Ctx → Ctx → Prop where
  | refl (ctx : Ctx) : CtxDefEq env ctx ctx
  | push {ctx1 ctx2 : Ctx} {a1 a2 : Expr} :
      CtxDefEq env ctx1 ctx2 → DefEq env ctx1 a1 a2 →
      CtxDefEq env (ctx1.push a1) (ctx2.push a2)

/-- `SubstCtx base val a d ctx ctx'` means `ctx` has a binder of type `a` at
    depth `d` above `base`, and `ctx'` removes it and substitutes `val` into the
    `d` binders above it. -/
inductive SubstCtx (base : Ctx) (val a : Expr) : Nat → Ctx → Ctx → Prop where
  | zero : SubstCtx base val a 0 (base.push a) base
  | push {d : Nat} {ctx ctx' : Ctx} (dom : Expr) :
      SubstCtx base val a d ctx ctx' →
      SubstCtx base val a (d + 1) (ctx.push dom) (ctx'.push (substAt dom val d))

-- ---- Context lookup lemmas ----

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

theorem InsertCtx.zero_eq {c : Nat} {ctx ctx' : Ctx} (h : InsertCtx 0 c ctx ctx') :
    ctx' = ctx := by
  induction h with
  | zero hExt => cases hExt; rfl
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

theorem InsertCtx.lookup {k c : Nat} {ctx ctx' : Ctx} {i : Nat} {ty : Expr}
    (hIns : InsertCtx k c ctx ctx') (hLk : ctx.lookup i = some ty) :
    ctx'.lookup (if i ≥ c then i + k else i) = some (lift ty k c) := by
  induction hIns generalizing i ty with
  | zero hExt =>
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
  | .var hLk => by
    simp only [Ctx.lookup] at hLk
    split at hLk
    · simp only [looseBvars]; omega
    · cases hLk
  | .const _ | .sort _ | .unit | .triv | .empty | .nat | .zero | .natLit | .sEmpty => by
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
-- Section 3: Generalized weakening (`weaken_hasType` & `weaken_defEq`)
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

mutual

private theorem weaken_hasType_ne {env : Env} (hClosed : EnvClosed env)
    {k c : Nat} (hnk : (k == 0) = false) {ctx ctx' : Ctx} {e ty : Expr}
    (h : HasType env ctx e ty) (hIns : InsertCtx k c ctx ctx') :
    HasType env ctx' (lift e k c) (lift ty k c) :=
  match h with
  | @HasType.var _ _ i ty hLk => by
    rw [lift_var]
    have hlk' := hIns.lookup hLk
    by_cases hi : i ≥ c <;> simp only [hi, ↓reduceIte] at hlk' ⊢ <;> exact .var hlk'
  | @HasType.const _ _ id d hGet => by
    have hcl : looseBvars d.ty = 0 := (hClosed id d hGet).1
    rw [lift_noop d.ty k c (by omega)]
    simpa [lift, hnk] using HasType.const hGet
  | .sort hl => by simpa [lift, hnk] using HasType.sort hl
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
  | .unit => by simpa [lift, hnk] using HasType.unit
  | .triv => by simpa [lift, hnk] using HasType.triv
  | .empty => by simpa [lift, hnk] using HasType.empty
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
  | .nat => by simpa [lift, hnk] using HasType.nat
  | .zero => by simpa [lift, hnk] using HasType.zero
  | .natLit => by simpa [lift, hnk] using HasType.natLit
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
  | .sEmpty => by simpa [lift, hnk] using HasType.sEmpty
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
    .conv (weaken_hasType_ne hClosed hnk h1 hIns) (weaken_defEq_ne hClosed hnk h2 hIns)

private theorem weaken_defEq_ne {env : Env} (hClosed : EnvClosed env)
    {k c : Nat} (hnk : (k == 0) = false) {ctx ctx' : Ctx} {a b : Expr}
    (h : DefEq env ctx a b) (hIns : InsertCtx k c ctx ctx') :
    DefEq env ctx' (lift a k c) (lift b k c) :=
  match h with
  | .refl _ => .refl _
  | .symm h1 => .symm (weaken_defEq_ne hClosed hnk h1 hIns)
  | .trans h1 h2 => .trans (weaken_defEq_ne hClosed hnk h1 hIns) (weaken_defEq_ne hClosed hnk h2 hIns)
  | .step hs => .step (lift_step hClosed hs k c)
  | .natLitZero => by simpa [lift, hnk] using DefEq.natLitZero
  | @DefEq.natLitSucc _ _ n hn => by
    have hif : lift (if n == 1 then .zero else .natLit (n - 1)) k c =
        (if n == 1 then .zero else .natLit (n - 1)) := by split <;> simp [lift]
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte]
    rw [hif]
    exact DefEq.natLitSucc hn
  | .unitEta h1 h2 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2'
    exact .unitEta h1' h2'
  | .sEqIrr h1 h2 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2'
    exact .sEqIrr h1' h2'
  | .sEmptyIrr h1 h2 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2'
    exact .sEmptyIrr h1' h2'
  | .squashIrr h1 h2 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2'
    exact .squashIrr h1' h2'
  | @DefEq.piEta _ _ f g dom cod h1 h2 h3 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_defEq_ne hClosed hnk h3 (.push _ hIns)
    have hfl := lift_lift_comm f 1 k 0 c (Nat.zero_le c)
    have hgl := lift_lift_comm g 1 k 0 c (Nat.zero_le c)
    have hv0 : ¬ (0 ≥ c + 1) := by omega
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, hfl, hgl, hv0] at h1' h2' h3'
    exact .piEta h1' h2' h3'
  | .sigmaEta h1 h2 h3 h4 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_defEq_ne hClosed hnk h3 hIns
    have h4' := weaken_defEq_ne hClosed hnk h4 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' h3' h4'
    exact .sigmaEta h1' h2' h3' h4'
  | .congPi h1 h2 => by
    simpa [lift, hnk] using DefEq.congPi (weaken_defEq_ne hClosed hnk h1 hIns)
      (weaken_defEq_ne hClosed hnk h2 (.push _ hIns))
  | .congLam h1 h2 => by
    simpa [lift, hnk] using DefEq.congLam (weaken_defEq_ne hClosed hnk h1 hIns)
      (weaken_defEq_ne hClosed hnk h2 (.push _ hIns))
  | .congSigma h1 h2 => by
    simpa [lift, hnk] using DefEq.congSigma (weaken_defEq_ne hClosed hnk h1 hIns)
      (weaken_defEq_ne hClosed hnk h2 (.push _ hIns))
  | .congW h1 h2 => by
    simpa [lift, hnk] using DefEq.congW (weaken_defEq_ne hClosed hnk h1 hIns)
      (weaken_defEq_ne hClosed hnk h2 (.push _ hIns))
  | .congSum h1 h2 => by
    simpa [lift, hnk] using DefEq.congSum (weaken_defEq_ne hClosed hnk h1 hIns)
      (weaken_defEq_ne hClosed hnk h2 hIns)
  | .congId h1 h2 h3 => by
    simpa [lift, hnk] using DefEq.congId (weaken_defEq_ne hClosed hnk h1 hIns)
      (weaken_defEq_ne hClosed hnk h2 hIns) (weaken_defEq_ne hClosed hnk h3 hIns)
  | .congSEq h1 h2 h3 => by
    simpa [lift, hnk] using DefEq.congSEq (weaken_defEq_ne hClosed hnk h1 hIns)
      (weaken_defEq_ne hClosed hnk h2 hIns) (weaken_defEq_ne hClosed hnk h3 hIns)
  | .congSquash h1 => by
    simpa [lift, hnk] using DefEq.congSquash (weaken_defEq_ne hClosed hnk h1 hIns)
  | .congWf h1 h2 => by
    simpa [lift, hnk] using DefEq.congWf (weaken_defEq_ne hClosed hnk h1 hIns)
      (weaken_defEq_ne hClosed hnk h2 (.push _ hIns))
  | .congApp h1 h2 => by
    simpa [lift, hnk] using DefEq.congApp (weaken_defEq_ne hClosed hnk h1 hIns)
      (weaken_defEq_ne hClosed hnk h2 hIns)
  | .congFst h1 => by
    simpa [lift, hnk] using DefEq.congFst (weaken_defEq_ne hClosed hnk h1 hIns)
  | .congSnd h1 => by
    simpa [lift, hnk] using DefEq.congSnd (weaken_defEq_ne hClosed hnk h1 hIns)
  | .congSucc h1 => by
    simpa [lift, hnk] using DefEq.congSucc (weaken_defEq_ne hClosed hnk h1 hIns)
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
  | .congSup h1 h2 h3 h4 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_defEq_ne hClosed hnk h2 hIns
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    have h4' := weaken_hasType_ne hClosed hnk h4 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h3' h4' ⊢
    exact .congSup h1' h2' h3' h4'
  | .congSupf h1 h2 h3 h4 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_defEq_ne hClosed hnk h2 hIns
    have h3' := weaken_hasType_ne hClosed hnk h3 hIns
    have h4' := weaken_hasType_ne hClosed hnk h4 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h3' h4' ⊢
    exact .congSupf h1' h2' h3' h4'
  | .congElimEmpty h1 h2 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_defEq_ne hClosed hnk h2 (.push _ hIns)
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h2' ⊢
    exact .congElimEmpty h1' h2'
  | .congElimSEmpty h1 h2 h3 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_defEq_ne hClosed hnk h3 (.push _ hIns)
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' h3' ⊢
    exact .congElimSEmpty h1' h2' h3'
  | .congElimSquash h1 h2 h3 h4 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    have h3' := weaken_defEq_ne hClosed hnk h3 hIns
    have h4' := weaken_defEq_ne hClosed hnk h4 (.push _ hIns)
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' h4' ⊢
    exact .congElimSquash h1' h2' h3' h4'
  | .congUnsquashEmpty h1 h2 => by
    have h1' := weaken_hasType_ne hClosed hnk h1 hIns
    have h2' := weaken_hasType_ne hClosed hnk h2 hIns
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
    exact .congUnsquashEmpty h1' h2'
  | .congCase h1 h2 h3 h4 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_defEq_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_defEq_ne hClosed hnk h3 (.push _ hIns)
    have h4' := weaken_defEq_ne hClosed hnk h4 (.push _ hIns)
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h2' ⊢
    exact .congCase h1' h2' h3' h4'
  | .congElimNat h1 h2 h3 h4 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_defEq_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_defEq_ne hClosed hnk h3 hIns
    have h4' := weaken_defEq_ne hClosed hnk h4 (.push _ (.push _ hIns))
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, show c + 1 + 1 = c + 2 by omega] at h2' h4' ⊢
    exact .congElimNat h1' h2' h3' h4'
  | @DefEq.congJ _ _ m1 c1 eq1 m2 c2 eq2 aTy lhs h1 h2 h3 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_defEq_ne hClosed hnk h2 (.push _ (.push _ hIns))
    have h3' := weaken_defEq_ne hClosed hnk h3 hIns
    have hal : lift (lift aTy 1 0) k (c + 1) = lift (lift aTy k c) 1 0 :=
      lift_lift_comm aTy 1 k 0 c (Nat.zero_le c)
    have hll : lift (lift lhs 1 0) k (c + 1) = lift (lift lhs k c) 1 0 :=
      lift_lift_comm lhs 1 k 0 c (Nat.zero_le c)
    have hv0 : ¬ (0 ≥ c + 1) := by omega
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte, hal, hll, hv0,
      show c + 1 + 1 = c + 2 by omega] at h2' ⊢
    exact .congJ h1' h2' h3'
  | @DefEq.congElimW _ _ m1 st1 s1 m2 st2 s2 shape pos h1 h2 h3 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_defEq_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_defEq_ne hClosed hnk h3 (.push _ (.push _ (.push _ hIns)))
    obtain ⟨hb2, hb3, _⟩ := @lift_elimW_step_ctx shape pos m1 k c
    simp only [show c + 1 + 1 = c + 2 by omega, show c + 1 + 1 + 1 = c + 3 by omega,
      hb2, hb3] at h3'
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h2' ⊢
    exact .congElimW h1' h2' h3'
  | @DefEq.congElimWf _ _ l m1 st1 s1 m2 st2 s2 shape arity h1 h2 h3 => by
    have h1' := weaken_defEq_ne hClosed hnk h1 hIns
    have h2' := weaken_defEq_ne hClosed hnk h2 (.push _ hIns)
    have h3' := weaken_defEq_ne hClosed hnk h3 (.push _ (.push _ (.push _ hIns)))
    obtain ⟨hb2, hb3, _⟩ := @lift_elimWf_step_ctx l shape arity m1 k c
    simp only [show c + 1 + 1 = c + 2 by omega, show c + 1 + 1 + 1 = c + 3 by omega,
      hb2, hb3] at h3'
    simp only [lift, hnk, Bool.false_eq_true, ↓reduceIte] at h2' ⊢
    exact .congElimWf h1' h2' h3'

end

theorem weaken_hasType {env : Env} (hClosed : EnvClosed env)
    {k c : Nat} {ctx ctx' : Ctx} {e ty : Expr}
    (h : HasType env ctx e ty) (hIns : InsertCtx k c ctx ctx') :
    HasType env ctx' (lift e k c) (lift ty k c) := by
  by_cases hk : k = 0
  · subst hk; rw [hIns.zero_eq]; simpa [lift_zero] using h
  · exact weaken_hasType_ne hClosed (by simp; omega) h hIns

theorem weaken_defEq {env : Env} (hClosed : EnvClosed env)
    {k c : Nat} {ctx ctx' : Ctx} {a b : Expr}
    (h : DefEq env ctx a b) (hIns : InsertCtx k c ctx ctx') :
    DefEq env ctx' (lift a k c) (lift b k c) := by
  by_cases hk : k = 0
  · subst hk; rw [hIns.zero_eq]; simpa [lift_zero] using h
  · exact weaken_defEq_ne hClosed (by simp; omega) h hIns

-- Direct corollaries matching the 4 weakening/lift-congruence rules:

theorem weaken_ext {env : Env} (hClosed : EnvClosed env)
    {ctx ctx' : Ctx} {k : Nat} {e ty : Expr}
    (hExt : ExtCtx ctx k ctx') (h : HasType env ctx e ty) :
    HasType env ctx' (lift e k 0) (lift ty k 0) :=
  weaken_hasType hClosed h (.zero hExt)

theorem weaken_ext_under1 {env : Env} (hClosed : EnvClosed env)
    {ctx ctx' : Ctx} {k : Nat} {a e ty : Expr}
    (hExt : ExtCtx ctx k ctx') (h : HasType env (ctx.push a) e ty) :
    HasType env (ctx'.push (lift a k 0)) (lift e k 1) (lift ty k 1) :=
  weaken_hasType hClosed h (.push a (.zero hExt))

theorem liftCong_ext {env : Env} (hClosed : EnvClosed env)
    {ctx ctx' : Ctx} {k : Nat} {a b : Expr}
    (hExt : ExtCtx ctx k ctx') (h : DefEq env ctx a b) :
    DefEq env ctx' (lift a k 0) (lift b k 0) :=
  weaken_defEq hClosed h (.zero hExt)

theorem liftCong_ext_under1 {env : Env} (hClosed : EnvClosed env)
    {ctx ctx' : Ctx} {k : Nat} {a e1 e2 : Expr}
    (hExt : ExtCtx ctx k ctx') (h : DefEq env (ctx.push a) e1 e2) :
    DefEq env (ctx'.push (lift a k 0)) (lift e1 k 1) (lift e2 k 1) :=
  weaken_defEq hClosed h (.push a (.zero hExt))

-- ============================================================================
-- Section 4: Context conversion (`ctxConv_hasType` & `ctxConv_defEq`)
-- ============================================================================

private theorem ctxDefEq_lookup {env : Env} (hClosed : EnvClosed env)
    {ctx1 ctx2 : Ctx} (hCtx : CtxDefEq env ctx1 ctx2) {i : Nat} {ty2 : Expr}
    (hLk : ctx2.lookup i = some ty2) :
    ∃ ty1, ctx1.lookup i = some ty1 ∧ DefEq env ctx1 ty1 ty2 := by
  induction hCtx generalizing i ty2 with
  | refl ctx => exact ⟨ty2, hLk, .refl ty2⟩
  | @push ctx1 ctx2 a1 a2 hCtx hA ih =>
    cases i with
    | zero =>
      rw [ctx_lookup_push_zero] at hLk
      cases hLk
      exact ⟨lift a1 1 0, ctx_lookup_push_zero ctx1 a1,
        liftCong_ext hClosed (.push a1 .zero) hA⟩
    | succ j =>
      rw [ctx_lookup_push_succ] at hLk
      cases hLk0 : ctx2.lookup j with
      | none => simp [hLk0] at hLk
      | some ty0 =>
        simp only [hLk0, Option.map_some, Option.some.injEq] at hLk
        subst hLk
        obtain ⟨ty1, hLk1, hEq1⟩ := ih hLk0
        exact ⟨lift ty1 1 0, by rw [ctx_lookup_push_succ, hLk1]; rfl,
          liftCong_ext hClosed (.push a1 .zero) hEq1⟩

mutual

theorem ctxConv_hasType {env : Env} (hClosed : EnvClosed env)
    {ctx1 ctx2 : Ctx} {e ty : Expr}
    (hCtx : CtxDefEq env ctx1 ctx2) (h : HasType env ctx2 e ty) :
    HasType env ctx1 e ty :=
  match h with
  | .var hLk =>
    let ⟨_, hLk1, hEq⟩ := ctxDefEq_lookup hClosed hCtx hLk
    .conv (.var hLk1) hEq
  | .const hGet => .const hGet
  | .sort hl => .sort hl
  | .pi h1 h2 =>
    .pi (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.push hCtx (.refl _)) h2)
  | .lam h1 h2 =>
    .lam (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.push hCtx (.refl _)) h2)
  | .app h1 h2 =>
    .app (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
  | .sigma h1 h2 =>
    .sigma (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.push hCtx (.refl _)) h2)
  | .pair h1 h2 h3 h4 =>
    .pair (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.push hCtx (.refl _)) h2)
      (ctxConv_hasType hClosed hCtx h3) (ctxConv_hasType hClosed hCtx h4)
  | .fst h1 => .fst (ctxConv_hasType hClosed hCtx h1)
  | .snd h1 => .snd (ctxConv_hasType hClosed hCtx h1)
  | .unit => .unit
  | .triv => .triv
  | .empty => .empty
  | .elimEmpty h1 h2 =>
    .elimEmpty (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.push hCtx (.refl _)) h2)
  | .sum h1 h2 =>
    .sum (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
  | .inl h1 h2 h3 =>
    .inl (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_hasType hClosed hCtx h3)
  | .inr h1 h2 h3 =>
    .inr (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_hasType hClosed hCtx h3)
  | .case h1 h2 h3 h4 =>
    .case (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.push hCtx (.refl _)) h2)
      (ctxConv_hasType hClosed (.push hCtx (.refl _)) h3)
      (ctxConv_hasType hClosed (.push hCtx (.refl _)) h4)
  | .nat => .nat
  | .zero => .zero
  | .natLit => .natLit
  | .succ h1 => .succ (ctxConv_hasType hClosed hCtx h1)
  | .elimNat h1 h2 h3 h4 =>
    .elimNat (ctxConv_hasType hClosed (.push hCtx (.refl _)) h1)
      (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_hasType hClosed (.push (.push hCtx (.refl _)) (.refl _)) h3)
      (ctxConv_hasType hClosed hCtx h4)
  | .id h1 h2 h3 =>
    .id (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_hasType hClosed hCtx h3)
  | .refl h1 h2 =>
    .refl (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
  | .j h1 h2 h3 =>
    .j (ctxConv_hasType hClosed hCtx h1)
      (ctxConv_hasType hClosed (.push (.push hCtx (.refl _)) (.refl _)) h2)
      (ctxConv_hasType hClosed hCtx h3)
  | .sEq h1 h2 h3 =>
    .sEq (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_hasType hClosed hCtx h3)
  | .sRefl h1 h2 =>
    .sRefl (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
  | .sEmpty => .sEmpty
  | .elimSEmpty h1 h2 =>
    .elimSEmpty (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.push hCtx (.refl _)) h2)
  | .squash h1 => .squash (ctxConv_hasType hClosed hCtx h1)
  | .mkSquash h1 h2 =>
    .mkSquash (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
  | .elimSquash h1 h2 h3 =>
    .elimSquash (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.push hCtx (.refl _)) h2)
      (ctxConv_hasType hClosed (.push hCtx (.refl _)) h3)
  | .unsquashEmpty h1 => .unsquashEmpty (ctxConv_hasType hClosed hCtx h1)
  | .w h1 h2 =>
    .w (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.push hCtx (.refl _)) h2)
  | .sup h1 h2 h3 h4 =>
    .sup (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.push hCtx (.refl _)) h2)
      (ctxConv_hasType hClosed hCtx h3) (ctxConv_hasType hClosed hCtx h4)
  | .elimW h1 h2 h3 =>
    .elimW (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.push hCtx (.refl _)) h2)
      (ctxConv_hasType hClosed (.push (.push (.push hCtx (.refl _)) (.refl _)) (.refl _)) h3)
  | .wf hl h1 h2 =>
    .wf hl (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.push hCtx (.refl _)) h2)
  | .supf hl h1 h2 h3 h4 =>
    .supf hl (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.push hCtx (.refl _)) h2)
      (ctxConv_hasType hClosed hCtx h3) (ctxConv_hasType hClosed hCtx h4)
  | .elimWf h1 h2 h3 =>
    .elimWf (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed (.push hCtx (.refl _)) h2)
      (ctxConv_hasType hClosed (.push (.push (.push hCtx (.refl _)) (.refl _)) (.refl _)) h3)
  | .conv h1 h2 =>
    .conv (ctxConv_hasType hClosed hCtx h1) (ctxConv_defEq hClosed hCtx h2)

theorem ctxConv_defEq {env : Env} (hClosed : EnvClosed env)
    {ctx1 ctx2 : Ctx} {a b : Expr}
    (hCtx : CtxDefEq env ctx1 ctx2) (h : DefEq env ctx2 a b) :
    DefEq env ctx1 a b :=
  match h with
  | .refl _ => .refl _
  | .symm h1 => .symm (ctxConv_defEq hClosed hCtx h1)
  | .trans h1 h2 => .trans (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed hCtx h2)
  | .step hs => .step hs
  | .natLitZero => .natLitZero
  | .natLitSucc hn => .natLitSucc hn
  | .unitEta h1 h2 =>
    .unitEta (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
  | .sEqIrr h1 h2 =>
    .sEqIrr (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
  | .sEmptyIrr h1 h2 =>
    .sEmptyIrr (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
  | .squashIrr h1 h2 =>
    .squashIrr (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
  | .piEta h1 h2 h3 =>
    .piEta (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_defEq hClosed (.push hCtx (.refl _)) h3)
  | .sigmaEta h1 h2 h3 h4 =>
    .sigmaEta (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_defEq hClosed hCtx h3) (ctxConv_defEq hClosed hCtx h4)
  | .congPi h1 h2 =>
    .congPi (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed (.push hCtx (.refl _)) h2)
  | .congLam h1 h2 =>
    .congLam (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed (.push hCtx (.refl _)) h2)
  | .congSigma h1 h2 =>
    .congSigma (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed (.push hCtx (.refl _)) h2)
  | .congW h1 h2 =>
    .congW (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed (.push hCtx (.refl _)) h2)
  | .congSum h1 h2 =>
    .congSum (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed hCtx h2)
  | .congId h1 h2 h3 =>
    .congId (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed hCtx h2)
      (ctxConv_defEq hClosed hCtx h3)
  | .congSEq h1 h2 h3 =>
    .congSEq (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed hCtx h2)
      (ctxConv_defEq hClosed hCtx h3)
  | .congSquash h1 => .congSquash (ctxConv_defEq hClosed hCtx h1)
  | .congWf h1 h2 =>
    .congWf (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed (.push hCtx (.refl _)) h2)
  | .congApp h1 h2 =>
    .congApp (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed hCtx h2)
  | .congFst h1 => .congFst (ctxConv_defEq hClosed hCtx h1)
  | .congSnd h1 => .congSnd (ctxConv_defEq hClosed hCtx h1)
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
  | .congElimEmpty h1 h2 =>
    .congElimEmpty (ctxConv_defEq hClosed hCtx h1) (ctxConv_defEq hClosed (.push hCtx (.refl _)) h2)
  | .congElimSEmpty h1 h2 h3 =>
    .congElimSEmpty (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_defEq hClosed (.push hCtx (.refl _)) h3)
  | .congElimSquash h1 h2 h3 h4 =>
    .congElimSquash (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
      (ctxConv_defEq hClosed hCtx h3) (ctxConv_defEq hClosed (.push hCtx (.refl _)) h4)
  | .congUnsquashEmpty h1 h2 =>
    .congUnsquashEmpty (ctxConv_hasType hClosed hCtx h1) (ctxConv_hasType hClosed hCtx h2)
  | .congCase h1 h2 h3 h4 =>
    .congCase (ctxConv_defEq hClosed hCtx h1)
      (ctxConv_defEq hClosed (.push hCtx (.refl _)) h2)
      (ctxConv_defEq hClosed (.push hCtx (.refl _)) h3)
      (ctxConv_defEq hClosed (.push hCtx (.refl _)) h4)
  | .congElimNat h1 h2 h3 h4 =>
    .congElimNat (ctxConv_defEq hClosed hCtx h1)
      (ctxConv_defEq hClosed (.push hCtx (.refl _)) h2)
      (ctxConv_defEq hClosed hCtx h3)
      (ctxConv_defEq hClosed (.push (.push hCtx (.refl _)) (.refl _)) h4)
  | .congJ h1 h2 h3 =>
    .congJ (ctxConv_defEq hClosed hCtx h1)
      (ctxConv_defEq hClosed (.push (.push hCtx (.refl _)) (.refl _)) h2)
      (ctxConv_defEq hClosed hCtx h3)
  | .congElimW h1 h2 h3 =>
    .congElimW (ctxConv_defEq hClosed hCtx h1)
      (ctxConv_defEq hClosed (.push hCtx (.refl _)) h2)
      (ctxConv_defEq hClosed (.push (.push (.push hCtx (.refl _)) (.refl _)) (.refl _)) h3)
  | .congElimWf h1 h2 h3 =>
    .congElimWf (ctxConv_defEq hClosed hCtx h1)
      (ctxConv_defEq hClosed (.push hCtx (.refl _)) h2)
      (ctxConv_defEq hClosed (.push (.push (.push hCtx (.refl _)) (.refl _)) (.refl _)) h3)

end

-- ============================================================================
-- Section 5: Generalized substitution (`substAt_hasType` & `substAt_defEq`)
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

mutual

theorem substAt_hasType {env : Env} (hClosed : EnvClosed env)
    {base : Ctx} {val a : Expr} (hVal : HasType env base val a)
    {d : Nat} {ctx ctx' : Ctx} {e ty : Expr}
    (h : HasType env ctx e ty) (hSub : SubstCtx base val a d ctx ctx') :
    HasType env ctx' (substAt e val d) (substAt ty val d) :=
  match h with
  | @HasType.var _ _ i ty hLk => by
    simp only [substAt]
    by_cases heq : i = d
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [hSub.lookup_eq hLk]
      have hsame := substAt_lift_same a val (i + 1) i 0 (Nat.zero_le _) (by omega)
      simp only [Nat.add_sub_cancel] at hsame
      rw [hsame]
      exact weaken_ext hClosed hSub.extCtx hVal
    · by_cases hgt : i > d
      · have hne : (i == d) = false := by simp [heq]
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hgt]
        exact .var (hSub.lookup_gt hgt hLk)
      · have hne : (i == d) = false := by simp [heq]
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hgt]
        exact .var (hSub.lookup_lt (by omega) hLk)
  | @HasType.const _ _ id decl hGet => by
    have hcl : looseBvars decl.ty = 0 := (hClosed id decl hGet).1
    rw [substAt_noop decl.ty val d (by omega)]
    exact .const hGet
  | .sort hl => .sort hl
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
  | .unit => .unit
  | .triv => .triv
  | .empty => .empty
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
  | .nat => .nat
  | .zero => .zero
  | .natLit => .natLit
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
  | .sEmpty => .sEmpty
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
    .conv (substAt_hasType hClosed hVal h1 hSub) (substAt_defEq hClosed hVal h2 hSub)

theorem substAt_defEq {env : Env} (hClosed : EnvClosed env)
    {base : Ctx} {val a : Expr} (hVal : HasType env base val a)
    {d : Nat} {ctx ctx' : Ctx} {e1 e2 : Expr}
    (h : DefEq env ctx e1 e2) (hSub : SubstCtx base val a d ctx ctx') :
    DefEq env ctx' (substAt e1 val d) (substAt e2 val d) :=
  match h with
  | .refl _ => .refl _
  | .symm h1 => .symm (substAt_defEq hClosed hVal h1 hSub)
  | .trans h1 h2 => .trans (substAt_defEq hClosed hVal h1 hSub) (substAt_defEq hClosed hVal h2 hSub)
  | .step hs => .step (substAt_step hClosed hs val d)
  | .natLitZero => .natLitZero
  | @DefEq.natLitSucc _ _ n hn => by
    have hif : substAt (if n == 1 then .zero else .natLit (n - 1)) val d =
        (if n == 1 then .zero else .natLit (n - 1)) := by split <;> simp [substAt]
    simp only [substAt]
    rw [hif]
    exact DefEq.natLitSucc hn
  | .unitEta h1 h2 =>
    .unitEta (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
  | .sEqIrr h1 h2 =>
    .sEqIrr (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
  | .sEmptyIrr h1 h2 =>
    .sEmptyIrr (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
  | .squashIrr h1 h2 =>
    .squashIrr (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
  | @DefEq.piEta _ _ f g dom cod h1 h2 h3 => by
    have h1' := substAt_hasType hClosed hVal h1 hSub
    have h2' := substAt_hasType hClosed hVal h2 hSub
    have h3' := substAt_defEq hClosed hVal h3 (.push _ hSub)
    have hfl : substAt (lift f 1 0) val (d + 1) = lift (substAt f val d) 1 0 := by
      simpa using substAt_lift_ge f val 1 0 (d + 1) (by omega)
    have hgl : substAt (lift g 1 0) val (d + 1) = lift (substAt g val d) 1 0 := by
      simpa using substAt_lift_ge g val 1 0 (d + 1) (by omega)
    have h0e : (0 == d + 1) = false := by simp
    have h0g : ¬ (0 > d + 1) := by omega
    simp only [substAt, hfl, hgl, h0e, h0g, Bool.false_eq_true, ↓reduceIte] at h1' h2' h3'
    exact .piEta h1' h2' h3'
  | .sigmaEta h1 h2 h3 h4 =>
    .sigmaEta (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
      (substAt_defEq hClosed hVal h3 hSub) (substAt_defEq hClosed hVal h4 hSub)
  | .congPi h1 h2 =>
    .congPi (substAt_defEq hClosed hVal h1 hSub) (substAt_defEq hClosed hVal h2 (.push _ hSub))
  | .congLam h1 h2 =>
    .congLam (substAt_defEq hClosed hVal h1 hSub) (substAt_defEq hClosed hVal h2 (.push _ hSub))
  | .congSigma h1 h2 =>
    .congSigma (substAt_defEq hClosed hVal h1 hSub) (substAt_defEq hClosed hVal h2 (.push _ hSub))
  | .congW h1 h2 =>
    .congW (substAt_defEq hClosed hVal h1 hSub) (substAt_defEq hClosed hVal h2 (.push _ hSub))
  | .congSum h1 h2 =>
    .congSum (substAt_defEq hClosed hVal h1 hSub) (substAt_defEq hClosed hVal h2 hSub)
  | .congId h1 h2 h3 =>
    .congId (substAt_defEq hClosed hVal h1 hSub) (substAt_defEq hClosed hVal h2 hSub)
      (substAt_defEq hClosed hVal h3 hSub)
  | .congSEq h1 h2 h3 =>
    .congSEq (substAt_defEq hClosed hVal h1 hSub) (substAt_defEq hClosed hVal h2 hSub)
      (substAt_defEq hClosed hVal h3 hSub)
  | .congSquash h1 => .congSquash (substAt_defEq hClosed hVal h1 hSub)
  | .congWf h1 h2 =>
    .congWf (substAt_defEq hClosed hVal h1 hSub) (substAt_defEq hClosed hVal h2 (.push _ hSub))
  | .congApp h1 h2 =>
    .congApp (substAt_defEq hClosed hVal h1 hSub) (substAt_defEq hClosed hVal h2 hSub)
  | .congFst h1 => .congFst (substAt_defEq hClosed hVal h1 hSub)
  | .congSnd h1 => .congSnd (substAt_defEq hClosed hVal h1 hSub)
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
  | .congSup h1 h2 h3 h4 =>
    .congSup (substAt_defEq hClosed hVal h1 hSub) (substAt_defEq hClosed hVal h2 hSub)
      (substAt_hasType hClosed hVal h3 hSub) (substAt_hasType hClosed hVal h4 hSub)
  | .congSupf h1 h2 h3 h4 =>
    .congSupf (substAt_defEq hClosed hVal h1 hSub) (substAt_defEq hClosed hVal h2 hSub)
      (substAt_hasType hClosed hVal h3 hSub) (substAt_hasType hClosed hVal h4 hSub)
  | .congElimEmpty h1 h2 =>
    .congElimEmpty (substAt_defEq hClosed hVal h1 hSub) (substAt_defEq hClosed hVal h2 (.push _ hSub))
  | .congElimSEmpty h1 h2 h3 =>
    .congElimSEmpty (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
      (substAt_defEq hClosed hVal h3 (.push _ hSub))
  | .congElimSquash h1 h2 h3 h4 =>
    .congElimSquash (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
      (substAt_defEq hClosed hVal h3 hSub) (substAt_defEq hClosed hVal h4 (.push _ hSub))
  | .congUnsquashEmpty h1 h2 =>
    .congUnsquashEmpty (substAt_hasType hClosed hVal h1 hSub) (substAt_hasType hClosed hVal h2 hSub)
  | .congCase h1 h2 h3 h4 =>
    .congCase (substAt_defEq hClosed hVal h1 hSub)
      (substAt_defEq hClosed hVal h2 (.push _ hSub))
      (substAt_defEq hClosed hVal h3 (.push _ hSub))
      (substAt_defEq hClosed hVal h4 (.push _ hSub))
  | .congElimNat h1 h2 h3 h4 =>
    .congElimNat (substAt_defEq hClosed hVal h1 hSub)
      (substAt_defEq hClosed hVal h2 (.push _ hSub))
      (substAt_defEq hClosed hVal h3 hSub)
      (substAt_defEq hClosed hVal h4 (.push _ (.push _ hSub)))
  | @DefEq.congJ _ _ m1 c1 eq1 m2 c2 eq2 aTy lhs h1 h2 h3 => by
    have h1' := substAt_defEq hClosed hVal h1 hSub
    have h2' := substAt_defEq hClosed hVal h2 (.push _ (.push _ hSub))
    have h3' := substAt_defEq hClosed hVal h3 hSub
    have hal : substAt (lift aTy 1 0) val (d + 1) = lift (substAt aTy val d) 1 0 := by
      simpa using substAt_lift_ge aTy val 1 0 (d + 1) (by omega)
    have hll : substAt (lift lhs 1 0) val (d + 1) = lift (substAt lhs val d) 1 0 := by
      simpa using substAt_lift_ge lhs val 1 0 (d + 1) (by omega)
    have h0e : (0 == d + 1) = false := by simp
    have h0g : ¬ (0 > d + 1) := by omega
    simp only [substAt, hal, hll, h0e, h0g, Bool.false_eq_true, ↓reduceIte,
      show d + 1 + 1 = d + 2 by omega] at h2' ⊢
    exact .congJ h1' h2' h3'
  | @DefEq.congElimW _ _ m1 st1 s1 m2 st2 s2 shape pos h1 h2 h3 => by
    have h1' := substAt_defEq hClosed hVal h1 hSub
    have h2' := substAt_defEq hClosed hVal h2 (.push _ hSub)
    have h3' := substAt_defEq hClosed hVal h3 (.push _ (.push _ (.push _ hSub)))
    obtain ⟨hb2, hb3, _⟩ := @substAt_elimW_step_ctx shape pos m1 val d
    simp only [show d + 1 + 1 = d + 2 by omega, show d + 1 + 1 + 1 = d + 3 by omega,
      hb2, hb3] at h3'
    exact .congElimW h1' h2' h3'
  | @DefEq.congElimWf _ _ l m1 st1 s1 m2 st2 s2 shape arity h1 h2 h3 => by
    have h1' := substAt_defEq hClosed hVal h1 hSub
    have h2' := substAt_defEq hClosed hVal h2 (.push _ hSub)
    have h3' := substAt_defEq hClosed hVal h3 (.push _ (.push _ (.push _ hSub)))
    obtain ⟨hb2, hb3, _⟩ := @substAt_elimWf_step_ctx l shape arity m1 val d
    simp only [show d + 1 + 1 = d + 2 by omega, show d + 1 + 1 + 1 = d + 3 by omega,
      hb2, hb3] at h3'
    exact .congElimWf h1' h2' h3'

end

-- Direct corollaries discharging `substHasType`, `subst2HasType`, and body-congruence:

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

theorem subst_defEq {env : Env} (hClosed : EnvClosed env)
    {ctx : Ctx} {a e1 e2 v : Expr}
    (he : DefEq env (ctx.push a) e1 e2) (hv : HasType env ctx v a) :
    DefEq env ctx (subst e1 v) (subst e2 v) :=
  substAt_defEq hClosed hv he .zero

theorem subst2_defEq {env : Env} (hClosed : EnvClosed env)
    {ctx : Ctx} {a b e1 e2 u v : Expr}
    (he : DefEq env ((ctx.push a).push b) e1 e2)
    (hu : HasType env ctx u a) (hv : HasType env ctx v (subst b u)) :
    DefEq env ctx (subst2 e1 u v) (subst2 e2 u v) :=
  subst_defEq hClosed (substAt_defEq hClosed hu he (.push b .zero)) hv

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

end CoreKernel.Spec
