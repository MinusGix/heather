import CoreKernel.Spec.Inversion

/-!
# Fundamental Lemma & Structural Type-Former Injectivities

Completes the Carneiro et al. staged logical relation over the Scott `D∞` model
(`CoreKernel.Spec.DomainModel` + `CoreKernel.Spec.Inversion`) to discharge ALL 7
remaining structural type-former injectivities under full typed `DefEqTy`:
- `defEqTy_pi_inj`
- `defEqTy_sigma_inj`
- `defEqTy_sum_inj`
- `defEqTy_id_inj`
- `defEqTy_squash_inj`
- `defEqTy_w_inj`
- `defEqTy_wf_inj`

Architecture:
1. `EnvWF` & `EnvPrefix`: inductive prefix well-formedness matching `Check.checkEnv`,
   giving `EnvWF env → EnvWellTyped env` and prefix-monotone embedding into a fixed
   ambient `env`.
2. `ConstRel` & `RelSubst`: semantic interpretation of global constants up to prefix `k`
   and of local typing contexts `Γ` into target context `Δ` (with `symm`, `left_refl`,
   `weaken`, `lookup`, `envSat`, `substConv`).
3. Standalone Fundamental-Lemma helpers for all type formers, introduction forms,
   and eliminators (`pi`, `sigma`, `sum`, `id`, `squash`, `w`, `wf`, `lam`, `pair`,
   `case`, `elimNat`, `j`, `sup`, `elimW`, `supf`, `elimWf`).
4. 3-way mutual Fundamental Lemma (`fund_hasType_prefix`, `fund_defEqTy_prefix`,
   `fund_defEq_prefix`), inductive `constRel_all`, and full `fund_hasType` /
   `fund_defEqTy` / `fund_defEq`.
5. Direct extraction of all 7 structural type-former injectivities.
-/

namespace CoreKernel.Spec.Fundamental

open CoreKernel
open CoreKernel.Spec
open CoreKernel.Spec.DomainModel
open CoreKernel.Spec.Inversion

-- ============================================================================
-- Section 1: Inductive Environment Well-Formedness (`EnvWF`) & Prefix Embedding
-- ============================================================================

/-- Prefix-ordered well-formedness of a global environment `env`, matching `checkEnv`:
    each declaration slot is well-typed in the strictly preceding prefix. -/
inductive EnvWF : Env → Prop where
  | empty : EnvWF {}
  | pushNone {env : Env} : EnvWF env → EnvWF (env.push none)
  | pushSome {env : Env} {d : Decl} :
      EnvWF env →
      (∃ l, HasType env #[] d.ty (.sort l)) →
      (∀ b, d.body = some b → HasType env #[] b d.ty) →
      EnvWF (env.push (some d))

/-- `env₀` is a prefix of `env` containing only constants strictly below `k`. -/
def EnvPrefix (env₀ env : Env) (k : Nat) : Prop :=
  ∀ id d, env₀.get id = some d → id.toNat < k ∧ env.get id = some d

theorem envPrefix_self (env : Env) : EnvPrefix env env env.slots.size := by
  intro id d hget
  unfold Env.get at hget; dsimp only at hget
  split at hget
  · rename_i hlt; exact ⟨hlt, by unfold Env.get; dsimp only; simp [hlt, hget]⟩
  · cases hget

theorem env_get_push_lt {env : Env} {o : Option Decl} {id : UInt32}
    (hlt : id.toNat < env.slots.size) :
    (env.push o).get id = env.get id := by
  unfold Env.get Env.push; dsimp only
  have hlt' : id.toNat < (env.slots.push o).size := by simp; omega
  simp only [hlt, hlt', ↓reduceDIte]
  exact Array.getElem_push_lt hlt

theorem env_get_push_of_some {env : Env} {o : Option Decl} {id : UInt32} {d : Decl}
    (h : env.get id = some d) :
    (env.push o).get id = some d := by
  unfold Env.get at h; dsimp only at h
  split at h
  · rename_i hlt; rw [env_get_push_lt hlt]; unfold Env.get; dsimp only; simp [hlt, h]
  · cases h

theorem envPrefix_push {env₀ env : Env} {k : Nat} (o : Option Decl)
    (h : EnvPrefix env₀ env k) : EnvPrefix env₀ (env.push o) k :=
  fun id d hget => let ⟨hlt, hg⟩ := h id d hget; ⟨hlt, env_get_push_of_some hg⟩

theorem envPrefix_step_push {env : Env} (o : Option Decl) :
    EnvPrefix env (env.push o) env.slots.size :=
  envPrefix_push o (envPrefix_self env)

mutual

theorem envPrefix_ctxWF {env₀ env : Env} {k : Nat} (hP : EnvPrefix env₀ env k)
    {ctx : Ctx} (h : CtxWF env₀ ctx) : CtxWF env ctx :=
  match h with
  | .nil => .nil
  | .cons hwf hty => .cons (envPrefix_ctxWF hP hwf) (envPrefix_hasType hP hty)
termination_by structural h

theorem envPrefix_hasType {env₀ env : Env} {k : Nat} (hP : EnvPrefix env₀ env k)
    {ctx : Ctx} {e ty : Expr} (h : HasType env₀ ctx e ty) : HasType env ctx e ty :=
  match h with
  | .var hwf hlk => .var (envPrefix_ctxWF hP hwf) hlk
  | .const hwf hget => .const (envPrefix_ctxWF hP hwf) (hP _ _ hget).2
  | .sort hwf hl => .sort (envPrefix_ctxWF hP hwf) hl
  | .pi h1 h2 => .pi (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)
  | .lam h1 h2 => .lam (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)
  | .app h1 h2 => .app (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)
  | .sigma h1 h2 => .sigma (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)
  | .pair h1 h2 h3 h4 => .pair (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3) (envPrefix_hasType hP h4)
  | .fst h1 => .fst (envPrefix_hasType hP h1)
  | .snd h1 => .snd (envPrefix_hasType hP h1)
  | .unit hwf => .unit (envPrefix_ctxWF hP hwf)
  | .triv hwf => .triv (envPrefix_ctxWF hP hwf)
  | .empty hwf => .empty (envPrefix_ctxWF hP hwf)
  | .elimEmpty h1 h2 => .elimEmpty (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)
  | .sum h1 h2 => .sum (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)
  | .inl h1 h2 h3 => .inl (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3)
  | .inr h1 h2 h3 => .inr (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3)
  | .case h1 h2 h3 h4 => .case (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3) (envPrefix_hasType hP h4)
  | .nat hwf => .nat (envPrefix_ctxWF hP hwf)
  | .zero hwf => .zero (envPrefix_ctxWF hP hwf)
  | .natLit hwf => .natLit (envPrefix_ctxWF hP hwf)
  | .succ h1 => .succ (envPrefix_hasType hP h1)
  | .elimNat h1 h2 h3 h4 => .elimNat (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3) (envPrefix_hasType hP h4)
  | .id h1 h2 h3 => .id (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3)
  | .refl h1 h2 => .refl (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)
  | .j h1 h2 h3 => .j (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3)
  | .sEq h1 h2 h3 => .sEq (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3)
  | .sRefl h1 h2 => .sRefl (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)
  | .sEmpty hwf => .sEmpty (envPrefix_ctxWF hP hwf)
  | .elimSEmpty h1 h2 => .elimSEmpty (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)
  | .squash h1 => .squash (envPrefix_hasType hP h1)
  | .mkSquash h1 h2 => .mkSquash (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)
  | .elimSquash h1 h2 h3 => .elimSquash (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3)
  | .unsquashEmpty h1 => .unsquashEmpty (envPrefix_hasType hP h1)
  | .w h1 h2 => .w (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)
  | .sup h1 h2 h3 h4 => .sup (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3) (envPrefix_hasType hP h4)
  | .elimW h1 h2 h3 => .elimW (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3)
  | .wf hl h1 h2 => .wf hl (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)
  | .supf hl h1 h2 h3 h4 => .supf hl (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3) (envPrefix_hasType hP h4)
  | .elimWf h1 h2 h3 => .elimWf (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3)
  | .conv h1 h2 => .conv (envPrefix_hasType hP h1) (envPrefix_defEqTy hP h2)
termination_by structural h

theorem envPrefix_defEqTy {env₀ env : Env} {k : Nat} (hP : EnvPrefix env₀ env k)
    {ctx : Ctx} {a b : Expr} (h : DefEqTy env₀ ctx a b) : DefEqTy env ctx a b :=
  match h with
  | .ofSort h1 => .ofSort (envPrefix_defEq hP h1)
  | .topSort hwf => .topSort (envPrefix_ctxWF hP hwf)
  | .topPi h1 h2 h3 => .topPi (envPrefix_defEq hP h1) (envPrefix_defEqTy hP h2) (envPrefix_defEqTy hP h3)
  | .symm h1 => .symm (envPrefix_defEqTy hP h1)
  | .trans h1 h2 => .trans (envPrefix_defEqTy hP h1) (envPrefix_defEqTy hP h2)
termination_by structural h

theorem envPrefix_defEq {env₀ env : Env} {k : Nat} (hP : EnvPrefix env₀ env k)
    {ctx : Ctx} {ty a b : Expr} (h : DefEq env₀ ctx ty a b) : DefEq env ctx ty a b :=
  match h with
  | .refl h1 => .refl (envPrefix_hasType hP h1)
  | .symm h1 => .symm (envPrefix_defEq hP h1)
  | .trans h1 h2 => .trans (envPrefix_defEq hP h1) (envPrefix_defEq hP h2)
  | .conv h1 h2 => .conv (envPrefix_defEq hP h1) (envPrefix_defEqTy hP h2)
  | .delta hwf hget hbody hty => .delta (envPrefix_ctxWF hP hwf) (hP _ _ hget).2 hbody (envPrefix_hasType hP hty)
  | .betaApp h1 h2 h3 => .betaApp (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3)
  | .betaFst h1 h2 h3 h4 => .betaFst (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3) (envPrefix_hasType hP h4)
  | .betaSnd h1 h2 h3 h4 => .betaSnd (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3) (envPrefix_hasType hP h4)
  | .natLitZero hwf => .natLitZero (envPrefix_ctxWF hP hwf)
  | .natLitSucc hn hwf => .natLitSucc hn (envPrefix_ctxWF hP hwf)
  | .iotaNatZero h1 h2 h3 => .iotaNatZero (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3)
  | .iotaNatLitZero h1 h2 h3 => .iotaNatLitZero (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3)
  | .iotaNatLitSucc hn h1 h2 h3 => .iotaNatLitSucc hn (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3)
  | .iotaNatSucc h1 h2 h3 h4 => .iotaNatSucc (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3) (envPrefix_hasType hP h4)
  | .iotaCaseInl h1 h2 h3 h4 h5 h6 => .iotaCaseInl (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3) (envPrefix_hasType hP h4) (envPrefix_hasType hP h5) (envPrefix_hasType hP h6)
  | .iotaCaseInr h1 h2 h3 h4 h5 h6 => .iotaCaseInr (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3) (envPrefix_hasType hP h4) (envPrefix_hasType hP h5) (envPrefix_hasType hP h6)
  | .iotaJ h1 h2 h3 h4 => .iotaJ (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3) (envPrefix_hasType hP h4)
  | .iotaUnsquashEmpty h1 => .iotaUnsquashEmpty (envPrefix_hasType hP h1)
  | .iotaW h1 h2 h3 h4 h5 h6 => .iotaW (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3) (envPrefix_hasType hP h4) (envPrefix_hasType hP h5) (envPrefix_hasType hP h6)
  | .iotaWf hl h1 h2 h3 h4 h5 h6 => .iotaWf hl (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3) (envPrefix_hasType hP h4) (envPrefix_hasType hP h5) (envPrefix_hasType hP h6)
  | .unitEta h1 h2 => .unitEta (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)
  | .sEqIrr h1 h2 => .sEqIrr (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)
  | .sEmptyIrr h1 h2 => .sEmptyIrr (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)
  | .squashIrr h1 h2 => .squashIrr (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)
  | .piEta h1 h2 h3 h4 => .piEta (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3) (envPrefix_defEq hP h4)
  | .sigmaEta h1 h2 h3 h4 h5 h6 => .sigmaEta (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3) (envPrefix_hasType hP h4) (envPrefix_defEq hP h5) (envPrefix_defEq hP h6)
  | .congPi h1 h2 h3 => .congPi (envPrefix_defEq hP h1) (envPrefix_defEq hP h2) (envPrefix_hasType hP h3)
  | .congSigma h1 h2 h3 => .congSigma (envPrefix_defEq hP h1) (envPrefix_defEq hP h2) (envPrefix_hasType hP h3)
  | .congW h1 h2 h3 => .congW (envPrefix_defEq hP h1) (envPrefix_defEq hP h2) (envPrefix_hasType hP h3)
  | .congSum h1 h2 => .congSum (envPrefix_defEq hP h1) (envPrefix_defEq hP h2)
  | .congId h1 h2 h3 => .congId (envPrefix_defEq hP h1) (envPrefix_defEq hP h2) (envPrefix_defEq hP h3)
  | .congSEq h1 h2 h3 => .congSEq (envPrefix_defEq hP h1) (envPrefix_defEq hP h2) (envPrefix_defEq hP h3)
  | .congSquash h1 => .congSquash (envPrefix_defEq hP h1)
  | .congWf hl h1 h2 h3 => .congWf hl (envPrefix_defEq hP h1) (envPrefix_defEq hP h2) (envPrefix_hasType hP h3)
  | .congApp h1 h2 h3 => .congApp (envPrefix_defEq hP h1) (envPrefix_defEq hP h2) (envPrefix_defEqTy hP h3)
  | .congFst h1 => .congFst (envPrefix_defEq hP h1)
  | .congSnd h1 h2 => .congSnd (envPrefix_defEq hP h1) (envPrefix_defEqTy hP h2)
  | .congSucc h1 => .congSucc (envPrefix_defEq hP h1)
  | .congInl h1 h2 h3 => .congInl (envPrefix_defEq hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3)
  | .congInr h1 h2 h3 => .congInr (envPrefix_defEq hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3)
  | .congRefl h1 h2 h3 => .congRefl (envPrefix_defEq hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h3)
  | .congSup h1 h2 h3 h4 => .congSup (envPrefix_defEq hP h1) (envPrefix_defEq hP h2) (envPrefix_hasType hP h3) (envPrefix_hasType hP h4)
  | .congSupf h1 h2 h3 h4 => .congSupf (envPrefix_defEq hP h1) (envPrefix_defEq hP h2) (envPrefix_hasType hP h3) (envPrefix_hasType hP h4)
  | .congElimEmpty h1 h2 h3 => .congElimEmpty (envPrefix_defEq hP h1) (envPrefix_defEq hP h2) (envPrefix_defEqTy hP h3)
  | .congElimSEmpty h1 h2 h3 h4 => .congElimSEmpty (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_defEq hP h3) (envPrefix_defEqTy hP h4)
  | .congUnsquashEmpty h1 h2 => .congUnsquashEmpty (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)
  | .congCase h1 h2 h3 h4 h5 h6 h7 => .congCase (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_defEq hP h3) (envPrefix_defEq hP h4) (envPrefix_defEq hP h5) (envPrefix_defEq hP h6) (envPrefix_hasType hP h7)
  | .congElimNat h1 h2 h3 h4 h5 => .congElimNat (envPrefix_defEq hP h1) (envPrefix_defEq hP h2) (envPrefix_defEq hP h3) (envPrefix_defEq hP h4) (envPrefix_hasType hP h5)
  | .congJ h1 h2 h3 h4 h5 h6 => .congJ (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_defEq hP h3) (envPrefix_defEq hP h4) (envPrefix_defEq hP h5) (envPrefix_hasType hP h6)
  | .congElimW h1 h2 h3 h4 h5 h6 => .congElimW (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_defEq hP h3) (envPrefix_defEq hP h4) (envPrefix_defEq hP h5) (envPrefix_hasType hP h6)
  | .congElimWf hl h1 h2 h3 h4 h5 h6 => .congElimWf hl (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_defEq hP h3) (envPrefix_defEq hP h4) (envPrefix_defEq hP h5) (envPrefix_hasType hP h6)
termination_by structural h

end

theorem EnvWF.slot_hasType {env : Env} (h : EnvWF env) :
    ∀ id d, env.get id = some d →
      ∃ env₀, EnvPrefix env₀ env id.toNat ∧
        (∃ l, HasType env₀ #[] d.ty (.sort l)) ∧
        (∀ b, d.body = some b → HasType env₀ #[] b d.ty) := by
  induction h with
  | empty =>
    intro id d hget; unfold Env.get at hget; simp at hget
  | @pushNone env hwf ih =>
    intro id d hget
    unfold Env.get Env.push at hget; dsimp only at hget
    split at hget
    · rename_i hlt
      by_cases hlt' : id.toNat < env.slots.size
      · rw [Array.getElem_push_lt hlt'] at hget
        have hget' : env.get id = some d := by unfold Env.get; dsimp only; simp [hlt', hget]
        obtain ⟨env₀, hP, hty, hbody⟩ := ih id d hget'
        exact ⟨env₀, envPrefix_push none hP, hty, hbody⟩
      · have heq : id.toNat = env.slots.size := by simp at hlt; omega
        simp [heq] at hget
    · cases hget
  | @pushSome env d0 hwf hty0 hbody0 ih =>
    intro id d hget
    unfold Env.get Env.push at hget; dsimp only at hget
    split at hget
    · rename_i hlt
      by_cases hlt' : id.toNat < env.slots.size
      · rw [Array.getElem_push_lt hlt'] at hget
        have hget' : env.get id = some d := by unfold Env.get; dsimp only; simp [hlt', hget]
        obtain ⟨env₀, hP, hty, hbody⟩ := ih id d hget'
        exact ⟨env₀, envPrefix_push (some d0) hP, hty, hbody⟩
      · have heq : id.toNat = env.slots.size := by simp at hlt; omega
        simp [heq] at hget; subst hget
        exact ⟨env, heq ▸ envPrefix_step_push (some d0), hty0, hbody0⟩
    · cases hget

theorem EnvWF.envWellTyped {env : Env} (h : EnvWF env) : EnvWellTyped env := by
  intro id d hget
  obtain ⟨env₀, hP, ⟨l, hty⟩, hbody⟩ := h.slot_hasType id d hget
  exact ⟨⟨l, envPrefix_hasType hP hty⟩, fun b hb => envPrefix_hasType hP (hbody b hb)⟩

theorem EnvWF.envClosed {env : Env} (h : EnvWF env) : EnvClosed env :=
  h.envWellTyped.envClosed

-- ============================================================================
-- Section 2: `ConstRel`, `RelSubst`, and Core Helpers
-- ============================================================================

/-- Semantic validity of all global constants below index `k` in `env`. -/
def ConstRel (env : Env) (k : Nat) : Prop :=
  ∀ id d, id.toNat < k → env.get id = some d →
    ∀ Δ, CtxWF env Δ →
      pTy (eval env botEnv d.ty) = eval env botEnv d.ty ∧
      DefEqTy env Δ d.ty d.ty ∧
      RelTyInf env Δ d.ty d.ty (eval env botEnv d.ty) ∧
      RelTmInf env Δ d.ty (.const id) (.const id) (deltaInf env id)

/-- Semantic substitution relation `RelSubst env Δ Γ ρ γ1 γ2`:
    relates a semantic valuation `ρ` and a pair of syntactic substitutions `γ1, γ2`
    from `Γ` into target context `Δ`. -/
inductive RelSubst (env : Env) (Δ : Ctx) :
    Ctx → EnvCPO.α → (Nat → Expr) → (Nat → Expr) → Prop where
  | nil (hwf : CtxWF env Δ) (ρ : EnvCPO.α) (γ1 γ2 : Nat → Expr) :
      RelSubst env Δ #[] ρ γ1 γ2
  | cons {Γ : Ctx} {A : Expr} {ρ : EnvCPO.α} {γ1 γ2 : Nat → Expr} {v : D} {u1 u2 : Expr} :
      RelSubst env Δ Γ ρ γ1 γ2 →
      pTy (eval env ρ A) = eval env ρ A →
      DefEqTy env Δ (substs A γ1) (substs A γ2) →
      RelTyInf env Δ (substs A γ1) (substs A γ2) (eval env ρ A) →
      DefEq env Δ (substs A γ1) u1 u2 →
      pD (eval env ρ A) v = v →
      RelTmInf env Δ (substs A γ1) u1 u2 v →
      RelSubst env Δ (Γ.push A) (consEnv v ρ) (consSubst u1 γ1) (consSubst u2 γ2)

theorem RelSubst.ctxWF_target {env : Env} {Δ Γ : Ctx} {ρ : EnvCPO.α} {γ1 γ2 : Nat → Expr}
    (h : RelSubst env Δ Γ ρ γ1 γ2) : CtxWF env Δ := by
  induction h with
  | nil hwf _ _ _ => exact hwf
  | cons _ _ _ _ _ _ _ ih => exact ih

theorem RelSubst.envSat {env : Env} {Δ Γ : Ctx} {ρ : EnvCPO.α} {γ1 γ2 : Nat → Expr}
    (h : RelSubst env Δ Γ ρ γ1 γ2) : EnvSat env Γ ρ := by
  induction h with
  | nil _ ρ _ _ => intro i ty hlk; simp [Ctx.lookup] at hlk
  | cons _ _ _ _ _ hpv _ ih => exact envSat_cons ih hpv

theorem RelSubst.substConv {env : Env} {Δ Γ : Ctx} {ρ : EnvCPO.α} {γ1 γ2 : Nat → Expr}
    (h : RelSubst env Δ Γ ρ γ1 γ2) : SubstConv env Δ Γ γ1 γ2 := by
  induction h with
  | nil hwf _ γ1 γ2 => exact .nil hwf γ1 γ2
  | cons _ _ _ _ hu _ _ ih => exact .cons ih hu

theorem RelSubst.symm {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx} {ρ : EnvCPO.α}
    {γ1 γ2 : Nat → Expr} (h : RelSubst env Δ Γ ρ γ1 γ2) : RelSubst env Δ Γ ρ γ2 γ1 := by
  induction h with
  | nil hwf ρ γ1 γ2 => exact .nil hwf ρ γ2 γ1
  | cons _ hpA hA12 hRA12 hu hpv hRu ih =>
    exact .cons ih hpA (.symm hA12) (relTyInf_symm hClosed hpA hRA12)
      (.symm (.conv hu hA12)) hpv (relTmInf_conv_symm hClosed hpA hpv hRA12 hu hRu)

theorem RelSubst.left_refl {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx} {ρ : EnvCPO.α}
    {γ1 γ2 : Nat → Expr} (h : RelSubst env Δ Γ ρ γ1 γ2) : RelSubst env Δ Γ ρ γ1 γ1 := by
  induction h with
  | nil hwf ρ γ1 _ => exact .nil hwf ρ γ1 γ1
  | cons _ hpA hA12 hRA12 hu hpv hRu ih =>
    have hRA11 := relTyInf_left_refl hClosed hpA hRA12
    have hRu21 := relTmInf_symm hClosed hpA hpv hRA11 hu hRu
    have hRu11 := relTmInf_trans hClosed hpv hRA11 hu (.symm hu) hRu hRu21
    exact .cons ih hpA hA12.isType_left hRA11 (.refl (defEq_reg hClosed hu).1) hpv hRu11

theorem RelSubst.right_refl {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx} {ρ : EnvCPO.α}
    {γ1 γ2 : Nat → Expr} (h : RelSubst env Δ Γ ρ γ1 γ2) : RelSubst env Δ Γ ρ γ2 γ2 :=
  (h.symm hClosed).left_refl hClosed

theorem RelSubst.weaken {env : Env} (hClosed : EnvClosed env) {Δ Δ' Γ : Ctx} {k : Nat}
    {ρ : EnvCPO.α} {γ1 γ2 : Nat → Expr}
    (hExt : ExtCtx Δ k Δ') (hwf' : CtxWF env Δ')
    (h : RelSubst env Δ Γ ρ γ1 γ2) :
    RelSubst env Δ' Γ ρ (liftSubst k γ1) (liftSubst k γ2) := by
  induction h with
  | nil _ ρ γ1 γ2 => exact .nil hwf' ρ _ _
  | @cons Γ A ρ γ1 γ2 v u1 u2 _ hpA hA12 hRA12 hu hpv hRu ih =>
    have h1 : liftSubst k (consSubst u1 γ1) = consSubst (lift u1 k 0) (liftSubst k γ1) := by
      funext i; cases i <;> rfl
    have h2 : liftSubst k (consSubst u2 γ2) = consSubst (lift u2 k 0) (liftSubst k γ2) := by
      funext i; cases i <;> rfl
    rw [h1, h2]
    have hLA1 : substs A (liftSubst k γ1) = lift (substs A γ1) k 0 := (lift_substs A γ1 k 0).symm
    have hLA2 : substs A (liftSubst k γ2) = lift (substs A γ2) k 0 := (lift_substs A γ2 k 0).symm
    refine .cons ih hpA ?_ ?_ ?_ hpv ?_
    · rw [hLA1, hLA2]; exact liftCongTy_ext hClosed hExt hwf' hA12
    · rw [hLA1, hLA2]; exact relTyInf_weaken hClosed hExt hwf' hRA12
    · rw [hLA1]; exact liftCong_ext hClosed hExt hwf' hu
    · rw [hLA1]; exact relTmInf_weaken hClosed hExt hwf' hRu

theorem substs_lift1_cons (e u : Expr) (γ : Nat → Expr) :
    substs (lift e 1 0) (consSubst u γ) = substs e γ := by
  rw [substs_lift]
  apply congrArg (substs e)
  funext i; simp [consSubst]

theorem RelSubst.lookup {env : Env} {Δ Γ : Ctx} {ρ : EnvCPO.α} {γ1 γ2 : Nat → Expr}
    (h : RelSubst env Δ Γ ρ γ1 γ2) :
    ∀ {i ty}, Γ.lookup i = some ty →
      pTy (eval env ρ ty) = eval env ρ ty ∧
      DefEqTy env Δ (substs ty γ1) (substs ty γ2) ∧
      DefEq env Δ (substs ty γ1) (γ1 i) (γ2 i) ∧
      RelTyInf env Δ (substs ty γ1) (substs ty γ2) (eval env ρ ty) ∧
      RelTmInf env Δ (substs ty γ1) (γ1 i) (γ2 i) (ρ i) := by
  induction h with
  | nil _ _ _ _ => intro i ty hlk; simp [Ctx.lookup] at hlk
  | @cons Γ A ρ γ1 γ2 v u1 u2 _ hpA hA12 hRA12 hu _ hRu ih =>
    intro i ty hlk
    cases i with
    | zero =>
      rw [ctx_lookup_push_zero] at hlk; injection hlk with hty; subst hty
      have hev : eval env (consEnv v ρ) (lift A 1 0) = eval env ρ A := by
        unfold eval; exact eval_lift1 A (deltaInf env) v ρ
      rw [hev, substs_lift1_cons, substs_lift1_cons]
      exact ⟨hpA, hA12, hu, hRA12, hRu⟩
    | succ j =>
      rw [ctx_lookup_push_succ] at hlk
      cases hlj : Γ.lookup j with
      | none => simp [hlj] at hlk
      | some ty0 =>
        simp only [hlj, Option.map_some, Option.some.injEq] at hlk; subst hlk
        have hev : eval env (consEnv v ρ) (lift ty0 1 0) = eval env ρ ty0 := by
          unfold eval; exact eval_lift1 ty0 (deltaInf env) v ρ
        rw [hev, substs_lift1_cons, substs_lift1_cons]
        exact ih hlj

theorem relTmInf_left_refl {env : Env} (hClosed : EnvClosed env) {ctx : Ctx}
    {T t1 t2 : Expr} {tv v : D}
    (hpT : pTy tv = tv) (hpV : pD tv v = v)
    (hTT : RelTyInf env ctx T T tv) (hEq : DefEq env ctx T t1 t2)
    (h : RelTmInf env ctx T t1 t2 v) : RelTmInf env ctx T t1 t1 v :=
  relTmInf_trans hClosed hpV hTT hEq (.symm hEq) h (relTmInf_symm hClosed hpT hpV hTT hEq h)

theorem relTmInf_right_refl {env : Env} (hClosed : EnvClosed env) {ctx : Ctx}
    {T t1 t2 : Expr} {tv v : D}
    (hpT : pTy tv = tv) (hpV : pD tv v = v)
    (hTT : RelTyInf env ctx T T tv) (hEq : DefEq env ctx T t1 t2)
    (h : RelTmInf env ctx T t1 t2 v) : RelTmInf env ctx T t2 t2 v :=
  relTmInf_trans hClosed hpV hTT (.symm hEq) hEq (relTmInf_symm hClosed hpT hpV hTT hEq h) h

private noncomputable def projTag1D (d : D) : D :=
  match unfoldD d with | .tag1 _ x => x | _ => botD

theorem weaken_ext_under3 {env : Env} (hClosed : EnvClosed env)
    {ctx ctx' : Ctx} {k : Nat} {a b c e ty : Expr}
    (hExt : ExtCtx ctx k ctx') (hwf' : CtxWF env ctx')
    (h : HasType env (((ctx.push a).push b).push c) e ty) :
    HasType env (((ctx'.push (lift a k 0)).push (lift b k 1)).push (lift c k 2))
      (lift e k 3) (lift ty k 3) :=
  weaken_hasType hClosed h (.push c (.push b (.push a (.zero hExt hwf'))))

theorem liftCong_ext_under3 {env : Env} (hClosed : EnvClosed env)
    {ctx ctx' : Ctx} {k : Nat} {a b c ty e1 e2 : Expr}
    (hExt : ExtCtx ctx k ctx') (hwf' : CtxWF env ctx')
    (h : DefEq env (((ctx.push a).push b).push c) ty e1 e2) :
    DefEq env (((ctx'.push (lift a k 0)).push (lift b k 1)).push (lift c k 2))
      (lift ty k 3) (lift e1 k 3) (lift e2 k 3) :=
  weaken_defEq hClosed h (.push c (.push b (.push a (.zero hExt hwf'))))

theorem lift_subst_zero (e u : Expr) (k : Nat) :
    lift (subst e u) k 0 = subst (lift e k 1) (lift u k 0) :=
  lift_subst e u k 0

theorem substAt_lift_var0 (e : Expr) : subst (lift e 1 1) (.var 0) = e := by
  rw [subst_eq_substs, substs_lift]
  have hfn : (fun i => if i ≥ 1 then consSubst (.var 0) Expr.var (i + 1) else consSubst (.var 0) Expr.var i) = Expr.var := by
    funext i; cases i <;> simp [consSubst]
  rw [hfn, substs_var]

theorem lift_substs_zero (e : Expr) (γ : Nat → Expr) (k : Nat) :
    substs e (liftSubst k γ) = lift (substs e γ) k 0 :=
  (lift_substs e γ k 0).symm

theorem subst_lift_app_var0 (m f u : Expr) (k2 : Nat) :
    subst (lift (subst (lift m 1 1) (.app (lift f 1 0) (.var 0))) k2 1) u =
      subst (lift m k2 1) (.app (lift f k2 0) u) := by
  rw [subst_eq_substs, subst_eq_substs, subst_eq_substs, lift_substs,
    substs_comp, substs_lift, substs_lift]
  apply congrArg (substs m); funext i
  cases i with
  | zero =>
    simp only [show ¬(0 ≥ 1) by omega, ↓reduceIte, consSubst, liftSubstAt]
    have hl : lift (.app (lift f 1 0) (.var 0)) k2 1 = .app (lift (lift f 1 0) k2 1) (.var 0) := by
      cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift]
    rw [hl]; simp only [substs, consSubst]
    rw [lift_lift_comm f 1 k2 0 0 (Nat.le_refl 0), substs_lift]
    have hfn : (fun j => if j ≥ 0 then consSubst u Expr.var (j + 1) else consSubst u Expr.var j) = Expr.var := by
      funext j; simp [consSubst]
    rw [hfn, substs_var]
  | succ j =>
    cases k2 with
    | zero => simp [lift_zero, consSubst, liftSubstAt, substs]
    | succ k' =>
      simp [consSubst, liftSubstAt, substs, lift]

theorem subst_substs_up (e u : Expr) (γ : Nat → Expr) :
    subst (substs e (upSubst γ)) u = substs e (consSubst u γ) := by
  rw [subst_eq_substs, substs_comp]
  apply congrArg (substs e); funext i
  cases i with
  | zero => rfl
  | succ j =>
    simp only [upSubst, consSubst, liftSubst]
    rw [substs_lift]
    have hfn : (fun k => if k ≥ 0 then consSubst u Expr.var (k + 1) else consSubst u Expr.var k) = Expr.var := by
      funext k; simp [consSubst]
    rw [hfn, substs_var]

theorem subst2_substs_up2_eq (e u1 u0 : Expr) (γ : Nat → Expr) :
    subst2 (substs e (upSubst (upSubst γ))) u1 u0 = substs e (consSubst u0 (consSubst u1 γ)) :=
  subst2_substs_up2 e u1 u0 γ

private theorem substAt_substs_up_aux (e : Expr) : ∀ (n : Nat) (val : Expr) (γ : Nat → Expr),
    substAt (substs e (upSubstN (n + 1) γ)) val n = substs e (upSubstN n (consSubst val γ)) := by
  induction e with
  | var i =>
    intro n val γ
    by_cases hlt : i < n
    · have h1 : upSubstN (n + 1) γ i = .var i := by
        induction n generalizing i with
        | zero => omega
        | succ m ih =>
          cases i with
          | zero => rfl
          | succ j =>
            change lift (upSubstN (m + 1) γ j) 1 0 = .var (j + 1)
            rw [ih j (by omega)]; simp [lift]
      have h2 : upSubstN n (consSubst val γ) i = .var i := by
        clear h1
        induction n generalizing i with
        | zero => omega
        | succ m ih =>
          cases i with
          | zero => rfl
          | succ j =>
            change lift (upSubstN m (consSubst val γ) j) 1 0 = .var (j + 1)
            rw [ih j (by omega)]; simp [lift]
      simp only [substs, h1, h2, substAt, show (i == n) = false from beq_false_of_ne (by omega),
        show ¬ (i > n) by omega, ↓reduceIte, Bool.false_eq_true]
    · by_cases heq : i = n
      · subst heq
        have h1 : upSubstN (i + 1) γ i = .var i := by
          clear hlt
          induction i with
          | zero => rfl
          | succ m ih =>
            change lift (upSubstN (m + 1) γ m) 1 0 = .var (m + 1)
            rw [ih]; simp [lift]
        have h2 : upSubstN i (consSubst val γ) i = lift val i 0 := by
          clear hlt h1
          induction i with
          | zero => simp [upSubstN, consSubst, lift_zero]
          | succ m ih =>
            change lift (upSubstN m (consSubst val γ) m) 1 0 = lift val (m + 1) 0
            rw [ih]; exact lift_lift val m 1 0 0 (Nat.le_refl 0) (by omega)
        simp only [substs, h1, h2, substAt, beq_self_eq_true, ↓reduceIte]
      · have hgt : i > n := by omega
        obtain ⟨k, rfl⟩ : ∃ k, i = k + (n + 1) := ⟨i - (n + 1), by omega⟩
        have h1 : ∀ m, upSubstN m γ (k + m) = lift (γ k) m 0 := by
          intro m; induction m with
          | zero => simp [upSubstN, lift_zero]
          | succ m ih =>
            rw [show k + (m + 1) = (k + m) + 1 by omega]
            change lift (upSubstN m γ (k + m)) 1 0 = lift (γ k) (m + 1) 0
            rw [ih]; exact lift_lift (γ k) m 1 0 0 (Nat.le_refl 0) (by omega)
        have h2 : ∀ m, upSubstN m (consSubst val γ) (k + 1 + m) = lift (γ k) m 0 := by
          intro m; induction m with
          | zero => simp [upSubstN, consSubst, lift_zero]
          | succ m ih =>
            rw [show k + 1 + (m + 1) = (k + 1 + m) + 1 by omega]
            change lift (upSubstN m (consSubst val γ) (k + 1 + m)) 1 0 = lift (γ k) (m + 1) 0
            rw [ih]; exact lift_lift (γ k) m 1 0 0 (Nat.le_refl 0) (by omega)
        have h1' := h1 (n + 1)
        have h2' := h2 n; rw [show k + 1 + n = k + (n + 1) by omega] at h2'
        simp only [substs, h1', h2']
        exact substAt_lift_same (γ k) val (n + 1) n 0 (by omega) (by omega)
  | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
    intro _ _ _; rfl
  | pi a b iha ihb | lam a b iha ihb | sigma a b iha ihb | w a b iha ihb | wf _ a b iha ihb =>
    intro n val γ; simp only [substs, substAt, iha n val γ]
    exact congrArg _ (ihb (n + 1) val γ)
  | app a b iha ihb | sum a b iha ihb | refl a b iha ihb | sRefl a b iha ihb | mkSquash a b iha ihb =>
    intro n val γ; simp only [substs, substAt, iha n val γ, ihb n val γ]
  | fst a iha | snd a iha | succ a iha | squash a iha | unsquashEmpty a iha =>
    intro n val γ; simp only [substs, substAt, iha n val γ]
  | elimEmpty a b iha ihb | elimSEmpty a b iha ihb =>
    intro n val γ; simp only [substs, substAt, ihb n val γ]
    have ha : substAt (substs a (upSubst (upSubstN (n + 1) γ))) val (n + 1) = substs a (upSubst (upSubstN n (consSubst val γ))) := iha (n + 1) val γ
    rw [ha]
  | inl a b c iha ihb ihc | inr a b c iha ihb ihc | id a b c iha ihb ihc | sEq a b c iha ihb ihc =>
    intro n val γ; simp only [substs, substAt, iha n val γ, ihb n val γ, ihc n val γ]
  | pair a b c d iha ihb ihc ihd =>
    intro n val γ; simp only [substs, substAt, iha n val γ, ihc n val γ, ihd n val γ]
    exact congrArg (fun x => Expr.pair _ x _ _) (ihb (n + 1) val γ)
  | case a b c d iha ihb ihc ihd =>
    intro n val γ; simp only [substs, substAt, ihd n val γ]
    have ha : substAt (substs a (upSubst (upSubstN (n + 1) γ))) val (n + 1) = substs a (upSubst (upSubstN n (consSubst val γ))) := iha (n + 1) val γ
    have hb : substAt (substs b (upSubst (upSubstN (n + 1) γ))) val (n + 1) = substs b (upSubst (upSubstN n (consSubst val γ))) := ihb (n + 1) val γ
    have hc : substAt (substs c (upSubst (upSubstN (n + 1) γ))) val (n + 1) = substs c (upSubst (upSubstN n (consSubst val γ))) := ihc (n + 1) val γ
    rw [ha, hb, hc]
  | elimNat a b c d iha ihb ihc ihd =>
    intro n val γ; simp only [substs, substAt, ihb n val γ, ihd n val γ]
    have ha : substAt (substs a (upSubst (upSubstN (n + 1) γ))) val (n + 1) = substs a (upSubst (upSubstN n (consSubst val γ))) := iha (n + 1) val γ
    have hc : substAt (substs c (upSubst (upSubst (upSubstN (n + 1) γ)))) val (n + 2) = substs c (upSubst (upSubst (upSubstN n (consSubst val γ)))) := ihc (n + 2) val γ
    rw [ha, hc]
  | j a b c iha ihb ihc =>
    intro n val γ; simp only [substs, substAt, ihb n val γ, ihc n val γ]
    have ha : substAt (substs a (upSubst (upSubst (upSubstN (n + 1) γ)))) val (n + 2) = substs a (upSubst (upSubst (upSubstN n (consSubst val γ)))) := iha (n + 2) val γ
    rw [ha]
  | elimSquash a b c iha ihb ihc =>
    intro n val γ; simp only [substs, substAt, ihc n val γ]
    have ha : substAt (substs a (upSubst (upSubstN (n + 1) γ))) val (n + 1) = substs a (upSubst (upSubstN n (consSubst val γ))) := iha (n + 1) val γ
    have hb : substAt (substs b (upSubst (upSubstN (n + 1) γ))) val (n + 1) = substs b (upSubst (upSubstN n (consSubst val γ))) := ihb (n + 1) val γ
    rw [ha, hb]
  | sup a b c d iha ihb ihc ihd | supf _ a b c d iha ihb ihc ihd =>
    intro n val γ; simp only [substs, substAt, iha n val γ, ihc n val γ, ihd n val γ]
    have hb : substAt (substs b (upSubst (upSubstN (n + 1) γ))) val (n + 1) = substs b (upSubst (upSubstN n (consSubst val γ))) := ihb (n + 1) val γ
    rw [hb]
  | elimW a b c iha ihb ihc | elimWf a b c iha ihb ihc =>
    intro n val γ; simp only [substs, substAt, ihc n val γ]
    have ha : substAt (substs a (upSubst (upSubstN (n + 1) γ))) val (n + 1) = substs a (upSubst (upSubstN n (consSubst val γ))) := iha (n + 1) val γ
    have hb : substAt (substs b (upSubst (upSubst (upSubst (upSubstN (n + 1) γ))))) val (n + 3) = substs b (upSubst (upSubst (upSubst (upSubstN n (consSubst val γ))))) := ihb (n + 3) val γ
    rw [ha, hb]

theorem subst3_substs_up3_eq (e u2 u1 u0 : Expr) (γ : Nat → Expr) :
    subst3 (substs e (upSubst (upSubst (upSubst γ)))) u2 u1 u0 =
      substs e (consSubst u0 (consSubst u1 (consSubst u2 γ))) := by
  unfold subst3
  have ha := substAt_substs_up_aux e 2 u2 γ; simp only [upSubstN] at ha
  have hb := substAt_substs_up_aux e 1 u1 (consSubst u2 γ); simp only [upSubstN] at hb
  rw [ha, hb, subst_substs_up]

theorem subst3_eq_substs (e u2 u1 u0 : Expr) :
    subst3 e u2 u1 u0 = substs e (consSubst u0 (consSubst u1 (consSubst u2 Expr.var))) := by
  have hup3 : upSubst (upSubst (upSubst Expr.var)) = Expr.var := by
    funext i; match i with | 0 | 1 | 2 => rfl | j + 3 => simp [upSubst, consSubst, liftSubst, lift]
  have h := subst3_substs_up3_eq e u2 u1 u0 Expr.var
  rwa [hup3, substs_var] at h

theorem subst_lift_substs_up (e u : Expr) (k : Nat) (γ : Nat → Expr) :
    subst (lift (substs e (upSubst γ)) k 1) u = substs e (consSubst u (liftSubst k γ)) := by
  rw [lift_substs, subst_eq_substs, substs_comp]
  apply congrArg (substs e); funext i
  cases i with
  | zero => simp [upSubst, liftSubstAt, lift, consSubst, substs]
  | succ j =>
    simp only [upSubst, liftSubstAt, liftSubst, consSubst]
    rw [lift_lift_comm (γ j) 1 k 0 0 (Nat.le_refl 0), substs_lift]
    have hfn : (fun m => if m ≥ 0 then consSubst u Expr.var (m + 1) else consSubst u Expr.var m) = Expr.var := by
      funext m; simp [consSubst]
    rw [hfn, substs_var]

theorem eval_closed_eq {env : Env} {e : Expr} (h : looseBvars e = 0) (ρ : EnvCPO.α) :
    eval env ρ e = eval env botEnv e :=
  eval_closed h (deltaInf env) ρ

theorem substs_closed_eq {e : Expr} (h : looseBvars e = 0) (γ : Nat → Expr) :
    substs e γ = e := by
  have hgen : ∀ (e : Expr) (n : Nat) (γ1 γ2 : Nat → Expr),
      looseBvars e ≤ n → (∀ i, i < n → γ1 i = γ2 i) → substs e γ1 = substs e γ2 := by
    have hup : ∀ {n : Nat} {γ1 γ2 : Nat → Expr},
        (∀ i, i < n → γ1 i = γ2 i) → ∀ i, i < n + 1 → upSubst γ1 i = upSubst γ2 i := by
      intro n γ1 γ2 h i hi; cases i with
      | zero => rfl
      | succ j => exact congrArg (fun e => lift e 1 0) (h j (by omega))
    intro e; induction e with
    | var i => intro n γ1 γ2 hle h; exact h i (by simp [looseBvars] at hle; omega)
    | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
      intro _ _ _ _ _; rfl
    | pi a b iha ihb | lam a b iha ihb | sigma a b iha ihb | w a b iha ihb | wf _ a b iha ihb =>
      intro n γ1 γ2 hle h; simp only [looseBvars] at hle
      simp only [substs, iha n γ1 γ2 (by omega) h, ihb (n + 1) _ _ (by omega) (hup h)]
    | app a b iha ihb | sum a b iha ihb | refl a b iha ihb | sRefl a b iha ihb | mkSquash a b iha ihb =>
      intro n γ1 γ2 hle h; simp only [looseBvars] at hle
      simp only [substs, iha n γ1 γ2 (by omega) h, ihb n γ1 γ2 (by omega) h]
    | fst a iha | snd a iha | succ a iha | squash a iha | unsquashEmpty a iha =>
      intro n γ1 γ2 hle h; simp only [looseBvars] at hle
      simp only [substs, iha n γ1 γ2 hle h]
    | elimEmpty a b iha ihb | elimSEmpty a b iha ihb =>
      intro n γ1 γ2 hle h; simp only [looseBvars] at hle
      simp only [substs, iha (n + 1) _ _ (by omega) (hup h), ihb n γ1 γ2 (by omega) h]
    | inl a b c iha ihb ihc | inr a b c iha ihb ihc | id a b c iha ihb ihc | sEq a b c iha ihb ihc =>
      intro n γ1 γ2 hle h; simp only [looseBvars] at hle
      simp only [substs, iha n γ1 γ2 (by omega) h, ihb n γ1 γ2 (by omega) h, ihc n γ1 γ2 (by omega) h]
    | pair a b c d iha ihb ihc ihd =>
      intro n γ1 γ2 hle h; simp only [looseBvars] at hle
      simp only [substs, iha n γ1 γ2 (by omega) h, ihb (n + 1) _ _ (by omega) (hup h),
        ihc n γ1 γ2 (by omega) h, ihd n γ1 γ2 (by omega) h]
    | case a b c d iha ihb ihc ihd =>
      intro n γ1 γ2 hle h; simp only [looseBvars] at hle
      simp only [substs, iha (n + 1) _ _ (by omega) (hup h), ihb (n + 1) _ _ (by omega) (hup h),
        ihc (n + 1) _ _ (by omega) (hup h), ihd n γ1 γ2 (by omega) h]
    | elimNat a b c d iha ihb ihc ihd =>
      intro n γ1 γ2 hle h; simp only [looseBvars] at hle
      simp only [substs, iha (n + 1) _ _ (by omega) (hup h), ihb n γ1 γ2 (by omega) h,
        ihc (n + 2) _ _ (by omega) (hup (hup h)), ihd n γ1 γ2 (by omega) h]
    | j a b c iha ihb ihc =>
      intro n γ1 γ2 hle h; simp only [looseBvars] at hle
      simp only [substs, iha (n + 2) _ _ (by omega) (hup (hup h)), ihb n γ1 γ2 (by omega) h, ihc n γ1 γ2 (by omega) h]
    | elimSquash a b c iha ihb ihc =>
      intro n γ1 γ2 hle h; simp only [looseBvars] at hle
      simp only [substs, iha (n + 1) _ _ (by omega) (hup h), ihb (n + 1) _ _ (by omega) (hup h), ihc n γ1 γ2 (by omega) h]
    | sup a b c d iha ihb ihc ihd | supf _ a b c d iha ihb ihc ihd =>
      intro n γ1 γ2 hle h; simp only [looseBvars] at hle
      simp only [substs, iha n γ1 γ2 (by omega) h, ihb (n + 1) _ _ (by omega) (hup h),
        ihc n γ1 γ2 (by omega) h, ihd n γ1 γ2 (by omega) h]
    | elimW a b c iha ihb ihc | elimWf a b c iha ihb ihc =>
      intro n γ1 γ2 hle h; simp only [looseBvars] at hle
      simp only [substs, iha (n + 1) _ _ (by omega) (hup h), ihb (n + 3) _ _ (by omega) (hup (hup (hup h))),
        ihc n γ1 γ2 (by omega) h]
  rw [hgen e 0 γ Expr.var (Nat.le_of_eq h) (fun _ hi => absurd hi (Nat.not_lt_zero _)), substs_var]

/-- Step-wise projection preservation for `elimNatHom_k`. -/
theorem pD_elimNat_k {env : Env} {ctx : Ctx} {m b st : Expr} {ρ : EnvCPO.α}
    (hρ : EnvSat env ctx ρ)
    (ihb : pD (eval env ρ (subst m .zero)) (eval env ρ b) = eval env ρ b)
    (hst : ∀ {ρ'}, EnvSat env ((ctx.push .nat).push m) ρ' →
      pD (eval env ρ' (subst (lift m 2 1) (.succ (.var 1)))) (eval env ρ' st) = eval env ρ' st) :
    ∀ k u, pD natD u = u →
      let stHom := (evalHom st).comp (extRawHom.comp ((extRawHom.comp ContHom.fst).pair ContHom.snd))
      pD (eval env (consEnv u ρ) m) ((elimNatHom_k (evalHom b) stHom k).fn ((deltaInf env, ρ), u)) =
        (elimNatHom_k (evalHom b) stHom k).fn ((deltaInf env, ρ), u) := by
  unfold eval at ihb; rw [eval_subst] at ihb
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
          have h := congrArg projTag1D hu
          simp [projTag1D, succD, unfold_fold] at h; exact h
        have hrec := ihk v hv
        have hsat : EnvSat env ((ctx.push .nat).push m)
            (consEnv ((elimNatHom_k (evalHom b)
              ((evalHom st).comp (extRawHom.comp ((extRawHom.comp ContHom.fst).pair ContHom.snd))) k).fn
              ((deltaInf env, ρ), v)) (consEnv v ρ)) :=
          envSat_cons (envSat_cons hρ hv) hrec
        have ihst := hst hsat
        unfold eval at ihst; rw [eval_subst, eval_lift] at ihst
        have hmt : (evalHom m).fn (deltaInf env, dropAt 1 2 (consEnv (foldD (RawF.tag1 .succ v))
            (consEnv ((elimNatHom_k (evalHom b)
              ((evalHom st).comp (extRawHom.comp ((extRawHom.comp ContHom.fst).pair ContHom.snd))) k).fn
              ((deltaInf env, ρ), v)) (consEnv v ρ)))) =
            (evalHom m).fn (deltaInf env, consEnv u ρ) := by
          apply congrArg (fun ρ' => (evalHom m).fn (deltaInf env, ρ')); funext i; cases i with
          | zero => exact hsu.symm
          | succ j => simp [dropAt, consEnv]
        simp only [evalHom, tag1Hom, evalVarHom, consEnv] at ihst
        rw [hmt] at ihst; exact ihst
      | _ => exact pD_bot_right _
    | _ => exact pD_bot_right _

/-- Step-wise projection preservation for `elimWHom_k`. -/
theorem pD_elimW_k {env : Env} {ctx : Ctx} {m st shape pos : Expr} {ρ : EnvCPO.α}
    (hρ : EnvSat env ctx ρ)
    (hst : ∀ {ρ'},
      EnvSat env (((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
        (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0))))) ρ' →
      pD (eval env ρ' (subst (lift m 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))))
         (eval env ρ' st) = eval env ρ' st) :
    ∀ k u, pD (eval env ρ (.w shape pos)) u = u →
      let stHom := (evalHom st).comp
        (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
          (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))
      pD (eval env (consEnv u ρ) m) ((elimWHom_k stHom k).fn ((deltaInf env, ρ), u)) =
        (elimWHom_k stHom k).fn ((deltaInf env, ρ), u) := by
  intro k; induction k with
  | zero => intro _ _; exact pD_bot_right _
  | succ k ihk =>
    intro u hu
    let stHom := (evalHom st).comp
      (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
        (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))
    change pD (eval env (consEnv u ρ) m) ((elimWStep (X := EvalCtx) stHom (elimWHom_k (X := EvalCtx) stHom k)).fn ((deltaInf env, ρ), u)) =
      (elimWStep (X := EvalCtx) stHom (elimWHom_k (X := EvalCtx) stHom k)).fn ((deltaInf env, ρ), u)
    simp only [elimWStep]
    cases hu' : unfoldD u with
    | fam t a g =>
      cases t with
      | sup =>
        have hW : eval env ρ (.w shape pos) =
            wD (eval env ρ shape) (((evalHom pos).comp (extEnvHom (evalHom shape))).curryLeft (deltaInf env, ρ)) := rfl
        have hpSup : u = supD' a (g.fn botD) ∧
            pD (eval env ρ shape) a = a ∧
            pD (piD (eval env (consEnv a ρ) pos) (ContHom.const Dom (eval env ρ (.w shape pos)))) (g.fn botD) = g.fn botD := by
          have huw := hu
          rw [hW, pD_eq_pDStep] at huw
          simp only [pDStep, wD, unfold_fold, hu'] at huw
          have ha_eq : pD (eval env ρ shape) a = a := by
            have h1 := congrArg (fun d => match unfoldD d with | .fam .sup x _ => x | _ => botD) huw
            simp only [hu', supD', unfold_fold] at h1; exact h1
          have hg_eq : g.fn botD =
              lamD (pDHom.comp ((ContHom.const Dom (eval env ρ (.w shape pos))).pair
                ((appDHom.curryLeft (g.fn botD)).comp (pDHom.curryLeft (eval env (consEnv a ρ) pos))))) := by
            have h1 := congrArg (fun d => match unfoldD d with | .fam .sup _ f => f.fn botD | _ => botD) huw
            simp only [hu', supD', unfold_fold, ContHom.const] at h1
            have h2 : lamD (pDHom.comp ((ContHom.const Dom (eval env ρ (.w shape pos))).pair
                ((appDHom.curryLeft (g.fn botD)).comp (pDHom.curryLeft (eval env (consEnv a ρ) pos))))) =
                lamD (pDHom.comp ((ContHom.const Dom (eval env ρ (.w shape pos))).pair
                  ((appDHom.curryLeft (g.fn botD)).comp (pDHom.curryLeft (eval env (consEnv (pD (eval env ρ shape) (pD (eval env ρ shape) a)) ρ) pos))))) := by
              apply congrArg lamD; apply ContHom.ext; intro x
              change pD (eval env ρ (.w shape pos)) (appD (g.fn botD) (pD (eval env (consEnv a ρ) pos) x)) =
                pD (eval env ρ (.w shape pos)) (appD (g.fn botD) (pD (eval env (consEnv (pD (eval env ρ shape) (pD (eval env ρ shape) a)) ρ) pos) x))
              rw [ha_eq, ha_eq]
            exact (h2.trans h1).symm
          refine ⟨?_, ha_eq, ?_⟩
          · rw [← huw]; unfold supD'; apply congrArg foldD
            have h1 := congrArg (fun d => match unfoldD d with | .fam .sup _ f => f.fn botD | _ => botD) huw
            simp only [hu', supD', unfold_fold, ContHom.const] at h1
            exact (congrArg (RawF.fam .sup · _) ha_eq).trans (congrArg (RawF.fam .sup a) (ContHom.ext fun _ => h1))
          · rw [pD_pi]; exact hg_eq.symm
        obtain ⟨hu_sup, ha_p, hg_p⟩ := hpSup
        have hsat1 : EnvSat env (ctx.push shape) (consEnv a ρ) := envSat_cons hρ ha_p
        have hpi_ev : eval env (consEnv a ρ) (.pi pos (lift (.w shape pos) 2 0)) =
            piD (eval env (consEnv a ρ) pos) (ContHom.const Dom (eval env ρ (.w shape pos))) := by
          simp only [eval, evalHom, famHom, piD]
          apply congrArg foldD; congr 1
          apply ContHom.ext; intro w
          change (evalHom (lift (.w shape pos) 2 0)).fn (deltaInf env, consEnv (pD _ w) (consEnv a ρ)) = _
          rw [eval_lift]; apply congrArg (fun ρ' => (evalHom (.w shape pos)).fn (deltaInf env, ρ'))
          funext i; simp [dropAt, consEnv]
        have hsat2 : EnvSat env ((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0)))
            (consEnv (g.fn botD) (consEnv a ρ)) :=
          envSat_cons hsat1 (by rw [hpi_ev]; exact hg_p)
        let ihF : ContHom Dom Dom :=
          (elimWHom_k stHom k).comp ((ContHom.const Dom (deltaInf env, ρ)).pair (appDHom.curryLeft (g.fn botD)))
        have hih_p : pD (eval env (consEnv (g.fn botD) (consEnv a ρ))
            (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0))))) (lamD ihF) = lamD ihF := by
          have hdom : eval env (consEnv (g.fn botD) (consEnv a ρ)) (lift pos 1 0) = eval env (consEnv a ρ) pos := by
            unfold eval; exact eval_lift1 pos (deltaInf env) (g.fn botD) (consEnv a ρ)
          rw [show eval env (consEnv (g.fn botD) (consEnv a ρ))
              (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))) =
              piD (eval env (consEnv a ρ) pos)
                (((evalHom (subst (lift m 3 1) (.app (.var 1) (.var 0)))).comp
                  (extEnvHom (evalHom (lift pos 1 0)))).curryLeft (deltaInf env, consEnv (g.fn botD) (consEnv a ρ))) from by
            change piD (eval env (consEnv (g.fn botD) (consEnv a ρ)) (lift pos 1 0)) _ = _
            rw [hdom]]
          rw [pD_pi]
          apply congrArg lamD; apply ContHom.ext; intro w
          change pD _ (appD (lamD ihF) (pD (eval env (consEnv a ρ) pos) w)) = ihF.fn w
          rw [appD_lamD]
          have hw_app : appD (g.fn botD) (pD (eval env (consEnv a ρ) pos) w) = appD (g.fn botD) w := by
            have h1 := congrArg (fun d => appD d w) hg_p; rw [pD_pi, appD_lamD] at h1
            have h2 : pD (eval env ρ (.w shape pos)) (appD (g.fn botD) (pD (eval env (consEnv a ρ) pos) w)) = appD (g.fn botD) w := h1
            have h3 := congrArg (fun d => appD d (pD (eval env (consEnv a ρ) pos) w)) hg_p
            rw [pD_pi, appD_lamD] at h3
            change pD (eval env ρ (.w shape pos)) (appD (g.fn botD) (pD (eval env (consEnv a ρ) pos) (pD (eval env (consEnv a ρ) pos) w))) = _ at h3
            rw [pD_idem] at h3
            exact h3.symm.trans h2
          have hw_p : pD (eval env ρ (.w shape pos)) (appD (g.fn botD) w) = appD (g.fn botD) w := by
            have h1 := congrArg (fun d => appD d w) hg_p; rw [pD_pi, appD_lamD] at h1
            change pD (eval env ρ (.w shape pos)) (appD (g.fn botD) (pD (eval env (consEnv a ρ) pos) w)) = _ at h1
            rw [hw_app] at h1; exact h1
          have hcod : eval env (consEnv (pD (eval env (consEnv a ρ) pos) w) (consEnv (g.fn botD) (consEnv a ρ)))
              (subst (lift m 3 1) (.app (.var 1) (.var 0))) =
              eval env (consEnv (appD (g.fn botD) w) ρ) m := by
            unfold eval; rw [eval_subst, eval_lift]
            apply congrArg (fun ρ' => (evalHom m).fn (deltaInf env, ρ'))
            funext i; cases i with
            | zero =>
              simp only [consEnv, evalHom, ContHom.comp, ContHom.pair, evalVarHom]
              exact hw_app
            | succ j => simp [dropAt, consEnv]
          change pD (eval env (consEnv (pD (eval env (consEnv (g.fn botD) (consEnv a ρ)) (lift pos 1 0)) (pD (eval env (consEnv a ρ) pos) w)) (consEnv (g.fn botD) (consEnv a ρ)))
              (subst (lift m 3 1) (.app (.var 1) (.var 0))))
              ((elimWHom_k stHom k).fn ((deltaInf env, ρ), appD (g.fn botD) (pD (eval env (consEnv a ρ) pos) w))) =
              (elimWHom_k stHom k).fn ((deltaInf env, ρ), appD (g.fn botD) w)
          rw [hdom, pD_idem, hcod, hw_app]; exact ihk (appD (g.fn botD) w) hw_p
        have hsat3 := envSat_cons hsat2 hih_p
        have ihst := hst hsat3
        have hsup_ev : eval env (consEnv (lamD ihF) (consEnv (g.fn botD) (consEnv a ρ)))
            (subst (lift m 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) =
            eval env (consEnv u ρ) m := by
          unfold eval; rw [eval_subst, eval_lift]
          apply congrArg (fun ρ' => (evalHom m).fn (deltaInf env, ρ'))
          funext i; cases i with
          | zero =>
            change supD' a (g.fn botD) = u; exact hu_sup.symm
          | succ j => simp [dropAt, consEnv]
        rw [hsup_ev] at ihst; exact ihst
      | _ => exact pD_bot_right _
    | _ => exact pD_bot_right _

/-- Step-wise projection preservation for `elimWfHom_k`. -/
theorem pD_elimWf_k {env : Env} {ctx : Ctx} {l : Level} {m st shape arity : Expr} {ρ : EnvCPO.α}
    (hρ : EnvSat env ctx ρ)
    (hst : ∀ {ρ'},
      EnvSat env (((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
        (.pi (mkFin (lift arity 1 0))
          (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0))))) ρ' →
      pD (eval env ρ' (subst (lift m 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))))
         (eval env ρ' st) = eval env ρ' st) :
    ∀ k u, pD (eval env ρ (.wf l shape arity)) u = u →
      let stHom := (evalHom st).comp
        (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
          (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))
      pD (eval env (consEnv u ρ) m) ((elimWfHom_k stHom k).fn ((deltaInf env, ρ), u)) =
        (elimWfHom_k stHom k).fn ((deltaInf env, ρ), u) := by
  intro k; induction k with
  | zero => intro _ _; exact pD_bot_right _
  | succ k ihk =>
    intro u hu
    let stHom := (evalHom st).comp
      (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
        (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))
    change pD (eval env (consEnv u ρ) m) ((elimWfStep (X := EvalCtx) stHom (elimWfHom_k (X := EvalCtx) stHom k)).fn ((deltaInf env, ρ), u)) =
      (elimWfStep (X := EvalCtx) stHom (elimWfHom_k (X := EvalCtx) stHom k)).fn ((deltaInf env, ρ), u)
    simp only [elimWfStep]
    cases hu' : unfoldD u with
    | tri t xd a cs =>
      cases t with
      | supf =>
        have hWf : eval env ρ (.wf l shape arity) =
            wfD l (eval env ρ shape) (((evalHom arity).comp (extEnvHom (evalHom shape))).curryLeft (deltaInf env, ρ)) := rfl
        have hpSupf : u = supfD a cs ∧
            pD (eval env ρ shape) a = a ∧
            pD (vecD l (eval env ρ (.wf l shape arity)) (eval env (consEnv a ρ) arity)) cs = cs := by
          have huw := hu
          rw [hWf, pD_eq_pDStep] at huw
          simp only [pDStep, wfD, unfold_fold, hu'] at huw
          have ha_eq : pD (eval env ρ shape) a = a := by
            have h1 := congrArg (fun d => match unfoldD d with | .tri .supf _ x _ => x | _ => botD) huw
            simp only [hu', supfD, unfold_fold] at h1; exact h1
          have hcs_eq : pD (vecD l (eval env ρ (.wf l shape arity)) (eval env (consEnv a ρ) arity)) cs = cs := by
            have h1 := congrArg (fun d => match unfoldD d with | .tri .supf _ _ c => c | _ => botD) huw
            simp only [hu', supfD, unfold_fold] at h1
            change pD (vecD l (eval env ρ (.wf l shape arity)) (eval env (consEnv (pD (eval env ρ shape) (pD (eval env ρ shape) a)) ρ) arity)) cs = cs at h1
            rw [ha_eq, ha_eq] at h1; exact h1
          refine ⟨?_, ha_eq, hcs_eq⟩
          rw [← huw]; unfold supfD; apply congrArg foldD
          have h1 := congrArg (fun d => match unfoldD d with | .tri .supf _ _ c => c | _ => botD) huw
          simp only [hu', supfD, unfold_fold] at h1
          exact (congrArg (RawF.tri .supf botD · _) ha_eq).trans (congrArg (RawF.tri .supf botD a) h1)
        obtain ⟨hu_supf, ha_p, hcs_p⟩ := hpSupf
        have hsat1 : EnvSat env (ctx.push shape) (consEnv a ρ) := envSat_cons hρ ha_p
        have hvec_ev : eval env (consEnv a ρ) (mkVec l (lift (.wf l shape arity) 1 0) arity) =
            vecD l (eval env ρ (.wf l shape arity)) (eval env (consEnv a ρ) arity) := by
          unfold eval; rw [eval_mkVec, eval_lift1]
        have hsat2 : EnvSat env ((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity))
            (consEnv cs (consEnv a ρ)) :=
          envSat_cons hsat1 (by rw [hvec_ev]; exact hcs_p)
        let ihF : ContHom Dom Dom :=
          (elimWfHom_k stHom k).comp ((ContHom.const Dom (deltaInf env, ρ)).pair (nthNoLenHom.curryLeft cs))
        have hih_p : pD (eval env (consEnv cs (consEnv a ρ))
            (.pi (mkFin (lift arity 1 0))
              (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))))
            (lamD ihF) = lamD ihF := by
          have hdom : eval env (consEnv cs (consEnv a ρ)) (mkFin (lift arity 1 0)) =
              finD (eval env (consEnv a ρ) arity) := by
            unfold eval; rw [eval_mkFin, eval_lift1]
          rw [show eval env (consEnv cs (consEnv a ρ))
              (.pi (mkFin (lift arity 1 0))
                (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))) =
              piD (finD (eval env (consEnv a ρ) arity))
                (((evalHom (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))).comp
                  (extEnvHom (evalHom (mkFin (lift arity 1 0))))).curryLeft (deltaInf env, consEnv cs (consEnv a ρ))) from by
            change piD (eval env (consEnv cs (consEnv a ρ)) (mkFin (lift arity 1 0))) _ = _
            rw [hdom]]
          rw [pD_pi]
          apply congrArg lamD; apply ContHom.ext; intro w
          change pD _ (appD (lamD ihF) (pD (finD (eval env (consEnv a ρ) arity)) w)) = ihF.fn w
          rw [appD_lamD]
          have hnth_p1 : nthNoLen cs (pD (finD (eval env (consEnv a ρ) arity)) w) = nthNoLen cs w :=
            nthNoLen_pD_finD l (eval env ρ (.wf l shape arity)) (eval env (consEnv a ρ) arity) cs w hcs_p
          have hnth_p2 : pD (eval env ρ (.wf l shape arity)) (nthNoLen cs w) = nthNoLen cs w :=
            pD_nthNoLen l (eval env ρ (.wf l shape arity)) (eval env (consEnv a ρ) arity) cs w hcs_p
          have hcod : eval env (consEnv (pD (finD (eval env (consEnv a ρ) arity)) w) (consEnv cs (consEnv a ρ)))
              (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0))) =
              eval env (consEnv (nthNoLen cs w) ρ) m := by
            unfold eval; rw [eval_subst, eval_lift]
            apply congrArg (fun ρ' => (evalHom m).fn (deltaInf env, ρ'))
            funext i; cases i with
            | zero =>
              simp only [consEnv]
              have hwf3 : (evalHom (lift (.wf l shape arity) 3 0)).fn (deltaInf env,
                  consEnv (pD (finD (eval env (consEnv a ρ) arity)) w) (consEnv cs (consEnv a ρ))) =
                  eval env ρ (.wf l shape arity) := by
                rw [eval_lift]; apply congrArg (fun ρ' => (evalHom (.wf l shape arity)).fn (deltaInf env, ρ'))
                funext j; simp [dropAt, consEnv]
              have har2 : (evalHom (lift arity 2 0)).fn (deltaInf env,
                  consEnv (pD (finD (eval env (consEnv a ρ) arity)) w) (consEnv cs (consEnv a ρ))) =
                  eval env (consEnv a ρ) arity := by
                rw [eval_lift]; apply congrArg (fun ρ' => (evalHom arity).fn (deltaInf env, ρ'))
                funext j; simp [dropAt, consEnv]
              rw [eval_mkNth_eq_nthNoLen l _ _ _ _ _ _ (by
                change pD (vecD l ((evalHom (lift (.wf l shape arity) 3 0)).fn (deltaInf env, consEnv (pD (finD (eval env (consEnv a ρ) arity)) w) (consEnv cs (consEnv a ρ))))
                  ((evalHom (lift arity 2 0)).fn (deltaInf env, consEnv (pD (finD (eval env (consEnv a ρ) arity)) w) (consEnv cs (consEnv a ρ))))) cs = cs
                rw [hwf3, har2]; exact hcs_p)]
              exact hnth_p1
            | succ j => simp [dropAt, consEnv]
          change pD (eval env (consEnv (pD (eval env (consEnv cs (consEnv a ρ)) (mkFin (lift arity 1 0))) (pD (finD (eval env (consEnv a ρ) arity)) w)) (consEnv cs (consEnv a ρ)))
              (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0))))
              ((elimWfHom_k stHom k).fn ((deltaInf env, ρ), nthNoLen cs (pD (finD (eval env (consEnv a ρ) arity)) w))) =
              (elimWfHom_k stHom k).fn ((deltaInf env, ρ), nthNoLen cs w)
          rw [hdom, pD_idem, hcod, hnth_p1]; exact ihk (nthNoLen cs w) hnth_p2
        have hsat3 := envSat_cons hsat2 hih_p
        have ihst := hst hsat3
        have hsupf_ev : eval env (consEnv (lamD ihF) (consEnv cs (consEnv a ρ)))
            (subst (lift m 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) =
            eval env (consEnv u ρ) m := by
          unfold eval; rw [eval_subst, eval_lift]
          apply congrArg (fun ρ' => (evalHom m).fn (deltaInf env, ρ'))
          funext i; cases i with
          | zero =>
            simp only [consEnv, evalHom, triHom, ContHom.bot, ContHom.const, evalVarHom, hu_supf, supfD]
            rfl
          | succ j => simp [dropAt, consEnv]
        rw [hsupf_ev] at ihst; exact ihst
      | _ => exact pD_bot_right _
    | _ => exact pD_bot_right _

-- ============================================================================
-- Section 3: Standalone Fundamental-Lemma Helpers (Formers, Intros, Eliminators)
-- ============================================================================

/-- Type-former helper for `Pi` (used by `HasType.pi`, `DefEq.congPi`, `DefEqTy.topPi`). -/
theorem fund_pi_aux {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx}
    {ρ : EnvCPO.α} {γ1 γ2 : Nat → Expr}
    (hSub : RelSubst env Δ Γ ρ γ1 γ2)
    {d1 d2 c1 c2 : Expr}
    (hpd : pTy (eval env ρ d1) = eval env ρ d1)
    (hd1_12 : DefEqTy env Δ (substs d1 γ1) (substs d1 γ2))
    (hRd1_12 : RelTyInf env Δ (substs d1 γ1) (substs d1 γ2) (eval env ρ d1))
    (hdEq : DefEqTy env Δ (substs d1 γ1) (substs d2 γ2))
    (hRd : RelTyInf env Δ (substs d1 γ1) (substs d2 γ2) (eval env ρ d1))
    (hcEq : DefEqTy env (Δ.push (substs d1 γ1)) (substs c1 (upSubst γ1)) (substs c2 (upSubst γ2)))
    (hPiEq : DefEqTy env Δ (.pi (substs d1 γ1) (substs c1 (upSubst γ1))) (.pi (substs d2 γ2) (substs c2 (upSubst γ2))))
    (hRc : ∀ {Δ'} {ρ' : EnvCPO.α} {γ1' γ2' : Nat → Expr},
      RelSubst env Δ' (Γ.push d1) ρ' γ1' γ2' →
      RelTyInf env Δ' (substs c1 γ1') (substs c2 γ2') (eval env ρ' c1)) :
    RelTyInf env Δ (.pi (substs d1 γ1) (substs c1 (upSubst γ1)))
      (.pi (substs d2 γ2) (substs c2 (upSubst γ2))) (eval env ρ (.pi d1 c1)) := by
  have hpi : eval env ρ (.pi d1 c1) =
      piD (eval env ρ d1) (((evalHom c1).comp (extEnvHom (evalHom d1))).curryLeft (deltaInf env, ρ)) := rfl
  rw [hpi]; apply relTyInf_pi_iff.mpr
  refine ⟨substs d1 γ1, substs c1 (upSubst γ1), substs d2 γ2, substs c2 (upSubst γ2),
    ⟨.refl _, hPiEq.isType_left⟩, ⟨.refl _, hPiEq.isType_right⟩,
    hPiEq, hdEq, hcEq, hRd, ?_⟩
  intro k ctx' hExt hwf' u1 u2 w hu hru
  have hSub' := hSub.weaken hClosed hExt hwf'
  have hLA1 : substs d1 (liftSubst k γ1) = lift (substs d1 γ1) k 0 := (lift_substs d1 γ1 k 0).symm
  have hLA2 : substs d1 (liftSubst k γ2) = lift (substs d1 γ2) k 0 := (lift_substs d1 γ2 k 0).symm
  have hSubC : RelSubst env ctx' (Γ.push d1) (consEnv (pD (eval env ρ d1) w) ρ)
      (consSubst u1 (liftSubst k γ1)) (consSubst u2 (liftSubst k γ2)) := by
    refine .cons hSub' hpd ?_ ?_ ?_ (pD_idem _ w) ?_
    · rw [hLA1, hLA2]; exact liftCongTy_ext hClosed hExt hwf' hd1_12
    · rw [hLA1, hLA2]; exact relTyInf_weaken hClosed hExt hwf' hRd1_12
    · rw [hLA1]; exact hu
    · rw [hLA1]; exact relTmInf_mono (pD_defl _ w) hru
  have hc := hRc hSubC
  rw [subst_lift_substs_up c1 u1 k γ1, subst_lift_substs_up c2 u2 k γ2]
  exact hc

/-- Type-former helper for `Sigma` (used by `HasType.sigma`, `DefEq.congSigma`). -/
theorem fund_sigma_aux {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx}
    {ρ : EnvCPO.α} {γ1 γ2 : Nat → Expr}
    (hSub : RelSubst env Δ Γ ρ γ1 γ2)
    {d1 d2 c1 c2 : Expr}
    (hpd : pTy (eval env ρ d1) = eval env ρ d1)
    (hd1_12 : DefEqTy env Δ (substs d1 γ1) (substs d1 γ2))
    (hRd1_12 : RelTyInf env Δ (substs d1 γ1) (substs d1 γ2) (eval env ρ d1))
    (hdEq : DefEqTy env Δ (substs d1 γ1) (substs d2 γ2))
    (hRd : RelTyInf env Δ (substs d1 γ1) (substs d2 γ2) (eval env ρ d1))
    (hcEq : DefEqTy env (Δ.push (substs d1 γ1)) (substs c1 (upSubst γ1)) (substs c2 (upSubst γ2)))
    (hSigEq : DefEqTy env Δ (.sigma (substs d1 γ1) (substs c1 (upSubst γ1))) (.sigma (substs d2 γ2) (substs c2 (upSubst γ2))))
    (hRc : ∀ {Δ'} {ρ' : EnvCPO.α} {γ1' γ2' : Nat → Expr},
      RelSubst env Δ' (Γ.push d1) ρ' γ1' γ2' →
      RelTyInf env Δ' (substs c1 γ1') (substs c2 γ2') (eval env ρ' c1)) :
    RelTyInf env Δ (.sigma (substs d1 γ1) (substs c1 (upSubst γ1)))
      (.sigma (substs d2 γ2) (substs c2 (upSubst γ2))) (eval env ρ (.sigma d1 c1)) := by
  have hsig : eval env ρ (.sigma d1 c1) =
      sigmaD (eval env ρ d1) (((evalHom c1).comp (extEnvHom (evalHom d1))).curryLeft (deltaInf env, ρ)) := rfl
  rw [hsig]; apply relTyInf_sigma_iff.mpr
  refine ⟨substs d1 γ1, substs c1 (upSubst γ1), substs d2 γ2, substs c2 (upSubst γ2),
    ⟨.refl _, hSigEq.isType_left⟩, ⟨.refl _, hSigEq.isType_right⟩,
    hSigEq, hdEq, hcEq, hRd, ?_⟩
  intro k ctx' hExt hwf' u1 u2 w hu hru
  have hSub' := hSub.weaken hClosed hExt hwf'
  have hLA1 : substs d1 (liftSubst k γ1) = lift (substs d1 γ1) k 0 := (lift_substs d1 γ1 k 0).symm
  have hLA2 : substs d1 (liftSubst k γ2) = lift (substs d1 γ2) k 0 := (lift_substs d1 γ2 k 0).symm
  have hSubC : RelSubst env ctx' (Γ.push d1) (consEnv (pD (eval env ρ d1) w) ρ)
      (consSubst u1 (liftSubst k γ1)) (consSubst u2 (liftSubst k γ2)) := by
    refine .cons hSub' hpd ?_ ?_ ?_ (pD_idem _ w) ?_
    · rw [hLA1, hLA2]; exact liftCongTy_ext hClosed hExt hwf' hd1_12
    · rw [hLA1, hLA2]; exact relTyInf_weaken hClosed hExt hwf' hRd1_12
    · rw [hLA1]; exact hu
    · rw [hLA1]; exact relTmInf_mono (pD_defl _ w) hru
  have hc := hRc hSubC
  rw [subst_lift_substs_up c1 u1 k γ1, subst_lift_substs_up c2 u2 k γ2]
  exact hc

/-- Type-former helper for `W` (used by `HasType.w`, `DefEq.congW`). -/
theorem fund_w_aux {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx} {l1 l2 : Level}
    {ρ : EnvCPO.α} {γ1 γ2 : Nat → Expr}
    (hSub : RelSubst env Δ Γ ρ γ1 γ2)
    {s1 s2 p1 p2 : Expr}
    (hps : pTy (eval env ρ s1) = eval env ρ s1)
    (hs1_12 : DefEqTy env Δ (substs s1 γ1) (substs s1 γ2))
    (hRs1_12 : RelTyInf env Δ (substs s1 γ1) (substs s1 γ2) (eval env ρ s1))
    (hsEq : DefEq env Δ (.sort l1) (substs s1 γ1) (substs s2 γ2))
    (hRs : RelTyInf env Δ (substs s1 γ1) (substs s2 γ2) (eval env ρ s1))
    (hpEq : DefEq env (Δ.push (substs s1 γ1)) (.sort l2) (substs p1 (upSubst γ1)) (substs p2 (upSubst γ2)))
    (hp2 : HasType env (Δ.push (substs s2 γ2)) (substs p2 (upSubst γ2)) (.sort l2))
    (hRp : ∀ {Δ'} {ρ' : EnvCPO.α} {γ1' γ2' : Nat → Expr},
      RelSubst env Δ' (Γ.push s1) ρ' γ1' γ2' →
      RelTyInf env Δ' (substs p1 γ1') (substs p2 γ2') (eval env ρ' p1)) :
    RelTyInf env Δ (.w (substs s1 γ1) (substs p1 (upSubst γ1)))
      (.w (substs s2 γ2) (substs p2 (upSubst γ2))) (eval env ρ (.w s1 p1)) := by
  have hw : eval env ρ (.w s1 p1) =
      wD (eval env ρ s1) (((evalHom p1).comp (extEnvHom (evalHom s1))).curryLeft (deltaInf env, ρ)) := rfl
  have hWEq : DefEq env Δ (.sort (max l1 l2))
      (.w (substs s1 γ1) (substs p1 (upSubst γ1))) (.w (substs s2 γ2) (substs p2 (upSubst γ2))) :=
    .congW hsEq hpEq hp2
  rw [hw]; apply relTyInf_w_iff.mpr
  refine ⟨substs s1 γ1, substs p1 (upSubst γ1), substs s2 γ2, substs p2 (upSubst γ2),
    ⟨.refl _, (DefEqTy.ofSort hWEq).isType_left⟩, ⟨.refl _, (DefEqTy.ofSort hWEq).isType_right⟩,
    DefEqTy.ofSort hWEq, DefEqTy.ofSort hsEq, DefEqTy.ofSort hpEq, ?_, ?_, hRs, ?_⟩
  · intro k ctx' hExt hwf' u1 u2 hu
    have hps' : DefEq env (ctx'.push (lift (substs s1 γ1) k 0)) (.sort l2)
        (lift (substs p1 (upSubst γ1)) k 1) (lift (substs p2 (upSubst γ2)) k 1) := by
      simpa [lift] using liftCong_ext_under1 hClosed hExt hwf' hpEq
    have hpSub : DefEq env ctx' (.sort l2)
        (subst (lift (substs p1 (upSubst γ1)) k 1) u1) (subst (lift (substs p2 (upSubst γ2)) k 1) u2) := by
      have h := substCong hClosed hps' (isType_sort (hasType_ctxWF (defEq_reg hClosed hps').1) l2) hu
      simpa [subst, substAt] using h
    have hWEq' : DefEq env ctx' (.sort (max l1 l2))
        (.w (lift (substs s1 γ1) k 0) (lift (substs p1 (upSubst γ1)) k 1))
        (.w (lift (substs s2 γ2) k 0) (lift (substs p2 (upSubst γ2)) k 1)) := by
      have h := liftCong_ext hClosed hExt hwf' hWEq
      have hl1 : lift (.w (substs s1 γ1) (substs p1 (upSubst γ1))) k 0 =
          .w (lift (substs s1 γ1) k 0) (lift (substs p1 (upSubst γ1)) k 1) := by
        cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
      have hl2 : lift (.w (substs s2 γ2) (substs p2 (upSubst γ2))) k 0 =
          .w (lift (substs s2 γ2) k 0) (lift (substs p2 (upSubst γ2)) k 1) := by
        cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
      rw [hl1, hl2] at h; simpa [lift] using h
    have ⟨hpSub1, hpSub2⟩ := defEq_reg hClosed hpSub
    have hwf1 : CtxWF env (ctx'.push (subst (lift (substs p1 (upSubst γ1)) k 1) u1)) := .cons hwf' hpSub1
    have hwf2 : CtxWF env (ctx'.push (subst (lift (substs p2 (upSubst γ2)) k 1) u2)) := .cons hwf' hpSub2
    have hw1 : DefEq env (ctx'.push (subst (lift (substs p1 (upSubst γ1)) k 1) u1)) (.sort (max l1 l2))
        (lift (.w (lift (substs s1 γ1) k 0) (lift (substs p1 (upSubst γ1)) k 1)) 1 0)
        (lift (.w (lift (substs s2 γ2) k 0) (lift (substs p2 (upSubst γ2)) k 1)) 1 0) := by
      simpa [lift] using liftCong_ext hClosed (.push _ .zero) hwf1 hWEq'
    have hw2 : HasType env (ctx'.push (subst (lift (substs p2 (upSubst γ2)) k 1) u2))
        (lift (.w (lift (substs s2 γ2) k 0) (lift (substs p2 (upSubst γ2)) k 1)) 1 0) (.sort (max l1 l2)) := by
      simpa [lift] using weaken_ext hClosed (.push _ .zero) hwf2 (defEq_reg hClosed hWEq').2
    exact .ofSort (.congPi hpSub hw1 hw2)
  · intro k ctx' hExt hwf' u1 u2 hu
    have hps' : DefEq env (ctx'.push (lift (substs s1 γ1) k 0)) (.sort l2)
        (lift (substs p1 (upSubst γ1)) k 1) (lift (substs p2 (upSubst γ2)) k 1) := by
      simpa [lift] using liftCong_ext_under1 hClosed hExt hwf' hpEq
    have hpSub : DefEq env ctx' (.sort l2)
        (subst (lift (substs p1 (upSubst γ1)) k 1) u1) (subst (lift (substs p2 (upSubst γ2)) k 1) u2) := by
      have h := substCong hClosed hps' (isType_sort (hasType_ctxWF (defEq_reg hClosed hps').1) l2) hu
      simpa [subst, substAt] using h
    exact @domPiEq_of_sort _ hClosed _ _ _ _ hpSub
  · intro k ctx' hExt hwf' u1 u2 w hu hru
    have hSub' := hSub.weaken hClosed hExt hwf'
    have hLA1 : substs s1 (liftSubst k γ1) = lift (substs s1 γ1) k 0 := (lift_substs s1 γ1 k 0).symm
    have hLA2 : substs s1 (liftSubst k γ2) = lift (substs s1 γ2) k 0 := (lift_substs s1 γ2 k 0).symm
    have hSubC : RelSubst env ctx' (Γ.push s1) (consEnv (pD (eval env ρ s1) w) ρ)
        (consSubst u1 (liftSubst k γ1)) (consSubst u2 (liftSubst k γ2)) := by
      refine .cons hSub' hps ?_ ?_ ?_ (pD_idem _ w) ?_
      · rw [hLA1, hLA2]; exact liftCongTy_ext hClosed hExt hwf' hs1_12
      · rw [hLA1, hLA2]; exact relTyInf_weaken hClosed hExt hwf' hRs1_12
      · rw [hLA1]; exact hu
      · rw [hLA1]; exact relTmInf_mono (pD_defl _ w) hru
    have hp := hRp hSubC
    rw [subst_lift_substs_up p1 u1 k γ1, subst_lift_substs_up p2 u2 k γ2]
    exact hp

/-- Type-former helper for `Wf` (used by `HasType.wf`, `DefEq.congWf`). -/
theorem fund_wf_aux {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx} {l : Level}
    {ρ : EnvCPO.α} {γ1 γ2 : Nat → Expr}
    (hSub : RelSubst env Δ Γ ρ γ1 γ2)
    {s1 s2 n1 n2 : Expr}
    (hl : l ≠ UInt64.size.toUInt64 - 1)
    (hps : pTy (eval env ρ s1) = eval env ρ s1)
    (hs1_12 : DefEqTy env Δ (substs s1 γ1) (substs s1 γ2))
    (hRs1_12 : RelTyInf env Δ (substs s1 γ1) (substs s1 γ2) (eval env ρ s1))
    (hsEq : DefEq env Δ (.sort l) (substs s1 γ1) (substs s2 γ2))
    (hRs : RelTyInf env Δ (substs s1 γ1) (substs s2 γ2) (eval env ρ s1))
    (hnEq : DefEq env (Δ.push (substs s1 γ1)) .nat (substs n1 (upSubst γ1)) (substs n2 (upSubst γ2)))
    (hn2 : HasType env (Δ.push (substs s2 γ2)) (substs n2 (upSubst γ2)) .nat)
    (hRn : ∀ {Δ'} {ρ' : EnvCPO.α} {γ1' γ2' : Nat → Expr},
      RelSubst env Δ' (Γ.push s1) ρ' γ1' γ2' →
      RelTmInf env Δ' .nat (substs n1 γ1') (substs n2 γ2') (eval env ρ' n1)) :
    RelTyInf env Δ (.wf l (substs s1 γ1) (substs n1 (upSubst γ1)))
      (.wf l (substs s2 γ2) (substs n2 (upSubst γ2))) (eval env ρ (.wf l s1 n1)) := by
  have hwf : eval env ρ (.wf l s1 n1) =
      wfD l (eval env ρ s1) (((evalHom n1).comp (extEnvHom (evalHom s1))).curryLeft (deltaInf env, ρ)) := rfl
  have hWfEq : DefEq env Δ (.sort l)
      (.wf l (substs s1 γ1) (substs n1 (upSubst γ1))) (.wf l (substs s2 γ2) (substs n2 (upSubst γ2))) :=
    .congWf hl hsEq hnEq hn2
  rw [hwf]; apply relTyInf_wf_iff.mpr
  refine ⟨substs s1 γ1, substs n1 (upSubst γ1), substs s2 γ2, substs n2 (upSubst γ2),
    hl, ⟨.refl _, (DefEqTy.ofSort hWfEq).isType_left⟩, ⟨.refl _, (DefEqTy.ofSort hWfEq).isType_right⟩,
    hsEq, hnEq, hRs, ?_⟩
  intro k ctx' hExt hwf' u1 u2 w hu hru
  have hSub' := hSub.weaken hClosed hExt hwf'
  have hLA1 : substs s1 (liftSubst k γ1) = lift (substs s1 γ1) k 0 := (lift_substs s1 γ1 k 0).symm
  have hLA2 : substs s1 (liftSubst k γ2) = lift (substs s1 γ2) k 0 := (lift_substs s1 γ2 k 0).symm
  have hSubC : RelSubst env ctx' (Γ.push s1) (consEnv (pD (eval env ρ s1) w) ρ)
      (consSubst u1 (liftSubst k γ1)) (consSubst u2 (liftSubst k γ2)) := by
    refine .cons hSub' hps ?_ ?_ ?_ (pD_idem _ w) ?_
    · rw [hLA1, hLA2]; exact liftCongTy_ext hClosed hExt hwf' hs1_12
    · rw [hLA1, hLA2]; exact relTyInf_weaken hClosed hExt hwf' hRs1_12
    · rw [hLA1]; exact hu
    · rw [hLA1]; exact relTmInf_mono (pD_defl _ w) hru
  have hn := hRn hSubC
  rw [subst_lift_substs_up n1 u1 k γ1, subst_lift_substs_up n2 u2 k γ2]
  exact hn

/-- Introduction helper for `lam` (used by `HasType.lam`). -/
theorem fund_lam_aux {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx} {l1 : Level}
    {ρ : EnvCPO.α} {γ1 γ2 : Nat → Expr}
    (hSub : RelSubst env Δ Γ ρ γ1 γ2)
    {dom body cod : Expr}
    (hpd : pTy (eval env ρ dom) = eval env ρ dom)
    (hdEq : DefEq env Δ (.sort l1) (substs dom γ1) (substs dom γ2))
    (hRd : RelTyInf env Δ (substs dom γ1) (substs dom γ2) (eval env ρ dom))
    (hb1 : HasType env (Δ.push (substs dom γ1)) (substs body (upSubst γ1)) (substs cod (upSubst γ1)))
    (hb2 : HasType env (Δ.push (substs dom γ2)) (substs body (upSubst γ2)) (substs cod (upSubst γ2)))
    (hcEq : DefEqTy env (Δ.push (substs dom γ1)) (substs cod (upSubst γ1)) (substs cod (upSubst γ2)))
    (hRb : ∀ {Δ'} {ρ' : EnvCPO.α} {γ1' γ2' : Nat → Expr},
      RelSubst env Δ' (Γ.push dom) ρ' γ1' γ2' →
      pTy (eval env ρ' cod) = eval env ρ' cod ∧
      pD (eval env ρ' cod) (eval env ρ' body) = eval env ρ' body ∧
      DefEq env Δ' (substs cod γ1') (substs body γ1') (substs body γ2') ∧
      RelTyInf env Δ' (substs cod γ1') (substs cod γ2') (eval env ρ' cod) ∧
      RelTmInf env Δ' (substs cod γ1') (substs body γ1') (substs body γ2') (eval env ρ' body)) :
    RelTmInf env Δ (.pi (substs dom γ1) (substs cod (upSubst γ1)))
      (.lam (substs dom γ1) (substs body (upSubst γ1)))
      (.lam (substs dom γ2) (substs body (upSubst γ2)))
      (eval env ρ (.lam dom body)) := by
  have hlam : eval env ρ (.lam dom body) =
      lamD (((evalHom body).comp (extEnvHom (evalHom dom))).curryLeft (deltaInf env, ρ)) := rfl
  rw [hlam]; apply relTmInf_lam_iff.mpr
  intro k ctx' hExt hwf' d c hred u1 u2 w hu hru
  have hlift_pi : lift (.pi (substs dom γ1) (substs cod (upSubst γ1))) k 0 =
      .pi (lift (substs dom γ1) k 0) (lift (substs cod (upSubst γ1)) k 1) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  have hred' := hred.1; rw [hlift_pi] at hred'
  have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred' (.refl _)
  injection hdet with hd hc; subst hd; subst hc
  have hSub' := hSub.weaken hClosed hExt hwf'
  have hLA1 : substs dom (liftSubst k γ1) = lift (substs dom γ1) k 0 := (lift_substs dom γ1 k 0).symm
  have hLA2 : substs dom (liftSubst k γ2) = lift (substs dom γ2) k 0 := (lift_substs dom γ2 k 0).symm
  have hSubC : RelSubst env ctx' (Γ.push dom) (consEnv (pD (eval env ρ dom) w) ρ)
      (consSubst u1 (liftSubst k γ1)) (consSubst u2 (liftSubst k γ2)) := by
    refine .cons hSub' hpd ?_ ?_ ?_ (pD_idem _ w) ?_
    · rw [hLA1, hLA2]; exact liftCongTy_ext hClosed hExt hwf' (.ofSort hdEq)
    · rw [hLA1, hLA2]; exact relTyInf_weaken hClosed hExt hwf' hRd
    · rw [hLA1]; exact hu
    · rw [hLA1]; exact relTmInf_mono (pD_defl _ w) hru
  obtain ⟨hpc, hpb, hbEq, hRc, hRb'⟩ := hRb hSubC
  rw [← subst_lift_substs_up cod u1 k γ1, ← subst_lift_substs_up body u1 k γ1,
      ← subst_lift_substs_up body u2 k γ2] at hbEq hRb'
  rw [← subst_lift_substs_up cod u1 k γ1, ← subst_lift_substs_up cod u2 k γ2] at hRc
  have hRc11 := relTyInf_left_refl hClosed hpc hRc
  have hdEq' : DefEq env ctx' (.sort l1) (lift (substs dom γ1) k 0) (lift (substs dom γ2) k 0) := by
    simpa [lift] using liftCong_ext hClosed hExt hwf' hdEq
  have ⟨hd1', hd2'⟩ := defEq_reg hClosed hdEq'
  have ⟨hu1, hu2⟩ := defEq_reg hClosed hu
  have hb1' : HasType env (ctx'.push (lift (substs dom γ1) k 0))
      (lift (substs body (upSubst γ1)) k 1) (lift (substs cod (upSubst γ1)) k 1) :=
    weaken_ext_under1 hClosed hExt hwf' hb1
  have hb2' : HasType env (ctx'.push (lift (substs dom γ2) k 0))
      (lift (substs body (upSubst γ2)) k 1) (lift (substs cod (upSubst γ2)) k 1) :=
    weaken_ext_under1 hClosed hExt hwf' hb2
  have hcEq' : DefEqTy env (ctx'.push (lift (substs dom γ1) k 0))
      (lift (substs cod (upSubst γ1)) k 1) (lift (substs cod (upSubst γ2)) k 1) :=
    liftCongTy_ext_under1 hClosed hExt hwf' hcEq
  have hlift_l1 : lift (.lam (substs dom γ1) (substs body (upSubst γ1))) k 0 =
      .lam (lift (substs dom γ1) k 0) (lift (substs body (upSubst γ1)) k 1) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  have hlift_l2 : lift (.lam (substs dom γ2) (substs body (upSubst γ2))) k 0 =
      .lam (lift (substs dom γ2) k 0) (lift (substs body (upSubst γ2)) k 1) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  rw [hlift_l1, hlift_l2]
  have hbeta1 : DefEq env ctx' (subst (lift (substs cod (upSubst γ1)) k 1) u1)
      (.app (.lam (lift (substs dom γ1) k 0) (lift (substs body (upSubst γ1)) k 1)) u1)
      (subst (lift (substs body (upSubst γ1)) k 1) u1) :=
    .betaApp hd1' hb1' hu1
  have hbeta2_raw : DefEq env ctx' (subst (lift (substs cod (upSubst γ2)) k 1) u2)
      (.app (.lam (lift (substs dom γ2) k 0) (lift (substs body (upSubst γ2)) k 1)) u2)
      (subst (lift (substs body (upSubst γ2)) k 1) u2) :=
    .betaApp hd2' hb2' (.conv hu2 (.ofSort hdEq'))
  have hcod12 : DefEqTy env ctx' (subst (lift (substs cod (upSubst γ1)) k 1) u1)
      (subst (lift (substs cod (upSubst γ2)) k 1) u2) :=
    substCongTy hClosed hcEq' hu
  have hbeta2 : DefEq env ctx' (subst (lift (substs cod (upSubst γ1)) k 1) u1)
      (.app (.lam (lift (substs dom γ2) k 0) (lift (substs body (upSubst γ2)) k 1)) u2)
      (subst (lift (substs body (upSubst γ2)) k 1) u2) :=
    .conv hbeta2_raw (.symm hcod12)
  have hL := relTmInf_reduces_left hClosed hpb hRc11 (.single .betaApp) hbeta1 hbEq hRb'
  exact relTmInf_reduces_right hClosed hpc hpb hRc11 (.single .betaApp) hbeta2 (.trans hbeta1 hbEq) hL

/-- Introduction helper for `pair` (used by `HasType.pair`). -/
theorem fund_pair_aux {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx} {l1 l2 : Level}
    {ρ : EnvCPO.α} {γ1 γ2 : Nat → Expr}
    (hSub : RelSubst env Δ Γ ρ γ1 γ2)
    {aT bT a b : Expr}
    (hpA : pTy (eval env ρ aT) = eval env ρ aT)
    (hpVa : pD (eval env ρ aT) (eval env ρ a) = eval env ρ a)
    (hpB : pTy (eval env ρ (subst bT a)) = eval env ρ (subst bT a))
    (hpVb : pD (eval env ρ (subst bT a)) (eval env ρ b) = eval env ρ b)
    (haTEq : DefEq env Δ (.sort l1) (substs aT γ1) (substs aT γ2))
    (hbTEq : DefEq env (Δ.push (substs aT γ1)) (.sort l2) (substs bT (upSubst γ1)) (substs bT (upSubst γ2)))
    (hbT2 : HasType env (Δ.push (substs aT γ2)) (substs bT (upSubst γ2)) (.sort l2))
    (haEq : DefEq env Δ (substs aT γ1) (substs a γ1) (substs a γ2))
    (hbEq : DefEq env Δ (substs (subst bT a) γ1) (substs b γ1) (substs b γ2))
    (hRaT : RelTyInf env Δ (substs aT γ1) (substs aT γ2) (eval env ρ aT))
    (hRbT : ∀ {Δ'} {ρ' : EnvCPO.α} {γ1' γ2' : Nat → Expr},
      RelSubst env Δ' (Γ.push aT) ρ' γ1' γ2' →
      RelTyInf env Δ' (substs bT γ1') (substs bT γ2') (eval env ρ' bT))
    (hRa : RelTmInf env Δ (substs aT γ1) (substs a γ1) (substs a γ2) (eval env ρ a))
    (hRb : RelTmInf env Δ (substs (subst bT a) γ1) (substs b γ1) (substs b γ2) (eval env ρ b)) :
    RelTmInf env Δ (.sigma (substs aT γ1) (substs bT (upSubst γ1)))
      (.pair (substs aT γ1) (substs bT (upSubst γ1)) (substs a γ1) (substs b γ1))
      (.pair (substs aT γ2) (substs bT (upSubst γ2)) (substs a γ2) (substs b γ2))
      (eval env ρ (.pair aT bT a b)) := by
  have ⟨haT1, haT2⟩ := defEq_reg hClosed haTEq
  have ⟨hbT1, _⟩ := defEq_reg hClosed hbTEq
  have ⟨ha1, ha2⟩ := defEq_reg hClosed haEq
  have ⟨hb1, hb2⟩ := defEq_reg hClosed hbEq
  rw [substs_subst bT a γ1] at hb1 hb2 hbEq hRb
  have hbT12 : DefEqTy env Δ (subst (substs bT (upSubst γ1)) (substs a γ1))
      (subst (substs bT (upSubst γ2)) (substs a γ2)) :=
    substCongTy hClosed (.ofSort hbTEq) haEq
  have ha2' : HasType env Δ (substs a γ2) (substs aT γ2) := .conv ha2 (.ofSort haTEq)
  have hb2' : HasType env Δ (substs b γ2) (subst (substs bT (upSubst γ2)) (substs a γ2)) := .conv hb2 hbT12
  have hRaT11 := relTyInf_left_refl hClosed hpA hRaT
  have hevB : eval env (consEnv (eval env ρ a) ρ) bT = eval env ρ (subst bT a) := by
    unfold eval; rw [eval_subst]
  change RelTmInf env Δ (.sigma (substs aT γ1) (substs bT (upSubst γ1))) _ _
    (pairD (eval env ρ a) (eval env ρ b))
  apply relTmInf_pair_iff.mpr
  intro k ctx' hExt hwf' d c hred
  have hlift_sig : lift (.sigma (substs aT γ1) (substs bT (upSubst γ1))) k 0 =
      .sigma (lift (substs aT γ1) k 0) (lift (substs bT (upSubst γ1)) k 1) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  have hred' := hred.1; rw [hlift_sig] at hred'
  have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred' (.refl _)
  injection hdet with hd hc; subst hd; subst hc
  have hlift_p1 : lift (.pair (substs aT γ1) (substs bT (upSubst γ1)) (substs a γ1) (substs b γ1)) k 0 =
      .pair (lift (substs aT γ1) k 0) (lift (substs bT (upSubst γ1)) k 1) (lift (substs a γ1) k 0) (lift (substs b γ1) k 0) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  have hlift_p2 : lift (.pair (substs aT γ2) (substs bT (upSubst γ2)) (substs a γ2) (substs b γ2)) k 0 =
      .pair (lift (substs aT γ2) k 0) (lift (substs bT (upSubst γ2)) k 1) (lift (substs a γ2) k 0) (lift (substs b γ2) k 0) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  rw [hlift_p1, hlift_p2]
  have haT1' : HasType env ctx' (lift (substs aT γ1) k 0) (.sort l1) := by
    simpa [lift] using weaken_ext hClosed hExt hwf' haT1
  have haT2' : HasType env ctx' (lift (substs aT γ2) k 0) (.sort l1) := by
    simpa [lift] using weaken_ext hClosed hExt hwf' haT2
  have haTEq' : DefEq env ctx' (.sort l1) (lift (substs aT γ1) k 0) (lift (substs aT γ2) k 0) := by
    simpa [lift] using liftCong_ext hClosed hExt hwf' haTEq
  have hbT1' : HasType env (ctx'.push (lift (substs aT γ1) k 0)) (lift (substs bT (upSubst γ1)) k 1) (.sort l2) := by
    simpa [lift] using weaken_ext_under1 hClosed hExt hwf' hbT1
  have hbT2' : HasType env (ctx'.push (lift (substs aT γ2) k 0)) (lift (substs bT (upSubst γ2)) k 1) (.sort l2) := by
    simpa [lift] using weaken_ext_under1 hClosed hExt hwf' hbT2
  have ha1' := weaken_ext hClosed hExt hwf' ha1
  have ha2'' := weaken_ext hClosed hExt hwf' ha2'
  have haEq' := liftCong_ext hClosed hExt hwf' haEq
  have hb1' : HasType env ctx' (lift (substs b γ1) k 0) (subst (lift (substs bT (upSubst γ1)) k 1) (lift (substs a γ1) k 0)) := by
    have h := weaken_ext hClosed hExt hwf' hb1
    rwa [lift_subst_zero _ _ k] at h
  have hb2'' : HasType env ctx' (lift (substs b γ2) k 0) (subst (lift (substs bT (upSubst γ2)) k 1) (lift (substs a γ2) k 0)) := by
    have h := weaken_ext hClosed hExt hwf' hb2'
    rwa [lift_subst_zero _ _ k] at h
  have hbEq' : DefEq env ctx' (subst (lift (substs bT (upSubst γ1)) k 1) (lift (substs a γ1) k 0))
      (lift (substs b γ1) k 0) (lift (substs b γ2) k 0) := by
    have h := liftCong_ext hClosed hExt hwf' hbEq
    rwa [lift_subst_zero _ _ k] at h
  let p1' := Expr.pair (lift (substs aT γ1) k 0) (lift (substs bT (upSubst γ1)) k 1) (lift (substs a γ1) k 0) (lift (substs b γ1) k 0)
  let p2' := Expr.pair (lift (substs aT γ2) k 0) (lift (substs bT (upSubst γ2)) k 1) (lift (substs a γ2) k 0) (lift (substs b γ2) k 0)
  have hbetaFst1 : DefEq env ctx' (lift (substs aT γ1) k 0) (.fst p1') (lift (substs a γ1) k 0) :=
    .betaFst haT1' hbT1' ha1' hb1'
  have hbetaFst2 : DefEq env ctx' (lift (substs aT γ1) k 0) (.fst p2') (lift (substs a γ2) k 0) :=
    .conv (.betaFst haT2' hbT2' ha2'' hb2'') (.symm (.ofSort haTEq'))
  have hRaT11' := relTyInf_weaken hClosed hExt hwf' hRaT11
  have hRa' := relTmInf_weaken hClosed hExt hwf' hRa
  have hfstL := relTmInf_reduces_left hClosed hpVa hRaT11' (.single .betaFst) hbetaFst1 haEq' hRa'
  have hfst := relTmInf_reduces_right hClosed hpA hpVa hRaT11' (.single .betaFst) hbetaFst2 (.trans hbetaFst1 haEq') hfstL
  refine ⟨hfst, ?_⟩
  have hRa11' := relTmInf_left_refl hClosed hpA hpVa hRaT11' haEq' hRa'
  have hRa_fst : RelTmInf env ctx' (lift (substs aT γ1) k 0) (lift (substs a γ1) k 0) (.fst p1') (eval env ρ a) :=
    relTmInf_reduces_right hClosed hpA hpVa hRaT11' (.single .betaFst) hbetaFst1 (.refl ha1') hRa11'
  have hSub' := (hSub.weaken hClosed hExt hwf').left_refl hClosed
  have hLA1 : substs aT (liftSubst k γ1) = lift (substs aT γ1) k 0 := (lift_substs aT γ1 k 0).symm
  have hSubB : RelSubst env ctx' (Γ.push aT) (consEnv (eval env ρ a) ρ)
      (consSubst (lift (substs a γ1) k 0) (liftSubst k γ1))
      (consSubst (.fst p1') (liftSubst k γ1)) := by
    refine .cons hSub' hpA ?_ ?_ ?_ hpVa ?_
    · rw [hLA1]; exact liftCongTy_ext hClosed hExt hwf' (DefEqTy.ofSort haTEq).isType_left
    · rw [hLA1]; exact hRaT11'
    · rw [hLA1]; exact .symm hbetaFst1
    · rw [hLA1]; exact hRa_fst
  have hRbT_conv : RelTyInf env ctx' (subst (lift (substs bT (upSubst γ1)) k 1) (lift (substs a γ1) k 0))
      (subst (lift (substs bT (upSubst γ1)) k 1) (.fst p1')) (eval env ρ (subst bT a)) := by
    have h := hRbT hSubB
    rw [hevB, ← subst_lift_substs_up bT (lift (substs a γ1) k 0) k γ1,
        ← subst_lift_substs_up bT (.fst p1') k γ1] at h
    exact h
  have hRbT11' := relTyInf_left_refl hClosed hpB hRbT_conv
  have hsubB_12 : DefEqTy env ctx' (subst (lift (substs bT (upSubst γ1)) k 1) (lift (substs a γ1) k 0))
      (subst (lift (substs bT (upSubst γ2)) k 1) (lift (substs a γ2) k 0)) := by
    have h := liftCongTy_ext hClosed hExt hwf' hbT12
    rwa [lift_subst_zero _ _ k, lift_subst_zero _ _ k] at h
  have hbetaSnd1 : DefEq env ctx' (subst (lift (substs bT (upSubst γ1)) k 1) (lift (substs a γ1) k 0))
      (.snd p1') (lift (substs b γ1) k 0) :=
    .betaSnd haT1' hbT1' ha1' hb1'
  have hbetaSnd2 : DefEq env ctx' (subst (lift (substs bT (upSubst γ1)) k 1) (lift (substs a γ1) k 0))
      (.snd p2') (lift (substs b γ2) k 0) :=
    .conv (.betaSnd haT2' hbT2' ha2'' hb2'') (.symm hsubB_12)
  have hRb' : RelTmInf env ctx' (subst (lift (substs bT (upSubst γ1)) k 1) (lift (substs a γ1) k 0))
      (lift (substs b γ1) k 0) (lift (substs b γ2) k 0) (eval env ρ b) := by
    have h := relTmInf_weaken hClosed hExt hwf' hRb
    rwa [lift_subst_zero _ _ k] at h
  have hsndL := relTmInf_reduces_left hClosed hpVb hRbT11' (.single .betaSnd) hbetaSnd1 hbEq' hRb'
  have hsnd0 := relTmInf_reduces_right hClosed hpB hpVb hRbT11' (.single .betaSnd) hbetaSnd2 (.trans hbetaSnd1 hbEq') hsndL
  exact relTmInf_conv hClosed hpB hpVb hRbT_conv (.trans hbetaSnd1 (.trans hbEq' (.symm hbetaSnd2))) hsnd0

/-- Eliminator helper for `case` (used by `HasType.case` and `DefEq.congCase`). -/
theorem fund_case_aux {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx} {l1 l2 lm : Level}
    {ρ : EnvCPO.α} {γ1 γ2 : Nat → Expr}
    (hSub : RelSubst env Δ Γ ρ γ1 γ2)
    {lTy rTy m1 cl1 cr1 s1 m2 cl2 cr2 s2 : Expr}
    (hL1 : HasType env Δ (substs lTy γ1) (.sort l1))
    (hR1 : HasType env Δ (substs rTy γ1) (.sort l2))
    (hL2 : HasType env Δ (substs lTy γ2) (.sort l1))
    (hR2 : HasType env Δ (substs rTy γ2) (.sort l2))
    (hpL : pTy (eval env ρ lTy) = eval env ρ lTy)
    (hpR : pTy (eval env ρ rTy) = eval env ρ rTy)
    (hLEq : DefEqTy env Δ (substs lTy γ1) (substs lTy γ2))
    (hREq : DefEqTy env Δ (substs rTy γ1) (substs rTy γ2))
    (hRL : RelTyInf env Δ (substs lTy γ1) (substs lTy γ2) (eval env ρ lTy))
    (hRR : RelTyInf env Δ (substs rTy γ1) (substs rTy γ2) (eval env ρ rTy))
    (hSum12 : DefEqTy env Δ (.sum (substs lTy γ1) (substs rTy γ1)) (.sum (substs lTy γ2) (substs rTy γ2)))
    (hRSum12 : RelTyInf env Δ (.sum (substs lTy γ1) (substs rTy γ1)) (.sum (substs lTy γ2) (substs rTy γ2)) (eval env ρ (.sum lTy rTy)))
    (hm1 : HasType env (Δ.push (.sum (substs lTy γ1) (substs rTy γ1))) (substs m1 (upSubst γ1)) (.sort lm))
    (hm2 : HasType env (Δ.push (.sum (substs lTy γ2) (substs rTy γ2))) (substs m2 (upSubst γ2)) (.sort lm))
    (hcl1 : HasType env (Δ.push (substs lTy γ1)) (substs cl1 (upSubst γ1))
      (subst (lift (substs m1 (upSubst γ1)) 1 1) (.inl (lift (substs lTy γ1) 1 0) (lift (substs rTy γ1) 1 0) (.var 0))))
    (hcl2 : HasType env (Δ.push (substs lTy γ2)) (substs cl2 (upSubst γ2))
      (subst (lift (substs m2 (upSubst γ2)) 1 1) (.inl (lift (substs lTy γ2) 1 0) (lift (substs rTy γ2) 1 0) (.var 0))))
    (hcr1 : HasType env (Δ.push (substs rTy γ1)) (substs cr1 (upSubst γ1))
      (subst (lift (substs m1 (upSubst γ1)) 1 1) (.inr (lift (substs lTy γ1) 1 0) (lift (substs rTy γ1) 1 0) (.var 0))))
    (hcr2 : HasType env (Δ.push (substs rTy γ2)) (substs cr2 (upSubst γ2))
      (subst (lift (substs m2 (upSubst γ2)) 1 1) (.inr (lift (substs lTy γ2) 1 0) (lift (substs rTy γ2) 1 0) (.var 0))))
    (_hsEq : DefEq env Δ (.sum (substs lTy γ1) (substs rTy γ1)) (substs s1 γ1) (substs s2 γ2))
    (hps : pD (eval env ρ (.sum lTy rTy)) (eval env ρ s1) = eval env ρ s1)
    (hRs : RelTmInf env Δ (.sum (substs lTy γ1) (substs rTy γ1)) (substs s1 γ1) (substs s2 γ2) (eval env ρ s1))
    (hCaseEq : DefEq env Δ (subst (substs m1 (upSubst γ1)) (substs s1 γ1))
      (.case (substs m1 (upSubst γ1)) (substs cl1 (upSubst γ1)) (substs cr1 (upSubst γ1)) (substs s1 γ1))
      (.case (substs m2 (upSubst γ2)) (substs cl2 (upSubst γ2)) (substs cr2 (upSubst γ2)) (substs s2 γ2)))
    (hRm : ∀ {Δ'} {ρ' : EnvCPO.α} {γ1' γ2' : Nat → Expr},
      RelSubst env Δ' (Γ.push (.sum lTy rTy)) ρ' γ1' γ2' →
      pTy (eval env ρ' m1) = eval env ρ' m1 ∧
      DefEqTy env Δ' (substs m1 γ1') (substs m2 γ2') ∧
      RelTyInf env Δ' (substs m1 γ1') (substs m2 γ2') (eval env ρ' m1))
    (hRcl : ∀ {Δ'} {ρ' : EnvCPO.α} {γ1' γ2' : Nat → Expr},
      RelSubst env Δ' (Γ.push lTy) ρ' γ1' γ2' →
      pD (eval env ρ' (subst (lift m1 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0)))) (eval env ρ' cl1) = eval env ρ' cl1 ∧
      DefEq env Δ' (substs (subst (lift m1 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) γ1')
        (substs cl1 γ1') (substs cl2 γ2') ∧
      RelTmInf env Δ' (substs (subst (lift m1 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) γ1')
        (substs cl1 γ1') (substs cl2 γ2') (eval env ρ' cl1))
    (hRcr : ∀ {Δ'} {ρ' : EnvCPO.α} {γ1' γ2' : Nat → Expr},
      RelSubst env Δ' (Γ.push rTy) ρ' γ1' γ2' →
      pD (eval env ρ' (subst (lift m1 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0)))) (eval env ρ' cr1) = eval env ρ' cr1 ∧
      DefEq env Δ' (substs (subst (lift m1 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) γ1')
        (substs cr1 γ1') (substs cr2 γ2') ∧
      RelTmInf env Δ' (substs (subst (lift m1 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) γ1')
        (substs cr1 γ1') (substs cr2 γ2') (eval env ρ' cr1)) :
    RelTmInf env Δ (subst (substs m1 (upSubst γ1)) (substs s1 γ1))
      (.case (substs m1 (upSubst γ1)) (substs cl1 (upSubst γ1)) (substs cr1 (upSubst γ1)) (substs s1 γ1))
      (.case (substs m2 (upSubst γ2)) (substs cl2 (upSubst γ2)) (substs cr2 (upSubst γ2)) (substs s2 γ2))
      (eval env ρ (.case m1 cl1 cr1 s1)) := by
  have hwfΔ := hSub.ctxWF_target
  have hpSum : pTy (eval env ρ (.sum lTy rTy)) = eval env ρ (.sum lTy rTy) := by
    change pTy (sumD (eval env ρ lTy) (eval env ρ rTy)) = sumD (eval env ρ lTy) (eval env ρ rTy)
    rw [pTy, pD_eq_pDStep]; simp only [pDStep, sortD, sumD, unfold_fold, pTyStep, ContHom.comp]
    exact congrArg (fun x => sumD x _) hpL |>.trans (congrArg (sumD _) hpR)
  change RelTmInf env Δ _ _ _
    ((caseHom ((evalHom cl1).comp extRawHom) ((evalHom cr1).comp extRawHom) (evalHom s1)).fn (deltaInf env, ρ))
  simp only [caseHom, ContHom.comp, extRawHom]
  change RelTmInf env Δ _ _ _
    (match unfoldD (eval env ρ s1) with
    | .tag1 .inl v => eval env (consEnv v ρ) cl1
    | .tag1 .inr v => eval env (consEnv v ρ) cr1
    | _ => botD)
  cases hs_u : unfoldD (eval env ρ s1) with
  | tag1 t vx =>
    cases t with
    | inl =>
      have hs_eq : eval env ρ s1 = inlD vx := by rw [← foldD_unfoldD (eval env ρ s1), hs_u]; rfl
      have hpvx : pD (eval env ρ lTy) vx = vx := by
        have h1 := hps; rw [hs_eq] at h1
        change pD (sumD (eval env ρ lTy) (eval env ρ rTy)) (inlD vx) = inlD vx at h1
        rw [pD_sum_inl] at h1
        have h2 := congrArg projTag1D h1
        simp [projTag1D, inlD, unfold_fold] at h2; exact h2
      rw [hs_eq] at hRs
      have hredSum : TypedReducesTy env Δ (lift (.sum (substs lTy γ1) (substs rTy γ1)) 0 0)
          (.sum (substs lTy γ1) (substs rTy γ1)) := by
        rw [lift_zero]; exact ⟨.refl _, hSum12.isType_left⟩
      obtain ⟨a1, b1, x1, a2, b2, x2, hr1, hr2, hxEq, hRx⟩ :=
        relTmInf_inl_iff.mp hRs .zero hwfΔ _ _ hredSum
      simp only [lift_zero] at hr1 hr2
      have ⟨hx1, hx2⟩ := defEq_reg hClosed hxEq
      have hSubL : RelSubst env Δ (Γ.push lTy) (consEnv vx ρ) (consSubst x1 γ1) (consSubst x2 γ2) :=
        .cons hSub hpL hLEq hRL hxEq hpvx hRx
      obtain ⟨hpcl, hclEq, hRcl'⟩ := hRcl hSubL
      have hsubM_inl : ∀ m l r x γ,
          substs (subst (lift m 1 1) (.inl (lift l 1 0) (lift r 1 0) (.var 0))) (consSubst x γ) =
            subst (substs m (upSubst γ)) (.inl (substs l γ) (substs r γ) x) := by
        intro m l r x γ
        rw [substs_subst, substs_lift]
        have hfn : (fun i => if i ≥ 1 then upSubst (consSubst x γ) (i + 1) else upSubst (consSubst x γ) i) =
            upSubst γ := by
          funext i; cases i with
          | zero => simp [upSubst, consSubst]
          | succ j => simp [upSubst, consSubst, liftSubst]
        rw [hfn]; simp only [substs, consSubst, substs_lift1_cons]
      have hsubM_ev : eval env (consEnv vx ρ) (subst (lift m1 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) =
          eval env (consEnv (inlD vx) ρ) m1 := by
        unfold eval; rw [eval_subst, eval_lift]
        apply congrArg (fun ρ' => (evalHom m1).fn (deltaInf env, ρ'))
        funext i; cases i with
        | zero => rfl
        | succ j => simp [dropAt, consEnv]
      rw [hsubM_inl, ← subst_substs_up cl1 x1 γ1, ← subst_substs_up cl2 x2 γ2] at hclEq hRcl'
      rw [hsubM_ev] at hpcl
      -- Bridge `.inl a1 b1 x1` ≡ `.inl lTy1 rTy1 x1` and apply `congCase` + `iotaCaseInl`
      have hbr1 : DefEq env Δ (.sum (substs lTy γ1) (substs rTy γ1)) (.inl a1 b1 x1)
          (.inl (substs lTy γ1) (substs rTy γ1) x1) :=
        .congInl (.refl hx1) (defEq_reg hClosed hr1.2).2 (.inl hL1 hR1 hx1)
      have hs1_eq : DefEq env Δ (.sum (substs lTy γ1) (substs rTy γ1))
          (substs s1 γ1) (.inl (substs lTy γ1) (substs rTy γ1) x1) :=
        .trans hr1.2 hbr1
      have hcase1 : DefEq env Δ (subst (substs m1 (upSubst γ1)) (.inl (substs lTy γ1) (substs rTy γ1) x1))
          (.case (substs m1 (upSubst γ1)) (substs cl1 (upSubst γ1)) (substs cr1 (upSubst γ1)) (substs s1 γ1))
          (subst (substs cl1 (upSubst γ1)) x1) := by
        have hc1 := DefEq.congCase hL1 hR1 hs1_eq (.refl hm1) (.refl hcl1) (.refl hcr1)
          (.conv (.case (.inl hL1 hR1 hx1) hm1 hcl1 hcr1) (substValCongTy hClosed hm1.isType (.symm hs1_eq)))
        have hi1 := DefEq.iotaCaseInl hL1 hR1 hx1 hm1 hcl1 hcr1
        exact .trans (.conv hc1 (substValCongTy hClosed hm1.isType hs1_eq)) hi1
      have hx2' : HasType env Δ x2 (substs lTy γ2) := .conv hx2 hLEq
      have hbr2 : DefEq env Δ (.sum (substs lTy γ2) (substs rTy γ2)) (.inl a2 b2 x2)
          (.inl (substs lTy γ2) (substs rTy γ2) x2) :=
        .congInl (.refl hx2') (.conv (defEq_reg hClosed hr2.2).2 hSum12) (.inl hL2 hR2 hx2')
      have hs2_eq : DefEq env Δ (.sum (substs lTy γ2) (substs rTy γ2))
          (substs s2 γ2) (.inl (substs lTy γ2) (substs rTy γ2) x2) :=
        .trans (.conv hr2.2 hSum12) hbr2
      have hcase2_raw : DefEq env Δ (subst (substs m2 (upSubst γ2)) (.inl (substs lTy γ2) (substs rTy γ2) x2))
          (.case (substs m2 (upSubst γ2)) (substs cl2 (upSubst γ2)) (substs cr2 (upSubst γ2)) (substs s2 γ2))
          (subst (substs cl2 (upSubst γ2)) x2) := by
        have hc2 := DefEq.congCase hL2 hR2 hs2_eq (.refl hm2) (.refl hcl2) (.refl hcr2)
          (.conv (.case (.inl hL2 hR2 hx2') hm2 hcl2 hcr2) (substValCongTy hClosed hm2.isType (.symm hs2_eq)))
        have hi2 := DefEq.iotaCaseInl hL2 hR2 hx2' hm2 hcl2 hcr2
        exact .trans (.conv hc2 (substValCongTy hClosed hm2.isType hs2_eq)) hi2
      -- Get `RelTyInf` on `m1` at `.inl lTy1 rTy1 x1` vs `s1` and vs `.inl lTy2 rTy2 x2`
      have hRinl_12 : RelTmInf env Δ (.sum (substs lTy γ1) (substs rTy γ1))
          (.inl (substs lTy γ1) (substs rTy γ1) x1) (.inl (substs lTy γ2) (substs rTy γ2) x2) (inlD vx) := by
        apply relTmInf_inl_iff.mpr
        intro k ctx' hExt hwf' lT rT hred
        have hlift : lift (.sum (substs lTy γ1) (substs rTy γ1)) k 0 =
            .sum (lift (substs lTy γ1) k 0) (lift (substs rTy γ1) k 0) := by
          cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
        have hred' := hred.1; rw [hlift] at hred'
        have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred' (.refl _)
        injection hdet with hl hr; subst hl; subst hr
        have hli1 : lift (.inl (substs lTy γ1) (substs rTy γ1) x1) k 0 =
            .inl (lift (substs lTy γ1) k 0) (lift (substs rTy γ1) k 0) (lift x1 k 0) := by
          cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
        have hli2 : lift (.inl (substs lTy γ2) (substs rTy γ2) x2) k 0 =
            .inl (lift (substs lTy γ2) k 0) (lift (substs rTy γ2) k 0) (lift x2 k 0) := by
          cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
        rw [hli1, hli2]
        have hSum12' : DefEqTy env ctx' (.sum (lift (substs lTy γ1) k 0) (lift (substs rTy γ1) k 0))
            (.sum (lift (substs lTy γ2) k 0) (lift (substs rTy γ2) k 0)) := by
          have h := liftCongTy_ext hClosed hExt hwf' hSum12
          have hlift2 : lift (.sum (substs lTy γ2) (substs rTy γ2)) k 0 =
              .sum (lift (substs lTy γ2) k 0) (lift (substs rTy γ2) k 0) := by
            cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
          rwa [hlift, hlift2] at h
        have hL1' : HasType env ctx' (lift (substs lTy γ1) k 0) (.sort l1) := by simpa [lift] using weaken_ext hClosed hExt hwf' hL1
        have hR1' : HasType env ctx' (lift (substs rTy γ1) k 0) (.sort l2) := by simpa [lift] using weaken_ext hClosed hExt hwf' hR1
        have hL2' : HasType env ctx' (lift (substs lTy γ2) k 0) (.sort l1) := by simpa [lift] using weaken_ext hClosed hExt hwf' hL2
        have hR2' : HasType env ctx' (lift (substs rTy γ2) k 0) (.sort l2) := by simpa [lift] using weaken_ext hClosed hExt hwf' hR2
        exact ⟨_, _, lift x1 k 0, _, _, lift x2 k 0,
          ⟨.refl _, .refl (.inl hL1' hR1' (weaken_ext hClosed hExt hwf' hx1))⟩,
          ⟨.refl _, .refl (.conv (.inl hL2' hR2' (weaken_ext hClosed hExt hwf' hx2')) (.symm hSum12'))⟩,
          liftCong_ext hClosed hExt hwf' hxEq, relTmInf_weaken hClosed hExt hwf' hRx⟩
      have hinlEq12 : DefEq env Δ (.sum (substs lTy γ1) (substs rTy γ1))
          (.inl (substs lTy γ1) (substs rTy γ1) x1) (.inl (substs lTy γ2) (substs rTy γ2) x2) :=
        .congInl hxEq (.inl hL1 hR1 hx1) (.conv (.inl hL2 hR2 hx2') (.symm hSum12))
      have hp_inl : pD (eval env ρ (.sum lTy rTy)) (inlD vx) = inlD vx := by rwa [← hs_eq]
      have hSubM12 : RelSubst env Δ (Γ.push (.sum lTy rTy)) (consEnv (inlD vx) ρ)
          (consSubst (.inl (substs lTy γ1) (substs rTy γ1) x1) γ1)
          (consSubst (.inl (substs lTy γ2) (substs rTy γ2) x2) γ2) :=
        .cons hSub hpSum hSum12 hRSum12 hinlEq12 hp_inl hRinl_12
      obtain ⟨hpm, hmEq_12, hRm_12⟩ := hRm hSubM12
      rw [← subst_substs_up m1 _ γ1, ← subst_substs_up m2 _ γ2] at hmEq_12 hRm_12
      have hRm11 := relTyInf_left_refl hClosed hpm hRm_12
      have hcase2 : DefEq env Δ (subst (substs m1 (upSubst γ1)) (.inl (substs lTy γ1) (substs rTy γ1) x1))
          (.case (substs m2 (upSubst γ2)) (substs cl2 (upSubst γ2)) (substs cr2 (upSubst γ2)) (substs s2 γ2))
          (subst (substs cl2 (upSubst γ2)) x2) :=
        .conv hcase2_raw (.symm hmEq_12)
      have hL := relTmInf_reduces_left hClosed hpcl hRm11
        ((Reduces.congCase hr1.1).trans (.single .iotaCaseInl)) hcase1 hclEq hRcl'
      have hLR := relTmInf_reduces_right hClosed hpm hpcl hRm11
        ((Reduces.congCase hr2.1).trans (.single .iotaCaseInl)) hcase2 (.trans hcase1 hclEq) hL
      -- Convert from `subst m1 (.inl ... x1)` to `subst m1 s1`!
      have hRinl_s1 : RelTmInf env Δ (.sum (substs lTy γ1) (substs rTy γ1))
          (.inl (substs lTy γ1) (substs rTy γ1) x1) (substs s1 γ1) (inlD vx) := by
        apply relTmInf_inl_iff.mpr
        intro k ctx' hExt hwf' lT rT hred
        have hlift : lift (.sum (substs lTy γ1) (substs rTy γ1)) k 0 =
            .sum (lift (substs lTy γ1) k 0) (lift (substs rTy γ1) k 0) := by
          cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
        have hred' := hred.1; rw [hlift] at hred'
        have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred' (.refl _)
        injection hdet with hl hr; subst hl; subst hr
        have hli1 : lift (.inl (substs lTy γ1) (substs rTy γ1) x1) k 0 =
            .inl (lift (substs lTy γ1) k 0) (lift (substs rTy γ1) k 0) (lift x1 k 0) := by
          cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
        have hli2 : lift (.inl a1 b1 x1) k 0 =
            .inl (lift a1 k 0) (lift b1 k 0) (lift x1 k 0) := by
          cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
        have hL1' : HasType env ctx' (lift (substs lTy γ1) k 0) (.sort l1) := by simpa [lift] using weaken_ext hClosed hExt hwf' hL1
        have hR1' : HasType env ctx' (lift (substs rTy γ1) k 0) (.sort l2) := by simpa [lift] using weaken_ext hClosed hExt hwf' hR1
        have hRL11 := relTyInf_left_refl hClosed hpL hRL
        have hRx11 := relTmInf_left_refl hClosed hpL hpvx hRL11 hxEq hRx
        have hr1w : TypedReduces env ctx' (.sum (lift (substs lTy γ1) k 0) (lift (substs rTy γ1) k 0))
            (lift (substs s1 γ1) k 0) (.inl (lift a1 k 0) (lift b1 k 0) (lift x1 k 0)) := by
          have h := typedReduces_weaken hClosed hExt hwf' hr1; rwa [hlift, hli2] at h
        rw [hli1]
        exact ⟨_, _, lift x1 k 0, _, _, lift x1 k 0,
          ⟨.refl _, .refl (.inl hL1' hR1' (weaken_ext hClosed hExt hwf' hx1))⟩,
          hr1w, .refl (weaken_ext hClosed hExt hwf' hx1), relTmInf_weaken hClosed hExt hwf' hRx11⟩
      have hSubM_s1 : RelSubst env Δ (Γ.push (.sum lTy rTy)) (consEnv (inlD vx) ρ)
          (consSubst (.inl (substs lTy γ1) (substs rTy γ1) x1) γ1) (consSubst (substs s1 γ1) γ1) :=
        .cons (hSub.left_refl hClosed) hpSum hSum12.isType_left (relTyInf_left_refl hClosed hpSum hRSum12)
          (.symm hs1_eq) hp_inl hRinl_s1
      have hSubM_s1_m1 : RelTyInf env Δ
          (subst (substs m1 (upSubst γ1)) (.inl (substs lTy γ1) (substs rTy γ1) x1))
          (subst (substs m1 (upSubst γ1)) (substs s1 γ1)) (eval env (consEnv (inlD vx) ρ) m1) := by
        have h1 := (hRm hSubM_s1).2.2
        have h2 := (hRm (hSubM_s1.right_refl hClosed)).2.2
        rw [← subst_substs_up m1 _ γ1, ← subst_substs_up m2 _ γ1] at h1 h2
        exact relTyInf_trans hClosed hpm h1 (relTyInf_symm hClosed hpm h2)
      exact relTmInf_conv hClosed hpm hpcl hSubM_s1_m1
        (.conv hCaseEq (substValCongTy hClosed hm1.isType hs1_eq)) hLR
    | inr =>
      have hs_eq : eval env ρ s1 = inrD vx := by rw [← foldD_unfoldD (eval env ρ s1), hs_u]; rfl
      have hpvx : pD (eval env ρ rTy) vx = vx := by
        have h1 := hps; rw [hs_eq] at h1
        change pD (sumD (eval env ρ lTy) (eval env ρ rTy)) (inrD vx) = inrD vx at h1
        rw [pD_sum_inr] at h1
        have h2 := congrArg projTag1D h1
        simp [projTag1D, inrD, unfold_fold] at h2; exact h2
      rw [hs_eq] at hRs
      have hredSum : TypedReducesTy env Δ (lift (.sum (substs lTy γ1) (substs rTy γ1)) 0 0)
          (.sum (substs lTy γ1) (substs rTy γ1)) := by
        rw [lift_zero]; exact ⟨.refl _, hSum12.isType_left⟩
      obtain ⟨a1, b1, x1, a2, b2, x2, hr1, hr2, hxEq, hRx⟩ :=
        relTmInf_inr_iff.mp hRs .zero hwfΔ _ _ hredSum
      simp only [lift_zero] at hr1 hr2
      have ⟨hx1, hx2⟩ := defEq_reg hClosed hxEq
      have hSubR : RelSubst env Δ (Γ.push rTy) (consEnv vx ρ) (consSubst x1 γ1) (consSubst x2 γ2) :=
        .cons hSub hpR hREq hRR hxEq hpvx hRx
      obtain ⟨hpcr, hcrEq, hRcr'⟩ := hRcr hSubR
      have hsubM_inr : ∀ m l r x γ,
          substs (subst (lift m 1 1) (.inr (lift l 1 0) (lift r 1 0) (.var 0))) (consSubst x γ) =
            subst (substs m (upSubst γ)) (.inr (substs l γ) (substs r γ) x) := by
        intro m l r x γ
        rw [substs_subst, substs_lift]
        have hfn : (fun i => if i ≥ 1 then upSubst (consSubst x γ) (i + 1) else upSubst (consSubst x γ) i) =
            upSubst γ := by
          funext i; cases i with
          | zero => simp [upSubst, consSubst]
          | succ j => simp [upSubst, consSubst, liftSubst]
        rw [hfn]; simp only [substs, consSubst, substs_lift1_cons]
      have hsubM_ev : eval env (consEnv vx ρ) (subst (lift m1 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) =
          eval env (consEnv (inrD vx) ρ) m1 := by
        unfold eval; rw [eval_subst, eval_lift]
        apply congrArg (fun ρ' => (evalHom m1).fn (deltaInf env, ρ'))
        funext i; cases i with
        | zero => rfl
        | succ j => simp [dropAt, consEnv]
      rw [hsubM_inr, ← subst_substs_up cr1 x1 γ1, ← subst_substs_up cr2 x2 γ2] at hcrEq hRcr'
      rw [hsubM_ev] at hpcr
      have hbr1 : DefEq env Δ (.sum (substs lTy γ1) (substs rTy γ1)) (.inr a1 b1 x1)
          (.inr (substs lTy γ1) (substs rTy γ1) x1) :=
        .congInr (.refl hx1) (defEq_reg hClosed hr1.2).2 (.inr hL1 hR1 hx1)
      have hs1_eq : DefEq env Δ (.sum (substs lTy γ1) (substs rTy γ1))
          (substs s1 γ1) (.inr (substs lTy γ1) (substs rTy γ1) x1) :=
        .trans hr1.2 hbr1
      have hcase1 : DefEq env Δ (subst (substs m1 (upSubst γ1)) (.inr (substs lTy γ1) (substs rTy γ1) x1))
          (.case (substs m1 (upSubst γ1)) (substs cl1 (upSubst γ1)) (substs cr1 (upSubst γ1)) (substs s1 γ1))
          (subst (substs cr1 (upSubst γ1)) x1) := by
        have hc1 := DefEq.congCase hL1 hR1 hs1_eq (.refl hm1) (.refl hcl1) (.refl hcr1)
          (.conv (.case (.inr hL1 hR1 hx1) hm1 hcl1 hcr1) (substValCongTy hClosed hm1.isType (.symm hs1_eq)))
        have hi1 := DefEq.iotaCaseInr hL1 hR1 hx1 hm1 hcl1 hcr1
        exact .trans (.conv hc1 (substValCongTy hClosed hm1.isType hs1_eq)) hi1
      have hx2' : HasType env Δ x2 (substs rTy γ2) := .conv hx2 hREq
      have hbr2 : DefEq env Δ (.sum (substs lTy γ2) (substs rTy γ2)) (.inr a2 b2 x2)
          (.inr (substs lTy γ2) (substs rTy γ2) x2) :=
        .congInr (.refl hx2') (.conv (defEq_reg hClosed hr2.2).2 hSum12) (.inr hL2 hR2 hx2')
      have hs2_eq : DefEq env Δ (.sum (substs lTy γ2) (substs rTy γ2))
          (substs s2 γ2) (.inr (substs lTy γ2) (substs rTy γ2) x2) :=
        .trans (.conv hr2.2 hSum12) hbr2
      have hcase2_raw : DefEq env Δ (subst (substs m2 (upSubst γ2)) (.inr (substs lTy γ2) (substs rTy γ2) x2))
          (.case (substs m2 (upSubst γ2)) (substs cl2 (upSubst γ2)) (substs cr2 (upSubst γ2)) (substs s2 γ2))
          (subst (substs cr2 (upSubst γ2)) x2) := by
        have hc2 := DefEq.congCase hL2 hR2 hs2_eq (.refl hm2) (.refl hcl2) (.refl hcr2)
          (.conv (.case (.inr hL2 hR2 hx2') hm2 hcl2 hcr2) (substValCongTy hClosed hm2.isType (.symm hs2_eq)))
        have hi2 := DefEq.iotaCaseInr hL2 hR2 hx2' hm2 hcl2 hcr2
        exact .trans (.conv hc2 (substValCongTy hClosed hm2.isType hs2_eq)) hi2
      have hRinr_12 : RelTmInf env Δ (.sum (substs lTy γ1) (substs rTy γ1))
          (.inr (substs lTy γ1) (substs rTy γ1) x1) (.inr (substs lTy γ2) (substs rTy γ2) x2) (inrD vx) := by
        apply relTmInf_inr_iff.mpr
        intro k ctx' hExt hwf' lT rT hred
        have hlift : lift (.sum (substs lTy γ1) (substs rTy γ1)) k 0 =
            .sum (lift (substs lTy γ1) k 0) (lift (substs rTy γ1) k 0) := by
          cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
        have hred' := hred.1; rw [hlift] at hred'
        have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred' (.refl _)
        injection hdet with hl hr; subst hl; subst hr
        have hli1 : lift (.inr (substs lTy γ1) (substs rTy γ1) x1) k 0 =
            .inr (lift (substs lTy γ1) k 0) (lift (substs rTy γ1) k 0) (lift x1 k 0) := by
          cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
        have hli2 : lift (.inr (substs lTy γ2) (substs rTy γ2) x2) k 0 =
            .inr (lift (substs lTy γ2) k 0) (lift (substs rTy γ2) k 0) (lift x2 k 0) := by
          cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
        rw [hli1, hli2]
        have hSum12' : DefEqTy env ctx' (.sum (lift (substs lTy γ1) k 0) (lift (substs rTy γ1) k 0))
            (.sum (lift (substs lTy γ2) k 0) (lift (substs rTy γ2) k 0)) := by
          have h := liftCongTy_ext hClosed hExt hwf' hSum12
          have hlift2 : lift (.sum (substs lTy γ2) (substs rTy γ2)) k 0 =
              .sum (lift (substs lTy γ2) k 0) (lift (substs rTy γ2) k 0) := by
            cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
          rwa [hlift, hlift2] at h
        have hL1' : HasType env ctx' (lift (substs lTy γ1) k 0) (.sort l1) := by simpa [lift] using weaken_ext hClosed hExt hwf' hL1
        have hR1' : HasType env ctx' (lift (substs rTy γ1) k 0) (.sort l2) := by simpa [lift] using weaken_ext hClosed hExt hwf' hR1
        have hL2' : HasType env ctx' (lift (substs lTy γ2) k 0) (.sort l1) := by simpa [lift] using weaken_ext hClosed hExt hwf' hL2
        have hR2' : HasType env ctx' (lift (substs rTy γ2) k 0) (.sort l2) := by simpa [lift] using weaken_ext hClosed hExt hwf' hR2
        exact ⟨_, _, lift x1 k 0, _, _, lift x2 k 0,
          ⟨.refl _, .refl (.inr hL1' hR1' (weaken_ext hClosed hExt hwf' hx1))⟩,
          ⟨.refl _, .refl (.conv (.inr hL2' hR2' (weaken_ext hClosed hExt hwf' hx2')) (.symm hSum12'))⟩,
          liftCong_ext hClosed hExt hwf' hxEq, relTmInf_weaken hClosed hExt hwf' hRx⟩
      have hinrEq12 : DefEq env Δ (.sum (substs lTy γ1) (substs rTy γ1))
          (.inr (substs lTy γ1) (substs rTy γ1) x1) (.inr (substs lTy γ2) (substs rTy γ2) x2) :=
        .congInr hxEq (.inr hL1 hR1 hx1) (.conv (.inr hL2 hR2 hx2') (.symm hSum12))
      have hp_inr : pD (eval env ρ (.sum lTy rTy)) (inrD vx) = inrD vx := by rwa [← hs_eq]
      have hSubM12 : RelSubst env Δ (Γ.push (.sum lTy rTy)) (consEnv (inrD vx) ρ)
          (consSubst (.inr (substs lTy γ1) (substs rTy γ1) x1) γ1)
          (consSubst (.inr (substs lTy γ2) (substs rTy γ2) x2) γ2) :=
        .cons hSub hpSum hSum12 hRSum12 hinrEq12 hp_inr hRinr_12
      obtain ⟨hpm, hmEq_12, hRm_12⟩ := hRm hSubM12
      rw [← subst_substs_up m1 _ γ1, ← subst_substs_up m2 _ γ2] at hmEq_12 hRm_12
      have hRm11 := relTyInf_left_refl hClosed hpm hRm_12
      have hcase2 : DefEq env Δ (subst (substs m1 (upSubst γ1)) (.inr (substs lTy γ1) (substs rTy γ1) x1))
          (.case (substs m2 (upSubst γ2)) (substs cl2 (upSubst γ2)) (substs cr2 (upSubst γ2)) (substs s2 γ2))
          (subst (substs cr2 (upSubst γ2)) x2) :=
        .conv hcase2_raw (.symm hmEq_12)
      have hL := relTmInf_reduces_left hClosed hpcr hRm11
        ((Reduces.congCase hr1.1).trans (.single .iotaCaseInr)) hcase1 hcrEq hRcr'
      have hLR := relTmInf_reduces_right hClosed hpm hpcr hRm11
        ((Reduces.congCase hr2.1).trans (.single .iotaCaseInr)) hcase2 (.trans hcase1 hcrEq) hL
      have hRinr_s1 : RelTmInf env Δ (.sum (substs lTy γ1) (substs rTy γ1))
          (.inr (substs lTy γ1) (substs rTy γ1) x1) (substs s1 γ1) (inrD vx) := by
        apply relTmInf_inr_iff.mpr
        intro k ctx' hExt hwf' lT rT hred
        have hlift : lift (.sum (substs lTy γ1) (substs rTy γ1)) k 0 =
            .sum (lift (substs lTy γ1) k 0) (lift (substs rTy γ1) k 0) := by
          cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
        have hred' := hred.1; rw [hlift] at hred'
        have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred' (.refl _)
        injection hdet with hl hr; subst hl; subst hr
        have hli1 : lift (.inr (substs lTy γ1) (substs rTy γ1) x1) k 0 =
            .inr (lift (substs lTy γ1) k 0) (lift (substs rTy γ1) k 0) (lift x1 k 0) := by
          cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
        have hli2 : lift (.inr a1 b1 x1) k 0 =
            .inr (lift a1 k 0) (lift b1 k 0) (lift x1 k 0) := by
          cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
        have hL1' : HasType env ctx' (lift (substs lTy γ1) k 0) (.sort l1) := by simpa [lift] using weaken_ext hClosed hExt hwf' hL1
        have hR1' : HasType env ctx' (lift (substs rTy γ1) k 0) (.sort l2) := by simpa [lift] using weaken_ext hClosed hExt hwf' hR1
        have hRR11 := relTyInf_left_refl hClosed hpR hRR
        have hRx11 := relTmInf_left_refl hClosed hpR hpvx hRR11 hxEq hRx
        have hr1w : TypedReduces env ctx' (.sum (lift (substs lTy γ1) k 0) (lift (substs rTy γ1) k 0))
            (lift (substs s1 γ1) k 0) (.inr (lift a1 k 0) (lift b1 k 0) (lift x1 k 0)) := by
          have h := typedReduces_weaken hClosed hExt hwf' hr1; rwa [hlift, hli2] at h
        rw [hli1]
        exact ⟨_, _, lift x1 k 0, _, _, lift x1 k 0,
          ⟨.refl _, .refl (.inr hL1' hR1' (weaken_ext hClosed hExt hwf' hx1))⟩,
          hr1w, .refl (weaken_ext hClosed hExt hwf' hx1), relTmInf_weaken hClosed hExt hwf' hRx11⟩
      have hSubM_s1 : RelSubst env Δ (Γ.push (.sum lTy rTy)) (consEnv (inrD vx) ρ)
          (consSubst (.inr (substs lTy γ1) (substs rTy γ1) x1) γ1) (consSubst (substs s1 γ1) γ1) :=
        .cons (hSub.left_refl hClosed) hpSum hSum12.isType_left (relTyInf_left_refl hClosed hpSum hRSum12)
          (.symm hs1_eq) hp_inr hRinr_s1
      have hSubM_s1_m1 : RelTyInf env Δ
          (subst (substs m1 (upSubst γ1)) (.inr (substs lTy γ1) (substs rTy γ1) x1))
          (subst (substs m1 (upSubst γ1)) (substs s1 γ1)) (eval env (consEnv (inrD vx) ρ) m1) := by
        have h1 := (hRm hSubM_s1).2.2
        have h2 := (hRm (hSubM_s1.right_refl hClosed)).2.2
        rw [← subst_substs_up m1 _ γ1, ← subst_substs_up m2 _ γ1] at h1 h2
        exact relTyInf_trans hClosed hpm h1 (relTyInf_symm hClosed hpm h2)
      exact relTmInf_conv hClosed hpm hpcr hSubM_s1_m1
        (.conv hCaseEq (substValCongTy hClosed hm1.isType hs1_eq)) hLR
    | _ => exact relTmInf_bot _ _ _ _ _
  | _ => exact relTmInf_bot _ _ _ _ _

/-- Eliminator helper for `elimNat` (used by `HasType.elimNat` and `DefEq.congElimNat`). -/
theorem fund_elimNat_aux {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx} {lm : Level}
    {ρ : EnvCPO.α} {γ1 γ2 : Nat → Expr}
    (hSub : RelSubst env Δ Γ ρ γ1 γ2)
    {m1 b1 st1 s1 m2 b2 st2 s2 : Expr}
    (hm1 : HasType env (Δ.push .nat) (substs m1 (upSubst γ1)) (.sort lm))
    (hm2 : HasType env (Δ.push .nat) (substs m2 (upSubst γ2)) (.sort lm))
    (hmEq : DefEq env (Δ.push .nat) (.sort lm) (substs m1 (upSubst γ1)) (substs m2 (upSubst γ2)))
    (hb1 : HasType env Δ (substs b1 γ1) (subst (substs m1 (upSubst γ1)) .zero))
    (hb2 : HasType env Δ (substs b2 γ2) (subst (substs m2 (upSubst γ2)) .zero))
    (hbEq : DefEq env Δ (subst (substs m1 (upSubst γ1)) .zero) (substs b1 γ1) (substs b2 γ2))
    (hst1 : HasType env ((Δ.push .nat).push (substs m1 (upSubst γ1))) (substs st1 (upSubst (upSubst γ1)))
      (subst (lift (substs m1 (upSubst γ1)) 2 1) (.succ (.var 1))))
    (hst2 : HasType env ((Δ.push .nat).push (substs m2 (upSubst γ2))) (substs st2 (upSubst (upSubst γ2)))
      (subst (lift (substs m2 (upSubst γ2)) 2 1) (.succ (.var 1))))
    (hstEq : DefEq env ((Δ.push .nat).push (substs m1 (upSubst γ1)))
      (subst (lift (substs m1 (upSubst γ1)) 2 1) (.succ (.var 1)))
      (substs st1 (upSubst (upSubst γ1))) (substs st2 (upSubst (upSubst γ2))))
    (hpb : pD (eval env ρ (subst m1 .zero)) (eval env ρ b1) = eval env ρ b1)
    (hpst : ∀ {ρ'}, EnvSat env ((Γ.push .nat).push m1) ρ' →
      pD (eval env ρ' (subst (lift m1 2 1) (.succ (.var 1)))) (eval env ρ' st1) = eval env ρ' st1)
    (hRb : RelTmInf env Δ (subst (substs m1 (upSubst γ1)) .zero) (substs b1 γ1) (substs b2 γ2) (eval env ρ b1))
    (hsEq : DefEq env Δ .nat (substs s1 γ1) (substs s2 γ2))
    (hps : pD natD (eval env ρ s1) = eval env ρ s1)
    (hRs : RelTmInf env Δ .nat (substs s1 γ1) (substs s2 γ2) (eval env ρ s1))
    (hRm : ∀ {Δ'} {ρ' : EnvCPO.α} {γ1' γ2' : Nat → Expr},
      RelSubst env Δ' (Γ.push .nat) ρ' γ1' γ2' →
      pTy (eval env ρ' m1) = eval env ρ' m1 ∧
      DefEqTy env Δ' (substs m1 γ1') (substs m2 γ2') ∧
      RelTyInf env Δ' (substs m1 γ1') (substs m2 γ2') (eval env ρ' m1))
    (hRst : ∀ {Δ'} {ρ' : EnvCPO.α} {γ1' γ2' : Nat → Expr},
      RelSubst env Δ' ((Γ.push .nat).push m1) ρ' γ1' γ2' →
      pD (eval env ρ' (subst (lift m1 2 1) (.succ (.var 1)))) (eval env ρ' st1) = eval env ρ' st1 ∧
      DefEq env Δ' (substs (subst (lift m1 2 1) (.succ (.var 1))) γ1') (substs st1 γ1') (substs st2 γ2') ∧
      RelTmInf env Δ' (substs (subst (lift m1 2 1) (.succ (.var 1))) γ1') (substs st1 γ1') (substs st2 γ2') (eval env ρ' st1)) :
    RelTmInf env Δ (subst (substs m1 (upSubst γ1)) (substs s1 γ1))
      (.elimNat (substs m1 (upSubst γ1)) (substs b1 γ1) (substs st1 (upSubst (upSubst γ1))) (substs s1 γ1))
      (.elimNat (substs m2 (upSubst γ2)) (substs b2 γ2) (substs st2 (upSubst (upSubst γ2))) (substs s2 γ2))
      (eval env ρ (.elimNat m1 b1 st1 s1)) := by
  have hwfΔ := hSub.ctxWF_target
  have hnatR : RelTyInf env Δ .nat .nat natD :=
    relTyInf_nat_iff.mpr ⟨⟨.refl _, (HasType.nat hwfΔ).isType⟩, ⟨.refl _, (HasType.nat hwfΔ).isType⟩⟩
  have hpNat : pTy natD = natD := by
    rw [pTy, pD_eq_pDStep]; simp [pDStep, sortD, natD, unfold_fold, pTyStep]
  have hcong : ∀ {u1 u2}, DefEq env Δ .nat u1 u2 →
      DefEq env Δ (subst (substs m1 (upSubst γ1)) u1)
        (.elimNat (substs m1 (upSubst γ1)) (substs b1 γ1) (substs st1 (upSubst (upSubst γ1))) u1)
        (.elimNat (substs m2 (upSubst γ2)) (substs b2 γ2) (substs st2 (upSubst (upSubst γ2))) u2) := by
    intro u1 u2 hu
    have ⟨_, hu2⟩ := defEq_reg hClosed hu
    exact .congElimNat hu hmEq hbEq hstEq
      (.conv (.elimNat hm2 hb2 hst2 hu2) (.symm (substCongTy hClosed (.ofSort hmEq) hu)))
  let stHom := (evalHom st1).comp (extRawHom.comp ((extRawHom.comp ContHom.fst).pair ContHom.snd))
  change RelTmInf env Δ _ _ _ (Dom.sup (fun k => (elimNatHom_k (evalHom b1) stHom k).fn ((deltaInf env, ρ), eval env ρ s1)))
  refine relTmInf_sup _ (fun k => elimNatHom_k_mono (evalHom b1) stHom k ((deltaInf env, ρ), eval env ρ s1)) (fun k => ?_)
  suffices hgen : ∀ k {u1 u2 : Expr} {vu : D},
      DefEq env Δ .nat u1 u2 → pD natD vu = vu → RelTmInf env Δ .nat u1 u2 vu →
      RelTmInf env Δ (subst (substs m1 (upSubst γ1)) u1)
        (.elimNat (substs m1 (upSubst γ1)) (substs b1 γ1) (substs st1 (upSubst (upSubst γ1))) u1)
        (.elimNat (substs m2 (upSubst γ2)) (substs b2 γ2) (substs st2 (upSubst (upSubst γ2))) u2)
        ((elimNatHom_k (evalHom b1) stHom k).fn ((deltaInf env, ρ), vu)) from
    hgen k hsEq hps hRs
  intro k; induction k with
  | zero => intro _ _ _ _ _ _; exact relTmInf_bot _ _ _ _ _
  | succ k ih =>
    intro u1 u2 vu huEq hpu hRu
    simp only [elimNatHom_k, elimNatStep]
    cases hvu : unfoldD vu with
    | atom t =>
      cases t with
      | zero =>
        have hvuZ : vu = zeroD := by rw [← foldD_unfoldD vu, hvu]; rfl
        rw [hvuZ] at hRu
        obtain ⟨hz1, hz2⟩ := relTmInf_zero_iff.mp hRu
        have hSubZ : RelSubst env Δ (Γ.push .nat) (consEnv zeroD ρ) (consSubst .zero γ1) (consSubst .zero γ2) :=
          .cons hSub hpNat (HasType.nat hwfΔ).isType hnatR (.refl (.zero hwfΔ)) pD_nat_zero
            (relTmInf_zero_iff.mpr ⟨⟨.inl (.refl _), .refl (.zero hwfΔ)⟩, ⟨.inl (.refl _), .refl (.zero hwfΔ)⟩⟩)
        obtain ⟨hpmZ, hmZ_eq, hRmZ⟩ := hRm hSubZ
        rw [← subst_substs_up m1 .zero γ1, ← subst_substs_up m2 .zero γ2] at hmZ_eq hRmZ
        have hRmZ11 := relTyInf_left_refl hClosed hpmZ hRmZ
        have hpb' : pD (eval env (consEnv zeroD ρ) m1) (eval env ρ b1) = eval env ρ b1 := by
          have h := hpb; unfold eval at h; rw [eval_subst] at h; exact h
        have hr1 : Reduces env (.elimNat (substs m1 (upSubst γ1)) (substs b1 γ1) (substs st1 (upSubst (upSubst γ1))) u1) (substs b1 γ1) := by
          rcases hz1.1 with hr | hr
          · exact (Reduces.congElimNat hr).trans (.single .iotaNatZero)
          · exact (Reduces.congElimNat hr).trans (.single .iotaNatLitZero)
        have hr2 : Reduces env (.elimNat (substs m2 (upSubst γ2)) (substs b2 γ2) (substs st2 (upSubst (upSubst γ2))) u2) (substs b2 γ2) := by
          rcases hz2.1 with hr | hr
          · exact (Reduces.congElimNat hr).trans (.single .iotaNatZero)
          · exact (Reduces.congElimNat hr).trans (.single .iotaNatLitZero)
        have heq1 : DefEq env Δ (subst (substs m1 (upSubst γ1)) .zero)
            (.elimNat (substs m1 (upSubst γ1)) (substs b1 γ1) (substs st1 (upSubst (upSubst γ1))) u1) (substs b1 γ1) := by
          have h1 := DefEq.congElimNat hz1.2 (.refl hm1) (.refl hb1) (.refl hst1)
            (.conv (.elimNat hm1 hb1 hst1 (.zero hwfΔ)) (substValCongTy hClosed hm1.isType (.symm hz1.2)))
          exact .trans (.conv h1 (substValCongTy hClosed hm1.isType hz1.2)) (.iotaNatZero hm1 hb1 hst1)
        have heq2 : DefEq env Δ (subst (substs m1 (upSubst γ1)) .zero)
            (.elimNat (substs m2 (upSubst γ2)) (substs b2 γ2) (substs st2 (upSubst (upSubst γ2))) u2) (substs b2 γ2) := by
          have h2 := DefEq.congElimNat hz2.2 (.refl hm2) (.refl hb2) (.refl hst2)
            (.conv (.elimNat hm2 hb2 hst2 (.zero hwfΔ)) (substValCongTy hClosed hm2.isType (.symm hz2.2)))
          have h2' := DefEq.trans (.conv h2 (substValCongTy hClosed hm2.isType hz2.2)) (.iotaNatZero hm2 hb2 hst2)
          exact .conv h2' (.symm hmZ_eq)
        have hL := relTmInf_reduces_left hClosed hpb' hRmZ11 hr1 heq1 hbEq hRb
        have hLR := relTmInf_reduces_right hClosed hpmZ hpb' hRmZ11 hr2 heq2 (.trans heq1 hbEq) hL
        have hSubZu : RelSubst env Δ (Γ.push .nat) (consEnv zeroD ρ) (consSubst .zero γ1) (consSubst u1 γ1) :=
          .cons (hSub.left_refl hClosed) hpNat (HasType.nat hwfΔ).isType hnatR (.symm hz1.2) pD_nat_zero
            (relTmInf_zero_iff.mpr ⟨⟨.inl (.refl _), .refl (.zero hwfΔ)⟩, hz1⟩)
        have hRmZu : RelTyInf env Δ (subst (substs m1 (upSubst γ1)) .zero) (subst (substs m1 (upSubst γ1)) u1)
            (eval env (consEnv zeroD ρ) m1) := by
          have h1 := (hRm hSubZu).2.2; have h2 := (hRm (hSubZu.right_refl hClosed)).2.2
          rw [← subst_substs_up m1 _ γ1, ← subst_substs_up m2 _ γ1] at h1 h2
          exact relTyInf_trans hClosed hpmZ h1 (relTyInf_symm hClosed hpmZ h2)
        exact relTmInf_conv hClosed hpmZ hpb' hRmZu
          (.conv (hcong huEq) (substValCongTy hClosed hm1.isType hz1.2)) hLR
      | _ => exact relTmInf_bot _ _ _ _ _
    | tag1 t vm =>
      cases t with
      | succ =>
        have hvuS : vu = succD vm := by rw [← foldD_unfoldD vu, hvu]; rfl
        have hpm_vm : pD natD vm = vm := by
          rw [hvuS, pD_nat_succ] at hpu
          have h := congrArg projTag1D hpu
          simp [projTag1D, succD, unfold_fold] at h; exact h
        rw [hvuS] at hRu
        obtain ⟨k1, k2, hs1, hs2, hkEq, hrk⟩ := relTmInf_succ_iff.mp hRu
        have ⟨hk1, hk2⟩ := defEq_reg hClosed hkEq
        let recV := (elimNatHom_k (evalHom b1) stHom k).fn ((deltaInf env, ρ), vm)
        have hrecR := ih hkEq hpm_vm hrk
        have hrecEq := hcong hkEq
        have hprecV : pD (eval env (consEnv vm ρ) m1) recV = recV :=
          pD_elimNat_k hSub.envSat hpb hpst k vm hpm_vm
        have hSub1 : RelSubst env Δ (Γ.push .nat) (consEnv vm ρ) (consSubst k1 γ1) (consSubst k2 γ2) :=
          .cons hSub hpNat (HasType.nat hwfΔ).isType hnatR hkEq hpm_vm hrk
        obtain ⟨hpm_vm_ty, hm_k12, hRm_k12⟩ := hRm hSub1
        have hSub2 : RelSubst env Δ ((Γ.push .nat).push m1) (consEnv recV (consEnv vm ρ))
            (consSubst (.elimNat (substs m1 (upSubst γ1)) (substs b1 γ1) (substs st1 (upSubst (upSubst γ1))) k1) (consSubst k1 γ1))
            (consSubst (.elimNat (substs m2 (upSubst γ2)) (substs b2 γ2) (substs st2 (upSubst (upSubst γ2))) k2) (consSubst k2 γ2)) := by
          refine .cons hSub1 hpm_vm_ty ?_ ?_ ?_ hprecV ?_
          · have h1 := (hRm hSub1).2.1; have h2 := (hRm (hSub1.right_refl hClosed)).2.1
            exact .trans h1 (.symm h2)
          · have h1 := (hRm hSub1).2.2; have h2 := (hRm (hSub1.right_refl hClosed)).2.2
            exact relTyInf_trans hClosed hpm_vm_ty h1 (relTyInf_symm hClosed hpm_vm_ty h2)
          · rw [← subst_substs_up m1 k1 γ1]; exact hrecEq
          · rw [← subst_substs_up m1 k1 γ1]; exact hrecR
        obtain ⟨hpstV, hstV_eq, hRstV⟩ := hRst hSub2
        have hsubM_succ : ∀ m x r γ,
            substs (subst (lift m 2 1) (.succ (.var 1))) (consSubst r (consSubst x γ)) =
              subst (substs m (upSubst γ)) (.succ x) := by
          intro m x r γ
          rw [substs_subst, substs_lift]
          have hfn : (fun i => if i ≥ 1 then upSubst (consSubst r (consSubst x γ)) (i + 2)
              else upSubst (consSubst r (consSubst x γ)) i) = upSubst γ := by
            funext i; cases i with
            | zero => simp [upSubst, consSubst]
            | succ j => simp [upSubst, consSubst, liftSubst]
          rw [hfn]; simp only [substs, consSubst]
        have hsubM_ev : eval env (consEnv recV (consEnv vm ρ)) (subst (lift m1 2 1) (.succ (.var 1))) =
            eval env (consEnv (succD vm) ρ) m1 := by
          unfold eval; rw [eval_subst, eval_lift]
          apply congrArg (fun ρ' => (evalHom m1).fn (deltaInf env, ρ'))
          funext i; cases i with
          | zero => rfl
          | succ j => simp [dropAt, consEnv]
        rw [hsubM_succ, ← subst2_substs_up2_eq st1 _ _ γ1, ← subst2_substs_up2_eq st2 _ _ γ2] at hstV_eq hRstV
        rw [hsubM_ev] at hpstV
        have hp_svm : pD natD (succD vm) = succD vm := by rw [pD_nat_succ, hpm_vm]
        have hSubS : RelSubst env Δ (Γ.push .nat) (consEnv (succD vm) ρ)
            (consSubst (.succ k1) γ1) (consSubst (.succ k2) γ2) :=
          .cons hSub hpNat (HasType.nat hwfΔ).isType hnatR (.congSucc hkEq) hp_svm
            (relTmInf_succ_iff.mpr ⟨k1, k2, ⟨.inl (.refl _), .refl (.succ hk1)⟩,
              ⟨.inl (.refl _), .refl (.succ hk2)⟩, hkEq, hrk⟩)
        obtain ⟨hpmS, hmS_eq, hRmS⟩ := hRm hSubS
        rw [← subst_substs_up m1 (.succ k1) γ1, ← subst_substs_up m2 (.succ k2) γ2] at hmS_eq hRmS
        have hRmS11 := relTyInf_left_refl hClosed hpmS hRmS
        have hr1 : Reduces env (.elimNat (substs m1 (upSubst γ1)) (substs b1 γ1) (substs st1 (upSubst (upSubst γ1))) u1)
            (subst2 (substs st1 (upSubst (upSubst γ1))) k1 (.elimNat (substs m1 (upSubst γ1)) (substs b1 γ1) (substs st1 (upSubst (upSubst γ1))) k1)) := by
          rcases hs1.1 with hr | ⟨n, hn0, hr, rfl⟩
          · exact (Reduces.congElimNat hr).trans (.single .iotaNatSucc)
          · exact (Reduces.congElimNat hr).trans (.single (.iotaNatLitSucc hn0))
        have hr2 : Reduces env (.elimNat (substs m2 (upSubst γ2)) (substs b2 γ2) (substs st2 (upSubst (upSubst γ2))) u2)
            (subst2 (substs st2 (upSubst (upSubst γ2))) k2 (.elimNat (substs m2 (upSubst γ2)) (substs b2 γ2) (substs st2 (upSubst (upSubst γ2))) k2)) := by
          rcases hs2.1 with hr | ⟨n, hn0, hr, rfl⟩
          · exact (Reduces.congElimNat hr).trans (.single .iotaNatSucc)
          · exact (Reduces.congElimNat hr).trans (.single (.iotaNatLitSucc hn0))
        have heq1 : DefEq env Δ (subst (substs m1 (upSubst γ1)) (.succ k1))
            (.elimNat (substs m1 (upSubst γ1)) (substs b1 γ1) (substs st1 (upSubst (upSubst γ1))) u1)
            (subst2 (substs st1 (upSubst (upSubst γ1))) k1 (.elimNat (substs m1 (upSubst γ1)) (substs b1 γ1) (substs st1 (upSubst (upSubst γ1))) k1)) := by
          have h1 := DefEq.congElimNat hs1.2 (.refl hm1) (.refl hb1) (.refl hst1)
            (.conv (.elimNat hm1 hb1 hst1 (.succ hk1)) (substValCongTy hClosed hm1.isType (.symm hs1.2)))
          exact .trans (.conv h1 (substValCongTy hClosed hm1.isType hs1.2)) (.iotaNatSucc hm1 hb1 hst1 hk1)
        have heq2 : DefEq env Δ (subst (substs m1 (upSubst γ1)) (.succ k1))
            (.elimNat (substs m2 (upSubst γ2)) (substs b2 γ2) (substs st2 (upSubst (upSubst γ2))) u2)
            (subst2 (substs st2 (upSubst (upSubst γ2))) k2 (.elimNat (substs m2 (upSubst γ2)) (substs b2 γ2) (substs st2 (upSubst (upSubst γ2))) k2)) := by
          have h2 := DefEq.congElimNat hs2.2 (.refl hm2) (.refl hb2) (.refl hst2)
            (.conv (.elimNat hm2 hb2 hst2 (.succ hk2)) (substValCongTy hClosed hm2.isType (.symm hs2.2)))
          have h2' := DefEq.trans (.conv h2 (substValCongTy hClosed hm2.isType hs2.2)) (.iotaNatSucc hm2 hb2 hst2 hk2)
          exact .conv h2' (.symm hmS_eq)
        have hL := relTmInf_reduces_left hClosed hpstV hRmS11 hr1 heq1 hstV_eq hRstV
        have hLR := relTmInf_reduces_right hClosed hpmS hpstV hRmS11 hr2 heq2 (.trans heq1 hstV_eq) hL
        have hSubSu : RelSubst env Δ (Γ.push .nat) (consEnv (succD vm) ρ)
            (consSubst (.succ k1) γ1) (consSubst u1 γ1) :=
          .cons (hSub.left_refl hClosed) hpNat (HasType.nat hwfΔ).isType hnatR (.symm hs1.2) hp_svm
            (relTmInf_succ_iff.mpr ⟨k1, k1, ⟨.inl (.refl _), .refl (.succ hk1)⟩, hs1, .refl hk1,
              relTmInf_left_refl hClosed hpNat hpm_vm hnatR hkEq hrk⟩)
        have hRmSu : RelTyInf env Δ (subst (substs m1 (upSubst γ1)) (.succ k1)) (subst (substs m1 (upSubst γ1)) u1)
            (eval env (consEnv (succD vm) ρ) m1) := by
          have h1 := (hRm hSubSu).2.2; have h2 := (hRm (hSubSu.right_refl hClosed)).2.2
          rw [← subst_substs_up m1 _ γ1, ← subst_substs_up m2 _ γ1] at h1 h2
          exact relTyInf_trans hClosed hpmS h1 (relTyInf_symm hClosed hpmS h2)
        exact relTmInf_conv hClosed hpmS hpstV hRmSu
          (.conv (hcong huEq) (substValCongTy hClosed hm1.isType hs1.2)) hLR
      | _ => dsimp only; exact relTmInf_bot _ _ _ _ _
    | _ => dsimp only; exact relTmInf_bot _ _ _ _ _

/-- Eliminator helper for `j` (used by `HasType.j` and `DefEq.congJ`). -/
theorem fund_j_aux {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx} {la lm : Level}
    {ρ : EnvCPO.α} {γ1 γ2 : Nat → Expr}
    (hSub : RelSubst env Δ Γ ρ γ1 γ2)
    {aTy lhs rhs m1 b1 eq1 m2 b2 eq2 : Expr}
    (hA1 : HasType env Δ (substs aTy γ1) (.sort la))
    (hA2 : HasType env Δ (substs aTy γ2) (.sort la))
    (hAEq : DefEq env Δ (.sort la) (substs aTy γ1) (substs aTy γ2))
    (hpA : pTy (eval env ρ aTy) = eval env ρ aTy)
    (hRA : RelTyInf env Δ (substs aTy γ1) (substs aTy γ2) (eval env ρ aTy))
    (hlhsEq : DefEq env Δ (substs aTy γ1) (substs lhs γ1) (substs lhs γ2))
    (hplhs : pD (eval env ρ aTy) (eval env ρ lhs) = eval env ρ lhs)
    (hRlhs : RelTmInf env Δ (substs aTy γ1) (substs lhs γ1) (substs lhs γ2) (eval env ρ lhs))
    (hrhsEq : DefEq env Δ (substs aTy γ1) (substs rhs γ1) (substs rhs γ2))
    (hm1 : HasType env ((Δ.push (substs aTy γ1)).push (.id (lift (substs aTy γ1) 1 0) (lift (substs lhs γ1) 1 0) (.var 0)))
      (substs m1 (upSubst (upSubst γ1))) (.sort lm))
    (hm2 : HasType env ((Δ.push (substs aTy γ2)).push (.id (lift (substs aTy γ2) 1 0) (lift (substs lhs γ2) 1 0) (.var 0)))
      (substs m2 (upSubst (upSubst γ2))) (.sort lm))
    (hb1 : HasType env Δ (substs b1 γ1) (subst2 (substs m1 (upSubst (upSubst γ1))) (substs lhs γ1) (.refl (substs aTy γ1) (substs lhs γ1))))
    (hb2 : HasType env Δ (substs b2 γ2) (subst2 (substs m2 (upSubst (upSubst γ2))) (substs lhs γ2) (.refl (substs aTy γ2) (substs lhs γ2))))
    (hbEq : DefEq env Δ (subst2 (substs m1 (upSubst (upSubst γ1))) (substs lhs γ1) (.refl (substs aTy γ1) (substs lhs γ1)))
      (substs b1 γ1) (substs b2 γ2))
    (hRb : RelTmInf env Δ (subst2 (substs m1 (upSubst (upSubst γ1))) (substs lhs γ1) (.refl (substs aTy γ1) (substs lhs γ1)))
      (substs b1 γ1) (substs b2 γ2) (eval env ρ b1))
    (_heqEq : DefEq env Δ (.id (substs aTy γ1) (substs lhs γ1) (substs rhs γ1)) (substs eq1 γ1) (substs eq2 γ2))
    (hpeq : pD (eval env ρ (.id aTy lhs rhs)) (eval env ρ eq1) = eval env ρ eq1)
    (hReq : RelTmInf env Δ (.id (substs aTy γ1) (substs lhs γ1) (substs rhs γ1)) (substs eq1 γ1) (substs eq2 γ2) (eval env ρ eq1))
    (hJEq : DefEq env Δ (subst2 (substs m1 (upSubst (upSubst γ1))) (substs rhs γ1) (substs eq1 γ1))
      (.j (substs m1 (upSubst (upSubst γ1))) (substs b1 γ1) (substs eq1 γ1))
      (.j (substs m2 (upSubst (upSubst γ2))) (substs b2 γ2) (substs eq2 γ2)))
    (hRm : ∀ {Δ'} {ρ' : EnvCPO.α} {γ1' γ2' : Nat → Expr},
      RelSubst env Δ' ((Γ.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0))) ρ' γ1' γ2' →
      pTy (eval env ρ' m1) = eval env ρ' m1 ∧
      DefEqTy env Δ' (substs m1 γ1') (substs m2 γ2') ∧
      RelTyInf env Δ' (substs m1 γ1') (substs m2 γ2') (eval env ρ' m1)) :
    RelTmInf env Δ (subst2 (substs m1 (upSubst (upSubst γ1))) (substs rhs γ1) (substs eq1 γ1))
      (.j (substs m1 (upSubst (upSubst γ1))) (substs b1 γ1) (substs eq1 γ1))
      (.j (substs m2 (upSubst (upSubst γ2))) (substs b2 γ2) (substs eq2 γ2))
      (eval env ρ (.j m1 b1 eq1)) := by
  have hwfΔ := hSub.ctxWF_target
  have ⟨hlhs1, hlhs2⟩ := defEq_reg hClosed hlhsEq
  have ⟨hrhs1, hrhs2⟩ := defEq_reg hClosed hrhsEq
  have hId1 : HasType env Δ (.id (substs aTy γ1) (substs lhs γ1) (substs rhs γ1)) (.sort la) :=
    .id hA1 hlhs1 hrhs1
  have hId12 : DefEq env Δ (.sort la) (.id (substs aTy γ1) (substs lhs γ1) (substs rhs γ1))
      (.id (substs aTy γ2) (substs lhs γ2) (substs rhs γ2)) :=
    .congId hAEq hlhsEq hrhsEq
  change RelTmInf env Δ _ _ _
    ((matchTag1Hom .refl
      (pDHom.comp (((evalHom m1).comp (extRawHom.comp ((extRawHom.comp (ContHom.fst.pair ContHom.snd)).pair
        (tag1Hom .refl ContHom.snd)))).pair ((evalHom b1).comp ContHom.fst))) (evalHom eq1)).fn (deltaInf env, ρ))
  simp only [matchTag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, extRawHom, tag1Hom]
  change RelTmInf env Δ _ _ _
    (match unfoldD (eval env ρ eq1) with
    | .tag1 t vz =>
      if t = .refl then pD (eval env (consEnv (reflD vz) (consEnv vz ρ)) m1) (eval env ρ b1) else botD
    | _ => botD)
  cases hequ : unfoldD (eval env ρ eq1) with
  | tag1 t vz =>
    cases t with
    | refl =>
      simp only [↓reduceIte]
      have heq_r : eval env ρ eq1 = reflD vz := by rw [← foldD_unfoldD (eval env ρ eq1), hequ]; rfl
      have hpvz : pD (eval env ρ aTy) vz = vz ∧
          pD (idD (eval env ρ aTy) (eval env ρ lhs) vz) (reflD vz) = reflD vz := by
        have h1 := hpeq; rw [heq_r] at h1
        change pD (idD (eval env ρ aTy) (eval env ρ lhs) (eval env ρ rhs)) (reflD vz) = reflD vz at h1
        rw [pD_id_refl] at h1
        have h2 := congrArg projTag1D h1
        simp [projTag1D, reflD, unfold_fold] at h2
        have hle_l : Dom.le vz (eval env ρ lhs) := by
          rw [← h2]; exact Dom.le_trans (pD_defl _ _) (Dom.le_trans (meetD_le_right _ _) (meetD_le_left _ _))
        have hpz : pD (eval env ρ aTy) vz = vz := by
          rw [← h2, pD_idem]
        refine ⟨hpz, ?_⟩
        rw [pD_id_refl]; apply congrArg reflD
        have hm : meetD (eval env ρ lhs) vz = vz :=
          Dom.le_antisymm (meetD_le_right _ _) (meetDom.le_meet vz (eval env ρ lhs) vz hle_l (Dom.le_refl vz))
        rw [hm, meetD_self, hpz]
      obtain ⟨hpz, hpRefl⟩ := hpvz
      rw [heq_r] at hReq
      have hredId : TypedReducesTy env Δ (lift (.id (substs aTy γ1) (substs lhs γ1) (substs rhs γ1)) 0 0)
          (.id (substs aTy γ1) (substs lhs γ1) (substs rhs γ1)) := by
        rw [lift_zero]; exact ⟨.refl _, hId1.isType⟩
      obtain ⟨t1', x1, t2', x2, hr1, hr2, hxEq, hlx1, hrx1, hRx, hRlx1, hRrx1⟩ :=
        relTmInf_refl_iff.mp hReq .zero hwfΔ _ _ _ hredId
      simp only [lift_zero] at hr1 hr2
      have hRA11 := relTyInf_left_refl hClosed hpA hRA
      have hlr1 : DefEq env Δ (substs aTy γ1) (substs lhs γ1) (substs rhs γ1) := .trans hlx1 (.symm hrx1)
      have hRlr1 : RelTmInf env Δ (substs aTy γ1) (substs lhs γ1) (substs rhs γ1) vz :=
        relTmInf_trans hClosed hpz hRA11 hlx1 (.symm hrx1) hRlx1
          (relTmInf_symm hClosed hpA hpz hRA11 hrx1 hRrx1)
      have hRll1 : RelTmInf env Δ (substs aTy γ1) (substs lhs γ1) (substs lhs γ1) vz :=
        relTmInf_left_refl hClosed hpA hpz hRA11 hlx1 hRlx1
      have hle_z_lhs : Dom.le vz (eval env ρ lhs) := by
        have h1 := hpeq; rw [heq_r] at h1
        change pD (idD (eval env ρ aTy) (eval env ρ lhs) (eval env ρ rhs)) (reflD vz) = reflD vz at h1
        rw [pD_id_refl] at h1
        have h2 := congrArg projTag1D h1
        simp [projTag1D, reflD, unfold_fold] at h2
        rw [← h2]; exact Dom.le_trans (pD_defl _ _) (Dom.le_trans (meetD_le_right _ _) (meetD_le_left _ _))
      have hRlhs_z : RelTmInf env Δ (substs aTy γ1) (substs lhs γ1) (substs lhs γ2) vz :=
        relTmInf_mono hle_z_lhs hRlhs
      -- Helper to build `RelTyInf` for `.id (substs aTy γ1) (substs lhs γ1) u1` vs `u2`
      have hmkIdRel : ∀ {u1 u2 γa γb},
          DefEq env Δ (.sort la) (substs aTy γa) (substs aTy γb) →
          RelTyInf env Δ (substs aTy γa) (substs aTy γb) (eval env ρ aTy) →
          DefEq env Δ (substs aTy γa) (substs lhs γa) (substs lhs γb) →
          RelTmInf env Δ (substs aTy γa) (substs lhs γa) (substs lhs γb) (eval env ρ lhs) →
          DefEq env Δ (substs aTy γa) u1 u2 →
          RelTmInf env Δ (substs aTy γa) u1 u2 vz →
          RelTyInf env Δ (.id (substs aTy γa) (substs lhs γa) u1) (.id (substs aTy γb) (substs lhs γb) u2)
            (idD (eval env ρ aTy) (eval env ρ lhs) vz) := by
        intro u1 u2 γa γb hae hra hle hrl hue hru
        have hEq := DefEq.congId hae hle hue
        exact relTyInf_id_iff.mpr ⟨_, _, _, _, _, _, ⟨.refl _, (DefEqTy.ofSort hEq).isType_left⟩,
          ⟨.refl _, (DefEqTy.ofSort hEq).isType_right⟩, DefEqTy.ofSort hEq, DefEqTy.ofSort hae, hle, hue, hra, hrl, hru⟩
      -- Helper to build `RelTmInf` for `.refl (substs aTy γa) (substs lhs γa)` vs `.refl (substs aTy γb) (substs lhs γb)`
      have hmkReflRel : ∀ {u1},
          DefEq env Δ (substs aTy γ1) (substs lhs γ1) u1 →
          RelTmInf env Δ (substs aTy γ1) (substs lhs γ1) u1 vz →
          RelTmInf env Δ (.id (substs aTy γ1) (substs lhs γ1) u1)
            (.refl (substs aTy γ1) (substs lhs γ1)) (.refl (substs aTy γ2) (substs lhs γ2)) (reflD vz) := by
        intro u1 hlu hRlu
        have hId_u : DefEq env Δ (.sort la) (.id (substs aTy γ1) (substs lhs γ1) u1)
            (.id (substs aTy γ1) (substs lhs γ1) u1) :=
          .refl (.id hA1 hlhs1 (defEq_reg hClosed hlu).2)
        have hId_12 : DefEq env Δ (.sort la) (.id (substs aTy γ1) (substs lhs γ1) u1)
            (.id (substs aTy γ2) (substs lhs γ2) (substs lhs γ2)) :=
          .congId hAEq hlhsEq (.trans (.symm hlu) hlhsEq)
        apply relTmInf_refl_iff.mpr
        intro k ctx' hExt hwf' aT x y hred
        have hlift : lift (.id (substs aTy γ1) (substs lhs γ1) u1) k 0 =
            .id (lift (substs aTy γ1) k 0) (lift (substs lhs γ1) k 0) (lift u1 k 0) := by
          cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
        have hred' := hred.1; rw [hlift] at hred'
        have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred' (.refl _)
        injection hdet with ha hx hy; subst ha; subst hx; subst hy
        have hl1 : lift (.refl (substs aTy γ1) (substs lhs γ1)) k 0 =
            .refl (lift (substs aTy γ1) k 0) (lift (substs lhs γ1) k 0) := by
          cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
        have hl2 : lift (.refl (substs aTy γ2) (substs lhs γ2)) k 0 =
            .refl (lift (substs aTy γ2) k 0) (lift (substs lhs γ2) k 0) := by
          cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
        rw [hl1, hl2]
        have hA1' : HasType env ctx' (lift (substs aTy γ1) k 0) (.sort la) := by simpa [lift] using weaken_ext hClosed hExt hwf' hA1
        have hA2' : HasType env ctx' (lift (substs aTy γ2) k 0) (.sort la) := by simpa [lift] using weaken_ext hClosed hExt hwf' hA2
        have hlhs1' := weaken_ext hClosed hExt hwf' hlhs1
        have hlhs2' := weaken_ext hClosed hExt hwf' (.conv hlhs2 (.ofSort hAEq))
        have hlu' := liftCong_ext hClosed hExt hwf' hlu
        have hId_12' : DefEq env ctx' (.sort la) (.id (lift (substs aTy γ1) k 0) (lift (substs lhs γ1) k 0) (lift u1 k 0))
            (.id (lift (substs aTy γ2) k 0) (lift (substs lhs γ2) k 0) (lift (substs lhs γ2) k 0)) := by
          have h := liftCong_ext hClosed hExt hwf' hId_12
          have hlift2 : lift (.id (substs aTy γ2) (substs lhs γ2) (substs lhs γ2)) k 0 =
              .id (lift (substs aTy γ2) k 0) (lift (substs lhs γ2) k 0) (lift (substs lhs γ2) k 0) := by
            cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
          rw [hlift, hlift2] at h; simpa [lift] using h
        have hId_l : DefEq env ctx' (.sort la) (.id (lift (substs aTy γ1) k 0) (lift (substs lhs γ1) k 0) (lift (substs lhs γ1) k 0))
            (.id (lift (substs aTy γ1) k 0) (lift (substs lhs γ1) k 0) (lift u1 k 0)) :=
          .congId (.refl hA1') (.refl hlhs1') hlu'
        exact ⟨_, lift (substs lhs γ1) k 0, _, lift (substs lhs γ2) k 0,
          ⟨.refl _, .refl (.conv (.refl hA1' hlhs1') (.ofSort hId_l))⟩,
          ⟨.refl _, .refl (.conv (.refl hA2' hlhs2') (.symm (.ofSort hId_12')))⟩,
          liftCong_ext hClosed hExt hwf' hlhsEq, .refl hlhs1', .symm hlu',
          relTmInf_weaken hClosed hExt hwf' hRlhs_z,
          relTmInf_weaken hClosed hExt hwf' hRll1,
          relTmInf_symm hClosed hpA hpz (relTyInf_weaken hClosed hExt hwf' hRA11) hlu' (relTmInf_weaken hClosed hExt hwf' hRlu)⟩
      -- Build `hSubM_12` for `m1` at `(lhs1, refl A1 lhs1)` vs `m2` at `(lhs2, refl A2 lhs2)`
      have hpId : pTy (idD (eval env ρ aTy) (eval env ρ lhs) vz) = idD (eval env ρ aTy) (eval env ρ lhs) vz := by
        rw [pTy, pD_eq_pDStep]; simp only [pDStep, sortD, idD, unfold_fold, pTyStep, ContHom.comp]
        change idD (pTy (eval env ρ aTy)) (pD (pTy (eval env ρ aTy)) (eval env ρ lhs)) (pD (pTy (eval env ρ aTy)) vz) = _
        rw [hpA, hplhs, hpz]; rfl
      have hSubM_base : RelSubst env Δ ((Γ.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)))
          (consEnv (reflD vz) (consEnv vz ρ))
          (consSubst (.refl (substs aTy γ1) (substs lhs γ1)) (consSubst (substs lhs γ1) γ1))
          (consSubst (.refl (substs aTy γ2) (substs lhs γ2)) (consSubst (substs lhs γ2) γ2)) := by
        have h1 : RelSubst env Δ (Γ.push aTy) (consEnv vz ρ) (consSubst (substs lhs γ1) γ1) (consSubst (substs lhs γ2) γ2) :=
          .cons hSub hpA (.ofSort hAEq) hRA hlhsEq hpz hRlhs_z
        have hevId : eval env (consEnv vz ρ) (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) =
            idD (eval env ρ aTy) (eval env ρ lhs) vz := by
          unfold eval; simp only [evalHom, triHom, evalVarHom, consEnv]; rw [eval_lift1, eval_lift1]; rfl
        have hsubId1 : substs (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) (consSubst (substs lhs γ1) γ1) =
            .id (substs aTy γ1) (substs lhs γ1) (substs lhs γ1) := by
          simp only [substs, substs_lift1_cons, consSubst]
        have hsubId2 : substs (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) (consSubst (substs lhs γ2) γ2) =
            .id (substs aTy γ2) (substs lhs γ2) (substs lhs γ2) := by
          simp only [substs, substs_lift1_cons, consSubst]
        refine .cons h1 (by rw [hevId]; exact hpId) (by rw [hsubId1, hsubId2]; exact .ofSort (.congId hAEq hlhsEq hlhsEq))
          (by rw [hevId, hsubId1, hsubId2]; exact hmkIdRel hAEq hRA hlhsEq hRlhs hlhsEq hRlhs_z)
          (by rw [hsubId1]; exact .congRefl hlhsEq (.refl hA1 hlhs1) (.conv (.refl hA2 (.conv hlhs2 (.ofSort hAEq))) (.symm (.ofSort (.congId hAEq hlhsEq hlhsEq)))))
          (by rw [hevId]; exact hpRefl)
          (by rw [hsubId1]; exact hmkReflRel (.refl hlhs1) hRll1)
      obtain ⟨hpmB, hmB_eq, hRmB⟩ := hRm hSubM_base
      rw [← subst2_substs_up2_eq m1 _ _ γ1, ← subst2_substs_up2_eq m2 _ _ γ2] at hmB_eq hRmB
      have hRmB11 := relTyInf_left_refl hClosed hpmB hRmB
      -- Project `hRb` to `pD (eval m1) (eval b1)` (since `pD_defl`)
      have hRb_p : RelTmInf env Δ (subst2 (substs m1 (upSubst (upSubst γ1))) (substs lhs γ1) (.refl (substs aTy γ1) (substs lhs γ1)))
          (substs b1 γ1) (substs b2 γ2) (pD (eval env (consEnv (reflD vz) (consEnv vz ρ)) m1) (eval env ρ b1)) :=
        relTmInf_mono (pD_defl _ _) hRb
      have hp_val : pD (eval env (consEnv (reflD vz) (consEnv vz ρ)) m1)
          (pD (eval env (consEnv (reflD vz) (consEnv vz ρ)) m1) (eval env ρ b1)) =
          pD (eval env (consEnv (reflD vz) (consEnv vz ρ)) m1) (eval env ρ b1) := pD_idem _ _
      -- Bridge `eq1 ≡ .refl A1 lhs1` and `eq2 ≡ .refl A2 lhs2`
      have hId_l1 : DefEq env Δ (.sort la) (.id (substs aTy γ1) (substs lhs γ1) (substs lhs γ1))
          (.id (substs aTy γ1) (substs lhs γ1) (substs rhs γ1)) :=
        .congId (.refl hA1) (.refl hlhs1) hlr1
      have heq1_refl : DefEq env Δ (.id (substs aTy γ1) (substs lhs γ1) (substs rhs γ1))
          (substs eq1 γ1) (.refl (substs aTy γ1) (substs lhs γ1)) :=
        .trans hr1.2 (.congRefl (.symm hlx1) (defEq_reg hClosed hr1.2).2 (.conv (.refl hA1 hlhs1) (.ofSort hId_l1)))
      have hsub_id_self : ∀ (a l : Expr), subst (.id (lift a 1 0) (lift l 1 0) (.var 0)) l = .id a l l := fun a l => by
        simp only [subst, substAt, beq_self_eq_true, ↓reduceIte, lift_zero]
        exact (congrArg (fun x => Expr.id x (substAt (lift l 1 0) l 0) l) (substLift1_uncond a l)).trans
          (congrArg (fun y => Expr.id a y l) (substLift1_uncond l l))
      have hj1 : DefEq env Δ (subst2 (substs m1 (upSubst (upSubst γ1))) (substs lhs γ1) (.refl (substs aTy γ1) (substs lhs γ1)))
          (.j (substs m1 (upSubst (upSubst γ1))) (substs b1 γ1) (substs eq1 γ1)) (substs b1 γ1) := by
        have hm1_l1 := subst2ValCongTy hClosed hm1.isType hlr1
          (by rw [hsub_id_self]; exact .symm (.conv heq1_refl (.symm (.ofSort hId_l1))))
        have hc1 := DefEq.congJ hA1 hlhs1 heq1_refl (.refl hm1) (.refl hb1)
          (.conv (.j (.refl hA1 hlhs1) hm1 hb1) hm1_l1)
        exact .trans (.conv hc1 (.symm hm1_l1)) (.iotaJ hA1 hlhs1 hm1 hb1)
      have hlhs2' : HasType env Δ (substs lhs γ2) (substs aTy γ2) := .conv hlhs2 (.ofSort hAEq)
      have hlr2 : DefEq env Δ (substs aTy γ2) (substs lhs γ2) (substs rhs γ2) :=
        .conv (.trans (.symm hlhsEq) (.trans hlr1 hrhsEq)) (.ofSort hAEq)
      have hId_l2 : DefEq env Δ (.sort la) (.id (substs aTy γ2) (substs lhs γ2) (substs lhs γ2))
          (.id (substs aTy γ2) (substs lhs γ2) (substs rhs γ2)) :=
        .congId (.refl hA2) (.refl hlhs2') hlr2
      have hlx2 : DefEq env Δ (substs aTy γ2) x2 (substs lhs γ2) :=
        .conv (.trans (.symm hxEq) (.trans (.symm hlx1) hlhsEq)) (.ofSort hAEq)
      have heq2_refl : DefEq env Δ (.id (substs aTy γ2) (substs lhs γ2) (substs rhs γ2))
          (substs eq2 γ2) (.refl (substs aTy γ2) (substs lhs γ2)) :=
        .trans (.conv hr2.2 (.ofSort hId12))
          (.congRefl hlx2 (.conv (defEq_reg hClosed hr2.2).2 (.ofSort hId12)) (.conv (.refl hA2 hlhs2') (.ofSort hId_l2)))
      have hj2_raw : DefEq env Δ (subst2 (substs m2 (upSubst (upSubst γ2))) (substs lhs γ2) (.refl (substs aTy γ2) (substs lhs γ2)))
          (.j (substs m2 (upSubst (upSubst γ2))) (substs b2 γ2) (substs eq2 γ2)) (substs b2 γ2) := by
        have hm2_l2 := subst2ValCongTy hClosed hm2.isType hlr2
          (by rw [hsub_id_self]; exact .symm (.conv heq2_refl (.symm (.ofSort hId_l2))))
        have hc2 := DefEq.congJ hA2 hlhs2' heq2_refl (.refl hm2) (.refl hb2)
          (.conv (.j (.refl hA2 hlhs2') hm2 hb2) hm2_l2)
        exact .trans (.conv hc2 (.symm hm2_l2)) (.iotaJ hA2 hlhs2' hm2 hb2)
      have hj2 : DefEq env Δ (subst2 (substs m1 (upSubst (upSubst γ1))) (substs lhs γ1) (.refl (substs aTy γ1) (substs lhs γ1)))
          (.j (substs m2 (upSubst (upSubst γ2))) (substs b2 γ2) (substs eq2 γ2)) (substs b2 γ2) :=
        .conv hj2_raw (.symm hmB_eq)
      have hL := relTmInf_reduces_left hClosed hp_val hRmB11
        ((Reduces.congJ hr1.1).trans (.single .iotaJ)) hj1 hbEq hRb_p
      have hLR := relTmInf_reduces_right hClosed hpmB hp_val hRmB11
        ((Reduces.congJ hr2.1).trans (.single .iotaJ)) hj2 (.trans hj1 hbEq) hL
      -- Convert from `subst2 m1 lhs1 (refl A1 lhs1)` to `subst2 m1 rhs1 eq1`
      have hId_R1 : RelTyInf env Δ (.id (substs aTy γ1) (substs lhs γ1) (substs lhs γ1))
          (.id (substs aTy γ1) (substs lhs γ1) (substs rhs γ1)) (idD (eval env ρ aTy) (eval env ρ lhs) vz) :=
        hmkIdRel (.refl hA1) hRA11 (.refl hlhs1) (relTmInf_left_refl hClosed hpA hplhs hRA11 hlhsEq hRlhs) hlr1 hRlr1
      have hRrefl_eq1 : RelTmInf env Δ (.id (substs aTy γ1) (substs lhs γ1) (substs lhs γ1))
          (.refl (substs aTy γ1) (substs lhs γ1)) (substs eq1 γ1) (reflD vz) := by
        apply relTmInf_refl_iff.mpr
        intro k ctx' hExt hwf' aT x y hred
        have hlift : lift (.id (substs aTy γ1) (substs lhs γ1) (substs lhs γ1)) k 0 =
            .id (lift (substs aTy γ1) k 0) (lift (substs lhs γ1) k 0) (lift (substs lhs γ1) k 0) := by
          cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
        have hliftR : lift (.id (substs aTy γ1) (substs lhs γ1) (substs rhs γ1)) k 0 =
            .id (lift (substs aTy γ1) k 0) (lift (substs lhs γ1) k 0) (lift (substs rhs γ1) k 0) := by
          cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
        have hred' := hred.1; rw [hlift] at hred'
        have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred' (.refl _)
        injection hdet with ha hx hy; subst ha; subst hx; subst hy
        have hl1 : lift (.refl (substs aTy γ1) (substs lhs γ1)) k 0 =
            .refl (lift (substs aTy γ1) k 0) (lift (substs lhs γ1) k 0) := by
          cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
        have hl2 : lift (.refl t1' x1) k 0 = .refl (lift t1' k 0) (lift x1 k 0) := by
          cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
        have hA1' : HasType env ctx' (lift (substs aTy γ1) k 0) (.sort la) := by simpa [lift] using weaken_ext hClosed hExt hwf' hA1
        have hlhs1' := weaken_ext hClosed hExt hwf' hlhs1
        have hId_l1' : DefEq env ctx' (.sort la)
            (.id (lift (substs aTy γ1) k 0) (lift (substs lhs γ1) k 0) (lift (substs lhs γ1) k 0))
            (.id (lift (substs aTy γ1) k 0) (lift (substs lhs γ1) k 0) (lift (substs rhs γ1) k 0)) := by
          have h := liftCong_ext hClosed hExt hwf' hId_l1; rw [hlift, hliftR] at h; simpa [lift] using h
        have hr1w : TypedReduces env ctx' (.id (lift (substs aTy γ1) k 0) (lift (substs lhs γ1) k 0) (lift (substs lhs γ1) k 0))
            (lift (substs eq1 γ1) k 0) (.refl (lift t1' k 0) (lift x1 k 0)) := by
          have h := typedReduces_weaken hClosed hExt hwf' hr1; rw [hliftR, hl2] at h
          exact ⟨h.1, .conv h.2 (.symm (.ofSort hId_l1'))⟩
        rw [hl1]
        exact ⟨_, lift (substs lhs γ1) k 0, _, lift x1 k 0,
          ⟨.refl _, .refl (.refl hA1' hlhs1')⟩, hr1w,
          liftCong_ext hClosed hExt hwf' hlx1, .refl hlhs1', .refl hlhs1',
          relTmInf_weaken hClosed hExt hwf' hRlx1,
          relTmInf_weaken hClosed hExt hwf' hRll1,
          relTmInf_weaken hClosed hExt hwf' hRll1⟩
      have hSubM_conv : RelSubst env Δ ((Γ.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)))
          (consEnv (reflD vz) (consEnv vz ρ))
          (consSubst (.refl (substs aTy γ1) (substs lhs γ1)) (consSubst (substs lhs γ1) γ1))
          (consSubst (substs eq1 γ1) (consSubst (substs rhs γ1) γ1)) := by
        have h1 : RelSubst env Δ (Γ.push aTy) (consEnv vz ρ) (consSubst (substs lhs γ1) γ1) (consSubst (substs rhs γ1) γ1) :=
          .cons (hSub.left_refl hClosed) hpA (.ofSort (.refl hA1)) hRA11 hlr1 hpz hRlr1
        have hevId : eval env (consEnv vz ρ) (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) =
            idD (eval env ρ aTy) (eval env ρ lhs) vz := by
          unfold eval; simp only [evalHom, triHom, evalVarHom, consEnv]; rw [eval_lift1, eval_lift1]; rfl
        have hsubId1 : substs (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) (consSubst (substs lhs γ1) γ1) =
            .id (substs aTy γ1) (substs lhs γ1) (substs lhs γ1) := by
          simp only [substs, substs_lift1_cons, consSubst]
        have hsubId2 : substs (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) (consSubst (substs rhs γ1) γ1) =
            .id (substs aTy γ1) (substs lhs γ1) (substs rhs γ1) := by
          simp only [substs, substs_lift1_cons, consSubst]
        exact .cons h1 (by rw [hevId]; exact hpId) (by rw [hsubId1, hsubId2]; exact .ofSort hId_l1)
          (by rw [hevId, hsubId1, hsubId2]; exact hId_R1)
          (by rw [hsubId1]; exact .symm (.conv heq1_refl (.symm (.ofSort hId_l1))))
          (by rw [hevId]; exact hpRefl) (by rw [hsubId1]; exact hRrefl_eq1)
      have hRm_conv : RelTyInf env Δ
          (subst2 (substs m1 (upSubst (upSubst γ1))) (substs lhs γ1) (.refl (substs aTy γ1) (substs lhs γ1)))
          (subst2 (substs m1 (upSubst (upSubst γ1))) (substs rhs γ1) (substs eq1 γ1))
          (eval env (consEnv (reflD vz) (consEnv vz ρ)) m1) := by
        have h1 := (hRm hSubM_conv).2.2; have h2 := (hRm (hSubM_conv.right_refl hClosed)).2.2
        rw [← subst2_substs_up2_eq m1 _ _ γ1, ← subst2_substs_up2_eq m2 _ _ γ1] at h1 h2
        exact relTyInf_trans hClosed hpmB h1 (relTyInf_symm hClosed hpmB h2)
      have hm1_l1 := subst2ValCongTy hClosed hm1.isType hlr1
        (by rw [hsub_id_self]; exact .symm (.conv heq1_refl (.symm (.ofSort hId_l1))))
      exact relTmInf_conv hClosed hpmB hp_val hRm_conv (.conv hJEq (.symm hm1_l1)) hLR
    | _ => simp only [reduceCtorEq, ↓reduceIte]; exact relTmInf_bot _ _ _ _ _
  | _ => exact relTmInf_bot _ _ _ _ _

/-- Eliminator helper for `elimW` (used by `HasType.elimW` and `DefEq.congElimW`). -/
theorem fund_elimW_aux {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx} {l1 l2 lm : Level}
    {ρ : EnvCPO.α} {γ1 γ2 : Nat → Expr}
    (hSub : RelSubst env Δ Γ ρ γ1 γ2)
    {shape pos m1 st1 s1 m2 st2 s2 : Expr}
    (hSh1 : HasType env Δ (substs shape γ1) (.sort l1))
    (hSh2 : HasType env Δ (substs shape γ2) (.sort l1))
    (hShEq : DefEq env Δ (.sort l1) (substs shape γ1) (substs shape γ2))
    (hPos1 : HasType env (Δ.push (substs shape γ1)) (substs pos (upSubst γ1)) (.sort l2))
    (hPos2 : HasType env (Δ.push (substs shape γ2)) (substs pos (upSubst γ2)) (.sort l2))
    (hPosEq : DefEq env (Δ.push (substs shape γ1)) (.sort l2) (substs pos (upSubst γ1)) (substs pos (upSubst γ2)))
    (hpSh : pTy (eval env ρ shape) = eval env ρ shape)
    (hpW : pTy (eval env ρ (.w shape pos)) = eval env ρ (.w shape pos))
    (hRSh : RelTyInf env Δ (substs shape γ1) (substs shape γ2) (eval env ρ shape))
    (hRW : RelTyInf env Δ (.w (substs shape γ1) (substs pos (upSubst γ1)))
      (.w (substs shape γ2) (substs pos (upSubst γ2))) (eval env ρ (.w shape pos)))
    (hm1 : HasType env (Δ.push (.w (substs shape γ1) (substs pos (upSubst γ1)))) (substs m1 (upSubst γ1)) (.sort lm))
    (hm2 : HasType env (Δ.push (.w (substs shape γ2) (substs pos (upSubst γ2)))) (substs m2 (upSubst γ2)) (.sort lm))
    (hmEq : DefEq env (Δ.push (.w (substs shape γ1) (substs pos (upSubst γ1)))) (.sort lm)
      (substs m1 (upSubst γ1)) (substs m2 (upSubst γ2)))
    (hm1_12 : DefEq env (Δ.push (.w (substs shape γ1) (substs pos (upSubst γ1)))) (.sort lm)
      (substs m1 (upSubst γ1)) (substs m1 (upSubst γ2)))
    (hm1_2 : HasType env (Δ.push (.w (substs shape γ2) (substs pos (upSubst γ2))))
      (substs m1 (upSubst γ2)) (.sort lm))
    (hpm_all : ∀ {ρ'}, EnvSat env (Γ.push (.w shape pos)) ρ' →
      pTy (eval env ρ' m1) = eval env ρ' m1)
    (hst1 : HasType env
      (((Δ.push (substs shape γ1)).push (.pi (substs pos (upSubst γ1)) (lift (.w (substs shape γ1) (substs pos (upSubst γ1))) 2 0))).push
        (.pi (lift (substs pos (upSubst γ1)) 1 0) (subst (lift (substs m1 (upSubst γ1)) 3 1) (.app (.var 1) (.var 0)))))
      (substs st1 (upSubst (upSubst (upSubst γ1))))
      (subst (lift (substs m1 (upSubst γ1)) 3 1) (.sup (lift (substs shape γ1) 3 0) (lift (substs pos (upSubst γ1)) 3 1) (.var 2) (.var 1))))
    (hst2 : HasType env
      (((Δ.push (substs shape γ2)).push (.pi (substs pos (upSubst γ2)) (lift (.w (substs shape γ2) (substs pos (upSubst γ2))) 2 0))).push
        (.pi (lift (substs pos (upSubst γ2)) 1 0) (subst (lift (substs m2 (upSubst γ2)) 3 1) (.app (.var 1) (.var 0)))))
      (substs st2 (upSubst (upSubst (upSubst γ2))))
      (subst (lift (substs m2 (upSubst γ2)) 3 1) (.sup (lift (substs shape γ2) 3 0) (lift (substs pos (upSubst γ2)) 3 1) (.var 2) (.var 1))))
    (hstEq : DefEq env
      (((Δ.push (substs shape γ1)).push (.pi (substs pos (upSubst γ1)) (lift (.w (substs shape γ1) (substs pos (upSubst γ1))) 2 0))).push
        (.pi (lift (substs pos (upSubst γ1)) 1 0) (subst (lift (substs m1 (upSubst γ1)) 3 1) (.app (.var 1) (.var 0)))))
      (subst (lift (substs m1 (upSubst γ1)) 3 1) (.sup (lift (substs shape γ1) 3 0) (lift (substs pos (upSubst γ1)) 3 1) (.var 2) (.var 1)))
      (substs st1 (upSubst (upSubst (upSubst γ1)))) (substs st2 (upSubst (upSubst (upSubst γ2)))))
    (hpst : ∀ {ρ'},
      EnvSat env (((Γ.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
        (.pi (lift pos 1 0) (subst (lift m1 3 1) (.app (.var 1) (.var 0))))) ρ' →
      pD (eval env ρ' (subst (lift m1 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))))
         (eval env ρ' st1) = eval env ρ' st1)
    (hsEq : DefEq env Δ (.w (substs shape γ1) (substs pos (upSubst γ1))) (substs s1 γ1) (substs s2 γ2))
    (hps : pD (eval env ρ (.w shape pos)) (eval env ρ s1) = eval env ρ s1)
    (hRs : RelTmInf env Δ (.w (substs shape γ1) (substs pos (upSubst γ1))) (substs s1 γ1) (substs s2 γ2) (eval env ρ s1))
    (hRm : ∀ {Δ'} {ρ' : EnvCPO.α} {γ1' γ2' : Nat → Expr},
      RelSubst env Δ' (Γ.push (.w shape pos)) ρ' γ1' γ2' →
      pTy (eval env ρ' m1) = eval env ρ' m1 ∧
      DefEqTy env Δ' (substs m1 γ1') (substs m2 γ2') ∧
      RelTyInf env Δ' (substs m1 γ1') (substs m2 γ2') (eval env ρ' m1))
    (hRst : ∀ {Δ'} {ρ' : EnvCPO.α} {γ1' γ2' : Nat → Expr},
      RelSubst env Δ' (((Γ.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
        (.pi (lift pos 1 0) (subst (lift m1 3 1) (.app (.var 1) (.var 0))))) ρ' γ1' γ2' →
      pD (eval env ρ' (subst (lift m1 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1)))) (eval env ρ' st1) = eval env ρ' st1 ∧
      DefEq env Δ' (substs (subst (lift m1 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) γ1')
        (substs st1 γ1') (substs st2 γ2') ∧
      RelTmInf env Δ' (substs (subst (lift m1 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) γ1')
        (substs st1 γ1') (substs st2 γ2') (eval env ρ' st1)) :
    RelTmInf env Δ (subst (substs m1 (upSubst γ1)) (substs s1 γ1))
      (.elimW (substs m1 (upSubst γ1)) (substs st1 (upSubst (upSubst (upSubst γ1)))) (substs s1 γ1))
      (.elimW (substs m2 (upSubst γ2)) (substs st2 (upSubst (upSubst (upSubst γ2)))) (substs s2 γ2))
      (eval env ρ (.elimW m1 st1 s1)) := by
  have hwfΔ := hSub.ctxWF_target
  have hWEq : DefEq env Δ (.sort (max l1 l2))
      (.w (substs shape γ1) (substs pos (upSubst γ1))) (.w (substs shape γ2) (substs pos (upSubst γ2))) :=
    .congW hShEq hPosEq hPos2
  let sh1 := substs shape γ1
  let sh2 := substs shape γ2
  let pos1 := substs pos (upSubst γ1)
  let pos2 := substs pos (upSubst γ2)
  let m1' := substs m1 (upSubst γ1)
  let m2' := substs m2 (upSubst γ2)
  let st1' := substs st1 (upSubst (upSubst (upSubst γ1)))
  let st2' := substs st2 (upSubst (upSubst (upSubst γ2)))
  have hcong : ∀ {k ctx'} (hExt : ExtCtx Δ k ctx') (hwf' : CtxWF env ctx') {u1 u2 : Expr},
      DefEq env ctx' (.w (lift sh1 k 0) (lift pos1 k 1)) u1 u2 →
      DefEq env ctx' (subst (lift m1' k 1) u1)
        (.elimW (lift m1' k 1) (lift st1' k 3) u1) (.elimW (lift m2' k 1) (lift st2' k 3) u2) := by
    intro k ctx' hExt hwf' u1 u2 hu
    have ⟨_, hu2⟩ := defEq_reg hClosed hu
    have hSh1' : HasType env ctx' (lift sh1 k 0) (.sort l1) := by simpa [lift] using weaken_ext hClosed hExt hwf' hSh1
    have hSh2' : HasType env ctx' (lift sh2 k 0) (.sort l1) := by simpa [lift] using weaken_ext hClosed hExt hwf' hSh2
    have hPos1' : HasType env (ctx'.push (lift sh1 k 0)) (lift pos1 k 1) (.sort l2) := by
      simpa [lift] using weaken_ext_under1 hClosed hExt hwf' hPos1
    have hPos2' : HasType env (ctx'.push (lift sh2 k 0)) (lift pos2 k 1) (.sort l2) := by
      simpa [lift] using weaken_ext_under1 hClosed hExt hwf' hPos2
    have hW12' : DefEq env ctx' (.sort (max l1 l2)) (.w (lift sh1 k 0) (lift pos1 k 1)) (.w (lift sh2 k 0) (lift pos2 k 1)) := by
      have h := liftCong_ext hClosed hExt hwf' hWEq
      have hl1 : lift (.w sh1 pos1) k 0 = .w (lift sh1 k 0) (lift pos1 k 1) := by cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
      have hl2 : lift (.w sh2 pos2) k 0 = .w (lift sh2 k 0) (lift pos2 k 1) := by cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
      rw [hl1, hl2] at h; simpa [lift] using h
    have hm1' : HasType env (ctx'.push (.w (lift sh1 k 0) (lift pos1 k 1))) (lift m1' k 1) (.sort lm) := by
      have h := weaken_ext_under1 hClosed hExt hwf' hm1
      have hl1 : lift (.w sh1 pos1) k 0 = .w (lift sh1 k 0) (lift pos1 k 1) := by cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
      rw [hl1] at h; simpa [lift] using h
    have hm2' : HasType env (ctx'.push (.w (lift sh2 k 0) (lift pos2 k 1))) (lift m2' k 1) (.sort lm) := by
      have h := weaken_ext_under1 hClosed hExt hwf' hm2
      have hl2 : lift (.w sh2 pos2) k 0 = .w (lift sh2 k 0) (lift pos2 k 1) := by cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
      rw [hl2] at h; simpa [lift] using h
    have hmEq' : DefEq env (ctx'.push (.w (lift sh1 k 0) (lift pos1 k 1))) (.sort lm) (lift m1' k 1) (lift m2' k 1) := by
      have h := liftCong_ext_under1 hClosed hExt hwf' hmEq
      have hl1 : lift (.w sh1 pos1) k 0 = .w (lift sh1 k 0) (lift pos1 k 1) := by cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
      rw [hl1] at h; simpa [lift] using h
    have hstEq' : DefEq env
        (((ctx'.push (lift sh1 k 0)).push (.pi (lift pos1 k 1) (lift (.w (lift sh1 k 0) (lift pos1 k 1)) 2 0))).push
          (.pi (lift (lift pos1 k 1) 1 0) (subst (lift (lift m1' k 1) 3 1) (.app (.var 1) (.var 0)))))
        (subst (lift (lift m1' k 1) 3 1) (.sup (lift (lift sh1 k 0) 3 0) (lift (lift pos1 k 1) 3 1) (.var 2) (.var 1)))
        (lift st1' k 3) (lift st2' k 3) := by
      have h := liftCong_ext_under3 hClosed hExt hwf' hstEq
      cases k with
      | zero => simpa [lift_zero] using h
      | succ k0 =>
        simpa [lift, lift_subst,
          lift_lift_comm _ 2 (k0 + 1) 0 0 (Nat.le_refl 0),
          lift_lift_comm _ 2 (k0 + 1) 1 1 (Nat.le_refl 1),
          lift_lift_comm _ 1 (k0 + 1) 0 0 (Nat.le_refl 0),
          lift_lift_comm _ 3 (k0 + 1) 0 0 (Nat.le_refl 0),
          lift_lift_comm _ 1 (k0 + 1) 0 1 (Nat.zero_le 1),
          lift_lift_comm _ 3 (k0 + 1) 0 1 (Nat.zero_le 1),
          lift_lift_comm _ 3 (k0 + 1) 1 1 (Nat.le_refl 1)] using h
    have hst2' : HasType env
        (((ctx'.push (lift sh2 k 0)).push (.pi (lift pos2 k 1) (lift (.w (lift sh2 k 0) (lift pos2 k 1)) 2 0))).push
          (.pi (lift (lift pos2 k 1) 1 0) (subst (lift (lift m2' k 1) 3 1) (.app (.var 1) (.var 0)))))
        (lift st2' k 3)
        (subst (lift (lift m2' k 1) 3 1) (.sup (lift (lift sh2 k 0) 3 0) (lift (lift pos2 k 1) 3 1) (.var 2) (.var 1))) := by
      have h := weaken_ext_under3 hClosed hExt hwf' hst2
      cases k with
      | zero => simpa [lift_zero] using h
      | succ k0 =>
        simpa [lift, lift_subst,
          lift_lift_comm _ 2 (k0 + 1) 0 0 (Nat.le_refl 0),
          lift_lift_comm _ 2 (k0 + 1) 1 1 (Nat.le_refl 1),
          lift_lift_comm _ 1 (k0 + 1) 0 0 (Nat.le_refl 0),
          lift_lift_comm _ 3 (k0 + 1) 0 0 (Nat.le_refl 0),
          lift_lift_comm _ 1 (k0 + 1) 0 1 (Nat.zero_le 1),
          lift_lift_comm _ 3 (k0 + 1) 0 1 (Nat.zero_le 1),
          lift_lift_comm _ 3 (k0 + 1) 1 1 (Nat.le_refl 1)] using h
    exact .congElimW hSh1' hPos1' hu hmEq' hstEq'
      (.conv (.elimW (.conv hu2 (.ofSort hW12')) hm2' hst2') (.symm (substCongTy hClosed (.ofSort hmEq') hu)))
  let stHom := (evalHom st1).comp
    (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
      (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))
  change RelTmInf env Δ (subst m1' (substs s1 γ1)) (.elimW m1' st1' (substs s1 γ1)) (.elimW m2' st2' (substs s2 γ2))
    (Dom.sup (fun k => (elimWHom_k stHom k).fn ((deltaInf env, ρ), eval env ρ s1)))
  refine relTmInf_sup _ (fun k => elimWHom_k_mono stHom k ((deltaInf env, ρ), eval env ρ s1)) (fun k => ?_)
  suffices hgen : ∀ k {k' ctx'} (hExt : ExtCtx Δ k' ctx') (hwf' : CtxWF env ctx') {u1 u2 : Expr} {vu : D},
      DefEq env ctx' (.w (lift sh1 k' 0) (lift pos1 k' 1)) u1 u2 →
      pD (eval env ρ (.w shape pos)) vu = vu →
      RelTmInf env ctx' (.w (lift sh1 k' 0) (lift pos1 k' 1)) u1 u2 vu →
      RelTmInf env ctx' (subst (lift m1' k' 1) u1)
        (.elimW (lift m1' k' 1) (lift st1' k' 3) u1) (.elimW (lift m2' k' 1) (lift st2' k' 3) u2)
        ((elimWHom_k stHom k).fn ((deltaInf env, ρ), vu)) by
    have h := hgen k .zero hwfΔ (by simpa [lift_zero] using hsEq) hps (by simpa [lift_zero] using hRs)
    simpa [lift_zero] using h
  intro k; induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _; exact relTmInf_bot _ _ _ _ _
  | succ k ih =>
    intro k' ctx' hExt hwf' u1 u2 vu huEq hpu hRu
    simp only [elimWHom_k, elimWStep]
    cases hvu : unfoldD vu with
    | fam t va vg =>
      cases t with
      | sup =>
        have hW_ev : eval env ρ (.w shape pos) =
            wD (eval env ρ shape) (((evalHom pos).comp (extEnvHom (evalHom shape))).curryLeft (deltaInf env, ρ)) := rfl
        have hpSup : vu = supD' va (vg.fn botD) ∧
            pD (eval env ρ shape) va = va ∧
            pD (piD (eval env (consEnv va ρ) pos) (ContHom.const Dom (eval env ρ (.w shape pos)))) (vg.fn botD) = vg.fn botD := by
          have huw := hpu
          rw [hW_ev, pD_eq_pDStep] at huw
          simp only [pDStep, wD, unfold_fold, hvu] at huw
          have ha_eq : pD (eval env ρ shape) va = va := by
            have h1 := congrArg (fun d => match unfoldD d with | .fam .sup x _ => x | _ => botD) huw
            simp only [hvu, supD', unfold_fold] at h1; exact h1
          have hg_eq : vg.fn botD =
              lamD (pDHom.comp ((ContHom.const Dom (eval env ρ (.w shape pos))).pair
                ((appDHom.curryLeft (vg.fn botD)).comp (pDHom.curryLeft (eval env (consEnv va ρ) pos))))) := by
            have h1 := congrArg (fun d => match unfoldD d with | .fam .sup _ f => f.fn botD | _ => botD) huw
            simp only [hvu, supD', unfold_fold, ContHom.const] at h1
            have h2 : lamD (pDHom.comp ((ContHom.const Dom (eval env ρ (.w shape pos))).pair
                ((appDHom.curryLeft (vg.fn botD)).comp (pDHom.curryLeft (eval env (consEnv va ρ) pos))))) =
                lamD (pDHom.comp ((ContHom.const Dom (eval env ρ (.w shape pos))).pair
                  ((appDHom.curryLeft (vg.fn botD)).comp (pDHom.curryLeft (eval env (consEnv (pD (eval env ρ shape) (pD (eval env ρ shape) va)) ρ) pos))))) := by
              apply congrArg lamD; apply ContHom.ext; intro x
              change pD (eval env ρ (.w shape pos)) (appD (vg.fn botD) (pD (eval env (consEnv va ρ) pos) x)) =
                pD (eval env ρ (.w shape pos)) (appD (vg.fn botD) (pD (eval env (consEnv (pD (eval env ρ shape) (pD (eval env ρ shape) va)) ρ) pos) x))
              rw [ha_eq, ha_eq]
            exact (h2.trans h1).symm
          refine ⟨?_, ha_eq, ?_⟩
          · rw [← huw]; unfold supD'; apply congrArg foldD
            have h1 := congrArg (fun d => match unfoldD d with | .fam .sup _ f => f.fn botD | _ => botD) huw
            simp only [hvu, supD', unfold_fold, ContHom.const] at h1
            exact (congrArg (RawF.fam .sup · _) ha_eq).trans (congrArg (RawF.fam .sup va) (ContHom.ext fun _ => h1))
          · rw [pD_pi]; exact hg_eq.symm
        obtain ⟨hvu_sup, hpva, hpvg⟩ := hpSup
        rw [hvu_sup] at hRu
        have hW12' : DefEq env ctx' (.sort (max l1 l2)) (.w (lift sh1 k' 0) (lift pos1 k' 1))
            (.w (lift sh2 k' 0) (lift pos2 k' 1)) := by
          have h := liftCong_ext hClosed hExt hwf' hWEq
          have hl1 : lift (.w sh1 pos1) k' 0 = .w (lift sh1 k' 0) (lift pos1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
          have hl2 : lift (.w sh2 pos2) k' 0 = .w (lift sh2 k' 0) (lift pos2 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
          rw [hl1, hl2] at h; simpa [lift] using h
        have hredW : TypedReducesTy env ctx' (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 0 0)
            (.w (lift sh1 k' 0) (lift pos1 k' 1)) := by
          rw [lift_zero]; exact ⟨.refl _, (DefEqTy.ofSort hW12').isType_left⟩
        obtain ⟨s1', p1', x1, f1, s2', p2', x2, f2, hr1, hr2, hxEq, hfEq, hdp1, hdp2, hRx, hRf⟩ :=
          relTmInf_sup_iff.mp hRu .zero hwf' _ _ hredW
        simp only [lift_zero] at hr1 hr2
        have ⟨hx1, hx2⟩ := defEq_reg hClosed hxEq
        have ⟨hf1, hf2⟩ := defEq_reg hClosed hfEq
        -- Weakened types & terms in `ctx'`
        have hSh1' : HasType env ctx' (lift sh1 k' 0) (.sort l1) := by simpa [lift] using weaken_ext hClosed hExt hwf' hSh1
        have hSh2' : HasType env ctx' (lift sh2 k' 0) (.sort l1) := by simpa [lift] using weaken_ext hClosed hExt hwf' hSh2
        have hShEq' : DefEq env ctx' (.sort l1) (lift sh1 k' 0) (lift sh2 k' 0) := by simpa [lift] using liftCong_ext hClosed hExt hwf' hShEq
        have hPos1' : HasType env (ctx'.push (lift sh1 k' 0)) (lift pos1 k' 1) (.sort l2) := by
          simpa [lift] using weaken_ext_under1 hClosed hExt hwf' hPos1
        have hPos2' : HasType env (ctx'.push (lift sh2 k' 0)) (lift pos2 k' 1) (.sort l2) := by
          simpa [lift] using weaken_ext_under1 hClosed hExt hwf' hPos2
        have hPosEq' : DefEq env (ctx'.push (lift sh1 k' 0)) (.sort l2) (lift pos1 k' 1) (lift pos2 k' 1) := by
          simpa [lift] using liftCong_ext_under1 hClosed hExt hwf' hPosEq
        have hm1' : HasType env (ctx'.push (.w (lift sh1 k' 0) (lift pos1 k' 1))) (lift m1' k' 1) (.sort lm) := by
          have h := weaken_ext_under1 hClosed hExt hwf' hm1
          have hl1 : lift (.w sh1 pos1) k' 0 = .w (lift sh1 k' 0) (lift pos1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
          rw [hl1] at h; simpa [lift] using h
        have hm2' : HasType env (ctx'.push (.w (lift sh2 k' 0) (lift pos2 k' 1))) (lift m2' k' 1) (.sort lm) := by
          have h := weaken_ext_under1 hClosed hExt hwf' hm2
          have hl2 : lift (.w sh2 pos2) k' 0 = .w (lift sh2 k' 0) (lift pos2 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
          rw [hl2] at h; simpa [lift] using h
        have hmEq' : DefEq env (ctx'.push (.w (lift sh1 k' 0) (lift pos1 k' 1))) (.sort lm) (lift m1' k' 1) (lift m2' k' 1) := by
          have h := liftCong_ext_under1 hClosed hExt hwf' hmEq
          have hl1 : lift (.w sh1 pos1) k' 0 = .w (lift sh1 k' 0) (lift pos1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
          rw [hl1] at h; simpa [lift] using h
        have hst1' : HasType env
            (((ctx'.push (lift sh1 k' 0)).push (.pi (lift pos1 k' 1) (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 2 0))).push
              (.pi (lift (lift pos1 k' 1) 1 0) (subst (lift (lift m1' k' 1) 3 1) (.app (.var 1) (.var 0)))))
            (lift st1' k' 3)
            (subst (lift (lift m1' k' 1) 3 1) (.sup (lift (lift sh1 k' 0) 3 0) (lift (lift pos1 k' 1) 3 1) (.var 2) (.var 1))) := by
          have h := weaken_ext_under3 hClosed hExt hwf' hst1
          cases k' with
          | zero => simpa [lift_zero] using h
          | succ k0 =>
            simpa [lift, lift_subst,
              lift_lift_comm _ 2 (k0 + 1) 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 2 (k0 + 1) 1 1 (Nat.le_refl 1),
              lift_lift_comm _ 1 (k0 + 1) 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 3 (k0 + 1) 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 1 (k0 + 1) 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 3 (k0 + 1) 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 3 (k0 + 1) 1 1 (Nat.le_refl 1)] using h
        have hst2' : HasType env
            (((ctx'.push (lift sh2 k' 0)).push (.pi (lift pos2 k' 1) (lift (.w (lift sh2 k' 0) (lift pos2 k' 1)) 2 0))).push
              (.pi (lift (lift pos2 k' 1) 1 0) (subst (lift (lift m2' k' 1) 3 1) (.app (.var 1) (.var 0)))))
            (lift st2' k' 3)
            (subst (lift (lift m2' k' 1) 3 1) (.sup (lift (lift sh2 k' 0) 3 0) (lift (lift pos2 k' 1) 3 1) (.var 2) (.var 1))) := by
          have h := weaken_ext_under3 hClosed hExt hwf' hst2
          cases k' with
          | zero => simpa [lift_zero] using h
          | succ k0 =>
            simpa [lift, lift_subst,
              lift_lift_comm _ 2 (k0 + 1) 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 2 (k0 + 1) 1 1 (Nat.le_refl 1),
              lift_lift_comm _ 1 (k0 + 1) 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 3 (k0 + 1) 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 1 (k0 + 1) 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 3 (k0 + 1) 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 3 (k0 + 1) 1 1 (Nat.le_refl 1)] using h
        have hstEq' : DefEq env
            (((ctx'.push (lift sh1 k' 0)).push (.pi (lift pos1 k' 1) (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 2 0))).push
              (.pi (lift (lift pos1 k' 1) 1 0) (subst (lift (lift m1' k' 1) 3 1) (.app (.var 1) (.var 0)))))
            (subst (lift (lift m1' k' 1) 3 1) (.sup (lift (lift sh1 k' 0) 3 0) (lift (lift pos1 k' 1) 3 1) (.var 2) (.var 1)))
            (lift st1' k' 3) (lift st2' k' 3) := by
          have h := liftCong_ext_under3 hClosed hExt hwf' hstEq
          cases k' with
          | zero => simpa [lift_zero] using h
          | succ k0 =>
            simpa [lift, lift_subst,
              lift_lift_comm _ 2 (k0 + 1) 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 2 (k0 + 1) 1 1 (Nat.le_refl 1),
              lift_lift_comm _ 1 (k0 + 1) 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 3 (k0 + 1) 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 1 (k0 + 1) 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 3 (k0 + 1) 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 3 (k0 + 1) 1 1 (Nat.le_refl 1)] using h
        -- Build `ih1`, `ih2` (with `subst p1' x1` / `subst p2' x2` matching `Step.iotaW`) and prove `RelTmInf` at `lamD ihF`
        let dom1 := subst (lift pos1 k' 1) x1
        let dom2 := subst (lift pos2 k' 1) x2
        let ih1 := Expr.lam (subst p1' x1) (.elimW (lift (lift m1' k' 1) 1 1) (lift (lift st1' k' 3) 1 3) (.app (lift f1 1 0) (.var 0)))
        let ih2 := Expr.lam (subst p2' x2) (.elimW (lift (lift m2' k' 1) 1 1) (lift (lift st2' k' 3) 1 3) (.app (lift f2 1 0) (.var 0)))
        let ih1_std := Expr.lam dom1 (.elimW (lift (lift m1' k' 1) 1 1) (lift (lift st1' k' 3) 1 3) (.app (lift f1 1 0) (.var 0)))
        let ih2_std := Expr.lam dom2 (.elimW (lift (lift m2' k' 1) 1 1) (lift (lift st2' k' 3) 1 3) (.app (lift f2 1 0) (.var 0)))
        let ihF : ContHom Dom Dom :=
          (elimWHom_k stHom k).comp ((ContHom.const Dom (deltaInf env, ρ)).pair (appDHom.curryLeft (vg.fn botD)))
        have hdom12 : DefEq env ctx' (.sort l2) dom1 dom2 := by
          have h := substCong hClosed hPosEq' (isType_sort (hasType_ctxWF hPos1') l2) hxEq
          exact h
        have ⟨hdom1_ty, hdom2_ty⟩ := defEq_reg hClosed hdom12
        have hwfD1 : CtxWF env (ctx'.push dom1) := .cons hwf' hdom1_ty
        have hwfD2 : CtxWF env (ctx'.push dom2) := .cons hwf' hdom2_ty
        have hpi12_f : DefEq env ctx' (.sort (max l2 (max l1 l2)))
            (.pi dom1 (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0))
            (.pi dom2 (lift (.w (lift sh2 k' 0) (lift pos2 k' 1)) 1 0)) :=
          .congPi hdom12
            (by simpa [lift] using liftCong_ext hClosed (.push _ .zero) hwfD1 hW12')
            (by simpa [lift] using weaken_ext hClosed (.push _ .zero) hwfD2 (defEq_reg hClosed hW12').2)
        -- Typing of `ih1` and `ih2` bodies
        have hf1_1 : HasType env (ctx'.push dom1) (.app (lift f1 1 0) (.var 0)) (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0) := by
          have h := weaken_ext hClosed (.push _ .zero) hwfD1 hf1
          have hl : lift (.pi dom1 (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0)) 1 0 =
              .pi (lift dom1 1 0) (lift (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0) 1 1) := rfl
          rw [hl] at h
          have hv0 : HasType env (ctx'.push dom1) (.var 0) (lift dom1 1 0) :=
            .var hwfD1 (by rw [ctx_lookup_push_zero])
          have ha := HasType.app h hv0
          rw [lift_lift_comm _ 1 1 0 0 (Nat.le_refl 0), substLift1_uncond] at ha; exact ha
        have hf2_1 : HasType env (ctx'.push dom2) (.app (lift f2 1 0) (.var 0)) (lift (.w (lift sh2 k' 0) (lift pos2 k' 1)) 1 0) := by
          have h := weaken_ext hClosed (.push _ .zero) hwfD2 (.conv hf2 (.ofSort hpi12_f))
          have hl : lift (.pi dom2 (lift (.w (lift sh2 k' 0) (lift pos2 k' 1)) 1 0)) 1 0 =
              .pi (lift dom2 1 0) (lift (lift (.w (lift sh2 k' 0) (lift pos2 k' 1)) 1 0) 1 1) := rfl
          rw [hl] at h
          have hv0 : HasType env (ctx'.push dom2) (.var 0) (lift dom2 1 0) :=
            .var hwfD2 (by rw [ctx_lookup_push_zero])
          have ha := HasType.app h hv0
          rw [lift_lift_comm _ 1 1 0 0 (Nat.le_refl 0), substLift1_uncond] at ha; exact ha
        have hihBody1 : HasType env (ctx'.push dom1)
            (.elimW (lift (lift m1' k' 1) 1 1) (lift (lift st1' k' 3) 1 3) (.app (lift f1 1 0) (.var 0)))
            (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0))) := by
          have hm1_d := weaken_ext_under1 hClosed (.push _ .zero) hwfD1 hm1'
          have hst1_d := weaken_ext_under3 hClosed (.push _ .zero) hwfD1 hst1'
          have hl : lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0 =
              .w (lift (lift sh1 k' 0) 1 0) (lift (lift pos1 k' 1) 1 1) := rfl
          rw [hl] at hf1_1 hm1_d
          have h1 : HasType env (((ctx'.push dom1).push (lift (lift sh1 k' 0) 1 0)).push
              (.pi (lift (lift pos1 k' 1) 1 1) (lift (.w (lift (lift sh1 k' 0) 1 0) (lift (lift pos1 k' 1) 1 1)) 2 0))
              |>.push (.pi (lift (lift (lift pos1 k' 1) 1 1) 1 0)
                (subst (lift (lift (lift m1' k' 1) 1 1) 3 1) (.app (.var 1) (.var 0)))))
              (lift (lift st1' k' 3) 1 3)
              (subst (lift (lift (lift m1' k' 1) 1 1) 3 1)
                (.sup (lift (lift (lift sh1 k' 0) 1 0) 3 0) (lift (lift (lift pos1 k' 1) 1 1) 3 1) (.var 2) (.var 1))) := by
            simpa [lift, lift_subst,
              lift_lift_comm _ 2 1 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 2 1 1 1 (Nat.le_refl 1),
              lift_lift_comm _ 1 1 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 3 1 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 1 1 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 3 1 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 3 1 1 1 (Nat.le_refl 1)] using hst1_d
          exact .elimW hf1_1 (by simpa [lift] using hm1_d) h1
        have hihBody2 : HasType env (ctx'.push dom2)
            (.elimW (lift (lift m2' k' 1) 1 1) (lift (lift st2' k' 3) 1 3) (.app (lift f2 1 0) (.var 0)))
            (subst (lift (lift m2' k' 1) 1 1) (.app (lift f2 1 0) (.var 0))) := by
          have hm2_d := weaken_ext_under1 hClosed (.push _ .zero) hwfD2 hm2'
          have hst2_d := weaken_ext_under3 hClosed (.push _ .zero) hwfD2 hst2'
          have hl : lift (.w (lift sh2 k' 0) (lift pos2 k' 1)) 1 0 =
              .w (lift (lift sh2 k' 0) 1 0) (lift (lift pos2 k' 1) 1 1) := rfl
          rw [hl] at hf2_1 hm2_d
          have h2 : HasType env (((ctx'.push dom2).push (lift (lift sh2 k' 0) 1 0)).push
              (.pi (lift (lift pos2 k' 1) 1 1) (lift (.w (lift (lift sh2 k' 0) 1 0) (lift (lift pos2 k' 1) 1 1)) 2 0))
              |>.push (.pi (lift (lift (lift pos2 k' 1) 1 1) 1 0)
                (subst (lift (lift (lift m2' k' 1) 1 1) 3 1) (.app (.var 1) (.var 0)))))
              (lift (lift st2' k' 3) 1 3)
              (subst (lift (lift (lift m2' k' 1) 1 1) 3 1)
                (.sup (lift (lift (lift sh2 k' 0) 1 0) 3 0) (lift (lift (lift pos2 k' 1) 1 1) 3 1) (.var 2) (.var 1))) := by
            simpa [lift, lift_subst,
              lift_lift_comm _ 2 1 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 2 1 1 1 (Nat.le_refl 1),
              lift_lift_comm _ 1 1 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 3 1 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 1 1 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 3 1 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 3 1 1 1 (Nat.le_refl 1)] using hst2_d
          exact .elimW hf2_1 (by simpa [lift] using hm2_d) h2
        -- `DefEq` for `ih1` and `ih2` via `piEta` + `betaApp` + `hcong`
        have hihTy12 : DefEq env ctx' (.sort (max l2 lm))
            (.pi dom1 (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0))))
            (.pi dom2 (subst (lift (lift m2' k' 1) 1 1) (.app (lift f2 1 0) (.var 0)))) := by
          have hf12_1 : DefEq env (ctx'.push dom1) (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0)
              (.app (lift f1 1 0) (.var 0)) (.app (lift f2 1 0) (.var 0)) := by
            have h := liftCong_ext hClosed (.push _ .zero) hwfD1 hfEq
            have hl : lift (.pi dom1 (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0)) 1 0 =
                .pi (lift dom1 1 0) (lift (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0) 1 1) := rfl
            rw [hl] at h
            have hv0 : HasType env (ctx'.push dom1) (.var 0) (lift dom1 1 0) := .var hwfD1 (by rw [ctx_lookup_push_zero])
            have ha := DefEq.congApp h (.refl hv0) (by
              rw [lift_lift_comm _ 1 1 0 0 (Nat.le_refl 0), substLift1_uncond]
              exact (weaken_ext hClosed (.push _ .zero) hwfD1 (defEq_reg hClosed hW12').1).isType)
            rwa [lift_lift_comm _ 1 1 0 0 (Nat.le_refl 0), substLift1_uncond] at ha
          have hm12_1 : DefEq env ((ctx'.push dom1).push (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0)) (.sort lm)
              (lift (lift m1' k' 1) 1 1) (lift (lift m2' k' 1) 1 1) := by
            simpa [lift] using liftCong_ext_under1 hClosed (.push _ .zero) hwfD1 hmEq'
          have hcod12 : DefEq env (ctx'.push dom1) (.sort lm)
              (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0)))
              (subst (lift (lift m2' k' 1) 1 1) (.app (lift f2 1 0) (.var 0))) := by
            simpa [subst, substAt] using substCong hClosed hm12_1 (isType_sort (hasType_ctxWF (defEq_reg hClosed hm12_1).1) lm) hf12_1
          have hcod2 : HasType env (ctx'.push dom2)
              (subst (lift (lift m2' k' 1) 1 1) (.app (lift f2 1 0) (.var 0))) (.sort lm) := by
            have hm2_d : HasType env ((ctx'.push dom2).push (lift (.w (lift sh2 k' 0) (lift pos2 k' 1)) 1 0))
                (lift (lift m2' k' 1) 1 1) (.sort lm) := by
              simpa [lift] using weaken_ext_under1 hClosed (.push _ .zero) hwfD2 hm2'
            simpa [subst, substAt] using subst_hasType hClosed hm2_d hf2_1
          exact .congPi hdom12 hcod12 hcod2
        -- Bridge `ih1 ≡ ih1_std` and `ih2 ≡ ih2_std` via `DomPiEq`, plus `ih1 ≡ ih2` via `piEta`
        obtain ⟨⟨lp1, hlp1⟩, _, hdp1_eq, hdp1_pi⟩ := hdp1 .zero hwf'
        simp only [lift_zero] at hlp1 hdp1_eq hdp1_pi
        have hdom1_x2_2 : DefEq env ctx' (.sort l2) (subst (lift pos1 k' 1) x2) dom2 := by
          have h := substCong hClosed hPosEq' (isType_sort (hasType_ctxWF hPos1') l2) (.refl hx2)
          exact h
        have hdp2_to_dom2 : DomPiEq env ctx' (subst p2' x2) dom2 :=
          domPiEq_trans hClosed hdp2 (domPiEq_of_sort hClosed hdom1_x2_2)
        obtain ⟨⟨lp2, hlp2⟩, _, hdp2_eq, hdp2_pi⟩ := hdp2_to_dom2 .zero hwf'
        simp only [lift_zero] at hlp2 hdp2_eq hdp2_pi
        have hctxConv_head : ∀ {d1 d2 e T : Expr},
            DefEqTy env ctx' d1 d2 → CtxWF env (ctx'.push d1) →
            HasType env (ctx'.push d2) e T → HasType env (ctx'.push d1) e T := by
          intro d1 d2 e T hd hwf1 he
          have hSub0 : SubstConv env (ctx'.push d1) ctx' (liftSubst 1 Expr.var) (liftSubst 1 Expr.var) :=
            (SubstConv.id hClosed hwf').weaken hClosed (.push d1 .zero) hwf1
          have hv0 : HasType env (ctx'.push d1) (.var 0) (lift d1 1 0) :=
            .var hwf1 (by rw [ctx_lookup_push_zero])
          have hv0_d2 : DefEq env (ctx'.push d1) (substs d2 (liftSubst 1 Expr.var)) (.var 0) (.var 0) := by
            rw [lift_substs_zero, substs_var]
            exact .refl (.conv hv0 (liftCongTy_ext hClosed (.push d1 .zero) hwf1 hd))
          have hsc : SubstConv env (ctx'.push d1) (ctx'.push d2) Expr.var Expr.var := by
            have hfn : consSubst (.var 0) (liftSubst 1 Expr.var) = Expr.var := by
              funext i; cases i <;> simp [consSubst, liftSubst, lift]
            have h := hSub0.cons hv0_d2; rwa [hfn] at h
          simpa [substs_var] using substs_hasType hClosed hsc he
        have hcod1_is : IsType env (ctx'.push (subst p1' x1)) (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0))) := by
          have hm1_d : HasType env ((ctx'.push dom1).push (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0))
              (lift (lift m1' k' 1) 1 1) (.sort lm) := by
            simpa [lift] using weaken_ext_under1 hClosed (.push _ .zero) hwfD1 hm1'
          have h1 : HasType env (ctx'.push dom1) (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0))) (.sort lm) := by
            simpa [subst, substAt] using subst_hasType hClosed hm1_d hf1_1
          exact (hctxConv_head hdp1_eq (.cons hwf' hlp1) h1).isType
        have hcod2_is : IsType env (ctx'.push (subst p2' x2)) (subst (lift (lift m2' k' 1) 1 1) (.app (lift f2 1 0) (.var 0))) := by
          have hm2_d : HasType env ((ctx'.push dom2).push (lift (.w (lift sh2 k' 0) (lift pos2 k' 1)) 1 0))
              (lift (lift m2' k' 1) 1 1) (.sort lm) := by
            simpa [lift] using weaken_ext_under1 hClosed (.push _ .zero) hwfD2 hm2'
          have h2 : HasType env (ctx'.push dom2) (subst (lift (lift m2' k' 1) 1 1) (.app (lift f2 1 0) (.var 0))) (.sort lm) := by
            simpa [subst, substAt] using subst_hasType hClosed hm2_d hf2_1
          exact (hctxConv_head hdp2_eq (.cons hwf' hlp2) h2).isType
        have hihBody1_p : HasType env (ctx'.push (subst p1' x1))
            (.elimW (lift (lift m1' k' 1) 1 1) (lift (lift st1' k' 3) 1 3) (.app (lift f1 1 0) (.var 0)))
            (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0))) :=
          hctxConv_head hdp1_eq (.cons hwf' hlp1) hihBody1
        have hihBody2_p : HasType env (ctx'.push (subst p2' x2))
            (.elimW (lift (lift m2' k' 1) 1 1) (lift (lift st2' k' 3) 1 3) (.app (lift f2 1 0) (.var 0)))
            (subst (lift (lift m2' k' 1) 1 1) (.app (lift f2 1 0) (.var 0))) :=
          hctxConv_head hdp2_eq (.cons hwf' hlp2) hihBody2
        have hih1_ty : HasType env ctx' ih1 (.pi dom1 (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0)))) :=
          .conv (.lam hlp1 hihBody1_p) (hdp1_pi _ hcod1_is)
        have hih2_ty_d2 : HasType env ctx' ih2 (.pi dom2 (subst (lift (lift m2' k' 1) 1 1) (.app (lift f2 1 0) (.var 0)))) :=
          .conv (.lam hlp2 hihBody2_p) (hdp2_pi _ hcod2_is)
        have hih1_std_eq : DefEq env ctx' (.pi dom1 (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0)))) ih1_std ih1 := by
          refine .piEta hdom1_ty (.lam hdom1_ty hihBody1) hih1_ty ?_
          have hv0 : HasType env (ctx'.push dom1) (.var 0) (lift dom1 1 0) := .var hwfD1 (by rw [ctx_lookup_push_zero])
          have hdom1_1 : HasType env (ctx'.push dom1) (lift dom1 1 0) (.sort l2) := by
            simpa [lift] using weaken_ext hClosed (.push _ .zero) hwfD1 hdom1_ty
          have hp1_1 : HasType env (ctx'.push dom1) (lift (subst p1' x1) 1 0) (.sort lp1) := by
            simpa [lift] using weaken_ext hClosed (.push _ .zero) hwfD1 hlp1
          have hdp1_1 : DefEqTy env (ctx'.push dom1) (lift (subst p1' x1) 1 0) (lift dom1 1 0) :=
            liftCongTy_ext hClosed (.push _ .zero) hwfD1 hdp1_eq
          have hb1_l := weaken_ext_under1 hClosed (.push _ .zero) hwfD1 hihBody1
          have hb1p_l := weaken_ext_under1 hClosed (.push _ .zero) hwfD1 hihBody1_p
          have hbeta1 := DefEq.betaApp hdom1_1 hb1_l hv0
          have hbeta2 := DefEq.betaApp hp1_1 hb1p_l (.conv hv0 (.symm hdp1_1))
          rw [substAt_lift_var0, substAt_lift_var0] at hbeta1 hbeta2
          exact .trans hbeta1 (.symm hbeta2)
        have hih2_std_eq : DefEq env ctx' (.pi dom2 (subst (lift (lift m2' k' 1) 1 1) (.app (lift f2 1 0) (.var 0)))) ih2_std ih2 := by
          refine .piEta hdom2_ty (.lam hdom2_ty hihBody2) hih2_ty_d2 ?_
          have hv0 : HasType env (ctx'.push dom2) (.var 0) (lift dom2 1 0) := .var hwfD2 (by rw [ctx_lookup_push_zero])
          have hdom2_1 : HasType env (ctx'.push dom2) (lift dom2 1 0) (.sort l2) := by
            simpa [lift] using weaken_ext hClosed (.push _ .zero) hwfD2 hdom2_ty
          have hp2_1 : HasType env (ctx'.push dom2) (lift (subst p2' x2) 1 0) (.sort lp2) := by
            simpa [lift] using weaken_ext hClosed (.push _ .zero) hwfD2 hlp2
          have hdp2_1 : DefEqTy env (ctx'.push dom2) (lift (subst p2' x2) 1 0) (lift dom2 1 0) :=
            liftCongTy_ext hClosed (.push _ .zero) hwfD2 hdp2_eq
          have hb2_l := weaken_ext_under1 hClosed (.push _ .zero) hwfD2 hihBody2
          have hb2p_l := weaken_ext_under1 hClosed (.push _ .zero) hwfD2 hihBody2_p
          have hbeta1 := DefEq.betaApp hdom2_1 hb2_l hv0
          have hbeta2 := DefEq.betaApp hp2_1 hb2p_l (.conv hv0 (.symm hdp2_1))
          rw [substAt_lift_var0, substAt_lift_var0] at hbeta1 hbeta2
          exact .trans hbeta1 (.symm hbeta2)
        have hihEq_std : DefEq env ctx' (.pi dom1 (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0)))) ih1_std ih2_std := by
          have hih1s_ty : HasType env ctx' ih1_std (.pi dom1 (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0)))) :=
            .lam hdom1_ty hihBody1
          have hih2s_ty : HasType env ctx' ih2_std (.pi dom1 (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0)))) :=
            .conv (.lam hdom2_ty hihBody2) (.symm (.ofSort hihTy12))
          refine .piEta hdom1_ty hih1s_ty hih2s_ty ?_
          have hv0 : HasType env (ctx'.push dom1) (.var 0) (lift dom1 1 0) := .var hwfD1 (by rw [ctx_lookup_push_zero])
          have hdom1_1 : HasType env (ctx'.push dom1) (lift dom1 1 0) (.sort l2) := by
            simpa [lift] using weaken_ext hClosed (.push _ .zero) hwfD1 hdom1_ty
          have hdom2_1 : HasType env (ctx'.push dom1) (lift dom2 1 0) (.sort l2) := by
            simpa [lift] using weaken_ext hClosed (.push _ .zero) hwfD1 hdom2_ty
          have hdom12_1 : DefEq env (ctx'.push dom1) (.sort l2) (lift dom1 1 0) (lift dom2 1 0) := by
            simpa [lift] using liftCong_ext hClosed (.push _ .zero) hwfD1 hdom12
          have hb1_l := weaken_ext_under1 hClosed (.push _ .zero) hwfD1 hihBody1
          have hb2_l := weaken_ext_under1 hClosed (.push _ .zero) hwfD1 hihBody2
          have hbeta1 := DefEq.betaApp hdom1_1 hb1_l hv0
          have hbeta2 := DefEq.betaApp hdom2_1 hb2_l (.conv hv0 (.ofSort hdom12_1))
          have hsub_id : ∀ e, subst (lift e 1 1) (.var 0) = e := fun e => by
            have := substAt_lift_var0 e; exact this
          have hsub_cod1 : subst (lift (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0))) 1 1) (.var 0) =
              subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0)) := hsub_id _
          have hsub_cod2 : subst (lift (subst (lift (lift m2' k' 1) 1 1) (.app (lift f2 1 0) (.var 0))) 1 1) (.var 0) =
              subst (lift (lift m2' k' 1) 1 1) (.app (lift f2 1 0) (.var 0)) := hsub_id _
          have hsub_b1 : subst (lift (.elimW (lift (lift m1' k' 1) 1 1) (lift (lift st1' k' 3) 1 3) (.app (lift f1 1 0) (.var 0))) 1 1) (.var 0) =
              .elimW (lift (lift m1' k' 1) 1 1) (lift (lift st1' k' 3) 1 3) (.app (lift f1 1 0) (.var 0)) := hsub_id _
          have hsub_b2 : subst (lift (.elimW (lift (lift m2' k' 1) 1 1) (lift (lift st2' k' 3) 1 3) (.app (lift f2 1 0) (.var 0))) 1 1) (.var 0) =
              .elimW (lift (lift m2' k' 1) 1 1) (lift (lift st2' k' 3) 1 3) (.app (lift f2 1 0) (.var 0)) := hsub_id _
          rw [hsub_cod1, hsub_b1] at hbeta1
          rw [hsub_cod2, hsub_b2] at hbeta2
          have hf12_1 : DefEq env (ctx'.push dom1) (.w (lift (lift sh1 k' 0) 1 0) (lift (lift pos1 k' 1) 1 1))
              (.app (lift f1 1 0) (.var 0)) (.app (lift f2 1 0) (.var 0)) := by
            have h := liftCong_ext hClosed (.push _ .zero) hwfD1 hfEq
            have hl : lift (.pi dom1 (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0)) 1 0 =
                .pi (lift dom1 1 0) (lift (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0) 1 1) := rfl
            rw [hl] at h
            have ha := DefEq.congApp h (.refl hv0) (by
              rw [lift_lift_comm _ 1 1 0 0 (Nat.le_refl 0), substLift1_uncond]
              exact (weaken_ext hClosed (.push _ .zero) hwfD1 (defEq_reg hClosed hW12').1).isType)
            rw [lift_lift_comm _ 1 1 0 0 (Nat.le_refl 0), substLift1_uncond] at ha; exact ha
          have hc := hcong (extCtx_trans hExt (.push dom1 .zero)) hwfD1 (by
            simpa [lift_lift_zero, lift_lift_one] using hf12_1)
          have hcod12 : DefEqTy env (ctx'.push dom1)
              (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0)))
              (subst (lift (lift m2' k' 1) 1 1) (.app (lift f2 1 0) (.var 0))) := by
            have hm12_1 : DefEq env ((ctx'.push dom1).push (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0)) (.sort lm)
                (lift (lift m1' k' 1) 1 1) (lift (lift m2' k' 1) 1 1) := by
              simpa [lift] using liftCong_ext_under1 hClosed (.push _ .zero) hwfD1 hmEq'
            exact .ofSort (by simpa [subst, substAt] using substCong hClosed hm12_1 (isType_sort (hasType_ctxWF (defEq_reg hClosed hm12_1).1) lm) hf12_1)
          have hc' : DefEq env (ctx'.push dom1) (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0)))
              (.elimW (lift (lift m1' k' 1) 1 1) (lift (lift st1' k' 3) 1 3) (.app (lift f1 1 0) (.var 0)))
              (.elimW (lift (lift m2' k' 1) 1 1) (lift (lift st2' k' 3) 1 3) (.app (lift f2 1 0) (.var 0))) := by
            simpa [lift_lift_one, lift_lift _ 3 1 3 3 (by omega) (by omega), lift_lift _ 1 1 1 1 (by omega) (by omega),
              lift_lift _ k' 1 3 3 (by omega) (by omega), lift_lift _ k' 1 1 1 (by omega) (by omega)] using hc
          exact .trans hbeta1 (.trans hc' (.symm (.conv hbeta2 (.symm hcod12))))
        have hihEq : DefEq env ctx' (.pi dom1 (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0)))) ih1 ih2 :=
          .trans (.symm hih1_std_eq) (.trans hihEq_std (.conv hih2_std_eq (.symm (.ofSort hihTy12))))
        -- Prove `RelTmInf` for `ih1, ih2` at `lamD ihF` via `relTmInf_lam_iff` + inner `ih`!
        have hRih : RelTmInf env ctx'
            (.pi dom1 (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0)))) ih1 ih2 (lamD ihF) := by
          apply relTmInf_lam_iff.mpr
          intro k2 ctx2 hExt2 hwf2 d c hred_pi v1 v2 w hv hrv
          have hlift_pi : lift (.pi dom1 (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0)))) k2 0 =
              .pi (lift dom1 k2 0) (lift (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0))) k2 1) := by
            cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift]
          have hred' := hred_pi.1; rw [hlift_pi] at hred'
          have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred' (.refl _)
          injection hdet with hd hc; subst hd; subst hc
          have hsub_lift : ∀ e u, subst (lift (lift e 1 0) k2 1) u = lift e k2 0 := fun e u => by
            rw [lift_lift_comm e 1 k2 0 0 (Nat.le_refl 0)]; exact substLift1_uncond (lift e k2 0) u
          have hsub_cod : ∀ m f u,
              subst (lift (subst (lift m 1 1) (.app (lift f 1 0) (.var 0))) k2 1) u =
                subst (lift m k2 1) (.app (lift f k2 0) u) := fun m f u => subst_lift_app_var0 m f u k2
          have hsub_body : ∀ m st f u,
              subst (lift (.elimW (lift m 1 1) (lift st 1 3) (.app (lift f 1 0) (.var 0))) k2 1) u =
                .elimW (lift m k2 1) (lift st k2 3) (.app (lift f k2 0) u) := fun m st f u => by
            cases k2 with
            | zero =>
              simp only [lift_zero, subst, substAt, beq_self_eq_true, ↓reduceIte]
              have hm : substAt (lift m 1 1) u 1 = m := by
                simpa [lift_zero] using substAt_lift_same m u 1 1 1 (Nat.le_refl 1) (by omega)
              have hst : substAt (lift st 1 3) u 3 = st := by
                simpa [lift_zero] using substAt_lift_same st u 1 3 3 (Nat.le_refl 3) (by omega)
              have hf : substAt (lift f 1 0) u 0 = f := substLift1_uncond f u
              rw [hm, hst, hf]
            | succ k2' =>
              have hne : (k2' + 1 == 0) = false := by simp
              simp only [lift, hne, Bool.false_eq_true, ↓reduceIte, show ¬(0 ≥ 1) by omega, subst, substAt,
                beq_self_eq_true, lift_zero]
              have hm : substAt (lift (lift m 1 1) (k2' + 1) 2) u 1 = lift m (k2' + 1) 1 := by
                rw [lift_lift_comm m 1 (k2' + 1) 1 1 (Nat.le_refl 1)]
                simpa [lift_zero] using substAt_lift_same (lift m (k2' + 1) 1) u 1 1 1 (Nat.le_refl 1) (by omega)
              have hst : substAt (lift (lift st 1 3) (k2' + 1) 4) u 3 = lift st (k2' + 1) 3 := by
                rw [lift_lift_comm st 1 (k2' + 1) 3 3 (Nat.le_refl 3)]
                simpa [lift_zero] using substAt_lift_same (lift st (k2' + 1) 3) u 1 3 3 (Nat.le_refl 3) (by omega)
              have hf : substAt (lift (lift f 1 0) (k2' + 1) 1) u 0 = lift f (k2' + 1) 0 := by
                rw [lift_lift_comm f 1 (k2' + 1) 0 0 (Nat.le_refl 0)]
                exact substLift1_uncond (lift f (k2' + 1) 0) u
              rw [hm, hst, hf]
          -- Apply `f1, f2` to `v1, v2`
          have hlift_pif : lift (.pi dom1 (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0)) k2 0 =
              .pi (lift dom1 k2 0) (lift (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0) k2 1) := by
            cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift]
          have hred_f : TypedReducesTy env ctx2 (lift (.pi dom1 (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0)) k2 0)
              (.pi (lift dom1 k2 0) (lift (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0) k2 1)) := by
            rw [hlift_pif]; exact ⟨.refl _, by rw [← hlift_pif]; exact liftCongTy_ext hClosed hExt2 hwf2 (DefEqTy.ofSort hpi12_f).isType_left⟩
          have happ_r := relTmInf_appD hwf2 (relTmInf_weaken hClosed hExt2 hwf2 hRf) hred_f hv hrv
          rw [hsub_lift _ v1] at happ_r
          have hfEq2 : DefEq env ctx2 (.pi (lift dom1 k2 0) (lift (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0) k2 1))
              (lift f1 k2 0) (lift f2 k2 0) := by
            have h := liftCong_ext hClosed hExt2 hwf2 hfEq; rwa [hlift_pif] at h
          have happ_eq : DefEq env ctx2 (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) k2 0)
              (.app (lift f1 k2 0) v1) (.app (lift f2 k2 0) v2) := by
            have h := DefEq.congApp hfEq2 hv (by
              rw [hsub_lift _ v2, hsub_lift _ v1]
              exact liftCongTy_ext hClosed hExt2 hwf2 (DefEqTy.ofSort hW12').isType_left)
            rwa [hsub_lift _ v1] at h
          have hliftW1 : lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) k2 0 =
              .w (lift sh1 (k' + k2) 0) (lift pos1 (k' + k2) 1) := by
            cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift, lift_lift_zero, lift_lift_one]
          rw [hliftW1] at happ_r happ_eq
          have hw_p : pD (eval env ρ (.w shape pos)) (appD (vg.fn botD) w) = appD (vg.fn botD) w := by
            have h1 := congrArg (fun d => appD d w) hpvg; rw [pD_pi, appD_lamD] at h1
            have h2 := congrArg (fun d => appD d (pD (eval env (consEnv va ρ) pos) w)) hpvg
            rw [pD_pi, appD_lamD] at h2
            change pD (eval env ρ (.w shape pos)) (appD (vg.fn botD) (pD (eval env (consEnv va ρ) pos) (pD (eval env (consEnv va ρ) pos) w))) = _ at h2
            rw [pD_idem] at h2
            change pD (eval env ρ (.w shape pos)) (appD (vg.fn botD) (pD (eval env (consEnv va ρ) pos) w)) = _ at h1
            rw [h2.symm.trans h1] at h1; exact h1
          have hinner := ih (extCtx_trans hExt hExt2) hwf2 happ_eq hw_p happ_r
          have hlift_m1 : lift (lift m1' k' 1) k2 1 = lift m1' (k' + k2) 1 := lift_lift_one m1' k' k2
          have hlift_m2 : lift (lift m2' k' 1) k2 1 = lift m2' (k' + k2) 1 := lift_lift_one m2' k' k2
          have hlift_st1 : lift (lift st1' k' 3) k2 3 = lift st1' (k' + k2) 3 := lift_lift st1' k' k2 3 3 (by omega) (by omega)
          have hlift_st2 : lift (lift st2' k' 3) k2 3 = lift st2' (k' + k2) 3 := lift_lift st2' k' k2 3 3 (by omega) (by omega)
          rw [← hlift_m1, ← hlift_m2, ← hlift_st1, ← hlift_st2] at hinner
          -- Head-expand `.app (lift ih1 k2 0) v1` and `.app (lift ih2 k2 0) v2` via `Step.betaApp` + `DefEq.betaApp`!
          have hSubM_app : RelSubst env ctx2 (Γ.push (.w shape pos)) (consEnv (appD (vg.fn botD) w) ρ)
              (consSubst (.app (lift f1 k2 0) v1) (liftSubst (k' + k2) γ1))
              (consSubst (.app (lift f2 k2 0) v2) (liftSubst (k' + k2) γ2)) := by
            have hSub2 := hSub.weaken hClosed (extCtx_trans hExt hExt2) hwf2
            have hW_eq1 : substs (.w shape pos) (liftSubst (k' + k2) γ1) = .w (lift sh1 (k' + k2) 0) (lift pos1 (k' + k2) 1) := by
              rw [lift_substs_zero]
              cases hkk : k' + k2 with | zero => simp [lift_zero, sh1, pos1, substs] | succ _ => simp [lift, sh1, pos1, substs]
            refine .cons hSub2 hpW ?_ ?_ (by rw [hW_eq1]; exact happ_eq) hw_p (by rw [hW_eq1]; exact happ_r)
            · rw [lift_substs_zero, lift_substs_zero]; exact liftCongTy_ext hClosed (extCtx_trans hExt hExt2) hwf2 (.ofSort hWEq)
            · rw [lift_substs_zero, lift_substs_zero]; exact relTyInf_weaken hClosed (extCtx_trans hExt hExt2) hwf2 hRW
          obtain ⟨hpm_app, hm_app_eq, hRm_app⟩ := hRm hSubM_app
          rw [← subst_lift_substs_up m1 _ (k' + k2) γ1, ← subst_lift_substs_up m2 _ (k' + k2) γ2] at hm_app_eq hRm_app
          change DefEqTy env ctx2 (subst (lift m1' (k' + k2) 1) _) (subst (lift m2' (k' + k2) 1) _) at hm_app_eq
          change RelTyInf env ctx2 (subst (lift m1' (k' + k2) 1) _) (subst (lift m2' (k' + k2) 1) _) _ at hRm_app
          rw [← hlift_m1, ← hlift_m2] at hm_app_eq hRm_app
          have hRm_app11 := relTyInf_left_refl hClosed hpm_app hRm_app
          have hp_inner : pD (eval env (consEnv (appD (vg.fn botD) w) ρ) m1) (ihF.fn w) = ihF.fn w :=
            pD_elimW_k hSub.envSat hpst k (appD (vg.fn botD) w) hw_p
          have hlp1_2 : HasType env ctx2 (lift (subst p1' x1) k2 0) (.sort lp1) := by
            simpa [lift] using weaken_ext hClosed hExt2 hwf2 hlp1
          have hlp2_2 : HasType env ctx2 (lift (subst p2' x2) k2 0) (.sort lp2) := by
            simpa [lift] using weaken_ext hClosed hExt2 hwf2 hlp2
          have hdp1_2 : DefEqTy env ctx2 (lift (subst p1' x1) k2 0) (lift dom1 k2 0) :=
            liftCongTy_ext hClosed hExt2 hwf2 hdp1_eq
          have hdp2_2 : DefEqTy env ctx2 (lift (subst p2' x2) k2 0) (lift dom2 k2 0) :=
            liftCongTy_ext hClosed hExt2 hwf2 hdp2_eq
          have hdom12_2 : DefEq env ctx2 (.sort l2) (lift dom1 k2 0) (lift dom2 k2 0) := by
            simpa [lift] using liftCong_ext hClosed hExt2 hwf2 hdom12
          have ⟨hv1, hv2⟩ := defEq_reg hClosed hv
          have hbeta1 : DefEq env ctx2 (subst (lift (lift m1' k' 1) k2 1) (.app (lift f1 k2 0) v1))
              (.app (lift ih1 k2 0) v1)
              (.elimW (lift (lift m1' k' 1) k2 1) (lift (lift st1' k' 3) k2 3) (.app (lift f1 k2 0) v1)) := by
            have hb1_2 := weaken_ext_under1 hClosed hExt2 hwf2 hihBody1_p
            have h := DefEq.betaApp hlp1_2 hb1_2 (.conv hv1 (.symm hdp1_2))
            rw [hsub_cod, hsub_body] at h
            have hl : lift ih1 k2 0 = .lam (lift (subst p1' x1) k2 0)
                (lift (.elimW (lift (lift m1' k' 1) 1 1) (lift (lift st1' k' 3) 1 3) (.app (lift f1 1 0) (.var 0))) k2 1) := by
              cases k2 with | zero => simp [lift_zero, ih1] | succ _ => simp [lift, ih1]
            rwa [← hl] at h
          have hbeta2 : DefEq env ctx2 (subst (lift (lift m1' k' 1) k2 1) (.app (lift f1 k2 0) v1))
              (.app (lift ih2 k2 0) v2)
              (.elimW (lift (lift m2' k' 1) k2 1) (lift (lift st2' k' 3) k2 3) (.app (lift f2 k2 0) v2)) := by
            have hb2_2 := weaken_ext_under1 hClosed hExt2 hwf2 hihBody2_p
            have h := DefEq.betaApp hlp2_2 hb2_2 (.conv (.conv hv2 (.ofSort hdom12_2)) (.symm hdp2_2))
            rw [hsub_cod, hsub_body] at h
            have hl : lift ih2 k2 0 = .lam (lift (subst p2' x2) k2 0)
                (lift (.elimW (lift (lift m2' k' 1) 1 1) (lift (lift st2' k' 3) 1 3) (.app (lift f2 1 0) (.var 0))) k2 1) := by
              cases k2 with | zero => simp [lift_zero, ih2] | succ _ => simp [lift, ih2]
            rw [← hl] at h; exact .conv h (.symm hm_app_eq)
          have hr_beta1 : Reduces env (.app (lift ih1 k2 0) v1)
              (.elimW (lift (lift m1' k' 1) k2 1) (lift (lift st1' k' 3) k2 3) (.app (lift f1 k2 0) v1)) := by
            have hl : lift ih1 k2 0 = .lam (lift (subst p1' x1) k2 0)
                (lift (.elimW (lift (lift m1' k' 1) 1 1) (lift (lift st1' k' 3) 1 3) (.app (lift f1 1 0) (.var 0))) k2 1) := by
              cases k2 with | zero => simp [lift_zero, ih1] | succ _ => simp [lift, ih1]
            rw [hl, ← hsub_body]; exact .single .betaApp
          have hr_beta2 : Reduces env (.app (lift ih2 k2 0) v2)
              (.elimW (lift (lift m2' k' 1) k2 1) (lift (lift st2' k' 3) k2 3) (.app (lift f2 k2 0) v2)) := by
            have hl : lift ih2 k2 0 = .lam (lift (subst p2' x2) k2 0)
                (lift (.elimW (lift (lift m2' k' 1) 1 1) (lift (lift st2' k' 3) 1 3) (.app (lift f2 1 0) (.var 0))) k2 1) := by
              cases k2 with | zero => simp [lift_zero, ih2] | succ _ => simp [lift, ih2]
            rw [hl, ← hsub_body]; exact .single .betaApp
          have hinner_eq := hcong (extCtx_trans hExt hExt2) hwf2 happ_eq
          rw [← hlift_m1, ← hlift_m2, ← hlift_st1, ← hlift_st2] at hinner_eq
          rw [hsub_cod]
          have hL := relTmInf_reduces_left hClosed hp_inner hRm_app11 hr_beta1 hbeta1 hinner_eq hinner
          exact relTmInf_reduces_right hClosed hpm_app hp_inner hRm_app11 hr_beta2 hbeta2 (.trans hbeta1 hinner_eq) hL
        -- Now build the 3-step `RelSubst` for `st1` and apply `hRst`!
        have hSub' := hSub.weaken hClosed hExt hwf'
        have hSh_eq1 : substs shape (liftSubst k' γ1) = lift sh1 k' 0 := (lift_substs shape γ1 k' 0).symm
        have hSh_eq2 : substs shape (liftSubst k' γ2) = lift sh2 k' 0 := (lift_substs shape γ2 k' 0).symm
        have hSub1 : RelSubst env ctx' (Γ.push shape) (consEnv va ρ)
            (consSubst x1 (liftSubst k' γ1)) (consSubst x2 (liftSubst k' γ2)) :=
          .cons hSub' hpSh (by rw [hSh_eq1, hSh_eq2]; exact .ofSort hShEq')
            (by rw [hSh_eq1, hSh_eq2]; exact relTyInf_weaken hClosed hExt hwf' hRSh)
            (by rw [hSh_eq1]; exact hxEq) hpva (by rw [hSh_eq1]; exact hRx)
        have hpi_ev : eval env (consEnv va ρ) (.pi pos (lift (.w shape pos) 2 0)) =
            piD (eval env (consEnv va ρ) pos) (ContHom.const Dom (eval env ρ (.w shape pos))) := by
          simp only [eval, evalHom, famHom, piD]; apply congrArg foldD; congr 1
          apply ContHom.ext; intro w
          change (evalHom (lift (.w shape pos) 2 0)).fn (deltaInf env, consEnv (pD _ w) (consEnv va ρ)) = _
          rw [eval_lift]; apply congrArg (fun ρ' => (evalHom (.w shape pos)).fn (deltaInf env, ρ'))
          funext i; simp [dropAt, consEnv]
        have hpPos : pTy (eval env (consEnv va ρ) pos) = eval env (consEnv va ρ) pos := by
          have h := hpW; rw [hW_ev, pTy, pD_eq_pDStep] at h
          simp only [pDStep, sortD, wD, unfold_fold, pTyStep] at h
          have h1 := congrArg (fun d => match unfoldD d with | .fam .w _ b => b.fn va | _ => botD) h
          simp only [unfold_fold, ContHom.comp, extEnvHom, ContHom.curryLeft] at h1
          have h1' : pTy (eval env (consEnv (pD (eval env ρ shape) (pD (pTy (eval env ρ shape)) va)) ρ) pos) =
              eval env (consEnv (pD (eval env ρ shape) va) ρ) pos := h1
          rw [hpSh, hpva, hpva] at h1'; exact h1'
        have hpPiF : pTy (eval env (consEnv va ρ) (.pi pos (lift (.w shape pos) 2 0))) =
            eval env (consEnv va ρ) (.pi pos (lift (.w shape pos) 2 0)) := by
          rw [hpi_ev, pTy, pD_eq_pDStep]; simp only [pDStep, sortD, piD, unfold_fold, pTyStep]
          apply congrArg foldD
          change RawF.fam .pi (pTy (eval env (consEnv va ρ) pos)) _ = RawF.fam .pi (eval env (consEnv va ρ) pos) _
          rw [hpPos]; congr 1
          apply ContHom.ext; intro _; exact hpW
        have hsubPiF : ∀ x γ, substs (.pi pos (lift (.w shape pos) 2 0)) (consSubst x (liftSubst k' γ)) =
            .pi (subst (lift (substs pos (upSubst γ)) k' 1) x) (lift (.w (lift (substs shape γ) k' 0) (lift (substs pos (upSubst γ)) k' 1)) 1 0) := by
          intro x γ
          simp only [substs, subst_lift_substs_up]
          congr 1
          rw [substs_lift]
          have hfn : (fun i => if i ≥ 0 then upSubst (consSubst x (liftSubst k' γ)) (i + 2)
              else upSubst (consSubst x (liftSubst k' γ)) i) = liftSubst 1 (liftSubst k' γ) := by
            funext i; simp [upSubst, consSubst, liftSubst]
          rw [hfn, lift_substs_zero, lift_substs_zero]
          cases k' with | zero => simp [lift_zero, substs] | succ _ => simp [lift, substs]
        have hRPiF : RelTyInf env ctx' (.pi dom1 (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0))
            (.pi dom2 (lift (.w (lift sh2 k' 0) (lift pos2 k' 1)) 1 0))
            (eval env (consEnv va ρ) (.pi pos (lift (.w shape pos) 2 0))) := by
          rw [hpi_ev]; apply relTyInf_pi_iff.mpr
          obtain ⟨s1x, p1x, s2x, p2x, hrw1, hrw2, _, _, _, _, _, _, hRp⟩ := relTyInf_w_iff.mp hRW
          have hd1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hrw1.1 (.refl _)
          have hd2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hrw2.1 (.refl _)
          injection hd1 with hs1x hp1x; injection hd2 with hs2x hp2x
          subst hs1x; subst hp1x; subst hs2x; subst hp2x
          have hRdom : RelTyInf env ctx' dom1 dom2 (eval env (consEnv va ρ) pos) := by
            have h := hRp hExt hwf' x1 x2 va hxEq hRx
            change RelTyInf env ctx' dom1 dom2 (eval env (consEnv (pD (eval env ρ shape) va) ρ) pos) at h
            rwa [hpva] at h
          refine ⟨dom1, lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0,
            dom2, lift (.w (lift sh2 k' 0) (lift pos2 k' 1)) 1 0,
            ⟨.refl _, (DefEqTy.ofSort hpi12_f).isType_left⟩, ⟨.refl _, (DefEqTy.ofSort hpi12_f).isType_right⟩,
            .ofSort hpi12_f, .ofSort hdom12,
            .ofSort (by simpa [lift] using liftCong_ext hClosed (.push _ .zero) hwfD1 hW12'),
            hRdom, ?_⟩
          intro k2 ctx2 hExt2 hwf2 _ _ _ _ _
          have hsub_l : ∀ e u, subst (lift (lift e 1 0) k2 1) u = lift e k2 0 := fun e u => by
            rw [lift_lift_comm e 1 k2 0 0 (Nat.le_refl 0)]; exact substLift1_uncond (lift e k2 0) u
          rw [hsub_l, hsub_l]
          have h := relTyInf_weaken hClosed hExt2 hwf2 (relTyInf_weaken hClosed hExt hwf' hRW)
          have hl1 : lift (.w sh1 pos1) k' 0 = .w (lift sh1 k' 0) (lift pos1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
          have hl2 : lift (.w sh2 pos2) k' 0 = .w (lift sh2 k' 0) (lift pos2 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
          rwa [hl1, hl2] at h
        have hSub2 : RelSubst env ctx' ((Γ.push shape).push (.pi pos (lift (.w shape pos) 2 0)))
            (consEnv (vg.fn botD) (consEnv va ρ))
            (consSubst f1 (consSubst x1 (liftSubst k' γ1)))
            (consSubst f2 (consSubst x2 (liftSubst k' γ2))) :=
          .cons hSub1 hpPiF (by rw [hsubPiF, hsubPiF]; exact .ofSort hpi12_f)
            (by rw [hsubPiF, hsubPiF]; exact hRPiF)
            (by rw [hsubPiF]; exact hfEq) (by rw [hpi_ev]; exact hpvg) (by rw [hsubPiF]; exact hRf)
        -- Build `RelTyInf` for the `ih` Pi-type!
        let ihTyExpr := Expr.pi (lift pos 1 0) (subst (lift m1 3 1) (.app (.var 1) (.var 0)))
        have hsubIhTy : ∀ f x γ, substs ihTyExpr (consSubst f (consSubst x (liftSubst k' γ))) =
            .pi (subst (lift (substs pos (upSubst γ)) k' 1) x)
              (subst (lift (lift (substs m1 (upSubst γ)) k' 1) 1 1) (.app (lift f 1 0) (.var 0))) := by
          intro f x γ
          simp only [ihTyExpr, substs, substs_lift1_cons, subst_lift_substs_up]
          congr 1
          rw [substs_subst, substs_lift]
          have hfn : (fun i => if i ≥ 1 then upSubst (upSubst (consSubst f (consSubst x (liftSubst k' γ)))) (i + 3)
              else upSubst (upSubst (consSubst f (consSubst x (liftSubst k' γ)))) i) =
              liftSubstAt 1 1 (liftSubstAt k' 1 (upSubst γ)) := by
            funext i; cases i with
            | zero => simp [upSubst, consSubst, liftSubstAt, lift]
            | succ j =>
              simp only [upSubst, consSubst, liftSubst, liftSubstAt, Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte]
              rw [lift_lift_comm (γ j) 1 k' 0 0 (Nat.le_refl 0), lift_lift_comm (lift (γ j) k' 0) 1 1 0 0 (Nat.le_refl 0)]
          rw [hfn, ← lift_substs, ← lift_substs]
          simp only [substs, upSubst, consSubst, liftSubst]
        have hpIhTy : pTy (eval env (consEnv (vg.fn botD) (consEnv va ρ)) ihTyExpr) =
            eval env (consEnv (vg.fn botD) (consEnv va ρ)) ihTyExpr := by
          have hdom : eval env (consEnv (vg.fn botD) (consEnv va ρ)) (lift pos 1 0) = eval env (consEnv va ρ) pos := by
            unfold eval; exact eval_lift1 pos (deltaInf env) _ _
          have h1 : eval env (consEnv (vg.fn botD) (consEnv va ρ)) ihTyExpr =
              piD (eval env (consEnv va ρ) pos)
                (((evalHom (subst (lift m1 3 1) (.app (.var 1) (.var 0)))).comp
                  (extEnvHom (evalHom (lift pos 1 0)))).curryLeft (deltaInf env, consEnv (vg.fn botD) (consEnv va ρ))) := by
            change piD (eval env (consEnv (vg.fn botD) (consEnv va ρ)) (lift pos 1 0)) _ = _
            rw [hdom]
          rw [h1, pTy, pD_eq_pDStep]; simp only [pDStep, sortD, piD, unfold_fold, pTyStep]
          apply congrArg foldD
          change RawF.fam .pi (pTy (eval env (consEnv va ρ) pos)) _ = RawF.fam .pi (eval env (consEnv va ρ) pos) _
          rw [hpPos]; congr 1
          apply ContHom.ext; intro w
          have hcod : (evalHom (subst (lift m1 3 1) (.app (.var 1) (.var 0)))).fn
              (deltaInf env, consEnv (pD (eval env (consEnv va ρ) pos) w) (consEnv (vg.fn botD) (consEnv va ρ))) =
              eval env (consEnv (appD (vg.fn botD) (pD (eval env (consEnv va ρ) pos) w)) ρ) m1 := by
            rw [eval_subst, eval_lift]
            apply congrArg (fun ρ' => (evalHom m1).fn (deltaInf env, ρ'))
            funext i; cases i with
            | zero => rfl
            | succ j => simp [dropAt, consEnv]
          change pTy ((evalHom (subst (lift m1 3 1) (.app (.var 1) (.var 0)))).fn
              (deltaInf env, consEnv (pD (eval env (consEnv (vg.fn botD) (consEnv va ρ)) (lift pos 1 0)) (pD (pTy (eval env (consEnv va ρ) pos)) w))
                (consEnv (vg.fn botD) (consEnv va ρ)))) =
            (evalHom (subst (lift m1 3 1) (.app (.var 1) (.var 0)))).fn
              (deltaInf env, consEnv (pD (eval env (consEnv (vg.fn botD) (consEnv va ρ)) (lift pos 1 0)) w) (consEnv (vg.fn botD) (consEnv va ρ)))
          rw [hpPos, hdom, pD_idem, hcod]
          have hw_p : pD (eval env ρ (.w shape pos)) (appD (vg.fn botD) (pD (eval env (consEnv va ρ) pos) w)) =
              appD (vg.fn botD) (pD (eval env (consEnv va ρ) pos) w) := by
            have h := congrArg (fun d => appD d (pD (eval env (consEnv va ρ) pos) w)) hpvg
            rw [pD_pi, appD_lamD] at h
            change pD (eval env ρ (.w shape pos)) (appD (vg.fn botD) (pD (eval env (consEnv va ρ) pos) (pD (eval env (consEnv va ρ) pos) w))) = _ at h
            rwa [pD_idem] at h
          exact hpm_all (envSat_cons hSub.envSat hw_p)
        -- Prove `RelTyInf` for `ihTyExpr` at `(f1, x1, γ1)` vs `(f2, x2, γ2)`
        let m1_2 := substs m1 (upSubst γ2)
        have hm1_12' : DefEq env (ctx'.push (.w (lift sh1 k' 0) (lift pos1 k' 1))) (.sort lm) (lift m1' k' 1) (lift m1_2 k' 1) := by
          have h := liftCong_ext_under1 hClosed hExt hwf' hm1_12
          have hl1 : lift (.w sh1 pos1) k' 0 = .w (lift sh1 k' 0) (lift pos1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
          rw [hl1] at h; simpa [lift] using h
        have hm1_2' : HasType env (ctx'.push (.w (lift sh2 k' 0) (lift pos2 k' 1))) (lift m1_2 k' 1) (.sort lm) := by
          have h := weaken_ext_under1 hClosed hExt hwf' hm1_2
          have hl2 : lift (.w sh2 pos2) k' 0 = .w (lift sh2 k' 0) (lift pos2 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
          rw [hl2] at h; simpa [lift] using h
        have hihTy_m1_12 : DefEq env ctx' (.sort (max l2 lm))
            (.pi dom1 (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0))))
            (.pi dom2 (subst (lift (lift m1_2 k' 1) 1 1) (.app (lift f2 1 0) (.var 0)))) := by
          have hf12_1 : DefEq env (ctx'.push dom1) (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0)
              (.app (lift f1 1 0) (.var 0)) (.app (lift f2 1 0) (.var 0)) := by
            have h := liftCong_ext hClosed (.push _ .zero) hwfD1 hfEq
            have hl : lift (.pi dom1 (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0)) 1 0 =
                .pi (lift dom1 1 0) (lift (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0) 1 1) := rfl
            rw [hl] at h
            have hv0 : HasType env (ctx'.push dom1) (.var 0) (lift dom1 1 0) := .var hwfD1 (by rw [ctx_lookup_push_zero])
            have ha := DefEq.congApp h (.refl hv0) (by
              rw [lift_lift_comm _ 1 1 0 0 (Nat.le_refl 0), substLift1_uncond]
              exact (weaken_ext hClosed (.push _ .zero) hwfD1 (defEq_reg hClosed hW12').1).isType)
            rwa [lift_lift_comm _ 1 1 0 0 (Nat.le_refl 0), substLift1_uncond] at ha
          have hm1_d : DefEq env ((ctx'.push dom1).push (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0)) (.sort lm)
              (lift (lift m1' k' 1) 1 1) (lift (lift m1_2 k' 1) 1 1) := by
            simpa [lift] using liftCong_ext_under1 hClosed (.push _ .zero) hwfD1 hm1_12'
          have hcod12 : DefEq env (ctx'.push dom1) (.sort lm)
              (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0)))
              (subst (lift (lift m1_2 k' 1) 1 1) (.app (lift f2 1 0) (.var 0))) := by
            simpa [subst, substAt] using substCong hClosed hm1_d (isType_sort (hasType_ctxWF (defEq_reg hClosed hm1_d).1) lm) hf12_1
          have hcod2 : HasType env (ctx'.push dom2)
              (subst (lift (lift m1_2 k' 1) 1 1) (.app (lift f2 1 0) (.var 0))) (.sort lm) := by
            have hm1_d2 : HasType env ((ctx'.push dom2).push (lift (.w (lift sh2 k' 0) (lift pos2 k' 1)) 1 0))
                (lift (lift m1_2 k' 1) 1 1) (.sort lm) := by
              simpa [lift] using weaken_ext_under1 hClosed (.push _ .zero) hwfD2 hm1_2'
            simpa [subst, substAt] using subst_hasType hClosed hm1_d2 hf2_1
          exact .congPi hdom12 hcod12 hcod2
        have hRIhTy : RelTyInf env ctx'
            (.pi dom1 (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0))))
            (.pi dom2 (subst (lift (lift m1_2 k' 1) 1 1) (.app (lift f2 1 0) (.var 0))))
            (eval env (consEnv (vg.fn botD) (consEnv va ρ)) ihTyExpr) := by
          have hdom : eval env (consEnv (vg.fn botD) (consEnv va ρ)) (lift pos 1 0) = eval env (consEnv va ρ) pos := by
            unfold eval; exact eval_lift1 pos (deltaInf env) _ _
          have h1 : eval env (consEnv (vg.fn botD) (consEnv va ρ)) ihTyExpr =
              piD (eval env (consEnv va ρ) pos)
                (((evalHom (subst (lift m1 3 1) (.app (.var 1) (.var 0)))).comp
                  (extEnvHom (evalHom (lift pos 1 0)))).curryLeft (deltaInf env, consEnv (vg.fn botD) (consEnv va ρ))) := by
            change piD (eval env (consEnv (vg.fn botD) (consEnv va ρ)) (lift pos 1 0)) _ = _
            rw [hdom]
          rw [h1]; apply relTyInf_pi_iff.mpr
          obtain ⟨s1x, p1x, s2x, p2x, hrw1, hrw2, _, _, _, _, _, _, hRp⟩ := relTyInf_w_iff.mp hRW
          have hd1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hrw1.1 (.refl _)
          have hd2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hrw2.1 (.refl _)
          injection hd1 with hs1x hp1x; injection hd2 with hs2x hp2x
          subst hs1x; subst hp1x; subst hs2x; subst hp2x
          have hRdom : RelTyInf env ctx' dom1 dom2 (eval env (consEnv va ρ) pos) := by
            have h := hRp hExt hwf' x1 x2 va hxEq hRx
            change RelTyInf env ctx' dom1 dom2 (eval env (consEnv (pD (eval env ρ shape) va) ρ) pos) at h
            rwa [hpva] at h
          have hcod12_ty : DefEqTy env (ctx'.push dom1)
              (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0)))
              (subst (lift (lift m1_2 k' 1) 1 1) (.app (lift f2 1 0) (.var 0))) := by
            have hf12_1 : DefEq env (ctx'.push dom1) (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0)
                (.app (lift f1 1 0) (.var 0)) (.app (lift f2 1 0) (.var 0)) := by
              have h := liftCong_ext hClosed (.push _ .zero) hwfD1 hfEq
              have hl : lift (.pi dom1 (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0)) 1 0 =
                  .pi (lift dom1 1 0) (lift (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0) 1 1) := rfl
              rw [hl] at h
              have hv0 : HasType env (ctx'.push dom1) (.var 0) (lift dom1 1 0) := .var hwfD1 (by rw [ctx_lookup_push_zero])
              have ha := DefEq.congApp h (.refl hv0) (by
                rw [lift_lift_comm _ 1 1 0 0 (Nat.le_refl 0), substLift1_uncond]
                exact (weaken_ext hClosed (.push _ .zero) hwfD1 (defEq_reg hClosed hW12').1).isType)
              rwa [lift_lift_comm _ 1 1 0 0 (Nat.le_refl 0), substLift1_uncond] at ha
            have hm1_d : DefEq env ((ctx'.push dom1).push (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0)) (.sort lm)
                (lift (lift m1' k' 1) 1 1) (lift (lift m1_2 k' 1) 1 1) := by
              simpa [lift] using liftCong_ext_under1 hClosed (.push _ .zero) hwfD1 hm1_12'
            exact substCongTy hClosed (.ofSort hm1_d) hf12_1
          refine ⟨dom1, subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0)),
            dom2, subst (lift (lift m1_2 k' 1) 1 1) (.app (lift f2 1 0) (.var 0)),
            ⟨.refl _, (DefEqTy.ofSort hihTy_m1_12).isType_left⟩, ⟨.refl _, (DefEqTy.ofSort hihTy_m1_12).isType_right⟩,
            .ofSort hihTy_m1_12, .ofSort hdom12, hcod12_ty, hRdom, ?_⟩
          intro k2 ctx2 hExt2 hwf2 v1 v2 w hv hrv
          have hsub_cod : ∀ m f u,
              subst (lift (subst (lift m 1 1) (.app (lift f 1 0) (.var 0))) k2 1) u =
                subst (lift m k2 1) (.app (lift f k2 0) u) := fun m f u => subst_lift_app_var0 m f u k2
          rw [hsub_cod, hsub_cod]
          have hsub_lift : ∀ e u, subst (lift (lift e 1 0) k2 1) u = lift e k2 0 := fun e u => by
            rw [lift_lift_comm e 1 k2 0 0 (Nat.le_refl 0)]; exact substLift1_uncond (lift e k2 0) u
          have hlift_pif : lift (.pi dom1 (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0)) k2 0 =
              .pi (lift dom1 k2 0) (lift (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0) k2 1) := by
            cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift]
          have hred_f : TypedReducesTy env ctx2 (lift (.pi dom1 (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0)) k2 0)
              (.pi (lift dom1 k2 0) (lift (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0) k2 1)) := by
            rw [hlift_pif]; exact ⟨.refl _, by rw [← hlift_pif]; exact liftCongTy_ext hClosed hExt2 hwf2 (DefEqTy.ofSort hpi12_f).isType_left⟩
          have happ_r := relTmInf_appD hwf2 (relTmInf_weaken hClosed hExt2 hwf2 hRf) hred_f hv
            (relTmInf_mono (pD_defl (eval env (consEnv va ρ) pos) w) hrv)
          rw [hsub_lift _ v1] at happ_r
          have hfEq2 : DefEq env ctx2 (.pi (lift dom1 k2 0) (lift (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0) k2 1))
              (lift f1 k2 0) (lift f2 k2 0) := by
            have h := liftCong_ext hClosed hExt2 hwf2 hfEq; rwa [hlift_pif] at h
          have happ_eq : DefEq env ctx2 (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) k2 0)
              (.app (lift f1 k2 0) v1) (.app (lift f2 k2 0) v2) := by
            have h := DefEq.congApp hfEq2 hv (by
              rw [hsub_lift _ v2, hsub_lift _ v1]
              exact liftCongTy_ext hClosed hExt2 hwf2 (DefEqTy.ofSort hW12').isType_left)
            rwa [hsub_lift _ v1] at h
          have hw_p : pD (eval env ρ (.w shape pos)) (appD (vg.fn botD) (pD (eval env (consEnv va ρ) pos) w)) =
              appD (vg.fn botD) (pD (eval env (consEnv va ρ) pos) w) := by
            have h := congrArg (fun d => appD d (pD (eval env (consEnv va ρ) pos) w)) hpvg
            rw [pD_pi, appD_lamD] at h
            change pD (eval env ρ (.w shape pos)) (appD (vg.fn botD) (pD (eval env (consEnv va ρ) pos) (pD (eval env (consEnv va ρ) pos) w))) = _ at h
            rwa [pD_idem] at h
          have hSubM_app : RelSubst env ctx2 (Γ.push (.w shape pos))
              (consEnv (appD (vg.fn botD) (pD (eval env (consEnv va ρ) pos) w)) ρ)
              (consSubst (.app (lift f1 k2 0) v1) (liftSubst (k' + k2) γ1))
              (consSubst (.app (lift f2 k2 0) v2) (liftSubst (k' + k2) γ2)) := by
            have hSub2 := hSub.weaken hClosed (extCtx_trans hExt hExt2) hwf2
            have hW_eq1 : substs (.w shape pos) (liftSubst (k' + k2) γ1) = lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) k2 0 := by
              rw [lift_substs_zero, ← lift_lift_zero]
              have hl1 : lift (.w sh1 pos1) k' 0 = .w (lift sh1 k' 0) (lift pos1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
              rw [← hl1]; rfl
            refine .cons hSub2 hpW ?_ ?_ (by rw [hW_eq1]; exact happ_eq) hw_p (by rw [hW_eq1]; exact happ_r)
            · rw [lift_substs_zero, lift_substs_zero]; exact liftCongTy_ext hClosed (extCtx_trans hExt hExt2) hwf2 (.ofSort hWEq)
            · rw [lift_substs_zero, lift_substs_zero]; exact relTyInf_weaken hClosed (extCtx_trans hExt hExt2) hwf2 hRW
          have hpm_app := hpm_all (envSat_cons hSub.envSat hw_p)
          have h1 := (hRm hSubM_app).2.2
          have h2 := (hRm (hSubM_app.right_refl hClosed)).2.2
          have htr := relTyInf_trans hClosed hpm_app h1 (relTyInf_symm hClosed hpm_app h2)
          rw [← subst_lift_substs_up m1 _ (k' + k2) γ1, ← subst_lift_substs_up m1 _ (k' + k2) γ2] at htr
          change RelTyInf env ctx2 (subst (lift m1' (k' + k2) 1) _) (subst (lift m1_2 (k' + k2) 1) _) _ at htr
          rw [← lift_lift_one m1' k' k2, ← lift_lift_one m1_2 k' k2] at htr
          have hev_cod : (evalHom (subst (lift m1 3 1) (.app (.var 1) (.var 0)))).fn
              (deltaInf env, consEnv (pD (eval env (consEnv va ρ) pos) w) (consEnv (vg.fn botD) (consEnv va ρ))) =
              eval env (consEnv (appD (vg.fn botD) (pD (eval env (consEnv va ρ) pos) w)) ρ) m1 := by
            rw [eval_subst, eval_lift]
            apply congrArg (fun ρ' => (evalHom m1).fn (deltaInf env, ρ'))
            funext i; cases i with
            | zero => rfl
            | succ j => simp [dropAt, consEnv]
          change RelTyInf env ctx2 _ _ ((evalHom (subst (lift m1 3 1) (.app (.var 1) (.var 0)))).fn
              (deltaInf env, consEnv (pD (eval env (consEnv (vg.fn botD) (consEnv va ρ)) (lift pos 1 0)) w) (consEnv (vg.fn botD) (consEnv va ρ))))
          rw [hdom, hev_cod]; exact htr
        -- Prove `pD (eval ihTyExpr) (lamD ihF) = lamD ihF`
        have hpIhF : pD (eval env (consEnv (vg.fn botD) (consEnv va ρ)) ihTyExpr) (lamD ihF) = lamD ihF := by
          have hdom : eval env (consEnv (vg.fn botD) (consEnv va ρ)) (lift pos 1 0) = eval env (consEnv va ρ) pos := by
            unfold eval; exact eval_lift1 pos (deltaInf env) _ _
          rw [show eval env (consEnv (vg.fn botD) (consEnv va ρ)) ihTyExpr =
              piD (eval env (consEnv va ρ) pos)
                (((evalHom (subst (lift m1 3 1) (.app (.var 1) (.var 0)))).comp
                  (extEnvHom (evalHom (lift pos 1 0)))).curryLeft (deltaInf env, consEnv (vg.fn botD) (consEnv va ρ))) from by
            change piD (eval env (consEnv (vg.fn botD) (consEnv va ρ)) (lift pos 1 0)) _ = _
            rw [hdom]]
          rw [pD_pi]; apply congrArg lamD; apply ContHom.ext; intro w
          change pD _ (appD (lamD ihF) (pD (eval env (consEnv va ρ) pos) w)) = ihF.fn w
          rw [appD_lamD]
          have hw_app : appD (vg.fn botD) (pD (eval env (consEnv va ρ) pos) w) = appD (vg.fn botD) w := by
            have h1 := congrArg (fun d => appD d w) hpvg; rw [pD_pi, appD_lamD] at h1
            have h3 := congrArg (fun d => appD d (pD (eval env (consEnv va ρ) pos) w)) hpvg
            rw [pD_pi, appD_lamD] at h3
            change pD (eval env ρ (.w shape pos)) (appD (vg.fn botD) (pD (eval env (consEnv va ρ) pos) (pD (eval env (consEnv va ρ) pos) w))) = _ at h3
            rw [pD_idem] at h3
            exact h3.symm.trans h1
          have hw_p : pD (eval env ρ (.w shape pos)) (appD (vg.fn botD) w) = appD (vg.fn botD) w := by
            have h1 := congrArg (fun d => appD d w) hpvg; rw [pD_pi, appD_lamD] at h1
            change pD (eval env ρ (.w shape pos)) (appD (vg.fn botD) (pD (eval env (consEnv va ρ) pos) w)) = _ at h1
            rw [hw_app] at h1; exact h1
          have hcod : eval env (consEnv (pD (eval env (consEnv va ρ) pos) w) (consEnv (vg.fn botD) (consEnv va ρ)))
              (subst (lift m1 3 1) (.app (.var 1) (.var 0))) =
              eval env (consEnv (appD (vg.fn botD) w) ρ) m1 := by
            unfold eval; rw [eval_subst, eval_lift]
            apply congrArg (fun ρ' => (evalHom m1).fn (deltaInf env, ρ'))
            funext i; cases i with
            | zero => simp only [consEnv, evalHom, ContHom.comp, ContHom.pair, evalVarHom]; exact hw_app
            | succ j => simp [dropAt, consEnv]
          change pD (eval env (consEnv (pD (eval env (consEnv (vg.fn botD) (consEnv va ρ)) (lift pos 1 0)) (pD (eval env (consEnv va ρ) pos) w)) (consEnv (vg.fn botD) (consEnv va ρ)))
              (subst (lift m1 3 1) (.app (.var 1) (.var 0))))
              (ihF.fn (pD (eval env (consEnv va ρ) pos) w)) = ihF.fn w
          rw [hdom, pD_idem, hcod]; change pD _ ((elimWHom_k stHom k).fn ((deltaInf env, ρ), appD (vg.fn botD) (pD (eval env (consEnv va ρ) pos) w))) = _
          rw [hw_app]; exact pD_elimW_k hSub.envSat hpst k (appD (vg.fn botD) w) hw_p
        have hSub3 : RelSubst env ctx'
            (((Γ.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push ihTyExpr)
            (consEnv (lamD ihF) (consEnv (vg.fn botD) (consEnv va ρ)))
            (consSubst ih1 (consSubst f1 (consSubst x1 (liftSubst k' γ1))))
            (consSubst ih2 (consSubst f2 (consSubst x2 (liftSubst k' γ2)))) := by
          have hsub1 : substs ihTyExpr (consSubst f1 (consSubst x1 (liftSubst k' γ1))) =
              .pi dom1 (subst (lift (lift m1' k' 1) 1 1) (.app (lift f1 1 0) (.var 0))) := hsubIhTy f1 x1 γ1
          have hsub2 : substs ihTyExpr (consSubst f2 (consSubst x2 (liftSubst k' γ2))) =
              .pi dom2 (subst (lift (lift m1_2 k' 1) 1 1) (.app (lift f2 1 0) (.var 0))) := hsubIhTy f2 x2 γ2
          exact .cons hSub2 hpIhTy (by rw [hsub1, hsub2]; exact .ofSort hihTy_m1_12)
            (by rw [hsub1, hsub2]; exact hRIhTy) (by rw [hsub1]; exact hihEq) hpIhF (by rw [hsub1]; exact hRih)
        obtain ⟨hpstV, hstV_eq, hRstV⟩ := hRst hSub3
        have hsubM_sup : substs (subst (lift m1 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1)))
            (consSubst ih1 (consSubst f1 (consSubst x1 (liftSubst k' γ1)))) =
            subst (lift m1' k' 1) (.sup (lift sh1 k' 0) (lift pos1 k' 1) x1 f1) := by
          rw [substs_subst, substs_lift]
          have hfn : (fun i => if i ≥ 1 then upSubst (consSubst ih1 (consSubst f1 (consSubst x1 (liftSubst k' γ1)))) (i + 3)
              else upSubst (consSubst ih1 (consSubst f1 (consSubst x1 (liftSubst k' γ1)))) i) =
              liftSubstAt k' 1 (upSubst γ1) := by
            funext i; cases i with
            | zero => simp [upSubst, consSubst, liftSubstAt, lift]
            | succ j =>
              simp only [upSubst, consSubst, liftSubst, liftSubstAt, Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte]
              rw [lift_lift_comm (γ1 j) 1 k' 0 0 (Nat.le_refl 0)]
          rw [hfn, ← lift_substs]
          simp only [substs, consSubst]
          congr 1
          rw [substs_lift, substs_lift]
          have hsh : substs shape (fun i => if i ≥ 0 then consSubst ih1 (consSubst f1 (consSubst x1 (liftSubst k' γ1))) (i + 3)
              else consSubst ih1 (consSubst f1 (consSubst x1 (liftSubst k' γ1))) i) = lift sh1 k' 0 := by
            have hf : (fun i => if i ≥ 0 then consSubst ih1 (consSubst f1 (consSubst x1 (liftSubst k' γ1))) (i + 3)
                else consSubst ih1 (consSubst f1 (consSubst x1 (liftSubst k' γ1))) i) = liftSubst k' γ1 := by
              funext i; simp [consSubst, liftSubst]
            rw [hf, lift_substs_zero]
          have hpo : substs pos (fun i => if i ≥ 1 then upSubst (consSubst ih1 (consSubst f1 (consSubst x1 (liftSubst k' γ1)))) (i + 3)
              else upSubst (consSubst ih1 (consSubst f1 (consSubst x1 (liftSubst k' γ1)))) i) = lift pos1 k' 1 := by
            rw [hfn, ← lift_substs]
          rw [hsh, hpo]
        have hlift_up3 : ∀ (e : Expr) (γ : Nat → Expr),
            lift (substs e (upSubst (upSubst (upSubst γ)))) k' 3 =
              substs e (upSubst (upSubst (upSubst (liftSubst k' γ)))) := by
          intro e γ; rw [lift_substs]; apply congrArg (substs e); funext i
          match i with
          | 0 => simp [upSubst, consSubst, liftSubstAt, lift]
          | 1 => simp [upSubst, consSubst, liftSubst, liftSubstAt, lift]
          | 2 => simp [upSubst, consSubst, liftSubst, liftSubstAt, lift]
          | j + 3 =>
            simp only [upSubst, consSubst, liftSubst, liftSubstAt]
            rw [lift_lift (γ j) 1 1 0 0 (Nat.le_refl 0) (Nat.zero_le 1),
                lift_lift (γ j) 2 1 0 0 (Nat.le_refl 0) (Nat.zero_le 2),
                lift_lift_comm (γ j) 3 k' 0 0 (Nat.le_refl 0),
                lift_lift (lift (γ j) k' 0) 1 1 0 0 (Nat.le_refl 0) (Nat.zero_le 1),
                lift_lift (lift (γ j) k' 0) 2 1 0 0 (Nat.le_refl 0) (Nat.zero_le 2)]
        have hsubSt1 : substs st1 (consSubst ih1 (consSubst f1 (consSubst x1 (liftSubst k' γ1)))) =
            subst3 (lift st1' k' 3) x1 f1 ih1 := by
          rw [hlift_up3 st1 γ1, subst3_substs_up3_eq]
        have hsubSt2 : substs st2 (consSubst ih2 (consSubst f2 (consSubst x2 (liftSubst k' γ2)))) =
            subst3 (lift st2' k' 3) x2 f2 ih2 := by
          rw [hlift_up3 st2 γ2, subst3_substs_up3_eq]
        have hev_sup : eval env (consEnv (lamD ihF) (consEnv (vg.fn botD) (consEnv va ρ)))
            (subst (lift m1 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) =
            eval env (consEnv vu ρ) m1 := by
          unfold eval; rw [eval_subst, eval_lift]
          apply congrArg (fun ρ' => (evalHom m1).fn (deltaInf env, ρ'))
          funext i; cases i with
          | zero =>
            change supD' va (vg.fn botD) = vu; exact hvu_sup.symm
          | succ j => simp [dropAt, consEnv]
        rw [hsubM_sup, hsubSt1, hsubSt2] at hstV_eq hRstV
        rw [hev_sup] at hpstV
        -- Bridge `u1 ≡ .sup sh1' pos1' x1 f1` and `u2 ≡ .sup sh2' pos2' x2 f2`, apply `iotaW`, and convert back to `u1`
        have hsup1_ty : HasType env ctx' (.sup (lift sh1 k' 0) (lift pos1 k' 1) x1 f1) (.w (lift sh1 k' 0) (lift pos1 k' 1)) :=
          .sup hSh1' hPos1' hx1 hf1
        have hsup2_ty : HasType env ctx' (.sup (lift sh2 k' 0) (lift pos2 k' 1) x2 f2) (.w (lift sh2 k' 0) (lift pos2 k' 1)) :=
          .sup hSh2' hPos2' (.conv hx2 (.ofSort hShEq')) (.conv hf2 (.ofSort hpi12_f))
        have hu1_sup : DefEq env ctx' (.w (lift sh1 k' 0) (lift pos1 k' 1)) u1 (.sup (lift sh1 k' 0) (lift pos1 k' 1) x1 f1) :=
          .trans hr1.2 (.congSup (.refl hx1) (.refl hf1) (defEq_reg hClosed hr1.2).2 hsup1_ty)
        have hu2_sup : DefEq env ctx' (.w (lift sh2 k' 0) (lift pos2 k' 1)) u2 (.sup (lift sh2 k' 0) (lift pos2 k' 1) x2 f2) :=
          .trans (.conv hr2.2 (.ofSort hW12'))
            (.congSup (.refl (.conv hx2 (.ofSort hShEq'))) (.refl (.conv hf2 (.ofSort hpi12_f)))
              (.conv (defEq_reg hClosed hr2.2).2 (.ofSort hW12')) hsup2_ty)
        have hsup_eq12 : DefEq env ctx' (.w (lift sh1 k' 0) (lift pos1 k' 1))
            (.sup (lift sh1 k' 0) (lift pos1 k' 1) x1 f1) (.sup (lift sh2 k' 0) (lift pos2 k' 1) x2 f2) :=
          .congSup hxEq hfEq hsup1_ty (.conv hsup2_ty (.symm (.ofSort hW12')))
        have hRsup12 : RelTmInf env ctx' (.w (lift sh1 k' 0) (lift pos1 k' 1))
            (.sup (lift sh1 k' 0) (lift pos1 k' 1) x1 f1) (.sup (lift sh2 k' 0) (lift pos2 k' 1) x2 f2) (supD' va (vg.fn botD)) := by
          apply relTmInf_sup_iff.mpr
          intro k2 ctx2 hExt2 hwf2 sh' pos' hred2
          have hliftW : lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) k2 0 =
              .w (lift (lift sh1 k' 0) k2 0) (lift (lift pos1 k' 1) k2 1) := by
            cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift]
          have hred2' := hred2.1; rw [hliftW] at hred2'
          have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred2' (.refl _)
          injection hdet with hs' hp'; subst hs'; subst hp'
          have hls1 : lift (.sup (lift sh1 k' 0) (lift pos1 k' 1) x1 f1) k2 0 =
              .sup (lift (lift sh1 k' 0) k2 0) (lift (lift pos1 k' 1) k2 1) (lift x1 k2 0) (lift f1 k2 0) := by
            cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift]
          have hls2 : lift (.sup (lift sh2 k' 0) (lift pos2 k' 1) x2 f2) k2 0 =
              .sup (lift (lift sh2 k' 0) k2 0) (lift (lift pos2 k' 1) k2 1) (lift x2 k2 0) (lift f2 k2 0) := by
            cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift]
          rw [hls1, hls2]
          have hW12_2 : DefEq env ctx2 (.sort (max l1 l2))
              (.w (lift (lift sh1 k' 0) k2 0) (lift (lift pos1 k' 1) k2 1))
              (.w (lift (lift sh2 k' 0) k2 0) (lift (lift pos2 k' 1) k2 1)) := by
            have h := liftCong_ext hClosed hExt2 hwf2 hW12'
            have hliftW2 : lift (.w (lift sh2 k' 0) (lift pos2 k' 1)) k2 0 =
                .w (lift (lift sh2 k' 0) k2 0) (lift (lift pos2 k' 1) k2 1) := by
              cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift]
            rw [hliftW, hliftW2] at h; simpa [lift] using h
          have hsup1_2 : HasType env ctx2 (.sup (lift (lift sh1 k' 0) k2 0) (lift (lift pos1 k' 1) k2 1) (lift x1 k2 0) (lift f1 k2 0))
              (.w (lift (lift sh1 k' 0) k2 0) (lift (lift pos1 k' 1) k2 1)) := by
            have h := weaken_ext hClosed hExt2 hwf2 hsup1_ty; rwa [hls1, hliftW] at h
          have hsup2_2 : HasType env ctx2 (.sup (lift (lift sh2 k' 0) k2 0) (lift (lift pos2 k' 1) k2 1) (lift x2 k2 0) (lift f2 k2 0))
              (.w (lift (lift sh1 k' 0) k2 0) (lift (lift pos1 k' 1) k2 1)) := by
            have h := weaken_ext hClosed hExt2 hwf2 (.conv hsup2_ty (.symm (.ofSort hW12')))
            rwa [hls2, hliftW] at h
          have hlift_pif : lift (.pi (subst (lift pos1 k' 1) x1) (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0)) k2 0 =
              .pi (subst (lift (lift pos1 k' 1) k2 1) (lift x1 k2 0)) (lift (.w (lift (lift sh1 k' 0) k2 0) (lift (lift pos1 k' 1) k2 1)) 1 0) := by
            cases k2 with
            | zero => simp [lift_zero]
            | succ k20 =>
              have hl : lift (.pi (subst (lift pos1 k' 1) x1) (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0)) (k20 + 1) 0 =
                  .pi (lift (subst (lift pos1 k' 1) x1) (k20 + 1) 0)
                    (lift (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0) (k20 + 1) 1) := rfl
              rw [hl, lift_subst_zero, lift_lift_comm _ 1 (k20 + 1) 0 0 (Nat.le_refl 0)]; rfl
          have hdom1_2 : DefEq env ctx2 (.sort l2) (subst (lift (lift pos1 k' 1) k2 1) (lift x1 k2 0))
              (subst (lift (lift pos1 k' 1) k2 1) (lift x1 k2 0)) := by
            have h := liftCong_ext hClosed hExt2 hwf2 (.refl hdom1_ty)
            have hls : lift dom1 k2 0 = subst (lift (lift pos1 k' 1) k2 1) (lift x1 k2 0) := lift_subst_zero _ _ k2
            rw [hls] at h; simpa [lift] using h
          have hdom2_2 : DefEq env ctx2 (.sort l2) (subst (lift (lift pos2 k' 1) k2 1) (lift x2 k2 0))
              (subst (lift (lift pos1 k' 1) k2 1) (lift x2 k2 0)) := by
            have h := liftCong_ext hClosed hExt2 hwf2 (.symm hdom1_x2_2)
            have hls1 : lift dom2 k2 0 = subst (lift (lift pos2 k' 1) k2 1) (lift x2 k2 0) := lift_subst_zero _ _ k2
            have hls2 : lift (subst (lift pos1 k' 1) x2) k2 0 = subst (lift (lift pos1 k' 1) k2 1) (lift x2 k2 0) := lift_subst_zero _ _ k2
            rw [hls1, hls2] at h; simpa [lift] using h
          exact ⟨_, _, lift x1 k2 0, lift f1 k2 0, _, _, lift x2 k2 0, lift f2 k2 0,
            ⟨.refl _, .refl hsup1_2⟩, ⟨.refl _, .refl hsup2_2⟩,
            liftCong_ext hClosed hExt2 hwf2 hxEq,
            by have h := liftCong_ext hClosed hExt2 hwf2 hfEq; rwa [hlift_pif] at h,
            domPiEq_of_sort hClosed hdom1_2, domPiEq_of_sort hClosed hdom2_2,
            relTmInf_weaken hClosed hExt2 hwf2 hRx,
            by have h := relTmInf_weaken hClosed hExt2 hwf2 hRf; rwa [hlift_pif] at h⟩
        have hSubM_sup : RelSubst env ctx' (Γ.push (.w shape pos)) (consEnv vu ρ)
            (consSubst (.sup (lift sh1 k' 0) (lift pos1 k' 1) x1 f1) (liftSubst k' γ1))
            (consSubst (.sup (lift sh2 k' 0) (lift pos2 k' 1) x2 f2) (liftSubst k' γ2)) := by
          have hW_eq1 : substs (.w shape pos) (liftSubst k' γ1) = .w (lift sh1 k' 0) (lift pos1 k' 1) := by
            rw [lift_substs_zero]
            cases k' with | zero => simp [lift_zero, sh1, pos1, substs] | succ _ => simp [lift, sh1, pos1, substs]
          refine .cons hSub' hpW ?_ ?_ (by rw [hW_eq1]; exact hsup_eq12) hpu (by rw [hW_eq1, hvu_sup]; exact hRsup12)
          · rw [lift_substs_zero, lift_substs_zero]; exact liftCongTy_ext hClosed hExt hwf' (.ofSort hWEq)
          · rw [lift_substs_zero, lift_substs_zero]; exact relTyInf_weaken hClosed hExt hwf' hRW
        obtain ⟨hpm_sup, hm_sup_eq, hRm_sup⟩ := hRm hSubM_sup
        rw [← subst_lift_substs_up m1 _ k' γ1, ← subst_lift_substs_up m2 _ k' γ2] at hm_sup_eq hRm_sup
        have hRm_sup11 := relTyInf_left_refl hClosed hpm_sup hRm_sup
        -- Substitute `ih1_std ≡ ih1` into `hst1'` and `ih2_std ≡ ih2` into `hst2'` via `SubstConv`!
        have hmkStSub : ∀ {sh' pos' m' st' x' f' ihA ihB : Expr} {l1' l2' lm' : Level},
            HasType env ctx' sh' (.sort l1') →
            HasType env (ctx'.push sh') pos' (.sort l2') →
            HasType env (ctx'.push (.w sh' pos')) m' (.sort lm') →
            HasType env ctx' x' sh' →
            HasType env ctx' f' (.pi (subst pos' x') (lift (.w sh' pos') 1 0)) →
            DefEq env ctx' (.pi (subst pos' x') (subst (lift m' 1 1) (.app (lift f' 1 0) (.var 0)))) ihA ihB →
            HasType env
              (((ctx'.push sh').push (.pi pos' (lift (.w sh' pos') 2 0))).push
                (.pi (lift pos' 1 0) (subst (lift m' 3 1) (.app (.var 1) (.var 0)))))
              st' (subst (lift m' 3 1) (.sup (lift sh' 3 0) (lift pos' 3 1) (.var 2) (.var 1))) →
            DefEq env ctx' (subst m' (.sup sh' pos' x' f'))
              (subst3 st' x' f' ihA) (subst3 st' x' f' ihB) := by
          intro sh' pos' m' st' x' f' ihA ihB l1' l2' lm' hS hP hM hx hf hih hSt
          have hwf1 : CtxWF env (ctx'.push sh') := .cons hwf' hS
          have hsc0 : SubstConv env ctx' ctx' Expr.var Expr.var := SubstConv.id hClosed hwf'
          have hsc1 : SubstConv env ctx' (ctx'.push sh') (consSubst x' Expr.var) (consSubst x' Expr.var) :=
            hsc0.cons (by rw [substs_var]; exact .refl hx)
          have hsub_piF : substs (.pi pos' (lift (.w sh' pos') 2 0)) (consSubst x' Expr.var) =
              .pi (subst pos' x') (lift (.w sh' pos') 1 0) := by
            simp only [substs, ← subst_eq_substs]
            congr 1; rw [substs_lift]
            have hfn : (fun i => if i ≥ 0 then upSubst (consSubst x' Expr.var) (i + 2) else upSubst (consSubst x' Expr.var) i) =
                liftSubst 1 Expr.var := by funext i; simp [upSubst, consSubst, liftSubst]
            rw [hfn, lift_substs_zero, substs_var]
          have hsc2 : SubstConv env ctx' ((ctx'.push sh').push (.pi pos' (lift (.w sh' pos') 2 0)))
              (consSubst f' (consSubst x' Expr.var)) (consSubst f' (consSubst x' Expr.var)) :=
            hsc1.cons (by rw [hsub_piF]; exact .refl hf)
          have hsub_ihTy : substs (.pi (lift pos' 1 0) (subst (lift m' 3 1) (.app (.var 1) (.var 0))))
              (consSubst f' (consSubst x' Expr.var)) =
              .pi (subst pos' x') (subst (lift m' 1 1) (.app (lift f' 1 0) (.var 0))) := by
            simp only [substs, substs_lift1_cons, ← subst_eq_substs]
            congr 1; rw [substs_subst, substs_lift]
            have hfn : (fun i => if i ≥ 1 then upSubst (upSubst (consSubst f' (consSubst x' Expr.var))) (i + 3)
                else upSubst (upSubst (consSubst f' (consSubst x' Expr.var))) i) = liftSubstAt 1 1 Expr.var := by
              funext i; cases i with
              | zero => simp [upSubst, consSubst, liftSubstAt, lift]
              | succ j => simp [upSubst, consSubst, liftSubst, liftSubstAt, lift]
            rw [hfn, ← lift_substs, substs_var]; simp only [substs, upSubst, consSubst, liftSubst]
          have hsc3 := hsc2.cons (by rw [hsub_ihTy]; exact hih)
          have hres := substs_defEq hClosed hsc3 (.refl hSt)
          have hsub_res : substs (subst (lift m' 3 1) (.sup (lift sh' 3 0) (lift pos' 3 1) (.var 2) (.var 1)))
              (consSubst ihA (consSubst f' (consSubst x' Expr.var))) = subst m' (.sup sh' pos' x' f') := by
            rw [substs_subst, substs_lift]
            have hfn : (fun i => if i ≥ 1 then upSubst (consSubst ihA (consSubst f' (consSubst x' Expr.var))) (i + 3)
                else upSubst (consSubst ihA (consSubst f' (consSubst x' Expr.var))) i) = Expr.var := by
              funext i; cases i with | zero => simp [upSubst, consSubst] | succ j => simp [upSubst, consSubst, liftSubst, lift]
            rw [hfn, substs_var]; simp only [substs, consSubst]
            congr 1; rw [substs_lift, substs_lift]
            have hsh_f : (fun i => if i ≥ 0 then consSubst ihA (consSubst f' (consSubst x' Expr.var)) (i + 3)
                else consSubst ihA (consSubst f' (consSubst x' Expr.var)) i) = Expr.var := by
              funext i; simp [consSubst]
            rw [hsh_f, hfn, substs_var, substs_var]
          let ctxSt := (((ctx'.push sh').push (.pi pos' (lift (.w sh' pos') 2 0))).push
            (.pi (lift pos' 1 0) (subst (lift m' 3 1) (.app (.var 1) (.var 0)))))
          have hwfSt : CtxWF env ctxSt := hasType_ctxWF hSt
          have htarget_is : IsType env ctxSt
              (subst (lift m' 3 1) (.sup (lift sh' 3 0) (lift pos' 3 1) (.var 2) (.var 1))) := by
            have hExt3 : ExtCtx ctx' 3 ctxSt :=
              .push _ (.push _ (.push _ .zero))
            have hS3 : HasType env ctxSt (lift sh' 3 0) (.sort l1') := by simpa [lift] using weaken_ext hClosed hExt3 hwfSt hS
            have hP3 : HasType env (ctxSt.push (lift sh' 3 0)) (lift pos' 3 1) (.sort l2') := by simpa [lift] using weaken_ext_under1 hClosed hExt3 hwfSt hP
            have hM3 : HasType env (ctxSt.push (.w (lift sh' 3 0) (lift pos' 3 1))) (lift m' 3 1) (.sort lm') := by
              have h := weaken_ext_under1 hClosed hExt3 hwfSt hM
              have hl : lift (.w sh' pos') 3 0 = .w (lift sh' 3 0) (lift pos' 3 1) := rfl
              rw [hl] at h; simpa [lift] using h
            have hv2 : HasType env ctxSt (.var 2) (lift sh' 3 0) :=
              .var hwfSt (by
                rw [ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]
                simp only [Option.map_some]
                rw [lift_lift sh' 1 1 0 0 (by omega) (by omega), lift_lift sh' 2 1 0 0 (by omega) (by omega)])
            have hv1 : HasType env ctxSt (.var 1) (.pi (subst (lift pos' 3 1) (.var 2)) (lift (.w (lift sh' 3 0) (lift pos' 3 1)) 1 0)) := by
              have hlk : HasType env ctxSt (.var 1) (lift (lift (.pi pos' (lift (.w sh' pos') 2 0)) 1 0) 1 0) :=
                .var hwfSt (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
              have hty_eq : lift (lift (.pi pos' (lift (.w sh' pos') 2 0)) 1 0) 1 0 =
                  .pi (subst (lift pos' 3 1) (.var 2)) (lift (.w (lift sh' 3 0) (lift pos' 3 1)) 1 0) := by
                have h2 : lift (lift (.pi pos' (lift (.w sh' pos') 2 0)) 1 0) 1 0 =
                    .pi (lift pos' 2 0) (lift (lift (.w sh' pos') 2 0) 2 1) := by
                  rw [lift_lift _ 1 1 0 0 (by omega) (by omega)]; rfl
                rw [h2]; congr 1
                · rw [subst_eq_substs, substs_lift, show lift pos' 2 0 = substs pos' (liftSubst 2 Expr.var) from by rw [lift_substs_zero, substs_var]]
                  apply congrArg (substs pos'); funext i; cases i with
                  | zero => simp [consSubst, liftSubst, lift]
                  | succ j => simp [consSubst, liftSubst, lift]
                · rw [lift_lift _ 2 2 0 1 (by omega) (by omega),
                      show (.w (lift sh' 3 0) (lift pos' 3 1)) = lift (.w sh' pos') 3 0 from rfl,
                      lift_lift _ 3 1 0 0 (by omega) (by omega)]
              rwa [hty_eq] at hlk
            have hsup3 : HasType env ctxSt (.sup (lift sh' 3 0) (lift pos' 3 1) (.var 2) (.var 1)) (.w (lift sh' 3 0) (lift pos' 3 1)) :=
              .sup hS3 hP3 hv2 hv1
            exact (by simpa [subst, substAt] using subst_hasType hClosed hM3 hsup3 : HasType env ctxSt _ (.sort lm')).isType
          have hres' := hres htarget_is
          rw [hsub_res, ← subst3_eq_substs, ← subst3_eq_substs] at hres'
          exact hres'
        have hst1_sub_ih := hmkStSub hSh1' hPos1' hm1' hx1 hf1 hih1_std_eq hst1'
        have hst2_sub_ih := hmkStSub hSh2' hPos2' hm2' (.conv hx2 (.ofSort hShEq')) (.conv hf2 (.ofSort hpi12_f)) hih2_std_eq hst2'
        have heq1 : DefEq env ctx' (subst (lift m1' k' 1) (.sup (lift sh1 k' 0) (lift pos1 k' 1) x1 f1))
            (.elimW (lift m1' k' 1) (lift st1' k' 3) u1) (subst3 (lift st1' k' 3) x1 f1 ih1) := by
          have h1 := DefEq.congElimW hSh1' hPos1' hu1_sup (.refl hm1') (.refl hst1')
            (.conv (.elimW hsup1_ty hm1' hst1') (substValCongTy hClosed hm1'.isType (.symm hu1_sup)))
          exact .trans (.trans (.conv h1 (substValCongTy hClosed hm1'.isType hu1_sup))
            (.iotaW hSh1' hPos1' hx1 hf1 hm1' hst1')) hst1_sub_ih
        have heq2 : DefEq env ctx' (subst (lift m1' k' 1) (.sup (lift sh1 k' 0) (lift pos1 k' 1) x1 f1))
            (.elimW (lift m2' k' 1) (lift st2' k' 3) u2) (subst3 (lift st2' k' 3) x2 f2 ih2) := by
          have h2 := DefEq.congElimW hSh2' hPos2' hu2_sup (.refl hm2') (.refl hst2')
            (.conv (.elimW hsup2_ty hm2' hst2') (substValCongTy hClosed hm2'.isType (.symm hu2_sup)))
          have h2' : DefEq env ctx' (subst (lift m2' k' 1) (.sup (lift sh2 k' 0) (lift pos2 k' 1) x2 f2))
              (.elimW (lift m2' k' 1) (lift st2' k' 3) u2) (subst3 (lift st2' k' 3) x2 f2 ih2) :=
            .trans (.trans (.conv h2 (substValCongTy hClosed hm2'.isType hu2_sup))
              (.iotaW hSh2' hPos2' (.conv hx2 (.ofSort hShEq')) (.conv hf2 (.ofSort hpi12_f)) hm2' hst2'))
              hst2_sub_ih
          exact .conv h2' (.symm hm_sup_eq)
        have hL := relTmInf_reduces_left hClosed hpstV hRm_sup11
          ((Reduces.congElimW hr1.1).trans (.single .iotaW)) heq1 hstV_eq hRstV
        have hLR := relTmInf_reduces_right hClosed hpm_sup hpstV hRm_sup11
          ((Reduces.congElimW hr2.1).trans (.single .iotaW)) heq2 (.trans heq1 hstV_eq) hL
        -- Convert from `subst m1' (.sup ... x1 f1)` to `subst m1' u1`
        have hRW11 : RelTyInf env ctx' (.w (lift sh1 k' 0) (lift pos1 k' 1)) (.w (lift sh1 k' 0) (lift pos1 k' 1))
            (eval env ρ (.w shape pos)) := by
          have h := relTyInf_weaken hClosed hExt hwf' (relTyInf_left_refl hClosed hpW hRW)
          have hl1 : lift (.w sh1 pos1) k' 0 = .w (lift sh1 k' 0) (lift pos1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
          rwa [hl1] at h
        have hRsup_u1 : RelTmInf env ctx' (.w (lift sh1 k' 0) (lift pos1 k' 1))
            (.sup (lift sh1 k' 0) (lift pos1 k' 1) x1 f1) u1 vu := by
          rw [hvu_sup]; apply relTmInf_sup_iff.mpr
          intro k2 ctx2 hExt2 hwf2 sh' pos' hred2
          have hliftW : lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) k2 0 =
              .w (lift (lift sh1 k' 0) k2 0) (lift (lift pos1 k' 1) k2 1) := by
            cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift]
          have hred2' := hred2.1; rw [hliftW] at hred2'
          have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred2' (.refl _)
          injection hdet with hs' hp'; subst hs'; subst hp'
          have hls1 : lift (.sup (lift sh1 k' 0) (lift pos1 k' 1) x1 f1) k2 0 =
              .sup (lift (lift sh1 k' 0) k2 0) (lift (lift pos1 k' 1) k2 1) (lift x1 k2 0) (lift f1 k2 0) := by
            cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift]
          have hls2 : lift (.sup s1' p1' x1 f1) k2 0 =
              .sup (lift s1' k2 0) (lift p1' k2 1) (lift x1 k2 0) (lift f1 k2 0) := by
            cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift]
          have hsup1_2 : HasType env ctx2 (.sup (lift (lift sh1 k' 0) k2 0) (lift (lift pos1 k' 1) k2 1) (lift x1 k2 0) (lift f1 k2 0))
              (.w (lift (lift sh1 k' 0) k2 0) (lift (lift pos1 k' 1) k2 1)) := by
            have h := weaken_ext hClosed hExt2 hwf2 hsup1_ty; rwa [hls1, hliftW] at h
          have hr1w : TypedReduces env ctx2 (.w (lift (lift sh1 k' 0) k2 0) (lift (lift pos1 k' 1) k2 1))
              (lift u1 k2 0) (.sup (lift s1' k2 0) (lift p1' k2 1) (lift x1 k2 0) (lift f1 k2 0)) := by
            have h := typedReduces_weaken hClosed hExt2 hwf2 hr1; rwa [hliftW, hls2] at h
          have hRSh11 : RelTyInf env ctx' (lift sh1 k' 0) (lift sh1 k' 0) (eval env ρ shape) :=
            relTyInf_weaken hClosed hExt hwf' (relTyInf_left_refl hClosed hpSh hRSh)
          have hRx11 := relTmInf_left_refl hClosed hpSh hpva hRSh11 hxEq hRx
          have hRPiF11 := relTyInf_left_refl hClosed hpPiF hRPiF
          have hRf11 := relTmInf_left_refl hClosed hpPiF (by rw [hpi_ev]; exact hpvg) hRPiF11 hfEq hRf
          have hlift_pif : lift (.pi (subst (lift pos1 k' 1) x1) (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0)) k2 0 =
              .pi (subst (lift (lift pos1 k' 1) k2 1) (lift x1 k2 0)) (lift (.w (lift (lift sh1 k' 0) k2 0) (lift (lift pos1 k' 1) k2 1)) 1 0) := by
            cases k2 with
            | zero => simp [lift_zero]
            | succ k20 =>
              have hl : lift (.pi (subst (lift pos1 k' 1) x1) (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0)) (k20 + 1) 0 =
                  .pi (lift (subst (lift pos1 k' 1) x1) (k20 + 1) 0)
                    (lift (lift (.w (lift sh1 k' 0) (lift pos1 k' 1)) 1 0) (k20 + 1) 1) := rfl
              rw [hl, lift_subst_zero, lift_lift_comm _ 1 (k20 + 1) 0 0 (Nat.le_refl 0)]; rfl
          have hdom1_2 : DefEq env ctx2 (.sort l2) (subst (lift (lift pos1 k' 1) k2 1) (lift x1 k2 0))
              (subst (lift (lift pos1 k' 1) k2 1) (lift x1 k2 0)) := by
            have h := liftCong_ext hClosed hExt2 hwf2 (.refl hdom1_ty)
            have hls : lift dom1 k2 0 = subst (lift (lift pos1 k' 1) k2 1) (lift x1 k2 0) := lift_subst_zero _ _ k2
            rw [hls] at h; simpa [lift] using h
          have hdp1_2 : DomPiEq env ctx2 (subst (lift p1' k2 1) (lift x1 k2 0)) (subst (lift (lift pos1 k' 1) k2 1) (lift x1 k2 0)) := by
            have h : DomPiEq env ctx2 (lift (subst p1' x1) k2 0) (lift (subst (lift pos1 k' 1) x1) k2 0) :=
              domPiEq_weaken hExt2 hdp1
            rwa [lift_subst_zero _ _ k2, lift_subst_zero _ _ k2] at h
          rw [hls1]
          exact ⟨_, _, lift x1 k2 0, lift f1 k2 0, _, _, lift x1 k2 0, lift f1 k2 0,
            ⟨.refl _, .refl hsup1_2⟩, hr1w,
            .refl (weaken_ext hClosed hExt2 hwf2 hx1),
            by have h := DefEq.refl (weaken_ext hClosed hExt2 hwf2 hf1); rwa [hlift_pif] at h,
            domPiEq_of_sort hClosed hdom1_2, hdp1_2,
            relTmInf_weaken hClosed hExt2 hwf2 hRx11,
            by have h := relTmInf_weaken hClosed hExt2 hwf2 hRf11; rwa [hlift_pif] at h⟩
        have hSubM_u1 : RelSubst env ctx' (Γ.push (.w shape pos)) (consEnv vu ρ)
            (consSubst (.sup (lift sh1 k' 0) (lift pos1 k' 1) x1 f1) (liftSubst k' γ1))
            (consSubst u1 (liftSubst k' γ1)) := by
          have hW_eq1 : substs (.w shape pos) (liftSubst k' γ1) = .w (lift sh1 k' 0) (lift pos1 k' 1) := by
            rw [lift_substs_zero]
            cases k' with | zero => simp [lift_zero, sh1, pos1, substs] | succ _ => simp [lift, sh1, pos1, substs]
          refine .cons (hSub'.left_refl hClosed) hpW ?_ ?_ (by rw [hW_eq1]; exact .symm hu1_sup) hpu (by rw [hW_eq1]; exact hRsup_u1)
          · rw [lift_substs_zero]; exact liftCongTy_ext hClosed hExt hwf' (DefEqTy.ofSort hWEq).isType_left
          · rw [lift_substs_zero]; exact relTyInf_weaken hClosed hExt hwf' (relTyInf_left_refl hClosed hpW hRW)
        have hRm_u1 : RelTyInf env ctx'
            (subst (lift m1' k' 1) (.sup (lift sh1 k' 0) (lift pos1 k' 1) x1 f1))
            (subst (lift m1' k' 1) u1) (eval env (consEnv vu ρ) m1) := by
          have h1 := (hRm hSubM_u1).2.2; have h2 := (hRm (hSubM_u1.right_refl hClosed)).2.2
          rw [← subst_lift_substs_up m1 _ k' γ1, ← subst_lift_substs_up m2 _ k' γ1] at h1 h2
          exact relTyInf_trans hClosed hpm_sup h1 (relTyInf_symm hClosed hpm_sup h2)
        exact relTmInf_conv hClosed hpm_sup hpstV hRm_u1
          (.conv (hcong hExt hwf' huEq) (substValCongTy hClosed hm1'.isType hu1_sup)) hLR
      | _ => dsimp only; exact relTmInf_bot _ _ _ _ _
    | _ => dsimp only; exact relTmInf_bot _ _ _ _ _

private theorem pTy_finD (vn : D) : pTy (finD vn) = finD vn := by
  let finBase' : ContHom unitCPO Dom := ContHom.const unitCPO (emptyD 0)
  let finStep' : ContHom (PairCPO (PairCPO unitCPO Dom) Dom) Dom :=
    sumHom (ContHom.const (PairCPO (PairCPO unitCPO Dom) Dom) (unitD 0)) ContHom.snd
  have hfin : ∀ x, finD x = Dom.sup (fun k => (elimNatHom_k finBase' finStep' k).fn ((), x)) := fun _ => rfl
  rw [hfin]
  change (pDHom.curryLeft (sortD 0)).fn (Dom.sup (fun k => (elimNatHom_k finBase' finStep' k).fn ((), vn))) = _
  rw [(pDHom.curryLeft (sortD 0)).cont _ (fun k => elimNatHom_k_mono finBase' finStep' k ((), vn))]
  apply OmegaCPO.sup_eq_of_eq (fun k => (pDHom.curryLeft (sortD 0)).mono (elimNatHom_k_mono finBase' finStep' k ((), vn)))
    (fun k => elimNatHom_k_mono finBase' finStep' k ((), vn))
  intro k; revert vn
  induction k with
  | zero => intro _; exact pD_bot_right (sortD 0)
  | succ k ih =>
    intro x
    simp only [elimNatHom_k, elimNatStep]
    cases unfoldD x with
    | atom t =>
      cases t with
      | zero => exact pTy_empty 0
      | _ => exact pD_bot_right (sortD 0)
    | tag1 t y =>
      cases t with
      | succ =>
        change pTy (sumD (unitD 0) ((elimNatHom_k finBase' finStep' k).fn ((), y))) =
          sumD (unitD 0) ((elimNatHom_k finBase' finStep' k).fn ((), y))
        rw [pTy_sum, pTy_unit]
        exact congrArg (sumD (unitD 0)) (ih y)
      | _ => exact pD_bot_right (sortD 0)
    | _ => exact pD_bot_right (sortD 0)

private theorem lift_zero_at (e : Expr) (c : Nat) : lift e 0 c = e := by
  unfold lift; rfl

private theorem lift_lift_three (e : Expr) (k1 k2 : Nat) :
    lift (lift e k1 3) k2 3 = lift e (k1 + k2) 3 := by
  by_cases h1 : k1 = 0
  · subst h1; simp [lift_zero_at]
  · by_cases h2 : k2 = 0
    · subst h2; simp [lift_zero_at]
    · exact lift_lift e k1 k2 3 3 (Nat.le_refl 3) (by omega)

private theorem subst_lift_mkNth_var0 (l : Level) (wE nE cE u : Expr) (k2 : Nat) :
    subst (lift (mkNth l (lift wE 1 0) (lift nE 1 0) (lift cE 1 0) (.var 0)) k2 1) u =
      mkNth l (lift wE k2 0) (lift nE k2 0) (lift cE k2 0) u := by
  cases k2 with
  | zero =>
    rw [lift_zero_at, subst, substAt_mkNth,
        substAt_lift_same wE u 1 0 0 (Nat.le_refl 0) (by omega),
        substAt_lift_same nE u 1 0 0 (Nat.le_refl 0) (by omega),
        substAt_lift_same cE u 1 0 0 (Nat.le_refl 0) (by omega)]
    simp [substAt, lift_zero]
  | succ k20 =>
    rw [lift_mkNth, subst, substAt_mkNth]
    have hv0 : lift (.var 0) (k20 + 1) 1 = .var 0 := by simp [lift]
    rw [hv0, lift_lift_comm wE 1 (k20 + 1) 0 0 (Nat.le_refl 0),
        lift_lift_comm nE 1 (k20 + 1) 0 0 (Nat.le_refl 0),
        lift_lift_comm cE 1 (k20 + 1) 0 0 (Nat.le_refl 0),
        substAt_lift_same (lift wE (k20 + 1) 0) u 1 0 0 (Nat.le_refl 0) (by omega),
        substAt_lift_same (lift nE (k20 + 1) 0) u 1 0 0 (Nat.le_refl 0) (by omega),
        substAt_lift_same (lift cE (k20 + 1) 0) u 1 0 0 (Nat.le_refl 0) (by omega)]
    simp [substAt, lift_zero]

private theorem subst_lift_subst_mkNth_var0 (l : Level) (mE wE nE cE u : Expr) (k2 : Nat) :
    subst (lift (subst (lift mE 1 1) (mkNth l (lift wE 1 0) (lift nE 1 0) (lift cE 1 0) (.var 0))) k2 1) u =
      subst (lift mE k2 1) (mkNth l (lift wE k2 0) (lift nE k2 0) (lift cE k2 0) u) := by
  have hl_m : lift (lift mE 1 1) k2 2 = lift (lift mE k2 1) 1 1 := by
    cases k2 with
    | zero => simp [lift_zero_at]
    | succ k20 => exact lift_lift_comm mE 1 (k20 + 1) 1 1 (Nat.le_refl 1)
  rw [lift_subst, hl_m, subst_eq_substs, substs_subst, substs_lift]
  have hfn : (fun i => if i ≥ 1 then upSubst (consSubst u Expr.var) (i + 1) else upSubst (consSubst u Expr.var) i) = Expr.var := by
    funext i; cases i with
    | zero => simp [upSubst, consSubst]
    | succ j => simp [upSubst, consSubst, liftSubst, lift]
  rw [hfn, substs_var, ← subst_eq_substs, subst_lift_mkNth_var0]

private theorem subst_lift_elimWf_mkNth_var0 (l : Level) (mE stE wE nE cE u : Expr) (k2 : Nat) :
    subst (lift (.elimWf (lift mE 1 1) (lift stE 1 3) (mkNth l (lift wE 1 0) (lift nE 1 0) (lift cE 1 0) (.var 0))) k2 1) u =
      .elimWf (lift mE k2 1) (lift stE k2 3) (mkNth l (lift wE k2 0) (lift nE k2 0) (lift cE k2 0) u) := by
  cases k2 with
  | zero =>
    rw [lift_zero_at, lift_zero_at, lift_zero_at]
    simp only [subst, substAt]
    rw [substAt_lift_same mE u 1 1 1 (Nat.le_refl 1) (by omega),
        substAt_lift_same stE u 1 3 3 (Nat.le_refl 3) (by omega),
        Nat.sub_self, lift_zero_at, lift_zero_at]
    congr 1
    simpa [subst, lift_zero_at, lift_zero] using subst_lift_mkNth_var0 l wE nE cE u 0
  | succ k20 =>
    have hl : lift (.elimWf (lift mE 1 1) (lift stE 1 3) (mkNth l (lift wE 1 0) (lift nE 1 0) (lift cE 1 0) (.var 0))) (k20 + 1) 1 =
        .elimWf (lift (lift mE 1 1) (k20 + 1) 2) (lift (lift stE 1 3) (k20 + 1) 4)
          (lift (mkNth l (lift wE 1 0) (lift nE 1 0) (lift cE 1 0) (.var 0)) (k20 + 1) 1) := rfl
    rw [hl]; simp only [subst, substAt]
    rw [lift_lift_comm mE 1 (k20 + 1) 1 1 (Nat.le_refl 1),
        lift_lift_comm stE 1 (k20 + 1) 3 3 (Nat.le_refl 3),
        substAt_lift_same (lift mE (k20 + 1) 1) u 1 1 1 (Nat.le_refl 1) (by omega),
        substAt_lift_same (lift stE (k20 + 1) 3) u 1 3 3 (Nat.le_refl 3) (by omega),
        Nat.sub_self, lift_zero_at, lift_zero_at]
    congr 1; exact subst_lift_mkNth_var0 l wE nE cE u (k20 + 1)

/-- Eliminator helper for `elimWf` (used by `HasType.elimWf` and `DefEq.congElimWf`). -/
theorem fund_elimWf_aux {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx} {l lm : Level}
    {ρ : EnvCPO.α} {γ1 γ2 : Nat → Expr}
    (hSub : RelSubst env Δ Γ ρ γ1 γ2)
    {shape arity m1 st1 s1 m2 st2 s2 : Expr}
    (hl : l ≠ UInt64.size.toUInt64 - 1)
    (hpWf : pTy (eval env ρ (.wf l shape arity)) = eval env ρ (.wf l shape arity))
    (hpSh : pTy (eval env ρ shape) = eval env ρ shape)
    (hpAr_all : ∀ {ρ'}, EnvSat env (Γ.push shape) ρ' → pD natD (eval env ρ' arity) = eval env ρ' arity)
    (hpm_all : ∀ {ρ'}, EnvSat env (Γ.push (.wf l shape arity)) ρ' → pTy (eval env ρ' m1) = eval env ρ' m1)
    (hpst : ∀ {ρ'}, EnvSat env
      (((Γ.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
        (.pi (mkFin (lift arity 1 0))
          (subst (lift m1 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0))))) ρ' →
      pD (eval env ρ' (subst (lift m1 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))))
        (eval env ρ' st1) = eval env ρ' st1)
    (hps : pD (eval env ρ (.wf l shape arity)) (eval env ρ s1) = eval env ρ s1)
    (hShEq : DefEq env Δ (.sort l) (substs shape γ1) (substs shape γ2))
    (hArEq : DefEq env (Δ.push (substs shape γ1)) .nat (substs arity (upSubst γ1)) (substs arity (upSubst γ2)))
    (hAr2 : HasType env (Δ.push (substs shape γ2)) (substs arity (upSubst γ2)) .nat)
    (hmEq : DefEq env (Δ.push (.wf l (substs shape γ1) (substs arity (upSubst γ1)))) (.sort lm)
      (substs m1 (upSubst γ1)) (substs m2 (upSubst γ2)))
    (hm2 : HasType env (Δ.push (.wf l (substs shape γ2) (substs arity (upSubst γ2))))
      (substs m2 (upSubst γ2)) (.sort lm))
    (hm1_12 : DefEq env (Δ.push (.wf l (substs shape γ1) (substs arity (upSubst γ1)))) (.sort lm)
      (substs m1 (upSubst γ1)) (substs m1 (upSubst γ2)))
    (hm1_2 : HasType env (Δ.push (.wf l (substs shape γ2) (substs arity (upSubst γ2))))
      (substs m1 (upSubst γ2)) (.sort lm))
    (hstEq : DefEq env
      (((Δ.push (substs shape γ1)).push (mkVec l (lift (.wf l (substs shape γ1) (substs arity (upSubst γ1))) 1 0) (substs arity (upSubst γ1)))).push
        (.pi (mkFin (lift (substs arity (upSubst γ1)) 1 0))
          (subst (lift (substs m1 (upSubst γ1)) 3 1)
            (mkNth l (lift (.wf l (substs shape γ1) (substs arity (upSubst γ1))) 3 0) (lift (substs arity (upSubst γ1)) 2 0) (.var 1) (.var 0)))))
      (subst (lift (substs m1 (upSubst γ1)) 3 1)
        (.supf l (lift (substs shape γ1) 3 0) (lift (substs arity (upSubst γ1)) 3 1) (.var 2) (.var 1)))
      (substs st1 (upSubst (upSubst (upSubst γ1)))) (substs st2 (upSubst (upSubst (upSubst γ2)))))
    (hst2 : HasType env
      (((Δ.push (substs shape γ2)).push (mkVec l (lift (.wf l (substs shape γ2) (substs arity (upSubst γ2))) 1 0) (substs arity (upSubst γ2)))).push
        (.pi (mkFin (lift (substs arity (upSubst γ2)) 1 0))
          (subst (lift (substs m2 (upSubst γ2)) 3 1)
            (mkNth l (lift (.wf l (substs shape γ2) (substs arity (upSubst γ2))) 3 0) (lift (substs arity (upSubst γ2)) 2 0) (.var 1) (.var 0)))))
      (substs st2 (upSubst (upSubst (upSubst γ2))))
      (subst (lift (substs m2 (upSubst γ2)) 3 1)
        (.supf l (lift (substs shape γ2) 3 0) (lift (substs arity (upSubst γ2)) 3 1) (.var 2) (.var 1))))
    (hsEq : DefEq env Δ (.wf l (substs shape γ1) (substs arity (upSubst γ1))) (substs s1 γ1) (substs s2 γ2))
    (hRSh : RelTyInf env Δ (substs shape γ1) (substs shape γ2) (eval env ρ shape))
    (hRWf : RelTyInf env Δ (.wf l (substs shape γ1) (substs arity (upSubst γ1)))
      (.wf l (substs shape γ2) (substs arity (upSubst γ2))) (eval env ρ (.wf l shape arity)))
    (hRm : ∀ {Δ'} {ρ' : EnvCPO.α} {γ1' γ2' : Nat → Expr},
      RelSubst env Δ' (Γ.push (.wf l shape arity)) ρ' γ1' γ2' →
      pTy (eval env ρ' m1) = eval env ρ' m1 ∧
      DefEqTy env Δ' (substs m1 γ1') (substs m2 γ2') ∧
      RelTyInf env Δ' (substs m1 γ1') (substs m2 γ2') (eval env ρ' m1))
    (hRst : ∀ {Δ'} {ρ' : EnvCPO.α} {γ1' γ2' : Nat → Expr},
      RelSubst env Δ'
        (((Γ.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
          (.pi (mkFin (lift arity 1 0))
            (subst (lift m1 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))))
        ρ' γ1' γ2' →
      pD (eval env ρ' (subst (lift m1 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))))
        (eval env ρ' st1) = eval env ρ' st1 ∧
      DefEq env Δ' (substs (subst (lift m1 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) γ1')
        (substs st1 γ1') (substs st2 γ2') ∧
      RelTmInf env Δ' (substs (subst (lift m1 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) γ1')
        (substs st1 γ1') (substs st2 γ2') (eval env ρ' st1))
    (hRs : RelTmInf env Δ (.wf l (substs shape γ1) (substs arity (upSubst γ1)))
      (substs s1 γ1) (substs s2 γ2) (eval env ρ s1)) :
    RelTmInf env Δ (subst (substs m1 (upSubst γ1)) (substs s1 γ1))
      (.elimWf (substs m1 (upSubst γ1)) (substs st1 (upSubst (upSubst (upSubst γ1)))) (substs s1 γ1))
      (.elimWf (substs m2 (upSubst γ2)) (substs st2 (upSubst (upSubst (upSubst γ2)))) (substs s2 γ2))
      (eval env ρ (.elimWf m1 st1 s1)) := by
  have ⟨hSh1, hSh2⟩ := defEq_reg hClosed hShEq
  have ⟨hAr1, _⟩ := defEq_reg hClosed hArEq
  have ⟨hm1, _⟩ := defEq_reg hClosed hmEq
  have ⟨hst1, _⟩ := defEq_reg hClosed hstEq
  have hwfΔ := hasType_ctxWF hSh1
  have hWfEq : DefEq env Δ (.sort l)
      (.wf l (substs shape γ1) (substs arity (upSubst γ1)))
      (.wf l (substs shape γ2) (substs arity (upSubst γ2))) :=
    .congWf hl hShEq hArEq hAr2
  let sh1 := substs shape γ1
  let sh2 := substs shape γ2
  let ar1 := substs arity (upSubst γ1)
  let ar2 := substs arity (upSubst γ2)
  let m1' := substs m1 (upSubst γ1)
  let m2' := substs m2 (upSubst γ2)
  let st1' := substs st1 (upSubst (upSubst (upSubst γ1)))
  let st2' := substs st2 (upSubst (upSubst (upSubst γ2)))
  have hcong : ∀ {k ctx'} (hExt : ExtCtx Δ k ctx') (hwf' : CtxWF env ctx') {u1 u2 : Expr},
      DefEq env ctx' (.wf l (lift sh1 k 0) (lift ar1 k 1)) u1 u2 →
      DefEq env ctx' (subst (lift m1' k 1) u1)
        (.elimWf (lift m1' k 1) (lift st1' k 3) u1) (.elimWf (lift m2' k 1) (lift st2' k 3) u2) := by
    intro k ctx' hExt hwf' u1 u2 hu
    have ⟨_, hu2⟩ := defEq_reg hClosed hu
    have hSh1' : HasType env ctx' (lift sh1 k 0) (.sort l) := by simpa [lift] using weaken_ext hClosed hExt hwf' hSh1
    have hSh2' : HasType env ctx' (lift sh2 k 0) (.sort l) := by simpa [lift] using weaken_ext hClosed hExt hwf' hSh2
    have hAr1' : HasType env (ctx'.push (lift sh1 k 0)) (lift ar1 k 1) .nat := by
      simpa [lift] using weaken_ext_under1 hClosed hExt hwf' hAr1
    have hAr2' : HasType env (ctx'.push (lift sh2 k 0)) (lift ar2 k 1) .nat := by
      simpa [lift] using weaken_ext_under1 hClosed hExt hwf' hAr2
    have hWf12' : DefEq env ctx' (.sort l) (.wf l (lift sh1 k 0) (lift ar1 k 1)) (.wf l (lift sh2 k 0) (lift ar2 k 1)) := by
      have h := liftCong_ext hClosed hExt hwf' hWfEq
      have hl1 : lift (.wf l sh1 ar1) k 0 = .wf l (lift sh1 k 0) (lift ar1 k 1) := by cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
      have hl2 : lift (.wf l sh2 ar2) k 0 = .wf l (lift sh2 k 0) (lift ar2 k 1) := by cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
      rw [hl1, hl2] at h; simpa [lift] using h
    have hm1' : HasType env (ctx'.push (.wf l (lift sh1 k 0) (lift ar1 k 1))) (lift m1' k 1) (.sort lm) := by
      have h := weaken_ext_under1 hClosed hExt hwf' hm1
      have hl1 : lift (.wf l sh1 ar1) k 0 = .wf l (lift sh1 k 0) (lift ar1 k 1) := by cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
      rw [hl1] at h; simpa [lift] using h
    have hm2' : HasType env (ctx'.push (.wf l (lift sh2 k 0) (lift ar2 k 1))) (lift m2' k 1) (.sort lm) := by
      have h := weaken_ext_under1 hClosed hExt hwf' hm2
      have hl2 : lift (.wf l sh2 ar2) k 0 = .wf l (lift sh2 k 0) (lift ar2 k 1) := by cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
      rw [hl2] at h; simpa [lift] using h
    have hmEq' : DefEq env (ctx'.push (.wf l (lift sh1 k 0) (lift ar1 k 1))) (.sort lm) (lift m1' k 1) (lift m2' k 1) := by
      have h := liftCong_ext_under1 hClosed hExt hwf' hmEq
      have hl1 : lift (.wf l sh1 ar1) k 0 = .wf l (lift sh1 k 0) (lift ar1 k 1) := by cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
      rw [hl1] at h; simpa [lift] using h
    have hstEq' : DefEq env
        (((ctx'.push (lift sh1 k 0)).push (mkVec l (lift (.wf l (lift sh1 k 0) (lift ar1 k 1)) 1 0) (lift ar1 k 1))).push
          (.pi (mkFin (lift (lift ar1 k 1) 1 0))
            (subst (lift (lift m1' k 1) 3 1) (mkNth l (lift (.wf l (lift sh1 k 0) (lift ar1 k 1)) 3 0) (lift (lift ar1 k 1) 2 0) (.var 1) (.var 0)))))
        (subst (lift (lift m1' k 1) 3 1) (.supf l (lift (lift sh1 k 0) 3 0) (lift (lift ar1 k 1) 3 1) (.var 2) (.var 1)))
        (lift st1' k 3) (lift st2' k 3) := by
      have h := liftCong_ext_under3 hClosed hExt hwf' hstEq
      cases k with
      | zero => simpa [lift_zero] using h
      | succ k0 =>
        simpa [lift, lift_subst, lift_mkVec, lift_mkFin, lift_mkNth,
          lift_lift_comm _ 1 (k0 + 1) 0 0 (Nat.le_refl 0),
          lift_lift_comm _ 1 (k0 + 1) 1 1 (Nat.le_refl 1),
          lift_lift_comm _ 1 (k0 + 1) 0 1 (Nat.zero_le 1),
          lift_lift_comm _ 2 (k0 + 1) 0 1 (Nat.zero_le 1),
          lift_lift_comm _ 3 (k0 + 1) 0 0 (Nat.le_refl 0),
          lift_lift_comm _ 3 (k0 + 1) 0 1 (Nat.zero_le 1),
          lift_lift_comm _ 3 (k0 + 1) 1 1 (Nat.le_refl 1)] using h
    have hst2' : HasType env
        (((ctx'.push (lift sh2 k 0)).push (mkVec l (lift (.wf l (lift sh2 k 0) (lift ar2 k 1)) 1 0) (lift ar2 k 1))).push
          (.pi (mkFin (lift (lift ar2 k 1) 1 0))
            (subst (lift (lift m2' k 1) 3 1) (mkNth l (lift (.wf l (lift sh2 k 0) (lift ar2 k 1)) 3 0) (lift (lift ar2 k 1) 2 0) (.var 1) (.var 0)))))
        (lift st2' k 3)
        (subst (lift (lift m2' k 1) 3 1) (.supf l (lift (lift sh2 k 0) 3 0) (lift (lift ar2 k 1) 3 1) (.var 2) (.var 1))) := by
      have h := weaken_ext_under3 hClosed hExt hwf' hst2
      cases k with
      | zero => simpa [lift_zero] using h
      | succ k0 =>
        simpa [lift, lift_subst, lift_mkVec, lift_mkFin, lift_mkNth,
          lift_lift_comm _ 1 (k0 + 1) 0 0 (Nat.le_refl 0),
          lift_lift_comm _ 1 (k0 + 1) 1 1 (Nat.le_refl 1),
          lift_lift_comm _ 1 (k0 + 1) 0 1 (Nat.zero_le 1),
          lift_lift_comm _ 2 (k0 + 1) 0 1 (Nat.zero_le 1),
          lift_lift_comm _ 3 (k0 + 1) 0 0 (Nat.le_refl 0),
          lift_lift_comm _ 3 (k0 + 1) 0 1 (Nat.zero_le 1),
          lift_lift_comm _ 3 (k0 + 1) 1 1 (Nat.le_refl 1)] using h
    exact .congElimWf hl hSh1' hAr1' hu hmEq' hstEq'
      (.conv (.elimWf (.conv hu2 (.ofSort hWf12')) hm2' hst2') (.symm (substCongTy hClosed (.ofSort hmEq') hu)))
  let stHom := (evalHom st1).comp
    (extRawHom.comp ((extRawHom.comp ((extRawHom.comp (ContHom.fst.comp ContHom.fst)).pair
      (ContHom.snd.comp ContHom.fst))).pair ContHom.snd))
  change RelTmInf env Δ (subst m1' (substs s1 γ1)) (.elimWf m1' st1' (substs s1 γ1)) (.elimWf m2' st2' (substs s2 γ2))
    (Dom.sup (fun k => (elimWfHom_k stHom k).fn ((deltaInf env, ρ), eval env ρ s1)))
  refine relTmInf_sup _ (fun k => elimWfHom_k_mono stHom k ((deltaInf env, ρ), eval env ρ s1)) (fun k => ?_)
  suffices hgen : ∀ k {k' ctx'} (hExt : ExtCtx Δ k' ctx') (hwf' : CtxWF env ctx') {u1 u2 : Expr} {vu : D},
      DefEq env ctx' (.wf l (lift sh1 k' 0) (lift ar1 k' 1)) u1 u2 →
      pD (eval env ρ (.wf l shape arity)) vu = vu →
      RelTmInf env ctx' (.wf l (lift sh1 k' 0) (lift ar1 k' 1)) u1 u2 vu →
      RelTmInf env ctx' (subst (lift m1' k' 1) u1)
        (.elimWf (lift m1' k' 1) (lift st1' k' 3) u1) (.elimWf (lift m2' k' 1) (lift st2' k' 3) u2)
        ((elimWfHom_k stHom k).fn ((deltaInf env, ρ), vu)) by
    have h := hgen k .zero hwfΔ (by simpa [lift_zero] using hsEq) hps (by simpa [lift_zero] using hRs)
    simpa [lift_zero] using h
  intro k; induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _; exact relTmInf_bot _ _ _ _ _
  | succ k ih =>
    intro k' ctx' hExt hwf' u1 u2 vu huEq hpu hRu
    simp only [elimWfHom_k, elimWfStep]
    cases hvu : unfoldD vu with
    | tri t _ va vcs =>
      cases t with
      | supf =>
        have hWf_ev : eval env ρ (.wf l shape arity) =
            wfD l (eval env ρ shape) (((evalHom arity).comp (extEnvHom (evalHom shape))).curryLeft (deltaInf env, ρ)) := rfl
        have hpSupf : vu = supfD va vcs ∧
            pD (eval env ρ shape) va = va ∧
            pD (vecD l (eval env ρ (.wf l shape arity)) (eval env (consEnv va ρ) arity)) vcs = vcs := by
          have huw := hpu
          rw [hWf_ev, pD_eq_pDStep] at huw
          simp only [pDStep, wfD, unfold_fold, hvu] at huw
          have ha_eq : pD (eval env ρ shape) va = va := by
            have h1 := congrArg (fun d => match unfoldD d with | .tri .supf _ x _ => x | _ => botD) huw
            simp only [hvu, supfD, unfold_fold] at h1; exact h1
          have hcs_eq : pD (vecD l (eval env ρ (.wf l shape arity)) (eval env (consEnv va ρ) arity)) vcs = vcs := by
            have h1 := congrArg (fun d => match unfoldD d with | .tri .supf _ _ c => c | _ => botD) huw
            simp only [hvu, supfD, unfold_fold] at h1
            change pD (vecD l (eval env ρ (.wf l shape arity)) (eval env (consEnv (pD (eval env ρ shape) (pD (eval env ρ shape) va)) ρ) arity)) vcs = vcs at h1
            rw [ha_eq, ha_eq] at h1; exact h1
          refine ⟨?_, ha_eq, hcs_eq⟩
          rw [← huw]; unfold supfD; apply congrArg foldD
          have h1 := congrArg (fun d => match unfoldD d with | .tri .supf _ _ c => c | _ => botD) huw
          simp only [hvu, supfD, unfold_fold] at h1
          exact (congrArg (RawF.tri .supf botD · _) ha_eq).trans (congrArg (RawF.tri .supf botD va) h1)
        obtain ⟨hvu_supf, hpva, hpvcs⟩ := hpSupf
        rw [hvu_supf] at hRu
        let wf1 := Expr.wf l (lift sh1 k' 0) (lift ar1 k' 1)
        let wf2 := Expr.wf l (lift sh2 k' 0) (lift ar2 k' 1)
        have hWf12' : DefEq env ctx' (.sort l) wf1 wf2 := by
          have h := liftCong_ext hClosed hExt hwf' hWfEq
          have hl1 : lift (.wf l sh1 ar1) k' 0 = wf1 := by cases k' with | zero => simp [lift_zero, wf1] | succ _ => simp [lift, wf1]
          have hl2 : lift (.wf l sh2 ar2) k' 0 = wf2 := by cases k' with | zero => simp [lift_zero, wf2] | succ _ => simp [lift, wf2]
          rw [hl1, hl2] at h; simpa [lift] using h
        have hredWf : TypedReducesTy env ctx' (lift wf1 0 0) wf1 := by
          rw [lift_zero]; exact ⟨.refl _, (DefEqTy.ofSort hWf12').isType_left⟩
        obtain ⟨s1', ar1', x1, cs1, s2', ar2', x2, cs2, hr1, hr2, hxEq, hcsEq, hs1'_eq, har1'_eq, hs2'_eq, har2'_eq, hrn1', hrn2', hRx, hRcs⟩ :=
          relTmInf_supf_iff.mp hRu .zero hwf' _ _ _ hredWf
        simp only [lift_zero] at hr1 hr2
        have ⟨hx1, hx2⟩ := defEq_reg hClosed hxEq
        have ⟨hcs1, hcs2⟩ := defEq_reg hClosed hcsEq
        have hSh1' : HasType env ctx' (lift sh1 k' 0) (.sort l) := by simpa [lift] using weaken_ext hClosed hExt hwf' hSh1
        have hSh2' : HasType env ctx' (lift sh2 k' 0) (.sort l) := by simpa [lift] using weaken_ext hClosed hExt hwf' hSh2
        have hShEq' : DefEq env ctx' (.sort l) (lift sh1 k' 0) (lift sh2 k' 0) := by simpa [lift] using liftCong_ext hClosed hExt hwf' hShEq
        have hAr1' : HasType env (ctx'.push (lift sh1 k' 0)) (lift ar1 k' 1) .nat := by
          simpa [lift] using weaken_ext_under1 hClosed hExt hwf' hAr1
        have hAr2' : HasType env (ctx'.push (lift sh2 k' 0)) (lift ar2 k' 1) .nat := by
          simpa [lift] using weaken_ext_under1 hClosed hExt hwf' hAr2
        have hArEq' : DefEq env (ctx'.push (lift sh1 k' 0)) .nat (lift ar1 k' 1) (lift ar2 k' 1) := by
          simpa [lift] using liftCong_ext_under1 hClosed hExt hwf' hArEq
        have hm1' : HasType env (ctx'.push wf1) (lift m1' k' 1) (.sort lm) := by
          have h := weaken_ext_under1 hClosed hExt hwf' hm1
          have hl1 : lift (.wf l sh1 ar1) k' 0 = wf1 := by cases k' with | zero => simp [lift_zero, wf1] | succ _ => simp [lift, wf1]
          rw [hl1] at h; simpa [lift] using h
        have hm2' : HasType env (ctx'.push wf2) (lift m2' k' 1) (.sort lm) := by
          have h := weaken_ext_under1 hClosed hExt hwf' hm2
          have hl2 : lift (.wf l sh2 ar2) k' 0 = wf2 := by cases k' with | zero => simp [lift_zero, wf2] | succ _ => simp [lift, wf2]
          rw [hl2] at h; simpa [lift] using h
        have hmEq' : DefEq env (ctx'.push wf1) (.sort lm) (lift m1' k' 1) (lift m2' k' 1) := by
          have h := liftCong_ext_under1 hClosed hExt hwf' hmEq
          have hl1 : lift (.wf l sh1 ar1) k' 0 = wf1 := by cases k' with | zero => simp [lift_zero, wf1] | succ _ => simp [lift, wf1]
          rw [hl1] at h; simpa [lift] using h
        have hst1' : HasType env
            (((ctx'.push (lift sh1 k' 0)).push (mkVec l (lift wf1 1 0) (lift ar1 k' 1))).push
              (.pi (mkFin (lift (lift ar1 k' 1) 1 0))
                (subst (lift (lift m1' k' 1) 3 1) (mkNth l (lift wf1 3 0) (lift (lift ar1 k' 1) 2 0) (.var 1) (.var 0)))))
            (lift st1' k' 3)
            (subst (lift (lift m1' k' 1) 3 1) (.supf l (lift (lift sh1 k' 0) 3 0) (lift (lift ar1 k' 1) 3 1) (.var 2) (.var 1))) := by
          have h := weaken_ext_under3 hClosed hExt hwf' hst1
          cases k' with
          | zero => simpa [lift_zero, wf1] using h
          | succ k0 =>
            simpa [lift, wf1, lift_subst, lift_mkVec, lift_mkFin, lift_mkNth,
              lift_lift_comm _ 1 (k0 + 1) 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 1 (k0 + 1) 1 1 (Nat.le_refl 1),
              lift_lift_comm _ 1 (k0 + 1) 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 2 (k0 + 1) 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 3 (k0 + 1) 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 3 (k0 + 1) 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 3 (k0 + 1) 1 1 (Nat.le_refl 1)] using h
        have hst2' : HasType env
            (((ctx'.push (lift sh2 k' 0)).push (mkVec l (lift wf2 1 0) (lift ar2 k' 1))).push
              (.pi (mkFin (lift (lift ar2 k' 1) 1 0))
                (subst (lift (lift m2' k' 1) 3 1) (mkNth l (lift wf2 3 0) (lift (lift ar2 k' 1) 2 0) (.var 1) (.var 0)))))
            (lift st2' k' 3)
            (subst (lift (lift m2' k' 1) 3 1) (.supf l (lift (lift sh2 k' 0) 3 0) (lift (lift ar2 k' 1) 3 1) (.var 2) (.var 1))) := by
          have h := weaken_ext_under3 hClosed hExt hwf' hst2
          cases k' with
          | zero => simpa [lift_zero, wf2] using h
          | succ k0 =>
            simpa [lift, wf2, lift_subst, lift_mkVec, lift_mkFin, lift_mkNth,
              lift_lift_comm _ 1 (k0 + 1) 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 1 (k0 + 1) 1 1 (Nat.le_refl 1),
              lift_lift_comm _ 1 (k0 + 1) 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 2 (k0 + 1) 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 3 (k0 + 1) 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 3 (k0 + 1) 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 3 (k0 + 1) 1 1 (Nat.le_refl 1)] using h
        -- Extract `RelTmInf` of `nA1, nA2` from `hRWf`
        obtain ⟨s1x, ar1x, s2x, ar2x, _, hrwf1, hrwf2, _, _, _, hRar_wf⟩ := relTyInf_wf_iff.mp hRWf
        have hdw1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hrwf1.1 (.refl _)
        have hdw2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hrwf2.1 (.refl _)
        injection hdw1 with _ hs1x har1x; injection hdw2 with _ hs2x har2x
        subst hs1x; subst har1x; subst hs2x; subst har2x
        let wf1' := Expr.wf l s1' ar1'
        let wf2' := Expr.wf l s2' ar2'
        let nA1 := subst (lift ar1 k' 1) x1
        let nA2 := subst (lift ar2 k' 1) x2
        let nA1' := subst ar1' x1
        let nA2' := subst ar2' x2
        let child1 := mkNth l (lift wf1 1 0) (lift nA1 1 0) (lift cs1 1 0) (.var 0)
        let child2 := mkNth l (lift wf2 1 0) (lift nA2 1 0) (lift cs2 1 0) (.var 0)
        let child1' := mkNth l (lift wf1' 1 0) (lift nA1' 1 0) (lift cs1 1 0) (.var 0)
        let child2' := mkNth l (lift wf2' 1 0) (lift nA2' 1 0) (lift cs2 1 0) (.var 0)
        let ih1 := Expr.lam (mkFin nA1') (.elimWf (lift (lift m1' k' 1) 1 1) (lift (lift st1' k' 3) 1 3) child1')
        let ih2 := Expr.lam (mkFin nA2') (.elimWf (lift (lift m2' k' 1) 1 1) (lift (lift st2' k' 3) 1 3) child2')
        let ih1_std := Expr.lam (mkFin nA1) (.elimWf (lift (lift m1' k' 1) 1 1) (lift (lift st1' k' 3) 1 3) child1)
        let ih2_std := Expr.lam (mkFin nA2) (.elimWf (lift (lift m2' k' 1) 1 1) (lift (lift st2' k' 3) 1 3) child2)
        let ihF : ContHom Dom Dom :=
          (elimWfHom_k stHom k).comp ((ContHom.const Dom (deltaInf env, ρ)).pair (nthNoLenHom.curryLeft vcs))
        -- Basic equalities among `wf1, wf2, wf1', wf2'` and `nA1, nA2, nA1', nA2'`
        have hnA12 : DefEq env ctx' .nat nA1 nA2 := by
          simpa [nA1, nA2, subst, substAt] using substCong hClosed hArEq' (.ofSort (.refl (.nat (.cons hwf' hSh1')))) hxEq
        have ⟨hnA1_ty, hnA2_ty⟩ := defEq_reg hClosed hnA12
        have hRnA12 : RelTmInf env ctx' .nat nA1 nA2 (eval env (consEnv va ρ) arity) := by
          have h := hRar_wf hExt hwf' x1 x2 va hxEq hRx
          change RelTmInf env ctx' .nat nA1 nA2 (eval env (consEnv (pD (eval env ρ shape) va) ρ) arity) at h
          rwa [hpva] at h
        have hwf1'_eq : DefEq env ctx' (.sort l) wf1' wf1 :=
          .congWf hl hs1'_eq (ctxConv_defEq hClosed (.push (.refl ctx') (defEq_reg hClosed hs1'_eq).1 hs1'_eq) har1'_eq) hAr1'
        have hwf2'_eq : DefEq env ctx' (.sort l) wf2' wf2 := by
          have hs2'_s2 : DefEq env ctx' (.sort l) s2' (lift sh2 k' 0) := .trans hs2'_eq hShEq'
          have har2'_s1 : DefEq env (ctx'.push (lift sh1 k' 0)) .nat ar2' (lift ar2 k' 1) := .trans har2'_eq hArEq'
          exact .congWf hl hs2'_s2 (ctxConv_defEq hClosed (.push (.refl ctx') (defEq_reg hClosed hs2'_eq).1 hs2'_eq) har2'_s1) hAr2'
        have hnA1'_eq : DefEq env ctx' .nat nA1' nA1 := by
          simpa [nA1', nA1, subst, substAt] using subst_defEq hClosed har1'_eq hx1
        have hnA2'_eq : DefEq env ctx' .nat nA2' nA2 := by
          have har2'_s1 : DefEq env (ctx'.push (lift sh1 k' 0)) .nat ar2' (lift ar2 k' 1) := .trans har2'_eq hArEq'
          simpa [nA2', nA2, subst, substAt] using subst_defEq hClosed har2'_s1 hx2
        have hRnA2'_2 : RelTmInf env ctx' .nat nA2' nA2 (vecLenD vcs) := by
          have hRx22 : RelTmInf env ctx' (lift sh1 k' 0) x2 x2 va :=
            relTmInf_right_refl hClosed hpSh hpva (relTyInf_weaken hClosed hExt hwf' (relTyInf_left_refl hClosed hpSh hRSh)) hxEq hRx
          have hRn_x2 : RelTmInf env ctx' .nat (subst (lift ar1 k' 1) x2) nA2 (eval env (consEnv va ρ) arity) := by
            have h := hRar_wf hExt hwf' x2 x2 va (.refl hx2) hRx22
            change RelTmInf env ctx' .nat (subst (lift ar1 k' 1) x2) nA2 (eval env (consEnv (pD (eval env ρ shape) va) ρ) arity) at h
            rwa [hpva] at h
          have hlen_le : Dom.le (vecLenD vcs) (eval env (consEnv va ρ) arity) := by
            rw [← hpvcs]; exact vecLenD_pD_vecD_le l (eval env ρ (.wf l shape arity)) (eval env (consEnv va ρ) arity) vcs
          exact relTmInf_trans_vecLenD hrn2' (relTmInf_mono hlen_le hRn_x2)
        have hfin12 : DefEq env ctx' (.sort 0) (mkFin nA1) (mkFin nA2) := defEq_mkFin_uncond hClosed hnA12
        have hfin1'_eq : DefEq env ctx' (.sort 0) (mkFin nA1') (mkFin nA1) := defEq_mkFin_uncond hClosed hnA1'_eq
        have hfin2'_eq : DefEq env ctx' (.sort 0) (mkFin nA2') (mkFin nA2) := defEq_mkFin_uncond hClosed hnA2'_eq
        have hvec12 : DefEq env ctx' (.sort l) (mkVec l wf1 nA1) (mkVec l wf2 nA2) :=
          defEq_mkVec_uncond hClosed hl hWf12' hnA12
        have hwfF1 : CtxWF env (ctx'.push (mkFin nA1)) := .cons hwf' (hasType_mkFin hnA1_ty)
        have hwfF2 : CtxWF env (ctx'.push (mkFin nA2)) := .cons hwf' (hasType_mkFin hnA2_ty)
        have hwfF1' : CtxWF env (ctx'.push (mkFin nA1')) := .cons hwf' (hasType_mkFin (defEq_reg hClosed hnA1'_eq).1)
        have hwfF2' : CtxWF env (ctx'.push (mkFin nA2')) := .cons hwf' (hasType_mkFin (defEq_reg hClosed hnA2'_eq).1)
        -- Type `child1`, `child2`, `child1'`, `child2'` and their equalities
        have hchild_mk : ∀ {ctx0 : Ctx} {wA wB nA nB cA cB : Expr},
            CtxWF env (ctx0.push (mkFin nA)) →
            DefEq env ctx0 (.sort l) wA wB →
            DefEq env ctx0 .nat nA nB →
            DefEq env ctx0 (mkVec l wA nA) cA cB →
            DefEq env (ctx0.push (mkFin nA)) (lift wA 1 0)
              (mkNth l (lift wA 1 0) (lift nA 1 0) (lift cA 1 0) (.var 0))
              (mkNth l (lift wB 1 0) (lift nB 1 0) (lift cB 1 0) (.var 0)) := by
          intro ctx0 wA wB nA nB cA cB hwfF hw hn hc
          have hw1 : DefEq env (ctx0.push (mkFin nA)) (.sort l) (lift wA 1 0) (lift wB 1 0) := by
            simpa [lift] using liftCong_ext hClosed (.push _ .zero) hwfF hw
          have hn1 : DefEq env (ctx0.push (mkFin nA)) .nat (lift nA 1 0) (lift nB 1 0) := by
            simpa [lift] using liftCong_ext hClosed (.push _ .zero) hwfF hn
          have hc1 : DefEq env (ctx0.push (mkFin nA)) (mkVec l (lift wA 1 0) (lift nA 1 0)) (lift cA 1 0) (lift cB 1 0) := by
            have h := liftCong_ext hClosed (.push _ .zero) hwfF hc; rwa [lift_mkVec] at h
          have hv0 : HasType env (ctx0.push (mkFin nA)) (.var 0) (mkFin (lift nA 1 0)) :=
            .var hwfF (by rw [ctx_lookup_push_zero, lift_mkFin])
          exact defEq_mkNth_uncond hClosed hl hw1 hn1 hc1 (.refl hv0)
        have hchild12 : DefEq env (ctx'.push (mkFin nA1)) (lift wf1 1 0) child1 child2 :=
          hchild_mk hwfF1 hWf12' hnA12 hcsEq
        have hchild1'_eq : DefEq env (ctx'.push (mkFin nA1)) (lift wf1 1 0) child1' child1 := by
          have h := hchild_mk hwfF1' hwf1'_eq hnA1'_eq
            (.refl (.conv hcs1 (.symm (.ofSort (defEq_mkVec_uncond hClosed hl hwf1'_eq hnA1'_eq)))))
          have h' := ctxConv_defEq hClosed (.push (.refl ctx') (hasType_mkFin hnA1_ty) (.symm hfin1'_eq)) h
          exact .conv h' (.ofSort (by simpa [lift] using liftCong_ext hClosed (.push _ .zero) hwfF1 hwf1'_eq))
        have hchild2'_eq : DefEq env (ctx'.push (mkFin nA2)) (lift wf2 1 0) child2' child2 := by
          have hcs2_ty : HasType env ctx' cs2 (mkVec l wf2 nA2) := .conv hcs2 (.ofSort hvec12)
          have h := hchild_mk hwfF2' hwf2'_eq hnA2'_eq
            (.refl (.conv hcs2_ty (.symm (.ofSort (defEq_mkVec_uncond hClosed hl hwf2'_eq hnA2'_eq)))))
          have h' := ctxConv_defEq hClosed (.push (.refl ctx') (hasType_mkFin hnA2_ty) (.symm hfin2'_eq)) h
          exact .conv h' (.ofSort (by simpa [lift] using liftCong_ext hClosed (.push _ .zero) hwfF2 hwf2'_eq))
        have hchild1_ty := (defEq_reg hClosed hchild12).1
        have hchild2_ty : HasType env (ctx'.push (mkFin nA2)) child2 (lift wf2 1 0) :=
          (defEq_reg hClosed hchild2'_eq).2
        -- Build `hihBody1`, `hihBody2`, `hih1_std_eq`, `hih2_std_eq`, `hihEq`
        have hihBody1 : HasType env (ctx'.push (mkFin nA1))
            (.elimWf (lift (lift m1' k' 1) 1 1) (lift (lift st1' k' 3) 1 3) child1)
            (subst (lift (lift m1' k' 1) 1 1) child1) := by
          have hm1_1 : HasType env ((ctx'.push (mkFin nA1)).push (lift wf1 1 0)) (lift (lift m1' k' 1) 1 1) (.sort lm) := by
            simpa [lift] using weaken_ext_under1 hClosed (.push _ .zero) hwfF1 hm1'
          have hst1_1 := weaken_ext_under3 hClosed (.push _ .zero) hwfF1 hst1'
          have hst1_1' : HasType env
              ((((ctx'.push (mkFin nA1)).push (lift (lift sh1 k' 0) 1 0)).push
                (mkVec l (lift (lift wf1 1 0) 1 0) (lift (lift ar1 k' 1) 1 1))).push
                (.pi (mkFin (lift (lift (lift ar1 k' 1) 1 1) 1 0))
                  (subst (lift (lift (lift m1' k' 1) 1 1) 3 1)
                    (mkNth l (lift (lift wf1 1 0) 3 0) (lift (lift (lift ar1 k' 1) 1 1) 2 0) (.var 1) (.var 0)))))
              (lift (lift st1' k' 3) 1 3)
              (subst (lift (lift (lift m1' k' 1) 1 1) 3 1)
                (.supf l (lift (lift (lift sh1 k' 0) 1 0) 3 0) (lift (lift (lift ar1 k' 1) 1 1) 3 1) (.var 2) (.var 1))) := by
            simpa [lift, wf1, lift_subst, lift_mkVec, lift_mkFin, lift_mkNth,
              lift_lift_comm _ 1 1 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 1 1 1 1 (Nat.le_refl 1),
              lift_lift_comm _ 1 1 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 2 1 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 3 1 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 3 1 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 3 1 1 1 (Nat.le_refl 1)] using hst1_1
          exact .elimWf hchild1_ty hm1_1 hst1_1'
        have hihBody2 : HasType env (ctx'.push (mkFin nA2))
            (.elimWf (lift (lift m2' k' 1) 1 1) (lift (lift st2' k' 3) 1 3) child2)
            (subst (lift (lift m2' k' 1) 1 1) child2) := by
          have hm2_1 : HasType env ((ctx'.push (mkFin nA2)).push (lift wf2 1 0)) (lift (lift m2' k' 1) 1 1) (.sort lm) := by
            simpa [lift] using weaken_ext_under1 hClosed (.push _ .zero) hwfF2 hm2'
          have hst2_1 := weaken_ext_under3 hClosed (.push _ .zero) hwfF2 hst2'
          have hst2_1' : HasType env
              ((((ctx'.push (mkFin nA2)).push (lift (lift sh2 k' 0) 1 0)).push
                (mkVec l (lift (lift wf2 1 0) 1 0) (lift (lift ar2 k' 1) 1 1))).push
                (.pi (mkFin (lift (lift (lift ar2 k' 1) 1 1) 1 0))
                  (subst (lift (lift (lift m2' k' 1) 1 1) 3 1)
                    (mkNth l (lift (lift wf2 1 0) 3 0) (lift (lift (lift ar2 k' 1) 1 1) 2 0) (.var 1) (.var 0)))))
              (lift (lift st2' k' 3) 1 3)
              (subst (lift (lift (lift m2' k' 1) 1 1) 3 1)
                (.supf l (lift (lift (lift sh2 k' 0) 1 0) 3 0) (lift (lift (lift ar2 k' 1) 1 1) 3 1) (.var 2) (.var 1))) := by
            simpa [lift, wf2, lift_subst, lift_mkVec, lift_mkFin, lift_mkNth,
              lift_lift_comm _ 1 1 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 1 1 1 1 (Nat.le_refl 1),
              lift_lift_comm _ 1 1 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 2 1 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 3 1 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 3 1 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 3 1 1 1 (Nat.le_refl 1)] using hst2_1
          exact .elimWf hchild2_ty hm2_1 hst2_1'
        have hihBody1' : HasType env (ctx'.push (mkFin nA1'))
            (.elimWf (lift (lift m1' k' 1) 1 1) (lift (lift st1' k' 3) 1 3) child1')
            (subst (lift (lift m1' k' 1) 1 1) child1) := by
          have hm1_1 : HasType env ((ctx'.push (mkFin nA1)).push (lift wf1 1 0)) (lift (lift m1' k' 1) 1 1) (.sort lm) := by
            simpa [lift] using weaken_ext_under1 hClosed (.push _ .zero) hwfF1 hm1'
          have hch1'_t := (defEq_reg hClosed hchild1'_eq).1
          have hst1_1 := weaken_ext_under3 hClosed (.push _ .zero) hwfF1 hst1'
          have hst1_1' : HasType env
              ((((ctx'.push (mkFin nA1)).push (lift (lift sh1 k' 0) 1 0)).push
                (mkVec l (lift (lift wf1 1 0) 1 0) (lift (lift ar1 k' 1) 1 1))).push
                (.pi (mkFin (lift (lift (lift ar1 k' 1) 1 1) 1 0))
                  (subst (lift (lift (lift m1' k' 1) 1 1) 3 1)
                    (mkNth l (lift (lift wf1 1 0) 3 0) (lift (lift (lift ar1 k' 1) 1 1) 2 0) (.var 1) (.var 0)))))
              (lift (lift st1' k' 3) 1 3)
              (subst (lift (lift (lift m1' k' 1) 1 1) 3 1)
                (.supf l (lift (lift (lift sh1 k' 0) 1 0) 3 0) (lift (lift (lift ar1 k' 1) 1 1) 3 1) (.var 2) (.var 1))) := by
            simpa [lift, wf1, lift_subst, lift_mkVec, lift_mkFin, lift_mkNth,
              lift_lift_comm _ 1 1 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 1 1 1 1 (Nat.le_refl 1),
              lift_lift_comm _ 1 1 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 2 1 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 3 1 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 3 1 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 3 1 1 1 (Nat.le_refl 1)] using hst1_1
          have helim : HasType env (ctx'.push (mkFin nA1))
              (.elimWf (lift (lift m1' k' 1) 1 1) (lift (lift st1' k' 3) 1 3) child1')
              (subst (lift (lift m1' k' 1) 1 1) child1) :=
            .conv (.elimWf hch1'_t hm1_1 hst1_1') (substValCongTy hClosed hm1_1.isType hchild1'_eq)
          exact ctxConv_hasType hClosed (.push (.refl ctx') (hasType_mkFin (defEq_reg hClosed hnA1'_eq).1) hfin1'_eq) helim
        have hihBody2' : HasType env (ctx'.push (mkFin nA2'))
            (.elimWf (lift (lift m2' k' 1) 1 1) (lift (lift st2' k' 3) 1 3) child2')
            (subst (lift (lift m2' k' 1) 1 1) child2) := by
          have hm2_1 : HasType env ((ctx'.push (mkFin nA2)).push (lift wf2 1 0)) (lift (lift m2' k' 1) 1 1) (.sort lm) := by
            simpa [lift] using weaken_ext_under1 hClosed (.push _ .zero) hwfF2 hm2'
          have hch2'_t := (defEq_reg hClosed hchild2'_eq).1
          have hst2_1 := weaken_ext_under3 hClosed (.push _ .zero) hwfF2 hst2'
          have hst2_1' : HasType env
              ((((ctx'.push (mkFin nA2)).push (lift (lift sh2 k' 0) 1 0)).push
                (mkVec l (lift (lift wf2 1 0) 1 0) (lift (lift ar2 k' 1) 1 1))).push
                (.pi (mkFin (lift (lift (lift ar2 k' 1) 1 1) 1 0))
                  (subst (lift (lift (lift m2' k' 1) 1 1) 3 1)
                    (mkNth l (lift (lift wf2 1 0) 3 0) (lift (lift (lift ar2 k' 1) 1 1) 2 0) (.var 1) (.var 0)))))
              (lift (lift st2' k' 3) 1 3)
              (subst (lift (lift (lift m2' k' 1) 1 1) 3 1)
                (.supf l (lift (lift (lift sh2 k' 0) 1 0) 3 0) (lift (lift (lift ar2 k' 1) 1 1) 3 1) (.var 2) (.var 1))) := by
            simpa [lift, wf2, lift_subst, lift_mkVec, lift_mkFin, lift_mkNth,
              lift_lift_comm _ 1 1 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 1 1 1 1 (Nat.le_refl 1),
              lift_lift_comm _ 1 1 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 2 1 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 3 1 0 0 (Nat.le_refl 0),
              lift_lift_comm _ 3 1 0 1 (Nat.zero_le 1),
              lift_lift_comm _ 3 1 1 1 (Nat.le_refl 1)] using hst2_1
          have helim : HasType env (ctx'.push (mkFin nA2))
              (.elimWf (lift (lift m2' k' 1) 1 1) (lift (lift st2' k' 3) 1 3) child2')
              (subst (lift (lift m2' k' 1) 1 1) child2) :=
            .conv (.elimWf hch2'_t hm2_1 hst2_1') (substValCongTy hClosed hm2_1.isType hchild2'_eq)
          exact ctxConv_hasType hClosed (.push (.refl ctx') (hasType_mkFin (defEq_reg hClosed hnA2'_eq).1) hfin2'_eq) helim
        have hihTy12 : DefEq env ctx' (.sort (max 0 lm))
            (.pi (mkFin nA1) (subst (lift (lift m1' k' 1) 1 1) child1))
            (.pi (mkFin nA2) (subst (lift (lift m2' k' 1) 1 1) child2)) := by
          have hm1_d : DefEq env ((ctx'.push (mkFin nA1)).push (lift wf1 1 0)) (.sort lm)
              (lift (lift m1' k' 1) 1 1) (lift (lift m2' k' 1) 1 1) := by
            simpa [lift] using liftCong_ext_under1 hClosed (.push _ .zero) hwfF1 hmEq'
          have hcod12 : DefEq env (ctx'.push (mkFin nA1)) (.sort lm)
              (subst (lift (lift m1' k' 1) 1 1) child1) (subst (lift (lift m2' k' 1) 1 1) child2) := by
            simpa [subst, substAt] using substCong hClosed hm1_d (isType_sort (hasType_ctxWF (defEq_reg hClosed hm1_d).1) lm) hchild12
          have hcod2 : HasType env (ctx'.push (mkFin nA2)) (subst (lift (lift m2' k' 1) 1 1) child2) (.sort lm) := by
            have hm2_d : HasType env ((ctx'.push (mkFin nA2)).push (lift wf2 1 0)) (lift (lift m2' k' 1) 1 1) (.sort lm) := by
              simpa [lift] using weaken_ext_under1 hClosed (.push _ .zero) hwfF2 hm2'
            simpa [subst, substAt] using subst_hasType hClosed hm2_d hchild2_ty
          exact .congPi hfin12 hcod12 hcod2
        have hih1_ty : HasType env ctx' ih1 (.pi (mkFin nA1) (subst (lift (lift m1' k' 1) 1 1) child1)) := by
          have hcod1 : HasType env (ctx'.push (mkFin nA1)) (subst (lift (lift m1' k' 1) 1 1) child1) (.sort lm) := by
            have hm1_d : HasType env ((ctx'.push (mkFin nA1)).push (lift wf1 1 0)) (lift (lift m1' k' 1) 1 1) (.sort lm) := by
              simpa [lift] using weaken_ext_under1 hClosed (.push _ .zero) hwfF1 hm1'
            simpa [subst, substAt] using subst_hasType hClosed hm1_d hchild1_ty
          have hcod1' : HasType env (ctx'.push (mkFin nA1')) (subst (lift (lift m1' k' 1) 1 1) child1) (.sort lm) :=
            ctxConv_hasType hClosed (.push (.refl ctx') (hasType_mkFin (defEq_reg hClosed hnA1'_eq).1) hfin1'_eq) hcod1
          exact .conv (.lam (hasType_mkFin (defEq_reg hClosed hnA1'_eq).1) hihBody1')
            (.ofSort (.congPi hfin1'_eq (.refl hcod1') hcod1))
        have hih2_ty_2 : HasType env ctx' ih2 (.pi (mkFin nA2) (subst (lift (lift m2' k' 1) 1 1) child2)) := by
          have hcod2 : HasType env (ctx'.push (mkFin nA2)) (subst (lift (lift m2' k' 1) 1 1) child2) (.sort lm) := by
            have hm2_d : HasType env ((ctx'.push (mkFin nA2)).push (lift wf2 1 0)) (lift (lift m2' k' 1) 1 1) (.sort lm) := by
              simpa [lift] using weaken_ext_under1 hClosed (.push _ .zero) hwfF2 hm2'
            simpa [subst, substAt] using subst_hasType hClosed hm2_d hchild2_ty
          have hcod2' : HasType env (ctx'.push (mkFin nA2')) (subst (lift (lift m2' k' 1) 1 1) child2) (.sort lm) :=
            ctxConv_hasType hClosed (.push (.refl ctx') (hasType_mkFin (defEq_reg hClosed hnA2'_eq).1) hfin2'_eq) hcod2
          exact .conv (.lam (hasType_mkFin (defEq_reg hClosed hnA2'_eq).1) hihBody2')
            (.ofSort (.congPi hfin2'_eq (.refl hcod2') hcod2))
        have hih1_std_eq : DefEq env ctx' (.pi (mkFin nA1) (subst (lift (lift m1' k' 1) 1 1) child1)) ih1_std ih1 := by
          apply DefEq.piEta (hasType_mkFin hnA1_ty) (.lam (hasType_mkFin hnA1_ty) hihBody1) hih1_ty
          have hv0 : HasType env (ctx'.push (mkFin nA1)) (.var 0) (lift (mkFin nA1) 1 0) :=
            .var hwfF1 (by rw [ctx_lookup_push_zero])
          have hb1 : DefEq env (ctx'.push (mkFin nA1)) (subst (lift (lift m1' k' 1) 1 1) child1)
              (.app (lift ih1_std 1 0) (.var 0))
              (.elimWf (lift (lift m1' k' 1) 1 1) (lift (lift st1' k' 3) 1 3) child1) := by
            have h := DefEq.betaApp (by simpa [lift] using weaken_ext hClosed (.push _ .zero) hwfF1 (hasType_mkFin hnA1_ty))
              (weaken_ext_under1 hClosed (.push _ .zero) hwfF1 hihBody1) hv0
            rwa [substAt_lift_var0, substAt_lift_var0] at h
          have hb2 : DefEq env (ctx'.push (mkFin nA1)) (subst (lift (lift m1' k' 1) 1 1) child1)
              (.app (lift ih1 1 0) (.var 0))
              (.elimWf (lift (lift m1' k' 1) 1 1) (lift (lift st1' k' 3) 1 3) child1') := by
            have hfin1'_1 : DefEq env (ctx'.push (mkFin nA1)) (.sort 0) (lift (mkFin nA1') 1 0) (lift (mkFin nA1) 1 0) := by
              simpa [lift] using liftCong_ext hClosed (.push _ .zero) hwfF1 hfin1'_eq
            have h := DefEq.betaApp (defEq_reg hClosed hfin1'_1).1
              (weaken_ext_under1 hClosed (.push _ .zero) hwfF1 hihBody1') (.conv hv0 (.symm (.ofSort hfin1'_1)))
            rwa [substAt_lift_var0, substAt_lift_var0] at h
          have heq_body : DefEq env (ctx'.push (mkFin nA1)) (subst (lift (lift m1' k' 1) 1 1) child1)
              (.elimWf (lift (lift m1' k' 1) 1 1) (lift (lift st1' k' 3) 1 3) child1)
              (.elimWf (lift (lift m1' k' 1) 1 1) (lift (lift st1' k' 3) 1 3) child1') := by
            have hSh1_1 : HasType env (ctx'.push (mkFin nA1)) (lift (lift sh1 k' 0) 1 0) (.sort l) := by
              simpa [lift] using weaken_ext hClosed (.push _ .zero) hwfF1 hSh1'
            have hAr1_1 : HasType env ((ctx'.push (mkFin nA1)).push (lift (lift sh1 k' 0) 1 0)) (lift (lift ar1 k' 1) 1 1) .nat := by
              simpa [lift] using weaken_ext_under1 hClosed (.push _ .zero) hwfF1 hAr1'
            have hm1_1 : HasType env ((ctx'.push (mkFin nA1)).push (lift wf1 1 0)) (lift (lift m1' k' 1) 1 1) (.sort lm) := by
              simpa [lift] using weaken_ext_under1 hClosed (.push _ .zero) hwfF1 hm1'
            have hst1_1 := weaken_ext_under3 hClosed (.push _ .zero) hwfF1 hst1'
            have hst1_1' : HasType env
                ((((ctx'.push (mkFin nA1)).push (lift (lift sh1 k' 0) 1 0)).push
                  (mkVec l (lift (lift wf1 1 0) 1 0) (lift (lift ar1 k' 1) 1 1))).push
                  (.pi (mkFin (lift (lift (lift ar1 k' 1) 1 1) 1 0))
                    (subst (lift (lift (lift m1' k' 1) 1 1) 3 1)
                      (mkNth l (lift (lift wf1 1 0) 3 0) (lift (lift (lift ar1 k' 1) 1 1) 2 0) (.var 1) (.var 0)))))
                (lift (lift st1' k' 3) 1 3)
                (subst (lift (lift (lift m1' k' 1) 1 1) 3 1)
                  (.supf l (lift (lift (lift sh1 k' 0) 1 0) 3 0) (lift (lift (lift ar1 k' 1) 1 1) 3 1) (.var 2) (.var 1))) := by
              simpa [lift, wf1, lift_subst, lift_mkVec, lift_mkFin, lift_mkNth,
                lift_lift_comm _ 1 1 0 0 (Nat.le_refl 0),
                lift_lift_comm _ 1 1 1 1 (Nat.le_refl 1),
                lift_lift_comm _ 1 1 0 1 (Nat.zero_le 1),
                lift_lift_comm _ 2 1 0 1 (Nat.zero_le 1),
                lift_lift_comm _ 3 1 0 0 (Nat.le_refl 0),
                lift_lift_comm _ 3 1 0 1 (Nat.zero_le 1),
                lift_lift_comm _ 3 1 1 1 (Nat.le_refl 1)] using hst1_1
            have hch1'_t := (defEq_reg hClosed hchild1'_eq).1
            exact .congElimWf hl hSh1_1 hAr1_1 (.symm hchild1'_eq) (.refl hm1_1) (.refl hst1_1')
              (.conv (.elimWf hch1'_t hm1_1 hst1_1') (substValCongTy hClosed hm1_1.isType hchild1'_eq))
          exact .trans hb1 (.trans heq_body (.symm hb2))
        have hih2_std_eq : DefEq env ctx' (.pi (mkFin nA2) (subst (lift (lift m2' k' 1) 1 1) child2)) ih2_std ih2 := by
          apply DefEq.piEta (hasType_mkFin hnA2_ty) (.lam (hasType_mkFin hnA2_ty) hihBody2) hih2_ty_2
          have hv0 : HasType env (ctx'.push (mkFin nA2)) (.var 0) (lift (mkFin nA2) 1 0) :=
            .var hwfF2 (by rw [ctx_lookup_push_zero])
          have hb1 : DefEq env (ctx'.push (mkFin nA2)) (subst (lift (lift m2' k' 1) 1 1) child2)
              (.app (lift ih2_std 1 0) (.var 0))
              (.elimWf (lift (lift m2' k' 1) 1 1) (lift (lift st2' k' 3) 1 3) child2) := by
            have h := DefEq.betaApp (by simpa [lift] using weaken_ext hClosed (.push _ .zero) hwfF2 (hasType_mkFin hnA2_ty))
              (weaken_ext_under1 hClosed (.push _ .zero) hwfF2 hihBody2) hv0
            rwa [substAt_lift_var0, substAt_lift_var0] at h
          have hb2 : DefEq env (ctx'.push (mkFin nA2)) (subst (lift (lift m2' k' 1) 1 1) child2)
              (.app (lift ih2 1 0) (.var 0))
              (.elimWf (lift (lift m2' k' 1) 1 1) (lift (lift st2' k' 3) 1 3) child2') := by
            have hfin2'_1 : DefEq env (ctx'.push (mkFin nA2)) (.sort 0) (lift (mkFin nA2') 1 0) (lift (mkFin nA2) 1 0) := by
              simpa [lift] using liftCong_ext hClosed (.push _ .zero) hwfF2 hfin2'_eq
            have h := DefEq.betaApp (defEq_reg hClosed hfin2'_1).1
              (weaken_ext_under1 hClosed (.push _ .zero) hwfF2 hihBody2') (.conv hv0 (.symm (.ofSort hfin2'_1)))
            rwa [substAt_lift_var0, substAt_lift_var0] at h
          have heq_body : DefEq env (ctx'.push (mkFin nA2)) (subst (lift (lift m2' k' 1) 1 1) child2)
              (.elimWf (lift (lift m2' k' 1) 1 1) (lift (lift st2' k' 3) 1 3) child2)
              (.elimWf (lift (lift m2' k' 1) 1 1) (lift (lift st2' k' 3) 1 3) child2') := by
            have hSh2_1 : HasType env (ctx'.push (mkFin nA2)) (lift (lift sh2 k' 0) 1 0) (.sort l) := by
              simpa [lift] using weaken_ext hClosed (.push _ .zero) hwfF2 hSh2'
            have hAr2_1 : HasType env ((ctx'.push (mkFin nA2)).push (lift (lift sh2 k' 0) 1 0)) (lift (lift ar2 k' 1) 1 1) .nat := by
              simpa [lift] using weaken_ext_under1 hClosed (.push _ .zero) hwfF2 hAr2'
            have hm2_1 : HasType env ((ctx'.push (mkFin nA2)).push (lift wf2 1 0)) (lift (lift m2' k' 1) 1 1) (.sort lm) := by
              simpa [lift] using weaken_ext_under1 hClosed (.push _ .zero) hwfF2 hm2'
            have hst2_1 := weaken_ext_under3 hClosed (.push _ .zero) hwfF2 hst2'
            have hst2_1' : HasType env
                ((((ctx'.push (mkFin nA2)).push (lift (lift sh2 k' 0) 1 0)).push
                  (mkVec l (lift (lift wf2 1 0) 1 0) (lift (lift ar2 k' 1) 1 1))).push
                  (.pi (mkFin (lift (lift (lift ar2 k' 1) 1 1) 1 0))
                    (subst (lift (lift (lift m2' k' 1) 1 1) 3 1)
                      (mkNth l (lift (lift wf2 1 0) 3 0) (lift (lift (lift ar2 k' 1) 1 1) 2 0) (.var 1) (.var 0)))))
                (lift (lift st2' k' 3) 1 3)
                (subst (lift (lift (lift m2' k' 1) 1 1) 3 1)
                  (.supf l (lift (lift (lift sh2 k' 0) 1 0) 3 0) (lift (lift (lift ar2 k' 1) 1 1) 3 1) (.var 2) (.var 1))) := by
              simpa [lift, wf2, lift_subst, lift_mkVec, lift_mkFin, lift_mkNth,
                lift_lift_comm _ 1 1 0 0 (Nat.le_refl 0),
                lift_lift_comm _ 1 1 1 1 (Nat.le_refl 1),
                lift_lift_comm _ 1 1 0 1 (Nat.zero_le 1),
                lift_lift_comm _ 2 1 0 1 (Nat.zero_le 1),
                lift_lift_comm _ 3 1 0 0 (Nat.le_refl 0),
                lift_lift_comm _ 3 1 0 1 (Nat.zero_le 1),
                lift_lift_comm _ 3 1 1 1 (Nat.le_refl 1)] using hst2_1
            have hch2'_t := (defEq_reg hClosed hchild2'_eq).1
            exact .congElimWf hl hSh2_1 hAr2_1 (.symm hchild2'_eq) (.refl hm2_1) (.refl hst2_1')
              (.conv (.elimWf hch2'_t hm2_1 hst2_1') (substValCongTy hClosed hm2_1.isType hchild2'_eq))
          exact .trans hb1 (.trans heq_body (.symm hb2))
        have hihEq_std : DefEq env ctx' (.pi (mkFin nA1) (subst (lift (lift m1' k' 1) 1 1) child1)) ih1_std ih2_std := by
          apply DefEq.piEta (hasType_mkFin hnA1_ty) (.lam (hasType_mkFin hnA1_ty) hihBody1)
            (.conv (.lam (hasType_mkFin hnA2_ty) hihBody2) (.symm (.ofSort hihTy12)))
          have hv0 : HasType env (ctx'.push (mkFin nA1)) (.var 0) (lift (mkFin nA1) 1 0) :=
            .var hwfF1 (by rw [ctx_lookup_push_zero])
          have hb1 : DefEq env (ctx'.push (mkFin nA1)) (subst (lift (lift m1' k' 1) 1 1) child1)
              (.app (lift ih1_std 1 0) (.var 0))
              (.elimWf (lift (lift m1' k' 1) 1 1) (lift (lift st1' k' 3) 1 3) child1) := by
            have h := DefEq.betaApp (by simpa [lift] using weaken_ext hClosed (.push _ .zero) hwfF1 (hasType_mkFin hnA1_ty))
              (weaken_ext_under1 hClosed (.push _ .zero) hwfF1 hihBody1) hv0
            rwa [substAt_lift_var0, substAt_lift_var0] at h
          have hb2 : DefEq env (ctx'.push (mkFin nA1)) (subst (lift (lift m1' k' 1) 1 1) child1)
              (.app (lift ih2_std 1 0) (.var 0))
              (.elimWf (lift (lift m2' k' 1) 1 1) (lift (lift st2' k' 3) 1 3) child2) := by
            have hfin12_1 : DefEq env (ctx'.push (mkFin nA1)) (.sort 0) (lift (mkFin nA1) 1 0) (lift (mkFin nA2) 1 0) := by
              simpa [lift] using liftCong_ext hClosed (.push _ .zero) hwfF1 hfin12
            have h := DefEq.betaApp (defEq_reg hClosed hfin12_1).2
              (weaken_ext_under1 hClosed (.push _ .zero) hwfF1 hihBody2) (.conv hv0 (.ofSort hfin12_1))
            rw [substAt_lift_var0, substAt_lift_var0] at h
            have hm1_d : DefEq env ((ctx'.push (mkFin nA1)).push (lift wf1 1 0)) (.sort lm)
                (lift (lift m1' k' 1) 1 1) (lift (lift m2' k' 1) 1 1) := by
              simpa [lift] using liftCong_ext_under1 hClosed (.push _ .zero) hwfF1 hmEq'
            exact .conv h (.symm (substCongTy hClosed (.ofSort hm1_d) hchild12))
          have hcong1 := hcong (extCtx_trans hExt (.push _ .zero)) hwfF1 (by
            have h : lift wf1 1 0 = .wf l (lift (lift sh1 k' 0) 1 0) (lift (lift ar1 k' 1) 1 1) := rfl
            rw [← lift_lift_zero, ← lift_lift_one]
            exact hchild12)
          rw [← lift_lift_one m1' k' 1, ← lift_lift_one m2' k' 1,
              ← lift_lift st1' k' 1 3 3 (Nat.le_refl 3) (by omega),
              ← lift_lift st2' k' 1 3 3 (Nat.le_refl 3) (by omega)] at hcong1
          exact .trans hb1 (.trans hcong1 (.symm hb2))
        have hihEq : DefEq env ctx' (.pi (mkFin nA1) (subst (lift (lift m1' k' 1) 1 1) child1)) ih1 ih2 :=
          .trans (.symm hih1_std_eq) (.trans hihEq_std (.conv hih2_std_eq (.symm (.ofSort hihTy12))))
        -- Prove `RelTmInf` of `ih1, ih2` at `lamD ihF` using `relTmInf_mkNth_annot` + `ih`
        have hRih : RelTmInf env ctx' (.pi (mkFin nA1) (subst (lift (lift m1' k' 1) 1 1) child1)) ih1 ih2 (lamD ihF) := by
          apply relTmInf_lam_iff.mpr
          intro k2 ctx2 hExt2 hwf2 d c hred i1 i2 w hiEq hri
          have hlift_pi : lift (.pi (mkFin nA1) (subst (lift (lift m1' k' 1) 1 1) child1)) k2 0 =
              .pi (lift (mkFin nA1) k2 0) (lift (subst (lift (lift m1' k' 1) 1 1) child1) k2 1) := by
            cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift]
          have hred' := hred.1; rw [hlift_pi] at hred'
          have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred' (.refl _)
          injection hdet with hd hc; subst hd; subst hc
          have hsub_m_ch := fun mE wE nE cE u => subst_lift_subst_mkNth_var0 l mE wE nE cE u k2
          have hsub_elim := fun mE stE wE nE cE u => subst_lift_elimWf_mkNth_var0 l mE stE wE nE cE u k2
          let ch1'_i1 := mkNth l (lift wf1' k2 0) (lift nA1' k2 0) (lift cs1 k2 0) i1
          let ch2'_i2 := mkNth l (lift wf2' k2 0) (lift nA2' k2 0) (lift cs2 k2 0) i2
          let ch1_i1 := mkNth l (lift wf1 k2 0) (lift nA1 k2 0) (lift cs1 k2 0) i1
          have hwf12_2 : DefEq env ctx2 (.sort l) (lift wf1 k2 0) (lift wf2 k2 0) := by
            simpa [lift] using liftCong_ext hClosed hExt2 hwf2 hWf12'
          have hwf1'_2 : DefEq env ctx2 (.sort l) (lift wf1' k2 0) (lift wf1 k2 0) := by
            simpa [lift] using liftCong_ext hClosed hExt2 hwf2 hwf1'_eq
          have hwf2'_2 : DefEq env ctx2 (.sort l) (lift wf2' k2 0) (lift wf2 k2 0) := by
            simpa [lift] using liftCong_ext hClosed hExt2 hwf2 hwf2'_eq
          have hnA12_2 : DefEq env ctx2 .nat (lift nA1 k2 0) (lift nA2 k2 0) := by
            simpa [lift] using liftCong_ext hClosed hExt2 hwf2 hnA12
          have hnA1'_2 : DefEq env ctx2 .nat (lift nA1' k2 0) (lift nA1 k2 0) := by
            simpa [lift] using liftCong_ext hClosed hExt2 hwf2 hnA1'_eq
          have hnA2'_2 : DefEq env ctx2 .nat (lift nA2' k2 0) (lift nA2 k2 0) := by
            simpa [lift] using liftCong_ext hClosed hExt2 hwf2 hnA2'_eq
          have hcsEq_2 : DefEq env ctx2 (mkVec l (lift wf1 k2 0) (lift nA1 k2 0)) (lift cs1 k2 0) (lift cs2 k2 0) := by
            have h := liftCong_ext hClosed hExt2 hwf2 hcsEq; rwa [lift_mkVec] at h
          have hiEq_2 : DefEq env ctx2 (mkFin (lift nA1 k2 0)) i1 i2 := by rwa [lift_mkFin] at hiEq
          have hRWf_2 : RelTyInf env ctx2 (lift wf1 k2 0) (lift wf2 k2 0) (eval env ρ (.wf l shape arity)) := by
            have h := relTyInf_weaken hClosed (extCtx_trans hExt hExt2) hwf2 hRWf
            have hl1 : lift (.wf l sh1 ar1) (k' + k2) 0 = lift wf1 k2 0 := by rw [← lift_lift_zero]; cases k' with | zero => simp [lift_zero, wf1] | succ _ => simp [lift, wf1]
            have hl2 : lift (.wf l sh2 ar2) (k' + k2) 0 = lift wf2 k2 0 := by rw [← lift_lift_zero]; cases k' with | zero => simp [lift_zero, wf2] | succ _ => simp [lift, wf2]
            rwa [hl1, hl2] at h
          have hRnA_2 : RelTmInf env ctx2 .nat (lift nA1 k2 0) (lift nA2 k2 0) (eval env (consEnv va ρ) arity) := by
            simpa [lift] using relTmInf_weaken hClosed hExt2 hwf2 hRnA12
          have hRn1'_2 : RelTmInf env ctx2 .nat (lift nA1' k2 0) (lift nA1 k2 0) (vecLenD vcs) := by
            simpa [lift] using relTmInf_weaken hClosed hExt2 hwf2 hrn1'
          have hRn2'_2 : RelTmInf env ctx2 .nat (lift nA2' k2 0) (lift nA2 k2 0) (vecLenD vcs) := by
            simpa [lift] using relTmInf_weaken hClosed hExt2 hwf2 hRnA2'_2
          have hRcs_2 : RelTmInf env ctx2 (mkVec l (lift wf1 k2 0) (lift nA1 k2 0)) (lift cs1 k2 0) (lift cs2 k2 0) vcs := by
            have h := relTmInf_weaken hClosed hExt2 hwf2 hRcs; rwa [lift_mkVec] at h
          have hRi_2 : RelTmInf env ctx2 (mkFin (lift nA1 k2 0)) i1 i2 w := by rwa [lift_mkFin] at hri
          have hRch' : RelTmInf env ctx2 (lift wf1 k2 0) ch1'_i1 ch2'_i2 (nthNoLen vcs w) :=
            relTmInf_mkNth_annot hClosed hl hpWf hpvcs hwf12_2 hwf1'_2 hwf2'_2 hnA12_2 hnA1'_2 hnA2'_2
              hcsEq_2 hiEq_2 hRWf_2 hRnA_2 hRn1'_2 hRn2'_2 hRcs_2 hRi_2
          have hch'_eq : DefEq env ctx2 (lift wf1 k2 0) ch1'_i1 ch2'_i2 := by
            have hA12' : DefEq env ctx2 (.sort l) (lift wf1' k2 0) (lift wf2' k2 0) :=
              .trans hwf1'_2 (.trans hwf12_2 (.symm hwf2'_2))
            have hn12' : DefEq env ctx2 .nat (lift nA1' k2 0) (lift nA2' k2 0) :=
              .trans hnA1'_2 (.trans hnA12_2 (.symm hnA2'_2))
            exact .conv (defEq_mkNth_uncond hClosed hl hA12' hn12'
              (.conv hcsEq_2 (.symm (.ofSort (defEq_mkVec_uncond hClosed hl hwf1'_2 hnA1'_2))))
              (.conv hiEq_2 (.symm (.ofSort (defEq_mkFin_uncond hClosed hnA1'_2))))) (.ofSort hwf1'_2)
          have hch1'_to_ch1 : DefEq env ctx2 (lift wf1 k2 0) ch1'_i1 ch1_i1 :=
            .conv (defEq_mkNth_uncond hClosed hl hwf1'_2 hnA1'_2
              (.refl (.conv (defEq_reg hClosed hcsEq_2).1 (.symm (.ofSort (defEq_mkVec_uncond hClosed hl hwf1'_2 hnA1'_2)))))
              (.refl (.conv (defEq_reg hClosed hiEq_2).1 (.symm (.ofSort (defEq_mkFin_uncond hClosed hnA1'_2)))))) (.ofSort hwf1'_2)
          have hp_nth : pD (eval env ρ (.wf l shape arity)) (nthNoLen vcs w) = nthNoLen vcs w :=
            pD_nthNoLen l (eval env ρ (.wf l shape arity)) (eval env (consEnv va ρ) arity) vcs w hpvcs
          have hwf1_k2 : lift wf1 k2 0 = .wf l (lift sh1 (k' + k2) 0) (lift ar1 (k' + k2) 1) := by
            rw [← lift_lift_zero, ← lift_lift_one]
            cases k2 with | zero => simp [lift_zero, wf1] | succ _ => simp [lift, wf1]
          have hih_r := ih (extCtx_trans hExt hExt2) hwf2 (by rw [← hwf1_k2]; exact hch'_eq) hp_nth (by rw [← hwf1_k2]; exact hRch')
          rw [← lift_lift_one m1' k' k2, ← lift_lift_one m2' k' k2,
              ← lift_lift_three st1' k' k2, ← lift_lift_three st2' k' k2] at hih_r
          -- Bridge `betaApp` on `lift ih1 k2 0` and `lift ih2 k2 0`
          have hlift_ih1 : lift ih1 k2 0 =
              .lam (lift (mkFin nA1') k2 0) (lift (.elimWf (lift (lift m1' k' 1) 1 1) (lift (lift st1' k' 3) 1 3) child1') k2 1) := by
            cases k2 with | zero => simp [lift_zero, ih1] | succ _ => simp [lift, ih1]
          have hlift_ih2 : lift ih2 k2 0 =
              .lam (lift (mkFin nA2') k2 0) (lift (.elimWf (lift (lift m2' k' 1) 1 1) (lift (lift st2' k' 3) 1 3) child2') k2 1) := by
            cases k2 with | zero => simp [lift_zero, ih2] | succ _ => simp [lift, ih2]
          have hpm_nth : pTy (eval env (consEnv (nthNoLen vcs w) ρ) m1) = eval env (consEnv (nthNoLen vcs w) ρ) m1 :=
            hpm_all (envSat_cons hSub.envSat hp_nth)
          have hp_ihv : pD (eval env (consEnv (nthNoLen vcs w) ρ) m1) (ihF.fn w) = ihF.fn w :=
            pD_elimWf_k hSub.envSat hpst k (nthNoLen vcs w) hp_nth
          -- Build `RelTyInf` for `subst m1' ch1'_i1` and `subst m1' ch1_i1`
          have hSubM_ch : RelSubst env ctx2 (Γ.push (.wf l shape arity)) (consEnv (nthNoLen vcs w) ρ)
              (consSubst ch1'_i1 (liftSubst (k' + k2) γ1)) (consSubst ch1_i1 (liftSubst (k' + k2) γ1)) := by
            have hSub2 := (hSub.weaken hClosed (extCtx_trans hExt hExt2) hwf2).left_refl hClosed
            have hWf_eq1 : substs (.wf l shape arity) (liftSubst (k' + k2) γ1) = lift wf1 k2 0 := by
              rw [lift_substs_zero, ← lift_lift_zero]
              have hl1 : lift (.wf l sh1 ar1) k' 0 = wf1 := by cases k' with | zero => simp [lift_zero, wf1] | succ _ => simp [lift, wf1]
              rw [← hl1]; rfl
            have hpN : pD natD (eval env (consEnv va ρ) arity) = eval env (consEnv va ρ) arity :=
              hpAr_all (envSat_cons hSub.envSat hpva)
            have hRnA_11 : RelTmInf env ctx2 .nat (lift nA1 k2 0) (lift nA1 k2 0) (eval env (consEnv va ρ) arity) :=
              relTmInf_left_refl hClosed pTy_nat hpN (relTyInf_nat_iff.mpr ⟨⟨.refl _, .ofSort (.refl (.nat hwf2))⟩, ⟨.refl _, .ofSort (.refl (.nat hwf2))⟩⟩) hnA12_2 hRnA_2
            have hpVec : pTy (vecD l (eval env ρ (.wf l shape arity)) (eval env (consEnv va ρ) arity)) =
                vecD l (eval env ρ (.wf l shape arity)) (eval env (consEnv va ρ) arity) := by
              rw [pTy_vecD, hpWf]
            have hRVec_11 : RelTyInf env ctx2 (mkVec l (lift wf1 k2 0) (lift nA1 k2 0)) (mkVec l (lift wf1 k2 0) (lift nA1 k2 0))
                (vecD l (eval env ρ (.wf l shape arity)) (eval env (consEnv va ρ) arity)) :=
              relTyInf_mkVec hClosed hl (.refl (defEq_reg hClosed hwf12_2).1) (.refl (defEq_reg hClosed hnA12_2).1)
                (relTyInf_left_refl hClosed hpWf hRWf_2) hRnA_11
            have hRcs_11 : RelTmInf env ctx2 (mkVec l (lift wf1 k2 0) (lift nA1 k2 0)) (lift cs1 k2 0) (lift cs1 k2 0) vcs :=
              relTmInf_left_refl hClosed hpVec hpvcs hRVec_11 hcsEq_2 hRcs_2
            have hRFin_11 : RelTyInf env ctx2 (mkFin (lift nA1 k2 0)) (mkFin (lift nA1 k2 0)) (finD (eval env (consEnv va ρ) arity)) :=
              relTyInf_mkFin hClosed (.refl (defEq_reg hClosed hnA12_2).1) hRnA_11
            have hRi_11 : RelTmInf env ctx2 (mkFin (lift nA1 k2 0)) i1 i1 (pD (finD (eval env (consEnv va ρ) arity)) w) :=
              relTmInf_left_refl hClosed (pTy_finD _) (pD_idem _ w) hRFin_11 hiEq_2 (relTmInf_mono (pD_defl _ w) hRi_2)
            have hlen_le : Dom.le (vecLenD vcs) (eval env (consEnv va ρ) arity) := by
              rw [← hpvcs]; exact vecLenD_pD_vecD_le l (eval env ρ (.wf l shape arity)) (eval env (consEnv va ρ) arity) vcs
            have hRch'_to_1 : RelTmInf env ctx2 (lift wf1 k2 0) ch1'_i1 ch1_i1 (nthNoLen vcs w) := by
              rw [← nthNoLen_pD_finD l (eval env ρ (.wf l shape arity)) (eval env (consEnv va ρ) arity) vcs w hpvcs]
              exact relTmInf_mkNth_annot hClosed hl hpWf hpvcs
                (.refl (defEq_reg hClosed hwf12_2).1) hwf1'_2 (.refl (defEq_reg hClosed hwf12_2).1)
                (.refl (defEq_reg hClosed hnA12_2).1) hnA1'_2 (.refl (defEq_reg hClosed hnA12_2).1)
                (.refl (defEq_reg hClosed hcsEq_2).1) (.refl (defEq_reg hClosed hiEq_2).1)
                (relTyInf_left_refl hClosed hpWf hRWf_2) hRnA_11 hRn1'_2 (relTmInf_mono hlen_le hRnA_11) hRcs_11 hRi_11
            refine .cons hSub2 hpWf ?_ ?_ (by rw [hWf_eq1]; exact hch1'_to_ch1) hp_nth (by rw [hWf_eq1]; exact hRch'_to_1)
            · rw [lift_substs_zero]; exact liftCongTy_ext hClosed (extCtx_trans hExt hExt2) hwf2 (DefEqTy.ofSort hWfEq).isType_left
            · rw [lift_substs_zero]; exact relTyInf_weaken hClosed (extCtx_trans hExt hExt2) hwf2 (relTyInf_left_refl hClosed hpWf hRWf)
          have hRm_ch : RelTyInf env ctx2
              (subst (lift (lift m1' k' 1) k2 1) ch1'_i1) (subst (lift (lift m1' k' 1) k2 1) ch1_i1)
              (eval env (consEnv (nthNoLen vcs w) ρ) m1) := by
            have h1 := (hRm hSubM_ch).2.2; have h2 := (hRm (hSubM_ch.right_refl hClosed)).2.2
            rw [← subst_lift_substs_up m1 _ (k' + k2) γ1, ← subst_lift_substs_up m2 _ (k' + k2) γ1] at h1 h2
            have htr := relTyInf_trans hClosed hpm_nth h1 (relTyInf_symm hClosed hpm_nth h2)
            rwa [← lift_lift_one m1' k' k2] at htr
          have hRm_ch11 := relTyInf_left_refl hClosed hpm_nth hRm_ch
          have heq_ih_app : DefEq env ctx2 (subst (lift (lift m1' k' 1) k2 1) ch1'_i1)
              (.elimWf (lift (lift m1' k' 1) k2 1) (lift (lift st1' k' 3) k2 3) ch1'_i1)
              (.elimWf (lift (lift m2' k' 1) k2 1) (lift (lift st2' k' 3) k2 3) ch2'_i2) := by
            have h := hcong (extCtx_trans hExt hExt2) hwf2 (by rw [← hwf1_k2]; exact hch'_eq)
            rwa [← lift_lift_one m1' k' k2, ← lift_lift_one m2' k' k2,
                 ← lift_lift_three st1' k' k2, ← lift_lift_three st2' k' k2] at h
          have hbeta1 : DefEq env ctx2 (subst (lift (lift m1' k' 1) k2 1) ch1'_i1)
              (.app (lift ih1 k2 0) i1) (.elimWf (lift (lift m1' k' 1) k2 1) (lift (lift st1' k' 3) k2 3) ch1'_i1) := by
            have hd1 : HasType env ctx2 (lift (mkFin nA1') k2 0) (.sort 0) := by
              simpa [lift] using weaken_ext hClosed hExt2 hwf2 (hasType_mkFin (defEq_reg hClosed hnA1'_eq).1)
            have hb1 := weaken_ext_under1 hClosed hExt2 hwf2 hihBody1'
            have hi1_d : HasType env ctx2 i1 (lift (mkFin nA1') k2 0) :=
              .conv (defEq_reg hClosed hiEq).1 (.symm (.ofSort (by simpa [lift] using liftCong_ext hClosed hExt2 hwf2 hfin1'_eq)))
            have h := DefEq.betaApp hd1 hb1 hi1_d
            rw [← hlift_ih1, hsub_m_ch, hsub_elim] at h
            have hm1_k2 : HasType env (ctx2.push (lift wf1 k2 0)) (lift (lift m1' k' 1) k2 1) (.sort lm) := by
              simpa [lift] using weaken_ext_under1 hClosed hExt2 hwf2 hm1'
            exact .conv h (.symm (substValCongTy hClosed hm1_k2.isType hch1'_to_ch1))
          have hbeta2 : DefEq env ctx2 (subst (lift (lift m1' k' 1) k2 1) ch1'_i1)
              (.app (lift ih2 k2 0) i2) (.elimWf (lift (lift m2' k' 1) k2 1) (lift (lift st2' k' 3) k2 3) ch2'_i2) := by
            have hd2 : HasType env ctx2 (lift (mkFin nA2') k2 0) (.sort 0) := by
              simpa [lift] using weaken_ext hClosed hExt2 hwf2 (hasType_mkFin (defEq_reg hClosed hnA2'_eq).1)
            have hb2 := weaken_ext_under1 hClosed hExt2 hwf2 hihBody2'
            have hfin12_2 : DefEq env ctx2 (.sort 0) (lift (mkFin nA1) k2 0) (lift (mkFin nA2') k2 0) := by
              simpa [lift] using liftCong_ext hClosed hExt2 hwf2 (.trans hfin12 (.symm hfin2'_eq))
            have hi2_d : HasType env ctx2 i2 (lift (mkFin nA2') k2 0) :=
              .conv (defEq_reg hClosed hiEq).2 (.ofSort hfin12_2)
            have h := DefEq.betaApp hd2 hb2 hi2_d
            rw [← hlift_ih2, hsub_m_ch, hsub_elim] at h
            have hm12_k2 : DefEq env (ctx2.push (lift wf1 k2 0)) (.sort lm) (lift (lift m1' k' 1) k2 1) (lift (lift m2' k' 1) k2 1) := by
              simpa [lift] using liftCong_ext_under1 hClosed hExt2 hwf2 hmEq'
            have hch1'_to_2 : DefEq env ctx2 (lift wf1 k2 0) ch1'_i1 (mkNth l (lift wf2 k2 0) (lift nA2 k2 0) (lift cs2 k2 0) i2) :=
              .trans hch1'_to_ch1 (defEq_mkNth_uncond hClosed hl hwf12_2 hnA12_2 hcsEq_2 hiEq_2)
            exact .conv h (.symm (substCongTy hClosed (.ofSort hm12_k2) hch1'_to_2))
          have hred1 : Reduces env (.app (lift ih1 k2 0) i1) (.elimWf (lift (lift m1' k' 1) k2 1) (lift (lift st1' k' 3) k2 3) ch1'_i1) := by
            rw [hlift_ih1, ← hsub_elim (lift m1' k' 1) (lift st1' k' 3) wf1' nA1' cs1 i1]; exact .single .betaApp
          have hred2 : Reduces env (.app (lift ih2 k2 0) i2) (.elimWf (lift (lift m2' k' 1) k2 1) (lift (lift st2' k' 3) k2 3) ch2'_i2) := by
            rw [hlift_ih2, ← hsub_elim (lift m2' k' 1) (lift st2' k' 3) wf2' nA2' cs2 i2]; exact .single .betaApp
          have hL := relTmInf_reduces_left hClosed hp_ihv hRm_ch11 hred1 hbeta1 heq_ih_app hih_r
          have hLR := relTmInf_reduces_right hClosed hpm_nth hp_ihv hRm_ch11 hred2 hbeta2 (.trans hbeta1 heq_ih_app) hL
          rw [hsub_m_ch]
          exact relTmInf_conv hClosed hpm_nth hp_ihv hRm_ch (.trans hbeta1 (.trans heq_ih_app (.symm hbeta2))) hLR
        -- Build 3-step `RelSubst` for `hRst`
        have hSub' := hSub.weaken hClosed hExt hwf'
        have hSh_eq1 : substs shape (liftSubst k' γ1) = lift sh1 k' 0 := (lift_substs shape γ1 k' 0).symm
        have hSh_eq2 : substs shape (liftSubst k' γ2) = lift sh2 k' 0 := (lift_substs shape γ2 k' 0).symm
        have hSub1 : RelSubst env ctx' (Γ.push shape) (consEnv va ρ)
            (consSubst x1 (liftSubst k' γ1)) (consSubst x2 (liftSubst k' γ2)) := by
          refine .cons hSub' hpSh ?_ ?_ (by rw [hSh_eq1]; exact hxEq) hpva (by rw [hSh_eq1]; exact hRx)
          · rw [hSh_eq1, hSh_eq2]; exact .ofSort hShEq'
          · rw [hSh_eq1, hSh_eq2]; exact relTyInf_weaken hClosed hExt hwf' hRSh
        have hvec_ev : eval env (consEnv va ρ) (mkVec l (lift (.wf l shape arity) 1 0) arity) =
            vecD l (eval env ρ (.wf l shape arity)) (eval env (consEnv va ρ) arity) := by
          unfold eval; rw [eval_mkVec, eval_lift1]
        have hpVec_ev : pTy (eval env (consEnv va ρ) (mkVec l (lift (.wf l shape arity) 1 0) arity)) =
            eval env (consEnv va ρ) (mkVec l (lift (.wf l shape arity) 1 0) arity) := by
          rw [hvec_ev, pTy_vecD, hpWf]
        have hsubVec : ∀ (x : Expr) (γ : Nat → Expr),
            substs (mkVec l (lift (.wf l shape arity) 1 0) arity) (consSubst x (liftSubst k' γ)) =
              mkVec l (.wf l (lift (substs shape γ) k' 0) (lift (substs arity (upSubst γ)) k' 1))
                (subst (lift (substs arity (upSubst γ)) k' 1) x) := by
          intro x γ
          rw [substs_mkVec, substs_lift, ← subst_lift_substs_up arity x k' γ]
          congr 1
          have hfn : (fun i => if i ≥ 0 then consSubst x (liftSubst k' γ) (i + 1) else consSubst x (liftSubst k' γ) i) = liftSubst k' γ := by
            funext i; simp [consSubst, liftSubst]
          rw [hfn, lift_substs_zero]
          cases k' with | zero => simp [lift_zero, substs] | succ _ => simp [lift, substs]
        have hRVec_12 : RelTyInf env ctx' (mkVec l wf1 nA1) (mkVec l wf2 nA2)
            (eval env (consEnv va ρ) (mkVec l (lift (.wf l shape arity) 1 0) arity)) := by
          rw [hvec_ev]
          have hRWf' : RelTyInf env ctx' wf1 wf2 (eval env ρ (.wf l shape arity)) := by
            have h := relTyInf_weaken hClosed hExt hwf' hRWf
            have hl1 : lift (.wf l sh1 ar1) k' 0 = wf1 := by cases k' with | zero => simp [lift_zero, wf1] | succ _ => simp [lift, wf1]
            have hl2 : lift (.wf l sh2 ar2) k' 0 = wf2 := by cases k' with | zero => simp [lift_zero, wf2] | succ _ => simp [lift, wf2]
            rwa [hl1, hl2] at h
          exact relTyInf_mkVec hClosed hl hWf12' hnA12 hRWf' hRnA12
        have hSub2 : RelSubst env ctx' ((Γ.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity))
            (consEnv vcs (consEnv va ρ))
            (consSubst cs1 (consSubst x1 (liftSubst k' γ1)))
            (consSubst cs2 (consSubst x2 (liftSubst k' γ2))) := by
          refine .cons hSub1 hpVec_ev ?_ ?_ (by rw [hsubVec]; exact hcsEq) (by rw [hvec_ev]; exact hpvcs) (by rw [hsubVec]; exact hRcs)
          · rw [hsubVec, hsubVec]; exact .ofSort hvec12
          · rw [hsubVec, hsubVec]; exact hRVec_12
        let ihTyExpr := Expr.pi (mkFin (lift arity 1 0))
          (subst (lift m1 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))
        have hsubIhTy : ∀ (c x : Expr) (γ : Nat → Expr),
            substs ihTyExpr (consSubst c (consSubst x (liftSubst k' γ))) =
              .pi (mkFin (subst (lift (substs arity (upSubst γ)) k' 1) x))
                (subst (lift (lift (substs m1 (upSubst γ)) k' 1) 1 1)
                  (mkNth l (lift (.wf l (lift (substs shape γ) k' 0) (lift (substs arity (upSubst γ)) k' 1)) 1 0)
                    (lift (subst (lift (substs arity (upSubst γ)) k' 1) x) 1 0) (lift c 1 0) (.var 0))) := by
          intro c x γ
          simp only [ihTyExpr, substs, substs_mkFin, substs_lift, substs_subst, substs_mkNth]
          congr 1
          · congr 1
            have hfn : (fun i => if i ≥ 0 then consSubst c (consSubst x (liftSubst k' γ)) (i + 1)
                else consSubst c (consSubst x (liftSubst k' γ)) i) = consSubst x (liftSubst k' γ) := by
              funext i; simp [consSubst]
            rw [hfn, ← subst_lift_substs_up arity x k' γ]
          · have hfn1 : (fun i => if i ≥ 1 then upSubst (upSubst (consSubst c (consSubst x (liftSubst k' γ)))) (i + 3)
                else upSubst (upSubst (consSubst c (consSubst x (liftSubst k' γ)))) i) =
                liftSubstAt 1 1 (liftSubstAt k' 1 (upSubst γ)) := by
              funext i; cases i with
              | zero => simp [upSubst, consSubst, liftSubstAt, lift]
              | succ j =>
                simp only [upSubst, consSubst, liftSubst, liftSubstAt, Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte]
                rw [lift_lift_comm (γ j) 1 k' 0 0 (Nat.le_refl 0), lift_lift_comm (lift (γ j) k' 0) 1 1 0 0 (Nat.le_refl 0)]
            rw [hfn1, ← lift_substs, ← lift_substs]
            congr 1
            have hfnW : (fun i => if i ≥ 0 then upSubst (consSubst c (consSubst x (liftSubst k' γ))) (i + 3)
                else upSubst (consSubst c (consSubst x (liftSubst k' γ))) i) = liftSubst (k' + 1) γ := by
              funext i
              simp only [upSubst, consSubst, liftSubst, Nat.zero_le, ↓reduceIte]
              rw [lift_lift_zero]
            have hfnW1 : upSubst (liftSubst (k' + 1) γ) = liftSubstAt 1 1 (liftSubstAt k' 1 (upSubst γ)) := by
              funext i; cases i with
              | zero => simp [upSubst, consSubst, liftSubstAt, lift]
              | succ j =>
                simp only [upSubst, consSubst, liftSubst, liftSubstAt]
                rw [← lift_lift_zero, lift_lift_comm (γ j) 1 k' 0 0 (Nat.le_refl 0),
                    lift_lift_comm (lift (γ j) k' 0) 1 1 0 0 (Nat.le_refl 0)]
            have hfnA : (fun i => if i ≥ 0 then upSubst (consSubst c (consSubst x (liftSubst k' γ))) (i + 2)
                else upSubst (consSubst c (consSubst x (liftSubst k' γ))) i) =
                liftSubst 1 (consSubst x (liftSubst k' γ)) := by
              funext i; cases i with
              | zero => simp [upSubst, consSubst, liftSubst]
              | succ j =>
                simp only [upSubst, consSubst, liftSubst, Nat.zero_le, ↓reduceIte]
            rw [hfnW, hfnW1, hfnA, lift_substs_zero, ← lift_lift_zero, ← lift_substs, ← lift_substs,
                lift_substs_zero, ← subst_lift_substs_up arity x k' γ]
            simp only [upSubst, consSubst, liftSubst, lift, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, Nat.zero_add]
        have hpIhTy : pTy (eval env (consEnv vcs (consEnv va ρ)) ihTyExpr) =
            eval env (consEnv vcs (consEnv va ρ)) ihTyExpr := by
          have hdom : eval env (consEnv vcs (consEnv va ρ)) (mkFin (lift arity 1 0)) = finD (eval env (consEnv va ρ) arity) := by
            unfold eval; rw [eval_mkFin, eval_lift1]
          change pTy (piD (eval env (consEnv vcs (consEnv va ρ)) (mkFin (lift arity 1 0))) _) =
            piD (eval env (consEnv vcs (consEnv va ρ)) (mkFin (lift arity 1 0))) _
          rw [hdom, pTy_pi, pTy_finD]
          apply congrArg (piD (finD (eval env (consEnv va ρ) arity)))
          apply ContHom.ext; intro w
          change pTy (eval env (consEnv (pD (eval env (consEnv vcs (consEnv va ρ)) (mkFin (lift arity 1 0))) (pD (finD (eval env (consEnv va ρ) arity)) w)) (consEnv vcs (consEnv va ρ)))
              (subst (lift m1 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))) =
            eval env (consEnv (pD (eval env (consEnv vcs (consEnv va ρ)) (mkFin (lift arity 1 0))) w) (consEnv vcs (consEnv va ρ)))
              (subst (lift m1 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))
          rw [hdom, pD_idem]
          have hev_cod : eval env (consEnv (pD (finD (eval env (consEnv va ρ) arity)) w) (consEnv vcs (consEnv va ρ)))
              (subst (lift m1 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0))) =
              eval env (consEnv (nthNoLen vcs w) ρ) m1 := by
            unfold eval; rw [eval_subst, eval_lift]
            apply congrArg (fun ρ' => (evalHom m1).fn (deltaInf env, ρ'))
            funext i; cases i with
            | zero =>
              simp only [consEnv]
              have hwf3 : (evalHom (lift (.wf l shape arity) 3 0)).fn (deltaInf env,
                  consEnv (pD (finD (eval env (consEnv va ρ) arity)) w) (consEnv vcs (consEnv va ρ))) =
                  eval env ρ (.wf l shape arity) := by
                rw [eval_lift]; apply congrArg (fun ρ' => (evalHom (.wf l shape arity)).fn (deltaInf env, ρ'))
                funext j; simp [dropAt, consEnv]
              have har2 : (evalHom (lift arity 2 0)).fn (deltaInf env,
                  consEnv (pD (finD (eval env (consEnv va ρ) arity)) w) (consEnv vcs (consEnv va ρ))) =
                  eval env (consEnv va ρ) arity := by
                rw [eval_lift]; apply congrArg (fun ρ' => (evalHom arity).fn (deltaInf env, ρ'))
                funext j; simp [dropAt, consEnv]
              rw [eval_mkNth_eq_nthNoLen l _ _ _ _ _ _ (by
                change pD (vecD l ((evalHom (lift (.wf l shape arity) 3 0)).fn (deltaInf env, consEnv (pD (finD (eval env (consEnv va ρ) arity)) w) (consEnv vcs (consEnv va ρ))))
                  ((evalHom (lift arity 2 0)).fn (deltaInf env, consEnv (pD (finD (eval env (consEnv va ρ) arity)) w) (consEnv vcs (consEnv va ρ))))) vcs = vcs
                rw [hwf3, har2]; exact hpvcs)]
              exact nthNoLen_pD_finD l (eval env ρ (.wf l shape arity)) (eval env (consEnv va ρ) arity) vcs w hpvcs
            | succ j => simp [dropAt, consEnv]
          rw [hev_cod]
          exact hpm_all (envSat_cons hSub.envSat (pD_nthNoLen l (eval env ρ (.wf l shape arity)) (eval env (consEnv va ρ) arity) vcs w hpvcs))
        let m1_2 := substs m1 (upSubst γ2)
        have hm1_12' : DefEq env (ctx'.push wf1) (.sort lm) (lift m1' k' 1) (lift m1_2 k' 1) := by
          have h := liftCong_ext_under1 hClosed hExt hwf' hm1_12
          have hl1 : lift (.wf l sh1 ar1) k' 0 = wf1 := by cases k' with | zero => simp [lift_zero, wf1] | succ _ => simp [lift, wf1]
          rw [hl1] at h; simpa [lift] using h
        have hm1_2' : HasType env (ctx'.push wf2) (lift m1_2 k' 1) (.sort lm) := by
          have h := weaken_ext_under1 hClosed hExt hwf' hm1_2
          have hl2 : lift (.wf l sh2 ar2) k' 0 = wf2 := by cases k' with | zero => simp [lift_zero, wf2] | succ _ => simp [lift, wf2]
          rw [hl2] at h; simpa [lift] using h
        have hihTy_m1_12 : DefEq env ctx' (.sort (max 0 lm))
            (.pi (mkFin nA1) (subst (lift (lift m1' k' 1) 1 1) child1))
            (.pi (mkFin nA2) (subst (lift (lift m1_2 k' 1) 1 1) child2)) := by
          have hm1_d : DefEq env ((ctx'.push (mkFin nA1)).push (lift wf1 1 0)) (.sort lm)
              (lift (lift m1' k' 1) 1 1) (lift (lift m1_2 k' 1) 1 1) := by
            simpa [lift] using liftCong_ext_under1 hClosed (.push _ .zero) hwfF1 hm1_12'
          have hcod12 : DefEq env (ctx'.push (mkFin nA1)) (.sort lm)
              (subst (lift (lift m1' k' 1) 1 1) child1) (subst (lift (lift m1_2 k' 1) 1 1) child2) := by
            simpa [subst, substAt] using substCong hClosed hm1_d (isType_sort (hasType_ctxWF (defEq_reg hClosed hm1_d).1) lm) hchild12
          have hcod2 : HasType env (ctx'.push (mkFin nA2)) (subst (lift (lift m1_2 k' 1) 1 1) child2) (.sort lm) := by
            have hm1_d2 : HasType env ((ctx'.push (mkFin nA2)).push (lift wf2 1 0)) (lift (lift m1_2 k' 1) 1 1) (.sort lm) := by
              simpa [lift] using weaken_ext_under1 hClosed (.push _ .zero) hwfF2 hm1_2'
            simpa [subst, substAt] using subst_hasType hClosed hm1_d2 hchild2_ty
          exact .congPi hfin12 hcod12 hcod2
        have hRIhTy : RelTyInf env ctx'
            (.pi (mkFin nA1) (subst (lift (lift m1' k' 1) 1 1) child1))
            (.pi (mkFin nA2) (subst (lift (lift m1_2 k' 1) 1 1) child2))
            (eval env (consEnv vcs (consEnv va ρ)) ihTyExpr) := by
          have hdom : eval env (consEnv vcs (consEnv va ρ)) (mkFin (lift arity 1 0)) =
              finD (eval env (consEnv va ρ) arity) := by
            unfold eval; rw [eval_mkFin, eval_lift1]
          have h1 : eval env (consEnv vcs (consEnv va ρ)) ihTyExpr =
              piD (finD (eval env (consEnv va ρ) arity))
                (((evalHom (subst (lift m1 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))).comp
                  (extEnvHom (evalHom (mkFin (lift arity 1 0))))).curryLeft (deltaInf env, consEnv vcs (consEnv va ρ))) := by
            change piD (eval env (consEnv vcs (consEnv va ρ)) (mkFin (lift arity 1 0))) _ = _
            rw [hdom]
          rw [h1]; apply relTyInf_pi_iff.mpr
          have hRdom : RelTyInf env ctx' (mkFin nA1) (mkFin nA2) (finD (eval env (consEnv va ρ) arity)) :=
            relTyInf_mkFin hClosed hnA12 hRnA12
          have hcod12_ty : DefEqTy env (ctx'.push (mkFin nA1))
              (subst (lift (lift m1' k' 1) 1 1) child1) (subst (lift (lift m1_2 k' 1) 1 1) child2) := by
            have hm1_d : DefEq env ((ctx'.push (mkFin nA1)).push (lift wf1 1 0)) (.sort lm)
                (lift (lift m1' k' 1) 1 1) (lift (lift m1_2 k' 1) 1 1) := by
              simpa [lift] using liftCong_ext_under1 hClosed (.push _ .zero) hwfF1 hm1_12'
            exact substCongTy hClosed (.ofSort hm1_d) hchild12
          refine ⟨mkFin nA1, subst (lift (lift m1' k' 1) 1 1) child1,
            mkFin nA2, subst (lift (lift m1_2 k' 1) 1 1) child2,
            ⟨.refl _, (DefEqTy.ofSort hihTy_m1_12).isType_left⟩, ⟨.refl _, (DefEqTy.ofSort hihTy_m1_12).isType_right⟩,
            .ofSort hihTy_m1_12, .ofSort hfin12, hcod12_ty, hRdom, ?_⟩
          intro k2 ctx2 hExt2 hwf2 i1 i2 w hiEq hri
          rw [subst_lift_subst_mkNth_var0, subst_lift_subst_mkNth_var0]
          have hwf12_2 : DefEq env ctx2 (.sort l) (lift wf1 k2 0) (lift wf2 k2 0) := by
            simpa [lift] using liftCong_ext hClosed hExt2 hwf2 hWf12'
          have hnA12_2 : DefEq env ctx2 .nat (lift nA1 k2 0) (lift nA2 k2 0) := by
            simpa [lift] using liftCong_ext hClosed hExt2 hwf2 hnA12
          have hcsEq_2 : DefEq env ctx2 (mkVec l (lift wf1 k2 0) (lift nA1 k2 0)) (lift cs1 k2 0) (lift cs2 k2 0) := by
            have h := liftCong_ext hClosed hExt2 hwf2 hcsEq; rwa [lift_mkVec] at h
          have hiEq_2 : DefEq env ctx2 (mkFin (lift nA1 k2 0)) i1 i2 := by rwa [lift_mkFin] at hiEq
          have hRWf_2 : RelTyInf env ctx2 (lift wf1 k2 0) (lift wf2 k2 0) (eval env ρ (.wf l shape arity)) := by
            have h := relTyInf_weaken hClosed (extCtx_trans hExt hExt2) hwf2 hRWf
            have hl1 : lift (.wf l sh1 ar1) (k' + k2) 0 = lift wf1 k2 0 := by rw [← lift_lift_zero]; cases k' with | zero => simp [lift_zero, wf1] | succ _ => simp [lift, wf1]
            have hl2 : lift (.wf l sh2 ar2) (k' + k2) 0 = lift wf2 k2 0 := by rw [← lift_lift_zero]; cases k' with | zero => simp [lift_zero, wf2] | succ _ => simp [lift, wf2]
            rwa [hl1, hl2] at h
          have hRnA_2 : RelTmInf env ctx2 .nat (lift nA1 k2 0) (lift nA2 k2 0) (eval env (consEnv va ρ) arity) := by
            simpa [lift] using relTmInf_weaken hClosed hExt2 hwf2 hRnA12
          have hRcs_2 : RelTmInf env ctx2 (mkVec l (lift wf1 k2 0) (lift nA1 k2 0)) (lift cs1 k2 0) (lift cs2 k2 0) vcs := by
            have h := relTmInf_weaken hClosed hExt2 hwf2 hRcs; rwa [lift_mkVec] at h
          have hRi_2 : RelTmInf env ctx2 (mkFin (lift nA1 k2 0)) i1 i2 w := by rwa [lift_mkFin] at hri
          have hnth_r : RelTmInf env ctx2 (lift wf1 k2 0)
              (mkNth l (lift wf1 k2 0) (lift nA1 k2 0) (lift cs1 k2 0) i1)
              (mkNth l (lift wf2 k2 0) (lift nA2 k2 0) (lift cs2 k2 0) i2) (nthNoLen vcs w) :=
            relTmInf_mkNth hClosed hl hpWf hpvcs hwf12_2 hnA12_2 hcsEq_2 hiEq_2 hRWf_2 hRnA_2 hRcs_2 hRi_2
          have hnth_eq : DefEq env ctx2 (lift wf1 k2 0)
              (mkNth l (lift wf1 k2 0) (lift nA1 k2 0) (lift cs1 k2 0) i1)
              (mkNth l (lift wf2 k2 0) (lift nA2 k2 0) (lift cs2 k2 0) i2) :=
            defEq_mkNth_uncond hClosed hl hwf12_2 hnA12_2 hcsEq_2 hiEq_2
          have hp_nth : pD (eval env ρ (.wf l shape arity)) (nthNoLen vcs w) = nthNoLen vcs w :=
            pD_nthNoLen l (eval env ρ (.wf l shape arity)) (eval env (consEnv va ρ) arity) vcs w hpvcs
          have hSubM_nth : RelSubst env ctx2 (Γ.push (.wf l shape arity)) (consEnv (nthNoLen vcs w) ρ)
              (consSubst (mkNth l (lift wf1 k2 0) (lift nA1 k2 0) (lift cs1 k2 0) i1) (liftSubst (k' + k2) γ1))
              (consSubst (mkNth l (lift wf2 k2 0) (lift nA2 k2 0) (lift cs2 k2 0) i2) (liftSubst (k' + k2) γ2)) := by
            have hSub2 := hSub.weaken hClosed (extCtx_trans hExt hExt2) hwf2
            have hWf_eq1 : substs (.wf l shape arity) (liftSubst (k' + k2) γ1) = lift wf1 k2 0 := by
              rw [lift_substs_zero, ← lift_lift_zero]
              have hl1 : lift (.wf l sh1 ar1) k' 0 = wf1 := by cases k' with | zero => simp [lift_zero, wf1] | succ _ => simp [lift, wf1]
              rw [← hl1]; rfl
            refine .cons hSub2 hpWf ?_ ?_ (by rw [hWf_eq1]; exact hnth_eq) hp_nth (by rw [hWf_eq1]; exact hnth_r)
            · rw [lift_substs_zero, lift_substs_zero]; exact liftCongTy_ext hClosed (extCtx_trans hExt hExt2) hwf2 (.ofSort hWfEq)
            · rw [lift_substs_zero, lift_substs_zero]; exact relTyInf_weaken hClosed (extCtx_trans hExt hExt2) hwf2 hRWf
          have hpm_nth := hpm_all (envSat_cons hSub.envSat hp_nth)
          have h1 := (hRm hSubM_nth).2.2; have h2 := (hRm (hSubM_nth.right_refl hClosed)).2.2
          have htr := relTyInf_trans hClosed hpm_nth h1 (relTyInf_symm hClosed hpm_nth h2)
          rw [← subst_lift_substs_up m1 _ (k' + k2) γ1, ← subst_lift_substs_up m1 _ (k' + k2) γ2] at htr
          change RelTyInf env ctx2 (subst (lift m1' (k' + k2) 1) _) (subst (lift m1_2 (k' + k2) 1) _) _ at htr
          rw [← lift_lift_one m1' k' k2, ← lift_lift_one m1_2 k' k2] at htr
          have hev_cod : (evalHom (subst (lift m1 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))).fn
              (deltaInf env, consEnv (pD (finD (eval env (consEnv va ρ) arity)) w) (consEnv vcs (consEnv va ρ))) =
              eval env (consEnv (nthNoLen vcs w) ρ) m1 := by
            rw [eval_subst, eval_lift]
            apply congrArg (fun ρ' => (evalHom m1).fn (deltaInf env, ρ'))
            funext i; cases i with
            | zero =>
              simp only [consEnv]
              have hwf3 : (evalHom (lift (.wf l shape arity) 3 0)).fn (deltaInf env,
                  consEnv (pD (finD (eval env (consEnv va ρ) arity)) w) (consEnv vcs (consEnv va ρ))) =
                  eval env ρ (.wf l shape arity) := by
                rw [eval_lift]; apply congrArg (fun ρ' => (evalHom (.wf l shape arity)).fn (deltaInf env, ρ'))
                funext j; simp [dropAt, consEnv]
              have har2 : (evalHom (lift arity 2 0)).fn (deltaInf env,
                  consEnv (pD (finD (eval env (consEnv va ρ) arity)) w) (consEnv vcs (consEnv va ρ))) =
                  eval env (consEnv va ρ) arity := by
                rw [eval_lift]; apply congrArg (fun ρ' => (evalHom arity).fn (deltaInf env, ρ'))
                funext j; simp [dropAt, consEnv]
              rw [eval_mkNth_eq_nthNoLen l _ _ _ _ _ _ (by
                change pD (vecD l ((evalHom (lift (.wf l shape arity) 3 0)).fn (deltaInf env, consEnv (pD (finD (eval env (consEnv va ρ) arity)) w) (consEnv vcs (consEnv va ρ))))
                  ((evalHom (lift arity 2 0)).fn (deltaInf env, consEnv (pD (finD (eval env (consEnv va ρ) arity)) w) (consEnv vcs (consEnv va ρ))))) vcs = vcs
                rw [hwf3, har2]; exact hpvcs)]
              exact nthNoLen_pD_finD l (eval env ρ (.wf l shape arity)) (eval env (consEnv va ρ) arity) vcs w hpvcs
            | succ j => simp [dropAt, consEnv]
          change RelTyInf env ctx2 _ _ ((evalHom (subst (lift m1 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))).fn
              (deltaInf env, consEnv (pD (eval env (consEnv vcs (consEnv va ρ)) (mkFin (lift arity 1 0))) w) (consEnv vcs (consEnv va ρ))))
          rw [hdom, hev_cod]; exact htr
        have hpIhF : pD (eval env (consEnv vcs (consEnv va ρ)) ihTyExpr) (lamD ihF) = lamD ihF := by
          have hdom : eval env (consEnv vcs (consEnv va ρ)) (mkFin (lift arity 1 0)) =
              finD (eval env (consEnv va ρ) arity) := by
            unfold eval; rw [eval_mkFin, eval_lift1]
          rw [show eval env (consEnv vcs (consEnv va ρ)) ihTyExpr =
              piD (finD (eval env (consEnv va ρ) arity))
                (((evalHom (subst (lift m1 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))).comp
                  (extEnvHom (evalHom (mkFin (lift arity 1 0))))).curryLeft (deltaInf env, consEnv vcs (consEnv va ρ))) from by
            change piD (eval env (consEnv vcs (consEnv va ρ)) (mkFin (lift arity 1 0))) _ = _
            rw [hdom]]
          rw [pD_pi]; apply congrArg lamD; apply ContHom.ext; intro w
          change pD _ (appD (lamD ihF) (pD (finD (eval env (consEnv va ρ) arity)) w)) = ihF.fn w
          rw [appD_lamD]
          have hnth_p1 := nthNoLen_pD_finD l (eval env ρ (.wf l shape arity)) (eval env (consEnv va ρ) arity) vcs w hpvcs
          have hnth_p2 := pD_nthNoLen l (eval env ρ (.wf l shape arity)) (eval env (consEnv va ρ) arity) vcs w hpvcs
          have hcod : eval env (consEnv (pD (finD (eval env (consEnv va ρ) arity)) w) (consEnv vcs (consEnv va ρ)))
              (subst (lift m1 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0))) =
              eval env (consEnv (nthNoLen vcs w) ρ) m1 := by
            unfold eval; rw [eval_subst, eval_lift]
            apply congrArg (fun ρ' => (evalHom m1).fn (deltaInf env, ρ'))
            funext i; cases i with
            | zero =>
              simp only [consEnv]
              have hwf3 : (evalHom (lift (.wf l shape arity) 3 0)).fn (deltaInf env,
                  consEnv (pD (finD (eval env (consEnv va ρ) arity)) w) (consEnv vcs (consEnv va ρ))) =
                  eval env ρ (.wf l shape arity) := by
                rw [eval_lift]; apply congrArg (fun ρ' => (evalHom (.wf l shape arity)).fn (deltaInf env, ρ'))
                funext j; simp [dropAt, consEnv]
              have har2 : (evalHom (lift arity 2 0)).fn (deltaInf env,
                  consEnv (pD (finD (eval env (consEnv va ρ) arity)) w) (consEnv vcs (consEnv va ρ))) =
                  eval env (consEnv va ρ) arity := by
                rw [eval_lift]; apply congrArg (fun ρ' => (evalHom arity).fn (deltaInf env, ρ'))
                funext j; simp [dropAt, consEnv]
              rw [eval_mkNth_eq_nthNoLen l _ _ _ _ _ _ (by
                change pD (vecD l ((evalHom (lift (.wf l shape arity) 3 0)).fn (deltaInf env, consEnv (pD (finD (eval env (consEnv va ρ) arity)) w) (consEnv vcs (consEnv va ρ))))
                  ((evalHom (lift arity 2 0)).fn (deltaInf env, consEnv (pD (finD (eval env (consEnv va ρ) arity)) w) (consEnv vcs (consEnv va ρ))))) vcs = vcs
                rw [hwf3, har2]; exact hpvcs)]
              exact hnth_p1
            | succ j => simp [dropAt, consEnv]
          change pD (eval env (consEnv (pD (eval env (consEnv vcs (consEnv va ρ)) (mkFin (lift arity 1 0))) (pD (finD (eval env (consEnv va ρ) arity)) w)) (consEnv vcs (consEnv va ρ)))
              (subst (lift m1 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0))))
              ((elimWfHom_k stHom k).fn ((deltaInf env, ρ), nthNoLen vcs (pD (finD (eval env (consEnv va ρ) arity)) w))) =
              (elimWfHom_k stHom k).fn ((deltaInf env, ρ), nthNoLen vcs w)
          rw [hdom, pD_idem, hcod, hnth_p1]
          exact pD_elimWf_k hSub.envSat hpst k (nthNoLen vcs w) hnth_p2
        have hSub3 : RelSubst env ctx'
            (((Γ.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push ihTyExpr)
            (consEnv (lamD ihF) (consEnv vcs (consEnv va ρ)))
            (consSubst ih1 (consSubst cs1 (consSubst x1 (liftSubst k' γ1))))
            (consSubst ih2 (consSubst cs2 (consSubst x2 (liftSubst k' γ2)))) := by
          have hsub1 : substs ihTyExpr (consSubst cs1 (consSubst x1 (liftSubst k' γ1))) =
              .pi (mkFin nA1) (subst (lift (lift m1' k' 1) 1 1) child1) := hsubIhTy cs1 x1 γ1
          have hsub2 : substs ihTyExpr (consSubst cs2 (consSubst x2 (liftSubst k' γ2))) =
              .pi (mkFin nA2) (subst (lift (lift m1_2 k' 1) 1 1) child2) := hsubIhTy cs2 x2 γ2
          exact .cons hSub2 hpIhTy (by rw [hsub1, hsub2]; exact .ofSort hihTy_m1_12)
            (by rw [hsub1, hsub2]; exact hRIhTy) (by rw [hsub1]; exact hihEq) hpIhF (by rw [hsub1]; exact hRih)
        obtain ⟨hpstV, hstV_eq, hRstV⟩ := hRst hSub3
        have hsubM_supf : substs (subst (lift m1 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1)))
            (consSubst ih1 (consSubst cs1 (consSubst x1 (liftSubst k' γ1)))) =
            subst (lift m1' k' 1) (.supf l (lift sh1 k' 0) (lift ar1 k' 1) x1 cs1) := by
          rw [substs_subst, substs_lift]
          have hfn : (fun i => if i ≥ 1 then upSubst (consSubst ih1 (consSubst cs1 (consSubst x1 (liftSubst k' γ1)))) (i + 3)
              else upSubst (consSubst ih1 (consSubst cs1 (consSubst x1 (liftSubst k' γ1)))) i) =
              liftSubstAt k' 1 (upSubst γ1) := by
            funext i; cases i with
            | zero => simp [upSubst, consSubst, liftSubstAt, lift]
            | succ j =>
              simp only [upSubst, consSubst, liftSubst, liftSubstAt, Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte]
              rw [lift_lift_comm (γ1 j) 1 k' 0 0 (Nat.le_refl 0)]
          rw [hfn, ← lift_substs]
          simp only [substs, consSubst]
          congr 1
          rw [substs_lift, substs_lift]
          have hsh : substs shape (fun i => if i ≥ 0 then consSubst ih1 (consSubst cs1 (consSubst x1 (liftSubst k' γ1))) (i + 3)
              else consSubst ih1 (consSubst cs1 (consSubst x1 (liftSubst k' γ1))) i) = lift sh1 k' 0 := by
            have hf : (fun i => if i ≥ 0 then consSubst ih1 (consSubst cs1 (consSubst x1 (liftSubst k' γ1))) (i + 3)
                else consSubst ih1 (consSubst cs1 (consSubst x1 (liftSubst k' γ1))) i) = liftSubst k' γ1 := by
              funext i; simp [consSubst, liftSubst]
            rw [hf, lift_substs_zero]
          have har : substs arity (fun i => if i ≥ 1 then upSubst (consSubst ih1 (consSubst cs1 (consSubst x1 (liftSubst k' γ1)))) (i + 3)
              else upSubst (consSubst ih1 (consSubst cs1 (consSubst x1 (liftSubst k' γ1)))) i) = lift ar1 k' 1 := by
            rw [hfn, ← lift_substs]
          rw [hsh, har]
        have hlift_up3 : ∀ (e : Expr) (γ : Nat → Expr),
            lift (substs e (upSubst (upSubst (upSubst γ)))) k' 3 =
              substs e (upSubst (upSubst (upSubst (liftSubst k' γ)))) := by
          intro e γ; rw [lift_substs]; apply congrArg (substs e); funext i
          match i with
          | 0 => simp [upSubst, consSubst, liftSubstAt, lift]
          | 1 => simp [upSubst, consSubst, liftSubst, liftSubstAt, lift]
          | 2 => simp [upSubst, consSubst, liftSubst, liftSubstAt, lift]
          | j + 3 =>
            simp only [upSubst, consSubst, liftSubst, liftSubstAt]
            rw [lift_lift (γ j) 1 1 0 0 (Nat.le_refl 0) (Nat.zero_le 1),
                lift_lift (γ j) 2 1 0 0 (Nat.le_refl 0) (Nat.zero_le 2),
                lift_lift_comm (γ j) 3 k' 0 0 (Nat.le_refl 0),
                lift_lift (lift (γ j) k' 0) 1 1 0 0 (Nat.le_refl 0) (Nat.zero_le 1),
                lift_lift (lift (γ j) k' 0) 2 1 0 0 (Nat.le_refl 0) (Nat.zero_le 2)]
        have hsubSt1 : substs st1 (consSubst ih1 (consSubst cs1 (consSubst x1 (liftSubst k' γ1)))) =
            subst3 (lift st1' k' 3) x1 cs1 ih1 := by
          rw [hlift_up3]; exact (subst3_substs_up3_eq st1 x1 cs1 ih1 (liftSubst k' γ1)).symm
        have hsubSt2 : substs st2 (consSubst ih2 (consSubst cs2 (consSubst x2 (liftSubst k' γ2)))) =
            subst3 (lift st2' k' 3) x2 cs2 ih2 := by
          rw [hlift_up3]; exact (subst3_substs_up3_eq st2 x2 cs2 ih2 (liftSubst k' γ2)).symm
        have hev_supf : eval env (consEnv (lamD ihF) (consEnv vcs (consEnv va ρ)))
            (subst (lift m1 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) =
            eval env (consEnv vu ρ) m1 := by
          unfold eval; rw [eval_subst, eval_lift]
          apply congrArg (fun ρ' => (evalHom m1).fn (deltaInf env, ρ'))
          funext i; cases i with
          | zero => simp only [consEnv, evalHom, triHom, ContHom.bot, ContHom.const, evalVarHom, hvu_supf, supfD]; rfl
          | succ j => simp [dropAt, consEnv]
        rw [hev_supf] at hpstV
        rw [hsubM_supf, hsubSt1, hsubSt2] at hstV_eq hRstV
        -- Bridge `u1 ≡ .supf ... x1 cs1` and `u2 ≡ .supf ... x2 cs2`
        have hsupf1_ty : HasType env ctx' (.supf l (lift sh1 k' 0) (lift ar1 k' 1) x1 cs1) wf1 :=
          .supf hl hSh1' hAr1' hx1 hcs1
        have hsupf2_ty : HasType env ctx' (.supf l (lift sh2 k' 0) (lift ar2 k' 1) x2 cs2) wf2 :=
          .supf hl hSh2' hAr2' (.conv hx2 (.ofSort hShEq')) (.conv hcs2 (.ofSort hvec12))
        have hu1_supf : DefEq env ctx' wf1 u1 (.supf l (lift sh1 k' 0) (lift ar1 k' 1) x1 cs1) :=
          .trans hr1.2 (.congSupf (.refl hx1) (.refl hcs1) (defEq_reg hClosed hr1.2).2 hsupf1_ty)
        have hu2_supf : DefEq env ctx' wf2 u2 (.supf l (lift sh2 k' 0) (lift ar2 k' 1) x2 cs2) := by
          have hr2_w2 := DefEq.conv hr2.2 (.ofSort hWf12')
          exact .trans hr2_w2 (.congSupf (.refl (.conv hx2 (.ofSort hShEq'))) (.refl (.conv hcs2 (.ofSort hvec12)))
            (defEq_reg hClosed hr2_w2).2 hsupf2_ty)
        have hsupf_eq12 : DefEq env ctx' wf1
            (.supf l (lift sh1 k' 0) (lift ar1 k' 1) x1 cs1) (.supf l (lift sh2 k' 0) (lift ar2 k' 1) x2 cs2) :=
          .congSupf hxEq hcsEq hsupf1_ty (.conv hsupf2_ty (.symm (.ofSort hWf12')))
        have hRsupf12 : RelTmInf env ctx' wf1
            (.supf l (lift sh1 k' 0) (lift ar1 k' 1) x1 cs1) (.supf l (lift sh2 k' 0) (lift ar2 k' 1) x2 cs2) (supfD va vcs) := by
          apply relTmInf_supf_iff.mpr
          intro k2 ctx2 hExt2 hwf2 l' sh' ar' hred2
          have hliftWf : lift wf1 k2 0 = .wf l (lift (lift sh1 k' 0) k2 0) (lift (lift ar1 k' 1) k2 1) := by
            cases k2 with | zero => simp [lift_zero, wf1] | succ _ => simp [lift, wf1]
          have hred2' := hred2.1; rw [hliftWf] at hred2'
          have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred2' (.refl _)
          injection hdet with hl' hs' ha'; rcases hl'.symm with rfl; subst hs'; subst ha'
          have hls1 : lift (.supf l (lift sh1 k' 0) (lift ar1 k' 1) x1 cs1) k2 0 =
              .supf l (lift (lift sh1 k' 0) k2 0) (lift (lift ar1 k' 1) k2 1) (lift x1 k2 0) (lift cs1 k2 0) := by
            cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift]
          have hls2 : lift (.supf l (lift sh2 k' 0) (lift ar2 k' 1) x2 cs2) k2 0 =
              .supf l (lift (lift sh2 k' 0) k2 0) (lift (lift ar2 k' 1) k2 1) (lift x2 k2 0) (lift cs2 k2 0) := by
            cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift]
          have hsupf1_2 : HasType env ctx2 (.supf l (lift (lift sh1 k' 0) k2 0) (lift (lift ar1 k' 1) k2 1) (lift x1 k2 0) (lift cs1 k2 0))
              (.wf l (lift (lift sh1 k' 0) k2 0) (lift (lift ar1 k' 1) k2 1)) := by
            have h := weaken_ext hClosed hExt2 hwf2 hsupf1_ty; rwa [hls1, hliftWf] at h
          have hsupf2_2 : HasType env ctx2 (.supf l (lift (lift sh2 k' 0) k2 0) (lift (lift ar2 k' 1) k2 1) (lift x2 k2 0) (lift cs2 k2 0))
              (.wf l (lift (lift sh1 k' 0) k2 0) (lift (lift ar1 k' 1) k2 1)) := by
            have h := weaken_ext hClosed hExt2 hwf2 (.conv hsupf2_ty (.symm (.ofSort hWf12'))); rwa [hls2, hliftWf] at h
          have hlift_vec : lift (mkVec l wf1 nA1) k2 0 =
              mkVec l (.wf l (lift (lift sh1 k' 0) k2 0) (lift (lift ar1 k' 1) k2 1))
                (subst (lift (lift ar1 k' 1) k2 1) (lift x1 k2 0)) := by
            rw [lift_mkVec, hliftWf, lift_subst_zero]
          have hShEq_2 : DefEq env ctx2 (.sort l) (lift (lift sh2 k' 0) k2 0) (lift (lift sh1 k' 0) k2 0) := by
            simpa [lift] using liftCong_ext hClosed hExt2 hwf2 (.symm hShEq')
          have hArEq_2 : DefEq env (ctx2.push (lift (lift sh1 k' 0) k2 0)) .nat (lift (lift ar2 k' 1) k2 1) (lift (lift ar1 k' 1) k2 1) := by
            simpa [lift] using liftCong_ext_under1 hClosed hExt2 hwf2 (.symm hArEq')
          have hpN : pD natD (eval env (consEnv va ρ) arity) = eval env (consEnv va ρ) arity :=
            hpAr_all (envSat_cons hSub.envSat hpva)
          have hlen_le : Dom.le (vecLenD vcs) (eval env (consEnv va ρ) arity) := by
            rw [← hpvcs]; exact vecLenD_pD_vecD_le l (eval env ρ (.wf l shape arity)) (eval env (consEnv va ρ) arity) vcs
          have hRn11 : RelTmInf env ctx2 .nat (subst (lift (lift ar1 k' 1) k2 1) (lift x1 k2 0))
              (subst (lift (lift ar1 k' 1) k2 1) (lift x1 k2 0)) (vecLenD vcs) := by
            have h := relTmInf_left_refl hClosed pTy_nat hpN
              (relTyInf_nat_iff.mpr ⟨⟨.refl _, .ofSort (.refl (.nat hwf2))⟩, ⟨.refl _, .ofSort (.refl (.nat hwf2))⟩⟩)
              (by simpa [lift] using liftCong_ext hClosed hExt2 hwf2 hnA12)
              (by simpa [lift] using relTmInf_weaken hClosed hExt2 hwf2 hRnA12)
            rw [lift_subst_zero] at h; exact relTmInf_mono hlen_le h
          have hRn21 : RelTmInf env ctx2 .nat (subst (lift (lift ar2 k' 1) k2 1) (lift x2 k2 0))
              (subst (lift (lift ar1 k' 1) k2 1) (lift x2 k2 0)) (vecLenD vcs) := by
            have hRx22 := relTmInf_right_refl hClosed hpSh hpva (relTyInf_weaken hClosed hExt hwf' (relTyInf_left_refl hClosed hpSh hRSh)) hxEq hRx
            have h12 : RelTmInf env ctx' .nat (subst (lift ar1 k' 1) x2) nA2 (eval env (consEnv va ρ) arity) := by
              have h := hRar_wf hExt hwf' x2 x2 va (.refl hx2) hRx22
              change RelTmInf env ctx' .nat (subst (lift ar1 k' 1) x2) nA2 (eval env (consEnv (pD (eval env ρ shape) va) ρ) arity) at h
              rwa [hpva] at h
            have h12_eq : DefEq env ctx' .nat (subst (lift ar1 k' 1) x2) nA2 := by
              simpa [nA2, subst, substAt] using subst_defEq hClosed hArEq' hx2
            have h21 := relTmInf_symm hClosed pTy_nat hpN
              (relTyInf_nat_iff.mpr ⟨⟨.refl _, .ofSort (.refl (.nat hwf'))⟩, ⟨.refl _, .ofSort (.refl (.nat hwf'))⟩⟩) h12_eq h12
            have h21_w : RelTmInf env ctx2 .nat (lift nA2 k2 0) (lift (subst (lift ar1 k' 1) x2) k2 0) (vecLenD vcs) :=
              relTmInf_mono hlen_le (by simpa [lift] using relTmInf_weaken hClosed hExt2 hwf2 h21)
            rwa [lift_subst_zero, lift_subst_zero] at h21_w
          rw [hls1, hls2]
          exact ⟨_, _, lift x1 k2 0, lift cs1 k2 0, _, _, lift x2 k2 0, lift cs2 k2 0,
            ⟨.refl _, .refl hsupf1_2⟩, ⟨.refl _, .refl hsupf2_2⟩,
            liftCong_ext hClosed hExt2 hwf2 hxEq,
            by have h := liftCong_ext hClosed hExt2 hwf2 hcsEq; rwa [hlift_vec] at h,
            .refl (defEq_reg hClosed hShEq_2).2, .refl (defEq_reg hClosed hArEq_2).2,
            hShEq_2, hArEq_2, hRn11, hRn21,
            relTmInf_weaken hClosed hExt2 hwf2 hRx,
            by have h := relTmInf_weaken hClosed hExt2 hwf2 hRcs; rwa [hlift_vec] at h⟩
        have hSubM_supf : RelSubst env ctx' (Γ.push (.wf l shape arity)) (consEnv vu ρ)
            (consSubst (.supf l (lift sh1 k' 0) (lift ar1 k' 1) x1 cs1) (liftSubst k' γ1))
            (consSubst (.supf l (lift sh2 k' 0) (lift ar2 k' 1) x2 cs2) (liftSubst k' γ2)) := by
          have hWf_eq1 : substs (.wf l shape arity) (liftSubst k' γ1) = wf1 := by
            rw [lift_substs_zero]; cases k' with | zero => simp [lift_zero, wf1, sh1, ar1, substs] | succ _ => simp [lift, wf1, sh1, ar1, substs]
          refine .cons hSub' hpWf ?_ ?_ (by rw [hWf_eq1]; exact hsupf_eq12) hpu (by rw [hWf_eq1, hvu_supf]; exact hRsupf12)
          · rw [lift_substs_zero, lift_substs_zero]; exact liftCongTy_ext hClosed hExt hwf' (.ofSort hWfEq)
          · rw [lift_substs_zero, lift_substs_zero]; exact relTyInf_weaken hClosed hExt hwf' hRWf
        obtain ⟨hpm_supf, hm_supf_eq, hRm_supf⟩ := hRm hSubM_supf
        rw [← subst_lift_substs_up m1 _ k' γ1, ← subst_lift_substs_up m2 _ k' γ2] at hm_supf_eq hRm_supf
        have hRm_supf11 := relTyInf_left_refl hClosed hpm_supf hRm_supf
        -- Bridge `DefEq.iotaWf` with `ih1_std ≡ ih1` and `ih2_std ≡ ih2` via `SubstConv`
        have hmkStSub : ∀ {sh' ar' m' st' x' cs' ihA ihB : Expr} {lm' : Level},
            HasType env ctx' sh' (.sort l) →
            HasType env (ctx'.push sh') ar' .nat →
            HasType env (ctx'.push (.wf l sh' ar')) m' (.sort lm') →
            HasType env ctx' x' sh' →
            HasType env ctx' cs' (mkVec l (.wf l sh' ar') (subst ar' x')) →
            DefEq env ctx' (.pi (mkFin (subst ar' x'))
              (subst (lift m' 1 1) (mkNth l (lift (.wf l sh' ar') 1 0) (lift (subst ar' x') 1 0) (lift cs' 1 0) (.var 0)))) ihA ihB →
            HasType env
              (((ctx'.push sh').push (mkVec l (lift (.wf l sh' ar') 1 0) ar')).push
                (.pi (mkFin (lift ar' 1 0))
                  (subst (lift m' 3 1) (mkNth l (lift (.wf l sh' ar') 3 0) (lift ar' 2 0) (.var 1) (.var 0)))))
              st' (subst (lift m' 3 1) (.supf l (lift sh' 3 0) (lift ar' 3 1) (.var 2) (.var 1))) →
            DefEq env ctx' (subst m' (.supf l sh' ar' x' cs')) (subst3 st' x' cs' ihA) (subst3 st' x' cs' ihB) := by
          intro sh' ar' m' st' x' cs' ihA ihB lm' hS hA hM hX hC hihAB hSt
          have hsc0 : SubstConv env ctx' ctx' Expr.var Expr.var := SubstConv.id hClosed hwf'
          have hsc1 : SubstConv env ctx' (ctx'.push sh') (consSubst x' Expr.var) (consSubst x' Expr.var) :=
            .cons hsc0 (by rw [substs_var]; exact .refl hX)
          have hsc2 : SubstConv env ctx' ((ctx'.push sh').push (mkVec l (lift (.wf l sh' ar') 1 0) ar'))
              (consSubst cs' (consSubst x' Expr.var)) (consSubst cs' (consSubst x' Expr.var)) := by
            refine .cons hsc1 ?_
            have hsub : substs (mkVec l (lift (.wf l sh' ar') 1 0) ar') (consSubst x' Expr.var) =
                mkVec l (.wf l sh' ar') (subst ar' x') := by
              rw [substs_mkVec, substs_lift, ← subst_eq_substs]
              have hfn : (fun i => if i ≥ 0 then consSubst x' Expr.var (i + 1) else consSubst x' Expr.var i) = Expr.var := by
                funext i; simp [consSubst]
              rw [hfn, substs_var]
            rw [hsub]; exact .refl hC
          have hsc3 : SubstConv env ctx'
              (((ctx'.push sh').push (mkVec l (lift (.wf l sh' ar') 1 0) ar')).push
                (.pi (mkFin (lift ar' 1 0))
                  (subst (lift m' 3 1) (mkNth l (lift (.wf l sh' ar') 3 0) (lift ar' 2 0) (.var 1) (.var 0)))))
              (consSubst ihA (consSubst cs' (consSubst x' Expr.var)))
              (consSubst ihB (consSubst cs' (consSubst x' Expr.var))) := by
            refine .cons hsc2 ?_
            have hsub : substs (.pi (mkFin (lift ar' 1 0))
                (subst (lift m' 3 1) (mkNth l (lift (.wf l sh' ar') 3 0) (lift ar' 2 0) (.var 1) (.var 0))))
                (consSubst cs' (consSubst x' Expr.var)) =
                .pi (mkFin (subst ar' x'))
                  (subst (lift m' 1 1) (mkNth l (lift (.wf l sh' ar') 1 0) (lift (subst ar' x') 1 0) (lift cs' 1 0) (.var 0))) := by
              simp only [substs, substs_mkFin, substs_lift, substs_subst, substs_mkNth]
              congr 1
              · congr 1
                have hfn : (fun i => if i ≥ 0 then consSubst cs' (consSubst x' Expr.var) (i + 1)
                    else consSubst cs' (consSubst x' Expr.var) i) = consSubst x' Expr.var := by
                  funext i; simp [consSubst]
                rw [hfn, ← subst_eq_substs]
              · have hfn1 : (fun i => if i ≥ 1 then upSubst (upSubst (consSubst cs' (consSubst x' Expr.var))) (i + 3)
                    else upSubst (upSubst (consSubst cs' (consSubst x' Expr.var))) i) = liftSubstAt 1 1 Expr.var := by
                  funext i; cases i with
                  | zero => simp [upSubst, consSubst, liftSubstAt, lift]
                  | succ j => simp [upSubst, consSubst, liftSubst, liftSubstAt, lift]
                rw [hfn1, ← lift_substs, substs_var]
                congr 1
                have hfnW : (fun i => if i ≥ 0 then upSubst (consSubst cs' (consSubst x' Expr.var)) (i + 3)
                    else upSubst (consSubst cs' (consSubst x' Expr.var)) i) = liftSubst 1 Expr.var := by
                  funext i; simp [upSubst, consSubst, liftSubst]
                have hfnW1 : upSubst (liftSubst 1 Expr.var) = liftSubstAt 1 1 Expr.var := by
                  funext i; cases i with
                  | zero => simp [upSubst, consSubst, liftSubstAt, lift]
                  | succ j => simp [upSubst, consSubst, liftSubst, liftSubstAt, lift]
                have hfnA : (fun i => if i ≥ 0 then upSubst (consSubst cs' (consSubst x' Expr.var)) (i + 2)
                    else upSubst (consSubst cs' (consSubst x' Expr.var)) i) = liftSubst 1 (consSubst x' Expr.var) := by
                  funext i; cases i with | zero => simp [upSubst, consSubst, liftSubst] | succ j => simp [upSubst, consSubst, liftSubst]
                rw [hfnW, hfnW1, hfnA, lift_substs_zero, ← lift_substs, substs_var, substs_var,
                    lift_substs_zero, ← subst_eq_substs]
                simp only [upSubst, consSubst]; rfl
            rw [hsub]; exact hihAB
          have hres := substs_defEq hClosed hsc3 (.refl hSt)
          have hsub_res : substs (subst (lift m' 3 1) (.supf l (lift sh' 3 0) (lift ar' 3 1) (.var 2) (.var 1)))
              (consSubst ihA (consSubst cs' (consSubst x' Expr.var))) = subst m' (.supf l sh' ar' x' cs') := by
            rw [substs_subst, substs_lift]
            have hfn : (fun i => if i ≥ 1 then upSubst (consSubst ihA (consSubst cs' (consSubst x' Expr.var))) (i + 3)
                else upSubst (consSubst ihA (consSubst cs' (consSubst x' Expr.var))) i) = Expr.var := by
              funext i; cases i with
              | zero => simp [upSubst, consSubst]
              | succ j => simp [upSubst, consSubst, liftSubst, lift]
            rw [hfn, substs_var]
            simp only [substs, consSubst]; congr 1
            rw [substs_lift, substs_lift]
            have hsh_f : (fun i => if i ≥ 0 then consSubst ihA (consSubst cs' (consSubst x' Expr.var)) (i + 3)
                else consSubst ihA (consSubst cs' (consSubst x' Expr.var)) i) = Expr.var := by
              funext i; simp [consSubst]
            rw [hsh_f, hfn, substs_var, substs_var]
          let ctxSt := (((ctx'.push sh').push (mkVec l (lift (.wf l sh' ar') 1 0) ar')).push
            (.pi (mkFin (lift ar' 1 0))
              (subst (lift m' 3 1) (mkNth l (lift (.wf l sh' ar') 3 0) (lift ar' 2 0) (.var 1) (.var 0)))))
          have hwfSt : CtxWF env ctxSt := hasType_ctxWF hSt
          have htarget_is : IsType env ctxSt
              (subst (lift m' 3 1) (.supf l (lift sh' 3 0) (lift ar' 3 1) (.var 2) (.var 1))) := by
            have hExt3 : ExtCtx ctx' 3 ctxSt := .push _ (.push _ (.push _ .zero))
            have hS3 : HasType env ctxSt (lift sh' 3 0) (.sort l) := by simpa [lift] using weaken_ext hClosed hExt3 hwfSt hS
            have hA3 : HasType env (ctxSt.push (lift sh' 3 0)) (lift ar' 3 1) .nat := by simpa [lift] using weaken_ext_under1 hClosed hExt3 hwfSt hA
            have hM3 : HasType env (ctxSt.push (.wf l (lift sh' 3 0) (lift ar' 3 1))) (lift m' 3 1) (.sort lm') := by
              have h := weaken_ext_under1 hClosed hExt3 hwfSt hM
              have hl' : lift (.wf l sh' ar') 3 0 = .wf l (lift sh' 3 0) (lift ar' 3 1) := rfl
              rw [hl'] at h; simpa [lift] using h
            have hv2 : HasType env ctxSt (.var 2) (lift sh' 3 0) :=
              .var hwfSt (by
                rw [ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]
                simp only [Option.map_some]
                rw [lift_lift sh' 1 1 0 0 (by omega) (by omega), lift_lift sh' 2 1 0 0 (by omega) (by omega)])
            have hv1 : HasType env ctxSt (.var 1) (mkVec l (.wf l (lift sh' 3 0) (lift ar' 3 1)) (subst (lift ar' 3 1) (.var 2))) := by
              have hlk : HasType env ctxSt (.var 1) (lift (lift (mkVec l (lift (.wf l sh' ar') 1 0) ar') 1 0) 1 0) :=
                .var hwfSt (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
              have hty_eq : lift (lift (mkVec l (lift (.wf l sh' ar') 1 0) ar') 1 0) 1 0 =
                  mkVec l (.wf l (lift sh' 3 0) (lift ar' 3 1)) (subst (lift ar' 3 1) (.var 2)) := by
                rw [lift_lift _ 1 1 0 0 (by omega) (by omega), lift_mkVec,
                    lift_lift (.wf l sh' ar') 1 2 0 0 (by omega) (by omega)]
                congr 1
                rw [subst_eq_substs, substs_lift, show lift ar' 2 0 = substs ar' (liftSubst 2 Expr.var) from by rw [lift_substs_zero, substs_var]]
                apply congrArg (substs ar'); funext i; cases i with
                | zero => simp [consSubst, liftSubst, lift]
                | succ j => simp [consSubst, liftSubst, lift]
              rwa [hty_eq] at hlk
            have hsupf3 : HasType env ctxSt (.supf l (lift sh' 3 0) (lift ar' 3 1) (.var 2) (.var 1)) (.wf l (lift sh' 3 0) (lift ar' 3 1)) :=
              .supf hl hS3 hA3 hv2 hv1
            exact (by simpa [subst, substAt] using subst_hasType hClosed hM3 hsupf3 : HasType env ctxSt _ (.sort lm')).isType
          have hres' := hres htarget_is
          rw [hsub_res, ← subst3_eq_substs, ← subst3_eq_substs] at hres'
          exact hres'
        have hst1_sub_ih := hmkStSub hSh1' hAr1' hm1' hx1 hcs1 hih1_std_eq hst1'
        have hst2_sub_ih := hmkStSub hSh2' hAr2' hm2' (.conv hx2 (.ofSort hShEq')) (.conv hcs2 (.ofSort hvec12)) hih2_std_eq hst2'
        have heq1 : DefEq env ctx' (subst (lift m1' k' 1) (.supf l (lift sh1 k' 0) (lift ar1 k' 1) x1 cs1))
            (.elimWf (lift m1' k' 1) (lift st1' k' 3) u1) (subst3 (lift st1' k' 3) x1 cs1 ih1) := by
          have h1 := DefEq.congElimWf hl hSh1' hAr1' hu1_supf (.refl hm1') (.refl hst1')
            (.conv (.elimWf hsupf1_ty hm1' hst1') (substValCongTy hClosed hm1'.isType (.symm hu1_supf)))
          exact .trans (.trans (.conv h1 (substValCongTy hClosed hm1'.isType hu1_supf))
            (.iotaWf hl hSh1' hAr1' hx1 hcs1 hm1' hst1')) hst1_sub_ih
        have heq2 : DefEq env ctx' (subst (lift m1' k' 1) (.supf l (lift sh1 k' 0) (lift ar1 k' 1) x1 cs1))
            (.elimWf (lift m2' k' 1) (lift st2' k' 3) u2) (subst3 (lift st2' k' 3) x2 cs2 ih2) := by
          have h2 := DefEq.congElimWf hl hSh2' hAr2' hu2_supf (.refl hm2') (.refl hst2')
            (.conv (.elimWf hsupf2_ty hm2' hst2') (substValCongTy hClosed hm2'.isType (.symm hu2_supf)))
          have h2' : DefEq env ctx' (subst (lift m2' k' 1) (.supf l (lift sh2 k' 0) (lift ar2 k' 1) x2 cs2))
              (.elimWf (lift m2' k' 1) (lift st2' k' 3) u2) (subst3 (lift st2' k' 3) x2 cs2 ih2) :=
            .trans (.trans (.conv h2 (substValCongTy hClosed hm2'.isType hu2_supf))
              (.iotaWf hl hSh2' hAr2' (.conv hx2 (.ofSort hShEq')) (.conv hcs2 (.ofSort hvec12)) hm2' hst2'))
              hst2_sub_ih
          exact .conv h2' (.symm hm_supf_eq)
        have hL := relTmInf_reduces_left hClosed hpstV hRm_supf11
          ((Reduces.congElimWf hr1.1).trans (.single .iotaWf)) heq1 hstV_eq hRstV
        have hLR := relTmInf_reduces_right hClosed hpm_supf hpstV hRm_supf11
          ((Reduces.congElimWf hr2.1).trans (.single .iotaWf)) heq2 (.trans heq1 hstV_eq) hL
        -- Convert from `subst m1' (.supf ... x1 cs1)` to `subst m1' u1`
        have hRsupf_u1 : RelTmInf env ctx' wf1 (.supf l (lift sh1 k' 0) (lift ar1 k' 1) x1 cs1) u1 vu := by
          rw [hvu_supf]; apply relTmInf_supf_iff.mpr
          intro k2 ctx2 hExt2 hwf2 l' sh' ar' hred2
          have hliftWf : lift wf1 k2 0 = .wf l (lift (lift sh1 k' 0) k2 0) (lift (lift ar1 k' 1) k2 1) := by
            cases k2 with | zero => simp [lift_zero, wf1] | succ _ => simp [lift, wf1]
          have hred2' := hred2.1; rw [hliftWf] at hred2'
          have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred2' (.refl _)
          injection hdet with hl' hs' ha'; rcases hl'.symm with rfl; subst hs'; subst ha'
          have hls1 : lift (.supf l (lift sh1 k' 0) (lift ar1 k' 1) x1 cs1) k2 0 =
              .supf l (lift (lift sh1 k' 0) k2 0) (lift (lift ar1 k' 1) k2 1) (lift x1 k2 0) (lift cs1 k2 0) := by
            cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift]
          have hls2 : lift (.supf l s1' ar1' x1 cs1) k2 0 =
              .supf l (lift s1' k2 0) (lift ar1' k2 1) (lift x1 k2 0) (lift cs1 k2 0) := by
            cases k2 with | zero => simp [lift_zero] | succ _ => simp [lift]
          have hsupf1_2 : HasType env ctx2 (.supf l (lift (lift sh1 k' 0) k2 0) (lift (lift ar1 k' 1) k2 1) (lift x1 k2 0) (lift cs1 k2 0))
              (.wf l (lift (lift sh1 k' 0) k2 0) (lift (lift ar1 k' 1) k2 1)) := by
            have h := weaken_ext hClosed hExt2 hwf2 hsupf1_ty; rwa [hls1, hliftWf] at h
          have hr1w : TypedReduces env ctx2 (.wf l (lift (lift sh1 k' 0) k2 0) (lift (lift ar1 k' 1) k2 1))
              (lift u1 k2 0) (.supf l (lift s1' k2 0) (lift ar1' k2 1) (lift x1 k2 0) (lift cs1 k2 0)) := by
            have h := typedReduces_weaken hClosed hExt2 hwf2 hr1; rwa [hliftWf, hls2] at h
          have hRSh11 : RelTyInf env ctx' (lift sh1 k' 0) (lift sh1 k' 0) (eval env ρ shape) :=
            relTyInf_weaken hClosed hExt hwf' (relTyInf_left_refl hClosed hpSh hRSh)
          have hRx11 := relTmInf_left_refl hClosed hpSh hpva hRSh11 hxEq hRx
          have hRVec11 : RelTyInf env ctx' (mkVec l wf1 nA1) (mkVec l wf1 nA1)
              (vecD l (eval env ρ (.wf l shape arity)) (eval env (consEnv va ρ) arity)) := by
            have h := relTyInf_left_refl hClosed hpVec_ev hRVec_12; rwa [hvec_ev] at h
          have hRcs11 := relTmInf_left_refl hClosed (by rw [pTy_vecD, hpWf]) hpvcs hRVec11 hcsEq hRcs
          have hlift_vec : lift (mkVec l wf1 nA1) k2 0 =
              mkVec l (.wf l (lift (lift sh1 k' 0) k2 0) (lift (lift ar1 k' 1) k2 1))
                (subst (lift (lift ar1 k' 1) k2 1) (lift x1 k2 0)) := by
            rw [lift_mkVec, hliftWf, lift_subst_zero]
          have hpN : pD natD (eval env (consEnv va ρ) arity) = eval env (consEnv va ρ) arity :=
            hpAr_all (envSat_cons hSub.envSat hpva)
          have hlen_le : Dom.le (vecLenD vcs) (eval env (consEnv va ρ) arity) := by
            rw [← hpvcs]; exact vecLenD_pD_vecD_le l (eval env ρ (.wf l shape arity)) (eval env (consEnv va ρ) arity) vcs
          have hRn11 : RelTmInf env ctx2 .nat (subst (lift (lift ar1 k' 1) k2 1) (lift x1 k2 0))
              (subst (lift (lift ar1 k' 1) k2 1) (lift x1 k2 0)) (vecLenD vcs) := by
            have h := relTmInf_left_refl hClosed pTy_nat hpN
              (relTyInf_nat_iff.mpr ⟨⟨.refl _, .ofSort (.refl (.nat hwf2))⟩, ⟨.refl _, .ofSort (.refl (.nat hwf2))⟩⟩)
              (by simpa [lift] using liftCong_ext hClosed hExt2 hwf2 hnA12)
              (by simpa [lift] using relTmInf_weaken hClosed hExt2 hwf2 hRnA12)
            rw [lift_subst_zero] at h; exact relTmInf_mono hlen_le h
          have hRn1'_w : RelTmInf env ctx2 .nat (subst (lift ar1' k2 1) (lift x1 k2 0))
              (subst (lift (lift ar1 k' 1) k2 1) (lift x1 k2 0)) (vecLenD vcs) := by
            have h := relTmInf_weaken hClosed hExt2 hwf2 hrn1'
            have hlnat : lift .nat k2 0 = .nat := by cases k2 with | zero => simp [lift_zero] | succ _ => rfl
            rw [hlnat, lift_subst_zero, lift_subst_zero] at h; exact h
          rw [hls1]
          exact ⟨_, _, lift x1 k2 0, lift cs1 k2 0, _, _, lift x1 k2 0, lift cs1 k2 0,
            ⟨.refl _, .refl hsupf1_2⟩, hr1w,
            .refl (weaken_ext hClosed hExt2 hwf2 hx1),
            by have h := DefEq.refl (weaken_ext hClosed hExt2 hwf2 hcs1); rwa [hlift_vec] at h,
            .refl (by simpa [lift] using weaken_ext hClosed hExt2 hwf2 hSh1'),
            .refl (by simpa [lift] using weaken_ext_under1 hClosed hExt2 hwf2 hAr1'),
            by simpa [lift] using liftCong_ext hClosed hExt2 hwf2 hs1'_eq,
            by simpa [lift] using liftCong_ext_under1 hClosed hExt2 hwf2 har1'_eq,
            hRn11, hRn1'_w,
            relTmInf_weaken hClosed hExt2 hwf2 hRx11,
            by have h := relTmInf_weaken hClosed hExt2 hwf2 hRcs11; rwa [hlift_vec] at h⟩
        have hSubM_u1 : RelSubst env ctx' (Γ.push (.wf l shape arity)) (consEnv vu ρ)
            (consSubst (.supf l (lift sh1 k' 0) (lift ar1 k' 1) x1 cs1) (liftSubst k' γ1))
            (consSubst u1 (liftSubst k' γ1)) := by
          have hWf_eq1 : substs (.wf l shape arity) (liftSubst k' γ1) = wf1 := by
            rw [lift_substs_zero]; cases k' with | zero => simp [lift_zero, wf1, sh1, ar1, substs] | succ _ => simp [lift, wf1, sh1, ar1, substs]
          refine .cons (hSub'.left_refl hClosed) hpWf ?_ ?_ (by rw [hWf_eq1]; exact .symm hu1_supf) hpu (by rw [hWf_eq1]; exact hRsupf_u1)
          · rw [lift_substs_zero]; exact liftCongTy_ext hClosed hExt hwf' (DefEqTy.ofSort hWfEq).isType_left
          · rw [lift_substs_zero]; exact relTyInf_weaken hClosed hExt hwf' (relTyInf_left_refl hClosed hpWf hRWf)
        have hRm_u1 : RelTyInf env ctx'
            (subst (lift m1' k' 1) (.supf l (lift sh1 k' 0) (lift ar1 k' 1) x1 cs1))
            (subst (lift m1' k' 1) u1) (eval env (consEnv vu ρ) m1) := by
          have h1 := (hRm hSubM_u1).2.2; have h2 := (hRm (hSubM_u1.right_refl hClosed)).2.2
          rw [← subst_lift_substs_up m1 _ k' γ1, ← subst_lift_substs_up m2 _ k' γ1] at h1 h2
          exact relTyInf_trans hClosed hpm_supf h1 (relTyInf_symm hClosed hpm_supf h2)
        exact relTmInf_conv hClosed hpm_supf hpstV hRm_u1
          (.conv (hcong hExt hwf' huEq) (substValCongTy hClosed hm1'.isType hu1_supf)) hLR
      | _ => dsimp only; exact relTmInf_bot _ _ _ _ _
    | _ => dsimp only; exact relTmInf_bot _ _ _ _ _

-- ============================================================================
-- Section 3b: Right-Step Closure, Eta Helpers, and Iota-RHS Substitution Lemmas
-- ============================================================================

private theorem reduces_step_of_nf {env : Env} {a b v : Expr}
    (hnf : ∀ w, ¬ Step env v w) (hstep : Step env a b) (hred : Reduces env a v) :
    Reduces env b v := by
  cases hred with
  | refl => exact False.elim (hnf b hstep)
  | step hs hr =>
    have heq := step_det hstep hs
    subst heq; exact hr

private theorem typedReduces_step {env : Env} {ctx : Ctx} {T a b v : Expr}
    (hnf : ∀ w, ¬ Step env v w) (hstep : Step env a b) (heq : DefEq env ctx T a b)
    (hr : TypedReduces env ctx T a v) : TypedReduces env ctx T b v :=
  ⟨reduces_step_of_nf hnf hstep hr.1, .trans (.symm heq) hr.2⟩

private theorem typedReducesTy_step {env : Env} {ctx : Ctx} {A B V : Expr}
    (hnf : ∀ w, ¬ Step env V w) (hstep : Step env A B) (heq : DefEqTy env ctx A B)
    (hr : TypedReducesTy env ctx A V) : TypedReducesTy env ctx B V :=
  ⟨reduces_step_of_nf hnf hstep hr.1, .trans (.symm heq) hr.2⟩

private theorem typedReducesToZero_step {env : Env} {ctx : Ctx} {a b : Expr}
    (hstep : Step env a b) (heq : DefEq env ctx .nat a b)
    (hr : TypedReducesToZero env ctx a) : TypedReducesToZero env ctx b := by
  refine ⟨?_, .trans (.symm heq) hr.2⟩
  rcases hr.1 with h | h
  · exact Or.inl (reduces_step_of_nf (fun _ hs => by cases hs) hstep h)
  · exact Or.inr (reduces_step_of_nf (fun _ hs => by cases hs) hstep h)

private theorem typedReducesToSucc_step {env : Env} {ctx : Ctx} {a b k : Expr}
    (hstep : Step env a b) (heq : DefEq env ctx .nat a b)
    (hr : TypedReducesToSucc env ctx a k) : TypedReducesToSucc env ctx b k := by
  refine ⟨?_, .trans (.symm heq) hr.2⟩
  rcases hr.1 with h | ⟨m, hm0, h, hk⟩
  · exact Or.inl (reduces_step_of_nf (fun _ hs => by cases hs) hstep h)
  · exact Or.inr ⟨m, hm0, reduces_step_of_nf (fun _ hs => by cases hs) hstep h, hk⟩

private theorem relTyInf_step_right {env : Env} (_hClosed : EnvClosed env) {ctx : Ctx}
    {A B B' : Expr} {tv : D}
    (hstep : Step env B B') (hBeq : DefEqTy env ctx B B')
    (hR : RelTyInf env ctx A B tv) : RelTyInf env ctx A B' tv := by
  intro n; cases n with
  | zero => trivial
  | succ m =>
    have hRm := hR (m + 1)
    cases hv : tv.val (m + 1) with
    | bot => trivial
    | atom t =>
      rw [hv] at hRm
      cases t with
      | sort l => exact ⟨hRm.1, typedReducesTy_step (fun _ h => by cases h) hstep hBeq hRm.2⟩
      | unit l => exact ⟨hRm.1, typedReducesTy_step (fun _ h => by cases h) hstep hBeq hRm.2⟩
      | empty l => exact ⟨hRm.1, typedReducesTy_step (fun _ h => by cases h) hstep hBeq hRm.2⟩
      | sEmpty l => exact ⟨hRm.1, typedReducesTy_step (fun _ h => by cases h) hstep hBeq hRm.2⟩
      | nat => exact ⟨hRm.1, typedReducesTy_step (fun _ h => by cases h) hstep hBeq hRm.2⟩
      | sEq => trivial
      | zero => exact hRm
    | tag1 t a =>
      cases t with
      | squash =>
        rw [hv] at hRm; obtain ⟨a1, a2, hr1, hr2, he12, hra⟩ := hRm
        exact ⟨a1, a2, hr1, typedReducesTy_step (fun _ h => by cases h) hstep hBeq hr2, he12, hra⟩
      | _ => rw [hv] at hRm; exact hRm
    | sum a b =>
      rw [hv] at hRm; obtain ⟨a1, b1, a2, b2, hr1, hr2, hAB, he1, he2, hra, hrb⟩ := hRm
      exact ⟨a1, b1, a2, b2, hr1, typedReducesTy_step (fun _ h => by cases h) hstep hBeq hr2, .trans hAB hBeq, he1, he2, hra, hrb⟩
    | tri t a x y =>
      cases t with
      | id =>
        rw [hv] at hRm; obtain ⟨a1, x1, y1, a2, x2, y2, hr1, hr2, hAB, he1, he2, he3, hra, hrx, hry⟩ := hRm
        exact ⟨a1, x1, y1, a2, x2, y2, hr1, typedReducesTy_step (fun _ h => by cases h) hstep hBeq hr2, .trans hAB hBeq, he1, he2, he3, hra, hrx, hry⟩
      | supf => rw [hv] at hRm; exact hRm
    | fam t a b =>
      cases t with
      | pi | sigma =>
        rw [hv] at hRm; obtain ⟨d1, c1, d2, c2, hr1, hr2, hAB, he1, he2, hra, hrb⟩ := hRm
        exact ⟨d1, c1, d2, c2, hr1, typedReducesTy_step (fun _ h => by cases h) hstep hBeq hr2, .trans hAB hBeq, he1, he2, hra, hrb⟩
      | w =>
        rw [hv] at hRm; obtain ⟨s1, p1, s2, p2, hr1, hr2, hAB, he1, he2, hwPi, hdp, hra, hrb⟩ := hRm
        exact ⟨s1, p1, s2, p2, hr1, typedReducesTy_step (fun _ h => by cases h) hstep hBeq hr2, .trans hAB hBeq, he1, he2, hwPi, hdp, hra, hrb⟩
      | wf l =>
        rw [hv] at hRm; obtain ⟨s1, n1, s2, n2, hl, hr1, hr2, he1, he2, hra, hrb⟩ := hRm
        exact ⟨s1, n1, s2, n2, hl, hr1, typedReducesTy_step (fun _ h => by cases h) hstep hBeq hr2, he1, he2, hra, hrb⟩
      | sup => rw [hv] at hRm; exact hRm
    | lam _ _ | pair _ _ _ => rw [hv] at hRm; exact hRm

private theorem relTmInf_step_right_k {env : Env} (hClosed : EnvClosed env) :
    ∀ k {ctx : Ctx} {T t1 t2 t2' : Expr} {tv v : D},
      pTy tv = tv →
      RelTyInf env ctx T T tv →
      DefEq env ctx T t1 t2 →
      Step env t2 t2' → DefEq env ctx T t2 t2' →
      RelTmInf env ctx T t1 t2 v →
      RelTmInf env ctx T t1 t2' ((pD_k k).fn (tv, v))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => relTmInf_bot _ _ _ _ _
  | k + 1, ctx, T, t1, t2, t2', tv, v, hpT, hTT, hEq12, hstep, heq, h12 => by
    have htv_eq : tv = foldD (unfoldD tv) := (foldD_unfoldD tv).symm
    have hv_eq : v = foldD (unfoldD v) := (foldD_unfoldD v).symm
    simp only [pD_k, pDStep]
    cases htv : unfoldD tv with
    | bot => exact relTmInf_bot _ _ _ _ _
    | atom t =>
      cases t with
      | sort l =>
        have htvs : tv = sortD l := by rw [htv_eq, htv]; rfl
        rw [htvs] at hTT
        have hred := (relTyInf_sort_iff.mp hTT).1
        have hBeq : DefEqTy env ctx t2 t2' := .ofSort (.conv heq hred.2)
        have hle_pTy : Dom.le ((pTyStep (pD_k k)).fn v) (pTy v) := by
          have h := Dom.le_sup (fun j => (pD_k j).fn (sortD 0, v)) (fun j => pD_k_mono_k j (sortD 0, v)) (k + 1)
          simpa [pTy, pD, pDHom, ContHom.sup, pD_k, pDStep, sortD, unfold_fold] using h
        have hpV_pTy : pTy (pTy v) = pTy v := pD_idem (sortD 0) v
        have h12_pTy : RelTmInf env ctx T t1 t2 (pTy v) := relTmInf_mono (pD_defl (sortD 0) v) h12
        have hty_step := relTyInf_step_right hClosed hstep hBeq ((relTmInf_iff_relTyInf_of_pTy hpV_pTy).mp h12_pTy)
        exact relTmInf_mono hle_pTy ((relTmInf_iff_relTyInf_of_pTy hpV_pTy).mpr hty_step)
      | nat =>
        simp only [pNatStep, elimNatStep, tag1Hom, ContHom.comp, ContHom.pair, ContHom.const, ContHom.id, ContHom.fst, ContHom.snd]
        have htvn : tv = natD := by rw [htv_eq, htv]; rfl
        rw [htvn] at hTT
        have hred := (relTyInf_nat_iff.mp hTT).1
        have heq_nat : DefEq env ctx .nat t2 t2' := .conv heq hred.2
        cases hv : unfoldD v with
        | atom tx =>
          cases tx with
          | zero =>
            have hvv : v = zeroD := by rw [hv_eq, hv]; rfl
            rw [hvv] at h12
            exact relTmInf_zero_iff.mpr ⟨(relTmInf_zero_iff.mp h12).1,
              typedReducesToZero_step hstep heq_nat (relTmInf_zero_iff.mp h12).2⟩
          | _ => exact relTmInf_bot _ _ _ _ _
        | tag1 tx vn =>
          cases tx with
          | succ =>
            have hvv : v = succD vn := by rw [hv_eq, hv]; rfl
            rw [hvv] at h12
            obtain ⟨k1, k2, hr1, hr2, he12, hrk⟩ := relTmInf_succ_iff.mp h12
            exact relTmInf_succ_iff.mpr ⟨k1, k2, hr1, typedReducesToSucc_step hstep heq_nat hr2, he12,
              relTmInf_mono (pD_k_defl k natD vn) hrk⟩
          | _ => exact relTmInf_bot _ _ _ _ _
        | _ => exact relTmInf_bot _ _ _ _ _
      | _ => exact relTmInf_bot _ _ _ _ _
    | sum a b =>
      simp only [pSumStep, caseHom, tag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd]
      cases hv : unfoldD v with
      | tag1 tx z =>
        cases tx with
        | inl =>
          have hvv : v = inlD z := by rw [hv_eq, hv]; rfl
          rw [hvv] at h12
          apply relTmInf_inl_iff.mpr
          intro k' ctx' hExt hwf lTy rTy hred
          obtain ⟨a1, b1, x1, a2, b2, x2, hr1, hr2, he12, hrx⟩ := relTmInf_inl_iff.mp h12 hExt hwf lTy rTy hred
          exact ⟨a1, b1, x1, a2, b2, x2, hr1,
            typedReduces_step (fun _ h => by cases h) (step_lift hClosed k' 0 hstep) (.conv (liftCong_ext hClosed hExt hwf heq) hred.2) hr2,
            he12, relTmInf_mono (pD_k_defl k a z) hrx⟩
        | inr =>
          have hvv : v = inrD z := by rw [hv_eq, hv]; rfl
          rw [hvv] at h12
          apply relTmInf_inr_iff.mpr
          intro k' ctx' hExt hwf lTy rTy hred
          obtain ⟨a1, b1, x1, a2, b2, x2, hr1, hr2, he12, hrx⟩ := relTmInf_inr_iff.mp h12 hExt hwf lTy rTy hred
          exact ⟨a1, b1, x1, a2, b2, x2, hr1,
            typedReduces_step (fun _ h => by cases h) (step_lift hClosed k' 0 hstep) (.conv (liftCong_ext hClosed hExt hwf heq) hred.2) hr2,
            he12, relTmInf_mono (pD_k_defl k b z) hrx⟩
        | _ => exact relTmInf_bot _ _ _ _ _
      | _ => exact relTmInf_bot _ _ _ _ _
    | tri t a x y =>
      cases t with
      | id =>
        simp only [pIdStep, matchTag1Hom, tag1Hom, ContHom.comp, ContHom.pair, ContHom.fst, ContHom.snd, meetDHom]
        cases hv : unfoldD v with
        | tag1 tx z =>
          cases tx with
          | refl =>
            have hvv : v = reflD z := by rw [hv_eq, hv]; rfl
            rw [hvv] at h12
            apply relTmInf_refl_iff.mpr
            intro k' ctx' hExt hwf aTy lTy rTy hred
            obtain ⟨t1', u1, t2', u2, hr1, hr2, he12, hlx, hry, hru, hrl, hrr⟩ := relTmInf_refl_iff.mp h12 hExt hwf aTy lTy rTy hred
            have hle := Dom.le_trans (pD_k_defl k a (meetD z (meetD x y))) (meetD_le_left z _)
            exact ⟨t1', u1, t2', u2, hr1,
              typedReduces_step (fun _ h => by cases h) (step_lift hClosed k' 0 hstep) (.conv (liftCong_ext hClosed hExt hwf heq) hred.2) hr2,
              he12, hlx, hry, relTmInf_mono hle hru, relTmInf_mono hle hrl, relTmInf_mono hle hrr⟩
          | _ => exact relTmInf_bot _ _ _ _ _
        | _ => exact relTmInf_bot _ _ _ _ _
      | supf => exact relTmInf_bot _ _ _ _ _
    | fam t a b =>
      cases t with
      | pi =>
        have htvp : tv = piD a b := by rw [htv_eq, htv]; rfl
        rw [htvp] at hTT hpT
        have hp_a : pTy a = a := by
          rw [pTy_pi] at hpT
          have h := congrArg (fun d => match unfoldD d with | .fam .pi x _ => x | _ => botD) hpT
          simp only [piD, unfold_fold] at h; exact h
        have hp_b : ∀ w, pTy (b.fn w) = b.fn w := fun w => by
          rw [pTy_pi] at hpT
          have h1 := congrArg (fun d => match unfoldD d with | .fam .pi _ f => f.fn w | _ => botD) hpT
          simp only [piD, unfold_fold, ContHom.comp, ContHom.pair, ContHom.const, ContHom.curryLeft, hp_a] at h1
          change pTy (b.fn (pD a w)) = b.fn w at h1
          rw [← h1]
          exact pD_idem (sortD 0) (b.fn (pD a w))
        obtain ⟨d1, c1, d2, c2, hr1, hr2, _, _, hcEq, _, hrb⟩ := relTyInf_pi_iff.mp hTT
        have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr2.1
        injection hdet with hd hc; subst hd; subst hc
        apply relTmInf_lam_iff.mpr
        intro k' ctx' hExt hwf d c hred u1 u2 w hu hru
        have hrw := typedReducesTy_weaken hClosed hExt hwf hr1
        have hlift : lift (.pi d1 c1) k' 0 = .pi (lift d1 k' 0) (lift c1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
        rw [hlift] at hrw
        have hdet' := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred.1 hrw.1
        injection hdet' with hd' hc'; subst hd'; subst hc'
        have hp_bw : pTy (b.fn ((pD_k k).fn (a, w))) = b.fn ((pD_k k).fn (a, w)) := hp_b _
        have hTT_cod12 : RelTyInf env ctx' (subst (lift c1 k' 1) u1) (subst (lift c1 k' 1) u2) (b.fn ((pD_k k).fn (a, w))) :=
          hrb hExt hwf u1 u2 ((pD_k k).fn (a, w)) hu (relTmInf_mono (pD_k_defl k a w) hru)
        have hTT_cod := relTyInf_left_refl hClosed hp_bw hTT_cod12
        have heq_pi : DefEq env ctx' (.pi (lift d1 k' 0) (lift c1 k' 1)) (lift t2 k' 0) (lift t2' k' 0) :=
          .conv (liftCong_ext hClosed hExt hwf heq) hred.2
        have hEq12_pi : DefEq env ctx' (.pi (lift d1 k' 0) (lift c1 k' 1)) (lift t1 k' 0) (lift t2 k' 0) :=
          .conv (liftCong_ext hClosed hExt hwf hEq12) hred.2
        have hc1_is : IsType env (ctx'.push (lift d1 k' 0)) (lift c1 k' 1) :=
          liftCongTy_ext_under1 hClosed hExt hwf hcEq
        have heq_app : DefEq env ctx' (subst (lift c1 k' 1) u1) (.app (lift t2 k' 0) u2) (.app (lift t2' k' 0) u2) := by
          have hu2 := (defEq_reg hClosed hu).2
          have h := DefEq.congApp heq_pi (.refl hu2) (substValCongTy hClosed hc1_is (.refl hu2))
          exact .conv h (substValCongTy hClosed hc1_is (.symm hu))
        have hEq12_app : DefEq env ctx' (subst (lift c1 k' 1) u1) (.app (lift t1 k' 0) u1) (.app (lift t2 k' 0) u2) :=
          .congApp hEq12_pi hu (substValCongTy hClosed hc1_is (.symm hu))
        have happ12 := relTmInf_appD hwf (relTmInf_weaken hClosed hExt hwf h12) hred hu (relTmInf_mono (pD_k_defl k a w) hru)
        exact relTmInf_step_right_k hClosed k hp_bw hTT_cod hEq12_app (.congApp (step_lift hClosed k' 0 hstep)) heq_app happ12
      | sigma =>
        have htvs : tv = sigmaD a b := by rw [htv_eq, htv]; rfl
        rw [htvs] at hTT hpT
        have hp_a : pTy a = a := by
          rw [pTy_sigma] at hpT
          have h := congrArg (fun d => match unfoldD d with | .fam .sigma x _ => x | _ => botD) hpT
          simp only [sigmaD, unfold_fold] at h; exact h
        have hp_b : ∀ w, pTy (b.fn w) = b.fn w := fun w => by
          rw [pTy_sigma] at hpT
          have h1 := congrArg (fun d => match unfoldD d with | .fam .sigma _ f => f.fn w | _ => botD) hpT
          simp only [sigmaD, unfold_fold, ContHom.comp, ContHom.pair, ContHom.const, ContHom.curryLeft, hp_a] at h1
          change pTy (b.fn (pD a w)) = b.fn w at h1
          rw [← h1]
          exact pD_idem (sortD 0) (b.fn (pD a w))
        obtain ⟨d1, c1, d2, c2, hr1, hr2, _, _, hcEq, hra, hrb⟩ := relTyInf_sigma_iff.mp hTT
        have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 hr2.1
        injection hdet with hd hc; subst hd; subst hc
        apply relTmInf_pair_iff.mpr
        intro k' ctx' hExt hwf d c hred
        have hrw := typedReducesTy_weaken hClosed hExt hwf hr1
        have hlift : lift (.sigma d1 c1) k' 0 = .sigma (lift d1 k' 0) (lift c1 k' 1) := by cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
        rw [hlift] at hrw
        have hdet' := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred.1 hrw.1
        injection hdet' with hd' hc'; subst hd'; subst hc'
        have heq_sig : DefEq env ctx' (.sigma (lift d1 k' 0) (lift c1 k' 1)) (lift t2 k' 0) (lift t2' k' 0) :=
          .conv (liftCong_ext hClosed hExt hwf heq) hred.2
        have hEq12_sig : DefEq env ctx' (.sigma (lift d1 k' 0) (lift c1 k' 1)) (lift t1 k' 0) (lift t2 k' 0) :=
          .conv (liftCong_ext hClosed hExt hwf hEq12) hred.2
        have hfst_eq : DefEq env ctx' (lift d1 k' 0) (.fst (lift t2 k' 0)) (.fst (lift t2' k' 0)) := .congFst heq_sig
        have hfst12_eq : DefEq env ctx' (lift d1 k' 0) (.fst (lift t1 k' 0)) (.fst (lift t2 k' 0)) := .congFst hEq12_sig
        have hfst12 := relTmInf_fstD hwf (relTmInf_weaken hClosed hExt hwf h12) hred
        have hsnd12 := relTmInf_sndD hwf (relTmInf_weaken hClosed hExt hwf h12) hred
        have hra' := relTyInf_weaken hClosed hExt hwf hra
        refine ⟨relTmInf_step_right_k hClosed k hp_a hra' hfst12_eq (.congFst (step_lift hClosed k' 0 hstep)) hfst_eq hfst12, ?_⟩
        have hc1_is : IsType env (ctx'.push (lift d1 k' 0)) (lift c1 k' 1) :=
          liftCongTy_ext_under1 hClosed hExt hwf hcEq
        have hsnd_eq : DefEq env ctx' (subst (lift c1 k' 1) (.fst (lift t1 k' 0))) (.snd (lift t2 k' 0)) (.snd (lift t2' k' 0)) :=
          .conv (.congSnd heq_sig (substValCongTy hClosed hc1_is (.symm hfst_eq)))
            (substValCongTy hClosed hc1_is (.symm hfst12_eq))
        have hsnd12_eq : DefEq env ctx' (subst (lift c1 k' 1) (.fst (lift t1 k' 0))) (.snd (lift t1 k' 0)) (.snd (lift t2 k' 0)) :=
          .congSnd hEq12_sig (substValCongTy hClosed hc1_is (.symm hfst12_eq))
        have hTT_snd := relTyInf_left_refl hClosed (hp_b ((pD_k k).fn (a, fstD v)))
          (hrb hExt hwf _ _ _ hfst12_eq (relTmInf_mono (pD_k_defl k a (fstD v)) hfst12))
        exact relTmInf_step_right_k hClosed k (hp_b _) hTT_snd hsnd12_eq (.congSnd (step_lift hClosed k' 0 hstep)) hsnd_eq hsnd12
      | w =>
        cases hv : unfoldD v with
        | fam tx va vg =>
          cases tx with
          | sup =>
            have hle_sup : Dom.le (supD' va (vg.fn botD)) v := by
              rw [hv_eq, hv]; exact foldHom.mono ⟨rfl, Dom.le_refl va, fun x => vg.mono (Dom.bot_le x)⟩
            have h12s := relTmInf_mono hle_sup h12
            apply relTmInf_sup_iff.mpr
            intro k' ctx' hExt hwf sh pos hred
            obtain ⟨sh1, p1, x1, f1, sh2, p2, x2, f2, hrx1, hrx2, heX, heF, hdp1, hdp2, hrx, hrf⟩ :=
              relTmInf_sup_iff.mp h12s hExt hwf sh pos hred
            have heq' : DefEq env ctx' (.w sh pos) (lift t2 k' 0) (lift t2' k' 0) :=
              .conv (liftCong_ext hClosed hExt hwf heq) hred.2
            have hrf' : RelTmInf env ctx' (.pi (subst pos x1) (lift (.w sh pos) 1 0)) f1 f2
                (lamD ((pD_k k).comp ((ContHom.const Dom (wD a b)).pair
                  ((appDHom.curryLeft (vg.fn botD)).comp ((pD_k k).curryLeft (b.fn ((pD_k k).fn (a, va)))))))) := by
              apply relTmInf_lam_iff.mpr
              intro k'' ctx'' hExt'' hwf'' d'' c'' hred'' u1 u2 w hu hru
              have happ := relTmInf_appD hwf'' (relTmInf_weaken hClosed hExt'' hwf'' hrf) hred'' hu
                (relTmInf_mono (pD_k_defl k (b.fn ((pD_k k).fn (a, va))) w) hru)
              exact relTmInf_mono (pD_k_defl k (wD a b) _) happ
            exact ⟨sh1, p1, x1, f1, sh2, p2, x2, f2, hrx1,
              typedReduces_step (fun _ h => by cases h) (step_lift hClosed k' 0 hstep) heq' hrx2,
              heX, heF, hdp1, hdp2, relTmInf_mono (pD_k_defl k a va) hrx, hrf'⟩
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
            intro k' ctx' hExt hwf l' sh ar hred
            obtain ⟨sh1, ar1, x1, cs1, sh2, ar2, x2, cs2, hrx1, hrx2, heX, heCs, hsh1, har1, hsh2, har2, hrn1, hrn2, hrx, hrcs⟩ :=
              relTmInf_supf_iff.mp h12s hExt hwf l' sh ar hred
            have heq' : DefEq env ctx' (.wf l' sh ar) (lift t2 k' 0) (lift t2' k' 0) :=
              .conv (liftCong_ext hClosed hExt hwf heq) hred.2
            exact ⟨sh1, ar1, x1, cs1, sh2, ar2, x2, cs2, hrx1,
              typedReduces_step (fun _ h => by cases h) (step_lift hClosed k' 0 hstep) heq' hrx2,
              heX, heCs, hsh1, har1, hsh2, har2,
              relTmInf_mono (vecLenDHom.mono (pD_k_defl k _ xcs)) hrn1,
              relTmInf_mono (vecLenDHom.mono (pD_k_defl k _ xcs)) hrn2,
              relTmInf_mono (pD_k_defl k a xa) hrx,
              relTmInf_mono (pD_k_defl k _ xcs) hrcs⟩
          | _ => exact relTmInf_bot _ _ _ _ _
        | _ => exact relTmInf_bot _ _ _ _ _
      | sup => exact relTmInf_bot _ _ _ _ _
    | _ => exact relTmInf_bot _ _ _ _ _

private theorem relTmInf_step_right {env : Env} (hClosed : EnvClosed env)
    {ctx : Ctx} {T t1 t2 t2' : Expr} {tv v : D}
    (hpT : pTy tv = tv) (hpV : pD tv v = v)
    (hTT : RelTyInf env ctx T T tv)
    (hEq12 : DefEq env ctx T t1 t2)
    (hstep : Step env t2 t2') (heq : DefEq env ctx T t2 t2')
    (h12 : RelTmInf env ctx T t1 t2 v) :
    RelTmInf env ctx T t1 t2' v := by
  rw [← hpV]
  exact relTmInf_sup (fun k => (pD_k k).fn (tv, v)) (fun k => pD_k_mono_k k (tv, v))
    (fun k => relTmInf_step_right_k hClosed k hpT hTT hEq12 hstep heq h12)

private theorem substs_subst2 (e v1 v0 : Expr) (γ : Nat → Expr) :
    substs (subst2 e v1 v0) γ =
      subst2 (substs e (upSubst (upSubst γ))) (substs v1 γ) (substs v0 γ) := by
  rw [subst2_substs_up2, subst2, substAt_eq_substs _ v1 1, subst_eq_substs _ v0,
      substs_comp, substs_comp]
  apply substs_ext; intro i
  match i with
  | 0 => simp [singleSubstAt, consSubst, substs]
  | 1 =>
    have h1 : singleSubstAt v1 1 1 = lift v1 1 0 := rfl
    rw [h1, ← substs_comp, substs_lift1_cons, substs_var]; rfl
  | k + 2 =>
    have h1 : singleSubstAt v1 1 (k + 2) = .var (k + 1) := by simp [singleSubstAt]
    rw [h1]; simp [substs, consSubst]

private theorem substs_subst3 (e v2 v1 v0 : Expr) (γ : Nat → Expr) :
    substs (subst3 e v2 v1 v0) γ =
      subst3 (substs e (upSubst (upSubst (upSubst γ)))) (substs v2 γ) (substs v1 γ) (substs v0 γ) := by
  rw [subst3_substs_up3, subst3, substAt_eq_substs _ v2 2, substAt_eq_substs _ v1 1, subst_eq_substs _ v0,
      substs_comp, substs_comp, substs_comp]
  apply substs_ext; intro i
  match i with
  | 0 => simp [singleSubstAt, consSubst, substs]
  | 1 =>
    have h1 : singleSubstAt v2 2 1 = .var 1 := rfl
    have h2 : singleSubstAt v1 1 1 = lift v1 1 0 := rfl
    rw [h1]; simp only [substs]; rw [h2, ← substs_comp, substs_lift1_cons, substs_var]; rfl
  | 2 =>
    have h1 : singleSubstAt v2 2 2 = lift v2 2 0 := rfl
    rw [h1, ← substs_comp, ← substs_comp, ← substAt_eq_substs,
        substAt_lift_same v2 v1 2 1 0 (by omega) (by omega),
        substs_lift1_cons, substs_var]; rfl
  | m + 3 =>
    have h1 : singleSubstAt v2 2 (m + 3) = .var (m + 2) := by simp [singleSubstAt]
    have h2 : singleSubstAt v1 1 (m + 2) = .var (m + 1) := by simp [singleSubstAt]
    rw [h1]; simp only [substs]; rw [h2]; simp [substs, consSubst]

private theorem substs_lift1_c1 (e : Expr) (γ : Nat → Expr) :
    substs (lift e 1 1) (upSubst (upSubst γ)) = lift (substs e (upSubst γ)) 1 1 := by
  rw [substs_lift, lift_substs]
  apply substs_ext; intro i
  cases i with
  | zero => simp [upSubst, consSubst, liftSubstAt, lift]
  | succ j =>
    simp only [upSubst, consSubst, liftSubst, liftSubstAt, ge_iff_le, Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte]
    rw [lift_lift (γ j) 1 1 0 0 (by omega) (by omega),
        lift_lift (γ j) 1 1 0 1 (by omega) (by omega)]

private theorem substs_lift1_c3 (e : Expr) (γ : Nat → Expr) :
    substs (lift e 1 3) (upSubst (upSubst (upSubst (upSubst γ)))) =
      lift (substs e (upSubst (upSubst (upSubst γ)))) 1 3 := by
  rw [substs_lift, lift_substs]
  apply substs_ext; intro i
  match i with
  | 0 => simp [upSubst, consSubst, liftSubstAt, lift]
  | 1 => simp [upSubst, consSubst, liftSubst, liftSubstAt, lift]
  | 2 => simp [upSubst, consSubst, liftSubst, liftSubstAt, lift]
  | j + 3 =>
    simp only [upSubst, consSubst, liftSubst, liftSubstAt, ge_iff_le]
    have hge : j + 3 ≥ 3 := by omega
    simp only [hge, ↓reduceIte]
    have h1 : lift (lift (lift (γ j) 1 0) 1 0) 1 0 = lift (γ j) 3 0 := by
      rw [lift_lift (γ j) 1 1 0 0 (by omega) (by omega),
          lift_lift (γ j) 2 1 0 0 (by omega) (by omega)]
    rw [h1, lift_lift (γ j) 3 1 0 3 (by omega) (by omega),
        lift_lift (γ j) 3 1 0 0 (by omega) (by omega)]

private theorem substs_iotaW_rhs (m st pos a f : Expr) (γ : Nat → Expr) :
    substs
      (let dom := subst pos a
       let ih := .lam dom (.elimW (lift m 1 1) (lift st 1 3) (.app (lift f 1 0) (.var 0)))
       subst3 st a f ih) γ =
      (let dom := subst (substs pos (upSubst γ)) (substs a γ)
       let ih := .lam dom (.elimW (lift (substs m (upSubst γ)) 1 1)
         (lift (substs st (upSubst (upSubst (upSubst γ)))) 1 3)
         (.app (lift (substs f γ) 1 0) (.var 0)))
       subst3 (substs st (upSubst (upSubst (upSubst γ)))) (substs a γ) (substs f γ) ih) := by
  dsimp only
  rw [substs_subst3]
  simp only [substs, substs_subst, substs_lift1_c1, substs_lift1_c3, substs_lift1_up]
  rfl

private theorem substs_iotaWf_rhs (l : Level) (m st shape arity a cs : Expr) (γ : Nat → Expr) :
    substs
      (let wfTy := .wf l shape arity
       let nA := subst arity a
       let child := mkNth l (lift wfTy 1 0) (lift nA 1 0) (lift cs 1 0) (.var 0)
       let ih := .lam (mkFin nA) (.elimWf (lift m 1 1) (lift st 1 3) child)
       subst3 st a cs ih) γ =
      (let wfTy := .wf l (substs shape γ) (substs arity (upSubst γ))
       let nA := subst (substs arity (upSubst γ)) (substs a γ)
       let child := mkNth l (lift wfTy 1 0) (lift nA 1 0) (lift (substs cs γ) 1 0) (.var 0)
       let ih := .lam (mkFin nA) (.elimWf (lift (substs m (upSubst γ)) 1 1)
         (lift (substs st (upSubst (upSubst (upSubst γ)))) 1 3) child)
       subst3 (substs st (upSubst (upSubst (upSubst γ)))) (substs a γ) (substs cs γ) ih) := by
  dsimp only
  rw [substs_subst3]
  simp only [substs, substs_mkFin, substs_mkNth, substs_subst, substs_lift1_c1, substs_lift1_c3,
    substs_lift1_up]
  rfl

private theorem relTmInf_natLit_aux {env : Env} {ctx : Ctx} (hwf : CtxWF env ctx) :
    ∀ (k : Nat) (n : UInt64), n.toNat = k →
      RelTmInf env ctx .nat (.natLit n) (.natLit n) (natLitD_nat k)
  | 0, n, hk => by
    have hn0 : n = 0 := UInt64.toNat_inj.mp (by simpa using hk)
    subst hn0
    exact relTmInf_zero_iff.mpr ⟨⟨Or.inr (.refl _), .natLitZero hwf⟩, ⟨Or.inr (.refl _), .natLitZero hwf⟩⟩
  | k + 1, n, hk => by
    have hn0 : n ≠ 0 := by
      intro h; subst h; simp at hk
    have hred : TypedReducesToSucc env ctx (.natLit n) (if n == 1 then .zero else .natLit (n - 1)) :=
      ⟨Or.inr ⟨n, hn0, .refl _, rfl⟩, .natLitSucc hn0 hwf⟩
    refine relTmInf_succ_iff.mpr ⟨_, _, hred, hred, ?_, ?_⟩
    · split
      · exact .refl (.zero hwf)
      · exact .refl (.natLit hwf)
    · by_cases hn1 : n = 1
      · subst hn1
        have hk0 : k = 0 := by simpa using hk
        subst hk0
        simpa [natLitD_nat] using relTmInf_zero_iff.mpr ⟨⟨Or.inl (.refl _), .refl (.zero hwf)⟩, ⟨Or.inl (.refl _), .refl (.zero hwf)⟩⟩
      · have hbeq : (n == 1) = false := beq_false_of_ne hn1
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hsub : (n - 1).toNat = k := by
          rw [UInt64.toNat_sub_of_le]
          · simp; omega
          · exact UInt64.le_iff_toNat_le.mpr (by simp; omega)
        exact relTmInf_natLit_aux hwf k (n - 1) hsub

private theorem fund_piEta_aux {env : Env} {Δ : Ctx}
    {dom1 cod1 f1 g2 : Expr} {vdom : D} {vcod : ContHom Dom Dom} {vf : D}
    (hvf_pi : pD (piD vdom vcod) vf = vf)
    (hbody : ∀ {k : Nat} {Γ' : Ctx}, ExtCtx Δ k Γ' → CtxWF env Γ' →
      ∀ u1 u2 w, DefEq env Γ' (lift dom1 k 0) u1 u2 → RelTmInf env Γ' (lift dom1 k 0) u1 u2 w →
        RelTmInf env Γ' (subst (lift cod1 k 1) u1)
          (.app (lift f1 k 0) u1) (.app (lift g2 k 0) u2) (appD vf w)) :
    RelTmInf env Δ (.pi dom1 cod1) f1 g2 vf := by
  rw [← hvf_pi, pD_pi]
  apply relTmInf_lam_iff.mpr
  intro k Γ' hExt hwf d c hred u1 u2 w hu hru
  have hlift : lift (.pi dom1 cod1) k 0 = .pi (lift dom1 k 0) (lift cod1 k 1) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  rw [hlift] at hred
  have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h)
    hred.1 (.refl _)
  injection hdet with hd hc; subst hd; subst hc
  have h1 := hbody hExt hwf u1 u2 (pD vdom w) hu (relTmInf_mono (pD_defl vdom w) hru)
  exact relTmInf_mono (pD_defl _ _) h1

private theorem fund_sigmaEta_aux {env : Env} (hClosed : EnvClosed env) {Δ : Ctx}
    {d1 c1 p1 q2 : Expr} {vd : D} {vc : ContHom Dom Dom} {vp : D}
    (hvp_sig : pD (sigmaD vd vc) vp = vp)
    (hfst : RelTmInf env Δ d1 (.fst p1) (.fst q2) (fstD vp))
    (hsnd : RelTmInf env Δ (subst c1 (.fst p1)) (.snd p1) (.snd q2) (sndD vp)) :
    RelTmInf env Δ (.sigma d1 c1) p1 q2 vp := by
  rw [← hvp_sig, pD_sigma]
  apply relTmInf_pair_iff.mpr
  intro k Γ' hExt hwf d c hred
  have hlift : lift (.sigma d1 c1) k 0 = .sigma (lift d1 k 0) (lift c1 k 1) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  rw [hlift] at hred
  have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred.1 (.refl _)
  injection hdet with hd hc; subst hd; subst hc
  have hfst_w := relTmInf_weaken hClosed hExt hwf hfst
  have hsnd_w := relTmInf_weaken hClosed hExt hwf hsnd
  have hlift_fst : ∀ e, lift (.fst e) k 0 = .fst (lift e k 0) := fun e => by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  have hlift_snd : ∀ e, lift (.snd e) k 0 = .snd (lift e k 0) := fun e => by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  rw [hlift_fst, hlift_fst] at hfst_w
  rw [hlift_snd, hlift_snd, lift_subst_zero c1 (.fst p1) k, hlift_fst] at hsnd_w
  exact ⟨relTmInf_mono (pD_defl vd (fstD vp)) hfst_w, relTmInf_mono (pD_defl _ (sndD vp)) hsnd_w⟩

-- ============================================================================
-- Section 3c: Syntactic Inversion Helpers, `RelSubst.up`, and Constructor Helpers
-- ============================================================================

private theorem hasType_w_inv_aux {env : Env} {ctx : Ctx} {e s p T : Expr}
    (h : HasType env ctx e T) (he : e = .w s p) :
    ∃ l1 l2, HasType env ctx s (.sort l1) ∧ HasType env (ctx.push s) p (.sort l2) :=
  match h with
  | .w h1 h2 => by injection he with hs hp; subst hs; subst hp; exact ⟨_, _, h1, h2⟩
  | .conv h' _ => hasType_w_inv_aux h' he
  | .var _ _ | .const _ _ | .sort _ _ | .pi _ _ | .lam _ _ | .app _ _ | .sigma _ _
  | .pair _ _ _ _ | .fst _ | .snd _ | .unit _ | .triv _ | .empty _ | .elimEmpty _ _
  | .sum _ _ | .inl _ _ _ | .inr _ _ _ | .case _ _ _ _ | .nat _ | .zero _ | .natLit _
  | .succ _ | .elimNat _ _ _ _ | .id _ _ _ | .refl _ _ | .j _ _ _ | .sEq _ _ _
  | .sRefl _ _ | .sEmpty _ | .elimSEmpty _ _ | .squash _ | .mkSquash _ _
  | .elimSquash _ _ _ | .unsquashEmpty _ | .sup _ _ _ _ | .elimW _ _ _ | .wf _ _ _
  | .supf _ _ _ _ _ | .elimWf _ _ _ => by cases he
termination_by structural h

private theorem hasType_w_inv {env : Env} {ctx : Ctx} {s p T : Expr}
    (h : HasType env ctx (.w s p) T) :
    ∃ l1 l2, HasType env ctx s (.sort l1) ∧ HasType env (ctx.push s) p (.sort l2) :=
  hasType_w_inv_aux h rfl

private theorem hasType_wf_inv_aux {env : Env} {ctx : Ctx} {e s n T : Expr} {l : Level}
    (h : HasType env ctx e T) (he : e = .wf l s n) :
    l ≠ UInt64.size.toUInt64 - 1 ∧ HasType env ctx s (.sort l) ∧ HasType env (ctx.push s) n .nat :=
  match h with
  | .wf hl h1 h2 => by injection he with hlv hs hn; subst hlv; subst hs; subst hn; exact ⟨hl, h1, h2⟩
  | .conv h' _ => hasType_wf_inv_aux h' he
  | .var _ _ | .const _ _ | .sort _ _ | .pi _ _ | .lam _ _ | .app _ _ | .sigma _ _
  | .pair _ _ _ _ | .fst _ | .snd _ | .unit _ | .triv _ | .empty _ | .elimEmpty _ _
  | .sum _ _ | .inl _ _ _ | .inr _ _ _ | .case _ _ _ _ | .nat _ | .zero _ | .natLit _
  | .succ _ | .elimNat _ _ _ _ | .id _ _ _ | .refl _ _ | .j _ _ _ | .sEq _ _ _
  | .sRefl _ _ | .sEmpty _ | .elimSEmpty _ _ | .squash _ | .mkSquash _ _
  | .elimSquash _ _ _ | .unsquashEmpty _ | .w _ _ | .sup _ _ _ _ | .elimW _ _ _
  | .supf _ _ _ _ _ | .elimWf _ _ _ => by cases he
termination_by structural h

private theorem hasType_wf_inv {env : Env} {ctx : Ctx} {l : Level} {s n T : Expr}
    (h : HasType env ctx (.wf l s n) T) :
    l ≠ UInt64.size.toUInt64 - 1 ∧ HasType env ctx s (.sort l) ∧ HasType env (ctx.push s) n .nat :=
  hasType_wf_inv_aux h rfl

private theorem ctxConv_hasType_push {env : Env} (hClosed : EnvClosed env) {Δ : Ctx}
    {a1 a2 e ty : Expr} {l : Level}
    (haEq : DefEq env Δ (.sort l) a1 a2)
    (h : HasType env (Δ.push a1) e ty) :
    HasType env (Δ.push a2) e ty :=
  ctxConv_hasType hClosed (.push (.refl Δ) (defEq_reg hClosed haEq).2 (.symm haEq)) h

private theorem ctxConv_defEq_push {env : Env} (hClosed : EnvClosed env) {Δ : Ctx}
    {a1 a2 T e1 e2 : Expr} {l : Level}
    (haEq : DefEq env Δ (.sort l) a1 a2)
    (h : DefEq env (Δ.push a1) T e1 e2) :
    DefEq env (Δ.push a2) T e1 e2 :=
  ctxConv_defEq hClosed (.push (.refl Δ) (defEq_reg hClosed haEq).2 (.symm haEq)) h

private theorem RelSubst.up {env : Env} (hClosed : EnvClosed env) {Δ Γ : Ctx} {ρ : EnvCPO.α}
    {γ1 γ2 : Nat → Expr} {A : Expr} {l : Level}
    (hSub : RelSubst env Δ Γ ρ γ1 γ2)
    (hpA : pTy (eval env ρ A) = eval env ρ A)
    (hA1 : HasType env Δ (substs A γ1) (.sort l))
    (hAEq : DefEqTy env Δ (substs A γ1) (substs A γ2))
    (hRA : RelTyInf env Δ (substs A γ1) (substs A γ2) (eval env ρ A)) :
    RelSubst env (Δ.push (substs A γ1)) (Γ.push A) (consEnv botD ρ) (upSubst γ1) (upSubst γ2) := by
  have hwf' : CtxWF env (Δ.push (substs A γ1)) := .cons hSub.ctxWF_target hA1
  have hSub' := hSub.weaken hClosed (.push _ .zero) hwf'
  have hLA1 : substs A (liftSubst 1 γ1) = lift (substs A γ1) 1 0 := (lift_substs A γ1 1 0).symm
  have hLA2 : substs A (liftSubst 1 γ2) = lift (substs A γ2) 1 0 := (lift_substs A γ2 1 0).symm
  refine .cons hSub' hpA ?_ ?_ ?_ (pD_bot_right _) ?_
  · rw [hLA1, hLA2]; exact liftCongTy_ext hClosed (.push _ .zero) hwf' hAEq
  · rw [hLA1, hLA2]; exact relTyInf_weaken hClosed (.push _ .zero) hwf' hRA
  · rw [hLA1]; exact .refl (.var hwf' (ctx_lookup_push_zero _ _))
  · exact relTmInf_bot _ _ _ _ _

private theorem fund_inl_aux {env : Env} (hClosed : EnvClosed env) {Δ : Ctx}
    {a1 b1 x1 a2 b2 x2 : Expr} {vx : D}
    (hSum1 : HasType env Δ (.sum a1 b1) (.sort l))
    (hxEq : DefEq env Δ a1 x1 x2)
    (hInl1 : HasType env Δ (.inl a1 b1 x1) (.sum a1 b1))
    (hInl2 : HasType env Δ (.inl a2 b2 x2) (.sum a1 b1))
    (hRx : RelTmInf env Δ a1 x1 x2 vx) :
    RelTmInf env Δ (.sum a1 b1) (.inl a1 b1 x1) (.inl a2 b2 x2) (inlD vx) := by
  have _ := hSum1
  apply relTmInf_inl_iff.mpr
  intro k ctx' hExt hwf lTy rTy hred
  have hlift : lift (.sum a1 b1) k 0 = .sum (lift a1 k 0) (lift b1 k 0) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  rw [hlift] at hred
  have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred.1 (.refl _)
  injection hdet with hl hr; subst hl; subst hr
  have hl1 : lift (.inl a1 b1 x1) k 0 = .inl (lift a1 k 0) (lift b1 k 0) (lift x1 k 0) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  have hl2 : lift (.inl a2 b2 x2) k 0 = .inl (lift a2 k 0) (lift b2 k 0) (lift x2 k 0) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  rw [hl1, hl2]
  have h1' : HasType env ctx' (.inl (lift a1 k 0) (lift b1 k 0) (lift x1 k 0)) (.sum (lift a1 k 0) (lift b1 k 0)) := by
    have h := weaken_ext hClosed hExt hwf hInl1; rwa [hl1, hlift] at h
  have h2' : HasType env ctx' (.inl (lift a2 k 0) (lift b2 k 0) (lift x2 k 0)) (.sum (lift a1 k 0) (lift b1 k 0)) := by
    have h := weaken_ext hClosed hExt hwf hInl2; rwa [hl2, hlift] at h
  exact ⟨lift a1 k 0, lift b1 k 0, lift x1 k 0, lift a2 k 0, lift b2 k 0, lift x2 k 0,
    ⟨.refl _, .refl h1'⟩, ⟨.refl _, .refl h2'⟩,
    liftCong_ext hClosed hExt hwf hxEq, relTmInf_weaken hClosed hExt hwf hRx⟩

private theorem fund_inr_aux {env : Env} (hClosed : EnvClosed env) {Δ : Ctx}
    {a1 b1 y1 a2 b2 y2 : Expr} {vy : D}
    (hyEq : DefEq env Δ b1 y1 y2)
    (hInr1 : HasType env Δ (.inr a1 b1 y1) (.sum a1 b1))
    (hInr2 : HasType env Δ (.inr a2 b2 y2) (.sum a1 b1))
    (hRy : RelTmInf env Δ b1 y1 y2 vy) :
    RelTmInf env Δ (.sum a1 b1) (.inr a1 b1 y1) (.inr a2 b2 y2) (inrD vy) := by
  apply relTmInf_inr_iff.mpr
  intro k ctx' hExt hwf lTy rTy hred
  have hlift : lift (.sum a1 b1) k 0 = .sum (lift a1 k 0) (lift b1 k 0) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  rw [hlift] at hred
  have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred.1 (.refl _)
  injection hdet with hl hr; subst hl; subst hr
  have hl1 : lift (.inr a1 b1 y1) k 0 = .inr (lift a1 k 0) (lift b1 k 0) (lift y1 k 0) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  have hl2 : lift (.inr a2 b2 y2) k 0 = .inr (lift a2 k 0) (lift b2 k 0) (lift y2 k 0) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  rw [hl1, hl2]
  have h1' : HasType env ctx' (.inr (lift a1 k 0) (lift b1 k 0) (lift y1 k 0)) (.sum (lift a1 k 0) (lift b1 k 0)) := by
    have h := weaken_ext hClosed hExt hwf hInr1; rwa [hl1, hlift] at h
  have h2' : HasType env ctx' (.inr (lift a2 k 0) (lift b2 k 0) (lift y2 k 0)) (.sum (lift a1 k 0) (lift b1 k 0)) := by
    have h := weaken_ext hClosed hExt hwf hInr2; rwa [hl2, hlift] at h
  exact ⟨lift a1 k 0, lift b1 k 0, lift y1 k 0, lift a2 k 0, lift b2 k 0, lift y2 k 0,
    ⟨.refl _, .refl h1'⟩, ⟨.refl _, .refl h2'⟩,
    liftCong_ext hClosed hExt hwf hyEq, relTmInf_weaken hClosed hExt hwf hRy⟩

private theorem fund_refl_aux {env : Env} (hClosed : EnvClosed env) {Δ : Ctx}
    {a1 x1 a2 x2 : Expr} {vx : D}
    (hxEq : DefEq env Δ a1 x1 x2)
    (hRefl1 : HasType env Δ (.refl a1 x1) (.id a1 x1 x1))
    (hRefl2 : HasType env Δ (.refl a2 x2) (.id a1 x1 x1))
    (hRx : RelTmInf env Δ a1 x1 x2 vx)
    (hRx11 : RelTmInf env Δ a1 x1 x1 vx) :
    RelTmInf env Δ (.id a1 x1 x1) (.refl a1 x1) (.refl a2 x2) (reflD vx) := by
  apply relTmInf_refl_iff.mpr
  intro k ctx' hExt hwf aTy lTy rTy hred
  have hlift : lift (.id a1 x1 x1) k 0 = .id (lift a1 k 0) (lift x1 k 0) (lift x1 k 0) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  rw [hlift] at hred
  have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred.1 (.refl _)
  injection hdet with ha hl hr; subst ha; subst hl; subst hr
  have hl1 : lift (.refl a1 x1) k 0 = .refl (lift a1 k 0) (lift x1 k 0) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  have hl2 : lift (.refl a2 x2) k 0 = .refl (lift a2 k 0) (lift x2 k 0) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  rw [hl1, hl2]
  have h1' : HasType env ctx' (.refl (lift a1 k 0) (lift x1 k 0)) (.id (lift a1 k 0) (lift x1 k 0) (lift x1 k 0)) := by
    have h := weaken_ext hClosed hExt hwf hRefl1; rwa [hl1, hlift] at h
  have h2' : HasType env ctx' (.refl (lift a2 k 0) (lift x2 k 0)) (.id (lift a1 k 0) (lift x1 k 0) (lift x1 k 0)) := by
    have h := weaken_ext hClosed hExt hwf hRefl2; rwa [hl2, hlift] at h
  have hxEq' := liftCong_ext hClosed hExt hwf hxEq
  exact ⟨lift a1 k 0, lift x1 k 0, lift a2 k 0, lift x2 k 0,
    ⟨.refl _, .refl h1'⟩, ⟨.refl _, .refl h2'⟩,
    hxEq', .refl (defEq_reg hClosed hxEq').1, .refl (defEq_reg hClosed hxEq').1,
    relTmInf_weaken hClosed hExt hwf hRx,
    relTmInf_weaken hClosed hExt hwf hRx11,
    relTmInf_weaken hClosed hExt hwf hRx11⟩

private theorem fund_sup_aux {env : Env} (hClosed : EnvClosed env) {Δ : Ctx} {l2 : Level}
    {s1 p1 x1 f1 s2 p2 x2 f2 : Expr} {vx vf : D}
    (hpEq : DefEq env (Δ.push s1) (.sort l2) p1 p2)
    (hxEq : DefEq env Δ s1 x1 x2)
    (hfEq : DefEq env Δ (.pi (subst p1 x1) (lift (.w s1 p1) 1 0)) f1 f2)
    (hSup1 : HasType env Δ (.sup s1 p1 x1 f1) (.w s1 p1))
    (hSup2 : HasType env Δ (.sup s2 p2 x2 f2) (.w s1 p1))
    (hRx : RelTmInf env Δ s1 x1 x2 vx)
    (hRf : RelTmInf env Δ (.pi (subst p1 x1) (lift (.w s1 p1) 1 0)) f1 f2 vf) :
    RelTmInf env Δ (.w s1 p1) (.sup s1 p1 x1 f1) (.sup s2 p2 x2 f2) (supD' vx vf) := by
  apply relTmInf_sup_iff.mpr
  intro k ctx' hExt hwf sh pos hred
  have hliftW : lift (.w s1 p1) k 0 = .w (lift s1 k 0) (lift p1 k 1) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  rw [hliftW] at hred
  have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred.1 (.refl _)
  injection hdet with hs hp; subst hs; subst hp
  have hl1 : lift (.sup s1 p1 x1 f1) k 0 = .sup (lift s1 k 0) (lift p1 k 1) (lift x1 k 0) (lift f1 k 0) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  have hl2 : lift (.sup s2 p2 x2 f2) k 0 = .sup (lift s2 k 0) (lift p2 k 1) (lift x2 k 0) (lift f2 k 0) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  rw [hl1, hl2]
  have h1' : HasType env ctx' (.sup (lift s1 k 0) (lift p1 k 1) (lift x1 k 0) (lift f1 k 0)) (.w (lift s1 k 0) (lift p1 k 1)) := by
    have h := weaken_ext hClosed hExt hwf hSup1; rwa [hl1, hliftW] at h
  have h2' : HasType env ctx' (.sup (lift s2 k 0) (lift p2 k 1) (lift x2 k 0) (lift f2 k 0)) (.w (lift s1 k 0) (lift p1 k 1)) := by
    have h := weaken_ext hClosed hExt hwf hSup2; rwa [hl2, hliftW] at h
  have hxEq' := liftCong_ext hClosed hExt hwf hxEq
  have hpEq' : DefEq env (ctx'.push (lift s1 k 0)) (.sort l2) (lift p1 k 1) (lift p2 k 1) := by
    simpa [lift] using liftCong_ext_under1 hClosed hExt hwf hpEq
  have hdp1 : DomPiEq env ctx' (subst (lift p1 k 1) (lift x1 k 0)) (subst (lift p1 k 1) (lift x1 k 0)) := by
    have hp11 : DefEq env ctx' (.sort l2) (subst (lift p1 k 1) (lift x1 k 0)) (subst (lift p1 k 1) (lift x1 k 0)) := by
      simpa [subst, substAt] using subst_defEq hClosed (.refl (defEq_reg hClosed hpEq').1) (defEq_reg hClosed hxEq').1
    exact @domPiEq_of_sort _ hClosed _ _ _ _ hp11
  have hdp2 : DomPiEq env ctx' (subst (lift p2 k 1) (lift x2 k 0)) (subst (lift p1 k 1) (lift x2 k 0)) := by
    have hp21 : DefEq env ctx' (.sort l2) (subst (lift p2 k 1) (lift x2 k 0)) (subst (lift p1 k 1) (lift x2 k 0)) := by
      have h := substCong hClosed (.symm hpEq') (isType_sort (hasType_ctxWF (defEq_reg hClosed hpEq').1) l2) (.refl (defEq_reg hClosed hxEq').2)
      simpa [subst, substAt] using h
    exact @domPiEq_of_sort _ hClosed _ _ _ _ hp21
  have hliftPi : lift (.pi (subst p1 x1) (lift (.w s1 p1) 1 0)) k 0 =
      .pi (subst (lift p1 k 1) (lift x1 k 0)) (lift (.w (lift s1 k 0) (lift p1 k 1)) 1 0) := by
    have hl : lift (.pi (subst p1 x1) (lift (.w s1 p1) 1 0)) k 0 =
        .pi (lift (subst p1 x1) k 0) (lift (lift (.w s1 p1) 1 0) k 1) := by
      cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
    rw [hl, lift_subst_zero, lift_lift_comm (.w s1 p1) 1 k 0 0 (Nat.le_refl 0), hliftW]
  have hfEq' := liftCong_ext hClosed hExt hwf hfEq; rw [hliftPi] at hfEq'
  have hRf' := relTmInf_weaken hClosed hExt hwf hRf; rw [hliftPi] at hRf'
  exact ⟨lift s1 k 0, lift p1 k 1, lift x1 k 0, lift f1 k 0,
    lift s2 k 0, lift p2 k 1, lift x2 k 0, lift f2 k 0,
    ⟨.refl _, .refl h1'⟩, ⟨.refl _, .refl h2'⟩,
    hxEq', hfEq', hdp1, hdp2, relTmInf_weaken hClosed hExt hwf hRx, hRf'⟩

private theorem fund_supf_aux {env : Env} (hClosed : EnvClosed env) {Δ : Ctx} {l : Level}
    {s1 n1 x1 cs1 s2 n2 x2 cs2 : Expr} {vx vcs : D}
    (hsEq : DefEq env Δ (.sort l) s1 s2)
    (hnEq : DefEq env (Δ.push s1) .nat n1 n2)
    (hxEq : DefEq env Δ s1 x1 x2)
    (hcsEq : DefEq env Δ (mkVec l (.wf l s1 n1) (subst n1 x1)) cs1 cs2)
    (hSupf1 : HasType env Δ (.supf l s1 n1 x1 cs1) (.wf l s1 n1))
    (hSupf2 : HasType env Δ (.supf l s2 n2 x2 cs2) (.wf l s1 n1))
    (hRn1 : RelTmInf env Δ .nat (subst n1 x1) (subst n1 x1) (vecLenD vcs))
    (hRn2 : RelTmInf env Δ .nat (subst n2 x2) (subst n1 x2) (vecLenD vcs))
    (hRx : RelTmInf env Δ s1 x1 x2 vx)
    (hRcs : RelTmInf env Δ (mkVec l (.wf l s1 n1) (subst n1 x1)) cs1 cs2 vcs) :
    RelTmInf env Δ (.wf l s1 n1) (.supf l s1 n1 x1 cs1) (.supf l s2 n2 x2 cs2) (supfD vx vcs) := by
  apply relTmInf_supf_iff.mpr
  intro k ctx' hExt hwf l' sh ar hred
  have hliftWf : lift (.wf l s1 n1) k 0 = .wf l (lift s1 k 0) (lift n1 k 1) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  rw [hliftWf] at hred
  have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred.1 (.refl _)
  injection hdet with hl hs hn; subst l'; subst hs; subst hn
  have hl1 : lift (.supf l s1 n1 x1 cs1) k 0 = .supf l (lift s1 k 0) (lift n1 k 1) (lift x1 k 0) (lift cs1 k 0) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  have hl2 : lift (.supf l s2 n2 x2 cs2) k 0 = .supf l (lift s2 k 0) (lift n2 k 1) (lift x2 k 0) (lift cs2 k 0) := by
    cases k with | zero => simp [lift_zero] | succ _ => simp [lift]
  rw [hl1, hl2]
  have h1' : HasType env ctx' (.supf l (lift s1 k 0) (lift n1 k 1) (lift x1 k 0) (lift cs1 k 0)) (.wf l (lift s1 k 0) (lift n1 k 1)) := by
    have h := weaken_ext hClosed hExt hwf hSupf1; rwa [hl1, hliftWf] at h
  have h2' : HasType env ctx' (.supf l (lift s2 k 0) (lift n2 k 1) (lift x2 k 0) (lift cs2 k 0)) (.wf l (lift s1 k 0) (lift n1 k 1)) := by
    have h := weaken_ext hClosed hExt hwf hSupf2; rwa [hl2, hliftWf] at h
  have hsEq' : DefEq env ctx' (.sort l) (lift s1 k 0) (lift s2 k 0) := by
    simpa [lift] using liftCong_ext hClosed hExt hwf hsEq
  have hnEq' : DefEq env (ctx'.push (lift s1 k 0)) .nat (lift n1 k 1) (lift n2 k 1) := by
    simpa [lift] using liftCong_ext_under1 hClosed hExt hwf hnEq
  have hliftVec : lift (mkVec l (.wf l s1 n1) (subst n1 x1)) k 0 =
      mkVec l (.wf l (lift s1 k 0) (lift n1 k 1)) (subst (lift n1 k 1) (lift x1 k 0)) := by
    rw [lift_mkVec, hliftWf, lift_subst_zero]
  have hcsEq' := liftCong_ext hClosed hExt hwf hcsEq; rw [hliftVec] at hcsEq'
  have hRcs' := relTmInf_weaken hClosed hExt hwf hRcs; rw [hliftVec] at hRcs'
  have hRn1' : RelTmInf env ctx' .nat (subst (lift n1 k 1) (lift x1 k 0)) (subst (lift n1 k 1) (lift x1 k 0)) (vecLenD vcs) := by
    have h := relTmInf_weaken hClosed hExt hwf hRn1; simpa [lift, lift_subst_zero] using h
  have hRn2' : RelTmInf env ctx' .nat (subst (lift n2 k 1) (lift x2 k 0)) (subst (lift n1 k 1) (lift x2 k 0)) (vecLenD vcs) := by
    have h := relTmInf_weaken hClosed hExt hwf hRn2; simpa [lift, lift_subst_zero] using h
  exact ⟨lift s1 k 0, lift n1 k 1, lift x1 k 0, lift cs1 k 0,
    lift s2 k 0, lift n2 k 1, lift x2 k 0, lift cs2 k 0,
    ⟨.refl _, .refl h1'⟩, ⟨.refl _, .refl h2'⟩,
    liftCong_ext hClosed hExt hwf hxEq, hcsEq',
    .refl (defEq_reg hClosed hsEq').1, .refl (defEq_reg hClosed hnEq').1,
    .symm hsEq', .symm hnEq',
    hRn1', hRn2',
    relTmInf_weaken hClosed hExt hwf hRx, hRcs'⟩

-- ============================================================================
-- Section 4: The 3-Way Mutual Fundamental Lemma
-- ============================================================================

/-- Semantic validity of types in the `D∞` model: every type of a well-typed term
    is a fixed point of `pTy`. -/
theorem eval_hasType_pTy {env : Env} (hWT : EnvWellTyped env) {ctx : Ctx} {e ty : Expr}
    (h : HasType env ctx e ty) {ρ : EnvCPO.α} (hρ : EnvSat env ctx ρ) :
    pTy (eval env ρ ty) = eval env ρ ty :=
  match h with
  | .var hwf hlk => by
    have ⟨_, hT⟩ := ctxWF_lookup_hasType hWT.envClosed hwf hlk
    have hs := eval_sound_hasType hWT.envClosed hT hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at hs; exact hs
  | .const _ hget => by
    have ⟨⟨_, hT⟩, _⟩ := hWT _ _ hget
    have hcl := (hWT.envClosed _ _ hget).1
    have hs := eval_sound_hasType hWT.envClosed hT (envSat_bot env #[])
    rw [eval_closed_eq hcl ρ]
    rw [show eval env botEnv (.sort _) = sortD _ from rfl, pD_sort] at hs; exact hs
  | .sort _ _ | .pi _ _ | .sigma _ _ | .unit _ | .empty _ | .sum _ _ | .nat _
  | .id _ _ _ | .sEq _ _ _ | .sEmpty _ | .squash _ | .w _ _ | .wf _ _ _ => pTy_sort _
  | .triv _ => pTy_unit _
  | .zero _ | .natLit _ | .succ _ => pTy_nat
  | .unsquashEmpty _ => pTy_empty _
  | @HasType.lam _ _ dom body cod _ h1 h2 => by
    have hpD : pTy (eval env ρ dom) = eval env ρ dom := by
      have hs := eval_sound_hasType hWT.envClosed h1 hρ
      rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at hs; exact hs
    have hpi : eval env ρ (.pi dom cod) =
        piD (eval env ρ dom) (((evalHom cod).comp (extEnvHom (evalHom dom))).curryLeft (deltaInf env, ρ)) := rfl
    rw [hpi, pTy_pi]
    congr 1
    apply ContHom.ext; intro w
    simp only [ContHom.comp, ContHom.pair, ContHom.const, ContHom.curryLeft, extEnvHom, hpD]
    change pTy (eval env (consEnv (pD (eval env ρ dom) (pD (eval env ρ dom) w)) ρ) cod) =
      eval env (consEnv (pD (eval env ρ dom) w) ρ) cod
    rw [pD_idem]
    have hρ' := envSat_cons hρ (pD_idem (eval env ρ dom) w)
    exact eval_hasType_pTy hWT h2 hρ'
  | @HasType.app _ _ f a dom cod hf ha => by
    have ihf := eval_hasType_pTy hWT hf hρ
    have hva := eval_sound_hasType hWT.envClosed ha hρ
    have hpi : eval env ρ (.pi dom cod) =
        piD (eval env ρ dom) (((evalHom cod).comp (extEnvHom (evalHom dom))).curryLeft (deltaInf env, ρ)) := rfl
    rw [hpi, pTy_pi] at ihf
    have hpD : pTy (eval env ρ dom) = eval env ρ dom := by
      have h := congrArg (fun d => match unfoldD d with | .fam .pi x _ => x | _ => botD) ihf
      simp only [piD, unfold_fold] at h; exact h
    have hcod := congrArg (fun d => match unfoldD d with | .fam .pi _ g => g.fn (eval env ρ a) | _ => botD) ihf
    simp only [piD, unfold_fold, ContHom.comp, ContHom.pair, ContHom.const, ContHom.curryLeft, extEnvHom, hpD] at hcod
    change pTy (eval env (consEnv (pD (eval env ρ dom) (pD (eval env ρ dom) (eval env ρ a))) ρ) cod) =
      eval env (consEnv (pD (eval env ρ dom) (eval env ρ a)) ρ) cod at hcod
    rw [hva, hva] at hcod
    have hev : eval env ρ (subst cod a) = eval env (consEnv (eval env ρ a) ρ) cod := eval_subst cod a (deltaInf env) ρ
    rw [hev]; exact hcod
  | .pair h1 h2 _ _ => by
    have hs := eval_sound_hasType hWT.envClosed (.sigma h1 h2) hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at hs; exact hs
  | @HasType.fst _ _ p aT bT hp => by
    have ihp := eval_hasType_pTy hWT hp hρ
    have hsig : eval env ρ (.sigma aT bT) =
        sigmaD (eval env ρ aT) (((evalHom bT).comp (extEnvHom (evalHom aT))).curryLeft (deltaInf env, ρ)) := rfl
    rw [hsig, pTy_sigma] at ihp
    have h := congrArg (fun d => match unfoldD d with | .fam .sigma x _ => x | _ => botD) ihp
    simp only [sigmaD, unfold_fold] at h; exact h
  | @HasType.snd _ _ p aT bT hp => by
    have ihp := eval_hasType_pTy hWT hp hρ
    have hfst : pD (eval env ρ aT) (eval env ρ (.fst p)) = eval env ρ (.fst p) :=
      eval_sound_hasType hWT.envClosed (.fst hp) hρ
    have hsig : eval env ρ (.sigma aT bT) =
        sigmaD (eval env ρ aT) (((evalHom bT).comp (extEnvHom (evalHom aT))).curryLeft (deltaInf env, ρ)) := rfl
    rw [hsig, pTy_sigma] at ihp
    have hpA : pTy (eval env ρ aT) = eval env ρ aT := by
      have h := congrArg (fun d => match unfoldD d with | .fam .sigma x _ => x | _ => botD) ihp
      simp only [sigmaD, unfold_fold] at h; exact h
    have hb := congrArg (fun d => match unfoldD d with | .fam .sigma _ g => g.fn (eval env ρ (.fst p)) | _ => botD) ihp
    simp only [sigmaD, unfold_fold, ContHom.comp, ContHom.pair, ContHom.const, ContHom.curryLeft, extEnvHom, hpA] at hb
    change pTy (eval env (consEnv (pD (eval env ρ aT) (pD (eval env ρ aT) (eval env ρ (.fst p)))) ρ) bT) =
      eval env (consEnv (pD (eval env ρ aT) (eval env ρ (.fst p))) ρ) bT at hb
    rw [hfst, hfst] at hb
    have hev : eval env ρ (subst bT (.fst p)) = eval env (consEnv (eval env ρ (.fst p)) ρ) bT :=
      eval_subst bT (.fst p) (deltaInf env) ρ
    rw [hev]; exact hb
  | .elimEmpty hs hm | .case hs hm _ _ | .elimNat hm _ _ hs | .elimSEmpty hs hm
  | .elimW hs hm _ | .elimWf hs hm _ => by
    have hs' := eval_sound_hasType hWT.envClosed (subst_hasType hWT.envClosed hm hs) hρ
    simp only [subst, substAt] at hs'
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at hs'; exact hs'
  | .inl h1 h2 _ | .inr h1 h2 _ => by
    have hs := eval_sound_hasType hWT.envClosed (.sum h1 h2) hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at hs; exact hs
  | .refl h1 h2 => by
    have hs := eval_sound_hasType hWT.envClosed (.id h1 h2 h2) hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at hs; exact hs
  | @HasType.j _ _ m _ eq aTy lhs rhs _ heq hm _ => by
    have iheq := eval_hasType_pTy hWT heq hρ
    have hid : eval env ρ (.id aTy lhs rhs) = idD (eval env ρ aTy) (eval env ρ lhs) (eval env ρ rhs) := rfl
    rw [hid, pTy_id] at iheq
    have hpA : pTy (eval env ρ aTy) = eval env ρ aTy := by
      have h := congrArg (fun d => match unfoldD d with | .tri .id x _ _ => x | _ => botD) iheq
      simp only [idD, unfold_fold] at h; exact h
    have hprhs : pD (eval env ρ aTy) (eval env ρ rhs) = eval env ρ rhs := by
      have h := congrArg (fun d => match unfoldD d with | .tri .id _ _ z => z | _ => botD) iheq
      simp only [idD, unfold_fold, hpA] at h; exact h
    have hpeq : pD (eval env ρ (.id aTy lhs rhs)) (eval env ρ eq) = eval env ρ eq :=
      eval_sound_hasType hWT.envClosed heq hρ
    have hρ1 : EnvSat env (ctx.push aTy) (consEnv (eval env ρ rhs) ρ) := envSat_cons hρ hprhs
    have hIdLift : eval env (consEnv (eval env ρ rhs) ρ) (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) =
        eval env ρ (.id aTy lhs rhs) := by
      change idD (eval env (consEnv (eval env ρ rhs) ρ) (lift aTy 1 0))
        (eval env (consEnv (eval env ρ rhs) ρ) (lift lhs 1 0)) (eval env ρ rhs) = _
      unfold eval; rw [eval_lift1, eval_lift1]; rfl
    have hρ2 : EnvSat env ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)))
        (consEnv (eval env ρ eq) (consEnv (eval env ρ rhs) ρ)) :=
      envSat_cons hρ1 (by rw [hIdLift]; exact hpeq)
    have hsm := eval_sound_hasType hWT.envClosed hm hρ2
    rw [show eval env _ (.sort _) = sortD _ from rfl, pD_sort] at hsm
    have hev : eval env ρ (subst2 m rhs eq) = eval env (consEnv (eval env ρ eq) (consEnv (eval env ρ rhs) ρ)) m :=
      eval_subst2 m rhs eq (deltaInf env) ρ
    rw [hev]; exact hsm
  | .sRefl h1 h2 => by
    have hs := eval_sound_hasType hWT.envClosed (.sEq h1 h2 h2) hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at hs; exact hs
  | .mkSquash h1 _ => by
    have hs := eval_sound_hasType hWT.envClosed (.squash h1) hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at hs; exact hs
  | .elimSquash hs hm _ => by
    have hs' := eval_sound_hasType hWT.envClosed (.squash (subst_hasType hWT.envClosed hm hs)) hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at hs'; exact hs'
  | .sup h1 h2 _ _ => by
    have hs := eval_sound_hasType hWT.envClosed (.w h1 h2) hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at hs; exact hs
  | .supf hl h1 h2 _ _ => by
    have hs := eval_sound_hasType hWT.envClosed (.wf hl h1 h2) hρ
    rw [show eval env ρ (.sort _) = sortD _ from rfl, pD_sort] at hs; exact hs
  | .conv _ h2 => (eval_sound_defEqTy hWT.envClosed h2 hρ).2.1
termination_by structural h

theorem eval_defEq_pTy {env : Env} (hWT : EnvWellTyped env) {ctx : Ctx} {ty a b : Expr}
    (h : DefEq env ctx ty a b) {ρ : EnvCPO.α} (hρ : EnvSat env ctx ρ) :
    pTy (eval env ρ ty) = eval env ρ ty :=
  eval_hasType_pTy hWT (defEq_reg hWT.envClosed h).1 hρ

private structure FundHasType (env : Env) (Δ : Ctx) (ρ : EnvCPO.α)
    (γ1 γ2 : Nat → Expr) (e ty : Expr) : Prop where
  tyEq : DefEqTy env Δ (substs ty γ1) (substs ty γ2)
  relTy : RelTyInf env Δ (substs ty γ1) (substs ty γ2) (eval env ρ ty)
  tmEq : DefEq env Δ (substs ty γ1) (substs e γ1) (substs e γ2)
  relTm : RelTmInf env Δ (substs ty γ1) (substs e γ1) (substs e γ2) (eval env ρ e)

private structure FundDefEqTy (env : Env) (Δ : Ctx) (ρ : EnvCPO.α)
    (γ1 γ2 : Nat → Expr) (A B : Expr) : Prop where
  tyEq : DefEqTy env Δ (substs A γ1) (substs B γ2)
  relTy : RelTyInf env Δ (substs A γ1) (substs B γ2) (eval env ρ A)

private structure FundDefEq (env : Env) (Δ : Ctx) (ρ : EnvCPO.α)
    (γ1 γ2 : Nat → Expr) (ty a b : Expr) : Prop where
  tyEq : DefEqTy env Δ (substs ty γ1) (substs ty γ2)
  relTy : RelTyInf env Δ (substs ty γ1) (substs ty γ2) (eval env ρ ty)
  tmEq : DefEq env Δ (substs ty γ1) (substs a γ1) (substs b γ2)
  relTm : RelTmInf env Δ (substs ty γ1) (substs a γ1) (substs b γ2) (eval env ρ a)

private theorem mkFundHasTypeSort {env : Env} {Δ : Ctx} {ρ : EnvCPO.α}
    {γ1 γ2 : Nat → Expr} {a : Expr} {l : Level}
    (hwf : CtxWF env Δ)
    (hpA : pTy (eval env ρ a) = eval env ρ a)
    (hEq : DefEq env Δ (.sort l) (substs a γ1) (substs a γ2))
    (hRTy : RelTyInf env Δ (substs a γ1) (substs a γ2) (eval env ρ a)) :
    FundHasType env Δ ρ γ1 γ2 a (.sort l) :=
  ⟨isType_sort hwf l,
   relTyInf_sort_iff.mpr ⟨⟨.refl _, isType_sort hwf l⟩, ⟨.refl _, isType_sort hwf l⟩⟩,
   hEq, (relTmInf_iff_relTyInf_of_pTy hpA).mpr hRTy⟩

private theorem mkFundDefEqSort {env : Env} {Δ : Ctx} {ρ : EnvCPO.α}
    {γ1 γ2 : Nat → Expr} {a b : Expr} {l : Level}
    (hwf : CtxWF env Δ)
    (hpA : pTy (eval env ρ a) = eval env ρ a)
    (hEq : DefEq env Δ (.sort l) (substs a γ1) (substs b γ2))
    (hRTy : RelTyInf env Δ (substs a γ1) (substs b γ2) (eval env ρ a)) :
    FundDefEq env Δ ρ γ1 γ2 (.sort l) a b :=
  ⟨isType_sort hwf l,
   relTyInf_sort_iff.mpr ⟨⟨.refl _, isType_sort hwf l⟩, ⟨.refl _, isType_sort hwf l⟩⟩,
   hEq, (relTmInf_iff_relTyInf_of_pTy hpA).mpr hRTy⟩

private theorem isType_elimW_st_ty {env : Env} (hClosed : EnvClosed env) {Γ : Ctx}
    {shape pos m : Expr} {l1 l2 lm : Level}
    (hSh : HasType env Γ shape (.sort l1))
    (hPos : HasType env (Γ.push shape) pos (.sort l2))
    (hm : HasType env (Γ.push (.w shape pos)) m (.sort lm))
    (hwf3 : CtxWF env (((Γ.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
      (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))))) :
    IsType env (((Γ.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
      (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))))
      (subst (lift m 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) := by
  let Γ3 : Ctx := (((Γ.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
      (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))))
  have hExt : ExtCtx Γ 3 Γ3 := .push _ (.push _ (.push _ .zero))
  have hm3 : HasType env (Γ3.push (.w (lift shape 3 0) (lift pos 3 1))) (lift m 3 1) (.sort lm) := by
    simpa [lift] using weaken_ext_under1 hClosed hExt hwf3 hm
  have hSh3 : HasType env Γ3 (lift shape 3 0) (.sort l1) := by
    simpa [lift] using weaken_ext hClosed hExt hwf3 hSh
  have hPos3 : HasType env (Γ3.push (lift shape 3 0)) (lift pos 3 1) (.sort l2) := by
    simpa [lift] using weaken_ext_under1 hClosed hExt hwf3 hPos
  have hv2 : HasType env Γ3 (.var 2) (lift shape 3 0) := by
    have hlk : Γ3.lookup 2 = some (lift shape 3 0) := by
      simp only [Γ3, ctx_lookup_push_succ, ctx_lookup_push_zero, Option.map_some,
        lift_lift _ 1 1 0 0 (by omega) (by omega), lift_lift _ 2 1 0 0 (by omega) (by omega)]
    exact .var hwf3 hlk
  have hv1 : HasType env Γ3 (.var 1) (.pi (subst (lift pos 3 1) (.var 2)) (lift (.w (lift shape 3 0) (lift pos 3 1)) 1 0)) := by
    have hlk : Γ3.lookup 1 = some (lift (.pi pos (lift (.w shape pos) 2 0)) 2 0) := by
      simp only [Γ3, ctx_lookup_push_succ, ctx_lookup_push_zero, Option.map_some,
        lift_lift _ 1 1 0 0 (by omega) (by omega)]
    have h := HasType.var hwf3 hlk
    have hpos_eq : subst (lift pos 3 1) (.var 2) = lift pos 2 0 := by
      rw [subst_eq_substs, substs_lift]
      conv => rhs; rw [← substs_var pos, lift_substs]
      apply substs_ext; intro i; cases i with
      | zero => simp [consSubst, liftSubstAt, lift]
      | succ j => simp [consSubst, liftSubstAt, lift]
    have hw_eq : lift (lift (.w shape pos) 2 0) 2 1 = lift (.w (lift shape 3 0) (lift pos 3 1)) 1 0 := by
      rw [lift_lift (.w shape pos) 2 2 0 1 (by omega) (by omega)]
      have h1 : lift (.w shape pos) 3 0 = .w (lift shape 3 0) (lift pos 3 1) := by simp [lift]
      rw [← h1, lift_lift (.w shape pos) 3 1 0 0 (by omega) (by omega)]
    have hpi_eq : lift (.pi pos (lift (.w shape pos) 2 0)) 2 0 =
        .pi (lift pos 2 0) (lift (lift (.w shape pos) 2 0) 2 1) := by simp [lift]
    rwa [hpi_eq, ← hpos_eq, hw_eq] at h
  exact (subst_hasType hClosed hm3 (.sup hSh3 hPos3 hv2 hv1)).isType

private theorem isType_elimWf_st_ty {env : Env} (hClosed : EnvClosed env) {Γ : Ctx}
    {l lm : Level} {shape arity m : Expr}
    (hl : l ≠ UInt64.size.toUInt64 - 1)
    (hSh : HasType env Γ shape (.sort l))
    (hAr : HasType env (Γ.push shape) arity .nat)
    (hm : HasType env (Γ.push (.wf l shape arity)) m (.sort lm))
    (hwf3 : CtxWF env (((Γ.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
      (.pi (mkFin (lift arity 1 0))
        (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))))) :
    IsType env (((Γ.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
      (.pi (mkFin (lift arity 1 0))
        (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))))
      (subst (lift m 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) := by
  let Γ3 : Ctx := (((Γ.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
      (.pi (mkFin (lift arity 1 0))
        (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))))
  have hExt : ExtCtx Γ 3 Γ3 := .push _ (.push _ (.push _ .zero))
  have hm3 : HasType env (Γ3.push (.wf l (lift shape 3 0) (lift arity 3 1))) (lift m 3 1) (.sort lm) := by
    simpa [lift] using weaken_ext_under1 hClosed hExt hwf3 hm
  have hSh3 : HasType env Γ3 (lift shape 3 0) (.sort l) := by
    simpa [lift] using weaken_ext hClosed hExt hwf3 hSh
  have hAr3 : HasType env (Γ3.push (lift shape 3 0)) (lift arity 3 1) .nat := by
    simpa [lift] using weaken_ext_under1 hClosed hExt hwf3 hAr
  have hv2 : HasType env Γ3 (.var 2) (lift shape 3 0) := by
    have hlk : Γ3.lookup 2 = some (lift shape 3 0) := by
      simp only [Γ3, ctx_lookup_push_succ, ctx_lookup_push_zero, Option.map_some,
        lift_lift _ 1 1 0 0 (by omega) (by omega), lift_lift _ 2 1 0 0 (by omega) (by omega)]
    exact .var hwf3 hlk
  have hv1 : HasType env Γ3 (.var 1) (mkVec l (.wf l (lift shape 3 0) (lift arity 3 1)) (subst (lift arity 3 1) (.var 2))) := by
    have hlk : Γ3.lookup 1 = some (lift (mkVec l (lift (.wf l shape arity) 1 0) arity) 2 0) := by
      simp only [Γ3, ctx_lookup_push_succ, ctx_lookup_push_zero, Option.map_some,
        lift_lift _ 1 1 0 0 (by omega) (by omega)]
    have h := HasType.var hwf3 hlk
    have har_eq : subst (lift arity 3 1) (.var 2) = lift arity 2 0 := by
      rw [subst_eq_substs, substs_lift]
      conv => rhs; rw [← substs_var arity, lift_substs]
      apply substs_ext; intro i; cases i with
      | zero => simp [consSubst, liftSubstAt, lift]
      | succ j => simp [consSubst, liftSubstAt, lift]
    have hwf_eq : lift (lift (.wf l shape arity) 1 0) 2 0 = .wf l (lift shape 3 0) (lift arity 3 1) := by
      rw [lift_lift (.wf l shape arity) 1 2 0 0 (by omega) (by omega)]; simp [lift]
    have h' : HasType env Γ3 (.var 1) (mkVec l (.wf l (lift shape 3 0) (lift arity 3 1)) (lift arity 2 0)) := by
      rwa [lift_mkVec, hwf_eq] at h
    rw [har_eq]; exact h'
  exact (subst_hasType hClosed hm3 (.supf hl hSh3 hAr3 hv2 hv1)).isType

private theorem substs_lift_c1 (e : Expr) (k : Nat) (γ : Nat → Expr) :
    substs (lift e k 1) (upSubstN (k + 1) γ) = lift (substs e (upSubst γ)) k 1 := by
  rw [substs_lift, lift_substs]
  apply substs_ext; intro i
  cases i with
  | zero =>
    have h0 : upSubstN (k + 1) γ 0 = .var 0 := rfl
    simp [h0, upSubst, consSubst, liftSubstAt, lift]
  | succ j =>
    simp only [upSubst, consSubst, liftSubst, liftSubstAt, ge_iff_le, Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte]
    have hupN : ∀ m (γ : Nat → Expr), upSubstN m γ (j + m) = lift (γ j) m 0 := by
      intro m γ; induction m with
      | zero => simp [upSubstN, lift_zero]
      | succ m ih =>
        rw [show j + (m + 1) = (j + m) + 1 by omega]
        change lift (upSubstN m γ (j + m)) 1 0 = lift (γ j) (m + 1) 0
        rw [ih]; exact lift_lift (γ j) m 1 0 0 (Nat.le_refl 0) (by omega)
    rw [show j + 1 + k = j + (k + 1) by omega, hupN (k + 1) γ,
        lift_lift (γ j) 1 k 0 1 (by omega) (by omega)]
    rw [show 1 + k = k + 1 by omega]

private theorem substs_lift_c0 (e : Expr) (k : Nat) (γ : Nat → Expr) :
    substs (lift e k 0) (upSubstN k γ) = lift (substs e γ) k 0 := by
  rw [substs_lift, lift_substs]
  apply substs_ext; intro i
  simp only [liftSubstAt, Nat.zero_le, ↓reduceIte]
  induction k generalizing i with
  | zero => simp [upSubstN, lift_zero]
  | succ m ih =>
    rw [show i + (m + 1) = (i + m) + 1 by omega]
    change lift (upSubstN m γ (i + m)) 1 0 = lift (γ i) (m + 1) 0
    rw [ih]; exact lift_lift (γ i) m 1 0 0 (Nat.le_refl 0) (by omega)

private theorem substs_elimW_ctx2 (shape pos : Expr) (γ : Nat → Expr) :
    substs (.pi pos (lift (.w shape pos) 2 0)) (upSubst γ) =
      .pi (substs pos (upSubst γ)) (lift (.w (substs shape γ) (substs pos (upSubst γ))) 2 0) := by
  simp only [substs]
  have h := substs_lift_c0 (.w shape pos) 2 γ
  simpa [upSubstN, substs] using congrArg (Expr.pi (substs pos (upSubst γ))) h

private theorem substs_elimW_ctx3 (pos m : Expr) (γ : Nat → Expr) :
    substs (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))) (upSubst (upSubst γ)) =
      .pi (lift (substs pos (upSubst γ)) 1 0) (subst (lift (substs m (upSubst γ)) 3 1) (.app (.var 1) (.var 0))) := by
  simp only [substs, substs_subst, substs_lift1_up]
  congr 1; congr 1
  have h := substs_lift_c1 m 3 γ
  simpa [upSubstN] using h

private theorem substs_elimW_st_ty (shape pos m : Expr) (γ : Nat → Expr) :
    substs (subst (lift m 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1)))
        (upSubst (upSubst (upSubst γ))) =
      subst (lift (substs m (upSubst γ)) 3 1)
        (.sup (lift (substs shape γ) 3 0) (lift (substs pos (upSubst γ)) 3 1) (.var 2) (.var 1)) := by
  simp only [substs, substs_subst]
  have hm := substs_lift_c1 m 3 γ
  have hs := substs_lift_c0 shape 3 γ
  have hp := substs_lift_c1 pos 3 γ
  simp only [upSubstN] at hm hs hp
  rw [hm, hs, hp]; rfl

private theorem substs_elimWf_ctx2 (l : Level) (shape arity : Expr) (γ : Nat → Expr) :
    substs (mkVec l (lift (.wf l shape arity) 1 0) arity) (upSubst γ) =
      mkVec l (lift (.wf l (substs shape γ) (substs arity (upSubst γ))) 1 0) (substs arity (upSubst γ)) := by
  rw [substs_mkVec, substs_lift1_up]; rfl

private theorem substs_elimWf_ctx3 (l : Level) (shape arity m : Expr) (γ : Nat → Expr) :
    substs (.pi (mkFin (lift arity 1 0))
        (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0))))
        (upSubst (upSubst γ)) =
      .pi (mkFin (lift (substs arity (upSubst γ)) 1 0))
        (subst (lift (substs m (upSubst γ)) 3 1)
          (mkNth l (lift (.wf l (substs shape γ) (substs arity (upSubst γ))) 3 0)
            (lift (substs arity (upSubst γ)) 2 0) (.var 1) (.var 0))) := by
  simp only [substs, substs_mkFin, substs_subst, substs_mkNth, substs_lift1_up]
  have hm := substs_lift_c1 m 3 γ
  have hw := substs_lift_c0 (.wf l shape arity) 3 γ
  have ha := substs_lift_c0 arity 2 (upSubst γ)
  simp only [upSubstN, substs] at hm hw ha
  rw [hm, hw, ha]; rfl

private theorem substs_elimWf_st_ty (l : Level) (shape arity m : Expr) (γ : Nat → Expr) :
    substs (subst (lift m 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1)))
        (upSubst (upSubst (upSubst γ))) =
      subst (lift (substs m (upSubst γ)) 3 1)
        (.supf l (lift (substs shape γ) 3 0) (lift (substs arity (upSubst γ)) 3 1) (.var 2) (.var 1)) := by
  simp only [substs, substs_subst]
  have hm := substs_lift_c1 m 3 γ
  have hs := substs_lift_c0 shape 3 γ
  have ha := substs_lift_c1 arity 3 γ
  simp only [upSubstN] at hm hs ha
  rw [hm, hs, ha]; rfl

private theorem relTmInf_symm_vecLenD {env : Env} {ctx : Ctx} {t1 t2 : Expr} {cs : D}
    (h12 : RelTmInf env ctx .nat t1 t2 (vecLenD cs)) :
    RelTmInf env ctx .nat t2 t1 (vecLenD cs) := by
  change RelTmInf env ctx .nat t2 t1 (Dom.sup (fun k => (vecLenD_k k).fn cs))
  refine relTmInf_sup _ (fun k => vecLenD_k_mono k cs) (fun k => ?_)
  suffices h : ∀ k {a b : Expr} {x : D},
      RelTmInf env ctx .nat a b ((vecLenD_k k).fn x) →
      RelTmInf env ctx .nat b a ((vecLenD_k k).fn x) from
    h k (relTmInf_mono (Dom.le_sup (fun j => (vecLenD_k j).fn cs) (fun j => vecLenD_k_mono j cs) k) h12)
  intro k; induction k with
  | zero => intro _ _ _ _; exact relTmInf_bot _ _ _ _ _
  | succ k ih =>
    intro a b x h12k
    change RelTmInf env ctx .nat b a
      (match unfoldD x with | .pair _ rest _ => succD ((vecLenD_k k).fn rest) | _ => botD)
    cases hx : unfoldD x with
    | pair _ rest _ =>
      change RelTmInf env ctx .nat a b
        (match unfoldD x with | .pair _ rest _ => succD ((vecLenD_k k).fn rest) | _ => botD) at h12k
      rw [hx] at h12k
      obtain ⟨k1, k2, hr1, hr2, heq, hrk⟩ := relTmInf_succ_iff.mp h12k
      exact relTmInf_succ_iff.mpr ⟨k2, k1, hr2, hr1, .symm heq, ih hrk⟩
    | _ => exact relTmInf_bot _ _ _ _ _

private theorem elimW_st_conv_right {env : Env} (hClosed : EnvClosed env) {Δ : Ctx}
    {l1 l2 lm : Level} {s1 s2 p1 p2 m1 m2 st2 : Expr}
    (hShEq : DefEq env Δ (.sort l1) s1 s2)
    (hPosEq : DefEq env (Δ.push s1) (.sort l2) p1 p2)
    (hmEq : DefEq env (Δ.push (.w s1 p1)) (.sort lm) m1 m2)
    (hst : HasType env
      (((Δ.push s1).push (.pi p1 (lift (.w s1 p1) 2 0))).push
        (.pi (lift p1 1 0) (subst (lift m1 3 1) (.app (.var 1) (.var 0)))))
      st2 (subst (lift m1 3 1) (.sup (lift s1 3 0) (lift p1 3 1) (.var 2) (.var 1)))) :
    HasType env
      (((Δ.push s2).push (.pi p2 (lift (.w s2 p2) 2 0))).push
        (.pi (lift p2 1 0) (subst (lift m2 3 1) (.app (.var 1) (.var 0)))))
      st2 (subst (lift m2 3 1) (.sup (lift s2 3 0) (lift p2 3 1) (.var 2) (.var 1))) := by
  have ⟨hSh1, hSh2⟩ := defEq_reg hClosed hShEq
  have ⟨hPos1, hPos2_1⟩ := defEq_reg hClosed hPosEq
  have hwfΔ := hasType_ctxWF hSh1
  have hPos2 : HasType env (Δ.push s2) p2 (.sort l2) :=
    ctxConv_hasType_push hClosed hShEq hPos2_1
  have hWEq : DefEq env Δ (.sort (max l1 l2)) (.w s1 p1) (.w s2 p2) := .congW hShEq hPosEq hPos2
  have hwf1 : CtxWF env (Δ.push s1) := .cons hwfΔ hSh1
  have hwf1_2 : CtxWF env (Δ.push s2) := .cons hwfΔ hSh2
  have hwf1p : CtxWF env ((Δ.push s1).push p1) := .cons hwf1 hPos1
  have hwf2p : CtxWF env ((Δ.push s2).push p2) := .cons hwf1_2 hPos2
  have hCtx2Eq : DefEq env (Δ.push s1) (.sort (max l2 (max l1 l2)))
      (.pi p1 (lift (.w s1 p1) 2 0)) (.pi p2 (lift (.w s2 p2) 2 0)) :=
    .congPi hPosEq (by simpa [lift] using liftCong_ext hClosed (.push _ (.push _ .zero)) hwf1p hWEq)
      (by
        have h := weaken_ext hClosed (.push _ (.push _ .zero)) hwf2p (defEq_reg hClosed hWEq).2
        have h' := ctxConv_hasType hClosed (.pushSame p2 (.push (.refl Δ) hSh1 hShEq)) h
        simpa [lift] using h')
  have hwf2 : CtxWF env ((Δ.push s1).push (.pi p1 (lift (.w s1 p1) 2 0))) :=
    .cons hwf1 (defEq_reg hClosed hCtx2Eq).1
  have hwf2_2 : CtxWF env ((Δ.push s2).push (.pi p2 (lift (.w s2 p2) 2 0))) :=
    .cons hwf1_2 (ctxConv_hasType_push hClosed hShEq (defEq_reg hClosed hCtx2Eq).2)
  have hPosL12 : DefEq env ((Δ.push s1).push (.pi p1 (lift (.w s1 p1) 2 0))) (.sort l2)
      (lift p1 1 0) (lift p2 1 0) := by
    simpa [lift] using liftCong_ext hClosed (.push _ .zero) hwf2 hPosEq
  have hwf2p1 : CtxWF env (((Δ.push s1).push (.pi p1 (lift (.w s1 p1) 2 0))).push (lift p1 1 0)) :=
    .cons hwf2 (defEq_reg hClosed hPosL12).1
  have hwf2p2 : CtxWF env (((Δ.push s2).push (.pi p2 (lift (.w s2 p2) 2 0))).push (lift p2 1 0)) :=
    .cons hwf2_2 (by simpa [lift] using weaken_ext hClosed (.push _ .zero) hwf2_2 hPos2)
  have hExt3_1 : ExtCtx Δ 3 (((Δ.push s1).push (.pi p1 (lift (.w s1 p1) 2 0))).push (lift p1 1 0)) :=
    .push _ (.push _ (.push _ .zero))
  have hExt3_2 : ExtCtx Δ 3 (((Δ.push s2).push (.pi p2 (lift (.w s2 p2) 2 0))).push (lift p2 1 0)) :=
    .push _ (.push _ (.push _ .zero))
  have hv1_0_1 : HasType env (((Δ.push s1).push (.pi p1 (lift (.w s1 p1) 2 0))).push (lift p1 1 0))
      (.app (.var 1) (.var 0)) (lift (.w s1 p1) 3 0) := by
    let Γp1 : Ctx := ((Δ.push s1).push (.pi p1 (lift (.w s1 p1) 2 0))).push (lift p1 1 0)
    have hv1 : HasType env Γp1 (.var 1) (.pi (lift p1 2 0) (lift (.w s1 p1) 4 0)) := by
      have hlk : Γp1.lookup 1 = some (lift (.pi p1 (lift (.w s1 p1) 2 0)) 2 0) := by
        simp [Γp1, ctx_lookup_push_succ, ctx_lookup_push_zero, lift_lift _ 1 1 0 0 (by omega) (by omega)]
      have h := HasType.var hwf2p1 hlk
      have hlp : lift (.pi p1 (lift (.w s1 p1) 2 0)) 2 0 = .pi (lift p1 2 0) (lift (.w s1 p1) 4 0) := by
        have h1 : lift (.pi p1 (lift (.w s1 p1) 2 0)) 2 0 = .pi (lift p1 2 0) (lift (lift (.w s1 p1) 2 0) 2 1) := rfl
        rw [h1, lift_lift (.w s1 p1) 2 2 0 1 (by omega) (by omega)]
      rwa [hlp] at h
    have hv0 : HasType env Γp1 (.var 0) (lift p1 2 0) := by
      have hlk : Γp1.lookup 0 = some (lift (lift p1 1 0) 1 0) := ctx_lookup_push_zero _ _
      have h := HasType.var hwf2p1 hlk
      rwa [lift_lift p1 1 1 0 0 (by omega) (by omega)] at h
    have h := HasType.app hv1 hv0
    have hs : subst (lift (.w s1 p1) 4 0) (.var 0) = lift (.w s1 p1) 3 0 := by
      rw [subst_eq_substs, substs_lift]
      conv => rhs; rw [← substs_var (.w s1 p1), lift_substs]
      apply substs_ext; intro i; simp [consSubst, liftSubstAt, lift]
    rwa [hs] at h
  have hv1_0_2 : HasType env (((Δ.push s2).push (.pi p2 (lift (.w s2 p2) 2 0))).push (lift p2 1 0))
      (.app (.var 1) (.var 0)) (lift (.w s2 p2) 3 0) := by
    let Γp2 : Ctx := ((Δ.push s2).push (.pi p2 (lift (.w s2 p2) 2 0))).push (lift p2 1 0)
    have hv1 : HasType env Γp2 (.var 1) (.pi (lift p2 2 0) (lift (.w s2 p2) 4 0)) := by
      have hlk : Γp2.lookup 1 = some (lift (.pi p2 (lift (.w s2 p2) 2 0)) 2 0) := by
        simp [Γp2, ctx_lookup_push_succ, ctx_lookup_push_zero, lift_lift _ 1 1 0 0 (by omega) (by omega)]
      have h := HasType.var hwf2p2 hlk
      have hlp : lift (.pi p2 (lift (.w s2 p2) 2 0)) 2 0 = .pi (lift p2 2 0) (lift (.w s2 p2) 4 0) := by
        have h1 : lift (.pi p2 (lift (.w s2 p2) 2 0)) 2 0 = .pi (lift p2 2 0) (lift (lift (.w s2 p2) 2 0) 2 1) := rfl
        rw [h1, lift_lift (.w s2 p2) 2 2 0 1 (by omega) (by omega)]
      rwa [hlp] at h
    have hv0 : HasType env Γp2 (.var 0) (lift p2 2 0) := by
      have hlk : Γp2.lookup 0 = some (lift (lift p2 1 0) 1 0) := ctx_lookup_push_zero _ _
      have h := HasType.var hwf2p2 hlk
      rwa [lift_lift p2 1 1 0 0 (by omega) (by omega)] at h
    have h := HasType.app hv1 hv0
    have hs : subst (lift (.w s2 p2) 4 0) (.var 0) = lift (.w s2 p2) 3 0 := by
      rw [subst_eq_substs, substs_lift]
      conv => rhs; rw [← substs_var (.w s2 p2), lift_substs]
      apply substs_ext; intro i; simp [consSubst, liftSubstAt, lift]
    rwa [hs] at h
  have hm3_12 : DefEq env ((((Δ.push s1).push (.pi p1 (lift (.w s1 p1) 2 0))).push (lift p1 1 0)).push (lift (.w s1 p1) 3 0))
      (.sort lm) (lift m1 3 1) (lift m2 3 1) := by
    simpa [lift] using liftCong_ext_under1 hClosed hExt3_1 hwf2p1 hmEq
  have hm2_w : HasType env (Δ.push (.w s2 p2)) m2 (.sort lm) :=
    ctxConv_hasType_push hClosed hWEq (defEq_reg hClosed hmEq).2
  have hm3_2 : HasType env ((((Δ.push s2).push (.pi p2 (lift (.w s2 p2) 2 0))).push (lift p2 1 0)).push (lift (.w s2 p2) 3 0))
      (lift m2 3 1) (.sort lm) := by
    simpa [lift] using weaken_ext_under1 hClosed hExt3_2 hwf2p2 hm2_w
  have hCtx3Eq : DefEq env ((Δ.push s1).push (.pi p1 (lift (.w s1 p1) 2 0))) (.sort (max l2 lm))
      (.pi (lift p1 1 0) (subst (lift m1 3 1) (.app (.var 1) (.var 0))))
      (.pi (lift p2 1 0) (subst (lift m2 3 1) (.app (.var 1) (.var 0)))) :=
    .congPi hPosL12
      (by simpa [subst, substAt] using subst_defEq hClosed hm3_12 hv1_0_1)
      (by
        have h := subst_hasType hClosed hm3_2 hv1_0_2
        have hctx : CtxDefEq env (((Δ.push s1).push (.pi p1 (lift (.w s1 p1) 2 0))).push (lift p2 1 0))
            (((Δ.push s2).push (.pi p2 (lift (.w s2 p2) 2 0))).push (lift p2 1 0)) :=
          .pushSame _ (.push (.push (.refl Δ) hSh1 hShEq) (defEq_reg hClosed hCtx2Eq).1 hCtx2Eq)
        exact ctxConv_hasType hClosed hctx (by simpa [subst, substAt] using h))
  have hCtxDef1 : CtxDefEq env (Δ.push s2) (Δ.push s1) := .push (.refl Δ) hSh2 (.symm hShEq)
  have hCtx2Eq_2 : DefEq env (Δ.push s2) (.sort (max l2 (max l1 l2)))
      (.pi p2 (lift (.w s2 p2) 2 0)) (.pi p1 (lift (.w s1 p1) 2 0)) :=
    .symm (ctxConv_defEq hClosed hCtxDef1 hCtx2Eq)
  have hCtxDef2 : CtxDefEq env ((Δ.push s2).push (.pi p2 (lift (.w s2 p2) 2 0)))
      ((Δ.push s1).push (.pi p1 (lift (.w s1 p1) 2 0))) :=
    .push hCtxDef1 (defEq_reg hClosed hCtx2Eq_2).1 hCtx2Eq_2
  have hCtx3Eq_2 : DefEq env ((Δ.push s2).push (.pi p2 (lift (.w s2 p2) 2 0))) (.sort (max l2 lm))
      (.pi (lift p2 1 0) (subst (lift m2 3 1) (.app (.var 1) (.var 0))))
      (.pi (lift p1 1 0) (subst (lift m1 3 1) (.app (.var 1) (.var 0)))) :=
    .symm (ctxConv_defEq hClosed hCtxDef2 hCtx3Eq)
  have hCtxDef : CtxDefEq env
      (((Δ.push s2).push (.pi p2 (lift (.w s2 p2) 2 0))).push
        (.pi (lift p2 1 0) (subst (lift m2 3 1) (.app (.var 1) (.var 0)))))
      (((Δ.push s1).push (.pi p1 (lift (.w s1 p1) 2 0))).push
        (.pi (lift p1 1 0) (subst (lift m1 3 1) (.app (.var 1) (.var 0))))) :=
    .push hCtxDef2 (defEq_reg hClosed hCtx3Eq_2).1 hCtx3Eq_2
  have hst' := ctxConv_hasType hClosed hCtxDef hst
  have hwf3_2 := hasType_ctxWF hst'
  let Γ3 : Ctx := ((Δ.push s2).push (.pi p2 (lift (.w s2 p2) 2 0))).push
      (.pi (lift p2 1 0) (subst (lift m2 3 1) (.app (.var 1) (.var 0))))
  have hExt3_f : ExtCtx Δ 3 Γ3 := .push _ (.push _ (.push _ .zero))
  have hm3_f : DefEq env (Γ3.push (lift (.w s1 p1) 3 0)) (.sort lm) (lift m1 3 1) (lift m2 3 1) :=
    liftCong_ext_under1 hClosed hExt3_f hwf3_2 hmEq
  have hSh3 : DefEq env Γ3 (.sort l1) (lift s1 3 0) (lift s2 3 0) :=
    liftCong_ext hClosed hExt3_f hwf3_2 hShEq
  have hPos3 : DefEq env (Γ3.push (lift s1 3 0)) (.sort l2) (lift p1 3 1) (lift p2 3 1) :=
    liftCong_ext_under1 hClosed hExt3_f hwf3_2 hPosEq
  have hW3 : DefEq env Γ3 (.sort (max l1 l2)) (.w (lift s1 3 0) (lift p1 3 1)) (.w (lift s2 3 0) (lift p2 3 1)) := by
    have h := liftCong_ext hClosed hExt3_f hwf3_2 hWEq
    have h1 : lift (.w s1 p1) 3 0 = .w (lift s1 3 0) (lift p1 3 1) := by simp [lift]
    have h2 : lift (.w s2 p2) 3 0 = .w (lift s2 3 0) (lift p2 3 1) := by simp [lift]
    rwa [h1, h2] at h
  have hv2_2 : HasType env Γ3 (.var 2) (lift s2 3 0) := by
    have hlk : Γ3.lookup 2 = some (lift s2 3 0) := by
      simp [Γ3, ctx_lookup_push_succ, ctx_lookup_push_zero,
        lift_lift _ 1 1 0 0 (by omega) (by omega), lift_lift _ 2 1 0 0 (by omega) (by omega)]
    exact .var hwf3_2 hlk
  have hv2_1 : HasType env Γ3 (.var 2) (lift s1 3 0) := .conv hv2_2 (.symm (.ofSort hSh3))
  have hpos_sub : ∀ p, subst (lift p 3 1) (.var 2) = lift p 2 0 := fun p => by
    rw [subst_eq_substs, substs_lift]
    conv => rhs; rw [← substs_var p, lift_substs]
    apply substs_ext; intro i; cases i with
    | zero => simp [consSubst, liftSubstAt, lift]
    | succ j => simp [consSubst, liftSubstAt, lift]
  have hv1_2 : HasType env Γ3 (.var 1) (.pi (subst (lift p2 3 1) (.var 2)) (lift (.w (lift s2 3 0) (lift p2 3 1)) 1 0)) := by
    have hlk : Γ3.lookup 1 = some (lift (.pi p2 (lift (.w s2 p2) 2 0)) 2 0) := by
      simp [Γ3, ctx_lookup_push_succ, ctx_lookup_push_zero, lift_lift _ 1 1 0 0 (by omega) (by omega)]
    have h := HasType.var hwf3_2 hlk
    have hlp : lift (.pi p2 (lift (.w s2 p2) 2 0)) 2 0 =
        .pi (subst (lift p2 3 1) (.var 2)) (lift (.w (lift s2 3 0) (lift p2 3 1)) 1 0) := by
      have h1 : lift (.pi p2 (lift (.w s2 p2) 2 0)) 2 0 = .pi (lift p2 2 0) (lift (lift (.w s2 p2) 2 0) 2 1) := rfl
      have hw : lift (lift (.w s2 p2) 2 0) 2 1 = lift (.w (lift s2 3 0) (lift p2 3 1)) 1 0 := by
        rw [lift_lift (.w s2 p2) 2 2 0 1 (by omega) (by omega)]
        have h2 : lift (.w s2 p2) 3 0 = .w (lift s2 3 0) (lift p2 3 1) := by simp [lift]
        rw [← h2, lift_lift (.w s2 p2) 3 1 0 0 (by omega) (by omega)]
      rw [h1, hpos_sub p2, hw]
    rwa [hlp] at h
  have hpi12 : DefEq env Γ3 (.sort (max l2 (max l1 l2)))
      (.pi (subst (lift p1 3 1) (.var 2)) (lift (.w (lift s1 3 0) (lift p1 3 1)) 1 0))
      (.pi (subst (lift p2 3 1) (.var 2)) (lift (.w (lift s2 3 0) (lift p2 3 1)) 1 0)) := by
    have hp_sub : DefEq env Γ3 (.sort l2) (subst (lift p1 3 1) (.var 2)) (subst (lift p2 3 1) (.var 2)) :=
      subst_defEq hClosed hPos3 hv2_1
    have hwf_p1 : CtxWF env (Γ3.push (subst (lift p1 3 1) (.var 2))) := .cons hwf3_2 (defEq_reg hClosed hp_sub).1
    have hwf_p2 : CtxWF env (Γ3.push (subst (lift p2 3 1) (.var 2))) := .cons hwf3_2 (defEq_reg hClosed hp_sub).2
    exact .congPi hp_sub
      (liftCong_ext hClosed (.push _ .zero) hwf_p1 hW3)
      (weaken_ext hClosed (.push _ .zero) hwf_p2 (defEq_reg hClosed hW3).2)
  have hv1_1 : HasType env Γ3 (.var 1) (.pi (subst (lift p1 3 1) (.var 2)) (lift (.w (lift s1 3 0) (lift p1 3 1)) 1 0)) :=
    .conv hv1_2 (.symm (.ofSort hpi12))
  have hPos3_2 : HasType env (Γ3.push (lift s2 3 0)) (lift p2 3 1) (.sort l2) :=
    ctxConv_hasType_push hClosed hSh3 (defEq_reg hClosed hPos3).2
  have hsup12 : DefEq env Γ3 (.w (lift s1 3 0) (lift p1 3 1))
      (.sup (lift s1 3 0) (lift p1 3 1) (.var 2) (.var 1))
      (.sup (lift s2 3 0) (lift p2 3 1) (.var 2) (.var 1)) :=
    .congSup (.refl hv2_1) (.refl hv1_1)
      (.sup (defEq_reg hClosed hSh3).1 (defEq_reg hClosed hPos3).1 hv2_1 hv1_1)
      (.conv (.sup (defEq_reg hClosed hSh3).2 hPos3_2 hv2_2 hv1_2) (.symm (.ofSort hW3)))
  have hm3_f' : DefEq env (Γ3.push (.w (lift s1 3 0) (lift p1 3 1))) (.sort lm) (lift m1 3 1) (lift m2 3 1) := by
    have h1 : lift (.w s1 p1) 3 0 = .w (lift s1 3 0) (lift p1 3 1) := by simp [lift]
    rwa [h1] at hm3_f
  have hconv := substCong hClosed hm3_f' (isType_sort (hasType_ctxWF (defEq_reg hClosed hm3_f').1) lm) hsup12
  exact .conv hst' (.ofSort hconv)

private theorem elimWf_st_conv_right {env : Env} (hClosed : EnvClosed env) {Δ : Ctx}
    {l lm : Level} {s1 s2 n1 n2 m1 m2 st2 : Expr}
    (hl : l ≠ UInt64.size.toUInt64 - 1)
    (hShEq : DefEq env Δ (.sort l) s1 s2)
    (hArEq : DefEq env (Δ.push s1) .nat n1 n2)
    (hmEq : DefEq env (Δ.push (.wf l s1 n1)) (.sort lm) m1 m2)
    (hst : HasType env
      (((Δ.push s1).push (mkVec l (lift (.wf l s1 n1) 1 0) n1)).push
        (.pi (mkFin (lift n1 1 0))
          (subst (lift m1 3 1) (mkNth l (lift (.wf l s1 n1) 3 0) (lift n1 2 0) (.var 1) (.var 0)))))
      st2 (subst (lift m1 3 1) (.supf l (lift s1 3 0) (lift n1 3 1) (.var 2) (.var 1)))) :
    HasType env
      (((Δ.push s2).push (mkVec l (lift (.wf l s2 n2) 1 0) n2)).push
        (.pi (mkFin (lift n2 1 0))
          (subst (lift m2 3 1) (mkNth l (lift (.wf l s2 n2) 3 0) (lift n2 2 0) (.var 1) (.var 0)))))
      st2 (subst (lift m2 3 1) (.supf l (lift s2 3 0) (lift n2 3 1) (.var 2) (.var 1))) := by
  have ⟨hSh1, hSh2⟩ := defEq_reg hClosed hShEq
  have ⟨hAr1, hAr2_1⟩ := defEq_reg hClosed hArEq
  have hwfΔ := hasType_ctxWF hSh1
  have hAr2 : HasType env (Δ.push s2) n2 .nat :=
    ctxConv_hasType_push hClosed hShEq hAr2_1
  have hWfEq : DefEq env Δ (.sort l) (.wf l s1 n1) (.wf l s2 n2) := .congWf hl hShEq hArEq hAr2
  have hwf1 : CtxWF env (Δ.push s1) := .cons hwfΔ hSh1
  have hwf1_2 : CtxWF env (Δ.push s2) := .cons hwfΔ hSh2
  have hCtx2Eq : DefEq env (Δ.push s1) (.sort l)
      (mkVec l (lift (.wf l s1 n1) 1 0) n1) (mkVec l (lift (.wf l s2 n2) 1 0) n2) :=
    defEq_mkVec_uncond hClosed hl (by simpa [lift] using liftCong_ext hClosed (.push _ .zero) hwf1 hWfEq) hArEq
  have hwf2 : CtxWF env ((Δ.push s1).push (mkVec l (lift (.wf l s1 n1) 1 0) n1)) :=
    .cons hwf1 (defEq_reg hClosed hCtx2Eq).1
  have hwf2_2 : CtxWF env ((Δ.push s2).push (mkVec l (lift (.wf l s2 n2) 1 0) n2)) :=
    .cons hwf1_2 (ctxConv_hasType_push hClosed hShEq (defEq_reg hClosed hCtx2Eq).2)
  have hArL12 : DefEq env ((Δ.push s1).push (mkVec l (lift (.wf l s1 n1) 1 0) n1)) .nat
      (lift n1 1 0) (lift n2 1 0) := by
    simpa [lift] using liftCong_ext hClosed (.push _ .zero) hwf2 hArEq
  have hFin12 : DefEq env ((Δ.push s1).push (mkVec l (lift (.wf l s1 n1) 1 0) n1)) (.sort 0)
      (mkFin (lift n1 1 0)) (mkFin (lift n2 1 0)) :=
    defEq_mkFin_uncond hClosed hArL12
  have hwf2f1 : CtxWF env (((Δ.push s1).push (mkVec l (lift (.wf l s1 n1) 1 0) n1)).push (mkFin (lift n1 1 0))) :=
    .cons hwf2 (defEq_reg hClosed hFin12).1
  have hwf2f2 : CtxWF env (((Δ.push s2).push (mkVec l (lift (.wf l s2 n2) 1 0) n2)).push (mkFin (lift n2 1 0))) :=
    .cons hwf2_2 (hasType_mkFin (by simpa [lift] using weaken_ext hClosed (.push _ .zero) hwf2_2 hAr2))
  have hExt3_1 : ExtCtx Δ 3 (((Δ.push s1).push (mkVec l (lift (.wf l s1 n1) 1 0) n1)).push (mkFin (lift n1 1 0))) :=
    .push _ (.push _ (.push _ .zero))
  have hExt3_2 : ExtCtx Δ 3 (((Δ.push s2).push (mkVec l (lift (.wf l s2 n2) 1 0) n2)).push (mkFin (lift n2 1 0))) :=
    .push _ (.push _ (.push _ .zero))
  have hWf3_12 : DefEq env (((Δ.push s1).push (mkVec l (lift (.wf l s1 n1) 1 0) n1)).push (mkFin (lift n1 1 0))) (.sort l)
      (lift (.wf l s1 n1) 3 0) (lift (.wf l s2 n2) 3 0) := by
    simpa [lift] using liftCong_ext hClosed hExt3_1 hwf2f1 hWfEq
  have hAr3_12 : DefEq env (((Δ.push s1).push (mkVec l (lift (.wf l s1 n1) 1 0) n1)).push (mkFin (lift n1 1 0))) .nat
      (lift n1 2 0) (lift n2 2 0) := by
    simpa [lift] using liftCong_ext hClosed (.push _ (.push _ .zero)) hwf2f1 hArEq
  have hv1_1 : HasType env (((Δ.push s1).push (mkVec l (lift (.wf l s1 n1) 1 0) n1)).push (mkFin (lift n1 1 0)))
      (.var 1) (mkVec l (lift (.wf l s1 n1) 3 0) (lift n1 2 0)) := by
    have hlk : Ctx.lookup (((Δ.push s1).push (mkVec l (lift (.wf l s1 n1) 1 0) n1)).push (mkFin (lift n1 1 0))) 1 =
        some (lift (mkVec l (lift (.wf l s1 n1) 1 0) n1) 2 0) := by
      simp [ctx_lookup_push_succ, ctx_lookup_push_zero, lift_lift _ 1 1 0 0 (by omega) (by omega)]
    have h := HasType.var hwf2f1 hlk
    rwa [lift_mkVec, lift_lift (.wf l s1 n1) 1 2 0 0 (by omega) (by omega)] at h
  have hv0_1 : HasType env (((Δ.push s1).push (mkVec l (lift (.wf l s1 n1) 1 0) n1)).push (mkFin (lift n1 1 0)))
      (.var 0) (mkFin (lift n1 2 0)) := by
    have hlk : Ctx.lookup (((Δ.push s1).push (mkVec l (lift (.wf l s1 n1) 1 0) n1)).push (mkFin (lift n1 1 0))) 0 =
        some (lift (mkFin (lift n1 1 0)) 1 0) := ctx_lookup_push_zero _ _
    have h := HasType.var hwf2f1 hlk
    rwa [lift_mkFin, lift_lift n1 1 1 0 0 (by omega) (by omega)] at h
  have hnth12 : DefEq env (((Δ.push s1).push (mkVec l (lift (.wf l s1 n1) 1 0) n1)).push (mkFin (lift n1 1 0)))
      (lift (.wf l s1 n1) 3 0)
      (mkNth l (lift (.wf l s1 n1) 3 0) (lift n1 2 0) (.var 1) (.var 0))
      (mkNth l (lift (.wf l s2 n2) 3 0) (lift n2 2 0) (.var 1) (.var 0)) :=
    defEq_mkNth_uncond hClosed hl hWf3_12 hAr3_12 (.refl hv1_1) (.refl hv0_1)
  have hm3_12 : DefEq env ((((Δ.push s1).push (mkVec l (lift (.wf l s1 n1) 1 0) n1)).push (mkFin (lift n1 1 0))).push (lift (.wf l s1 n1) 3 0))
      (.sort lm) (lift m1 3 1) (lift m2 3 1) := by
    simpa [lift] using liftCong_ext_under1 hClosed hExt3_1 hwf2f1 hmEq
  have hm2_w : HasType env (Δ.push (.wf l s2 n2)) m2 (.sort lm) :=
    ctxConv_hasType_push hClosed hWfEq (defEq_reg hClosed hmEq).2
  have hm3_2 : HasType env ((((Δ.push s2).push (mkVec l (lift (.wf l s2 n2) 1 0) n2)).push (mkFin (lift n2 1 0))).push (lift (.wf l s2 n2) 3 0))
      (lift m2 3 1) (.sort lm) := by
    simpa [lift] using weaken_ext_under1 hClosed hExt3_2 hwf2f2 hm2_w
  have hnth2 : HasType env (((Δ.push s2).push (mkVec l (lift (.wf l s2 n2) 1 0) n2)).push (mkFin (lift n2 1 0)))
      (mkNth l (lift (.wf l s2 n2) 3 0) (lift n2 2 0) (.var 1) (.var 0)) (lift (.wf l s2 n2) 3 0) := by
    let Γf2 : Ctx := ((Δ.push s2).push (mkVec l (lift (.wf l s2 n2) 1 0) n2)).push (mkFin (lift n2 1 0))
    have hv1_2 : HasType env Γf2 (.var 1) (mkVec l (lift (.wf l s2 n2) 3 0) (lift n2 2 0)) := by
      have hlk : Γf2.lookup 1 = some (lift (mkVec l (lift (.wf l s2 n2) 1 0) n2) 2 0) := by
        simp [Γf2, ctx_lookup_push_succ, ctx_lookup_push_zero, lift_lift _ 1 1 0 0 (by omega) (by omega)]
      have h := HasType.var hwf2f2 hlk
      rwa [lift_mkVec, lift_lift (.wf l s2 n2) 1 2 0 0 (by omega) (by omega)] at h
    have hv0_2 : HasType env Γf2 (.var 0) (mkFin (lift n2 2 0)) := by
      have hlk : Γf2.lookup 0 = some (lift (mkFin (lift n2 1 0)) 1 0) := ctx_lookup_push_zero _ _
      have h := HasType.var hwf2f2 hlk
      rwa [lift_mkFin, lift_lift n2 1 1 0 0 (by omega) (by omega)] at h
    exact (defEq_reg hClosed (defEq_mkNth_uncond hClosed hl
      (.refl (weaken_ext hClosed hExt3_2 hwf2f2 (defEq_reg hClosed hWfEq).2))
      (.refl (weaken_ext hClosed (.push _ (.push _ .zero)) hwf2f2 hAr2))
      (.refl hv1_2) (.refl hv0_2))).1
  have hCtx3Eq : DefEq env ((Δ.push s1).push (mkVec l (lift (.wf l s1 n1) 1 0) n1)) (.sort (max 0 lm))
      (.pi (mkFin (lift n1 1 0)) (subst (lift m1 3 1) (mkNth l (lift (.wf l s1 n1) 3 0) (lift n1 2 0) (.var 1) (.var 0))))
      (.pi (mkFin (lift n2 1 0)) (subst (lift m2 3 1) (mkNth l (lift (.wf l s2 n2) 3 0) (lift n2 2 0) (.var 1) (.var 0)))) :=
    .congPi hFin12
      (by simpa [subst, substAt] using substCong hClosed hm3_12 (isType_sort (hasType_ctxWF (defEq_reg hClosed hm3_12).1) lm) hnth12)
      (by
        have h := subst_hasType hClosed hm3_2 hnth2
        have hctx : CtxDefEq env (((Δ.push s1).push (mkVec l (lift (.wf l s1 n1) 1 0) n1)).push (mkFin (lift n2 1 0)))
            (((Δ.push s2).push (mkVec l (lift (.wf l s2 n2) 1 0) n2)).push (mkFin (lift n2 1 0))) :=
          .pushSame _ (.push (.push (.refl Δ) hSh1 hShEq) (defEq_reg hClosed hCtx2Eq).1 hCtx2Eq)
        exact ctxConv_hasType hClosed hctx (by simpa [subst, substAt] using h))
  have hCtxDef1 : CtxDefEq env (Δ.push s2) (Δ.push s1) := .push (.refl Δ) hSh2 (.symm hShEq)
  have hCtx2Eq_2 : DefEq env (Δ.push s2) (.sort l)
      (mkVec l (lift (.wf l s2 n2) 1 0) n2) (mkVec l (lift (.wf l s1 n1) 1 0) n1) :=
    .symm (ctxConv_defEq hClosed hCtxDef1 hCtx2Eq)
  have hCtxDef2 : CtxDefEq env ((Δ.push s2).push (mkVec l (lift (.wf l s2 n2) 1 0) n2))
      ((Δ.push s1).push (mkVec l (lift (.wf l s1 n1) 1 0) n1)) :=
    .push hCtxDef1 (defEq_reg hClosed hCtx2Eq_2).1 hCtx2Eq_2
  have hCtx3Eq_2 : DefEq env ((Δ.push s2).push (mkVec l (lift (.wf l s2 n2) 1 0) n2)) (.sort (max 0 lm))
      (.pi (mkFin (lift n2 1 0)) (subst (lift m2 3 1) (mkNth l (lift (.wf l s2 n2) 3 0) (lift n2 2 0) (.var 1) (.var 0))))
      (.pi (mkFin (lift n1 1 0)) (subst (lift m1 3 1) (mkNth l (lift (.wf l s1 n1) 3 0) (lift n1 2 0) (.var 1) (.var 0)))) :=
    .symm (ctxConv_defEq hClosed hCtxDef2 hCtx3Eq)
  have hCtxDef : CtxDefEq env
      (((Δ.push s2).push (mkVec l (lift (.wf l s2 n2) 1 0) n2)).push
        (.pi (mkFin (lift n2 1 0)) (subst (lift m2 3 1) (mkNth l (lift (.wf l s2 n2) 3 0) (lift n2 2 0) (.var 1) (.var 0)))))
      (((Δ.push s1).push (mkVec l (lift (.wf l s1 n1) 1 0) n1)).push
        (.pi (mkFin (lift n1 1 0)) (subst (lift m1 3 1) (mkNth l (lift (.wf l s1 n1) 3 0) (lift n1 2 0) (.var 1) (.var 0))))) :=
    .push hCtxDef2 (defEq_reg hClosed hCtx3Eq_2).1 hCtx3Eq_2
  have hst' := ctxConv_hasType hClosed hCtxDef hst
  have hwf3_2 := hasType_ctxWF hst'
  let Γ3 : Ctx := ((Δ.push s2).push (mkVec l (lift (.wf l s2 n2) 1 0) n2)).push
      (.pi (mkFin (lift n2 1 0)) (subst (lift m2 3 1) (mkNth l (lift (.wf l s2 n2) 3 0) (lift n2 2 0) (.var 1) (.var 0))))
  have hExt3_f : ExtCtx Δ 3 Γ3 := .push _ (.push _ (.push _ .zero))
  have hm3_f : DefEq env (Γ3.push (lift (.wf l s1 n1) 3 0)) (.sort lm) (lift m1 3 1) (lift m2 3 1) :=
    liftCong_ext_under1 hClosed hExt3_f hwf3_2 hmEq
  have hSh3 : DefEq env Γ3 (.sort l) (lift s1 3 0) (lift s2 3 0) :=
    liftCong_ext hClosed hExt3_f hwf3_2 hShEq
  have hAr3 : DefEq env (Γ3.push (lift s1 3 0)) .nat (lift n1 3 1) (lift n2 3 1) :=
    liftCong_ext_under1 hClosed hExt3_f hwf3_2 hArEq
  have hWf3 : DefEq env Γ3 (.sort l) (.wf l (lift s1 3 0) (lift n1 3 1)) (.wf l (lift s2 3 0) (lift n2 3 1)) := by
    have h := liftCong_ext hClosed hExt3_f hwf3_2 hWfEq
    have h1 : lift (.wf l s1 n1) 3 0 = .wf l (lift s1 3 0) (lift n1 3 1) := by simp [lift]
    have h2 : lift (.wf l s2 n2) 3 0 = .wf l (lift s2 3 0) (lift n2 3 1) := by simp [lift]
    rwa [h1, h2] at h
  have hv2_2 : HasType env Γ3 (.var 2) (lift s2 3 0) := by
    have hlk : Γ3.lookup 2 = some (lift s2 3 0) := by
      simp [Γ3, ctx_lookup_push_succ, ctx_lookup_push_zero,
        lift_lift _ 1 1 0 0 (by omega) (by omega), lift_lift _ 2 1 0 0 (by omega) (by omega)]
    exact .var hwf3_2 hlk
  have hv2_1 : HasType env Γ3 (.var 2) (lift s1 3 0) := .conv hv2_2 (.symm (.ofSort hSh3))
  have har_sub : ∀ n, subst (lift n 3 1) (.var 2) = lift n 2 0 := fun n => by
    rw [subst_eq_substs, substs_lift]
    conv => rhs; rw [← substs_var n, lift_substs]
    apply substs_ext; intro i; cases i with
    | zero => simp [consSubst, liftSubstAt, lift]
    | succ j => simp [consSubst, liftSubstAt, lift]
  have hv1_2 : HasType env Γ3 (.var 1) (mkVec l (.wf l (lift s2 3 0) (lift n2 3 1)) (subst (lift n2 3 1) (.var 2))) := by
    have hlk : Γ3.lookup 1 = some (lift (mkVec l (lift (.wf l s2 n2) 1 0) n2) 2 0) := by
      simp [Γ3, ctx_lookup_push_succ, ctx_lookup_push_zero, lift_lift _ 1 1 0 0 (by omega) (by omega)]
    have h := HasType.var hwf3_2 hlk
    have hwf_eq : lift (lift (.wf l s2 n2) 1 0) 2 0 = .wf l (lift s2 3 0) (lift n2 3 1) := by
      rw [lift_lift (.wf l s2 n2) 1 2 0 0 (by omega) (by omega)]; simp [lift]
    have h' : HasType env Γ3 (.var 1) (mkVec l (.wf l (lift s2 3 0) (lift n2 3 1)) (lift n2 2 0)) := by
      rwa [lift_mkVec, hwf_eq] at h
    rw [har_sub n2]; exact h'
  have hvec12 : DefEq env Γ3 (.sort l)
      (mkVec l (.wf l (lift s1 3 0) (lift n1 3 1)) (subst (lift n1 3 1) (.var 2)))
      (mkVec l (.wf l (lift s2 3 0) (lift n2 3 1)) (subst (lift n2 3 1) (.var 2))) :=
    defEq_mkVec_uncond hClosed hl hWf3 (subst_defEq hClosed hAr3 hv2_1)
  have hv1_1 : HasType env Γ3 (.var 1) (mkVec l (.wf l (lift s1 3 0) (lift n1 3 1)) (subst (lift n1 3 1) (.var 2))) :=
    .conv hv1_2 (.symm (.ofSort hvec12))
  have hAr3_2 : HasType env (Γ3.push (lift s2 3 0)) (lift n2 3 1) .nat :=
    ctxConv_hasType_push hClosed hSh3 (defEq_reg hClosed hAr3).2
  have hsupf12 : DefEq env Γ3 (.wf l (lift s1 3 0) (lift n1 3 1))
      (.supf l (lift s1 3 0) (lift n1 3 1) (.var 2) (.var 1))
      (.supf l (lift s2 3 0) (lift n2 3 1) (.var 2) (.var 1)) :=
    .congSupf (.refl hv2_1) (.refl hv1_1)
      (.supf hl (defEq_reg hClosed hSh3).1 (defEq_reg hClosed hAr3).1 hv2_1 hv1_1)
      (.conv (.supf hl (defEq_reg hClosed hSh3).2 hAr3_2 hv2_2 hv1_2) (.symm (.ofSort hWf3)))
  have hm3_f' : DefEq env (Γ3.push (.wf l (lift s1 3 0) (lift n1 3 1))) (.sort lm) (lift m1 3 1) (lift m2 3 1) := by
    have h1 : lift (.wf l s1 n1) 3 0 = .wf l (lift s1 3 0) (lift n1 3 1) := by simp [lift]
    rwa [h1] at hm3_f
  have hconv := substCong hClosed hm3_f' (isType_sort (hasType_ctxWF (defEq_reg hClosed hm3_f').1) lm) hsupf12
  exact .conv hst' (.ofSort hconv)

mutual

private theorem fund_hasType_prefix {env₀ env : Env} {k : Nat}
    (hWT : EnvWellTyped env) (hP : EnvPrefix env₀ env k) (hCR : ConstRel env k)
    {Γ : Ctx} {e ty : Expr} (h : HasType env₀ Γ e ty)
    {Δ : Ctx} {ρ : EnvCPO.α} {γ1 γ2 : Nat → Expr}
    (hSub : RelSubst env Δ Γ ρ γ1 γ2) :
    FundHasType env Δ ρ γ1 γ2 e ty :=
  match h with
  | .var _ hlk => by
    obtain ⟨_, hTEq, huEq, hRT, hRu⟩ := hSub.lookup hlk
    exact ⟨hTEq, hRT, huEq, hRu⟩
  | @HasType.const _ _ id d _ hget => by
    have ⟨hlt, hget'⟩ := hP id d hget
    have hwfΔ := hSub.ctxWF_target
    obtain ⟨_, hTEq, hRT, hRc⟩ := hCR id d hlt hget' _ hwfΔ
    have hcl := (hWT.envClosed id d hget').1
    have hs1 : substs d.ty γ1 = d.ty := substs_closed_eq hcl γ1
    have hs2 : substs d.ty γ2 = d.ty := substs_closed_eq hcl γ2
    have hev : eval env ρ d.ty = eval env botEnv d.ty := eval_closed_eq hcl ρ
    refine ⟨by rw [hs1, hs2]; exact hTEq, by rw [hs1, hs2, hev]; exact hRT,
      by rw [hs1]; exact .refl (.const hwfΔ hget'), by rw [hs1]; exact hRc⟩
  | .sort _ hne => by
    have hwfΔ := hSub.ctxWF_target
    exact mkFundHasTypeSort hwfΔ (pTy_sort _) (.refl (.sort hwfΔ hne))
      (relTyInf_sort_iff.mpr ⟨⟨.refl _, isType_sort hwfΔ _⟩, ⟨.refl _, isType_sort hwfΔ _⟩⟩)
  | @HasType.pi _ _ dom cod l1 l2 h1 h2 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have hpD1 : pTy (eval env ρ dom) = eval env ρ dom := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    have hRd1 := (relTmInf_iff_relTyInf_of_pTy hpD1).mp ih1.relTm
    have hUp := hSub.up hClosed hpD1 (defEq_reg hClosed ih1.tmEq).1 (.ofSort ih1.tmEq) hRd1
    have ih2_up := fund_hasType_prefix hWT hP hCR h2 hUp
    have hc2_2 : HasType env (Δ.push (substs dom γ2)) (substs cod (upSubst γ2)) (.sort l2) :=
      ctxConv_hasType_push hClosed ih1.tmEq (defEq_reg hClosed ih2_up.tmEq).2
    have hPiEq : DefEq env Δ (.sort (max l1 l2)) (.pi (substs dom γ1) (substs cod (upSubst γ1)))
        (.pi (substs dom γ2) (substs cod (upSubst γ2))) :=
      .congPi ih1.tmEq ih2_up.tmEq hc2_2
    have hpPi : pTy (eval env ρ (.pi dom cod)) = eval env ρ (.pi dom cod) := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP (.pi h1 h2)) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    refine mkFundHasTypeSort hwfΔ hpPi hPiEq (fund_pi_aux hClosed hSub hpD1 (.ofSort ih1.tmEq) hRd1
      (.ofSort ih1.tmEq) hRd1 (.ofSort ih2_up.tmEq) (.ofSort hPiEq) fun {Δ' ρ' γ1' γ2'} hSub' => ?_)
    have ih2' := fund_hasType_prefix hWT hP hCR h2 hSub'
    have hpC' : pTy (eval env ρ' cod) = eval env ρ' cod := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h2) hSub'.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    exact (relTmInf_iff_relTyInf_of_pTy hpC').mp ih2'.relTm
  | @HasType.lam _ _ dom body cod l1 h1 h2 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have hpD1 : pTy (eval env ρ dom) = eval env ρ dom := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    have hRd1 := (relTmInf_iff_relTyInf_of_pTy hpD1).mp ih1.relTm
    have hUp := hSub.up hClosed hpD1 (defEq_reg hClosed ih1.tmEq).1 (.ofSort ih1.tmEq) hRd1
    have ih2_up := fund_hasType_prefix hWT hP hCR h2 hUp
    have hUp2 := (hSub.right_refl hClosed).up hClosed hpD1 (defEq_reg hClosed ih1.tmEq).2
      (.ofSort (.refl (defEq_reg hClosed ih1.tmEq).2)) (relTyInf_right_refl hClosed hpD1 hRd1)
    have ih2_up2 := fund_hasType_prefix hWT hP hCR h2 hUp2
    have hPiEq : DefEqTy env Δ (.pi (substs dom γ1) (substs cod (upSubst γ1)))
        (.pi (substs dom γ2) (substs cod (upSubst γ2))) :=
      .topPi ih1.tmEq ih2_up.tyEq ih2_up2.tyEq.isType_right
    have hRPi := fund_pi_aux hClosed hSub hpD1 (.ofSort ih1.tmEq) hRd1 (.ofSort ih1.tmEq) hRd1 ih2_up.tyEq hPiEq
      (fun hSub' => (fund_hasType_prefix hWT hP hCR h2 hSub').relTy)
    have hb1 := (defEq_reg hClosed ih2_up.tmEq).1
    have hb2 := (defEq_reg hClosed ih2_up2.tmEq).2
    have hLamEq : DefEq env Δ (.pi (substs dom γ1) (substs cod (upSubst γ1)))
        (.lam (substs dom γ1) (substs body (upSubst γ1)))
        (.lam (substs dom γ2) (substs body (upSubst γ2))) := by
      have ⟨hd1, hd2⟩ := defEq_reg hClosed ih1.tmEq
      refine .piEta hd1 (.lam hd1 hb1) (.conv (.lam hd2 hb2) (.symm hPiEq)) ?_
      have hwf1 : CtxWF env (Δ.push (substs dom γ1)) := .cons hwfΔ hd1
      have hv0 : HasType env (Δ.push (substs dom γ1)) (.var 0) (lift (substs dom γ1) 1 0) :=
        .var hwf1 (ctx_lookup_push_zero _ _)
      have hbeta1 : DefEq env (Δ.push (substs dom γ1)) (substs cod (upSubst γ1))
          (.app (lift (.lam (substs dom γ1) (substs body (upSubst γ1))) 1 0) (.var 0))
          (substs body (upSubst γ1)) := by
        have h := DefEq.betaApp (by simpa [substs, lift] using weaken_ext hClosed (.push _ .zero) hwf1 hd1)
          (weaken_ext_under1 hClosed (.push _ .zero) hwf1 hb1) hv0
        simpa [lift, substAt_lift_var0] using h
      have hbeta2 : DefEq env (Δ.push (substs dom γ1)) (substs cod (upSubst γ1))
          (.app (lift (.lam (substs dom γ2) (substs body (upSubst γ2))) 1 0) (.var 0))
          (substs body (upSubst γ2)) := by
        have hd12' : DefEq env (Δ.push (substs dom γ1)) (.sort l1)
            (lift (substs dom γ1) 1 0) (lift (substs dom γ2) 1 0) := by
          simpa [substs, lift] using liftCong_ext hClosed (.push _ .zero) hwf1 ih1.tmEq
        have h := DefEq.betaApp (defEq_reg hClosed hd12').2
          (weaken_ext_under1 hClosed (.push _ .zero) hwf1 hb2) (.conv hv0 (.ofSort hd12'))
        simp only [substAt_lift_var0] at h
        exact .conv h (.symm ih2_up.tyEq)
      exact .trans hbeta1 (.trans ih2_up.tmEq (.symm hbeta2))
    refine ⟨hPiEq, hRPi, hLamEq, fund_lam_aux hClosed hSub hpD1 ih1.tmEq hRd1 hb1 hb2 ih2_up.tyEq fun hSub' => ?_⟩
    have ih2' := fund_hasType_prefix hWT hP hCR h2 hSub'
    exact ⟨eval_hasType_pTy hWT (envPrefix_hasType hP h2) hSub'.envSat,
      eval_sound_hasType hClosed (envPrefix_hasType hP h2) hSub'.envSat,
      ih2'.tmEq, ih2'.relTy, ih2'.relTm⟩
  | @HasType.app _ _ f a dom cod hf ha => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ihf := fund_hasType_prefix hWT hP hCR hf hSub
    have iha := fund_hasType_prefix hWT hP hCR ha hSub
    obtain ⟨d1, c1, d2, c2, hr1, hr2, _, _, hcEq, _, hrb⟩ := relTyInf_pi_iff.mp ihf.relTy
    have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 (.refl _)
    have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 (.refl _)
    injection hdet1 with hd1 hc1; subst hd1; subst hc1
    injection hdet2 with hd2 hc2; subst hd2; subst hc2
    have htyEq : DefEqTy env Δ (substs (subst cod a) γ1) (substs (subst cod a) γ2) := by
      rw [substs_subst, substs_subst]; exact substCongTy hClosed hcEq iha.tmEq
    have hRTy : RelTyInf env Δ (substs (subst cod a) γ1) (substs (subst cod a) γ2) (eval env ρ (subst cod a)) := by
      have h := hrb .zero hwfΔ (substs a γ1) (substs a γ2) (eval env ρ a)
        (by simpa [lift_zero] using iha.tmEq) (by simpa [lift_zero] using iha.relTm)
      have hva := eval_sound_hasType hClosed (envPrefix_hasType hP ha) hSub.envSat
      have hev : eval env ρ (subst cod a) =
          (((evalHom cod).comp (extEnvHom (evalHom dom))).curryLeft (deltaInf env, ρ)).fn (eval env ρ a) := by
        unfold eval at hva ⊢
        simp only [ContHom.comp, ContHom.curryLeft, extEnvHom, hva]
        exact eval_subst cod a (deltaInf env) ρ
      rw [hev, substs_subst, substs_subst]
      simpa [lift_zero_at] using h
    have htmEq : DefEq env Δ (substs (subst cod a) γ1) (.app (substs f γ1) (substs a γ1)) (.app (substs f γ2) (substs a γ2)) := by
      rw [substs_subst]
      exact .congApp ihf.tmEq iha.tmEq (substValCongTy hClosed hcEq.isType_left (.symm iha.tmEq))
    have hRTm : RelTmInf env Δ (substs (subst cod a) γ1) (.app (substs f γ1) (substs a γ1)) (.app (substs f γ2) (substs a γ2)) (eval env ρ (.app f a)) := by
      rw [substs_subst]
      exact relTmInf_appD hwfΔ ihf.relTm ⟨.refl _, ihf.tyEq.isType_left⟩ iha.tmEq iha.relTm
    exact ⟨htyEq, hRTy, htmEq, hRTm⟩
  | @HasType.sigma _ _ aT bT l1 l2 h1 h2 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have hpD1 : pTy (eval env ρ aT) = eval env ρ aT := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    have hRd1 := (relTmInf_iff_relTyInf_of_pTy hpD1).mp ih1.relTm
    have hUp := hSub.up hClosed hpD1 (defEq_reg hClosed ih1.tmEq).1 (.ofSort ih1.tmEq) hRd1
    have ih2_up := fund_hasType_prefix hWT hP hCR h2 hUp
    have hc2_2 : HasType env (Δ.push (substs aT γ2)) (substs bT (upSubst γ2)) (.sort l2) :=
      ctxConv_hasType_push hClosed ih1.tmEq (defEq_reg hClosed ih2_up.tmEq).2
    have hSigEq : DefEq env Δ (.sort (max l1 l2)) (.sigma (substs aT γ1) (substs bT (upSubst γ1)))
        (.sigma (substs aT γ2) (substs bT (upSubst γ2))) :=
      .congSigma ih1.tmEq ih2_up.tmEq hc2_2
    have hpSig : pTy (eval env ρ (.sigma aT bT)) = eval env ρ (.sigma aT bT) := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP (.sigma h1 h2)) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    refine mkFundHasTypeSort hwfΔ hpSig hSigEq (fund_sigma_aux hClosed hSub hpD1 (.ofSort ih1.tmEq) hRd1
      (.ofSort ih1.tmEq) hRd1 (.ofSort ih2_up.tmEq) (.ofSort hSigEq) fun {Δ' ρ' γ1' γ2'} hSub' => ?_)
    have ih2' := fund_hasType_prefix hWT hP hCR h2 hSub'
    have hpC' : pTy (eval env ρ' bT) = eval env ρ' bT := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h2) hSub'.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    exact (relTmInf_iff_relTyInf_of_pTy hpC').mp ih2'.relTm
  | @HasType.pair _ _ aT bT a b l1 l2 h1 h2 h3 h4 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih3 := fund_hasType_prefix hWT hP hCR h3 hSub
    have ih4 := fund_hasType_prefix hWT hP hCR h4 hSub
    have hpA : pTy (eval env ρ aT) = eval env ρ aT := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    have hRaT := (relTmInf_iff_relTyInf_of_pTy hpA).mp ih1.relTm
    have hUp := hSub.up hClosed hpA (defEq_reg hClosed ih1.tmEq).1 (.ofSort ih1.tmEq) hRaT
    have ih2_up := fund_hasType_prefix hWT hP hCR h2 hUp
    have hbT2 : HasType env (Δ.push (substs aT γ2)) (substs bT (upSubst γ2)) (.sort l2) :=
      ctxConv_hasType_push hClosed ih1.tmEq (defEq_reg hClosed ih2_up.tmEq).2
    have hSigEq : DefEqTy env Δ (.sigma (substs aT γ1) (substs bT (upSubst γ1)))
        (.sigma (substs aT γ2) (substs bT (upSubst γ2))) :=
      .ofSort (.congSigma ih1.tmEq ih2_up.tmEq hbT2)
    have hRbT : ∀ {Δ'} {ρ' : EnvCPO.α} {γ1' γ2' : Nat → Expr},
        RelSubst env Δ' (Γ.push aT) ρ' γ1' γ2' →
        RelTyInf env Δ' (substs bT γ1') (substs bT γ2') (eval env ρ' bT) := fun {Δ' ρ' γ1' γ2'} hSub' => by
      have ih2' := fund_hasType_prefix hWT hP hCR h2 hSub'
      have hpB' : pTy (eval env ρ' bT) = eval env ρ' bT := by
        have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h2) hSub'.envSat
        simpa [eval, evalHom, ContHom.const, pD_sort] using hs
      exact (relTmInf_iff_relTyInf_of_pTy hpB').mp ih2'.relTm
    have hRSig := fund_sigma_aux hClosed hSub hpA (.ofSort ih1.tmEq) hRaT (.ofSort ih1.tmEq) hRaT
      (.ofSort ih2_up.tmEq) hSigEq hRbT
    have hPairEq : DefEq env Δ (.sigma (substs aT γ1) (substs bT (upSubst γ1)))
        (.pair (substs aT γ1) (substs bT (upSubst γ1)) (substs a γ1) (substs b γ1))
        (.pair (substs aT γ2) (substs bT (upSubst γ2)) (substs a γ2) (substs b γ2)) :=
      substs_hasType_conv hClosed hSub.substConv (envPrefix_hasType hP (.pair h1 h2 h3 h4))
        (HasType.sigma (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)).isType
    have hpVa := eval_sound_hasType hClosed (envPrefix_hasType hP h3) hSub.envSat
    have hpB := eval_hasType_pTy hWT (envPrefix_hasType hP h4) hSub.envSat
    have hpVb := eval_sound_hasType hClosed (envPrefix_hasType hP h4) hSub.envSat
    exact ⟨hSigEq, hRSig, hPairEq,
      fund_pair_aux hClosed hSub hpA hpVa hpB hpVb ih1.tmEq ih2_up.tmEq hbT2 ih3.tmEq ih4.tmEq
        hRaT hRbT ih3.relTm ih4.relTm⟩
  | @HasType.fst _ _ p aT bT hp => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ihp := fund_hasType_prefix hWT hP hCR hp hSub
    obtain ⟨d1, c1, d2, c2, hr1, hr2, _, hdEq, _, hra, _⟩ := relTyInf_sigma_iff.mp ihp.relTy
    have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 (.refl _)
    have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 (.refl _)
    injection hdet1 with hd1 hc1; subst hd1; subst hc1
    injection hdet2 with hd2 hc2; subst hd2; subst hc2
    exact ⟨hdEq, hra, .congFst ihp.tmEq, relTmInf_fstD hwfΔ ihp.relTm ⟨.refl _, ihp.tyEq.isType_left⟩⟩
  | @HasType.snd _ _ p aT bT hp => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ihp := fund_hasType_prefix hWT hP hCR hp hSub
    obtain ⟨d1, c1, d2, c2, hr1, hr2, _, _, hcEq, _, hrb⟩ := relTyInf_sigma_iff.mp ihp.relTy
    have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 (.refl _)
    have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 (.refl _)
    injection hdet1 with hd1 hc1; subst hd1; subst hc1
    injection hdet2 with hd2 hc2; subst hd2; subst hc2
    have hfstEq : DefEq env Δ (substs aT γ1) (.fst (substs p γ1)) (.fst (substs p γ2)) := .congFst ihp.tmEq
    have hfstRel := relTmInf_fstD hwfΔ ihp.relTm ⟨.refl _, ihp.tyEq.isType_left⟩
    have htyEq : DefEqTy env Δ (substs (subst bT (.fst p)) γ1) (substs (subst bT (.fst p)) γ2) := by
      rw [substs_subst, substs_subst]; exact substCongTy hClosed hcEq hfstEq
    have hRTy : RelTyInf env Δ (substs (subst bT (.fst p)) γ1) (substs (subst bT (.fst p)) γ2) (eval env ρ (subst bT (.fst p))) := by
      have h := hrb .zero hwfΔ (.fst (substs p γ1)) (.fst (substs p γ2)) (fstD (eval env ρ p))
        (by simpa [lift_zero] using hfstEq) (by simpa [lift_zero] using hfstRel)
      have hpf := eval_sound_hasType hClosed (envPrefix_hasType hP (.fst hp)) hSub.envSat
      have hev : eval env ρ (subst bT (.fst p)) =
          (((evalHom bT).comp (extEnvHom (evalHom aT))).curryLeft (deltaInf env, ρ)).fn (fstD (eval env ρ p)) := by
        unfold eval at hpf ⊢
        simp only [ContHom.comp, ContHom.curryLeft, extEnvHom]
        have hf : fstD ((evalHom p).fn (deltaInf env, ρ)) = (evalHom (.fst p)).fn (deltaInf env, ρ) := rfl
        rw [hf, hpf]; exact eval_subst bT (.fst p) (deltaInf env) ρ
      rw [hev, substs_subst, substs_subst]
      simpa [substs, lift_zero_at] using h
    have htmEq : DefEq env Δ (substs (subst bT (.fst p)) γ1) (.snd (substs p γ1)) (.snd (substs p γ2)) := by
      rw [substs_subst]
      exact .congSnd ihp.tmEq (substValCongTy hClosed hcEq.isType_left (.symm hfstEq))
    have hRTm : RelTmInf env Δ (substs (subst bT (.fst p)) γ1) (.snd (substs p γ1)) (.snd (substs p γ2)) (eval env ρ (.snd p)) := by
      rw [substs_subst]
      exact relTmInf_sndD hwfΔ ihp.relTm ⟨.refl _, ihp.tyEq.isType_left⟩
    exact ⟨htyEq, hRTy, htmEq, hRTm⟩
  | .unit _ => by
    have hwfΔ := hSub.ctxWF_target
    exact mkFundHasTypeSort hwfΔ (pTy_unit _) (.refl (.unit hwfΔ))
      (relTyInf_unit_iff.mpr ⟨⟨.refl _, (HasType.unit hwfΔ).isType⟩, ⟨.refl _, (HasType.unit hwfΔ).isType⟩⟩)
  | .triv _ => by
    have hwfΔ := hSub.ctxWF_target
    exact ⟨(HasType.unit hwfΔ).isType,
      relTyInf_unit_iff.mpr ⟨⟨.refl _, (HasType.unit hwfΔ).isType⟩, ⟨.refl _, (HasType.unit hwfΔ).isType⟩⟩,
      .refl (.triv hwfΔ), relTmInf_bot _ _ _ _ _⟩
  | .empty _ => by
    have hwfΔ := hSub.ctxWF_target
    exact mkFundHasTypeSort hwfΔ (pTy_empty _) (.refl (.empty hwfΔ))
      (relTyInf_empty_iff.mpr ⟨⟨.refl _, (HasType.empty hwfΔ).isType⟩, ⟨.refl _, (HasType.empty hwfΔ).isType⟩⟩)
  | @HasType.elimEmpty _ _ m s ls lm hs hm => by
    have hClosed := hWT.envClosed
    have ihs := fund_hasType_prefix hWT hP hCR hs hSub
    have hSubC : RelSubst env Δ (Γ.push (.empty ls)) (consEnv botD ρ) (consSubst (substs s γ1) γ1) (consSubst (substs s γ2) γ2) :=
      .cons hSub (pTy_empty ls) ihs.tyEq ihs.relTy ihs.tmEq (pD_empty ls botD) (relTmInf_bot _ _ _ _ _)
    have ihm := fund_hasType_prefix hWT hP hCR hm hSubC
    have hpM : pTy (eval env (consEnv botD ρ) m) = eval env (consEnv botD ρ) m := by
      have hs' := eval_sound_hasType hClosed (envPrefix_hasType hP hm) hSubC.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs'
    have hsBot : eval env ρ s = botD := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP hs) hSub.envSat
      rw [← h]; exact pD_empty ls _
    have hevM : eval env ρ (subst m s) = eval env (consEnv botD ρ) m := by
      rw [← hsBot]; exact eval_subst m s (deltaInf env) ρ
    have htyEq : DefEqTy env Δ (substs (subst m s) γ1) (substs (subst m s) γ2) := by
      rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up]; exact .ofSort ihm.tmEq
    have hRTy : RelTyInf env Δ (substs (subst m s) γ1) (substs (subst m s) γ2) (eval env ρ (subst m s)) := by
      rw [hevM, substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact (relTmInf_iff_relTyInf_of_pTy hpM).mp ihm.relTm
    have htmEq := substs_hasType_conv hClosed hSub.substConv (envPrefix_hasType hP (.elimEmpty hs hm))
      (subst_hasType hClosed (envPrefix_hasType hP hm) (envPrefix_hasType hP hs)).isType
    exact ⟨htyEq, hRTy, htmEq, relTmInf_bot _ _ _ _ _⟩
  | @HasType.sum _ _ aT bT l1 l2 h1 h2 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih2 := fund_hasType_prefix hWT hP hCR h2 hSub
    have hp1 : pTy (eval env ρ aT) = eval env ρ aT := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    have hp2 : pTy (eval env ρ bT) = eval env ρ bT := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h2) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    have hSumEq : DefEq env Δ (.sort (max l1 l2)) (.sum (substs aT γ1) (substs bT γ1)) (.sum (substs aT γ2) (substs bT γ2)) :=
      .congSum ih1.tmEq ih2.tmEq
    have hpSum : pTy (eval env ρ (.sum aT bT)) = eval env ρ (.sum aT bT) := by
      change pTy (sumD (eval env ρ aT) (eval env ρ bT)) = sumD (eval env ρ aT) (eval env ρ bT); rw [pTy_sum, hp1, hp2]
    exact mkFundHasTypeSort hwfΔ hpSum hSumEq (relTyInf_sum_iff.mpr
      ⟨_, _, _, _, ⟨.refl _, (DefEqTy.ofSort hSumEq).isType_left⟩, ⟨.refl _, (DefEqTy.ofSort hSumEq).isType_right⟩,
       .ofSort hSumEq, .ofSort ih1.tmEq, .ofSort ih2.tmEq,
       (relTmInf_iff_relTyInf_of_pTy hp1).mp ih1.relTm, (relTmInf_iff_relTyInf_of_pTy hp2).mp ih2.relTm⟩)
  | @HasType.inl _ _ aT bT a l1 l2 h1 h2 h3 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih2 := fund_hasType_prefix hWT hP hCR h2 hSub
    have ih3 := fund_hasType_prefix hWT hP hCR h3 hSub
    have hp1 : pTy (eval env ρ aT) = eval env ρ aT := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    have hp2 : pTy (eval env ρ bT) = eval env ρ bT := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h2) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    have hSumEq : DefEq env Δ (.sort (max l1 l2)) (.sum (substs aT γ1) (substs bT γ1)) (.sum (substs aT γ2) (substs bT γ2)) :=
      .congSum ih1.tmEq ih2.tmEq
    have hRSum := relTyInf_sum_iff.mpr
      ⟨_, _, _, _, ⟨.refl _, (DefEqTy.ofSort hSumEq).isType_left⟩, ⟨.refl _, (DefEqTy.ofSort hSumEq).isType_right⟩,
       .ofSort hSumEq, .ofSort ih1.tmEq, .ofSort ih2.tmEq,
       (relTmInf_iff_relTyInf_of_pTy hp1).mp ih1.relTm, (relTmInf_iff_relTyInf_of_pTy hp2).mp ih2.relTm⟩
    have hInlEq := substs_hasType_conv hClosed hSub.substConv (envPrefix_hasType hP (.inl h1 h2 h3))
      (HasType.sum (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)).isType
    have ⟨hInl1, hInl2⟩ := defEq_reg hClosed hInlEq
    exact ⟨.ofSort hSumEq, hRSum, hInlEq,
      fund_inl_aux hClosed (defEq_reg hClosed hSumEq).1 ih3.tmEq hInl1 hInl2 ih3.relTm⟩
  | @HasType.inr _ _ aT bT b l1 l2 h1 h2 h3 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih2 := fund_hasType_prefix hWT hP hCR h2 hSub
    have ih3 := fund_hasType_prefix hWT hP hCR h3 hSub
    have hp1 : pTy (eval env ρ aT) = eval env ρ aT := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    have hp2 : pTy (eval env ρ bT) = eval env ρ bT := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h2) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    have hSumEq : DefEq env Δ (.sort (max l1 l2)) (.sum (substs aT γ1) (substs bT γ1)) (.sum (substs aT γ2) (substs bT γ2)) :=
      .congSum ih1.tmEq ih2.tmEq
    have hRSum := relTyInf_sum_iff.mpr
      ⟨_, _, _, _, ⟨.refl _, (DefEqTy.ofSort hSumEq).isType_left⟩, ⟨.refl _, (DefEqTy.ofSort hSumEq).isType_right⟩,
       .ofSort hSumEq, .ofSort ih1.tmEq, .ofSort ih2.tmEq,
       (relTmInf_iff_relTyInf_of_pTy hp1).mp ih1.relTm, (relTmInf_iff_relTyInf_of_pTy hp2).mp ih2.relTm⟩
    have hInrEq := substs_hasType_conv hClosed hSub.substConv (envPrefix_hasType hP (.inr h1 h2 h3))
      (HasType.sum (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)).isType
    have ⟨hInr1, hInr2⟩ := defEq_reg hClosed hInrEq
    exact ⟨.ofSort hSumEq, hRSum, hInrEq,
      fund_inr_aux hClosed ih3.tmEq hInr1 hInr2 ih3.relTm⟩
  | @HasType.case _ _ m cl cr s lTy rTy lm hs hm hcl hcr => by
    have hClosed := hWT.envClosed
    have ihs := fund_hasType_prefix hWT hP hCR hs hSub
    obtain ⟨a1, b1, a2, b2, hr1, hr2, _, hLEq, hREq, hRL, hRR⟩ := relTyInf_sum_iff.mp ihs.relTy
    have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 (.refl _)
    have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 (.refl _)
    injection hdet1 with ha1 hb1; subst ha1; subst hb1
    injection hdet2 with ha2 hb2; subst ha2; subst hb2
    have ⟨_, ⟨l1, hL⟩⟩ := ctxWF_push_inv (hasType_ctxWF hcl)
    have ⟨_, ⟨l2, hR⟩⟩ := ctxWF_push_inv (hasType_ctxWF hcr)
    have hpL : pTy (eval env ρ lTy) = eval env ρ lTy := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP hL) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hpR : pTy (eval env ρ rTy) = eval env ρ rTy := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP hR) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hpSum : pTy (eval env ρ (.sum lTy rTy)) = eval env ρ (.sum lTy rTy) := by
      change pTy (sumD (eval env ρ lTy) (eval env ρ rTy)) = sumD (eval env ρ lTy) (eval env ρ rTy); rw [pTy_sum, hpL, hpR]
    have hps := eval_sound_hasType hClosed (envPrefix_hasType hP hs) hSub.envSat
    have hSubS : RelSubst env Δ (Γ.push (.sum lTy rTy)) (consEnv (eval env ρ s) ρ)
        (consSubst (substs s γ1) γ1) (consSubst (substs s γ2) γ2) :=
      .cons hSub hpSum ihs.tyEq ihs.relTy ihs.tmEq hps ihs.relTm
    have ihm_s := fund_hasType_prefix hWT hP hCR hm hSubS
    have hpMs : pTy (eval env (consEnv (eval env ρ s) ρ) m) = eval env (consEnv (eval env ρ s) ρ) m := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP hm) hSubS.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have htyEq : DefEqTy env Δ (substs (subst m s) γ1) (substs (subst m s) γ2) := by
      rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up]; exact .ofSort ihm_s.tmEq
    have hRTy : RelTyInf env Δ (substs (subst m s) γ1) (substs (subst m s) γ2) (eval env ρ (subst m s)) := by
      rw [show eval env ρ (subst m s) = eval env (consEnv (eval env ρ s) ρ) m from eval_subst m s (deltaInf env) ρ,
          substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact (relTmInf_iff_relTyInf_of_pTy hpMs).mp ihm_s.relTm
    have hCaseEq := substs_hasType_conv hClosed hSub.substConv (envPrefix_hasType hP (.case hs hm hcl hcr))
      (subst_hasType hClosed (envPrefix_hasType hP hm) (envPrefix_hasType hP hs)).isType
    have hL1 := substs_hasType hClosed hSub.substConv (envPrefix_hasType hP hL)
    have hR1 := substs_hasType hClosed hSub.substConv (envPrefix_hasType hP hR)
    have hL2 := substs_hasType hClosed (hSub.right_refl hClosed).substConv (envPrefix_hasType hP hL)
    have hR2 := substs_hasType hClosed (hSub.right_refl hClosed).substConv (envPrefix_hasType hP hR)
    have hUpSum := hSub.up hClosed hpSum (.sum hL1 hR1) ihs.tyEq ihs.relTy
    have hm1 : HasType env (Δ.push (.sum (substs lTy γ1) (substs rTy γ1))) (substs m (upSubst γ1)) (.sort lm) :=
      substs_hasType hClosed hUpSum.substConv (envPrefix_hasType hP hm)
    have hUpSum2 := (hSub.right_refl hClosed).up hClosed hpSum (.sum hL2 hR2) ihs.tyEq.isType_right
      (relTyInf_right_refl hClosed hpSum ihs.relTy)
    have hm2 : HasType env (Δ.push (.sum (substs lTy γ2) (substs rTy γ2))) (substs m (upSubst γ2)) (.sort lm) :=
      substs_hasType hClosed hUpSum2.substConv (envPrefix_hasType hP hm)
    have hUpL := hSub.up hClosed hpL hL1 hLEq hRL
    have hUpL2 := (hSub.right_refl hClosed).up hClosed hpL hL2 hLEq.isType_right (relTyInf_right_refl hClosed hpL hRL)
    have hUpR := hSub.up hClosed hpR hR1 hREq hRR
    have hUpR2 := (hSub.right_refl hClosed).up hClosed hpR hR2 hREq.isType_right (relTyInf_right_refl hClosed hpR hRR)
    have hcl1 := substs_hasType hClosed hUpL.substConv (envPrefix_hasType hP hcl)
    have hcl2 := substs_hasType hClosed hUpL2.substConv (envPrefix_hasType hP hcl)
    have hcr1 := substs_hasType hClosed hUpR.substConv (envPrefix_hasType hP hcr)
    have hcr2 := substs_hasType hClosed hUpR2.substConv (envPrefix_hasType hP hcr)
    simp only [substs, substs_subst, substs_lift1_c1, substs_lift1_up] at hcl1 hcl2 hcr1 hcr2
    simp only [upSubst, consSubst] at hcl1 hcl2 hcr1 hcr2
    have hCaseEq' : DefEq env Δ (subst (substs m (upSubst γ1)) (substs s γ1))
        (.case (substs m (upSubst γ1)) (substs cl (upSubst γ1)) (substs cr (upSubst γ1)) (substs s γ1))
        (.case (substs m (upSubst γ2)) (substs cl (upSubst γ2)) (substs cr (upSubst γ2)) (substs s γ2)) := by
      simpa [substs, substs_subst] using hCaseEq
    refine ⟨htyEq, hRTy, hCaseEq, ?_⟩
    rw [substs_subst]
    refine fund_case_aux hClosed hSub hL1 hR1 hL2 hR2 hpL hpR hLEq hREq hRL hRR ihs.tyEq ihs.relTy
      hm1 hm2 hcl1 hcl2 hcr1 hcr2 ihs.tmEq hps ihs.relTm hCaseEq'
      (fun {Δ' ρ' γ1' γ2'} hSub' => ?_) (fun hSub' => ?_) (fun hSub' => ?_)
    · have ihm' := fund_hasType_prefix hWT hP hCR hm hSub'
      have hp' : pTy (eval env ρ' m) = eval env ρ' m := by
        have h := eval_sound_hasType hClosed (envPrefix_hasType hP hm) hSub'.envSat
        simpa [eval, evalHom, ContHom.const, pD_sort] using h
      exact ⟨hp', .ofSort ihm'.tmEq, (relTmInf_iff_relTyInf_of_pTy hp').mp ihm'.relTm⟩
    · have ihcl' := fund_hasType_prefix hWT hP hCR hcl hSub'
      exact ⟨eval_sound_hasType hClosed (envPrefix_hasType hP hcl) hSub'.envSat, ihcl'.tmEq, ihcl'.relTm⟩
    · have ihcr' := fund_hasType_prefix hWT hP hCR hcr hSub'
      exact ⟨eval_sound_hasType hClosed (envPrefix_hasType hP hcr) hSub'.envSat, ihcr'.tmEq, ihcr'.relTm⟩
  | .nat _ => by
    have hwfΔ := hSub.ctxWF_target
    exact mkFundHasTypeSort hwfΔ pTy_nat (.refl (.nat hwfΔ))
      (relTyInf_nat_iff.mpr ⟨⟨.refl _, (HasType.nat hwfΔ).isType⟩, ⟨.refl _, (HasType.nat hwfΔ).isType⟩⟩)
  | .zero _ => by
    have hwfΔ := hSub.ctxWF_target
    exact ⟨(HasType.nat hwfΔ).isType,
      relTyInf_nat_iff.mpr ⟨⟨.refl _, (HasType.nat hwfΔ).isType⟩, ⟨.refl _, (HasType.nat hwfΔ).isType⟩⟩,
      .refl (.zero hwfΔ),
      relTmInf_zero_iff.mpr ⟨⟨Or.inl (.refl _), .refl (.zero hwfΔ)⟩, ⟨Or.inl (.refl _), .refl (.zero hwfΔ)⟩⟩⟩
  | @HasType.natLit _ _ n _ => by
    have hwfΔ := hSub.ctxWF_target
    exact ⟨(HasType.nat hwfΔ).isType,
      relTyInf_nat_iff.mpr ⟨⟨.refl _, (HasType.nat hwfΔ).isType⟩, ⟨.refl _, (HasType.nat hwfΔ).isType⟩⟩,
      .refl (.natLit hwfΔ), relTmInf_natLit_aux hwfΔ n.toNat n rfl⟩
  | .succ h1 => by
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    exact ⟨(HasType.nat hwfΔ).isType,
      relTyInf_nat_iff.mpr ⟨⟨.refl _, (HasType.nat hwfΔ).isType⟩, ⟨.refl _, (HasType.nat hwfΔ).isType⟩⟩,
      .congSucc ih1.tmEq,
      relTmInf_succ_iff.mpr ⟨_, _, ⟨Or.inl (.refl _), .refl (.succ (defEq_reg hWT.envClosed ih1.tmEq).1)⟩,
        ⟨Or.inl (.refl _), .refl (.succ (defEq_reg hWT.envClosed ih1.tmEq).2)⟩, ih1.tmEq, ih1.relTm⟩⟩
  | @HasType.elimNat _ _ m b st s lm hm hb hst hs => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ihs := fund_hasType_prefix hWT hP hCR hs hSub
    have ihb := fund_hasType_prefix hWT hP hCR hb hSub
    have hps := eval_sound_hasType hClosed (envPrefix_hasType hP hs) hSub.envSat
    have hSubS : RelSubst env Δ (Γ.push .nat) (consEnv (eval env ρ s) ρ)
        (consSubst (substs s γ1) γ1) (consSubst (substs s γ2) γ2) :=
      .cons hSub pTy_nat ihs.tyEq ihs.relTy ihs.tmEq hps ihs.relTm
    have ihm_s := fund_hasType_prefix hWT hP hCR hm hSubS
    have hpMs : pTy (eval env (consEnv (eval env ρ s) ρ) m) = eval env (consEnv (eval env ρ s) ρ) m := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP hm) hSubS.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have htyEq : DefEqTy env Δ (substs (subst m s) γ1) (substs (subst m s) γ2) := by
      rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up]; exact .ofSort ihm_s.tmEq
    have hRTy : RelTyInf env Δ (substs (subst m s) γ1) (substs (subst m s) γ2) (eval env ρ (subst m s)) := by
      rw [show eval env ρ (subst m s) = eval env (consEnv (eval env ρ s) ρ) m from eval_subst m s (deltaInf env) ρ,
          substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact (relTmInf_iff_relTyInf_of_pTy hpMs).mp ihm_s.relTm
    have hElimEq := substs_hasType_conv hClosed hSub.substConv (envPrefix_hasType hP (.elimNat hm hb hst hs))
      (subst_hasType hClosed (envPrefix_hasType hP hm) (envPrefix_hasType hP hs)).isType
    have hUpN := hSub.up hClosed (A := .nat) pTy_nat (.nat hwfΔ) ihs.tyEq ihs.relTy
    have ihm_up := fund_hasType_prefix hWT hP hCR hm hUpN
    have ⟨hm1, hm2⟩ := defEq_reg hClosed ihm_up.tmEq
    have hpM_up : pTy (eval env (consEnv botD ρ) m) = eval env (consEnv botD ρ) m := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP hm) hUpN.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hUpNM := hUpN.up hClosed hpM_up hm1 (.ofSort ihm_up.tmEq)
      ((relTmInf_iff_relTyInf_of_pTy hpM_up).mp ihm_up.relTm)
    have ihst_up := fund_hasType_prefix hWT hP hCR hst hUpNM
    have hUpN2 := (hSub.right_refl hClosed).up hClosed (A := .nat) pTy_nat (.nat hwfΔ) ihs.tyEq.isType_right ihs.relTy
    have hUpNM2 := hUpN2.up hClosed hpM_up hm2 (.ofSort (.refl hm2))
      (relTyInf_right_refl hClosed hpM_up ((relTmInf_iff_relTyInf_of_pTy hpM_up).mp ihm_up.relTm))
    have hst1 := (defEq_reg hClosed ihst_up.tmEq).1
    have hst2 := substs_hasType hClosed hUpNM2.substConv (envPrefix_hasType hP hst)
    have hstEq := ihst_up.tmEq
    have hb1 : HasType env Δ (substs b γ1) (subst (substs m (upSubst γ1)) .zero) := by
      have h := (defEq_reg hClosed ihb.tmEq).1; simpa [substs, substs_subst] using h
    have hb2 : HasType env Δ (substs b γ2) (subst (substs m (upSubst γ2)) .zero) := by
      have h := substs_hasType hClosed (hSub.right_refl hClosed).substConv (envPrefix_hasType hP hb)
      simpa [substs, substs_subst] using h
    have hbEq : DefEq env Δ (subst (substs m (upSubst γ1)) .zero) (substs b γ1) (substs b γ2) := by
      simpa [substs, substs_subst] using ihb.tmEq
    have hRb : RelTmInf env Δ (subst (substs m (upSubst γ1)) .zero) (substs b γ1) (substs b γ2) (eval env ρ b) := by
      simpa [substs, substs_subst] using ihb.relTm
    have hstTyL : ∀ γ, substs (subst (lift m 2 1) (.succ (.var 1))) (upSubst (upSubst γ)) =
        subst (lift (substs m (upSubst γ)) 2 1) (.succ (.var 1)) := fun γ => by
      rw [substs_subst, substs_lift, lift_substs]
      simp only [substs, upSubst]
      congr 1; apply substs_ext; intro i
      cases i with
      | zero => simp [consSubst, liftSubstAt, lift]
      | succ j =>
        simp only [consSubst, liftSubst, liftSubstAt, ge_iff_le, Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte]
        rw [lift_lift (γ j) 1 1 0 0 (by omega) (by omega),
            lift_lift (γ j) 2 1 0 0 (by omega) (by omega),
            lift_lift (γ j) 1 2 0 1 (by omega) (by omega),
            show 1 + 2 = 2 + 1 by omega]
    rw [hstTyL γ1] at hst1 hstEq; rw [hstTyL γ2] at hst2
    refine ⟨htyEq, hRTy, hElimEq, ?_⟩
    rw [substs_subst]
    refine fund_elimNat_aux hClosed hSub hm1 hm2 ihm_up.tmEq hb1 hb2 hbEq hst1 hst2 hstEq
      (eval_sound_hasType hClosed (envPrefix_hasType hP hb) hSub.envSat)
      (fun hρ' => eval_sound_hasType hClosed (envPrefix_hasType hP hst) hρ')
      hRb ihs.tmEq hps ihs.relTm (fun {Δ' ρ' γ1' γ2'} hSub' => ?_) (fun hSub' => ?_)
    · have ihm' := fund_hasType_prefix hWT hP hCR hm hSub'
      have hp' : pTy (eval env ρ' m) = eval env ρ' m := by
        have h := eval_sound_hasType hClosed (envPrefix_hasType hP hm) hSub'.envSat
        simpa [eval, evalHom, ContHom.const, pD_sort] using h
      exact ⟨hp', .ofSort ihm'.tmEq, (relTmInf_iff_relTyInf_of_pTy hp').mp ihm'.relTm⟩
    · have ihst' := fund_hasType_prefix hWT hP hCR hst hSub'
      exact ⟨eval_sound_hasType hClosed (envPrefix_hasType hP hst) hSub'.envSat, ihst'.tmEq, ihst'.relTm⟩
  | @HasType.id _ _ aT lhs rhs l h1 h2 h3 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih2 := fund_hasType_prefix hWT hP hCR h2 hSub
    have ih3 := fund_hasType_prefix hWT hP hCR h3 hSub
    have hp1 : pTy (eval env ρ aT) = eval env ρ aT := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    have hIdEq : DefEq env Δ (.sort l) (.id (substs aT γ1) (substs lhs γ1) (substs rhs γ1))
        (.id (substs aT γ2) (substs lhs γ2) (substs rhs γ2)) :=
      .congId ih1.tmEq ih2.tmEq ih3.tmEq
    have hpId : pTy (eval env ρ (.id aT lhs rhs)) = eval env ρ (.id aT lhs rhs) := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP (.id h1 h2 h3)) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    exact mkFundHasTypeSort hwfΔ hpId hIdEq (relTyInf_id_iff.mpr
      ⟨_, _, _, _, _, _, ⟨.refl _, (DefEqTy.ofSort hIdEq).isType_left⟩, ⟨.refl _, (DefEqTy.ofSort hIdEq).isType_right⟩,
       .ofSort hIdEq, .ofSort ih1.tmEq, ih2.tmEq, ih3.tmEq,
       (relTmInf_iff_relTyInf_of_pTy hp1).mp ih1.relTm, ih2.relTm, ih3.relTm⟩)
  | @HasType.refl _ _ aT a l h1 h2 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih2 := fund_hasType_prefix hWT hP hCR h2 hSub
    have hp1 : pTy (eval env ρ aT) = eval env ρ aT := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    have hIdEq : DefEq env Δ (.sort l) (.id (substs aT γ1) (substs a γ1) (substs a γ1))
        (.id (substs aT γ2) (substs a γ2) (substs a γ2)) :=
      .congId ih1.tmEq ih2.tmEq ih2.tmEq
    have hRa := (relTmInf_iff_relTyInf_of_pTy hp1).mp ih1.relTm
    have hRId := relTyInf_id_iff.mpr
      ⟨_, _, _, _, _, _, ⟨.refl _, (DefEqTy.ofSort hIdEq).isType_left⟩, ⟨.refl _, (DefEqTy.ofSort hIdEq).isType_right⟩,
       .ofSort hIdEq, .ofSort ih1.tmEq, ih2.tmEq, ih2.tmEq, hRa, ih2.relTm, ih2.relTm⟩
    have hReflEq := substs_hasType_conv hClosed hSub.substConv (envPrefix_hasType hP (.refl h1 h2))
      (HasType.id (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h2)).isType
    have ⟨hR1, hR2⟩ := defEq_reg hClosed hReflEq
    have hRx11 := relTmInf_left_refl hClosed hp1 (eval_sound_hasType hClosed (envPrefix_hasType hP h2) hSub.envSat)
      (relTyInf_left_refl hClosed hp1 hRa) ih2.tmEq ih2.relTm
    exact ⟨.ofSort hIdEq, hRId, hReflEq, fund_refl_aux hClosed ih2.tmEq hR1 hR2 ih2.relTm hRx11⟩
  | @HasType.j _ _ m b eq aTy lhs rhs lm heq hm hb => by
    have hClosed := hWT.envClosed
    have iheq := fund_hasType_prefix hWT hP hCR heq hSub
    have ihb := fund_hasType_prefix hWT hP hCR hb hSub
    obtain ⟨a1, l1, r1, a2, l2, r2, hr1, hr2, _, _, hlhsEq, hrhsEq, hRA, hRlhs, hRrhs⟩ := relTyInf_id_iff.mp iheq.relTy
    have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 (.refl _)
    have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 (.refl _)
    injection hdet1 with ha1 hl1 hrr1; subst ha1; subst hl1; subst hrr1
    injection hdet2 with ha2 hl2 hrr2; subst ha2; subst hl2; subst hrr2
    have ⟨hwf1, _⟩ := ctxWF_push_inv (hasType_ctxWF hm)
    have ⟨_, ⟨la, hA⟩⟩ := ctxWF_push_inv hwf1
    have hpA : pTy (eval env ρ aTy) = eval env ρ aTy := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP hA) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hpId := eval_hasType_pTy hWT (envPrefix_hasType hP heq) hSub.envSat
    have hIdUnf : pTy (idD (eval env ρ aTy) (eval env ρ lhs) (eval env ρ rhs)) =
        idD (eval env ρ aTy) (eval env ρ lhs) (eval env ρ rhs) := hpId
    rw [pTy_id] at hIdUnf
    have hplhs : pD (eval env ρ aTy) (eval env ρ lhs) = eval env ρ lhs := by
      have h := congrArg (fun d => match unfoldD d with | .tri .id _ y _ => y | _ => botD) hIdUnf
      simp only [idD, unfold_fold, hpA] at h; exact h
    have hprhs : pD (eval env ρ aTy) (eval env ρ rhs) = eval env ρ rhs := by
      have h := congrArg (fun d => match unfoldD d with | .tri .id _ _ z => z | _ => botD) hIdUnf
      simp only [idD, unfold_fold, hpA] at h; exact h
    have hpeq := eval_sound_hasType hClosed (envPrefix_hasType hP heq) hSub.envSat
    have hAEq : DefEq env Δ (.sort la) (substs aTy γ1) (substs aTy γ2) :=
      substs_hasType_conv hClosed hSub.substConv (envPrefix_hasType hP hA) (isType_sort (hasType_ctxWF (envPrefix_hasType hP hA)) la)
    have ⟨hA1, hA2⟩ := defEq_reg hClosed hAEq
    have hSub1 : RelSubst env Δ (Γ.push aTy) (consEnv (eval env ρ rhs) ρ)
        (consSubst (substs rhs γ1) γ1) (consSubst (substs rhs γ2) γ2) :=
      .cons hSub hpA (.ofSort hAEq) hRA hrhsEq hprhs hRrhs
    have hIdL : eval env (consEnv (eval env ρ rhs) ρ) (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) =
        eval env ρ (.id aTy lhs rhs) := by
      change idD (eval env (consEnv (eval env ρ rhs) ρ) (lift aTy 1 0))
        (eval env (consEnv (eval env ρ rhs) ρ) (lift lhs 1 0)) (eval env ρ rhs) = _
      unfold eval; rw [eval_lift1, eval_lift1]; rfl
    have hSub2 : RelSubst env Δ ((Γ.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)))
        (consEnv (eval env ρ eq) (consEnv (eval env ρ rhs) ρ))
        (consSubst (substs eq γ1) (consSubst (substs rhs γ1) γ1))
        (consSubst (substs eq γ2) (consSubst (substs rhs γ2) γ2)) := by
      refine .cons hSub1 (by rw [hIdL]; exact hpId) ?_ ?_ ?_ (by rw [hIdL]; exact hpeq) ?_
      · simp only [substs, substs_lift1_cons, consSubst]; exact iheq.tyEq
      · rw [hIdL]; simp only [substs, substs_lift1_cons, consSubst]; exact iheq.relTy
      · simp only [substs, substs_lift1_cons, consSubst]; exact iheq.tmEq
      · simp only [substs, substs_lift1_cons, consSubst]; exact iheq.relTm
    have ihm_s := fund_hasType_prefix hWT hP hCR hm hSub2
    have hpMs : pTy (eval env (consEnv (eval env ρ eq) (consEnv (eval env ρ rhs) ρ)) m) =
        eval env (consEnv (eval env ρ eq) (consEnv (eval env ρ rhs) ρ)) m := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP hm) hSub2.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have htyEq : DefEqTy env Δ (substs (subst2 m rhs eq) γ1) (substs (subst2 m rhs eq) γ2) := by
      rw [substs_subst2, substs_subst2, subst2_substs_up2, subst2_substs_up2]; exact .ofSort ihm_s.tmEq
    have hRTy : RelTyInf env Δ (substs (subst2 m rhs eq) γ1) (substs (subst2 m rhs eq) γ2) (eval env ρ (subst2 m rhs eq)) := by
      rw [show eval env ρ (subst2 m rhs eq) = eval env (consEnv (eval env ρ eq) (consEnv (eval env ρ rhs) ρ)) m from
            eval_subst2 m rhs eq (deltaInf env) ρ,
          substs_subst2, substs_subst2, subst2_substs_up2, subst2_substs_up2]
      exact (relTmInf_iff_relTyInf_of_pTy hpMs).mp ihm_s.relTm
    have hwfΔ := hSub.ctxWF_target
    have ⟨hlhs1, _⟩ := defEq_reg hClosed hlhsEq
    have hUpA := hSub.up hClosed hpA hA1 (.ofSort hAEq) hRA
    have hIdUpTy : HasType env (Δ.push (substs aTy γ1))
        (.id (lift (substs aTy γ1) 1 0) (lift (substs lhs γ1) 1 0) (.var 0)) (.sort la) := by
      have hwfA : CtxWF env (Δ.push (substs aTy γ1)) := .cons hwfΔ hA1
      exact .id (by simpa [lift] using weaken_ext hClosed (.push _ .zero) hwfA hA1)
        (weaken_ext hClosed (.push _ .zero) hwfA hlhs1) (.var hwfA (ctx_lookup_push_zero _ _))
    have hIdUpEq : DefEq env (Δ.push (substs aTy γ1)) (.sort la)
        (substs (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) (upSubst γ1))
        (substs (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) (upSubst γ2)) := by
      have hwfA : CtxWF env (Δ.push (substs aTy γ1)) := .cons hwfΔ hA1
      simp only [substs, substs_lift1_up]; simp only [upSubst, consSubst]
      exact .congId (by simpa [lift] using liftCong_ext hClosed (.push _ .zero) hwfA hAEq)
        (liftCong_ext hClosed (.push _ .zero) hwfA hlhsEq) (.refl (.var hwfA (ctx_lookup_push_zero _ _)))
    have hIdUpEq' : DefEq env (Δ.push (substs aTy γ1)) (.sort la)
        (.id (lift (substs aTy γ1) 1 0) (lift (substs lhs γ1) 1 0) (.var 0))
        (.id (lift (substs aTy γ2) 1 0) (lift (substs lhs γ2) 1 0) (.var 0)) := by
      have h := hIdUpEq
      simp only [substs, substs_lift1_up] at h; simp only [upSubst, consSubst] at h; exact h
    have hIdUpRel : RelTyInf env (Δ.push (substs aTy γ1))
        (substs (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) (upSubst γ1))
        (substs (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) (upSubst γ2))
        (eval env (consEnv botD ρ) (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0))) := by
      have hwfA : CtxWF env (Δ.push (substs aTy γ1)) := .cons hwfΔ hA1
      change RelTyInf env _ _ _ (idD (eval env (consEnv botD ρ) (lift aTy 1 0))
        (eval env (consEnv botD ρ) (lift lhs 1 0)) botD)
      have hevA : eval env (consEnv botD ρ) (lift aTy 1 0) = eval env ρ aTy := eval_lift1 aTy (deltaInf env) botD ρ
      have hevL : eval env (consEnv botD ρ) (lift lhs 1 0) = eval env ρ lhs := eval_lift1 lhs (deltaInf env) botD ρ
      rw [hevA, hevL]
      simp only [substs, substs_lift1_up]; simp only [upSubst, consSubst]
      exact relTyInf_id_iff.mpr ⟨_, _, _, _, _, _,
        ⟨.refl _, (DefEqTy.ofSort hIdUpEq').isType_left⟩, ⟨.refl _, (DefEqTy.ofSort hIdUpEq').isType_right⟩,
        .ofSort hIdUpEq', .ofSort (by simpa [lift] using liftCong_ext hClosed (.push _ .zero) hwfA hAEq),
        liftCong_ext hClosed (.push _ .zero) hwfA hlhsEq, .refl (.var hwfA (ctx_lookup_push_zero _ _)),
        relTyInf_weaken hClosed (.push _ .zero) hwfA hRA,
        relTmInf_weaken hClosed (.push _ .zero) hwfA hRlhs,
        relTmInf_bot _ _ _ _ _⟩
    have hpIdUp : pTy (eval env (consEnv botD ρ) (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0))) =
        eval env (consEnv botD ρ) (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) := by
      change pTy (idD (eval env (consEnv botD ρ) (lift aTy 1 0))
        (eval env (consEnv botD ρ) (lift lhs 1 0)) botD) =
        idD (eval env (consEnv botD ρ) (lift aTy 1 0))
        (eval env (consEnv botD ρ) (lift lhs 1 0)) botD
      have hevA : eval env (consEnv botD ρ) (lift aTy 1 0) = eval env ρ aTy := eval_lift1 aTy (deltaInf env) botD ρ
      have hevL : eval env (consEnv botD ρ) (lift lhs 1 0) = eval env ρ lhs := eval_lift1 lhs (deltaInf env) botD ρ
      rw [hevA, hevL, pTy_id, hpA, hplhs, pD_bot_right]
    have hUp2 := hUpA.up hClosed hpIdUp
      (by simp only [substs, substs_lift1_up]; simp only [upSubst, consSubst]; exact hIdUpTy)
      (.ofSort hIdUpEq) hIdUpRel
    have ihm_up := fund_hasType_prefix hWT hP hCR hm hUp2
    have hm1 : HasType env ((Δ.push (substs aTy γ1)).push (.id (lift (substs aTy γ1) 1 0) (lift (substs lhs γ1) 1 0) (.var 0)))
        (substs m (upSubst (upSubst γ1))) (.sort lm) := by
      have h := (defEq_reg hClosed ihm_up.tmEq).1
      simp only [substs, substs_lift1_up] at h; simp only [upSubst, consSubst] at h; exact h
    have hmEq : DefEq env ((Δ.push (substs aTy γ1)).push (.id (lift (substs aTy γ1) 1 0) (lift (substs lhs γ1) 1 0) (.var 0)))
        (.sort lm) (substs m (upSubst (upSubst γ1))) (substs m (upSubst (upSubst γ2))) := by
      have h := ihm_up.tmEq
      simp only [substs, substs_lift1_up] at h; simp only [upSubst, consSubst] at h; exact h
    have hm2 : HasType env ((Δ.push (substs aTy γ2)).push (.id (lift (substs aTy γ2) 1 0) (lift (substs lhs γ2) 1 0) (.var 0)))
        (substs m (upSubst (upSubst γ2))) (.sort lm) := by
      have hIdUpEq' : DefEq env (Δ.push (substs aTy γ1)) (.sort la)
          (.id (lift (substs aTy γ1) 1 0) (lift (substs lhs γ1) 1 0) (.var 0))
          (.id (lift (substs aTy γ2) 1 0) (lift (substs lhs γ2) 1 0) (.var 0)) := by
        have h := hIdUpEq
        simp only [substs, substs_lift1_up] at h; simp only [upSubst, consSubst] at h; exact h
      have hctx : CtxDefEq env ((Δ.push (substs aTy γ2)).push (.id (lift (substs aTy γ2) 1 0) (lift (substs lhs γ2) 1 0) (.var 0)))
          ((Δ.push (substs aTy γ1)).push (.id (lift (substs aTy γ1) 1 0) (lift (substs lhs γ1) 1 0) (.var 0))) := by
        have hA2_1 : DefEq env Δ (.sort la) (substs aTy γ2) (substs aTy γ1) := .symm hAEq
        have hId2_1 : DefEq env (Δ.push (substs aTy γ2)) (.sort la)
            (.id (lift (substs aTy γ2) 1 0) (lift (substs lhs γ2) 1 0) (.var 0))
            (.id (lift (substs aTy γ1) 1 0) (lift (substs lhs γ1) 1 0) (.var 0)) :=
          ctxConv_defEq_push hClosed hAEq (.symm hIdUpEq')
        exact .push (.push (.refl Δ) hA2 hA2_1) (defEq_reg hClosed hId2_1).1 hId2_1
      exact ctxConv_hasType hClosed hctx (defEq_reg hClosed hmEq).2
    have hb1 : HasType env Δ (substs b γ1) (subst2 (substs m (upSubst (upSubst γ1))) (substs lhs γ1) (.refl (substs aTy γ1) (substs lhs γ1))) := by
      have h := (defEq_reg hClosed ihb.tmEq).1; simpa [substs, substs_subst2] using h
    have hb2 : HasType env Δ (substs b γ2) (subst2 (substs m (upSubst (upSubst γ2))) (substs lhs γ2) (.refl (substs aTy γ2) (substs lhs γ2))) := by
      have h := substs_hasType hClosed (hSub.right_refl hClosed).substConv (envPrefix_hasType hP hb)
      simpa [substs, substs_subst2] using h
    have hbEq : DefEq env Δ (subst2 (substs m (upSubst (upSubst γ1))) (substs lhs γ1) (.refl (substs aTy γ1) (substs lhs γ1)))
        (substs b γ1) (substs b γ2) := by
      simpa [substs, substs_subst2] using ihb.tmEq
    have hRb : RelTmInf env Δ (subst2 (substs m (upSubst (upSubst γ1))) (substs lhs γ1) (.refl (substs aTy γ1) (substs lhs γ1)))
        (substs b γ1) (substs b γ2) (eval env ρ b) := by
      simpa [substs, substs_subst2] using ihb.relTm
    have hJ2 : HasType env Δ (.j (substs m (upSubst (upSubst γ2))) (substs b γ2) (substs eq γ2))
        (subst2 (substs m (upSubst (upSubst γ1))) (substs rhs γ1) (substs eq γ1)) := by
      have h := substs_hasType hClosed (hSub.right_refl hClosed).substConv (envPrefix_hasType hP (.j heq hm hb))
      exact .conv (by simpa [substs, substs_subst2] using h) (.symm (by simpa [substs_subst2] using htyEq))
    have hJEq : DefEq env Δ (subst2 (substs m (upSubst (upSubst γ1))) (substs rhs γ1) (substs eq γ1))
        (.j (substs m (upSubst (upSubst γ1))) (substs b γ1) (substs eq γ1))
        (.j (substs m (upSubst (upSubst γ2))) (substs b γ2) (substs eq γ2)) :=
      .congJ hA1 hlhs1 iheq.tmEq hmEq hbEq hJ2
    refine ⟨htyEq, hRTy, by rw [substs_subst2]; exact hJEq, ?_⟩
    rw [substs_subst2]
    refine fund_j_aux hClosed hSub hA1 hA2 hAEq hpA hRA hlhsEq hplhs hRlhs hrhsEq
      hm1 hm2 hb1 hb2 hbEq hRb iheq.tmEq hpeq iheq.relTm hJEq fun {Δ' ρ' γ1' γ2'} hSub' => ?_
    have ihm' := fund_hasType_prefix hWT hP hCR hm hSub'
    have hp' : pTy (eval env ρ' m) = eval env ρ' m := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP hm) hSub'.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    exact ⟨hp', .ofSort ihm'.tmEq, (relTmInf_iff_relTyInf_of_pTy hp').mp ihm'.relTm⟩
  | .sEq h1 h2 h3 => by
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih2 := fund_hasType_prefix hWT hP hCR h2 hSub
    have ih3 := fund_hasType_prefix hWT hP hCR h3 hSub
    exact mkFundHasTypeSort hwfΔ pTy_sEq (.congSEq ih1.tmEq ih2.tmEq ih3.tmEq) (relTyInf_sEq env Δ _ _)
  | @HasType.sRefl _ _ aT a l h1 h2 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih2 := fund_hasType_prefix hWT hP hCR h2 hSub
    have hSEq : DefEq env Δ (.sort l) (.sEq (substs aT γ1) (substs a γ1) (substs a γ1))
        (.sEq (substs aT γ2) (substs a γ2) (substs a γ2)) :=
      .congSEq ih1.tmEq ih2.tmEq ih2.tmEq
    have htmEq := substs_hasType_conv hClosed hSub.substConv (envPrefix_hasType hP (.sRefl h1 h2))
      (HasType.sEq (envPrefix_hasType hP h1) (envPrefix_hasType hP h2) (envPrefix_hasType hP h2)).isType
    exact ⟨.ofSort hSEq, relTyInf_sEq env Δ _ _, htmEq, relTmInf_bot _ _ _ _ _⟩
  | .sEmpty _ => by
    have hwfΔ := hSub.ctxWF_target
    exact mkFundHasTypeSort hwfΔ (pTy_sEmpty _) (.refl (.sEmpty hwfΔ))
      (relTyInf_sEmpty_iff.mpr ⟨⟨.refl _, (HasType.sEmpty hwfΔ).isType⟩, ⟨.refl _, (HasType.sEmpty hwfΔ).isType⟩⟩)
  | @HasType.elimSEmpty _ _ m s ls lm hs hm => by
    have hClosed := hWT.envClosed
    have ihs := fund_hasType_prefix hWT hP hCR hs hSub
    have hSubC : RelSubst env Δ (Γ.push (.sEmpty ls)) (consEnv botD ρ) (consSubst (substs s γ1) γ1) (consSubst (substs s γ2) γ2) :=
      .cons hSub (pTy_sEmpty ls) ihs.tyEq ihs.relTy ihs.tmEq (pD_sEmpty ls botD) (relTmInf_bot _ _ _ _ _)
    have ihm := fund_hasType_prefix hWT hP hCR hm hSubC
    have hpM : pTy (eval env (consEnv botD ρ) m) = eval env (consEnv botD ρ) m := by
      have hs' := eval_sound_hasType hClosed (envPrefix_hasType hP hm) hSubC.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs'
    have hsBot : eval env ρ s = botD := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP hs) hSub.envSat
      rw [← h]; exact pD_sEmpty ls _
    have hevM : eval env ρ (subst m s) = eval env (consEnv botD ρ) m := by
      rw [← hsBot]; exact eval_subst m s (deltaInf env) ρ
    have htyEq : DefEqTy env Δ (substs (subst m s) γ1) (substs (subst m s) γ2) := by
      rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up]; exact .ofSort ihm.tmEq
    have hRTy : RelTyInf env Δ (substs (subst m s) γ1) (substs (subst m s) γ2) (eval env ρ (subst m s)) := by
      rw [hevM, substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact (relTmInf_iff_relTyInf_of_pTy hpM).mp ihm.relTm
    have htmEq := substs_hasType_conv hClosed hSub.substConv (envPrefix_hasType hP (.elimSEmpty hs hm))
      (subst_hasType hClosed (envPrefix_hasType hP hm) (envPrefix_hasType hP hs)).isType
    exact ⟨htyEq, hRTy, htmEq, relTmInf_bot _ _ _ _ _⟩
  | @HasType.squash _ _ aT l h1 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have hp1 : pTy (eval env ρ aT) = eval env ρ aT := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    have hSqEq : DefEq env Δ (.sort l) (.squash (substs aT γ1)) (.squash (substs aT γ2)) := .congSquash ih1.tmEq
    have hpSq : pTy (eval env ρ (.squash aT)) = eval env ρ (.squash aT) := by
      change pTy (squashD (eval env ρ aT)) = squashD (eval env ρ aT); rw [pTy_squash, hp1]
    exact mkFundHasTypeSort hwfΔ hpSq hSqEq (relTyInf_squash_iff.mpr
      ⟨_, _, ⟨.refl _, (DefEqTy.ofSort hSqEq).isType_left⟩, ⟨.refl _, (DefEqTy.ofSort hSqEq).isType_right⟩,
       .ofSort ih1.tmEq, (relTmInf_iff_relTyInf_of_pTy hp1).mp ih1.relTm⟩)
  | @HasType.mkSquash _ _ aT a l h1 h2 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have hp1 : pTy (eval env ρ aT) = eval env ρ aT := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    have hSqEq : DefEq env Δ (.sort l) (.squash (substs aT γ1)) (.squash (substs aT γ2)) := .congSquash ih1.tmEq
    have hRSq := relTyInf_squash_iff.mpr
      ⟨_, _, ⟨.refl _, (DefEqTy.ofSort hSqEq).isType_left⟩, ⟨.refl _, (DefEqTy.ofSort hSqEq).isType_right⟩,
       .ofSort ih1.tmEq, (relTmInf_iff_relTyInf_of_pTy hp1).mp ih1.relTm⟩
    have htmEq := substs_hasType_conv hClosed hSub.substConv (envPrefix_hasType hP (.mkSquash h1 h2))
      (HasType.squash (envPrefix_hasType hP h1)).isType
    exact ⟨.ofSort hSqEq, hRSq, htmEq, relTmInf_bot _ _ _ _ _⟩
  | @HasType.elimSquash _ _ m c s srcTy lm hs hm hc => by
    have hClosed := hWT.envClosed
    have ihs := fund_hasType_prefix hWT hP hCR hs hSub
    have hpSq := eval_hasType_pTy hWT (envPrefix_hasType hP hs) hSub.envSat
    have hsBot : eval env ρ s = botD := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP hs) hSub.envSat
      rw [← h]; exact pD_squash _ _
    have hSubC : RelSubst env Δ (Γ.push (.squash srcTy)) (consEnv botD ρ)
        (consSubst (substs s γ1) γ1) (consSubst (substs s γ2) γ2) :=
      .cons hSub hpSq ihs.tyEq ihs.relTy ihs.tmEq (pD_squash _ botD) (relTmInf_bot _ _ _ _ _)
    have ihm := fund_hasType_prefix hWT hP hCR hm hSubC
    have hpM : pTy (eval env (consEnv botD ρ) m) = eval env (consEnv botD ρ) m := by
      have hs' := eval_sound_hasType hClosed (envPrefix_hasType hP hm) hSubC.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs'
    have hevM : eval env ρ (subst m s) = eval env (consEnv botD ρ) m := by
      rw [← hsBot]; exact eval_subst m s (deltaInf env) ρ
    have hSqEq : DefEq env Δ (.sort lm) (.squash (substs (subst m s) γ1)) (.squash (substs (subst m s) γ2)) := by
      rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up]; exact .congSquash ihm.tmEq
    have hRSq : RelTyInf env Δ (.squash (substs (subst m s) γ1)) (.squash (substs (subst m s) γ2))
        (eval env ρ (.squash (subst m s))) := by
      change RelTyInf env Δ _ _ (squashD (eval env ρ (subst m s)))
      rw [hevM]
      refine relTyInf_squash_iff.mpr ⟨_, _, ⟨.refl _, (DefEqTy.ofSort hSqEq).isType_left⟩,
        ⟨.refl _, (DefEqTy.ofSort hSqEq).isType_right⟩, ?_, ?_⟩
      · rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up]; exact .ofSort ihm.tmEq
      · rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up]
        exact (relTmInf_iff_relTyInf_of_pTy hpM).mp ihm.relTm
    have htmEq := substs_hasType_conv hClosed hSub.substConv (envPrefix_hasType hP (.elimSquash hs hm hc))
      (HasType.squash (subst_hasType hClosed (envPrefix_hasType hP hm) (envPrefix_hasType hP hs))).isType
    exact ⟨.ofSort hSqEq, hRSq, htmEq, relTmInf_bot _ _ _ _ _⟩
  | .unsquashEmpty hs => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have htmEq := substs_hasType_conv hClosed hSub.substConv (envPrefix_hasType hP (.unsquashEmpty hs))
      (HasType.empty (hasType_ctxWF (envPrefix_hasType hP hs))).isType
    exact ⟨(HasType.empty hwfΔ).isType,
      relTyInf_empty_iff.mpr ⟨⟨.refl _, (HasType.empty hwfΔ).isType⟩, ⟨.refl _, (HasType.empty hwfΔ).isType⟩⟩,
      htmEq, relTmInf_bot _ _ _ _ _⟩
  | @HasType.w _ _ shape pos l1 l2 h1 h2 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have hpS : pTy (eval env ρ shape) = eval env ρ shape := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    have hRs := (relTmInf_iff_relTyInf_of_pTy hpS).mp ih1.relTm
    have hUp := hSub.up hClosed hpS (defEq_reg hClosed ih1.tmEq).1 (.ofSort ih1.tmEq) hRs
    have ih2_up := fund_hasType_prefix hWT hP hCR h2 hUp
    have hp2 : HasType env (Δ.push (substs shape γ2)) (substs pos (upSubst γ2)) (.sort l2) :=
      ctxConv_hasType_push hClosed ih1.tmEq (defEq_reg hClosed ih2_up.tmEq).2
    have hWEq : DefEq env Δ (.sort (max l1 l2)) (.w (substs shape γ1) (substs pos (upSubst γ1)))
        (.w (substs shape γ2) (substs pos (upSubst γ2))) :=
      .congW ih1.tmEq ih2_up.tmEq hp2
    have hpW : pTy (eval env ρ (.w shape pos)) = eval env ρ (.w shape pos) := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP (.w h1 h2)) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    refine mkFundHasTypeSort hwfΔ hpW hWEq (fund_w_aux hClosed hSub hpS (.ofSort ih1.tmEq) hRs
      ih1.tmEq hRs ih2_up.tmEq hp2 fun {Δ' ρ' γ1' γ2'} hSub' => ?_)
    have ih2' := fund_hasType_prefix hWT hP hCR h2 hSub'
    have hp' : pTy (eval env ρ' pos) = eval env ρ' pos := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h2) hSub'.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    exact (relTmInf_iff_relTyInf_of_pTy hp').mp ih2'.relTm
  | @HasType.sup _ _ shape pos a f l1 l2 h1 h2 h3 h4 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih3 := fund_hasType_prefix hWT hP hCR h3 hSub
    have ih4 := fund_hasType_prefix hWT hP hCR h4 hSub
    have hpS : pTy (eval env ρ shape) = eval env ρ shape := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    have hRs := (relTmInf_iff_relTyInf_of_pTy hpS).mp ih1.relTm
    have hUp := hSub.up hClosed hpS (defEq_reg hClosed ih1.tmEq).1 (.ofSort ih1.tmEq) hRs
    have ih2_up := fund_hasType_prefix hWT hP hCR h2 hUp
    have hp2 : HasType env (Δ.push (substs shape γ2)) (substs pos (upSubst γ2)) (.sort l2) :=
      ctxConv_hasType_push hClosed ih1.tmEq (defEq_reg hClosed ih2_up.tmEq).2
    have hWEq : DefEq env Δ (.sort (max l1 l2)) (.w (substs shape γ1) (substs pos (upSubst γ1)))
        (.w (substs shape γ2) (substs pos (upSubst γ2))) :=
      .congW ih1.tmEq ih2_up.tmEq hp2
    have hRW : RelTyInf env Δ (.w (substs shape γ1) (substs pos (upSubst γ1)))
        (.w (substs shape γ2) (substs pos (upSubst γ2))) (eval env ρ (.w shape pos)) := by
      refine fund_w_aux hClosed hSub hpS (.ofSort ih1.tmEq) hRs ih1.tmEq hRs ih2_up.tmEq hp2 fun {Δ' ρ' γ1' γ2'} hSub' => ?_
      have ih2' := fund_hasType_prefix hWT hP hCR h2 hSub'
      have hp' : pTy (eval env ρ' pos) = eval env ρ' pos := by
        have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h2) hSub'.envSat
        simpa [eval, evalHom, ContHom.const, pD_sort] using hs
      exact (relTmInf_iff_relTyInf_of_pTy hp').mp ih2'.relTm
    have hSupEq := substs_hasType_conv hClosed hSub.substConv (envPrefix_hasType hP (.sup h1 h2 h3 h4))
      (HasType.w (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)).isType
    have ⟨hSup1, hSup2⟩ := defEq_reg hClosed hSupEq
    have hfEq' : DefEq env Δ (.pi (subst (substs pos (upSubst γ1)) (substs a γ1))
        (lift (.w (substs shape γ1) (substs pos (upSubst γ1))) 1 0)) (substs f γ1) (substs f γ2) := by
      simpa [substs, substs_subst, substs_lift1_up] using ih4.tmEq
    have hRf' : RelTmInf env Δ (.pi (subst (substs pos (upSubst γ1)) (substs a γ1))
        (lift (.w (substs shape γ1) (substs pos (upSubst γ1))) 1 0)) (substs f γ1) (substs f γ2) (eval env ρ f) := by
      simpa [substs, substs_subst, substs_lift1_up] using ih4.relTm
    exact ⟨.ofSort hWEq, hRW, hSupEq, fund_sup_aux hClosed ih2_up.tmEq ih3.tmEq hfEq' hSup1 hSup2 ih3.relTm hRf'⟩
  | @HasType.elimW _ _ m st s shape pos lm hs hm hst => by
    have hClosed := hWT.envClosed
    have ihs := fund_hasType_prefix hWT hP hCR hs hSub
    obtain ⟨s1, p1, s2, p2, hr1, hr2, _, _, _, _, _, hRSh, _⟩ := relTyInf_w_iff.mp ihs.relTy
    have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 (.refl _)
    have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 (.refl _)
    injection hdet1 with hs1 hp1; subst hs1; subst hp1
    injection hdet2 with hs2 hp2; subst hs2; subst hp2
    have ⟨_, ⟨_, hw⟩⟩ := ctxWF_push_inv (hasType_ctxWF hm)
    have ⟨l1, l2, hSh, hPos⟩ := hasType_w_inv hw
    have hpSh : pTy (eval env ρ shape) = eval env ρ shape := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP hSh) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hpW := eval_hasType_pTy hWT (envPrefix_hasType hP hs) hSub.envSat
    have hps := eval_sound_hasType hClosed (envPrefix_hasType hP hs) hSub.envSat
    have hSubS : RelSubst env Δ (Γ.push (.w shape pos)) (consEnv (eval env ρ s) ρ)
        (consSubst (substs s γ1) γ1) (consSubst (substs s γ2) γ2) :=
      .cons hSub hpW ihs.tyEq ihs.relTy ihs.tmEq hps ihs.relTm
    have ihm_s := fund_hasType_prefix hWT hP hCR hm hSubS
    have hpMs : pTy (eval env (consEnv (eval env ρ s) ρ) m) = eval env (consEnv (eval env ρ s) ρ) m := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP hm) hSubS.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have htyEq : DefEqTy env Δ (substs (subst m s) γ1) (substs (subst m s) γ2) := by
      rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up]; exact .ofSort ihm_s.tmEq
    have hRTy : RelTyInf env Δ (substs (subst m s) γ1) (substs (subst m s) γ2) (eval env ρ (subst m s)) := by
      rw [show eval env ρ (subst m s) = eval env (consEnv (eval env ρ s) ρ) m from eval_subst m s (deltaInf env) ρ,
          substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact (relTmInf_iff_relTyInf_of_pTy hpMs).mp ihm_s.relTm
    have hElimEq := substs_hasType_conv hClosed hSub.substConv (envPrefix_hasType hP (.elimW hs hm hst))
      (subst_hasType hClosed (envPrefix_hasType hP hm) (envPrefix_hasType hP hs)).isType
    have hShEq := substs_hasType_conv hClosed hSub.substConv (envPrefix_hasType hP hSh) (isType_sort (hasType_ctxWF (envPrefix_hasType hP hSh)) l1)
    have ⟨hSh1, hSh2⟩ := defEq_reg hClosed hShEq
    have hUpSh := hSub.up hClosed hpSh hSh1 (.ofSort hShEq) hRSh
    have hPosEq : DefEq env (Δ.push (substs shape γ1)) (.sort l2) (substs pos (upSubst γ1)) (substs pos (upSubst γ2)) :=
      substs_hasType_conv hClosed hUpSh.substConv (envPrefix_hasType hP hPos) (isType_sort (hasType_ctxWF (envPrefix_hasType hP hPos)) l2)
    have ⟨hPos1, _⟩ := defEq_reg hClosed hPosEq
    have hPos2 : HasType env (Δ.push (substs shape γ2)) (substs pos (upSubst γ2)) (.sort l2) :=
      ctxConv_hasType_push hClosed hShEq (defEq_reg hClosed hPosEq).2
    have hUpW := hSub.up hClosed hpW (.w hSh1 hPos1) ihs.tyEq ihs.relTy
    have ihm_up := fund_hasType_prefix hWT hP hCR hm hUpW
    have hm1 := (defEq_reg hClosed ihm_up.tmEq).1
    have hm2 : HasType env (Δ.push (.w (substs shape γ2) (substs pos (upSubst γ2)))) (substs m (upSubst γ2)) (.sort lm) :=
      ctxConv_hasType_push hClosed (.congW hShEq hPosEq hPos2) (defEq_reg hClosed ihm_up.tmEq).2
    have ⟨hwf2, ⟨_, hT3⟩⟩ := ctxWF_push_inv (hasType_ctxWF (envPrefix_hasType hP hst))
    have ⟨hwf1, ⟨_, hT2⟩⟩ := ctxWF_push_inv hwf2
    have ⟨_, ⟨_, hT1⟩⟩ := ctxWF_push_inv hwf1
    have hUpSt := ((hSub.substConv.up hClosed hT1).up hClosed hT2).up hClosed hT3
    have hUpSt2 := (((hSub.right_refl hClosed).substConv.up hClosed hT1).up hClosed hT2).up hClosed hT3
    have hstIsTy := isType_elimW_st_ty hClosed (envPrefix_hasType hP hSh) (envPrefix_hasType hP hPos)
      (envPrefix_hasType hP hm) (hasType_ctxWF (envPrefix_hasType hP hst))
    have hstEq_raw := substs_hasType_conv hClosed hUpSt (envPrefix_hasType hP hst) hstIsTy
    have hst2_raw := substs_hasType hClosed hUpSt2 (envPrefix_hasType hP hst)
    rw [substs_elimW_ctx2, substs_elimW_ctx3, substs_elimW_st_ty] at hstEq_raw
    rw [substs_elimW_ctx2, substs_elimW_ctx3, substs_elimW_st_ty] at hst2_raw
    have hst1 := (defEq_reg hClosed hstEq_raw).1
    refine ⟨htyEq, hRTy, hElimEq, ?_⟩
    rw [substs_subst]
    refine fund_elimW_aux hClosed hSub hSh1 hSh2 hShEq hPos1 hPos2 hPosEq hpSh hpW hRSh ihs.relTy
      hm1 hm2 ihm_up.tmEq ihm_up.tmEq hm2
      (fun hρ' => by
        have h := eval_sound_hasType hClosed (envPrefix_hasType hP hm) hρ'
        simpa [eval, evalHom, ContHom.const, pD_sort] using h)
      hst1 hst2_raw hstEq_raw
      (fun hρ' => eval_sound_hasType hClosed (envPrefix_hasType hP hst) hρ')
      ihs.tmEq hps ihs.relTm (fun {Δ' ρ' γ1' γ2'} hSub' => ?_) (fun hSub' => ?_)
    · have ihm' := fund_hasType_prefix hWT hP hCR hm hSub'
      have hp' : pTy (eval env ρ' m) = eval env ρ' m := by
        have h := eval_sound_hasType hClosed (envPrefix_hasType hP hm) hSub'.envSat
        simpa [eval, evalHom, ContHom.const, pD_sort] using h
      exact ⟨hp', .ofSort ihm'.tmEq, (relTmInf_iff_relTyInf_of_pTy hp').mp ihm'.relTm⟩
    · have ihst' := fund_hasType_prefix hWT hP hCR hst hSub'
      exact ⟨eval_sound_hasType hClosed (envPrefix_hasType hP hst) hSub'.envSat, ihst'.tmEq, ihst'.relTm⟩
  | @HasType.wf _ _ l shape arity hl h1 h2 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have hpS : pTy (eval env ρ shape) = eval env ρ shape := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    have hRs := (relTmInf_iff_relTyInf_of_pTy hpS).mp ih1.relTm
    have hUp := hSub.up hClosed hpS (defEq_reg hClosed ih1.tmEq).1 (.ofSort ih1.tmEq) hRs
    have ih2_up := fund_hasType_prefix hWT hP hCR h2 hUp
    have hn2 : HasType env (Δ.push (substs shape γ2)) (substs arity (upSubst γ2)) .nat :=
      ctxConv_hasType_push hClosed ih1.tmEq (defEq_reg hClosed ih2_up.tmEq).2
    have hWfEq : DefEq env Δ (.sort l) (.wf l (substs shape γ1) (substs arity (upSubst γ1)))
        (.wf l (substs shape γ2) (substs arity (upSubst γ2))) :=
      .congWf hl ih1.tmEq ih2_up.tmEq hn2
    have hpWf : pTy (eval env ρ (.wf l shape arity)) = eval env ρ (.wf l shape arity) := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP (.wf hl h1 h2)) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    exact mkFundHasTypeSort hwfΔ hpWf hWfEq (fund_wf_aux hClosed hSub hl hpS (.ofSort ih1.tmEq) hRs
      ih1.tmEq hRs ih2_up.tmEq hn2 (fun hSub' => (fund_hasType_prefix hWT hP hCR h2 hSub').relTm))
  | @HasType.supf _ _ l shape arity a cs hl h1 h2 h3 h4 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih3 := fund_hasType_prefix hWT hP hCR h3 hSub
    have ih4 := fund_hasType_prefix hWT hP hCR h4 hSub
    have hpS : pTy (eval env ρ shape) = eval env ρ shape := by
      have hs := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using hs
    have hRs := (relTmInf_iff_relTyInf_of_pTy hpS).mp ih1.relTm
    have hUp := hSub.up hClosed hpS (defEq_reg hClosed ih1.tmEq).1 (.ofSort ih1.tmEq) hRs
    have ih2_up := fund_hasType_prefix hWT hP hCR h2 hUp
    have hn2 : HasType env (Δ.push (substs shape γ2)) (substs arity (upSubst γ2)) .nat :=
      ctxConv_hasType_push hClosed ih1.tmEq (defEq_reg hClosed ih2_up.tmEq).2
    have hWfEq : DefEq env Δ (.sort l) (.wf l (substs shape γ1) (substs arity (upSubst γ1)))
        (.wf l (substs shape γ2) (substs arity (upSubst γ2))) :=
      .congWf hl ih1.tmEq ih2_up.tmEq hn2
    have hRWf := fund_wf_aux hClosed hSub hl hpS (.ofSort ih1.tmEq) hRs ih1.tmEq hRs ih2_up.tmEq hn2
      (fun hSub' => (fund_hasType_prefix hWT hP hCR h2 hSub').relTm)
    have hSupfEq := substs_hasType_conv hClosed hSub.substConv (envPrefix_hasType hP (.supf hl h1 h2 h3 h4))
      (HasType.wf hl (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)).isType
    have ⟨hSupf1, hSupf2⟩ := defEq_reg hClosed hSupfEq
    have hpa := eval_sound_hasType hClosed (envPrefix_hasType hP h3) hSub.envSat
    have hSubA : RelSubst env Δ (Γ.push shape) (consEnv (eval env ρ a) ρ)
        (consSubst (substs a γ1) γ1) (consSubst (substs a γ2) γ2) :=
      .cons hSub hpS (.ofSort ih1.tmEq) hRs ih3.tmEq hpa ih3.relTm
    have ih2_a := fund_hasType_prefix hWT hP hCR h2 hSubA
    have hpcs : pD (vecD l (eval env ρ (.wf l shape arity)) (eval env ρ (subst arity a))) (eval env ρ cs) = eval env ρ cs := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP h4) hSub.envSat
      have hv : eval env ρ (mkVec l (.wf l shape arity) (subst arity a)) =
          vecD l (eval env ρ (.wf l shape arity)) (eval env ρ (subst arity a)) :=
        eval_mkVec l (.wf l shape arity) (subst arity a) (deltaInf env) ρ
      rwa [hv] at h
    have hle_len : Dom.le (vecLenD (eval env ρ cs)) (eval env (consEnv (eval env ρ a) ρ) arity) := by
      have hsubAr : eval env ρ (subst arity a) = eval env (consEnv (eval env ρ a) ρ) arity :=
        eval_subst arity a (deltaInf env) ρ
      rw [← hpcs, ← hsubAr]
      exact vecLenD_pD_vecD_le l _ _ _
    have hNatR : RelTyInf env Δ .nat .nat natD :=
      relTyInf_nat_iff.mpr ⟨⟨.refl _, (HasType.nat hwfΔ).isType⟩, ⟨.refl _, (HasType.nat hwfΔ).isType⟩⟩
    have hRn1 : RelTmInf env Δ .nat (subst (substs arity (upSubst γ1)) (substs a γ1))
        (subst (substs arity (upSubst γ1)) (substs a γ1)) (vecLenD (eval env ρ cs)) := by
      have hpAr : pD natD (eval env (consEnv (eval env ρ a) ρ) arity) = eval env (consEnv (eval env ρ a) ρ) arity :=
        eval_sound_hasType hClosed (envPrefix_hasType hP h2) hSubA.envSat
      have h11 := relTmInf_left_refl hClosed pTy_nat hpAr hNatR ih2_a.tmEq ih2_a.relTm
      rw [subst_substs_up]; exact relTmInf_mono hle_len h11
    have hRn2 : RelTmInf env Δ .nat (subst (substs arity (upSubst γ2)) (substs a γ2))
        (subst (substs arity (upSubst γ1)) (substs a γ2)) (vecLenD (eval env ρ cs)) := by
      have hSubA2 : RelSubst env Δ (Γ.push shape) (consEnv (eval env ρ a) ρ)
          (consSubst (substs a γ2) γ2) (consSubst (substs a γ2) γ1) :=
        .cons (hSub.symm hClosed) hpS (.symm (.ofSort ih1.tmEq)) (relTyInf_symm hClosed hpS hRs)
          (.refl (.conv (defEq_reg hClosed ih3.tmEq).2 (.ofSort ih1.tmEq))) hpa
          (relTmInf_conv_symm hClosed hpS hpa hRs (.refl (defEq_reg hClosed ih3.tmEq).2)
            (relTmInf_right_refl hClosed hpS hpa (relTyInf_left_refl hClosed hpS hRs) ih3.tmEq ih3.relTm))
      have ih2_a2 := fund_hasType_prefix hWT hP hCR h2 hSubA2
      rw [subst_substs_up, subst_substs_up]; exact relTmInf_mono hle_len ih2_a2.relTm
    have hcsEq' : DefEq env Δ (mkVec l (.wf l (substs shape γ1) (substs arity (upSubst γ1)))
        (subst (substs arity (upSubst γ1)) (substs a γ1))) (substs cs γ1) (substs cs γ2) := by
      simpa [substs, substs_mkVec, substs_subst] using ih4.tmEq
    have hRcs' : RelTmInf env Δ (mkVec l (.wf l (substs shape γ1) (substs arity (upSubst γ1)))
        (subst (substs arity (upSubst γ1)) (substs a γ1))) (substs cs γ1) (substs cs γ2) (eval env ρ cs) := by
      simpa [substs, substs_mkVec, substs_subst] using ih4.relTm
    exact ⟨.ofSort hWfEq, hRWf, hSupfEq,
      fund_supf_aux hClosed ih1.tmEq ih2_up.tmEq ih3.tmEq hcsEq' hSupf1 hSupf2 hRn1 hRn2 ih3.relTm hRcs'⟩
  | @HasType.elimWf _ _ l m st s shape arity lm hs hm hst => by
    have hClosed := hWT.envClosed
    have ihs := fund_hasType_prefix hWT hP hCR hs hSub
    obtain ⟨s1, n1, s2, n2, hl, hr1, hr2, hShEq, hArEq, hRSh, _⟩ := relTyInf_wf_iff.mp ihs.relTy
    have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 (.refl _)
    have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 (.refl _)
    injection hdet1 with _ hs1 hn1; subst hs1; subst hn1
    injection hdet2 with _ hs2 hn2; subst hs2; subst hn2
    have ⟨_, ⟨_, hwf_ty⟩⟩ := ctxWF_push_inv (hasType_ctxWF hm)
    have ⟨_, hSh, hAr⟩ := hasType_wf_inv hwf_ty
    have hpSh : pTy (eval env ρ shape) = eval env ρ shape := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP hSh) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hpWf := eval_hasType_pTy hWT (envPrefix_hasType hP hs) hSub.envSat
    have hps := eval_sound_hasType hClosed (envPrefix_hasType hP hs) hSub.envSat
    have hSubS : RelSubst env Δ (Γ.push (.wf l shape arity)) (consEnv (eval env ρ s) ρ)
        (consSubst (substs s γ1) γ1) (consSubst (substs s γ2) γ2) :=
      .cons hSub hpWf ihs.tyEq ihs.relTy ihs.tmEq hps ihs.relTm
    have ihm_s := fund_hasType_prefix hWT hP hCR hm hSubS
    have hpMs : pTy (eval env (consEnv (eval env ρ s) ρ) m) = eval env (consEnv (eval env ρ s) ρ) m := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP hm) hSubS.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have htyEq : DefEqTy env Δ (substs (subst m s) γ1) (substs (subst m s) γ2) := by
      rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up]; exact .ofSort ihm_s.tmEq
    have hRTy : RelTyInf env Δ (substs (subst m s) γ1) (substs (subst m s) γ2) (eval env ρ (subst m s)) := by
      rw [show eval env ρ (subst m s) = eval env (consEnv (eval env ρ s) ρ) m from eval_subst m s (deltaInf env) ρ,
          substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact (relTmInf_iff_relTyInf_of_pTy hpMs).mp ihm_s.relTm
    have hElimEq := substs_hasType_conv hClosed hSub.substConv (envPrefix_hasType hP (.elimWf hs hm hst))
      (subst_hasType hClosed (envPrefix_hasType hP hm) (envPrefix_hasType hP hs)).isType
    have hAr2 : HasType env (Δ.push (substs shape γ2)) (substs arity (upSubst γ2)) .nat :=
      ctxConv_hasType_push hClosed hShEq (defEq_reg hClosed hArEq).2
    have hUpWf := hSub.up hClosed hpWf (.wf hl (defEq_reg hClosed hShEq).1 (defEq_reg hClosed hArEq).1) ihs.tyEq ihs.relTy
    have ihm_up := fund_hasType_prefix hWT hP hCR hm hUpWf
    have hm2 : HasType env (Δ.push (.wf l (substs shape γ2) (substs arity (upSubst γ2)))) (substs m (upSubst γ2)) (.sort lm) :=
      ctxConv_hasType_push hClosed (.congWf hl hShEq hArEq hAr2) (defEq_reg hClosed ihm_up.tmEq).2
    have ⟨hwf2, ⟨_, hT3⟩⟩ := ctxWF_push_inv (hasType_ctxWF (envPrefix_hasType hP hst))
    have ⟨hwf1, ⟨_, hT2⟩⟩ := ctxWF_push_inv hwf2
    have ⟨_, ⟨_, hT1⟩⟩ := ctxWF_push_inv hwf1
    have hUpSt := ((hSub.substConv.up hClosed hT1).up hClosed hT2).up hClosed hT3
    have hUpSt2 := (((hSub.right_refl hClosed).substConv.up hClosed hT1).up hClosed hT2).up hClosed hT3
    have hstIsTy := isType_elimWf_st_ty hClosed hl (envPrefix_hasType hP hSh) (envPrefix_hasType hP hAr)
      (envPrefix_hasType hP hm) (hasType_ctxWF (envPrefix_hasType hP hst))
    have hstEq_raw := substs_hasType_conv hClosed hUpSt (envPrefix_hasType hP hst) hstIsTy
    have hst2_raw := substs_hasType hClosed hUpSt2 (envPrefix_hasType hP hst)
    rw [substs_elimWf_ctx2, substs_elimWf_ctx3, substs_elimWf_st_ty] at hstEq_raw
    rw [substs_elimWf_ctx2, substs_elimWf_ctx3, substs_elimWf_st_ty] at hst2_raw
    refine ⟨htyEq, hRTy, hElimEq, ?_⟩
    rw [substs_subst]
    refine fund_elimWf_aux hClosed hSub hl hpWf hpSh
      (fun hρ' => eval_sound_hasType hClosed (envPrefix_hasType hP hAr) hρ')
      (fun hρ' => by
        have h := eval_sound_hasType hClosed (envPrefix_hasType hP hm) hρ'
        simpa [eval, evalHom, ContHom.const, pD_sort] using h)
      (fun hρ' => eval_sound_hasType hClosed (envPrefix_hasType hP hst) hρ')
      hps hShEq hArEq hAr2 ihm_up.tmEq hm2 ihm_up.tmEq hm2 hstEq_raw hst2_raw ihs.tmEq
      hRSh ihs.relTy (fun {Δ' ρ' γ1' γ2'} hSub' => ?_) (fun hSub' => ?_) ihs.relTm
    · have ihm' := fund_hasType_prefix hWT hP hCR hm hSub'
      have hp' : pTy (eval env ρ' m) = eval env ρ' m := by
        have h := eval_sound_hasType hClosed (envPrefix_hasType hP hm) hSub'.envSat
        simpa [eval, evalHom, ContHom.const, pD_sort] using h
      exact ⟨hp', .ofSort ihm'.tmEq, (relTmInf_iff_relTyInf_of_pTy hp').mp ihm'.relTm⟩
    · have ihst' := fund_hasType_prefix hWT hP hCR hst hSub'
      exact ⟨eval_sound_hasType hClosed (envPrefix_hasType hP hst) hSub'.envSat, ihst'.tmEq, ihst'.relTm⟩
  | @HasType.conv _ _ e A B h1 h2 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih2_l := fund_defEqTy_prefix hWT hP hCR h2 (hSub.left_refl hClosed)
    have ih2_r := fund_defEqTy_prefix hWT hP hCR h2 (hSub.right_refl hClosed)
    have ⟨hp1, _, h12⟩ := eval_sound_defEqTy hClosed (envPrefix_defEqTy hP h2) hSub.envSat
    have hpe := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
    have htyEq : DefEqTy env Δ (substs B γ1) (substs B γ2) := .trans (.symm ih2_l.tyEq) (.trans ih1.tyEq ih2_r.tyEq)
    have hRTy : RelTyInf env Δ (substs B γ1) (substs B γ2) (eval env ρ B) := by
      rw [← h12]
      exact relTyInf_trans hClosed hp1 (relTyInf_symm hClosed hp1 ih2_l.relTy)
        (relTyInf_trans hClosed hp1 ih1.relTy ih2_r.relTy)
    exact ⟨htyEq, hRTy, .conv ih1.tmEq ih2_l.tyEq,
      relTmInf_conv hClosed hp1 hpe ih2_l.relTy ih1.tmEq ih1.relTm⟩

termination_by structural h

private theorem fund_defEqTy_prefix {env₀ env : Env} {k : Nat}
    (hWT : EnvWellTyped env) (hP : EnvPrefix env₀ env k) (hCR : ConstRel env k)
    {Γ : Ctx} {A B : Expr} (h : DefEqTy env₀ Γ A B)
    {Δ : Ctx} {ρ : EnvCPO.α} {γ1 γ2 : Nat → Expr}
    (hSub : RelSubst env Δ Γ ρ γ1 γ2) :
    FundDefEqTy env Δ ρ γ1 γ2 A B :=
  match h with
  | .ofSort h1 => by
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    have hpA : pTy (eval env ρ A) = eval env ρ A := by
      have h := (eval_sound_defEq hWT.envClosed (envPrefix_defEq hP h1) hSub.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    exact ⟨.ofSort ih1.tmEq, (relTmInf_iff_relTyInf_of_pTy hpA).mp ih1.relTm⟩
  | .topSort _ => by
    have hwfΔ := hSub.ctxWF_target
    exact ⟨.topSort hwfΔ, relTyInf_sort_iff.mpr ⟨⟨.refl _, .topSort hwfΔ⟩, ⟨.refl _, .topSort hwfΔ⟩⟩⟩
  | @DefEqTy.topPi _ _ l1 d1 d2 c1 c2 h1 h2 h3 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    have ih1_r := fund_defEq_prefix hWT hP hCR h1 (hSub.right_refl hClosed)
    have ⟨hpD1_raw, hpD2_raw, hd12⟩ := eval_sound_defEq hClosed (envPrefix_defEq hP h1) hSub.envSat
    have hpD1 : pTy (eval env ρ d1) = eval env ρ d1 := by
      simpa [eval, evalHom, ContHom.const, pD_sort] using hpD1_raw
    have hpD2 : pTy (eval env ρ d2) = eval env ρ d2 := by
      simpa [eval, evalHom, ContHom.const, pD_sort] using hpD2_raw
    have hRd12 := (relTmInf_iff_relTyInf_of_pTy hpD1).mp ih1.relTm
    have hRd22 := (relTmInf_iff_relTyInf_of_pTy hpD1).mp ih1_r.relTm
    have hd1_12 : DefEqTy env Δ (substs d1 γ1) (substs d1 γ2) := .ofSort (.trans ih1.tmEq (.symm ih1_r.tmEq))
    have hRd1_12 : RelTyInf env Δ (substs d1 γ1) (substs d1 γ2) (eval env ρ d1) :=
      relTyInf_trans hClosed hpD1 hRd12 (relTyInf_symm hClosed hpD1 hRd22)
    have hUp := hSub.up hClosed hpD1 (defEq_reg hClosed ih1.tmEq).1 hd1_12 hRd1_12
    have ih2_up := fund_defEqTy_prefix hWT hP hCR h2 hUp
    have hUp2 := (hSub.right_refl hClosed).up hClosed (A := d2) hpD2 (defEq_reg hClosed ih1.tmEq).2
      (.ofSort (.refl (defEq_reg hClosed ih1.tmEq).2))
      (by rw [← hd12]; exact relTyInf_right_refl hClosed hpD1 hRd12)
    have ih3_up2 := fund_defEqTy_prefix hWT hP hCR h3 hUp2
    have hPiEq : DefEqTy env Δ (.pi (substs d1 γ1) (substs c1 (upSubst γ1)))
        (.pi (substs d2 γ2) (substs c2 (upSubst γ2))) :=
      .topPi ih1.tmEq ih2_up.tyEq ih3_up2.tyEq
    exact ⟨hPiEq, fund_pi_aux hClosed hSub hpD1 hd1_12 hRd1_12 (.ofSort ih1.tmEq) hRd12 ih2_up.tyEq hPiEq
      (fun hSub' => (fund_defEqTy_prefix hWT hP hCR h2 hSub').relTy)⟩
  | .symm h1 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_defEqTy_prefix hWT hP hCR h1 (hSub.symm hClosed)
    have ⟨hpA, _, hAB⟩ := eval_sound_defEqTy hClosed (envPrefix_defEqTy hP h1) hSub.envSat
    exact ⟨.symm ih1.tyEq, by rw [← hAB]; exact relTyInf_symm hClosed hpA ih1.relTy⟩
  | .trans h1 h2 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_defEqTy_prefix hWT hP hCR h1 hSub
    have ih2 := fund_defEqTy_prefix hWT hP hCR h2 (hSub.right_refl hClosed)
    have ⟨hpA, _, hAB⟩ := eval_sound_defEqTy hClosed (envPrefix_defEqTy hP h1) hSub.envSat
    exact ⟨.trans ih1.tyEq ih2.tyEq, relTyInf_trans hClosed hpA ih1.relTy (by rw [hAB]; exact ih2.relTy)⟩

termination_by structural h

private theorem fund_defEq_prefix {env₀ env : Env} {k : Nat}
    (hWT : EnvWellTyped env) (hP : EnvPrefix env₀ env k) (hCR : ConstRel env k)
    {Γ : Ctx} {ty a b : Expr} (h : DefEq env₀ Γ ty a b)
    {Δ : Ctx} {ρ : EnvCPO.α} {γ1 γ2 : Nat → Expr}
    (hSub : RelSubst env Δ Γ ρ γ1 γ2) :
    FundDefEq env Δ ρ γ1 γ2 ty a b :=
  match h with
  | .refl h1 => by
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    exact ⟨ih1.tyEq, ih1.relTy, ih1.tmEq, ih1.relTm⟩
  | .symm h1 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_defEq_prefix hWT hP hCR h1 (hSub.symm hClosed)
    have hpT := eval_defEq_pTy hWT (envPrefix_defEq hP h1) hSub.envSat
    have ⟨hpa, _, hab⟩ := eval_sound_defEq hClosed (envPrefix_defEq hP h1) hSub.envSat
    have hRT11 := relTyInf_right_refl hClosed hpT ih1.relTy
    have htmEq : DefEq env Δ (substs ty γ1) (substs a γ1) (substs b γ2) :=
      .symm (.conv ih1.tmEq ih1.tyEq)
    have hRTm : RelTmInf env Δ (substs ty γ1) (substs a γ1) (substs b γ2) (eval env ρ a) := by
      rw [← hab]
      exact relTmInf_conv_symm hClosed hpT hpa ih1.relTy ih1.tmEq ih1.relTm
    exact ⟨.symm ih1.tyEq, relTyInf_symm hClosed hpT ih1.relTy, htmEq, hRTm⟩
  | @DefEq.trans _ _ ty a b c h1 h2 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    have ih2 := fund_defEq_prefix hWT hP hCR h2 (hSub.right_refl hClosed)
    have hpT := eval_defEq_pTy hWT (envPrefix_defEq hP h1) hSub.envSat
    have ⟨hpa, _, hab⟩ := eval_sound_defEq hClosed (envPrefix_defEq hP h1) hSub.envSat
    have hRT11 := relTyInf_left_refl hClosed hpT ih1.relTy
    have htm2 : DefEq env Δ (substs ty γ1) (substs b γ2) (substs c γ2) := .conv ih2.tmEq (.symm ih1.tyEq)
    have hRTm2 : RelTmInf env Δ (substs ty γ1) (substs b γ2) (substs c γ2) (eval env ρ a) := by
      rw [hab]
      exact relTmInf_conv hClosed hpT (by rwa [← hab]) (relTyInf_symm hClosed hpT ih1.relTy) ih2.tmEq ih2.relTm
    exact ⟨ih1.tyEq, ih1.relTy, .trans ih1.tmEq htm2,
      relTmInf_trans hClosed hpa hRT11 ih1.tmEq htm2 ih1.relTm hRTm2⟩
  | @DefEq.conv _ _ A B a b h1 h2 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    have ih2_l := fund_defEqTy_prefix hWT hP hCR h2 (hSub.left_refl hClosed)
    have ih2_r := fund_defEqTy_prefix hWT hP hCR h2 (hSub.right_refl hClosed)
    have ⟨hp1, _, h12⟩ := eval_sound_defEqTy hClosed (envPrefix_defEqTy hP h2) hSub.envSat
    have ⟨hpa, _, _⟩ := eval_sound_defEq hClosed (envPrefix_defEq hP h1) hSub.envSat
    have htyEq : DefEqTy env Δ (substs B γ1) (substs B γ2) := .trans (.symm ih2_l.tyEq) (.trans ih1.tyEq ih2_r.tyEq)
    have hRTy : RelTyInf env Δ (substs B γ1) (substs B γ2) (eval env ρ B) := by
      rw [← h12]
      exact relTyInf_trans hClosed hp1 (relTyInf_symm hClosed hp1 ih2_l.relTy)
        (relTyInf_trans hClosed hp1 ih1.relTy ih2_r.relTy)
    exact ⟨htyEq, hRTy, .conv ih1.tmEq ih2_l.tyEq,
      relTmInf_conv hClosed hp1 hpa ih2_l.relTy ih1.tmEq ih1.relTm⟩
  | @DefEq.delta _ _ id d body _ hget hbody hty => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ⟨hlt, hget'⟩ := hP id d hget
    obtain ⟨hpT, hTEq, hRT, hRc⟩ := hCR id d hlt hget' _ hwfΔ
    have ⟨hclTy, hclB⟩ := hClosed id d hget'
    have hclBody := hclB body hbody
    have hs1 : substs d.ty γ1 = d.ty := substs_closed_eq hclTy γ1
    have hs2 : substs d.ty γ2 = d.ty := substs_closed_eq hclTy γ2
    have hsb2 : substs body γ2 = body := substs_closed_eq hclBody γ2
    have hevT : eval env ρ d.ty = eval env botEnv d.ty := eval_closed_eq hclTy ρ
    have hstep : Step env (.const id) body := .delta (by unfold Env.body; rw [hget']; exact hbody)
    have hdeq : DefEq env Δ d.ty (.const id) body := .delta hwfΔ hget' hbody (envPrefix_hasType hP hty)
    have hrel := relTmInf_step_right hClosed hpT (pD_deltaInf env hget') hRT (.refl (.const hwfΔ hget')) hstep hdeq hRc
    exact ⟨by rw [hs1, hs2]; exact hTEq, by rw [hs1, hs2, hevT]; exact hRT,
      by rw [hs1, hsb2]; exact hdeq, by rw [hs1, hsb2]; exact hrel⟩
  | @DefEq.betaApp _ _ dom body arg cod l1 h1 h2 h3 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih3 := fund_hasType_prefix hWT hP hCR h3 hSub
    have hpD : pTy (eval env ρ dom) = eval env ρ dom := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hpa := eval_sound_hasType hClosed (envPrefix_hasType hP h3) hSub.envSat
    have hSubC : RelSubst env Δ (Γ.push dom) (consEnv (eval env ρ arg) ρ)
        (consSubst (substs arg γ1) γ1) (consSubst (substs arg γ2) γ2) :=
      .cons hSub hpD (.ofSort ih1.tmEq) ((relTmInf_iff_relTyInf_of_pTy hpD).mp ih1.relTm) ih3.tmEq hpa ih3.relTm
    have ih2 := fund_hasType_prefix hWT hP hCR h2 hSubC
    have hpCod := eval_hasType_pTy hWT (envPrefix_hasType hP h2) hSubC.envSat
    have hpBody := eval_sound_hasType hClosed (envPrefix_hasType hP h2) hSubC.envSat
    have hEvCod : eval env ρ (subst cod arg) = eval env (consEnv (eval env ρ arg) ρ) cod := eval_subst cod arg (deltaInf env) ρ
    have hEvApp : eval env ρ (.app (.lam dom body) arg) = eval env (consEnv (eval env ρ arg) ρ) body := by
      unfold eval at hpa ⊢
      change appD (lamD (((evalHom body).comp (extEnvHom (evalHom dom))).curryLeft (deltaInf env, ρ))) ((evalHom arg).fn (deltaInf env, ρ)) = _
      rw [appD_lamD]; simp only [ContHom.comp, ContHom.curryLeft, extEnvHom, hpa]
    have hcod1 : substs (subst cod arg) γ1 = substs cod (consSubst (substs arg γ1) γ1) := by
      rw [substs_subst, subst_substs_up]
    have hcod2 : substs (subst cod arg) γ2 = substs cod (consSubst (substs arg γ2) γ2) := by
      rw [substs_subst, subst_substs_up]
    have hbod1 : substs (subst body arg) γ1 = substs body (consSubst (substs arg γ1) γ1) := by
      rw [substs_subst, subst_substs_up]
    have hbod2 : substs (subst body arg) γ2 = substs body (consSubst (substs arg γ2) γ2) := by
      rw [substs_subst, subst_substs_up]
    have hbeta1 : DefEq env Δ (substs cod (consSubst (substs arg γ1) γ1))
        (.app (.lam (substs dom γ1) (substs body (upSubst γ1))) (substs arg γ1))
        (substs body (consSubst (substs arg γ1) γ1)) := by
      have h := substs_defEq_left hClosed hSub.substConv (envPrefix_defEq hP (.betaApp h1 h2 h3))
      rwa [hcod1, hbod1] at h
    have hstep : Step env (.app (.lam (substs dom γ1) (substs body (upSubst γ1))) (substs arg γ1))
        (substs body (consSubst (substs arg γ1) γ1)) := by
      rw [← subst_substs_up]; exact .betaApp
    have hRT11 := relTyInf_left_refl hClosed hpCod ih2.relTy
    have hR := relTmInf_reduces_left hClosed hpBody hRT11 (.single hstep) hbeta1 ih2.tmEq ih2.relTm
    refine ⟨by rw [hcod1, hcod2]; exact ih2.tyEq,
      by rw [hEvCod, hcod1, hcod2]; exact ih2.relTy,
      by rw [hcod1, hbod2]; exact .trans hbeta1 ih2.tmEq,
      by rw [hEvApp, hcod1, hbod2]; exact hR⟩
  | @DefEq.betaFst _ _ aT bT a b l1 l2 h1 h2 h3 h4 => by
    have hClosed := hWT.envClosed
    have ih3 := fund_hasType_prefix hWT hP hCR h3 hSub
    have hpA := eval_hasType_pTy hWT (envPrefix_hasType hP h3) hSub.envSat
    have hpa := eval_sound_hasType hClosed (envPrefix_hasType hP h3) hSub.envSat
    have hbeta1 : DefEq env Δ (substs aT γ1)
        (.fst (.pair (substs aT γ1) (substs bT (upSubst γ1)) (substs a γ1) (substs b γ1))) (substs a γ1) :=
      substs_defEq_left hClosed hSub.substConv (envPrefix_defEq hP (.betaFst h1 h2 h3 h4))
    have hEv : eval env ρ (.fst (.pair aT bT a b)) = eval env ρ a := by
      change fstD (pairD (eval env ρ a) (eval env ρ b)) = eval env ρ a; rw [fstD_pairD]
    refine ⟨ih3.tyEq, ih3.relTy, .trans hbeta1 ih3.tmEq, ?_⟩
    rw [hEv]
    exact relTmInf_reduces_left hClosed hpa (relTyInf_left_refl hClosed hpA ih3.relTy)
      (.single .betaFst) hbeta1 ih3.tmEq ih3.relTm
  | @DefEq.betaSnd _ _ aT bT a b l1 l2 h1 h2 h3 h4 => by
    have hClosed := hWT.envClosed
    have ih4 := fund_hasType_prefix hWT hP hCR h4 hSub
    have hpB := eval_hasType_pTy hWT (envPrefix_hasType hP h4) hSub.envSat
    have hpb := eval_sound_hasType hClosed (envPrefix_hasType hP h4) hSub.envSat
    have hbeta1 : DefEq env Δ (substs (subst bT a) γ1)
        (.snd (.pair (substs aT γ1) (substs bT (upSubst γ1)) (substs a γ1) (substs b γ1))) (substs b γ1) :=
      substs_defEq_left hClosed hSub.substConv (envPrefix_defEq hP (.betaSnd h1 h2 h3 h4))
    have hEv : eval env ρ (.snd (.pair aT bT a b)) = eval env ρ b := by
      change sndD (pairD (eval env ρ a) (eval env ρ b)) = eval env ρ b; rw [sndD_pairD]
    refine ⟨ih4.tyEq, ih4.relTy, .trans hbeta1 ih4.tmEq, ?_⟩
    rw [hEv]
    exact relTmInf_reduces_left hClosed hpb (relTyInf_left_refl hClosed hpB ih4.relTy)
      (.single .betaSnd) hbeta1 ih4.tmEq ih4.relTm
  | .natLitZero _ => by
    have hwfΔ := hSub.ctxWF_target
    exact ⟨(HasType.nat hwfΔ).isType,
      relTyInf_nat_iff.mpr ⟨⟨.refl _, (HasType.nat hwfΔ).isType⟩, ⟨.refl _, (HasType.nat hwfΔ).isType⟩⟩,
      .natLitZero hwfΔ,
      relTmInf_zero_iff.mpr ⟨⟨Or.inr (.refl _), .natLitZero hwfΔ⟩, ⟨Or.inl (.refl _), .refl (.zero hwfΔ)⟩⟩⟩
  | @DefEq.natLitSucc _ _ n hn _ => by
    have hwfΔ := hSub.ctxWF_target
    have hNatR : RelTyInf env Δ .nat .nat natD :=
      relTyInf_nat_iff.mpr ⟨⟨.refl _, (HasType.nat hwfΔ).isType⟩, ⟨.refl _, (HasType.nat hwfΔ).isType⟩⟩
    have hn_pos : 0 < n.toNat := by
      cases h0 : n.toNat with
      | zero => exfalso; exact hn (UInt64.toNat_inj.mp (by simpa using h0))
      | succ _ => omega
    have hsub : substs (if n == 1 then .zero else .natLit (n - 1)) γ2 =
        (if n == 1 then .zero else .natLit (n - 1)) := by split <;> rfl
    refine ⟨(HasType.nat hwfΔ).isType, hNatR, by simp only [substs]; rw [hsub]; exact .natLitSucc hn hwfΔ, ?_⟩
    simp only [substs]; rw [hsub]
    change RelTmInf env Δ .nat (.natLit n) (.succ _) (natLitD n)
    rw [natLitD_succ hn]
    have hpredTy : HasType env Δ (if n == 1 then .zero else .natLit (n - 1)) .nat := by
      split
      · exact .zero hwfΔ
      · exact .natLit hwfΔ
    refine relTmInf_succ_iff.mpr ⟨_, _, ⟨Or.inr ⟨n, hn, .refl _, rfl⟩, .natLitSucc hn hwfΔ⟩,
      ⟨Or.inl (.refl _), .refl (.succ hpredTy)⟩, .refl hpredTy, ?_⟩
    by_cases hn1 : n = 1
    · subst hn1
      simpa using relTmInf_zero_iff.mpr ⟨⟨Or.inl (.refl _), .refl (.zero hwfΔ)⟩, ⟨Or.inl (.refl _), .refl (.zero hwfΔ)⟩⟩
    · have hbeq : (n == 1) = false := beq_false_of_ne hn1
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact relTmInf_natLit_aux hwfΔ (n - 1).toNat (n - 1) rfl
  | @DefEq.iotaNatZero _ _ m b st lm h1 h2 h3 => by
    have hClosed := hWT.envClosed
    have ih2 := fund_hasType_prefix hWT hP hCR h2 hSub
    have hpB := eval_hasType_pTy hWT (envPrefix_hasType hP h2) hSub.envSat
    have hpb := eval_sound_hasType hClosed (envPrefix_hasType hP h2) hSub.envSat
    have hiota1 : DefEq env Δ (substs (subst m .zero) γ1)
        (.elimNat (substs m (upSubst γ1)) (substs b γ1) (substs st (upSubst (upSubst γ1))) .zero) (substs b γ1) :=
      substs_defEq_left hClosed hSub.substConv (envPrefix_defEq hP (.iotaNatZero h1 h2 h3))
    have hEv : eval env ρ (.elimNat m b st .zero) = eval env ρ b := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP (.iotaNatZero h1 h2 h3)) hSub.envSat).2.2
      exact h
    refine ⟨ih2.tyEq, ih2.relTy, .trans hiota1 ih2.tmEq, ?_⟩
    rw [hEv]
    exact relTmInf_reduces_left hClosed hpb (relTyInf_left_refl hClosed hpB ih2.relTy)
      (.single .iotaNatZero) hiota1 ih2.tmEq ih2.relTm
  | @DefEq.iotaNatLitZero _ _ m b st lm h1 h2 h3 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih2 := fund_hasType_prefix hWT hP hCR h2 hSub
    have hpB := eval_hasType_pTy hWT (envPrefix_hasType hP h2) hSub.envSat
    have hpb := eval_sound_hasType hClosed (envPrefix_hasType hP h2) hSub.envSat
    have hNatR : RelTyInf env Δ .nat .nat natD :=
      relTyInf_nat_iff.mpr ⟨⟨.refl _, (HasType.nat hwfΔ).isType⟩, ⟨.refl _, (HasType.nat hwfΔ).isType⟩⟩
    have hSub0 : RelSubst env Δ (Γ.push .nat) (consEnv zeroD ρ) (consSubst (.natLit 0) γ1) (consSubst (.natLit 0) γ2) :=
      .cons hSub pTy_nat (HasType.nat hwfΔ).isType hNatR (.refl (.natLit hwfΔ)) pD_nat_zero
        (relTmInf_natLit_aux hwfΔ 0 0 rfl)
    have hSub0z : RelSubst env Δ (Γ.push .nat) (consEnv zeroD ρ) (consSubst (.natLit 0) γ1) (consSubst .zero γ1) :=
      .cons (hSub.left_refl hClosed) pTy_nat (HasType.nat hwfΔ).isType hNatR (.natLitZero hwfΔ) pD_nat_zero
        (relTmInf_zero_iff.mpr ⟨⟨Or.inr (.refl _), .natLitZero hwfΔ⟩, ⟨Or.inl (.refl _), .refl (.zero hwfΔ)⟩⟩)
    have ih1_0 := fund_hasType_prefix hWT hP hCR h1 hSub0
    have ih1_0z := fund_hasType_prefix hWT hP hCR h1 hSub0z
    have hpM0 : pTy (eval env (consEnv zeroD ρ) m) = eval env (consEnv zeroD ρ) m := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub0.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have htyEq : DefEqTy env Δ (substs (subst m (.natLit 0)) γ1) (substs (subst m (.natLit 0)) γ2) := by
      rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up]; exact .ofSort ih1_0.tmEq
    have hty0z : DefEqTy env Δ (substs (subst m (.natLit 0)) γ1) (substs (subst m .zero) γ1) := by
      rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up]; exact .ofSort ih1_0z.tmEq
    have hRT0 : RelTyInf env Δ (substs (subst m (.natLit 0)) γ1) (substs (subst m (.natLit 0)) γ2) (eval env ρ (subst m (.natLit 0))) := by
      have hev : eval env ρ (subst m (.natLit 0)) = eval env (consEnv zeroD ρ) m := eval_subst m (.natLit 0) (deltaInf env) ρ
      rw [hev, substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact (relTmInf_iff_relTyInf_of_pTy hpM0).mp ih1_0.relTm
    have hRT0z : RelTyInf env Δ (substs (subst m (.natLit 0)) γ1) (substs (subst m .zero) γ1) (eval env ρ (subst m (.natLit 0))) := by
      have hev : eval env ρ (subst m (.natLit 0)) = eval env (consEnv zeroD ρ) m := eval_subst m (.natLit 0) (deltaInf env) ρ
      rw [hev, substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact (relTmInf_iff_relTyInf_of_pTy hpM0).mp ih1_0z.relTm
    have hEvT : eval env ρ (subst m (.natLit 0)) = eval env ρ (subst m .zero) := by
      unfold eval; rw [eval_subst, eval_subst]; rfl
    have hEv : eval env ρ (.elimNat m b st (.natLit 0)) = eval env ρ b :=
      (eval_sound_defEq hClosed (envPrefix_defEq hP (.iotaNatLitZero h1 h2 h3)) hSub.envSat).2.2
    have hb_eq' : DefEq env Δ (substs (subst m (.natLit 0)) γ1) (substs b γ1) (substs b γ2) :=
      .conv ih2.tmEq (.symm hty0z)
    have hb_rel' : RelTmInf env Δ (substs (subst m (.natLit 0)) γ1) (substs b γ1) (substs b γ2) (eval env ρ b) :=
      relTmInf_conv hClosed hpB hpb (relTyInf_symm hClosed hpB (by rw [← hEvT]; exact hRT0z)) ih2.tmEq ih2.relTm
    have hiota1 : DefEq env Δ (substs (subst m (.natLit 0)) γ1)
        (.elimNat (substs m (upSubst γ1)) (substs b γ1) (substs st (upSubst (upSubst γ1))) (.natLit 0)) (substs b γ1) :=
      substs_defEq_left hClosed hSub.substConv (envPrefix_defEq hP (.iotaNatLitZero h1 h2 h3))
    refine ⟨htyEq, hRT0, .trans hiota1 hb_eq', ?_⟩
    rw [hEv]
    have hpb0 : pD (eval env ρ (subst m (.natLit 0))) (eval env ρ b) = eval env ρ b := by rw [hEvT]; exact hpb
    have hpB0 : pTy (eval env ρ (subst m (.natLit 0))) = eval env ρ (subst m (.natLit 0)) := by rw [hEvT]; exact hpB
    exact relTmInf_reduces_left hClosed hpb0 (relTyInf_left_refl hClosed hpB0 hRT0)
      (.single .iotaNatLitZero) hiota1 hb_eq' hb_rel'
  | @DefEq.iotaNatLitSucc _ _ m b st lm n hn h1 h2 h3 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ihb := fund_hasType_prefix hWT hP hCR h2 hSub
    have hNatR : RelTyInf env Δ .nat .nat natD :=
      relTyInf_nat_iff.mpr ⟨⟨.refl _, (HasType.nat hwfΔ).isType⟩, ⟨.refl _, (HasType.nat hwfΔ).isType⟩⟩
    have hsRel : RelTmInf env Δ .nat (.natLit n) (.natLit n) (natLitD n) := relTmInf_natLit_aux hwfΔ n.toNat n rfl
    have hSubS : RelSubst env Δ (Γ.push .nat) (consEnv (natLitD n) ρ)
        (consSubst (.natLit n) γ1) (consSubst (.natLit n) γ2) :=
      .cons hSub pTy_nat (HasType.nat hwfΔ).isType hNatR (.refl (.natLit hwfΔ)) (pD_natLitD n) hsRel
    have ihm_s := fund_hasType_prefix hWT hP hCR h1 hSubS
    have hpMs : pTy (eval env (consEnv (natLitD n) ρ) m) = eval env (consEnv (natLitD n) ρ) m := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSubS.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have htyEq : DefEqTy env Δ (substs (subst m (.natLit n)) γ1) (substs (subst m (.natLit n)) γ2) := by
      rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up]; exact .ofSort ihm_s.tmEq
    have hRTy : RelTyInf env Δ (substs (subst m (.natLit n)) γ1) (substs (subst m (.natLit n)) γ2) (eval env ρ (subst m (.natLit n))) := by
      rw [show eval env ρ (subst m (.natLit n)) = eval env (consEnv (natLitD n) ρ) m from eval_subst m (.natLit n) (deltaInf env) ρ,
          substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact (relTmInf_iff_relTyInf_of_pTy hpMs).mp ihm_s.relTm
    have hUpN := hSub.up hClosed (A := .nat) pTy_nat (.nat hwfΔ) (HasType.nat hwfΔ).isType hNatR
    have ihm_up := fund_hasType_prefix hWT hP hCR h1 hUpN
    have ⟨hm1, hm2⟩ := defEq_reg hClosed ihm_up.tmEq
    have hpM_up : pTy (eval env (consEnv botD ρ) m) = eval env (consEnv botD ρ) m := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hUpN.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hUpNM := hUpN.up hClosed hpM_up hm1 (.ofSort ihm_up.tmEq) ((relTmInf_iff_relTyInf_of_pTy hpM_up).mp ihm_up.relTm)
    have ihst_up := fund_hasType_prefix hWT hP hCR h3 hUpNM
    have hUpN2 := (hSub.right_refl hClosed).up hClosed (A := .nat) pTy_nat (.nat hwfΔ) (HasType.nat hwfΔ).isType hNatR
    have hUpNM2 := hUpN2.up hClosed hpM_up hm2 (.ofSort (.refl hm2))
      (relTyInf_right_refl hClosed hpM_up ((relTmInf_iff_relTyInf_of_pTy hpM_up).mp ihm_up.relTm))
    have hst1 := (defEq_reg hClosed ihst_up.tmEq).1
    have hst2 := substs_hasType hClosed hUpNM2.substConv (envPrefix_hasType hP h3)
    have hstEq := ihst_up.tmEq
    have hstTyL : ∀ γ, substs (subst (lift m 2 1) (.succ (.var 1))) (upSubst (upSubst γ)) =
        subst (lift (substs m (upSubst γ)) 2 1) (.succ (.var 1)) := fun γ => by
      rw [substs_subst, substs_lift, lift_substs]
      simp only [substs, upSubst]
      congr 1; apply substs_ext; intro i
      cases i with
      | zero => simp [consSubst, liftSubstAt, lift]
      | succ j =>
        simp only [consSubst, liftSubst, liftSubstAt, ge_iff_le, Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte]
        rw [lift_lift (γ j) 1 1 0 0 (by omega) (by omega),
            lift_lift (γ j) 2 1 0 0 (by omega) (by omega),
            lift_lift (γ j) 1 2 0 1 (by omega) (by omega),
            show 1 + 2 = 2 + 1 by omega]
    rw [hstTyL γ1] at hst1 hstEq; rw [hstTyL γ2] at hst2
    have hb1 : HasType env Δ (substs b γ1) (subst (substs m (upSubst γ1)) .zero) := by
      have h := (defEq_reg hClosed ihb.tmEq).1; simpa [substs, substs_subst] using h
    have hb2 : HasType env Δ (substs b γ2) (subst (substs m (upSubst γ2)) .zero) := by
      have h := substs_hasType hClosed (hSub.right_refl hClosed).substConv (envPrefix_hasType hP h2)
      simpa [substs, substs_subst] using h
    have hbEq : DefEq env Δ (subst (substs m (upSubst γ1)) .zero) (substs b γ1) (substs b γ2) := by
      simpa [substs, substs_subst] using ihb.tmEq
    have hRb : RelTmInf env Δ (subst (substs m (upSubst γ1)) .zero) (substs b γ1) (substs b γ2) (eval env ρ b) := by
      simpa [substs, substs_subst] using ihb.relTm
    have hRelL : RelTmInf env Δ (substs (subst m (.natLit n)) γ1)
        (.elimNat (substs m (upSubst γ1)) (substs b γ1) (substs st (upSubst (upSubst γ1))) (.natLit n))
        (.elimNat (substs m (upSubst γ2)) (substs b γ2) (substs st (upSubst (upSubst γ2))) (.natLit n))
        (eval env ρ (.elimNat m b st (.natLit n))) := by
      rw [substs_subst]
      refine fund_elimNat_aux hClosed hSub (s1 := .natLit n) (s2 := .natLit n) hm1 hm2 ihm_up.tmEq hb1 hb2 hbEq hst1 hst2 hstEq
        (eval_sound_hasType hClosed (envPrefix_hasType hP h2) hSub.envSat)
        (fun hρ' => eval_sound_hasType hClosed (envPrefix_hasType hP h3) hρ')
        hRb (.refl (.natLit hwfΔ)) (pD_natLitD n) hsRel (fun {Δ' ρ' γ1' γ2'} hSub' => ?_) (fun hSub' => ?_)
      · have ihm' := fund_hasType_prefix hWT hP hCR h1 hSub'
        have hp' : pTy (eval env ρ' m) = eval env ρ' m := by
          have h := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub'.envSat
          simpa [eval, evalHom, ContHom.const, pD_sort] using h
        exact ⟨hp', .ofSort ihm'.tmEq, (relTmInf_iff_relTyInf_of_pTy hp').mp ihm'.relTm⟩
      · have ihst' := fund_hasType_prefix hWT hP hCR h3 hSub'
        exact ⟨eval_sound_hasType hClosed (envPrefix_hasType hP h3) hSub'.envSat, ihst'.tmEq, ihst'.relTm⟩
    have hL_eq : DefEq env Δ (substs (subst m (.natLit n)) γ1)
        (substs (.elimNat m b st (.natLit n)) γ1) (substs (.elimNat m b st (.natLit n)) γ2) :=
      substs_hasType_conv hClosed hSub.substConv
        (envPrefix_hasType hP (.elimNat h1 h2 h3 (.natLit (n := n) (hasType_ctxWF h2))))
        (subst_hasType hClosed (envPrefix_hasType hP h1) (.natLit (n := n) (hasType_ctxWF (envPrefix_hasType hP h2)))).isType
    have hpT : pTy (eval env ρ (subst m (.natLit n))) = eval env ρ (subst m (.natLit n)) :=
      eval_hasType_pTy hWT (envPrefix_hasType hP (.elimNat h1 h2 h3 (.natLit (n := n) (hasType_ctxWF h2)))) hSub.envSat
    have hpV : pD (eval env ρ (subst m (.natLit n))) (eval env ρ (.elimNat m b st (.natLit n))) =
        eval env ρ (.elimNat m b st (.natLit n)) :=
      eval_sound_hasType hClosed (envPrefix_hasType hP (.elimNat h1 h2 h3 (.natLit (n := n) (hasType_ctxWF h2)))) hSub.envSat
    have hstep_rhs : substs (let k := if n == 1 then .zero else .natLit (n - 1); subst2 st k (.elimNat m b st k)) γ2 =
        (let k := if n == 1 then .zero else .natLit (n - 1)
         subst2 (substs st (upSubst (upSubst γ2))) k (.elimNat (substs m (upSubst γ2)) (substs b γ2) (substs st (upSubst (upSubst γ2))) k)) := by
      dsimp only; rw [substs_subst2]; split <;> rfl
    have hstep : Step env (.elimNat (substs m (upSubst γ2)) (substs b γ2) (substs st (upSubst (upSubst γ2))) (.natLit n))
        (substs (let k := if n == 1 then .zero else .natLit (n - 1); subst2 st k (.elimNat m b st k)) γ2) := by
      rw [hstep_rhs]; exact .iotaNatLitSucc hn
    have heq2 : DefEq env Δ (substs (subst m (.natLit n)) γ1)
        (.elimNat (substs m (upSubst γ2)) (substs b γ2) (substs st (upSubst (upSubst γ2))) (.natLit n))
        (substs (let k := if n == 1 then .zero else .natLit (n - 1); subst2 st k (.elimNat m b st k)) γ2) :=
      .conv (substs_defEq_left hClosed (hSub.right_refl hClosed).substConv (envPrefix_defEq hP (.iotaNatLitSucc hn h1 h2 h3)))
        (.symm htyEq)
    exact ⟨htyEq, hRTy, .trans hL_eq heq2,
      relTmInf_step_right hClosed hpT hpV (relTyInf_left_refl hClosed hpT hRTy) hL_eq hstep heq2 hRelL⟩
  | @DefEq.iotaNatSucc _ _ m b st k lm h1 h2 h3 h4 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ihb := fund_hasType_prefix hWT hP hCR h2 hSub
    have ihk := fund_hasType_prefix hWT hP hCR h4 hSub
    have hNatR : RelTyInf env Δ .nat .nat natD :=
      relTyInf_nat_iff.mpr ⟨⟨.refl _, (HasType.nat hwfΔ).isType⟩, ⟨.refl _, (HasType.nat hwfΔ).isType⟩⟩
    have hsRel : RelTmInf env Δ .nat (.succ (substs k γ1)) (.succ (substs k γ2)) (succD (eval env ρ k)) :=
      relTmInf_succ_iff.mpr ⟨_, _, ⟨Or.inl (.refl _), .refl (.succ (defEq_reg hClosed ihk.tmEq).1)⟩,
        ⟨Or.inl (.refl _), .refl (.succ (defEq_reg hClosed ihk.tmEq).2)⟩, ihk.tmEq, ihk.relTm⟩
    have hps : pD natD (eval env ρ (.succ k)) = eval env ρ (.succ k) :=
      eval_sound_hasType hClosed (envPrefix_hasType hP (.succ h4)) hSub.envSat
    have hSubS : RelSubst env Δ (Γ.push .nat) (consEnv (eval env ρ (.succ k)) ρ)
        (consSubst (.succ (substs k γ1)) γ1) (consSubst (.succ (substs k γ2)) γ2) :=
      .cons hSub pTy_nat (HasType.nat hwfΔ).isType hNatR (.congSucc ihk.tmEq) hps hsRel
    have ihm_s := fund_hasType_prefix hWT hP hCR h1 hSubS
    have hpMs : pTy (eval env (consEnv (eval env ρ (.succ k)) ρ) m) = eval env (consEnv (eval env ρ (.succ k)) ρ) m := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSubS.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have htyEq : DefEqTy env Δ (substs (subst m (.succ k)) γ1) (substs (subst m (.succ k)) γ2) := by
      rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up]; exact .ofSort ihm_s.tmEq
    have hRTy : RelTyInf env Δ (substs (subst m (.succ k)) γ1) (substs (subst m (.succ k)) γ2) (eval env ρ (subst m (.succ k))) := by
      rw [show eval env ρ (subst m (.succ k)) = eval env (consEnv (eval env ρ (.succ k)) ρ) m from eval_subst m (.succ k) (deltaInf env) ρ,
          substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact (relTmInf_iff_relTyInf_of_pTy hpMs).mp ihm_s.relTm
    have hUpN := hSub.up hClosed (A := .nat) pTy_nat (.nat hwfΔ) (HasType.nat hwfΔ).isType hNatR
    have ihm_up := fund_hasType_prefix hWT hP hCR h1 hUpN
    have ⟨hm1, hm2⟩ := defEq_reg hClosed ihm_up.tmEq
    have hpM_up : pTy (eval env (consEnv botD ρ) m) = eval env (consEnv botD ρ) m := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hUpN.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hUpNM := hUpN.up hClosed hpM_up hm1 (.ofSort ihm_up.tmEq) ((relTmInf_iff_relTyInf_of_pTy hpM_up).mp ihm_up.relTm)
    have ihst_up := fund_hasType_prefix hWT hP hCR h3 hUpNM
    have hUpN2 := (hSub.right_refl hClosed).up hClosed (A := .nat) pTy_nat (.nat hwfΔ) (HasType.nat hwfΔ).isType hNatR
    have hUpNM2 := hUpN2.up hClosed hpM_up hm2 (.ofSort (.refl hm2))
      (relTyInf_right_refl hClosed hpM_up ((relTmInf_iff_relTyInf_of_pTy hpM_up).mp ihm_up.relTm))
    have hst1 := (defEq_reg hClosed ihst_up.tmEq).1
    have hst2 := substs_hasType hClosed hUpNM2.substConv (envPrefix_hasType hP h3)
    have hstEq := ihst_up.tmEq
    have hstTyL : ∀ γ, substs (subst (lift m 2 1) (.succ (.var 1))) (upSubst (upSubst γ)) =
        subst (lift (substs m (upSubst γ)) 2 1) (.succ (.var 1)) := fun γ => by
      rw [substs_subst, substs_lift, lift_substs]
      simp only [substs, upSubst]
      congr 1; apply substs_ext; intro i
      cases i with
      | zero => simp [consSubst, liftSubstAt, lift]
      | succ j =>
        simp only [consSubst, liftSubst, liftSubstAt, ge_iff_le, Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte]
        rw [lift_lift (γ j) 1 1 0 0 (by omega) (by omega),
            lift_lift (γ j) 2 1 0 0 (by omega) (by omega),
            lift_lift (γ j) 1 2 0 1 (by omega) (by omega),
            show 1 + 2 = 2 + 1 by omega]
    rw [hstTyL γ1] at hst1 hstEq; rw [hstTyL γ2] at hst2
    have hb1 : HasType env Δ (substs b γ1) (subst (substs m (upSubst γ1)) .zero) := by
      have h := (defEq_reg hClosed ihb.tmEq).1; simpa [substs, substs_subst] using h
    have hb2 : HasType env Δ (substs b γ2) (subst (substs m (upSubst γ2)) .zero) := by
      have h := substs_hasType hClosed (hSub.right_refl hClosed).substConv (envPrefix_hasType hP h2)
      simpa [substs, substs_subst] using h
    have hbEq : DefEq env Δ (subst (substs m (upSubst γ1)) .zero) (substs b γ1) (substs b γ2) := by
      simpa [substs, substs_subst] using ihb.tmEq
    have hRb : RelTmInf env Δ (subst (substs m (upSubst γ1)) .zero) (substs b γ1) (substs b γ2) (eval env ρ b) := by
      simpa [substs, substs_subst] using ihb.relTm
    have hRelL : RelTmInf env Δ (substs (subst m (.succ k)) γ1)
        (.elimNat (substs m (upSubst γ1)) (substs b γ1) (substs st (upSubst (upSubst γ1))) (.succ (substs k γ1)))
        (.elimNat (substs m (upSubst γ2)) (substs b γ2) (substs st (upSubst (upSubst γ2))) (.succ (substs k γ2)))
        (eval env ρ (.elimNat m b st (.succ k))) := by
      rw [substs_subst]
      refine fund_elimNat_aux hClosed hSub (s1 := .succ k) (s2 := .succ k) hm1 hm2 ihm_up.tmEq hb1 hb2 hbEq hst1 hst2 hstEq
        (eval_sound_hasType hClosed (envPrefix_hasType hP h2) hSub.envSat)
        (fun hρ' => eval_sound_hasType hClosed (envPrefix_hasType hP h3) hρ')
        hRb (.congSucc ihk.tmEq) hps hsRel (fun {Δ' ρ' γ1' γ2'} hSub' => ?_) (fun hSub' => ?_)
      · have ihm' := fund_hasType_prefix hWT hP hCR h1 hSub'
        have hp' : pTy (eval env ρ' m) = eval env ρ' m := by
          have h := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub'.envSat
          simpa [eval, evalHom, ContHom.const, pD_sort] using h
        exact ⟨hp', .ofSort ihm'.tmEq, (relTmInf_iff_relTyInf_of_pTy hp').mp ihm'.relTm⟩
      · have ihst' := fund_hasType_prefix hWT hP hCR h3 hSub'
        exact ⟨eval_sound_hasType hClosed (envPrefix_hasType hP h3) hSub'.envSat, ihst'.tmEq, ihst'.relTm⟩
    have hL_eq := substs_hasType_conv hClosed hSub.substConv
      (envPrefix_hasType hP (.elimNat h1 h2 h3 (.succ h4)))
      (subst_hasType hClosed (envPrefix_hasType hP h1) (envPrefix_hasType hP (.succ h4))).isType
    have hpT := eval_hasType_pTy hWT (envPrefix_hasType hP (.elimNat h1 h2 h3 (.succ h4))) hSub.envSat
    have hpV := eval_sound_hasType hClosed (envPrefix_hasType hP (.elimNat h1 h2 h3 (.succ h4))) hSub.envSat
    have hstep_rhs : substs (subst2 st k (.elimNat m b st k)) γ2 =
        subst2 (substs st (upSubst (upSubst γ2))) (substs k γ2)
          (.elimNat (substs m (upSubst γ2)) (substs b γ2) (substs st (upSubst (upSubst γ2))) (substs k γ2)) := by
      rw [substs_subst2]; rfl
    have hstep : Step env (.elimNat (substs m (upSubst γ2)) (substs b γ2) (substs st (upSubst (upSubst γ2))) (.succ (substs k γ2)))
        (substs (subst2 st k (.elimNat m b st k)) γ2) := by
      rw [hstep_rhs]; exact .iotaNatSucc
    have heq2 : DefEq env Δ (substs (subst m (.succ k)) γ1)
        (.elimNat (substs m (upSubst γ2)) (substs b γ2) (substs st (upSubst (upSubst γ2))) (.succ (substs k γ2)))
        (substs (subst2 st k (.elimNat m b st k)) γ2) :=
      .conv (substs_defEq_left hClosed (hSub.right_refl hClosed).substConv (envPrefix_defEq hP (.iotaNatSucc h1 h2 h3 h4)))
        (.symm htyEq)
    exact ⟨htyEq, hRTy, .trans hL_eq heq2,
      relTmInf_step_right hClosed hpT hpV (relTyInf_left_refl hClosed hpT hRTy) hL_eq hstep heq2 hRelL⟩
  | @DefEq.iotaCaseInl _ _ m cl cr lTy rTy a l1 l2 lm h1 h2 h3 h4 h5 h6 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih3 := fund_hasType_prefix hWT hP hCR h3 hSub
    have hpL : pTy (eval env ρ lTy) = eval env ρ lTy := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hpa := eval_sound_hasType hClosed (envPrefix_hasType hP h3) hSub.envSat
    have hSubC : RelSubst env Δ (Γ.push lTy) (consEnv (eval env ρ a) ρ)
        (consSubst (substs a γ1) γ1) (consSubst (substs a γ2) γ2) :=
      .cons hSub hpL (.ofSort ih1.tmEq) ((relTmInf_iff_relTyInf_of_pTy hpL).mp ih1.relTm) ih3.tmEq hpa ih3.relTm
    have ih5 := fund_hasType_prefix hWT hP hCR h5 hSubC
    have hpClTy := eval_hasType_pTy hWT (envPrefix_hasType hP h5) hSubC.envSat
    have hpCl := eval_sound_hasType hClosed (envPrefix_hasType hP h5) hSubC.envSat
    have hTyNorm : ∀ γ, substs (subst (lift m 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) (consSubst (substs a γ) γ) =
        substs (subst m (.inl lTy rTy a)) γ := fun γ => by
      rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up, substs_lift]
      apply substs_ext; intro i
      cases i with
      | zero => simp [substs, substs_lift1_cons, consSubst]
      | succ j => simp [consSubst]
    have hEvT : eval env (consEnv (eval env ρ a) ρ) (subst (lift m 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) =
        eval env ρ (subst m (.inl lTy rTy a)) := by
      unfold eval; rw [eval_subst, eval_subst]
      have hlift1 : ∀ (v1 v2 : D), (evalHom (lift m 1 1)).fn (deltaInf env, consEnv v1 (consEnv v2 ρ)) =
          (evalHom m).fn (deltaInf env, consEnv v1 ρ) := fun v1 v2 => by
        rw [eval_lift]; congr 2; funext i; cases i <;> rfl
      rw [hlift1]; rfl
    have hEv : eval env ρ (.case m cl cr (.inl lTy rTy a)) = eval env (consEnv (eval env ρ a) ρ) cl := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP (.iotaCaseInl h1 h2 h3 h4 h5 h6)) hSub.envSat).2.2
      rw [h]; exact eval_subst cl a (deltaInf env) ρ
    have hiota1 := substs_defEq_left hClosed hSub.substConv (envPrefix_defEq hP (.iotaCaseInl h1 h2 h3 h4 h5 h6))
    have htyEq := ih5.tyEq; rw [hTyNorm γ1, hTyNorm γ2] at htyEq
    have hRTy := ih5.relTy; rw [hTyNorm γ1, hTyNorm γ2, hEvT] at hRTy
    have htm5 := ih5.tmEq; rw [hTyNorm γ1, ← subst_substs_up, ← subst_substs_up, ← substs_subst, ← substs_subst] at htm5
    have hrel5 := ih5.relTm; rw [hTyNorm γ1, ← subst_substs_up, ← subst_substs_up, ← substs_subst, ← substs_subst] at hrel5
    have hpM_inl : pTy (eval env ρ (subst m (.inl lTy rTy a))) = eval env ρ (subst m (.inl lTy rTy a)) := by
      rw [← hEvT]; exact hpClTy
    have hpCl' : pD (eval env ρ (subst m (.inl lTy rTy a))) (eval env (consEnv (eval env ρ a) ρ) cl) =
        eval env (consEnv (eval env ρ a) ρ) cl := by
      rw [← hEvT]; exact hpCl
    have hstep : Step env (substs (.case m cl cr (.inl lTy rTy a)) γ1) (substs (subst cl a) γ1) := by
      rw [substs_subst]; exact .iotaCaseInl
    refine ⟨htyEq, hRTy, .trans hiota1 htm5, ?_⟩
    rw [hEv]
    exact relTmInf_reduces_left hClosed hpCl' (relTyInf_left_refl hClosed hpM_inl hRTy)
      (.single hstep) hiota1 htm5 hrel5
  | @DefEq.iotaCaseInr _ _ m cl cr lTy rTy b l1 l2 lm h1 h2 h3 h4 h5 h6 => by
    have hClosed := hWT.envClosed
    have ih2 := fund_hasType_prefix hWT hP hCR h2 hSub
    have ih3 := fund_hasType_prefix hWT hP hCR h3 hSub
    have hpR : pTy (eval env ρ rTy) = eval env ρ rTy := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP h2) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hpb := eval_sound_hasType hClosed (envPrefix_hasType hP h3) hSub.envSat
    have hSubC : RelSubst env Δ (Γ.push rTy) (consEnv (eval env ρ b) ρ)
        (consSubst (substs b γ1) γ1) (consSubst (substs b γ2) γ2) :=
      .cons hSub hpR (.ofSort ih2.tmEq) ((relTmInf_iff_relTyInf_of_pTy hpR).mp ih2.relTm) ih3.tmEq hpb ih3.relTm
    have ih6 := fund_hasType_prefix hWT hP hCR h6 hSubC
    have hpCrTy := eval_hasType_pTy hWT (envPrefix_hasType hP h6) hSubC.envSat
    have hpCr := eval_sound_hasType hClosed (envPrefix_hasType hP h6) hSubC.envSat
    have hTyNorm : ∀ γ, substs (subst (lift m 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) (consSubst (substs b γ) γ) =
        substs (subst m (.inr lTy rTy b)) γ := fun γ => by
      rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up, substs_lift]
      apply substs_ext; intro i
      cases i with
      | zero => simp [substs, substs_lift1_cons, consSubst]
      | succ j => simp [consSubst]
    have hEvT : eval env (consEnv (eval env ρ b) ρ) (subst (lift m 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) =
        eval env ρ (subst m (.inr lTy rTy b)) := by
      unfold eval; rw [eval_subst, eval_subst]
      have hlift1 : ∀ (v1 v2 : D), (evalHom (lift m 1 1)).fn (deltaInf env, consEnv v1 (consEnv v2 ρ)) =
          (evalHom m).fn (deltaInf env, consEnv v1 ρ) := fun v1 v2 => by
        rw [eval_lift]; congr 2; funext i; cases i <;> rfl
      rw [hlift1]; rfl
    have hEv : eval env ρ (.case m cl cr (.inr lTy rTy b)) = eval env (consEnv (eval env ρ b) ρ) cr := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP (.iotaCaseInr h1 h2 h3 h4 h5 h6)) hSub.envSat).2.2
      rw [h]; exact eval_subst cr b (deltaInf env) ρ
    have hiota1 := substs_defEq_left hClosed hSub.substConv (envPrefix_defEq hP (.iotaCaseInr h1 h2 h3 h4 h5 h6))
    have htyEq := ih6.tyEq; rw [hTyNorm γ1, hTyNorm γ2] at htyEq
    have hRTy := ih6.relTy; rw [hTyNorm γ1, hTyNorm γ2, hEvT] at hRTy
    have htm6 := ih6.tmEq; rw [hTyNorm γ1, ← subst_substs_up, ← subst_substs_up, ← substs_subst, ← substs_subst] at htm6
    have hrel6 := ih6.relTm; rw [hTyNorm γ1, ← subst_substs_up, ← subst_substs_up, ← substs_subst, ← substs_subst] at hrel6
    have hpM_inr : pTy (eval env ρ (subst m (.inr lTy rTy b))) = eval env ρ (subst m (.inr lTy rTy b)) := by
      rw [← hEvT]; exact hpCrTy
    have hpCr' : pD (eval env ρ (subst m (.inr lTy rTy b))) (eval env (consEnv (eval env ρ b) ρ) cr) =
        eval env (consEnv (eval env ρ b) ρ) cr := by
      rw [← hEvT]; exact hpCr
    have hstep : Step env (substs (.case m cl cr (.inr lTy rTy b)) γ1) (substs (subst cr b) γ1) := by
      rw [substs_subst]; exact .iotaCaseInr
    refine ⟨htyEq, hRTy, .trans hiota1 htm6, ?_⟩
    rw [hEv]
    exact relTmInf_reduces_left hClosed hpCr' (relTyInf_left_refl hClosed hpM_inr hRTy)
      (.single hstep) hiota1 htm6 hrel6
  | @DefEq.iotaJ _ _ m b aTy a l lm h1 h2 h3 h4 => by
    have hClosed := hWT.envClosed
    have ih4 := fund_hasType_prefix hWT hP hCR h4 hSub
    have hpB := eval_hasType_pTy hWT (envPrefix_hasType hP h4) hSub.envSat
    have hpb := eval_sound_hasType hClosed (envPrefix_hasType hP h4) hSub.envSat
    have hiota1 := substs_defEq_left hClosed hSub.substConv (envPrefix_defEq hP (.iotaJ h1 h2 h3 h4))
    have hEv : eval env ρ (.j m b (.refl aTy a)) = eval env ρ b :=
      (eval_sound_defEq hClosed (envPrefix_defEq hP (.iotaJ h1 h2 h3 h4)) hSub.envSat).2.2
    refine ⟨ih4.tyEq, ih4.relTy, .trans hiota1 ih4.tmEq, ?_⟩
    rw [hEv]
    exact relTmInf_reduces_left hClosed hpb (relTyInf_left_refl hClosed hpB ih4.relTy)
      (.single .iotaJ) hiota1 ih4.tmEq ih4.relTm
  | @DefEq.iotaUnsquashEmpty _ _ a l h1 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have htm := substs_defEq hClosed hSub.substConv (envPrefix_defEq hP (.iotaUnsquashEmpty h1))
      (HasType.empty (hasType_ctxWF (envPrefix_hasType hP h1))).isType
    exact ⟨(HasType.empty hwfΔ).isType,
      relTyInf_empty_iff.mpr ⟨⟨.refl _, (HasType.empty hwfΔ).isType⟩, ⟨.refl _, (HasType.empty hwfΔ).isType⟩⟩,
      htm, relTmInf_bot _ _ _ _ _⟩
  | @DefEq.iotaW _ _ m st shape pos a f l1 l2 lm h1 h2 h3 h4 h5 h6 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih3 := fund_hasType_prefix hWT hP hCR h3 hSub
    have ih4 := fund_hasType_prefix hWT hP hCR h4 hSub
    have hpSh : pTy (eval env ρ shape) = eval env ρ shape := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hRSh := (relTmInf_iff_relTyInf_of_pTy hpSh).mp ih1.relTm
    have ⟨hSh1, hSh2⟩ := defEq_reg hClosed ih1.tmEq
    have hUpSh := hSub.up hClosed hpSh hSh1 (.ofSort ih1.tmEq) hRSh
    have ih2_up := fund_hasType_prefix hWT hP hCR h2 hUpSh
    have ⟨hPos1, _⟩ := defEq_reg hClosed ih2_up.tmEq
    have hPos2 : HasType env (Δ.push (substs shape γ2)) (substs pos (upSubst γ2)) (.sort l2) :=
      ctxConv_hasType_push hClosed ih1.tmEq (defEq_reg hClosed ih2_up.tmEq).2
    have hWEq : DefEq env Δ (.sort (max l1 l2)) (.w (substs shape γ1) (substs pos (upSubst γ1)))
        (.w (substs shape γ2) (substs pos (upSubst γ2))) :=
      .congW ih1.tmEq ih2_up.tmEq hPos2
    have hRW : RelTyInf env Δ (.w (substs shape γ1) (substs pos (upSubst γ1)))
        (.w (substs shape γ2) (substs pos (upSubst γ2))) (eval env ρ (.w shape pos)) := by
      refine fund_w_aux hClosed hSub hpSh (.ofSort ih1.tmEq) hRSh ih1.tmEq hRSh ih2_up.tmEq hPos2 fun {Δ' ρ' γ1' γ2'} hSub' => ?_
      have ih2' := fund_hasType_prefix hWT hP hCR h2 hSub'
      have hp' : pTy (eval env ρ' pos) = eval env ρ' pos := by
        have h := eval_sound_hasType hClosed (envPrefix_hasType hP h2) hSub'.envSat
        simpa [eval, evalHom, ContHom.const, pD_sort] using h
      exact (relTmInf_iff_relTyInf_of_pTy hp').mp ih2'.relTm
    have hSupEq := substs_hasType_conv hClosed hSub.substConv (envPrefix_hasType hP (.sup h1 h2 h3 h4))
      (HasType.w (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)).isType
    have ⟨hSup1, hSup2⟩ := defEq_reg hClosed hSupEq
    have hfEq' : DefEq env Δ (.pi (subst (substs pos (upSubst γ1)) (substs a γ1))
        (lift (.w (substs shape γ1) (substs pos (upSubst γ1))) 1 0)) (substs f γ1) (substs f γ2) := by
      simpa [substs, substs_subst, substs_lift1_up] using ih4.tmEq
    have hRf' : RelTmInf env Δ (.pi (subst (substs pos (upSubst γ1)) (substs a γ1))
        (lift (.w (substs shape γ1) (substs pos (upSubst γ1))) 1 0)) (substs f γ1) (substs f γ2) (eval env ρ f) := by
      simpa [substs, substs_subst, substs_lift1_up] using ih4.relTm
    have hRSup : RelTmInf env Δ (.w (substs shape γ1) (substs pos (upSubst γ1)))
        (.sup (substs shape γ1) (substs pos (upSubst γ1)) (substs a γ1) (substs f γ1))
        (.sup (substs shape γ2) (substs pos (upSubst γ2)) (substs a γ2) (substs f γ2))
        (eval env ρ (.sup shape pos a f)) :=
      fund_sup_aux hClosed ih2_up.tmEq ih3.tmEq hfEq' hSup1 hSup2 ih3.relTm hRf'
    have hpW : pTy (eval env ρ (.w shape pos)) = eval env ρ (.w shape pos) := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP (.w h1 h2)) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hps := eval_sound_hasType hClosed (envPrefix_hasType hP (.sup h1 h2 h3 h4)) hSub.envSat
    have hSubS : RelSubst env Δ (Γ.push (.w shape pos)) (consEnv (eval env ρ (.sup shape pos a f)) ρ)
        (consSubst (substs (.sup shape pos a f) γ1) γ1) (consSubst (substs (.sup shape pos a f) γ2) γ2) :=
      .cons hSub hpW (.ofSort hWEq) hRW hSupEq hps hRSup
    have ihm_s := fund_hasType_prefix hWT hP hCR h5 hSubS
    have hpMs : pTy (eval env (consEnv (eval env ρ (.sup shape pos a f)) ρ) m) = eval env (consEnv (eval env ρ (.sup shape pos a f)) ρ) m := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP h5) hSubS.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have htyEq : DefEqTy env Δ (substs (subst m (.sup shape pos a f)) γ1) (substs (subst m (.sup shape pos a f)) γ2) := by
      rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up]; exact .ofSort ihm_s.tmEq
    have hRTy : RelTyInf env Δ (substs (subst m (.sup shape pos a f)) γ1) (substs (subst m (.sup shape pos a f)) γ2)
        (eval env ρ (subst m (.sup shape pos a f))) := by
      rw [show eval env ρ (subst m (.sup shape pos a f)) = eval env (consEnv (eval env ρ (.sup shape pos a f)) ρ) m from
            eval_subst m (.sup shape pos a f) (deltaInf env) ρ,
          substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact (relTmInf_iff_relTyInf_of_pTy hpMs).mp ihm_s.relTm
    have hUpW := hSub.up hClosed hpW (.w hSh1 hPos1) (.ofSort hWEq) hRW
    have ihm_up := fund_hasType_prefix hWT hP hCR h5 hUpW
    have hm1 := (defEq_reg hClosed ihm_up.tmEq).1
    have hm2 : HasType env (Δ.push (.w (substs shape γ2) (substs pos (upSubst γ2)))) (substs m (upSubst γ2)) (.sort lm) :=
      ctxConv_hasType_push hClosed hWEq (defEq_reg hClosed ihm_up.tmEq).2
    have ⟨hwf2, ⟨_, hT3⟩⟩ := ctxWF_push_inv (hasType_ctxWF (envPrefix_hasType hP h6))
    have ⟨hwf1, ⟨_, hT2⟩⟩ := ctxWF_push_inv hwf2
    have ⟨_, ⟨_, hT1⟩⟩ := ctxWF_push_inv hwf1
    have hUpSt := ((hSub.substConv.up hClosed hT1).up hClosed hT2).up hClosed hT3
    have hUpSt2 := (((hSub.right_refl hClosed).substConv.up hClosed hT1).up hClosed hT2).up hClosed hT3
    have hstIsTy := isType_elimW_st_ty hClosed (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)
      (envPrefix_hasType hP h5) (hasType_ctxWF (envPrefix_hasType hP h6))
    have hstEq_raw := substs_hasType_conv hClosed hUpSt (envPrefix_hasType hP h6) hstIsTy
    have hst2_raw := substs_hasType hClosed hUpSt2 (envPrefix_hasType hP h6)
    rw [substs_elimW_ctx2, substs_elimW_ctx3, substs_elimW_st_ty] at hstEq_raw
    rw [substs_elimW_ctx2, substs_elimW_ctx3, substs_elimW_st_ty] at hst2_raw
    have hRelL : RelTmInf env Δ (substs (subst m (.sup shape pos a f)) γ1)
        (.elimW (substs m (upSubst γ1)) (substs st (upSubst (upSubst (upSubst γ1)))) (substs (.sup shape pos a f) γ1))
        (.elimW (substs m (upSubst γ2)) (substs st (upSubst (upSubst (upSubst γ2)))) (substs (.sup shape pos a f) γ2))
        (eval env ρ (.elimW m st (.sup shape pos a f))) := by
      rw [substs_subst]
      refine fund_elimW_aux hClosed hSub hSh1 hSh2 ih1.tmEq hPos1 hPos2 ih2_up.tmEq hpSh hpW hRSh hRW
        hm1 hm2 ihm_up.tmEq ihm_up.tmEq hm2
        (fun hρ' => by
          have h := eval_sound_hasType hClosed (envPrefix_hasType hP h5) hρ'
          simpa [eval, evalHom, ContHom.const, pD_sort] using h)
        (defEq_reg hClosed hstEq_raw).1 hst2_raw hstEq_raw
        (fun hρ' => eval_sound_hasType hClosed (envPrefix_hasType hP h6) hρ')
        hSupEq hps hRSup (fun {Δ' ρ' γ1' γ2'} hSub' => ?_) (fun hSub' => ?_)
      · have ihm' := fund_hasType_prefix hWT hP hCR h5 hSub'
        have hp' : pTy (eval env ρ' m) = eval env ρ' m := by
          have h := eval_sound_hasType hClosed (envPrefix_hasType hP h5) hSub'.envSat
          simpa [eval, evalHom, ContHom.const, pD_sort] using h
        exact ⟨hp', .ofSort ihm'.tmEq, (relTmInf_iff_relTyInf_of_pTy hp').mp ihm'.relTm⟩
      · have ihst' := fund_hasType_prefix hWT hP hCR h6 hSub'
        exact ⟨eval_sound_hasType hClosed (envPrefix_hasType hP h6) hSub'.envSat, ihst'.tmEq, ihst'.relTm⟩
    have hL_eq := substs_hasType_conv hClosed hSub.substConv
      (envPrefix_hasType hP (.elimW (.sup h1 h2 h3 h4) h5 h6))
      (subst_hasType hClosed (envPrefix_hasType hP h5) (envPrefix_hasType hP (.sup h1 h2 h3 h4))).isType
    have hpT := eval_hasType_pTy hWT (envPrefix_hasType hP (.elimW (.sup h1 h2 h3 h4) h5 h6)) hSub.envSat
    have hpV := eval_sound_hasType hClosed (envPrefix_hasType hP (.elimW (.sup h1 h2 h3 h4) h5 h6)) hSub.envSat
    have hstep : Step env (.elimW (substs m (upSubst γ2)) (substs st (upSubst (upSubst (upSubst γ2))))
          (.sup (substs shape γ2) (substs pos (upSubst γ2)) (substs a γ2) (substs f γ2)))
        (substs (let dom := subst pos a; let ih := .lam dom (.elimW (lift m 1 1) (lift st 1 3) (.app (lift f 1 0) (.var 0))); subst3 st a f ih) γ2) := by
      rw [substs_iotaW_rhs]; exact .iotaW
    have heq2 := DefEq.conv (substs_defEq_left hClosed (hSub.right_refl hClosed).substConv
        (envPrefix_defEq hP (.iotaW h1 h2 h3 h4 h5 h6))) (.symm htyEq)
    exact ⟨htyEq, hRTy, .trans hL_eq heq2,
      relTmInf_step_right hClosed hpT hpV (relTyInf_left_refl hClosed hpT hRTy) hL_eq hstep heq2 hRelL⟩
  | @DefEq.iotaWf _ _ l m st shape arity a cs lm hl h1 h2 h3 h4 h5 h6 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih3 := fund_hasType_prefix hWT hP hCR h3 hSub
    have ih4 := fund_hasType_prefix hWT hP hCR h4 hSub
    have hpSh : pTy (eval env ρ shape) = eval env ρ shape := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hRSh := (relTmInf_iff_relTyInf_of_pTy hpSh).mp ih1.relTm
    have hUpSh := hSub.up hClosed hpSh (defEq_reg hClosed ih1.tmEq).1 (.ofSort ih1.tmEq) hRSh
    have ih2_up := fund_hasType_prefix hWT hP hCR h2 hUpSh
    have hAr2 : HasType env (Δ.push (substs shape γ2)) (substs arity (upSubst γ2)) .nat :=
      ctxConv_hasType_push hClosed ih1.tmEq (defEq_reg hClosed ih2_up.tmEq).2
    have hWfEq : DefEq env Δ (.sort l) (.wf l (substs shape γ1) (substs arity (upSubst γ1)))
        (.wf l (substs shape γ2) (substs arity (upSubst γ2))) :=
      .congWf hl ih1.tmEq ih2_up.tmEq hAr2
    have hRWf := fund_wf_aux hClosed hSub hl hpSh (.ofSort ih1.tmEq) hRSh ih1.tmEq hRSh ih2_up.tmEq hAr2
      (fun hSub' => (fund_hasType_prefix hWT hP hCR h2 hSub').relTm)
    have hSupfEq := substs_hasType_conv hClosed hSub.substConv (envPrefix_hasType hP (.supf hl h1 h2 h3 h4))
      (HasType.wf hl (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)).isType
    have ⟨hSupf1, hSupf2⟩ := defEq_reg hClosed hSupfEq
    have hpa := eval_sound_hasType hClosed (envPrefix_hasType hP h3) hSub.envSat
    have hSubA : RelSubst env Δ (Γ.push shape) (consEnv (eval env ρ a) ρ)
        (consSubst (substs a γ1) γ1) (consSubst (substs a γ2) γ2) :=
      .cons hSub hpSh (.ofSort ih1.tmEq) hRSh ih3.tmEq hpa ih3.relTm
    have ih2_a := fund_hasType_prefix hWT hP hCR h2 hSubA
    have hpcs : pD (vecD l (eval env ρ (.wf l shape arity)) (eval env ρ (subst arity a))) (eval env ρ cs) = eval env ρ cs := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP h4) hSub.envSat
      have hv : eval env ρ (mkVec l (.wf l shape arity) (subst arity a)) =
          vecD l (eval env ρ (.wf l shape arity)) (eval env ρ (subst arity a)) :=
        eval_mkVec l (.wf l shape arity) (subst arity a) (deltaInf env) ρ
      rwa [hv] at h
    have hle_len : Dom.le (vecLenD (eval env ρ cs)) (eval env (consEnv (eval env ρ a) ρ) arity) := by
      have hsubAr : eval env ρ (subst arity a) = eval env (consEnv (eval env ρ a) ρ) arity :=
        eval_subst arity a (deltaInf env) ρ
      rw [← hpcs, ← hsubAr]
      exact vecLenD_pD_vecD_le l _ _ _
    have hNatR : RelTyInf env Δ .nat .nat natD :=
      relTyInf_nat_iff.mpr ⟨⟨.refl _, (HasType.nat hwfΔ).isType⟩, ⟨.refl _, (HasType.nat hwfΔ).isType⟩⟩
    have hRn1 : RelTmInf env Δ .nat (subst (substs arity (upSubst γ1)) (substs a γ1))
        (subst (substs arity (upSubst γ1)) (substs a γ1)) (vecLenD (eval env ρ cs)) := by
      have hpAr : pD natD (eval env (consEnv (eval env ρ a) ρ) arity) = eval env (consEnv (eval env ρ a) ρ) arity :=
        eval_sound_hasType hClosed (envPrefix_hasType hP h2) hSubA.envSat
      have h11 := relTmInf_left_refl hClosed pTy_nat hpAr hNatR ih2_a.tmEq ih2_a.relTm
      rw [subst_substs_up]; exact relTmInf_mono hle_len h11
    have hRn2 : RelTmInf env Δ .nat (subst (substs arity (upSubst γ2)) (substs a γ2))
        (subst (substs arity (upSubst γ1)) (substs a γ2)) (vecLenD (eval env ρ cs)) := by
      have hSubA2 : RelSubst env Δ (Γ.push shape) (consEnv (eval env ρ a) ρ)
          (consSubst (substs a γ2) γ2) (consSubst (substs a γ2) γ1) :=
        .cons (hSub.symm hClosed) hpSh (.symm (.ofSort ih1.tmEq)) (relTyInf_symm hClosed hpSh hRSh)
          (.refl (.conv (defEq_reg hClosed ih3.tmEq).2 (.ofSort ih1.tmEq))) hpa
          (relTmInf_conv_symm hClosed hpSh hpa hRSh (.refl (defEq_reg hClosed ih3.tmEq).2)
            (relTmInf_right_refl hClosed hpSh hpa (relTyInf_left_refl hClosed hpSh hRSh) ih3.tmEq ih3.relTm))
      have ih2_a2 := fund_hasType_prefix hWT hP hCR h2 hSubA2
      rw [subst_substs_up, subst_substs_up]; exact relTmInf_mono hle_len ih2_a2.relTm
    have hcsEq' : DefEq env Δ (mkVec l (.wf l (substs shape γ1) (substs arity (upSubst γ1)))
        (subst (substs arity (upSubst γ1)) (substs a γ1))) (substs cs γ1) (substs cs γ2) := by
      simpa [substs, substs_mkVec, substs_subst] using ih4.tmEq
    have hRcs' : RelTmInf env Δ (mkVec l (.wf l (substs shape γ1) (substs arity (upSubst γ1)))
        (subst (substs arity (upSubst γ1)) (substs a γ1))) (substs cs γ1) (substs cs γ2) (eval env ρ cs) := by
      simpa [substs, substs_mkVec, substs_subst] using ih4.relTm
    have hRSupf : RelTmInf env Δ (.wf l (substs shape γ1) (substs arity (upSubst γ1)))
        (.supf l (substs shape γ1) (substs arity (upSubst γ1)) (substs a γ1) (substs cs γ1))
        (.supf l (substs shape γ2) (substs arity (upSubst γ2)) (substs a γ2) (substs cs γ2))
        (eval env ρ (.supf l shape arity a cs)) :=
      fund_supf_aux hClosed ih1.tmEq ih2_up.tmEq ih3.tmEq hcsEq' hSupf1 hSupf2 hRn1 hRn2 ih3.relTm hRcs'
    have hpWf : pTy (eval env ρ (.wf l shape arity)) = eval env ρ (.wf l shape arity) := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP (.wf hl h1 h2)) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hps := eval_sound_hasType hClosed (envPrefix_hasType hP (.supf hl h1 h2 h3 h4)) hSub.envSat
    have hSubS : RelSubst env Δ (Γ.push (.wf l shape arity)) (consEnv (eval env ρ (.supf l shape arity a cs)) ρ)
        (consSubst (substs (.supf l shape arity a cs) γ1) γ1) (consSubst (substs (.supf l shape arity a cs) γ2) γ2) :=
      .cons hSub hpWf (.ofSort hWfEq) hRWf hSupfEq hps hRSupf
    have ihm_s := fund_hasType_prefix hWT hP hCR h5 hSubS
    have hpMs : pTy (eval env (consEnv (eval env ρ (.supf l shape arity a cs)) ρ) m) =
        eval env (consEnv (eval env ρ (.supf l shape arity a cs)) ρ) m := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP h5) hSubS.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have htyEq : DefEqTy env Δ (substs (subst m (.supf l shape arity a cs)) γ1) (substs (subst m (.supf l shape arity a cs)) γ2) := by
      rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up]; exact .ofSort ihm_s.tmEq
    have hRTy : RelTyInf env Δ (substs (subst m (.supf l shape arity a cs)) γ1) (substs (subst m (.supf l shape arity a cs)) γ2)
        (eval env ρ (subst m (.supf l shape arity a cs))) := by
      rw [show eval env ρ (subst m (.supf l shape arity a cs)) = eval env (consEnv (eval env ρ (.supf l shape arity a cs)) ρ) m from
            eval_subst m (.supf l shape arity a cs) (deltaInf env) ρ,
          substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact (relTmInf_iff_relTyInf_of_pTy hpMs).mp ihm_s.relTm
    have hUpWf := hSub.up hClosed hpWf (.wf hl (defEq_reg hClosed ih1.tmEq).1 (defEq_reg hClosed ih2_up.tmEq).1) (.ofSort hWfEq) hRWf
    have ihm_up := fund_hasType_prefix hWT hP hCR h5 hUpWf
    have hm2 : HasType env (Δ.push (.wf l (substs shape γ2) (substs arity (upSubst γ2)))) (substs m (upSubst γ2)) (.sort lm) :=
      ctxConv_hasType_push hClosed hWfEq (defEq_reg hClosed ihm_up.tmEq).2
    have ⟨hwf2, ⟨_, hT3⟩⟩ := ctxWF_push_inv (hasType_ctxWF (envPrefix_hasType hP h6))
    have ⟨hwf1, ⟨_, hT2⟩⟩ := ctxWF_push_inv hwf2
    have ⟨_, ⟨_, hT1⟩⟩ := ctxWF_push_inv hwf1
    have hUpSt := ((hSub.substConv.up hClosed hT1).up hClosed hT2).up hClosed hT3
    have hUpSt2 := (((hSub.right_refl hClosed).substConv.up hClosed hT1).up hClosed hT2).up hClosed hT3
    have hstIsTy := isType_elimWf_st_ty hClosed hl (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)
      (envPrefix_hasType hP h5) (hasType_ctxWF (envPrefix_hasType hP h6))
    have hstEq_raw := substs_hasType_conv hClosed hUpSt (envPrefix_hasType hP h6) hstIsTy
    have hst2_raw := substs_hasType hClosed hUpSt2 (envPrefix_hasType hP h6)
    rw [substs_elimWf_ctx2, substs_elimWf_ctx3, substs_elimWf_st_ty] at hstEq_raw
    rw [substs_elimWf_ctx2, substs_elimWf_ctx3, substs_elimWf_st_ty] at hst2_raw
    have hRelL : RelTmInf env Δ (substs (subst m (.supf l shape arity a cs)) γ1)
        (.elimWf (substs m (upSubst γ1)) (substs st (upSubst (upSubst (upSubst γ1)))) (substs (.supf l shape arity a cs) γ1))
        (.elimWf (substs m (upSubst γ2)) (substs st (upSubst (upSubst (upSubst γ2)))) (substs (.supf l shape arity a cs) γ2))
        (eval env ρ (.elimWf m st (.supf l shape arity a cs))) := by
      rw [substs_subst]
      refine fund_elimWf_aux hClosed hSub hl hpWf hpSh
        (fun hρ' => eval_sound_hasType hClosed (envPrefix_hasType hP h2) hρ')
        (fun hρ' => by
          have h := eval_sound_hasType hClosed (envPrefix_hasType hP h5) hρ'
          simpa [eval, evalHom, ContHom.const, pD_sort] using h)
        (fun hρ' => eval_sound_hasType hClosed (envPrefix_hasType hP h6) hρ')
        hps ih1.tmEq ih2_up.tmEq hAr2 ihm_up.tmEq hm2 ihm_up.tmEq hm2 hstEq_raw hst2_raw hSupfEq
        hRSh hRWf (fun {Δ' ρ' γ1' γ2'} hSub' => ?_) (fun hSub' => ?_) hRSupf
      · have ihm' := fund_hasType_prefix hWT hP hCR h5 hSub'
        have hp' : pTy (eval env ρ' m) = eval env ρ' m := by
          have h := eval_sound_hasType hClosed (envPrefix_hasType hP h5) hSub'.envSat
          simpa [eval, evalHom, ContHom.const, pD_sort] using h
        exact ⟨hp', .ofSort ihm'.tmEq, (relTmInf_iff_relTyInf_of_pTy hp').mp ihm'.relTm⟩
      · have ihst' := fund_hasType_prefix hWT hP hCR h6 hSub'
        exact ⟨eval_sound_hasType hClosed (envPrefix_hasType hP h6) hSub'.envSat, ihst'.tmEq, ihst'.relTm⟩
    have hL_eq := substs_hasType_conv hClosed hSub.substConv
      (envPrefix_hasType hP (.elimWf (.supf hl h1 h2 h3 h4) h5 h6))
      (subst_hasType hClosed (envPrefix_hasType hP h5) (envPrefix_hasType hP (.supf hl h1 h2 h3 h4))).isType
    have hpT := eval_hasType_pTy hWT (envPrefix_hasType hP (.elimWf (.supf hl h1 h2 h3 h4) h5 h6)) hSub.envSat
    have hpV := eval_sound_hasType hClosed (envPrefix_hasType hP (.elimWf (.supf hl h1 h2 h3 h4) h5 h6)) hSub.envSat
    have hstep : Step env (.elimWf (substs m (upSubst γ2)) (substs st (upSubst (upSubst (upSubst γ2))))
          (.supf l (substs shape γ2) (substs arity (upSubst γ2)) (substs a γ2) (substs cs γ2)))
        (substs (let wfTy := .wf l shape arity; let nA := subst arity a
                 let child := mkNth l (lift wfTy 1 0) (lift nA 1 0) (lift cs 1 0) (.var 0)
                 let ih := .lam (mkFin nA) (.elimWf (lift m 1 1) (lift st 1 3) child)
                 subst3 st a cs ih) γ2) := by
      rw [substs_iotaWf_rhs]; exact .iotaWf
    have heq2 := DefEq.conv (substs_defEq_left hClosed (hSub.right_refl hClosed).substConv
        (envPrefix_defEq hP (.iotaWf hl h1 h2 h3 h4 h5 h6))) (.symm htyEq)
    exact ⟨htyEq, hRTy, .trans hL_eq heq2,
      relTmInf_step_right hClosed hpT hpV (relTyInf_left_refl hClosed hpT hRTy) hL_eq hstep heq2 hRelL⟩
  | @DefEq.unitEta _ _ a b l h1 h2 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have htm := substs_defEq hClosed hSub.substConv (envPrefix_defEq hP (.unitEta h1 h2))
      (HasType.unit (hasType_ctxWF (envPrefix_hasType hP h1))).isType
    have hbot : eval env ρ a = botD := by
      rw [← eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat]; exact pD_unit l _
    exact ⟨(HasType.unit hwfΔ).isType,
      relTyInf_unit_iff.mpr ⟨⟨.refl _, (HasType.unit hwfΔ).isType⟩, ⟨.refl _, (HasType.unit hwfΔ).isType⟩⟩,
      htm, by rw [hbot]; exact relTmInf_bot _ _ _ _ _⟩
  | @DefEq.sEqIrr _ _ a b tyT x y h1 h2 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih2 := fund_hasType_prefix hWT hP hCR h2 (hSub.right_refl hClosed)
    have htm : DefEq env Δ (substs (.sEq tyT x y) γ1) (substs a γ1) (substs b γ2) :=
      .sEqIrr (defEq_reg hClosed ih1.tmEq).1 (.conv (defEq_reg hClosed ih2.tmEq).2 (.symm ih1.tyEq))
    have hbot : eval env ρ a = botD := by
      rw [← eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat]; exact pD_sEq _
    exact ⟨ih1.tyEq, ih1.relTy, htm, by rw [hbot]; exact relTmInf_bot _ _ _ _ _⟩
  | @DefEq.sEmptyIrr _ _ a b l h1 h2 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have htm := substs_defEq hClosed hSub.substConv (envPrefix_defEq hP (.sEmptyIrr h1 h2))
      (HasType.sEmpty (hasType_ctxWF (envPrefix_hasType hP h1))).isType
    have hbot : eval env ρ a = botD := by
      rw [← eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat]; exact pD_sEmpty l _
    exact ⟨(HasType.sEmpty hwfΔ).isType,
      relTyInf_sEmpty_iff.mpr ⟨⟨.refl _, (HasType.sEmpty hwfΔ).isType⟩, ⟨.refl _, (HasType.sEmpty hwfΔ).isType⟩⟩,
      htm, by rw [hbot]; exact relTmInf_bot _ _ _ _ _⟩
  | @DefEq.squashIrr _ _ a b tyT h1 h2 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih2 := fund_hasType_prefix hWT hP hCR h2 (hSub.right_refl hClosed)
    have htm : DefEq env Δ (.squash (substs tyT γ1)) (substs a γ1) (substs b γ2) :=
      .squashIrr (defEq_reg hClosed ih1.tmEq).1 (.conv (defEq_reg hClosed ih2.tmEq).2 (.symm ih1.tyEq))
    have hbot : eval env ρ a = botD := by
      rw [← eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat]; exact pD_squash _ _
    exact ⟨ih1.tyEq, ih1.relTy, htm, by rw [hbot]; exact relTmInf_bot _ _ _ _ _⟩
  | @DefEq.piEta _ _ f g dom cod l1 h1 h2 h3 h4 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih2 := fund_hasType_prefix hWT hP hCR h2 hSub
    have ih3 := fund_hasType_prefix hWT hP hCR h3 (hSub.right_refl hClosed)
    have hpD : pTy (eval env ρ dom) = eval env ρ dom := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hRd := (relTmInf_iff_relTyInf_of_pTy hpD).mp ih1.relTm
    have hUp := hSub.up hClosed hpD (defEq_reg hClosed ih1.tmEq).1 (.ofSort ih1.tmEq) hRd
    have ih4_up := fund_defEq_prefix hWT hP hCR h4 hUp
    have htm : DefEq env Δ (.pi (substs dom γ1) (substs cod (upSubst γ1))) (substs f γ1) (substs g γ2) := by
      refine .piEta (defEq_reg hClosed ih1.tmEq).1 (defEq_reg hClosed ih2.tmEq).1
        (.conv (defEq_reg hClosed ih3.tmEq).2 (.symm ih2.tyEq)) ?_
      have h := ih4_up.tmEq
      simp only [substs, substs_lift1_up] at h; simp only [upSubst, consSubst] at h; exact h
    have hvf_pi : pD (piD (eval env ρ dom) (((evalHom cod).comp (extEnvHom (evalHom dom))).curryLeft (deltaInf env, ρ))) (eval env ρ f) = eval env ρ f :=
      eval_sound_hasType hClosed (envPrefix_hasType hP h2) hSub.envSat
    refine ⟨ih2.tyEq, ih2.relTy, htm, fund_piEta_aux hvf_pi fun {k'} {Γ'} hExt hwf' u1 u2 w hu hru => ?_⟩
    have hSub' := hSub.weaken hClosed hExt hwf'
    have hLA1 : substs dom (liftSubst k' γ1) = lift (substs dom γ1) k' 0 := (lift_substs dom γ1 k' 0).symm
    have hLA2 : substs dom (liftSubst k' γ2) = lift (substs dom γ2) k' 0 := (lift_substs dom γ2 k' 0).symm
    have hSubC : RelSubst env Γ' (Γ.push dom) (consEnv (pD (eval env ρ dom) w) ρ)
        (consSubst u1 (liftSubst k' γ1)) (consSubst u2 (liftSubst k' γ2)) := by
      refine .cons hSub' hpD ?_ ?_ ?_ (pD_idem _ w) ?_
      · rw [hLA1, hLA2]; exact liftCongTy_ext hClosed hExt hwf' (.ofSort ih1.tmEq)
      · rw [hLA1, hLA2]; exact relTyInf_weaken hClosed hExt hwf' hRd
      · rw [hLA1]; exact hu
      · rw [hLA1]; exact relTmInf_mono (pD_defl _ w) hru
    have ih4' := fund_defEq_prefix hWT hP hCR h4 hSubC
    have hrel := ih4'.relTm
    have hev : eval env (consEnv (pD (eval env ρ dom) w) ρ) (.app (lift f 1 0) (.var 0)) =
        appD (eval env ρ f) (pD (eval env ρ dom) w) := by
      change appD (eval env (consEnv (pD (eval env ρ dom) w) ρ) (lift f 1 0)) (pD (eval env ρ dom) w) = _
      unfold eval; rw [eval_lift1]
    have hev_eq : appD (eval env ρ f) (pD (eval env ρ dom) w) = appD (eval env ρ f) w := by
      have h := congrArg (fun d => appD d w) hvf_pi
      rw [pD_pi, appD_lamD] at h
      simp only [ContHom.comp, ContHom.pair, ContHom.curryLeft] at h
      have h2 := congrArg (fun d => appD d (pD (eval env ρ dom) w)) hvf_pi
      rw [pD_pi, appD_lamD] at h2
      simp only [ContHom.comp, ContHom.pair, ContHom.curryLeft] at h2
      have hidem : pDHom.fn (eval env ρ dom, pD (eval env ρ dom) w) = pDHom.fn (eval env ρ dom, w) := pD_idem _ w
      rw [hidem] at h2
      exact h2.symm.trans h
    rw [hev, hev_eq, ← subst_lift_substs_up cod u1 k' γ1] at hrel
    simpa [substs, substs_lift1_cons, lift_substs_zero, consSubst] using hrel
  | @DefEq.sigmaEta _ _ p q fstTy sndTy l1 l2 h1 h2 h3 h4 h5 h6 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih3 := fund_hasType_prefix hWT hP hCR h3 hSub
    have ih4 := fund_hasType_prefix hWT hP hCR h4 (hSub.right_refl hClosed)
    have ih5 := fund_defEq_prefix hWT hP hCR h5 hSub
    have ih6 := fund_defEq_prefix hWT hP hCR h6 hSub
    have hpA : pTy (eval env ρ fstTy) = eval env ρ fstTy := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hUp := hSub.up hClosed hpA (defEq_reg hClosed ih1.tmEq).1 (.ofSort ih1.tmEq) ((relTmInf_iff_relTyInf_of_pTy hpA).mp ih1.relTm)
    have hb1 := substs_hasType hClosed hUp.substConv (envPrefix_hasType hP h2)
    have htm : DefEq env Δ (.sigma (substs fstTy γ1) (substs sndTy (upSubst γ1))) (substs p γ1) (substs q γ2) :=
      .sigmaEta (defEq_reg hClosed ih1.tmEq).1 hb1 (defEq_reg hClosed ih3.tmEq).1
        (.conv (defEq_reg hClosed ih4.tmEq).2 (.symm ih3.tyEq)) ih5.tmEq (by simpa [substs, substs_subst] using ih6.tmEq)
    have hvp_sig : pD (sigmaD (eval env ρ fstTy) (((evalHom sndTy).comp (extEnvHom (evalHom fstTy))).curryLeft (deltaInf env, ρ))) (eval env ρ p) = eval env ρ p :=
      eval_sound_hasType hClosed (envPrefix_hasType hP h3) hSub.envSat
    have h6r : RelTmInf env Δ (subst (substs sndTy (upSubst γ1)) (.fst (substs p γ1)))
        (.snd (substs p γ1)) (.snd (substs q γ2)) (sndD (eval env ρ p)) := by
      have h := ih6.relTm; rw [substs_subst] at h; exact h
    exact ⟨ih3.tyEq, ih3.relTy, htm, fund_sigmaEta_aux hClosed hvp_sig ih5.relTm h6r⟩
  | @DefEq.congPi _ _ d1 d2 c1 c2 l1 l2 h1 h2 h3 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    have ih1_r := fund_defEq_prefix hWT hP hCR h1 (hSub.right_refl hClosed)
    have hpD1 : pTy (eval env ρ d1) = eval env ρ d1 := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h1) hSub.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hRd12 := (relTmInf_iff_relTyInf_of_pTy hpD1).mp ih1.relTm
    have hRd22 := (relTmInf_iff_relTyInf_of_pTy hpD1).mp ih1_r.relTm
    have hd1_12 : DefEqTy env Δ (substs d1 γ1) (substs d1 γ2) := .ofSort (.trans ih1.tmEq (.symm ih1_r.tmEq))
    have hRd1_12 := relTyInf_trans hClosed hpD1 hRd12 (relTyInf_symm hClosed hpD1 hRd22)
    have hUp := hSub.up hClosed hpD1 (defEq_reg hClosed ih1.tmEq).1 hd1_12 hRd1_12
    have ih2_up := fund_defEq_prefix hWT hP hCR h2 hUp
    have hc2_2 : HasType env (Δ.push (substs d2 γ2)) (substs c2 (upSubst γ2)) (.sort l2) :=
      ctxConv_hasType_push hClosed ih1.tmEq (defEq_reg hClosed ih2_up.tmEq).2
    have hPiEq : DefEq env Δ (.sort (max l1 l2)) (.pi (substs d1 γ1) (substs c1 (upSubst γ1)))
        (.pi (substs d2 γ2) (substs c2 (upSubst γ2))) :=
      .congPi ih1.tmEq ih2_up.tmEq hc2_2
    have hpPi : pTy (eval env ρ (.pi d1 c1)) = eval env ρ (.pi d1 c1) := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP (.congPi h1 h2 h3)) hSub.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    refine mkFundDefEqSort hwfΔ hpPi hPiEq (fund_pi_aux hClosed hSub hpD1 hd1_12 hRd1_12
      (.ofSort ih1.tmEq) hRd12 (.ofSort ih2_up.tmEq) (.ofSort hPiEq) fun {Δ' ρ' γ1' γ2'} hSub' => ?_)
    have ih2' := fund_defEq_prefix hWT hP hCR h2 hSub'
    have hpC' : pTy (eval env ρ' c1) = eval env ρ' c1 := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h2) hSub'.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    exact (relTmInf_iff_relTyInf_of_pTy hpC').mp ih2'.relTm
  | @DefEq.congSigma _ _ d1 d2 c1 c2 l1 l2 h1 h2 h3 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    have ih1_r := fund_defEq_prefix hWT hP hCR h1 (hSub.right_refl hClosed)
    have hpD1 : pTy (eval env ρ d1) = eval env ρ d1 := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h1) hSub.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hRd12 := (relTmInf_iff_relTyInf_of_pTy hpD1).mp ih1.relTm
    have hRd22 := (relTmInf_iff_relTyInf_of_pTy hpD1).mp ih1_r.relTm
    have hd1_12 : DefEqTy env Δ (substs d1 γ1) (substs d1 γ2) := .ofSort (.trans ih1.tmEq (.symm ih1_r.tmEq))
    have hRd1_12 := relTyInf_trans hClosed hpD1 hRd12 (relTyInf_symm hClosed hpD1 hRd22)
    have hUp := hSub.up hClosed hpD1 (defEq_reg hClosed ih1.tmEq).1 hd1_12 hRd1_12
    have ih2_up := fund_defEq_prefix hWT hP hCR h2 hUp
    have hc2_2 : HasType env (Δ.push (substs d2 γ2)) (substs c2 (upSubst γ2)) (.sort l2) :=
      ctxConv_hasType_push hClosed ih1.tmEq (defEq_reg hClosed ih2_up.tmEq).2
    have hSigEq : DefEq env Δ (.sort (max l1 l2)) (.sigma (substs d1 γ1) (substs c1 (upSubst γ1)))
        (.sigma (substs d2 γ2) (substs c2 (upSubst γ2))) :=
      .congSigma ih1.tmEq ih2_up.tmEq hc2_2
    have hpSig : pTy (eval env ρ (.sigma d1 c1)) = eval env ρ (.sigma d1 c1) := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP (.congSigma h1 h2 h3)) hSub.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    refine mkFundDefEqSort hwfΔ hpSig hSigEq (fund_sigma_aux hClosed hSub hpD1 hd1_12 hRd1_12
      (.ofSort ih1.tmEq) hRd12 (.ofSort ih2_up.tmEq) (.ofSort hSigEq) fun {Δ' ρ' γ1' γ2'} hSub' => ?_)
    have ih2' := fund_defEq_prefix hWT hP hCR h2 hSub'
    have hpC' : pTy (eval env ρ' c1) = eval env ρ' c1 := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h2) hSub'.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    exact (relTmInf_iff_relTyInf_of_pTy hpC').mp ih2'.relTm
  | @DefEq.congW _ _ d1 d2 c1 c2 l1 l2 h1 h2 h3 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    have ih1_r := fund_defEq_prefix hWT hP hCR h1 (hSub.right_refl hClosed)
    have hpD1 : pTy (eval env ρ d1) = eval env ρ d1 := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h1) hSub.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hRd12 := (relTmInf_iff_relTyInf_of_pTy hpD1).mp ih1.relTm
    have hRd22 := (relTmInf_iff_relTyInf_of_pTy hpD1).mp ih1_r.relTm
    have hd1_12 : DefEqTy env Δ (substs d1 γ1) (substs d1 γ2) := .ofSort (.trans ih1.tmEq (.symm ih1_r.tmEq))
    have hRd1_12 := relTyInf_trans hClosed hpD1 hRd12 (relTyInf_symm hClosed hpD1 hRd22)
    have hUp := hSub.up hClosed hpD1 (defEq_reg hClosed ih1.tmEq).1 hd1_12 hRd1_12
    have ih2_up := fund_defEq_prefix hWT hP hCR h2 hUp
    have hc2_2 : HasType env (Δ.push (substs d2 γ2)) (substs c2 (upSubst γ2)) (.sort l2) :=
      ctxConv_hasType_push hClosed ih1.tmEq (defEq_reg hClosed ih2_up.tmEq).2
    have hWEq : DefEq env Δ (.sort (max l1 l2)) (.w (substs d1 γ1) (substs c1 (upSubst γ1)))
        (.w (substs d2 γ2) (substs c2 (upSubst γ2))) :=
      .congW ih1.tmEq ih2_up.tmEq hc2_2
    have hpW : pTy (eval env ρ (.w d1 c1)) = eval env ρ (.w d1 c1) := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP (.congW h1 h2 h3)) hSub.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    refine mkFundDefEqSort hwfΔ hpW hWEq (fund_w_aux hClosed hSub hpD1 hd1_12 hRd1_12
      ih1.tmEq hRd12 ih2_up.tmEq hc2_2 fun {Δ' ρ' γ1' γ2'} hSub' => ?_)
    have ih2' := fund_defEq_prefix hWT hP hCR h2 hSub'
    have hpC' : pTy (eval env ρ' c1) = eval env ρ' c1 := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h2) hSub'.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    exact (relTmInf_iff_relTyInf_of_pTy hpC').mp ih2'.relTm
  | @DefEq.congSum _ _ a1 a2 b1 b2 l1 l2 h1 h2 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    have ih2 := fund_defEq_prefix hWT hP hCR h2 hSub
    have hp1 : pTy (eval env ρ a1) = eval env ρ a1 := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h1) hSub.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hp2 : pTy (eval env ρ b1) = eval env ρ b1 := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h2) hSub.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hSumEq : DefEq env Δ (.sort (max l1 l2)) (.sum (substs a1 γ1) (substs b1 γ1)) (.sum (substs a2 γ2) (substs b2 γ2)) :=
      .congSum ih1.tmEq ih2.tmEq
    have hpSum : pTy (eval env ρ (.sum a1 b1)) = eval env ρ (.sum a1 b1) := by
      change pTy (sumD (eval env ρ a1) (eval env ρ b1)) = sumD (eval env ρ a1) (eval env ρ b1); rw [pTy_sum, hp1, hp2]
    exact mkFundDefEqSort hwfΔ hpSum hSumEq (relTyInf_sum_iff.mpr
      ⟨_, _, _, _, ⟨.refl _, (DefEqTy.ofSort hSumEq).isType_left⟩, ⟨.refl _, (DefEqTy.ofSort hSumEq).isType_right⟩,
       .ofSort hSumEq, .ofSort ih1.tmEq, .ofSort ih2.tmEq,
       (relTmInf_iff_relTyInf_of_pTy hp1).mp ih1.relTm, (relTmInf_iff_relTyInf_of_pTy hp2).mp ih2.relTm⟩)
  | @DefEq.congId _ _ a1 a2 l1 l2 r1 r2 lv h1 h2 h3 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    have ih2 := fund_defEq_prefix hWT hP hCR h2 hSub
    have ih3 := fund_defEq_prefix hWT hP hCR h3 hSub
    have hp1 : pTy (eval env ρ a1) = eval env ρ a1 := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h1) hSub.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hIdEq : DefEq env Δ (.sort lv) (.id (substs a1 γ1) (substs l1 γ1) (substs r1 γ1))
        (.id (substs a2 γ2) (substs l2 γ2) (substs r2 γ2)) :=
      .congId ih1.tmEq ih2.tmEq ih3.tmEq
    have hpId : pTy (eval env ρ (.id a1 l1 r1)) = eval env ρ (.id a1 l1 r1) := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP (.congId h1 h2 h3)) hSub.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    exact mkFundDefEqSort hwfΔ hpId hIdEq (relTyInf_id_iff.mpr
      ⟨_, _, _, _, _, _, ⟨.refl _, (DefEqTy.ofSort hIdEq).isType_left⟩, ⟨.refl _, (DefEqTy.ofSort hIdEq).isType_right⟩,
       .ofSort hIdEq, .ofSort ih1.tmEq, ih2.tmEq, ih3.tmEq,
       (relTmInf_iff_relTyInf_of_pTy hp1).mp ih1.relTm, ih2.relTm, ih3.relTm⟩)
  | .congSEq h1 h2 h3 => by
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    have ih2 := fund_defEq_prefix hWT hP hCR h2 hSub
    have ih3 := fund_defEq_prefix hWT hP hCR h3 hSub
    exact mkFundDefEqSort hwfΔ pTy_sEq (.congSEq ih1.tmEq ih2.tmEq ih3.tmEq) (relTyInf_sEq env Δ _ _)
  | @DefEq.congSquash _ _ a1 a2 lv h1 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    have hp1 : pTy (eval env ρ a1) = eval env ρ a1 := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h1) hSub.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hSqEq : DefEq env Δ (.sort lv) (.squash (substs a1 γ1)) (.squash (substs a2 γ2)) := .congSquash ih1.tmEq
    have hpSq : pTy (eval env ρ (.squash a1)) = eval env ρ (.squash a1) := by
      change pTy (squashD (eval env ρ a1)) = squashD (eval env ρ a1); rw [pTy_squash, hp1]
    exact mkFundDefEqSort hwfΔ hpSq hSqEq (relTyInf_squash_iff.mpr
      ⟨_, _, ⟨.refl _, (DefEqTy.ofSort hSqEq).isType_left⟩, ⟨.refl _, (DefEqTy.ofSort hSqEq).isType_right⟩,
       .ofSort ih1.tmEq, (relTmInf_iff_relTyInf_of_pTy hp1).mp ih1.relTm⟩)
  | @DefEq.congWf _ _ l s1 s2 n1 n2 hl h1 h2 h3 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    have ih1_r := fund_defEq_prefix hWT hP hCR h1 (hSub.right_refl hClosed)
    have hpS1 : pTy (eval env ρ s1) = eval env ρ s1 := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h1) hSub.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hRs12 := (relTmInf_iff_relTyInf_of_pTy hpS1).mp ih1.relTm
    have hRs22 := (relTmInf_iff_relTyInf_of_pTy hpS1).mp ih1_r.relTm
    have hs1_12 : DefEqTy env Δ (substs s1 γ1) (substs s1 γ2) := .ofSort (.trans ih1.tmEq (.symm ih1_r.tmEq))
    have hRs1_12 := relTyInf_trans hClosed hpS1 hRs12 (relTyInf_symm hClosed hpS1 hRs22)
    have hUp := hSub.up hClosed hpS1 (defEq_reg hClosed ih1.tmEq).1 hs1_12 hRs1_12
    have ih2_up := fund_defEq_prefix hWT hP hCR h2 hUp
    have hn2_2 : HasType env (Δ.push (substs s2 γ2)) (substs n2 (upSubst γ2)) .nat :=
      ctxConv_hasType_push hClosed ih1.tmEq (defEq_reg hClosed ih2_up.tmEq).2
    have hWfEq : DefEq env Δ (.sort l) (.wf l (substs s1 γ1) (substs n1 (upSubst γ1)))
        (.wf l (substs s2 γ2) (substs n2 (upSubst γ2))) :=
      .congWf hl ih1.tmEq ih2_up.tmEq hn2_2
    have hpWf : pTy (eval env ρ (.wf l s1 n1)) = eval env ρ (.wf l s1 n1) := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP (.congWf hl h1 h2 h3)) hSub.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    exact mkFundDefEqSort hwfΔ hpWf hWfEq (fund_wf_aux hClosed hSub hl hpS1 hs1_12 hRs1_12
      ih1.tmEq hRs12 ih2_up.tmEq hn2_2 (fun hSub' => (fund_defEq_prefix hWT hP hCR h2 hSub').relTm))
  | @DefEq.congApp _ _ f1 f2 a1 a2 dom cod h1 h2 _ => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    have ih2 := fund_defEq_prefix hWT hP hCR h2 hSub
    have ih2_r := fund_defEq_prefix hWT hP hCR h2 (hSub.right_refl hClosed)
    obtain ⟨d1, c1, d2, c2, hr1, hr2, _, _, hcEq, _, hrb⟩ := relTyInf_pi_iff.mp ih1.relTy
    have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 (.refl _)
    have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 (.refl _)
    injection hdet1 with hd1 hc1; subst hd1; subst hc1
    injection hdet2 with hd2 hc2; subst hd2; subst hc2
    have ha1_12 : DefEq env Δ (substs dom γ1) (substs a1 γ1) (substs a1 γ2) :=
      .trans ih2.tmEq (.symm (.conv ih2_r.tmEq (.symm ih2.tyEq)))
    have hpa1 := (eval_sound_defEq hClosed (envPrefix_defEq hP h2) hSub.envSat).1
    have hpD := eval_defEq_pTy hWT (envPrefix_defEq hP h2) hSub.envSat
    have hRa1_12 : RelTmInf env Δ (substs dom γ1) (substs a1 γ1) (substs a1 γ2) (eval env ρ a1) :=
      relTmInf_trans hClosed hpa1 (relTyInf_left_refl hClosed hpD ih2.relTy) ih2.tmEq
        (.symm (.conv ih2_r.tmEq (.symm ih2.tyEq))) ih2.relTm
        (relTmInf_symm hClosed hpD hpa1 (relTyInf_left_refl hClosed hpD ih2.relTy)
          (.conv ih2_r.tmEq (.symm ih2.tyEq))
          (relTmInf_conv hClosed hpD hpa1 (relTyInf_symm hClosed hpD ih2.relTy) ih2_r.tmEq ih2_r.relTm))
    have htyEq : DefEqTy env Δ (substs (subst cod a1) γ1) (substs (subst cod a1) γ2) := by
      rw [substs_subst, substs_subst]; exact substCongTy hClosed hcEq ha1_12
    have hRTy : RelTyInf env Δ (substs (subst cod a1) γ1) (substs (subst cod a1) γ2) (eval env ρ (subst cod a1)) := by
      have h := hrb .zero hwfΔ (substs a1 γ1) (substs a1 γ2) (eval env ρ a1)
        (by simpa [lift_zero] using ha1_12) (by simpa [lift_zero] using hRa1_12)
      have hev : eval env ρ (subst cod a1) =
          (((evalHom cod).comp (extEnvHom (evalHom dom))).curryLeft (deltaInf env, ρ)).fn (eval env ρ a1) := by
        unfold eval at hpa1 ⊢
        simp only [ContHom.comp, ContHom.curryLeft, extEnvHom, hpa1]
        exact eval_subst cod a1 (deltaInf env) ρ
      rw [hev, substs_subst, substs_subst]; simpa [lift_zero_at] using h
    have htmEq : DefEq env Δ (substs (subst cod a1) γ1) (.app (substs f1 γ1) (substs a1 γ1)) (.app (substs f2 γ2) (substs a2 γ2)) := by
      rw [substs_subst]; exact .congApp ih1.tmEq ih2.tmEq (substValCongTy hClosed hcEq.isType_left (.symm ih2.tmEq))
    have hRTm : RelTmInf env Δ (substs (subst cod a1) γ1) (.app (substs f1 γ1) (substs a1 γ1)) (.app (substs f2 γ2) (substs a2 γ2)) (eval env ρ (.app f1 a1)) := by
      rw [substs_subst]; exact relTmInf_appD hwfΔ ih1.relTm ⟨.refl _, ih1.tyEq.isType_left⟩ ih2.tmEq ih2.relTm
    exact ⟨htyEq, hRTy, htmEq, hRTm⟩
  | @DefEq.congFst _ _ p1 p2 aT bT h1 => by
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    obtain ⟨d1, c1, d2, c2, hr1, hr2, _, hdEq, _, hra, _⟩ := relTyInf_sigma_iff.mp ih1.relTy
    have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 (.refl _)
    have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 (.refl _)
    injection hdet1 with hd1 hc1; subst hd1; subst hc1
    injection hdet2 with hd2 hc2; subst hd2; subst hc2
    exact ⟨hdEq, hra, .congFst ih1.tmEq, relTmInf_fstD hwfΔ ih1.relTm ⟨.refl _, ih1.tyEq.isType_left⟩⟩
  | @DefEq.congSnd _ _ p1 p2 aT bT h1 _ => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    have ih1_r := fund_defEq_prefix hWT hP hCR h1 (hSub.right_refl hClosed)
    obtain ⟨d1, c1, d2, c2, hr1, hr2, _, hdEq, hcEq, hra, hrb⟩ := relTyInf_sigma_iff.mp ih1.relTy
    have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 (.refl _)
    have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 (.refl _)
    injection hdet1 with hd1 hc1; subst hd1; subst hc1
    injection hdet2 with hd2 hc2; subst hd2; subst hc2
    have hfstEq : DefEq env Δ (substs aT γ1) (.fst (substs p1 γ1)) (.fst (substs p2 γ2)) := .congFst ih1.tmEq
    have hfstRel := relTmInf_fstD hwfΔ ih1.relTm ⟨.refl _, ih1.tyEq.isType_left⟩
    have hfst_r : DefEq env Δ (substs aT γ1) (.fst (substs p1 γ2)) (.fst (substs p2 γ2)) :=
      .conv (.congFst ih1_r.tmEq) (.symm hdEq)
    have hfst1_12 : DefEq env Δ (substs aT γ1) (.fst (substs p1 γ1)) (.fst (substs p1 γ2)) := .trans hfstEq (.symm hfst_r)
    have hpF := eval_sound_hasType hClosed (.fst (defEq_reg hClosed (envPrefix_defEq hP h1)).1) hSub.envSat
    have hpA := eval_hasType_pTy hWT (.fst (defEq_reg hClosed (envPrefix_defEq hP h1)).1) hSub.envSat
    have hfstRel_r := relTmInf_fstD hwfΔ ih1_r.relTm ⟨.refl _, ih1_r.tyEq.isType_left⟩
    have hfst1_12_rel : RelTmInf env Δ (substs aT γ1) (.fst (substs p1 γ1)) (.fst (substs p1 γ2)) (fstD (eval env ρ p1)) :=
      relTmInf_trans hClosed hpF (relTyInf_left_refl hClosed hpA hra) hfstEq (.symm hfst_r) hfstRel
        (relTmInf_symm hClosed hpA hpF (relTyInf_left_refl hClosed hpA hra) hfst_r
          (relTmInf_conv hClosed hpA hpF (relTyInf_symm hClosed hpA hra) (.congFst ih1_r.tmEq) hfstRel_r))
    have htyEq : DefEqTy env Δ (substs (subst bT (.fst p1)) γ1) (substs (subst bT (.fst p1)) γ2) := by
      rw [substs_subst, substs_subst]; exact substCongTy hClosed hcEq hfst1_12
    have hRTy : RelTyInf env Δ (substs (subst bT (.fst p1)) γ1) (substs (subst bT (.fst p1)) γ2) (eval env ρ (subst bT (.fst p1))) := by
      have h := hrb .zero hwfΔ (.fst (substs p1 γ1)) (.fst (substs p1 γ2)) (fstD (eval env ρ p1))
        (by simpa [lift_zero] using hfst1_12) (by simpa [lift_zero] using hfst1_12_rel)
      have hev : eval env ρ (subst bT (.fst p1)) =
          (((evalHom bT).comp (extEnvHom (evalHom aT))).curryLeft (deltaInf env, ρ)).fn (fstD (eval env ρ p1)) := by
        unfold eval at hpF ⊢
        simp only [ContHom.comp, ContHom.curryLeft, extEnvHom]
        have hf : fstD ((evalHom p1).fn (deltaInf env, ρ)) = (evalHom (.fst p1)).fn (deltaInf env, ρ) := rfl
        rw [hf, hpF]; exact eval_subst bT (.fst p1) (deltaInf env) ρ
      rw [hev, substs_subst, substs_subst]; simpa [substs, lift_zero_at] using h
    have htmEq : DefEq env Δ (substs (subst bT (.fst p1)) γ1) (.snd (substs p1 γ1)) (.snd (substs p2 γ2)) := by
      rw [substs_subst]; exact .congSnd ih1.tmEq (substValCongTy hClosed hcEq.isType_left (.symm hfstEq))
    have hRTm : RelTmInf env Δ (substs (subst bT (.fst p1)) γ1) (.snd (substs p1 γ1)) (.snd (substs p2 γ2)) (eval env ρ (.snd p1)) := by
      rw [substs_subst]; exact relTmInf_sndD hwfΔ ih1.relTm ⟨.refl _, ih1.tyEq.isType_left⟩
    exact ⟨htyEq, hRTy, htmEq, hRTm⟩
  | .congSucc h1 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    exact ⟨(HasType.nat hwfΔ).isType,
      relTyInf_nat_iff.mpr ⟨⟨.refl _, (HasType.nat hwfΔ).isType⟩, ⟨.refl _, (HasType.nat hwfΔ).isType⟩⟩,
      .congSucc ih1.tmEq,
      relTmInf_succ_iff.mpr ⟨_, _, ⟨Or.inl (.refl _), .refl (.succ (defEq_reg hClosed ih1.tmEq).1)⟩,
        ⟨Or.inl (.refl _), .refl (.succ (defEq_reg hClosed ih1.tmEq).2)⟩, ih1.tmEq, ih1.relTm⟩⟩
  | @DefEq.congInl _ _ lTy rTy a1 b1 x1 a2 b2 x2 h1 h2 h3 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    have ih2 := fund_hasType_prefix hWT hP hCR h2 hSub
    have ih3 := fund_hasType_prefix hWT hP hCR h3 (hSub.right_refl hClosed)
    have hInl1 := (defEq_reg hClosed ih2.tmEq).1
    have hInl2 := HasType.conv (defEq_reg hClosed ih3.tmEq).2 (.symm ih2.tyEq)
    have htm : DefEq env Δ (.sum (substs lTy γ1) (substs rTy γ1))
        (.inl (substs a1 γ1) (substs b1 γ1) (substs x1 γ1))
        (.inl (substs a2 γ2) (substs b2 γ2) (substs x2 γ2)) :=
      .congInl ih1.tmEq hInl1 hInl2
    refine ⟨ih2.tyEq, ih2.relTy, htm, ?_⟩
    apply relTmInf_inl_iff.mpr
    intro k' ctx' hExt hwf lT rT hred
    have hlift : lift (.sum (substs lTy γ1) (substs rTy γ1)) k' 0 = .sum (lift (substs lTy γ1) k' 0) (lift (substs rTy γ1) k' 0) := by
      cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
    simp only [substs] at hred hInl1 hInl2 ⊢
    rw [hlift] at hred
    have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred.1 (.refl _)
    injection hdet with hl hr; subst hl; subst hr
    have hl1 : lift (.inl (substs a1 γ1) (substs b1 γ1) (substs x1 γ1)) k' 0 =
        .inl (lift (substs a1 γ1) k' 0) (lift (substs b1 γ1) k' 0) (lift (substs x1 γ1) k' 0) := by
      cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
    have hl2 : lift (.inl (substs a2 γ2) (substs b2 γ2) (substs x2 γ2)) k' 0 =
        .inl (lift (substs a2 γ2) k' 0) (lift (substs b2 γ2) k' 0) (lift (substs x2 γ2) k' 0) := by
      cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
    rw [hl1, hl2]
    have h1' : HasType env ctx' (.inl (lift (substs a1 γ1) k' 0) (lift (substs b1 γ1) k' 0) (lift (substs x1 γ1) k' 0))
        (.sum (lift (substs lTy γ1) k' 0) (lift (substs rTy γ1) k' 0)) := by
      have h := weaken_ext hClosed hExt hwf hInl1; rwa [hl1, hlift] at h
    have h2' : HasType env ctx' (.inl (lift (substs a2 γ2) k' 0) (lift (substs b2 γ2) k' 0) (lift (substs x2 γ2) k' 0))
        (.sum (lift (substs lTy γ1) k' 0) (lift (substs rTy γ1) k' 0)) := by
      have h := weaken_ext hClosed hExt hwf hInl2; rwa [hl2, hlift] at h
    exact ⟨_, _, _, _, _, _, ⟨.refl _, .refl h1'⟩, ⟨.refl _, .refl h2'⟩,
      liftCong_ext hClosed hExt hwf ih1.tmEq, relTmInf_weaken hClosed hExt hwf ih1.relTm⟩
  | @DefEq.congInr _ _ lTy rTy a1 b1 y1 a2 b2 y2 h1 h2 h3 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    have ih2 := fund_hasType_prefix hWT hP hCR h2 hSub
    have ih3 := fund_hasType_prefix hWT hP hCR h3 (hSub.right_refl hClosed)
    have hInr1 := (defEq_reg hClosed ih2.tmEq).1
    have hInr2 := HasType.conv (defEq_reg hClosed ih3.tmEq).2 (.symm ih2.tyEq)
    have htm : DefEq env Δ (.sum (substs lTy γ1) (substs rTy γ1))
        (.inr (substs a1 γ1) (substs b1 γ1) (substs y1 γ1))
        (.inr (substs a2 γ2) (substs b2 γ2) (substs y2 γ2)) :=
      .congInr ih1.tmEq hInr1 hInr2
    refine ⟨ih2.tyEq, ih2.relTy, htm, ?_⟩
    apply relTmInf_inr_iff.mpr
    intro k' ctx' hExt hwf lT rT hred
    have hlift : lift (.sum (substs lTy γ1) (substs rTy γ1)) k' 0 = .sum (lift (substs lTy γ1) k' 0) (lift (substs rTy γ1) k' 0) := by
      cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
    simp only [substs] at hred hInr1 hInr2 ⊢
    rw [hlift] at hred
    have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred.1 (.refl _)
    injection hdet with hl hr; subst hl; subst hr
    have hl1 : lift (.inr (substs a1 γ1) (substs b1 γ1) (substs y1 γ1)) k' 0 =
        .inr (lift (substs a1 γ1) k' 0) (lift (substs b1 γ1) k' 0) (lift (substs y1 γ1) k' 0) := by
      cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
    have hl2 : lift (.inr (substs a2 γ2) (substs b2 γ2) (substs y2 γ2)) k' 0 =
        .inr (lift (substs a2 γ2) k' 0) (lift (substs b2 γ2) k' 0) (lift (substs y2 γ2) k' 0) := by
      cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
    rw [hl1, hl2]
    have h1' : HasType env ctx' (.inr (lift (substs a1 γ1) k' 0) (lift (substs b1 γ1) k' 0) (lift (substs y1 γ1) k' 0))
        (.sum (lift (substs lTy γ1) k' 0) (lift (substs rTy γ1) k' 0)) := by
      have h := weaken_ext hClosed hExt hwf hInr1; rwa [hl1, hlift] at h
    have h2' : HasType env ctx' (.inr (lift (substs a2 γ2) k' 0) (lift (substs b2 γ2) k' 0) (lift (substs y2 γ2) k' 0))
        (.sum (lift (substs lTy γ1) k' 0) (lift (substs rTy γ1) k' 0)) := by
      have h := weaken_ext hClosed hExt hwf hInr2; rwa [hl2, hlift] at h
    exact ⟨_, _, _, _, _, _, ⟨.refl _, .refl h1'⟩, ⟨.refl _, .refl h2'⟩,
      liftCong_ext hClosed hExt hwf ih1.tmEq, relTmInf_weaken hClosed hExt hwf ih1.relTm⟩
  | @DefEq.congRefl _ _ elemTy lhs rhs t1 x1 t2 x2 h1 h2 h3 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    have ih2 := fund_hasType_prefix hWT hP hCR h2 hSub
    have ih3 := fund_hasType_prefix hWT hP hCR h3 (hSub.right_refl hClosed)
    have hR1 := (defEq_reg hClosed ih2.tmEq).1
    have hR2 := HasType.conv (defEq_reg hClosed ih3.tmEq).2 (.symm ih2.tyEq)
    have htm : DefEq env Δ (.id (substs elemTy γ1) (substs lhs γ1) (substs rhs γ1))
        (.refl (substs t1 γ1) (substs x1 γ1)) (.refl (substs t2 γ2) (substs x2 γ2)) :=
      .congRefl ih1.tmEq hR1 hR2
    refine ⟨ih2.tyEq, ih2.relTy, htm, ?_⟩
    apply relTmInf_refl_iff.mpr
    intro k' ctx' hExt hwf aT lT rT hred
    have hlift : lift (.id (substs elemTy γ1) (substs lhs γ1) (substs rhs γ1)) k' 0 =
        .id (lift (substs elemTy γ1) k' 0) (lift (substs lhs γ1) k' 0) (lift (substs rhs γ1) k' 0) := by
      cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
    simp only [substs] at hred hR1 hR2 ⊢
    rw [hlift] at hred
    have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred.1 (.refl _)
    injection hdet with ha hl hr; subst ha; subst hl; subst hr
    have h2' := relTmInf_refl_iff.mp ih2.relTm hExt hwf _ _ _ (by simp only [substs]; rw [hlift]; exact hred)
    obtain ⟨t1', u1', _, _, hr1', _, _, hlx, hry, _, hrl, hrr⟩ := h2'
    have hl1 : lift (.refl (substs t1 γ1) (substs x1 γ1)) k' 0 = .refl (lift (substs t1 γ1) k' 0) (lift (substs x1 γ1) k' 0) := by
      cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
    have hl2 : lift (.refl (substs t2 γ2) (substs x2 γ2)) k' 0 = .refl (lift (substs t2 γ2) k' 0) (lift (substs x2 γ2) k' 0) := by
      cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
    have hrx1_ref := hr1'.1; simp only [substs] at hrx1_ref; rw [hl1] at hrx1_ref
    have hdet_u1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hrx1_ref (.refl _)
    injection hdet_u1 with ht1 hu1; subst ht1; subst hu1
    have h1_w : HasType env ctx' (.refl (lift (substs t1 γ1) k' 0) (lift (substs x1 γ1) k' 0))
        (.id (lift (substs elemTy γ1) k' 0) (lift (substs lhs γ1) k' 0) (lift (substs rhs γ1) k' 0)) := by
      have h := weaken_ext hClosed hExt hwf hR1; rwa [hl1, hlift] at h
    have h2_w : HasType env ctx' (.refl (lift (substs t2 γ2) k' 0) (lift (substs x2 γ2) k' 0))
        (.id (lift (substs elemTy γ1) k' 0) (lift (substs lhs γ1) k' 0) (lift (substs rhs γ1) k' 0)) := by
      have h := weaken_ext hClosed hExt hwf hR2; rwa [hl2, hlift] at h
    have hxEq' := liftCong_ext hClosed hExt hwf ih1.tmEq
    rw [hl1, hl2]
    exact ⟨_, _, _, _, ⟨.refl _, .refl h1_w⟩, ⟨.refl _, .refl h2_w⟩,
      hxEq', hlx, hry,
      relTmInf_weaken hClosed hExt hwf ih1.relTm, hrl, hrr⟩
  | @DefEq.congSup _ _ shape pos s1 p1 a1 f1 s2 p2 a2 f2 h1 h2 h3 h4 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    have ih2 := fund_defEq_prefix hWT hP hCR h2 hSub
    have ih3 := fund_hasType_prefix hWT hP hCR h3 hSub
    have ih4 := fund_hasType_prefix hWT hP hCR h4 (hSub.right_refl hClosed)
    have hS1 := (defEq_reg hClosed ih3.tmEq).1
    have hS2 := HasType.conv (defEq_reg hClosed ih4.tmEq).2 (.symm ih3.tyEq)
    have hfEq' : DefEq env Δ (.pi (subst (substs pos (upSubst γ1)) (substs a1 γ1))
        (lift (.w (substs shape γ1) (substs pos (upSubst γ1))) 1 0)) (substs f1 γ1) (substs f2 γ2) := by
      simpa [substs, substs_subst, substs_lift1_up] using ih2.tmEq
    have hRf' : RelTmInf env Δ (.pi (subst (substs pos (upSubst γ1)) (substs a1 γ1))
        (lift (.w (substs shape γ1) (substs pos (upSubst γ1))) 1 0)) (substs f1 γ1) (substs f2 γ2) (eval env ρ f1) := by
      simpa [substs, substs_subst, substs_lift1_up] using ih2.relTm
    have htm : DefEq env Δ (.w (substs shape γ1) (substs pos (upSubst γ1)))
        (.sup (substs s1 γ1) (substs p1 (upSubst γ1)) (substs a1 γ1) (substs f1 γ1))
        (.sup (substs s2 γ2) (substs p2 (upSubst γ2)) (substs a2 γ2) (substs f2 γ2)) :=
      .congSup ih1.tmEq hfEq' hS1 hS2
    refine ⟨ih3.tyEq, ih3.relTy, htm, ?_⟩
    change RelTmInf env Δ _ _ _ (supD' (eval env ρ a1) (eval env ρ f1))
    apply relTmInf_sup_iff.mpr
    intro k' ctx' hExt hwf sh po hred
    have hliftW : lift (.w (substs shape γ1) (substs pos (upSubst γ1))) k' 0 =
        .w (lift (substs shape γ1) k' 0) (lift (substs pos (upSubst γ1)) k' 1) := by
      cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
    simp only [substs] at hred hS1 hS2 ⊢
    rw [hliftW] at hred
    have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred.1 (.refl _)
    injection hdet with hs hp; subst hs; subst hp
    have hl1 : lift (.sup (substs s1 γ1) (substs p1 (upSubst γ1)) (substs a1 γ1) (substs f1 γ1)) k' 0 =
        .sup (lift (substs s1 γ1) k' 0) (lift (substs p1 (upSubst γ1)) k' 1) (lift (substs a1 γ1) k' 0) (lift (substs f1 γ1) k' 0) := by
      cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
    have hl2 : lift (.sup (substs s2 γ2) (substs p2 (upSubst γ2)) (substs a2 γ2) (substs f2 γ2)) k' 0 =
        .sup (lift (substs s2 γ2) k' 0) (lift (substs p2 (upSubst γ2)) k' 1) (lift (substs a2 γ2) k' 0) (lift (substs f2 γ2) k' 0) := by
      cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
    have h3' := relTmInf_sup_iff.mp (by exact ih3.relTm : RelTmInf env Δ _ _ _ (supD' (eval env ρ a1) (eval env ρ f1)))
      hExt hwf _ _ (by simp only [substs]; rw [hliftW]; exact hred)
    obtain ⟨sh1, pp1, xx1, ff1, _, _, _, _, hrx1, _, _, _, hdp1, _, _, _⟩ := h3'
    have hrx1_s := hrx1.1; simp only [substs] at hrx1_s; rw [hl1] at hrx1_s
    have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hrx1_s (.refl _)
    injection hdet1 with h1a h1b h1c h1d; subst h1a; subst h1b; subst h1c; subst h1d
    have hW12' := liftCongTy_ext hClosed hExt hwf ih3.tyEq
    have hliftW2 : lift (.w (substs shape γ2) (substs pos (upSubst γ2))) k' 0 =
        .w (lift (substs shape γ2) k' 0) (lift (substs pos (upSubst γ2)) k' 1) := by
      cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
    have h4' := relTmInf_sup_iff.mp (by exact ih4.relTm : RelTmInf env Δ _ _ _ (supD' (eval env ρ a2) (eval env ρ f2)))
      hExt hwf (lift (substs shape γ2) k' 0) (lift (substs pos (upSubst γ2)) k' 1)
      ⟨by simp only [substs]; rw [hliftW2]; exact .refl _,
       by have h := liftCongTy_ext hClosed hExt hwf ih3.tyEq.isType_right; simp only [substs] at h ⊢; rw [← hliftW2]; exact h⟩
    obtain ⟨_, _, _, _, sh2, pp2, xx2, ff2, _, hrx2, _, _, _, hdp2_raw, _, _⟩ := h4'
    have hrx2_s := hrx2.1; simp only [substs] at hrx2_s; rw [hl2] at hrx2_s
    have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hrx2_s (.refl _)
    injection hdet2 with h2a h2b h2c h2d; subst h2a; subst h2b; subst h2c; subst h2d
    obtain ⟨_, _, _, _, hrW1, hrW2, _, _, _, _, hdpW, _, _⟩ := relTyInf_w_iff.mp ih3.relTy
    have hdetW1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hrW1.1 (.refl _)
    have hdetW2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hrW2.1 (.refl _)
    injection hdetW1 with hwa1 hwb1; subst hwa1; subst hwb1
    injection hdetW2 with hwa2 hwb2; subst hwa2; subst hwb2
    have hdp2 : DomPiEq env ctx' (subst (lift (substs p2 (upSubst γ2)) k' 1) (lift (substs a2 γ2) k' 0))
        (subst (lift (substs pos (upSubst γ1)) k' 1) (lift (substs a2 γ2) k' 0)) :=
      domPiEq_trans hClosed hdp2_raw
        (domPiEq_symm hClosed (hdpW hExt hwf (lift (substs a2 γ2) k' 0) (lift (substs a2 γ2) k' 0)
          (.refl (defEq_reg hClosed (liftCong_ext hClosed hExt hwf ih1.tmEq)).2)))
    have h1_w : HasType env ctx' (.sup (lift (substs s1 γ1) k' 0) (lift (substs p1 (upSubst γ1)) k' 1)
          (lift (substs a1 γ1) k' 0) (lift (substs f1 γ1) k' 0))
        (.w (lift (substs shape γ1) k' 0) (lift (substs pos (upSubst γ1)) k' 1)) := by
      have h := weaken_ext hClosed hExt hwf hS1; rwa [hl1, hliftW] at h
    have h2_w : HasType env ctx' (.sup (lift (substs s2 γ2) k' 0) (lift (substs p2 (upSubst γ2)) k' 1)
          (lift (substs a2 γ2) k' 0) (lift (substs f2 γ2) k' 0))
        (.w (lift (substs shape γ1) k' 0) (lift (substs pos (upSubst γ1)) k' 1)) := by
      have h := weaken_ext hClosed hExt hwf hS2; rwa [hl2, hliftW] at h
    have hliftPi : lift (.pi (subst (substs pos (upSubst γ1)) (substs a1 γ1))
          (lift (.w (substs shape γ1) (substs pos (upSubst γ1))) 1 0)) k' 0 =
        .pi (subst (lift (substs pos (upSubst γ1)) k' 1) (lift (substs a1 γ1) k' 0))
          (lift (.w (lift (substs shape γ1) k' 0) (lift (substs pos (upSubst γ1)) k' 1)) 1 0) := by
      have hl : lift (.pi (subst (substs pos (upSubst γ1)) (substs a1 γ1))
            (lift (.w (substs shape γ1) (substs pos (upSubst γ1))) 1 0)) k' 0 =
          .pi (lift (subst (substs pos (upSubst γ1)) (substs a1 γ1)) k' 0)
            (lift (lift (.w (substs shape γ1) (substs pos (upSubst γ1))) 1 0) k' 1) := by
        cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
      rw [hl, lift_subst_zero, lift_lift_comm (.w (substs shape γ1) (substs pos (upSubst γ1))) 1 k' 0 0 (Nat.le_refl 0), hliftW]
    have hfEq_w := liftCong_ext hClosed hExt hwf hfEq'; rw [hliftPi] at hfEq_w
    have hRf_w := relTmInf_weaken hClosed hExt hwf hRf'; rw [hliftPi] at hRf_w
    rw [hl1, hl2]
    exact ⟨_, _, _, _, _, _, _, _, ⟨.refl _, .refl h1_w⟩, ⟨.refl _, .refl h2_w⟩,
      liftCong_ext hClosed hExt hwf ih1.tmEq, hfEq_w, hdp1, hdp2,
      relTmInf_weaken hClosed hExt hwf ih1.relTm, hRf_w⟩
  | @DefEq.congSupf _ _ l shape arity s1 n1 a1 cs1 s2 n2 a2 cs2 h1 h2 h3 h4 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    have ih2 := fund_defEq_prefix hWT hP hCR h2 hSub
    have ih3 := fund_hasType_prefix hWT hP hCR h3 hSub
    have ih4 := fund_hasType_prefix hWT hP hCR h4 (hSub.right_refl hClosed)
    have hS1 := (defEq_reg hClosed ih3.tmEq).1
    have hS2 := HasType.conv (defEq_reg hClosed ih4.tmEq).2 (.symm ih3.tyEq)
    have hcsEq' : DefEq env Δ (mkVec l (.wf l (substs shape γ1) (substs arity (upSubst γ1)))
        (subst (substs arity (upSubst γ1)) (substs a1 γ1))) (substs cs1 γ1) (substs cs2 γ2) := by
      simpa [substs, substs_mkVec, substs_subst] using ih2.tmEq
    have hRcs' : RelTmInf env Δ (mkVec l (.wf l (substs shape γ1) (substs arity (upSubst γ1)))
        (subst (substs arity (upSubst γ1)) (substs a1 γ1))) (substs cs1 γ1) (substs cs2 γ2) (eval env ρ cs1) := by
      simpa [substs, substs_mkVec, substs_subst] using ih2.relTm
    have htm : DefEq env Δ (.wf l (substs shape γ1) (substs arity (upSubst γ1)))
        (.supf l (substs s1 γ1) (substs n1 (upSubst γ1)) (substs a1 γ1) (substs cs1 γ1))
        (.supf l (substs s2 γ2) (substs n2 (upSubst γ2)) (substs a2 γ2) (substs cs2 γ2)) :=
      .congSupf ih1.tmEq hcsEq' hS1 hS2
    refine ⟨ih3.tyEq, ih3.relTy, htm, ?_⟩
    apply relTmInf_supf_iff.mpr
    intro k' ctx' hExt hwf l' sh ar hred
    have hliftWf : lift (.wf l (substs shape γ1) (substs arity (upSubst γ1))) k' 0 =
        .wf l (lift (substs shape γ1) k' 0) (lift (substs arity (upSubst γ1)) k' 1) := by
      cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
    simp only [substs] at hred hS1 hS2 ⊢
    rw [hliftWf] at hred
    have hdet := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hred.1 (.refl _)
    injection hdet with hll hs ha; cases hll; subst hs; subst ha
    have hl1 : lift (.supf l (substs s1 γ1) (substs n1 (upSubst γ1)) (substs a1 γ1) (substs cs1 γ1)) k' 0 =
        .supf l (lift (substs s1 γ1) k' 0) (lift (substs n1 (upSubst γ1)) k' 1) (lift (substs a1 γ1) k' 0) (lift (substs cs1 γ1) k' 0) := by
      cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
    have hl2 : lift (.supf l (substs s2 γ2) (substs n2 (upSubst γ2)) (substs a2 γ2) (substs cs2 γ2)) k' 0 =
        .supf l (lift (substs s2 γ2) k' 0) (lift (substs n2 (upSubst γ2)) k' 1) (lift (substs a2 γ2) k' 0) (lift (substs cs2 γ2) k' 0) := by
      cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
    have h3' := relTmInf_supf_iff.mp ih3.relTm hExt hwf _ _ _ (by simp only [substs]; rw [hliftWf]; exact hred)
    obtain ⟨sh1, ar1, xx1, cc1, _, _, _, _, hrx1, _, _, _, hsh1, har1, _, _, hrn1, _, _, _⟩ := h3'
    have hrx1_s := hrx1.1; simp only [substs] at hrx1_s; rw [hl1] at hrx1_s
    have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hrx1_s (.refl _)
    injection hdet1 with _ h1a h1b h1c h1d; subst h1a; subst h1b; subst h1c; subst h1d
    have hliftWf2 : lift (.wf l (substs shape γ2) (substs arity (upSubst γ2))) k' 0 =
        .wf l (lift (substs shape γ2) k' 0) (lift (substs arity (upSubst γ2)) k' 1) := by
      cases k' with | zero => simp [lift_zero] | succ _ => simp [lift]
    have h4' := relTmInf_supf_iff.mp ih4.relTm hExt hwf l (lift (substs shape γ2) k' 0) (lift (substs arity (upSubst γ2)) k' 1)
      ⟨by simp only [substs]; rw [hliftWf2]; exact .refl _,
       by have h := liftCongTy_ext hClosed hExt hwf ih3.tyEq.isType_right; simp only [substs] at h ⊢; rw [← hliftWf2]; exact h⟩
    obtain ⟨_, _, _, _, sh2, ar2, xx2, cc2, _, hrx2, _, _, _, _, hsh2_raw, har2_raw, _, hrn2_raw, _, _⟩ := h4'
    have hrx2_s := hrx2.1; simp only [substs] at hrx2_s; rw [hl2] at hrx2_s
    have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hrx2_s (.refl _)
    injection hdet2 with _ h2a h2b h2c h2d; subst h2a; subst h2b; subst h2c; subst h2d
    obtain ⟨ws1, wn1, ws2, wn2, _, hrWf1, hrWf2, hShEq, hArEq, _, hRAr⟩ := relTyInf_wf_iff.mp ih3.relTy
    have hdetWf1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hrWf1.1 (.refl _)
    have hdetWf2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hrWf2.1 (.refl _)
    injection hdetWf1 with _ hws1 hwn1; subst hws1; subst hwn1
    injection hdetWf2 with _ hws2 hwn2; subst hws2; subst hwn2
    have hShEq' : DefEq env ctx' (.sort l) (lift (substs shape γ1) k' 0) (lift (substs shape γ2) k' 0) := by
      simpa [lift] using liftCong_ext hClosed hExt hwf hShEq
    have hArEq' : DefEq env (ctx'.push (lift (substs shape γ1) k' 0)) .nat
        (lift (substs arity (upSubst γ1)) k' 1) (lift (substs arity (upSubst γ2)) k' 1) := by
      simpa [lift] using liftCong_ext_under1 hClosed hExt hwf hArEq
    have hsh2 : DefEq env ctx' (.sort l) (lift (substs s2 γ2) k' 0) (lift (substs shape γ1) k' 0) :=
      .trans hsh2_raw (.symm hShEq')
    have har2 : DefEq env (ctx'.push (lift (substs shape γ1) k' 0)) .nat
        (lift (substs n2 (upSubst γ2)) k' 1) (lift (substs arity (upSubst γ1)) k' 1) :=
      .trans (ctxConv_defEq_push hClosed (.symm hShEq') har2_raw) (.symm hArEq')
    have hcs_ev : eval env ρ cs1 = eval env ρ cs2 := (eval_sound_defEq hClosed (envPrefix_defEq hP h2) hSub.envSat).2.2
    have ha_ev : eval env ρ a1 = eval env ρ a2 := (eval_sound_defEq hClosed (envPrefix_defEq hP h1) hSub.envSat).2.2
    have hRAr2 : RelTmInf env ctx' .nat
        (subst (lift (substs arity (upSubst γ1)) k' 1) (lift (substs a2 γ2) k' 0))
        (subst (lift (substs arity (upSubst γ2)) k' 1) (lift (substs a2 γ2) k' 0))
        (vecLenD (eval env ρ cs1)) := by
      have hpa := (eval_sound_defEq hClosed (envPrefix_defEq hP h1) hSub.envSat).1
      have hpS := eval_defEq_pTy hWT (envPrefix_defEq hP h1) hSub.envSat
      have hRa2 := relTmInf_right_refl hClosed hpS hpa
        (relTyInf_weaken hClosed hExt hwf (relTyInf_left_refl hClosed hpS ih1.relTy))
        (liftCong_ext hClosed hExt hwf ih1.tmEq) (relTmInf_weaken hClosed hExt hwf ih1.relTm)
      have hr := hRAr hExt hwf (lift (substs a2 γ2) k' 0) (lift (substs a2 γ2) k' 0) (eval env ρ a1)
        (.refl (defEq_reg hClosed (liftCong_ext hClosed hExt hwf ih1.tmEq)).2) hRa2
      have hle : Dom.le (vecLenD (eval env ρ cs1))
          ((((evalHom arity).comp (extEnvHom (evalHom shape))).curryLeft (deltaInf env, ρ)).fn (eval env ρ a1)) := by
        have hpcs : pD (vecD l (eval env ρ (.wf l shape arity)) (eval env ρ (subst arity a1))) (eval env ρ cs1) = eval env ρ cs1 := by
          have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h2) hSub.envSat).1
          have hv := eval_mkVec l (.wf l shape arity) (subst arity a1) (deltaInf env) ρ
          unfold eval at h ⊢; rwa [hv] at h
        have h1' : Dom.le (vecLenD (eval env ρ cs1)) (eval env ρ (subst arity a1)) := by
          rw [← hpcs]; exact vecLenD_pD_vecD_le l _ _ _
        have h2' : eval env ρ (subst arity a1) =
            (((evalHom arity).comp (extEnvHom (evalHom shape))).curryLeft (deltaInf env, ρ)).fn (eval env ρ a1) := by
          unfold eval at hpa ⊢; simp only [ContHom.comp, ContHom.curryLeft, extEnvHom, hpa]
          exact eval_subst arity a1 (deltaInf env) ρ
        rwa [← h2']
      exact relTmInf_mono hle hr
    have hrn2 : RelTmInf env ctx' .nat
        (subst (lift (substs n2 (upSubst γ2)) k' 1) (lift (substs a2 γ2) k' 0))
        (subst (lift (substs arity (upSubst γ1)) k' 1) (lift (substs a2 γ2) k' 0))
        (vecLenD (eval env ρ cs1)) :=
      relTmInf_trans_vecLenD (by rw [hcs_ev]; exact hrn2_raw) (relTmInf_symm_vecLenD hRAr2)
    have h1_w : HasType env ctx' (.supf l (lift (substs s1 γ1) k' 0) (lift (substs n1 (upSubst γ1)) k' 1)
          (lift (substs a1 γ1) k' 0) (lift (substs cs1 γ1) k' 0))
        (.wf l (lift (substs shape γ1) k' 0) (lift (substs arity (upSubst γ1)) k' 1)) := by
      have h := weaken_ext hClosed hExt hwf hS1; rwa [hl1, hliftWf] at h
    have h2_w : HasType env ctx' (.supf l (lift (substs s2 γ2) k' 0) (lift (substs n2 (upSubst γ2)) k' 1)
          (lift (substs a2 γ2) k' 0) (lift (substs cs2 γ2) k' 0))
        (.wf l (lift (substs shape γ1) k' 0) (lift (substs arity (upSubst γ1)) k' 1)) := by
      have h := weaken_ext hClosed hExt hwf hS2; rwa [hl2, hliftWf] at h
    have hliftVec : lift (mkVec l (.wf l (substs shape γ1) (substs arity (upSubst γ1)))
          (subst (substs arity (upSubst γ1)) (substs a1 γ1))) k' 0 =
        mkVec l (.wf l (lift (substs shape γ1) k' 0) (lift (substs arity (upSubst γ1)) k' 1))
          (subst (lift (substs arity (upSubst γ1)) k' 1) (lift (substs a1 γ1) k' 0)) := by
      rw [lift_mkVec, hliftWf, lift_subst_zero]
    have hcsEq_w := liftCong_ext hClosed hExt hwf hcsEq'; rw [hliftVec] at hcsEq_w
    have hRcs_w := relTmInf_weaken hClosed hExt hwf hRcs'; rw [hliftVec] at hRcs_w
    rw [hl1, hl2]
    exact ⟨_, _, _, _, _, _, _, _, ⟨.refl _, .refl h1_w⟩, ⟨.refl _, .refl h2_w⟩,
      liftCong_ext hClosed hExt hwf ih1.tmEq, hcsEq_w, hsh1, har1, hsh2, har2, hrn1, hrn2,
      relTmInf_weaken hClosed hExt hwf ih1.relTm, hRcs_w⟩
  | @DefEq.congElimEmpty _ _ m1 m2 s1 s2 ls lm h1 h2 h3 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    have ih1_r := fund_defEq_prefix hWT hP hCR h1 (hSub.right_refl hClosed)
    have hSubC : RelSubst env Δ (Γ.push (.empty ls)) (consEnv botD ρ)
        (consSubst (substs s1 γ1) γ1) (consSubst (substs s1 γ2) γ2) :=
      .cons hSub (pTy_empty ls) ih1.tyEq ih1.relTy (.trans ih1.tmEq (.symm ih1_r.tmEq))
        (pD_empty ls botD) (relTmInf_bot _ _ _ _ _)
    have ih2_l := fund_defEq_prefix hWT hP hCR h2 hSubC
    have ih2_r := fund_defEq_prefix hWT hP hCR h2 (hSubC.right_refl hClosed)
    have hpM : pTy (eval env (consEnv botD ρ) m1) = eval env (consEnv botD ρ) m1 := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h2) hSubC.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hs1Bot : eval env ρ s1 = botD := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h1) hSub.envSat).1
      rw [← h]; exact pD_empty ls _
    have hevM : eval env ρ (subst m1 s1) = eval env (consEnv botD ρ) m1 := by
      rw [← hs1Bot]; exact eval_subst m1 s1 (deltaInf env) ρ
    have hm1_12 : DefEq env Δ (.sort lm) (substs (subst m1 s1) γ1) (substs (subst m1 s1) γ2) := by
      rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact .trans ih2_l.tmEq (.symm ih2_r.tmEq)
    have hRTy : RelTyInf env Δ (substs (subst m1 s1) γ1) (substs (subst m1 s1) γ2) (eval env ρ (subst m1 s1)) := by
      rw [hevM, substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact relTyInf_trans hClosed hpM ((relTmInf_iff_relTyInf_of_pTy hpM).mp ih2_l.relTm)
        (relTyInf_symm hClosed hpM ((relTmInf_iff_relTyInf_of_pTy hpM).mp ih2_r.relTm))
    have htm := substs_defEq hClosed hSub.substConv (envPrefix_defEq hP (.congElimEmpty h1 h2 h3))
      (subst_hasType hClosed (defEq_reg hClosed (envPrefix_defEq hP h2)).1 (defEq_reg hClosed (envPrefix_defEq hP h1)).1).isType
    exact ⟨.ofSort hm1_12, hRTy, htm, relTmInf_bot _ _ _ _ _⟩
  | @DefEq.congElimSEmpty _ _ m1 m2 s1 s2 ls lm h1 h2 h3 h4 => by
    have hClosed := hWT.envClosed
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have hSubC : RelSubst env Δ (Γ.push (.sEmpty ls)) (consEnv botD ρ)
        (consSubst (substs s1 γ1) γ1) (consSubst (substs s1 γ2) γ2) :=
      .cons hSub (pTy_sEmpty ls) ih1.tyEq ih1.relTy ih1.tmEq (pD_sEmpty ls botD) (relTmInf_bot _ _ _ _ _)
    have ih3_l := fund_defEq_prefix hWT hP hCR h3 hSubC
    have ih3_r := fund_defEq_prefix hWT hP hCR h3 (hSubC.right_refl hClosed)
    have hpM : pTy (eval env (consEnv botD ρ) m1) = eval env (consEnv botD ρ) m1 := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h3) hSubC.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hs1Bot : eval env ρ s1 = botD := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      rw [← h]; exact pD_sEmpty ls _
    have hevM : eval env ρ (subst m1 s1) = eval env (consEnv botD ρ) m1 := by
      rw [← hs1Bot]; exact eval_subst m1 s1 (deltaInf env) ρ
    have hm1_12 : DefEq env Δ (.sort lm) (substs (subst m1 s1) γ1) (substs (subst m1 s1) γ2) := by
      rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact .trans ih3_l.tmEq (.symm ih3_r.tmEq)
    have hRTy : RelTyInf env Δ (substs (subst m1 s1) γ1) (substs (subst m1 s1) γ2) (eval env ρ (subst m1 s1)) := by
      rw [hevM, substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact relTyInf_trans hClosed hpM ((relTmInf_iff_relTyInf_of_pTy hpM).mp ih3_l.relTm)
        (relTyInf_symm hClosed hpM ((relTmInf_iff_relTyInf_of_pTy hpM).mp ih3_r.relTm))
    have htm := substs_defEq hClosed hSub.substConv (envPrefix_defEq hP (.congElimSEmpty h1 h2 h3 h4))
      (subst_hasType hClosed (defEq_reg hClosed (envPrefix_defEq hP h3)).1 (envPrefix_hasType hP h1)).isType
    exact ⟨.ofSort hm1_12, hRTy, htm, relTmInf_bot _ _ _ _ _⟩
  | @DefEq.congUnsquashEmpty _ _ s1 s2 l h1 h2 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have htm := substs_defEq hClosed hSub.substConv (envPrefix_defEq hP (.congUnsquashEmpty h1 h2))
      (HasType.empty (hasType_ctxWF (envPrefix_hasType hP h1))).isType
    exact ⟨(HasType.empty hwfΔ).isType,
      relTyInf_empty_iff.mpr ⟨⟨.refl _, (HasType.empty hwfΔ).isType⟩, ⟨.refl _, (HasType.empty hwfΔ).isType⟩⟩,
      htm, relTmInf_bot _ _ _ _ _⟩
  | @DefEq.congCase _ _ m1 cl1 cr1 s1 m2 cl2 cr2 s2 lTy rTy l1 l2 lm h1 h2 h3 h4 h5 h6 h7 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih2 := fund_hasType_prefix hWT hP hCR h2 hSub
    have ih3 := fund_defEq_prefix hWT hP hCR h3 hSub
    have ih3_r := fund_defEq_prefix hWT hP hCR h3 (hSub.right_refl hClosed)
    have hpL : pTy (eval env ρ lTy) = eval env ρ lTy := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hpR : pTy (eval env ρ rTy) = eval env ρ rTy := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP h2) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hpSum : pTy (eval env ρ (.sum lTy rTy)) = eval env ρ (.sum lTy rTy) := by
      change pTy (sumD (eval env ρ lTy) (eval env ρ rTy)) = sumD (eval env ρ lTy) (eval env ρ rTy); rw [pTy_sum, hpL, hpR]
    have hps := (eval_sound_defEq hClosed (envPrefix_defEq hP h3) hSub.envSat).1
    have hRL := (relTmInf_iff_relTyInf_of_pTy hpL).mp ih1.relTm
    have hRR := (relTmInf_iff_relTyInf_of_pTy hpR).mp ih2.relTm
    have hs1_12 : DefEq env Δ (.sum (substs lTy γ1) (substs rTy γ1)) (substs s1 γ1) (substs s1 γ2) :=
      .trans ih3.tmEq (.symm (.conv ih3_r.tmEq (.symm ih3.tyEq)))
    have hRs1_12 : RelTmInf env Δ (.sum (substs lTy γ1) (substs rTy γ1)) (substs s1 γ1) (substs s1 γ2) (eval env ρ s1) :=
      relTmInf_trans hClosed hps (relTyInf_left_refl hClosed hpSum ih3.relTy) ih3.tmEq
        (.symm (.conv ih3_r.tmEq (.symm ih3.tyEq))) ih3.relTm
        (relTmInf_symm hClosed hpSum hps (relTyInf_left_refl hClosed hpSum ih3.relTy)
          (.conv ih3_r.tmEq (.symm ih3.tyEq))
          (relTmInf_conv hClosed hpSum hps (relTyInf_symm hClosed hpSum ih3.relTy) ih3_r.tmEq ih3_r.relTm))
    have hSubS : RelSubst env Δ (Γ.push (.sum lTy rTy)) (consEnv (eval env ρ s1) ρ)
        (consSubst (substs s1 γ1) γ1) (consSubst (substs s1 γ2) γ2) :=
      .cons hSub hpSum ih3.tyEq ih3.relTy hs1_12 hps hRs1_12
    have ih4_l := fund_defEq_prefix hWT hP hCR h4 hSubS
    have ih4_r := fund_defEq_prefix hWT hP hCR h4 (hSubS.right_refl hClosed)
    have hpMs : pTy (eval env (consEnv (eval env ρ s1) ρ) m1) = eval env (consEnv (eval env ρ s1) ρ) m1 := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h4) hSubS.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have htyEq : DefEqTy env Δ (substs (subst m1 s1) γ1) (substs (subst m1 s1) γ2) := by
      rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact .ofSort (.trans ih4_l.tmEq (.symm ih4_r.tmEq))
    have hRTy : RelTyInf env Δ (substs (subst m1 s1) γ1) (substs (subst m1 s1) γ2) (eval env ρ (subst m1 s1)) := by
      rw [show eval env ρ (subst m1 s1) = eval env (consEnv (eval env ρ s1) ρ) m1 from eval_subst m1 s1 (deltaInf env) ρ,
          substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact relTyInf_trans hClosed hpMs ((relTmInf_iff_relTyInf_of_pTy hpMs).mp ih4_l.relTm)
        (relTyInf_symm hClosed hpMs ((relTmInf_iff_relTyInf_of_pTy hpMs).mp ih4_r.relTm))
    have hCaseEq := substs_defEq hClosed hSub.substConv (envPrefix_defEq hP (.congCase h1 h2 h3 h4 h5 h6 h7))
      (subst_hasType hClosed (defEq_reg hClosed (envPrefix_defEq hP h4)).1 (defEq_reg hClosed (envPrefix_defEq hP h3)).1).isType
    have ⟨hL1, hL2⟩ := defEq_reg hClosed ih1.tmEq
    have ⟨hR1, hR2⟩ := defEq_reg hClosed ih2.tmEq
    have hUpSum := hSub.up hClosed hpSum (.sum hL1 hR1) ih3.tyEq ih3.relTy
    have ih4_up := fund_defEq_prefix hWT hP hCR h4 hUpSum
    have hm1 := (defEq_reg hClosed ih4_up.tmEq).1
    have hm2 : HasType env (Δ.push (.sum (substs lTy γ2) (substs rTy γ2))) (substs m2 (upSubst γ2)) (.sort lm) :=
      ctxConv_hasType_push hClosed (.congSum ih1.tmEq ih2.tmEq) (defEq_reg hClosed ih4_up.tmEq).2
    have hUpL := hSub.up hClosed hpL hL1 (.ofSort ih1.tmEq) hRL
    have ih5_up := fund_defEq_prefix hWT hP hCR h5 hUpL
    have hUpR := hSub.up hClosed hpR hR1 (.ofSort ih2.tmEq) hRR
    have ih6_up := fund_defEq_prefix hWT hP hCR h6 hUpR
    have hcl1 : HasType env (Δ.push (substs lTy γ1)) (substs cl1 (upSubst γ1))
        (subst (lift (substs m1 (upSubst γ1)) 1 1) (.inl (lift (substs lTy γ1) 1 0) (lift (substs rTy γ1) 1 0) (.var 0))) := by
      have h := (defEq_reg hClosed ih5_up.tmEq).1
      simp only [substs, substs_subst, substs_lift1_c1, substs_lift1_up] at h; simp only [upSubst, consSubst] at h; exact h
    have hcr1 : HasType env (Δ.push (substs rTy γ1)) (substs cr1 (upSubst γ1))
        (subst (lift (substs m1 (upSubst γ1)) 1 1) (.inr (lift (substs lTy γ1) 1 0) (lift (substs rTy γ1) 1 0) (.var 0))) := by
      have h := (defEq_reg hClosed ih6_up.tmEq).1
      simp only [substs, substs_subst, substs_lift1_c1, substs_lift1_up] at h; simp only [upSubst, consSubst] at h; exact h
    have hcl2 : HasType env (Δ.push (substs lTy γ2)) (substs cl2 (upSubst γ2))
        (subst (lift (substs m2 (upSubst γ2)) 1 1) (.inl (lift (substs lTy γ2) 1 0) (lift (substs rTy γ2) 1 0) (.var 0))) := by
      have h := ctxConv_hasType_push hClosed ih1.tmEq (defEq_reg hClosed ih5_up.tmEq).2
      have hsubL : substs (subst (lift m1 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) (upSubst γ1) =
          subst (lift (substs m1 (upSubst γ1)) 1 1) (.inl (lift (substs lTy γ1) 1 0) (lift (substs rTy γ1) 1 0) (.var 0)) := by
        simp only [substs, substs_subst, substs_lift1_c1, substs_lift1_up]; rfl
      rw [hsubL] at h
      have hwfL2 : CtxWF env (Δ.push (substs lTy γ2)) := .cons hwfΔ hL2
      have hm12' : DefEq env ((Δ.push (substs lTy γ2)).push (.sum (lift (substs lTy γ1) 1 0) (lift (substs rTy γ1) 1 0))) (.sort lm)
          (lift (substs m1 (upSubst γ1)) 1 1) (lift (substs m2 (upSubst γ2)) 1 1) := by
        simpa [substs, lift] using liftCong_ext_under1 hClosed (.push _ .zero) hwfL2 ih4_up.tmEq
      have hinl12 : DefEq env (Δ.push (substs lTy γ2)) (.sum (lift (substs lTy γ1) 1 0) (lift (substs rTy γ1) 1 0))
          (.inl (lift (substs lTy γ1) 1 0) (lift (substs rTy γ1) 1 0) (.var 0))
          (.inl (lift (substs lTy γ2) 1 0) (lift (substs rTy γ2) 1 0) (.var 0)) := by
        have hL12' : DefEq env (Δ.push (substs lTy γ2)) (.sort l1) (lift (substs lTy γ1) 1 0) (lift (substs lTy γ2) 1 0) := by
          simpa [substs, lift] using liftCong_ext hClosed (.push _ .zero) hwfL2 ih1.tmEq
        have hR12' : DefEq env (Δ.push (substs lTy γ2)) (.sort l2) (lift (substs rTy γ1) 1 0) (lift (substs rTy γ2) 1 0) := by
          simpa [substs, lift] using liftCong_ext hClosed (.push _ .zero) hwfL2 ih2.tmEq
        have hv0 : HasType env (Δ.push (substs lTy γ2)) (.var 0) (lift (substs lTy γ2) 1 0) := .var hwfL2 (ctx_lookup_push_zero _ _)
        have hv0' : HasType env (Δ.push (substs lTy γ2)) (.var 0) (lift (substs lTy γ1) 1 0) := .conv hv0 (.symm (.ofSort hL12'))
        exact .congInl (.refl hv0') (.inl (defEq_reg hClosed hL12').1 (defEq_reg hClosed hR12').1 hv0')
          (.conv (.inl (defEq_reg hClosed hL12').2 (defEq_reg hClosed hR12').2 hv0) (.symm (.ofSort (.congSum hL12' hR12'))))
      have hconv := substCong hClosed hm12' (isType_sort (hasType_ctxWF (defEq_reg hClosed hm12').1) lm) hinl12
      exact .conv h (.ofSort (by simpa [subst, substAt] using hconv))
    have hcr2 : HasType env (Δ.push (substs rTy γ2)) (substs cr2 (upSubst γ2))
        (subst (lift (substs m2 (upSubst γ2)) 1 1) (.inr (lift (substs lTy γ2) 1 0) (lift (substs rTy γ2) 1 0) (.var 0))) := by
      have h := ctxConv_hasType_push hClosed ih2.tmEq (defEq_reg hClosed ih6_up.tmEq).2
      have hsubR : substs (subst (lift m1 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) (upSubst γ1) =
          subst (lift (substs m1 (upSubst γ1)) 1 1) (.inr (lift (substs lTy γ1) 1 0) (lift (substs rTy γ1) 1 0) (.var 0)) := by
        simp only [substs, substs_subst, substs_lift1_c1, substs_lift1_up]; rfl
      rw [hsubR] at h
      have hwfR2 : CtxWF env (Δ.push (substs rTy γ2)) := .cons hwfΔ hR2
      have hm12' : DefEq env ((Δ.push (substs rTy γ2)).push (.sum (lift (substs lTy γ1) 1 0) (lift (substs rTy γ1) 1 0))) (.sort lm)
          (lift (substs m1 (upSubst γ1)) 1 1) (lift (substs m2 (upSubst γ2)) 1 1) := by
        simpa [substs, lift] using liftCong_ext_under1 hClosed (.push _ .zero) hwfR2 ih4_up.tmEq
      have hinr12 : DefEq env (Δ.push (substs rTy γ2)) (.sum (lift (substs lTy γ1) 1 0) (lift (substs rTy γ1) 1 0))
          (.inr (lift (substs lTy γ1) 1 0) (lift (substs rTy γ1) 1 0) (.var 0))
          (.inr (lift (substs lTy γ2) 1 0) (lift (substs rTy γ2) 1 0) (.var 0)) := by
        have hL12' : DefEq env (Δ.push (substs rTy γ2)) (.sort l1) (lift (substs lTy γ1) 1 0) (lift (substs lTy γ2) 1 0) := by
          simpa [substs, lift] using liftCong_ext hClosed (.push _ .zero) hwfR2 ih1.tmEq
        have hR12' : DefEq env (Δ.push (substs rTy γ2)) (.sort l2) (lift (substs rTy γ1) 1 0) (lift (substs rTy γ2) 1 0) := by
          simpa [substs, lift] using liftCong_ext hClosed (.push _ .zero) hwfR2 ih2.tmEq
        have hv0 : HasType env (Δ.push (substs rTy γ2)) (.var 0) (lift (substs rTy γ2) 1 0) := .var hwfR2 (ctx_lookup_push_zero _ _)
        have hv0' : HasType env (Δ.push (substs rTy γ2)) (.var 0) (lift (substs rTy γ1) 1 0) := .conv hv0 (.symm (.ofSort hR12'))
        exact .congInr (.refl hv0') (.inr (defEq_reg hClosed hL12').1 (defEq_reg hClosed hR12').1 hv0')
          (.conv (.inr (defEq_reg hClosed hL12').2 (defEq_reg hClosed hR12').2 hv0) (.symm (.ofSort (.congSum hL12' hR12'))))
      have hconv := substCong hClosed hm12' (isType_sort (hasType_ctxWF (defEq_reg hClosed hm12').1) lm) hinr12
      exact .conv h (.ofSort (by simpa [subst, substAt] using hconv))
    have hCaseEq' : DefEq env Δ (subst (substs m1 (upSubst γ1)) (substs s1 γ1))
        (.case (substs m1 (upSubst γ1)) (substs cl1 (upSubst γ1)) (substs cr1 (upSubst γ1)) (substs s1 γ1))
        (.case (substs m2 (upSubst γ2)) (substs cl2 (upSubst γ2)) (substs cr2 (upSubst γ2)) (substs s2 γ2)) := by
      simpa [substs, substs_subst] using hCaseEq
    refine ⟨htyEq, hRTy, hCaseEq, ?_⟩
    rw [substs_subst]
    refine fund_case_aux hClosed hSub hL1 hR1 hL2 hR2 hpL hpR (.ofSort ih1.tmEq) (.ofSort ih2.tmEq) hRL hRR ih3.tyEq ih3.relTy
      hm1 hm2 hcl1 hcl2 hcr1 hcr2 ih3.tmEq hps ih3.relTm hCaseEq'
      (fun {Δ' ρ' γ1' γ2'} hSub' => ?_) (fun hSub' => ?_) (fun hSub' => ?_)
    · have ihm' := fund_defEq_prefix hWT hP hCR h4 hSub'
      have hp' : pTy (eval env ρ' m1) = eval env ρ' m1 := by
        have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h4) hSub'.envSat).1
        simpa [eval, evalHom, ContHom.const, pD_sort] using h
      exact ⟨hp', .ofSort ihm'.tmEq, (relTmInf_iff_relTyInf_of_pTy hp').mp ihm'.relTm⟩
    · have ihcl' := fund_defEq_prefix hWT hP hCR h5 hSub'
      exact ⟨(eval_sound_defEq hClosed (envPrefix_defEq hP h5) hSub'.envSat).1, ihcl'.tmEq, ihcl'.relTm⟩
    · have ihcr' := fund_defEq_prefix hWT hP hCR h6 hSub'
      exact ⟨(eval_sound_defEq hClosed (envPrefix_defEq hP h6) hSub'.envSat).1, ihcr'.tmEq, ihcr'.relTm⟩
  | @DefEq.congElimNat _ _ m1 b1 st1 s1 m2 b2 st2 s2 lm h1 h2 h3 h4 h5 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_defEq_prefix hWT hP hCR h1 hSub
    have ih1_r := fund_defEq_prefix hWT hP hCR h1 (hSub.right_refl hClosed)
    have ih3 := fund_defEq_prefix hWT hP hCR h3 hSub
    have hps := (eval_sound_defEq hClosed (envPrefix_defEq hP h1) hSub.envSat).1
    have hs1_12 : DefEq env Δ .nat (substs s1 γ1) (substs s1 γ2) := .trans ih1.tmEq (.symm ih1_r.tmEq)
    have hRs1_12 : RelTmInf env Δ .nat (substs s1 γ1) (substs s1 γ2) (eval env ρ s1) :=
      relTmInf_trans hClosed hps (relTyInf_left_refl hClosed pTy_nat ih1.relTy) ih1.tmEq (.symm ih1_r.tmEq) ih1.relTm
        (relTmInf_symm hClosed pTy_nat hps (relTyInf_left_refl hClosed pTy_nat ih1.relTy) ih1_r.tmEq ih1_r.relTm)
    have hSubS : RelSubst env Δ (Γ.push .nat) (consEnv (eval env ρ s1) ρ)
        (consSubst (substs s1 γ1) γ1) (consSubst (substs s1 γ2) γ2) :=
      .cons hSub pTy_nat ih1.tyEq ih1.relTy hs1_12 hps hRs1_12
    have ih2_l := fund_defEq_prefix hWT hP hCR h2 hSubS
    have ih2_r := fund_defEq_prefix hWT hP hCR h2 (hSubS.right_refl hClosed)
    have hpMs : pTy (eval env (consEnv (eval env ρ s1) ρ) m1) = eval env (consEnv (eval env ρ s1) ρ) m1 := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h2) hSubS.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have htyEq : DefEqTy env Δ (substs (subst m1 s1) γ1) (substs (subst m1 s1) γ2) := by
      rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact .ofSort (.trans ih2_l.tmEq (.symm ih2_r.tmEq))
    have hRTy : RelTyInf env Δ (substs (subst m1 s1) γ1) (substs (subst m1 s1) γ2) (eval env ρ (subst m1 s1)) := by
      rw [show eval env ρ (subst m1 s1) = eval env (consEnv (eval env ρ s1) ρ) m1 from eval_subst m1 s1 (deltaInf env) ρ,
          substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact relTyInf_trans hClosed hpMs ((relTmInf_iff_relTyInf_of_pTy hpMs).mp ih2_l.relTm)
        (relTyInf_symm hClosed hpMs ((relTmInf_iff_relTyInf_of_pTy hpMs).mp ih2_r.relTm))
    have hElimEq := substs_defEq hClosed hSub.substConv (envPrefix_defEq hP (.congElimNat h1 h2 h3 h4 h5))
      (subst_hasType hClosed (defEq_reg hClosed (envPrefix_defEq hP h2)).1 (defEq_reg hClosed (envPrefix_defEq hP h1)).1).isType
    have hUpN := hSub.up hClosed (A := .nat) pTy_nat (.nat hwfΔ) ih1.tyEq ih1.relTy
    have ih2_up := fund_defEq_prefix hWT hP hCR h2 hUpN
    have ih2_up_r := fund_defEq_prefix hWT hP hCR h2 (hUpN.right_refl hClosed)
    have ⟨hm1, hm2⟩ := defEq_reg hClosed ih2_up.tmEq
    have hpM_up : pTy (eval env (consEnv botD ρ) m1) = eval env (consEnv botD ρ) m1 := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h2) hUpN.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hm1_12_up : DefEq env (Δ.push .nat) (.sort lm) (substs m1 (upSubst γ1)) (substs m1 (upSubst γ2)) :=
      .trans ih2_up.tmEq (.symm ih2_up_r.tmEq)
    have hRm1_12_up := relTyInf_trans hClosed hpM_up ((relTmInf_iff_relTyInf_of_pTy hpM_up).mp ih2_up.relTm)
      (relTyInf_symm hClosed hpM_up ((relTmInf_iff_relTyInf_of_pTy hpM_up).mp ih2_up_r.relTm))
    have hUpNM := hUpN.up hClosed hpM_up hm1 (.ofSort hm1_12_up) hRm1_12_up
    have ih4_up := fund_defEq_prefix hWT hP hCR h4 hUpNM
    have hstTyL : ∀ m γ, substs (subst (lift m 2 1) (.succ (.var 1))) (upSubst (upSubst γ)) =
        subst (lift (substs m (upSubst γ)) 2 1) (.succ (.var 1)) := fun m γ => by
      rw [substs_subst, substs_lift, lift_substs]
      simp only [substs, upSubst]
      congr 1; apply substs_ext; intro i
      cases i with
      | zero => simp [consSubst, liftSubstAt, lift]
      | succ j =>
        simp only [consSubst, liftSubst, liftSubstAt, ge_iff_le, Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte]
        rw [lift_lift (γ j) 1 1 0 0 (by omega) (by omega),
            lift_lift (γ j) 2 1 0 0 (by omega) (by omega),
            lift_lift (γ j) 1 2 0 1 (by omega) (by omega),
            show 1 + 2 = 2 + 1 by omega]
    have hstEq := ih4_up.tmEq; rw [hstTyL m1 γ1] at hstEq
    have hst1 := (defEq_reg hClosed hstEq).1
    have hst2 : HasType env ((Δ.push .nat).push (substs m2 (upSubst γ2))) (substs st2 (upSubst (upSubst γ2)))
        (subst (lift (substs m2 (upSubst γ2)) 2 1) (.succ (.var 1))) := by
      have h := ctxConv_hasType_push hClosed ih2_up.tmEq (defEq_reg hClosed hstEq).2
      have hwf2 : CtxWF env ((Δ.push .nat).push (substs m2 (upSubst γ2))) := .cons (.cons hwfΔ (.nat hwfΔ)) hm2
      have hm12' : DefEq env (((Δ.push .nat).push (substs m2 (upSubst γ2))).push .nat) (.sort lm)
          (lift (substs m1 (upSubst γ1)) 2 1) (lift (substs m2 (upSubst γ2)) 2 1) := by
        simpa [substs, lift] using liftCong_ext_under1 hClosed (.push _ (.push _ .zero)) hwf2 ih2_up.tmEq
      have hv1 : HasType env ((Δ.push .nat).push (substs m2 (upSubst γ2))) (.var 1) .nat := by
        have hlk : Ctx.lookup ((Δ.push .nat).push (substs m2 (upSubst γ2))) 1 = some (.nat : Expr) := by
          simp [ctx_lookup_push_succ, ctx_lookup_push_zero, lift]
        exact .var hwf2 hlk
      have hconv := subst_defEq hClosed hm12' (.succ hv1)
      exact .conv h (.ofSort (by simpa [subst, substAt, substs] using hconv))
    have hbEq : DefEq env Δ (subst (substs m1 (upSubst γ1)) .zero) (substs b1 γ1) (substs b2 γ2) := by
      simpa [substs, substs_subst] using ih3.tmEq
    have hb1 := (defEq_reg hClosed hbEq).1
    have hb2 : HasType env Δ (substs b2 γ2) (subst (substs m2 (upSubst γ2)) .zero) := by
      have hconv := subst_defEq hClosed ih2_up.tmEq (.zero hwfΔ)
      exact .conv (defEq_reg hClosed hbEq).2 (.ofSort (by simpa [subst, substAt, substs] using hconv))
    have hRb : RelTmInf env Δ (subst (substs m1 (upSubst γ1)) .zero) (substs b1 γ1) (substs b2 γ2) (eval env ρ b1) := by
      simpa [substs, substs_subst] using ih3.relTm
    refine ⟨htyEq, hRTy, hElimEq, ?_⟩
    rw [substs_subst]
    refine fund_elimNat_aux hClosed hSub hm1 hm2 ih2_up.tmEq hb1 hb2 hbEq hst1 hst2 hstEq
      (eval_sound_defEq hClosed (envPrefix_defEq hP h3) hSub.envSat).1
      (fun hρ' => (eval_sound_defEq hClosed (envPrefix_defEq hP h4) hρ').1)
      hRb ih1.tmEq hps ih1.relTm (fun {Δ' ρ' γ1' γ2'} hSub' => ?_) (fun hSub' => ?_)
    · have ihm' := fund_defEq_prefix hWT hP hCR h2 hSub'
      have hp' : pTy (eval env ρ' m1) = eval env ρ' m1 := by
        have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h2) hSub'.envSat).1
        simpa [eval, evalHom, ContHom.const, pD_sort] using h
      exact ⟨hp', .ofSort ihm'.tmEq, (relTmInf_iff_relTyInf_of_pTy hp').mp ihm'.relTm⟩
    · have ihst' := fund_defEq_prefix hWT hP hCR h4 hSub'
      exact ⟨(eval_sound_defEq hClosed (envPrefix_defEq hP h4) hSub'.envSat).1, ihst'.tmEq, ihst'.relTm⟩
  | @DefEq.congJ _ _ m1 c1 eq1 m2 c2 eq2 aTy lhs rhs la lm h1 h2 h3 h4 h5 h6 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih2 := fund_hasType_prefix hWT hP hCR h2 hSub
    have ih3 := fund_defEq_prefix hWT hP hCR h3 hSub
    have ih3_r := fund_defEq_prefix hWT hP hCR h3 (hSub.right_refl hClosed)
    have ih5 := fund_defEq_prefix hWT hP hCR h5 hSub
    obtain ⟨a1, l1, r1, a2, l2, r2, hr1, hr2, _, _, hlhsEq, hrhsEq, hRA, hRlhs, hRrhs⟩ := relTyInf_id_iff.mp ih3.relTy
    have hdet1 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr1.1 (.refl _)
    have hdet2 := reduces_det (fun _ h => by cases h) (fun _ h => by cases h) hr2.1 (.refl _)
    injection hdet1 with ha1 hl1 hrr1; subst ha1; subst hl1; subst hrr1
    injection hdet2 with ha2 hl2 hrr2; subst ha2; subst hl2; subst hrr2
    have hpA : pTy (eval env ρ aTy) = eval env ρ aTy := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hpId := eval_defEq_pTy hWT (envPrefix_defEq hP h3) hSub.envSat
    have hplhs := eval_sound_hasType hClosed (envPrefix_hasType hP h2) hSub.envSat
    have hprhs : pD (eval env ρ aTy) (eval env ρ rhs) = eval env ρ rhs := by
      have hIdUnf : pTy (idD (eval env ρ aTy) (eval env ρ lhs) (eval env ρ rhs)) =
          idD (eval env ρ aTy) (eval env ρ lhs) (eval env ρ rhs) := hpId
      rw [pTy_id] at hIdUnf
      have h := congrArg (fun d => match unfoldD d with | .tri .id _ _ z => z | _ => botD) hIdUnf
      simp only [idD, unfold_fold, hpA] at h; exact h
    have hpeq := (eval_sound_defEq hClosed (envPrefix_defEq hP h3) hSub.envSat).1
    have ⟨hA1, hA2⟩ := defEq_reg hClosed ih1.tmEq
    have heq1_12 : DefEq env Δ (.id (substs aTy γ1) (substs lhs γ1) (substs rhs γ1)) (substs eq1 γ1) (substs eq1 γ2) :=
      .trans ih3.tmEq (.symm (.conv ih3_r.tmEq (.symm ih3.tyEq)))
    have hReq1_12 : RelTmInf env Δ (.id (substs aTy γ1) (substs lhs γ1) (substs rhs γ1)) (substs eq1 γ1) (substs eq1 γ2) (eval env ρ eq1) :=
      relTmInf_trans hClosed hpeq (relTyInf_left_refl hClosed hpId ih3.relTy) ih3.tmEq
        (.symm (.conv ih3_r.tmEq (.symm ih3.tyEq))) ih3.relTm
        (relTmInf_symm hClosed hpId hpeq (relTyInf_left_refl hClosed hpId ih3.relTy)
          (.conv ih3_r.tmEq (.symm ih3.tyEq))
          (relTmInf_conv hClosed hpId hpeq (relTyInf_symm hClosed hpId ih3.relTy) ih3_r.tmEq ih3_r.relTm))
    have hSub1 : RelSubst env Δ (Γ.push aTy) (consEnv (eval env ρ rhs) ρ)
        (consSubst (substs rhs γ1) γ1) (consSubst (substs rhs γ2) γ2) :=
      .cons hSub hpA (.ofSort ih1.tmEq) hRA hrhsEq hprhs hRrhs
    have hIdL : eval env (consEnv (eval env ρ rhs) ρ) (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) =
        eval env ρ (.id aTy lhs rhs) := by
      change idD (eval env (consEnv (eval env ρ rhs) ρ) (lift aTy 1 0))
        (eval env (consEnv (eval env ρ rhs) ρ) (lift lhs 1 0)) (eval env ρ rhs) = _
      unfold eval; rw [eval_lift1, eval_lift1]; rfl
    have hSub2 : RelSubst env Δ ((Γ.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)))
        (consEnv (eval env ρ eq1) (consEnv (eval env ρ rhs) ρ))
        (consSubst (substs eq1 γ1) (consSubst (substs rhs γ1) γ1))
        (consSubst (substs eq1 γ2) (consSubst (substs rhs γ2) γ2)) := by
      refine .cons hSub1 (by rw [hIdL]; exact hpId) ?_ ?_ ?_ (by rw [hIdL]; exact hpeq) ?_
      · simp only [substs, substs_lift1_cons, consSubst]; exact ih3.tyEq
      · rw [hIdL]; simp only [substs, substs_lift1_cons, consSubst]; exact ih3.relTy
      · simp only [substs, substs_lift1_cons, consSubst]; exact heq1_12
      · simp only [substs, substs_lift1_cons, consSubst]; exact hReq1_12
    have ih4_l := fund_defEq_prefix hWT hP hCR h4 hSub2
    have ih4_r := fund_defEq_prefix hWT hP hCR h4 (hSub2.right_refl hClosed)
    have hpMs : pTy (eval env (consEnv (eval env ρ eq1) (consEnv (eval env ρ rhs) ρ)) m1) =
        eval env (consEnv (eval env ρ eq1) (consEnv (eval env ρ rhs) ρ)) m1 := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h4) hSub2.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have htyEq : DefEqTy env Δ (substs (subst2 m1 rhs eq1) γ1) (substs (subst2 m1 rhs eq1) γ2) := by
      rw [substs_subst2, substs_subst2, subst2_substs_up2, subst2_substs_up2]
      exact .ofSort (.trans ih4_l.tmEq (.symm ih4_r.tmEq))
    have hRTy : RelTyInf env Δ (substs (subst2 m1 rhs eq1) γ1) (substs (subst2 m1 rhs eq1) γ2) (eval env ρ (subst2 m1 rhs eq1)) := by
      rw [show eval env ρ (subst2 m1 rhs eq1) = eval env (consEnv (eval env ρ eq1) (consEnv (eval env ρ rhs) ρ)) m1 from
            eval_subst2 m1 rhs eq1 (deltaInf env) ρ,
          substs_subst2, substs_subst2, subst2_substs_up2, subst2_substs_up2]
      exact relTyInf_trans hClosed hpMs ((relTmInf_iff_relTyInf_of_pTy hpMs).mp ih4_l.relTm)
        (relTyInf_symm hClosed hpMs ((relTmInf_iff_relTyInf_of_pTy hpMs).mp ih4_r.relTm))
    have hUpA := hSub.up hClosed hpA hA1 (.ofSort ih1.tmEq) hRA
    have hwfA : CtxWF env (Δ.push (substs aTy γ1)) := .cons hwfΔ hA1
    have hIdUpTy : HasType env (Δ.push (substs aTy γ1))
        (.id (lift (substs aTy γ1) 1 0) (lift (substs lhs γ1) 1 0) (.var 0)) (.sort la) :=
      .id (by simpa [substs, lift] using weaken_ext hClosed (.push _ .zero) hwfA hA1)
        (weaken_ext hClosed (.push _ .zero) hwfA (defEq_reg hClosed ih2.tmEq).1) (.var hwfA (ctx_lookup_push_zero _ _))
    have hIdUpEq : DefEq env (Δ.push (substs aTy γ1)) (.sort la)
        (substs (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) (upSubst γ1))
        (substs (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) (upSubst γ2)) := by
      simp only [substs, substs_lift1_up]; simp only [upSubst, consSubst]
      exact .congId (by simpa [substs, lift] using liftCong_ext hClosed (.push _ .zero) hwfA ih1.tmEq)
        (liftCong_ext hClosed (.push _ .zero) hwfA ih2.tmEq) (.refl (.var hwfA (ctx_lookup_push_zero _ _)))
    have hIdUpEq' : DefEq env (Δ.push (substs aTy γ1)) (.sort la)
        (.id (lift (substs aTy γ1) 1 0) (lift (substs lhs γ1) 1 0) (.var 0))
        (.id (lift (substs aTy γ2) 1 0) (lift (substs lhs γ2) 1 0) (.var 0)) := by
      have h := hIdUpEq
      simp only [substs, substs_lift1_up] at h; simp only [upSubst, consSubst] at h; exact h
    have hIdUpRel : RelTyInf env (Δ.push (substs aTy γ1))
        (substs (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) (upSubst γ1))
        (substs (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) (upSubst γ2))
        (eval env (consEnv botD ρ) (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0))) := by
      change RelTyInf env _ _ _ (idD (eval env (consEnv botD ρ) (lift aTy 1 0))
        (eval env (consEnv botD ρ) (lift lhs 1 0)) botD)
      have hevA : eval env (consEnv botD ρ) (lift aTy 1 0) = eval env ρ aTy := eval_lift1 aTy (deltaInf env) botD ρ
      have hevL : eval env (consEnv botD ρ) (lift lhs 1 0) = eval env ρ lhs := eval_lift1 lhs (deltaInf env) botD ρ
      rw [hevA, hevL]; simp only [substs, substs_lift1_up]; simp only [upSubst, consSubst]
      exact relTyInf_id_iff.mpr ⟨_, _, _, _, _, _,
        ⟨.refl _, (DefEqTy.ofSort hIdUpEq').isType_left⟩, ⟨.refl _, (DefEqTy.ofSort hIdUpEq').isType_right⟩,
        .ofSort hIdUpEq', .ofSort (by simpa [substs, lift] using liftCong_ext hClosed (.push _ .zero) hwfA ih1.tmEq),
        liftCong_ext hClosed (.push _ .zero) hwfA ih2.tmEq, .refl (.var hwfA (ctx_lookup_push_zero _ _)),
        relTyInf_weaken hClosed (.push _ .zero) hwfA hRA,
        relTmInf_weaken hClosed (.push _ .zero) hwfA hRlhs, relTmInf_bot _ _ _ _ _⟩
    have hpIdUp : pTy (eval env (consEnv botD ρ) (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0))) =
        eval env (consEnv botD ρ) (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) := by
      change pTy (idD (eval env (consEnv botD ρ) (lift aTy 1 0))
        (eval env (consEnv botD ρ) (lift lhs 1 0)) botD) =
        idD (eval env (consEnv botD ρ) (lift aTy 1 0))
        (eval env (consEnv botD ρ) (lift lhs 1 0)) botD
      have hevA : eval env (consEnv botD ρ) (lift aTy 1 0) = eval env ρ aTy := eval_lift1 aTy (deltaInf env) botD ρ
      have hevL : eval env (consEnv botD ρ) (lift lhs 1 0) = eval env ρ lhs := eval_lift1 lhs (deltaInf env) botD ρ
      rw [hevA, hevL, pTy_id, hpA, hplhs, pD_bot_right]
    have hUp2 := hUpA.up hClosed hpIdUp
      (by simp only [substs, substs_lift1_up]; simp only [upSubst, consSubst]; exact hIdUpTy) (.ofSort hIdUpEq) hIdUpRel
    have ih4_up := fund_defEq_prefix hWT hP hCR h4 hUp2
    have hmEq : DefEq env ((Δ.push (substs aTy γ1)).push (.id (lift (substs aTy γ1) 1 0) (lift (substs lhs γ1) 1 0) (.var 0)))
        (.sort lm) (substs m1 (upSubst (upSubst γ1))) (substs m2 (upSubst (upSubst γ2))) := by
      have h := ih4_up.tmEq
      simp only [substs, substs_lift1_up] at h; simp only [upSubst, consSubst] at h; exact h
    have hm1 := (defEq_reg hClosed hmEq).1
    have hm2 : HasType env ((Δ.push (substs aTy γ2)).push (.id (lift (substs aTy γ2) 1 0) (lift (substs lhs γ2) 1 0) (.var 0)))
        (substs m2 (upSubst (upSubst γ2))) (.sort lm) := by
      have hId2_1 : DefEq env (Δ.push (substs aTy γ2)) (.sort la)
          (.id (lift (substs aTy γ2) 1 0) (lift (substs lhs γ2) 1 0) (.var 0))
          (.id (lift (substs aTy γ1) 1 0) (lift (substs lhs γ1) 1 0) (.var 0)) :=
        ctxConv_defEq_push hClosed ih1.tmEq (.symm hIdUpEq')
      have hctx : CtxDefEq env ((Δ.push (substs aTy γ2)).push (.id (lift (substs aTy γ2) 1 0) (lift (substs lhs γ2) 1 0) (.var 0)))
          ((Δ.push (substs aTy γ1)).push (.id (lift (substs aTy γ1) 1 0) (lift (substs lhs γ1) 1 0) (.var 0))) :=
        .push (.push (.refl Δ) hA2 (.symm ih1.tmEq)) (defEq_reg hClosed hId2_1).1 hId2_1
      exact ctxConv_hasType hClosed hctx (defEq_reg hClosed hmEq).2
    have hbEq : DefEq env Δ (subst2 (substs m1 (upSubst (upSubst γ1))) (substs lhs γ1) (.refl (substs aTy γ1) (substs lhs γ1)))
        (substs c1 γ1) (substs c2 γ2) := by simpa [substs, substs_subst2] using ih5.tmEq
    have hb1 := (defEq_reg hClosed hbEq).1
    have hb2 : HasType env Δ (substs c2 γ2)
        (subst2 (substs m2 (upSubst (upSubst γ2))) (substs lhs γ2) (.refl (substs aTy γ2) (substs lhs γ2))) := by
      have hSubLhs : SubstConv env Δ (Γ.push aTy) (consSubst (substs lhs γ1) γ1) (consSubst (substs lhs γ2) γ2) :=
        .cons hSub.substConv ih2.tmEq
      have hSubRefl : SubstConv env Δ ((Γ.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)))
          (consSubst (.refl (substs aTy γ1) (substs lhs γ1)) (consSubst (substs lhs γ1) γ1))
          (consSubst (.refl (substs aTy γ2) (substs lhs γ2)) (consSubst (substs lhs γ2) γ2)) :=
        .cons hSubLhs (by
          simp only [substs, substs_lift1_cons, consSubst]
          exact .congRefl ih2.tmEq (.refl hA1 (defEq_reg hClosed ih2.tmEq).1)
            (.conv (.refl hA2 (.conv (defEq_reg hClosed ih2.tmEq).2 (.ofSort ih1.tmEq))) (.symm (.ofSort (.congId ih1.tmEq ih2.tmEq ih2.tmEq)))))
      have hconv := substs_defEq hClosed hSubRefl (envPrefix_defEq hP h4) (isType_sort (defEq_ctxWF (envPrefix_defEq hP h4)) lm)
      simp only [substs] at hconv
      rw [← subst2_substs_up2, ← subst2_substs_up2] at hconv
      exact .conv (defEq_reg hClosed hbEq).2 (.ofSort hconv)
    have hRb : RelTmInf env Δ (subst2 (substs m1 (upSubst (upSubst γ1))) (substs lhs γ1) (.refl (substs aTy γ1) (substs lhs γ1)))
        (substs c1 γ1) (substs c2 γ2) (eval env ρ c1) := by simpa [substs, substs_subst2] using ih5.relTm
    have hJ2 : HasType env Δ (.j (substs m2 (upSubst (upSubst γ2))) (substs c2 γ2) (substs eq2 γ2))
        (subst2 (substs m1 (upSubst (upSubst γ1))) (substs rhs γ1) (substs eq1 γ1)) := by
      have h := substs_hasType hClosed (hSub.right_refl hClosed).substConv (envPrefix_hasType hP h6)
      exact .conv (by simpa [substs, substs_subst2] using h) (.symm (by simpa [substs_subst2] using htyEq))
    have hJEq : DefEq env Δ (subst2 (substs m1 (upSubst (upSubst γ1))) (substs rhs γ1) (substs eq1 γ1))
        (.j (substs m1 (upSubst (upSubst γ1))) (substs c1 γ1) (substs eq1 γ1))
        (.j (substs m2 (upSubst (upSubst γ2))) (substs c2 γ2) (substs eq2 γ2)) :=
      .congJ hA1 (defEq_reg hClosed ih2.tmEq).1 ih3.tmEq hmEq hbEq hJ2
    refine ⟨htyEq, hRTy, by rw [substs_subst2]; exact hJEq, ?_⟩
    rw [substs_subst2]
    refine fund_j_aux hClosed hSub hA1 hA2 ih1.tmEq hpA hRA hlhsEq hplhs hRlhs hrhsEq
      hm1 hm2 hb1 hb2 hbEq hRb ih3.tmEq hpeq ih3.relTm hJEq fun {Δ' ρ' γ1' γ2'} hSub' => ?_
    have ihm' := fund_defEq_prefix hWT hP hCR h4 hSub'
    have hp' : pTy (eval env ρ' m1) = eval env ρ' m1 := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h4) hSub'.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    exact ⟨hp', .ofSort ihm'.tmEq, (relTmInf_iff_relTyInf_of_pTy hp').mp ihm'.relTm⟩
  | @DefEq.congElimW _ _ m1 st1 s1 m2 st2 s2 shape pos l1 l2 lm h1 h2 h3 h4 h5 h6 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih3 := fund_defEq_prefix hWT hP hCR h3 hSub
    have ih3_r := fund_defEq_prefix hWT hP hCR h3 (hSub.right_refl hClosed)
    have hpSh : pTy (eval env ρ shape) = eval env ρ shape := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hRSh := (relTmInf_iff_relTyInf_of_pTy hpSh).mp ih1.relTm
    have ⟨hSh1, hSh2⟩ := defEq_reg hClosed ih1.tmEq
    have hUpSh := hSub.up hClosed hpSh hSh1 (.ofSort ih1.tmEq) hRSh
    have ih2_up := fund_hasType_prefix hWT hP hCR h2 hUpSh
    have ⟨hPos1, _⟩ := defEq_reg hClosed ih2_up.tmEq
    have hPos2 : HasType env (Δ.push (substs shape γ2)) (substs pos (upSubst γ2)) (.sort l2) :=
      ctxConv_hasType_push hClosed ih1.tmEq (defEq_reg hClosed ih2_up.tmEq).2
    have hpW := eval_defEq_pTy hWT (envPrefix_defEq hP h3) hSub.envSat
    have hps := (eval_sound_defEq hClosed (envPrefix_defEq hP h3) hSub.envSat).1
    have hs1_12 : DefEq env Δ (.w (substs shape γ1) (substs pos (upSubst γ1))) (substs s1 γ1) (substs s1 γ2) :=
      .trans ih3.tmEq (.symm (.conv ih3_r.tmEq (.symm ih3.tyEq)))
    have hRs1_12 : RelTmInf env Δ (.w (substs shape γ1) (substs pos (upSubst γ1))) (substs s1 γ1) (substs s1 γ2) (eval env ρ s1) :=
      relTmInf_trans hClosed hps (relTyInf_left_refl hClosed hpW ih3.relTy) ih3.tmEq
        (.symm (.conv ih3_r.tmEq (.symm ih3.tyEq))) ih3.relTm
        (relTmInf_symm hClosed hpW hps (relTyInf_left_refl hClosed hpW ih3.relTy)
          (.conv ih3_r.tmEq (.symm ih3.tyEq))
          (relTmInf_conv hClosed hpW hps (relTyInf_symm hClosed hpW ih3.relTy) ih3_r.tmEq ih3_r.relTm))
    have hSubS : RelSubst env Δ (Γ.push (.w shape pos)) (consEnv (eval env ρ s1) ρ)
        (consSubst (substs s1 γ1) γ1) (consSubst (substs s1 γ2) γ2) :=
      .cons hSub hpW ih3.tyEq ih3.relTy hs1_12 hps hRs1_12
    have ih4_l := fund_defEq_prefix hWT hP hCR h4 hSubS
    have ih4_r := fund_defEq_prefix hWT hP hCR h4 (hSubS.right_refl hClosed)
    have hpMs : pTy (eval env (consEnv (eval env ρ s1) ρ) m1) = eval env (consEnv (eval env ρ s1) ρ) m1 := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h4) hSubS.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have htyEq : DefEqTy env Δ (substs (subst m1 s1) γ1) (substs (subst m1 s1) γ2) := by
      rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact .ofSort (.trans ih4_l.tmEq (.symm ih4_r.tmEq))
    have hRTy : RelTyInf env Δ (substs (subst m1 s1) γ1) (substs (subst m1 s1) γ2) (eval env ρ (subst m1 s1)) := by
      rw [show eval env ρ (subst m1 s1) = eval env (consEnv (eval env ρ s1) ρ) m1 from eval_subst m1 s1 (deltaInf env) ρ,
          substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact relTyInf_trans hClosed hpMs ((relTmInf_iff_relTyInf_of_pTy hpMs).mp ih4_l.relTm)
        (relTyInf_symm hClosed hpMs ((relTmInf_iff_relTyInf_of_pTy hpMs).mp ih4_r.relTm))
    have hElimEq := substs_defEq hClosed hSub.substConv (envPrefix_defEq hP (.congElimW h1 h2 h3 h4 h5 h6))
      (subst_hasType hClosed (defEq_reg hClosed (envPrefix_defEq hP h4)).1 (defEq_reg hClosed (envPrefix_defEq hP h3)).1).isType
    have hUpW := hSub.up hClosed hpW (.w hSh1 hPos1) ih3.tyEq ih3.relTy
    have ih4_up := fund_defEq_prefix hWT hP hCR h4 hUpW
    have ih4_up_r := fund_defEq_prefix hWT hP hCR h4 (hUpW.right_refl hClosed)
    have hm1 := (defEq_reg hClosed ih4_up.tmEq).1
    have hWEq12 : DefEq env Δ (.sort (max l1 l2)) (.w (substs shape γ1) (substs pos (upSubst γ1)))
        (.w (substs shape γ2) (substs pos (upSubst γ2))) :=
      .congW ih1.tmEq ih2_up.tmEq hPos2
    have hm2 : HasType env (Δ.push (.w (substs shape γ2) (substs pos (upSubst γ2)))) (substs m2 (upSubst γ2)) (.sort lm) :=
      ctxConv_hasType_push hClosed hWEq12 (defEq_reg hClosed ih4_up.tmEq).2
    have hm1_12 : DefEq env (Δ.push (.w (substs shape γ1) (substs pos (upSubst γ1)))) (.sort lm)
        (substs m1 (upSubst γ1)) (substs m1 (upSubst γ2)) :=
      .trans ih4_up.tmEq (.symm ih4_up_r.tmEq)
    have hm1_2 : HasType env (Δ.push (.w (substs shape γ2) (substs pos (upSubst γ2)))) (substs m1 (upSubst γ2)) (.sort lm) :=
      ctxConv_hasType_push hClosed hWEq12 (defEq_reg hClosed hm1_12).2
    have ⟨hwf2, ⟨_, hT3⟩⟩ := ctxWF_push_inv (defEq_ctxWF (envPrefix_defEq hP h5))
    have ⟨hwf1, ⟨_, hT2⟩⟩ := ctxWF_push_inv hwf2
    have ⟨_, ⟨_, hT1⟩⟩ := ctxWF_push_inv hwf1
    have hUpSt := ((hSub.substConv.up hClosed hT1).up hClosed hT2).up hClosed hT3
    have hstIsTy := isType_elimW_st_ty hClosed (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)
      (defEq_reg hClosed (envPrefix_defEq hP h4)).1 (defEq_ctxWF (envPrefix_defEq hP h5))
    have hstEq_raw := substs_defEq hClosed hUpSt (envPrefix_defEq hP h5) hstIsTy
    rw [substs_elimW_ctx2, substs_elimW_ctx3, substs_elimW_st_ty] at hstEq_raw
    have hst1 := (defEq_reg hClosed hstEq_raw).1
    have hst2_raw := elimW_st_conv_right hClosed ih1.tmEq ih2_up.tmEq ih4_up.tmEq (defEq_reg hClosed hstEq_raw).2
    refine ⟨htyEq, hRTy, hElimEq, ?_⟩
    rw [substs_subst]
    refine fund_elimW_aux hClosed hSub hSh1 hSh2 ih1.tmEq hPos1 hPos2 ih2_up.tmEq hpSh hpW hRSh ih3.relTy
      hm1 hm2 ih4_up.tmEq hm1_12 hm1_2
      (fun hρ' => by
        have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h4) hρ').1
        simpa [eval, evalHom, ContHom.const, pD_sort] using h)
      hst1 hst2_raw hstEq_raw
      (fun hρ' => (eval_sound_defEq hClosed (envPrefix_defEq hP h5) hρ').1)
      ih3.tmEq hps ih3.relTm (fun {Δ' ρ' γ1' γ2'} hSub' => ?_) (fun hSub' => ?_)
    · have ihm' := fund_defEq_prefix hWT hP hCR h4 hSub'
      have hp' : pTy (eval env ρ' m1) = eval env ρ' m1 := by
        have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h4) hSub'.envSat).1
        simpa [eval, evalHom, ContHom.const, pD_sort] using h
      exact ⟨hp', .ofSort ihm'.tmEq, (relTmInf_iff_relTyInf_of_pTy hp').mp ihm'.relTm⟩
    · have ihst' := fund_defEq_prefix hWT hP hCR h5 hSub'
      exact ⟨(eval_sound_defEq hClosed (envPrefix_defEq hP h5) hSub'.envSat).1, ihst'.tmEq, ihst'.relTm⟩
  | @DefEq.congElimWf _ _ l m1 st1 s1 m2 st2 s2 shape arity lm hl h1 h2 h3 h4 h5 h6 => by
    have hClosed := hWT.envClosed
    have hwfΔ := hSub.ctxWF_target
    have ih1 := fund_hasType_prefix hWT hP hCR h1 hSub
    have ih3 := fund_defEq_prefix hWT hP hCR h3 hSub
    have ih3_r := fund_defEq_prefix hWT hP hCR h3 (hSub.right_refl hClosed)
    have hpSh : pTy (eval env ρ shape) = eval env ρ shape := by
      have h := eval_sound_hasType hClosed (envPrefix_hasType hP h1) hSub.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hRSh := (relTmInf_iff_relTyInf_of_pTy hpSh).mp ih1.relTm
    have ⟨hSh1, _⟩ := defEq_reg hClosed ih1.tmEq
    have hUpSh := hSub.up hClosed hpSh hSh1 (.ofSort ih1.tmEq) hRSh
    have ih2_up := fund_hasType_prefix hWT hP hCR h2 hUpSh
    have hAr2 : HasType env (Δ.push (substs shape γ2)) (substs arity (upSubst γ2)) .nat :=
      ctxConv_hasType_push hClosed ih1.tmEq (defEq_reg hClosed ih2_up.tmEq).2
    have hpWf := eval_defEq_pTy hWT (envPrefix_defEq hP h3) hSub.envSat
    have hps := (eval_sound_defEq hClosed (envPrefix_defEq hP h3) hSub.envSat).1
    have hs1_12 : DefEq env Δ (.wf l (substs shape γ1) (substs arity (upSubst γ1))) (substs s1 γ1) (substs s1 γ2) :=
      .trans ih3.tmEq (.symm (.conv ih3_r.tmEq (.symm ih3.tyEq)))
    have hRs1_12 : RelTmInf env Δ (.wf l (substs shape γ1) (substs arity (upSubst γ1))) (substs s1 γ1) (substs s1 γ2) (eval env ρ s1) :=
      relTmInf_trans hClosed hps (relTyInf_left_refl hClosed hpWf ih3.relTy) ih3.tmEq
        (.symm (.conv ih3_r.tmEq (.symm ih3.tyEq))) ih3.relTm
        (relTmInf_symm hClosed hpWf hps (relTyInf_left_refl hClosed hpWf ih3.relTy)
          (.conv ih3_r.tmEq (.symm ih3.tyEq))
          (relTmInf_conv hClosed hpWf hps (relTyInf_symm hClosed hpWf ih3.relTy) ih3_r.tmEq ih3_r.relTm))
    have hSubS : RelSubst env Δ (Γ.push (.wf l shape arity)) (consEnv (eval env ρ s1) ρ)
        (consSubst (substs s1 γ1) γ1) (consSubst (substs s1 γ2) γ2) :=
      .cons hSub hpWf ih3.tyEq ih3.relTy hs1_12 hps hRs1_12
    have ih4_l := fund_defEq_prefix hWT hP hCR h4 hSubS
    have ih4_r := fund_defEq_prefix hWT hP hCR h4 (hSubS.right_refl hClosed)
    have hpMs : pTy (eval env (consEnv (eval env ρ s1) ρ) m1) = eval env (consEnv (eval env ρ s1) ρ) m1 := by
      have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h4) hSubS.envSat).1
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have htyEq : DefEqTy env Δ (substs (subst m1 s1) γ1) (substs (subst m1 s1) γ2) := by
      rw [substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact .ofSort (.trans ih4_l.tmEq (.symm ih4_r.tmEq))
    have hRTy : RelTyInf env Δ (substs (subst m1 s1) γ1) (substs (subst m1 s1) γ2) (eval env ρ (subst m1 s1)) := by
      rw [show eval env ρ (subst m1 s1) = eval env (consEnv (eval env ρ s1) ρ) m1 from eval_subst m1 s1 (deltaInf env) ρ,
          substs_subst, substs_subst, subst_substs_up, subst_substs_up]
      exact relTyInf_trans hClosed hpMs ((relTmInf_iff_relTyInf_of_pTy hpMs).mp ih4_l.relTm)
        (relTyInf_symm hClosed hpMs ((relTmInf_iff_relTyInf_of_pTy hpMs).mp ih4_r.relTm))
    have hElimEq := substs_defEq hClosed hSub.substConv (envPrefix_defEq hP (.congElimWf hl h1 h2 h3 h4 h5 h6))
      (subst_hasType hClosed (defEq_reg hClosed (envPrefix_defEq hP h4)).1 (defEq_reg hClosed (envPrefix_defEq hP h3)).1).isType
    have hUpWf := hSub.up hClosed hpWf (.wf hl hSh1 (defEq_reg hClosed ih2_up.tmEq).1) ih3.tyEq ih3.relTy
    have ih4_up := fund_defEq_prefix hWT hP hCR h4 hUpWf
    have ih4_up_r := fund_defEq_prefix hWT hP hCR h4 (hUpWf.right_refl hClosed)
    have hWfEq12 : DefEq env Δ (.sort l) (.wf l (substs shape γ1) (substs arity (upSubst γ1)))
        (.wf l (substs shape γ2) (substs arity (upSubst γ2))) :=
      .congWf hl ih1.tmEq ih2_up.tmEq hAr2
    have hm2 : HasType env (Δ.push (.wf l (substs shape γ2) (substs arity (upSubst γ2)))) (substs m2 (upSubst γ2)) (.sort lm) :=
      ctxConv_hasType_push hClosed hWfEq12 (defEq_reg hClosed ih4_up.tmEq).2
    have hm1_12 : DefEq env (Δ.push (.wf l (substs shape γ1) (substs arity (upSubst γ1)))) (.sort lm)
        (substs m1 (upSubst γ1)) (substs m1 (upSubst γ2)) :=
      .trans ih4_up.tmEq (.symm ih4_up_r.tmEq)
    have hm1_2 : HasType env (Δ.push (.wf l (substs shape γ2) (substs arity (upSubst γ2)))) (substs m1 (upSubst γ2)) (.sort lm) :=
      ctxConv_hasType_push hClosed hWfEq12 (defEq_reg hClosed hm1_12).2
    have ⟨hwf2, ⟨_, hT3⟩⟩ := ctxWF_push_inv (defEq_ctxWF (envPrefix_defEq hP h5))
    have ⟨hwf1, ⟨_, hT2⟩⟩ := ctxWF_push_inv hwf2
    have ⟨_, ⟨_, hT1⟩⟩ := ctxWF_push_inv hwf1
    have hUpSt := ((hSub.substConv.up hClosed hT1).up hClosed hT2).up hClosed hT3
    have hstIsTy := isType_elimWf_st_ty hClosed hl (envPrefix_hasType hP h1) (envPrefix_hasType hP h2)
      (defEq_reg hClosed (envPrefix_defEq hP h4)).1 (defEq_ctxWF (envPrefix_defEq hP h5))
    have hstEq_raw := substs_defEq hClosed hUpSt (envPrefix_defEq hP h5) hstIsTy
    rw [substs_elimWf_ctx2, substs_elimWf_ctx3, substs_elimWf_st_ty] at hstEq_raw
    have hst2_raw := elimWf_st_conv_right hClosed hl ih1.tmEq ih2_up.tmEq ih4_up.tmEq (defEq_reg hClosed hstEq_raw).2
    refine ⟨htyEq, hRTy, hElimEq, ?_⟩
    rw [substs_subst]
    refine fund_elimWf_aux hClosed hSub hl hpWf hpSh
      (fun hρ' => eval_sound_hasType hClosed (envPrefix_hasType hP h2) hρ')
      (fun hρ' => by
        have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h4) hρ').1
        simpa [eval, evalHom, ContHom.const, pD_sort] using h)
      (fun hρ' => (eval_sound_defEq hClosed (envPrefix_defEq hP h5) hρ').1)
      hps ih1.tmEq ih2_up.tmEq hAr2 ih4_up.tmEq hm2 hm1_12 hm1_2 hstEq_raw hst2_raw ih3.tmEq
      hRSh ih3.relTy (fun {Δ' ρ' γ1' γ2'} hSub' => ?_) (fun hSub' => ?_) ih3.relTm
    · have ihm' := fund_defEq_prefix hWT hP hCR h4 hSub'
      have hp' : pTy (eval env ρ' m1) = eval env ρ' m1 := by
        have h := (eval_sound_defEq hClosed (envPrefix_defEq hP h4) hSub'.envSat).1
        simpa [eval, evalHom, ContHom.const, pD_sort] using h
      exact ⟨hp', .ofSort ihm'.tmEq, (relTmInf_iff_relTyInf_of_pTy hp').mp ihm'.relTm⟩
    · have ihst' := fund_defEq_prefix hWT hP hCR h5 hSub'
      exact ⟨(eval_sound_defEq hClosed (envPrefix_defEq hP h5) hSub'.envSat).1, ihst'.tmEq, ihst'.relTm⟩

termination_by structural h

end

-- ============================================================================
-- Section 4b: Global Constant Validity, Identity Substitution, and Full Fundamental Lemma
-- ============================================================================

theorem constRel_all {env : Env} (hWF : EnvWF env) : ∀ k, ConstRel env k
  | 0 => fun _ _ hlt _ => absurd hlt (Nat.not_lt_zero _)
  | k + 1 => fun id d hlt hget Δ hwfΔ => by
    by_cases hlt' : id.toNat < k
    · exact constRel_all hWF k id d hlt' hget Δ hwfΔ
    · have hid : id.toNat = k := by omega
      have hClosed := hWF.envClosed
      have hWT := hWF.envWellTyped
      obtain ⟨env₀, hP, ⟨l, hty₀⟩, hbody₀⟩ := hWF.slot_hasType id d hget
      rw [hid] at hP
      have hCRk := constRel_all hWF k
      have hSub0 : RelSubst env Δ #[] botEnv Expr.var Expr.var := .nil hwfΔ botEnv Expr.var Expr.var
      have hTyFund := fund_hasType_prefix hWT hP hCRk hty₀ hSub0
      have hpTy : pTy (eval env botEnv d.ty) = eval env botEnv d.ty := by
        have h := eval_sound_hasType hClosed (envPrefix_hasType hP hty₀) (envSat_bot env #[])
        simpa [eval, evalHom, ContHom.const, pD_sort] using h
      have hTyEq : DefEqTy env Δ d.ty d.ty := by
        have h := hTyFund.tmEq; simp only [substs_var] at h; exact .ofSort h
      have hRTy : RelTyInf env Δ d.ty d.ty (eval env botEnv d.ty) := by
        have h := (relTmInf_iff_relTyInf_of_pTy hpTy).mp hTyFund.relTm
        rwa [substs_var] at h
      refine ⟨hpTy, hTyEq, hRTy, ?_⟩
      cases hb : d.body with
      | none =>
        have hbot : deltaInf env id = botD := by rw [deltaInf_unfold]; simp [deltaStep, hget, hb]
        rw [hbot]; exact relTmInf_bot _ _ _ _ _
      | some body =>
        have hbf := hbody₀ body hb
        have hBFund := fund_hasType_prefix hWT hP hCRk hbf hSub0
        have hpV : pD (eval env botEnv d.ty) (eval env botEnv body) = eval env botEnv body :=
          eval_sound_hasType hClosed (envPrefix_hasType hP hbf) (envSat_bot env #[])
        have hRBody : RelTmInf env Δ d.ty body body (eval env botEnv body) := by
          have h := hBFund.relTm; rwa [substs_var, substs_var] at h
        have hdel : deltaInf env id = eval env botEnv body := by
          rw [deltaInf_unfold]; simp [deltaStep, hget, hb]; exact hpV
        have hstep : Step env (.const id) body := .delta (by unfold Env.body; rw [hget]; exact hb)
        have hdeq : DefEq env Δ d.ty (.const id) body := .delta hwfΔ hget hb (envPrefix_hasType hP hbf)
        have hbodyΔ : HasType env Δ body d.ty := by
          have h := weaken_ext hClosed (extCtx_empty Δ) hwfΔ (envPrefix_hasType hP hbf)
          rw [lift_noop _ Δ.size 0 (by rw [(hClosed id d hget).2 body hb]; omega),
              lift_noop _ Δ.size 0 (by rw [(hClosed id d hget).1]; omega)] at h
          exact h
        rw [hdel]
        have hL := relTmInf_reduces_left hClosed hpV hRTy (.single hstep) hdeq (.refl hbodyΔ) hRBody
        exact relTmInf_reduces_right hClosed hpTy hpV hRTy (.single hstep) hdeq hdeq hL

theorem relSubst_id_of_ctxWF {env : Env} (hWF : EnvWF env) {ctx : Ctx}
    (hwf : CtxWF env ctx) : RelSubst env ctx ctx botEnv Expr.var Expr.var :=
  match hwf with
  | .nil => .nil .nil botEnv Expr.var Expr.var
  | @CtxWF.cons _ ctx A l hwf' hA => by
    have ih := relSubst_id_of_ctxWF hWF hwf'
    have hClosed := hWF.envClosed
    have hWT := hWF.envWellTyped
    have hCR := constRel_all hWF env.slots.size
    have hAF := fund_hasType_prefix hWT (envPrefix_self env) hCR hA ih
    have hpA : pTy (eval env botEnv A) = eval env botEnv A := by
      have h := eval_sound_hasType hClosed hA ih.envSat
      simpa [eval, evalHom, ContHom.const, pD_sort] using h
    have hRA : RelTyInf env ctx A A (eval env botEnv A) := by
      have h := (relTmInf_iff_relTyInf_of_pTy hpA).mp hAF.relTm
      rwa [substs_var] at h
    have hup := ih.up hClosed hpA (by rw [substs_var]; exact hA) (by rw [substs_var]; exact hA.isType)
      (by rw [substs_var]; exact hRA)
    have hbot : consEnv botD botEnv = botEnv := by funext i; cases i <;> rfl
    rwa [substs_var, upSubst_var, hbot] at hup
termination_by structural hwf

theorem fund_defEqTy {env : Env} (hWF : EnvWF env) {Γ : Ctx} {A B : Expr}
    (h : DefEqTy env Γ A B) :
    RelTyInf env Γ A B (eval env botEnv A) := by
  have hSub := relSubst_id_of_ctxWF hWF (defEqTy_ctxWF h)
  have hF := fund_defEqTy_prefix hWF.envWellTyped (envPrefix_self env) (constRel_all hWF env.slots.size) h hSub
  simpa [substs_var] using hF.relTy

-- ============================================================================
-- Section 5: All 7 Structural Type-Former Injectivities under Full Typed DefEqTy
-- ============================================================================

theorem defEqTy_pi_inj {env : Env} (hWF : EnvWF env) {ctx : Ctx} {d1 c1 d2 c2 : Expr}
    (h : DefEqTy env ctx (.pi d1 c1) (.pi d2 c2)) :
    DefEqTy env ctx d1 d2 ∧ DefEqTy env (ctx.push d1) c1 c2 := by
  have hR := fund_defEqTy hWF h
  obtain ⟨d1', c1', d2', c2', hr1, hr2, _, hdEq, hcEq, _, _⟩ := relTyInf_pi_iff.mp hR
  have hdet1 := reduces_det (fun _ hs => by cases hs) (fun _ hs => by cases hs) hr1.1 (.refl _)
  have hdet2 := reduces_det (fun _ hs => by cases hs) (fun _ hs => by cases hs) hr2.1 (.refl _)
  injection hdet1 with h1 h2; subst h1; subst h2
  injection hdet2 with h3 h4; subst h3; subst h4
  exact ⟨hdEq, hcEq⟩

theorem defEqTy_sigma_inj {env : Env} (hWF : EnvWF env) {ctx : Ctx} {a1 b1 a2 b2 : Expr}
    (h : DefEqTy env ctx (.sigma a1 b1) (.sigma a2 b2)) :
    DefEqTy env ctx a1 a2 ∧ DefEqTy env (ctx.push a1) b1 b2 := by
  have hR := fund_defEqTy hWF h
  obtain ⟨a1', b1', a2', b2', hr1, hr2, _, haEq, hbEq, _, _⟩ := relTyInf_sigma_iff.mp hR
  have hdet1 := reduces_det (fun _ hs => by cases hs) (fun _ hs => by cases hs) hr1.1 (.refl _)
  have hdet2 := reduces_det (fun _ hs => by cases hs) (fun _ hs => by cases hs) hr2.1 (.refl _)
  injection hdet1 with h1 h2; subst h1; subst h2
  injection hdet2 with h3 h4; subst h3; subst h4
  exact ⟨haEq, hbEq⟩

theorem defEqTy_sum_inj {env : Env} (hWF : EnvWF env) {ctx : Ctx} {a1 b1 a2 b2 : Expr}
    (h : DefEqTy env ctx (.sum a1 b1) (.sum a2 b2)) :
    DefEqTy env ctx a1 a2 ∧ DefEqTy env ctx b1 b2 := by
  have hR := fund_defEqTy hWF h
  obtain ⟨a1', b1', a2', b2', hr1, hr2, _, haEq, hbEq, _, _⟩ := relTyInf_sum_iff.mp hR
  have hdet1 := reduces_det (fun _ hs => by cases hs) (fun _ hs => by cases hs) hr1.1 (.refl _)
  have hdet2 := reduces_det (fun _ hs => by cases hs) (fun _ hs => by cases hs) hr2.1 (.refl _)
  injection hdet1 with h1 h2; subst h1; subst h2
  injection hdet2 with h3 h4; subst h3; subst h4
  exact ⟨haEq, hbEq⟩

theorem defEqTy_id_inj {env : Env} (hWF : EnvWF env) {ctx : Ctx} {t1 l1 r1 t2 l2 r2 : Expr}
    (h : DefEqTy env ctx (.id t1 l1 r1) (.id t2 l2 r2)) :
    DefEqTy env ctx t1 t2 ∧ DefEq env ctx t1 l1 l2 ∧ DefEq env ctx t1 r1 r2 := by
  have hR := fund_defEqTy hWF h
  obtain ⟨t1', l1', r1', t2', l2', r2', hr1, hr2, _, htEq, hlEq, hrEq, _, _, _⟩ := relTyInf_id_iff.mp hR
  have hdet1 := reduces_det (fun _ hs => by cases hs) (fun _ hs => by cases hs) hr1.1 (.refl _)
  have hdet2 := reduces_det (fun _ hs => by cases hs) (fun _ hs => by cases hs) hr2.1 (.refl _)
  injection hdet1 with h1 h2 h3; subst h1; subst h2; subst h3
  injection hdet2 with h4 h5 h6; subst h4; subst h5; subst h6
  exact ⟨htEq, hlEq, hrEq⟩

theorem defEqTy_squash_inj {env : Env} (hWF : EnvWF env) {ctx : Ctx} {a1 a2 : Expr}
    (h : DefEqTy env ctx (.squash a1) (.squash a2)) :
    DefEqTy env ctx a1 a2 := by
  have hR := fund_defEqTy hWF h
  obtain ⟨a1', a2', hr1, hr2, haEq, _⟩ := relTyInf_squash_iff.mp hR
  have hdet1 := reduces_det (fun _ hs => by cases hs) (fun _ hs => by cases hs) hr1.1 (.refl _)
  have hdet2 := reduces_det (fun _ hs => by cases hs) (fun _ hs => by cases hs) hr2.1 (.refl _)
  injection hdet1 with h1; subst h1
  injection hdet2 with h2; subst h2
  exact haEq

theorem defEqTy_w_inj {env : Env} (hWF : EnvWF env) {ctx : Ctx} {s1 p1 s2 p2 : Expr}
    (h : DefEqTy env ctx (.w s1 p1) (.w s2 p2)) :
    DefEqTy env ctx s1 s2 ∧ DefEqTy env (ctx.push s1) p1 p2 := by
  have hR := fund_defEqTy hWF h
  obtain ⟨s1', p1', s2', p2', hr1, hr2, _, hsEq, hpEq, _, _, _, _⟩ := relTyInf_w_iff.mp hR
  have hdet1 := reduces_det (fun _ hs => by cases hs) (fun _ hs => by cases hs) hr1.1 (.refl _)
  have hdet2 := reduces_det (fun _ hs => by cases hs) (fun _ hs => by cases hs) hr2.1 (.refl _)
  injection hdet1 with h1 h2; subst h1; subst h2
  injection hdet2 with h3 h4; subst h3; subst h4
  exact ⟨hsEq, hpEq⟩

theorem defEqTy_wf_inj {env : Env} (hWF : EnvWF env) {ctx : Ctx} {l : Level} {s1 n1 s2 n2 : Expr}
    (h : DefEqTy env ctx (.wf l s1 n1) (.wf l s2 n2)) :
    DefEq env ctx (.sort l) s1 s2 ∧ DefEq env (ctx.push s1) .nat n1 n2 := by
  have hR := fund_defEqTy hWF h
  obtain ⟨s1', n1', s2', n2', _, hr1, hr2, hsEq, hnEq, _, _⟩ := relTyInf_wf_iff.mp hR
  have hdet1 := reduces_det (fun _ hs => by cases hs) (fun _ hs => by cases hs) hr1.1 (.refl _)
  have hdet2 := reduces_det (fun _ hs => by cases hs) (fun _ hs => by cases hs) hr2.1 (.refl _)
  injection hdet1 with _ h1 h2; subst h1; subst h2
  injection hdet2 with _ h3 h4; subst h3; subst h4
  exact ⟨hsEq, hnEq⟩

end CoreKernel.Spec.Fundamental


