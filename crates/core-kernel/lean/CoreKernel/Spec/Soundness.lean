import CoreKernel.Expr
import CoreKernel.Subst
import CoreKernel.Fuel
import CoreKernel.Reduce
import CoreKernel.Check
import CoreKernel.Spec.Reduction
import CoreKernel.Spec.NatLitConservativity
import CoreKernel.Spec.Declarative
import CoreKernel.Spec.DeBruijn
import CoreKernel.Spec.Metatheory
import CoreKernel.Spec.DomainModel
import CoreKernel.Spec.Fundamental

/-!
Mechanized soundness proofs for the executable Lean 4 `K0` kernel (`CoreKernel.Check`):

1. **Unconditional `checkEnv` invariants** (zero hypotheses, zero `sorry`):
   - `checkEnv_sizes`: output environment and status array match `decls.size`.
   - `checkEnv_non_accepted_absent`: fuel-skipped, dependency-skipped, and rejected
     declarations never enter `env` (sound fuel-skipping).
   - `checkEnv_no_axioms`: when `allowAxioms = false`, every admitted declaration has
     a body and status `.verified`.
   - `checkEnv_accepted_verified`: every admitted declaration `i` passed `checkDecl`
     in its exact verified prefix `env[0..i]`, and every constant reference in `declRefs d`
     is strictly `< i` and present in `env[0..i]`.

2. **Soundness of executable conversion & type checking relative to `Declarative`**
   (zero `sorry`, zero custom axioms, **zero semantic metatheory hypotheses**):
   - Unconditional syntax-directed inversion of `HasType`.
   - `SoundnessMeta (env : Env)` requires ONLY `envWF : Fundamental.EnvWF env`
     (inductive prefix well-formedness, automatically established for every environment
     produced by `checkEnv` via `checkEnv_sound`). All 10 type-former injectivities,
     `validity`, `typeUniqueness`, `substValCong`, `defEq_reg`, and `subjectReduction`
     are fully proved theorems.
   - Full strong-induction soundness of all 10 mutually recursive functions in
     `Check.lean` (`isDefEqTy`, `isDefEq`, `tryMeetBeforeEta`, `tryMeetLoop`,
     `reduceForEq`, `reduceLoop`, `eqNeutral`, `inferSort`, `check`, `infer`),
     `checkDecl_sound`, unconditional end-to-end `checkEnv_sound` / `checkEnv_wellTyped`,
     and the `NatLit`-free conservativity corollary
     `infer_desugar_sound`.
-/

namespace CoreKernel.Spec

-- ============================================================================
-- Section 1: Unconditional `checkEnv` security & sound fuel-skipping invariants
-- ============================================================================

private theorem scanRefs_badDeps_nonempty (env : Env) (idx : Nat) (refs : Array UInt32) :
    ∀ (k : Nat) (bad : Array UInt32),
      bad.size > 0 → (scanRefs env idx refs k bad).2.size > 0 := by
  intro k
  induction hrem : refs.size - k generalizing k with
  | zero =>
    intro bad hbad
    have hge : ¬ (k < refs.size) := by omega
    unfold scanRefs
    simp [hge, hbad]
  | succ m ih =>
    intro bad hbad
    have hk : k < refs.size := by omega
    unfold scanRefs
    simp only [hk, ↓reduceDIte]
    split
    · exact hbad
    · apply ih (k + 1) (by omega)
      split
      · simp
      · exact hbad

private theorem scanRefs_ok (env : Env) (idx : Nat) (refs : Array UInt32) :
    ∀ (k : Nat) (bad : Array UInt32),
      scanRefs env idx refs k bad = (none, #[]) →
      bad = #[] ∧
      ∀ (j : Nat) (hj : j < refs.size), k ≤ j →
        refs[j].toNat < idx ∧ (env.get refs[j]).isSome = true := by
  intro k
  induction hrem : refs.size - k generalizing k with
  | zero =>
    intro bad h
    have hge : ¬ (k < refs.size) := by omega
    unfold scanRefs at h
    simp only [hge, ↓reduceDIte, Prod.mk.injEq] at h
    exact ⟨h.2, fun j hj hkj => by omega⟩
  | succ m ih =>
    intro bad h
    have hk : k < refs.size := by omega
    unfold scanRefs at h
    simp only [hk, ↓reduceDIte] at h
    split at h
    · cases h
    · rename_i hlt
      have hbad_empty : bad.size = 0 := by
        cases hsz : bad.size with
        | zero => rfl
        | succ n =>
          have hne' : (if (env.get refs[k]).isNone && !bad.contains refs[k]
                       then bad.push refs[k] else bad).size > 0 := by
            split <;> simp [hsz]
          have hres := scanRefs_badDeps_nonempty env idx refs (k + 1) _ hne'
          rw [h] at hres
          simp at hres
      have hbad_eq : bad = #[] := Array.eq_empty_of_size_eq_zero hbad_empty
      subst hbad_eq
      have hmiss_false : ((env.get refs[k]).isNone && !(#[]: Array UInt32).contains refs[k]) = false := by
        cases hb : ((env.get refs[k]).isNone && !(#[]: Array UInt32).contains refs[k]) with
        | false => rfl
        | true =>
          simp only [hb, ↓reduceIte] at h
          have hres := scanRefs_badDeps_nonempty env idx refs (k + 1) (#[].push refs[k]) (by simp)
          rw [h] at hres
          simp at hres
      have hisSome : (env.get refs[k]).isSome = true := by
        simp only [Array.contains_empty, Bool.not_false, Bool.and_true] at hmiss_false
        cases hg : env.get refs[k] <;> simp_all
      simp only [hmiss_false, Bool.false_eq_true, ↓reduceIte] at h
      have ⟨_, hrest⟩ := ih (k + 1) (by omega) #[] h
      refine ⟨rfl, fun j hj hkj => ?_⟩
      by_cases heq : j = k
      · subst heq
        exact ⟨by omega, hisSome⟩
      · exact hrest j hj (by omega)

private theorem extract_push_lt {α : Type} (xs : Array α) (x : α) (i : Nat) (hi : i ≤ xs.size) :
    (xs.push x).extract 0 i = xs.extract 0 i := by
  apply Array.ext
  · simp [Array.size_extract]; omega
  · intro j hj1 hj2
    simp only [Array.getElem_extract, Nat.zero_add]
    have hlt : j < xs.size := by simp [Array.size_extract] at hj2; omega
    exact Array.getElem_push_lt hlt

private theorem extract_self {α : Type} (xs : Array α) :
    xs.extract 0 xs.size = xs := by
  apply Array.ext
  · simp
  · intro j hj1 hj2
    simp

/-- Prefix invariant preserved by every step of `checkEnvLoop`. -/
structure CheckStateInv (decls : Array Decl) (cfg : CheckConfig) (idx : Nat)
    (env : Env) (statuses : Array DeclStatus) : Prop where
  envSize : env.slots.size = idx
  statusSize : statuses.size = idx
  slotInv : ∀ (i : Nat) (hi : i < idx) (hd : i < decls.size),
    (statuses[i]'(by omega) = .verified →
      ∃ d, env.slots[i]'(by omega) = some d ∧ d = decls[i] ∧ d.body.isSome = true ∧
        checkDecl ⟨env.slots.extract 0 i⟩ d cfg.fuelPerDecl = .ok () ∧
        ∀ (j : Nat) (hj : j < (declRefs d).size),
          (declRefs d)[j].toNat < i ∧
          ((⟨env.slots.extract 0 i⟩ : Env).get (declRefs d)[j]).isSome = true) ∧
    (statuses[i]'(by omega) = .axiom_ →
      cfg.allowAxioms = true ∧
      ∃ d, env.slots[i]'(by omega) = some d ∧ d = decls[i] ∧ d.body = none ∧
        checkDecl ⟨env.slots.extract 0 i⟩ d cfg.fuelPerDecl = .ok () ∧
        ∀ (j : Nat) (hj : j < (declRefs d).size),
          (declRefs d)[j].toNat < i ∧
          ((⟨env.slots.extract 0 i⟩ : Env).get (declRefs d)[j]).isSome = true) ∧
    (statuses[i]'(by omega) ≠ .verified → statuses[i]'(by omega) ≠ .axiom_ →
      env.slots[i]'(by omega) = none)

private theorem checkEnvStep_preserves (decls : Array Decl) (cfg : CheckConfig)
    {idx : Nat} (hidx : idx < decls.size) {env : Env} {statuses : Array DeclStatus}
    (hinv : CheckStateInv decls cfg idx env statuses) :
    let (env', statuses') := checkEnvStep cfg env statuses decls[idx]
    CheckStateInv decls cfg (idx + 1) env' statuses' := by
  rcases hinv with ⟨hEs, hSs, hAll⟩
  dsimp only [checkEnvStep]
  have hPushInv :
      ∀ (slot : Option Decl) (st : DeclStatus),
        (st = .verified →
          ∃ d, slot = some d ∧ d = decls[idx] ∧ d.body.isSome = true ∧
            checkDecl env d cfg.fuelPerDecl = .ok () ∧
            ∀ (j : Nat) (hj : j < (declRefs d).size),
              (declRefs d)[j].toNat < idx ∧ (env.get (declRefs d)[j]).isSome = true) →
        (st = .axiom_ →
          cfg.allowAxioms = true ∧
          ∃ d, slot = some d ∧ d = decls[idx] ∧ d.body = none ∧
            checkDecl env d cfg.fuelPerDecl = .ok () ∧
            ∀ (j : Nat) (hj : j < (declRefs d).size),
              (declRefs d)[j].toNat < idx ∧ (env.get (declRefs d)[j]).isSome = true) →
        (st ≠ .verified → st ≠ .axiom_ → slot = none) →
        CheckStateInv decls cfg (idx + 1) (env.push slot) (statuses.push st) := by
    intro slot st hv ha hna
    refine ⟨by simp [Env.push, hEs], by simp [hSs], fun i hi hd => ?_⟩
    by_cases hlt : i < idx
    · have hex : (env.push slot).slots.extract 0 i = env.slots.extract 0 i := by
        simpa [Env.push] using extract_push_lt env.slots slot i (by omega)
      have hst_eq : (statuses.push st)[i]'(by simp [hSs]; omega) = statuses[i]'(by omega) :=
        Array.getElem_push_lt (by omega)
      have hsl_eq : (env.push slot).slots[i]'(by simp [Env.push, hEs]; omega) =
          env.slots[i]'(by omega) := by
        simpa [Env.push] using Array.getElem_push_lt (xs := env.slots) (x := slot) (by omega)
      rcases hAll i hlt hd with ⟨h1, h2, h3⟩
      simp only [hst_eq, hsl_eq, hex]
      exact ⟨h1, h2, h3⟩
    · have heq : i = idx := by omega
      subst heq
      have hex : (env.push slot).slots.extract 0 i = env.slots := by
        have h1 : (env.push slot).slots.extract 0 i = env.slots.extract 0 i := by
          simpa [Env.push] using extract_push_lt env.slots slot i (by omega)
        rw [h1, ← hEs, extract_self]
      have hst_eq : (statuses.push st)[i]'(by simp [hSs]) = st := by
        have hlen : i = statuses.size := hSs.symm
        simp [hlen]
      have hsl_eq : (env.push slot).slots[i]'(by simp [Env.push, hEs]) = slot := by
        have hlen : i = env.slots.size := hEs.symm
        simp [Env.push, hlen]
      simp only [hst_eq, hsl_eq, hex]
      exact ⟨hv, ha, hna⟩
  cases hscan : scanRefs env env.slots.size (declRefs decls[idx]) 0 #[] with
  | mk outOfScope badDeps =>
    cases outOfScope with
    | some r =>
      exact hPushInv none (.rejected (.unknownConst r))
        (by intro h; cases h) (by intro h; cases h) (by intros; rfl)
    | none =>
      by_cases hbad : badDeps.isEmpty
      · have hbadEmpty : badDeps = #[] := by
          simpa [Array.isEmpty] using hbad
        subst hbadEmpty
        simp only [Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hrefs := (scanRefs_ok env env.slots.size (declRefs decls[idx]) 0 #[] hscan).2
        rw [hEs] at hrefs
        by_cases hax : decls[idx].body.isNone && !cfg.allowAxioms
        · simp only [hax, ↓reduceIte]
          exact hPushInv none (.rejected (.axiomDisallowed decls[idx].name))
            (by intro h; cases h) (by intro h; cases h) (by intros; rfl)
        · simp only [hax, Bool.false_eq_true, ↓reduceIte]
          by_cases hml : !declAllowedByMaxLevel cfg decls[idx]
          · simp only [hml, ↓reduceIte]
            exact hPushInv none (.rejected .levelOverflow)
              (by intro h; cases h) (by intro h; cases h) (by intros; rfl)
          · simp only [hml, Bool.false_eq_true, ↓reduceIte]
            cases hcd : checkDecl env decls[idx] cfg.fuelPerDecl with
            | error err =>
              cases err with
              | outOfFuel =>
                exact hPushInv none .skippedFuel
                  (by intro h; cases h) (by intro h; cases h) (by intros; rfl)
              | _ =>
                exact hPushInv none (.rejected _)
                  (by intro h; cases h) (by intro h; cases h) (by intros; rfl)
            | ok u =>
              cases hb : decls[idx].body with
              | some b =>
                simp only [Option.isSome_some, ↓reduceIte]
                exact hPushInv (some decls[idx]) .verified
                  (fun _ => ⟨decls[idx], rfl, rfl, by simp [hb], hcd, fun j hj => hrefs j hj (Nat.zero_le _)⟩)
                  (by intro h; cases h) (by intro h _; exact absurd rfl h)
              | none =>
                have hall : cfg.allowAxioms = true := by
                  simp only [hb, Option.isNone_none, Bool.true_and, Bool.not_eq_true'] at hax
                  cases ha : cfg.allowAxioms <;> simp_all
                simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                exact hPushInv (some decls[idx]) .axiom_
                  (by intro h; cases h)
                  (fun _ => ⟨hall, decls[idx], rfl, rfl, hb, hcd, fun j hj => hrefs j hj (Nat.zero_le _)⟩)
                  (by intro _ h; exact absurd rfl h)
      · simp only [hbad, Bool.not_false, ↓reduceIte]
        exact hPushInv none (.skippedDependsOn badDeps)
          (by intro h; cases h) (by intro h; cases h) (by intros; rfl)

private theorem checkEnvLoop_inv (decls : Array Decl) (cfg : CheckConfig) :
    ∀ (idx : Nat) (_hidx : idx ≤ decls.size) (env : Env) (statuses : Array DeclStatus),
      CheckStateInv decls cfg idx env statuses →
      let rep := checkEnvLoop decls cfg idx env statuses
      CheckStateInv decls cfg decls.size rep.env rep.statuses := by
  intro idx
  induction hrem : decls.size - idx generalizing idx with
  | zero =>
    intro _hidx env statuses hinv
    have heq : idx = decls.size := by omega
    subst heq
    unfold checkEnvLoop
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact hinv
  | succ m ih =>
    intro _hidx env statuses hinv
    have hlt : idx < decls.size := by omega
    unfold checkEnvLoop
    simp only [hlt, ↓reduceDIte]
    have hstep := checkEnvStep_preserves decls cfg hlt hinv
    exact ih (idx + 1) (by omega) (by omega) _ _ hstep

/-- Main unconditional invariant for `checkEnv`. -/
theorem checkEnv_inv (decls : Array Decl) (cfg : CheckConfig := {}) :
    let rep := checkEnv decls cfg
    CheckStateInv decls cfg decls.size rep.env rep.statuses := by
  apply checkEnvLoop_inv decls cfg 0 (Nat.zero_le _) {} (Array.mkEmpty decls.size)
  refine ⟨rfl, by simp, fun i hi _ => by omega⟩

/-- `checkEnv` preserves exact declaration count in both `env` and `statuses`. -/
theorem checkEnv_sizes (decls : Array Decl) (cfg : CheckConfig := {}) :
    (checkEnv decls cfg).env.slots.size = decls.size ∧
    (checkEnv decls cfg).statuses.size = decls.size := by
  have ⟨h1, h2, _⟩ := checkEnv_inv decls cfg
  exact ⟨h1, h2⟩

/-- Sound fuel-skipping: any declaration that is fuel-skipped, dependency-skipped,
    or rejected is absent (`none`) from the resulting environment. -/
theorem checkEnv_non_accepted_absent (decls : Array Decl) (cfg : CheckConfig := {})
    (i : Nat) (hi : i < decls.size)
    (hneV : (checkEnv decls cfg).statuses[i]'(by rw [(checkEnv_sizes decls cfg).2]; exact hi) ≠ .verified)
    (hneA : (checkEnv decls cfg).statuses[i]'(by rw [(checkEnv_sizes decls cfg).2]; exact hi) ≠ .axiom_) :
    (checkEnv decls cfg).env.slots[i]'(by rw [(checkEnv_sizes decls cfg).1]; exact hi) = none := by
  have ⟨_, _, hAll⟩ := checkEnv_inv decls cfg
  exact (hAll i hi hi).2.2 hneV hneA

/-- Strict mode (`allowAxioms = false`): every admitted declaration has a body
    and status `.verified`. -/
theorem checkEnv_no_axioms (decls : Array Decl) (cfg : CheckConfig)
    (hstrict : cfg.allowAxioms = false)
    (i : Nat) (hi : i < decls.size) (d : Decl)
    (hslot : (checkEnv decls cfg).env.slots[i]'(by rw [(checkEnv_sizes decls cfg).1]; exact hi) = some d) :
    d.body.isSome = true ∧
    (checkEnv decls cfg).statuses[i]'(by rw [(checkEnv_sizes decls cfg).2]; exact hi) = .verified := by
  have ⟨_, _, hAll⟩ := checkEnv_inv decls cfg
  rcases hAll i hi hi with ⟨hv, ha, hna⟩
  cases hst : (checkEnv decls cfg).statuses[i]'(by rw [(checkEnv_sizes decls cfg).2]; exact hi) with
  | verified =>
    obtain ⟨d', hd', _, hbody, _, _⟩ := hv hst
    rw [hslot] at hd'; cases hd'
    exact ⟨hbody, rfl⟩
  | axiom_ =>
    obtain ⟨hax, _⟩ := ha hst
    rw [hstrict] at hax; cases hax
  | skippedFuel =>
    have hnone := hna (by rw [hst]; intro hc; cases hc) (by rw [hst]; intro hc; cases hc)
    rw [hslot] at hnone; cases hnone
  | skippedDependsOn _ =>
    have hnone := hna (by rw [hst]; intro hc; cases hc) (by rw [hst]; intro hc; cases hc)
    rw [hslot] at hnone; cases hnone
  | rejected _ =>
    have hnone := hna (by rw [hst]; intro hc; cases hc) (by rw [hst]; intro hc; cases hc)
    rw [hslot] at hnone; cases hnone

/-- Every declaration admitted into `checkEnv`'s environment equals `decls[i]`,
    passed `checkDecl` in its verified prefix `env[0..i]`, and references only
    earlier admitted declarations (`r < i` and present in `env[0..i]`). -/
theorem checkEnv_accepted_verified (decls : Array Decl) (cfg : CheckConfig := {})
    (i : Nat) (hi : i < decls.size) (d : Decl)
    (hslot : (checkEnv decls cfg).env.slots[i]'(by rw [(checkEnv_sizes decls cfg).1]; exact hi) = some d) :
    d = decls[i] ∧
    checkDecl ⟨(checkEnv decls cfg).env.slots.extract 0 i⟩ d cfg.fuelPerDecl = .ok () ∧
    ∀ (j : Nat) (hj : j < (declRefs d).size),
      (declRefs d)[j].toNat < i ∧
      ((⟨(checkEnv decls cfg).env.slots.extract 0 i⟩ : Env).get (declRefs d)[j]).isSome = true := by
  have ⟨_, _, hAll⟩ := checkEnv_inv decls cfg
  rcases hAll i hi hi with ⟨hv, ha, hna⟩
  cases hst : (checkEnv decls cfg).statuses[i]'(by rw [(checkEnv_sizes decls cfg).2]; exact hi) with
  | verified =>
    obtain ⟨d', hd', hdeq, _, hcd, hrefs⟩ := hv hst
    rw [hslot] at hd'; cases hd'
    exact ⟨hdeq, hcd, hrefs⟩
  | axiom_ =>
    obtain ⟨_, d', hd', hdeq, _, hcd, hrefs⟩ := ha hst
    rw [hslot] at hd'; cases hd'
    exact ⟨hdeq, hcd, hrefs⟩
  | skippedFuel =>
    have hnone := hna (by rw [hst]; intro hc; cases hc) (by rw [hst]; intro hc; cases hc)
    rw [hslot] at hnone; cases hnone
  | skippedDependsOn _ =>
    have hnone := hna (by rw [hst]; intro hc; cases hc) (by rw [hst]; intro hc; cases hc)
    rw [hslot] at hnone; cases hnone
  | rejected _ =>
    have hnone := hna (by rw [hst]; intro hc; cases hc) (by rw [hst]; intro hc; cases hc)
    rw [hslot] at hnone; cases hnone

-- ============================================================================
-- Section 2: Unconditional helpers & syntax-directed `HasType` inversion
-- ============================================================================

theorem reduces_sort_eq {env : Env} {l : Level} {w : Expr} (h : Reduces env (.sort l) w) :
    w = .sort l := by
  cases h with
  | refl => rfl
  | step hs _ => cases hs

theorem reduces_pi_eq {env : Env} {d c w : Expr} (h : Reduces env (.pi d c) w) :
    w = .pi d c := by
  cases h with
  | refl => rfl
  | step hs _ => cases hs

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

/-- `WellTyped env ctx e`: `e` has some type in `(env, ctx)`. -/
def WellTyped (env : Env) (ctx : Ctx) (e : Expr) : Prop :=
  ∃ ty, HasType env ctx e ty

theorem HasType.wellTyped {env : Env} {ctx : Ctx} {e ty : Expr} (h : HasType env ctx e ty) :
    WellTyped env ctx e :=
  ⟨ty, h⟩

theorem isType_small_of_ne {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {e : Expr}
    (h : IsType env ctx e)
    (hneSort : e ≠ .sort (UInt64.size.toUInt64 - 1))
    (hnePi : ∀ d c, e ≠ .pi d c) :
    ∃ l, HasType env ctx e (.sort l) := by
  rcases (defEqTy_isSmall_or_top hClosed h).1 with hsm | htop | ⟨d, c, hpi⟩
  · exact hsm
  · exact absurd htop hneSort
  · exact absurd hpi (hnePi d c)

private theorem isType_small_of_head {env : Env} (hClosed : EnvClosed env) {ctx : Ctx} {e : Expr}
    (hHead : isSmallTypeHead e = true) (h : IsType env ctx e) :
    ∃ l, HasType env ctx e (.sort l) :=
  isType_small_of_ne hClosed h
    (by cases e <;> simp [isSmallTypeHead] at hHead ⊢)
    (fun _ _ => by cases e <;> simp [isSmallTypeHead] at hHead ⊢)

/-- Reflexive closure of `DefEqTy`, keeping `hasType_inv` unconditional (before `validity`). -/
private def TyEq (env : Env) (ctx : Ctx) (T1 T2 : Expr) : Prop :=
  T1 = T2 ∨ DefEqTy env ctx T1 T2

private theorem TyEq.refl {env : Env} {ctx : Ctx} (T : Expr) : TyEq env ctx T T :=
  Or.inl rfl

private theorem TyEq.symm {env : Env} {ctx : Ctx} {T1 T2 : Expr}
    (h : TyEq env ctx T1 T2) : TyEq env ctx T2 T1 :=
  h.elim (fun he => Or.inl he.symm) (fun hd => Or.inr hd.symm)

private theorem TyEq.trans {env : Env} {ctx : Ctx} {T1 T2 T3 : Expr}
    (h1 : TyEq env ctx T1 T2) (h2 : TyEq env ctx T2 T3) : TyEq env ctx T1 T3 :=
  match h1, h2 with
  | Or.inl rfl, h => h
  | h, Or.inl rfl => h
  | Or.inr d1, Or.inr d2 => Or.inr (.trans d1 d2)

private theorem TyEq.transDefEqTy {env : Env} {ctx : Ctx} {T1 T2 T3 : Expr}
    (h1 : TyEq env ctx T1 T2) (h2 : DefEqTy env ctx T2 T3) : DefEqTy env ctx T1 T3 :=
  match h1 with
  | Or.inl rfl => h2
  | Or.inr d1 => .trans d1 h2

private theorem TyEq.toDefEqTy {env : Env} {ctx : Ctx} {T1 T2 : Expr}
    (hT1 : IsType env ctx T1) (h : TyEq env ctx T1 T2) : DefEqTy env ctx T1 T2 :=
  match h with
  | Or.inl rfl => hT1
  | Or.inr hd => hd

private theorem TyEq.convHasType {env : Env} {ctx : Ctx} {e T1 T2 : Expr}
    (h : HasType env ctx e T1) (hc : TyEq env ctx T1 T2) : HasType env ctx e T2 :=
  match hc with
  | Or.inl rfl => h
  | Or.inr hd => .conv h hd

/-- Syntax-directed inversion predicate for every constructor of `HasType`. -/
private def HasTypeInv (env : Env) (ctx : Ctx) (e T : Expr) : Prop :=
  match e with
  | .var i =>
      CtxWF env ctx ∧ ∃ ty, ctx.lookup i = some ty ∧ TyEq env ctx ty T
  | .const id =>
      CtxWF env ctx ∧ ∃ d, env.get id = some d ∧ TyEq env ctx d.ty T
  | .sort l =>
      CtxWF env ctx ∧ l ≠ UInt64.size.toUInt64 - 1 ∧ TyEq env ctx (.sort (l + 1)) T
  | .pi d c =>
      ∃ l1 l2, HasType env ctx d (.sort l1) ∧ HasType env (ctx.push d) c (.sort l2) ∧
        TyEq env ctx (.sort (max l1 l2)) T
  | .lam dom body =>
      ∃ l1 cod, HasType env ctx dom (.sort l1) ∧ HasType env (ctx.push dom) body cod ∧
        TyEq env ctx (.pi dom cod) T
  | .sigma a b =>
      ∃ l1 l2, HasType env ctx a (.sort l1) ∧ HasType env (ctx.push a) b (.sort l2) ∧
        TyEq env ctx (.sort (max l1 l2)) T
  | .pair aT bT a b =>
      ∃ l1 l2, HasType env ctx aT (.sort l1) ∧ HasType env (ctx.push aT) bT (.sort l2) ∧
        HasType env ctx a aT ∧ HasType env ctx b (subst bT a) ∧
        TyEq env ctx (.sigma aT bT) T
  | .unit l =>
      CtxWF env ctx ∧ TyEq env ctx (.sort l) T
  | .triv l =>
      CtxWF env ctx ∧ TyEq env ctx (.unit l) T
  | .empty l =>
      CtxWF env ctx ∧ TyEq env ctx (.sort l) T
  | .w s p =>
      ∃ l1 l2, HasType env ctx s (.sort l1) ∧ HasType env (ctx.push s) p (.sort l2) ∧
        TyEq env ctx (.sort (max l1 l2)) T
  | .sum a b =>
      ∃ l1 l2, HasType env ctx a (.sort l1) ∧ HasType env ctx b (.sort l2) ∧
        TyEq env ctx (.sort (max l1 l2)) T
  | .nat =>
      CtxWF env ctx ∧ TyEq env ctx (.sort 0) T
  | .zero =>
      CtxWF env ctx ∧ TyEq env ctx .nat T
  | .natLit _ =>
      CtxWF env ctx ∧ TyEq env ctx .nat T
  | .id t l r =>
      ∃ lv, HasType env ctx t (.sort lv) ∧ HasType env ctx l t ∧ HasType env ctx r t ∧
        TyEq env ctx (.sort lv) T
  | .sEq t l r =>
      ∃ lv, HasType env ctx t (.sort lv) ∧ HasType env ctx l t ∧ HasType env ctx r t ∧
        TyEq env ctx (.sort lv) T
  | .sRefl t a =>
      ∃ l, HasType env ctx t (.sort l) ∧ HasType env ctx a t ∧
        TyEq env ctx (.sEq t a a) T
  | .sEmpty l =>
      CtxWF env ctx ∧ TyEq env ctx (.sort l) T
  | .squash t =>
      ∃ lv, HasType env ctx t (.sort lv) ∧ TyEq env ctx (.sort lv) T
  | .mkSquash t a =>
      ∃ l, HasType env ctx t (.sort l) ∧ HasType env ctx a t ∧
        TyEq env ctx (.squash t) T
  | .unsquashEmpty s =>
      ∃ l, HasType env ctx s (.squash (.empty l)) ∧ TyEq env ctx (.empty l) T
  | .wf l s n =>
      l ≠ UInt64.size.toUInt64 - 1 ∧
      HasType env ctx s (.sort l) ∧ HasType env (ctx.push s) n .nat ∧
        TyEq env ctx (.sort l) T
  | .succ n =>
      HasType env ctx n .nat ∧ TyEq env ctx .nat T
  | .inl a b x =>
      ∃ l1 l2, HasType env ctx a (.sort l1) ∧ HasType env ctx b (.sort l2) ∧
        HasType env ctx x a ∧ TyEq env ctx (.sum a b) T
  | .inr a b y =>
      ∃ l1 l2, HasType env ctx a (.sort l1) ∧ HasType env ctx b (.sort l2) ∧
        HasType env ctx y b ∧ TyEq env ctx (.sum a b) T
  | .refl t a =>
      ∃ l, HasType env ctx t (.sort l) ∧ HasType env ctx a t ∧
        TyEq env ctx (.id t a a) T
  | .sup s p a f =>
      ∃ l1 l2, HasType env ctx s (.sort l1) ∧ HasType env (ctx.push s) p (.sort l2) ∧
        HasType env ctx a s ∧ HasType env ctx f (.pi (subst p a) (lift (.w s p) 1 0)) ∧
        TyEq env ctx (.w s p) T
  | .supf l s n a cs =>
      l ≠ UInt64.size.toUInt64 - 1 ∧
      HasType env ctx s (.sort l) ∧ HasType env (ctx.push s) n .nat ∧
        HasType env ctx a s ∧ HasType env ctx cs (mkVec l (.wf l s n) (subst n a)) ∧
        TyEq env ctx (.wf l s n) T
  | .app f a =>
      ∃ dom cod, HasType env ctx f (.pi dom cod) ∧ HasType env ctx a dom ∧
        TyEq env ctx (subst cod a) T
  | .fst p =>
      ∃ aT bT, HasType env ctx p (.sigma aT bT) ∧ TyEq env ctx aT T
  | .snd p =>
      ∃ aT bT, HasType env ctx p (.sigma aT bT) ∧ TyEq env ctx (subst bT (.fst p)) T
  | .elimEmpty m s =>
      ∃ ls lm, HasType env ctx s (.empty ls) ∧ HasType env (ctx.push (.empty ls)) m (.sort lm) ∧
        TyEq env ctx (subst m s) T
  | .elimSEmpty m s =>
      ∃ ls lm, HasType env ctx s (.sEmpty ls) ∧ HasType env (ctx.push (.sEmpty ls)) m (.sort lm) ∧
        TyEq env ctx (subst m s) T
  | .elimSquash m c s =>
      ∃ srcTy lm, HasType env ctx s (.squash srcTy) ∧
        HasType env (ctx.push (.squash srcTy)) m (.sort lm) ∧
        HasType env (ctx.push srcTy) c
          (.squash (subst (lift m 1 1) (.mkSquash (lift srcTy 1 0) (.var 0)))) ∧
        TyEq env ctx (.squash (subst m s)) T
  | .case m cl cr s =>
      ∃ lTy rTy lm, HasType env ctx s (.sum lTy rTy) ∧
        HasType env (ctx.push (.sum lTy rTy)) m (.sort lm) ∧
        HasType env (ctx.push lTy) cl
          (subst (lift m 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) ∧
        HasType env (ctx.push rTy) cr
          (subst (lift m 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) ∧
        TyEq env ctx (subst m s) T
  | .elimNat m b st s =>
      ∃ lm, HasType env (ctx.push .nat) m (.sort lm) ∧
        HasType env ctx b (subst m .zero) ∧
        HasType env ((ctx.push .nat).push m) st (subst (lift m 2 1) (.succ (.var 1))) ∧
        HasType env ctx s .nat ∧
        TyEq env ctx (subst m s) T
  | .j m b eq =>
      ∃ aTy lhs rhs lm, HasType env ctx eq (.id aTy lhs rhs) ∧
        HasType env ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0))) m (.sort lm) ∧
        HasType env ctx b (subst2 m lhs (.refl aTy lhs)) ∧
        TyEq env ctx (subst2 m rhs eq) T
  | .elimW m st s =>
      ∃ shape pos lm, HasType env ctx s (.w shape pos) ∧
        HasType env (ctx.push (.w shape pos)) m (.sort lm) ∧
        HasType env
          (((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
            (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))))
          st (subst (lift m 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) ∧
        TyEq env ctx (subst m s) T
  | .elimWf m st s =>
      ∃ l shape arity lm, HasType env ctx s (.wf l shape arity) ∧
        HasType env (ctx.push (.wf l shape arity)) m (.sort lm) ∧
        HasType env
          (((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
            (.pi (mkFin (lift arity 1 0))
              (subst (lift m 3 1)
                (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))))
          st (subst (lift m 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) ∧
        TyEq env ctx (subst m s) T

private theorem hasTypeInv_conv {env : Env} {ctx : Ctx} {e T1 T2 : Expr}
    (h : HasTypeInv env ctx e T1) (hc : DefEqTy env ctx T1 T2) : HasTypeInv env ctx e T2 := by
  cases e with
  | var i => obtain ⟨hwf, ty, h1, hd⟩ := h; exact ⟨hwf, ty, h1, Or.inr (hd.transDefEqTy hc)⟩
  | const id => obtain ⟨hwf, d, h1, hd⟩ := h; exact ⟨hwf, d, h1, Or.inr (hd.transDefEqTy hc)⟩
  | sort l => obtain ⟨hwf, hl, hd⟩ := h; exact ⟨hwf, hl, Or.inr (hd.transDefEqTy hc)⟩
  | pi d c => obtain ⟨l1, l2, h1, h2, hd⟩ := h; exact ⟨l1, l2, h1, h2, Or.inr (hd.transDefEqTy hc)⟩
  | lam dom body => obtain ⟨l1, cod, h1, h2, hd⟩ := h; exact ⟨l1, cod, h1, h2, Or.inr (hd.transDefEqTy hc)⟩
  | sigma a b => obtain ⟨l1, l2, h1, h2, hd⟩ := h; exact ⟨l1, l2, h1, h2, Or.inr (hd.transDefEqTy hc)⟩
  | pair aT bT a b => obtain ⟨l1, l2, h1, h2, h3, h4, hd⟩ := h; exact ⟨l1, l2, h1, h2, h3, h4, Or.inr (hd.transDefEqTy hc)⟩
  | unit l => obtain ⟨hwf, hd⟩ := h; exact ⟨hwf, Or.inr (hd.transDefEqTy hc)⟩
  | triv l => obtain ⟨hwf, hd⟩ := h; exact ⟨hwf, Or.inr (hd.transDefEqTy hc)⟩
  | empty l => obtain ⟨hwf, hd⟩ := h; exact ⟨hwf, Or.inr (hd.transDefEqTy hc)⟩
  | w s p => obtain ⟨l1, l2, h1, h2, hd⟩ := h; exact ⟨l1, l2, h1, h2, Or.inr (hd.transDefEqTy hc)⟩
  | sum a b => obtain ⟨l1, l2, h1, h2, hd⟩ := h; exact ⟨l1, l2, h1, h2, Or.inr (hd.transDefEqTy hc)⟩
  | nat => obtain ⟨hwf, hd⟩ := h; exact ⟨hwf, Or.inr (hd.transDefEqTy hc)⟩
  | zero => obtain ⟨hwf, hd⟩ := h; exact ⟨hwf, Or.inr (hd.transDefEqTy hc)⟩
  | natLit n => obtain ⟨hwf, hd⟩ := h; exact ⟨hwf, Or.inr (hd.transDefEqTy hc)⟩
  | id t l r => obtain ⟨lv, h1, h2, h3, hd⟩ := h; exact ⟨lv, h1, h2, h3, Or.inr (hd.transDefEqTy hc)⟩
  | sEq t l r => obtain ⟨lv, h1, h2, h3, hd⟩ := h; exact ⟨lv, h1, h2, h3, Or.inr (hd.transDefEqTy hc)⟩
  | sRefl t a => obtain ⟨l, h1, h2, hd⟩ := h; exact ⟨l, h1, h2, Or.inr (hd.transDefEqTy hc)⟩
  | sEmpty l => obtain ⟨hwf, hd⟩ := h; exact ⟨hwf, Or.inr (hd.transDefEqTy hc)⟩
  | squash t => obtain ⟨lv, h1, hd⟩ := h; exact ⟨lv, h1, Or.inr (hd.transDefEqTy hc)⟩
  | mkSquash t a => obtain ⟨l, h1, h2, hd⟩ := h; exact ⟨l, h1, h2, Or.inr (hd.transDefEqTy hc)⟩
  | unsquashEmpty s => obtain ⟨l, h1, hd⟩ := h; exact ⟨l, h1, Or.inr (hd.transDefEqTy hc)⟩
  | wf l s n => obtain ⟨hl, h1, h2, hd⟩ := h; exact ⟨hl, h1, h2, Or.inr (hd.transDefEqTy hc)⟩
  | succ n => obtain ⟨h1, hd⟩ := h; exact ⟨h1, Or.inr (hd.transDefEqTy hc)⟩
  | inl a b x => obtain ⟨l1, l2, h1, h2, h3, hd⟩ := h; exact ⟨l1, l2, h1, h2, h3, Or.inr (hd.transDefEqTy hc)⟩
  | inr a b y => obtain ⟨l1, l2, h1, h2, h3, hd⟩ := h; exact ⟨l1, l2, h1, h2, h3, Or.inr (hd.transDefEqTy hc)⟩
  | refl t a => obtain ⟨l, h1, h2, hd⟩ := h; exact ⟨l, h1, h2, Or.inr (hd.transDefEqTy hc)⟩
  | sup s p a f => obtain ⟨l1, l2, h1, h2, h3, h4, hd⟩ := h; exact ⟨l1, l2, h1, h2, h3, h4, Or.inr (hd.transDefEqTy hc)⟩
  | supf l s n a cs => obtain ⟨hl, h1, h2, h3, h4, hd⟩ := h; exact ⟨hl, h1, h2, h3, h4, Or.inr (hd.transDefEqTy hc)⟩
  | app f a => obtain ⟨dom, cod, h1, h2, hd⟩ := h; exact ⟨dom, cod, h1, h2, Or.inr (hd.transDefEqTy hc)⟩
  | fst p => obtain ⟨aT, bT, h1, hd⟩ := h; exact ⟨aT, bT, h1, Or.inr (hd.transDefEqTy hc)⟩
  | snd p => obtain ⟨aT, bT, h1, hd⟩ := h; exact ⟨aT, bT, h1, Or.inr (hd.transDefEqTy hc)⟩
  | elimEmpty m s => obtain ⟨ls, lm, h1, h2, hd⟩ := h; exact ⟨ls, lm, h1, h2, Or.inr (hd.transDefEqTy hc)⟩
  | elimSEmpty m s => obtain ⟨ls, lm, h1, h2, hd⟩ := h; exact ⟨ls, lm, h1, h2, Or.inr (hd.transDefEqTy hc)⟩
  | elimSquash m c s => obtain ⟨srcTy, lm, h1, h2, h3, hd⟩ := h; exact ⟨srcTy, lm, h1, h2, h3, Or.inr (hd.transDefEqTy hc)⟩
  | case m cl cr s => obtain ⟨lTy, rTy, lm, h1, h2, h3, h4, hd⟩ := h; exact ⟨lTy, rTy, lm, h1, h2, h3, h4, Or.inr (hd.transDefEqTy hc)⟩
  | elimNat m b st s => obtain ⟨lm, h1, h2, h3, h4, hd⟩ := h; exact ⟨lm, h1, h2, h3, h4, Or.inr (hd.transDefEqTy hc)⟩
  | j m b eq => obtain ⟨aTy, lhs, rhs, lm, h1, h2, h3, hd⟩ := h; exact ⟨aTy, lhs, rhs, lm, h1, h2, h3, Or.inr (hd.transDefEqTy hc)⟩
  | elimW m st s => obtain ⟨shape, pos, lm, h1, h2, h3, hd⟩ := h; exact ⟨shape, pos, lm, h1, h2, h3, Or.inr (hd.transDefEqTy hc)⟩
  | elimWf m st s => obtain ⟨l, shape, arity, lm, h1, h2, h3, hd⟩ := h; exact ⟨l, shape, arity, lm, h1, h2, h3, Or.inr (hd.transDefEqTy hc)⟩

/-- Unconditional syntax-directed inversion for `HasType`. -/
private theorem hasType_inv {env : Env} {ctx : Ctx} {e T : Expr}
    (h : HasType env ctx e T) : HasTypeInv env ctx e T :=
  match h with
  | .var hwf h1 => ⟨hwf, _, h1, .refl _⟩
  | .const hwf h1 => ⟨hwf, _, h1, .refl _⟩
  | .sort hwf hl => ⟨hwf, hl, .refl _⟩
  | .pi h1 h2 => ⟨_, _, h1, h2, .refl _⟩
  | .lam h1 h2 => ⟨_, _, h1, h2, .refl _⟩
  | .sigma h1 h2 => ⟨_, _, h1, h2, .refl _⟩
  | .pair h1 h2 h3 h4 => ⟨_, _, h1, h2, h3, h4, .refl _⟩
  | .unit hwf => ⟨hwf, .refl _⟩
  | .triv hwf => ⟨hwf, .refl _⟩
  | .empty hwf => ⟨hwf, .refl _⟩
  | .w h1 h2 => ⟨_, _, h1, h2, .refl _⟩
  | .sum h1 h2 => ⟨_, _, h1, h2, .refl _⟩
  | .nat hwf => ⟨hwf, .refl _⟩
  | .zero hwf => ⟨hwf, .refl _⟩
  | .natLit hwf => ⟨hwf, .refl _⟩
  | .id h1 h2 h3 => ⟨_, h1, h2, h3, .refl _⟩
  | .sEq h1 h2 h3 => ⟨_, h1, h2, h3, .refl _⟩
  | .sRefl h1 h2 => ⟨_, h1, h2, .refl _⟩
  | .sEmpty hwf => ⟨hwf, .refl _⟩
  | .squash h1 => ⟨_, h1, .refl _⟩
  | .mkSquash h1 h2 => ⟨_, h1, h2, .refl _⟩
  | .unsquashEmpty h1 => ⟨_, h1, .refl _⟩
  | .wf hl h1 h2 => ⟨hl, h1, h2, .refl _⟩
  | .succ h1 => ⟨h1, .refl _⟩
  | .inl h1 h2 h3 => ⟨_, _, h1, h2, h3, .refl _⟩
  | .inr h1 h2 h3 => ⟨_, _, h1, h2, h3, .refl _⟩
  | .refl h1 h2 => ⟨_, h1, h2, .refl _⟩
  | .sup h1 h2 h3 h4 => ⟨_, _, h1, h2, h3, h4, .refl _⟩
  | .supf hl h1 h2 h3 h4 => ⟨hl, h1, h2, h3, h4, .refl _⟩
  | .app h1 h2 => ⟨_, _, h1, h2, .refl _⟩
  | .fst h1 => ⟨_, _, h1, .refl _⟩
  | .snd h1 => ⟨_, _, h1, .refl _⟩
  | .elimEmpty h1 h2 => ⟨_, _, h1, h2, .refl _⟩
  | .elimSEmpty h1 h2 => ⟨_, _, h1, h2, .refl _⟩
  | .elimSquash h1 h2 h3 => ⟨_, _, h1, h2, h3, .refl _⟩
  | .case h1 h2 h3 h4 => ⟨_, _, _, h1, h2, h3, h4, .refl _⟩
  | .elimNat h1 h2 h3 h4 => ⟨_, h1, h2, h3, h4, .refl _⟩
  | .j h1 h2 h3 => ⟨_, _, _, _, h1, h2, h3, .refl _⟩
  | .elimW h1 h2 h3 => ⟨_, _, _, h1, h2, h3, .refl _⟩
  | .elimWf h1 h2 h3 => ⟨_, _, _, _, h1, h2, h3, .refl _⟩
  | .conv h' hc => hasTypeInv_conv (hasType_inv h') hc

-- ============================================================================
-- Section 3: Environment Well-Formedness Interface (`SoundnessMeta`)
-- ============================================================================

/-- Environment precondition for `checkDecl` / `infer` / `check` / `isDefEq` soundness:
    ONLY prefix-ordered well-formedness (`Fundamental.EnvWF env`), with **ZERO semantic
    metatheory axioms**.
    Every former metatheory field (originally 13 fields) is now a proved theorem:
    - `sortInj`, `emptyInj`, `sEmptyInj`, and the level component of `wfInj`
      (proved in `DomainModel.lean` via the Scott `D∞` inverse-limit domain model);
    - `piInj`, `sigmaInj`, `sumInj`, `idInj`, `squashInj`, `wInj`, `wfInj`
      (proved in `Fundamental.lean` via the staged logical relation over `D∞` and upgraded
      to `DefEq` at `Sort l` below via `defEqTy_to_defEq`);
    - `substValCong` and `DefEq` regularity (`defEq_reg`) (proved in `Metatheory.lean`);
    - `validity`, `typeUniqueness`, and `subjectReduction` / `step_to_defEq` (proved below);
    - `envWF` itself is established unconditionally for every environment produced by
      executable `checkEnv` via `checkEnv_sound` at the end of this file. -/
structure SoundnessMeta (env : Env) : Prop where
  envWF : Fundamental.EnvWF env

/-- Explicit non-vacuous witness for the empty environment. -/
theorem soundnessMeta_empty : SoundnessMeta {} := ⟨.empty⟩

namespace SoundnessMeta

-- ---- Proved environment & domain-model theorems ----

theorem envWellTyped {env : Env} (M : SoundnessMeta env) : EnvWellTyped env :=
  M.envWF.envWellTyped

theorem envClosed {env : Env} (M : SoundnessMeta env) : EnvClosed env :=
  M.envWF.envClosed

theorem sortInj {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {l1 l2 : Level}
    (h : DefEqTy env ctx (.sort l1) (.sort l2)) : l1 = l2 :=
  DomainModel.defEqTy_sort_inj M.envClosed h

theorem emptyInj {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {l1 l2 : Level}
    (h : DefEqTy env ctx (.empty l1) (.empty l2)) : l1 = l2 :=
  DomainModel.defEqTy_empty_inj M.envClosed h

theorem sEmptyInj {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {l1 l2 : Level}
    (h : DefEqTy env ctx (.sEmpty l1) (.sEmpty l2)) : l1 = l2 :=
  DomainModel.defEqTy_sEmpty_inj M.envClosed h

-- ---- Proved typing validity (discharged from `envWF`, `defEqTy_pi_inj`, `defEqTy_sigma_inj`) ----

theorem validity {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {e ty : Expr}
    (h : HasType env ctx e ty) : IsType env ctx ty :=
  match h with
  | .var hwf hlk =>
    let ⟨_, hT⟩ := ctxWF_lookup_hasType M.envClosed hwf hlk
    hT.isType
  | @HasType.const _ _ _ d hwf hget => by
    obtain ⟨⟨l, hT⟩, _⟩ := M.envWellTyped _ _ hget
    have ⟨hTyCl, _⟩ := M.envClosed _ _ hget
    have hWk : HasType env ctx d.ty (.sort l) := by
      have h := weaken_ext M.envClosed (extCtx_empty ctx) hwf hT
      rw [lift_noop _ ctx.size 0 (by rw [hTyCl]; omega)] at h
      simpa [lift] using h
    exact hWk.isType
  | .sort hwf _ => isType_sort hwf _
  | .pi h1 _ => isType_sort (hasType_ctxWF h1) _
  | .lam h1 h2 =>
    let hc := M.validity h2
    .topPi (.refl h1) hc hc
  | .app hf ha =>
    let ⟨_, hc⟩ := Fundamental.defEqTy_pi_inj M.envWF (M.validity hf)
    subst_defEqTy M.envClosed hc ha
  | .sigma h1 _ => isType_sort (hasType_ctxWF h1) _
  | .pair h1 h2 _ _ => (HasType.sigma h1 h2).isType
  | .fst hp =>
    (Fundamental.defEqTy_sigma_inj M.envWF (M.validity hp)).1
  | .snd hp =>
    subst_defEqTy M.envClosed (Fundamental.defEqTy_sigma_inj M.envWF (M.validity hp)).2 (.fst hp)
  | .unit hwf => isType_sort hwf _
  | .triv hwf => (HasType.unit hwf).isType
  | .empty hwf => isType_sort hwf _
  | .elimEmpty hs hm => (subst_hasType M.envClosed hm hs).isType
  | .sum h1 _ => isType_sort (hasType_ctxWF h1) _
  | .inl h1 h2 _ => (HasType.sum h1 h2).isType
  | .inr h1 h2 _ => (HasType.sum h1 h2).isType
  | .case hs hm _ _ => (subst_hasType M.envClosed hm hs).isType
  | .nat hwf => isType_sort hwf 0
  | .zero hwf => (HasType.nat hwf).isType
  | .natLit hwf => (HasType.nat hwf).isType
  | .succ hn => (HasType.nat (hasType_ctxWF hn)).isType
  | .elimNat hm _ _ hs => (subst_hasType M.envClosed hm hs).isType
  | .id h1 _ _ => isType_sort (hasType_ctxWF h1) _
  | .refl h1 h2 => (HasType.id h1 h2 h2).isType
  | @HasType.j _ _ m b eq aTy lhs rhs lm heq hm _ => by
    obtain ⟨_, hid⟩ := isType_small_of_ne M.envClosed (M.validity heq) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
    obtain ⟨_, _, _, hrhs, _⟩ := hasType_inv hid
    have hsubId : subst (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) rhs = .id aTy lhs rhs := by
      simp only [subst, substAt,
        show substAt (lift aTy 1 0) rhs 0 = aTy from substLift1_uncond aTy rhs,
        show substAt (lift lhs 1 0) rhs 0 = lhs from substLift1_uncond lhs rhs,
        beq_self_eq_true, ↓reduceIte, lift_zero]
    exact (subst2_hasType M.envClosed hm hrhs (by rw [hsubId]; exact heq)).isType
  | .sEq h1 _ _ => isType_sort (hasType_ctxWF h1) _
  | .sRefl h1 h2 => (HasType.sEq h1 h2 h2).isType
  | .sEmpty hwf => isType_sort hwf _
  | .elimSEmpty hs hm => (subst_hasType M.envClosed hm hs).isType
  | .squash h1 => isType_sort (hasType_ctxWF h1) _
  | .mkSquash h1 _ => (HasType.squash h1).isType
  | .elimSquash hs hm _ => (HasType.squash (subst_hasType M.envClosed hm hs)).isType
  | .unsquashEmpty hs => (HasType.empty (hasType_ctxWF hs)).isType
  | .w h1 _ => isType_sort (hasType_ctxWF h1) _
  | .sup h1 h2 _ _ => (HasType.w h1 h2).isType
  | .elimW hs hm _ => (subst_hasType M.envClosed hm hs).isType
  | .wf _ h1 _ => isType_sort (hasType_ctxWF h1) _
  | .supf hl h1 h2 _ _ => (HasType.wf hl h1 h2).isType
  | .elimWf hs hm _ => (subst_hasType M.envClosed hm hs).isType
  | .conv _ hc => hc.isType_right

-- ---- Proved structural helpers ----

theorem ctxConvHasType {env : Env} (M : SoundnessMeta env) {ctx1 ctx2 : Ctx} {e ty : Expr}
    (hCtx : CtxDefEq env ctx1 ctx2) (h : HasType env ctx2 e ty) : HasType env ctx1 e ty :=
  ctxConv_hasType M.envClosed hCtx h

theorem ctxConvDefEqTy {env : Env} (M : SoundnessMeta env) {ctx1 ctx2 : Ctx} {a b : Expr}
    (hCtx : CtxDefEq env ctx1 ctx2) (h : DefEqTy env ctx2 a b) : DefEqTy env ctx1 a b :=
  ctxConv_defEqTy M.envClosed hCtx h

theorem ctxConvDefEq {env : Env} (M : SoundnessMeta env) {ctx1 ctx2 : Ctx} {ty a b : Expr}
    (hCtx : CtxDefEq env ctx1 ctx2) (h : DefEq env ctx2 ty a b) : DefEq env ctx1 ty a b :=
  ctxConv_defEq M.envClosed hCtx h

theorem ctxDefEq_push {env : Env} (M : SoundnessMeta env) {ctx1 ctx2 : Ctx} {a1 a2 : Expr} {l : Level}
    (hCtx : CtxDefEq env ctx1 ctx2) (heq : DefEq env ctx1 (.sort l) a1 a2) :
    CtxDefEq env (ctx1.push a1) (ctx2.push a2) :=
  .push hCtx (defEq_reg M.envClosed heq).1 heq

theorem weaken {env : Env} (M : SoundnessMeta env) {ctx ctx' : Ctx} {k : Nat} {e ty : Expr}
    (hExt : ExtCtx ctx k ctx') (hwf' : CtxWF env ctx') (h : HasType env ctx e ty) :
    HasType env ctx' (lift e k 0) (lift ty k 0) :=
  weaken_ext M.envClosed hExt hwf' h

theorem weakenUnder1 {env : Env} (M : SoundnessMeta env) {ctx ctx' : Ctx} {k : Nat} {a e ty : Expr}
    (hExt : ExtCtx ctx k ctx') (hwf' : CtxWF env ctx') (h : HasType env (ctx.push a) e ty) :
    HasType env (ctx'.push (lift a k 0)) (lift e k 1) (lift ty k 1) :=
  weaken_ext_under1 M.envClosed hExt hwf' h

theorem substHasType {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {a e ty v : Expr}
    (he : HasType env (ctx.push a) e ty) (hv : HasType env ctx v a) :
    HasType env ctx (subst e v) (subst ty v) :=
  subst_hasType M.envClosed he hv

theorem subst2HasType {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {a b e ty u v : Expr}
    (he : HasType env ((ctx.push a).push b) e ty)
    (hu : HasType env ctx u a) (hv : HasType env ctx v (subst b u)) :
    HasType env ctx (subst2 e u v) (subst2 ty u v) :=
  subst2_hasType M.envClosed he hu hv

theorem liftCongTy {env : Env} (M : SoundnessMeta env) {ctx ctx' : Ctx} {k : Nat} {a b : Expr}
    (hExt : ExtCtx ctx k ctx') (hwf' : CtxWF env ctx') (h : DefEqTy env ctx a b) :
    DefEqTy env ctx' (lift a k 0) (lift b k 0) :=
  liftCongTy_ext M.envClosed hExt hwf' h

theorem liftUnder1CongTy {env : Env} (M : SoundnessMeta env) {ctx ctx' : Ctx} {k : Nat} {a e1 e2 : Expr}
    (hExt : ExtCtx ctx k ctx') (hwf' : CtxWF env ctx') (h : DefEqTy env (ctx.push a) e1 e2) :
    DefEqTy env (ctx'.push (lift a k 0)) (lift e1 k 1) (lift e2 k 1) :=
  liftCongTy_ext_under1 M.envClosed hExt hwf' h

theorem liftCong {env : Env} (M : SoundnessMeta env) {ctx ctx' : Ctx} {k : Nat} {ty a b : Expr}
    (hExt : ExtCtx ctx k ctx') (hwf' : CtxWF env ctx') (h : DefEq env ctx ty a b) :
    DefEq env ctx' (lift ty k 0) (lift a k 0) (lift b k 0) :=
  liftCong_ext M.envClosed hExt hwf' h

theorem liftUnder1Cong {env : Env} (M : SoundnessMeta env) {ctx ctx' : Ctx} {k : Nat} {a ty e1 e2 : Expr}
    (hExt : ExtCtx ctx k ctx') (hwf' : CtxWF env ctx') (h : DefEq env (ctx.push a) ty e1 e2) :
    DefEq env (ctx'.push (lift a k 0)) (lift ty k 1) (lift e1 k 1) (lift e2 k 1) :=
  liftCong_ext_under1 M.envClosed hExt hwf' h

theorem defEq_congLam {env : Env} (M : SoundnessMeta env)
    {ctx : Ctx} {d1 d2 b1 b2 cod : Expr} {l1 : Level}
    (hd : DefEq env ctx (.sort l1) d1 d2)
    (hb : DefEq env (ctx.push d1) cod b1 b2)
    (hb2 : HasType env (ctx.push d2) b2 cod) :
    DefEq env ctx (.pi d1 cod) (.lam d1 b1) (.lam d2 b2) := by
  have ⟨hd1, hd2⟩ := defEq_reg M.envClosed hd
  have ⟨hb1, _⟩ := defEq_reg M.envClosed hb
  have hwf0 := hasType_ctxWF hd1
  have hwf1 : CtxWF env (ctx.push d1) := .cons hwf0 hd1
  have hcod : IsType env (ctx.push d1) cod := M.validity hb1
  have hcod2 : IsType env (ctx.push d2) cod :=
    M.ctxConvDefEqTy (.push (.refl ctx) hd2 (.symm hd)) hcod
  have hf1 : HasType env ctx (.lam d1 b1) (.pi d1 cod) := .lam hd1 hb1
  have hf2 : HasType env ctx (.lam d2 b2) (.pi d1 cod) :=
    .conv (.lam hd2 hb2) (.symm (.topPi hd hcod hcod2))
  apply DefEq.piEta hd1 hf1 hf2
  have hd1W : HasType env (ctx.push d1) (lift d1 1 0) (.sort l1) := by
    simpa [lift] using M.weaken (.push d1 .zero) hwf1 hd1
  have hd2W : HasType env (ctx.push d1) (lift d2 1 0) (.sort l1) := by
    simpa [lift] using M.weaken (.push d1 .zero) hwf1 hd2
  have hdW : DefEq env (ctx.push d1) (.sort l1) (lift d1 1 0) (lift d2 1 0) := by
    simpa [lift] using M.liftCong (.push d1 .zero) hwf1 hd
  have hv0 : HasType env (ctx.push d1) (.var 0) (lift d1 1 0) :=
    .var hwf1 (ctx_lookup_push_zero ctx d1)
  have hb1W := M.weakenUnder1 (.push d1 .zero) hwf1 hb1
  have hb2W := M.weakenUnder1 (.push d1 .zero) hwf1 hb2
  have hL : DefEq env (ctx.push d1) cod (.app (lift (.lam d1 b1) 1 0) (.var 0)) b1 := by
    have h := DefEq.betaApp hd1W hb1W hv0
    simpa [lift, etaCancel_uncond] using h
  have hR : DefEq env (ctx.push d1) cod (.app (lift (.lam d2 b2) 1 0) (.var 0)) b2 := by
    have h := DefEq.betaApp hd2W hb2W (.conv hv0 (.ofSort hdW))
    simpa [lift, etaCancel_uncond] using h
  exact .trans hL (.trans hb (.symm hR))

theorem ext1 {env : Env} (_M : SoundnessMeta env) (ctx : Ctx) (d1 : Expr) : ExtCtx ctx 1 (ctx.push d1) :=
  .push d1 .zero

theorem ext2 {env : Env} (_M : SoundnessMeta env) (ctx : Ctx) (d1 d2 : Expr) : ExtCtx ctx 2 ((ctx.push d1).push d2) :=
  .push d2 (.push d1 .zero)

theorem ext3 {env : Env} (_M : SoundnessMeta env) (ctx : Ctx) (d1 d2 d3 : Expr) : ExtCtx ctx 3 (((ctx.push d1).push d2).push d3) :=
  .push d3 (.push d2 (.push d1 .zero))

theorem ext5 {env : Env} (_M : SoundnessMeta env) (ctx : Ctx) (d1 d2 d3 d4 d5 : Expr) :
    ExtCtx ctx 5 (((((ctx.push d1).push d2).push d3).push d4).push d5) :=
  .push d5 (.push d4 (.push d3 (.push d2 (.push d1 .zero))))

/-- Type uniqueness under full typed `DefEqTy`. -/
theorem typeUniqueness {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {e t1 t2 : Expr}
    (h1 : HasType env ctx e t1) (h2 : HasType env ctx e t2) : DefEqTy env ctx t1 t2 :=
  match h1 with
  | .var hwf hlk1 => by
    obtain ⟨_, ty2, hlk2, hc⟩ := hasType_inv h2
    rw [hlk1] at hlk2; cases hlk2
    exact hc.toDefEqTy (M.validity (.var hwf hlk1))
  | .const hwf hget1 => by
    obtain ⟨_, d2, hget2, hc⟩ := hasType_inv h2
    rw [hget1] at hget2; cases hget2
    exact hc.toDefEqTy (M.validity (.const hwf hget1))
  | .sort hwf hl => by
    obtain ⟨_, _, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (isType_sort hwf _)
  | .pi h1a h1b => by
    obtain ⟨l1', l2', h2a, h2b, hc⟩ := hasType_inv h2
    have e1 := M.sortInj (M.typeUniqueness h1a h2a)
    have e2 := M.sortInj (M.typeUniqueness h1b h2b)
    subst e1; subst e2
    exact hc.toDefEqTy (isType_sort (hasType_ctxWF h1a) _)
  | .lam h1a h1b => by
    obtain ⟨_, cod2, _, h2b, hc⟩ := hasType_inv h2
    have eqCod := M.typeUniqueness h1b h2b
    have hpi := DefEqTy.topPi (.refl h1a) eqCod eqCod.isType_right
    exact .trans hpi (hc.toDefEqTy hpi.isType_right)
  | .app h1f h1a => by
    obtain ⟨dom2, cod2, h2f, _, hc⟩ := hasType_inv h2
    have ⟨_, eqCod⟩ := Fundamental.defEqTy_pi_inj M.envWF (M.typeUniqueness h1f h2f)
    have hsub := subst_defEqTy M.envClosed eqCod h1a
    exact .trans hsub (hc.toDefEqTy hsub.isType_right)
  | .sigma h1a h1b => by
    obtain ⟨l1', l2', h2a, h2b, hc⟩ := hasType_inv h2
    have e1 := M.sortInj (M.typeUniqueness h1a h2a)
    have e2 := M.sortInj (M.typeUniqueness h1b h2b)
    subst e1; subst e2
    exact hc.toDefEqTy (isType_sort (hasType_ctxWF h1a) _)
  | .pair h1a h1b _ _ => by
    obtain ⟨_, _, _, _, _, _, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (HasType.sigma h1a h1b).isType
  | .fst h1p => by
    obtain ⟨aT2, bT2, h2p, hc⟩ := hasType_inv h2
    have ⟨hA, _⟩ := Fundamental.defEqTy_sigma_inj M.envWF (M.typeUniqueness h1p h2p)
    exact .trans hA (hc.toDefEqTy hA.isType_right)
  | .snd h1p => by
    obtain ⟨aT2, bT2, h2p, hc⟩ := hasType_inv h2
    have ⟨_, eqB⟩ := Fundamental.defEqTy_sigma_inj M.envWF (M.typeUniqueness h1p h2p)
    have hsub : DefEqTy env ctx _ (subst bT2 (.fst _)) :=
      subst_defEqTy M.envClosed eqB (.fst h1p)
    exact .trans hsub (hc.toDefEqTy hsub.isType_right)
  | .unit hwf => by
    obtain ⟨_, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (isType_sort hwf _)
  | .triv hwf => by
    obtain ⟨_, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (HasType.unit hwf).isType
  | .empty hwf => by
    obtain ⟨_, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (isType_sort hwf _)
  | .nat hwf => by
    obtain ⟨_, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (isType_sort hwf 0)
  | .zero hwf => by
    obtain ⟨_, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (HasType.nat hwf).isType
  | .natLit hwf => by
    obtain ⟨_, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (HasType.nat hwf).isType
  | .sEmpty hwf => by
    obtain ⟨_, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (isType_sort hwf _)
  | .elimEmpty h1s h1m => by
    obtain ⟨_, _, _, _, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (subst_hasType M.envClosed h1m h1s).isType
  | .sum h1a h1b => by
    obtain ⟨l1', l2', h2a, h2b, hc⟩ := hasType_inv h2
    have e1 := M.sortInj (M.typeUniqueness h1a h2a)
    have e2 := M.sortInj (M.typeUniqueness h1b h2b)
    subst e1; subst e2
    exact hc.toDefEqTy (isType_sort (hasType_ctxWF h1a) _)
  | .inl h1a h1b _ => by
    obtain ⟨_, _, _, _, _, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (HasType.sum h1a h1b).isType
  | .inr h1a h1b _ => by
    obtain ⟨_, _, _, _, _, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (HasType.sum h1a h1b).isType
  | .case h1s h1m _ _ => by
    obtain ⟨_, _, _, _, _, _, _, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (subst_hasType M.envClosed h1m h1s).isType
  | .succ h1n => by
    obtain ⟨_, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (HasType.nat (hasType_ctxWF h1n)).isType
  | .elimNat h1m _ _ h1s => by
    obtain ⟨_, _, _, _, _, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (subst_hasType M.envClosed h1m h1s).isType
  | .id h1t _ _ => by
    obtain ⟨lv2, h2t, _, _, hc⟩ := hasType_inv h2
    have e := M.sortInj (M.typeUniqueness h1t h2t)
    subst e
    exact hc.toDefEqTy (isType_sort (hasType_ctxWF h1t) _)
  | .refl h1t h1a => by
    obtain ⟨_, _, _, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (HasType.id h1t h1a h1a).isType
  | @HasType.j _ _ m b eq aTy lhs rhs lm h1eq h1m _ => by
    obtain ⟨aTy2, lhs2, rhs2, _, h2eq, _, _, hc⟩ := hasType_inv h2
    have ⟨_, _, eqRhs⟩ := Fundamental.defEqTy_id_inj M.envWF (M.typeUniqueness h1eq h2eq)
    have hsubId : subst (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) rhs = .id aTy lhs rhs := by
      simp only [subst, substAt,
        show substAt (lift aTy 1 0) rhs 0 = aTy from substLift1_uncond aTy rhs,
        show substAt (lift lhs 1 0) rhs 0 = lhs from substLift1_uncond lhs rhs,
        beq_self_eq_true, ↓reduceIte, lift_zero]
    have hsub : DefEqTy env ctx (subst2 m rhs eq) (subst2 m rhs2 eq) :=
      subst2ValCongTy M.envClosed h1m.isType eqRhs (by rw [hsubId]; exact .refl h1eq)
    exact .trans hsub (hc.toDefEqTy hsub.isType_right)
  | .sEq h1t _ _ => by
    obtain ⟨lv2, h2t, _, _, hc⟩ := hasType_inv h2
    have e := M.sortInj (M.typeUniqueness h1t h2t)
    subst e
    exact hc.toDefEqTy (isType_sort (hasType_ctxWF h1t) _)
  | .sRefl h1t h1a => by
    obtain ⟨_, _, _, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (HasType.sEq h1t h1a h1a).isType
  | .elimSEmpty h1s h1m => by
    obtain ⟨_, _, _, _, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (subst_hasType M.envClosed h1m h1s).isType
  | .squash h1t => by
    obtain ⟨lv2, h2t, hc⟩ := hasType_inv h2
    have e := M.sortInj (M.typeUniqueness h1t h2t)
    subst e
    exact hc.toDefEqTy (isType_sort (hasType_ctxWF h1t) _)
  | .mkSquash h1t _ => by
    obtain ⟨_, _, _, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (HasType.squash h1t).isType
  | .elimSquash h1s h1m _ => by
    obtain ⟨_, _, _, _, _, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (HasType.squash (subst_hasType M.envClosed h1m h1s)).isType
  | .unsquashEmpty h1s => by
    obtain ⟨l2, h2s, hc⟩ := hasType_inv h2
    have hsq := Fundamental.defEqTy_squash_inj M.envWF (M.typeUniqueness h1s h2s)
    have e := M.emptyInj hsq
    subst e
    exact hc.toDefEqTy (HasType.empty (hasType_ctxWF h1s)).isType
  | .w h1a h1b => by
    obtain ⟨l1', l2', h2a, h2b, hc⟩ := hasType_inv h2
    have e1 := M.sortInj (M.typeUniqueness h1a h2a)
    have e2 := M.sortInj (M.typeUniqueness h1b h2b)
    subst e1; subst e2
    exact hc.toDefEqTy (isType_sort (hasType_ctxWF h1a) _)
  | .sup h1a h1b _ _ => by
    obtain ⟨_, _, _, _, _, _, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (HasType.w h1a h1b).isType
  | .elimW h1s h1m _ => by
    obtain ⟨_, _, _, _, _, _, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (subst_hasType M.envClosed h1m h1s).isType
  | .wf hl h1a h1b => by
    obtain ⟨_, _, _, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (isType_sort (hasType_ctxWF h1a) _)
  | .supf hl h1a h1b _ _ => by
    obtain ⟨_, _, _, _, _, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (HasType.wf hl h1a h1b).isType
  | .elimWf h1s h1m _ => by
    obtain ⟨_, _, _, _, _, _, _, hc⟩ := hasType_inv h2
    exact hc.toDefEqTy (subst_hasType M.envClosed h1m h1s).isType
  | .conv h1' hc =>
    .trans (.symm hc) (M.typeUniqueness h1' h2)

/-- Upgrading `DefEqTy env ctx A B` to `DefEq env ctx (.sort l) A B` whenever `A : Sort l`. -/
theorem defEqTy_small_iff {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {A B : Expr}
    (h : DefEqTy env ctx A B) :
    ((∃ l, HasType env ctx A (.sort l)) ↔ (∃ l, HasType env ctx B (.sort l))) ∧
    (∀ l, HasType env ctx A (.sort l) → DefEq env ctx (.sort l) A B) :=
  match h with
  | @DefEqTy.ofSort _ _ l0 _ _ h1 => by
    have ⟨hA0, hB0⟩ := defEq_reg M.envClosed h1
    refine ⟨⟨fun _ => ⟨l0, hB0⟩, fun _ => ⟨l0, hA0⟩⟩, fun l hAl => ?_⟩
    have hl : l0 = l := M.sortInj (M.typeUniqueness hA0 hAl)
    subst hl; exact h1
  | .topSort _ => by
    have hno : ∀ l, ¬ HasType env ctx (.sort (UInt64.size.toUInt64 - 1)) (.sort l) := by
      intro l ht
      obtain ⟨_, hne, _⟩ := hasType_inv ht
      exact hne rfl
    exact ⟨⟨fun ⟨l, ht⟩ => absurd ht (hno l), fun ⟨l, ht⟩ => absurd ht (hno l)⟩,
      fun l ht => absurd ht (hno l)⟩
  | @DefEqTy.topPi _ _ l1 d1 d2 c1 c2 hd hc hc2 => by
    have ⟨ihIff, ihEq⟩ := M.defEqTy_small_iff hc
    have ⟨hd1, hd2⟩ := defEq_reg M.envClosed hd
    have hTo : ∀ l, HasType env ctx (.pi d1 c1) (.sort l) → DefEq env ctx (.sort l) (.pi d1 c1) (.pi d2 c2) := by
      intro l hpi1
      obtain ⟨la, lb, hda, hcb, hconv⟩ := hasType_inv hpi1
      have hl : max la lb = l := M.sortInj (hconv.toDefEqTy (isType_sort (hasType_ctxWF hda) _))
      have hla : l1 = la := M.sortInj (M.typeUniqueness hd1 hda)
      subst hl; subst hla
      have hcEq : DefEq env (ctx.push d1) (.sort lb) c1 c2 := ihEq lb hcb
      have hc2_1 : HasType env (ctx.push d1) c2 (.sort lb) := (defEq_reg M.envClosed hcEq).2
      have hc2_2 : HasType env (ctx.push d2) c2 (.sort lb) :=
        M.ctxConvHasType (.push (.refl ctx) hd2 (.symm hd)) hc2_1
      exact .congPi hd hcEq hc2_2
    refine ⟨⟨fun ⟨l, h1⟩ => ⟨l, (defEq_reg M.envClosed (hTo l h1)).2⟩, fun ⟨l, h2⟩ => ?_⟩, hTo⟩
    obtain ⟨la, lb, hda, hcb, hconv⟩ := hasType_inv h2
    have hl : max la lb = l := M.sortInj (hconv.toDefEqTy (isType_sort (hasType_ctxWF hda) _))
    have hla : l1 = la := M.sortInj (M.typeUniqueness hd2 hda)
    subst hl; subst hla
    have hc2_1 : HasType env (ctx.push d1) c2 (.sort lb) :=
      M.ctxConvHasType (.push (.refl ctx) hd1 hd) hcb
    obtain ⟨lb1, hc1⟩ := ihIff.mpr ⟨lb, hc2_1⟩
    exact ⟨max l1 lb1, .pi hd1 hc1⟩
  | .symm h1 => by
    have ⟨ihIff, ihEq⟩ := M.defEqTy_small_iff h1
    refine ⟨ihIff.symm, fun l hBl => ?_⟩
    obtain ⟨l', hAl'⟩ := ihIff.mpr ⟨l, hBl⟩
    have hAB := ihEq l' hAl'
    have hBl' := (defEq_reg M.envClosed hAB).2
    have hl : l' = l := M.sortInj (M.typeUniqueness hBl' hBl)
    subst hl; exact .symm hAB
  | .trans h1 h2 => by
    have ⟨ih1Iff, ih1Eq⟩ := M.defEqTy_small_iff h1
    have ⟨ih2Iff, ih2Eq⟩ := M.defEqTy_small_iff h2
    refine ⟨ih1Iff.trans ih2Iff, fun l hAl => ?_⟩
    have hAB := ih1Eq l hAl
    have hBl := (defEq_reg M.envClosed hAB).2
    exact .trans hAB (ih2Eq l hBl)

theorem defEqTy_to_defEq {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {A B : Expr} {l : Level}
    (hA : HasType env ctx A (.sort l)) (h : DefEqTy env ctx A B) :
    DefEq env ctx (.sort l) A B :=
  (M.defEqTy_small_iff h).2 l hA

-- ---- Proved structural type-former injectivities (discharged from `Fundamental.lean`) ----

theorem piInj {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {d1 c1 d2 c2 : Expr}
    (h : DefEqTy env ctx (.pi d1 c1) (.pi d2 c2)) :
    (∃ l1, DefEq env ctx (.sort l1) d1 d2) ∧ DefEqTy env (ctx.push d1) c1 c2 := by
  have ⟨hd, hc⟩ := Fundamental.defEqTy_pi_inj M.envWF h
  have ⟨_, l1, hd1⟩ := ctxWF_push_inv (defEqTy_ctxWF hc)
  exact ⟨⟨l1, M.defEqTy_to_defEq hd1 hd⟩, hc⟩

theorem sigmaInj {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {a1 b1 a2 b2 : Expr}
    (h : DefEqTy env ctx (.sigma a1 b1) (.sigma a2 b2)) :
    (∃ l1, DefEq env ctx (.sort l1) a1 a2) ∧ (∃ l2, DefEq env (ctx.push a1) (.sort l2) b1 b2) := by
  have ⟨ha, hb⟩ := Fundamental.defEqTy_sigma_inj M.envWF h
  obtain ⟨_, hsig⟩ := isType_small_of_ne M.envClosed h.isType_left (by intro hc; cases hc) (fun _ _ hc => by cases hc)
  obtain ⟨l1, l2, ha1, hb1, _⟩ := hasType_inv hsig
  exact ⟨⟨l1, M.defEqTy_to_defEq ha1 ha⟩, ⟨l2, M.defEqTy_to_defEq hb1 hb⟩⟩

theorem sumInj {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {a1 b1 a2 b2 : Expr}
    (h : DefEqTy env ctx (.sum a1 b1) (.sum a2 b2)) :
    (∃ l1, DefEq env ctx (.sort l1) a1 a2) ∧ (∃ l2, DefEq env ctx (.sort l2) b1 b2) := by
  have ⟨ha, hb⟩ := Fundamental.defEqTy_sum_inj M.envWF h
  obtain ⟨_, hsum⟩ := isType_small_of_ne M.envClosed h.isType_left (by intro hc; cases hc) (fun _ _ hc => by cases hc)
  obtain ⟨l1, l2, ha1, hb1, _⟩ := hasType_inv hsum
  exact ⟨⟨l1, M.defEqTy_to_defEq ha1 ha⟩, ⟨l2, M.defEqTy_to_defEq hb1 hb⟩⟩

theorem idInj {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {t1 l1 r1 t2 l2 r2 : Expr}
    (h : DefEqTy env ctx (.id t1 l1 r1) (.id t2 l2 r2)) :
    ∃ lv, DefEq env ctx (.sort lv) t1 t2 ∧ DefEq env ctx t1 l1 l2 ∧ DefEq env ctx t1 r1 r2 := by
  have ⟨ht, hl, hr⟩ := Fundamental.defEqTy_id_inj M.envWF h
  obtain ⟨_, hid⟩ := isType_small_of_ne M.envClosed h.isType_left (by intro hc; cases hc) (fun _ _ hc => by cases hc)
  obtain ⟨lv, ht1, _, _, _⟩ := hasType_inv hid
  exact ⟨lv, M.defEqTy_to_defEq ht1 ht, hl, hr⟩

theorem squashInj {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {a1 a2 : Expr}
    (h : DefEqTy env ctx (.squash a1) (.squash a2)) :
    ∃ lv, DefEq env ctx (.sort lv) a1 a2 := by
  have ha := Fundamental.defEqTy_squash_inj M.envWF h
  obtain ⟨_, hsq⟩ := isType_small_of_ne M.envClosed h.isType_left (by intro hc; cases hc) (fun _ _ hc => by cases hc)
  obtain ⟨lv, ha1, _⟩ := hasType_inv hsq
  exact ⟨lv, M.defEqTy_to_defEq ha1 ha⟩

theorem wInj {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {s1 p1 s2 p2 : Expr}
    (h : DefEqTy env ctx (.w s1 p1) (.w s2 p2)) :
    (∃ l1, DefEq env ctx (.sort l1) s1 s2) ∧ (∃ l2, DefEq env (ctx.push s1) (.sort l2) p1 p2) := by
  have ⟨hs, hp⟩ := Fundamental.defEqTy_w_inj M.envWF h
  obtain ⟨_, hw⟩ := isType_small_of_ne M.envClosed h.isType_left (by intro hc; cases hc) (fun _ _ hc => by cases hc)
  obtain ⟨l1, l2, hs1, hp1, _⟩ := hasType_inv hw
  exact ⟨⟨l1, M.defEqTy_to_defEq hs1 hs⟩, ⟨l2, M.defEqTy_to_defEq hp1 hp⟩⟩

theorem wfInj {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {l : Level} {s1 n1 s2 n2 : Expr}
    (h : DefEqTy env ctx (.wf l s1 n1) (.wf l s2 n2)) :
    DefEq env ctx (.sort l) s1 s2 ∧ DefEq env (ctx.push s1) .nat n1 n2 :=
  Fundamental.defEqTy_wf_inj M.envWF h

theorem wfInjFull {env : Env} (M : SoundnessMeta env) {ctx : Ctx}
    {l1 l2 : Level} {s1 n1 s2 n2 : Expr}
    (h : DefEqTy env ctx (.wf l1 s1 n1) (.wf l2 s2 n2)) :
    l1 = l2 ∧ DefEq env ctx (.sort l1) s1 s2 ∧ DefEq env (ctx.push s1) .nat n1 n2 := by
  have hl : l1 = l2 := DomainModel.defEqTy_wf_level_inj M.envClosed h
  subst hl
  have ⟨hs, hn⟩ := M.wfInj h
  exact ⟨rfl, hs, hn⟩

-- ---- Typed `mkVec` / `mkFin` / `mkNth` congruence ----

theorem defEq_mkVec {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {l : Level} {e1 e2 n1 n2 : Expr}
    (hl : l ≠ UInt64.size.toUInt64 - 1)
    (he : DefEq env ctx (.sort l) e1 e2) (hn : DefEq env ctx .nat n1 n2) :
    DefEq env ctx (.sort l) (mkVec l e1 n1) (mkVec l e2 n2) := by
  have ⟨he1, he2⟩ := defEq_reg M.envClosed he
  have ⟨hn1, hn2⟩ := defEq_reg M.envClosed hn
  have hwf0 := hasType_ctxWF he1
  have hwf1 : CtxWF env (ctx.push .nat) := .cons hwf0 (.nat hwf0)
  have hm : HasType env (ctx.push .nat) (.sort l) (.sort (l + 1)) := .sort hwf1 hl
  have hwf2 : CtxWF env ((ctx.push .nat).push (.sort l)) := .cons hwf1 hm
  have he2_2 : HasType env ((ctx.push .nat).push (.sort l)) (lift e2 2 0) (.sort l) := by
    simpa [lift] using M.weaken (M.ext2 ctx .nat (.sort l)) hwf2 he2
  have hwf3_2 : CtxWF env (((ctx.push .nat).push (.sort l)).push (lift e2 2 0)) := .cons hwf2 he2_2
  have hv1_2 : HasType env (((ctx.push .nat).push (.sort l)).push (lift e2 2 0)) (.var 1) (.sort l) :=
    .var hwf3_2 (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
  have he1_2 : HasType env ((ctx.push .nat).push (.sort l)) (lift e1 2 0) (.sort l) := by
    simpa [lift] using M.weaken (M.ext2 ctx .nat (.sort l)) hwf2 he1
  have hwf3_1 : CtxWF env (((ctx.push .nat).push (.sort l)).push (lift e1 2 0)) := .cons hwf2 he1_2
  have hv1_1 : HasType env (((ctx.push .nat).push (.sort l)).push (lift e1 2 0)) (.var 1) (.sort l) :=
    .var hwf3_1 (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
  have hst : DefEq env ((ctx.push .nat).push (.sort l)) (.sort l)
      (.sigma (lift e1 2 0) (.var 1)) (.sigma (lift e2 2 0) (.var 1)) := by
    have hmax : max l l = l := by simp [max]
    have h := DefEq.congSigma
      (by simpa [lift] using M.liftCong (M.ext2 ctx .nat (.sort l)) hwf2 he)
      (.refl hv1_1) hv1_2
    simpa [hmax] using h
  have h2 := hasType_mkVec M.envClosed hl he2 hn2
  simpa [mkVec, subst, substAt, lift] using
    DefEq.congElimNat hn (.refl hm) (.refl (.unit hwf0)) (by simpa [subst, substAt, lift] using hst) h2

theorem defEq_mkFin {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {n1 n2 : Expr}
    (hn : DefEq env ctx .nat n1 n2) :
    DefEq env ctx (.sort 0) (mkFin n1) (mkFin n2) := by
  have ⟨hn1, hn2⟩ := defEq_reg M.envClosed hn
  have hwf0 := hasType_ctxWF hn1
  have hwf1 : CtxWF env (ctx.push .nat) := .cons hwf0 (.nat hwf0)
  have hm : HasType env (ctx.push .nat) (.sort 0) (.sort (0 + 1)) := .sort hwf1 (by decide)
  have hwf2 : CtxWF env ((ctx.push .nat).push (.sort 0)) := .cons hwf1 hm
  have hv0 : HasType env ((ctx.push .nat).push (.sort 0)) (.var 0) (.sort 0) :=
    .var hwf2 (by rw [ctx_lookup_push_zero]; rfl)
  have hst : HasType env ((ctx.push .nat).push (.sort 0))
      (.sum (.unit 0) (.var 0)) (subst (lift (.sort 0) 2 1) (.succ (.var 1))) := by
    have hmax : max (0 : Level) 0 = 0 := rfl
    simpa [subst, substAt, lift, hmax] using HasType.sum (.unit hwf2 (l := 0)) hv0
  simpa [mkFin, subst, substAt] using
    DefEq.congElimNat hn (.refl hm) (.refl (.empty hwf0)) (.refl hst) (hasType_mkFin hn2)

theorem defEq_mkNth {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {l : Level}
    {e1 e2 n1 n2 c1 c2 i1 i2 : Expr}
    (hl : l ≠ UInt64.size.toUInt64 - 1)
    (he : DefEq env ctx (.sort l) e1 e2) (hn : DefEq env ctx .nat n1 n2)
    (hc : DefEq env ctx (mkVec l e1 n1) c1 c2) (hi : DefEq env ctx (mkFin n1) i1 i2) :
    DefEq env ctx e1 (mkNth l e1 n1 c1 i1) (mkNth l e2 n2 c2 i2) := by
  have ⟨he1, he2⟩ := defEq_reg M.envClosed he
  have ⟨hn1, hn2⟩ := defEq_reg M.envClosed hn
  have ⟨hc1, hc2⟩ := defEq_reg M.envClosed hc
  have ⟨hi1, hi2⟩ := defEq_reg M.envClosed hi
  have hwf0 := hasType_ctxWF he1
  have hwf1 : CtxWF env (ctx.push .nat) := .cons hwf0 (.nat hwf0)
  let m1 := Expr.pi (mkVec l (lift e1 1 0) (.var 0)) (.pi (mkFin (.var 1)) (lift e1 3 0))
  let m2 := Expr.pi (mkVec l (lift e2 1 0) (.var 0)) (.pi (mkFin (.var 1)) (lift e2 3 0))
  have hmkM : ∀ {e}, HasType env ctx e (.sort l) →
      HasType env (ctx.push .nat)
        (.pi (mkVec l (lift e 1 0) (.var 0)) (.pi (mkFin (.var 1)) (lift e 3 0))) (.sort l) := by
    intro e heT
    have hv0 : HasType env (ctx.push .nat) (.var 0) .nat := .var hwf1 (by rw [ctx_lookup_push_zero]; rfl)
    have heW : HasType env (ctx.push .nat) (lift e 1 0) (.sort l) := by
      simpa [lift] using M.weaken (M.ext1 ctx .nat) hwf1 heT
    have hvec := hasType_mkVec M.envClosed hl heW hv0
    have hwf1v : CtxWF env ((ctx.push .nat).push (mkVec l (lift e 1 0) (.var 0))) := .cons hwf1 hvec
    have hv1 : HasType env ((ctx.push .nat).push (mkVec l (lift e 1 0) (.var 0))) (.var 1) .nat :=
      .var hwf1v (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
    have hfin := hasType_mkFin hv1
    have hwf1f : CtxWF env (((ctx.push .nat).push (mkVec l (lift e 1 0) (.var 0))).push (mkFin (.var 1))) :=
      .cons hwf1v hfin
    have he3 : HasType env (((ctx.push .nat).push (mkVec l (lift e 1 0) (.var 0))).push (mkFin (.var 1)))
        (lift e 3 0) (.sort l) := by
      simpa [lift] using M.weaken (M.ext3 ctx .nat _ _) hwf1f heT
    have hmax : max l (max 0 l) = l := by simp [max]
    simpa [hmax] using HasType.pi hvec (.pi hfin he3)
  have hm1 : HasType env (ctx.push .nat) m1 (.sort l) := hmkM he1
  have hm2 : HasType env (ctx.push .nat) m2 (.sort l) := hmkM he2
  have heqM : DefEq env (ctx.push .nat) (.sort l) m1 m2 := by
    have hv0 : HasType env (ctx.push .nat) (.var 0) .nat := .var hwf1 (by rw [ctx_lookup_push_zero]; rfl)
    have he1W : HasType env (ctx.push .nat) (lift e1 1 0) (.sort l) := by
      simpa [lift] using M.weaken (M.ext1 ctx .nat) hwf1 he1
    have he2W : HasType env (ctx.push .nat) (lift e2 1 0) (.sort l) := by
      simpa [lift] using M.weaken (M.ext1 ctx .nat) hwf1 he2
    have heW : DefEq env (ctx.push .nat) (.sort l) (lift e1 1 0) (lift e2 1 0) := by
      simpa [lift] using M.liftCong (M.ext1 ctx .nat) hwf1 he
    have hvecEq := M.defEq_mkVec hl heW (.refl hv0)
    have hvec1 := hasType_mkVec M.envClosed hl he1W hv0
    have hvec2 := hasType_mkVec M.envClosed hl he2W hv0
    have hwf1v1 : CtxWF env ((ctx.push .nat).push (mkVec l (lift e1 1 0) (.var 0))) := .cons hwf1 hvec1
    have hwf1v2 : CtxWF env ((ctx.push .nat).push (mkVec l (lift e2 1 0) (.var 0))) := .cons hwf1 hvec2
    have hv1_1 : HasType env ((ctx.push .nat).push (mkVec l (lift e1 1 0) (.var 0))) (.var 1) .nat :=
      .var hwf1v1 (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
    have hv1_2 : HasType env ((ctx.push .nat).push (mkVec l (lift e2 1 0) (.var 0))) (.var 1) .nat :=
      .var hwf1v2 (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
    have hfin1 := hasType_mkFin hv1_1
    have hfin2 := hasType_mkFin hv1_2
    have hwf1f1 : CtxWF env (((ctx.push .nat).push (mkVec l (lift e1 1 0) (.var 0))).push (mkFin (.var 1))) :=
      .cons hwf1v1 hfin1
    have hwf1f2 : CtxWF env (((ctx.push .nat).push (mkVec l (lift e2 1 0) (.var 0))).push (mkFin (.var 1))) :=
      .cons hwf1v2 hfin2
    have he2_3_1 : HasType env (((ctx.push .nat).push (mkVec l (lift e1 1 0) (.var 0))).push (mkFin (.var 1)))
        (lift e2 3 0) (.sort l) := by
      simpa [lift] using M.weaken (M.ext3 ctx .nat _ _) hwf1f1 he2
    have he2_3_2 : HasType env (((ctx.push .nat).push (mkVec l (lift e2 1 0) (.var 0))).push (mkFin (.var 1)))
        (lift e2 3 0) (.sort l) := by
      simpa [lift] using M.weaken (M.ext3 ctx .nat _ _) hwf1f2 he2
    have hpiInner : DefEq env ((ctx.push .nat).push (mkVec l (lift e1 1 0) (.var 0))) (.sort (max 0 l))
        (.pi (mkFin (.var 1)) (lift e1 3 0)) (.pi (mkFin (.var 1)) (lift e2 3 0)) :=
      .congPi (.refl hfin1) (by simpa [lift] using M.liftCong (M.ext3 ctx .nat _ _) hwf1f1 he) he2_3_1
    have hmax : max l (max 0 l) = l := by simp [max]
    simpa [m1, m2, hmax] using DefEq.congPi hvecEq hpiInner (by simpa [max] using HasType.pi hfin2 he2_3_2)
  have hsubM : ∀ (e n : Expr),
      subst (.pi (mkVec l (lift e 1 0) (.var 0)) (.pi (mkFin (.var 1)) (lift e 3 0))) n =
      .pi (mkVec l e n) (.pi (mkFin (lift n 1 0)) (lift e 2 0)) := by
    intro e n
    simp only [subst, substAt, substAt_mkVec, substAt_mkFin,
      show substAt (lift e 1 0) n 0 = e from substLift1_uncond e n,
      show substAt (lift e 3 0) n 2 = lift e 2 0 from
        substAt_lift_same e n 3 2 0 (by omega) (by omega),
      beq_self_eq_true, ↓reduceIte, lift_zero]
  have hsubM0 : ∀ (e : Expr),
      subst (.pi (mkVec l (lift e 1 0) (.var 0)) (.pi (mkFin (.var 1)) (lift e 3 0))) .zero =
      .pi (mkVec l e .zero) (.pi (mkFin .zero) (lift e 2 0)) := by
    intro e; simpa [lift_zero, lift] using hsubM e .zero
  -- Base congruence
  let base1 := Expr.lam (mkVec l e1 .zero) (.lam (mkFin .zero) (.elimEmpty (lift e1 3 0) (.var 0)))
  let base2 := Expr.lam (mkVec l e2 .zero) (.lam (mkFin .zero) (.elimEmpty (lift e2 3 0) (.var 0)))
  have hbaseEq : DefEq env ctx (subst m1 .zero) base1 base2 := by
    rw [show subst m1 .zero = .pi (mkVec l e1 .zero) (.pi (mkFin .zero) (lift e1 2 0)) from hsubM0 e1]
    have hvec1 := hasType_mkVec M.envClosed hl he1 (.zero hwf0)
    have hvec2 := hasType_mkVec M.envClosed hl he2 (.zero hwf0)
    have hwfV1 : CtxWF env (ctx.push (mkVec l e1 .zero)) := .cons hwf0 hvec1
    have hwfV2 : CtxWF env (ctx.push (mkVec l e2 .zero)) := .cons hwf0 hvec2
    have hfin1 := hasType_mkFin (.zero hwfV1)
    have hfin2 := hasType_mkFin (.zero hwfV2)
    have hwfF1 : CtxWF env ((ctx.push (mkVec l e1 .zero)).push (mkFin .zero)) := .cons hwfV1 hfin1
    have hwfF2 : CtxWF env ((ctx.push (mkVec l e2 .zero)).push (mkFin .zero)) := .cons hwfV2 hfin2
    have hmkV0 : ∀ {c : Ctx}, CtxWF env (c.push (mkFin .zero)) →
        HasType env (c.push (mkFin .zero)) (.var 0) (.empty 0) := by
      intro c hwfC
      have hv : HasType env (c.push (mkFin .zero)) (.var 0) (mkFin .zero) := by
        apply HasType.var hwfC; rw [ctx_lookup_push_zero, lift_mkFin]; rfl
      have hwfCn : CtxWF env ((c.push (mkFin .zero)).push .nat) := .cons hwfC (.nat hwfC)
      have hmF : HasType env ((c.push (mkFin .zero)).push .nat) (.sort 0) (.sort (0 + 1)) := .sort hwfCn (by decide)
      have hwfCns : CtxWF env (((c.push (mkFin .zero)).push .nat).push (.sort 0)) := .cons hwfCn hmF
      have hv0F : HasType env (((c.push (mkFin .zero)).push .nat).push (.sort 0)) (.var 0) (.sort 0) :=
        .var hwfCns (by rw [ctx_lookup_push_zero]; rfl)
      have hstF : HasType env (((c.push (mkFin .zero)).push .nat).push (.sort 0))
          (.sum (.unit 0) (.var 0)) (subst (lift (.sort 0) 2 1) (.succ (.var 1))) := by
        have hmax : max (0 : Level) 0 = 0 := rfl
        simpa [subst, substAt, lift, hmax] using HasType.sum (.unit hwfCns (l := 0)) hv0F
      exact .conv hv (.ofSort (by simpa [mkFin, subst, substAt] using DefEq.iotaNatZero hmF (.empty hwfC) hstF))
    have hv0_1 := hmkV0 hwfF1
    have hv0_2 := hmkV0 hwfF2
    have hwfE1 : CtxWF env (((ctx.push (mkVec l e1 .zero)).push (mkFin .zero)).push (.empty 0)) := .cons hwfF1 (.empty hwfF1)
    have hwfE2 : CtxWF env (((ctx.push (mkVec l e2 .zero)).push (mkFin .zero)).push (.empty 0)) := .cons hwfF2 (.empty hwfF2)
    have he1_3 : HasType env (((ctx.push (mkVec l e1 .zero)).push (mkFin .zero)).push (.empty 0)) (lift e1 3 0) (.sort l) := by
      simpa [lift] using M.weaken (M.ext3 ctx _ _ _) hwfE1 he1
    have he2_3 : HasType env (((ctx.push (mkVec l e2 .zero)).push (mkFin .zero)).push (.empty 0)) (lift e2 3 0) (.sort l) := by
      simpa [lift] using M.weaken (M.ext3 ctx _ _ _) hwfE2 he2
    have hsub3 : ∀ e, subst (lift e 3 0) (.var 0) = lift e 2 0 := fun e =>
      substAt_lift_same e (.var 0) 3 0 0 (by omega) (by omega)
    have hElimEq : DefEq env ((ctx.push (mkVec l e1 .zero)).push (mkFin .zero)) (lift e1 2 0)
        (.elimEmpty (lift e1 3 0) (.var 0)) (.elimEmpty (lift e2 3 0) (.var 0)) := by
      have he3Eq : DefEq env (((ctx.push (mkVec l e1 .zero)).push (mkFin .zero)).push (.empty 0))
          (.sort l) (lift e1 3 0) (lift e2 3 0) := by
        simpa [lift] using M.liftCong (M.ext3 ctx _ _ _) hwfE1 he
      have hconv : DefEqTy env ((ctx.push (mkVec l e1 .zero)).push (mkFin .zero))
          (subst (lift e2 3 0) (.var 0)) (subst (lift e1 3 0) (.var 0)) := by
        rw [hsub3, hsub3]
        exact .ofSort (.symm (by simpa [lift] using M.liftCong (M.ext2 ctx _ _) hwfF1 he))
      have h := DefEq.congElimEmpty (.refl hv0_1) he3Eq hconv
      rwa [hsub3] at h
    have hElim2_1 : HasType env ((ctx.push (mkVec l e1 .zero)).push (mkFin .zero))
        (.elimEmpty (lift e2 3 0) (.var 0)) (lift e1 2 0) :=
      (defEq_reg M.envClosed hElimEq).2
    have hElim2_2 : HasType env ((ctx.push (mkVec l e2 .zero)).push (mkFin .zero))
        (.elimEmpty (lift e2 3 0) (.var 0)) (lift e1 2 0) := by
      have h := HasType.elimEmpty hv0_2 he2_3
      rw [hsub3] at h
      exact .conv h (.ofSort (.symm (by simpa [lift] using M.liftCong (M.ext2 ctx _ _) hwfF2 he)))
    have hInnerEq : DefEq env (ctx.push (mkVec l e1 .zero)) (.pi (mkFin .zero) (lift e1 2 0))
        (.lam (mkFin .zero) (.elimEmpty (lift e1 3 0) (.var 0)))
        (.lam (mkFin .zero) (.elimEmpty (lift e2 3 0) (.var 0))) :=
      M.defEq_congLam (.refl hfin1) hElimEq hElim2_1
    exact M.defEq_congLam (M.defEq_mkVec hl he (.refl (.zero hwf0))) hInnerEq (.lam hfin2 hElim2_2)
  -- Step congruence
  let step1 := Expr.lam (mkVec l (lift e1 2 0) (.succ (.var 1)))
    (.lam (mkFin (.succ (.var 2)))
      (.case (lift e1 5 0) (.fst (.var 2)) (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0)))
  let step2 := Expr.lam (mkVec l (lift e2 2 0) (.succ (.var 1)))
    (.lam (mkFin (.succ (.var 2)))
      (.case (lift e2 5 0) (.fst (.var 2)) (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0)))
  have hsubStep : ∀ e,
      subst (lift (.pi (mkVec l (lift e 1 0) (.var 0)) (.pi (mkFin (.var 1)) (lift e 3 0))) 2 1) (.succ (.var 1)) =
      .pi (mkVec l (lift e 2 0) (.succ (.var 1))) (.pi (mkFin (.succ (.var 2))) (lift e 4 0)) := by
    intro e
    have h1 : lift (lift e 1 0) 2 1 = lift e 3 0 := lift_lift e 1 2 0 1 (by omega) (by omega)
    have h1s : substAt (lift e 3 0) (.succ (.var 1)) 0 = lift e 2 0 := substAt_lift_same e _ 3 0 0 (by omega) (by omega)
    have h3 : lift (lift e 3 0) 2 3 = lift e 5 0 := lift_lift e 3 2 0 3 (by omega) (by omega)
    have h3s : substAt (lift e 5 0) (.succ (.var 1)) 2 = lift e 4 0 := substAt_lift_same e _ 5 2 0 (by omega) (by omega)
    have h2ne : (2 == 0) = false := rfl
    simp only [lift, h2ne, Bool.false_eq_true, ↓reduceIte, lift_mkVec, lift_mkFin,
      show (1 : Nat) + 1 + 1 = 3 by omega, h1, h3]
    simp only [subst, substAt, substAt_mkVec, substAt_mkFin, h1s, h3s]
    rfl
  -- Extract step1 and step2 typing directly from `hasType_mkNth` subderivations via `hasType_inv`!
  have hNth1 := hasType_mkNth M.envClosed hl he1 hn1 hc1 hi1
  have hNth2 := hasType_mkNth M.envClosed hl he2 hn2
    (.conv hc2 (.ofSort (M.defEq_mkVec hl he hn))) (.conv hi2 (.ofSort (M.defEq_mkFin hn)))
  obtain ⟨_, _, hApp11, _, _⟩ := hasType_inv hNth1
  obtain ⟨_, _, hElim1, _, _⟩ := hasType_inv hApp11
  obtain ⟨_, hm1', hb1', hst1', _, _⟩ := hasType_inv hElim1
  obtain ⟨_, _, hApp21, _, _⟩ := hasType_inv hNth2
  obtain ⟨_, _, hElim2, _, _⟩ := hasType_inv hApp21
  obtain ⟨_, hm2', hb2', hst2', _, _⟩ := hasType_inv hElim2
  have hstepEq : DefEq env ((ctx.push .nat).push m1) (subst (lift m1 2 1) (.succ (.var 1))) step1 step2 := by
    rw [show subst (lift m1 2 1) (.succ (.var 1)) =
        .pi (mkVec l (lift e1 2 0) (.succ (.var 1))) (.pi (mkFin (.succ (.var 2))) (lift e1 4 0)) from hsubStep e1]
    have hwf2_1 : CtxWF env ((ctx.push .nat).push m1) := .cons hwf1 hm1
    have hwf2_2 : CtxWF env ((ctx.push .nat).push m2) := .cons hwf1 hm2
    have hst1Ty : HasType env ((ctx.push .nat).push m1) step1
        (.pi (mkVec l (lift e1 2 0) (.succ (.var 1))) (.pi (mkFin (.succ (.var 2))) (lift e1 4 0))) := by
      rwa [hsubStep e1] at hst1'
    have hst2Ty_in_2 : HasType env ((ctx.push .nat).push m2) step2
        (.pi (mkVec l (lift e2 2 0) (.succ (.var 1))) (.pi (mkFin (.succ (.var 2))) (lift e2 4 0))) := by
      rwa [hsubStep e2] at hst2'
    have hst2Ty : HasType env ((ctx.push .nat).push m1) step2
        (.pi (mkVec l (lift e2 2 0) (.succ (.var 1))) (.pi (mkFin (.succ (.var 2))) (lift e2 4 0))) :=
      M.ctxConvHasType (.push (.refl (ctx.push .nat)) hm1 heqM) hst2Ty_in_2
    obtain ⟨_, _, hvecS1, hlam1, _⟩ := hasType_inv hst1Ty
    obtain ⟨_, _, hfinS1, hcase1, _⟩ := hasType_inv hlam1
    obtain ⟨_, _, hvecS2, hlam2, _⟩ := hasType_inv hst2Ty
    obtain ⟨_, _, hfinS2, hcase2, _⟩ := hasType_inv hlam2
    have hwf3_1 : CtxWF env (((ctx.push .nat).push m1).push (mkVec l (lift e1 2 0) (.succ (.var 1)))) :=
      .cons hwf2_1 hvecS1
    have hwf3_2 : CtxWF env (((ctx.push .nat).push m1).push (mkVec l (lift e2 2 0) (.succ (.var 1)))) :=
      .cons hwf2_1 hvecS2
    have hwf4_1 : CtxWF env ((((ctx.push .nat).push m1).push (mkVec l (lift e1 2 0) (.succ (.var 1)))).push (mkFin (.succ (.var 2)))) :=
      .cons hwf3_1 hfinS1
    have hwf4_2 : CtxWF env ((((ctx.push .nat).push m1).push (mkVec l (lift e2 2 0) (.succ (.var 1)))).push (mkFin (.succ (.var 2)))) :=
      .cons hwf3_2 hfinS2
    have he4Eq_1 : DefEq env ((((ctx.push .nat).push m1).push (mkVec l (lift e1 2 0) (.succ (.var 1)))).push (mkFin (.succ (.var 2))))
        (.sort l) (lift e1 4 0) (lift e2 4 0) := by
      simpa [lift] using M.liftCong (.push _ (.push _ (.push _ (.push _ .zero)))) hwf4_1 he
    have he4Eq_2 : DefEq env ((((ctx.push .nat).push m1).push (mkVec l (lift e2 2 0) (.succ (.var 1)))).push (mkFin (.succ (.var 2))))
        (.sort l) (lift e1 4 0) (lift e2 4 0) := by
      simpa [lift] using M.liftCong (.push _ (.push _ (.push _ (.push _ .zero)))) hwf4_2 he
    have hvecSEq : DefEq env ((ctx.push .nat).push m1) (.sort l)
        (mkVec l (lift e1 2 0) (.succ (.var 1))) (mkVec l (lift e2 2 0) (.succ (.var 1))) := by
      have hv1_2 : HasType env ((ctx.push .nat).push m1) (.var 1) .nat :=
        .var hwf2_1 (by rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl)
      exact M.defEq_mkVec hl (by simpa [lift] using M.liftCong (M.ext2 ctx .nat m1) hwf2_1 he) (.refl (.succ hv1_2))
    have hcase2_in_2 : HasType env
        ((((ctx.push .nat).push m1).push (mkVec l (lift e2 2 0) (.succ (.var 1)))).push (mkFin (.succ (.var 2))))
        (.case (lift e2 5 0) (.fst (.var 2)) (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0))
        (lift e1 4 0) := by
      obtain ⟨lTy, rTy, lm, hs2, hm2c, hcl2, hcr2, _⟩ := hasType_inv hcase2
      have hsub5 : subst (lift e2 5 0) (.var 0) = lift e2 4 0 := substAt_lift_same e2 (.var 0) 5 0 0 (by omega) (by omega)
      have h : HasType env
          ((((ctx.push .nat).push m1).push (mkVec l (lift e2 2 0) (.succ (.var 1)))).push (mkFin (.succ (.var 2))))
          (.case (lift e2 5 0) (.fst (.var 2)) (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0))
          (lift e2 4 0) := by rw [← hsub5]; exact .case hs2 hm2c hcl2 hcr2
      exact .conv h (.ofSort (.symm he4Eq_2))
    have hcase2_in_1 : HasType env
        ((((ctx.push .nat).push m1).push (mkVec l (lift e1 2 0) (.succ (.var 1)))).push (mkFin (.succ (.var 2))))
        (.case (lift e2 5 0) (.fst (.var 2)) (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0))
        (lift e1 4 0) :=
      M.ctxConvHasType (.pushSame _ (.push (.refl _) (defEq_reg M.envClosed hvecSEq).1 hvecSEq)) hcase2_in_2
    have hcaseEq : DefEq env
        ((((ctx.push .nat).push m1).push (mkVec l (lift e1 2 0) (.succ (.var 1)))).push (mkFin (.succ (.var 2))))
        (lift e1 4 0)
        (.case (lift e1 5 0) (.fst (.var 2)) (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0))
        (.case (lift e2 5 0) (.fst (.var 2)) (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0)) := by
      obtain ⟨lTy, rTy, lm, hs1, hm1c, hcl1, hcr1, _⟩ := hasType_inv hcase1
      have hwf4s : CtxWF env _ := hasType_ctxWF hm1c
      have hsub5 : subst (lift e1 5 0) (.var 0) = lift e1 4 0 := substAt_lift_same e1 (.var 0) 5 0 0 (by omega) (by omega)
      have ⟨_, hsumT⟩ := isType_small_of_ne M.envClosed (M.validity hs1) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
      obtain ⟨_, _, hlT, hrT, _⟩ := hasType_inv hsumT
      have he5Eq : DefEq env
          (((((ctx.push .nat).push m1).push (mkVec l (lift e1 2 0) (.succ (.var 1)))).push (mkFin (.succ (.var 2)))).push (.sum lTy rTy))
          (.sort l) (lift e1 5 0) (lift e2 5 0) := by
        simpa [lift] using M.liftCong (M.ext5 ctx _ _ _ _ _) hwf4s he
      have h := DefEq.congCase hlT hrT (.refl hs1) he5Eq (.refl hcl1) (.refl hcr1)
        (by rwa [hsub5])
      rwa [hsub5] at h
    have hInnerEq : DefEq env (((ctx.push .nat).push m1).push (mkVec l (lift e1 2 0) (.succ (.var 1))))
        (.pi (mkFin (.succ (.var 2))) (lift e1 4 0))
        (.lam (mkFin (.succ (.var 2))) (.case (lift e1 5 0) (.fst (.var 2)) (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0)))
        (.lam (mkFin (.succ (.var 2))) (.case (lift e2 5 0) (.fst (.var 2)) (.app (.app (.var 3) (.snd (.var 2))) (.var 0)) (.var 0))) :=
      M.defEq_congLam (.refl hfinS1) hcaseEq hcase2_in_1
    exact M.defEq_congLam hvecSEq hInnerEq (.lam hfinS2 hcase2_in_2)
  have hElim2_ty : HasType env ctx (.elimNat m2 base2 step2 n2) (subst m1 n1) := by
    have hconv : DefEqTy env ctx (subst m2 n2) (subst m1 n1) :=
      .symm (substCongTy M.envClosed (.ofSort heqM) hn)
    exact .conv (.elimNat hm2' hb2' hst2' hn2) hconv
  have hElimEq : DefEq env ctx (subst m1 n1)
      (.elimNat m1 base1 step1 n1) (.elimNat m2 base2 step2 n2) :=
    .congElimNat hn heqM hbaseEq hstepEq hElim2_ty
  rw [hsubM e1 n1] at hElimEq
  have hApp1 : DefEq env ctx (.pi (mkFin n1) (lift e1 1 0))
      (.app (.elimNat m1 base1 step1 n1) c1) (.app (.elimNat m2 base2 step2 n2) c2) := by
    have hsub1 : ∀ c, subst (.pi (mkFin (lift n1 1 0)) (lift e1 2 0)) c = .pi (mkFin n1) (lift e1 1 0) := by
      intro c
      simp only [subst, substAt, substAt_mkFin,
        show substAt (lift n1 1 0) c 0 = n1 from substLift1_uncond n1 c,
        show substAt (lift e1 2 0) c 1 = lift e1 1 0 from substAt_lift_same e1 c 2 1 0 (by omega) (by omega)]
    have hpiTy : IsType env ctx (.pi (mkFin n1) (lift e1 1 0)) := by
      have hfin := hasType_mkFin hn1
      have he1_1 : HasType env (ctx.push (mkFin n1)) (lift e1 1 0) (.sort l) := by
        simpa [lift] using M.weaken (M.ext1 ctx (mkFin n1)) (.cons hwf0 hfin) he1
      exact (HasType.pi hfin he1_1).isType
    have h := DefEq.congApp hElimEq hc (by rw [hsub1 c2, hsub1 c1]; exact hpiTy)
    rwa [hsub1 c1] at h
  have hApp2 : DefEq env ctx e1
      (.app (.app (.elimNat m1 base1 step1 n1) c1) i1)
      (.app (.app (.elimNat m2 base2 step2 n2) c2) i2) := by
    have h := DefEq.congApp hApp1 hi (by rw [substLift1_uncond, substLift1_uncond]; exact he1.isType)
    rwa [substLift1_uncond] at h
  exact hApp2

private theorem substAt_lift1 (e v : Expr) : substAt (lift e 1 0) v 0 = e :=
  substLift1_uncond e v

/-- Single-step typed reduction soundness (`Step` → typed `DefEq`).
    Subject reduction (`subjectReduction_step`) follows immediately via `defEq_reg`. -/
theorem step_to_defEq {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {e e' ty : Expr}
    (h : HasType env ctx e ty) (hs : Step env e e') : DefEq env ctx ty e e' := by
  induction hs generalizing ty with
  | @delta id body hBody =>
    obtain ⟨hwf, d, hGet, hConv⟩ := hasType_inv h
    simp only [Env.body, hGet] at hBody
    have hWT := (M.envWellTyped id d hGet).2 body hBody
    have hD := DefEq.delta hwf hGet hBody hWT
    exact match hConv with
      | Or.inl rfl => hD
      | Or.inr hc => .conv hD hc
  | @betaApp dom body arg =>
    obtain ⟨dom0, cod0, hLam, hArg, hConv⟩ := hasType_inv h
    obtain ⟨l1, cod, hdom, hBody, hPiEq⟩ := hasType_inv hLam
    have ⟨⟨_, eqDom⟩, eqCod⟩ := M.piInj (hPiEq.toDefEqTy (M.validity (.lam hdom hBody)))
    have hArg' : HasType env ctx arg dom := .conv hArg (.symm (.ofSort eqDom))
    have hB := DefEq.betaApp hdom hBody hArg'
    have hTyConv : DefEqTy env ctx (subst cod arg) ty :=
      .trans (subst_defEqTy M.envClosed eqCod hArg')
        (hConv.toDefEqTy (subst_defEqTy M.envClosed eqCod.isType_right hArg'))
    exact .conv hB hTyConv
  | @betaFst aT bT a b =>
    obtain ⟨aT0, bT0, hPair, hConv⟩ := hasType_inv h
    obtain ⟨_, _, haT, hbT, ha, hb, hSigEq⟩ := hasType_inv hPair
    have ⟨⟨_, eqA⟩, _⟩ := M.sigmaInj (hSigEq.toDefEqTy (HasType.sigma haT hbT).isType)
    have hB := DefEq.betaFst haT hbT ha hb
    have hA : DefEqTy env ctx aT aT0 := .ofSort eqA
    exact .conv hB (.trans hA (hConv.toDefEqTy hA.isType_right))
  | @betaSnd aT bT a b =>
    obtain ⟨aT0, bT0, hPair, hConv⟩ := hasType_inv h
    obtain ⟨_, _, haT, hbT, ha, hb, hSigEq⟩ := hasType_inv hPair
    have ⟨⟨_, eqA⟩, ⟨_, eqB⟩⟩ := M.sigmaInj (hSigEq.toDefEqTy (HasType.sigma haT hbT).isType)
    have hB := DefEq.betaSnd haT hbT ha hb
    have h1 : DefEqTy env ctx (subst bT a) (subst bT0 a) := .ofSort (subst_defEq M.envClosed eqB ha)
    have hb0 : HasType env (ctx.push aT0) bT0 (.sort _) :=
      M.ctxConvHasType (.push (.refl ctx) (defEq_reg M.envClosed eqA).2 (.symm eqA)) (defEq_reg M.envClosed eqB).2
    have hbf : DefEq env ctx aT0 (.fst (.pair aT bT a b)) a :=
      .conv (.betaFst haT hbT ha hb) (.ofSort eqA)
    have h2 : DefEqTy env ctx (subst bT0 a) (subst bT0 (.fst (.pair aT bT a b))) :=
      .ofSort (substValCong_sort M.envClosed (.conv ha (.ofSort eqA)) (.fst hPair) (.symm hbf) hb0)
    have h12 := DefEqTy.trans h1 h2
    exact .conv hB (.trans h12 (hConv.toDefEqTy h12.isType_right))
  | iotaNatZero =>
    obtain ⟨_, hm, hb, hst, _, hConv⟩ := hasType_inv h
    have hI := DefEq.iotaNatZero hm hb hst
    exact match hConv with | Or.inl rfl => hI | Or.inr hc => .conv hI hc
  | iotaNatLitZero =>
    obtain ⟨_, hm, hb, hst, _, hConv⟩ := hasType_inv h
    have hI := DefEq.iotaNatLitZero hm hb hst
    exact match hConv with | Or.inl rfl => hI | Or.inr hc => .conv hI hc
  | @iotaNatLitSucc m b st n hn =>
    obtain ⟨_, hm, hb, hst, _, hConv⟩ := hasType_inv h
    have hI := DefEq.iotaNatLitSucc hn hm hb hst
    exact match hConv with | Or.inl rfl => hI | Or.inr hc => .conv hI hc
  | @iotaNatSucc m b st k =>
    obtain ⟨_, hm, hb, hst, hsk, hConv⟩ := hasType_inv h
    obtain ⟨hk, _⟩ := hasType_inv hsk
    have hI := DefEq.iotaNatSucc hm hb hst hk
    exact match hConv with | Or.inl rfl => hI | Or.inr hc => .conv hI hc
  | @iotaCaseInl m cl cr aT bT a =>
    obtain ⟨lTy, rTy, lm, hsInl, hm, hcl, hcr, hConv⟩ := hasType_inv h
    obtain ⟨_, _, haT, hbT, ha, hSumEq⟩ := hasType_inv hsInl
    have ⟨⟨_, eqL⟩, _⟩ := M.sumInj (hSumEq.toDefEqTy (HasType.sum haT hbT).isType)
    have ha' : HasType env ctx a lTy := .conv ha (.ofSort eqL)
    obtain ⟨_, hSumWT⟩ := isType_small_of_ne M.envClosed (M.validity hsInl) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
    obtain ⟨_, _, hlTyWT, hrTyWT, _⟩ := hasType_inv hSumWT
    have hInlEq : DefEq env ctx (.sum lTy rTy) (.inl aT bT a) (.inl lTy rTy a) :=
      .congInl (.refl ha') hsInl (.inl hlTyWT hrTyWT ha')
    have htyEq : DefEqTy env ctx (subst m (.inl lTy rTy a)) (subst m (.inl aT bT a)) :=
      .ofSort (substValCong_sort M.envClosed (.inl hlTyWT hrTyWT ha') hsInl (.symm hInlEq) hm)
    have hCaseEq : DefEq env ctx (subst m (.inl aT bT a))
        (.case m cl cr (.inl aT bT a)) (.case m cl cr (.inl lTy rTy a)) :=
      .congCase hlTyWT hrTyWT hInlEq (.refl hm) (.refl hcl) (.refl hcr)
        (.conv (.case (.inl hlTyWT hrTyWT ha') hm hcl hcr) htyEq)
    have hIota : DefEq env ctx (subst m (.inl aT bT a))
        (.case m cl cr (.inl lTy rTy a)) (subst cl a) :=
      .conv (.iotaCaseInl hlTyWT hrTyWT ha' hm hcl hcr) htyEq
    have hRes := DefEq.trans hCaseEq hIota
    exact match hConv with | Or.inl rfl => hRes | Or.inr hc => .conv hRes hc
  | @iotaCaseInr m cl cr aT bT b =>
    obtain ⟨lTy, rTy, lm, hsInr, hm, hcl, hcr, hConv⟩ := hasType_inv h
    obtain ⟨_, _, haT, hbT, hb, hSumEq⟩ := hasType_inv hsInr
    have ⟨_, ⟨_, eqR⟩⟩ := M.sumInj (hSumEq.toDefEqTy (HasType.sum haT hbT).isType)
    have hb' : HasType env ctx b rTy := .conv hb (.ofSort eqR)
    obtain ⟨_, hSumWT⟩ := isType_small_of_ne M.envClosed (M.validity hsInr) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
    obtain ⟨_, _, hlTyWT, hrTyWT, _⟩ := hasType_inv hSumWT
    have hInrEq : DefEq env ctx (.sum lTy rTy) (.inr aT bT b) (.inr lTy rTy b) :=
      .congInr (.refl hb') hsInr (.inr hlTyWT hrTyWT hb')
    have htyEq : DefEqTy env ctx (subst m (.inr lTy rTy b)) (subst m (.inr aT bT b)) :=
      .ofSort (substValCong_sort M.envClosed (.inr hlTyWT hrTyWT hb') hsInr (.symm hInrEq) hm)
    have hCaseEq : DefEq env ctx (subst m (.inr aT bT b))
        (.case m cl cr (.inr aT bT b)) (.case m cl cr (.inr lTy rTy b)) :=
      .congCase hlTyWT hrTyWT hInrEq (.refl hm) (.refl hcl) (.refl hcr)
        (.conv (.case (.inr hlTyWT hrTyWT hb') hm hcl hcr) htyEq)
    have hIota : DefEq env ctx (subst m (.inr aT bT b))
        (.case m cl cr (.inr lTy rTy b)) (subst cr b) :=
      .conv (.iotaCaseInr hlTyWT hrTyWT hb' hm hcl hcr) htyEq
    have hRes := DefEq.trans hCaseEq hIota
    exact match hConv with | Or.inl rfl => hRes | Or.inr hc => .conv hRes hc
  | @iotaJ m b aT a =>
    obtain ⟨aTy, lhs, rhs, lm, hRefl, hm, hb, hConv⟩ := hasType_inv h
    obtain ⟨_, haT, ha, hIdEq⟩ := hasType_inv hRefl
    have ⟨_, eqT, eqL, eqR⟩ := M.idInj (hIdEq.toDefEqTy (HasType.id haT ha ha).isType)
    have eqL_ty : DefEq env ctx aTy a lhs := .conv eqL (.ofSort eqT)
    have eqR_ty : DefEq env ctx aTy a rhs := .conv eqR (.ofSort eqT)
    have eqLR : DefEq env ctx aTy lhs rhs := .trans (.symm eqL_ty) eqR_ty
    obtain ⟨_, hIdWT⟩ := isType_small_of_ne M.envClosed (M.validity hRefl) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
    obtain ⟨_, haTyWT, hlhsWT, hrhsWT, _⟩ := hasType_inv hIdWT
    have hReflLhs : HasType env ctx (.refl aTy lhs) (.id aTy lhs rhs) :=
      .conv (.refl haTyWT hlhsWT) (.ofSort (.congId (.refl haTyWT) (.refl hlhsWT) eqLR))
    have hReflEq : DefEq env ctx (.id aTy lhs rhs) (.refl aT a) (.refl aTy lhs) :=
      .congRefl eqL_ty hRefl hReflLhs
    have htyEq : DefEqTy env ctx (subst2 m lhs (.refl aTy lhs)) (subst2 m rhs (.refl aT a)) := by
      have hsubId : subst (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) lhs = .id aTy lhs lhs := by
        simp only [subst, substAt,
          show substAt (lift aTy 1 0) lhs 0 = aTy from substLift1_uncond aTy lhs,
          show substAt (lift lhs 1 0) lhs 0 = lhs from substLift1_uncond lhs lhs,
          beq_self_eq_true, ↓reduceIte, lift_zero]
      have hReflEqL : DefEq env ctx (subst (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) lhs)
          (.refl aTy lhs) (.refl aT a) := by
        rw [hsubId]
        exact .conv (.symm hReflEq) (.ofSort (.congId (.refl haTyWT) (.refl hlhsWT) (.symm eqLR)))
      exact subst2ValCongTy M.envClosed hm.isType eqLR hReflEqL
    have hJEq : DefEq env ctx (subst2 m rhs (.refl aT a))
        (.j m b (.refl aT a)) (.j m b (.refl aTy lhs)) :=
      .congJ haTyWT hlhsWT hReflEq (.refl hm) (.refl hb)
        (.conv (.j (.refl haTyWT hlhsWT) hm hb) htyEq)
    have hIota : DefEq env ctx (subst2 m rhs (.refl aT a))
        (.j m b (.refl aTy lhs)) b :=
      .conv (.iotaJ haTyWT hlhsWT hm hb) htyEq
    have hRes := DefEq.trans hJEq hIota
    exact match hConv with | Or.inl rfl => hRes | Or.inr hc => .conv hRes hc
  | @iotaSquash m c aT a =>
    obtain ⟨srcTy, _, hMk, hm, hc, hConv⟩ := hasType_inv h
    obtain ⟨_, haT, ha, hSqEq⟩ := hasType_inv hMk
    have ⟨_, eqSrc⟩ := M.squashInj (hSqEq.toDefEqTy (HasType.squash haT).isType)
    have ha' : HasType env ctx a srcTy := .conv ha (.ofSort eqSrc)
    have hsub := M.substHasType hc ha'
    have htyEq : subst (.squash (subst (lift m 1 1) (.mkSquash (lift srcTy 1 0) (.var 0)))) a =
        .squash (subst m (.mkSquash srcTy a)) := by
      simp only [subst, substAt]
      congr 1
      rw [substAt_substAt (lift m 1 1) (.mkSquash (lift srcTy 1 0) (.var 0)) a 0 0 (Nat.le_refl 0),
          substAt_lift_same m a 1 1 1 (by omega) (by omega)]
      simp only [Nat.sub_self, lift_zero, substAt, beq_self_eq_true, ↓reduceIte, substAt_lift1]
    rw [htyEq] at hsub
    obtain ⟨_, hSqWT⟩ := isType_small_of_ne M.envClosed (M.validity hMk) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
    obtain ⟨_, hsrcWT, _⟩ := hasType_inv hSqWT
    have hMkEq : DefEq env ctx (.squash srcTy) (.mkSquash srcTy a) (.mkSquash aT a) :=
      .squashIrr (.mkSquash hsrcWT ha') hMk
    have hSub' : HasType env ctx (subst c a) (.squash (subst m (.mkSquash aT a))) :=
      .conv hsub (.ofSort (.congSquash (substValCong_sort M.envClosed (.mkSquash hsrcWT ha') hMk hMkEq hm)))
    have hIrr : DefEq env ctx (.squash (subst m (.mkSquash aT a)))
        (.elimSquash m c (.mkSquash aT a)) (subst c a) :=
      .squashIrr (.elimSquash hMk hm hc) hSub'
    exact match hConv with | Or.inl rfl => hIrr | Or.inr hc => .conv hIrr hc
  | @iotaUnsquashEmpty aT a =>
    obtain ⟨l, hMk, hConv⟩ := hasType_inv h
    obtain ⟨_, haT, ha, hSqEq⟩ := hasType_inv hMk
    have ⟨_, eqSrc⟩ := M.squashInj (hSqEq.toDefEqTy (HasType.squash haT).isType)
    have ha' : HasType env ctx a (.empty l) := .conv ha (.ofSort eqSrc)
    have hU : DefEq env ctx (.empty l) (.unsquashEmpty (.mkSquash aT a)) a :=
      .trans (.congUnsquashEmpty hMk (.mkSquash (.empty (hasType_ctxWF ha')) ha')) (.iotaUnsquashEmpty ha')
    exact match hConv with | Or.inl rfl => hU | Or.inr hc => .conv hU hc
  | @iotaW m st shape pos a f =>
    obtain ⟨shape0, pos0, lm, hSup, hm, hst, hConv⟩ := hasType_inv h
    obtain ⟨_, _, hshape, hpos, ha, hf, hwEq⟩ := hasType_inv hSup
    have hwDef : DefEqTy env ctx (.w shape pos) (.w shape0 pos0) :=
      hwEq.toDefEqTy (HasType.w hshape hpos).isType
    have ⟨⟨_, eqShape⟩, ⟨l2p, eqPos⟩⟩ := M.wInj hwDef
    have eqDom : DefEq env ctx (.sort l2p) (subst pos a) (subst pos0 a) :=
      subst_defEq M.envClosed eqPos ha
    obtain ⟨_, hw0WT⟩ := isType_small_of_ne M.envClosed (M.validity hSup) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
    obtain ⟨_, _, hshape0, hpos0, _⟩ := hasType_inv hw0WT
    have ha0 : HasType env ctx a shape0 := .conv ha (.ofSort eqShape)
    have hdomWT : HasType env ctx (subst pos a) (.sort l2p) := (defEq_reg M.envClosed eqDom).1
    have hdom0WT : HasType env ctx (subst pos0 a) (.sort l2p) := (defEq_reg M.envClosed eqDom).2
    have hwf0 := hasType_ctxWF hshape
    have hpiWConv : DefEqTy env ctx (.pi (subst pos a) (lift (.w shape pos) 1 0))
        (.pi (subst pos0 a) (lift (.w shape0 pos0) 1 0)) := by
      have hwfD1 : CtxWF env (ctx.push (subst pos a)) := .cons hwf0 (defEq_reg M.envClosed eqDom).1
      have hwfD2 : CtxWF env (ctx.push (subst pos0 a)) := .cons hwf0 hdom0WT
      exact .topPi eqDom
        (M.liftCongTy (M.ext1 ctx (subst pos a)) hwfD1 hwDef)
        (M.liftCongTy (M.ext1 ctx (subst pos0 a)) hwfD2 hwDef.isType_right)
    have hf0' : HasType env ctx f (.pi (subst pos0 a) (lift (.w shape0 pos0) 1 0)) :=
      .conv hf hpiWConv
    have hSupEq : DefEq env ctx (.w shape0 pos0) (.sup shape pos a f) (.sup shape0 pos0 a f) :=
      .congSup (.refl ha0) (.refl hf0') hSup (.sup hshape0 hpos0 ha0 hf0')
    have htyEq : DefEqTy env ctx (subst m (.sup shape0 pos0 a f)) (subst m (.sup shape pos a f)) :=
      .ofSort (substValCong_sort M.envClosed (.sup hshape0 hpos0 ha0 hf0') hSup (.symm hSupEq) hm)
    have hElimEq : DefEq env ctx (subst m (.sup shape pos a f))
        (.elimW m st (.sup shape pos a f)) (.elimW m st (.sup shape0 pos0 a f)) :=
      .congElimW hshape0 hpos0 hSupEq (.refl hm) (.refl hst)
        (.conv (.elimW (.sup hshape0 hpos0 ha0 hf0') hm hst) htyEq)
    have hIota0 : DefEq env ctx (subst m (.sup shape0 pos0 a f))
        (.elimW m st (.sup shape0 pos0 a f))
        (subst3 st a f (.lam (subst pos0 a) (.elimW (lift m 1 1) (lift st 1 3) (.app (lift f 1 0) (.var 0))))) :=
      .iotaW hshape0 hpos0 ha0 hf0' hm hst
    -- Equate `ih0` (domain `subst pos0 a`) with `ih` (domain `subst pos a`) via `defEq_congLam` + `substValCong`
    let bodyIH := Expr.elimW (lift m 1 1) (lift st 1 3) (.app (lift f 1 0) (.var 0))
    have hIota0Reg := (defEq_reg M.envClosed hIota0).2
    have hwfD0 : CtxWF env (ctx.push (subst pos0 a)) := .cons hwf0 hdom0WT
    have hwfD1 : CtxWF env (ctx.push (subst pos a)) := .cons hwf0 hdomWT
    have hBodyIn : ∀ {d}, HasType env ctx d (.sort l2p) → DefEq env ctx (.sort l2p) d (subst pos0 a) →
        HasType env (ctx.push d) bodyIH (subst (lift m 1 1) (.app (lift f 1 0) (.var 0))) := by
      intro d hdT hdeq
      have hwfD : CtxWF env (ctx.push d) := .cons hwf0 hdT
      have hExtD : ExtCtx ctx 1 (ctx.push d) := M.ext1 ctx d
      have hApp : HasType env (ctx.push d) (.app (lift f 1 0) (.var 0))
          (.w (lift shape0 1 0) (lift pos0 1 1)) := by
        have hf1 : HasType env (ctx.push d) (lift f 1 0)
            (.pi (lift (subst pos0 a) 1 0) (lift (.w shape0 pos0) 2 0)) := by
          have h := M.weaken hExtD hwfD hf0'
          have hty : lift (.pi (subst pos0 a) (lift (.w shape0 pos0) 1 0)) 1 0 =
              .pi (lift (subst pos0 a) 1 0) (lift (.w shape0 pos0) 2 0) := by
            change Expr.pi (lift (subst pos0 a) 1 0) (lift (lift (.w shape0 pos0) 1 0) 1 1) = _
            rw [lift_lift (.w shape0 pos0) 1 1 0 1 (by omega) (by omega)]
          rwa [hty] at h
        have hv0 : HasType env (ctx.push d) (.var 0) (lift (subst pos0 a) 1 0) :=
          .conv (.var hwfD (ctx_lookup_push_zero ctx d))
            (.ofSort (by simpa [lift] using M.liftCong hExtD hwfD hdeq))
        have ha1 := HasType.app hf1 hv0
        have hsub : subst (lift (.w shape0 pos0) 2 0) (.var 0) = lift (.w shape0 pos0) 1 0 :=
          substAt_lift_same (.w shape0 pos0) (.var 0) 2 0 0 (by omega) (by omega)
        rwa [hsub] at ha1
      have hm1 : HasType env ((ctx.push d).push (.w (lift shape0 1 0) (lift pos0 1 1)))
          (lift m 1 1) (.sort lm) := by
        simpa [lift] using M.weakenUnder1 hExtD hwfD hm
      have hst1 : HasType env
          ((((ctx.push d).push (lift shape0 1 0)).push
              (.pi (lift pos0 1 1) (lift (.w (lift shape0 1 0) (lift pos0 1 1)) 2 0))).push
            (.pi (lift (lift pos0 1 1) 1 0) (subst (lift (lift m 1 1) 3 1) (.app (.var 1) (.var 0)))))
          (lift st 1 3)
          (subst (lift (lift m 1 1) 3 1)
            (.sup (lift (lift shape0 1 0) 3 0) (lift (lift pos0 1 1) 3 1) (.var 2) (.var 1))) := by
        have hIns : InsertCtx env 1 3
            (((ctx.push shape0).push (.pi pos0 (lift (.w shape0 pos0) 2 0))).push
              (.pi (lift pos0 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))))
            ((((ctx.push d).push (lift shape0 1 0)).push
              (lift (.pi pos0 (lift (.w shape0 pos0) 2 0)) 1 1)).push
              (lift (.pi (lift pos0 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))) 1 2)) :=
          .push _ (.push _ (.push _ (.zero hExtD hwfD)))
        have hWk := weaken_hasType M.envClosed hst hIns
        have ⟨he1, he2, he3⟩ := lift_elimW_step_ctx (shape := shape0) (pos := pos0) (m := m) (k := 1) (c := 0)
        rw [he1, he2, he3] at hWk
        exact hWk
      exact .elimW hApp hm1 hst1
    have hBody0 := hBodyIn hdom0WT (.refl hdom0WT)
    have hBody1 := hBodyIn (defEq_reg M.envClosed eqDom).1 eqDom
    have hihEq : DefEq env ctx (.pi (subst pos0 a) (subst (lift m 1 1) (.app (lift f 1 0) (.var 0))))
        (.lam (subst pos0 a) bodyIH) (.lam (subst pos a) bodyIH) :=
      M.defEq_congLam (.symm eqDom) (.refl hBody0) hBody1
    have hst_af : HasType env
        (ctx.push (.pi (subst pos0 a) (subst (lift m 1 1) (.app (lift f 1 0) (.var 0)))))
        (substAt (substAt st a 2) f 1)
        (substAt (substAt (subst (lift m 3 1) (.sup (lift shape0 3 0) (lift pos0 3 1) (.var 2) (.var 1))) a 2) f 1) := by
      have hf0_sub : HasType env ctx f (subst (.pi pos0 (lift (.w shape0 pos0) 2 0)) a) := by
        have hty : subst (.pi pos0 (lift (.w shape0 pos0) 2 0)) a =
            .pi (subst pos0 a) (lift (.w shape0 pos0) 1 0) := by
          simp only [subst, substAt, substAt_lift_same (.w shape0 pos0) a 2 1 0 (by omega) (by omega)]
        rwa [hty]
      have h1 := substAt_hasType M.envClosed hf0_sub
        (substAt_hasType M.envClosed ha0 hst (.push _ (.push _ .zero)))
        (.push _ .zero)
      have hty : substAt (substAt (.pi (lift pos0 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))) a 1) f 0 =
          .pi (subst pos0 a) (subst (lift m 1 1) (.app (lift f 1 0) (.var 0))) := by
        simp only [subst, substAt]
        rw [substAt_lift_ge pos0 a 1 0 1 (by omega),
            show (1 : Nat) - 1 = 0 from rfl, substAt_lift1,
            substAt_substAt (lift m 3 1) (.app (.var 1) (.var 0)) a 0 2 (Nat.zero_le 2),
            substAt_lift_same m a 3 3 1 (by omega) (by omega),
            substAt_substAt (lift m 2 1) (substAt (.app (.var 1) (.var 0)) a 2) f 0 1 (Nat.zero_le 1),
            substAt_lift_same m f 2 2 1 (by omega) (by omega)]
        simp [substAt]
      rwa [hty] at h1
    have hSubEq := substValCong M.envClosed hst_af (M.validity hst_af) hihEq
    have hResTy : subst (substAt (substAt (subst (lift m 3 1)
        (.sup (lift shape0 3 0) (lift pos0 3 1) (.var 2) (.var 1))) a 2) f 1)
        (.lam (subst pos0 a) bodyIH) = subst m (.sup shape0 pos0 a f) := by
      let ih := Expr.lam (subst pos0 a) bodyIH
      change substAt (substAt (substAt
        (substAt (lift m 3 1) (.sup (lift shape0 3 0) (lift pos0 3 1) (.var 2) (.var 1)) 0)
        a 2) f 1) ih 0 = substAt m (.sup shape0 pos0 a f) 0
      rw [substAt_substAt (lift m 3 1) _ a 0 2 (Nat.zero_le 2),
          substAt_lift_same m a 3 3 1 (by omega) (by omega),
          substAt_substAt (lift m 2 1) _ f 0 1 (Nat.zero_le 1),
          substAt_lift_same m f 2 2 1 (by omega) (by omega),
          substAt_substAt (lift m 1 1) _ ih 0 0 (Nat.le_refl 0),
          substAt_lift_same m ih 1 1 1 (by omega) (by omega)]
      simp only [Nat.sub_zero, Nat.sub_self, lift_zero]
      congr 1
      simp only [substAt,
        substAt_lift_same shape0 a 3 2 0 (by omega) (by omega),
        substAt_lift_same shape0 f 2 1 0 (by omega) (by omega),
        substAt_lift_same pos0 a 3 3 1 (by omega) (by omega),
        substAt_lift_same pos0 f 2 2 1 (by omega) (by omega),
        substAt_lift_same pos0 ih 1 1 1 (by omega) (by omega),
        show (2 : Nat) - 1 = 1 from rfl,
        show (1 == 2) = false from rfl, show ¬ (1 > 2) from by omega, Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte,
        substAt_lift_same a f 2 1 0 (by omega) (by omega),
        Nat.sub_self, lift_zero, substAt_lift1]
    rw [hResTy] at hSubEq
    have hRes : DefEq env ctx (subst m (.sup shape pos a f))
        (.elimW m st (.sup shape pos a f))
        (subst3 st a f (.lam (subst pos a) bodyIH)) :=
      .trans hElimEq (.conv (.trans hIota0 hSubEq) htyEq)
    exact match hConv with | Or.inl rfl => hRes | Or.inr hc => .conv hRes hc
  | @iotaWf l m st shape arity a cs =>
    obtain ⟨l0, shape0, arity0, lm, hSupf, hm, hst, hConv⟩ := hasType_inv h
    obtain ⟨hl, hshape, harity, ha, hcs, hwfEq⟩ := hasType_inv hSupf
    have hwfDef : DefEqTy env ctx (.wf l shape arity) (.wf l0 shape0 arity0) :=
      hwfEq.toDefEqTy (HasType.wf hl hshape harity).isType
    have ⟨hlEq, eqShape, eqArity⟩ := M.wfInjFull hwfDef
    subst hlEq
    have hwfEqSmall : DefEq env ctx (.sort l) (.wf l shape arity) (.wf l shape0 arity0) :=
      M.defEqTy_to_defEq (.wf hl hshape harity) hwfDef
    have eqNA : DefEq env ctx .nat (subst arity a) (subst arity0 a) :=
      subst_defEq M.envClosed eqArity ha
    obtain ⟨_, hwf0WT⟩ := isType_small_of_ne M.envClosed (M.validity hSupf) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
    obtain ⟨_, hshape0, harity0, _⟩ := hasType_inv hwf0WT
    have ha0 : HasType env ctx a shape0 := .conv ha (.ofSort eqShape)
    have hcs0' : HasType env ctx cs (mkVec l (.wf l shape0 arity0) (subst arity0 a)) :=
      .conv hcs (.ofSort (M.defEq_mkVec hl hwfEqSmall eqNA))
    have hSupfEq : DefEq env ctx (.wf l shape0 arity0)
        (.supf l shape arity a cs) (.supf l shape0 arity0 a cs) :=
      .congSupf (.refl ha0) (.refl hcs0') hSupf (.supf hl hshape0 harity0 ha0 hcs0')
    have htyEq : DefEqTy env ctx (subst m (.supf l shape0 arity0 a cs)) (subst m (.supf l shape arity a cs)) :=
      .ofSort (substValCong_sort M.envClosed (.supf hl hshape0 harity0 ha0 hcs0') hSupf (.symm hSupfEq) hm)
    have hElimEq : DefEq env ctx (subst m (.supf l shape arity a cs))
        (.elimWf m st (.supf l shape arity a cs)) (.elimWf m st (.supf l shape0 arity0 a cs)) :=
      .congElimWf hl hshape0 harity0 hSupfEq (.refl hm) (.refl hst)
        (.conv (.elimWf (.supf hl hshape0 harity0 ha0 hcs0') hm hst) htyEq)
    let wfTy := Expr.wf l shape arity
    let wfTy0 := Expr.wf l shape0 arity0
    let nA := subst arity a
    let nA0 := subst arity0 a
    let child := mkNth l (lift wfTy 1 0) (lift nA 1 0) (lift cs 1 0) (.var 0)
    let child0 := mkNth l (lift wfTy0 1 0) (lift nA0 1 0) (lift cs 1 0) (.var 0)
    let ih := Expr.lam (mkFin nA) (.elimWf (lift m 1 1) (lift st 1 3) child)
    let ih0 := Expr.lam (mkFin nA0) (.elimWf (lift m 1 1) (lift st 1 3) child0)
    have hIota0 : DefEq env ctx (subst m (.supf l shape0 arity0 a cs))
        (.elimWf m st (.supf l shape0 arity0 a cs)) (subst3 st a cs ih0) :=
      .iotaWf hl hshape0 harity0 ha0 hcs0' hm hst
    -- Equate `ih0` with `ih` via `defEq_congLam` + `congElimWf` + `defEq_mkNth`
    have hwf0 := hasType_ctxWF hshape
    have hnAWT : HasType env ctx nA .nat := M.substHasType harity ha
    have hnA0WT : HasType env ctx nA0 .nat := M.substHasType harity0 ha0
    have hFinWT : HasType env ctx (mkFin nA) (.sort 0) := hasType_mkFin hnAWT
    have hFin0WT : HasType env ctx (mkFin nA0) (.sort 0) := hasType_mkFin hnA0WT
    have hwfF0 : CtxWF env (ctx.push (mkFin nA0)) := .cons hwf0 hFin0WT
    have hwfF1 : CtxWF env (ctx.push (mkFin nA)) := .cons hwf0 hFinWT
    have hExt0 : ExtCtx ctx 1 (ctx.push (mkFin nA0)) := M.ext1 ctx (mkFin nA0)
    have hExt1 : ExtCtx ctx 1 (ctx.push (mkFin nA)) := M.ext1 ctx (mkFin nA)
    have hFinEq : DefEq env ctx (.sort 0) (mkFin nA0) (mkFin nA) := M.defEq_mkFin (.symm eqNA)
    have hChild0 : HasType env (ctx.push (mkFin nA0)) child0 (lift wfTy0 1 0) := by
      have hv0 : HasType env (ctx.push (mkFin nA0)) (.var 0) (mkFin (lift nA0 1 0)) := by
        have hv : HasType env (ctx.push (mkFin nA0)) (.var 0) (lift (mkFin nA0) 1 0) :=
          .var hwfF0 (ctx_lookup_push_zero ctx (mkFin nA0))
        rwa [lift_mkFin] at hv
      exact hasType_mkNth M.envClosed hl
        (M.weaken hExt0 hwfF0 (.wf hl hshape0 harity0))
        (M.weaken hExt0 hwfF0 hnA0WT)
        (by simpa [lift_mkVec] using M.weaken hExt0 hwfF0 hcs0') hv0
    have hChild1 : HasType env (ctx.push (mkFin nA)) child (lift wfTy0 1 0) := by
      have hv0 : HasType env (ctx.push (mkFin nA)) (.var 0) (mkFin (lift nA 1 0)) := by
        have hv : HasType env (ctx.push (mkFin nA)) (.var 0) (lift (mkFin nA) 1 0) :=
          .var hwfF1 (ctx_lookup_push_zero ctx (mkFin nA))
        rwa [lift_mkFin] at hv
      have hnth := hasType_mkNth M.envClosed hl
        (M.weaken hExt1 hwfF1 (.wf hl hshape harity))
        (M.weaken hExt1 hwfF1 hnAWT)
        (by simpa [lift_mkVec] using M.weaken hExt1 hwfF1 hcs) hv0
      exact .conv hnth (M.liftCongTy hExt1 hwfF1 hwfDef)
    have hChildEq : DefEq env (ctx.push (mkFin nA0)) (lift wfTy0 1 0) child0 child := by
      have hv0 : HasType env (ctx.push (mkFin nA0)) (.var 0) (mkFin (lift nA0 1 0)) := by
        have hv : HasType env (ctx.push (mkFin nA0)) (.var 0) (lift (mkFin nA0) 1 0) :=
          .var hwfF0 (ctx_lookup_push_zero ctx (mkFin nA0))
        rwa [lift_mkFin] at hv
      exact M.defEq_mkNth hl
        (by simpa [wfTy0, wfTy, lift] using M.liftCong hExt0 hwfF0 (.symm hwfEqSmall))
        (by simpa [lift] using M.liftCong hExt0 hwfF0 (.symm eqNA))
        (.refl (by simpa [lift_mkVec] using M.weaken hExt0 hwfF0 hcs0'))
        (.refl hv0)
    have hmkElim1 : ∀ {c : Ctx} (hE : ExtCtx ctx 1 c) (hwfC : CtxWF env c) {ch : Expr},
        HasType env c ch (lift wfTy0 1 0) →
        HasType env c (.elimWf (lift m 1 1) (lift st 1 3) ch) (subst (lift m 1 1) ch) := by
      intro c hE hwfC ch hch
      have hm1 : HasType env (c.push (lift wfTy0 1 0)) (lift m 1 1) (.sort lm) := by
        simpa [wfTy0, lift] using M.weakenUnder1 hE hwfC hm
      have hst1 : HasType env
          (((c.push (lift shape0 1 0)).push
              (mkVec l (lift (.wf l (lift shape0 1 0) (lift arity0 1 1)) 1 0) (lift arity0 1 1))).push
            (.pi (mkFin (lift (lift arity0 1 1) 1 0))
              (subst (lift (lift m 1 1) 3 1)
                (mkNth l (lift (.wf l (lift shape0 1 0) (lift arity0 1 1)) 3 0)
                  (lift (lift arity0 1 1) 2 0) (.var 1) (.var 0)))))
          (lift st 1 3)
          (subst (lift (lift m 1 1) 3 1)
            (.supf l (lift (lift shape0 1 0) 3 0) (lift (lift arity0 1 1) 3 1) (.var 2) (.var 1))) := by
        have hIns : InsertCtx env 1 3
            (((ctx.push shape0).push (mkVec l (lift (.wf l shape0 arity0) 1 0) arity0)).push
              (.pi (mkFin (lift arity0 1 0))
                (subst (lift m 3 1)
                  (mkNth l (lift (.wf l shape0 arity0) 3 0) (lift arity0 2 0) (.var 1) (.var 0)))))
            (((c.push (lift shape0 1 0)).push
              (lift (mkVec l (lift (.wf l shape0 arity0) 1 0) arity0) 1 1)).push
              (lift (.pi (mkFin (lift arity0 1 0))
                (subst (lift m 3 1)
                  (mkNth l (lift (.wf l shape0 arity0) 3 0) (lift arity0 2 0) (.var 1) (.var 0)))) 1 2)) :=
          .push _ (.push _ (.push _ (.zero hE hwfC)))
        have hWk := weaken_hasType M.envClosed hst hIns
        have ⟨he1, he2, he3⟩ := lift_elimWf_step_ctx (l := l) (shape := shape0) (arity := arity0) (m := m) (k := 1) (c := 0)
        rw [he1, he2, he3] at hWk
        exact hWk
      exact .elimWf hch hm1 hst1
    have hBody0 : HasType env (ctx.push (mkFin nA0)) (.elimWf (lift m 1 1) (lift st 1 3) child0) (subst (lift m 1 1) child0) :=
      hmkElim1 hExt0 hwfF0 hChild0
    have hBody1_raw : HasType env (ctx.push (mkFin nA)) (.elimWf (lift m 1 1) (lift st 1 3) child) (subst (lift m 1 1) child) :=
      hmkElim1 hExt1 hwfF1 hChild1
    have hm1_0 : HasType env ((ctx.push (mkFin nA0)).push (lift wfTy0 1 0)) (lift m 1 1) (.sort lm) := by
      simpa [wfTy0, lift] using M.weakenUnder1 hExt0 hwfF0 hm
    have hChildEq_ty : DefEqTy env (ctx.push (mkFin nA0)) (subst (lift m 1 1) child) (subst (lift m 1 1) child0) :=
      .ofSort (substValCong_sort M.envClosed (defEq_reg M.envClosed hChildEq).2 hChild0 (.symm hChildEq) hm1_0)
    have hBody1_in_0 : HasType env (ctx.push (mkFin nA0)) (.elimWf (lift m 1 1) (lift st 1 3) child) (subst (lift m 1 1) child0) :=
      .conv (hmkElim1 hExt0 hwfF0 (defEq_reg M.envClosed hChildEq).2) hChildEq_ty
    have hBody1_in_1 : HasType env (ctx.push (mkFin nA)) (.elimWf (lift m 1 1) (lift st 1 3) child) (subst (lift m 1 1) child0) :=
      .conv hBody1_raw (M.ctxConvDefEqTy (.push (.refl ctx) hFinWT (.symm hFinEq)) hChildEq_ty)
    have hBodyEq : DefEq env (ctx.push (mkFin nA0)) (subst (lift m 1 1) child0)
        (.elimWf (lift m 1 1) (lift st 1 3) child0)
        (.elimWf (lift m 1 1) (lift st 1 3) child) := by
      have hst1_0 : HasType env
          ((((ctx.push (mkFin nA0)).push (lift shape0 1 0)).push
              (mkVec l (lift (.wf l (lift shape0 1 0) (lift arity0 1 1)) 1 0) (lift arity0 1 1))).push
            (.pi (mkFin (lift (lift arity0 1 1) 1 0))
              (subst (lift (lift m 1 1) 3 1)
                (mkNth l (lift (.wf l (lift shape0 1 0) (lift arity0 1 1)) 3 0)
                  (lift (lift arity0 1 1) 2 0) (.var 1) (.var 0)))))
          (lift st 1 3)
          (subst (lift (lift m 1 1) 3 1)
            (.supf l (lift (lift shape0 1 0) 3 0) (lift (lift arity0 1 1) 3 1) (.var 2) (.var 1))) := by
        have hIns : InsertCtx env 1 3
            (((ctx.push shape0).push (mkVec l (lift (.wf l shape0 arity0) 1 0) arity0)).push
              (.pi (mkFin (lift arity0 1 0))
                (subst (lift m 3 1)
                  (mkNth l (lift (.wf l shape0 arity0) 3 0) (lift arity0 2 0) (.var 1) (.var 0)))))
            ((((ctx.push (mkFin nA0)).push (lift shape0 1 0)).push
              (lift (mkVec l (lift (.wf l shape0 arity0) 1 0) arity0) 1 1)).push
              (lift (.pi (mkFin (lift arity0 1 0))
                (subst (lift m 3 1)
                  (mkNth l (lift (.wf l shape0 arity0) 3 0) (lift arity0 2 0) (.var 1) (.var 0)))) 1 2)) :=
          .push _ (.push _ (.push _ (.zero hExt0 hwfF0)))
        have hWk := weaken_hasType M.envClosed hst hIns
        have ⟨he1, he2, he3⟩ := lift_elimWf_step_ctx (l := l) (shape := shape0) (arity := arity0) (m := m) (k := 1) (c := 0)
        rw [he1, he2, he3] at hWk
        exact hWk
      exact .congElimWf hl
        (by simpa [lift] using M.weaken hExt0 hwfF0 hshape0)
        (by simpa [lift] using M.weakenUnder1 hExt0 hwfF0 harity0)
        hChildEq (.refl hm1_0) (.refl hst1_0) hBody1_in_0
    have hihEq : DefEq env ctx (.pi (mkFin nA0) (subst (lift m 1 1) child0)) ih0 ih :=
      M.defEq_congLam hFinEq hBodyEq hBody1_in_1
    have hst_acs : HasType env
        (ctx.push (.pi (mkFin nA0) (subst (lift m 1 1) child0)))
        (substAt (substAt st a 2) cs 1)
        (substAt (substAt (subst (lift m 3 1) (.supf l (lift shape0 3 0) (lift arity0 3 1) (.var 2) (.var 1))) a 2) cs 1) := by
      have hcs0_sub : HasType env ctx cs (subst (mkVec l (lift (.wf l shape0 arity0) 1 0) arity0) a) := by
        have hty : subst (mkVec l (lift (.wf l shape0 arity0) 1 0) arity0) a =
            mkVec l (.wf l shape0 arity0) (subst arity0 a) := by
          simp only [subst, substAt_mkVec, substAt_lift1]
        rwa [hty]
      have h1 := substAt_hasType M.envClosed hcs0_sub
        (substAt_hasType M.envClosed ha0 hst (.push _ (.push _ .zero)))
        (.push _ .zero)
      have hty : substAt (substAt (.pi (mkFin (lift arity0 1 0))
          (subst (lift m 3 1) (mkNth l (lift wfTy0 3 0) (lift arity0 2 0) (.var 1) (.var 0)))) a 1) cs 0 =
          .pi (mkFin nA0) (subst (lift m 1 1) child0) := by
        simp only [subst, substAt, substAt_mkFin]
        rw [substAt_lift_ge arity0 a 1 0 1 (by omega),
            show (1 : Nat) - 1 = 0 from rfl, substAt_lift1,
            substAt_substAt (lift m 3 1) _ a 0 2 (Nat.zero_le 2),
            substAt_lift_same m a 3 3 1 (by omega) (by omega),
            substAt_substAt (lift m 2 1) _ cs 0 1 (Nat.zero_le 1),
            substAt_lift_same m cs 2 2 1 (by omega) (by omega)]
        congr 1
        simp only [Nat.sub_zero, show (2 : Nat) - 1 = 1 from rfl]
        congr 1
        simp only [child0, substAt_mkNth,
          substAt_lift_same wfTy0 a 3 2 0 (by omega) (by omega),
          substAt_lift_same wfTy0 cs 2 1 0 (by omega) (by omega),
          substAt_lift_ge arity0 a 2 0 2 (by omega),
          Nat.sub_self,
          substAt_lift_same (substAt arity0 a 0) cs 2 1 0 (by omega) (by omega),
          substAt]
        rfl
      rwa [hty] at h1
    have hSubEq := substValCong M.envClosed hst_acs (M.validity hst_acs) hihEq
    have hResTy : subst (substAt (substAt (subst (lift m 3 1)
        (.supf l (lift shape0 3 0) (lift arity0 3 1) (.var 2) (.var 1))) a 2) cs 1) ih0 =
        subst m (.supf l shape0 arity0 a cs) := by
      change substAt (substAt (substAt
        (substAt (lift m 3 1) (.supf l (lift shape0 3 0) (lift arity0 3 1) (.var 2) (.var 1)) 0)
        a 2) cs 1) ih0 0 = substAt m (.supf l shape0 arity0 a cs) 0
      rw [substAt_substAt (lift m 3 1) _ a 0 2 (Nat.zero_le 2),
          substAt_lift_same m a 3 3 1 (by omega) (by omega),
          substAt_substAt (lift m 2 1) _ cs 0 1 (Nat.zero_le 1),
          substAt_lift_same m cs 2 2 1 (by omega) (by omega),
          substAt_substAt (lift m 1 1) _ ih0 0 0 (Nat.le_refl 0),
          substAt_lift_same m ih0 1 1 1 (by omega) (by omega)]
      simp only [Nat.sub_zero, Nat.sub_self, lift_zero]
      congr 1
      simp only [substAt,
        substAt_lift_same shape0 a 3 2 0 (by omega) (by omega),
        substAt_lift_same shape0 cs 2 1 0 (by omega) (by omega),
        substAt_lift_same arity0 a 3 3 1 (by omega) (by omega),
        substAt_lift_same arity0 cs 2 2 1 (by omega) (by omega),
        substAt_lift_same arity0 ih0 1 1 1 (by omega) (by omega),
        show (2 : Nat) - 1 = 1 from rfl,
        show (1 == 2) = false from rfl, show ¬ (1 > 2) from by omega, Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte,
        substAt_lift_same a cs 2 1 0 (by omega) (by omega),
        Nat.sub_self, lift_zero, substAt_lift1]
    rw [hResTy] at hSubEq
    have hRes : DefEq env ctx (subst m (.supf l shape arity a cs))
        (.elimWf m st (.supf l shape arity a cs)) (subst3 st a cs ih) :=
      .trans hElimEq (.conv (.trans hIota0 hSubEq) htyEq)
    exact match hConv with | Or.inl rfl => hRes | Or.inr hc => .conv hRes hc
  | congApp hs ih =>
    obtain ⟨dom, cod, hf, ha, hConv⟩ := hasType_inv h
    have hEq := DefEq.congApp (ih hf) (.refl ha) (M.validity (.app hf ha))
    exact match hConv with | Or.inl rfl => hEq | Or.inr hc => .conv hEq hc
  | congFst hs ih =>
    obtain ⟨aT, bT, hp, hConv⟩ := hasType_inv h
    have hEq := DefEq.congFst (ih hp)
    exact match hConv with | Or.inl rfl => hEq | Or.inr hc => .conv hEq hc
  | congSnd hs ih =>
    obtain ⟨aT, bT, hp, hConv⟩ := hasType_inv h
    have hpEq := ih hp
    have ⟨_, ⟨_, hbT⟩⟩ := M.sigmaInj (M.validity hp)
    have htyEq : DefEqTy env ctx (subst bT (.fst _)) (subst bT (.fst _)) :=
      .ofSort (substValCong_sort M.envClosed (.fst (defEq_reg M.envClosed hpEq).2) (.fst hp) (.symm (.congFst hpEq)) (defEq_reg M.envClosed hbT).1)
    have hEq := DefEq.congSnd hpEq htyEq
    exact match hConv with | Or.inl rfl => hEq | Or.inr hc => .conv hEq hc
  | congElimEmpty hs ih =>
    obtain ⟨ls, lm, hsc, hm, hConv⟩ := hasType_inv h
    have hsEq := ih hsc
    have htyEq : DefEqTy env ctx (subst _ _) (subst _ _) :=
      .ofSort (substValCong_sort M.envClosed (defEq_reg M.envClosed hsEq).2 hsc (.symm hsEq) hm)
    have hEq := DefEq.congElimEmpty hsEq (.refl hm) htyEq
    exact match hConv with | Or.inl rfl => hEq | Or.inr hc => .conv hEq hc
  | congElimSEmpty hs ih =>
    obtain ⟨ls, lm, hsc, hm, hConv⟩ := hasType_inv h
    have hsEq := ih hsc
    have hsc2 := (defEq_reg M.envClosed hsEq).2
    have htyEq : DefEqTy env ctx (subst _ _) (subst _ _) :=
      .ofSort (substValCong_sort M.envClosed hsc2 hsc (.symm hsEq) hm)
    have hEq := DefEq.congElimSEmpty hsc hsc2 (.refl hm) htyEq
    exact match hConv with | Or.inl rfl => hEq | Or.inr hc => .conv hEq hc
  | congElimNat hs ih =>
    obtain ⟨lm, hm, hb, hst, hsc, hConv⟩ := hasType_inv h
    have hsEq := ih hsc
    have hsc2 := (defEq_reg M.envClosed hsEq).2
    have htyEq : DefEqTy env ctx (subst _ _) (subst _ _) :=
      .ofSort (substValCong_sort M.envClosed hsc2 hsc (.symm hsEq) hm)
    have hEq := DefEq.congElimNat hsEq (.refl hm) (.refl hb) (.refl hst) (.conv (.elimNat hm hb hst hsc2) htyEq)
    exact match hConv with | Or.inl rfl => hEq | Or.inr hc => .conv hEq hc
  | congCase hs ih =>
    obtain ⟨lTy, rTy, lm, hsc, hm, hcl, hcr, hConv⟩ := hasType_inv h
    have hsEq := ih hsc
    have hsc2 := (defEq_reg M.envClosed hsEq).2
    obtain ⟨_, hSumWT⟩ := isType_small_of_ne M.envClosed (M.validity hsc) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
    obtain ⟨_, _, hlT, hrT, _⟩ := hasType_inv hSumWT
    have htyEq : DefEqTy env ctx (subst _ _) (subst _ _) :=
      .ofSort (substValCong_sort M.envClosed hsc2 hsc (.symm hsEq) hm)
    have hEq := DefEq.congCase hlT hrT hsEq (.refl hm) (.refl hcl) (.refl hcr) (.conv (.case hsc2 hm hcl hcr) htyEq)
    exact match hConv with | Or.inl rfl => hEq | Or.inr hc => .conv hEq hc
  | @congJ m _ e1 e2 hs ih =>
    obtain ⟨aTy, lhs, rhs, lm, heq, hm, hb, hConv⟩ := hasType_inv h
    have heqEq := ih heq
    have heq2 := (defEq_reg M.envClosed heqEq).2
    obtain ⟨_, hIdWT⟩ := isType_small_of_ne M.envClosed (M.validity heq) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
    obtain ⟨_, haT, hlT, hrT, _⟩ := hasType_inv hIdWT
    have htyEq : DefEqTy env ctx (subst2 m rhs e2) (subst2 m rhs e1) := by
      have hsubId : subst (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) rhs = .id aTy lhs rhs := by
        simp only [subst, substAt,
          show substAt (lift aTy 1 0) rhs 0 = aTy from substLift1_uncond aTy rhs,
          show substAt (lift lhs 1 0) rhs 0 = lhs from substLift1_uncond lhs rhs,
          beq_self_eq_true, ↓reduceIte, lift_zero]
      exact subst2ValCongTy M.envClosed hm.isType (.refl hrT) (by rw [hsubId]; exact .symm heqEq)
    have hEq := DefEq.congJ haT hlT heqEq (.refl hm) (.refl hb) (.conv (.j heq2 hm hb) htyEq)
    exact match hConv with | Or.inl rfl => hEq | Or.inr hc => .conv hEq hc
  | congElimSquash hs ih =>
    obtain ⟨srcTy, lm, hsc, hm, hc, hConv⟩ := hasType_inv h
    have hsEq := ih hsc
    have hsc2 := (defEq_reg M.envClosed hsEq).2
    have htyEq : DefEqTy env ctx (.squash (subst _ _)) (.squash (subst _ _)) :=
      .ofSort (.congSquash (substValCong_sort M.envClosed hsc2 hsc (.symm hsEq) hm))
    have hEq := DefEq.squashIrr (.elimSquash hsc hm hc) (.conv (.elimSquash hsc2 hm hc) htyEq)
    exact match hConv with | Or.inl rfl => hEq | Or.inr hc => .conv hEq hc
  | congUnsquashEmpty hs ih =>
    obtain ⟨l, hsc, hConv⟩ := hasType_inv h
    have hsc2 := (defEq_reg M.envClosed (ih hsc)).2
    have hEq := DefEq.congUnsquashEmpty hsc hsc2
    exact match hConv with | Or.inl rfl => hEq | Or.inr hc => .conv hEq hc
  | congElimW hs ih =>
    obtain ⟨shape, pos, lm, hsc, hm, hst, hConv⟩ := hasType_inv h
    have hsEq := ih hsc
    have hsc2 := (defEq_reg M.envClosed hsEq).2
    obtain ⟨_, hWWT⟩ := isType_small_of_ne M.envClosed (M.validity hsc) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
    obtain ⟨_, _, hshT, hpT, _⟩ := hasType_inv hWWT
    have htyEq : DefEqTy env ctx (subst _ _) (subst _ _) :=
      .ofSort (substValCong_sort M.envClosed hsc2 hsc (.symm hsEq) hm)
    have hEq := DefEq.congElimW hshT hpT hsEq (.refl hm) (.refl hst) (.conv (.elimW hsc2 hm hst) htyEq)
    exact match hConv with | Or.inl rfl => hEq | Or.inr hc => .conv hEq hc
  | congElimWf hs ih =>
    obtain ⟨l, shape, arity, lm, hsc, hm, hst, hConv⟩ := hasType_inv h
    have hsEq := ih hsc
    have hsc2 := (defEq_reg M.envClosed hsEq).2
    obtain ⟨_, hWfWT⟩ := isType_small_of_ne M.envClosed (M.validity hsc) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
    obtain ⟨hl, hshT, harT, _⟩ := hasType_inv hWfWT
    have htyEq : DefEqTy env ctx (subst _ _) (subst _ _) :=
      .ofSort (substValCong_sort M.envClosed hsc2 hsc (.symm hsEq) hm)
    have hEq := DefEq.congElimWf hl hshT harT hsEq (.refl hm) (.refl hst) (.conv (.elimWf hsc2 hm hst) htyEq)
    exact match hConv with | Or.inl rfl => hEq | Or.inr hc => .conv hEq hc

/-- Single-step subject reduction for `K0`. -/
theorem subjectReduction_step {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {e e' ty : Expr}
    (h : HasType env ctx e ty) (hs : Step env e e') : HasType env ctx e' ty :=
  (defEq_reg M.envClosed (M.step_to_defEq h hs)).2

/-- Multi-step typed reduction soundness (`Reduces` → typed `DefEq`). -/
theorem reduces_to_defEq {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {e e' ty : Expr}
    (h : HasType env ctx e ty) (hr : Reduces env e e') : DefEq env ctx ty e e' := by
  induction hr with
  | refl => exact .refl h
  | step hs _ ih =>
    have h1 := M.step_to_defEq h hs
    exact .trans h1 (ih (defEq_reg M.envClosed h1).2)

/-- Multi-step subject reduction for `K0`. -/
theorem subjectReduction {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {e e' ty : Expr}
    (h : HasType env ctx e ty) (hr : Reduces env e e') : HasType env ctx e' ty :=
  (defEq_reg M.envClosed (M.reduces_to_defEq h hr)).2

/-- Multi-step typed type-reduction soundness (`IsType` + `Reduces` → `DefEqTy`). -/
theorem reduces_to_defEqTy {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {a b : Expr}
    (h : IsType env ctx a) (hr : Reduces env a b) : DefEqTy env ctx a b := by
  rcases (defEqTy_isSmall_or_top M.envClosed h).1 with ⟨l, hA⟩ | rfl | ⟨d, c, rfl⟩
  · exact .ofSort (M.reduces_to_defEq hA hr)
  · rw [reduces_sort_eq hr]; exact h
  · rw [reduces_pi_eq hr]; exact h

theorem isType_reduces {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {a b : Expr}
    (h : IsType env ctx a) (hr : Reduces env a b) :
    IsType env ctx b :=
  (M.reduces_to_defEqTy h hr).isType_right

theorem wellTyped_reduces {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {a b : Expr}
    (h : WellTyped env ctx a) (hr : Reduces env a b) :
    WellTyped env ctx b :=
  let ⟨ty, ht⟩ := h
  ⟨ty, M.subjectReduction ht hr⟩

end SoundnessMeta

-- ============================================================================
-- Section 4: Strong-induction soundness of executable `Check.lean`
-- ============================================================================

local macro "unstepF " v:ident r:ident hr:ident rem:ident hv:ident h_out:ident " ← " h:ident : tactic =>
  `(tactic| (
    try dsimp only at $h:ident
    split at $h:ident
    · cases $h:ident
    rename_i _ $v:ident $r:ident $hr:ident $hv:ident
    obtain ⟨$rem:ident, $h_out:ident⟩ := liftRes_ok_iff $h:ident))

private theorem okFuel_ok {α : Type} {f fuel : Nat} {hf : f ≤ fuel} {a b : α}
    {rem : { r : Nat // r ≤ fuel }}
    (h : okFuel a f hf = .ok (b, rem)) : a = b := by
  simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.1

private theorem deltaHead_ne_sort {env : Env} {e : Expr} {c : UInt32}
    (h : deltaHead env e = some c) : ∀ l, e ≠ .sort l := by
  intro l he; subst he; simp [deltaHead] at h

private theorem eqNeutral_some_ne {env : Env} {ctx : Ctx} {a b ty : Expr}
    {fuel : Nat} {rem : { r : Nat // r ≤ fuel }}
    (h : eqNeutral env ctx a b fuel = .ok (some ty, rem)) :
    (∀ l, a ≠ .sort l) ∧ (∀ d c, a ≠ .pi d c) ∧
    (∀ l, b ≠ .sort l) ∧ (∀ d c, b ≠ .pi d c) := by
  refine ⟨fun l ha => ?_, fun d c ha => ?_, fun l hb => ?_, fun d c hb => ?_⟩
  · subst ha; cases fuel with | zero => simp [eqNeutral] at h | succ f => unfold eqNeutral at h; cases okFuel_ok h
  · subst ha; cases fuel with | zero => simp [eqNeutral] at h | succ f => unfold eqNeutral at h; cases okFuel_ok h
  · subst hb; cases fuel with | zero => simp [eqNeutral] at h | succ f => unfold eqNeutral at h; cases a <;> cases okFuel_ok h
  · subst hb; cases fuel with | zero => simp [eqNeutral] at h | succ f => unfold eqNeutral at h; cases a <;> cases okFuel_ok h

private theorem hasType_var0 {env : Env} (ctx : Ctx) (a : Expr)
    (hwf : CtxWF env (ctx.push a)) :
    HasType env (ctx.push a) (.var 0) (lift a 1 0) := by
  apply HasType.var hwf
  simp [Ctx.lookup]

private theorem hasType_var1 {env : Env} (ctx : Ctx) (a b : Expr)
    (hwf : CtxWF env ((ctx.push a).push b)) :
    HasType env ((ctx.push a).push b) (.var 1) (lift a 2 0) := by
  apply HasType.var hwf
  simp only [Ctx.lookup, Array.size_push]
  have hlt : 1 < ctx.size + 1 + 1 := by omega
  simp only [hlt, ↓reduceDIte]
  have hidx : ctx.size + 1 + 1 - 1 - 1 = ctx.size := by omega
  simp only [hidx]
  rw [Array.getElem_push_lt (by simp)]
  simp

private theorem hasType_var2 {env : Env} (ctx : Ctx) (a b c : Expr)
    (hwf : CtxWF env (((ctx.push a).push b).push c)) :
    HasType env (((ctx.push a).push b).push c) (.var 2) (lift a 3 0) := by
  apply HasType.var hwf
  simp only [Ctx.lookup, Array.size_push]
  have hlt : 2 < ctx.size + 1 + 1 + 1 := by omega
  simp only [hlt, ↓reduceDIte]
  have hidx : ctx.size + 1 + 1 + 1 - 1 - 2 = ctx.size := by omega
  simp only [hidx]
  rw [Array.getElem_push_lt (by simp; omega)]
  rw [Array.getElem_push_lt (by simp)]
  simp

private theorem hasType_var1_of3 {env : Env} (ctx : Ctx) (a b c : Expr)
    (hwf : CtxWF env (((ctx.push a).push b).push c)) :
    HasType env (((ctx.push a).push b).push c) (.var 1) (lift b 2 0) := by
  apply HasType.var hwf
  simp only [Ctx.lookup, Array.size_push]
  have hlt : 1 < ctx.size + 1 + 1 + 1 := by omega
  simp only [hlt, ↓reduceDIte]
  have hidx : ctx.size + 1 + 1 + 1 - 1 - 1 = ctx.size + 1 := by omega
  simp only [hidx]
  rw [Array.getElem_push_lt (by simp)]
  have hsz : ctx.size + 1 = (ctx.push a).size := by simp
  simp only [hsz, Array.getElem_push_eq]

/-- Shared postcondition when `tryMeet*` / `reduceForEq` / `reduceLoop` short-circuit with `none`:
    equates `a` and `b` both at type level (`DefEqTy`) and at any shared term type (`DefEq`). -/
private def SameOrEq (env : Env) (ctx : Ctx) (a b : Expr) : Prop :=
  (IsType env ctx a → IsType env ctx b → DefEqTy env ctx a b) ∧
  (∀ ty, HasType env ctx a ty → HasType env ctx b ty → DefEq env ctx ty a b)

private theorem sameOrEq_refl {env : Env} {ctx : Ctx} {a : Expr} : SameOrEq env ctx a a :=
  ⟨fun ha _ => ha, fun _ ha _ => .refl ha⟩

private theorem sameOrEq_red {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {a a' b b' : Expr}
    (redA : Reduces env a a') (redB : Reduces env b b') (h : SameOrEq env ctx a' b') :
    SameOrEq env ctx a b := by
  refine ⟨fun ha hb => ?_, fun ty ha hb => ?_⟩
  · have hA := M.reduces_to_defEqTy ha redA
    have hB := M.reduces_to_defEqTy hb redB
    exact .trans hA (.trans (h.1 hA.isType_right hB.isType_right) (.symm hB))
  · have hA := M.reduces_to_defEq ha redA
    have hB := M.reduces_to_defEq hb redB
    exact .trans hA (.trans (h.2 ty (defEq_reg M.envClosed hA).2 (defEq_reg M.envClosed hB).2) (.symm hB))

private theorem sameOrEq_of_eqNeutral {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {a b : Expr}
    (hne : (∀ l, a ≠ .sort l) ∧ (∀ d c, a ≠ .pi d c) ∧ (∀ l, b ≠ .sort l) ∧ (∀ d c, b ≠ .pi d c))
    (h : WellTyped env ctx a → WellTyped env ctx b → ∃ t, DefEq env ctx t a b ∧ HasType env ctx a t ∧ HasType env ctx b t) :
    SameOrEq env ctx a b := by
  refine ⟨fun ha hb => ?_, fun ty ha hb => ?_⟩
  · obtain ⟨l1, hA⟩ := isType_small_of_ne M.envClosed ha (hne.1 _) hne.2.1
    obtain ⟨l2, hB⟩ := isType_small_of_ne M.envClosed hb (hne.2.2.1 _) hne.2.2.2
    obtain ⟨t, heq, haT, _⟩ := h ⟨_, hA⟩ ⟨_, hB⟩
    exact .ofSort (.conv heq (M.typeUniqueness haT hA))
  · obtain ⟨t, heq, haT, _⟩ := h ⟨_, ha⟩ ⟨_, hb⟩
    exact .conv heq (M.typeUniqueness haT ha)

/-- Combined soundness invariant for all 10 mutually recursive functions in `Check.lean`
    at fuel budget `fuel`. -/
private def SoundAt (env : Env) (fuel : Nat) : Prop :=
  -- 1. isDefEqTy
  (∀ ctx a b rem, IsType env ctx a → IsType env ctx b →
    isDefEqTy env ctx a b fuel = .ok (true, rem) → DefEqTy env ctx a b) ∧
  -- 2. isDefEq
  (∀ ctx a b ty rem, HasType env ctx a ty → HasType env ctx b ty →
    isDefEq env ctx a b ty fuel = .ok (true, rem) → DefEq env ctx ty a b) ∧
  -- 3. tryMeetBeforeEta
  (∀ ctx a b res rem, tryMeetBeforeEta env ctx a b fuel = .ok (res, rem) →
    match res with
    | none => SameOrEq env ctx a b
    | some (a', b') => Reduces env a a' ∧ Reduces env b b') ∧
  -- 4. tryMeetLoop
  (∀ ctx a b res rem, tryMeetLoop env ctx a b fuel = .ok (res, rem) →
    match res with
    | none => SameOrEq env ctx a b
    | some (a', b') => Reduces env a a' ∧ Reduces env b b') ∧
  -- 5. reduceForEq
  (∀ ctx a b res rem, reduceForEq env ctx a b fuel = .ok (res, rem) →
    match res with
    | none => SameOrEq env ctx a b
    | some (a', b') => Reduces env a a' ∧ Reduces env b b') ∧
  -- 6. reduceLoop
  (∀ ctx a b res rem, reduceLoop env ctx a b fuel = .ok (res, rem) →
    match res with
    | none => SameOrEq env ctx a b
    | some (a', b') => Reduces env a a' ∧ Reduces env b b') ∧
  -- 7. eqNeutral
  (∀ ctx a b ty rem, WellTyped env ctx a → WellTyped env ctx b →
    eqNeutral env ctx a b fuel = .ok (some ty, rem) →
    DefEq env ctx ty a b ∧ HasType env ctx a ty ∧ HasType env ctx b ty) ∧
  -- 8. inferSort
  (∀ ctx e l rem, CtxWF env ctx → inferSort env ctx e fuel = .ok (l, rem) → HasType env ctx e (.sort l)) ∧
  -- 9. check
  (∀ ctx e expected rem, CtxWF env ctx → IsType env ctx expected →
    check env ctx e expected fuel = .ok ((), rem) → HasType env ctx e expected) ∧
  -- 10. infer
  (∀ ctx e ty rem, CtxWF env ctx → infer env ctx e fuel = .ok (ty, rem) → HasType env ctx e ty)

-- ---- Step 1: isDefEqTy ----

private theorem step_isDefEqTy {env : Env} (M : SoundnessMeta env) {fuel' : Nat}
    (ih : ∀ f, f < fuel' + 1 → SoundAt env f)
    (ctx : Ctx) (a b : Expr) (rem : { r : Nat // r ≤ fuel' + 1 })
    (ha : IsType env ctx a) (hb : IsType env ctx b)
    (h : isDefEqTy env ctx a b (fuel' + 1) = .ok (true, rem)) :
    DefEqTy env ctx a b := by
  unfold isDefEqTy at h
  by_cases hsl : sameExpr a b = true
  · rw [sameExpr_eq hsl]; exact hb
  · simp only [hsl, Bool.false_eq_true, ↓reduceIte] at h
    unstepF red r1 hr1 rem1 hred h ← h
    have ihRed := (ih fuel' (by omega)).2.2.2.2.1 ctx a b red ⟨r1, hr1⟩ hred
    cases red with
    | none => exact ihRed.1 ha hb
    | some ab =>
      rcases ab with ⟨a', b'⟩
      rcases ihRed with ⟨redA, redB⟩
      have hA_eq := M.reduces_to_defEqTy ha redA
      have hB_eq := M.reduces_to_defEqTy hb redB
      have ha' : IsType env ctx a' := hA_eq.isType_right
      have hb' : IsType env ctx b' := hB_eq.isType_right
      suffices hMid : DefEqTy env ctx a' b' from .trans hA_eq (.trans hMid (.symm hB_eq))
      -- Helper for fallback `eqNeutral`
      have fallback :
          (match eqNeutral env ctx a' b' r1 with
           | .error err => Except.error err
           | .ok (ne, ⟨r2, hr2⟩) => liftRes (okFuel ne.isSome r2) (by omega)) = .ok (true, rem1) →
          DefEqTy env ctx a' b' := by
        intro hf
        unstepF ne r2 hr2 rem2 hne hok ← hf
        cases ne with
        | none => have := okFuel_ok hok; cases this
        | some ty =>
          have hne_sp := eqNeutral_some_ne hne
          obtain ⟨l1, hta'⟩ := isType_small_of_ne M.envClosed ha' (hne_sp.1 _) hne_sp.2.1
          obtain ⟨l2, htb'⟩ := isType_small_of_ne M.envClosed hb' (hne_sp.2.2.1 _) hne_sp.2.2.2
          obtain ⟨heq, haT, _⟩ := (ih r1 (by omega)).2.2.2.2.2.2.1 ctx a' b' ty ⟨r2, hr2⟩ ⟨_, hta'⟩ ⟨_, htb'⟩ hne
          exact .ofSort (.conv heq (M.typeUniqueness haT hta'))
      cases a' with
      | sort l1 =>
        cases b' with
        | sort l2 =>
          have heq := okFuel_ok h
          have : l1 = l2 := beq_iff_eq.mp heq
          subst this; exact ha'
        | _ => exact fallback h
      | nat =>
        cases b' with
        | nat => exact ha'
        | _ => exact fallback h
      | unit l1 =>
        cases b' with
        | unit l2 =>
          have : l1 = l2 := beq_iff_eq.mp (okFuel_ok h)
          subst this; exact ha'
        | _ => exact fallback h
      | empty l1 =>
        cases b' with
        | empty l2 =>
          have : l1 = l2 := beq_iff_eq.mp (okFuel_ok h)
          subst this; exact ha'
        | _ => exact fallback h
      | sEmpty l1 =>
        cases b' with
        | sEmpty l2 =>
          have : l1 = l2 := beq_iff_eq.mp (okFuel_ok h)
          subst this; exact ha'
        | _ => exact fallback h
      | pi d1 c1 =>
        cases b' with
        | pi d2 c2 =>
          have ⟨⟨l1, hd1Eq⟩, hc1⟩ := M.piInj ha'
          have ⟨⟨l2, hd2Eq⟩, hc2⟩ := M.piInj hb'
          have hd1 := (defEq_reg M.envClosed hd1Eq).1
          have hd2 := (defEq_reg M.envClosed hd2Eq).1
          unstepF eqD r2 hr2 rem2 hD h ← h
          cases eqD with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqD_ty := (ih r1 (by omega)).1 ctx d1 d2 ⟨r2, hr2⟩ hd1.isType hd2.isType hD
            have eqD' : DefEq env ctx (.sort l1) d1 d2 := M.defEqTy_to_defEq hd1 eqD_ty
            have hc2' : IsType env (ctx.push d1) c2 :=
              M.ctxConvDefEqTy (.push (.refl ctx) hd1 eqD') hc2
            have eqC' := (ih r2 (by omega)).1 (ctx.push d1) c1 c2 rem2 hc1 hc2' h
            exact .topPi eqD' eqC' hc2
        | _ => exact fallback h
      | sigma d1 c1 =>
        cases b' with
        | sigma d2 c2 =>
          obtain ⟨_, hta⟩ := isType_small_of_ne M.envClosed ha' (by intro hc; cases hc) (fun _ _ hc => by cases hc)
          obtain ⟨_, htb⟩ := isType_small_of_ne M.envClosed hb' (by intro hc; cases hc) (fun _ _ hc => by cases hc)
          obtain ⟨l1, l2, hd1, hc1, _⟩ := hasType_inv hta
          obtain ⟨_, _, hd2, hc2, _⟩ := hasType_inv htb
          unstepF eqD r2 hr2 rem2 hD h ← h
          cases eqD with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqD_ty := (ih r1 (by omega)).1 ctx d1 d2 ⟨r2, hr2⟩ hd1.isType hd2.isType hD
            have eqD' := M.defEqTy_to_defEq hd1 eqD_ty
            have hc2' := M.ctxConvHasType (.push (.refl ctx) hd1 eqD') hc2
            have eqC_ty := (ih r2 (by omega)).1 (ctx.push d1) c1 c2 rem2 hc1.isType hc2'.isType h
            have eqC' := M.defEqTy_to_defEq hc1 eqC_ty
            have hc2_in_d2 : HasType env (ctx.push d2) c2 (.sort l2) :=
              M.ctxConvHasType (.push (.refl ctx) (defEq_reg M.envClosed eqD').2 (.symm eqD')) (defEq_reg M.envClosed eqC').2
            exact .ofSort (.congSigma eqD' eqC' hc2_in_d2)
        | _ => exact fallback h
      | w d1 c1 =>
        cases b' with
        | w d2 c2 =>
          obtain ⟨_, hta⟩ := isType_small_of_ne M.envClosed ha' (by intro hc; cases hc) (fun _ _ hc => by cases hc)
          obtain ⟨_, htb⟩ := isType_small_of_ne M.envClosed hb' (by intro hc; cases hc) (fun _ _ hc => by cases hc)
          obtain ⟨l1, l2, hd1, hc1, _⟩ := hasType_inv hta
          obtain ⟨_, _, hd2, hc2, _⟩ := hasType_inv htb
          unstepF eqD r2 hr2 rem2 hD h ← h
          cases eqD with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqD_ty := (ih r1 (by omega)).1 ctx d1 d2 ⟨r2, hr2⟩ hd1.isType hd2.isType hD
            have eqD' := M.defEqTy_to_defEq hd1 eqD_ty
            have hc2' := M.ctxConvHasType (.push (.refl ctx) hd1 eqD') hc2
            have eqC_ty := (ih r2 (by omega)).1 (ctx.push d1) c1 c2 rem2 hc1.isType hc2'.isType h
            have eqC' := M.defEqTy_to_defEq hc1 eqC_ty
            have hc2_in_d2 : HasType env (ctx.push d2) c2 (.sort l2) :=
              M.ctxConvHasType (.push (.refl ctx) (defEq_reg M.envClosed eqD').2 (.symm eqD')) (defEq_reg M.envClosed eqC').2
            exact .ofSort (.congW eqD' eqC' hc2_in_d2)
        | _ => exact fallback h
      | sum a1 b1 =>
        cases b' with
        | sum a2 b2 =>
          obtain ⟨_, hta⟩ := isType_small_of_ne M.envClosed ha' (by intro hc; cases hc) (fun _ _ hc => by cases hc)
          obtain ⟨_, htb⟩ := isType_small_of_ne M.envClosed hb' (by intro hc; cases hc) (fun _ _ hc => by cases hc)
          obtain ⟨_, _, ha1, hb1, _⟩ := hasType_inv hta
          obtain ⟨_, _, ha2, hb2, _⟩ := hasType_inv htb
          unstepF eqA r2 hr2 rem2 hA h ← h
          cases eqA with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqA' := M.defEqTy_to_defEq ha1 ((ih r1 (by omega)).1 ctx a1 a2 ⟨r2, hr2⟩ ha1.isType ha2.isType hA)
            have eqB' := M.defEqTy_to_defEq hb1 ((ih r2 (by omega)).1 ctx b1 b2 rem2 hb1.isType hb2.isType h)
            exact .ofSort (.congSum eqA' eqB')
        | _ => exact fallback h
      | id t1 l1 x1 =>
        cases b' with
        | id t2 l2 x2 =>
          obtain ⟨_, hta⟩ := isType_small_of_ne M.envClosed ha' (by intro hc; cases hc) (fun _ _ hc => by cases hc)
          obtain ⟨_, htb⟩ := isType_small_of_ne M.envClosed hb' (by intro hc; cases hc) (fun _ _ hc => by cases hc)
          obtain ⟨_, ht1, hl1, hx1, _⟩ := hasType_inv hta
          obtain ⟨_, ht2, hl2, hx2, _⟩ := hasType_inv htb
          unstepF eqT r2 hr2 rem2 hT h ← h
          cases eqT with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqT_ty := (ih r1 (by omega)).1 ctx t1 t2 ⟨r2, hr2⟩ ht1.isType ht2.isType hT
            have eqT' := M.defEqTy_to_defEq ht1 eqT_ty
            unstepF eqL r3 hr3 rem3 hL h ← h
            cases eqL with
            | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              have eqL' := (ih r2 (by omega)).2.1 ctx l1 l2 t1 ⟨r3, hr3⟩ hl1 (.conv hl2 (.symm eqT_ty)) hL
              have eqX' := (ih r3 (by omega)).2.1 ctx x1 x2 t1 rem3 hx1 (.conv hx2 (.symm eqT_ty)) h
              exact .ofSort (.congId eqT' eqL' eqX')
        | _ => exact fallback h
      | sEq t1 l1 x1 =>
        cases b' with
        | sEq t2 l2 x2 =>
          obtain ⟨_, hta⟩ := isType_small_of_ne M.envClosed ha' (by intro hc; cases hc) (fun _ _ hc => by cases hc)
          obtain ⟨_, htb⟩ := isType_small_of_ne M.envClosed hb' (by intro hc; cases hc) (fun _ _ hc => by cases hc)
          obtain ⟨_, ht1, hl1, hx1, _⟩ := hasType_inv hta
          obtain ⟨_, ht2, hl2, hx2, _⟩ := hasType_inv htb
          unstepF eqT r2 hr2 rem2 hT h ← h
          cases eqT with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqT_ty := (ih r1 (by omega)).1 ctx t1 t2 ⟨r2, hr2⟩ ht1.isType ht2.isType hT
            have eqT' := M.defEqTy_to_defEq ht1 eqT_ty
            unstepF eqL r3 hr3 rem3 hL h ← h
            cases eqL with
            | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              have eqL' := (ih r2 (by omega)).2.1 ctx l1 l2 t1 ⟨r3, hr3⟩ hl1 (.conv hl2 (.symm eqT_ty)) hL
              have eqX' := (ih r3 (by omega)).2.1 ctx x1 x2 t1 rem3 hx1 (.conv hx2 (.symm eqT_ty)) h
              exact .ofSort (.congSEq eqT' eqL' eqX')
        | _ => exact fallback h
      | squash t1 =>
        cases b' with
        | squash t2 =>
          obtain ⟨_, hta⟩ := isType_small_of_ne M.envClosed ha' (by intro hc; cases hc) (fun _ _ hc => by cases hc)
          obtain ⟨_, htb⟩ := isType_small_of_ne M.envClosed hb' (by intro hc; cases hc) (fun _ _ hc => by cases hc)
          obtain ⟨_, ht1, _⟩ := hasType_inv hta
          obtain ⟨_, ht2, _⟩ := hasType_inv htb
          exact .ofSort (.congSquash (M.defEqTy_to_defEq ht1 ((ih r1 (by omega)).1 ctx t1 t2 rem1 ht1.isType ht2.isType h)))
        | _ => exact fallback h
      | wf l1 s1 n1 =>
        cases b' with
        | wf l2 s2 n2 =>
          by_cases hl : l1 = l2
          · subst hl
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨_, hta⟩ := isType_small_of_ne M.envClosed ha' (by intro hc; cases hc) (fun _ _ hc => by cases hc)
            obtain ⟨_, htb⟩ := isType_small_of_ne M.envClosed hb' (by intro hc; cases hc) (fun _ _ hc => by cases hc)
            obtain ⟨hlne, hs1, hn1, _⟩ := hasType_inv hta
            obtain ⟨_, hs2, hn2, _⟩ := hasType_inv htb
            unstepF eqS r2 hr2 rem2 hS h ← h
            cases eqS with
            | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              have eqS' := M.defEqTy_to_defEq hs1 ((ih r1 (by omega)).1 ctx s1 s2 ⟨r2, hr2⟩ hs1.isType hs2.isType hS)
              have hn2' := M.ctxConvHasType (.push (.refl ctx) hs1 eqS') hn2
              have eqN' := (ih r2 (by omega)).2.1 (ctx.push s1) n1 n2 .nat rem2 hn1 hn2' h
              exact .ofSort (.congWf hlne eqS' eqN' hn2)
          · have hne : (l1 != l2) = true := bne_iff_ne.mpr hl
            simp only [hne, ↓reduceIte] at h
            cases okFuel_ok h
        | _ => exact fallback h
      | var _ | const _ | lam _ _ | app _ _ | pair _ _ _ _ | fst _ | snd _
      | triv _ | elimEmpty _ _ | inl _ _ _ | inr _ _ _ | case _ _ _ _
      | zero | natLit _ | succ _ | elimNat _ _ _ _ | refl _ _ | j _ _ _
      | sRefl _ _ | elimSEmpty _ _ | mkSquash _ _ | elimSquash _ _ _
      | unsquashEmpty _ | sup _ _ _ _ | elimW _ _ _ | supf _ _ _ _ _ | elimWf _ _ _ =>
        exact fallback h

-- ---- Step 2: isDefEq ----

private theorem step_isDefEq {env : Env} (M : SoundnessMeta env) {fuel' : Nat}
    (ih : ∀ f, f < fuel' + 1 → SoundAt env f)
    (ctx : Ctx) (a b ty : Expr) (rem : { r : Nat // r ≤ fuel' + 1 })
    (ha : HasType env ctx a ty) (hb : HasType env ctx b ty)
    (h : isDefEq env ctx a b ty (fuel' + 1) = .ok (true, rem)) :
    DefEq env ctx ty a b := by
  unfold isDefEq at h
  by_cases hsl : sameExpr a b = true
  · rw [sameExpr_eq hsl]; exact .refl hb
  · simp only [hsl, Bool.false_eq_true, ↓reduceIte] at h
    unstepF tyW r1 hr1 rem1 htyW h ← h
    have redTy := whnf_sound env true fuel' ty tyW ⟨r1, hr1⟩ htyW
    have hTyEq : DefEqTy env ctx ty tyW := M.reduces_to_defEqTy (M.validity ha) redTy
    have haW : HasType env ctx a tyW := .conv ha hTyEq
    have hbW : HasType env ctx b tyW := .conv hb hTyEq
    suffices hW : DefEq env ctx tyW a b from .conv hW (.symm hTyEq)
    -- Helper for the non-eta / positive / neutral branch
    have positiveBranch :
        (match reduceForEq env ctx a b r1 with
         | .error err => Except.error err
         | .ok (red, ⟨r2, hr2⟩) =>
           liftRes
             (match red with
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
                      let pred := if n == 1 then Expr.zero else Expr.natLit (n - 1)
                      isDefEq env ctx pred y tyW r2
                    else okFuel false r2
                  | _, _ =>
                    match eqNeutral env ctx a b r2 with
                    | .error err => Except.error err
                    | .ok (ne, ⟨r3, hr3⟩) => liftRes (okFuel ne.isSome r3) (by omega)
                | .sum lTy rTy =>
                  match a, b with
                  | .inl _ _ x, .inl _ _ y => isDefEq env ctx x y lTy r2
                  | .inr _ _ x, .inr _ _ y => isDefEq env ctx x y rTy r2
                  | _, _ =>
                    match eqNeutral env ctx a b r2 with
                    | .error err => Except.error err
                    | .ok (ne, ⟨r3, hr3⟩) => liftRes (okFuel ne.isSome r3) (by omega)
                | .id elemTy _ _ =>
                  match a, b with
                  | .refl _ x, .refl _ y => isDefEq env ctx x y elemTy r2
                  | _, _ =>
                    match eqNeutral env ctx a b r2 with
                    | .error err => Except.error err
                    | .ok (ne, ⟨r3, hr3⟩) => liftRes (okFuel ne.isSome r3) (by omega)
                | .w shape pos =>
                  match a, b with
                  | .sup _ _ a1 f1, .sup _ _ a2 f2 =>
                    match isDefEq env ctx a1 a2 shape r2 with
                    | .error err => Except.error err
                    | .ok (eqA, ⟨r3, hr3⟩) =>
                      liftRes
                        (if !eqA then okFuel false r3
                         else isDefEq env ctx f1 f2 (.pi (subst pos a1) (lift tyW 1 0)) r3)
                        (by omega)
                  | _, _ =>
                    match eqNeutral env ctx a b r2 with
                    | .error err => Except.error err
                    | .ok (ne, ⟨r3, hr3⟩) => liftRes (okFuel ne.isSome r3) (by omega)
                | .wf l shape arity =>
                  match a, b with
                  | .supf _ _ _ a1 cs1, .supf _ _ _ a2 cs2 =>
                    match isDefEq env ctx a1 a2 shape r2 with
                    | .error err => Except.error err
                    | .ok (eqA, ⟨r3, hr3⟩) =>
                      liftRes
                        (if !eqA then okFuel false r3
                         else isDefEq env ctx cs1 cs2 (mkVec l tyW (subst arity a1)) r3)
                        (by omega)
                  | _, _ =>
                    match eqNeutral env ctx a b r2 with
                    | .error err => Except.error err
                    | .ok (ne, ⟨r3, hr3⟩) => liftRes (okFuel ne.isSome r3) (by omega)
                | _ =>
                  match eqNeutral env ctx a b r2 with
                  | .error err => Except.error err
                  | .ok (ne, ⟨r3, hr3⟩) => liftRes (okFuel ne.isSome r3) (by omega))
             (by omega)) = .ok (true, rem1) →
        DefEq env ctx tyW a b := by
      intro hp
      unstepF red r2 hr2 rem2 hred hp ← hp
      have ihRed := (ih r1 (by omega)).2.2.2.2.1 ctx a b red ⟨r2, hr2⟩ hred
      cases red with
      | none => exact ihRed.2 tyW haW hbW
      | some ab =>
        rcases ab with ⟨a', b'⟩
        rcases ihRed with ⟨redA, redB⟩
        have hA_eq := M.reduces_to_defEq haW redA
        have hB_eq := M.reduces_to_defEq hbW redB
        have ha' : HasType env ctx a' tyW := (defEq_reg M.envClosed hA_eq).2
        have hb' : HasType env ctx b' tyW := (defEq_reg M.envClosed hB_eq).2
        suffices hMid : DefEq env ctx tyW a' b' from .trans hA_eq (.trans hMid (.symm hB_eq))
        have neutralFallback :
            (match eqNeutral env ctx a' b' r2 with
             | .error err => Except.error err
             | .ok (ne, ⟨r3, hr3⟩) => liftRes (okFuel ne.isSome r3) (by omega)) = .ok (true, rem2) →
            DefEq env ctx tyW a' b' := by
          intro hf
          unstepF ne r3 hr3 rem3 hne hok ← hf
          cases ne with
          | none => cases okFuel_ok hok
          | some t =>
            obtain ⟨heq, haT, _⟩ := (ih r2 (by omega)).2.2.2.2.2.2.1 ctx a' b' t ⟨r3, hr3⟩ ⟨_, ha'⟩ ⟨_, hb'⟩ hne
            exact .conv heq (M.typeUniqueness haT ha')
        have hwf := hasType_ctxWF ha'
        cases tyW with
        | nat =>
          dsimp only at hp
          have natLitSuccCase : ∀ (n : UInt64) (y : Expr),
              HasType env ctx (.succ y) .nat →
              (if n > 0 then isDefEq env ctx (if n == 1 then .zero else .natLit (n - 1)) y .nat r2
               else okFuel false r2) = .ok (true, rem2) →
              DefEq env ctx .nat (.natLit n) (.succ y) := by
            intro n y hy hns
            by_cases hgt : n > 0
            · simp only [hgt, ↓reduceIte] at hns
              have hn0 : n ≠ 0 := by
                intro h0; subst h0; exact absurd hgt (by decide)
              have hpredTy : HasType env ctx (if n == 1 then .zero else .natLit (n - 1)) .nat := by
                split
                · exact .zero hwf
                · exact .natLit hwf
              obtain ⟨hy', _⟩ := hasType_inv hy
              have hpy := (ih r2 (by omega)).2.1 ctx _ y .nat rem2 hpredTy hy' hns
              exact .trans (.natLitSucc hn0 hwf) (.congSucc hpy)
            · simp only [hgt, ↓reduceIte] at hns
              cases okFuel_ok hns
          split at hp
          · exact .refl ha'
          · exact .symm (.natLitZero hwf)
          · exact .natLitZero hwf
          · have hxy : _ = _ := beq_iff_eq.mp (okFuel_ok hp)
            subst hxy; exact .refl ha'
          · obtain ⟨hx, _⟩ := hasType_inv ha'
            obtain ⟨hy, _⟩ := hasType_inv hb'
            exact .congSucc ((ih r2 (by omega)).2.1 ctx _ _ .nat rem2 hx hy hp)
          · exact natLitSuccCase _ _ hb' hp
          · exact .symm (natLitSuccCase _ _ ha' hp)
          · exact neutralFallback hp
        | sum lTy rTy =>
          cases a' with
          | inl a1 b1 x =>
            cases b' with
            | inl a2 b2 y =>
              obtain ⟨_, _, ha1T, hb1T, hx, hda⟩ := hasType_inv ha'
              obtain ⟨_, _, ha2T, hb2T, hy, hdb⟩ := hasType_inv hb'
              have ⟨⟨_, eqL1⟩, _⟩ := M.sumInj (hda.toDefEqTy (HasType.sum ha1T hb1T).isType)
              have ⟨⟨_, eqL2⟩, _⟩ := M.sumInj (hdb.toDefEqTy (HasType.sum ha2T hb2T).isType)
              have hxy := (ih r2 (by omega)).2.1 ctx x y lTy rem2 (.conv hx (.ofSort eqL1)) (.conv hy (.ofSort eqL2)) hp
              exact .congInl hxy ha' hb'
            | _ => exact neutralFallback hp
          | inr a1 b1 x =>
            cases b' with
            | inr a2 b2 y =>
              obtain ⟨_, _, ha1T, hb1T, hx, hda⟩ := hasType_inv ha'
              obtain ⟨_, _, ha2T, hb2T, hy, hdb⟩ := hasType_inv hb'
              have ⟨_, ⟨_, eqR1⟩⟩ := M.sumInj (hda.toDefEqTy (HasType.sum ha1T hb1T).isType)
              have ⟨_, ⟨_, eqR2⟩⟩ := M.sumInj (hdb.toDefEqTy (HasType.sum ha2T hb2T).isType)
              have hxy := (ih r2 (by omega)).2.1 ctx x y rTy rem2 (.conv hx (.ofSort eqR1)) (.conv hy (.ofSort eqR2)) hp
              exact .congInr hxy ha' hb'
            | _ => exact neutralFallback hp
          | _ => exact neutralFallback hp
        | id elemTy lhs rhs =>
          cases a' with
          | refl t1 x =>
            cases b' with
            | refl t2 y =>
              obtain ⟨_, ht1, hx, hda⟩ := hasType_inv ha'
              obtain ⟨_, ht2, hy, hdb⟩ := hasType_inv hb'
              have ⟨_, eqT1, _, _⟩ := M.idInj (hda.toDefEqTy (HasType.id ht1 hx hx).isType)
              have ⟨_, eqT2, _, _⟩ := M.idInj (hdb.toDefEqTy (HasType.id ht2 hy hy).isType)
              have hxy := (ih r2 (by omega)).2.1 ctx x y elemTy rem2 (.conv hx (.ofSort eqT1)) (.conv hy (.ofSort eqT2)) hp
              exact .congRefl hxy ha' hb'
            | _ => exact neutralFallback hp
          | _ => exact neutralFallback hp
        | w shape pos =>
          cases a' with
          | sup s1 p1 a1 f1 =>
            cases b' with
            | sup s2 p2 a2 f2 =>
              obtain ⟨_, _, hs1T, hp1T, ha1, hf1, hda⟩ := hasType_inv ha'
              obtain ⟨_, _, hs2T, hp2T, ha2, hf2, hdb⟩ := hasType_inv hb'
              have hdaDef : DefEqTy env ctx (.w s1 p1) (.w shape pos) := hda.toDefEqTy (HasType.w hs1T hp1T).isType
              have hdbDef : DefEqTy env ctx (.w s2 p2) (.w shape pos) := hdb.toDefEqTy (HasType.w hs2T hp2T).isType
              have ⟨⟨_, eqS1⟩, ⟨l2a, eqP1⟩⟩ := M.wInj hdaDef
              have ⟨⟨_, eqS2⟩, ⟨l2b, eqP2⟩⟩ := M.wInj hdbDef
              unstepF eqA r3 hr3 rem3 hA hp ← hp
              cases eqA with
              | false => simp only [Bool.not_false, ↓reduceIte] at hp; cases okFuel_ok hp
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
                have eqA' := (ih r2 (by omega)).2.1 ctx a1 a2 shape ⟨r3, hr3⟩
                  (.conv ha1 (.ofSort eqS1)) (.conv ha2 (.ofSort eqS2)) hA
                obtain ⟨_, hWWT⟩ := isType_small_of_ne M.envClosed (M.validity ha') (by intro hc; cases hc) (fun _ _ hc => by cases hc)
                obtain ⟨_, _, hshWT, hposWT, _⟩ := hasType_inv hWWT
                have eqDom1 : DefEq env ctx (.sort l2a) (subst p1 a1) (subst pos a1) :=
                  subst_defEq M.envClosed eqP1 ha1
                have eqDom2_a : DefEq env ctx (.sort l2b) (subst p2 a2) (subst pos a2) :=
                  subst_defEq M.envClosed eqP2 ha2
                have eqDom2_b : DefEq env ctx (.sort _) (subst pos a2) (subst pos a1) :=
                  substValCong_sort M.envClosed (.conv ha2 (.ofSort eqS2)) (.conv ha1 (.ofSort eqS1)) (.symm eqA') hposWT
                have eqDom2 : DefEq env ctx (.sort l2b) (subst p2 a2) (subst pos a1) :=
                  .trans eqDom2_a (M.defEqTy_to_defEq (defEq_reg M.envClosed eqDom2_a).2 (.ofSort eqDom2_b))
                have hwfD1 : CtxWF env (ctx.push (subst p1 a1)) := .cons hwf (defEq_reg M.envClosed eqDom1).1
                have hwfD2 : CtxWF env (ctx.push (subst p2 a2)) := .cons hwf (defEq_reg M.envClosed eqDom2).1
                have hwfD0 : CtxWF env (ctx.push (subst pos a1)) := .cons hwf (defEq_reg M.envClosed eqDom1).2
                have hf1Ty : DefEqTy env ctx (.pi (subst p1 a1) (lift (.w s1 p1) 1 0))
                    (.pi (subst pos a1) (lift (.w shape pos) 1 0)) :=
                  .topPi eqDom1 (M.liftCongTy (M.ext1 ctx _) hwfD1 hdaDef)
                    (M.liftCongTy (M.ext1 ctx _) hwfD0 hdaDef.isType_right)
                have hf2Ty : DefEqTy env ctx (.pi (subst p2 a2) (lift (.w s2 p2) 1 0))
                    (.pi (subst pos a1) (lift (.w shape pos) 1 0)) :=
                  .topPi eqDom2 (M.liftCongTy (M.ext1 ctx _) hwfD2 hdbDef)
                    (M.liftCongTy (M.ext1 ctx _) hwfD0 hdbDef.isType_right)
                have eqF' := (ih r3 (by omega)).2.1 ctx f1 f2
                  (.pi (subst pos a1) (lift (.w shape pos) 1 0)) rem3
                  (.conv hf1 hf1Ty) (.conv hf2 hf2Ty) hp
                exact .congSup eqA' eqF' ha' hb'
            | _ => exact neutralFallback hp
          | _ => exact neutralFallback hp
        | wf l shape arity =>
          cases a' with
          | supf l1 s1 n1 a1 cs1 =>
            cases b' with
            | supf l2 s2 n2 a2 cs2 =>
              obtain ⟨hl1ne, hs1T, hn1T, ha1, hcs1, hda⟩ := hasType_inv ha'
              obtain ⟨hl2ne, hs2T, hn2T, ha2, hcs2, hdb⟩ := hasType_inv hb'
              have hdaDef : DefEqTy env ctx (.wf l1 s1 n1) (.wf l shape arity) :=
                hda.toDefEqTy (HasType.wf hl1ne hs1T hn1T).isType
              have hdbDef : DefEqTy env ctx (.wf l2 s2 n2) (.wf l shape arity) :=
                hdb.toDefEqTy (HasType.wf hl2ne hs2T hn2T).isType
              have ⟨hl1, eqS1, eqN1⟩ := M.wfInjFull hdaDef
              have ⟨hl2, eqS2, eqN2⟩ := M.wfInjFull hdbDef
              subst l1; subst l2
              unstepF eqA r3 hr3 rem3 hA hp ← hp
              cases eqA with
              | false => simp only [Bool.not_false, ↓reduceIte] at hp; cases okFuel_ok hp
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
                have eqA' := (ih r2 (by omega)).2.1 ctx a1 a2 shape ⟨r3, hr3⟩
                  (.conv ha1 (.ofSort eqS1)) (.conv ha2 (.ofSort eqS2)) hA
                obtain ⟨_, hWfWT⟩ := isType_small_of_ne M.envClosed (M.validity ha') (by intro hc; cases hc) (fun _ _ hc => by cases hc)
                obtain ⟨_, _, harWT, _⟩ := hasType_inv hWfWT
                have hdaSmall := M.defEqTy_to_defEq (.wf hl1ne hs1T hn1T) hdaDef
                have hdbSmall := M.defEqTy_to_defEq (.wf hl2ne hs2T hn2T) hdbDef
                have eqN1a : DefEq env ctx .nat (subst n1 a1) (subst arity a1) :=
                  subst_defEq M.envClosed eqN1 ha1
                have eqN2a : DefEq env ctx .nat (subst n2 a2) (subst arity a1) :=
                  .trans (subst_defEq M.envClosed eqN2 ha2)
                    (substValCong_nat M.envClosed (.conv ha2 (.ofSort eqS2)) (.conv ha1 (.ofSort eqS1)) (.symm eqA') harWT)
                have hcs1Ty : DefEq env ctx (.sort l) (mkVec l (.wf l s1 n1) (subst n1 a1))
                    (mkVec l (.wf l shape arity) (subst arity a1)) :=
                  M.defEq_mkVec hl1ne hdaSmall eqN1a
                have hcs2Ty : DefEq env ctx (.sort l) (mkVec l (.wf l s2 n2) (subst n2 a2))
                    (mkVec l (.wf l shape arity) (subst arity a1)) :=
                  M.defEq_mkVec hl2ne hdbSmall eqN2a
                have eqCs' := (ih r3 (by omega)).2.1 ctx cs1 cs2
                  (mkVec l (.wf l shape arity) (subst arity a1)) rem3
                  (.conv hcs1 (.ofSort hcs1Ty)) (.conv hcs2 (.ofSort hcs2Ty)) hp
                exact .congSupf eqA' eqCs' ha' hb'
            | _ => exact neutralFallback hp
          | _ => exact neutralFallback hp
        | _ => exact neutralFallback hp
    cases tyW with
    | unit l => exact .unitEta haW hbW
    | sEq t x y => exact .sEqIrr haW hbW
    | sEmpty l => exact .sEmptyIrr haW hbW
    | squash t => exact .squashIrr haW hbW
    | sort l => exact M.defEqTy_to_defEq haW ((ih r1 (by omega)).1 ctx a b rem1 haW.isType hbW.isType h)
    | pi dom cod =>
      unstepF m r2 hr2 rem2 hm h ← h
      have ihM := (ih r1 (by omega)).2.2.1 ctx a b m ⟨r2, hr2⟩ hm
      cases m with
      | none => exact ihM.2 (.pi dom cod) haW hbW
      | some ab =>
        rcases ab with ⟨a0, b0⟩
        rcases ihM with ⟨redA, redB⟩
        have hA_eq := M.reduces_to_defEq haW redA
        have hB_eq := M.reduces_to_defEq hbW redB
        have ha0 : HasType env ctx a0 (.pi dom cod) := (defEq_reg M.envClosed hA_eq).2
        have hb0 : HasType env ctx b0 (.pi dom cod) := (defEq_reg M.envClosed hB_eq).2
        have ⟨⟨l1, hdomEq⟩, _⟩ := M.piInj (M.validity ha0)
        have hdomT := (defEq_reg M.envClosed hdomEq).1
        have hwfD : CtxWF env (ctx.push dom) := .cons (hasType_ctxWF ha0) hdomT
        have hAppType : ∀ f, HasType env ctx f (.pi dom cod) →
            HasType env (ctx.push dom) (.app (lift f 1 0) (.var 0)) cod := by
          intro f hf
          have hfw : HasType env (ctx.push dom) (lift f 1 0)
              (.pi (lift dom 1 0) (lift cod 1 1)) := by
            simpa [lift] using M.weaken (M.ext1 ctx dom) hwfD hf
          have happ := HasType.app hfw (hasType_var0 ctx dom hwfD)
          rwa [etaCancel_uncond cod] at happ
        have hBranch : ∀ f, HasType env ctx f (.pi dom cod) →
            let body := match f with | .lam _ bd => bd | _ => .app (lift f 1 0) (.var 0)
            HasType env (ctx.push dom) body cod ∧
            DefEq env (ctx.push dom) cod (.app (lift f 1 0) (.var 0)) body := by
          intro f hf
          have happ := hAppType f hf
          cases f with
          | lam d bd =>
            dsimp only
            have hstep : Step env (.app (lift (.lam d bd) 1 0) (.var 0))
                (subst (lift bd 1 1) (.var 0)) := by
              simpa [lift] using Step.betaApp (env := env) (dom := lift d 1 0) (body := lift bd 1 1) (arg := .var 0)
            have hdeq : DefEq env (ctx.push dom) cod (.app (lift (.lam d bd) 1 0) (.var 0))
                (subst (lift bd 1 1) (.var 0)) := M.step_to_defEq happ hstep
            rw [etaCancel_uncond bd] at hdeq
            exact ⟨(defEq_reg M.envClosed hdeq).2, hdeq⟩
          | var _ | const _ | sort _ | pi _ _ | app _ _ | sigma _ _ | pair _ _ _ _
          | fst _ | snd _ | unit _ | triv _ | empty _ | elimEmpty _ _ | sum _ _
          | inl _ _ _ | inr _ _ _ | case _ _ _ _ | nat | zero | natLit _ | succ _
          | elimNat _ _ _ _ | id _ _ _ | refl _ _ | j _ _ _ | sEq _ _ _ | sRefl _ _
          | sEmpty _ | elimSEmpty _ _ | squash _ | mkSquash _ _ | elimSquash _ _ _
          | unsquashEmpty _ | w _ _ | sup _ _ _ _ | elimW _ _ _ | wf _ _ _
          | supf _ _ _ _ _ | elimWf _ _ _ =>
            exact ⟨happ, .refl happ⟩
        have ⟨hlhsT, hlhsEq⟩ := hBranch a0 ha0
        have ⟨hrhsT, hrhsEq⟩ := hBranch b0 hb0
        have heqBody := (ih r2 (by omega)).2.1 (ctx.push dom) _ _ cod rem2 hlhsT hrhsT h
        have heqApp : DefEq env (ctx.push dom) cod (.app (lift a0 1 0) (.var 0))
            (.app (lift b0 1 0) (.var 0)) :=
          .trans hlhsEq (.trans heqBody (.symm hrhsEq))
        exact .trans hA_eq (.trans (.piEta hdomT ha0 hb0 heqApp) (.symm hB_eq))
    | sigma fstTy sndTy =>
      unstepF m r2 hr2 rem2 hm h ← h
      have ihM := (ih r1 (by omega)).2.2.1 ctx a b m ⟨r2, hr2⟩ hm
      cases m with
      | none => exact ihM.2 (.sigma fstTy sndTy) haW hbW
      | some ab =>
        rcases ab with ⟨a0, b0⟩
        rcases ihM with ⟨redA, redB⟩
        have hA_eq := M.reduces_to_defEq haW redA
        have hB_eq := M.reduces_to_defEq hbW redB
        have ha0 : HasType env ctx a0 (.sigma fstTy sndTy) := (defEq_reg M.envClosed hA_eq).2
        have hb0 : HasType env ctx b0 (.sigma fstTy sndTy) := (defEq_reg M.envClosed hB_eq).2
        have ⟨⟨_, hfstEq⟩, ⟨_, hsndEq⟩⟩ := M.sigmaInj (M.validity ha0)
        have hfstT := (defEq_reg M.envClosed hfstEq).1
        have hsndT := (defEq_reg M.envClosed hsndEq).1
        have hFstBranch : ∀ p, HasType env ctx p (.sigma fstTy sndTy) →
            let fp := match p with | .pair _ _ x _ => x | _ => .fst p
            HasType env ctx fp fstTy ∧ DefEq env ctx fstTy (.fst p) fp := by
          intro p hp
          cases p with
          | pair aT bT x y =>
            dsimp only
            have hdeq := M.step_to_defEq (.fst hp) .betaFst
            exact ⟨(defEq_reg M.envClosed hdeq).2, hdeq⟩
          | var _ | const _ | sort _ | pi _ _ | lam _ _ | app _ _ | sigma _ _
          | fst _ | snd _ | unit _ | triv _ | empty _ | elimEmpty _ _ | sum _ _
          | inl _ _ _ | inr _ _ _ | case _ _ _ _ | nat | zero | natLit _ | succ _
          | elimNat _ _ _ _ | id _ _ _ | refl _ _ | j _ _ _ | sEq _ _ _ | sRefl _ _
          | sEmpty _ | elimSEmpty _ _ | squash _ | mkSquash _ _ | elimSquash _ _ _
          | unsquashEmpty _ | w _ _ | sup _ _ _ _ | elimW _ _ _ | wf _ _ _
          | supf _ _ _ _ _ | elimWf _ _ _ =>
            exact ⟨.fst hp, .refl (.fst hp)⟩
        have hSndBranch : ∀ p, HasType env ctx p (.sigma fstTy sndTy) →
            let fp := match p with | .pair _ _ x _ => x | _ => .fst p
            let sp := match p with | .pair _ _ _ y => y | _ => .snd p
            HasType env ctx sp (subst sndTy fp) ∧ DefEq env ctx (subst sndTy (.fst p)) (.snd p) sp := by
          intro p hp
          cases p with
          | pair aT bT x y =>
            dsimp only
            have hdeq := M.step_to_defEq (.snd hp) .betaSnd
            have hbf := M.step_to_defEq (.fst hp) .betaFst
            have hconv : DefEqTy env ctx (subst sndTy (.fst (.pair aT bT x y))) (subst sndTy x) :=
              .ofSort (substValCong_sort M.envClosed (.fst hp) (defEq_reg M.envClosed hbf).2 hbf hsndT)
            exact ⟨.conv (defEq_reg M.envClosed hdeq).2 hconv, hdeq⟩
          | var _ | const _ | sort _ | pi _ _ | lam _ _ | app _ _ | sigma _ _
          | fst _ | snd _ | unit _ | triv _ | empty _ | elimEmpty _ _ | sum _ _
          | inl _ _ _ | inr _ _ _ | case _ _ _ _ | nat | zero | natLit _ | succ _
          | elimNat _ _ _ _ | id _ _ _ | refl _ _ | j _ _ _ | sEq _ _ _ | sRefl _ _
          | sEmpty _ | elimSEmpty _ _ | squash _ | mkSquash _ _ | elimSquash _ _ _
          | unsquashEmpty _ | w _ _ | sup _ _ _ _ | elimW _ _ _ | wf _ _ _
          | supf _ _ _ _ _ | elimWf _ _ _ =>
            exact ⟨.snd hp, .refl (.snd hp)⟩
        have ⟨hfaT, hfaEq⟩ := hFstBranch a0 ha0
        have ⟨hfbT, hfbEq⟩ := hFstBranch b0 hb0
        have ⟨hsaT, hsaEq⟩ := hSndBranch a0 ha0
        have ⟨hsbT, hsbEq⟩ := hSndBranch b0 hb0
        unstepF eqF r3 hr3 rem3 hF h ← h
        cases eqF with
        | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          have eqF' := (ih r2 (by omega)).2.1 ctx _ _ fstTy ⟨r3, hr3⟩ hfaT hfbT hF
          have hsbT' : HasType env ctx _ (subst sndTy _) :=
            .conv hsbT (.ofSort (substValCong_sort M.envClosed hfbT hfaT (.symm eqF') hsndT))
          have eqS' := (ih r3 (by omega)).2.1 ctx _ _ _ rem3 hsaT hsbT' h
          have hFstEq : DefEq env ctx fstTy (.fst a0) (.fst b0) := .trans hfaEq (.trans eqF' (.symm hfbEq))
          have hfaConv : DefEqTy env ctx (subst sndTy _) (subst sndTy (.fst a0)) :=
            .ofSort (substValCong_sort M.envClosed hfaT (.fst ha0) (.symm hfaEq) hsndT)
          have hfbConv : DefEqTy env ctx (subst sndTy (.fst b0)) (subst sndTy (.fst a0)) :=
            .ofSort (substValCong_sort M.envClosed (.fst hb0) (.fst ha0) (.symm hFstEq) hsndT)
          have hSndEq : DefEq env ctx (subst sndTy (.fst a0)) (.snd a0) (.snd b0) :=
            .trans hsaEq (.trans (.conv eqS' hfaConv) (.symm (.conv hsbEq hfbConv)))
          exact .trans hA_eq (.trans (.sigmaEta hfstT hsndT ha0 hb0 hFstEq hSndEq) (.symm hB_eq))
    | var _ | const _ | lam _ _ | app _ _ | pair _ _ _ _ | fst _ | snd _
    | triv _ | empty _ | elimEmpty _ _ | sum _ _ | inl _ _ _ | inr _ _ _ | case _ _ _ _
    | nat | zero | natLit _ | succ _ | elimNat _ _ _ _ | id _ _ _ | refl _ _ | j _ _ _
    | sRefl _ _ | elimSEmpty _ _ | mkSquash _ _ | elimSquash _ _ _
    | unsquashEmpty _ | w _ _ | sup _ _ _ _ | elimW _ _ _ | wf _ _ _
    | supf _ _ _ _ _ | elimWf _ _ _ =>
      exact positiveBranch h

-- ---- Step 3 & 4: tryMeetBeforeEta, tryMeetLoop ----

private theorem step_tryMeetBeforeEta {env : Env} (M : SoundnessMeta env) {fuel' : Nat}
    (ih : ∀ f, f < fuel' + 1 → SoundAt env f)
    (ctx : Ctx) (a b : Expr) (res : Option (Expr × Expr)) (rem : { r : Nat // r ≤ fuel' + 1 }) :
    tryMeetBeforeEta env ctx a b (fuel' + 1) = .ok (res, rem) →
    match res with
    | none => SameOrEq env ctx a b
    | some (a', b') => Reduces env a a' ∧ Reduces env b b' := by
  intro h
  unfold tryMeetBeforeEta at h
  unstepF a0 r1 hr1 rem1 ha0 h ← h
  unstepF b0 r2 hr2 rem2 hb0 h ← h
  have redA := whnf_sound env false fuel' a a0 ⟨r1, hr1⟩ ha0
  have redB := whnf_sound env false r1 b b0 ⟨r2, hr2⟩ hb0
  have ihLoop := (ih r2 (by omega)).2.2.2.1 ctx a0 b0 res rem2 h
  cases res with
  | none => exact sameOrEq_red M redA redB ihLoop
  | some ab => exact ⟨redA.trans ihLoop.1, redB.trans ihLoop.2⟩

private theorem step_tryMeetLoop {env : Env} (M : SoundnessMeta env) {fuel' : Nat}
    (ih : ∀ f, f < fuel' + 1 → SoundAt env f)
    (ctx : Ctx) (a b : Expr) (res : Option (Expr × Expr)) (rem : { r : Nat // r ≤ fuel' + 1 }) :
    tryMeetLoop env ctx a b (fuel' + 1) = .ok (res, rem) →
    match res with
    | none => SameOrEq env ctx a b
    | some (a', b') => Reduces env a a' ∧ Reduces env b b' := by
  intro h
  unfold tryMeetLoop at h
  by_cases hsl : sameExpr a b = true
  · simp only [hsl, ↓reduceIte] at h
    have hres := okFuel_ok h; subst hres
    rw [sameExpr_eq hsl]; exact sameOrEq_refl
  · simp only [hsl, Bool.false_eq_true, ↓reduceIte] at h
    cases hda : deltaHead env a with
    | none =>
      cases hdb : deltaHead env b with
      | none =>
        simp only [hda, hdb] at h
        by_cases hni : (!isEtaIntro a && !isEtaIntro b) = true
        · simp only [hni, ↓reduceIte] at h
          unstepF ne r1 hr1 rem1 hne h ← h
          cases ne with
          | some ty =>
            simp only [Option.isSome_some, ↓reduceIte] at h
            have hres := okFuel_ok h; subst hres
            exact sameOrEq_of_eqNeutral M (eqNeutral_some_ne hne)
              (fun ha hb => ⟨ty, (ih fuel' (by omega)).2.2.2.2.2.2.1 ctx a b ty ⟨r1, hr1⟩ ha hb hne⟩)
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
            have hres := okFuel_ok h; subst hres
            exact ⟨.refl _, .refl _⟩
        · simp only [hni, Bool.false_eq_true, ↓reduceIte] at h
          have hres := okFuel_ok h; subst hres
          exact ⟨.refl _, .refl _⟩
      | some cb =>
        simp only [hda, hdb] at h
        by_cases hni : (!isEtaIntro a) = true
        · simp only [hni, ↓reduceIte] at h
          cases hunf : unfoldHeadOnce env b with
          | none =>
            simp only [hunf] at h
            have hres := okFuel_ok h; subst hres
            exact ⟨.refl _, .refl _⟩
          | some bNext =>
            simp only [hunf] at h
            unstepF b1 r1 hr1 rem1 hb1 h ← h
            have redB : Reduces env b b1 :=
              .step (unfoldHeadOnce_sound env hunf) (whnf_sound env false fuel' bNext b1 ⟨r1, hr1⟩ hb1)
            have ihRec := (ih r1 (by omega)).2.2.2.1 ctx a b1 res rem1 h
            cases res with
            | none => exact sameOrEq_red M (.refl _) redB ihRec
            | some ab => exact ⟨ihRec.1, redB.trans ihRec.2⟩
        · simp only [hni, Bool.false_eq_true, ↓reduceIte] at h
          have hres := okFuel_ok h; subst hres
          exact ⟨.refl _, .refl _⟩
    | some ca =>
      cases hdb : deltaHead env b with
      | none =>
        simp only [hda, hdb] at h
        by_cases hni : (!isEtaIntro b) = true
        · simp only [hni, ↓reduceIte] at h
          cases hunf : unfoldHeadOnce env a with
          | none =>
            simp only [hunf] at h
            have hres := okFuel_ok h; subst hres
            exact ⟨.refl _, .refl _⟩
          | some aNext =>
            simp only [hunf] at h
            unstepF a1 r1 hr1 rem1 ha1 h ← h
            have redA : Reduces env a a1 :=
              .step (unfoldHeadOnce_sound env hunf) (whnf_sound env false fuel' aNext a1 ⟨r1, hr1⟩ ha1)
            have ihRec := (ih r1 (by omega)).2.2.2.1 ctx a1 b res rem1 h
            cases res with
            | none => exact sameOrEq_red M redA (.refl _) ihRec
            | some ab => exact ⟨redA.trans ihRec.1, ihRec.2⟩
        · simp only [hni, Bool.false_eq_true, ↓reduceIte] at h
          have hres := okFuel_ok h; subst hres
          exact ⟨.refl _, .refl _⟩
      | some cb =>
        simp only [hda, hdb] at h
        by_cases hcab : ca == cb
        · simp only [hcab, ↓reduceIte] at h
          unstepF ne r1 hr1 rem1 hne h ← h
          cases ne with
          | some ty =>
            simp only [Option.isSome_some, ↓reduceIte] at h
            have hres := okFuel_ok h; subst hres
            exact sameOrEq_of_eqNeutral M (eqNeutral_some_ne hne)
              (fun ha hb => ⟨ty, (ih fuel' (by omega)).2.2.2.2.2.2.1 ctx a b ty ⟨r1, hr1⟩ ha hb hne⟩)
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
            cases hunfa : unfoldHeadOnce env a with
            | none =>
              simp only [hunfa] at h
              have hres := okFuel_ok h; subst hres
              exact ⟨.refl _, .refl _⟩
            | some aNext =>
              cases hunfb : unfoldHeadOnce env b with
              | none =>
                simp only [hunfa, hunfb] at h
                have hres := okFuel_ok h; subst hres
                exact ⟨.refl _, .refl _⟩
              | some bNext =>
                simp only [hunfa, hunfb] at h
                unstepF a1 r2 hr2 rem2 ha1 h ← h
                unstepF b1 r3 hr3 rem3 hb1 h ← h
                have redA : Reduces env a a1 :=
                  .step (unfoldHeadOnce_sound env hunfa) (whnf_sound env false r1 aNext a1 ⟨r2, hr2⟩ ha1)
                have redB : Reduces env b b1 :=
                  .step (unfoldHeadOnce_sound env hunfb) (whnf_sound env false r2 bNext b1 ⟨r3, hr3⟩ hb1)
                have ihRec := (ih r3 (by omega)).2.2.2.1 ctx a1 b1 res rem3 h
                cases res with
                | none => exact sameOrEq_red M redA redB ihRec
                | some ab => exact ⟨redA.trans ihRec.1, redB.trans ihRec.2⟩
        · simp only [hcab, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hgt : unfoldLeft a b ca cb = true
          · simp only [hgt, ↓reduceIte] at h
            cases hunf : unfoldHeadOnce env a with
            | none =>
              simp only [hunf] at h
              have hres := okFuel_ok h; subst hres
              exact ⟨.refl _, .refl _⟩
            | some aNext =>
              simp only [hunf] at h
              unstepF a1 r1 hr1 rem1 ha1 h ← h
              have redA : Reduces env a a1 :=
                .step (unfoldHeadOnce_sound env hunf) (whnf_sound env false fuel' aNext a1 ⟨r1, hr1⟩ ha1)
              have ihRec := (ih r1 (by omega)).2.2.2.1 ctx a1 b res rem1 h
              cases res with
              | none => exact sameOrEq_red M redA (.refl _) ihRec
              | some ab => exact ⟨redA.trans ihRec.1, ihRec.2⟩
          · rw [ite_eq_right hgt] at h
            cases hunf : unfoldHeadOnce env b with
            | none =>
              simp only [hunf] at h
              have hres := okFuel_ok h; subst hres
              exact ⟨.refl _, .refl _⟩
            | some bNext =>
              simp only [hunf] at h
              unstepF b1 r1 hr1 rem1 hb1 h ← h
              have redB : Reduces env b b1 :=
                .step (unfoldHeadOnce_sound env hunf) (whnf_sound env false fuel' bNext b1 ⟨r1, hr1⟩ hb1)
              have ihRec := (ih r1 (by omega)).2.2.2.1 ctx a b1 res rem1 h
              cases res with
              | none => exact sameOrEq_red M (.refl _) redB ihRec
              | some ab => exact ⟨ihRec.1, redB.trans ihRec.2⟩

-- ---- Step 5 & 6: reduceForEq, reduceLoop ----

private theorem step_reduceForEq {env : Env} (M : SoundnessMeta env) {fuel' : Nat}
    (ih : ∀ f, f < fuel' + 1 → SoundAt env f)
    (ctx : Ctx) (a b : Expr) (res : Option (Expr × Expr)) (rem : { r : Nat // r ≤ fuel' + 1 }) :
    reduceForEq env ctx a b (fuel' + 1) = .ok (res, rem) →
    match res with
    | none => SameOrEq env ctx a b
    | some (a', b') => Reduces env a a' ∧ Reduces env b b' := by
  intro h
  unfold reduceForEq at h
  unstepF a0 r1 hr1 rem1 ha0 h ← h
  unstepF b0 r2 hr2 rem2 hb0 h ← h
  have redA := whnf_sound env false fuel' a a0 ⟨r1, hr1⟩ ha0
  have redB := whnf_sound env false r1 b b0 ⟨r2, hr2⟩ hb0
  have ihLoop := (ih r2 (by omega)).2.2.2.2.2.1 ctx a0 b0 res rem2 h
  cases res with
  | none => exact sameOrEq_red M redA redB ihLoop
  | some ab => exact ⟨redA.trans ihLoop.1, redB.trans ihLoop.2⟩

private theorem step_reduceLoop {env : Env} (M : SoundnessMeta env) {fuel' : Nat}
    (ih : ∀ f, f < fuel' + 1 → SoundAt env f)
    (ctx : Ctx) (a b : Expr) (res : Option (Expr × Expr)) (rem : { r : Nat // r ≤ fuel' + 1 }) :
    reduceLoop env ctx a b (fuel' + 1) = .ok (res, rem) →
    match res with
    | none => SameOrEq env ctx a b
    | some (a', b') => Reduces env a a' ∧ Reduces env b b' := by
  intro h
  unfold reduceLoop at h
  by_cases hsl : sameExpr a b = true
  · simp only [hsl, ↓reduceIte] at h
    have hres := okFuel_ok h; subst hres
    rw [sameExpr_eq hsl]; exact sameOrEq_refl
  · simp only [hsl, Bool.false_eq_true, ↓reduceIte] at h
    cases hda : deltaHead env a with
    | none =>
      cases hdb : deltaHead env b with
      | none =>
        simp only [hda, hdb] at h
        have hres := okFuel_ok h; subst hres
        exact ⟨.refl _, .refl _⟩
      | some cb =>
        simp only [hda, hdb] at h
        by_cases hca : isCanonicalHead a = true
        · simp only [hca, ↓reduceIte] at h
          unstepF b1 r1 hr1 rem1 hb1 h ← h
          by_cases hsm : sameExpr a b1 = true
          · simp only [hsm, ↓reduceIte] at h
            have hres := okFuel_ok h; subst hres
            have hred := whnf_sound env true fuel' b b1 ⟨r1, hr1⟩ hb1
            rw [← sameExpr_eq hsm] at hred
            exact sameOrEq_red M (.refl _) hred sameOrEq_refl
          · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at h
            have hres := okFuel_ok h; subst hres
            exact ⟨.refl _, whnf_sound env true fuel' b b1 ⟨r1, hr1⟩ hb1⟩
        · simp only [hca, Bool.false_eq_true, ↓reduceIte] at h
          cases hunf : unfoldHeadOnce env b with
          | none =>
            simp only [hunf] at h
            have hres := okFuel_ok h; subst hres
            exact ⟨.refl _, .refl _⟩
          | some bNext =>
            simp only [hunf] at h
            unstepF b1 r1 hr1 rem1 hb1 h ← h
            have redB : Reduces env b b1 :=
              .step (unfoldHeadOnce_sound env hunf) (whnf_sound env false fuel' bNext b1 ⟨r1, hr1⟩ hb1)
            have ihRec := (ih r1 (by omega)).2.2.2.2.2.1 ctx a b1 res rem1 h
            cases res with
            | none => exact sameOrEq_red M (.refl _) redB ihRec
            | some ab => exact ⟨ihRec.1, redB.trans ihRec.2⟩
    | some ca =>
      cases hdb : deltaHead env b with
      | none =>
        simp only [hda, hdb] at h
        by_cases hcb : isCanonicalHead b = true
        · simp only [hcb, ↓reduceIte] at h
          unstepF a1 r1 hr1 rem1 ha1 h ← h
          by_cases hsm : sameExpr a1 b = true
          · simp only [hsm, ↓reduceIte] at h
            have hres := okFuel_ok h; subst hres
            have hred := whnf_sound env true fuel' a a1 ⟨r1, hr1⟩ ha1
            rw [sameExpr_eq hsm] at hred
            exact sameOrEq_red M hred (.refl _) sameOrEq_refl
          · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at h
            have hres := okFuel_ok h; subst hres
            exact ⟨whnf_sound env true fuel' a a1 ⟨r1, hr1⟩ ha1, .refl _⟩
        · simp only [hcb, Bool.false_eq_true, ↓reduceIte] at h
          cases hunf : unfoldHeadOnce env a with
          | none =>
            simp only [hunf] at h
            have hres := okFuel_ok h; subst hres
            exact ⟨.refl _, .refl _⟩
          | some aNext =>
            simp only [hunf] at h
            unstepF a1 r1 hr1 rem1 ha1 h ← h
            have redA : Reduces env a a1 :=
              .step (unfoldHeadOnce_sound env hunf) (whnf_sound env false fuel' aNext a1 ⟨r1, hr1⟩ ha1)
            have ihRec := (ih r1 (by omega)).2.2.2.2.2.1 ctx a1 b res rem1 h
            cases res with
            | none => exact sameOrEq_red M redA (.refl _) ihRec
            | some ab => exact ⟨redA.trans ihRec.1, ihRec.2⟩
      | some cb =>
        simp only [hda, hdb] at h
        by_cases hcab : ca == cb
        · simp only [hcab, ↓reduceIte] at h
          unstepF ne r1 hr1 rem1 hne h ← h
          cases ne with
          | some ty =>
            simp only [Option.isSome_some, ↓reduceIte] at h
            have hres := okFuel_ok h; subst hres
            exact sameOrEq_of_eqNeutral M (eqNeutral_some_ne hne)
              (fun ha hb => ⟨ty, (ih fuel' (by omega)).2.2.2.2.2.2.1 ctx a b ty ⟨r1, hr1⟩ ha hb hne⟩)
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
            cases hunfa : unfoldHeadOnce env a with
            | none =>
              simp only [hunfa] at h
              have hres := okFuel_ok h; subst hres
              exact ⟨.refl _, .refl _⟩
            | some aNext =>
              cases hunfb : unfoldHeadOnce env b with
              | none =>
                simp only [hunfa, hunfb] at h
                have hres := okFuel_ok h; subst hres
                exact ⟨.refl _, .refl _⟩
              | some bNext =>
                simp only [hunfa, hunfb] at h
                unstepF a1 r2 hr2 rem2 ha1 h ← h
                unstepF b1 r3 hr3 rem3 hb1 h ← h
                have redA : Reduces env a a1 :=
                  .step (unfoldHeadOnce_sound env hunfa) (whnf_sound env false r1 aNext a1 ⟨r2, hr2⟩ ha1)
                have redB : Reduces env b b1 :=
                  .step (unfoldHeadOnce_sound env hunfb) (whnf_sound env false r2 bNext b1 ⟨r3, hr3⟩ hb1)
                have ihRec := (ih r3 (by omega)).2.2.2.2.2.1 ctx a1 b1 res rem3 h
                cases res with
                | none => exact sameOrEq_red M redA redB ihRec
                | some ab => exact ⟨redA.trans ihRec.1, redB.trans ihRec.2⟩
        · simp only [hcab, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hgt : ca > cb
          · simp only [hgt, ↓reduceIte] at h
            cases hunf : unfoldHeadOnce env a with
            | none =>
              simp only [hunf] at h
              have hres := okFuel_ok h; subst hres
              exact ⟨.refl _, .refl _⟩
            | some aNext =>
              simp only [hunf] at h
              unstepF a1 r1 hr1 rem1 ha1 h ← h
              have redA : Reduces env a a1 :=
                .step (unfoldHeadOnce_sound env hunf) (whnf_sound env false fuel' aNext a1 ⟨r1, hr1⟩ ha1)
              have ihRec := (ih r1 (by omega)).2.2.2.2.2.1 ctx a1 b res rem1 h
              cases res with
              | none => exact sameOrEq_red M redA (.refl _) ihRec
              | some ab => exact ⟨redA.trans ihRec.1, ihRec.2⟩
          · simp only [hgt, ↓reduceIte] at h
            cases hunf : unfoldHeadOnce env b with
            | none =>
              simp only [hunf] at h
              have hres := okFuel_ok h; subst hres
              exact ⟨.refl _, .refl _⟩
            | some bNext =>
              simp only [hunf] at h
              unstepF b1 r1 hr1 rem1 hb1 h ← h
              have redB : Reduces env b b1 :=
                .step (unfoldHeadOnce_sound env hunf) (whnf_sound env false fuel' bNext b1 ⟨r1, hr1⟩ hb1)
              have ihRec := (ih r1 (by omega)).2.2.2.2.2.1 ctx a b1 res rem1 h
              cases res with
              | none => exact sameOrEq_red M (.refl _) redB ihRec
              | some ab => exact ⟨ihRec.1, redB.trans ihRec.2⟩

-- ---- Step 7: eqNeutral ----

private theorem step_eqNeutral {env : Env} (M : SoundnessMeta env) {fuel' : Nat}
    (ih : ∀ f, f < fuel' + 1 → SoundAt env f)
    (ctx : Ctx) (a b ty : Expr) (rem : { r : Nat // r ≤ fuel' + 1 })
    (ha : WellTyped env ctx a) (hb : WellTyped env ctx b)
    (h : eqNeutral env ctx a b (fuel' + 1) = .ok (some ty, rem)) :
    DefEq env ctx ty a b ∧ HasType env ctx a ty ∧ HasType env ctx b ty := by
  obtain ⟨_, hta⟩ := ha
  obtain ⟨_, htb⟩ := hb
  have hwf : CtxWF env ctx := hasType_ctxWF hta
  unfold eqNeutral at h
  cases a with
  | var i =>
    cases b with
    | var j =>
      by_cases hij : i == j
      · simp only [hij, ↓reduceIte] at h
        have hi : i = j := beq_iff_eq.mp hij
        subst hi
        have hl : ctx.lookup i = some ty := okFuel_ok h
        exact ⟨.refl (.var hwf hl), .var hwf hl, .var hwf hl⟩
      · simp only [hij, Bool.false_eq_true, ↓reduceIte] at h
        cases okFuel_ok h
    | _ => cases okFuel_ok h
  | const c1 =>
    cases b with
    | const c2 =>
      by_cases hc : c1 == c2
      · simp only [hc, ↓reduceIte] at h
        have hce : c1 = c2 := beq_iff_eq.mp hc
        subst hce
        have hg := okFuel_ok h
        cases hget : env.get c1 with
        | none => simp [hget] at hg
        | some d =>
          simp [hget] at hg; subst hg
          exact ⟨.refl (.const hwf hget), .const hwf hget, .const hwf hget⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        cases okFuel_ok h
    | _ => cases okFuel_ok h
  | app f1 a1 =>
    cases b with
    | app f2 a2 =>
      obtain ⟨d1, c1, hf1, ha1, _⟩ := hasType_inv hta
      obtain ⟨d2, c2, hf2, ha2, _⟩ := hasType_inv htb
      unstepF fTyOpt r1 hr1 rem1 hfn h ← h
      cases fTyOpt with
      | none => cases okFuel_ok h
      | some fTy =>
        obtain ⟨eqF, hf1T, hf2T⟩ :=
          (ih fuel' (by omega)).2.2.2.2.2.2.1 ctx f1 f2 fTy ⟨r1, hr1⟩ hf1.wellTyped hf2.wellTyped hfn
        unstepF fTyW r2 hr2 rem2 hfW h ← h
        have redF := whnf_sound env true r1 fTy fTyW ⟨r2, hr2⟩ hfW
        have hRedEq := M.reduces_to_defEqTy (M.validity hf1T) redF
        cases fTyW with
        | pi dom cod =>
          have hf1P : HasType env ctx f1 (.pi dom cod) := .conv hf1T hRedEq
          have hf2P : HasType env ctx f2 (.pi dom cod) := .conv hf2T hRedEq
          have eqFP : DefEq env ctx (.pi dom cod) f1 f2 := .conv eqF hRedEq
          have ⟨⟨_, eqD1⟩, _⟩ := M.piInj (M.typeUniqueness hf1 hf1P)
          have ⟨⟨_, eqD2⟩, _⟩ := M.piInj (M.typeUniqueness hf2 hf2P)
          have ⟨_, hcodIs⟩ := M.piInj (M.validity hf1P)
          unstepF eqA r3 hr3 rem3 hA h ← h
          cases eqA with
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [↓reduceIte] at h
            have hty := okFuel_ok h; cases hty
            have eqA' := (ih r2 (by omega)).2.1 ctx a1 a2 dom ⟨r3, hr3⟩ (.conv ha1 (.ofSort eqD1)) (.conv ha2 (.ofSort eqD2)) hA
            have htyConv : DefEqTy env ctx (subst cod a2) (subst cod a1) :=
              substValCongTy M.envClosed hcodIs (.symm eqA')
            have ht1 : HasType env ctx (.app f1 a1) (subst cod a1) := .app hf1P (.conv ha1 (.ofSort eqD1))
            have ht2 : HasType env ctx (.app f2 a2) (subst cod a1) :=
              .conv (.app hf2P (.conv ha2 (.ofSort eqD2))) htyConv
            exact ⟨.congApp eqFP eqA' htyConv, ht1, ht2⟩
        | _ => cases okFuel_ok h
    | _ => cases okFuel_ok h
  | fst p1 =>
    cases b with
    | fst p2 =>
      obtain ⟨_, _, hp1, _⟩ := hasType_inv hta
      obtain ⟨_, _, hp2, _⟩ := hasType_inv htb
      unstepF pTyOpt r1 hr1 rem1 hpn h ← h
      cases pTyOpt with
      | none => cases okFuel_ok h
      | some pTy =>
        obtain ⟨eqP, hp1T, hp2T⟩ :=
          (ih fuel' (by omega)).2.2.2.2.2.2.1 ctx p1 p2 pTy ⟨r1, hr1⟩ hp1.wellTyped hp2.wellTyped hpn
        unstepF pTyW r2 hr2 rem2 hpW h ← h
        have redP := whnf_sound env true r1 pTy pTyW ⟨r2, hr2⟩ hpW
        have hRedEq := M.reduces_to_defEqTy (M.validity hp1T) redP
        cases pTyW with
        | sigma fstTy sndTy =>
          have hty := okFuel_ok h; cases hty
          have hp1S : HasType env ctx p1 (.sigma ty sndTy) := .conv hp1T hRedEq
          have hp2S : HasType env ctx p2 (.sigma ty sndTy) := .conv hp2T hRedEq
          have eqPS : DefEq env ctx (.sigma ty sndTy) p1 p2 := .conv eqP hRedEq
          exact ⟨.congFst eqPS, .fst hp1S, .fst hp2S⟩
        | _ => cases okFuel_ok h
    | _ => cases okFuel_ok h
  | snd p1 =>
    cases b with
    | snd p2 =>
      obtain ⟨_, _, hp1, _⟩ := hasType_inv hta
      obtain ⟨_, _, hp2, _⟩ := hasType_inv htb
      unstepF pTyOpt r1 hr1 rem1 hpn h ← h
      cases pTyOpt with
      | none => cases okFuel_ok h
      | some pTy =>
        obtain ⟨eqP, hp1T, hp2T⟩ :=
          (ih fuel' (by omega)).2.2.2.2.2.2.1 ctx p1 p2 pTy ⟨r1, hr1⟩ hp1.wellTyped hp2.wellTyped hpn
        unstepF pTyW r2 hr2 rem2 hpW h ← h
        have redP := whnf_sound env true r1 pTy pTyW ⟨r2, hr2⟩ hpW
        have hRedEq := M.reduces_to_defEqTy (M.validity hp1T) redP
        cases pTyW with
        | sigma fstTy sndTy =>
          have hty := okFuel_ok h; cases hty
          have hp1S : HasType env ctx p1 (.sigma fstTy sndTy) := .conv hp1T hRedEq
          have hp2S : HasType env ctx p2 (.sigma fstTy sndTy) := .conv hp2T hRedEq
          have eqPS : DefEq env ctx (.sigma fstTy sndTy) p1 p2 := .conv eqP hRedEq
          have ⟨_, ⟨_, hsndT⟩⟩ := M.sigmaInj (M.validity hp1S)
          have htyConv : DefEqTy env ctx (subst sndTy (.fst p2)) (subst sndTy (.fst p1)) :=
            substValCongTy M.envClosed (.ofSort hsndT) (.symm (.congFst eqPS))
          have ht2 : HasType env ctx (.snd p2) (subst sndTy (.fst p1)) :=
            .conv (.snd hp2S) htyConv
          exact ⟨.congSnd eqPS htyConv, .snd hp1S, ht2⟩
        | _ => cases okFuel_ok h
    | _ => cases okFuel_ok h
  | elimEmpty m1 s1 =>
    cases b with
    | elimEmpty m2 s2 =>
      obtain ⟨l1, _, hs1, hm1, _⟩ := hasType_inv hta
      obtain ⟨l2, _, hs2, hm2, _⟩ := hasType_inv htb
      unstepF sTyOpt r1 hr1 rem1 hsn h ← h
      cases sTyOpt with
      | none => cases okFuel_ok h
      | some sTy =>
        obtain ⟨eqS, hs1T, hs2T⟩ :=
          (ih fuel' (by omega)).2.2.2.2.2.2.1 ctx s1 s2 sTy ⟨r1, hr1⟩ hs1.wellTyped hs2.wellTyped hsn
        unstepF sTyW r2 hr2 rem2 hsW h ← h
        have redS := whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ hsW
        have hRedEq := M.reduces_to_defEqTy (M.validity hs1T) redS
        cases sTyW with
        | empty l =>
          have hs1E : HasType env ctx s1 (.empty l) := .conv hs1T hRedEq
          have hs2E : HasType env ctx s2 (.empty l) := .conv hs2T hRedEq
          have eqSE : DefEq env ctx (.empty l) s1 s2 := .conv eqS hRedEq
          have hl1 := M.emptyInj (M.typeUniqueness hs1 hs1E); subst l1
          have hl2 := M.emptyInj (M.typeUniqueness hs2 hs2E); subst l2
          unstepF eqM r3 hr3 rem3 hM h ← h
          cases eqM with
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [↓reduceIte] at h
            have hty := okFuel_ok h; cases hty
            have eqM_ty := (ih r2 (by omega)).1 (ctx.push (.empty l)) m1 m2 ⟨r3, hr3⟩ hm1.isType hm2.isType hM
            have eqM' := M.defEqTy_to_defEq hm1 eqM_ty
            have htyConv : DefEqTy env ctx (subst m2 s2) (subst m1 s1) :=
              substCongTy M.envClosed (.symm eqM_ty) (.symm eqSE)
            have ht2 : HasType env ctx (.elimEmpty m2 s2) (subst m1 s1) :=
              .conv (.elimEmpty hs2E hm2) htyConv
            exact ⟨.congElimEmpty eqSE eqM' htyConv, .elimEmpty hs1E hm1, ht2⟩
        | _ => cases okFuel_ok h
    | _ => cases okFuel_ok h
  | elimSEmpty m1 s1 =>
    cases b with
    | elimSEmpty m2 s2 =>
      obtain ⟨ls1, _, hs1, hm1, _⟩ := hasType_inv hta
      obtain ⟨ls2, _, hs2, hm2, _⟩ := hasType_inv htb
      unstepF t1 r1 hr1 rem1 ht1 h ← h
      unstepF t1W r2 hr2 rem2 ht1W h ← h
      unstepF t2 r3 hr3 rem3 ht2 h ← h
      unstepF t2W r4 hr4 rem4 ht2W h ← h
      have hs1Raw := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx s1 t1 ⟨r1, hr1⟩ hwf ht1
      have hs2Raw := (ih r2 (by omega)).2.2.2.2.2.2.2.2.2 ctx s2 t2 ⟨r3, hr3⟩ hwf ht2
      have hs1T : HasType env ctx s1 t1W :=
        .conv hs1Raw (M.reduces_to_defEqTy (M.validity hs1Raw) (whnf_sound env true r1 t1 t1W ⟨r2, hr2⟩ ht1W))
      have hs2T : HasType env ctx s2 t2W :=
        .conv hs2Raw (M.reduces_to_defEqTy (M.validity hs2Raw) (whnf_sound env true r3 t2 t2W ⟨r4, hr4⟩ ht2W))
      cases t1W with
      | sEmpty l1 =>
        cases t2W with
        | sEmpty l2 =>
          by_cases hl : l1 = l2
          · subst hl
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
            have hls1 := M.sEmptyInj (M.typeUniqueness hs1 hs1T); subst ls1
            have hls2 := M.sEmptyInj (M.typeUniqueness hs2 hs2T); subst ls2
            unstepF eqM r5 hr5 rem5 hM h ← h
            cases eqM with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases okFuel_ok h
            | true =>
              simp only [↓reduceIte] at h
              have hty := okFuel_ok h; cases hty
              have eqM_ty := (ih r4 (by omega)).1 (ctx.push (.sEmpty l1)) m1 m2 ⟨r5, hr5⟩ hm1.isType hm2.isType hM
              have eqM' := M.defEqTy_to_defEq hm1 eqM_ty
              have eqS : DefEq env ctx (.sEmpty l1) s1 s2 := .sEmptyIrr hs1T hs2T
              have htyConv : DefEqTy env ctx (subst m2 s2) (subst m1 s1) :=
                substCongTy M.envClosed (.symm eqM_ty) (.symm eqS)
              have ht2' : HasType env ctx (.elimSEmpty m2 s2) (subst m1 s1) :=
                .conv (.elimSEmpty hs2T hm2) htyConv
              exact ⟨.congElimSEmpty hs1T hs2T eqM' htyConv, .elimSEmpty hs1T hm1, ht2'⟩
          · have hne : (l1 != l2) = true := bne_iff_ne.mpr hl
            simp only [hne, ↓reduceIte] at h; cases okFuel_ok h
        | _ => cases okFuel_ok h
      | _ => cases okFuel_ok h
    | _ => cases okFuel_ok h
  | elimSquash m1 c1 s1 =>
    cases b with
    | elimSquash m2 c2 s2 =>
      obtain ⟨src1, _, hs1, hm1, hc1, _⟩ := hasType_inv hta
      obtain ⟨src2, _, hs2, hm2, hc2, _⟩ := hasType_inv htb
      unstepF t1 r1 hr1 rem1 ht1 h ← h
      unstepF t1W r2 hr2 rem2 ht1W h ← h
      unstepF t2 r3 hr3 rem3 ht2 h ← h
      unstepF t2W r4 hr4 rem4 ht2W h ← h
      have hs1Raw := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx s1 t1 ⟨r1, hr1⟩ hwf ht1
      have hs2Raw := (ih r2 (by omega)).2.2.2.2.2.2.2.2.2 ctx s2 t2 ⟨r3, hr3⟩ hwf ht2
      have hs1T : HasType env ctx s1 t1W :=
        .conv hs1Raw (M.reduces_to_defEqTy (M.validity hs1Raw) (whnf_sound env true r1 t1 t1W ⟨r2, hr2⟩ ht1W))
      have hs2T : HasType env ctx s2 t2W :=
        .conv hs2Raw (M.reduces_to_defEqTy (M.validity hs2Raw) (whnf_sound env true r3 t2 t2W ⟨r4, hr4⟩ ht2W))
      cases t1W with
      | squash a1 =>
        cases t2W with
        | squash a2 =>
          obtain ⟨_, hsq1⟩ := isType_small_of_ne M.envClosed (M.validity hs1T) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
          obtain ⟨_, ha1T, _⟩ := hasType_inv hsq1
          obtain ⟨_, hsq2⟩ := isType_small_of_ne M.envClosed (M.validity hs2T) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
          obtain ⟨_, ha2T, _⟩ := hasType_inv hsq2
          unstepF eqA r5 hr5 rem5 hA h ← h
          cases eqA with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqA_ty := (ih r4 (by omega)).1 ctx a1 a2 ⟨r5, hr5⟩ ha1T.isType ha2T.isType hA
            have eqA' := M.defEqTy_to_defEq ha1T eqA_ty
            have ⟨_, eqSrc1⟩ := M.squashInj (M.typeUniqueness hs1 hs1T)
            have ⟨_, eqSrc2⟩ := M.squashInj (M.typeUniqueness hs2 hs2T)
            have eqSq1 : DefEq env ctx (.sort _) (.squash a1) (.squash src1) := .congSquash (.symm eqSrc1)
            have eqA2 : DefEq env ctx (.sort _) a1 a2 :=
              M.defEqTy_to_defEq (defEq_reg M.envClosed eqSrc2).2 (.symm eqA_ty) |> .symm
            have eqSq2 : DefEq env ctx (.sort _) (.squash a1) (.squash src2) :=
              .congSquash (.trans eqA2 (.symm eqSrc2))
            have hm1' := M.ctxConvHasType (M.ctxDefEq_push (.refl ctx) eqSq1) hm1
            have hm2' := M.ctxConvHasType (M.ctxDefEq_push (.refl ctx) eqSq2) hm2
            unstepF eqM r6 hr6 rem6 hM h ← h
            cases eqM with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases okFuel_ok h
            | true =>
              simp only [↓reduceIte] at h
              have hty := okFuel_ok h; cases hty
              have eqM_ty := (ih r5 (by omega)).1 (ctx.push (.squash a1)) m1 m2 ⟨r6, hr6⟩ hm1'.isType hm2'.isType hM
              have hs2a1 : HasType env ctx s2 (.squash a1) := .conv hs2T (.ofSort (.congSquash (.symm eqA')))
              have eqS : DefEq env ctx (.squash a1) s1 s2 := .squashIrr hs1T hs2a1
              have htySub : DefEq env ctx (.sort _) (subst m2 s2) (subst m1 s1) :=
                M.defEqTy_to_defEq (M.substHasType hm2' hs2a1) (substCongTy M.envClosed (.symm eqM_ty) (.symm eqS))
              have ht1' : HasType env ctx (.elimSquash m1 c1 s1) (.squash (subst m1 s1)) :=
                .elimSquash hs1 hm1 hc1
              have ht2' : HasType env ctx (.elimSquash m2 c2 s2) (.squash (subst m1 s1)) :=
                .conv (.elimSquash hs2 hm2 hc2) (.ofSort (.congSquash htySub))
              exact ⟨.squashIrr ht1' ht2', ht1', ht2'⟩
        | _ => cases okFuel_ok h
      | _ => cases okFuel_ok h
    | _ => cases okFuel_ok h
  | unsquashEmpty s1 =>
    cases b with
    | unsquashEmpty s2 =>
      unstepF t1 r1 hr1 rem1 ht1 h ← h
      unstepF t1W r2 hr2 rem2 ht1W h ← h
      unstepF t2 r3 hr3 rem3 ht2 h ← h
      unstepF t2W r4 hr4 rem4 ht2W h ← h
      have hs1Raw := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx s1 t1 ⟨r1, hr1⟩ hwf ht1
      have hs2Raw := (ih r2 (by omega)).2.2.2.2.2.2.2.2.2 ctx s2 t2 ⟨r3, hr3⟩ hwf ht2
      have hs1T : HasType env ctx s1 t1W :=
        .conv hs1Raw (M.reduces_to_defEqTy (M.validity hs1Raw) (whnf_sound env true r1 t1 t1W ⟨r2, hr2⟩ ht1W))
      have hs2T : HasType env ctx s2 t2W :=
        .conv hs2Raw (M.reduces_to_defEqTy (M.validity hs2Raw) (whnf_sound env true r3 t2 t2W ⟨r4, hr4⟩ ht2W))
      cases t1W with
      | squash e1 =>
        cases t2W with
        | squash e2 =>
          unstepF e1W r5 hr5 rem5 he1W h ← h
          unstepF e2W r6 hr6 rem6 he2W h ← h
          obtain ⟨_, hsq1⟩ := isType_small_of_ne M.envClosed (M.validity hs1T) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
          obtain ⟨_, he1T, _⟩ := hasType_inv hsq1
          obtain ⟨_, hsq2⟩ := isType_small_of_ne M.envClosed (M.validity hs2T) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
          obtain ⟨_, he2T, _⟩ := hasType_inv hsq2
          have hs1E : HasType env ctx s1 (.squash e1W) :=
            .conv hs1T (.ofSort (.congSquash (M.reduces_to_defEq he1T (whnf_sound env true r4 e1 e1W ⟨r5, hr5⟩ he1W))))
          have hs2E : HasType env ctx s2 (.squash e2W) :=
            .conv hs2T (.ofSort (.congSquash (M.reduces_to_defEq he2T (whnf_sound env true r5 e2 e2W ⟨r6, hr6⟩ he2W))))
          cases e1W with
          | empty l1 =>
            cases e2W with
            | empty l2 =>
              dsimp only at h
              by_cases hl : l1 == l2
              · have hle : l1 = l2 := beq_iff_eq.mp hl
                subst l2
                simp only [beq_self_eq_true, ↓reduceIte] at h
                have hty := okFuel_ok h; cases hty
                exact ⟨.congUnsquashEmpty hs1E hs2E, .unsquashEmpty hs1E, .unsquashEmpty hs2E⟩
              · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h; cases okFuel_ok h
            | _ => cases okFuel_ok h
          | _ => cases okFuel_ok h
        | _ => cases okFuel_ok h
      | _ => cases okFuel_ok h
    | _ => cases okFuel_ok h
  | case m1 cl1 cr1 s1 =>
    cases b with
    | case m2 cl2 cr2 s2 =>
      obtain ⟨l1, r1Ty, lm1, hs1, hm1, hcl1, hcr1, _⟩ := hasType_inv hta
      obtain ⟨l2, r2Ty, _, hs2, hm2, hcl2, hcr2, _⟩ := hasType_inv htb
      unstepF sTyOpt r1 hr1 rem1 hsn h ← h
      cases sTyOpt with
      | none => cases okFuel_ok h
      | some sTy =>
        obtain ⟨eqS, hs1T, hs2T⟩ :=
          (ih fuel' (by omega)).2.2.2.2.2.2.1 ctx s1 s2 sTy ⟨r1, hr1⟩ hs1.wellTyped hs2.wellTyped hsn
        unstepF sTyW r2 hr2 rem2 hsW h ← h
        have redS := whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ hsW
        have hRedEq := M.reduces_to_defEqTy (M.validity hs1T) redS
        cases sTyW with
        | sum lTy rTy =>
          have hs1S : HasType env ctx s1 (.sum lTy rTy) := .conv hs1T hRedEq
          have hs2S : HasType env ctx s2 (.sum lTy rTy) := .conv hs2T hRedEq
          have eqSS : DefEq env ctx (.sum lTy rTy) s1 s2 := .conv eqS hRedEq
          obtain ⟨_, hss⟩ := isType_small_of_ne M.envClosed (M.validity hs1S) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
          obtain ⟨_, _, hlT, hrT, _⟩ := hasType_inv hss
          have hsum1 := M.typeUniqueness hs1 hs1S
          have hsum2 := M.typeUniqueness hs2 hs2S
          have ⟨⟨_, eqL1⟩, ⟨_, eqR1⟩⟩ := M.sumInj hsum1
          have ⟨⟨_, eqL2⟩, ⟨_, eqR2⟩⟩ := M.sumInj hsum2
          have hsum1S := M.defEqTy_to_defEq (.sum hlT hrT) (.symm hsum1)
          have hsum2S := M.defEqTy_to_defEq (.sum hlT hrT) (.symm hsum2)
          have hm1' := M.ctxConvHasType (M.ctxDefEq_push (.refl ctx) hsum1S) hm1
          have hm2' := M.ctxConvHasType (M.ctxDefEq_push (.refl ctx) hsum2S) hm2
          unstepF eqM r3 hr3 rem3 hM h ← h
          cases eqM with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqM_ty := (ih r2 (by omega)).1 (ctx.push (.sum lTy rTy)) m1 m2 ⟨r3, hr3⟩ hm1'.isType hm2'.isType hM
            have eqM' := M.defEqTy_to_defEq hm1' eqM_ty
            have hwfL : CtxWF env (ctx.push lTy) := .cons hwf hlT
            have hwfR : CtxWF env (ctx.push rTy) := .cons hwf hrT
            have hcl1' : HasType env (ctx.push lTy) cl1
                (subst (lift m1 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) := by
              have hc := M.ctxConvHasType (M.ctxDefEq_push (.refl ctx) (.symm eqL1)) hcl1
              have hty1 : HasType env (ctx.push lTy) (.inl (lift l1 1 0) (lift r1Ty 1 0) (.var 0))
                  (.sum (lift lTy 1 0) (lift rTy 1 0)) := by
                obtain ⟨_, hss1⟩ := isType_small_of_ne M.envClosed (M.validity hs1) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
                obtain ⟨_, _, hl1T, hr1T, _⟩ := hasType_inv hss1
                have hinl : HasType env (ctx.push lTy)
                    (.inl (lift l1 1 0) (lift r1Ty 1 0) (.var 0))
                    (.sum (lift l1 1 0) (lift r1Ty 1 0)) :=
                  .inl (by simpa [lift] using M.weaken (M.ext1 ctx lTy) hwfL hl1T)
                       (by simpa [lift] using M.weaken (M.ext1 ctx lTy) hwfL hr1T)
                       (.conv (hasType_var0 ctx lTy hwfL) (.ofSort (by simpa [lift] using M.liftCong (M.ext1 ctx lTy) hwfL (.symm eqL1))))
                exact .conv hinl (.ofSort (.congSum (by simpa [lift] using M.liftCong (M.ext1 ctx lTy) hwfL eqL1)
                  (by simpa [lift] using M.liftCong (M.ext1 ctx lTy) hwfL eqR1)))
              have hty2 : HasType env (ctx.push lTy) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))
                  (.sum (lift lTy 1 0) (lift rTy 1 0)) :=
                .inl (by simpa [lift] using M.weaken (M.ext1 ctx lTy) hwfL hlT)
                     (by simpa [lift] using M.weaken (M.ext1 ctx lTy) hwfL hrT)
                     (hasType_var0 ctx lTy hwfL)
              have hm1W : HasType env ((ctx.push lTy).push (.sum (lift lTy 1 0) (lift rTy 1 0))) (lift m1 1 1) (.sort lm1) := by
                simpa [lift] using M.weakenUnder1 (M.ext1 ctx lTy) hwfL hm1'
              exact .conv hc (.ofSort (substValCong_sort M.envClosed hty1 hty2 (.congInl (.refl (hasType_var0 ctx lTy hwfL)) hty1 hty2) hm1W))
            have hcl2' : HasType env (ctx.push lTy) cl2
                (subst (lift m1 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) := by
              have hc := M.ctxConvHasType (M.ctxDefEq_push (.refl ctx) (.symm eqL2)) hcl2
              have hty1 : HasType env (ctx.push lTy) (.inl (lift l2 1 0) (lift r2Ty 1 0) (.var 0))
                  (.sum (lift lTy 1 0) (lift rTy 1 0)) := by
                obtain ⟨_, hss2⟩ := isType_small_of_ne M.envClosed (M.validity hs2) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
                obtain ⟨_, _, hl2T, hr2T, _⟩ := hasType_inv hss2
                have hinl : HasType env (ctx.push lTy)
                    (.inl (lift l2 1 0) (lift r2Ty 1 0) (.var 0))
                    (.sum (lift l2 1 0) (lift r2Ty 1 0)) :=
                  .inl (by simpa [lift] using M.weaken (M.ext1 ctx lTy) hwfL hl2T)
                       (by simpa [lift] using M.weaken (M.ext1 ctx lTy) hwfL hr2T)
                       (.conv (hasType_var0 ctx lTy hwfL) (.ofSort (by simpa [lift] using M.liftCong (M.ext1 ctx lTy) hwfL (.symm eqL2))))
                exact .conv hinl (.ofSort (.congSum (by simpa [lift] using M.liftCong (M.ext1 ctx lTy) hwfL eqL2)
                  (by simpa [lift] using M.liftCong (M.ext1 ctx lTy) hwfL eqR2)))
              have hty2 : HasType env (ctx.push lTy) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))
                  (.sum (lift lTy 1 0) (lift rTy 1 0)) :=
                .inl (by simpa [lift] using M.weaken (M.ext1 ctx lTy) hwfL hlT)
                     (by simpa [lift] using M.weaken (M.ext1 ctx lTy) hwfL hrT)
                     (hasType_var0 ctx lTy hwfL)
              have hconv : DefEqTy env (ctx.push lTy)
                  (subst (lift m2 1 1) (.inl (lift l2 1 0) (lift r2Ty 1 0) (.var 0)))
                  (subst (lift m1 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) :=
                substCongTy M.envClosed
                  (by simpa [lift] using M.liftUnder1CongTy (M.ext1 ctx lTy) hwfL (.symm eqM_ty))
                  (.congInl (.refl (hasType_var0 ctx lTy hwfL)) hty1 hty2)
              exact .conv hc hconv
            unstepF eqL r4 hr4 rem4 hL h ← h
            cases eqL with
            | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              have eqL' := (ih r3 (by omega)).2.1 (ctx.push lTy) cl1 cl2 _ ⟨r4, hr4⟩ hcl1' hcl2' hL
              have hcr1' : HasType env (ctx.push rTy) cr1
                  (subst (lift m1 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) := by
                have hc := M.ctxConvHasType (M.ctxDefEq_push (.refl ctx) (.symm eqR1)) hcr1
                have hty1 : HasType env (ctx.push rTy) (.inr (lift l1 1 0) (lift r1Ty 1 0) (.var 0))
                    (.sum (lift lTy 1 0) (lift rTy 1 0)) := by
                  obtain ⟨_, hss1⟩ := isType_small_of_ne M.envClosed (M.validity hs1) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
                  obtain ⟨_, _, hl1T, hr1T, _⟩ := hasType_inv hss1
                  have hinr : HasType env (ctx.push rTy)
                      (.inr (lift l1 1 0) (lift r1Ty 1 0) (.var 0))
                      (.sum (lift l1 1 0) (lift r1Ty 1 0)) :=
                    .inr (by simpa [lift] using M.weaken (M.ext1 ctx rTy) hwfR hl1T)
                         (by simpa [lift] using M.weaken (M.ext1 ctx rTy) hwfR hr1T)
                         (.conv (hasType_var0 ctx rTy hwfR) (.ofSort (by simpa [lift] using M.liftCong (M.ext1 ctx rTy) hwfR (.symm eqR1))))
                  exact .conv hinr (.ofSort (.congSum (by simpa [lift] using M.liftCong (M.ext1 ctx rTy) hwfR eqL1)
                    (by simpa [lift] using M.liftCong (M.ext1 ctx rTy) hwfR eqR1)))
                have hty2 : HasType env (ctx.push rTy) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))
                    (.sum (lift lTy 1 0) (lift rTy 1 0)) :=
                  .inr (by simpa [lift] using M.weaken (M.ext1 ctx rTy) hwfR hlT)
                       (by simpa [lift] using M.weaken (M.ext1 ctx rTy) hwfR hrT)
                       (hasType_var0 ctx rTy hwfR)
                have hm1W : HasType env ((ctx.push rTy).push (.sum (lift lTy 1 0) (lift rTy 1 0))) (lift m1 1 1) (.sort lm1) := by
                  simpa [lift] using M.weakenUnder1 (M.ext1 ctx rTy) hwfR hm1'
                exact .conv hc (.ofSort (substValCong_sort M.envClosed hty1 hty2 (.congInr (.refl (hasType_var0 ctx rTy hwfR)) hty1 hty2) hm1W))
              have hcr2' : HasType env (ctx.push rTy) cr2
                  (subst (lift m1 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) := by
                have hc := M.ctxConvHasType (M.ctxDefEq_push (.refl ctx) (.symm eqR2)) hcr2
                have hty1 : HasType env (ctx.push rTy) (.inr (lift l2 1 0) (lift r2Ty 1 0) (.var 0))
                    (.sum (lift lTy 1 0) (lift rTy 1 0)) := by
                  obtain ⟨_, hss2⟩ := isType_small_of_ne M.envClosed (M.validity hs2) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
                  obtain ⟨_, _, hl2T, hr2T, _⟩ := hasType_inv hss2
                  have hinr : HasType env (ctx.push rTy)
                      (.inr (lift l2 1 0) (lift r2Ty 1 0) (.var 0))
                      (.sum (lift l2 1 0) (lift r2Ty 1 0)) :=
                    .inr (by simpa [lift] using M.weaken (M.ext1 ctx rTy) hwfR hl2T)
                         (by simpa [lift] using M.weaken (M.ext1 ctx rTy) hwfR hr2T)
                         (.conv (hasType_var0 ctx rTy hwfR) (.ofSort (by simpa [lift] using M.liftCong (M.ext1 ctx rTy) hwfR (.symm eqR2))))
                  exact .conv hinr (.ofSort (.congSum (by simpa [lift] using M.liftCong (M.ext1 ctx rTy) hwfR eqL2)
                    (by simpa [lift] using M.liftCong (M.ext1 ctx rTy) hwfR eqR2)))
                have hty2 : HasType env (ctx.push rTy) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))
                    (.sum (lift lTy 1 0) (lift rTy 1 0)) :=
                  .inr (by simpa [lift] using M.weaken (M.ext1 ctx rTy) hwfR hlT)
                       (by simpa [lift] using M.weaken (M.ext1 ctx rTy) hwfR hrT)
                       (hasType_var0 ctx rTy hwfR)
                have hconv : DefEqTy env (ctx.push rTy)
                    (subst (lift m2 1 1) (.inr (lift l2 1 0) (lift r2Ty 1 0) (.var 0)))
                    (subst (lift m1 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) :=
                  substCongTy M.envClosed
                    (by simpa [lift] using M.liftUnder1CongTy (M.ext1 ctx rTy) hwfR (.symm eqM_ty))
                    (.congInr (.refl (hasType_var0 ctx rTy hwfR)) hty1 hty2)
                exact .conv hc hconv
              unstepF eqR r5 hr5 rem5 hR h ← h
              cases eqR with
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases okFuel_ok h
              | true =>
                simp only [↓reduceIte] at h
                have hty := okFuel_ok h; cases hty
                have eqR' := (ih r4 (by omega)).2.1 (ctx.push rTy) cr1 cr2 _ ⟨r5, hr5⟩ hcr1' hcr2' hR
                have ht1 : HasType env ctx (.case m1 cl1 cr1 s1) (subst m1 s1) := .case hs1 hm1 hcl1 hcr1
                have ht2 : HasType env ctx (.case m2 cl2 cr2 s2) (subst m1 s1) :=
                  .conv (.case hs2 hm2 hcl2 hcr2) (substCongTy M.envClosed (.symm eqM_ty) (.symm eqSS))
                exact ⟨.congCase hlT hrT eqSS eqM' eqL' eqR' ht2, ht1, ht2⟩
        | _ => cases okFuel_ok h
    | _ => cases okFuel_ok h
  | elimNat m1 b1 st1 s1 =>
    cases b with
    | elimNat m2 b2 st2 s2 =>
      obtain ⟨_, hm1, hb1, hst1, hs1, _⟩ := hasType_inv hta
      obtain ⟨_, hm2, hb2, hst2, hs2, _⟩ := hasType_inv htb
      unstepF sTyOpt r1 hr1 rem1 hsn h ← h
      cases sTyOpt with
      | none => cases okFuel_ok h
      | some sTy =>
        obtain ⟨eqS, hs1T, hs2T⟩ :=
          (ih fuel' (by omega)).2.2.2.2.2.2.1 ctx s1 s2 sTy ⟨r1, hr1⟩ hs1.wellTyped hs2.wellTyped hsn
        unstepF sTyW r2 hr2 rem2 hsW h ← h
        have redS := whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ hsW
        have hRedEq := M.reduces_to_defEqTy (M.validity hs1T) redS
        cases sTyW with
        | nat =>
          have eqSN : DefEq env ctx .nat s1 s2 := .conv eqS hRedEq
          unstepF eqM r3 hr3 rem3 hM h ← h
          cases eqM with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqM_ty := (ih r2 (by omega)).1 (ctx.push .nat) m1 m2 ⟨r3, hr3⟩ hm1.isType hm2.isType hM
            have eqM' := M.defEqTy_to_defEq hm1 eqM_ty
            have hb2' : HasType env ctx b2 (subst m1 .zero) :=
              .conv hb2 (substCongTy M.envClosed (.symm eqM_ty) (.refl (.zero hwf)))
            unstepF eqB r4 hr4 rem4 hB h ← h
            cases eqB with
            | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              have eqB' := (ih r3 (by omega)).2.1 ctx b1 b2 (subst m1 .zero) ⟨r4, hr4⟩ hb1 hb2' hB
              have hwf2 : CtxWF env ((ctx.push .nat).push m1) := .cons (.cons hwf (.nat hwf)) hm1
              have hst2' : HasType env ((ctx.push .nat).push m1) st2
                  (subst (lift m1 2 1) (.succ (.var 1))) :=
                .conv (M.ctxConvHasType (.push (.refl (ctx.push .nat)) hm1 eqM') hst2)
                  (substCongTy M.envClosed
                    (by simpa [lift] using M.liftUnder1CongTy (M.ext2 ctx .nat m1) hwf2 (.symm eqM_ty))
                    (.refl (.succ (by simpa [lift] using hasType_var1 (env := env) ctx .nat m1 hwf2))))
              unstepF eqSt r5 hr5 rem5 hSt h ← h
              cases eqSt with
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases okFuel_ok h
              | true =>
                simp only [↓reduceIte] at h
                have hty := okFuel_ok h; cases hty
                have eqSt' := (ih r4 (by omega)).2.1 ((ctx.push .nat).push m1) st1 st2 _ ⟨r5, hr5⟩ hst1 hst2' hSt
                have ht1 : HasType env ctx (.elimNat m1 b1 st1 s1) (subst m1 s1) :=
                  .elimNat hm1 hb1 hst1 hs1
                have ht2 : HasType env ctx (.elimNat m2 b2 st2 s2) (subst m1 s1) :=
                  .conv (.elimNat hm2 hb2 hst2 hs2) (substCongTy M.envClosed (.symm eqM_ty) (.symm eqSN))
                exact ⟨.congElimNat eqSN eqM' eqB' eqSt' ht2, ht1, ht2⟩
        | _ => cases okFuel_ok h
    | _ => cases okFuel_ok h
  | j m1 c1 eq1 =>
    cases b with
    | j m2 c2 eq2 =>
      obtain ⟨a1, l1, r1E, _, heq1, hm1, hc1, _⟩ := hasType_inv hta
      obtain ⟨a2, l2, r2E, _, heq2, hm2, hc2, _⟩ := hasType_inv htb
      unstepF eqTyOpt r1 hr1 rem1 hqn h ← h
      cases eqTyOpt with
      | none => cases okFuel_ok h
      | some eqTy =>
        obtain ⟨eqEq, heq1T, heq2T⟩ :=
          (ih fuel' (by omega)).2.2.2.2.2.2.1 ctx eq1 eq2 eqTy ⟨r1, hr1⟩ heq1.wellTyped heq2.wellTyped hqn
        unstepF eqTyW r2 hr2 rem2 hqW h ← h
        have redQ := whnf_sound env true r1 eqTy eqTyW ⟨r2, hr2⟩ hqW
        have hRedEq := M.reduces_to_defEqTy (M.validity heq1T) redQ
        cases eqTyW with
        | id aTy lhs rhs =>
          have heq1I : HasType env ctx eq1 (.id aTy lhs rhs) := .conv heq1T hRedEq
          have heq2I : HasType env ctx eq2 (.id aTy lhs rhs) := .conv heq2T hRedEq
          have eqEqI : DefEq env ctx (.id aTy lhs rhs) eq1 eq2 := .conv eqEq hRedEq
          obtain ⟨_, hid⟩ := isType_small_of_ne M.envClosed (M.validity heq1I) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
          obtain ⟨_, haT, hlT, hrT, _⟩ := hasType_inv hid
          have ⟨_, eqA1, eqL1, eqR1⟩ := M.idInj (M.typeUniqueness heq1 heq1I)
          have ⟨_, eqA2, eqL2, eqR2⟩ := M.idInj (M.typeUniqueness heq2 heq2I)
          have eqL1_a : DefEq env ctx aTy l1 lhs := .conv eqL1 (.ofSort eqA1)
          have eqR1_a : DefEq env ctx aTy r1E rhs := .conv eqR1 (.ofSort eqA1)
          have eqL2_a : DefEq env ctx aTy l2 lhs := .conv eqL2 (.ofSort eqA2)
          have eqR2_a : DefEq env ctx aTy r2E rhs := .conv eqR2 (.ofSort eqA2)
          have hwfA : CtxWF env (ctx.push aTy) := .cons hwf haT
          have hv0A : HasType env (ctx.push aTy) (.var 0) (lift aTy 1 0) := hasType_var0 ctx aTy hwfA
          have hctx1 : CtxDefEq env
              ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)))
              ((ctx.push a1).push (.id (lift a1 1 0) (lift l1 1 0) (.var 0))) :=
            M.ctxDefEq_push (M.ctxDefEq_push (.refl ctx) (.symm eqA1))
              (.congId (by simpa [lift] using M.liftCong (M.ext1 ctx aTy) hwfA (.symm eqA1))
                       (by simpa [lift] using M.liftCong (M.ext1 ctx aTy) hwfA (.symm eqL1_a)) (.refl hv0A))
          have hctx2 : CtxDefEq env
              ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)))
              ((ctx.push a2).push (.id (lift a2 1 0) (lift l2 1 0) (.var 0))) :=
            M.ctxDefEq_push (M.ctxDefEq_push (.refl ctx) (.symm eqA2))
              (.congId (by simpa [lift] using M.liftCong (M.ext1 ctx aTy) hwfA (.symm eqA2))
                       (by simpa [lift] using M.liftCong (M.ext1 ctx aTy) hwfA (.symm eqL2_a)) (.refl hv0A))
          have hm1' := M.ctxConvHasType hctx1 hm1
          have hm2' := M.ctxConvHasType hctx2 hm2
          unstepF eqM r3 hr3 rem3 hM h ← h
          cases eqM with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqM_ty := (ih r2 (by omega)).1
              ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)))
              m1 m2 ⟨r3, hr3⟩ hm1'.isType hm2'.isType hM
            have eqM' := M.defEqTy_to_defEq hm1' eqM_ty
            have hsubId : ∀ x, subst (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) x = .id aTy lhs x := by
              intro x
              simp only [subst, substAt,
                show substAt (lift aTy 1 0) x 0 = aTy from substLift1_uncond aTy x,
                show substAt (lift lhs 1 0) x 0 = lhs from substLift1_uncond lhs x,
                beq_self_eq_true, ↓reduceIte, lift_zero]
            have hrefl1 : DefEq env ctx (.id aTy lhs l1) (.refl a1 l1) (.refl aTy lhs) := by
              obtain ⟨_, hid1⟩ := isType_small_of_ne M.envClosed (M.validity heq1) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
              obtain ⟨_, ha1T, hl1T, _, _⟩ := hasType_inv hid1
              exact .congRefl eqL1_a
                (.conv (.refl ha1T hl1T) (.ofSort (.congId eqA1 eqL1 (.refl hl1T))))
                (.conv (.refl haT hlT) (.ofSort (.congId (.refl haT) (.refl hlT) (.symm eqL1_a))))
            have hrefl2 : DefEq env ctx (.id aTy lhs l2) (.refl a2 l2) (.refl aTy lhs) := by
              obtain ⟨_, hid2⟩ := isType_small_of_ne M.envClosed (M.validity heq2) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
              obtain ⟨_, ha2T, hl2T, _, _⟩ := hasType_inv hid2
              exact .congRefl eqL2_a
                (.conv (.refl ha2T hl2T) (.ofSort (.congId eqA2 eqL2 (.refl hl2T))))
                (.conv (.refl haT hlT) (.ofSort (.congId (.refl haT) (.refl hlT) (.symm eqL2_a))))
            have hc1' : HasType env ctx c1 (subst2 m1 lhs (.refl aTy lhs)) :=
              .conv hc1 (subst2ValCongTy M.envClosed hm1'.isType eqL1_a (by rw [hsubId]; exact hrefl1))
            have hc2' : HasType env ctx c2 (subst2 m1 lhs (.refl aTy lhs)) :=
              .conv hc2 (subst2CongTy M.envClosed (.symm eqM_ty) eqL2_a (by rw [hsubId]; exact hrefl2))
            unstepF eqC r4 hr4 rem4 hC h ← h
            cases eqC with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases okFuel_ok h
            | true =>
              simp only [↓reduceIte] at h
              have hty := okFuel_ok h; cases hty
              have eqC' := (ih r3 (by omega)).2.1 ctx c1 c2 _ ⟨r4, hr4⟩ hc1' hc2' hC
              have heq1_r1 : DefEq env ctx (.id aTy lhs r1E) eq1 eq1 :=
                .refl (.conv heq1I (.ofSort (.congId (.refl haT) (.refl hlT) (.symm eqR1_a))))
              have heq2_r2 : DefEq env ctx (.id aTy lhs r2E) eq2 eq1 :=
                .conv (.symm eqEqI) (.ofSort (.congId (.refl haT) (.refl hlT) (.symm eqR2_a)))
              have ht1 : HasType env ctx (.j m1 c1 eq1) (subst2 m1 rhs eq1) :=
                .conv (.j heq1 hm1 hc1) (subst2ValCongTy M.envClosed hm1'.isType eqR1_a (by rw [hsubId]; exact heq1_r1))
              have ht2 : HasType env ctx (.j m2 c2 eq2) (subst2 m1 rhs eq1) :=
                .conv (.j heq2 hm2 hc2) (subst2CongTy M.envClosed (.symm eqM_ty) eqR2_a (by rw [hsubId]; exact heq2_r2))
              exact ⟨.congJ haT hlT eqEqI eqM' eqC' ht2, ht1, ht2⟩
        | _ => cases okFuel_ok h
    | _ => cases okFuel_ok h
  | elimW m1 st1 s1 =>
    cases b with
    | elimW m2 st2 s2 =>
      obtain ⟨sh1, p1, lm1, hs1, hm1, hst1, _⟩ := hasType_inv hta
      obtain ⟨sh2, p2, _, hs2, hm2, hst2, _⟩ := hasType_inv htb
      unstepF sTyOpt r1 hr1 rem1 hsn h ← h
      cases sTyOpt with
      | none => cases okFuel_ok h
      | some sTy =>
        obtain ⟨eqS, hs1T, hs2T⟩ :=
          (ih fuel' (by omega)).2.2.2.2.2.2.1 ctx s1 s2 sTy ⟨r1, hr1⟩ hs1.wellTyped hs2.wellTyped hsn
        unstepF sTyW r2 hr2 rem2 hsW h ← h
        have redS := whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ hsW
        have hRedEq := M.reduces_to_defEqTy (M.validity hs1T) redS
        cases sTyW with
        | w shape pos =>
          have hs1W : HasType env ctx s1 (.w shape pos) := .conv hs1T hRedEq
          have hs2W : HasType env ctx s2 (.w shape pos) := .conv hs2T hRedEq
          have eqSW : DefEq env ctx (.w shape pos) s1 s2 := .conv eqS hRedEq
          obtain ⟨_, hwt⟩ := isType_small_of_ne M.envClosed (M.validity hs1W) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
          obtain ⟨l1, l2, hshT, hpT, _⟩ := hasType_inv hwt
          have hw1 := M.typeUniqueness hs1 hs1W
          have hw2 := M.typeUniqueness hs2 hs2W
          have hw1S := M.defEqTy_to_defEq (.w hshT hpT) (.symm hw1)
          have hw2S := M.defEqTy_to_defEq (.w hshT hpT) (.symm hw2)
          have hm1' := M.ctxConvHasType (M.ctxDefEq_push (.refl ctx) hw1S) hm1
          have hm2' := M.ctxConvHasType (M.ctxDefEq_push (.refl ctx) hw2S) hm2
          unstepF eqM r3 hr3 rem3 hM h ← h
          cases eqM with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqM_ty := (ih r2 (by omega)).1 (ctx.push (.w shape pos)) m1 m2 ⟨r3, hr3⟩ hm1'.isType hm2'.isType hM
            have eqM' := M.defEqTy_to_defEq hm1' eqM_ty
            let fTy := Expr.pi pos (lift (.w shape pos) 2 0)
            let ihTy := Expr.pi (lift pos 1 0) (subst (lift m1 3 1) (.app (.var 1) (.var 0)))
            let ctx3 := ((ctx.push shape).push fTy).push ihTy
            have hwfSh : CtxWF env (ctx.push shape) := .cons hwf hshT
            have hwfShP : CtxWF env ((ctx.push shape).push pos) := .cons hwfSh hpT
            have hfTyT : HasType env (ctx.push shape) fTy (.sort (max l2 (max l1 l2))) :=
              .pi hpT (by simpa [lift] using M.weaken (M.ext2 ctx shape pos) hwfShP (.w hshT hpT))
            have hwf2 : CtxWF env ((ctx.push shape).push fTy) := .cons hwfSh hfTyT
            have hpos1 : HasType env ((ctx.push shape).push fTy) (lift pos 1 0) (.sort l2) := by
              simpa [lift] using M.weaken (M.ext1 (ctx.push shape) fTy) hwf2 hpT
            have hwf2p : CtxWF env (((ctx.push shape).push fTy).push (lift pos 1 0)) := .cons hwf2 hpos1
            have happ10 : HasType env (((ctx.push shape).push fTy).push (lift pos 1 0))
                (.app (.var 1) (.var 0)) (lift (.w shape pos) 3 0) := by
              have hv1 : HasType env (((ctx.push shape).push fTy).push (lift pos 1 0)) (.var 1)
                  (.pi (lift pos 2 0) (lift (.w shape pos) 4 0)) := by
                have h := hasType_var1_of3 (env := env) ctx shape fTy (lift pos 1 0) hwf2p
                have hlf : lift fTy 2 0 = .pi (lift pos 2 0) (lift (.w shape pos) 4 0) := by
                  have hpi : lift (.pi pos (lift (.w shape pos) 2 0)) 2 0 =
                      .pi (lift pos 2 0) (lift (lift (.w shape pos) 2 0) 2 1) := by
                    rw [lift]; simp
                  rw [show fTy = .pi pos (lift (.w shape pos) 2 0) from rfl, hpi,
                    lift_lift (.w shape pos) 2 2 0 1 (by omega) (by omega)]
                rwa [hlf] at h
              have hv0 : HasType env (((ctx.push shape).push fTy).push (lift pos 1 0)) (.var 0)
                  (lift pos 2 0) := by
                have h := hasType_var0 (env := env) ((ctx.push shape).push fTy) (lift pos 1 0) hwf2p
                rwa [lift_lift pos 1 1 0 0 (by omega) (by omega)] at h
              have ha := HasType.app hv1 hv0
              have hsub : subst (lift (.w shape pos) 4 0) (.var 0) = lift (.w shape pos) 3 0 :=
                substAt_lift_same (.w shape pos) (.var 0) 4 0 0 (by omega) (by omega)
              rwa [hsub] at ha
            have hihTyT : HasType env ((ctx.push shape).push fTy) ihTy (.sort _) :=
              .pi hpos1 (by simpa [subst, substAt, lift] using M.substHasType (M.weakenUnder1 (M.ext3 ctx shape fTy (lift pos 1 0)) hwf2p hm1') happ10)
            have hwf3 : CtxWF env ctx3 := .cons hwf2 hihTyT
            have hconvStep : ∀ {sh' p' m' st'},
                HasType env ctx s1 (.w sh' p') ∨ HasType env ctx s2 (.w sh' p') →
                DefEqTy env ctx (.w sh' p') (.w shape pos) →
                DefEqTy env (ctx.push (.w shape pos)) m1 m' →
                HasType env
                  (((ctx.push sh').push (.pi p' (lift (.w sh' p') 2 0))).push
                    (.pi (lift p' 1 0) (subst (lift m' 3 1) (.app (.var 1) (.var 0)))))
                  st' (subst (lift m' 3 1) (.sup (lift sh' 3 0) (lift p' 3 1) (.var 2) (.var 1))) →
                HasType env ctx3 st'
                  (subst (lift m1 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) := by
              intro sh' p' m' st' hsw hw' eqMm' hst'
              have ⟨⟨lsh', eqSh'⟩, ⟨lp', eqP'⟩⟩ := M.wInj hw'
              have eqSh'Rev : DefEq env ctx (.sort lsh') shape sh' := .symm eqSh'
              have hctx1 : CtxDefEq env (ctx.push shape) (ctx.push sh') :=
                M.ctxDefEq_push (.refl ctx) eqSh'Rev
              have eqP'Rev : DefEq env (ctx.push shape) (.sort lp') pos p' :=
                M.ctxConvDefEq hctx1 (.symm eqP')
              have hw'RevS : DefEq env ctx (.sort (max l1 l2)) (.w shape pos) (.w sh' p') :=
                M.defEqTy_to_defEq (.w hshT hpT) (.symm hw')
              have ⟨_, hwt'⟩ : ∃ l, HasType env ctx (.w sh' p') (.sort l) := by
                rcases hsw with h1 | h2
                · exact isType_small_of_ne M.envClosed (M.validity h1) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
                · exact isType_small_of_ne M.envClosed (M.validity h2) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
              obtain ⟨_, _, hsh'T, hp'T, _⟩ := hasType_inv hwt'
              have hw'S : DefEq env ctx (.sort _) (.w sh' p') (.w shape pos) :=
                M.defEqTy_to_defEq (.w hsh'T hp'T) hw'
              have hctx2 : CtxDefEq env ((ctx.push shape).push fTy)
                  ((ctx.push sh').push (.pi p' (lift (.w sh' p') 2 0))) := by
                have hp'2 := (defEq_reg M.envClosed eqP'Rev).2
                have hwfShP' : CtxWF env ((ctx.push shape).push p') := .cons hwfSh hp'2
                have hw2_p' : HasType env ((ctx.push shape).push p') (lift (.w sh' p') 2 0) (.sort (max l1 l2)) := by
                  simpa [lift] using M.weaken (M.ext2 ctx shape p') hwfShP' (defEq_reg M.envClosed hw'RevS).2
                exact M.ctxDefEq_push hctx1
                  (.congPi eqP'Rev (by simpa [lift] using M.liftCong (M.ext2 ctx shape pos) hwfShP hw'RevS) hw2_p')
              have hctx3 : CtxDefEq env ctx3
                  (((ctx.push sh').push (.pi p' (lift (.w sh' p') 2 0))).push
                    (.pi (lift p' 1 0) (subst (lift m' 3 1) (.app (.var 1) (.var 0))))) := by
                have hpos1Eq : DefEq env ((ctx.push shape).push fTy) (.sort lp') (lift pos 1 0) (lift p' 1 0) := by
                  simpa [lift] using M.liftCong (M.ext1 (ctx.push shape) fTy) hwf2 eqP'Rev
                have hsubM_ty : DefEqTy env (((ctx.push shape).push fTy).push (lift pos 1 0))
                    (subst (lift m1 3 1) (.app (.var 1) (.var 0)))
                    (subst (lift m' 3 1) (.app (.var 1) (.var 0))) :=
                  subst_defEqTy M.envClosed
                    (by simpa [lift] using M.liftUnder1CongTy (M.ext3 ctx shape fTy (lift pos 1 0)) hwf2p eqMm') happ10
                have hsubM_t1 : HasType env (((ctx.push shape).push fTy).push (lift pos 1 0))
                    (subst (lift m1 3 1) (.app (.var 1) (.var 0))) (.sort lm1) := by
                  simpa [subst, substAt, lift] using M.substHasType (M.weakenUnder1 (M.ext3 ctx shape fTy (lift pos 1 0)) hwf2p hm1') happ10
                have hsubM_s := M.defEqTy_to_defEq hsubM_t1 hsubM_ty
                have hsubM_2 : HasType env (((ctx.push shape).push fTy).push (lift p' 1 0))
                    (subst (lift m' 3 1) (.app (.var 1) (.var 0))) (.sort lm1) :=
                  M.ctxConvHasType (M.ctxDefEq_push (.refl _) (.symm hpos1Eq)) (defEq_reg M.envClosed hsubM_s).2
                exact M.ctxDefEq_push hctx2 (.congPi hpos1Eq hsubM_s hsubM_2)
              have hst1 := M.ctxConvHasType hctx3 hst'
              have hsup1 : HasType env ctx3 (.sup (lift sh' 3 0) (lift p' 3 1) (.var 2) (.var 1))
                  (lift (.w shape pos) 3 0) := by
                have hvar2 : HasType env ctx3 (.var 2) (lift sh' 3 0) :=
                  .conv (hasType_var2 ctx shape fTy ihTy hwf3)
                    (.ofSort (by simpa [lift] using M.liftCong (M.ext3 ctx shape fTy ihTy) hwf3 eqSh'Rev))
                have hvar1 : HasType env ctx3 (.var 1)
                    (.pi (subst (lift p' 3 1) (.var 2)) (lift (.w (lift sh' 3 0) (lift p' 3 1)) 1 0)) := by
                  have hv : HasType env ctx3 (.var 1)
                      (.pi (lift pos 2 0) (lift (lift (.w shape pos) 2 0) 2 1)) :=
                    hasType_var1_of3 (env := env) ctx shape fTy ihTy hwf3
                  have hsubP : subst (lift p' 3 1) (.var 2) = lift p' 2 0 := substLift3Var2_uncond p'
                  have hlc : lift (lift (.w shape pos) 2 0) 2 1 = lift (lift (.w shape pos) 3 0) 1 0 :=
                    liftComposeW_uncond (.w shape pos)
                  rw [hlc] at hv
                  have hp2Eq : DefEq env ctx3 (.sort lp') (lift pos 2 0) (lift p' 2 0) := by
                    simpa [lift] using M.liftCong (M.ext2 (ctx.push shape) fTy ihTy) hwf3 eqP'Rev
                  have hwf3p1 : CtxWF env (ctx3.push (lift pos 2 0)) := .cons hwf3 (defEq_reg M.envClosed hp2Eq).1
                  have hwf3p2 : CtxWF env (ctx3.push (lift p' 2 0)) := .cons hwf3 (defEq_reg M.envClosed hp2Eq).2
                  have hconv : DefEqTy env ctx3
                      (.pi (lift pos 2 0) (lift (lift (.w shape pos) 3 0) 1 0))
                      (.pi (lift p' 2 0) (lift (lift (.w sh' p') 3 0) 1 0)) :=
                    .topPi hp2Eq
                      (M.liftCongTy (M.ext1 ctx3 _) hwf3p1 (M.liftCongTy (M.ext3 ctx shape fTy ihTy) hwf3 (.symm hw')))
                      (M.liftCongTy (M.ext1 ctx3 _) hwf3p2 (M.liftCongTy (M.ext3 ctx shape fTy ihTy) hwf3 hw'.isType_left))
                  have hGoal := HasType.conv hv hconv
                  rw [hsubP]; exact hGoal
                have hsupRaw : HasType env ctx3 (.sup (lift sh' 3 0) (lift p' 3 1) (.var 2) (.var 1))
                    (.w (lift sh' 3 0) (lift p' 3 1)) :=
                  .sup (by simpa [lift] using M.weaken (M.ext3 ctx shape fTy ihTy) hwf3 hsh'T)
                       (by simpa [lift] using M.weakenUnder1 (M.ext3 ctx shape fTy ihTy) hwf3 hp'T)
                       hvar2 hvar1
                exact .conv (by simpa [lift] using hsupRaw) (M.liftCongTy (M.ext3 ctx shape fTy ihTy) hwf3 hw')
              have hsup2 : HasType env ctx3 (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))
                  (lift (.w shape pos) 3 0) := by
                have hvar2 : HasType env ctx3 (.var 2) (lift shape 3 0) :=
                  hasType_var2 ctx shape fTy ihTy hwf3
                have hvar1 : HasType env ctx3 (.var 1)
                    (.pi (subst (lift pos 3 1) (.var 2)) (lift (.w (lift shape 3 0) (lift pos 3 1)) 1 0)) := by
                  have hv : HasType env ctx3 (.var 1)
                      (.pi (lift pos 2 0) (lift (lift (.w shape pos) 2 0) 2 1)) :=
                    hasType_var1_of3 (env := env) ctx shape fTy ihTy hwf3
                  have hsubP : subst (lift pos 3 1) (.var 2) = lift pos 2 0 := substLift3Var2_uncond pos
                  have hlc : lift (lift (.w shape pos) 2 0) 2 1 = lift (lift (.w shape pos) 3 0) 1 0 :=
                    liftComposeW_uncond (.w shape pos)
                  rw [hlc] at hv; rw [hsubP]; exact hv
                have hsupRaw : HasType env ctx3 (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))
                    (.w (lift shape 3 0) (lift pos 3 1)) :=
                  .sup (by simpa [lift] using M.weaken (M.ext3 ctx shape fTy ihTy) hwf3 hshT)
                       (by simpa [lift] using M.weakenUnder1 (M.ext3 ctx shape fTy ihTy) hwf3 hpT)
                       hvar2 hvar1
                simpa [lift] using hsupRaw
              have heqSup : DefEq env ctx3 (lift (.w shape pos) 3 0)
                  (.sup (lift sh' 3 0) (lift p' 3 1) (.var 2) (.var 1))
                  (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1)) := by
                have hvar2 := hasType_var2 ctx shape fTy ihTy hwf3
                have hvar1 : HasType env ctx3 (.var 1)
                    (.pi (subst (lift pos 3 1) (.var 2)) (lift (.w (lift shape 3 0) (lift pos 3 1)) 1 0)) := by
                  have hv : HasType env ctx3 (.var 1) (.pi (lift pos 2 0) (lift (lift (.w shape pos) 2 0) 2 1)) :=
                    hasType_var1_of3 (env := env) ctx shape fTy ihTy hwf3
                  rw [liftComposeW_uncond (.w shape pos)] at hv; rw [substLift3Var2_uncond pos]; exact hv
                simpa [lift] using DefEq.congSup (.refl hvar2) (.refl hvar1)
                  (by simpa [lift] using hsup1) (by simpa [lift] using hsup2)
              exact .conv hst1
                (substCongTy M.envClosed
                  (by simpa [lift] using M.liftUnder1CongTy (M.ext3 ctx shape fTy ihTy) hwf3 (.symm eqMm')) heqSup)
            have hst1' := hconvStep (Or.inl hs1) hw1 hm1'.isType hst1
            have hst2' := hconvStep (Or.inr hs2) hw2 eqM_ty hst2
            unstepF eqSt r4 hr4 rem4 hSt h ← h
            cases eqSt with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases okFuel_ok h
            | true =>
              simp only [↓reduceIte] at h
              have hty := okFuel_ok h; cases hty
              have eqSt' := (ih r3 (by omega)).2.1 ctx3 st1 st2 _ ⟨r4, hr4⟩ hst1' hst2' hSt
              have ht1 : HasType env ctx (.elimW m1 st1 s1) (subst m1 s1) := .elimW hs1 hm1 hst1
              have ht2 : HasType env ctx (.elimW m2 st2 s2) (subst m1 s1) :=
                .conv (.elimW hs2 hm2 hst2) (substCongTy M.envClosed (.symm eqM_ty) (.symm eqSW))
              exact ⟨.congElimW hshT hpT eqSW eqM' eqSt' ht2, ht1, ht2⟩
        | _ => cases okFuel_ok h
    | _ => cases okFuel_ok h
  | elimWf m1 st1 s1 =>
    cases b with
    | elimWf m2 st2 s2 =>
      obtain ⟨l1, sh1, ar1, lm1, hs1, hm1, hst1, _⟩ := hasType_inv hta
      obtain ⟨l2, sh2, ar2, _, hs2, hm2, hst2, _⟩ := hasType_inv htb
      unstepF sTyOpt r1 hr1 rem1 hsn h ← h
      cases sTyOpt with
      | none => cases okFuel_ok h
      | some sTy =>
        obtain ⟨eqS, hs1T, hs2T⟩ :=
          (ih fuel' (by omega)).2.2.2.2.2.2.1 ctx s1 s2 sTy ⟨r1, hr1⟩ hs1.wellTyped hs2.wellTyped hsn
        unstepF sTyW r2 hr2 rem2 hsW h ← h
        have redS := whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ hsW
        have hRedEq := M.reduces_to_defEqTy (M.validity hs1T) redS
        cases sTyW with
        | wf l shape arity =>
          have hs1W : HasType env ctx s1 (.wf l shape arity) := .conv hs1T hRedEq
          have hs2W : HasType env ctx s2 (.wf l shape arity) := .conv hs2T hRedEq
          have eqSW : DefEq env ctx (.wf l shape arity) s1 s2 := .conv eqS hRedEq
          obtain ⟨_, hwt⟩ := isType_small_of_ne M.envClosed (M.validity hs1W) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
          obtain ⟨hlne, hshT, harT, _⟩ := hasType_inv hwt
          have hw1 := M.typeUniqueness hs1 hs1W
          have hw2 := M.typeUniqueness hs2 hs2W
          have ⟨hl1, _, _⟩ := M.wfInjFull hw1; subst l
          have ⟨hl2, _, _⟩ := M.wfInjFull hw2; subst l2
          have hw1S := M.defEqTy_to_defEq (.wf hlne hshT harT) (.symm hw1)
          have hw2S := M.defEqTy_to_defEq (.wf hlne hshT harT) (.symm hw2)
          have hm1' := M.ctxConvHasType (M.ctxDefEq_push (.refl ctx) hw1S) hm1
          have hm2' := M.ctxConvHasType (M.ctxDefEq_push (.refl ctx) hw2S) hm2
          unstepF eqM r3 hr3 rem3 hM h ← h
          cases eqM with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqM_ty := (ih r2 (by omega)).1 (ctx.push (.wf l1 shape arity)) m1 m2 ⟨r3, hr3⟩ hm1'.isType hm2'.isType hM
            have eqM' := M.defEqTy_to_defEq hm1' eqM_ty
            let wfTy := Expr.wf l1 shape arity
            let csTy := mkVec l1 (lift wfTy 1 0) arity
            let ihTy := Expr.pi (mkFin (lift arity 1 0))
              (subst (lift m1 3 1) (mkNth l1 (lift wfTy 3 0) (lift arity 2 0) (.var 1) (.var 0)))
            let ctx3 := ((ctx.push shape).push csTy).push ihTy
            have hwfSh : CtxWF env (ctx.push shape) := .cons hwf hshT
            have hcsTyT : HasType env (ctx.push shape) csTy (.sort l1) :=
              hasType_mkVec M.envClosed hlne (by simpa [wfTy, lift] using M.weaken (M.ext1 ctx shape) hwfSh (.wf hlne hshT harT)) harT
            have hwf2 : CtxWF env ((ctx.push shape).push csTy) := .cons hwfSh hcsTyT
            have hfin1T : HasType env ((ctx.push shape).push csTy) (mkFin (lift arity 1 0)) (.sort 0) :=
              hasType_mkFin (by simpa [lift] using M.weaken (M.ext1 (ctx.push shape) csTy) hwf2 harT)
            have hwf2f : CtxWF env (((ctx.push shape).push csTy).push (mkFin (lift arity 1 0))) := .cons hwf2 hfin1T
            have hnthTy : HasType env (((ctx.push shape).push csTy).push (mkFin (lift arity 1 0)))
                (mkNth l1 (lift wfTy 3 0) (lift arity 2 0) (.var 1) (.var 0)) (lift wfTy 3 0) := by
              have hwf3T : HasType env (((ctx.push shape).push csTy).push (mkFin (lift arity 1 0)))
                  (lift wfTy 3 0) (.sort l1) := by
                simpa [wfTy, lift] using
                  M.weaken (M.ext3 ctx shape csTy (mkFin (lift arity 1 0))) hwf2f (.wf hlne hshT harT)
              have har2 : HasType env (((ctx.push shape).push csTy).push (mkFin (lift arity 1 0)))
                  (lift arity 2 0) .nat := by
                simpa [lift] using M.weaken (M.ext2 (ctx.push shape) csTy (mkFin (lift arity 1 0))) hwf2f harT
              have hcs1 : HasType env (((ctx.push shape).push csTy).push (mkFin (lift arity 1 0)))
                  (.var 1) (mkVec l1 (lift wfTy 3 0) (lift arity 2 0)) := by
                have hv := hasType_var1_of3 (env := env) ctx shape csTy (mkFin (lift arity 1 0)) hwf2f
                have hlc : lift csTy 2 0 = mkVec l1 (lift wfTy 3 0) (lift arity 2 0) := by
                  simp only [csTy, lift_mkVec, lift_lift wfTy 1 2 0 0 (by omega) (by omega)]
                rwa [hlc] at hv
              have hidx0 : HasType env (((ctx.push shape).push csTy).push (mkFin (lift arity 1 0)))
                  (.var 0) (mkFin (lift arity 2 0)) := by
                have hv := hasType_var0 (env := env) ((ctx.push shape).push csTy) (mkFin (lift arity 1 0)) hwf2f
                have hlf : lift (mkFin (lift arity 1 0)) 1 0 = mkFin (lift arity 2 0) := by
                  rw [lift_mkFin, lift_lift arity 1 1 0 0 (by omega) (by omega)]
                rwa [hlf] at hv
              exact hasType_mkNth M.envClosed hlne hwf3T har2 hcs1 hidx0
            have hihTyT : HasType env ((ctx.push shape).push csTy) ihTy (.sort _) :=
              .pi hfin1T (by simpa [subst, substAt, lift] using M.substHasType (M.weakenUnder1 (M.ext3 ctx shape csTy (mkFin (lift arity 1 0))) hwf2f hm1') hnthTy)
            have hwf3 : CtxWF env ctx3 := .cons hwf2 hihTyT
            have hconvStep : ∀ {sh' ar' m' st'},
                HasType env ctx s1 (.wf l1 sh' ar') ∨ HasType env ctx s2 (.wf l1 sh' ar') →
                DefEqTy env ctx (.wf l1 sh' ar') wfTy →
                DefEqTy env (ctx.push wfTy) m1 m' →
                HasType env
                  (((ctx.push sh').push (mkVec l1 (lift (.wf l1 sh' ar') 1 0) ar')).push
                    (.pi (mkFin (lift ar' 1 0))
                      (subst (lift m' 3 1)
                        (mkNth l1 (lift (.wf l1 sh' ar') 3 0) (lift ar' 2 0) (.var 1) (.var 0)))))
                  st' (subst (lift m' 3 1) (.supf l1 (lift sh' 3 0) (lift ar' 3 1) (.var 2) (.var 1))) →
                HasType env ctx3 st'
                  (subst (lift m1 3 1) (.supf l1 (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) := by
              intro sh' ar' m' st' hsw hw' eqMm' hst'
              have ⟨eqSh', eqAr'⟩ := M.wfInj hw'
              have hctx1 : CtxDefEq env (ctx.push shape) (ctx.push sh') :=
                M.ctxDefEq_push (.refl ctx) (.symm eqSh')
              have eqAr'Rev : DefEq env (ctx.push shape) .nat arity ar' :=
                M.ctxConvDefEq hctx1 (.symm eqAr')
              have hw'RevS : DefEq env ctx (.sort l1) wfTy (.wf l1 sh' ar') :=
                M.defEqTy_to_defEq (.wf hlne hshT harT) (.symm hw')
              have hctx2 : CtxDefEq env ((ctx.push shape).push csTy)
                  ((ctx.push sh').push (mkVec l1 (lift (.wf l1 sh' ar') 1 0) ar')) :=
                M.ctxDefEq_push hctx1
                  (M.defEq_mkVec hlne (by simpa [lift] using M.liftCong (M.ext1 ctx shape) hwfSh hw'RevS) eqAr'Rev)
              have ⟨_, hwt'⟩ : ∃ l, HasType env ctx (.wf l1 sh' ar') (.sort l) := by
                rcases hsw with h1 | h2
                · exact isType_small_of_ne M.envClosed (M.validity h1) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
                · exact isType_small_of_ne M.envClosed (M.validity h2) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
              obtain ⟨_, hsh'T, har'T, _⟩ := hasType_inv hwt'
              have hctx3 : CtxDefEq env ctx3
                  (((ctx.push sh').push (mkVec l1 (lift (.wf l1 sh' ar') 1 0) ar')).push
                    (.pi (mkFin (lift ar' 1 0))
                      (subst (lift m' 3 1)
                        (mkNth l1 (lift (.wf l1 sh' ar') 3 0) (lift ar' 2 0) (.var 1) (.var 0))))) := by
                have hfinEq : DefEq env ((ctx.push shape).push csTy) (.sort 0)
                    (mkFin (lift arity 1 0)) (mkFin (lift ar' 1 0)) :=
                  M.defEq_mkFin (by simpa [lift] using M.liftCong (M.ext1 (ctx.push shape) csTy) hwf2 eqAr'Rev)
                have hcs1_2f : HasType env (((ctx.push shape).push csTy).push (mkFin (lift arity 1 0)))
                    (.var 1) (mkVec l1 (lift wfTy 3 0) (lift arity 2 0)) := by
                  have hv := hasType_var1_of3 (env := env) ctx shape csTy (mkFin (lift arity 1 0)) hwf2f
                  have hlc : lift csTy 2 0 = mkVec l1 (lift wfTy 3 0) (lift arity 2 0) := by
                    simp only [csTy, lift_mkVec, lift_lift wfTy 1 2 0 0 (by omega) (by omega)]
                  rwa [hlc] at hv
                have hidx0_2f : HasType env (((ctx.push shape).push csTy).push (mkFin (lift arity 1 0)))
                    (.var 0) (mkFin (lift arity 2 0)) := by
                  have hv := hasType_var0 (env := env) ((ctx.push shape).push csTy) (mkFin (lift arity 1 0)) hwf2f
                  have hlf : lift (mkFin (lift arity 1 0)) 1 0 = mkFin (lift arity 2 0) := by
                    rw [lift_mkFin, lift_lift arity 1 1 0 0 (by omega) (by omega)]
                  rwa [hlf] at hv
                have hnthEq : DefEq env (((ctx.push shape).push csTy).push (mkFin (lift arity 1 0)))
                    (lift wfTy 3 0)
                    (mkNth l1 (lift wfTy 3 0) (lift arity 2 0) (.var 1) (.var 0))
                    (mkNth l1 (lift (.wf l1 sh' ar') 3 0) (lift ar' 2 0) (.var 1) (.var 0)) :=
                  M.defEq_mkNth hlne
                    (by simpa [lift] using M.liftCong (M.ext3 ctx shape csTy _) hwf2f hw'RevS)
                    (by simpa [lift] using M.liftCong (M.ext2 (ctx.push shape) csTy _) hwf2f eqAr'Rev)
                    (.refl hcs1_2f) (.refl hidx0_2f)
                have hsubM_ty : DefEqTy env (((ctx.push shape).push csTy).push (mkFin (lift arity 1 0)))
                    (subst (lift m1 3 1) (mkNth l1 (lift wfTy 3 0) (lift arity 2 0) (.var 1) (.var 0)))
                    (subst (lift m' 3 1) (mkNth l1 (lift (.wf l1 sh' ar') 3 0) (lift ar' 2 0) (.var 1) (.var 0))) :=
                  substCongTy M.envClosed
                    (by simpa [lift] using M.liftUnder1CongTy (M.ext3 ctx shape csTy _) hwf2f eqMm') hnthEq
                have hsubM_t1 : HasType env (((ctx.push shape).push csTy).push (mkFin (lift arity 1 0)))
                    (subst (lift m1 3 1) (mkNth l1 (lift wfTy 3 0) (lift arity 2 0) (.var 1) (.var 0))) (.sort lm1) := by
                  simpa [subst, substAt, lift] using M.substHasType (M.weakenUnder1 (M.ext3 ctx shape csTy _) hwf2f hm1') hnthTy
                have hsubM_s := M.defEqTy_to_defEq hsubM_t1 hsubM_ty
                have hsubM_2 : HasType env (((ctx.push shape).push csTy).push (mkFin (lift ar' 1 0)))
                    (subst (lift m' 3 1) (mkNth l1 (lift (.wf l1 sh' ar') 3 0) (lift ar' 2 0) (.var 1) (.var 0))) (.sort lm1) :=
                  M.ctxConvHasType (M.ctxDefEq_push (.refl _) (.symm hfinEq)) (defEq_reg M.envClosed hsubM_s).2
                exact M.ctxDefEq_push hctx2 (.congPi hfinEq hsubM_s hsubM_2)
              have hst1 := M.ctxConvHasType hctx3 hst'
              have hsup1 : HasType env ctx3 (.supf l1 (lift sh' 3 0) (lift ar' 3 1) (.var 2) (.var 1))
                  (lift wfTy 3 0) := by
                have hvar2 : HasType env ctx3 (.var 2) (lift sh' 3 0) :=
                  .conv (hasType_var2 ctx shape csTy ihTy hwf3)
                    (.ofSort (by simpa [lift] using M.liftCong (M.ext3 ctx shape csTy ihTy) hwf3 (.symm eqSh')))
                have hvar1 : HasType env ctx3 (.var 1)
                    (mkVec l1 (.wf l1 (lift sh' 3 0) (lift ar' 3 1)) (subst (lift ar' 3 1) (.var 2))) := by
                  have hv : HasType env ctx3 (.var 1)
                      (.elimNat (.sort l1) (.unit l1)
                        (.sigma (lift (lift (lift wfTy 1 0) 2 0) 2 2) (.var 1)) (lift arity 2 0)) :=
                    hasType_var1_of3 (env := env) ctx shape csTy ihTy hwf3
                  have hlc : lift (lift (lift wfTy 1 0) 2 0) 2 2 = lift (lift wfTy 3 0) 2 0 :=
                    liftComposeWf_uncond wfTy
                  have hsubAr : subst (lift ar' 3 1) (.var 2) = lift ar' 2 0 := substLift3Var2_uncond ar'
                  rw [hlc] at hv
                  have hv' : HasType env ctx3 (.var 1) (mkVec l1 (lift wfTy 3 0) (lift arity 2 0)) := hv
                  have hconv : DefEq env ctx3 (.sort l1)
                      (mkVec l1 (lift wfTy 3 0) (lift arity 2 0))
                      (mkVec l1 (lift (.wf l1 sh' ar') 3 0) (lift ar' 2 0)) :=
                    M.defEq_mkVec hlne (by simpa [lift] using M.liftCong (M.ext3 ctx shape csTy ihTy) hwf3 hw'RevS)
                      (by simpa [lift] using M.liftCong (M.ext2 (ctx.push shape) csTy ihTy) hwf3 eqAr'Rev)
                  have hGoal := HasType.conv hv' (.ofSort hconv)
                  rw [hsubAr]; exact hGoal
                have hsupRaw : HasType env ctx3 (.supf l1 (lift sh' 3 0) (lift ar' 3 1) (.var 2) (.var 1))
                    (.wf l1 (lift sh' 3 0) (lift ar' 3 1)) :=
                  .supf hlne
                    (by simpa [lift] using M.weaken (M.ext3 ctx shape csTy ihTy) hwf3 hsh'T)
                    (by simpa [lift] using M.weakenUnder1 (M.ext3 ctx shape csTy ihTy) hwf3 har'T)
                    hvar2 hvar1
                exact .conv (by simpa [lift] using hsupRaw) (M.liftCongTy (M.ext3 ctx shape csTy ihTy) hwf3 hw')
              have hsup2 : HasType env ctx3 (.supf l1 (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))
                  (lift wfTy 3 0) := by
                have hvar2 : HasType env ctx3 (.var 2) (lift shape 3 0) :=
                  hasType_var2 ctx shape csTy ihTy hwf3
                have hvar1 : HasType env ctx3 (.var 1)
                    (mkVec l1 (.wf l1 (lift shape 3 0) (lift arity 3 1)) (subst (lift arity 3 1) (.var 2))) := by
                  have hv : HasType env ctx3 (.var 1)
                      (.elimNat (.sort l1) (.unit l1)
                        (.sigma (lift (lift (lift wfTy 1 0) 2 0) 2 2) (.var 1)) (lift arity 2 0)) :=
                    hasType_var1_of3 (env := env) ctx shape csTy ihTy hwf3
                  rw [liftComposeWf_uncond wfTy] at hv; rw [substLift3Var2_uncond arity]; exact hv
                have hsupRaw : HasType env ctx3 (.supf l1 (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))
                    (.wf l1 (lift shape 3 0) (lift arity 3 1)) :=
                  .supf hlne
                    (by simpa [lift] using M.weaken (M.ext3 ctx shape csTy ihTy) hwf3 hshT)
                    (by simpa [lift] using M.weakenUnder1 (M.ext3 ctx shape csTy ihTy) hwf3 harT)
                    hvar2 hvar1
                simpa [wfTy, lift] using hsupRaw
              have heqSup : DefEq env ctx3 (lift wfTy 3 0)
                  (.supf l1 (lift sh' 3 0) (lift ar' 3 1) (.var 2) (.var 1))
                  (.supf l1 (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1)) := by
                have hvar2 := hasType_var2 ctx shape csTy ihTy hwf3
                have hvar1 : HasType env ctx3 (.var 1)
                    (mkVec l1 (.wf l1 (lift shape 3 0) (lift arity 3 1)) (subst (lift arity 3 1) (.var 2))) := by
                  have hv : HasType env ctx3 (.var 1)
                      (.elimNat (.sort l1) (.unit l1)
                        (.sigma (lift (lift (lift wfTy 1 0) 2 0) 2 2) (.var 1)) (lift arity 2 0)) :=
                    hasType_var1_of3 (env := env) ctx shape csTy ihTy hwf3
                  rw [liftComposeWf_uncond wfTy] at hv; rw [substLift3Var2_uncond arity]; exact hv
                simpa [wfTy, lift] using DefEq.congSupf (.refl hvar2) (.refl hvar1)
                  (by simpa [wfTy, lift] using hsup1) (by simpa [wfTy, lift] using hsup2)
              exact .conv hst1
                (substCongTy M.envClosed
                  (by simpa [lift] using M.liftUnder1CongTy (M.ext3 ctx shape csTy ihTy) hwf3 (.symm eqMm')) heqSup)
            have hst1' := hconvStep (Or.inl hs1) hw1 hm1'.isType hst1
            have hst2' := hconvStep (Or.inr hs2) hw2 eqM_ty hst2
            unstepF eqSt r4 hr4 rem4 hSt h ← h
            cases eqSt with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases okFuel_ok h
            | true =>
              simp only [↓reduceIte] at h
              have hty := okFuel_ok h; cases hty
              have eqSt' := (ih r3 (by omega)).2.1 ctx3 st1 st2 _ ⟨r4, hr4⟩ hst1' hst2' hSt
              have ht1 : HasType env ctx (.elimWf m1 st1 s1) (subst m1 s1) := .elimWf hs1 hm1 hst1
              have ht2 : HasType env ctx (.elimWf m2 st2 s2) (subst m1 s1) :=
                .conv (.elimWf hs2 hm2 hst2) (substCongTy M.envClosed (.symm eqM_ty) (.symm eqSW))
              exact ⟨.congElimWf hlne hshT harT eqSW eqM' eqSt' ht2, ht1, ht2⟩
        | _ => cases okFuel_ok h
    | _ => cases okFuel_ok h
  | sort _ | pi _ _ | lam _ _ | sigma _ _ | pair _ _ _ _ | unit _ | triv _ | empty _
  | sum _ _ | inl _ _ _ | inr _ _ _ | nat | zero | natLit _ | succ _
  | id _ _ _ | refl _ _ | sEq _ _ _ | sRefl _ _ | sEmpty _ | squash _ | mkSquash _ _
  | w _ _ | sup _ _ _ _ | wf _ _ _ | supf _ _ _ _ _ =>
    cases okFuel_ok h

-- ---- Step 8 & 9: inferSort, check ----

private theorem step_inferSort {env : Env} (M : SoundnessMeta env) {fuel' : Nat}
    (ih : ∀ f, f < fuel' + 1 → SoundAt env f)
    (ctx : Ctx) (e : Expr) (l : Level) (rem : { r : Nat // r ≤ fuel' + 1 })
    (hwf : CtxWF env ctx)
    (h : inferSort env ctx e (fuel' + 1) = .ok (l, rem)) :
    HasType env ctx e (.sort l) := by
  unfold inferSort at h
  unstepF ty r1 hr1 rem1 hty h ← h
  unstepF tyW r2 hr2 rem2 htyW h ← h
  have ht := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx e ty ⟨r1, hr1⟩ hwf hty
  have red := whnf_sound env true r1 ty tyW ⟨r2, hr2⟩ htyW
  cases tyW with
  | sort l' =>
    have hl := okFuel_ok h; subst hl
    exact .conv ht (M.reduces_to_defEqTy (M.validity ht) red)
  | _ => cases h

private theorem step_check {env : Env} (M : SoundnessMeta env) {fuel' : Nat}
    (ih : ∀ f, f < fuel' + 1 → SoundAt env f)
    (ctx : Ctx) (e expected : Expr) (rem : { r : Nat // r ≤ fuel' + 1 })
    (hwf : CtxWF env ctx) (hexp : IsType env ctx expected)
    (h : check env ctx e expected (fuel' + 1) = .ok ((), rem)) :
    HasType env ctx e expected := by
  unfold check at h
  unstepF got r1 hr1 rem1 hgot h ← h
  unstepF eq r2 hr2 rem2 heq h ← h
  cases eq with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
  | true =>
    have ht := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx e got ⟨r1, hr1⟩ hwf hgot
    have hdeq := (ih r1 (by omega)).1 ctx got expected ⟨r2, hr2⟩ (M.validity ht) hexp heq
    exact .conv ht hdeq

-- ---- Step 10: infer ----

private theorem step_infer {env : Env} (M : SoundnessMeta env) {fuel' : Nat}
    (ih : ∀ f, f < fuel' + 1 → SoundAt env f)
    (ctx : Ctx) (e ty : Expr) (rem : { r : Nat // r ≤ fuel' + 1 })
    (hwf : CtxWF env ctx)
    (h : infer env ctx e (fuel' + 1) = .ok (ty, rem)) :
    HasType env ctx e ty := by
  unfold infer at h
  cases e with
  | var i =>
    cases hl : ctx.lookup i with
    | none => simp [hl] at h
    | some t =>
      simp only [hl] at h
      have hty := okFuel_ok h; subst hty
      exact .var hwf hl
  | const id =>
    cases hg : env.get id with
    | none => simp [hg] at h
    | some d =>
      simp only [hg] at h
      have hty := okFuel_ok h; subst hty
      exact .const hwf hg
  | sort l =>
    by_cases hmax : l == UInt64.size.toUInt64 - 1
    · simp only [hmax, ↓reduceIte] at h; cases h
    · simp only [hmax, Bool.false_eq_true, ↓reduceIte] at h
      have hty := okFuel_ok h; subst hty
      exact .sort hwf (fun heq => by simp [heq] at hmax)
  | pi dom cod =>
    unstepF l1 r1 hr1 rem1 h1 h ← h
    unstepF l2 r2 hr2 rem2 h2 h ← h
    have hty := okFuel_ok h; subst hty
    have hdom := (ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx dom l1 ⟨r1, hr1⟩ hwf h1
    exact .pi hdom ((ih r1 (by omega)).2.2.2.2.2.2.2.1 (ctx.push dom) cod l2 ⟨r2, hr2⟩ (.cons hwf hdom) h2)
  | lam dom body =>
    unstepF l1 r1 hr1 rem1 h1 h ← h
    unstepF cod r2 hr2 rem2 h2 h ← h
    have hty := okFuel_ok h; subst hty
    have hdom := (ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx dom l1 ⟨r1, hr1⟩ hwf h1
    exact .lam hdom ((ih r1 (by omega)).2.2.2.2.2.2.2.2.2 (ctx.push dom) body cod ⟨r2, hr2⟩ (.cons hwf hdom) h2)
  | app fun_ arg =>
    unstepF fTy r1 hr1 rem1 h1 h ← h
    unstepF fTyW r2 hr2 rem2 h2 h ← h
    have hf := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx fun_ fTy ⟨r1, hr1⟩ hwf h1
    have hfW : HasType env ctx fun_ fTyW :=
      .conv hf (M.reduces_to_defEqTy (M.validity hf) (whnf_sound env true r1 fTy fTyW ⟨r2, hr2⟩ h2))
    cases fTyW with
    | pi dom cod =>
      have ⟨⟨_, hdomEq⟩, _⟩ := M.piInj (M.validity hfW)
      have hdom := (defEq_reg M.envClosed hdomEq).1
      unstepF _v r3 hr3 rem3 h3 h ← h
      have hty := okFuel_ok h; subst hty
      have harg := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ctx arg dom ⟨r3, hr3⟩ hwf hdom.isType h3
      exact .app hfW harg
    | _ => cases h
  | sigma fstTy sndTy =>
    unstepF l1 r1 hr1 rem1 h1 h ← h
    unstepF l2 r2 hr2 rem2 h2 h ← h
    have hty := okFuel_ok h; subst hty
    have hfst := (ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx fstTy l1 ⟨r1, hr1⟩ hwf h1
    exact .sigma hfst ((ih r1 (by omega)).2.2.2.2.2.2.2.1 (ctx.push fstTy) sndTy l2 ⟨r2, hr2⟩ (.cons hwf hfst) h2)
  | pair fstTy sndTy a b =>
    unstepF gotA r1 hr1 rem1 h1 h ← h
    have ha0 := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx a gotA ⟨r1, hr1⟩ hwf h1
    by_cases hsm : (isSmallTypeHead fstTy && sameExpr gotA fstTy) = true
    · simp only [hsm, ↓reduceIte] at h
      simp only [Bool.and_eq_true] at hsm
      rw [sameExpr_eq hsm.2] at ha0
      obtain ⟨l1, hfT⟩ := isType_small_of_head M.envClosed hsm.1 (M.validity ha0)
      unstepF l2 r2 hr2 rem2 h2 h ← h
      have hsT := (ih r1 (by omega)).2.2.2.2.2.2.2.1 (ctx.push fstTy) sndTy l2 ⟨r2, hr2⟩ (.cons hwf hfT) h2
      have hsSub : HasType env ctx (subst sndTy a) (.sort l2) := by
        simpa [subst, substAt] using M.substHasType hsT ha0
      unstepF _v r3 hr3 rem3 h3 h ← h
      have hb := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ctx b (subst sndTy a) ⟨r3, hr3⟩ hwf hsSub.isType h3
      have hty := okFuel_ok h; subst hty
      exact .pair hfT hsT ha0 hb
    · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at h
      unstepF l1 r2 hr2 rem2 h2 h ← h
      have hfT := (ih r1 (by omega)).2.2.2.2.2.2.2.1 ctx fstTy l1 ⟨r2, hr2⟩ hwf h2
      unstepF eqA r3 hr3 rem3 h3 h ← h
      cases eqA with
      | false => cases h
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have ha : HasType env ctx a fstTy :=
          .conv ha0 ((ih r2 (by omega)).1 ctx gotA fstTy ⟨r3, hr3⟩ (M.validity ha0) hfT.isType h3)
        unstepF l2 r4 hr4 rem4 h4 h ← h
        have hsT := (ih r3 (by omega)).2.2.2.2.2.2.2.1 (ctx.push fstTy) sndTy l2 ⟨r4, hr4⟩ (.cons hwf hfT) h4
        have hsSub : HasType env ctx (subst sndTy a) (.sort l2) := by
          simpa [subst, substAt] using M.substHasType hsT ha
        unstepF _v r5 hr5 rem5 h5 h ← h
        have hb := (ih r4 (by omega)).2.2.2.2.2.2.2.2.1 ctx b (subst sndTy a) ⟨r5, hr5⟩ hwf hsSub.isType h5
        have hty := okFuel_ok h; subst hty
        exact .pair hfT hsT ha hb
  | fst p =>
    unstepF pTy r1 hr1 rem1 h1 h ← h
    unstepF pTyW r2 hr2 rem2 h2 h ← h
    have hp := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx p pTy ⟨r1, hr1⟩ hwf h1
    have hpW : HasType env ctx p pTyW :=
      .conv hp (M.reduces_to_defEqTy (M.validity hp) (whnf_sound env true r1 pTy pTyW ⟨r2, hr2⟩ h2))
    cases pTyW with
    | sigma fstTy sndTy =>
      have hty := okFuel_ok h; subst hty
      exact .fst hpW
    | _ => cases h
  | snd p =>
    unstepF pTy r1 hr1 rem1 h1 h ← h
    unstepF pTyW r2 hr2 rem2 h2 h ← h
    have hp := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx p pTy ⟨r1, hr1⟩ hwf h1
    have hpW : HasType env ctx p pTyW :=
      .conv hp (M.reduces_to_defEqTy (M.validity hp) (whnf_sound env true r1 pTy pTyW ⟨r2, hr2⟩ h2))
    cases pTyW with
    | sigma fstTy sndTy =>
      have hty := okFuel_ok h; subst hty
      exact .snd hpW
    | _ => cases h
  | unit l => have hty := okFuel_ok h; subst hty; exact .unit hwf
  | triv l => have hty := okFuel_ok h; subst hty; exact .triv hwf
  | empty l => have hty := okFuel_ok h; subst hty; exact .empty hwf
  | elimEmpty motive scrut =>
    unstepF sTy r1 hr1 rem1 h1 h ← h
    unstepF sTyW r2 hr2 rem2 h2 h ← h
    have hs := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx scrut sTy ⟨r1, hr1⟩ hwf h1
    have hsW : HasType env ctx scrut sTyW :=
      .conv hs (M.reduces_to_defEqTy (M.validity hs) (whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ h2))
    cases sTyW with
    | empty ls =>
      unstepF lm r3 hr3 rem3 h3 h ← h
      have hty := okFuel_ok h; subst hty
      exact .elimEmpty hsW
        ((ih r2 (by omega)).2.2.2.2.2.2.2.1 (ctx.push (.empty ls)) motive lm ⟨r3, hr3⟩ (.cons hwf (.empty hwf)) h3)
    | _ => cases h
  | sum a b =>
    unstepF l1 r1 hr1 rem1 h1 h ← h
    unstepF l2 r2 hr2 rem2 h2 h ← h
    have hty := okFuel_ok h; subst hty
    exact .sum ((ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx a l1 ⟨r1, hr1⟩ hwf h1)
               ((ih r1 (by omega)).2.2.2.2.2.2.2.1 ctx b l2 ⟨r2, hr2⟩ hwf h2)
  | inl a b x =>
    unstepF got r1 hr1 rem1 h1 h ← h
    have hx0 := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx x got ⟨r1, hr1⟩ hwf h1
    by_cases hsm : (isSmallTypeHead a && sameExpr got a) = true
    · simp only [hsm, ↓reduceIte] at h
      simp only [Bool.and_eq_true] at hsm
      rw [sameExpr_eq hsm.2] at hx0
      obtain ⟨l1, ha⟩ := isType_small_of_head M.envClosed hsm.1 (M.validity hx0)
      unstepF l2 r2 hr2 rem2 h2 h ← h
      have hb := (ih r1 (by omega)).2.2.2.2.2.2.2.1 ctx b l2 ⟨r2, hr2⟩ hwf h2
      have hty := okFuel_ok h; subst hty
      exact .inl ha hb hx0
    · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at h
      unstepF l1 r2 hr2 rem2 h2 h ← h
      have ha := (ih r1 (by omega)).2.2.2.2.2.2.2.1 ctx a l1 ⟨r2, hr2⟩ hwf h2
      unstepF eqA r3 hr3 rem3 h3 h ← h
      cases eqA with
      | false => cases h
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hx : HasType env ctx x a :=
          .conv hx0 ((ih r2 (by omega)).1 ctx got a ⟨r3, hr3⟩ (M.validity hx0) ha.isType h3)
        unstepF l2 r4 hr4 rem4 h4 h ← h
        have hb := (ih r3 (by omega)).2.2.2.2.2.2.2.1 ctx b l2 ⟨r4, hr4⟩ hwf h4
        have hty := okFuel_ok h; subst hty
        exact .inl ha hb hx
  | inr a b y =>
    unstepF l1 r1 hr1 rem1 h1 h ← h
    have ha := (ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx a l1 ⟨r1, hr1⟩ hwf h1
    unstepF got r2 hr2 rem2 h2 h ← h
    have hy0 := (ih r1 (by omega)).2.2.2.2.2.2.2.2.2 ctx y got ⟨r2, hr2⟩ hwf h2
    by_cases hsm : (isSmallTypeHead b && sameExpr got b) = true
    · simp only [hsm, ↓reduceIte] at h
      have hty := okFuel_ok h; subst hty
      simp only [Bool.and_eq_true] at hsm
      rw [sameExpr_eq hsm.2] at hy0
      obtain ⟨l2, hb⟩ := isType_small_of_head M.envClosed hsm.1 (M.validity hy0)
      exact .inr ha hb hy0
    · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at h
      unstepF l2 r3 hr3 rem3 h3 h ← h
      have hb := (ih r2 (by omega)).2.2.2.2.2.2.2.1 ctx b l2 ⟨r3, hr3⟩ hwf h3
      unstepF eqB r4 hr4 rem4 h4 h ← h
      cases eqB with
      | false => cases h
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hty := okFuel_ok h; subst hty
        have hy : HasType env ctx y b :=
          .conv hy0 ((ih r3 (by omega)).1 ctx got b ⟨r4, hr4⟩ (M.validity hy0) hb.isType h4)
        exact .inr ha hb hy
  | case motive caseL caseR scrut =>
    unstepF sTy r1 hr1 rem1 h1 h ← h
    unstepF sTyW r2 hr2 rem2 h2 h ← h
    have hs := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx scrut sTy ⟨r1, hr1⟩ hwf h1
    have hsW : HasType env ctx scrut sTyW :=
      .conv hs (M.reduces_to_defEqTy (M.validity hs) (whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ h2))
    cases sTyW with
    | sum lTy rTy =>
      obtain ⟨_, hsumT⟩ := isType_small_of_ne M.envClosed (M.validity hsW) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
      obtain ⟨_, _, hlT, hrT, _⟩ := hasType_inv hsumT
      unstepF lm r3 hr3 rem3 h3 h ← h
      have hm := (ih r2 (by omega)).2.2.2.2.2.2.2.1 (ctx.push (.sum lTy rTy)) motive lm ⟨r3, hr3⟩ (.cons hwf (.sum hlT hrT)) h3
      have hwfL : CtxWF env (ctx.push lTy) := .cons hwf hlT
      have hmlT : HasType env (ctx.push lTy)
          (subst (lift motive 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) (.sort lm) := by
        have hinl : HasType env (ctx.push lTy) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))
            (lift (.sum lTy rTy) 1 0) :=
          .inl (by simpa [lift] using M.weaken (M.ext1 ctx lTy) hwfL hlT)
               (by simpa [lift] using M.weaken (M.ext1 ctx lTy) hwfL hrT)
               (hasType_var0 ctx lTy hwfL)
        have hmw := M.weakenUnder1 (M.ext1 ctx lTy) hwfL hm
        simpa [subst, substAt, lift] using M.substHasType hmw hinl
      unstepF _v r4 hr4 rem4 h4 h ← h
      have hcl := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 (ctx.push lTy) caseL _ ⟨r4, hr4⟩ hwfL hmlT.isType h4
      have hwfR : CtxWF env (ctx.push rTy) := .cons hwf hrT
      have hmrT : HasType env (ctx.push rTy)
          (subst (lift motive 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) (.sort lm) := by
        have hinr : HasType env (ctx.push rTy) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))
            (lift (.sum lTy rTy) 1 0) :=
          .inr (by simpa [lift] using M.weaken (M.ext1 ctx rTy) hwfR hlT)
               (by simpa [lift] using M.weaken (M.ext1 ctx rTy) hwfR hrT)
               (hasType_var0 ctx rTy hwfR)
        have hmw := M.weakenUnder1 (M.ext1 ctx rTy) hwfR hm
        simpa [subst, substAt, lift] using M.substHasType hmw hinr
      unstepF _v r5 hr5 rem5 h5 h ← h
      have hcr := (ih r4 (by omega)).2.2.2.2.2.2.2.2.1 (ctx.push rTy) caseR _ ⟨r5, hr5⟩ hwfR hmrT.isType h5
      have hty := okFuel_ok h; subst hty
      exact .case hsW hm hcl hcr
    | _ => cases h
  | nat => have hty := okFuel_ok h; subst hty; exact .nat hwf
  | zero => have hty := okFuel_ok h; subst hty; exact .zero hwf
  | natLit _ => have hty := okFuel_ok h; subst hty; exact .natLit hwf
  | succ n =>
    unstepF _v r1 hr1 rem1 h1 h ← h
    have hty := okFuel_ok h; subst hty
    exact .succ ((ih fuel' (by omega)).2.2.2.2.2.2.2.2.1 ctx n .nat ⟨r1, hr1⟩ hwf (HasType.nat hwf).isType h1)
  | elimNat motive base step scrut =>
    unstepF lm r1 hr1 rem1 h1 h ← h
    have hwfN : CtxWF env (ctx.push .nat) := .cons hwf (.nat hwf)
    have hm := (ih fuel' (by omega)).2.2.2.2.2.2.2.1 (ctx.push .nat) motive lm ⟨r1, hr1⟩ hwfN h1
    have hbT : HasType env ctx (subst motive .zero) (.sort lm) := by
      simpa [subst, substAt] using M.substHasType hm (.zero hwf)
    unstepF _v r2 hr2 rem2 h2 h ← h
    have hb := (ih r1 (by omega)).2.2.2.2.2.2.2.2.1 ctx base (subst motive .zero) ⟨r2, hr2⟩ hwf hbT.isType h2
    have hwfNM : CtxWF env ((ctx.push .nat).push motive) := .cons hwfN hm
    have hstT : HasType env ((ctx.push .nat).push motive)
        (subst (lift motive 2 1) (.succ (.var 1))) (.sort lm) := by
      have hsucc : HasType env ((ctx.push .nat).push motive) (.succ (.var 1)) (lift .nat 2 0) :=
        .succ (by simpa [lift] using hasType_var1 ctx .nat motive hwfNM)
      have hmw := M.weakenUnder1 (M.ext2 ctx .nat motive) hwfNM hm
      simpa [subst, substAt, lift] using M.substHasType hmw hsucc
    unstepF _v r3 hr3 rem3 h3 h ← h
    have hst := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ((ctx.push .nat).push motive) step _ ⟨r3, hr3⟩ hwfNM hstT.isType h3
    unstepF _v r4 hr4 rem4 h4 h ← h
    have hs := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 ctx scrut .nat ⟨r4, hr4⟩ hwf (HasType.nat hwf).isType h4
    have hty := okFuel_ok h; subst hty
    exact .elimNat hm hb hst hs
  | id t lhs rhs =>
    unstepF l r1 hr1 rem1 h1 h ← h
    have ht := (ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx t l ⟨r1, hr1⟩ hwf h1
    unstepF _v r2 hr2 rem2 h2 h ← h
    have hl := (ih r1 (by omega)).2.2.2.2.2.2.2.2.1 ctx lhs t ⟨r2, hr2⟩ hwf ht.isType h2
    unstepF _v r3 hr3 rem3 h3 h ← h
    have hr := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ctx rhs t ⟨r3, hr3⟩ hwf ht.isType h3
    have hty := okFuel_ok h; subst hty
    exact .id ht hl hr
  | refl t a =>
    unstepF got r1 hr1 rem1 h1 h ← h
    have ha0 := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx a got ⟨r1, hr1⟩ hwf h1
    by_cases hsm : (isSmallTypeHead t && sameExpr got t) = true
    · simp only [hsm, ↓reduceIte] at h
      have hty := okFuel_ok h; subst hty
      simp only [Bool.and_eq_true] at hsm
      rw [sameExpr_eq hsm.2] at ha0
      obtain ⟨l, ht⟩ := isType_small_of_head M.envClosed hsm.1 (M.validity ha0)
      exact .refl ht ha0
    · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at h
      unstepF l r2 hr2 rem2 h2 h ← h
      have ht := (ih r1 (by omega)).2.2.2.2.2.2.2.1 ctx t l ⟨r2, hr2⟩ hwf h2
      unstepF eqT r3 hr3 rem3 h3 h ← h
      cases eqT with
      | false => cases h
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hty := okFuel_ok h; subst hty
        have heq := (ih r2 (by omega)).1 ctx got t ⟨r3, hr3⟩ (M.validity ha0) ht.isType h3
        exact .refl ht (.conv ha0 heq)
  | j motive base eq =>
    unstepF eqTy r1 hr1 rem1 h1 h ← h
    unstepF eqTyW r2 hr2 rem2 h2 h ← h
    have heq := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx eq eqTy ⟨r1, hr1⟩ hwf h1
    have heqW : HasType env ctx eq eqTyW :=
      .conv heq (M.reduces_to_defEqTy (M.validity heq) (whnf_sound env true r1 eqTy eqTyW ⟨r2, hr2⟩ h2))
    cases eqTyW with
    | id aTy lhs rhs =>
      obtain ⟨_, hidT⟩ := isType_small_of_ne M.envClosed (M.validity heqW) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
      obtain ⟨_, haT, hlT, _, _⟩ := hasType_inv hidT
      have hwfA : CtxWF env (ctx.push aTy) := .cons hwf haT
      have hId1 : HasType env (ctx.push aTy) (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) (.sort _) :=
        .id (by simpa [lift] using M.weaken (M.ext1 ctx aTy) hwfA haT)
            (by simpa [lift] using M.weaken (M.ext1 ctx aTy) hwfA hlT)
            (hasType_var0 ctx aTy hwfA)
      unstepF lm r3 hr3 rem3 h3 h ← h
      have hm := (ih r2 (by omega)).2.2.2.2.2.2.2.1
        ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0))) motive lm ⟨r3, hr3⟩ (.cons hwfA hId1) h3
      have hbaseT : HasType env ctx (subst2 motive lhs (.refl aTy lhs)) (.sort lm) := by
        have hsubId : subst (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) lhs = .id aTy lhs lhs := by
          simp only [subst, substAt,
            show substAt (lift aTy 1 0) lhs 0 = aTy from substLift1_uncond aTy lhs,
            show substAt (lift lhs 1 0) lhs 0 = lhs from substLift1_uncond lhs lhs,
            beq_self_eq_true, ↓reduceIte, lift_zero]
        have hrefl : HasType env ctx (.refl aTy lhs) (subst (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) lhs) := by
          rw [hsubId]; exact .refl haT hlT
        simpa [subst2, subst, substAt] using M.subst2HasType hm hlT hrefl
      unstepF _v r4 hr4 rem4 h4 h ← h
      have hbase := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 ctx base _ ⟨r4, hr4⟩ hwf hbaseT.isType h4
      have hty := okFuel_ok h; subst hty
      exact .j heqW hm hbase
    | _ => cases h
  | sEq t lhs rhs =>
    unstepF l r1 hr1 rem1 h1 h ← h
    have ht := (ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx t l ⟨r1, hr1⟩ hwf h1
    unstepF _v r2 hr2 rem2 h2 h ← h
    have hl := (ih r1 (by omega)).2.2.2.2.2.2.2.2.1 ctx lhs t ⟨r2, hr2⟩ hwf ht.isType h2
    unstepF _v r3 hr3 rem3 h3 h ← h
    have hr := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ctx rhs t ⟨r3, hr3⟩ hwf ht.isType h3
    have hty := okFuel_ok h; subst hty
    exact .sEq ht hl hr
  | sRefl t a =>
    unstepF got r1 hr1 rem1 h1 h ← h
    have ha0 := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx a got ⟨r1, hr1⟩ hwf h1
    by_cases hsm : (isSmallTypeHead t && sameExpr got t) = true
    · simp only [hsm, ↓reduceIte] at h
      have hty := okFuel_ok h; subst hty
      simp only [Bool.and_eq_true] at hsm
      rw [sameExpr_eq hsm.2] at ha0
      obtain ⟨l, ht⟩ := isType_small_of_head M.envClosed hsm.1 (M.validity ha0)
      exact .sRefl ht ha0
    · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at h
      unstepF l r2 hr2 rem2 h2 h ← h
      have ht := (ih r1 (by omega)).2.2.2.2.2.2.2.1 ctx t l ⟨r2, hr2⟩ hwf h2
      unstepF eqT r3 hr3 rem3 h3 h ← h
      cases eqT with
      | false => cases h
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hty := okFuel_ok h; subst hty
        have heq := (ih r2 (by omega)).1 ctx got t ⟨r3, hr3⟩ (M.validity ha0) ht.isType h3
        exact .sRefl ht (.conv ha0 heq)
  | sEmpty l => have hty := okFuel_ok h; subst hty; exact .sEmpty hwf
  | elimSEmpty motive scrut =>
    unstepF sTy r1 hr1 rem1 h1 h ← h
    unstepF sTyW r2 hr2 rem2 h2 h ← h
    have hs := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx scrut sTy ⟨r1, hr1⟩ hwf h1
    have hsW : HasType env ctx scrut sTyW :=
      .conv hs (M.reduces_to_defEqTy (M.validity hs) (whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ h2))
    cases sTyW with
    | sEmpty ls =>
      unstepF lm r3 hr3 rem3 h3 h ← h
      have hty := okFuel_ok h; subst hty
      exact .elimSEmpty hsW
        ((ih r2 (by omega)).2.2.2.2.2.2.2.1 (ctx.push (.sEmpty ls)) motive lm ⟨r3, hr3⟩ (.cons hwf (.sEmpty hwf)) h3)
    | _ => cases h
  | squash t =>
    unstepF l r1 hr1 rem1 h1 h ← h
    have hty := okFuel_ok h; subst hty
    exact .squash ((ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx t l ⟨r1, hr1⟩ hwf h1)
  | mkSquash t a =>
    unstepF got r1 hr1 rem1 h1 h ← h
    have ha0 := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx a got ⟨r1, hr1⟩ hwf h1
    by_cases hsm : (isSmallTypeHead t && sameExpr got t) = true
    · simp only [hsm, ↓reduceIte] at h
      have hty := okFuel_ok h; subst hty
      simp only [Bool.and_eq_true] at hsm
      rw [sameExpr_eq hsm.2] at ha0
      obtain ⟨l, ht⟩ := isType_small_of_head M.envClosed hsm.1 (M.validity ha0)
      exact .mkSquash ht ha0
    · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at h
      unstepF l r2 hr2 rem2 h2 h ← h
      have ht := (ih r1 (by omega)).2.2.2.2.2.2.2.1 ctx t l ⟨r2, hr2⟩ hwf h2
      unstepF eqT r3 hr3 rem3 h3 h ← h
      cases eqT with
      | false => cases h
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hty := okFuel_ok h; subst hty
        have heq := (ih r2 (by omega)).1 ctx got t ⟨r3, hr3⟩ (M.validity ha0) ht.isType h3
        exact .mkSquash ht (.conv ha0 heq)
  | elimSquash motive case scrut =>
    unstepF sTy r1 hr1 rem1 h1 h ← h
    unstepF sTyW r2 hr2 rem2 h2 h ← h
    have hs := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx scrut sTy ⟨r1, hr1⟩ hwf h1
    have hsW : HasType env ctx scrut sTyW :=
      .conv hs (M.reduces_to_defEqTy (M.validity hs) (whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ h2))
    cases sTyW with
    | squash srcTy =>
      obtain ⟨_, hsqT⟩ := isType_small_of_ne M.envClosed (M.validity hsW) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
      obtain ⟨_, hsrcT, _⟩ := hasType_inv hsqT
      unstepF lm r3 hr3 rem3 h3 h ← h
      have hm := (ih r2 (by omega)).2.2.2.2.2.2.2.1 (ctx.push (.squash srcTy)) motive lm ⟨r3, hr3⟩ (.cons hwf (.squash hsrcT)) h3
      have hwfSrc : CtxWF env (ctx.push srcTy) := .cons hwf hsrcT
      have hcaseT : HasType env (ctx.push srcTy)
          (.squash (subst (lift motive 1 1) (.mkSquash (lift srcTy 1 0) (.var 0)))) (.sort lm) := by
        have hpk : HasType env (ctx.push srcTy) (.mkSquash (lift srcTy 1 0) (.var 0))
            (lift (.squash srcTy) 1 0) :=
          .mkSquash (by simpa [lift] using M.weaken (M.ext1 ctx srcTy) hwfSrc hsrcT) (hasType_var0 ctx srcTy hwfSrc)
        have hmw := M.weakenUnder1 (M.ext1 ctx srcTy) hwfSrc hm
        exact .squash (by simpa [subst, substAt, lift] using M.substHasType hmw hpk)
      unstepF _v r4 hr4 rem4 h4 h ← h
      have hc := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 (ctx.push srcTy) case _ ⟨r4, hr4⟩ hwfSrc hcaseT.isType h4
      have hty := okFuel_ok h; subst hty
      exact .elimSquash hsW hm hc
    | _ => cases h
  | unsquashEmpty scrut =>
    unstepF sTy r1 hr1 rem1 h1 h ← h
    unstepF sTyW r2 hr2 rem2 h2 h ← h
    have hs := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx scrut sTy ⟨r1, hr1⟩ hwf h1
    have hsW : HasType env ctx scrut sTyW :=
      .conv hs (M.reduces_to_defEqTy (M.validity hs) (whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ h2))
    cases sTyW with
    | squash inner =>
      obtain ⟨_, hsqT⟩ := isType_small_of_ne M.envClosed (M.validity hsW) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
      obtain ⟨_, hinnerT, _⟩ := hasType_inv hsqT
      unstepF innerW r3 hr3 rem3 h3 h ← h
      have hsE : HasType env ctx scrut (.squash innerW) :=
        .conv hsW (.ofSort (.congSquash (M.reduces_to_defEq hinnerT (whnf_sound env true r2 inner innerW ⟨r3, hr3⟩ h3))))
      cases innerW with
      | empty l =>
        have hty := okFuel_ok h; subst hty
        exact .unsquashEmpty hsE
      | _ => cases h
    | _ => cases h
  | w shape pos =>
    unstepF l1 r1 hr1 rem1 h1 h ← h
    unstepF l2 r2 hr2 rem2 h2 h ← h
    have hty := okFuel_ok h; subst hty
    have hsh := (ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx shape l1 ⟨r1, hr1⟩ hwf h1
    exact .w hsh ((ih r1 (by omega)).2.2.2.2.2.2.2.1 (ctx.push shape) pos l2 ⟨r2, hr2⟩ (.cons hwf hsh) h2)
  | sup shape pos a f =>
    unstepF l1 r1 hr1 rem1 h1 h ← h
    unstepF l2 r2 hr2 rem2 h2 h ← h
    have hsh := (ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx shape l1 ⟨r1, hr1⟩ hwf h1
    have hp := (ih r1 (by omega)).2.2.2.2.2.2.2.1 (ctx.push shape) pos l2 ⟨r2, hr2⟩ (.cons hwf hsh) h2
    unstepF _v r3 hr3 rem3 h3 h ← h
    have ha := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ctx a shape ⟨r3, hr3⟩ hwf hsh.isType h3
    have hpa : HasType env ctx (subst pos a) (.sort l2) := by
      simpa [subst, substAt] using M.substHasType hp ha
    have hfExpT : HasType env ctx (.pi (subst pos a) (lift (.w shape pos) 1 0))
        (.sort (max l2 (max l1 l2))) :=
      .pi hpa (by simpa [lift] using M.weaken (M.ext1 ctx (subst pos a)) (.cons hwf hpa) (.w hsh hp))
    unstepF _v r4 hr4 rem4 h4 h ← h
    have hf := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 ctx f _ ⟨r4, hr4⟩ hwf hfExpT.isType h4
    have hty := okFuel_ok h; subst hty
    exact .sup hsh hp ha hf
  | elimW motive step scrut =>
    unstepF sTy r1 hr1 rem1 h1 h ← h
    unstepF sTyW r2 hr2 rem2 h2 h ← h
    have hs := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx scrut sTy ⟨r1, hr1⟩ hwf h1
    have hsW : HasType env ctx scrut sTyW :=
      .conv hs (M.reduces_to_defEqTy (M.validity hs) (whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ h2))
    cases sTyW with
    | w shape pos =>
      obtain ⟨_, hwt⟩ := isType_small_of_ne M.envClosed (M.validity hsW) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
      obtain ⟨l1, l2, hshT, hpT, _⟩ := hasType_inv hwt
      unstepF lm r3 hr3 rem3 h3 h ← h
      have hm := (ih r2 (by omega)).2.2.2.2.2.2.2.1 (ctx.push (.w shape pos)) motive lm ⟨r3, hr3⟩ (.cons hwf (.w hshT hpT)) h3
      let fTy := Expr.pi pos (lift (.w shape pos) 2 0)
      let ihTy := Expr.pi (lift pos 1 0) (subst (lift motive 3 1) (.app (.var 1) (.var 0)))
      let ctx3 := ((ctx.push shape).push fTy).push ihTy
      have hwfSh : CtxWF env (ctx.push shape) := .cons hwf hshT
      have hwfShP : CtxWF env ((ctx.push shape).push pos) := .cons hwfSh hpT
      have hfTyT : HasType env (ctx.push shape) fTy (.sort (max l2 (max l1 l2))) :=
        .pi hpT (by simpa [lift] using M.weaken (M.ext2 ctx shape pos) hwfShP (.w hshT hpT))
      have hwf2 : CtxWF env ((ctx.push shape).push fTy) := .cons hwfSh hfTyT
      have hpos1 : HasType env ((ctx.push shape).push fTy) (lift pos 1 0) (.sort l2) := by
        simpa [lift] using M.weaken (M.ext1 (ctx.push shape) fTy) hwf2 hpT
      have hwf2p : CtxWF env (((ctx.push shape).push fTy).push (lift pos 1 0)) := .cons hwf2 hpos1
      have happ10 : HasType env (((ctx.push shape).push fTy).push (lift pos 1 0))
          (.app (.var 1) (.var 0)) (lift (.w shape pos) 3 0) := by
        have hv1 : HasType env (((ctx.push shape).push fTy).push (lift pos 1 0)) (.var 1)
            (.pi (lift pos 2 0) (lift (.w shape pos) 4 0)) := by
          have h := hasType_var1_of3 (env := env) ctx shape fTy (lift pos 1 0) hwf2p
          have hlf : lift fTy 2 0 = .pi (lift pos 2 0) (lift (.w shape pos) 4 0) := by
            have hpi : lift (.pi pos (lift (.w shape pos) 2 0)) 2 0 =
                .pi (lift pos 2 0) (lift (lift (.w shape pos) 2 0) 2 1) := by rw [lift]; simp
            rw [show fTy = .pi pos (lift (.w shape pos) 2 0) from rfl, hpi,
              lift_lift (.w shape pos) 2 2 0 1 (by omega) (by omega)]
          rwa [hlf] at h
        have hv0 : HasType env (((ctx.push shape).push fTy).push (lift pos 1 0)) (.var 0)
            (lift pos 2 0) := by
          have h := hasType_var0 (env := env) ((ctx.push shape).push fTy) (lift pos 1 0) hwf2p
          rwa [lift_lift pos 1 1 0 0 (by omega) (by omega)] at h
        have ha := HasType.app hv1 hv0
        have hsub : subst (lift (.w shape pos) 4 0) (.var 0) = lift (.w shape pos) 3 0 :=
          substAt_lift_same (.w shape pos) (.var 0) 4 0 0 (by omega) (by omega)
        rwa [hsub] at ha
      have hihTyT : HasType env ((ctx.push shape).push fTy) ihTy (.sort _) :=
        .pi hpos1 (by simpa [subst, substAt, lift] using M.substHasType (M.weakenUnder1 (M.ext3 ctx shape fTy (lift pos 1 0)) hwf2p hm) happ10)
      have hwf3 : CtxWF env ctx3 := .cons hwf2 hihTyT
      have hstT : HasType env ctx3
          (subst (lift motive 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) (.sort lm) := by
        have hvar2 : HasType env ctx3 (.var 2) (lift shape 3 0) :=
          hasType_var2 ctx shape fTy ihTy hwf3
        have hvar1 : HasType env ctx3 (.var 1)
            (.pi (subst (lift pos 3 1) (.var 2)) (lift (.w (lift shape 3 0) (lift pos 3 1)) 1 0)) := by
          have hv : HasType env ctx3 (.var 1)
              (.pi (lift pos 2 0) (lift (lift (.w shape pos) 2 0) 2 1)) :=
            hasType_var1_of3 (env := env) ctx shape fTy ihTy hwf3
          rw [liftComposeW_uncond (.w shape pos)] at hv; rw [substLift3Var2_uncond pos]; exact hv
        have hsup : HasType env ctx3 (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))
            (lift (.w shape pos) 3 0) := by
          have hraw := HasType.sup
            (by simpa [lift] using M.weaken (M.ext3 ctx shape fTy ihTy) hwf3 hshT)
            (by simpa [lift] using M.weakenUnder1 (M.ext3 ctx shape fTy ihTy) hwf3 hpT)
            hvar2 hvar1
          simpa [lift] using hraw
        have hmw := M.weakenUnder1 (M.ext3 ctx shape fTy ihTy) hwf3 hm
        simpa [subst, substAt, lift] using M.substHasType hmw hsup
      unstepF _v r4 hr4 rem4 h4 h ← h
      have hst := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 ctx3 step _ ⟨r4, hr4⟩ hwf3 hstT.isType h4
      have hty := okFuel_ok h; subst hty
      exact .elimW hsW hm hst
    | _ => cases h
  | wf l shape arity =>
    by_cases hmax : l == UInt64.size.toUInt64 - 1
    · simp only [hmax, ↓reduceIte] at h; cases h
    · simp only [hmax, Bool.false_eq_true, ↓reduceIte] at h
      have hlne : l ≠ UInt64.size.toUInt64 - 1 := fun heq => by simp [heq] at hmax
      unstepF sl r1 hr1 rem1 h1 h ← h
      by_cases hsl : sl = l
      · subst hsl
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        unstepF _v r2 hr2 rem2 h2 h ← h
        have hty := okFuel_ok h; subst hty
        have hsh := (ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx shape sl ⟨r1, hr1⟩ hwf h1
        have hwfSh : CtxWF env (ctx.push shape) := .cons hwf hsh
        exact .wf hlne hsh
          ((ih r1 (by omega)).2.2.2.2.2.2.2.2.1 (ctx.push shape) arity .nat ⟨r2, hr2⟩ hwfSh (HasType.nat hwfSh).isType h2)
      · have hne : (sl != l) = true := bne_iff_ne.mpr hsl
        simp only [hne, ↓reduceIte] at h; cases h
  | supf l shape arity a cs =>
    by_cases hmax : l == UInt64.size.toUInt64 - 1
    · simp only [hmax, ↓reduceIte] at h; cases h
    · simp only [hmax, Bool.false_eq_true, ↓reduceIte] at h
      have hlne : l ≠ UInt64.size.toUInt64 - 1 := fun heq => by simp [heq] at hmax
      unstepF sl r1 hr1 rem1 h1 h ← h
      by_cases hsl : sl = l
      · subst hsl
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        have hsh := (ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx shape sl ⟨r1, hr1⟩ hwf h1
        have hwfSh : CtxWF env (ctx.push shape) := .cons hwf hsh
        unstepF _v r2 hr2 rem2 h2 h ← h
        have har := (ih r1 (by omega)).2.2.2.2.2.2.2.2.1 (ctx.push shape) arity .nat ⟨r2, hr2⟩ hwfSh (HasType.nat hwfSh).isType h2
        unstepF _v r3 hr3 rem3 h3 h ← h
        have ha := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ctx a shape ⟨r3, hr3⟩ hwf hsh.isType h3
        have hcsExpT : HasType env ctx (mkVec sl (.wf sl shape arity) (subst arity a)) (.sort sl) :=
          hasType_mkVec M.envClosed hlne (.wf hlne hsh har) (by simpa [subst, substAt] using M.substHasType har ha)
        unstepF _v r4 hr4 rem4 h4 h ← h
        have hcs := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 ctx cs _ ⟨r4, hr4⟩ hwf hcsExpT.isType h4
        have hty := okFuel_ok h; subst hty
        exact .supf hlne hsh har ha hcs
      · have hne : (sl != l) = true := bne_iff_ne.mpr hsl
        simp only [hne, ↓reduceIte] at h; cases h
  | elimWf motive step scrut =>
    unstepF sTy r1 hr1 rem1 h1 h ← h
    unstepF sTyW r2 hr2 rem2 h2 h ← h
    have hs := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx scrut sTy ⟨r1, hr1⟩ hwf h1
    have hsW : HasType env ctx scrut sTyW :=
      .conv hs (M.reduces_to_defEqTy (M.validity hs) (whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ h2))
    cases sTyW with
    | wf l shape arity =>
      obtain ⟨_, hwt⟩ := isType_small_of_ne M.envClosed (M.validity hsW) (by intro hc; cases hc) (fun _ _ hc => by cases hc)
      obtain ⟨hlne, hshT, harT, _⟩ := hasType_inv hwt
      unstepF lm r3 hr3 rem3 h3 h ← h
      have hm := (ih r2 (by omega)).2.2.2.2.2.2.2.1 (ctx.push (.wf l shape arity)) motive lm ⟨r3, hr3⟩ (.cons hwf (.wf hlne hshT harT)) h3
      let wfTy := Expr.wf l shape arity
      let csTy := mkVec l (lift wfTy 1 0) arity
      let ihTy := Expr.pi (mkFin (lift arity 1 0))
        (subst (lift motive 3 1) (mkNth l (lift wfTy 3 0) (lift arity 2 0) (.var 1) (.var 0)))
      let ctx3 := ((ctx.push shape).push csTy).push ihTy
      have hwfSh : CtxWF env (ctx.push shape) := .cons hwf hshT
      have hcsTyT : HasType env (ctx.push shape) csTy (.sort l) :=
        hasType_mkVec M.envClosed hlne (by simpa [wfTy, lift] using M.weaken (M.ext1 ctx shape) hwfSh (.wf hlne hshT harT)) harT
      have hwf2 : CtxWF env ((ctx.push shape).push csTy) := .cons hwfSh hcsTyT
      have hfin1T : HasType env ((ctx.push shape).push csTy) (mkFin (lift arity 1 0)) (.sort 0) :=
        hasType_mkFin (by simpa [lift] using M.weaken (M.ext1 (ctx.push shape) csTy) hwf2 harT)
      have hwf2f : CtxWF env (((ctx.push shape).push csTy).push (mkFin (lift arity 1 0))) := .cons hwf2 hfin1T
      have hnthTy : HasType env (((ctx.push shape).push csTy).push (mkFin (lift arity 1 0)))
          (mkNth l (lift wfTy 3 0) (lift arity 2 0) (.var 1) (.var 0)) (lift wfTy 3 0) := by
        have hwf3T : HasType env (((ctx.push shape).push csTy).push (mkFin (lift arity 1 0)))
            (lift wfTy 3 0) (.sort l) := by
          simpa [wfTy, lift] using
            M.weaken (M.ext3 ctx shape csTy (mkFin (lift arity 1 0))) hwf2f (.wf hlne hshT harT)
        have har2 : HasType env (((ctx.push shape).push csTy).push (mkFin (lift arity 1 0)))
            (lift arity 2 0) .nat := by
          simpa [lift] using M.weaken (M.ext2 (ctx.push shape) csTy (mkFin (lift arity 1 0))) hwf2f harT
        have hcs1 : HasType env (((ctx.push shape).push csTy).push (mkFin (lift arity 1 0)))
            (.var 1) (mkVec l (lift wfTy 3 0) (lift arity 2 0)) := by
          have hv := hasType_var1_of3 (env := env) ctx shape csTy (mkFin (lift arity 1 0)) hwf2f
          have hlc : lift csTy 2 0 = mkVec l (lift wfTy 3 0) (lift arity 2 0) := by
            simp only [csTy, lift_mkVec, lift_lift wfTy 1 2 0 0 (by omega) (by omega)]
          rwa [hlc] at hv
        have hidx0 : HasType env (((ctx.push shape).push csTy).push (mkFin (lift arity 1 0)))
            (.var 0) (mkFin (lift arity 2 0)) := by
          have hv := hasType_var0 (env := env) ((ctx.push shape).push csTy) (mkFin (lift arity 1 0)) hwf2f
          have hlf : lift (mkFin (lift arity 1 0)) 1 0 = mkFin (lift arity 2 0) := by
            rw [lift_mkFin, lift_lift arity 1 1 0 0 (by omega) (by omega)]
          rwa [hlf] at hv
        exact hasType_mkNth M.envClosed hlne hwf3T har2 hcs1 hidx0
      have hihTyT : HasType env ((ctx.push shape).push csTy) ihTy (.sort _) :=
        .pi hfin1T (by simpa [subst, substAt, lift] using M.substHasType (M.weakenUnder1 (M.ext3 ctx shape csTy (mkFin (lift arity 1 0))) hwf2f hm) hnthTy)
      have hwf3 : CtxWF env ctx3 := .cons hwf2 hihTyT
      have hstT : HasType env ctx3
          (subst (lift motive 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) (.sort lm) := by
        have hvar2 : HasType env ctx3 (.var 2) (lift shape 3 0) :=
          hasType_var2 ctx shape csTy ihTy hwf3
        have hvar1 : HasType env ctx3 (.var 1)
            (mkVec l (.wf l (lift shape 3 0) (lift arity 3 1)) (subst (lift arity 3 1) (.var 2))) := by
          have hv : HasType env ctx3 (.var 1)
              (.elimNat (.sort l) (.unit l)
                (.sigma (lift (lift (lift wfTy 1 0) 2 0) 2 2) (.var 1)) (lift arity 2 0)) :=
            hasType_var1_of3 (env := env) ctx shape csTy ihTy hwf3
          rw [liftComposeWf_uncond wfTy] at hv; rw [substLift3Var2_uncond arity]; exact hv
        have hsupf : HasType env ctx3 (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))
            (lift wfTy 3 0) := by
          have hraw := HasType.supf hlne
            (by simpa [lift] using M.weaken (M.ext3 ctx shape csTy ihTy) hwf3 hshT)
            (by simpa [lift] using M.weakenUnder1 (M.ext3 ctx shape csTy ihTy) hwf3 harT)
            hvar2 hvar1
          simpa [wfTy, lift] using hraw
        have hmw := M.weakenUnder1 (M.ext3 ctx shape csTy ihTy) hwf3 hm
        simpa [subst, substAt, lift] using M.substHasType hmw hsupf
      unstepF _v r4 hr4 rem4 h4 h ← h
      have hst := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 ctx3 step _ ⟨r4, hr4⟩ hwf3 hstT.isType h4
      have hty := okFuel_ok h; subst hty
      exact .elimWf hsW hm hst
    | _ => cases h

-- ---- Strong induction combining all 10 functions ----

private theorem soundAt_all {env : Env} (M : SoundnessMeta env) :
    ∀ fuel : Nat, SoundAt env fuel := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    cases fuel with
    | zero =>
      refine ⟨
        fun _ _ _ _ _ _ h => by simp [isDefEqTy] at h,
        fun _ _ _ _ _ _ _ h => by simp [isDefEq] at h,
        fun _ _ _ _ _ h => by simp [tryMeetBeforeEta] at h,
        fun _ _ _ _ _ h => by simp [tryMeetLoop] at h,
        fun _ _ _ _ _ h => by simp [reduceForEq] at h,
        fun _ _ _ _ _ h => by simp [reduceLoop] at h,
        fun _ _ _ _ _ _ _ h => by simp [eqNeutral] at h,
        fun _ _ _ _ _ h => by simp [inferSort] at h,
        fun _ _ _ _ _ _ h => by simp [check] at h,
        fun _ _ _ _ _ h => by simp [infer] at h⟩
    | succ fuel' =>
      refine ⟨
        step_isDefEqTy M ih,
        step_isDefEq M ih,
        step_tryMeetBeforeEta M ih,
        step_tryMeetLoop M ih,
        step_reduceForEq M ih,
        step_reduceLoop M ih,
        step_eqNeutral M ih,
        step_inferSort M ih,
        step_check M ih,
        step_infer M ih⟩

-- ============================================================================
-- Section 5: Headline soundness theorems & `NatLit`-free corollaries
-- ============================================================================

/-- Executable `isDefEqTy` is sound relative to declarative typed `DefEqTy`. -/
theorem isDefEqTy_sound {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {a b : Expr}
    {fuel : Nat} {rem : { r : Nat // r ≤ fuel }}
    (ha : IsType env ctx a) (hb : IsType env ctx b)
    (h : isDefEqTy env ctx a b fuel = .ok (true, rem)) :
    DefEqTy env ctx a b :=
  (soundAt_all M fuel).1 ctx a b rem ha hb h

/-- Executable `isDefEq` is sound relative to declarative typed `DefEq`. -/
theorem isDefEq_sound {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {a b ty : Expr}
    {fuel : Nat} {rem : { r : Nat // r ≤ fuel }}
    (ha : HasType env ctx a ty) (hb : HasType env ctx b ty)
    (h : isDefEq env ctx a b ty fuel = .ok (true, rem)) :
    DefEq env ctx ty a b :=
  (soundAt_all M fuel).2.1 ctx a b ty rem ha hb h

/-- Executable `eqNeutral` is sound relative to declarative typed `DefEq` and `HasType`. -/
theorem eqNeutral_sound {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {a b ty : Expr}
    {fuel : Nat} {rem : { r : Nat // r ≤ fuel }}
    (ha : WellTyped env ctx a) (hb : WellTyped env ctx b)
    (h : eqNeutral env ctx a b fuel = .ok (some ty, rem)) :
    DefEq env ctx ty a b ∧ HasType env ctx a ty ∧ HasType env ctx b ty :=
  (soundAt_all M fuel).2.2.2.2.2.2.1 ctx a b ty rem ha hb h

/-- Executable `inferSort` is sound relative to declarative `HasType`. -/
theorem inferSort_sound {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {e : Expr}
    {l : Level} {fuel : Nat} {rem : { r : Nat // r ≤ fuel }}
    (hwf : CtxWF env ctx)
    (h : inferSort env ctx e fuel = .ok (l, rem)) :
    HasType env ctx e (.sort l) :=
  (soundAt_all M fuel).2.2.2.2.2.2.2.1 ctx e l rem hwf h

/-- Executable `check` is sound relative to declarative `HasType`. -/
theorem check_sound {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {e expected : Expr}
    {fuel : Nat} {rem : { r : Nat // r ≤ fuel }}
    (hwf : CtxWF env ctx) (hexp : IsType env ctx expected)
    (h : check env ctx e expected fuel = .ok ((), rem)) :
    HasType env ctx e expected :=
  (soundAt_all M fuel).2.2.2.2.2.2.2.2.1 ctx e expected rem hwf hexp h

/-- Executable `infer` is sound relative to declarative `HasType`. -/
theorem infer_sound {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {e ty : Expr}
    {fuel : Nat} {rem : { r : Nat // r ≤ fuel }}
    (hwf : CtxWF env ctx)
    (h : infer env ctx e fuel = .ok (ty, rem)) :
    HasType env ctx e ty :=
  (soundAt_all M fuel).2.2.2.2.2.2.2.2.2 ctx e ty rem hwf h

/-- Executable `checkDecl` is sound relative to declarative `HasType`. -/
theorem checkDecl_sound {env : Env} (M : SoundnessMeta env) {d : Decl} {fuel : Nat}
    (h : checkDecl env d fuel = .ok ()) :
    (∃ l, HasType env #[] d.ty (.sort l)) ∧
    ∀ b, d.body = some b → HasType env #[] b d.ty := by
  unfold checkDecl at h
  cases hs : inferSort env #[] d.ty fuel with
  | error err => rw [hs] at h; cases h
  | ok p =>
    rcases p with ⟨l, ⟨r1, hr1⟩⟩
    rw [hs] at h
    dsimp only at h
    have hty := inferSort_sound M .nil hs
    refine ⟨⟨l, hty⟩, fun b hb => ?_⟩
    rw [hb] at h
    dsimp only at h
    cases hc : check env #[] b d.ty r1 with
    | error err => rw [hc] at h; cases h
    | ok u =>
      rcases u with ⟨⟨⟩, rem⟩
      exact check_sound M .nil hty.isType hc

/-- End-to-end corollary: any term inferred by executable `K0` desugars to a
    `NatLit`-free typing derivation in `Declarative`. -/
theorem infer_desugar_sound {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {e ty : Expr}
    {fuel : Nat} {rem : { r : Nat // r ≤ fuel }}
    (hwf : CtxWF env ctx)
    (h : infer env ctx e fuel = .ok (ty, rem)) :
    HasType (desugarEnv env) (desugarCtx ctx) (desugar e) (desugar ty) ∧
    NatLitFree (desugar e) ∧ NatLitFree (desugar ty) :=
  ⟨desugar_hasType (infer_sound M hwf h), desugar_natLitFree e, desugar_natLitFree ty⟩

/-- End-to-end corollary: any declaration accepted by `checkDecl` desugars to a
    `NatLit`-free declaration well-typed in `Declarative`. -/
theorem checkDecl_desugar_sound {env : Env} (M : SoundnessMeta env) {d : Decl} {fuel : Nat}
    (h : checkDecl env d fuel = .ok ()) :
    (∃ l, HasType (desugarEnv env) #[] (desugar d.ty) (.sort l)) ∧
    (∀ b, d.body = some b → HasType (desugarEnv env) #[] (desugar b) (desugar d.ty)) := by
  obtain ⟨⟨l, hty⟩, hbody⟩ := checkDecl_sound M h
  refine ⟨⟨l, ?_⟩, fun b hb => ?_⟩
  · have := desugar_hasType hty
    simpa [desugarCtx, desugar] using this
  · have := desugar_hasType (hbody b hb)
    simpa [desugarCtx] using this

/-- Corollary: every declaration accepted by `checkDecl` has closed type and closed body
    (justifying `EnvClosed` inductively as declarations enter `env` in `checkEnv`). -/
theorem checkDecl_closed {env : Env} (M : SoundnessMeta env) {d : Decl} {fuel : Nat}
    (h : checkDecl env d fuel = .ok ()) :
    looseBvars d.ty = 0 ∧ ∀ b, d.body = some b → looseBvars b = 0 := by
  obtain ⟨⟨_, hty⟩, hbody⟩ := checkDecl_sound M h
  refine ⟨Nat.eq_zero_of_le_zero (hasType_looseBvars hty), fun b hb => ?_⟩
  exact Nat.eq_zero_of_le_zero (hasType_looseBvars (hbody b hb))

-- ============================================================================
-- Section 5: Unconditional End-to-End Soundness of `checkEnv` (ZERO hypotheses)
-- ============================================================================

/-- Single-step preservation of `Fundamental.EnvWF` across `checkEnvStep`. -/
theorem checkEnvStep_sound (cfg : CheckConfig) {env : Env}
    (hWF : Fundamental.EnvWF env) (statuses : Array DeclStatus) (d : Decl) :
    Fundamental.EnvWF (checkEnvStep cfg env statuses d).1 := by
  unfold checkEnvStep
  dsimp only
  split
  · exact hWF.pushNone
  · split
    · exact hWF.pushNone
    · split
      · exact hWF.pushNone
      · split
        · exact hWF.pushNone
        · cases hcd : checkDecl env d cfg.fuelPerDecl with
          | ok u =>
            cases u
            have ⟨hty, hbody⟩ := checkDecl_sound ⟨hWF⟩ hcd
            exact hWF.pushSome hty hbody
          | error err =>
            cases err <;> exact hWF.pushNone

/-- Inductive preservation of `Fundamental.EnvWF` across `checkEnvLoop`. -/
theorem checkEnvLoop_sound (decls : Array Decl) (cfg : CheckConfig) (idx : Nat)
    {env : Env} (hWF : Fundamental.EnvWF env) (statuses : Array DeclStatus) :
    Fundamental.EnvWF (checkEnvLoop decls cfg idx env statuses).env := by
  unfold checkEnvLoop
  split
  · rename_i hlt
    exact checkEnvLoop_sound decls cfg (idx + 1) (checkEnvStep_sound cfg hWF statuses decls[idx]) _
  · exact hWF
termination_by decls.size - idx

/-- **Unconditional end-to-end soundness of `checkEnv` (ZERO hypotheses, ZERO `sorry`,
    ZERO custom axioms)**: the environment produced by `checkEnv decls cfg` is
    inductively well-formed (`Fundamental.EnvWF`), so every admitted declaration has a
    declarative typing derivation in `Declarative` (`checkEnv_wellTyped`). -/
theorem checkEnv_sound (decls : Array Decl) (cfg : CheckConfig := {}) :
    Fundamental.EnvWF (checkEnv decls cfg).env :=
  checkEnvLoop_sound decls cfg 0 .empty (Array.mkEmpty decls.size)

/-- Unconditional corollary: every declaration present in `(checkEnv decls cfg).env`
    is declaratively well-typed in `Declarative.lean`. -/
theorem checkEnv_wellTyped (decls : Array Decl) (cfg : CheckConfig := {}) :
    EnvWellTyped (checkEnv decls cfg).env :=
  (checkEnv_sound decls cfg).envWellTyped

/-- Unconditional corollary: `checkEnv` always produces a `SoundnessMeta` witness. -/
theorem checkEnv_soundnessMeta (decls : Array Decl) (cfg : CheckConfig := {}) :
    SoundnessMeta (checkEnv decls cfg).env :=
  ⟨checkEnv_sound decls cfg⟩

end CoreKernel.Spec
