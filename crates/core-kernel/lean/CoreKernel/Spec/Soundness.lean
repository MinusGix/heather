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
   (zero `sorry`, zero extra axioms):
   - Unconditional syntax-directed inversion of `HasType`.
   - Explicit `SoundnessMeta (env : Env)` isolating the standard MLTT+`Wf` metatheory
     (subject reduction, validity, type uniqueness, context conversion, weakening,
     substitution, type-former injectivity, and non-overflowing `UInt32` de Bruijn laws).
   - Full strong-induction soundness of all 10 mutually recursive functions in
     `Check.lean` (`isDefEqTy`, `isDefEq`, `tryMeetBeforeEta`, `tryMeetLoop`,
     `reduceForEq`, `reduceLoop`, `eqNeutral`, `inferSort`, `check`, `infer`),
     plus `checkDecl_sound` and the `NatLit`-free conservativity corollary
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

theorem sameLeaf_eq {a b : Expr} (h : sameLeaf a b = true) : a = b := by
  cases a <;> cases b <;> simp [sameLeaf] at h <;> subst_vars <;> rfl

theorem reduces_sort_eq {env : Env} {l : Level} {w : Expr} (h : Reduces env (.sort l) w) :
    w = .sort l := by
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

/-- `IsType env ctx e`: either well-typed or a universe `.sort l` (including top universe `UInt64.max`). -/
def IsType (env : Env) (ctx : Ctx) (e : Expr) : Prop :=
  WellTyped env ctx e ∨ ∃ l, e = .sort l

theorem WellTyped.toIsType {env : Env} {ctx : Ctx} {e : Expr} (h : WellTyped env ctx e) :
    IsType env ctx e :=
  Or.inl h

theorem HasType.wellTyped {env : Env} {ctx : Ctx} {e ty : Expr} (h : HasType env ctx e ty) :
    WellTyped env ctx e :=
  ⟨ty, h⟩

theorem HasType.isType {env : Env} {ctx : Ctx} {e ty : Expr} (h : HasType env ctx e ty) :
    IsType env ctx e :=
  Or.inl ⟨ty, h⟩

theorem isType_sort {env : Env} {ctx : Ctx} (l : Level) : IsType env ctx (.sort l) :=
  Or.inr ⟨l, rfl⟩

theorem isType_of_ne_sort {env : Env} {ctx : Ctx} {e : Expr}
    (h : IsType env ctx e) (hne : ∀ l, e ≠ .sort l) : WellTyped env ctx e := by
  rcases h with hw | ⟨l, rfl⟩
  · exact hw
  · exact absurd rfl (hne l)

/-- Syntax-directed inversion predicate for every constructor of `HasType`. -/
private def HasTypeInv (env : Env) (ctx : Ctx) (e T : Expr) : Prop :=
  match e with
  | .var i =>
      ∃ ty, ctx.lookup i = some ty ∧ DefEq env ctx ty T
  | .const id =>
      ∃ d, env.get id = some d ∧ DefEq env ctx d.ty T
  | .sort l =>
      l ≠ UInt64.size.toUInt64 - 1 ∧ DefEq env ctx (.sort (l + 1)) T
  | .pi d c =>
      ∃ l1 l2, HasType env ctx d (.sort l1) ∧ HasType env (ctx.push d) c (.sort l2) ∧
        DefEq env ctx (.sort (max l1 l2)) T
  | .lam dom body =>
      ∃ l1 cod, HasType env ctx dom (.sort l1) ∧ HasType env (ctx.push dom) body cod ∧
        DefEq env ctx (.pi dom cod) T
  | .sigma a b =>
      ∃ l1 l2, HasType env ctx a (.sort l1) ∧ HasType env (ctx.push a) b (.sort l2) ∧
        DefEq env ctx (.sort (max l1 l2)) T
  | .pair aT bT a b =>
      ∃ l1 l2, HasType env ctx aT (.sort l1) ∧ HasType env (ctx.push aT) bT (.sort l2) ∧
        HasType env ctx a aT ∧ HasType env ctx b (subst bT a) ∧
        DefEq env ctx (.sigma aT bT) T
  | .unit l =>
      DefEq env ctx (.sort l) T
  | .triv l =>
      DefEq env ctx (.unit l) T
  | .empty l =>
      DefEq env ctx (.sort l) T
  | .w s p =>
      ∃ l1 l2, HasType env ctx s (.sort l1) ∧ HasType env (ctx.push s) p (.sort l2) ∧
        DefEq env ctx (.sort (max l1 l2)) T
  | .sum a b =>
      ∃ l1 l2, HasType env ctx a (.sort l1) ∧ HasType env ctx b (.sort l2) ∧
        DefEq env ctx (.sort (max l1 l2)) T
  | .nat =>
      DefEq env ctx (.sort 0) T
  | .zero =>
      DefEq env ctx .nat T
  | .natLit _ =>
      DefEq env ctx .nat T
  | .id t l r =>
      ∃ lv, HasType env ctx t (.sort lv) ∧ HasType env ctx l t ∧ HasType env ctx r t ∧
        DefEq env ctx (.sort lv) T
  | .sEq t l r =>
      ∃ lv, HasType env ctx t (.sort lv) ∧ HasType env ctx l t ∧ HasType env ctx r t ∧
        DefEq env ctx (.sort lv) T
  | .sRefl t a =>
      ∃ l, HasType env ctx t (.sort l) ∧ HasType env ctx a t ∧
        DefEq env ctx (.sEq t a a) T
  | .sEmpty l =>
      DefEq env ctx (.sort l) T
  | .squash t =>
      ∃ lv, HasType env ctx t (.sort lv) ∧ DefEq env ctx (.sort lv) T
  | .mkSquash t a =>
      ∃ l, HasType env ctx t (.sort l) ∧ HasType env ctx a t ∧
        DefEq env ctx (.squash t) T
  | .unsquashEmpty s =>
      ∃ l, HasType env ctx s (.squash (.empty l)) ∧ DefEq env ctx (.empty l) T
  | .wf l s n =>
      l ≠ UInt64.size.toUInt64 - 1 ∧
      HasType env ctx s (.sort l) ∧ HasType env (ctx.push s) n .nat ∧
        DefEq env ctx (.sort l) T
  | .succ n =>
      HasType env ctx n .nat ∧ DefEq env ctx .nat T
  | .inl a b x =>
      ∃ l1 l2, HasType env ctx a (.sort l1) ∧ HasType env ctx b (.sort l2) ∧
        HasType env ctx x a ∧ DefEq env ctx (.sum a b) T
  | .inr a b y =>
      ∃ l1 l2, HasType env ctx a (.sort l1) ∧ HasType env ctx b (.sort l2) ∧
        HasType env ctx y b ∧ DefEq env ctx (.sum a b) T
  | .refl t a =>
      ∃ l, HasType env ctx t (.sort l) ∧ HasType env ctx a t ∧
        DefEq env ctx (.id t a a) T
  | .sup s p a f =>
      ∃ l1 l2, HasType env ctx s (.sort l1) ∧ HasType env (ctx.push s) p (.sort l2) ∧
        HasType env ctx a s ∧ HasType env ctx f (.pi (subst p a) (lift (.w s p) 1 0)) ∧
        DefEq env ctx (.w s p) T
  | .supf l s n a cs =>
      l ≠ UInt64.size.toUInt64 - 1 ∧
      HasType env ctx s (.sort l) ∧ HasType env (ctx.push s) n .nat ∧
        HasType env ctx a s ∧ HasType env ctx cs (mkVec l (.wf l s n) (subst n a)) ∧
        DefEq env ctx (.wf l s n) T
  | .app f a =>
      ∃ dom cod, HasType env ctx f (.pi dom cod) ∧ HasType env ctx a dom ∧
        DefEq env ctx (subst cod a) T
  | .fst p =>
      ∃ aT bT, HasType env ctx p (.sigma aT bT) ∧ DefEq env ctx aT T
  | .snd p =>
      ∃ aT bT, HasType env ctx p (.sigma aT bT) ∧ DefEq env ctx (subst bT (.fst p)) T
  | .elimEmpty m s =>
      ∃ ls lm, HasType env ctx s (.empty ls) ∧ HasType env (ctx.push (.empty ls)) m (.sort lm) ∧
        DefEq env ctx (subst m s) T
  | .elimSEmpty m s =>
      ∃ ls lm, HasType env ctx s (.sEmpty ls) ∧ HasType env (ctx.push (.sEmpty ls)) m (.sort lm) ∧
        DefEq env ctx (subst m s) T
  | .elimSquash m c s =>
      ∃ srcTy lm, HasType env ctx s (.squash srcTy) ∧
        HasType env (ctx.push (.squash srcTy)) m (.sort lm) ∧
        HasType env (ctx.push srcTy) c
          (.squash (subst (lift m 1 1) (.mkSquash (lift srcTy 1 0) (.var 0)))) ∧
        DefEq env ctx (.squash (subst m s)) T
  | .case m cl cr s =>
      ∃ lTy rTy lm, HasType env ctx s (.sum lTy rTy) ∧
        HasType env (ctx.push (.sum lTy rTy)) m (.sort lm) ∧
        HasType env (ctx.push lTy) cl
          (subst (lift m 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) ∧
        HasType env (ctx.push rTy) cr
          (subst (lift m 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) ∧
        DefEq env ctx (subst m s) T
  | .elimNat m b st s =>
      ∃ lm, HasType env (ctx.push .nat) m (.sort lm) ∧
        HasType env ctx b (subst m .zero) ∧
        HasType env ((ctx.push .nat).push m) st (subst (lift m 2 1) (.succ (.var 1))) ∧
        HasType env ctx s .nat ∧
        DefEq env ctx (subst m s) T
  | .j m b eq =>
      ∃ aTy lhs rhs lm, HasType env ctx eq (.id aTy lhs rhs) ∧
        HasType env ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0))) m (.sort lm) ∧
        HasType env ctx b (subst2 m lhs (.refl aTy lhs)) ∧
        DefEq env ctx (subst2 m rhs eq) T
  | .elimW m st s =>
      ∃ shape pos lm, HasType env ctx s (.w shape pos) ∧
        HasType env (ctx.push (.w shape pos)) m (.sort lm) ∧
        HasType env
          (((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
            (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))))
          st (subst (lift m 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) ∧
        DefEq env ctx (subst m s) T
  | .elimWf m st s =>
      ∃ l shape arity lm, HasType env ctx s (.wf l shape arity) ∧
        HasType env (ctx.push (.wf l shape arity)) m (.sort lm) ∧
        HasType env
          (((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
            (.pi (mkFin (lift arity 1 0))
              (subst (lift m 3 1)
                (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))))
          st (subst (lift m 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) ∧
        DefEq env ctx (subst m s) T

private theorem hasTypeInv_conv {env : Env} {ctx : Ctx} {e T1 T2 : Expr}
    (h : HasTypeInv env ctx e T1) (hc : DefEq env ctx T1 T2) : HasTypeInv env ctx e T2 := by
  cases e with
  | var i => obtain ⟨ty, h1, hd⟩ := h; exact ⟨ty, h1, .trans hd hc⟩
  | const id => obtain ⟨d, h1, hd⟩ := h; exact ⟨d, h1, .trans hd hc⟩
  | sort l => obtain ⟨hl, hd⟩ := h; exact ⟨hl, .trans hd hc⟩
  | pi d c => obtain ⟨l1, l2, h1, h2, hd⟩ := h; exact ⟨l1, l2, h1, h2, .trans hd hc⟩
  | lam dom body => obtain ⟨l1, cod, h1, h2, hd⟩ := h; exact ⟨l1, cod, h1, h2, .trans hd hc⟩
  | sigma a b => obtain ⟨l1, l2, h1, h2, hd⟩ := h; exact ⟨l1, l2, h1, h2, .trans hd hc⟩
  | pair aT bT a b => obtain ⟨l1, l2, h1, h2, h3, h4, hd⟩ := h; exact ⟨l1, l2, h1, h2, h3, h4, .trans hd hc⟩
  | unit l => exact .trans h hc
  | triv l => exact .trans h hc
  | empty l => exact .trans h hc
  | w s p => obtain ⟨l1, l2, h1, h2, hd⟩ := h; exact ⟨l1, l2, h1, h2, .trans hd hc⟩
  | sum a b => obtain ⟨l1, l2, h1, h2, hd⟩ := h; exact ⟨l1, l2, h1, h2, .trans hd hc⟩
  | nat => exact .trans h hc
  | zero => exact .trans h hc
  | natLit n => exact .trans h hc
  | id t l r => obtain ⟨lv, h1, h2, h3, hd⟩ := h; exact ⟨lv, h1, h2, h3, .trans hd hc⟩
  | sEq t l r => obtain ⟨lv, h1, h2, h3, hd⟩ := h; exact ⟨lv, h1, h2, h3, .trans hd hc⟩
  | sRefl t a => obtain ⟨l, h1, h2, hd⟩ := h; exact ⟨l, h1, h2, .trans hd hc⟩
  | sEmpty l => exact .trans h hc
  | squash t => obtain ⟨lv, h1, hd⟩ := h; exact ⟨lv, h1, .trans hd hc⟩
  | mkSquash t a => obtain ⟨l, h1, h2, hd⟩ := h; exact ⟨l, h1, h2, .trans hd hc⟩
  | unsquashEmpty s => obtain ⟨l, h1, hd⟩ := h; exact ⟨l, h1, .trans hd hc⟩
  | wf l s n => obtain ⟨hl, h1, h2, hd⟩ := h; exact ⟨hl, h1, h2, .trans hd hc⟩
  | succ n => obtain ⟨h1, hd⟩ := h; exact ⟨h1, .trans hd hc⟩
  | inl a b x => obtain ⟨l1, l2, h1, h2, h3, hd⟩ := h; exact ⟨l1, l2, h1, h2, h3, .trans hd hc⟩
  | inr a b y => obtain ⟨l1, l2, h1, h2, h3, hd⟩ := h; exact ⟨l1, l2, h1, h2, h3, .trans hd hc⟩
  | refl t a => obtain ⟨l, h1, h2, hd⟩ := h; exact ⟨l, h1, h2, .trans hd hc⟩
  | sup s p a f => obtain ⟨l1, l2, h1, h2, h3, h4, hd⟩ := h; exact ⟨l1, l2, h1, h2, h3, h4, .trans hd hc⟩
  | supf l s n a cs => obtain ⟨hl, h1, h2, h3, h4, hd⟩ := h; exact ⟨hl, h1, h2, h3, h4, .trans hd hc⟩
  | app f a => obtain ⟨dom, cod, h1, h2, hd⟩ := h; exact ⟨dom, cod, h1, h2, .trans hd hc⟩
  | fst p => obtain ⟨aT, bT, h1, hd⟩ := h; exact ⟨aT, bT, h1, .trans hd hc⟩
  | snd p => obtain ⟨aT, bT, h1, hd⟩ := h; exact ⟨aT, bT, h1, .trans hd hc⟩
  | elimEmpty m s => obtain ⟨ls, lm, h1, h2, hd⟩ := h; exact ⟨ls, lm, h1, h2, .trans hd hc⟩
  | elimSEmpty m s => obtain ⟨ls, lm, h1, h2, hd⟩ := h; exact ⟨ls, lm, h1, h2, .trans hd hc⟩
  | elimSquash m c s => obtain ⟨srcTy, lm, h1, h2, h3, hd⟩ := h; exact ⟨srcTy, lm, h1, h2, h3, .trans hd hc⟩
  | case m cl cr s => obtain ⟨lTy, rTy, lm, h1, h2, h3, h4, hd⟩ := h; exact ⟨lTy, rTy, lm, h1, h2, h3, h4, .trans hd hc⟩
  | elimNat m b st s => obtain ⟨lm, h1, h2, h3, h4, hd⟩ := h; exact ⟨lm, h1, h2, h3, h4, .trans hd hc⟩
  | j m b eq => obtain ⟨aTy, lhs, rhs, lm, h1, h2, h3, hd⟩ := h; exact ⟨aTy, lhs, rhs, lm, h1, h2, h3, .trans hd hc⟩
  | elimW m st s => obtain ⟨shape, pos, lm, h1, h2, h3, hd⟩ := h; exact ⟨shape, pos, lm, h1, h2, h3, .trans hd hc⟩
  | elimWf m st s => obtain ⟨l, shape, arity, lm, h1, h2, h3, hd⟩ := h; exact ⟨l, shape, arity, lm, h1, h2, h3, .trans hd hc⟩

/-- Unconditional syntax-directed inversion for `HasType`. -/
private theorem hasType_inv {env : Env} {ctx : Ctx} {e T : Expr}
    (h : HasType env ctx e T) : HasTypeInv env ctx e T :=
  match h with
  | .var h1 => ⟨_, h1, .refl _⟩
  | .const h1 => ⟨_, h1, .refl _⟩
  | .sort hl => ⟨hl, .refl _⟩
  | .pi h1 h2 => ⟨_, _, h1, h2, .refl _⟩
  | .lam h1 h2 => ⟨_, _, h1, h2, .refl _⟩
  | .sigma h1 h2 => ⟨_, _, h1, h2, .refl _⟩
  | .pair h1 h2 h3 h4 => ⟨_, _, h1, h2, h3, h4, .refl _⟩
  | .unit => .refl _
  | .triv => .refl _
  | .empty => .refl _
  | .w h1 h2 => ⟨_, _, h1, h2, .refl _⟩
  | .sum h1 h2 => ⟨_, _, h1, h2, .refl _⟩
  | .nat => .refl _
  | .zero => .refl _
  | .natLit => .refl _
  | .id h1 h2 h3 => ⟨_, h1, h2, h3, .refl _⟩
  | .sEq h1 h2 h3 => ⟨_, h1, h2, h3, .refl _⟩
  | .sRefl h1 h2 => ⟨_, h1, h2, .refl _⟩
  | .sEmpty => .refl _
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
-- Section 3: Minimal semantic metatheory interface (`SoundnessMeta`)
-- ============================================================================

/-- Minimal semantic MLTT + `Wf` metatheory assumptions for a verified environment `env`
    (13 fields). All structural/syntactic metatheory (de Bruijn algebra, generalized
    weakening, lift-congruence, context conversion, substitution typing, fixed-value
    substitution congruence, `EnvClosed`, `typeUniqueness`, and `subjectReduction`) is
    proved in `DeBruijn.lean`, `Metatheory.lean`, and below. Full βιδ confluence and
    βιδ type-former injectivity are proved unconditionally in `Confluence.lean`. -/
structure SoundnessMeta (env : Env) : Prop where
  -- Global declarations are well-typed (maintained inductively by `checkDecl_sound`)
  envWellTyped : EnvWellTyped env
  -- Typing validity (every inferred type is a valid type or top-level sort)
  validity : ∀ {ctx e ty},
    HasType env ctx e ty → IsType env ctx ty
  -- Value-varying substitution congruence
  substValCong : ∀ {ctx e v1 v2},
    DefEq env ctx v1 v2 → DefEq env ctx (subst e v1) (subst e v2)
  -- Type-former injectivity under full typed `DefEq` (including η and proof-irrelevance)
  sortInj : ∀ {ctx l1 l2},
    DefEq env ctx (.sort l1) (.sort l2) → l1 = l2
  piInj : ∀ {ctx d1 c1 d2 c2},
    DefEq env ctx (.pi d1 c1) (.pi d2 c2) →
    DefEq env ctx d1 d2 ∧ DefEq env (ctx.push d1) c1 c2
  sigmaInj : ∀ {ctx a1 b1 a2 b2},
    DefEq env ctx (.sigma a1 b1) (.sigma a2 b2) →
    DefEq env ctx a1 a2 ∧ DefEq env (ctx.push a1) b1 b2
  sumInj : ∀ {ctx a1 b1 a2 b2},
    DefEq env ctx (.sum a1 b1) (.sum a2 b2) →
    DefEq env ctx a1 a2 ∧ DefEq env ctx b1 b2
  idInj : ∀ {ctx t1 l1 r1 t2 l2 r2},
    DefEq env ctx (.id t1 l1 r1) (.id t2 l2 r2) →
    DefEq env ctx t1 t2 ∧ DefEq env ctx l1 l2 ∧ DefEq env ctx r1 r2
  squashInj : ∀ {ctx a1 a2},
    DefEq env ctx (.squash a1) (.squash a2) → DefEq env ctx a1 a2
  wInj : ∀ {ctx s1 p1 s2 p2},
    DefEq env ctx (.w s1 p1) (.w s2 p2) →
    DefEq env ctx s1 s2 ∧ DefEq env (ctx.push s1) p1 p2
  wfInj : ∀ {ctx l1 s1 n1 l2 s2 n2},
    DefEq env ctx (.wf l1 s1 n1) (.wf l2 s2 n2) →
    l1 = l2 ∧ DefEq env ctx s1 s2 ∧ DefEq env (ctx.push s1) n1 n2
  emptyInj : ∀ {ctx l1 l2},
    DefEq env ctx (.empty l1) (.empty l2) → l1 = l2
  sEmptyInj : ∀ {ctx l1 l2},
    DefEq env ctx (.sEmpty l1) (.sEmpty l2) → l1 = l2

namespace SoundnessMeta

-- ---- Proved structural metatheory (delegating to `DeBruijn.lean` & `Metatheory.lean`) ----

theorem envClosed {env : Env} (M : SoundnessMeta env) : EnvClosed env :=
  M.envWellTyped.envClosed

theorem ctxConvHasType {env : Env} (M : SoundnessMeta env) {ctx1 ctx2 : Ctx} {e ty : Expr}
    (hCtx : CtxDefEq env ctx1 ctx2) (h : HasType env ctx2 e ty) : HasType env ctx1 e ty :=
  ctxConv_hasType M.envClosed hCtx h

theorem ctxConvDefEq {env : Env} (M : SoundnessMeta env) {ctx1 ctx2 : Ctx} {a b : Expr}
    (hCtx : CtxDefEq env ctx1 ctx2) (h : DefEq env ctx2 a b) : DefEq env ctx1 a b :=
  ctxConv_defEq M.envClosed hCtx h

theorem weaken {env : Env} (M : SoundnessMeta env) {ctx ctx' : Ctx} {k : Nat} {e ty : Expr}
    (hExt : ExtCtx ctx k ctx') (h : HasType env ctx e ty) :
    HasType env ctx' (lift e k 0) (lift ty k 0) :=
  weaken_ext M.envClosed hExt h

theorem weakenUnder1 {env : Env} (M : SoundnessMeta env) {ctx ctx' : Ctx} {k : Nat} {a e ty : Expr}
    (hExt : ExtCtx ctx k ctx') (h : HasType env (ctx.push a) e ty) :
    HasType env (ctx'.push (lift a k 0)) (lift e k 1) (lift ty k 1) :=
  weaken_ext_under1 M.envClosed hExt h

theorem substHasType {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {a e ty v : Expr}
    (he : HasType env (ctx.push a) e ty) (hv : HasType env ctx v a) :
    HasType env ctx (subst e v) (subst ty v) :=
  subst_hasType M.envClosed he hv

theorem subst2HasType {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {a b e ty u v : Expr}
    (he : HasType env ((ctx.push a).push b) e ty)
    (hu : HasType env ctx u a) (hv : HasType env ctx v (subst b u)) :
    HasType env ctx (subst2 e u v) (subst2 ty u v) :=
  subst2_hasType M.envClosed he hu hv

theorem liftCong {env : Env} (M : SoundnessMeta env) {ctx ctx' : Ctx} {k : Nat} {a b : Expr}
    (hExt : ExtCtx ctx k ctx') (h : DefEq env ctx a b) :
    DefEq env ctx' (lift a k 0) (lift b k 0) :=
  liftCong_ext M.envClosed hExt h

theorem liftUnder1Cong {env : Env} (M : SoundnessMeta env) {ctx ctx' : Ctx} {k : Nat} {a e1 e2 : Expr}
    (hExt : ExtCtx ctx k ctx') (h : DefEq env (ctx.push a) e1 e2) :
    DefEq env (ctx'.push (lift a k 0)) (lift e1 k 1) (lift e2 k 1) :=
  liftCong_ext_under1 M.envClosed hExt h

theorem substCong {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {a e1 e2 v1 v2 : Expr}
    (he : DefEq env (ctx.push a) e1 e2) (hv : DefEq env ctx v1 v2)
    (hv1 : HasType env ctx v1 a) :
    DefEq env ctx (subst e1 v1) (subst e2 v2) :=
  .trans (subst_defEq M.envClosed he hv1) (M.substValCong hv)

theorem subst2ValCong {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {e u1 u2 v1 v2 : Expr}
    (hu : DefEq env ctx u1 u2) (hv : DefEq env ctx v1 v2) :
    DefEq env ctx (subst2 e u1 v1) (subst2 e u2 v2) := by
  have h2 : DefEq env ctx (subst2 e u1 v1) (subst2 e u1 v2) :=
    M.substValCong hv
  have hswap : ∀ u, subst2 e u v2 = subst (subst e (lift v2 1 0)) u := by
    intro u
    have h := substAt_substAt e (lift v2 1 0) u 0 0 (Nat.le_refl 0)
    have h1 : substAt (lift v2 1 0) u 0 = v2 := substLift1_uncond v2 u
    simpa [subst2, subst, h1] using h.symm
  have h3 : DefEq env ctx (subst2 e u1 v2) (subst2 e u2 v2) := by
    rw [hswap u1, hswap u2]
    exact M.substValCong hu
  exact .trans h2 h3

theorem subst2Cong {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {a b e1 e2 u1 u2 v1 v2 : Expr}
    (he : DefEq env ((ctx.push a).push b) e1 e2)
    (hu : DefEq env ctx u1 u2) (hv : DefEq env ctx v1 v2)
    (hu1 : HasType env ctx u1 a) (hv1 : HasType env ctx v1 (subst b u1)) :
    DefEq env ctx (subst2 e1 u1 v1) (subst2 e2 u2 v2) :=
  .trans (subst2_defEq M.envClosed he hu1 hv1) (M.subst2ValCong hu hv)

theorem etaCancel {env : Env} (_M : SoundnessMeta env) {ctx : Ctx} {dom e ty : Expr}
    (_h : HasType env (ctx.push dom) e ty) : subst (lift e 1 1) (.var 0) = e :=
  etaCancel_uncond e

theorem substLift3Var2 {env : Env} (_M : SoundnessMeta env) {ctx : Ctx} {a e ty : Expr}
    (_h : HasType env (ctx.push a) e ty) : subst (lift e 3 1) (.var 2) = lift e 2 0 :=
  substLift3Var2_uncond e

theorem liftComposeW {env : Env} (_M : SoundnessMeta env) {ctx : Ctx} {e ty : Expr}
    (_h : HasType env ctx e ty) : lift (lift e 2 0) 2 1 = lift (lift e 3 0) 1 0 :=
  liftComposeW_uncond e

theorem liftComposeWf {env : Env} (_M : SoundnessMeta env) {ctx : Ctx} {e ty : Expr}
    (_h : HasType env ctx e ty) :
    lift (lift (lift e 1 0) 2 0) 2 2 = lift (lift e 3 0) 2 0 :=
  liftComposeWf_uncond e

theorem substLift1 {env : Env} (_M : SoundnessMeta env) {ctx : Ctx} {e ty v : Expr}
    (_h : HasType env ctx e ty) : subst (lift e 1 0) v = e :=
  substLift1_uncond e v

theorem ext1 {env : Env} (_M : SoundnessMeta env) (ctx : Ctx) (d1 : Expr) : ExtCtx ctx 1 (ctx.push d1) :=
  .push d1 .zero

theorem ext2 {env : Env} (_M : SoundnessMeta env) (ctx : Ctx) (d1 d2 : Expr) : ExtCtx ctx 2 ((ctx.push d1).push d2) :=
  .push d2 (.push d1 .zero)

theorem ext3 {env : Env} (_M : SoundnessMeta env) (ctx : Ctx) (d1 d2 d3 : Expr) : ExtCtx ctx 3 (((ctx.push d1).push d2).push d3) :=
  .push d3 (.push d2 (.push d1 .zero))

theorem ext5 {env : Env} (_M : SoundnessMeta env) (ctx : Ctx) (d1 d2 d3 d4 d5 : Expr) :
    ExtCtx ctx 5 (((((ctx.push d1).push d2).push d3).push d4).push d5) :=
  .push d5 (.push d4 (.push d3 (.push d2 (.push d1 .zero))))

theorem typeUniqueness {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {e t1 t2 : Expr}
    (h1 : HasType env ctx e t1) (h2 : HasType env ctx e t2) : DefEq env ctx t1 t2 :=
  match h1 with
  | .var h1 => by
    obtain ⟨ty2, h2', hc⟩ := hasType_inv h2
    rw [h1] at h2'; cases h2'; exact hc
  | .const h1 => by
    obtain ⟨d2, h2', hc⟩ := hasType_inv h2
    rw [h1] at h2'; cases h2'; exact hc
  | .sort _ => by
    obtain ⟨_, hc⟩ := hasType_inv h2
    exact hc
  | .pi h1a h1b => by
    obtain ⟨l1', l2', h2a, h2b, hc⟩ := hasType_inv h2
    have e1 := M.sortInj (M.typeUniqueness h1a h2a)
    have e2 := M.sortInj (M.typeUniqueness h1b h2b)
    subst e1; subst e2; exact hc
  | .lam _ h1b => by
    obtain ⟨_, cod2, _, h2b, hc⟩ := hasType_inv h2
    exact .trans (.congPi (.refl _) (M.typeUniqueness h1b h2b)) hc
  | .app h1f h1a => by
    obtain ⟨dom2, cod2, h2f, _, hc⟩ := hasType_inv h2
    have ⟨_, eqCod⟩ := M.piInj (M.typeUniqueness h1f h2f)
    exact .trans (subst_defEq M.envClosed eqCod h1a) hc
  | .sigma h1a h1b => by
    obtain ⟨l1', l2', h2a, h2b, hc⟩ := hasType_inv h2
    have e1 := M.sortInj (M.typeUniqueness h1a h2a)
    have e2 := M.sortInj (M.typeUniqueness h1b h2b)
    subst e1; subst e2; exact hc
  | .pair _ _ _ _ => by
    obtain ⟨_, _, _, _, _, _, hc⟩ := hasType_inv h2
    exact hc
  | .fst h1p => by
    obtain ⟨aT2, bT2, h2p, hc⟩ := hasType_inv h2
    have ⟨eqA, _⟩ := M.sigmaInj (M.typeUniqueness h1p h2p)
    exact .trans eqA hc
  | .snd h1p => by
    obtain ⟨aT2, bT2, h2p, hc⟩ := hasType_inv h2
    have ⟨_, eqB⟩ := M.sigmaInj (M.typeUniqueness h1p h2p)
    exact .trans (subst_defEq M.envClosed eqB (.fst h1p)) hc
  | .unit | .triv | .empty | .nat | .zero | .natLit | .sEmpty =>
    hasType_inv h2
  | .elimEmpty _ _ => by
    obtain ⟨_, _, _, _, hc⟩ := hasType_inv h2; exact hc
  | .sum h1a h1b => by
    obtain ⟨l1', l2', h2a, h2b, hc⟩ := hasType_inv h2
    have e1 := M.sortInj (M.typeUniqueness h1a h2a)
    have e2 := M.sortInj (M.typeUniqueness h1b h2b)
    subst e1; subst e2; exact hc
  | .inl _ _ _ | .inr _ _ _ => by
    obtain ⟨_, _, _, _, _, hc⟩ := hasType_inv h2; exact hc
  | .case _ _ _ _ => by
    obtain ⟨_, _, _, _, _, _, _, hc⟩ := hasType_inv h2; exact hc
  | .succ _ => by
    obtain ⟨_, hc⟩ := hasType_inv h2; exact hc
  | .elimNat _ _ _ _ => by
    obtain ⟨_, _, _, _, _, hc⟩ := hasType_inv h2; exact hc
  | .id h1t _ _ => by
    obtain ⟨lv2, h2t, _, _, hc⟩ := hasType_inv h2
    have e := M.sortInj (M.typeUniqueness h1t h2t)
    subst e; exact hc
  | .refl _ _ => by
    obtain ⟨_, _, _, hc⟩ := hasType_inv h2; exact hc
  | .j h1eq _ _ => by
    obtain ⟨_, _, _, _, h2eq, _, _, hc⟩ := hasType_inv h2
    have ⟨_, _, eqRhs⟩ := M.idInj (M.typeUniqueness h1eq h2eq)
    exact .trans (M.subst2ValCong eqRhs (.refl _)) hc
  | .sEq h1t _ _ => by
    obtain ⟨lv2, h2t, _, _, hc⟩ := hasType_inv h2
    have e := M.sortInj (M.typeUniqueness h1t h2t)
    subst e; exact hc
  | .sRefl _ _ => by
    obtain ⟨_, _, _, hc⟩ := hasType_inv h2; exact hc
  | .elimSEmpty _ _ => by
    obtain ⟨_, _, _, _, hc⟩ := hasType_inv h2; exact hc
  | .squash h1t => by
    obtain ⟨lv2, h2t, hc⟩ := hasType_inv h2
    have e := M.sortInj (M.typeUniqueness h1t h2t)
    subst e; exact hc
  | .mkSquash _ _ => by
    obtain ⟨_, _, _, hc⟩ := hasType_inv h2; exact hc
  | .elimSquash _ _ _ => by
    obtain ⟨_, _, _, _, _, hc⟩ := hasType_inv h2; exact hc
  | .unsquashEmpty h1s => by
    obtain ⟨l2, h2s, hc⟩ := hasType_inv h2
    have e := M.emptyInj (M.squashInj (M.typeUniqueness h1s h2s))
    subst e; exact hc
  | .w h1a h1b => by
    obtain ⟨l1', l2', h2a, h2b, hc⟩ := hasType_inv h2
    have e1 := M.sortInj (M.typeUniqueness h1a h2a)
    have e2 := M.sortInj (M.typeUniqueness h1b h2b)
    subst e1; subst e2; exact hc
  | .sup _ _ _ _ => by
    obtain ⟨_, _, _, _, _, _, hc⟩ := hasType_inv h2; exact hc
  | .elimW _ _ _ => by
    obtain ⟨_, _, _, _, _, _, hc⟩ := hasType_inv h2; exact hc
  | .wf _ _ _ => by
    obtain ⟨_, _, _, hc⟩ := hasType_inv h2; exact hc
  | .supf _ _ _ _ _ => by
    obtain ⟨_, _, _, _, _, hc⟩ := hasType_inv h2; exact hc
  | .elimWf _ _ _ => by
    obtain ⟨_, _, _, _, _, _, _, hc⟩ := hasType_inv h2; exact hc
  | .conv h1' hc =>
    .trans (.symm hc) (M.typeUniqueness h1' h2)

theorem hasType_mkVec {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {l : Level} {elem len : Expr}
    (hl : l ≠ UInt64.size.toUInt64 - 1)
    (he : HasType env ctx elem (.sort l)) (hn : HasType env ctx len .nat) :
    HasType env ctx (mkVec l elem len) (.sort l) := by
  have hm : HasType env (ctx.push .nat) (.sort l) (.sort (l + 1)) := .sort hl
  have hb : HasType env ctx (.unit l) (subst (.sort l) .zero) := .unit
  have he2 : HasType env ((ctx.push .nat).push (.sort l)) (lift elem 2 0) (.sort l) := by
    simpa [lift] using M.weaken (M.ext2 ctx .nat (.sort l)) he
  have hvar1 : HasType env (((ctx.push .nat).push (.sort l)).push (lift elem 2 0)) (.var 1) (.sort l) := by
    apply HasType.var
    simp only [Ctx.lookup, Array.size_push]
    have hlt : 1 < ctx.size + 1 + 1 + 1 := by omega
    simp only [hlt, ↓reduceDIte]
    have hidx : ctx.size + 1 + 1 + 1 - 1 - 1 = ctx.size + 1 := by omega
    simp only [hidx]
    rw [Array.getElem_push_lt (by simp)]
    have hsz : ctx.size + 1 = (ctx.push .nat).size := by simp
    simp only [hsz, Array.getElem_push_eq]
    rfl
  have hst : HasType env ((ctx.push .nat).push (.sort l))
      (.sigma (lift elem 2 0) (.var 1)) (subst (lift (.sort l) 2 1) (.succ (.var 1))) := by
    have hsig := HasType.sigma he2 hvar1
    have hmax : max l l = l := by simp [max]
    simpa [subst, substAt, lift, hmax] using hsig
  simpa [mkVec, subst, substAt] using HasType.elimNat hm hb hst hn

theorem hasType_mkFin {env : Env} {ctx : Ctx} {len : Expr}
    (hn : HasType env ctx len .nat) :
    HasType env ctx (mkFin len) (.sort 0) := by
  have hm : HasType env (ctx.push .nat) (.sort 0) (.sort (0 + 1)) := .sort (by decide)
  have hb : HasType env ctx (.empty 0) (subst (.sort 0) .zero) := .empty
  have hv0 : HasType env ((ctx.push .nat).push (.sort 0)) (.var 0) (.sort 0) := by
    apply HasType.var
    rw [ctx_lookup_push_zero]; rfl
  have hst : HasType env ((ctx.push .nat).push (.sort 0))
      (.sum (.unit 0) (.var 0)) (subst (lift (.sort 0) 2 1) (.succ (.var 1))) := by
    have hsum := HasType.sum (.unit (l := 0)) hv0
    have hmax : max (0 : Level) 0 = 0 := rfl
    simpa [subst, substAt, lift, hmax] using hsum
  simpa [mkFin, subst, substAt] using HasType.elimNat hm hb hst hn

theorem hasType_mkNth {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {l : Level}
    {elem len cs idx : Expr}
    (hl : l ≠ UInt64.size.toUInt64 - 1)
    (he : HasType env ctx elem (.sort l))
    (hn : HasType env ctx len .nat)
    (hcs : HasType env ctx cs (mkVec l elem len))
    (hidx : HasType env ctx idx (mkFin len)) :
    HasType env ctx (mkNth l elem len cs idx) elem := by
  let motive := Expr.pi (mkVec l (lift elem 1 0) (.var 0))
    (.pi (mkFin (.var 1)) (lift elem 3 0))
  have hm : HasType env (ctx.push .nat) motive (.sort l) := by
    have hv0 : HasType env (ctx.push .nat) (.var 0) .nat := by
      apply HasType.var; rw [ctx_lookup_push_zero]; rfl
    have he1 : HasType env (ctx.push .nat) (lift elem 1 0) (.sort l) := by
      simpa [lift] using M.weaken (M.ext1 ctx .nat) he
    have hvec := M.hasType_mkVec hl he1 hv0
    have hv1 : HasType env ((ctx.push .nat).push (mkVec l (lift elem 1 0) (.var 0))) (.var 1) .nat := by
      apply HasType.var
      rw [ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl
    have hfin := hasType_mkFin hv1
    have he3 : HasType env (((ctx.push .nat).push (mkVec l (lift elem 1 0) (.var 0))).push (mkFin (.var 1)))
        (lift elem 3 0) (.sort l) := by
      simpa [lift] using M.weaken (M.ext3 ctx .nat _ _) he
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
    have hvec0 := M.hasType_mkVec hl he .zero
    have hfin0 : HasType env (ctx.push (mkVec l elem .zero)) (mkFin .zero) (.sort 0) :=
      hasType_mkFin .zero
    have hv0 : HasType env ((ctx.push (mkVec l elem .zero)).push (mkFin .zero)) (.var 0) (.empty 0) := by
      have hv : HasType env ((ctx.push (mkVec l elem .zero)).push (mkFin .zero)) (.var 0) (mkFin .zero) := by
        apply HasType.var
        rw [ctx_lookup_push_zero, lift_mkFin]; rfl
      exact .conv hv (.step .iotaNatZero)
    have he3 : HasType env (((ctx.push (mkVec l elem .zero)).push (mkFin .zero)).push (.empty 0))
        (lift elem 3 0) (.sort l) := by
      simpa [lift] using M.weaken (M.ext3 ctx _ _ _) he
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
    have hv1_2 : HasType env ctx2 (.var 1) .nat := by
      apply HasType.var
      rw [show ctx2 = (ctx.push .nat).push motive from rfl,
        ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl
    have he2 : HasType env ctx2 (lift elem 2 0) (.sort l) := by
      simpa [lift] using M.weaken (M.ext2 ctx .nat motive) he
    have hvecS : HasType env ctx2 vecS (.sort l) := M.hasType_mkVec hl he2 (.succ hv1_2)
    have hv2_3 : HasType env ctx3 (.var 2) .nat := by
      apply HasType.var
      rw [show ctx3 = ((ctx.push .nat).push motive).push vecS from rfl,
        ctx_lookup_push_succ, ctx_lookup_push_succ, ctx_lookup_push_zero]; rfl
    have hfinS : HasType env ctx3 finS (.sort 0) := hasType_mkFin (.succ hv2_3)
    have hv0_4 : HasType env ctx4 (.var 0) (.sum (.unit 0) (mkFin (.var 3))) := by
      have hv : HasType env ctx4 (.var 0) (mkFin (.succ (.var 3))) := by
        apply HasType.var
        rw [show ctx4 = ctx3.push finS from rfl, ctx_lookup_push_zero]
        simp only [finS, lift_mkFin, lift]; rfl
      have hred : Step env (mkFin (.succ (.var 3))) (.sum (.unit 0) (mkFin (.var 3))) := by
        have hstep1 := Step.iotaNatSucc (env := env) (m := .sort 0) (b := .empty 0)
          (st := .sum (.unit 0) (.var 0)) (k := .var 3)
        have hsub : subst2 (.sum (.unit 0) (.var 0)) (.var 3) (mkFin (.var 3)) =
            .sum (.unit 0) (mkFin (.var 3)) := by
          simp [subst2, subst, substAt, lift_zero]
        rw [show mkFin (.succ (.var 3)) =
              .elimNat (.sort 0) (.empty 0) (.sum (.unit 0) (.var 0)) (.succ (.var 3)) from rfl]
        rwa [← hsub]
      exact .conv hv (.step hred)
    have hm5 : HasType env (ctx4.push (.sum (.unit 0) (mkFin (.var 3)))) (lift elem 5 0) (.sort l) := by
      simpa [lift] using M.weaken (M.ext5 ctx .nat motive vecS finS _) he
    have hvar2_pair : HasType env ctx4 (.var 1)
        (.sigma (lift elem 4 0) (lift (mkVec l (lift elem 4 0) (.var 3)) 1 0)) := by
      have hv : HasType env ctx4 (.var 1) (mkVec l (lift elem 4 0) (.succ (.var 3))) := by
        apply HasType.var
        rw [show ctx4 = (ctx2.push vecS).push finS from rfl,
          ctx_lookup_push_succ, ctx_lookup_push_zero]
        simp only [Option.map_some]
        congr 1
        rw [lift_lift _ 1 1 0 0 (by omega) (by omega)]
        simp only [vecS, lift_mkVec, lift_lift elem 2 2 0 0 (by omega) (by omega), lift]
        rfl
      have hred : Step env (mkVec l (lift elem 4 0) (.succ (.var 3)))
          (.sigma (lift elem 4 0) (lift (mkVec l (lift elem 4 0) (.var 3)) 1 0)) := by
        have hstep1 := Step.iotaNatSucc (env := env) (m := .sort l) (b := .unit l)
          (st := .sigma (lift (lift elem 4 0) 2 0) (.var 1)) (k := .var 3)
        have hsub : subst2 (.sigma (lift (lift elem 4 0) 2 0) (.var 1)) (.var 3)
            (mkVec l (lift elem 4 0) (.var 3)) =
            .sigma (lift elem 4 0) (lift (mkVec l (lift elem 4 0) (.var 3)) 1 0) := by
          have hs1 : substAt (lift (lift elem 4 0) 2 0) (.var 3) 1 = lift (lift elem 4 0) 1 0 :=
            substAt_lift_same (lift elem 4 0) (.var 3) 2 1 0 (by omega) (by omega)
          have hs2 : substAt (lift (lift elem 4 0) 1 0) (mkVec l (lift elem 4 0) (.var 3)) 0 =
              lift elem 4 0 := substLift1_uncond (lift elem 4 0) _
          simp only [subst2, subst, substAt, hs1, hs2]
          rfl
        rw [show mkVec l (lift elem 4 0) (.succ (.var 3)) =
              .elimNat (.sort l) (.unit l) (.sigma (lift (lift elem 4 0) 2 0) (.var 1)) (.succ (.var 3)) from rfl]
        rwa [← hsub]
      exact .conv hv (.step hred)
    have hcaseL : HasType env (ctx4.push (.unit 0)) (.fst (.var 2))
        (subst (lift (lift elem 5 0) 1 1) (.inl (lift (.unit 0) 1 0) (lift (mkFin (.var 3)) 1 0) (.var 0))) := by
      have hsub : subst (lift (lift elem 5 0) 1 1)
          (.inl (lift (.unit 0) 1 0) (lift (mkFin (.var 3)) 1 0) (.var 0)) = lift elem 5 0 := by
        rw [lift_lift elem 5 1 0 1 (by omega) (by omega)]
        exact substAt_lift_same elem _ 6 0 0 (by omega) (by omega)
      rw [hsub]
      have hp := M.weaken (M.ext1 ctx4 (.unit 0)) hvar2_pair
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
      have hp := M.weaken (M.ext1 ctx4 (mkFin (.var 3))) hvar2_pair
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
        apply HasType.var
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
        apply HasType.var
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

theorem defEq_mkVec {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {l : Level} {e1 e2 n1 n2 : Expr}
    (he : DefEq env ctx e1 e2) (hn : DefEq env ctx n1 n2) :
    DefEq env ctx (mkVec l e1 n1) (mkVec l e2 n2) := by
  apply DefEq.congElimNat hn (.refl _) (.refl _)
  exact DefEq.congSigma (M.liftCong (M.ext2 ctx .nat (.sort l)) he) (.refl _)

theorem defEq_mkFin {env : Env} {ctx : Ctx} {n1 n2 : Expr} (hn : DefEq env ctx n1 n2) :
    DefEq env ctx (mkFin n1) (mkFin n2) :=
  DefEq.congElimNat hn (.refl _) (.refl _) (.refl _)

theorem defEq_mkNth {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {l : Level}
    {e1 e2 n1 n2 c1 c2 i1 i2 : Expr}
    (he : DefEq env ctx e1 e2) (hn : DefEq env ctx n1 n2)
    (hc : DefEq env ctx c1 c2) (hi : DefEq env ctx i1 i2) :
    DefEq env ctx (mkNth l e1 n1 c1 i1) (mkNth l e2 n2 c2 i2) := by
  unfold mkNth
  refine .congApp (.congApp ?_ hc) hi
  apply DefEq.congElimNat hn
  · -- motive
    apply DefEq.congPi
    · exact M.defEq_mkVec (M.liftCong (M.ext1 ctx .nat) he) (.refl _)
    · apply DefEq.congPi (.refl _)
      exact M.liftCong (M.ext3 ctx .nat _ _) he
  · -- base
    apply DefEq.congLam (M.defEq_mkVec he (.refl _))
    apply DefEq.congLam (.refl _)
    exact DefEq.congElimEmpty (l := 0) (.refl _) (M.liftCong (M.ext3 ctx _ _ _) he)
  · -- step
    apply DefEq.congLam (M.defEq_mkVec (M.liftCong (M.ext2 ctx .nat _) he) (.refl _))
    apply DefEq.congLam (.refl _)
    exact DefEq.congCase (lTy := .unit 0) (rTy := mkFin (.var 2)) (.refl _)
      (M.liftCong (M.ext5 ctx _ _ _ _ _) he) (.refl _) (.refl _)

private theorem substAt_lift1 (e v : Expr) : substAt (lift e 1 0) v 0 = e :=
  substLift1_uncond e v

/-- Single-step subject reduction for `K0`: proved from `EnvWellTyped`,
    typing inversion, substitution, and type-former injectivity. -/
theorem subjectReduction_step {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {e e' ty : Expr}
    (h : HasType env ctx e ty) (hs : Step env e e') : HasType env ctx e' ty := by
  induction hs generalizing ty with
  | @delta id body hBody =>
    obtain ⟨d, hGet, hConv⟩ := hasType_inv h
    simp only [Env.body, hGet] at hBody
    have hWT := (M.envWellTyped id d hGet).2 body hBody
    have ⟨hTyCl, hBCl⟩ := M.envClosed id d hGet
    have hWk := M.weaken (extCtx_empty ctx) hWT
    rw [lift_noop body ctx.size 0 (by rw [hBCl body hBody]; omega),
        lift_noop d.ty ctx.size 0 (by rw [hTyCl]; omega)] at hWk
    exact .conv hWk hConv
  | @betaApp dom body arg =>
    obtain ⟨dom0, cod0, hLam, hArg, hConv⟩ := hasType_inv h
    obtain ⟨_, cod, _, hBody, hPiEq⟩ := hasType_inv hLam
    have ⟨eqDom, eqCod⟩ := M.piInj hPiEq
    have hArg' : HasType env ctx arg dom := .conv hArg (.symm eqDom)
    have hSub := M.substHasType hBody hArg'
    exact .conv hSub (.trans (subst_defEq M.envClosed eqCod hArg') hConv)
  | @betaFst aT bT a b =>
    obtain ⟨aT0, bT0, hPair, hConv⟩ := hasType_inv h
    obtain ⟨_, _, _, _, ha, _, hSigEq⟩ := hasType_inv hPair
    have ⟨eqA, _⟩ := M.sigmaInj hSigEq
    exact .conv ha (.trans eqA hConv)
  | @betaSnd aT bT a b =>
    obtain ⟨aT0, bT0, hPair, hConv⟩ := hasType_inv h
    obtain ⟨_, _, _, _, ha, hb, hSigEq⟩ := hasType_inv hPair
    have ⟨_, eqB⟩ := M.sigmaInj hSigEq
    have h1 := subst_defEq M.envClosed eqB ha
    have h2 : DefEq env ctx (subst bT0 a) (subst bT0 (.fst (.pair aT bT a b))) :=
      M.substValCong (.symm (.step .betaFst))
    exact .conv hb (.trans (.trans h1 h2) hConv)
  | iotaNatZero =>
    obtain ⟨_, _, hb, _, _, hConv⟩ := hasType_inv h
    exact .conv hb hConv
  | iotaNatLitZero =>
    obtain ⟨_, _, hb, _, _, hConv⟩ := hasType_inv h
    exact .conv hb (.trans (M.substValCong (.symm .natLitZero)) hConv)
  | @iotaNatLitSucc m b st n hn =>
    obtain ⟨_, hm, hb, hst, _, hConv⟩ := hasType_inv h
    let k : Expr := if n == 1 then .zero else .natLit (n - 1)
    have hk : HasType env ctx k .nat := by
      dsimp only [k]
      split
      · exact .zero
      · exact .natLit
    have hih : HasType env ctx (.elimNat m b st k) (subst m k) :=
      .elimNat hm hb hst hk
    have hsub := M.subst2HasType hst hk hih
    have htyEq : subst2 (subst (lift m 2 1) (.succ (.var 1))) k (.elimNat m b st k) =
        subst m (.succ k) := by
      simp only [subst2, subst]
      rw [substAt_substAt (lift m 2 1) (.succ (.var 1)) k 0 1 (Nat.zero_le 1),
          substAt_substAt (substAt (lift m 2 1) k 2) (substAt (.succ (.var 1)) k 1)
            (.elimNat m b st k) 0 0 (Nat.le_refl 0),
          substAt_lift_same m k 2 2 1 (by omega) (by omega),
          substAt_lift_same m (.elimNat m b st k) 1 1 1 (by omega) (by omega)]
      simp only [Nat.sub_self, lift_zero, substAt, beq_self_eq_true, ↓reduceIte, substAt_lift1]
    rw [htyEq] at hsub
    exact .conv hsub (.trans (M.substValCong (.symm (.natLitSucc hn))) hConv)
  | @iotaNatSucc m b st k =>
    obtain ⟨_, hm, hb, hst, hsk, hConv⟩ := hasType_inv h
    obtain ⟨hk, _⟩ := hasType_inv hsk
    have hih : HasType env ctx (.elimNat m b st k) (subst m k) :=
      .elimNat hm hb hst hk
    have hsub := M.subst2HasType hst hk hih
    have htyEq : subst2 (subst (lift m 2 1) (.succ (.var 1))) k (.elimNat m b st k) =
        subst m (.succ k) := by
      simp only [subst2, subst]
      rw [substAt_substAt (lift m 2 1) (.succ (.var 1)) k 0 1 (Nat.zero_le 1),
          substAt_substAt (substAt (lift m 2 1) k 2) (substAt (.succ (.var 1)) k 1)
            (.elimNat m b st k) 0 0 (Nat.le_refl 0),
          substAt_lift_same m k 2 2 1 (by omega) (by omega),
          substAt_lift_same m (.elimNat m b st k) 1 1 1 (by omega) (by omega)]
      simp only [Nat.sub_self, lift_zero, substAt, beq_self_eq_true, ↓reduceIte, substAt_lift1]
    rw [htyEq] at hsub
    exact .conv hsub hConv
  | @iotaCaseInl m cl cr aT bT a =>
    obtain ⟨lTy, rTy, _, hsInl, _, hcl, _, hConv⟩ := hasType_inv h
    obtain ⟨_, _, _, _, ha, hSumEq⟩ := hasType_inv hsInl
    have ⟨eqL, _⟩ := M.sumInj hSumEq
    have ha' : HasType env ctx a lTy := .conv ha eqL
    have hsub := M.substHasType hcl ha'
    have htyEq : subst (subst (lift m 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) a =
        subst m (.inl lTy rTy a) := by
      simp only [subst]
      rw [substAt_substAt (lift m 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0)) a 0 0 (Nat.le_refl 0),
          substAt_lift_same m a 1 1 1 (by omega) (by omega)]
      simp only [Nat.sub_self, lift_zero, substAt, beq_self_eq_true, ↓reduceIte, substAt_lift1]
    rw [htyEq] at hsub
    have ⟨_, hSumWT⟩ := isType_of_ne_sort (M.validity hsInl) (fun _ h => by cases h)
    obtain ⟨_, _, hlTyWT, hrTyWT, _⟩ := hasType_inv hSumWT
    have hInlEq : DefEq env ctx (.inl lTy rTy a) (.inl aT bT a) :=
      .congInl (.refl a) (.inl hlTyWT hrTyWT ha') hsInl
    exact .conv hsub (.trans (M.substValCong hInlEq) hConv)
  | @iotaCaseInr m cl cr aT bT b =>
    obtain ⟨lTy, rTy, _, hsInr, _, _, hcr, hConv⟩ := hasType_inv h
    obtain ⟨_, _, _, _, hb, hSumEq⟩ := hasType_inv hsInr
    have ⟨_, eqR⟩ := M.sumInj hSumEq
    have hb' : HasType env ctx b rTy := .conv hb eqR
    have hsub := M.substHasType hcr hb'
    have htyEq : subst (subst (lift m 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) b =
        subst m (.inr lTy rTy b) := by
      simp only [subst]
      rw [substAt_substAt (lift m 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0)) b 0 0 (Nat.le_refl 0),
          substAt_lift_same m b 1 1 1 (by omega) (by omega)]
      simp only [Nat.sub_self, lift_zero, substAt, beq_self_eq_true, ↓reduceIte, substAt_lift1]
    rw [htyEq] at hsub
    have ⟨_, hSumWT⟩ := isType_of_ne_sort (M.validity hsInr) (fun _ h => by cases h)
    obtain ⟨_, _, hlTyWT, hrTyWT, _⟩ := hasType_inv hSumWT
    have hInrEq : DefEq env ctx (.inr lTy rTy b) (.inr aT bT b) :=
      .congInr (.refl b) (.inr hlTyWT hrTyWT hb') hsInr
    exact .conv hsub (.trans (M.substValCong hInrEq) hConv)
  | @iotaJ m b aT a =>
    obtain ⟨aTy, lhs, rhs, _, hRefl, _, hb, hConv⟩ := hasType_inv h
    obtain ⟨_, _, _, hIdEq⟩ := hasType_inv hRefl
    have ⟨_, eqL, eqR⟩ := M.idInj hIdEq
    have eqLR : DefEq env ctx lhs rhs := .trans (.symm eqL) eqR
    have ⟨_, hIdWT⟩ := isType_of_ne_sort (M.validity hRefl) (fun _ h => by cases h)
    obtain ⟨_, haTyWT, hlhsWT, _, _⟩ := hasType_inv hIdWT
    have hReflLhs : HasType env ctx (.refl aTy lhs) (.id aTy lhs rhs) :=
      .conv (.refl haTyWT hlhsWT) (.congId (.refl aTy) (.refl lhs) eqLR)
    have hReflEq : DefEq env ctx (.refl aTy lhs) (.refl aT a) :=
      .congRefl (.symm eqL) hReflLhs hRefl
    exact .conv hb (.trans (M.subst2ValCong eqLR hReflEq) hConv)
  | @iotaSquash m c aT a =>
    obtain ⟨srcTy, _, hMk, _, hc, hConv⟩ := hasType_inv h
    obtain ⟨_, _, ha, hSqEq⟩ := hasType_inv hMk
    have eqSrc := M.squashInj hSqEq
    have ha' : HasType env ctx a srcTy := .conv ha eqSrc
    have hsub := M.substHasType hc ha'
    have htyEq : subst (.squash (subst (lift m 1 1) (.mkSquash (lift srcTy 1 0) (.var 0)))) a =
        .squash (subst m (.mkSquash srcTy a)) := by
      simp only [subst, substAt]
      congr 1
      rw [substAt_substAt (lift m 1 1) (.mkSquash (lift srcTy 1 0) (.var 0)) a 0 0 (Nat.le_refl 0),
          substAt_lift_same m a 1 1 1 (by omega) (by omega)]
      simp only [Nat.sub_self, lift_zero, substAt, beq_self_eq_true, ↓reduceIte, substAt_lift1]
    rw [htyEq] at hsub
    have ⟨_, hSqWT⟩ := isType_of_ne_sort (M.validity hMk) (fun _ h => by cases h)
    obtain ⟨_, hsrcWT, _⟩ := hasType_inv hSqWT
    have hMkEq : DefEq env ctx (.mkSquash srcTy a) (.mkSquash aT a) :=
      .squashIrr (.mkSquash hsrcWT ha') hMk
    exact .conv hsub (.trans (.congSquash (M.substValCong hMkEq)) hConv)
  | @iotaUnsquashEmpty aT a =>
    obtain ⟨l, hMk, hConv⟩ := hasType_inv h
    obtain ⟨_, _, ha, hSqEq⟩ := hasType_inv hMk
    exact .conv ha (.trans (M.squashInj hSqEq) hConv)
  | @iotaW m st shape pos a f =>
    obtain ⟨shape0, pos0, lm, hSup, hm, hst, hConv⟩ := hasType_inv h
    obtain ⟨_, _, hshape, hpos, ha, hf, hwEq⟩ := hasType_inv hSup
    have ⟨eqShape, eqPos⟩ := M.wInj hwEq
    have eqDom : DefEq env ctx (subst pos a) (subst pos0 a) :=
      subst_defEq M.envClosed eqPos ha
    have ha0 : HasType env ctx a shape0 := .conv ha eqShape
    have hf0 : HasType env ctx f (subst (.pi pos0 (lift (.w shape0 pos0) 2 0)) a) := by
      have hty : subst (.pi pos0 (lift (.w shape0 pos0) 2 0)) a =
          .pi (subst pos0 a) (lift (.w shape0 pos0) 1 0) := by
        simp only [subst, substAt, substAt_lift_same (.w shape0 pos0) a 2 1 0 (by omega) (by omega)]
      rw [hty]
      exact .conv hf (.congPi eqDom (M.liftCong (M.ext1 ctx _) hwEq))
    -- Type the recursive call `ih`
    let dom := subst pos a
    have hdomWT := M.substHasType hpos ha
    let ctx1 := ctx.push dom
    have hExt1 : ExtCtx ctx 1 ctx1 := M.ext1 ctx dom
    have hApp : HasType env ctx1 (.app (lift f 1 0) (.var 0))
        (.w (lift shape0 1 0) (lift pos0 1 1)) := by
      have hf1 : HasType env ctx1 (lift f 1 0)
          (.pi (lift dom 1 0) (lift (.w shape pos) 2 0)) := by
        have h := M.weaken hExt1 hf
        have hty : lift (.pi dom (lift (.w shape pos) 1 0)) 1 0 =
            .pi (lift dom 1 0) (lift (.w shape pos) 2 0) := by
          change Expr.pi (lift dom 1 0) (lift (lift (.w shape pos) 1 0) 1 1) = _
          rw [lift_lift (.w shape pos) 1 1 0 1 (by omega) (by omega)]
        rwa [hty] at h
      have hv0 : HasType env ctx1 (.var 0) (lift dom 1 0) :=
        .var (ctx_lookup_push_zero ctx dom)
      have ha1 := HasType.app hf1 hv0
      have hsub : subst (lift (.w shape pos) 2 0) (.var 0) = lift (.w shape pos) 1 0 :=
        substAt_lift_same (.w shape pos) (.var 0) 2 0 0 (by omega) (by omega)
      rw [hsub] at ha1
      exact .conv ha1 (M.liftCong hExt1 hwEq)
    have hm1 : HasType env (ctx1.push (.w (lift shape0 1 0) (lift pos0 1 1)))
        (lift m 1 1) (.sort lm) := by
      simpa [lift] using M.weakenUnder1 hExt1 hm
    have hst1 : HasType env
        (((ctx1.push (lift shape0 1 0)).push
            (.pi (lift pos0 1 1) (lift (.w (lift shape0 1 0) (lift pos0 1 1)) 2 0))).push
          (.pi (lift (lift pos0 1 1) 1 0) (subst (lift (lift m 1 1) 3 1) (.app (.var 1) (.var 0)))))
        (lift st 1 3)
        (subst (lift (lift m 1 1) 3 1)
          (.sup (lift (lift shape0 1 0) 3 0) (lift (lift pos0 1 1) 3 1) (.var 2) (.var 1))) := by
      have hIns : InsertCtx 1 3
          (((ctx.push shape0).push (.pi pos0 (lift (.w shape0 pos0) 2 0))).push
            (.pi (lift pos0 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))))
          (((ctx1.push (lift shape0 1 0)).push
            (lift (.pi pos0 (lift (.w shape0 pos0) 2 0)) 1 1)).push
            (lift (.pi (lift pos0 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))) 1 2)) :=
        .push _ (.push _ (.push _ (.zero hExt1)))
      have hWk := weaken_hasType M.envClosed hst hIns
      have ⟨he1, he2, he3⟩ := lift_elimW_step_ctx (shape := shape0) (pos := pos0) (m := m) (k := 1) (c := 0)
      rw [he1, he2, he3] at hWk
      exact hWk
    have hihBody : HasType env ctx1
        (.elimW (lift m 1 1) (lift st 1 3) (.app (lift f 1 0) (.var 0)))
        (subst (lift m 1 1) (.app (lift f 1 0) (.var 0))) :=
      .elimW hApp hm1 hst1
    have hih0 : HasType env ctx
        (.lam dom (.elimW (lift m 1 1) (lift st 1 3) (.app (lift f 1 0) (.var 0))))
        (subst2 (.pi (lift pos0 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))) a f) := by
      have hty : subst2 (.pi (lift pos0 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))) a f =
          .pi (subst pos0 a) (subst (lift m 1 1) (.app (lift f 1 0) (.var 0))) := by
        simp only [subst2, subst, substAt]
        rw [substAt_lift_ge pos0 a 1 0 1 (by omega),
            show (1 : Nat) - 1 = 0 from rfl,
            substAt_lift1,
            substAt_substAt (lift m 3 1) (.app (.var 1) (.var 0)) a 0 2 (Nat.zero_le 2),
            substAt_lift_same m a 3 3 1 (by omega) (by omega),
            substAt_substAt (lift m 2 1) (substAt (.app (.var 1) (.var 0)) a 2) f 0 1 (Nat.zero_le 1),
            substAt_lift_same m f 2 2 1 (by omega) (by omega)]
        simp [substAt]
      rw [hty]
      exact .conv (.lam hdomWT hihBody) (.congPi eqDom (.refl _))
    have hSub := subst3_hasType M.envClosed hst ha0 hf0 hih0
    have hResTy : subst3
        (subst (lift m 3 1) (.sup (lift shape0 3 0) (lift pos0 3 1) (.var 2) (.var 1)))
        a f (.lam dom (.elimW (lift m 1 1) (lift st 1 3) (.app (lift f 1 0) (.var 0)))) =
        subst m (.sup shape0 pos0 a f) := by
      let ih := Expr.lam dom (.elimW (lift m 1 1) (lift st 1 3) (.app (lift f 1 0) (.var 0)))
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
    rw [hResTy] at hSub
    have ⟨_, hw0WT⟩ := isType_of_ne_sort (M.validity hSup) (fun _ h => by cases h)
    obtain ⟨_, _, hshape0, hpos0, _⟩ := hasType_inv hw0WT
    have hf0' : HasType env ctx f (.pi (subst pos0 a) (lift (.w shape0 pos0) 1 0)) := by
      have hty : subst (.pi pos0 (lift (.w shape0 pos0) 2 0)) a =
          .pi (subst pos0 a) (lift (.w shape0 pos0) 1 0) := by
        simp only [subst, substAt, substAt_lift_same (.w shape0 pos0) a 2 1 0 (by omega) (by omega)]
      rwa [hty] at hf0
    have hSupEq : DefEq env ctx (.sup shape0 pos0 a f) (.sup shape pos a f) :=
      .congSup (.refl a) (.refl f) (.sup hshape0 hpos0 ha0 hf0') hSup
    exact .conv hSub (.trans (M.substValCong hSupEq) hConv)
  | @iotaWf l m st shape arity a cs =>
    obtain ⟨l0, shape0, arity0, lm, hSupf, hm, hst, hConv⟩ := hasType_inv h
    obtain ⟨hl, hshape, harity, ha, hcs, hwfEq⟩ := hasType_inv hSupf
    have ⟨hlEq, eqShape, eqArity⟩ := M.wfInj hwfEq
    subst hlEq
    have eqNA : DefEq env ctx (subst arity a) (subst arity0 a) :=
      subst_defEq M.envClosed eqArity ha
    have ha0 : HasType env ctx a shape0 := .conv ha eqShape
    have hcs0 : HasType env ctx cs (subst (mkVec l (lift (.wf l shape0 arity0) 1 0) arity0) a) := by
      have hty : subst (mkVec l (lift (.wf l shape0 arity0) 1 0) arity0) a =
          mkVec l (.wf l shape0 arity0) (subst arity0 a) := by
        simp only [subst, substAt_mkVec, substAt_lift1]
      rw [hty]
      exact .conv hcs (M.defEq_mkVec hwfEq eqNA)
    -- Type the recursive call `ih`
    let wfTy := Expr.wf l shape arity
    let wfTy0 := Expr.wf l shape0 arity0
    let nA := subst arity a
    let nA0 := subst arity0 a
    have hnAWT : HasType env ctx nA .nat := M.substHasType harity ha
    have hFinWT : HasType env ctx (mkFin nA) (.sort 0) := hasType_mkFin hnAWT
    let ctx1 := ctx.push (mkFin nA)
    have hExt1 : ExtCtx ctx 1 ctx1 := M.ext1 ctx (mkFin nA)
    let child := mkNth l (lift wfTy 1 0) (lift nA 1 0) (lift cs 1 0) (.var 0)
    have hChild : HasType env ctx1 child (.wf l (lift shape0 1 0) (lift arity0 1 1)) := by
      have hwf1 : HasType env ctx1 (lift wfTy 1 0) (.sort l) :=
        M.weaken hExt1 (HasType.wf hl hshape harity)
      have hnA1 : HasType env ctx1 (lift nA 1 0) .nat :=
        M.weaken hExt1 hnAWT
      have hcs1 : HasType env ctx1 (lift cs 1 0) (mkVec l (lift wfTy 1 0) (lift nA 1 0)) := by
        simpa [lift_mkVec] using M.weaken hExt1 hcs
      have hv0 : HasType env ctx1 (.var 0) (mkFin (lift nA 1 0)) := by
        have hv : HasType env ctx1 (.var 0) (lift (mkFin nA) 1 0) :=
          .var (ctx_lookup_push_zero ctx (mkFin nA))
        rwa [lift_mkFin] at hv
      have hnth := M.hasType_mkNth hl hwf1 hnA1 hcs1 hv0
      exact .conv hnth (M.liftCong hExt1 hwfEq)
    have hm1 : HasType env (ctx1.push (.wf l (lift shape0 1 0) (lift arity0 1 1)))
        (lift m 1 1) (.sort lm) := by
      simpa [lift] using M.weakenUnder1 hExt1 hm
    have hst1 : HasType env
        (((ctx1.push (lift shape0 1 0)).push
            (mkVec l (lift (.wf l (lift shape0 1 0) (lift arity0 1 1)) 1 0) (lift arity0 1 1))).push
          (.pi (mkFin (lift (lift arity0 1 1) 1 0))
            (subst (lift (lift m 1 1) 3 1)
              (mkNth l (lift (.wf l (lift shape0 1 0) (lift arity0 1 1)) 3 0)
                (lift (lift arity0 1 1) 2 0) (.var 1) (.var 0)))))
        (lift st 1 3)
        (subst (lift (lift m 1 1) 3 1)
          (.supf l (lift (lift shape0 1 0) 3 0) (lift (lift arity0 1 1) 3 1) (.var 2) (.var 1))) := by
      have hIns : InsertCtx 1 3
          (((ctx.push shape0).push (mkVec l (lift (.wf l shape0 arity0) 1 0) arity0)).push
            (.pi (mkFin (lift arity0 1 0))
              (subst (lift m 3 1)
                (mkNth l (lift (.wf l shape0 arity0) 3 0) (lift arity0 2 0) (.var 1) (.var 0)))))
          (((ctx1.push (lift shape0 1 0)).push
            (lift (mkVec l (lift (.wf l shape0 arity0) 1 0) arity0) 1 1)).push
            (lift (.pi (mkFin (lift arity0 1 0))
              (subst (lift m 3 1)
                (mkNth l (lift (.wf l shape0 arity0) 3 0) (lift arity0 2 0) (.var 1) (.var 0)))) 1 2)) :=
        .push _ (.push _ (.push _ (.zero hExt1)))
      have hWk := weaken_hasType M.envClosed hst hIns
      have ⟨he1, he2, he3⟩ := lift_elimWf_step_ctx (l := l) (shape := shape0) (arity := arity0) (m := m) (k := 1) (c := 0)
      rw [he1, he2, he3] at hWk
      exact hWk
    have hihBody : HasType env ctx1
        (.elimWf (lift m 1 1) (lift st 1 3) child)
        (subst (lift m 1 1) child) :=
      .elimWf hChild hm1 hst1
    let ih := Expr.lam (mkFin nA) (.elimWf (lift m 1 1) (lift st 1 3) child)
    have hih0 : HasType env ctx ih
        (subst2 (.pi (mkFin (lift arity0 1 0))
          (subst (lift m 3 1)
            (mkNth l (lift wfTy0 3 0) (lift arity0 2 0) (.var 1) (.var 0)))) a cs) := by
      have hty : subst2 (.pi (mkFin (lift arity0 1 0))
          (subst (lift m 3 1)
            (mkNth l (lift wfTy0 3 0) (lift arity0 2 0) (.var 1) (.var 0)))) a cs =
          .pi (mkFin nA0)
            (subst (lift m 1 1) (mkNth l (lift wfTy0 1 0) (lift nA0 1 0) (lift cs 1 0) (.var 0))) := by
        simp only [subst2, subst, substAt, substAt_mkFin]
        rw [substAt_lift_ge arity0 a 1 0 1 (by omega),
            show (1 : Nat) - 1 = 0 from rfl,
            substAt_lift1,
            substAt_substAt (lift m 3 1) _ a 0 2 (Nat.zero_le 2),
            substAt_lift_same m a 3 3 1 (by omega) (by omega),
            substAt_substAt (lift m 2 1) _ cs 0 1 (Nat.zero_le 1),
            substAt_lift_same m cs 2 2 1 (by omega) (by omega)]
        congr 1
        simp only [Nat.sub_zero, show (2 : Nat) - 1 = 1 from rfl]
        congr 1
        simp only [substAt_mkNth,
          substAt_lift_same wfTy0 a 3 2 0 (by omega) (by omega),
          substAt_lift_same wfTy0 cs 2 1 0 (by omega) (by omega),
          substAt_lift_ge arity0 a 2 0 2 (by omega),
          Nat.sub_self,
          substAt_lift_same (substAt arity0 a 0) cs 2 1 0 (by omega) (by omega),
          substAt]
        rfl
      rw [hty]
      have hChildEq : DefEq env ctx1 child
          (mkNth l (lift wfTy0 1 0) (lift nA0 1 0) (lift cs 1 0) (.var 0)) :=
        M.defEq_mkNth (M.liftCong hExt1 hwfEq) (M.liftCong hExt1 eqNA) (.refl _) (.refl _)
      exact .conv (.lam hFinWT hihBody)
        (.congPi (defEq_mkFin eqNA) (M.substValCong hChildEq))
    have hSub := subst3_hasType M.envClosed hst ha0 hcs0 hih0
    have hResTy : subst3
        (subst (lift m 3 1) (.supf l (lift shape0 3 0) (lift arity0 3 1) (.var 2) (.var 1)))
        a cs ih = subst m (.supf l shape0 arity0 a cs) := by
      change substAt (substAt (substAt
        (substAt (lift m 3 1) (.supf l (lift shape0 3 0) (lift arity0 3 1) (.var 2) (.var 1)) 0)
        a 2) cs 1) ih 0 = substAt m (.supf l shape0 arity0 a cs) 0
      rw [substAt_substAt (lift m 3 1) _ a 0 2 (Nat.zero_le 2),
          substAt_lift_same m a 3 3 1 (by omega) (by omega),
          substAt_substAt (lift m 2 1) _ cs 0 1 (Nat.zero_le 1),
          substAt_lift_same m cs 2 2 1 (by omega) (by omega),
          substAt_substAt (lift m 1 1) _ ih 0 0 (Nat.le_refl 0),
          substAt_lift_same m ih 1 1 1 (by omega) (by omega)]
      simp only [Nat.sub_zero, Nat.sub_self, lift_zero]
      congr 1
      simp only [substAt,
        substAt_lift_same shape0 a 3 2 0 (by omega) (by omega),
        substAt_lift_same shape0 cs 2 1 0 (by omega) (by omega),
        substAt_lift_same arity0 a 3 3 1 (by omega) (by omega),
        substAt_lift_same arity0 cs 2 2 1 (by omega) (by omega),
        substAt_lift_same arity0 ih 1 1 1 (by omega) (by omega),
        show (2 : Nat) - 1 = 1 from rfl,
        show (1 == 2) = false from rfl, show ¬ (1 > 2) from by omega, Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte,
        substAt_lift_same a cs 2 1 0 (by omega) (by omega),
        Nat.sub_self, lift_zero, substAt_lift1]
    rw [hResTy] at hSub
    have ⟨_, hwf0WT⟩ := isType_of_ne_sort (M.validity hSupf) (fun _ h => by cases h)
    obtain ⟨_, hshape0, harity0, _⟩ := hasType_inv hwf0WT
    have hcs0' : HasType env ctx cs (mkVec l (.wf l shape0 arity0) (subst arity0 a)) := by
      have hty : subst (mkVec l (lift (.wf l shape0 arity0) 1 0) arity0) a =
          mkVec l (.wf l shape0 arity0) (subst arity0 a) := by
        simp only [subst, substAt_mkVec, substAt_lift1]
      rwa [hty] at hcs0
    have hSupfEq : DefEq env ctx (.supf l shape0 arity0 a cs) (.supf l shape arity a cs) :=
      .congSupf (.refl a) (.refl cs) (.supf hl hshape0 harity0 ha0 hcs0') hSupf
    exact .conv hSub (.trans (M.substValCong hSupfEq) hConv)
  | congApp hs ih =>
    obtain ⟨dom, cod, hf, ha, hConv⟩ := hasType_inv h
    exact .conv (.app (ih hf) ha) hConv
  | congFst hs ih =>
    obtain ⟨aT, bT, hp, hConv⟩ := hasType_inv h
    exact .conv (.fst (ih hp)) hConv
  | congSnd hs ih =>
    obtain ⟨aT, bT, hp, hConv⟩ := hasType_inv h
    exact .conv (.snd (ih hp)) (.trans (M.substValCong (.symm (.congFst (.step hs)))) hConv)
  | congElimEmpty hs ih =>
    obtain ⟨ls, lm, hsc, hm, hConv⟩ := hasType_inv h
    exact .conv (.elimEmpty (ih hsc) hm) (.trans (M.substValCong (.symm (.step hs))) hConv)
  | congElimSEmpty hs ih =>
    obtain ⟨ls, lm, hsc, hm, hConv⟩ := hasType_inv h
    exact .conv (.elimSEmpty (ih hsc) hm) (.trans (M.substValCong (.symm (.step hs))) hConv)
  | congElimNat hs ih =>
    obtain ⟨lm, hm, hb, hst, hsc, hConv⟩ := hasType_inv h
    exact .conv (.elimNat hm hb hst (ih hsc)) (.trans (M.substValCong (.symm (.step hs))) hConv)
  | congCase hs ih =>
    obtain ⟨lTy, rTy, lm, hsc, hm, hcl, hcr, hConv⟩ := hasType_inv h
    exact .conv (.case (ih hsc) hm hcl hcr) (.trans (M.substValCong (.symm (.step hs))) hConv)
  | congJ hs ih =>
    obtain ⟨aTy, lhs, rhs, lm, heq, hm, hb, hConv⟩ := hasType_inv h
    exact .conv (.j (ih heq) hm hb) (.trans (M.subst2ValCong (.refl _) (.symm (.step hs))) hConv)
  | congElimSquash hs ih =>
    obtain ⟨srcTy, lm, hsc, hm, hc, hConv⟩ := hasType_inv h
    exact .conv (.elimSquash (ih hsc) hm hc) (.trans (.congSquash (M.substValCong (.symm (.step hs)))) hConv)
  | congUnsquashEmpty hs ih =>
    obtain ⟨l, hsc, hConv⟩ := hasType_inv h
    exact .conv (.unsquashEmpty (ih hsc)) hConv
  | congElimW hs ih =>
    obtain ⟨shape, pos, lm, hsc, hm, hst, hConv⟩ := hasType_inv h
    exact .conv (.elimW (ih hsc) hm hst) (.trans (M.substValCong (.symm (.step hs))) hConv)
  | congElimWf hs ih =>
    obtain ⟨l, shape, arity, lm, hsc, hm, hst, hConv⟩ := hasType_inv h
    exact .conv (.elimWf (ih hsc) hm hst) (.trans (M.substValCong (.symm (.step hs))) hConv)

/-- Multi-step subject reduction for `K0`. -/
theorem subjectReduction {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {e e' ty : Expr}
    (h : HasType env ctx e ty) (hr : Reduces env e e') : HasType env ctx e' ty := by
  induction hr with
  | refl => exact h
  | step hs _ ih => exact ih (M.subjectReduction_step h hs)

theorem isType_reduces {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {a b : Expr}
    (h : IsType env ctx a) (hr : Reduces env a b) :
    IsType env ctx b := by
  rcases h with ⟨ty, ht⟩ | ⟨l, rfl⟩
  · exact Or.inl ⟨ty, M.subjectReduction ht hr⟩
  · rw [reduces_sort_eq hr]; exact Or.inr ⟨l, rfl⟩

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

private theorem red_defEq_join {env : Env} {ctx : Ctx} {a a' b b' : Expr}
    (ha : Reduces env a a') (hb : Reduces env b b') (heq : DefEq env ctx a' b') :
    DefEq env ctx a b :=
  .trans (reduces_to_defEq ha) (.trans heq (.symm (reduces_to_defEq hb)))

private theorem hasType_var0 {env : Env} (ctx : Ctx) (a : Expr) :
    HasType env (ctx.push a) (.var 0) (lift a 1 0) := by
  apply HasType.var
  simp [Ctx.lookup]

private theorem hasType_var1 {env : Env} (ctx : Ctx) (a b : Expr) :
    HasType env ((ctx.push a).push b) (.var 1) (lift a 2 0) := by
  apply HasType.var
  simp only [Ctx.lookup, Array.size_push]
  have hlt : 1 < ctx.size + 1 + 1 := by omega
  simp only [hlt, ↓reduceDIte]
  have hidx : ctx.size + 1 + 1 - 1 - 1 = ctx.size := by omega
  simp only [hidx]
  rw [Array.getElem_push_lt (by simp)]
  simp

private theorem hasType_var2 {env : Env} (ctx : Ctx) (a b c : Expr) :
    HasType env (((ctx.push a).push b).push c) (.var 2) (lift a 3 0) := by
  apply HasType.var
  simp only [Ctx.lookup, Array.size_push]
  have hlt : 2 < ctx.size + 1 + 1 + 1 := by omega
  simp only [hlt, ↓reduceDIte]
  have hidx : ctx.size + 1 + 1 + 1 - 1 - 2 = ctx.size := by omega
  simp only [hidx]
  rw [Array.getElem_push_lt (by simp; omega)]
  rw [Array.getElem_push_lt (by simp)]
  simp

private theorem hasType_var1_of3 {env : Env} (ctx : Ctx) (a b c : Expr) :
    HasType env (((ctx.push a).push b).push c) (.var 1) (lift b 2 0) := by
  apply HasType.var
  simp only [Ctx.lookup, Array.size_push]
  have hlt : 1 < ctx.size + 1 + 1 + 1 := by omega
  simp only [hlt, ↓reduceDIte]
  have hidx : ctx.size + 1 + 1 + 1 - 1 - 1 = ctx.size + 1 := by omega
  simp only [hidx]
  rw [Array.getElem_push_lt (by simp)]
  have hsz : ctx.size + 1 = (ctx.push a).size := by simp
  simp only [hsz, Array.getElem_push_eq]

/-- Combined soundness invariant for all 10 mutually recursive functions in `Check.lean`
    at fuel budget `fuel`. -/
private def SoundAt (env : Env) (fuel : Nat) : Prop :=
  -- 1. isDefEqTy
  (∀ ctx a b rem, IsType env ctx a → IsType env ctx b →
    isDefEqTy env ctx a b fuel = .ok (true, rem) → DefEq env ctx a b) ∧
  -- 2. isDefEq
  (∀ ctx a b ty rem, HasType env ctx a ty → HasType env ctx b ty →
    isDefEq env ctx a b ty fuel = .ok (true, rem) → DefEq env ctx a b) ∧
  -- 3. tryMeetBeforeEta
  (∀ ctx a b res rem, tryMeetBeforeEta env ctx a b fuel = .ok (res, rem) →
    match res with
    | none => IsType env ctx a → IsType env ctx b → DefEq env ctx a b
    | some (a', b') => Reduces env a a' ∧ Reduces env b b') ∧
  -- 4. tryMeetLoop
  (∀ ctx a b res rem, tryMeetLoop env ctx a b fuel = .ok (res, rem) →
    match res with
    | none => IsType env ctx a → IsType env ctx b → DefEq env ctx a b
    | some (a', b') => Reduces env a a' ∧ Reduces env b b') ∧
  -- 5. reduceForEq
  (∀ ctx a b res rem, reduceForEq env ctx a b fuel = .ok (res, rem) →
    match res with
    | none => IsType env ctx a → IsType env ctx b → DefEq env ctx a b
    | some (a', b') => Reduces env a a' ∧ Reduces env b b') ∧
  -- 6. reduceLoop
  (∀ ctx a b res rem, reduceLoop env ctx a b fuel = .ok (res, rem) →
    match res with
    | none => IsType env ctx a → IsType env ctx b → DefEq env ctx a b
    | some (a', b') => Reduces env a a' ∧ Reduces env b b') ∧
  -- 7. eqNeutral
  (∀ ctx a b ty rem, IsType env ctx a → IsType env ctx b →
    eqNeutral env ctx a b fuel = .ok (some ty, rem) →
    DefEq env ctx a b ∧ HasType env ctx a ty ∧ HasType env ctx b ty) ∧
  -- 8. inferSort
  (∀ ctx e l rem, inferSort env ctx e fuel = .ok (l, rem) → HasType env ctx e (.sort l)) ∧
  -- 9. check
  (∀ ctx e expected rem, IsType env ctx expected →
    check env ctx e expected fuel = .ok ((), rem) → HasType env ctx e expected) ∧
  -- 10. infer
  (∀ ctx e ty rem, infer env ctx e fuel = .ok (ty, rem) → HasType env ctx e ty)

-- ---- Step 1: isDefEqTy ----

private theorem step_isDefEqTy {env : Env} (M : SoundnessMeta env) {fuel' : Nat}
    (ih : ∀ f, f < fuel' + 1 → SoundAt env f)
    (ctx : Ctx) (a b : Expr) (rem : { r : Nat // r ≤ fuel' + 1 })
    (ha : IsType env ctx a) (hb : IsType env ctx b)
    (h : isDefEqTy env ctx a b (fuel' + 1) = .ok (true, rem)) :
    DefEq env ctx a b := by
  unfold isDefEqTy at h
  by_cases hsl : sameLeaf a b = true
  · rw [sameLeaf_eq hsl]; exact .refl _
  · simp only [hsl, Bool.false_eq_true, ↓reduceIte] at h
    unstepF red r1 hr1 rem1 hred h ← h
    have ihRed := (ih fuel' (by omega)).2.2.2.2.1 ctx a b red ⟨r1, hr1⟩ hred
    cases red with
    | none => exact ihRed ha hb
    | some ab =>
      rcases ab with ⟨a', b'⟩
      rcases ihRed with ⟨redA, redB⟩
      have ha' : IsType env ctx a' := M.isType_reduces ha redA
      have hb' : IsType env ctx b' := M.isType_reduces hb redB
      apply red_defEq_join redA redB
      -- Helper for fallback `eqNeutral`
      have fallback :
          (match eqNeutral env ctx a' b' r1 with
           | .error err => Except.error err
           | .ok (ne, ⟨r2, hr2⟩) => liftRes (okFuel ne.isSome r2) (by omega)) = .ok (true, rem1) →
          DefEq env ctx a' b' := by
        intro hf
        unstepF ne r2 hr2 rem2 hne hok ← hf
        cases ne with
        | none => have := okFuel_ok hok; cases this
        | some ty => exact ((ih r1 (by omega)).2.2.2.2.2.2.1 ctx a' b' ty ⟨r2, hr2⟩ ha' hb' hne).1
      cases a' with
      | sort l1 =>
        cases b' with
        | sort l2 =>
          have heq := okFuel_ok h
          have : l1 = l2 := beq_iff_eq.mp heq
          subst this; exact .refl _
        | _ => exact fallback h
      | nat =>
        cases b' with
        | nat => exact .refl _
        | _ => exact fallback h
      | unit l1 =>
        cases b' with
        | unit l2 =>
          have : l1 = l2 := beq_iff_eq.mp (okFuel_ok h)
          subst this; exact .refl _
        | _ => exact fallback h
      | empty l1 =>
        cases b' with
        | empty l2 =>
          have : l1 = l2 := beq_iff_eq.mp (okFuel_ok h)
          subst this; exact .refl _
        | _ => exact fallback h
      | sEmpty l1 =>
        cases b' with
        | sEmpty l2 =>
          have : l1 = l2 := beq_iff_eq.mp (okFuel_ok h)
          subst this; exact .refl _
        | _ => exact fallback h
      | pi d1 c1 =>
        cases b' with
        | pi d2 c2 =>
          obtain ⟨_, hta⟩ := isType_of_ne_sort ha' (fun _ hc => by cases hc)
          obtain ⟨_, htb⟩ := isType_of_ne_sort hb' (fun _ hc => by cases hc)
          obtain ⟨_, _, hd1, hc1, _⟩ := hasType_inv hta
          obtain ⟨_, _, hd2, hc2, _⟩ := hasType_inv htb
          unstepF eqD r2 hr2 rem2 hD h ← h
          cases eqD with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqD' := (ih r1 (by omega)).1 ctx d1 d2 ⟨r2, hr2⟩ hd1.isType hd2.isType hD
            have hc2' := M.ctxConvHasType (.push (.refl ctx) eqD') hc2
            have eqC' := (ih r2 (by omega)).1 (ctx.push d1) c1 c2 rem2 hc1.isType hc2'.isType h
            exact .congPi eqD' eqC'
        | _ => exact fallback h
      | sigma d1 c1 =>
        cases b' with
        | sigma d2 c2 =>
          obtain ⟨_, hta⟩ := isType_of_ne_sort ha' (fun _ hc => by cases hc)
          obtain ⟨_, htb⟩ := isType_of_ne_sort hb' (fun _ hc => by cases hc)
          obtain ⟨_, _, hd1, hc1, _⟩ := hasType_inv hta
          obtain ⟨_, _, hd2, hc2, _⟩ := hasType_inv htb
          unstepF eqD r2 hr2 rem2 hD h ← h
          cases eqD with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqD' := (ih r1 (by omega)).1 ctx d1 d2 ⟨r2, hr2⟩ hd1.isType hd2.isType hD
            have hc2' := M.ctxConvHasType (.push (.refl ctx) eqD') hc2
            have eqC' := (ih r2 (by omega)).1 (ctx.push d1) c1 c2 rem2 hc1.isType hc2'.isType h
            exact .congSigma eqD' eqC'
        | _ => exact fallback h
      | w d1 c1 =>
        cases b' with
        | w d2 c2 =>
          obtain ⟨_, hta⟩ := isType_of_ne_sort ha' (fun _ hc => by cases hc)
          obtain ⟨_, htb⟩ := isType_of_ne_sort hb' (fun _ hc => by cases hc)
          obtain ⟨_, _, hd1, hc1, _⟩ := hasType_inv hta
          obtain ⟨_, _, hd2, hc2, _⟩ := hasType_inv htb
          unstepF eqD r2 hr2 rem2 hD h ← h
          cases eqD with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqD' := (ih r1 (by omega)).1 ctx d1 d2 ⟨r2, hr2⟩ hd1.isType hd2.isType hD
            have hc2' := M.ctxConvHasType (.push (.refl ctx) eqD') hc2
            have eqC' := (ih r2 (by omega)).1 (ctx.push d1) c1 c2 rem2 hc1.isType hc2'.isType h
            exact .congW eqD' eqC'
        | _ => exact fallback h
      | sum a1 b1 =>
        cases b' with
        | sum a2 b2 =>
          obtain ⟨_, hta⟩ := isType_of_ne_sort ha' (fun _ hc => by cases hc)
          obtain ⟨_, htb⟩ := isType_of_ne_sort hb' (fun _ hc => by cases hc)
          obtain ⟨_, _, ha1, hb1, _⟩ := hasType_inv hta
          obtain ⟨_, _, ha2, hb2, _⟩ := hasType_inv htb
          unstepF eqA r2 hr2 rem2 hA h ← h
          cases eqA with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqA' := (ih r1 (by omega)).1 ctx a1 a2 ⟨r2, hr2⟩ ha1.isType ha2.isType hA
            have eqB' := (ih r2 (by omega)).1 ctx b1 b2 rem2 hb1.isType hb2.isType h
            exact .congSum eqA' eqB'
        | _ => exact fallback h
      | id t1 l1 x1 =>
        cases b' with
        | id t2 l2 x2 =>
          obtain ⟨_, hta⟩ := isType_of_ne_sort ha' (fun _ hc => by cases hc)
          obtain ⟨_, htb⟩ := isType_of_ne_sort hb' (fun _ hc => by cases hc)
          obtain ⟨_, ht1, hl1, hx1, _⟩ := hasType_inv hta
          obtain ⟨_, ht2, hl2, hx2, _⟩ := hasType_inv htb
          unstepF eqT r2 hr2 rem2 hT h ← h
          cases eqT with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqT' := (ih r1 (by omega)).1 ctx t1 t2 ⟨r2, hr2⟩ ht1.isType ht2.isType hT
            unstepF eqL r3 hr3 rem3 hL h ← h
            cases eqL with
            | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              have eqL' := (ih r2 (by omega)).2.1 ctx l1 l2 t1 ⟨r3, hr3⟩ hl1 (.conv hl2 (.symm eqT')) hL
              have eqX' := (ih r3 (by omega)).2.1 ctx x1 x2 t1 rem3 hx1 (.conv hx2 (.symm eqT')) h
              exact .congId eqT' eqL' eqX'
        | _ => exact fallback h
      | sEq t1 l1 x1 =>
        cases b' with
        | sEq t2 l2 x2 =>
          obtain ⟨_, hta⟩ := isType_of_ne_sort ha' (fun _ hc => by cases hc)
          obtain ⟨_, htb⟩ := isType_of_ne_sort hb' (fun _ hc => by cases hc)
          obtain ⟨_, ht1, hl1, hx1, _⟩ := hasType_inv hta
          obtain ⟨_, ht2, hl2, hx2, _⟩ := hasType_inv htb
          unstepF eqT r2 hr2 rem2 hT h ← h
          cases eqT with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqT' := (ih r1 (by omega)).1 ctx t1 t2 ⟨r2, hr2⟩ ht1.isType ht2.isType hT
            unstepF eqL r3 hr3 rem3 hL h ← h
            cases eqL with
            | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              have eqL' := (ih r2 (by omega)).2.1 ctx l1 l2 t1 ⟨r3, hr3⟩ hl1 (.conv hl2 (.symm eqT')) hL
              have eqX' := (ih r3 (by omega)).2.1 ctx x1 x2 t1 rem3 hx1 (.conv hx2 (.symm eqT')) h
              exact .congSEq eqT' eqL' eqX'
        | _ => exact fallback h
      | squash t1 =>
        cases b' with
        | squash t2 =>
          obtain ⟨_, hta⟩ := isType_of_ne_sort ha' (fun _ hc => by cases hc)
          obtain ⟨_, htb⟩ := isType_of_ne_sort hb' (fun _ hc => by cases hc)
          obtain ⟨_, ht1, _⟩ := hasType_inv hta
          obtain ⟨_, ht2, _⟩ := hasType_inv htb
          exact .congSquash ((ih r1 (by omega)).1 ctx t1 t2 rem1 ht1.isType ht2.isType h)
        | _ => exact fallback h
      | wf l1 s1 n1 =>
        cases b' with
        | wf l2 s2 n2 =>
          by_cases hl : l1 = l2
          · subst hl
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨_, hta⟩ := isType_of_ne_sort ha' (fun _ hc => by cases hc)
            obtain ⟨_, htb⟩ := isType_of_ne_sort hb' (fun _ hc => by cases hc)
            obtain ⟨_, hs1, hn1, _⟩ := hasType_inv hta
            obtain ⟨_, hs2, hn2, _⟩ := hasType_inv htb
            unstepF eqS r2 hr2 rem2 hS h ← h
            cases eqS with
            | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              have eqS' := (ih r1 (by omega)).1 ctx s1 s2 ⟨r2, hr2⟩ hs1.isType hs2.isType hS
              have hn2' := M.ctxConvHasType (.push (.refl ctx) eqS') hn2
              have eqN' := (ih r2 (by omega)).2.1 (ctx.push s1) n1 n2 .nat rem2 hn1 hn2' h
              exact .congWf eqS' eqN'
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
    DefEq env ctx a b := by
  unfold isDefEq at h
  by_cases hsl : sameLeaf a b = true
  · rw [sameLeaf_eq hsl]; exact .refl _
  · simp only [hsl, Bool.false_eq_true, ↓reduceIte] at h
    unstepF tyW r1 hr1 rem1 htyW h ← h
    have redTy := whnf_sound env true fuel' ty tyW ⟨r1, hr1⟩ htyW
    have haW : HasType env ctx a tyW := .conv ha (reduces_to_defEq redTy)
    have hbW : HasType env ctx b tyW := .conv hb (reduces_to_defEq redTy)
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
        DefEq env ctx a b := by
      intro hp
      unstepF red r2 hr2 rem2 hred hp ← hp
      have ihRed := (ih r1 (by omega)).2.2.2.2.1 ctx a b red ⟨r2, hr2⟩ hred
      cases red with
      | none => exact ihRed ha.isType hb.isType
      | some ab =>
        rcases ab with ⟨a', b'⟩
        rcases ihRed with ⟨redA, redB⟩
        have ha' : HasType env ctx a' tyW := M.subjectReduction haW redA
        have hb' : HasType env ctx b' tyW := M.subjectReduction hbW redB
        apply red_defEq_join redA redB
        have neutralFallback :
            (match eqNeutral env ctx a' b' r2 with
             | .error err => Except.error err
             | .ok (ne, ⟨r3, hr3⟩) => liftRes (okFuel ne.isSome r3) (by omega)) = .ok (true, rem2) →
            DefEq env ctx a' b' := by
          intro hf
          unstepF ne r3 hr3 rem3 hne hok ← hf
          cases ne with
          | none => cases okFuel_ok hok
          | some t => exact ((ih r2 (by omega)).2.2.2.2.2.2.1 ctx a' b' t ⟨r3, hr3⟩ ha'.isType hb'.isType hne).1
        cases tyW with
        | nat =>
          dsimp only at hp
          have natLitSuccCase : ∀ (n : UInt64) (y : Expr),
              HasType env ctx (.succ y) .nat →
              (if n > 0 then isDefEq env ctx (if n == 1 then .zero else .natLit (n - 1)) y .nat r2
               else okFuel false r2) = .ok (true, rem2) →
              DefEq env ctx (.natLit n) (.succ y) := by
            intro n y hy hns
            by_cases hgt : n > 0
            · simp only [hgt, ↓reduceIte] at hns
              have hn0 : n ≠ 0 := by
                intro h0; subst h0; exact absurd hgt (by decide)
              have hpredTy : HasType env ctx (if n == 1 then .zero else .natLit (n - 1)) .nat := by
                split
                · exact .zero
                · exact .natLit
              obtain ⟨hy', _⟩ := hasType_inv hy
              have hpy := (ih r2 (by omega)).2.1 ctx _ y .nat rem2 hpredTy hy' hns
              exact .trans (.natLitSucc hn0) (.congSucc hpy)
            · simp only [hgt, ↓reduceIte] at hns
              cases okFuel_ok hns
          split at hp
          · exact .refl _
          · exact .symm .natLitZero
          · exact .natLitZero
          · have hxy : _ = _ := beq_iff_eq.mp (okFuel_ok hp)
            subst hxy; exact .refl _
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
              obtain ⟨_, _, _, _, hx, hda⟩ := hasType_inv ha'
              obtain ⟨_, _, _, _, hy, hdb⟩ := hasType_inv hb'
              have ⟨eqL1, _⟩ := M.sumInj hda
              have ⟨eqL2, _⟩ := M.sumInj hdb
              have hxy := (ih r2 (by omega)).2.1 ctx x y lTy rem2 (.conv hx eqL1) (.conv hy eqL2) hp
              exact .congInl hxy ha' hb'
            | _ => exact neutralFallback hp
          | inr a1 b1 x =>
            cases b' with
            | inr a2 b2 y =>
              obtain ⟨_, _, _, _, hx, hda⟩ := hasType_inv ha'
              obtain ⟨_, _, _, _, hy, hdb⟩ := hasType_inv hb'
              have ⟨_, eqR1⟩ := M.sumInj hda
              have ⟨_, eqR2⟩ := M.sumInj hdb
              have hxy := (ih r2 (by omega)).2.1 ctx x y rTy rem2 (.conv hx eqR1) (.conv hy eqR2) hp
              exact .congInr hxy ha' hb'
            | _ => exact neutralFallback hp
          | _ => exact neutralFallback hp
        | id elemTy lhs rhs =>
          cases a' with
          | refl t1 x =>
            cases b' with
            | refl t2 y =>
              obtain ⟨_, _, hx, hda⟩ := hasType_inv ha'
              obtain ⟨_, _, hy, hdb⟩ := hasType_inv hb'
              have ⟨eqT1, _, _⟩ := M.idInj hda
              have ⟨eqT2, _, _⟩ := M.idInj hdb
              have hxy := (ih r2 (by omega)).2.1 ctx x y elemTy rem2 (.conv hx eqT1) (.conv hy eqT2) hp
              exact .congRefl hxy ha' hb'
            | _ => exact neutralFallback hp
          | _ => exact neutralFallback hp
        | w shape pos =>
          cases a' with
          | sup s1 p1 a1 f1 =>
            cases b' with
            | sup s2 p2 a2 f2 =>
              obtain ⟨_, _, _, _, ha1, hf1, hda⟩ := hasType_inv ha'
              obtain ⟨_, _, _, _, ha2, hf2, hdb⟩ := hasType_inv hb'
              have ⟨eqS1, eqP1⟩ := M.wInj hda
              have ⟨eqS2, eqP2⟩ := M.wInj hdb
              unstepF eqA r3 hr3 rem3 hA hp ← hp
              cases eqA with
              | false => simp only [Bool.not_false, ↓reduceIte] at hp; cases okFuel_ok hp
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
                have eqA' := (ih r2 (by omega)).2.1 ctx a1 a2 shape ⟨r3, hr3⟩
                  (.conv ha1 eqS1) (.conv ha2 eqS2) hA
                have hf1Ty : DefEq env ctx (.pi (subst p1 a1) (lift (.w s1 p1) 1 0))
                    (.pi (subst pos a1) (lift (.w shape pos) 1 0)) :=
                  .congPi (M.substCong eqP1 (.refl a1) ha1) (M.liftCong (M.ext1 ctx _) hda)
                have hf2Ty : DefEq env ctx (.pi (subst p2 a2) (lift (.w s2 p2) 1 0))
                    (.pi (subst pos a1) (lift (.w shape pos) 1 0)) :=
                  .congPi (M.substCong eqP2 (.symm eqA') ha2) (M.liftCong (M.ext1 ctx _) hdb)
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
              obtain ⟨_, _, _, ha1, hcs1, hda⟩ := hasType_inv ha'
              obtain ⟨_, _, _, ha2, hcs2, hdb⟩ := hasType_inv hb'
              have ⟨hl1, eqS1, eqN1⟩ := M.wfInj hda
              have ⟨hl2, eqS2, eqN2⟩ := M.wfInj hdb
              subst l1; subst l2
              unstepF eqA r3 hr3 rem3 hA hp ← hp
              cases eqA with
              | false => simp only [Bool.not_false, ↓reduceIte] at hp; cases okFuel_ok hp
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
                have eqA' := (ih r2 (by omega)).2.1 ctx a1 a2 shape ⟨r3, hr3⟩
                  (.conv ha1 eqS1) (.conv ha2 eqS2) hA
                have hcs1Ty : DefEq env ctx (mkVec l (.wf l s1 n1) (subst n1 a1))
                    (mkVec l (.wf l shape arity) (subst arity a1)) :=
                  M.defEq_mkVec hda (M.substCong eqN1 (.refl a1) ha1)
                have hcs2Ty : DefEq env ctx (mkVec l (.wf l s2 n2) (subst n2 a2))
                    (mkVec l (.wf l shape arity) (subst arity a1)) :=
                  M.defEq_mkVec hdb (M.substCong eqN2 (.symm eqA') ha2)
                have eqCs' := (ih r3 (by omega)).2.1 ctx cs1 cs2
                  (mkVec l (.wf l shape arity) (subst arity a1)) rem3
                  (.conv hcs1 hcs1Ty) (.conv hcs2 hcs2Ty) hp
                exact .congSupf eqA' eqCs' ha' hb'
            | _ => exact neutralFallback hp
          | _ => exact neutralFallback hp
        | _ => exact neutralFallback hp
    cases tyW with
    | unit l => exact .unitEta haW hbW
    | sEq t x y => exact .sEqIrr haW hbW
    | sEmpty l => exact .sEmptyIrr haW hbW
    | squash t => exact .squashIrr haW hbW
    | sort l => exact (ih r1 (by omega)).1 ctx a b rem1 ha.isType hb.isType h
    | pi dom cod =>
      unstepF m r2 hr2 rem2 hm h ← h
      have ihM := (ih r1 (by omega)).2.2.1 ctx a b m ⟨r2, hr2⟩ hm
      cases m with
      | none => exact ihM ha.isType hb.isType
      | some ab =>
        rcases ab with ⟨a0, b0⟩
        rcases ihM with ⟨redA, redB⟩
        have ha0 : HasType env ctx a0 (.pi dom cod) := M.subjectReduction haW redA
        have hb0 : HasType env ctx b0 (.pi dom cod) := M.subjectReduction hbW redB
        obtain ⟨_, hpiT⟩ := isType_of_ne_sort (M.validity ha0) (fun _ hc => by cases hc)
        obtain ⟨_, _, _, hcod, _⟩ := hasType_inv hpiT
        have hAppType : ∀ f, HasType env ctx f (.pi dom cod) →
            HasType env (ctx.push dom) (.app (lift f 1 0) (.var 0)) cod := by
          intro f hf
          have hfw : HasType env (ctx.push dom) (lift f 1 0)
              (.pi (lift dom 1 0) (lift cod 1 1)) := by
            simpa [lift] using M.weaken (M.ext1 ctx dom) hf
          have happ := HasType.app hfw (hasType_var0 ctx dom)
          rwa [M.etaCancel hcod] at happ
        have hBranch : ∀ f, HasType env ctx f (.pi dom cod) →
            let body := match f with | .lam _ bd => bd | _ => .app (lift f 1 0) (.var 0)
            HasType env (ctx.push dom) body cod ∧
            DefEq env (ctx.push dom) (.app (lift f 1 0) (.var 0)) body := by
          intro f hf
          have happ := hAppType f hf
          cases f with
          | lam d bd =>
            dsimp only
            have hstep : Step env (.app (lift (.lam d bd) 1 0) (.var 0))
                (subst (lift bd 1 1) (.var 0)) := by
              simpa [lift] using Step.betaApp (env := env) (dom := lift d 1 0) (body := lift bd 1 1) (arg := .var 0)
            have hred : Reduces env (.app (lift (.lam d bd) 1 0) (.var 0))
                (subst (lift bd 1 1) (.var 0)) := .single hstep
            have hbdT : HasType env (ctx.push dom) (subst (lift bd 1 1) (.var 0)) cod :=
              M.subjectReduction happ hred
            -- Also invert `lam`? No!Wait: we need `subst (lift bd 1 1) (.var 0) = bd`!
            -- Note `hbdT` is already `subst (lift bd 1 1) (.var 0)`, and by `inv_lam`?
            -- Let's check: `lam` has `HasType (ctx.push d) bd c`, so `M.etaCancel` gives `subst (lift bd 1 1) (.var 0) = bd`!
            have hcancel : subst (lift bd 1 1) (.var 0) = bd := by
              -- Use `inv_lam`!
              have hinv : ∃ l1 c, HasType env ctx d (.sort l1) ∧ HasType env (ctx.push d) bd c := by
                have aux : ∀ {e T}, HasType env ctx e T → ∀ {d' bd'}, e = .lam d' bd' →
                    ∃ l1 c, HasType env ctx d' (.sort l1) ∧ HasType env (ctx.push d') bd' c := by
                  intro e T ht
                  exact
                    (let rec go {e T} (h : HasType env ctx e T) :
                        ∀ {d' bd'}, e = .lam d' bd' →
                          ∃ l1 c, HasType env ctx d' (.sort l1) ∧ HasType env (ctx.push d') bd' c :=
                      match h with
                      | .lam h1 h2 => fun he => by cases he; exact ⟨_, _, h1, h2⟩
                      | .conv h' _ => fun he => go h' he
                      | .var _ | .const _ | .sort _ | .pi _ _ | .app _ _ | .sigma _ _
                      | .pair _ _ _ _ | .fst _ | .snd _ | .unit | .triv | .empty
                      | .elimEmpty _ _ | .sum _ _ | .inl _ _ _ | .inr _ _ _
                      | .case _ _ _ _ | .nat | .zero | .natLit | .succ _
                      | .elimNat _ _ _ _ | .id _ _ _ | .refl _ _ | .j _ _ _
                      | .sEq _ _ _ | .sRefl _ _ | .sEmpty | .elimSEmpty _ _
                      | .squash _ | .mkSquash _ _ | .elimSquash _ _ _ | .unsquashEmpty _
                      | .w _ _ | .sup _ _ _ _ | .elimW _ _ _ | .wf _ _ _
                      | .supf _ _ _ _ _ | .elimWf _ _ _ => fun he => by cases he
                    go ht)
                exact aux hf rfl
              obtain ⟨_, _, _, hbd⟩ := hinv
              exact M.etaCancel hbd
            rw [hcancel] at hbdT hred
            exact ⟨hbdT, reduces_to_defEq hred⟩
          | var _ | const _ | sort _ | pi _ _ | app _ _ | sigma _ _ | pair _ _ _ _
          | fst _ | snd _ | unit _ | triv _ | empty _ | elimEmpty _ _ | sum _ _
          | inl _ _ _ | inr _ _ _ | case _ _ _ _ | nat | zero | natLit _ | succ _
          | elimNat _ _ _ _ | id _ _ _ | refl _ _ | j _ _ _ | sEq _ _ _ | sRefl _ _
          | sEmpty _ | elimSEmpty _ _ | squash _ | mkSquash _ _ | elimSquash _ _ _
          | unsquashEmpty _ | w _ _ | sup _ _ _ _ | elimW _ _ _ | wf _ _ _
          | supf _ _ _ _ _ | elimWf _ _ _ =>
            exact ⟨happ, .refl _⟩
        have ⟨hlhsT, hlhsEq⟩ := hBranch a0 ha0
        have ⟨hrhsT, hrhsEq⟩ := hBranch b0 hb0
        have heqBody := (ih r2 (by omega)).2.1 (ctx.push dom) _ _ cod rem2 hlhsT hrhsT h
        have heqApp : DefEq env (ctx.push dom) (.app (lift a0 1 0) (.var 0))
            (.app (lift b0 1 0) (.var 0)) :=
          .trans hlhsEq (.trans heqBody (.symm hrhsEq))
        exact red_defEq_join redA redB (.piEta ha0 hb0 heqApp)
    | sigma fstTy sndTy =>
      unstepF m r2 hr2 rem2 hm h ← h
      have ihM := (ih r1 (by omega)).2.2.1 ctx a b m ⟨r2, hr2⟩ hm
      cases m with
      | none => exact ihM ha.isType hb.isType
      | some ab =>
        rcases ab with ⟨a0, b0⟩
        rcases ihM with ⟨redA, redB⟩
        have ha0 : HasType env ctx a0 (.sigma fstTy sndTy) := M.subjectReduction haW redA
        have hb0 : HasType env ctx b0 (.sigma fstTy sndTy) := M.subjectReduction hbW redB
        have hFstBranch : ∀ p, HasType env ctx p (.sigma fstTy sndTy) →
            let fp := match p with | .pair _ _ x _ => x | _ => .fst p
            HasType env ctx fp fstTy ∧ DefEq env ctx (.fst p) fp := by
          intro p hp
          cases p with
          | pair aT bT x y =>
            dsimp only
            have hred : Reduces env (.fst (.pair aT bT x y)) x := .single .betaFst
            exact ⟨M.subjectReduction (.fst hp) hred, reduces_to_defEq hred⟩
          | var _ | const _ | sort _ | pi _ _ | lam _ _ | app _ _ | sigma _ _
          | fst _ | snd _ | unit _ | triv _ | empty _ | elimEmpty _ _ | sum _ _
          | inl _ _ _ | inr _ _ _ | case _ _ _ _ | nat | zero | natLit _ | succ _
          | elimNat _ _ _ _ | id _ _ _ | refl _ _ | j _ _ _ | sEq _ _ _ | sRefl _ _
          | sEmpty _ | elimSEmpty _ _ | squash _ | mkSquash _ _ | elimSquash _ _ _
          | unsquashEmpty _ | w _ _ | sup _ _ _ _ | elimW _ _ _ | wf _ _ _
          | supf _ _ _ _ _ | elimWf _ _ _ =>
            exact ⟨.fst hp, .refl _⟩
        have hSndBranch : ∀ p, HasType env ctx p (.sigma fstTy sndTy) →
            let fp := match p with | .pair _ _ x _ => x | _ => .fst p
            let sp := match p with | .pair _ _ _ y => y | _ => .snd p
            HasType env ctx sp (subst sndTy fp) ∧ DefEq env ctx (.snd p) sp := by
          intro p hp
          cases p with
          | pair aT bT x y =>
            dsimp only
            have hred : Reduces env (.snd (.pair aT bT x y)) y := .single .betaSnd
            have hy1 : HasType env ctx y (subst sndTy (.fst (.pair aT bT x y))) :=
              M.subjectReduction (.snd hp) hred
            have hconv : DefEq env ctx (subst sndTy (.fst (.pair aT bT x y))) (subst sndTy x) :=
              M.substValCong (reduces_to_defEq (.single .betaFst))
            exact ⟨.conv hy1 hconv, reduces_to_defEq hred⟩
          | var _ | const _ | sort _ | pi _ _ | lam _ _ | app _ _ | sigma _ _
          | fst _ | snd _ | unit _ | triv _ | empty _ | elimEmpty _ _ | sum _ _
          | inl _ _ _ | inr _ _ _ | case _ _ _ _ | nat | zero | natLit _ | succ _
          | elimNat _ _ _ _ | id _ _ _ | refl _ _ | j _ _ _ | sEq _ _ _ | sRefl _ _
          | sEmpty _ | elimSEmpty _ _ | squash _ | mkSquash _ _ | elimSquash _ _ _
          | unsquashEmpty _ | w _ _ | sup _ _ _ _ | elimW _ _ _ | wf _ _ _
          | supf _ _ _ _ _ | elimWf _ _ _ =>
            exact ⟨.snd hp, .refl _⟩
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
            .conv hsbT (M.substValCong (.symm eqF'))
          have eqS' := (ih r3 (by omega)).2.1 ctx _ _ _ rem3 hsaT hsbT' h
          have hFstEq : DefEq env ctx (.fst a0) (.fst b0) := .trans hfaEq (.trans eqF' (.symm hfbEq))
          have hSndEq : DefEq env ctx (.snd a0) (.snd b0) := .trans hsaEq (.trans eqS' (.symm hsbEq))
          exact red_defEq_join redA redB (.sigmaEta ha0 hb0 hFstEq hSndEq)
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
    | none => IsType env ctx a → IsType env ctx b → DefEq env ctx a b
    | some (a', b') => Reduces env a a' ∧ Reduces env b b' := by
  intro h
  unfold tryMeetBeforeEta at h
  unstepF a0 r1 hr1 rem1 ha0 h ← h
  unstepF b0 r2 hr2 rem2 hb0 h ← h
  have redA := whnf_sound env false fuel' a a0 ⟨r1, hr1⟩ ha0
  have redB := whnf_sound env false r1 b b0 ⟨r2, hr2⟩ hb0
  have ihLoop := (ih r2 (by omega)).2.2.2.1 ctx a0 b0 res rem2 h
  cases res with
  | none =>
    intro ha hb
    exact red_defEq_join redA redB (ihLoop (M.isType_reduces ha redA) (M.isType_reduces hb redB))
  | some ab =>
    exact ⟨redA.trans ihLoop.1, redB.trans ihLoop.2⟩

private theorem step_tryMeetLoop {env : Env} (M : SoundnessMeta env) {fuel' : Nat}
    (ih : ∀ f, f < fuel' + 1 → SoundAt env f)
    (ctx : Ctx) (a b : Expr) (res : Option (Expr × Expr)) (rem : { r : Nat // r ≤ fuel' + 1 }) :
    tryMeetLoop env ctx a b (fuel' + 1) = .ok (res, rem) →
    match res with
    | none => IsType env ctx a → IsType env ctx b → DefEq env ctx a b
    | some (a', b') => Reduces env a a' ∧ Reduces env b b' := by
  intro h
  unfold tryMeetLoop at h
  by_cases hsl : sameLeaf a b = true
  · simp only [hsl, ↓reduceIte] at h
    have hres := okFuel_ok h; subst hres
    intro _ _; rw [sameLeaf_eq hsl]; exact .refl _
  · simp only [hsl, Bool.false_eq_true, ↓reduceIte] at h
    cases hda : deltaHead env a with
    | none =>
      simp only [hda] at h
      have hres := okFuel_ok h; subst hres
      exact ⟨.refl _, .refl _⟩
    | some ca =>
      cases hdb : deltaHead env b with
      | none =>
        simp only [hda, hdb] at h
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
            intro ha hb
            exact ((ih fuel' (by omega)).2.2.2.2.2.2.1 ctx a b ty ⟨r1, hr1⟩ ha hb hne).1
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
            have hres := okFuel_ok h; subst hres
            exact ⟨.refl _, .refl _⟩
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
              have ihRec := (ih r1 (by omega)).2.2.2.1 ctx a1 b res rem1 h
              cases res with
              | none =>
                intro ha hb
                exact .trans (reduces_to_defEq redA) (ihRec (M.isType_reduces ha redA) hb)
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
              have ihRec := (ih r1 (by omega)).2.2.2.1 ctx a b1 res rem1 h
              cases res with
              | none =>
                intro ha hb
                exact .trans (ihRec ha (M.isType_reduces hb redB)) (.symm (reduces_to_defEq redB))
              | some ab => exact ⟨ihRec.1, redB.trans ihRec.2⟩

-- ---- Step 5 & 6: reduceForEq, reduceLoop ----

private theorem step_reduceForEq {env : Env} (M : SoundnessMeta env) {fuel' : Nat}
    (ih : ∀ f, f < fuel' + 1 → SoundAt env f)
    (ctx : Ctx) (a b : Expr) (res : Option (Expr × Expr)) (rem : { r : Nat // r ≤ fuel' + 1 }) :
    reduceForEq env ctx a b (fuel' + 1) = .ok (res, rem) →
    match res with
    | none => IsType env ctx a → IsType env ctx b → DefEq env ctx a b
    | some (a', b') => Reduces env a a' ∧ Reduces env b b' := by
  intro h
  unfold reduceForEq at h
  unstepF a0 r1 hr1 rem1 ha0 h ← h
  unstepF b0 r2 hr2 rem2 hb0 h ← h
  have redA := whnf_sound env false fuel' a a0 ⟨r1, hr1⟩ ha0
  have redB := whnf_sound env false r1 b b0 ⟨r2, hr2⟩ hb0
  have ihLoop := (ih r2 (by omega)).2.2.2.2.2.1 ctx a0 b0 res rem2 h
  cases res with
  | none =>
    intro ha hb
    exact red_defEq_join redA redB (ihLoop (M.isType_reduces ha redA) (M.isType_reduces hb redB))
  | some ab =>
    exact ⟨redA.trans ihLoop.1, redB.trans ihLoop.2⟩

private theorem step_reduceLoop {env : Env} (M : SoundnessMeta env) {fuel' : Nat}
    (ih : ∀ f, f < fuel' + 1 → SoundAt env f)
    (ctx : Ctx) (a b : Expr) (res : Option (Expr × Expr)) (rem : { r : Nat // r ≤ fuel' + 1 }) :
    reduceLoop env ctx a b (fuel' + 1) = .ok (res, rem) →
    match res with
    | none => IsType env ctx a → IsType env ctx b → DefEq env ctx a b
    | some (a', b') => Reduces env a a' ∧ Reduces env b b' := by
  intro h
  unfold reduceLoop at h
  by_cases hsl : sameLeaf a b = true
  · simp only [hsl, ↓reduceIte] at h
    have hres := okFuel_ok h; subst hres
    intro _ _; rw [sameLeaf_eq hsl]; exact .refl _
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
        unstepF b1 r1 hr1 rem1 hb1 h ← h
        have hres := okFuel_ok h; subst hres
        exact ⟨.refl _, whnf_sound env true fuel' b b1 ⟨r1, hr1⟩ hb1⟩
    | some ca =>
      cases hdb : deltaHead env b with
      | none =>
        simp only [hda, hdb] at h
        unstepF a1 r1 hr1 rem1 ha1 h ← h
        have hres := okFuel_ok h; subst hres
        exact ⟨whnf_sound env true fuel' a a1 ⟨r1, hr1⟩ ha1, .refl _⟩
      | some cb =>
        simp only [hda, hdb] at h
        by_cases hcab : ca == cb
        · simp only [hcab, ↓reduceIte] at h
          unstepF ne r1 hr1 rem1 hne h ← h
          cases ne with
          | some ty =>
            simp only [Option.isSome_some, ↓reduceIte] at h
            have hres := okFuel_ok h; subst hres
            intro ha hb
            exact ((ih fuel' (by omega)).2.2.2.2.2.2.1 ctx a b ty ⟨r1, hr1⟩ ha hb hne).1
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
                | none =>
                  intro ha hb
                  exact red_defEq_join redA redB (ihRec (M.isType_reduces ha redA) (M.isType_reduces hb redB))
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
              | none =>
                intro ha hb
                exact .trans (reduces_to_defEq redA) (ihRec (M.isType_reduces ha redA) hb)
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
              | none =>
                intro ha hb
                exact .trans (ihRec ha (M.isType_reduces hb redB)) (.symm (reduces_to_defEq redB))
              | some ab => exact ⟨ihRec.1, redB.trans ihRec.2⟩

-- ---- Step 7: eqNeutral ----

private theorem step_eqNeutral {env : Env} (M : SoundnessMeta env) {fuel' : Nat}
    (ih : ∀ f, f < fuel' + 1 → SoundAt env f)
    (ctx : Ctx) (a b ty : Expr) (rem : { r : Nat // r ≤ fuel' + 1 })
    (ha : IsType env ctx a) (hb : IsType env ctx b)
    (h : eqNeutral env ctx a b (fuel' + 1) = .ok (some ty, rem)) :
    DefEq env ctx a b ∧ HasType env ctx a ty ∧ HasType env ctx b ty := by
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
        exact ⟨.refl _, .var hl, .var hl⟩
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
          exact ⟨.refl _, .const hget, .const hget⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        cases okFuel_ok h
    | _ => cases okFuel_ok h
  | app f1 a1 =>
    cases b with
    | app f2 a2 =>
      obtain ⟨_, hta⟩ := isType_of_ne_sort ha (fun _ hc => by cases hc)
      obtain ⟨_, htb⟩ := isType_of_ne_sort hb (fun _ hc => by cases hc)
      obtain ⟨d1, c1, hf1, ha1, _⟩ := hasType_inv hta
      obtain ⟨d2, c2, hf2, ha2, _⟩ := hasType_inv htb
      unstepF fTyOpt r1 hr1 rem1 hfn h ← h
      cases fTyOpt with
      | none => cases okFuel_ok h
      | some fTy =>
        obtain ⟨eqF, hf1T, hf2T⟩ :=
          (ih fuel' (by omega)).2.2.2.2.2.2.1 ctx f1 f2 fTy ⟨r1, hr1⟩ hf1.isType hf2.isType hfn
        unstepF fTyW r2 hr2 rem2 hfW h ← h
        have redF := whnf_sound env true r1 fTy fTyW ⟨r2, hr2⟩ hfW
        cases fTyW with
        | pi dom cod =>
          have hf1P : HasType env ctx f1 (.pi dom cod) := .conv hf1T (reduces_to_defEq redF)
          have hf2P : HasType env ctx f2 (.pi dom cod) := .conv hf2T (reduces_to_defEq redF)
          have ⟨eqD1, _⟩ := M.piInj (M.typeUniqueness hf1 hf1P)
          have ⟨eqD2, _⟩ := M.piInj (M.typeUniqueness hf2 hf2P)
          unstepF eqA r3 hr3 rem3 hA h ← h
          cases eqA with
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [↓reduceIte] at h
            have hty := okFuel_ok h; cases hty
            have eqA' := (ih r2 (by omega)).2.1 ctx a1 a2 dom ⟨r3, hr3⟩ (.conv ha1 eqD1) (.conv ha2 eqD2) hA
            have ht1 : HasType env ctx (.app f1 a1) (subst cod a1) := .app hf1P (.conv ha1 eqD1)
            have ht2 : HasType env ctx (.app f2 a2) (subst cod a1) :=
              .conv (.app hf2P (.conv ha2 eqD2)) (M.substValCong (.symm eqA'))
            exact ⟨.congApp eqF eqA', ht1, ht2⟩
        | _ => cases okFuel_ok h
    | _ => cases okFuel_ok h
  | fst p1 =>
    cases b with
    | fst p2 =>
      obtain ⟨_, hta⟩ := isType_of_ne_sort ha (fun _ hc => by cases hc)
      obtain ⟨_, htb⟩ := isType_of_ne_sort hb (fun _ hc => by cases hc)
      obtain ⟨_, _, hp1, _⟩ := hasType_inv hta
      obtain ⟨_, _, hp2, _⟩ := hasType_inv htb
      unstepF pTyOpt r1 hr1 rem1 hpn h ← h
      cases pTyOpt with
      | none => cases okFuel_ok h
      | some pTy =>
        obtain ⟨eqP, hp1T, hp2T⟩ :=
          (ih fuel' (by omega)).2.2.2.2.2.2.1 ctx p1 p2 pTy ⟨r1, hr1⟩ hp1.isType hp2.isType hpn
        unstepF pTyW r2 hr2 rem2 hpW h ← h
        have redP := whnf_sound env true r1 pTy pTyW ⟨r2, hr2⟩ hpW
        cases pTyW with
        | sigma fstTy sndTy =>
          have hty := okFuel_ok h; cases hty
          have hp1S : HasType env ctx p1 (.sigma ty sndTy) := .conv hp1T (reduces_to_defEq redP)
          have hp2S : HasType env ctx p2 (.sigma ty sndTy) := .conv hp2T (reduces_to_defEq redP)
          exact ⟨.congFst eqP, .fst hp1S, .fst hp2S⟩
        | _ => cases okFuel_ok h
    | _ => cases okFuel_ok h
  | snd p1 =>
    cases b with
    | snd p2 =>
      obtain ⟨_, hta⟩ := isType_of_ne_sort ha (fun _ hc => by cases hc)
      obtain ⟨_, htb⟩ := isType_of_ne_sort hb (fun _ hc => by cases hc)
      obtain ⟨_, _, hp1, _⟩ := hasType_inv hta
      obtain ⟨_, _, hp2, _⟩ := hasType_inv htb
      unstepF pTyOpt r1 hr1 rem1 hpn h ← h
      cases pTyOpt with
      | none => cases okFuel_ok h
      | some pTy =>
        obtain ⟨eqP, hp1T, hp2T⟩ :=
          (ih fuel' (by omega)).2.2.2.2.2.2.1 ctx p1 p2 pTy ⟨r1, hr1⟩ hp1.isType hp2.isType hpn
        unstepF pTyW r2 hr2 rem2 hpW h ← h
        have redP := whnf_sound env true r1 pTy pTyW ⟨r2, hr2⟩ hpW
        cases pTyW with
        | sigma fstTy sndTy =>
          have hty := okFuel_ok h; cases hty
          have hp1S : HasType env ctx p1 (.sigma fstTy sndTy) := .conv hp1T (reduces_to_defEq redP)
          have hp2S : HasType env ctx p2 (.sigma fstTy sndTy) := .conv hp2T (reduces_to_defEq redP)
          have ht2 : HasType env ctx (.snd p2) (subst sndTy (.fst p1)) :=
            .conv (.snd hp2S) (M.substValCong (.symm (.congFst eqP)))
          exact ⟨.congSnd eqP, .snd hp1S, ht2⟩
        | _ => cases okFuel_ok h
    | _ => cases okFuel_ok h
  | elimEmpty m1 s1 =>
    cases b with
    | elimEmpty m2 s2 =>
      obtain ⟨_, hta⟩ := isType_of_ne_sort ha (fun _ hc => by cases hc)
      obtain ⟨_, htb⟩ := isType_of_ne_sort hb (fun _ hc => by cases hc)
      obtain ⟨l1, _, hs1, hm1, _⟩ := hasType_inv hta
      obtain ⟨l2, _, hs2, hm2, _⟩ := hasType_inv htb
      unstepF sTyOpt r1 hr1 rem1 hsn h ← h
      cases sTyOpt with
      | none => cases okFuel_ok h
      | some sTy =>
        obtain ⟨eqS, hs1T, hs2T⟩ :=
          (ih fuel' (by omega)).2.2.2.2.2.2.1 ctx s1 s2 sTy ⟨r1, hr1⟩ hs1.isType hs2.isType hsn
        unstepF sTyW r2 hr2 rem2 hsW h ← h
        have redS := whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ hsW
        cases sTyW with
        | empty l =>
          have hs1E : HasType env ctx s1 (.empty l) := .conv hs1T (reduces_to_defEq redS)
          have hs2E : HasType env ctx s2 (.empty l) := .conv hs2T (reduces_to_defEq redS)
          have hl1 := M.emptyInj (M.typeUniqueness hs1 hs1E); subst l1
          have hl2 := M.emptyInj (M.typeUniqueness hs2 hs2E); subst l2
          unstepF eqM r3 hr3 rem3 hM h ← h
          cases eqM with
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [↓reduceIte] at h
            have hty := okFuel_ok h; cases hty
            have eqM' := (ih r2 (by omega)).1 (ctx.push (.empty l)) m1 m2 ⟨r3, hr3⟩ hm1.isType hm2.isType hM
            have ht2 : HasType env ctx (.elimEmpty m2 s2) (subst m1 s1) :=
              .conv (.elimEmpty hs2E hm2) (M.substCong (.symm eqM') (.symm eqS) hs2E)
            exact ⟨.congElimEmpty eqS eqM', .elimEmpty hs1E hm1, ht2⟩
        | _ => cases okFuel_ok h
    | _ => cases okFuel_ok h
  | elimSEmpty m1 s1 =>
    cases b with
    | elimSEmpty m2 s2 =>
      obtain ⟨_, hta⟩ := isType_of_ne_sort ha (fun _ hc => by cases hc)
      obtain ⟨_, htb⟩ := isType_of_ne_sort hb (fun _ hc => by cases hc)
      obtain ⟨ls1, _, hs1, hm1, _⟩ := hasType_inv hta
      obtain ⟨ls2, _, hs2, hm2, _⟩ := hasType_inv htb
      unstepF t1 r1 hr1 rem1 ht1 h ← h
      unstepF t1W r2 hr2 rem2 ht1W h ← h
      unstepF t2 r3 hr3 rem3 ht2 h ← h
      unstepF t2W r4 hr4 rem4 ht2W h ← h
      have hs1T : HasType env ctx s1 t1W :=
        .conv ((ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx s1 t1 ⟨r1, hr1⟩ ht1)
          (reduces_to_defEq (whnf_sound env true r1 t1 t1W ⟨r2, hr2⟩ ht1W))
      have hs2T : HasType env ctx s2 t2W :=
        .conv ((ih r2 (by omega)).2.2.2.2.2.2.2.2.2 ctx s2 t2 ⟨r3, hr3⟩ ht2)
          (reduces_to_defEq (whnf_sound env true r3 t2 t2W ⟨r4, hr4⟩ ht2W))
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
              have eqM' := (ih r4 (by omega)).1 (ctx.push (.sEmpty l1)) m1 m2 ⟨r5, hr5⟩ hm1.isType hm2.isType hM
              have eqS : DefEq env ctx s1 s2 := .sEmptyIrr hs1T hs2T
              have ht2' : HasType env ctx (.elimSEmpty m2 s2) (subst m1 s1) :=
                .conv (.elimSEmpty hs2T hm2) (M.substCong (.symm eqM') (.symm eqS) hs2T)
              exact ⟨.congElimSEmpty hs1T hs2T eqM', .elimSEmpty hs1T hm1, ht2'⟩
          · have hne : (l1 != l2) = true := bne_iff_ne.mpr hl
            simp only [hne, ↓reduceIte] at h; cases okFuel_ok h
        | _ => cases okFuel_ok h
      | _ => cases okFuel_ok h
    | _ => cases okFuel_ok h
  | elimSquash m1 c1 s1 =>
    cases b with
    | elimSquash m2 c2 s2 =>
      obtain ⟨_, hta⟩ := isType_of_ne_sort ha (fun _ hc => by cases hc)
      obtain ⟨_, htb⟩ := isType_of_ne_sort hb (fun _ hc => by cases hc)
      obtain ⟨src1, _, hs1, hm1, hc1, _⟩ := hasType_inv hta
      obtain ⟨src2, _, hs2, hm2, hc2, _⟩ := hasType_inv htb
      unstepF t1 r1 hr1 rem1 ht1 h ← h
      unstepF t1W r2 hr2 rem2 ht1W h ← h
      unstepF t2 r3 hr3 rem3 ht2 h ← h
      unstepF t2W r4 hr4 rem4 ht2W h ← h
      have hs1T : HasType env ctx s1 t1W :=
        .conv ((ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx s1 t1 ⟨r1, hr1⟩ ht1)
          (reduces_to_defEq (whnf_sound env true r1 t1 t1W ⟨r2, hr2⟩ ht1W))
      have hs2T : HasType env ctx s2 t2W :=
        .conv ((ih r2 (by omega)).2.2.2.2.2.2.2.2.2 ctx s2 t2 ⟨r3, hr3⟩ ht2)
          (reduces_to_defEq (whnf_sound env true r3 t2 t2W ⟨r4, hr4⟩ ht2W))
      cases t1W with
      | squash a1 =>
        cases t2W with
        | squash a2 =>
          obtain ⟨_, hsq1⟩ := isType_of_ne_sort (M.validity hs1T) (fun _ hc => by cases hc)
          obtain ⟨_, ha1T, _⟩ := hasType_inv hsq1
          obtain ⟨_, hsq2⟩ := isType_of_ne_sort (M.validity hs2T) (fun _ hc => by cases hc)
          obtain ⟨_, ha2T, _⟩ := hasType_inv hsq2
          unstepF eqA r5 hr5 rem5 hA h ← h
          cases eqA with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqA' := (ih r4 (by omega)).1 ctx a1 a2 ⟨r5, hr5⟩ ha1T.isType ha2T.isType hA
            have eqSrc1 := M.squashInj (M.typeUniqueness hs1 hs1T)
            have eqSrc2 := M.squashInj (M.typeUniqueness hs2 hs2T)
            have hm1' := M.ctxConvHasType (.push (.refl ctx) (.congSquash (.symm eqSrc1))) hm1
            have hm2' := M.ctxConvHasType (.push (.refl ctx) (.congSquash (.trans eqA' (.symm eqSrc2)))) hm2
            unstepF eqM r6 hr6 rem6 hM h ← h
            cases eqM with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases okFuel_ok h
            | true =>
              simp only [↓reduceIte] at h
              have hty := okFuel_ok h; cases hty
              have eqM' := (ih r5 (by omega)).1 (ctx.push (.squash a1)) m1 m2 ⟨r6, hr6⟩ hm1'.isType hm2'.isType hM
              have hs2a1 : HasType env ctx s2 (.squash a1) := .conv hs2T (.congSquash (.symm eqA'))
              have eqS : DefEq env ctx s1 s2 := .squashIrr hs1T hs2a1
              have ht1' : HasType env ctx (.elimSquash m1 c1 s1) (.squash (subst m1 s1)) :=
                .elimSquash hs1 hm1 hc1
              have ht2' : HasType env ctx (.elimSquash m2 c2 s2) (.squash (subst m1 s1)) :=
                .conv (.elimSquash hs2 hm2 hc2) (.congSquash (M.substCong (.symm eqM') (.symm eqS) hs2a1))
              exact ⟨.congElimSquash hs1T hs2T eqA' eqM', ht1', ht2'⟩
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
      have hs1T : HasType env ctx s1 t1W :=
        .conv ((ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx s1 t1 ⟨r1, hr1⟩ ht1)
          (reduces_to_defEq (whnf_sound env true r1 t1 t1W ⟨r2, hr2⟩ ht1W))
      have hs2T : HasType env ctx s2 t2W :=
        .conv ((ih r2 (by omega)).2.2.2.2.2.2.2.2.2 ctx s2 t2 ⟨r3, hr3⟩ ht2)
          (reduces_to_defEq (whnf_sound env true r3 t2 t2W ⟨r4, hr4⟩ ht2W))
      cases t1W with
      | squash e1 =>
        cases t2W with
        | squash e2 =>
          unstepF e1W r5 hr5 rem5 he1W h ← h
          unstepF e2W r6 hr6 rem6 he2W h ← h
          have hs1E : HasType env ctx s1 (.squash e1W) :=
            .conv hs1T (.congSquash (reduces_to_defEq (whnf_sound env true r4 e1 e1W ⟨r5, hr5⟩ he1W)))
          have hs2E : HasType env ctx s2 (.squash e2W) :=
            .conv hs2T (.congSquash (reduces_to_defEq (whnf_sound env true r5 e2 e2W ⟨r6, hr6⟩ he2W)))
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
      obtain ⟨_, hta⟩ := isType_of_ne_sort ha (fun _ hc => by cases hc)
      obtain ⟨_, htb⟩ := isType_of_ne_sort hb (fun _ hc => by cases hc)
      obtain ⟨l1, r1Ty, _, hs1, hm1, hcl1, hcr1, _⟩ := hasType_inv hta
      obtain ⟨l2, r2Ty, _, hs2, hm2, hcl2, hcr2, _⟩ := hasType_inv htb
      unstepF sTyOpt r1 hr1 rem1 hsn h ← h
      cases sTyOpt with
      | none => cases okFuel_ok h
      | some sTy =>
        obtain ⟨eqS, hs1T, hs2T⟩ :=
          (ih fuel' (by omega)).2.2.2.2.2.2.1 ctx s1 s2 sTy ⟨r1, hr1⟩ hs1.isType hs2.isType hsn
        unstepF sTyW r2 hr2 rem2 hsW h ← h
        have redS := whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ hsW
        cases sTyW with
        | sum lTy rTy =>
          have hs1S : HasType env ctx s1 (.sum lTy rTy) := .conv hs1T (reduces_to_defEq redS)
          have hs2S : HasType env ctx s2 (.sum lTy rTy) := .conv hs2T (reduces_to_defEq redS)
          have hsum1 := M.typeUniqueness hs1 hs1S
          have hsum2 := M.typeUniqueness hs2 hs2S
          have ⟨eqL1, eqR1⟩ := M.sumInj hsum1
          have ⟨eqL2, eqR2⟩ := M.sumInj hsum2
          have hm1' := M.ctxConvHasType (.push (.refl ctx) (.symm hsum1)) hm1
          have hm2' := M.ctxConvHasType (.push (.refl ctx) (.symm hsum2)) hm2
          unstepF eqM r3 hr3 rem3 hM h ← h
          cases eqM with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqM' := (ih r2 (by omega)).1 (ctx.push (.sum lTy rTy)) m1 m2 ⟨r3, hr3⟩ hm1'.isType hm2'.isType hM
            have hcl1' : HasType env (ctx.push lTy) cl1
                (subst (lift m1 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) := by
              have hc := M.ctxConvHasType (.push (.refl ctx) (.symm eqL1)) hcl1
              have hty1 : HasType env (ctx.push lTy) (.inl (lift l1 1 0) (lift r1Ty 1 0) (.var 0))
                  (.sum (lift lTy 1 0) (lift rTy 1 0)) := by
                obtain ⟨_, hss1⟩ := isType_of_ne_sort (M.validity hs1) (fun _ hc => by cases hc)
                obtain ⟨_, _, hl1T, hr1T, _⟩ := hasType_inv hss1
                have hinl : HasType env (ctx.push lTy)
                    (.inl (lift l1 1 0) (lift r1Ty 1 0) (.var 0))
                    (.sum (lift l1 1 0) (lift r1Ty 1 0)) :=
                  .inl (by simpa [lift] using M.weaken (M.ext1 ctx lTy) hl1T)
                       (by simpa [lift] using M.weaken (M.ext1 ctx lTy) hr1T)
                       (.conv (hasType_var0 ctx lTy) (M.liftCong (M.ext1 ctx lTy) (.symm eqL1)))
                exact .conv hinl (.congSum (M.liftCong (M.ext1 ctx lTy) eqL1) (M.liftCong (M.ext1 ctx lTy) eqR1))
              have hty2 : HasType env (ctx.push lTy) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))
                  (.sum (lift lTy 1 0) (lift rTy 1 0)) := by
                obtain ⟨_, hss⟩ := isType_of_ne_sort (M.validity hs1S) (fun _ hc => by cases hc)
                obtain ⟨_, _, hlT, hrT, _⟩ := hasType_inv hss
                exact .inl (by simpa [lift] using M.weaken (M.ext1 ctx lTy) hlT)
                           (by simpa [lift] using M.weaken (M.ext1 ctx lTy) hrT)
                           (hasType_var0 ctx lTy)
              exact .conv hc (M.substValCong (.congInl (.refl _) hty1 hty2))
            have hcl2' : HasType env (ctx.push lTy) cl2
                (subst (lift m1 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) := by
              have hc := M.ctxConvHasType (.push (.refl ctx) (.symm eqL2)) hcl2
              have hty1 : HasType env (ctx.push lTy) (.inl (lift l2 1 0) (lift r2Ty 1 0) (.var 0))
                  (.sum (lift lTy 1 0) (lift rTy 1 0)) := by
                obtain ⟨_, hss2⟩ := isType_of_ne_sort (M.validity hs2) (fun _ hc => by cases hc)
                obtain ⟨_, _, hl2T, hr2T, _⟩ := hasType_inv hss2
                have hinl : HasType env (ctx.push lTy)
                    (.inl (lift l2 1 0) (lift r2Ty 1 0) (.var 0))
                    (.sum (lift l2 1 0) (lift r2Ty 1 0)) :=
                  .inl (by simpa [lift] using M.weaken (M.ext1 ctx lTy) hl2T)
                       (by simpa [lift] using M.weaken (M.ext1 ctx lTy) hr2T)
                       (.conv (hasType_var0 ctx lTy) (M.liftCong (M.ext1 ctx lTy) (.symm eqL2)))
                exact .conv hinl (.congSum (M.liftCong (M.ext1 ctx lTy) eqL2) (M.liftCong (M.ext1 ctx lTy) eqR2))
              have hty2 : HasType env (ctx.push lTy) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))
                  (.sum (lift lTy 1 0) (lift rTy 1 0)) := by
                obtain ⟨_, hss⟩ := isType_of_ne_sort (M.validity hs1S) (fun _ hc => by cases hc)
                obtain ⟨_, _, hlT, hrT, _⟩ := hasType_inv hss
                exact .inl (by simpa [lift] using M.weaken (M.ext1 ctx lTy) hlT)
                           (by simpa [lift] using M.weaken (M.ext1 ctx lTy) hrT)
                           (hasType_var0 ctx lTy)
              exact .conv hc (M.substCong (M.liftUnder1Cong (M.ext1 ctx lTy) (.symm eqM')) (.congInl (.refl _) hty1 hty2) hty1)
            unstepF eqL r4 hr4 rem4 hL h ← h
            cases eqL with
            | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              have eqL' := (ih r3 (by omega)).2.1 (ctx.push lTy) cl1 cl2 _ ⟨r4, hr4⟩ hcl1' hcl2' hL
              have hcr1' : HasType env (ctx.push rTy) cr1
                  (subst (lift m1 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) := by
                have hc := M.ctxConvHasType (.push (.refl ctx) (.symm eqR1)) hcr1
                have hty1 : HasType env (ctx.push rTy) (.inr (lift l1 1 0) (lift r1Ty 1 0) (.var 0))
                    (.sum (lift lTy 1 0) (lift rTy 1 0)) := by
                  obtain ⟨_, hss1⟩ := isType_of_ne_sort (M.validity hs1) (fun _ hc => by cases hc)
                  obtain ⟨_, _, hl1T, hr1T, _⟩ := hasType_inv hss1
                  have hinr : HasType env (ctx.push rTy)
                      (.inr (lift l1 1 0) (lift r1Ty 1 0) (.var 0))
                      (.sum (lift l1 1 0) (lift r1Ty 1 0)) :=
                    .inr (by simpa [lift] using M.weaken (M.ext1 ctx rTy) hl1T)
                         (by simpa [lift] using M.weaken (M.ext1 ctx rTy) hr1T)
                         (.conv (hasType_var0 ctx rTy) (M.liftCong (M.ext1 ctx rTy) (.symm eqR1)))
                  exact .conv hinr (.congSum (M.liftCong (M.ext1 ctx rTy) eqL1) (M.liftCong (M.ext1 ctx rTy) eqR1))
                have hty2 : HasType env (ctx.push rTy) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))
                    (.sum (lift lTy 1 0) (lift rTy 1 0)) := by
                  obtain ⟨_, hss⟩ := isType_of_ne_sort (M.validity hs1S) (fun _ hc => by cases hc)
                  obtain ⟨_, _, hlT, hrT, _⟩ := hasType_inv hss
                  exact .inr (by simpa [lift] using M.weaken (M.ext1 ctx rTy) hlT)
                             (by simpa [lift] using M.weaken (M.ext1 ctx rTy) hrT)
                             (hasType_var0 ctx rTy)
                exact .conv hc (M.substValCong (.congInr (.refl _) hty1 hty2))
              have hcr2' : HasType env (ctx.push rTy) cr2
                  (subst (lift m1 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) := by
                have hc := M.ctxConvHasType (.push (.refl ctx) (.symm eqR2)) hcr2
                have hty1 : HasType env (ctx.push rTy) (.inr (lift l2 1 0) (lift r2Ty 1 0) (.var 0))
                    (.sum (lift lTy 1 0) (lift rTy 1 0)) := by
                  obtain ⟨_, hss2⟩ := isType_of_ne_sort (M.validity hs2) (fun _ hc => by cases hc)
                  obtain ⟨_, _, hl2T, hr2T, _⟩ := hasType_inv hss2
                  have hinr : HasType env (ctx.push rTy)
                      (.inr (lift l2 1 0) (lift r2Ty 1 0) (.var 0))
                      (.sum (lift l2 1 0) (lift r2Ty 1 0)) :=
                    .inr (by simpa [lift] using M.weaken (M.ext1 ctx rTy) hl2T)
                         (by simpa [lift] using M.weaken (M.ext1 ctx rTy) hr2T)
                         (.conv (hasType_var0 ctx rTy) (M.liftCong (M.ext1 ctx rTy) (.symm eqR2)))
                  exact .conv hinr (.congSum (M.liftCong (M.ext1 ctx rTy) eqL2) (M.liftCong (M.ext1 ctx rTy) eqR2))
                have hty2 : HasType env (ctx.push rTy) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))
                    (.sum (lift lTy 1 0) (lift rTy 1 0)) := by
                  obtain ⟨_, hss⟩ := isType_of_ne_sort (M.validity hs1S) (fun _ hc => by cases hc)
                  obtain ⟨_, _, hlT, hrT, _⟩ := hasType_inv hss
                  exact .inr (by simpa [lift] using M.weaken (M.ext1 ctx rTy) hlT)
                             (by simpa [lift] using M.weaken (M.ext1 ctx rTy) hrT)
                             (hasType_var0 ctx rTy)
                exact .conv hc (M.substCong (M.liftUnder1Cong (M.ext1 ctx rTy) (.symm eqM')) (.congInr (.refl _) hty1 hty2) hty1)
              unstepF eqR r5 hr5 rem5 hR h ← h
              cases eqR with
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases okFuel_ok h
              | true =>
                simp only [↓reduceIte] at h
                have hty := okFuel_ok h; cases hty
                have eqR' := (ih r4 (by omega)).2.1 (ctx.push rTy) cr1 cr2 _ ⟨r5, hr5⟩ hcr1' hcr2' hR
                have ht1 : HasType env ctx (.case m1 cl1 cr1 s1) (subst m1 s1) := .case hs1 hm1 hcl1 hcr1
                have ht2 : HasType env ctx (.case m2 cl2 cr2 s2) (subst m1 s1) :=
                  .conv (.case hs2 hm2 hcl2 hcr2) (M.substCong (.symm eqM') (.symm eqS) hs2S)
                exact ⟨.congCase eqS eqM' eqL' eqR', ht1, ht2⟩
        | _ => cases okFuel_ok h
    | _ => cases okFuel_ok h
  | elimNat m1 b1 st1 s1 =>
    cases b with
    | elimNat m2 b2 st2 s2 =>
      obtain ⟨_, hta⟩ := isType_of_ne_sort ha (fun _ hc => by cases hc)
      obtain ⟨_, htb⟩ := isType_of_ne_sort hb (fun _ hc => by cases hc)
      obtain ⟨_, hm1, hb1, hst1, hs1, _⟩ := hasType_inv hta
      obtain ⟨_, hm2, hb2, hst2, hs2, _⟩ := hasType_inv htb
      unstepF sTyOpt r1 hr1 rem1 hsn h ← h
      cases sTyOpt with
      | none => cases okFuel_ok h
      | some sTy =>
        obtain ⟨eqS, hs1T, hs2T⟩ :=
          (ih fuel' (by omega)).2.2.2.2.2.2.1 ctx s1 s2 sTy ⟨r1, hr1⟩ hs1.isType hs2.isType hsn
        unstepF sTyW r2 hr2 rem2 hsW h ← h
        cases sTyW with
        | nat =>
          unstepF eqM r3 hr3 rem3 hM h ← h
          cases eqM with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqM' := (ih r2 (by omega)).1 (ctx.push .nat) m1 m2 ⟨r3, hr3⟩ hm1.isType hm2.isType hM
            have hb2' : HasType env ctx b2 (subst m1 .zero) :=
              .conv hb2 (M.substCong (.symm eqM') (.refl .zero) .zero)
            unstepF eqB r4 hr4 rem4 hB h ← h
            cases eqB with
            | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              have eqB' := (ih r3 (by omega)).2.1 ctx b1 b2 (subst m1 .zero) ⟨r4, hr4⟩ hb1 hb2' hB
              have hst2' : HasType env ((ctx.push .nat).push m1) st2
                  (subst (lift m1 2 1) (.succ (.var 1))) :=
                .conv (M.ctxConvHasType (.push (.push (.refl ctx) (.refl .nat)) eqM') hst2)
                  (M.substCong (M.liftUnder1Cong (M.ext2 ctx .nat m1) (.symm eqM')) (.refl _)
                    (.succ (by simpa [lift] using hasType_var1 (env := env) ctx .nat m1)))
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
                  .conv (.elimNat hm2 hb2 hst2 hs2) (M.substCong (.symm eqM') (.symm eqS) hs2)
                exact ⟨.congElimNat eqS eqM' eqB' eqSt', ht1, ht2⟩
        | _ => cases okFuel_ok h
    | _ => cases okFuel_ok h
  | j m1 c1 eq1 =>
    cases b with
    | j m2 c2 eq2 =>
      obtain ⟨_, hta⟩ := isType_of_ne_sort ha (fun _ hc => by cases hc)
      obtain ⟨_, htb⟩ := isType_of_ne_sort hb (fun _ hc => by cases hc)
      obtain ⟨a1, l1, r1E, _, heq1, hm1, hc1, _⟩ := hasType_inv hta
      obtain ⟨a2, l2, r2E, _, heq2, hm2, hc2, _⟩ := hasType_inv htb
      unstepF eqTyOpt r1 hr1 rem1 hqn h ← h
      cases eqTyOpt with
      | none => cases okFuel_ok h
      | some eqTy =>
        obtain ⟨eqEq, heq1T, heq2T⟩ :=
          (ih fuel' (by omega)).2.2.2.2.2.2.1 ctx eq1 eq2 eqTy ⟨r1, hr1⟩ heq1.isType heq2.isType hqn
        unstepF eqTyW r2 hr2 rem2 hqW h ← h
        have redQ := whnf_sound env true r1 eqTy eqTyW ⟨r2, hr2⟩ hqW
        cases eqTyW with
        | id aTy lhs rhs =>
          have heq1I : HasType env ctx eq1 (.id aTy lhs rhs) := .conv heq1T (reduces_to_defEq redQ)
          have heq2I : HasType env ctx eq2 (.id aTy lhs rhs) := .conv heq2T (reduces_to_defEq redQ)
          have ⟨eqA1, eqL1, eqR1⟩ := M.idInj (M.typeUniqueness heq1 heq1I)
          have ⟨eqA2, eqL2, eqR2⟩ := M.idInj (M.typeUniqueness heq2 heq2I)
          have hctx1 : CtxDefEq env
              ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)))
              ((ctx.push a1).push (.id (lift a1 1 0) (lift l1 1 0) (.var 0))) :=
            .push (.push (.refl ctx) (.symm eqA1))
              (.congId (M.liftCong (M.ext1 ctx aTy) (.symm eqA1))
                       (M.liftCong (M.ext1 ctx aTy) (.symm eqL1)) (.refl _))
          have hctx2 : CtxDefEq env
              ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)))
              ((ctx.push a2).push (.id (lift a2 1 0) (lift l2 1 0) (.var 0))) :=
            .push (.push (.refl ctx) (.symm eqA2))
              (.congId (M.liftCong (M.ext1 ctx aTy) (.symm eqA2))
                       (M.liftCong (M.ext1 ctx aTy) (.symm eqL2)) (.refl _))
          have hm1' := M.ctxConvHasType hctx1 hm1
          have hm2' := M.ctxConvHasType hctx2 hm2
          unstepF eqM r3 hr3 rem3 hM h ← h
          cases eqM with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqM' := (ih r2 (by omega)).1
              ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)))
              m1 m2 ⟨r3, hr3⟩ hm1'.isType hm2'.isType hM
            obtain ⟨_, hid⟩ := isType_of_ne_sort (M.validity heq1I) (fun _ hc => by cases hc)
            obtain ⟨_, haT, hlT, _, _⟩ := hasType_inv hid
            have hrefl1 : DefEq env ctx (.refl a1 l1) (.refl aTy lhs) := by
              obtain ⟨_, hid1⟩ := isType_of_ne_sort (M.validity heq1) (fun _ hc => by cases hc)
              obtain ⟨_, ha1T, hl1T, _, _⟩ := hasType_inv hid1
              exact .congRefl eqL1 (.conv (.refl ha1T hl1T) (.congId eqA1 eqL1 eqL1)) (.refl haT hlT)
            have hrefl2 : DefEq env ctx (.refl a2 l2) (.refl aTy lhs) := by
              obtain ⟨_, hid2⟩ := isType_of_ne_sort (M.validity heq2) (fun _ hc => by cases hc)
              obtain ⟨_, ha2T, hl2T, _, _⟩ := hasType_inv hid2
              exact .congRefl eqL2 (.conv (.refl ha2T hl2T) (.congId eqA2 eqL2 eqL2)) (.refl haT hlT)
            have ⟨hl2Ty, hr2Ty, hrefl2Ty⟩ :
                HasType env ctx l2 aTy ∧ HasType env ctx r2E aTy ∧
                HasType env ctx (.refl a2 l2) (subst (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) l2) := by
              obtain ⟨_, hid2⟩ := isType_of_ne_sort (M.validity heq2) (fun _ hc => by cases hc)
              obtain ⟨_, ha2T, hl2T, hr2T, _⟩ := hasType_inv hid2
              have hsubId : subst (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) l2 = .id aTy lhs l2 := by
                simp only [subst, substAt,
                  show substAt (lift aTy 1 0) l2 0 = aTy from substLift1_uncond aTy l2,
                  show substAt (lift lhs 1 0) l2 0 = lhs from substLift1_uncond lhs l2,
                  beq_self_eq_true, ↓reduceIte, lift_zero]
              refine ⟨.conv hl2T eqA2, .conv hr2T eqA2, ?_⟩
              rw [hsubId]
              exact .conv (.refl ha2T hl2T) (.congId eqA2 eqL2 (.refl l2))
            have heq2Ty : HasType env ctx eq2 (subst (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) r2E) := by
              have hsubId : subst (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) r2E = .id aTy lhs r2E := by
                simp only [subst, substAt,
                  show substAt (lift aTy 1 0) r2E 0 = aTy from substLift1_uncond aTy r2E,
                  show substAt (lift lhs 1 0) r2E 0 = lhs from substLift1_uncond lhs r2E,
                  beq_self_eq_true, ↓reduceIte, lift_zero]
              rw [hsubId]
              exact .conv heq2 (.congId eqA2 eqL2 (.refl r2E))
            have hc1' : HasType env ctx c1 (subst2 m1 lhs (.refl aTy lhs)) :=
              .conv hc1 (M.subst2ValCong eqL1 hrefl1)
            have hc2' : HasType env ctx c2 (subst2 m1 lhs (.refl aTy lhs)) :=
              .conv hc2 (M.subst2Cong (a := aTy) (b := .id (lift aTy 1 0) (lift lhs 1 0) (.var 0))
                (.symm eqM') eqL2 hrefl2 hl2Ty hrefl2Ty)
            unstepF eqC r4 hr4 rem4 hC h ← h
            cases eqC with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases okFuel_ok h
            | true =>
              simp only [↓reduceIte] at h
              have hty := okFuel_ok h; cases hty
              have eqC' := (ih r3 (by omega)).2.1 ctx c1 c2 _ ⟨r4, hr4⟩ hc1' hc2' hC
              have ht1 : HasType env ctx (.j m1 c1 eq1) (subst2 m1 rhs eq1) :=
                .conv (.j heq1 hm1 hc1) (M.subst2ValCong eqR1 (.refl eq1))
              have ht2 : HasType env ctx (.j m2 c2 eq2) (subst2 m1 rhs eq1) :=
                .conv (.j heq2 hm2 hc2)
                  (M.subst2Cong (a := aTy) (b := .id (lift aTy 1 0) (lift lhs 1 0) (.var 0))
                    (.symm eqM') eqR2 (.symm eqEq) hr2Ty heq2Ty)
              exact ⟨.congJ eqEq eqM' eqC', ht1, ht2⟩
        | _ => cases okFuel_ok h
    | _ => cases okFuel_ok h
  | elimW m1 st1 s1 =>
    cases b with
    | elimW m2 st2 s2 =>
      obtain ⟨_, hta⟩ := isType_of_ne_sort ha (fun _ hc => by cases hc)
      obtain ⟨_, htb⟩ := isType_of_ne_sort hb (fun _ hc => by cases hc)
      obtain ⟨sh1, p1, _, hs1, hm1, hst1, _⟩ := hasType_inv hta
      obtain ⟨sh2, p2, _, hs2, hm2, hst2, _⟩ := hasType_inv htb
      unstepF sTyOpt r1 hr1 rem1 hsn h ← h
      cases sTyOpt with
      | none => cases okFuel_ok h
      | some sTy =>
        obtain ⟨eqS, hs1T, hs2T⟩ :=
          (ih fuel' (by omega)).2.2.2.2.2.2.1 ctx s1 s2 sTy ⟨r1, hr1⟩ hs1.isType hs2.isType hsn
        unstepF sTyW r2 hr2 rem2 hsW h ← h
        have redS := whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ hsW
        cases sTyW with
        | w shape pos =>
          have hs1W : HasType env ctx s1 (.w shape pos) := .conv hs1T (reduces_to_defEq redS)
          have hs2W : HasType env ctx s2 (.w shape pos) := .conv hs2T (reduces_to_defEq redS)
          have hw1 := M.typeUniqueness hs1 hs1W
          have hw2 := M.typeUniqueness hs2 hs2W
          have ⟨eqSh1, eqP1⟩ := M.wInj hw1
          have ⟨eqSh2, eqP2⟩ := M.wInj hw2
          have hm1' := M.ctxConvHasType (.push (.refl ctx) (.symm hw1)) hm1
          have hm2' := M.ctxConvHasType (.push (.refl ctx) (.symm hw2)) hm2
          unstepF eqM r3 hr3 rem3 hM h ← h
          cases eqM with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqM' := (ih r2 (by omega)).1 (ctx.push (.w shape pos)) m1 m2 ⟨r3, hr3⟩ hm1'.isType hm2'.isType hM
            let fTy := Expr.pi pos (lift (.w shape pos) 2 0)
            let ihTy := Expr.pi (lift pos 1 0) (subst (lift m1 3 1) (.app (.var 1) (.var 0)))
            let ctx3 := ((ctx.push shape).push fTy).push ihTy
            have hconvStep : ∀ {sh' p' m' st'},
                HasType env ctx s1 (.w sh' p') ∨ HasType env ctx s2 (.w sh' p') →
                DefEq env ctx (.w sh' p') (.w shape pos) →
                DefEq env (ctx.push (.w shape pos)) m1 m' →
                HasType env
                  (((ctx.push sh').push (.pi p' (lift (.w sh' p') 2 0))).push
                    (.pi (lift p' 1 0) (subst (lift m' 3 1) (.app (.var 1) (.var 0)))))
                  st' (subst (lift m' 3 1) (.sup (lift sh' 3 0) (lift p' 3 1) (.var 2) (.var 1))) →
                HasType env ctx3 st'
                  (subst (lift m1 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) := by
              intro sh' p' m' st' hsw hw' eqMm' hst'
              have ⟨eqSh', eqP'⟩ := M.wInj hw'
              have eqP'Rev : DefEq env (ctx.push shape) pos p' :=
                M.ctxConvDefEq (.push (.refl ctx) (.symm eqSh')) (.symm eqP')
              have hctx1 : CtxDefEq env (ctx.push shape) (ctx.push sh') :=
                .push (.refl ctx) (.symm eqSh')
              have hctx2 : CtxDefEq env ((ctx.push shape).push fTy)
                  ((ctx.push sh').push (.pi p' (lift (.w sh' p') 2 0))) :=
                .push hctx1 (.congPi eqP'Rev (M.liftCong (M.ext2 ctx shape pos) (.symm hw')))
              have happ10 : HasType env (((ctx.push shape).push fTy).push (lift pos 1 0))
                  (.app (.var 1) (.var 0)) (lift (.w shape pos) 3 0) := by
                have hv1 : HasType env (((ctx.push shape).push fTy).push (lift pos 1 0)) (.var 1)
                    (.pi (lift pos 2 0) (lift (.w shape pos) 4 0)) := by
                  have h := hasType_var1_of3 (env := env) ctx shape fTy (lift pos 1 0)
                  have hlf : lift fTy 2 0 = .pi (lift pos 2 0) (lift (.w shape pos) 4 0) := by
                    have hpi : lift (.pi pos (lift (.w shape pos) 2 0)) 2 0 =
                        .pi (lift pos 2 0) (lift (lift (.w shape pos) 2 0) 2 1) := by
                      rw [lift]; simp
                    rw [show fTy = .pi pos (lift (.w shape pos) 2 0) from rfl, hpi,
                      lift_lift (.w shape pos) 2 2 0 1 (by omega) (by omega)]
                  rwa [hlf] at h
                have hv0 : HasType env (((ctx.push shape).push fTy).push (lift pos 1 0)) (.var 0)
                    (lift pos 2 0) := by
                  have h := hasType_var0 (env := env) ((ctx.push shape).push fTy) (lift pos 1 0)
                  rwa [lift_lift pos 1 1 0 0 (by omega) (by omega)] at h
                have ha := HasType.app hv1 hv0
                have hsub : subst (lift (.w shape pos) 4 0) (.var 0) = lift (.w shape pos) 3 0 :=
                  substAt_lift_same (.w shape pos) (.var 0) 4 0 0 (by omega) (by omega)
                rwa [hsub] at ha
              have hctx3 : CtxDefEq env ctx3
                  (((ctx.push sh').push (.pi p' (lift (.w sh' p') 2 0))).push
                    (.pi (lift p' 1 0) (subst (lift m' 3 1) (.app (.var 1) (.var 0))))) :=
                .push hctx2
                  (.congPi (M.liftCong (M.ext1 (ctx.push shape) fTy) eqP'Rev)
                    (M.substCong (M.liftUnder1Cong (M.ext3 ctx shape fTy _) eqMm') (.refl _) happ10))
              have hst1 := M.ctxConvHasType hctx3 hst'
              -- Convert target type `sup sh' p' 2 1` to `sup shape pos 2 1`
              obtain ⟨_, hwt'⟩ : ∃ l, HasType env ctx (.w sh' p') (.sort l) := by
                rcases hsw with h1 | h2
                · obtain ⟨t, ht⟩ := isType_of_ne_sort (M.validity h1) (fun _ hc => by cases hc)
                  obtain ⟨l1, l2, ha, hb, _⟩ := hasType_inv ht
                  exact ⟨max l1 l2, .w ha hb⟩
                · obtain ⟨t, ht⟩ := isType_of_ne_sort (M.validity h2) (fun _ hc => by cases hc)
                  obtain ⟨l1, l2, ha, hb, _⟩ := hasType_inv ht
                  exact ⟨max l1 l2, .w ha hb⟩
              obtain ⟨_, _, hsh'T, hp'T, _⟩ := hasType_inv hwt'
              obtain ⟨_, hwt⟩ := isType_of_ne_sort (M.validity hs1W) (fun _ hc => by cases hc)
              obtain ⟨_, _, hshT, hpT, _⟩ := hasType_inv hwt
              have hsup1 : HasType env ctx3 (.sup (lift sh' 3 0) (lift p' 3 1) (.var 2) (.var 1))
                  (lift (.w shape pos) 3 0) := by
                have hvar2 : HasType env ctx3 (.var 2) (lift sh' 3 0) :=
                  .conv (hasType_var2 ctx shape fTy ihTy) (M.liftCong (M.ext3 ctx shape fTy ihTy) (.symm eqSh'))
                have hvar1 : HasType env ctx3 (.var 1)
                    (.pi (subst (lift p' 3 1) (.var 2)) (lift (.w (lift sh' 3 0) (lift p' 3 1)) 1 0)) := by
                  have hv : HasType env ctx3 (.var 1)
                      (.pi (lift pos 2 0) (lift (lift (.w shape pos) 2 0) 2 1)) :=
                    hasType_var1_of3 (env := env) ctx shape fTy ihTy
                  have hsubP : subst (lift p' 3 1) (.var 2) = lift p' 2 0 := M.substLift3Var2 hp'T
                  have hlc : lift (lift (.w shape pos) 2 0) 2 1 = lift (lift (.w shape pos) 3 0) 1 0 :=
                    M.liftComposeW hwt
                  rw [hlc] at hv
                  have hconv : DefEq env ctx3
                      (.pi (lift pos 2 0) (lift (lift (.w shape pos) 3 0) 1 0))
                      (.pi (lift p' 2 0) (lift (lift (.w sh' p') 3 0) 1 0)) :=
                    .congPi (M.liftCong (M.ext2 (ctx.push shape) fTy ihTy) eqP'Rev)
                      (M.liftCong (M.ext1 ctx3 _) (M.liftCong (M.ext3 ctx shape fTy ihTy) (.symm hw')))
                  have hGoal : HasType env ctx3 (.var 1)
                      (.pi (lift p' 2 0) (lift (lift (.w sh' p') 3 0) 1 0)) := .conv hv hconv
                  rw [hsubP]
                  exact hGoal
                have hsupRaw : HasType env ctx3 (.sup (lift sh' 3 0) (lift p' 3 1) (.var 2) (.var 1))
                    (.w (lift sh' 3 0) (lift p' 3 1)) :=
                  .sup (by simpa [lift] using M.weaken (M.ext3 ctx shape fTy ihTy) hsh'T)
                       (by simpa [lift] using M.weakenUnder1 (M.ext3 ctx shape fTy ihTy) hp'T)
                       hvar2 hvar1
                exact .conv (by simpa [lift] using hsupRaw) (M.liftCong (M.ext3 ctx shape fTy ihTy) hw')
              have hsup2 : HasType env ctx3 (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))
                  (lift (.w shape pos) 3 0) := by
                have hvar2 : HasType env ctx3 (.var 2) (lift shape 3 0) :=
                  hasType_var2 ctx shape fTy ihTy
                have hvar1 : HasType env ctx3 (.var 1)
                    (.pi (subst (lift pos 3 1) (.var 2)) (lift (.w (lift shape 3 0) (lift pos 3 1)) 1 0)) := by
                  have hv : HasType env ctx3 (.var 1)
                      (.pi (lift pos 2 0) (lift (lift (.w shape pos) 2 0) 2 1)) :=
                    hasType_var1_of3 (env := env) ctx shape fTy ihTy
                  have hsubP : subst (lift pos 3 1) (.var 2) = lift pos 2 0 := M.substLift3Var2 hpT
                  have hlc : lift (lift (.w shape pos) 2 0) 2 1 = lift (lift (.w shape pos) 3 0) 1 0 :=
                    M.liftComposeW hwt
                  rw [hlc] at hv
                  rw [hsubP]
                  exact hv
                have hsupRaw : HasType env ctx3 (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))
                    (.w (lift shape 3 0) (lift pos 3 1)) :=
                  .sup (by simpa [lift] using M.weaken (M.ext3 ctx shape fTy ihTy) hshT)
                       (by simpa [lift] using M.weakenUnder1 (M.ext3 ctx shape fTy ihTy) hpT)
                       hvar2 hvar1
                simpa [lift] using hsupRaw
              have heqSup : DefEq env ctx3
                  (.sup (lift sh' 3 0) (lift p' 3 1) (.var 2) (.var 1))
                  (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1)) :=
                .congSup (.refl _) (.refl _) (by simpa [lift] using hsup1) (by simpa [lift] using hsup2)
              exact .conv hst1
                (M.substCong (M.liftUnder1Cong (M.ext3 ctx shape fTy ihTy) (.symm eqMm')) heqSup hsup1)
            have hst1' := hconvStep (Or.inl hs1) hw1 (.refl m1) hst1
            have hst2' := hconvStep (Or.inr hs2) hw2 eqM' hst2
            unstepF eqSt r4 hr4 rem4 hSt h ← h
            cases eqSt with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases okFuel_ok h
            | true =>
              simp only [↓reduceIte] at h
              have hty := okFuel_ok h; cases hty
              have eqSt' := (ih r3 (by omega)).2.1 ctx3 st1 st2 _ ⟨r4, hr4⟩ hst1' hst2' hSt
              have ht1 : HasType env ctx (.elimW m1 st1 s1) (subst m1 s1) := .elimW hs1 hm1 hst1
              have ht2 : HasType env ctx (.elimW m2 st2 s2) (subst m1 s1) :=
                .conv (.elimW hs2 hm2 hst2) (M.substCong (.symm eqM') (.symm eqS) hs2W)
              exact ⟨.congElimW eqS eqM' eqSt', ht1, ht2⟩
        | _ => cases okFuel_ok h
    | _ => cases okFuel_ok h
  | elimWf m1 st1 s1 =>
    cases b with
    | elimWf m2 st2 s2 =>
      obtain ⟨_, hta⟩ := isType_of_ne_sort ha (fun _ hc => by cases hc)
      obtain ⟨_, htb⟩ := isType_of_ne_sort hb (fun _ hc => by cases hc)
      obtain ⟨l1, sh1, ar1, _, hs1, hm1, hst1, _⟩ := hasType_inv hta
      obtain ⟨l2, sh2, ar2, _, hs2, hm2, hst2, _⟩ := hasType_inv htb
      unstepF sTyOpt r1 hr1 rem1 hsn h ← h
      cases sTyOpt with
      | none => cases okFuel_ok h
      | some sTy =>
        obtain ⟨eqS, hs1T, hs2T⟩ :=
          (ih fuel' (by omega)).2.2.2.2.2.2.1 ctx s1 s2 sTy ⟨r1, hr1⟩ hs1.isType hs2.isType hsn
        unstepF sTyW r2 hr2 rem2 hsW h ← h
        have redS := whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ hsW
        cases sTyW with
        | wf l shape arity =>
          have hs1W : HasType env ctx s1 (.wf l shape arity) := .conv hs1T (reduces_to_defEq redS)
          have hs2W : HasType env ctx s2 (.wf l shape arity) := .conv hs2T (reduces_to_defEq redS)
          have hw1 := M.typeUniqueness hs1 hs1W
          have hw2 := M.typeUniqueness hs2 hs2W
          have ⟨hl1, _, _⟩ := M.wfInj hw1; subst l
          have ⟨hl2, _, _⟩ := M.wfInj hw2; subst l2
          have hm1' := M.ctxConvHasType (.push (.refl ctx) (.symm hw1)) hm1
          have hm2' := M.ctxConvHasType (.push (.refl ctx) (.symm hw2)) hm2
          unstepF eqM r3 hr3 rem3 hM h ← h
          cases eqM with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases okFuel_ok h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have eqM' := (ih r2 (by omega)).1 (ctx.push (.wf l1 shape arity)) m1 m2 ⟨r3, hr3⟩ hm1'.isType hm2'.isType hM
            let wfTy := Expr.wf l1 shape arity
            let csTy := mkVec l1 (lift wfTy 1 0) arity
            let ihTy := Expr.pi (mkFin (lift arity 1 0))
              (subst (lift m1 3 1) (mkNth l1 (lift wfTy 3 0) (lift arity 2 0) (.var 1) (.var 0)))
            let ctx3 := ((ctx.push shape).push csTy).push ihTy
            have hconvStep : ∀ {sh' ar' m' st'},
                HasType env ctx s1 (.wf l1 sh' ar') ∨ HasType env ctx s2 (.wf l1 sh' ar') →
                DefEq env ctx (.wf l1 sh' ar') wfTy →
                DefEq env (ctx.push wfTy) m1 m' →
                HasType env
                  (((ctx.push sh').push (mkVec l1 (lift (.wf l1 sh' ar') 1 0) ar')).push
                    (.pi (mkFin (lift ar' 1 0))
                      (subst (lift m' 3 1)
                        (mkNth l1 (lift (.wf l1 sh' ar') 3 0) (lift ar' 2 0) (.var 1) (.var 0)))))
                  st' (subst (lift m' 3 1) (.supf l1 (lift sh' 3 0) (lift ar' 3 1) (.var 2) (.var 1))) →
                HasType env ctx3 st'
                  (subst (lift m1 3 1) (.supf l1 (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) := by
              intro sh' ar' m' st' hsw hw' eqMm' hst'
              have ⟨_, eqSh', eqAr'⟩ := M.wfInj hw'
              have eqAr'Rev : DefEq env (ctx.push shape) arity ar' :=
                M.ctxConvDefEq (.push (.refl ctx) (.symm eqSh')) (.symm eqAr')
              have hctx1 : CtxDefEq env (ctx.push shape) (ctx.push sh') :=
                .push (.refl ctx) (.symm eqSh')
              have hctx2 : CtxDefEq env ((ctx.push shape).push csTy)
                  ((ctx.push sh').push (mkVec l1 (lift (.wf l1 sh' ar') 1 0) ar')) :=
                .push hctx1 (M.defEq_mkVec (M.liftCong (M.ext1 ctx shape) (.symm hw')) eqAr'Rev)
              have hwt' : HasType env ctx (.wf l1 sh' ar') (.sort l1) := by
                rcases hsw with h1 | h2
                · obtain ⟨_, ht⟩ := isType_of_ne_sort (M.validity h1) (fun _ hc => by cases hc)
                  obtain ⟨hl, ha, hb, _⟩ := hasType_inv ht; exact .wf hl ha hb
                · obtain ⟨_, ht⟩ := isType_of_ne_sort (M.validity h2) (fun _ hc => by cases hc)
                  obtain ⟨hl, ha, hb, _⟩ := hasType_inv ht; exact .wf hl ha hb
              obtain ⟨hlne, hsh'T, har'T, _⟩ := hasType_inv hwt'
              obtain ⟨_, hwt⟩ := isType_of_ne_sort (M.validity hs1W) (fun _ hc => by cases hc)
              obtain ⟨_, hshT, harT, _⟩ := hasType_inv hwt
              have hnthTy : HasType env (((ctx.push shape).push csTy).push (mkFin (lift arity 1 0)))
                  (mkNth l1 (lift wfTy 3 0) (lift arity 2 0) (.var 1) (.var 0)) (lift wfTy 3 0) := by
                have hwf3 : HasType env (((ctx.push shape).push csTy).push (mkFin (lift arity 1 0)))
                    (lift wfTy 3 0) (.sort l1) := by
                  simpa [wfTy, lift] using
                    M.weaken (M.ext3 ctx shape csTy (mkFin (lift arity 1 0))) (.wf hlne hshT harT)
                have har2 : HasType env (((ctx.push shape).push csTy).push (mkFin (lift arity 1 0)))
                    (lift arity 2 0) .nat := by
                  simpa [lift] using M.weaken (M.ext2 (ctx.push shape) csTy (mkFin (lift arity 1 0))) harT
                have hcs1 : HasType env (((ctx.push shape).push csTy).push (mkFin (lift arity 1 0)))
                    (.var 1) (mkVec l1 (lift wfTy 3 0) (lift arity 2 0)) := by
                  have hv := hasType_var1_of3 (env := env) ctx shape csTy (mkFin (lift arity 1 0))
                  have hlc : lift csTy 2 0 = mkVec l1 (lift wfTy 3 0) (lift arity 2 0) := by
                    simp only [csTy, lift_mkVec, lift_lift wfTy 1 2 0 0 (by omega) (by omega)]
                  rwa [hlc] at hv
                have hidx0 : HasType env (((ctx.push shape).push csTy).push (mkFin (lift arity 1 0)))
                    (.var 0) (mkFin (lift arity 2 0)) := by
                  have hv := hasType_var0 (env := env) ((ctx.push shape).push csTy) (mkFin (lift arity 1 0))
                  have hlf : lift (mkFin (lift arity 1 0)) 1 0 = mkFin (lift arity 2 0) := by
                    rw [lift_mkFin, lift_lift arity 1 1 0 0 (by omega) (by omega)]
                  rwa [hlf] at hv
                exact M.hasType_mkNth hlne hwf3 har2 hcs1 hidx0
              have hctx3 : CtxDefEq env ctx3
                  (((ctx.push sh').push (mkVec l1 (lift (.wf l1 sh' ar') 1 0) ar')).push
                    (.pi (mkFin (lift ar' 1 0))
                      (subst (lift m' 3 1)
                        (mkNth l1 (lift (.wf l1 sh' ar') 3 0) (lift ar' 2 0) (.var 1) (.var 0))))) :=
                .push hctx2
                  (.congPi (SoundnessMeta.defEq_mkFin (M.liftCong (M.ext1 (ctx.push shape) csTy) eqAr'Rev))
                    (M.substCong (M.liftUnder1Cong (M.ext3 ctx shape csTy _) eqMm')
                      (M.defEq_mkNth
                        (M.liftCong (M.ext3 ctx shape csTy _) (.symm hw'))
                        (M.liftCong (M.ext2 (ctx.push shape) csTy _) eqAr'Rev)
                        (.refl _) (.refl _))
                      hnthTy))
              have hst1 := M.ctxConvHasType hctx3 hst'
              have hliftMkVec : ∀ (e n : Expr),
                  lift (mkVec l1 (lift e 1 0) n) 2 0 =
                  .elimNat (.sort l1) (.unit l1) (.sigma (lift (lift (lift e 1 0) 2 0) 2 2) (.var 1)) (lift n 2 0) := by
                intro e n; rfl
              have hsup1 : HasType env ctx3 (.supf l1 (lift sh' 3 0) (lift ar' 3 1) (.var 2) (.var 1))
                  (lift wfTy 3 0) := by
                have hvar2 : HasType env ctx3 (.var 2) (lift sh' 3 0) :=
                  .conv (hasType_var2 ctx shape csTy ihTy) (M.liftCong (M.ext3 ctx shape csTy ihTy) (.symm eqSh'))
                have hvar1 : HasType env ctx3 (.var 1)
                    (mkVec l1 (.wf l1 (lift sh' 3 0) (lift ar' 3 1)) (subst (lift ar' 3 1) (.var 2))) := by
                  have hv : HasType env ctx3 (.var 1)
                      (.elimNat (.sort l1) (.unit l1)
                        (.sigma (lift (lift (lift wfTy 1 0) 2 0) 2 2) (.var 1)) (lift arity 2 0)) :=
                    hasType_var1_of3 (env := env) ctx shape csTy ihTy
                  have hlc : lift (lift (lift wfTy 1 0) 2 0) 2 2 = lift (lift wfTy 3 0) 2 0 :=
                    M.liftComposeWf hwt
                  have hsubAr : subst (lift ar' 3 1) (.var 2) = lift ar' 2 0 := M.substLift3Var2 har'T
                  rw [hlc] at hv
                  have hv' : HasType env ctx3 (.var 1) (mkVec l1 (lift wfTy 3 0) (lift arity 2 0)) := hv
                  have hconv : DefEq env ctx3
                      (mkVec l1 (lift wfTy 3 0) (lift arity 2 0))
                      (mkVec l1 (lift (.wf l1 sh' ar') 3 0) (lift ar' 2 0)) :=
                    M.defEq_mkVec (M.liftCong (M.ext3 ctx shape csTy ihTy) (.symm hw'))
                      (M.liftCong (M.ext2 (ctx.push shape) csTy ihTy) eqAr'Rev)
                  have hGoal := HasType.conv hv' hconv
                  rw [hsubAr]
                  exact hGoal
                have hsupRaw : HasType env ctx3 (.supf l1 (lift sh' 3 0) (lift ar' 3 1) (.var 2) (.var 1))
                    (.wf l1 (lift sh' 3 0) (lift ar' 3 1)) :=
                  .supf hlne
                    (by simpa [lift] using M.weaken (M.ext3 ctx shape csTy ihTy) hsh'T)
                    (by simpa [lift] using M.weakenUnder1 (M.ext3 ctx shape csTy ihTy) har'T)
                    hvar2 hvar1
                exact .conv (by simpa [lift] using hsupRaw) (M.liftCong (M.ext3 ctx shape csTy ihTy) hw')
              have hsup2 : HasType env ctx3 (.supf l1 (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))
                  (lift wfTy 3 0) := by
                have hvar2 : HasType env ctx3 (.var 2) (lift shape 3 0) :=
                  hasType_var2 ctx shape csTy ihTy
                have hvar1 : HasType env ctx3 (.var 1)
                    (mkVec l1 (.wf l1 (lift shape 3 0) (lift arity 3 1)) (subst (lift arity 3 1) (.var 2))) := by
                  have hv : HasType env ctx3 (.var 1)
                      (.elimNat (.sort l1) (.unit l1)
                        (.sigma (lift (lift (lift wfTy 1 0) 2 0) 2 2) (.var 1)) (lift arity 2 0)) :=
                    hasType_var1_of3 (env := env) ctx shape csTy ihTy
                  have hlc : lift (lift (lift wfTy 1 0) 2 0) 2 2 = lift (lift wfTy 3 0) 2 0 :=
                    M.liftComposeWf hwt
                  have hsubAr : subst (lift arity 3 1) (.var 2) = lift arity 2 0 := M.substLift3Var2 harT
                  rw [hlc] at hv
                  rw [hsubAr]
                  exact hv
                have hsupRaw : HasType env ctx3 (.supf l1 (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))
                    (.wf l1 (lift shape 3 0) (lift arity 3 1)) :=
                  .supf hlne
                    (by simpa [lift] using M.weaken (M.ext3 ctx shape csTy ihTy) hshT)
                    (by simpa [lift] using M.weakenUnder1 (M.ext3 ctx shape csTy ihTy) harT)
                    hvar2 hvar1
                simpa [wfTy, lift] using hsupRaw
              have heqSup : DefEq env ctx3
                  (.supf l1 (lift sh' 3 0) (lift ar' 3 1) (.var 2) (.var 1))
                  (.supf l1 (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1)) :=
                .congSupf (.refl _) (.refl _) (by simpa [wfTy, lift] using hsup1) (by simpa [wfTy, lift] using hsup2)
              exact .conv hst1
                (M.substCong (M.liftUnder1Cong (M.ext3 ctx shape csTy ihTy) (.symm eqMm')) heqSup hsup1)
            have hst1' := hconvStep (Or.inl hs1) hw1 (.refl m1) hst1
            have hst2' := hconvStep (Or.inr hs2) hw2 eqM' hst2
            unstepF eqSt r4 hr4 rem4 hSt h ← h
            cases eqSt with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases okFuel_ok h
            | true =>
              simp only [↓reduceIte] at h
              have hty := okFuel_ok h; cases hty
              have eqSt' := (ih r3 (by omega)).2.1 ctx3 st1 st2 _ ⟨r4, hr4⟩ hst1' hst2' hSt
              have ht1 : HasType env ctx (.elimWf m1 st1 s1) (subst m1 s1) := .elimWf hs1 hm1 hst1
              have ht2 : HasType env ctx (.elimWf m2 st2 s2) (subst m1 s1) :=
                .conv (.elimWf hs2 hm2 hst2) (M.substCong (.symm eqM') (.symm eqS) hs2W)
              exact ⟨.congElimWf eqS eqM' eqSt', ht1, ht2⟩
        | _ => cases okFuel_ok h
    | _ => cases okFuel_ok h
  | sort _ | pi _ _ | lam _ _ | sigma _ _ | pair _ _ _ _ | unit _ | triv _ | empty _
  | sum _ _ | inl _ _ _ | inr _ _ _ | nat | zero | natLit _ | succ _
  | id _ _ _ | refl _ _ | sEq _ _ _ | sRefl _ _ | sEmpty _ | squash _ | mkSquash _ _
  | w _ _ | sup _ _ _ _ | wf _ _ _ | supf _ _ _ _ _ =>
    cases okFuel_ok h

-- ---- Step 8 & 9: inferSort, check ----

private theorem step_inferSort {env : Env} {fuel' : Nat}
    (ih : ∀ f, f < fuel' + 1 → SoundAt env f)
    (ctx : Ctx) (e : Expr) (l : Level) (rem : { r : Nat // r ≤ fuel' + 1 })
    (h : inferSort env ctx e (fuel' + 1) = .ok (l, rem)) :
    HasType env ctx e (.sort l) := by
  unfold inferSort at h
  unstepF ty r1 hr1 rem1 hty h ← h
  unstepF tyW r2 hr2 rem2 htyW h ← h
  have ht := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx e ty ⟨r1, hr1⟩ hty
  have red := whnf_sound env true r1 ty tyW ⟨r2, hr2⟩ htyW
  cases tyW with
  | sort l' =>
    have hl := okFuel_ok h; subst hl
    exact .conv ht (reduces_to_defEq red)
  | _ => cases h

private theorem step_check {env : Env} (M : SoundnessMeta env) {fuel' : Nat}
    (ih : ∀ f, f < fuel' + 1 → SoundAt env f)
    (ctx : Ctx) (e expected : Expr) (rem : { r : Nat // r ≤ fuel' + 1 })
    (hexp : IsType env ctx expected)
    (h : check env ctx e expected (fuel' + 1) = .ok ((), rem)) :
    HasType env ctx e expected := by
  unfold check at h
  unstepF got r1 hr1 rem1 hgot h ← h
  unstepF eq r2 hr2 rem2 heq h ← h
  cases eq with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
  | true =>
    have ht := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx e got ⟨r1, hr1⟩ hgot
    have hdeq := (ih r1 (by omega)).1 ctx got expected ⟨r2, hr2⟩ (M.validity ht) hexp heq
    exact .conv ht hdeq

-- ---- Step 10: infer ----

private theorem step_infer {env : Env} (M : SoundnessMeta env) {fuel' : Nat}
    (ih : ∀ f, f < fuel' + 1 → SoundAt env f)
    (ctx : Ctx) (e ty : Expr) (rem : { r : Nat // r ≤ fuel' + 1 })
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
      exact .var hl
  | const id =>
    cases hg : env.get id with
    | none => simp [hg] at h
    | some d =>
      simp only [hg] at h
      have hty := okFuel_ok h; subst hty
      exact .const hg
  | sort l =>
    by_cases hmax : l == UInt64.size.toUInt64 - 1
    · simp only [hmax, ↓reduceIte] at h; cases h
    · simp only [hmax, Bool.false_eq_true, ↓reduceIte] at h
      have hty := okFuel_ok h; subst hty
      exact .sort (fun heq => by simp [heq] at hmax)
  | pi dom cod =>
    unstepF l1 r1 hr1 rem1 h1 h ← h
    unstepF l2 r2 hr2 rem2 h2 h ← h
    have hty := okFuel_ok h; subst hty
    exact .pi ((ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx dom l1 ⟨r1, hr1⟩ h1)
              ((ih r1 (by omega)).2.2.2.2.2.2.2.1 (ctx.push dom) cod l2 ⟨r2, hr2⟩ h2)
  | lam dom body =>
    unstepF l1 r1 hr1 rem1 h1 h ← h
    unstepF cod r2 hr2 rem2 h2 h ← h
    have hty := okFuel_ok h; subst hty
    exact .lam ((ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx dom l1 ⟨r1, hr1⟩ h1)
               ((ih r1 (by omega)).2.2.2.2.2.2.2.2.2 (ctx.push dom) body cod ⟨r2, hr2⟩ h2)
  | app fun_ arg =>
    unstepF fTy r1 hr1 rem1 h1 h ← h
    unstepF fTyW r2 hr2 rem2 h2 h ← h
    have hf := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx fun_ fTy ⟨r1, hr1⟩ h1
    have hfW : HasType env ctx fun_ fTyW :=
      .conv hf (reduces_to_defEq (whnf_sound env true r1 fTy fTyW ⟨r2, hr2⟩ h2))
    cases fTyW with
    | pi dom cod =>
      obtain ⟨_, hpiT⟩ := isType_of_ne_sort (M.validity hfW) (fun _ hc => by cases hc)
      obtain ⟨_, _, hdom, _, _⟩ := hasType_inv hpiT
      unstepF _v r3 hr3 rem3 h3 h ← h
      have hty := okFuel_ok h; subst hty
      have harg := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ctx arg dom ⟨r3, hr3⟩ hdom.isType h3
      exact .app hfW harg
    | _ => cases h
  | sigma fstTy sndTy =>
    unstepF l1 r1 hr1 rem1 h1 h ← h
    unstepF l2 r2 hr2 rem2 h2 h ← h
    have hty := okFuel_ok h; subst hty
    exact .sigma ((ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx fstTy l1 ⟨r1, hr1⟩ h1)
                 ((ih r1 (by omega)).2.2.2.2.2.2.2.1 (ctx.push fstTy) sndTy l2 ⟨r2, hr2⟩ h2)
  | pair fstTy sndTy a b =>
    unstepF l1 r1 hr1 rem1 h1 h ← h
    unstepF l2 r2 hr2 rem2 h2 h ← h
    have hfT := (ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx fstTy l1 ⟨r1, hr1⟩ h1
    have hsT := (ih r1 (by omega)).2.2.2.2.2.2.2.1 (ctx.push fstTy) sndTy l2 ⟨r2, hr2⟩ h2
    unstepF _v r3 hr3 rem3 h3 h ← h
    have ha := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ctx a fstTy ⟨r3, hr3⟩ hfT.isType h3
    have hsSub : HasType env ctx (subst sndTy a) (.sort l2) := by
      simpa [subst, substAt] using M.substHasType hsT ha
    unstepF _v r4 hr4 rem4 h4 h ← h
    have hb := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 ctx b (subst sndTy a) ⟨r4, hr4⟩ hsSub.isType h4
    have hty := okFuel_ok h; subst hty
    exact .pair hfT hsT ha hb
  | fst p =>
    unstepF pTy r1 hr1 rem1 h1 h ← h
    unstepF pTyW r2 hr2 rem2 h2 h ← h
    have hp := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx p pTy ⟨r1, hr1⟩ h1
    have hpW : HasType env ctx p pTyW :=
      .conv hp (reduces_to_defEq (whnf_sound env true r1 pTy pTyW ⟨r2, hr2⟩ h2))
    cases pTyW with
    | sigma fstTy sndTy =>
      have hty := okFuel_ok h; subst hty
      exact .fst hpW
    | _ => cases h
  | snd p =>
    unstepF pTy r1 hr1 rem1 h1 h ← h
    unstepF pTyW r2 hr2 rem2 h2 h ← h
    have hp := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx p pTy ⟨r1, hr1⟩ h1
    have hpW : HasType env ctx p pTyW :=
      .conv hp (reduces_to_defEq (whnf_sound env true r1 pTy pTyW ⟨r2, hr2⟩ h2))
    cases pTyW with
    | sigma fstTy sndTy =>
      have hty := okFuel_ok h; subst hty
      exact .snd hpW
    | _ => cases h
  | unit l => have hty := okFuel_ok h; subst hty; exact .unit
  | triv l => have hty := okFuel_ok h; subst hty; exact .triv
  | empty l => have hty := okFuel_ok h; subst hty; exact .empty
  | elimEmpty motive scrut =>
    unstepF sTy r1 hr1 rem1 h1 h ← h
    unstepF sTyW r2 hr2 rem2 h2 h ← h
    have hs := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx scrut sTy ⟨r1, hr1⟩ h1
    have hsW : HasType env ctx scrut sTyW :=
      .conv hs (reduces_to_defEq (whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ h2))
    cases sTyW with
    | empty ls =>
      unstepF lm r3 hr3 rem3 h3 h ← h
      have hty := okFuel_ok h; subst hty
      exact .elimEmpty hsW ((ih r2 (by omega)).2.2.2.2.2.2.2.1 (ctx.push (.empty ls)) motive lm ⟨r3, hr3⟩ h3)
    | _ => cases h
  | sum a b =>
    unstepF l1 r1 hr1 rem1 h1 h ← h
    unstepF l2 r2 hr2 rem2 h2 h ← h
    have hty := okFuel_ok h; subst hty
    exact .sum ((ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx a l1 ⟨r1, hr1⟩ h1)
               ((ih r1 (by omega)).2.2.2.2.2.2.2.1 ctx b l2 ⟨r2, hr2⟩ h2)
  | inl a b x =>
    unstepF l1 r1 hr1 rem1 h1 h ← h
    unstepF l2 r2 hr2 rem2 h2 h ← h
    have ha := (ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx a l1 ⟨r1, hr1⟩ h1
    have hb := (ih r1 (by omega)).2.2.2.2.2.2.2.1 ctx b l2 ⟨r2, hr2⟩ h2
    unstepF _v r3 hr3 rem3 h3 h ← h
    have hx := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ctx x a ⟨r3, hr3⟩ ha.isType h3
    have hty := okFuel_ok h; subst hty
    exact .inl ha hb hx
  | inr a b y =>
    unstepF l1 r1 hr1 rem1 h1 h ← h
    unstepF l2 r2 hr2 rem2 h2 h ← h
    have ha := (ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx a l1 ⟨r1, hr1⟩ h1
    have hb := (ih r1 (by omega)).2.2.2.2.2.2.2.1 ctx b l2 ⟨r2, hr2⟩ h2
    unstepF _v r3 hr3 rem3 h3 h ← h
    have hy := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ctx y b ⟨r3, hr3⟩ hb.isType h3
    have hty := okFuel_ok h; subst hty
    exact .inr ha hb hy
  | case motive caseL caseR scrut =>
    unstepF sTy r1 hr1 rem1 h1 h ← h
    unstepF sTyW r2 hr2 rem2 h2 h ← h
    have hs := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx scrut sTy ⟨r1, hr1⟩ h1
    have hsW : HasType env ctx scrut sTyW :=
      .conv hs (reduces_to_defEq (whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ h2))
    cases sTyW with
    | sum lTy rTy =>
      obtain ⟨_, hsumT⟩ := isType_of_ne_sort (M.validity hsW) (fun _ hc => by cases hc)
      obtain ⟨_, _, hlT, hrT, _⟩ := hasType_inv hsumT
      unstepF lm r3 hr3 rem3 h3 h ← h
      have hm := (ih r2 (by omega)).2.2.2.2.2.2.2.1 (ctx.push (.sum lTy rTy)) motive lm ⟨r3, hr3⟩ h3
      have hmlT : HasType env (ctx.push lTy)
          (subst (lift motive 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) (.sort lm) := by
        have hinl : HasType env (ctx.push lTy) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))
            (lift (.sum lTy rTy) 1 0) :=
          .inl (by simpa [lift] using M.weaken (M.ext1 ctx lTy) hlT)
               (by simpa [lift] using M.weaken (M.ext1 ctx lTy) hrT)
               (hasType_var0 ctx lTy)
        have hmw := M.weakenUnder1 (M.ext1 ctx lTy) hm
        simpa [subst, substAt, lift] using M.substHasType hmw hinl
      unstepF _v r4 hr4 rem4 h4 h ← h
      have hcl := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 (ctx.push lTy) caseL _ ⟨r4, hr4⟩ hmlT.isType h4
      have hmrT : HasType env (ctx.push rTy)
          (subst (lift motive 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) (.sort lm) := by
        have hinr : HasType env (ctx.push rTy) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))
            (lift (.sum lTy rTy) 1 0) :=
          .inr (by simpa [lift] using M.weaken (M.ext1 ctx rTy) hlT)
               (by simpa [lift] using M.weaken (M.ext1 ctx rTy) hrT)
               (hasType_var0 ctx rTy)
        have hmw := M.weakenUnder1 (M.ext1 ctx rTy) hm
        simpa [subst, substAt, lift] using M.substHasType hmw hinr
      unstepF _v r5 hr5 rem5 h5 h ← h
      have hcr := (ih r4 (by omega)).2.2.2.2.2.2.2.2.1 (ctx.push rTy) caseR _ ⟨r5, hr5⟩ hmrT.isType h5
      have hty := okFuel_ok h; subst hty
      exact .case hsW hm hcl hcr
    | _ => cases h
  | nat => have hty := okFuel_ok h; subst hty; exact .nat
  | zero => have hty := okFuel_ok h; subst hty; exact .zero
  | natLit _ => have hty := okFuel_ok h; subst hty; exact .natLit
  | succ n =>
    unstepF _v r1 hr1 rem1 h1 h ← h
    have hty := okFuel_ok h; subst hty
    exact .succ ((ih fuel' (by omega)).2.2.2.2.2.2.2.2.1 ctx n .nat ⟨r1, hr1⟩ HasType.nat.isType h1)
  | elimNat motive base step scrut =>
    unstepF lm r1 hr1 rem1 h1 h ← h
    have hm := (ih fuel' (by omega)).2.2.2.2.2.2.2.1 (ctx.push .nat) motive lm ⟨r1, hr1⟩ h1
    have hbT : HasType env ctx (subst motive .zero) (.sort lm) := by
      simpa [subst, substAt] using M.substHasType hm .zero
    unstepF _v r2 hr2 rem2 h2 h ← h
    have hb := (ih r1 (by omega)).2.2.2.2.2.2.2.2.1 ctx base (subst motive .zero) ⟨r2, hr2⟩ hbT.isType h2
    have hstT : HasType env ((ctx.push .nat).push motive)
        (subst (lift motive 2 1) (.succ (.var 1))) (.sort lm) := by
      have hsucc : HasType env ((ctx.push .nat).push motive) (.succ (.var 1)) (lift .nat 2 0) :=
        .succ (by simpa [lift] using hasType_var1 ctx .nat motive)
      have hmw := M.weakenUnder1 (M.ext2 ctx .nat motive) hm
      simpa [subst, substAt, lift] using M.substHasType hmw hsucc
    unstepF _v r3 hr3 rem3 h3 h ← h
    have hst := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ((ctx.push .nat).push motive) step _ ⟨r3, hr3⟩ hstT.isType h3
    unstepF _v r4 hr4 rem4 h4 h ← h
    have hs := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 ctx scrut .nat ⟨r4, hr4⟩ HasType.nat.isType h4
    have hty := okFuel_ok h; subst hty
    exact .elimNat hm hb hst hs
  | id t lhs rhs =>
    unstepF l r1 hr1 rem1 h1 h ← h
    have ht := (ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx t l ⟨r1, hr1⟩ h1
    unstepF _v r2 hr2 rem2 h2 h ← h
    have hl := (ih r1 (by omega)).2.2.2.2.2.2.2.2.1 ctx lhs t ⟨r2, hr2⟩ ht.isType h2
    unstepF _v r3 hr3 rem3 h3 h ← h
    have hr := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ctx rhs t ⟨r3, hr3⟩ ht.isType h3
    have hty := okFuel_ok h; subst hty
    exact .id ht hl hr
  | refl t a =>
    unstepF l r1 hr1 rem1 h1 h ← h
    have ht := (ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx t l ⟨r1, hr1⟩ h1
    unstepF _v r2 hr2 rem2 h2 h ← h
    have ha := (ih r1 (by omega)).2.2.2.2.2.2.2.2.1 ctx a t ⟨r2, hr2⟩ ht.isType h2
    have hty := okFuel_ok h; subst hty
    exact .refl ht ha
  | j motive base eq =>
    unstepF eqTy r1 hr1 rem1 h1 h ← h
    unstepF eqTyW r2 hr2 rem2 h2 h ← h
    have heq := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx eq eqTy ⟨r1, hr1⟩ h1
    have heqW : HasType env ctx eq eqTyW :=
      .conv heq (reduces_to_defEq (whnf_sound env true r1 eqTy eqTyW ⟨r2, hr2⟩ h2))
    cases eqTyW with
    | id aTy lhs rhs =>
      obtain ⟨_, hidT⟩ := isType_of_ne_sort (M.validity heqW) (fun _ hc => by cases hc)
      obtain ⟨_, haT, hlT, _, _⟩ := hasType_inv hidT
      unstepF lm r3 hr3 rem3 h3 h ← h
      have hm := (ih r2 (by omega)).2.2.2.2.2.2.2.1
        ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0))) motive lm ⟨r3, hr3⟩ h3
      have hbaseT : HasType env ctx (subst2 motive lhs (.refl aTy lhs)) (.sort lm) := by
        have hsubId : subst (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) lhs = .id aTy lhs lhs := by
          have haS : subst (lift aTy 1 0) lhs = aTy := M.substLift1 haT
          have hlS : subst (lift lhs 1 0) lhs = lhs := M.substLift1 hlT
          simp only [subst, substAt, beq_self_eq_true, ↓reduceIte, lift_zero] at haS hlS ⊢
          rw [haS, hlS]
        have hrefl : HasType env ctx (.refl aTy lhs) (subst (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)) lhs) := by
          rw [hsubId]; exact .refl haT hlT
        simpa [subst2, subst, substAt] using M.subst2HasType hm hlT hrefl
      unstepF _v r4 hr4 rem4 h4 h ← h
      have hbase := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 ctx base _ ⟨r4, hr4⟩ hbaseT.isType h4
      have hty := okFuel_ok h; subst hty
      exact .j heqW hm hbase
    | _ => cases h
  | sEq t lhs rhs =>
    unstepF l r1 hr1 rem1 h1 h ← h
    have ht := (ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx t l ⟨r1, hr1⟩ h1
    unstepF _v r2 hr2 rem2 h2 h ← h
    have hl := (ih r1 (by omega)).2.2.2.2.2.2.2.2.1 ctx lhs t ⟨r2, hr2⟩ ht.isType h2
    unstepF _v r3 hr3 rem3 h3 h ← h
    have hr := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ctx rhs t ⟨r3, hr3⟩ ht.isType h3
    have hty := okFuel_ok h; subst hty
    exact .sEq ht hl hr
  | sRefl t a =>
    unstepF l r1 hr1 rem1 h1 h ← h
    have ht := (ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx t l ⟨r1, hr1⟩ h1
    unstepF _v r2 hr2 rem2 h2 h ← h
    have ha := (ih r1 (by omega)).2.2.2.2.2.2.2.2.1 ctx a t ⟨r2, hr2⟩ ht.isType h2
    have hty := okFuel_ok h; subst hty
    exact .sRefl ht ha
  | sEmpty l => have hty := okFuel_ok h; subst hty; exact .sEmpty
  | elimSEmpty motive scrut =>
    unstepF sTy r1 hr1 rem1 h1 h ← h
    unstepF sTyW r2 hr2 rem2 h2 h ← h
    have hs := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx scrut sTy ⟨r1, hr1⟩ h1
    have hsW : HasType env ctx scrut sTyW :=
      .conv hs (reduces_to_defEq (whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ h2))
    cases sTyW with
    | sEmpty ls =>
      unstepF lm r3 hr3 rem3 h3 h ← h
      have hty := okFuel_ok h; subst hty
      exact .elimSEmpty hsW ((ih r2 (by omega)).2.2.2.2.2.2.2.1 (ctx.push (.sEmpty ls)) motive lm ⟨r3, hr3⟩ h3)
    | _ => cases h
  | squash t =>
    unstepF l r1 hr1 rem1 h1 h ← h
    have hty := okFuel_ok h; subst hty
    exact .squash ((ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx t l ⟨r1, hr1⟩ h1)
  | mkSquash t a =>
    unstepF l r1 hr1 rem1 h1 h ← h
    have ht := (ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx t l ⟨r1, hr1⟩ h1
    unstepF _v r2 hr2 rem2 h2 h ← h
    have ha := (ih r1 (by omega)).2.2.2.2.2.2.2.2.1 ctx a t ⟨r2, hr2⟩ ht.isType h2
    have hty := okFuel_ok h; subst hty
    exact .mkSquash ht ha
  | elimSquash motive case scrut =>
    unstepF sTy r1 hr1 rem1 h1 h ← h
    unstepF sTyW r2 hr2 rem2 h2 h ← h
    have hs := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx scrut sTy ⟨r1, hr1⟩ h1
    have hsW : HasType env ctx scrut sTyW :=
      .conv hs (reduces_to_defEq (whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ h2))
    cases sTyW with
    | squash srcTy =>
      obtain ⟨_, hsqT⟩ := isType_of_ne_sort (M.validity hsW) (fun _ hc => by cases hc)
      obtain ⟨_, hsrcT, _⟩ := hasType_inv hsqT
      unstepF lm r3 hr3 rem3 h3 h ← h
      have hm := (ih r2 (by omega)).2.2.2.2.2.2.2.1 (ctx.push (.squash srcTy)) motive lm ⟨r3, hr3⟩ h3
      have hcaseT : HasType env (ctx.push srcTy)
          (.squash (subst (lift motive 1 1) (.mkSquash (lift srcTy 1 0) (.var 0)))) (.sort lm) := by
        have hpk : HasType env (ctx.push srcTy) (.mkSquash (lift srcTy 1 0) (.var 0))
            (lift (.squash srcTy) 1 0) :=
          .mkSquash (by simpa [lift] using M.weaken (M.ext1 ctx srcTy) hsrcT) (hasType_var0 ctx srcTy)
        have hmw := M.weakenUnder1 (M.ext1 ctx srcTy) hm
        exact .squash (by simpa [subst, substAt, lift] using M.substHasType hmw hpk)
      unstepF _v r4 hr4 rem4 h4 h ← h
      have hc := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 (ctx.push srcTy) case _ ⟨r4, hr4⟩ hcaseT.isType h4
      have hty := okFuel_ok h; subst hty
      exact .elimSquash hsW hm hc
    | _ => cases h
  | unsquashEmpty scrut =>
    unstepF sTy r1 hr1 rem1 h1 h ← h
    unstepF sTyW r2 hr2 rem2 h2 h ← h
    have hs := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx scrut sTy ⟨r1, hr1⟩ h1
    have hsW : HasType env ctx scrut sTyW :=
      .conv hs (reduces_to_defEq (whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ h2))
    cases sTyW with
    | squash inner =>
      unstepF innerW r3 hr3 rem3 h3 h ← h
      have hsE : HasType env ctx scrut (.squash innerW) :=
        .conv hsW (.congSquash (reduces_to_defEq (whnf_sound env true r2 inner innerW ⟨r3, hr3⟩ h3)))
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
    exact .w ((ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx shape l1 ⟨r1, hr1⟩ h1)
             ((ih r1 (by omega)).2.2.2.2.2.2.2.1 (ctx.push shape) pos l2 ⟨r2, hr2⟩ h2)
  | sup shape pos a f =>
    unstepF l1 r1 hr1 rem1 h1 h ← h
    unstepF l2 r2 hr2 rem2 h2 h ← h
    have hsh := (ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx shape l1 ⟨r1, hr1⟩ h1
    have hp := (ih r1 (by omega)).2.2.2.2.2.2.2.1 (ctx.push shape) pos l2 ⟨r2, hr2⟩ h2
    unstepF _v r3 hr3 rem3 h3 h ← h
    have ha := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ctx a shape ⟨r3, hr3⟩ hsh.isType h3
    have hfExpT : HasType env ctx (.pi (subst pos a) (lift (.w shape pos) 1 0))
        (.sort (max l2 (max l1 l2))) :=
      .pi (by simpa [subst, substAt] using M.substHasType hp ha)
          (by simpa [lift] using M.weaken (M.ext1 ctx (subst pos a)) (.w hsh hp))
    unstepF _v r4 hr4 rem4 h4 h ← h
    have hf := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 ctx f _ ⟨r4, hr4⟩ hfExpT.isType h4
    have hty := okFuel_ok h; subst hty
    exact .sup hsh hp ha hf
  | elimW motive step scrut =>
    unstepF sTy r1 hr1 rem1 h1 h ← h
    unstepF sTyW r2 hr2 rem2 h2 h ← h
    have hs := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx scrut sTy ⟨r1, hr1⟩ h1
    have hsW : HasType env ctx scrut sTyW :=
      .conv hs (reduces_to_defEq (whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ h2))
    cases sTyW with
    | w shape pos =>
      obtain ⟨_, hwt⟩ := isType_of_ne_sort (M.validity hsW) (fun _ hc => by cases hc)
      obtain ⟨l1, l2, hshT, hpT, _⟩ := hasType_inv hwt
      unstepF lm r3 hr3 rem3 h3 h ← h
      have hm := (ih r2 (by omega)).2.2.2.2.2.2.2.1 (ctx.push (.w shape pos)) motive lm ⟨r3, hr3⟩ h3
      let fTy := Expr.pi pos (lift (.w shape pos) 2 0)
      let ihTy := Expr.pi (lift pos 1 0) (subst (lift motive 3 1) (.app (.var 1) (.var 0)))
      let ctx3 := ((ctx.push shape).push fTy).push ihTy
      have hstT : HasType env ctx3
          (subst (lift motive 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) (.sort lm) := by
        have hvar2 : HasType env ctx3 (.var 2) (lift shape 3 0) :=
          hasType_var2 ctx shape fTy ihTy
        have hvar1 : HasType env ctx3 (.var 1)
            (.pi (subst (lift pos 3 1) (.var 2)) (lift (.w (lift shape 3 0) (lift pos 3 1)) 1 0)) := by
          have hv : HasType env ctx3 (.var 1)
              (.pi (lift pos 2 0) (lift (lift (.w shape pos) 2 0) 2 1)) :=
            hasType_var1_of3 (env := env) ctx shape fTy ihTy
          have hsubP : subst (lift pos 3 1) (.var 2) = lift pos 2 0 := M.substLift3Var2 hpT
          have hlc : lift (lift (.w shape pos) 2 0) 2 1 = lift (lift (.w shape pos) 3 0) 1 0 :=
            M.liftComposeW hwt
          rw [hlc] at hv
          rw [hsubP]
          exact hv
        have hsup : HasType env ctx3 (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))
            (lift (.w shape pos) 3 0) := by
          have hraw := HasType.sup
            (by simpa [lift] using M.weaken (M.ext3 ctx shape fTy ihTy) hshT)
            (by simpa [lift] using M.weakenUnder1 (M.ext3 ctx shape fTy ihTy) hpT)
            hvar2 hvar1
          simpa [lift] using hraw
        have hmw := M.weakenUnder1 (M.ext3 ctx shape fTy ihTy) hm
        simpa [subst, substAt, lift] using M.substHasType hmw hsup
      unstepF _v r4 hr4 rem4 h4 h ← h
      have hst := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 ctx3 step _ ⟨r4, hr4⟩ hstT.isType h4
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
        exact .wf hlne
          ((ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx shape sl ⟨r1, hr1⟩ h1)
          ((ih r1 (by omega)).2.2.2.2.2.2.2.2.1 (ctx.push shape) arity .nat ⟨r2, hr2⟩ HasType.nat.isType h2)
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
        have hsh := (ih fuel' (by omega)).2.2.2.2.2.2.2.1 ctx shape sl ⟨r1, hr1⟩ h1
        unstepF _v r2 hr2 rem2 h2 h ← h
        have har := (ih r1 (by omega)).2.2.2.2.2.2.2.2.1 (ctx.push shape) arity .nat ⟨r2, hr2⟩ HasType.nat.isType h2
        unstepF _v r3 hr3 rem3 h3 h ← h
        have ha := (ih r2 (by omega)).2.2.2.2.2.2.2.2.1 ctx a shape ⟨r3, hr3⟩ hsh.isType h3
        have hcsExpT : HasType env ctx (mkVec sl (.wf sl shape arity) (subst arity a)) (.sort sl) :=
          M.hasType_mkVec hlne (.wf hlne hsh har) (by simpa [subst, substAt] using M.substHasType har ha)
        unstepF _v r4 hr4 rem4 h4 h ← h
        have hcs := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 ctx cs _ ⟨r4, hr4⟩ hcsExpT.isType h4
        have hty := okFuel_ok h; subst hty
        exact .supf hlne hsh har ha hcs
      · have hne : (sl != l) = true := bne_iff_ne.mpr hsl
        simp only [hne, ↓reduceIte] at h; cases h
  | elimWf motive step scrut =>
    unstepF sTy r1 hr1 rem1 h1 h ← h
    unstepF sTyW r2 hr2 rem2 h2 h ← h
    have hs := (ih fuel' (by omega)).2.2.2.2.2.2.2.2.2 ctx scrut sTy ⟨r1, hr1⟩ h1
    have hsW : HasType env ctx scrut sTyW :=
      .conv hs (reduces_to_defEq (whnf_sound env true r1 sTy sTyW ⟨r2, hr2⟩ h2))
    cases sTyW with
    | wf l shape arity =>
      obtain ⟨_, hwt⟩ := isType_of_ne_sort (M.validity hsW) (fun _ hc => by cases hc)
      obtain ⟨hlne, hshT, harT, _⟩ := hasType_inv hwt
      unstepF lm r3 hr3 rem3 h3 h ← h
      have hm := (ih r2 (by omega)).2.2.2.2.2.2.2.1 (ctx.push (.wf l shape arity)) motive lm ⟨r3, hr3⟩ h3
      let wfTy := Expr.wf l shape arity
      let csTy := mkVec l (lift wfTy 1 0) arity
      let ihTy := Expr.pi (mkFin (lift arity 1 0))
        (subst (lift motive 3 1) (mkNth l (lift wfTy 3 0) (lift arity 2 0) (.var 1) (.var 0)))
      let ctx3 := ((ctx.push shape).push csTy).push ihTy
      have hstT : HasType env ctx3
          (subst (lift motive 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) (.sort lm) := by
        have hliftMkVec : ∀ (e n : Expr),
            lift (mkVec l (lift e 1 0) n) 2 0 =
            .elimNat (.sort l) (.unit l) (.sigma (lift (lift (lift e 1 0) 2 0) 2 2) (.var 1)) (lift n 2 0) := by
          intro e n; rfl
        have hvar2 : HasType env ctx3 (.var 2) (lift shape 3 0) :=
          hasType_var2 ctx shape csTy ihTy
        have hvar1 : HasType env ctx3 (.var 1)
            (mkVec l (.wf l (lift shape 3 0) (lift arity 3 1)) (subst (lift arity 3 1) (.var 2))) := by
          have hv : HasType env ctx3 (.var 1)
              (.elimNat (.sort l) (.unit l)
                (.sigma (lift (lift (lift wfTy 1 0) 2 0) 2 2) (.var 1)) (lift arity 2 0)) :=
            hasType_var1_of3 (env := env) ctx shape csTy ihTy
          have hlc : lift (lift (lift wfTy 1 0) 2 0) 2 2 = lift (lift wfTy 3 0) 2 0 :=
            M.liftComposeWf hwt
          have hsubAr : subst (lift arity 3 1) (.var 2) = lift arity 2 0 := M.substLift3Var2 harT
          rw [hlc] at hv
          rw [hsubAr]
          exact hv
        have hsupf : HasType env ctx3 (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))
            (lift wfTy 3 0) := by
          have hraw := HasType.supf hlne
            (by simpa [lift] using M.weaken (M.ext3 ctx shape csTy ihTy) hshT)
            (by simpa [lift] using M.weakenUnder1 (M.ext3 ctx shape csTy ihTy) harT)
            hvar2 hvar1
          simpa [wfTy, lift] using hraw
        have hmw := M.weakenUnder1 (M.ext3 ctx shape csTy ihTy) hm
        simpa [subst, substAt, lift] using M.substHasType hmw hsupf
      unstepF _v r4 hr4 rem4 h4 h ← h
      have hst := (ih r3 (by omega)).2.2.2.2.2.2.2.2.1 ctx3 step _ ⟨r4, hr4⟩ hstT.isType h4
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
        fun _ _ _ _ h => by simp [inferSort] at h,
        fun _ _ _ _ _ h => by simp [check] at h,
        fun _ _ _ _ h => by simp [infer] at h⟩
    | succ fuel' =>
      refine ⟨
        step_isDefEqTy M ih,
        step_isDefEq M ih,
        step_tryMeetBeforeEta M ih,
        step_tryMeetLoop M ih,
        step_reduceForEq M ih,
        step_reduceLoop M ih,
        step_eqNeutral M ih,
        step_inferSort ih,
        step_check M ih,
        step_infer M ih⟩

-- ============================================================================
-- Section 5: Headline soundness theorems & `NatLit`-free corollaries
-- ============================================================================

/-- Executable `isDefEqTy` is sound relative to declarative `DefEq`. -/
theorem isDefEqTy_sound {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {a b : Expr}
    {fuel : Nat} {rem : { r : Nat // r ≤ fuel }}
    (ha : IsType env ctx a) (hb : IsType env ctx b)
    (h : isDefEqTy env ctx a b fuel = .ok (true, rem)) :
    DefEq env ctx a b :=
  (soundAt_all M fuel).1 ctx a b rem ha hb h

/-- Executable `isDefEq` is sound relative to declarative `DefEq`. -/
theorem isDefEq_sound {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {a b ty : Expr}
    {fuel : Nat} {rem : { r : Nat // r ≤ fuel }}
    (ha : HasType env ctx a ty) (hb : HasType env ctx b ty)
    (h : isDefEq env ctx a b ty fuel = .ok (true, rem)) :
    DefEq env ctx a b :=
  (soundAt_all M fuel).2.1 ctx a b ty rem ha hb h

/-- Executable `eqNeutral` is sound relative to declarative `DefEq` and `HasType`. -/
theorem eqNeutral_sound {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {a b ty : Expr}
    {fuel : Nat} {rem : { r : Nat // r ≤ fuel }}
    (ha : IsType env ctx a) (hb : IsType env ctx b)
    (h : eqNeutral env ctx a b fuel = .ok (some ty, rem)) :
    DefEq env ctx a b ∧ HasType env ctx a ty ∧ HasType env ctx b ty :=
  (soundAt_all M fuel).2.2.2.2.2.2.1 ctx a b ty rem ha hb h

/-- Executable `inferSort` is sound relative to declarative `HasType`. -/
theorem inferSort_sound {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {e : Expr}
    {l : Level} {fuel : Nat} {rem : { r : Nat // r ≤ fuel }}
    (h : inferSort env ctx e fuel = .ok (l, rem)) :
    HasType env ctx e (.sort l) :=
  (soundAt_all M fuel).2.2.2.2.2.2.2.1 ctx e l rem h

/-- Executable `check` is sound relative to declarative `HasType`. -/
theorem check_sound {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {e expected : Expr}
    {fuel : Nat} {rem : { r : Nat // r ≤ fuel }}
    (hexp : IsType env ctx expected)
    (h : check env ctx e expected fuel = .ok ((), rem)) :
    HasType env ctx e expected :=
  (soundAt_all M fuel).2.2.2.2.2.2.2.2.1 ctx e expected rem hexp h

/-- Executable `infer` is sound relative to declarative `HasType`. -/
theorem infer_sound {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {e ty : Expr}
    {fuel : Nat} {rem : { r : Nat // r ≤ fuel }}
    (h : infer env ctx e fuel = .ok (ty, rem)) :
    HasType env ctx e ty :=
  (soundAt_all M fuel).2.2.2.2.2.2.2.2.2 ctx e ty rem h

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
    have hty := inferSort_sound M hs
    refine ⟨⟨l, hty⟩, fun b hb => ?_⟩
    rw [hb] at h
    dsimp only at h
    cases hc : check env #[] b d.ty r1 with
    | error err => rw [hc] at h; cases h
    | ok u =>
      rcases u with ⟨⟨⟩, rem⟩
      exact check_sound M hty.isType hc

/-- End-to-end corollary: any term inferred by executable `K0` desugars to a
    `NatLit`-free typing derivation in `Declarative`. -/
theorem infer_desugar_sound {env : Env} (M : SoundnessMeta env) {ctx : Ctx} {e ty : Expr}
    {fuel : Nat} {rem : { r : Nat // r ≤ fuel }}
    (h : infer env ctx e fuel = .ok (ty, rem)) :
    HasType (desugarEnv env) (desugarCtx ctx) (desugar e) (desugar ty) ∧
    NatLitFree (desugar e) ∧ NatLitFree (desugar ty) :=
  ⟨desugar_hasType (infer_sound M h), desugar_natLitFree e, desugar_natLitFree ty⟩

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

end CoreKernel.Spec
