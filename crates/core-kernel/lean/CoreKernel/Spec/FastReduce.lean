import CoreKernel.Reduce
import CoreKernel.FastReduce
import CoreKernel.Spec.FastSubst

/-!
Soundness of arena-backed, memoized `whnfFast`, `deltaHeadFast`, and `unfoldHeadOnceFast`
(`CoreKernel/FastReduce.lean`) against the reference `whnf`, `deltaHead`, and `unfoldHeadOnce`
(`CoreKernel/Reduce.lean`).

Key theorem:
  `whnfFast_spec`: every result `(a', w, m')` of `whnfFast` preserves `Arena.WF`, `Arena.Extends`,
  and `WhnfMemoInv`, and witnesses `∃ f r, whnf (a.decodeEnv env) (a.decode e) ud f = .ok (a'.decode w, r)`.

This lets BOTH `SoundnessMeta` (unconditional type-theoretic soundness) and `SemEnvWF`
(bounded-level consistency) reuse their existing `whnf`/`unfoldHeadOnce` theorems directly,
with zero edits to existing `CoreKernel/Spec/*` files.
-/

namespace CoreKernel.Spec

open CoreKernel Arena

abbrev FuelRem (f : Nat) := { r : Nat // r ≤ f }

abbrev declInBounds (d : FastDecl) (sz : Nat) : Prop :=
  d.ty.toNat < sz ∧ ∀ b, d.body = some b → b.toNat < sz

private theorem bind_ok_inv {α β : Type} {m : Except Error α} {f : α → Except Error β} {y : β}
    (h : (m >>= f) = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m with
  | error e => simp [bind, Except.bind] at h
  | ok x => exact ⟨x, rfl, h⟩

-- ============================================================================
-- Section 1: `FastEnvWF` and `decodeEnv` helpers
-- ============================================================================

/-- Every visible stored declaration in `env` (`0..env.size`) has all its `NodeId`s in bounds of `a`. -/
def FastEnvWF (a : Arena) (env : FastEnv) : Prop :=
  ∀ (i : Nat) (hi : i < env.size) (d : FastDecl),
    env.slots[i]'(Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)) = some d → declInBounds d a.size

theorem fastEnvWF_extends {a a' : Arena} {env : FastEnv}
    (hext : a.Extends a') (h : FastEnvWF a env) : FastEnvWF a' env := by
  intro i hi d hd
  have hb := h i hi d hd
  exact ⟨Nat.lt_of_lt_of_le hb.1 hext.sizeLe,
    fun b hbd => Nat.lt_of_lt_of_le (hb.2 b hbd) hext.sizeLe⟩

theorem decodeEnv_extends {a a' : Arena} {env : FastEnv}
    (hext : a.Extends a') (h : FastEnvWF a env) :
    a'.decodeEnv env = a.decodeEnv env := by
  unfold Arena.decodeEnv
  congr 1
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_map, Array.getElem_extract, Nat.zero_add]
    have hi : i < env.size := by
      simp only [Array.size_map, Array.size_extract, Nat.sub_zero] at hi1
      have hle : env.size ≤ env.slots.size := Nat.min_le_right _ _
      omega
    cases hd : env.slots[i]'(Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)) with
    | none => rfl
    | some d =>
      simp only [Option.map_some]
      congr 1
      have hb := h i hi d hd
      exact decodeDecl_extends hext d hb.1 hb.2

theorem decodeEnv_get (a : Arena) (env : FastEnv) (id : UInt32) :
    (a.decodeEnv env).get id = (env.get id).map a.decodeDecl := by
  unfold Env.get FastEnv.get Arena.decodeEnv
  have hsz : ((env.slots.extract 0 env.size).map (fun s => s.map a.decodeDecl)).size = env.size := by
    simp only [Array.size_map, Array.size_extract, Nat.sub_zero]
    exact Nat.min_eq_left (Nat.min_le_right _ _)
  by_cases h : id.toNat < env.size
  · have h1 : id.toNat < ((env.slots.extract 0 env.size).map (fun s => s.map a.decodeDecl)).size := by
      rw [hsz]; exact h
    simp only [h, h1, ↓reduceDIte, Array.getElem_map, Array.getElem_extract, Nat.zero_add]
  · have h1 : ¬ (id.toNat < ((env.slots.extract 0 env.size).map (fun s => s.map a.decodeDecl)).size) := by
      rw [hsz]; exact h
    simp only [h, h1, ↓reduceDIte, Option.map_none]

theorem decodeEnv_body (a : Arena) (env : FastEnv) (id : UInt32) :
    (a.decodeEnv env).body id = (env.body id).map (fun b => a.decode b.toNat) := by
  unfold Env.body FastEnv.body
  rw [decodeEnv_get]
  cases env.get id with
  | none => rfl
  | some d =>
    simp only [Option.map_some, Option.bind_some, Arena.decodeDecl]

theorem fastEnvWF_body_lt {a : Arena} {env : FastEnv} {id : UInt32} {b : NodeId}
    (h : FastEnvWF a env) (hb : env.body id = some b) : b.toNat < a.size := by
  unfold FastEnv.body FastEnv.get at hb
  dsimp only at hb
  split at hb
  · rename_i hi
    cases hd : env.slots[id.toNat]'(Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)) with
    | none => rw [hd] at hb; simp at hb
    | some d =>
      rw [hd] at hb; simp at hb
      exact (h id.toNat hi d hd).2 b hb
  · simp at hb

theorem fastEnvWF_get_bounds {a : Arena} {env : FastEnv} {id : UInt32} {d : FastDecl}
    (h : FastEnvWF a env) (hg : env.get id = some d) : declInBounds d a.size := by
  unfold FastEnv.get at hg
  dsimp only at hg
  split at hg
  · rename_i hi; exact h id.toNat hi d hg
  · cases hg

-- ============================================================================
-- Section 2: `whnf` Fuel Monotonicity, Determinism, Idempotence, and `WhnfSim`
-- ============================================================================

private theorem liftRes_ok_inv {α : Type} {f1 f2 : Nat} {h : f1 ≤ f2}
    {res : FuelRes α f1} {x : α} {r : FuelRem f2}
    (hok : liftRes (h := h) res = .ok (x, r)) :
    ∃ r0 : FuelRem f1, res = .ok (x, r0) ∧ r.val = r0.val := by
  unfold liftRes at hok
  cases res with
  | error e => cases hok
  | ok p =>
    rcases p with ⟨x0, r0⟩
    simp only [Except.ok.injEq, Prod.mk.injEq] at hok
    rcases hok with ⟨rfl, hr⟩
    refine ⟨r0, rfl, ?_⟩
    exact congrArg Subtype.val hr.symm

/-- Fuel monotonicity of reference `whnf` with exact remaining-fuel surplus preservation. -/
theorem whnf_fuel_mono :
    ∀ (f1 : Nat) {env : Env} {e w : Expr} {ud : Bool} {f2 : Nat} {r1 : FuelRem f1},
      whnf env e ud f1 = .ok (w, r1) → f1 ≤ f2 →
      ∃ r2 : FuelRem f2, whnf env e ud f2 = .ok (w, r2) ∧ r1.val + (f2 - f1) ≤ r2.val := by
  intro f1
  induction f1 using Nat.strongRecOn with
  | ind f1 ih =>
    intro env e w ud f2 r1 h hle
    rcases r1 with ⟨r1v, hr1⟩
    cases f1 with
    | zero => unfold whnf at h; cases h
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        have hle' : f1' ≤ f2' := by omega
        -- Local helper for recursive `liftRes (whnf env next ud rv)` steps
        have stepRec : ∀ {next : Expr} {rv1 rv2 : Nat} {hv1 : rv1 ≤ f1'} {hv2 : rv2 ≤ f2'},
            rv1 + (f2' - f1') ≤ rv2 →
            liftRes (h := by omega) (whnf env next ud rv1) = .ok (w, ⟨r1v, hr1⟩) →
            ∃ r2 : FuelRem (f2' + 1),
              liftRes (h := by omega) (whnf env next ud rv2) = .ok (w, r2) ∧
              r1v + (f2' + 1 - (f1' + 1)) ≤ r2.val := by
          intro next rv1 rv2 hv1 hv2 hleR hL
          obtain ⟨⟨r0v, hr0v⟩, h0, hrv⟩ := liftRes_ok_inv hL
          obtain ⟨⟨r2v, hr2v⟩, h2, hr2⟩ := ih rv1 (by omega) (f2 := rv2) h0 (by omega)
          exact ⟨⟨r2v, by omega⟩, by unfold liftRes; rw [h2], by dsimp only at *; omega⟩
        -- Local helper for `okFuel res rv` returns
        have stepOk : ∀ {res : Expr} {rv1 rv2 : Nat} {hv1 : rv1 ≤ f1' + 1} {hv2 : rv2 ≤ f2' + 1},
            rv1 + (f2' - f1') ≤ rv2 →
            okFuel res rv1 hv1 = .ok (w, ⟨r1v, hr1⟩) →
            ∃ r2 : FuelRem (f2' + 1),
              okFuel res rv2 hv2 = .ok (w, r2) ∧
              r1v + (f2' + 1 - (f1' + 1)) ≤ r2.val := by
          intro res rv1 rv2 hv1 hv2 hleR hO
          simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at hO
          rcases hO with ⟨rfl, hr⟩
          have hrv : r1v = rv1 := congrArg Subtype.val hr.symm
          exact ⟨⟨rv2, hv2⟩, rfl, by dsimp only; omega⟩
        unfold whnf at h ⊢
        cases e with
        | const id =>
          dsimp only at h ⊢
          cases ud
          · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
            exact stepOk (by omega) h
          · simp only [↓reduceIte] at h ⊢
            cases hbd : env.body id with
            | none => rw [hbd] at h; exact stepOk (by omega) h
            | some b => rw [hbd] at h; exact stepRec (hv1 := Nat.le_refl _) (hv2 := Nat.le_refl _) (by omega) h
        | app fun_ arg =>
          dsimp only at h ⊢
          cases hw : whnf env fun_ ud f1' with
          | error err => rw [hw] at h; cases h
          | ok p =>
            rcases p with ⟨f, ⟨rfv, hrf⟩⟩
            rw [hw] at h; dsimp only at h
            obtain ⟨⟨rf2v, hrf2v⟩, hw2, hrf2⟩ := ih f1' (by omega) hw hle'
            rw [hw2]; dsimp only
            cases f with
            | lam dom body => exact stepRec (hv1 := hrf) (hv2 := hrf2v) hrf2 h
            | _ => exact stepOk hrf2 h
        | fst p =>
          dsimp only at h ⊢
          cases hw : whnf env p ud f1' with
          | error err => rw [hw] at h; cases h
          | ok pr =>
            rcases pr with ⟨pw, ⟨rfv, hrf⟩⟩
            rw [hw] at h; dsimp only at h
            obtain ⟨⟨rf2v, hrf2v⟩, hw2, hrf2⟩ := ih f1' (by omega) hw hle'
            rw [hw2]; dsimp only
            cases pw with
            | pair _ _ a _ => exact stepRec (hv1 := hrf) (hv2 := hrf2v) hrf2 h
            | _ => exact stepOk hrf2 h
        | snd p =>
          dsimp only at h ⊢
          cases hw : whnf env p ud f1' with
          | error err => rw [hw] at h; cases h
          | ok pr =>
            rcases pr with ⟨pw, ⟨rfv, hrf⟩⟩
            rw [hw] at h; dsimp only at h
            obtain ⟨⟨rf2v, hrf2v⟩, hw2, hrf2⟩ := ih f1' (by omega) hw hle'
            rw [hw2]; dsimp only
            cases pw with
            | pair _ _ _ b => exact stepRec (hv1 := hrf) (hv2 := hrf2v) hrf2 h
            | _ => exact stepOk hrf2 h
        | elimNat motive base step scrut =>
          dsimp only at h ⊢
          cases hw : whnf env scrut ud f1' with
          | error err => rw [hw] at h; cases h
          | ok ps =>
            rcases ps with ⟨s, ⟨rfv, hrf⟩⟩
            rw [hw] at h; dsimp only at h
            obtain ⟨⟨rf2v, hrf2v⟩, hw2, hrf2⟩ := ih f1' (by omega) hw hle'
            rw [hw2]; dsimp only
            cases s with
            | zero => exact stepRec (hv1 := hrf) (hv2 := hrf2v) hrf2 h
            | natLit n =>
              by_cases hn : (n == 0) = true
              · simp only [hn, ↓reduceIte] at h ⊢; exact stepRec (hv1 := hrf) (hv2 := hrf2v) hrf2 h
              · simp only [hn, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact stepRec (hv1 := hrf) (hv2 := hrf2v) hrf2 h
            | succ k => exact stepRec (hv1 := hrf) (hv2 := hrf2v) hrf2 h
            | _ => exact stepOk hrf2 h
        | case motive cl cr scrut =>
          dsimp only at h ⊢
          cases hw : whnf env scrut ud f1' with
          | error err => rw [hw] at h; cases h
          | ok ps =>
            rcases ps with ⟨s, ⟨rfv, hrf⟩⟩
            rw [hw] at h; dsimp only at h
            obtain ⟨⟨rf2v, hrf2v⟩, hw2, hrf2⟩ := ih f1' (by omega) hw hle'
            rw [hw2]; dsimp only
            cases s with
            | inl _ _ a => exact stepRec (hv1 := hrf) (hv2 := hrf2v) hrf2 h
            | inr _ _ b => exact stepRec (hv1 := hrf) (hv2 := hrf2v) hrf2 h
            | _ => exact stepOk hrf2 h
        | j motive base eq =>
          dsimp only at h ⊢
          cases hw : whnf env eq ud f1' with
          | error err => rw [hw] at h; cases h
          | ok ps =>
            rcases ps with ⟨s, ⟨rfv, hrf⟩⟩
            rw [hw] at h; dsimp only at h
            obtain ⟨⟨rf2v, hrf2v⟩, hw2, hrf2⟩ := ih f1' (by omega) hw hle'
            rw [hw2]; dsimp only
            cases s with
            | refl _ _ => exact stepRec (hv1 := hrf) (hv2 := hrf2v) hrf2 h
            | _ => exact stepOk hrf2 h
        | elimSquash motive case scrut =>
          dsimp only at h ⊢
          cases hw : whnf env scrut ud f1' with
          | error err => rw [hw] at h; cases h
          | ok ps =>
            rcases ps with ⟨s, ⟨rfv, hrf⟩⟩
            rw [hw] at h; dsimp only at h
            obtain ⟨⟨rf2v, hrf2v⟩, hw2, hrf2⟩ := ih f1' (by omega) hw hle'
            rw [hw2]; dsimp only
            cases s with
            | mkSquash _ a => exact stepRec (hv1 := hrf) (hv2 := hrf2v) hrf2 h
            | _ => exact stepOk hrf2 h
        | unsquashEmpty scrut =>
          dsimp only at h ⊢
          cases hw : whnf env scrut ud f1' with
          | error err => rw [hw] at h; cases h
          | ok ps =>
            rcases ps with ⟨s, ⟨rfv, hrf⟩⟩
            rw [hw] at h; dsimp only at h
            obtain ⟨⟨rf2v, hrf2v⟩, hw2, hrf2⟩ := ih f1' (by omega) hw hle'
            rw [hw2]; dsimp only
            cases s with
            | mkSquash _ a => exact stepRec (hv1 := hrf) (hv2 := hrf2v) hrf2 h
            | _ => exact stepOk hrf2 h
        | elimW motive step scrut =>
          dsimp only at h ⊢
          cases hw : whnf env scrut ud f1' with
          | error err => rw [hw] at h; cases h
          | ok ps =>
            rcases ps with ⟨s, ⟨rfv, hrf⟩⟩
            rw [hw] at h; dsimp only at h
            obtain ⟨⟨rf2v, hrf2v⟩, hw2, hrf2⟩ := ih f1' (by omega) hw hle'
            rw [hw2]; dsimp only
            cases s with
            | sup _ pos a f => exact stepRec (hv1 := hrf) (hv2 := hrf2v) hrf2 h
            | _ => exact stepOk hrf2 h
        | elimWf motive step scrut =>
          dsimp only at h ⊢
          cases hw : whnf env scrut ud f1' with
          | error err => rw [hw] at h; cases h
          | ok ps =>
            rcases ps with ⟨s, ⟨rfv, hrf⟩⟩
            rw [hw] at h; dsimp only at h
            obtain ⟨⟨rf2v, hrf2v⟩, hw2, hrf2⟩ := ih f1' (by omega) hw hle'
            rw [hw2]; dsimp only
            cases s with
            | supf l shape arity a cs => exact stepRec (hv1 := hrf) (hv2 := hrf2v) hrf2 h
            | _ => exact stepOk hrf2 h
        | _ => exact stepOk (by omega) h

/-- Existential witness that reference `whnf` reduces `e` to `w`. -/
def WhnfWit (env : Env) (ud : Bool) (e w : Expr) : Prop :=
  ∃ (f : Nat) (r : FuelRem f), whnf env e ud f = .ok (w, r)

/-- Determinism of `whnf`. -/
theorem whnf_det {env : Env} {ud : Bool} {e w1 w2 : Expr}
    (h1 : WhnfWit env ud e w1) (h2 : WhnfWit env ud e w2) : w1 = w2 := by
  obtain ⟨f1, r1, h1⟩ := h1
  obtain ⟨f2, r2, h2⟩ := h2
  obtain ⟨r1', hw1, _⟩ := whnf_fuel_mono f1 h1 (Nat.le_max_left f1 f2)
  obtain ⟨r2', hw2, _⟩ := whnf_fuel_mono f2 h2 (Nat.le_max_right f1 f2)
  rw [hw1] at hw2
  cases hw2
  rfl

/-- Idempotence of `whnf`: every output of `whnf` reduces to itself. -/
theorem whnf_idem {env : Env} {ud : Bool} :
    ∀ (f : Nat) {e w : Expr} {r : FuelRem f},
      whnf env e ud f = .ok (w, r) → WhnfWit env ud w w := by
  intro f
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro e w r h
    cases f with
    | zero => unfold whnf at h; cases h
    | succ f' =>
      unfold whnf at h
      cases e with
      | const id =>
        dsimp only at h
        cases ud
        · simp only [Bool.false_eq_true, ↓reduceIte, okFuel, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          exact ⟨1, ⟨0, by omega⟩, by unfold whnf; rfl⟩
        · simp only [↓reduceIte] at h
          cases hbd : env.body id with
          | none =>
            rw [hbd] at h
            simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            exact ⟨1, ⟨0, by omega⟩, by unfold whnf; simp [hbd]; rfl⟩
          | some b =>
            rw [hbd] at h
            obtain ⟨r0, h0, _⟩ := liftRes_ok_inv h
            exact ih f' (by omega) h0
      | app fun_ arg =>
        dsimp only at h
        cases hw : whnf env fun_ ud f' with
        | error err => rw [hw] at h; cases h
        | ok p =>
          rcases p with ⟨fn, rf⟩
          rw [hw] at h; dsimp only at h
          cases fn with
          | lam dom body =>
            obtain ⟨r0, h0, _⟩ := liftRes_ok_inv h
            exact ih rf.val (by omega) h0
          | _ =>
            simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            obtain ⟨fw, rw_, hww⟩ := ih f' (by omega) hw
            refine ⟨fw + 1, ⟨rw_.val, by omega⟩, ?_⟩
            unfold whnf; dsimp only; rw [hww]; rfl
      | fst p =>
        dsimp only at h
        cases hw : whnf env p ud f' with
        | error err => rw [hw] at h; cases h
        | ok pr =>
          rcases pr with ⟨pw, rpw⟩
          rw [hw] at h; dsimp only at h
          cases pw with
          | pair _ _ a _ =>
            obtain ⟨r0, h0, _⟩ := liftRes_ok_inv h
            exact ih rpw.val (by omega) h0
          | _ =>
            simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            obtain ⟨fw, rw_, hww⟩ := ih f' (by omega) hw
            refine ⟨fw + 1, ⟨rw_.val, by omega⟩, ?_⟩
            unfold whnf; dsimp only; rw [hww]; rfl
      | snd p =>
        dsimp only at h
        cases hw : whnf env p ud f' with
        | error err => rw [hw] at h; cases h
        | ok pr =>
          rcases pr with ⟨pw, rpw⟩
          rw [hw] at h; dsimp only at h
          cases pw with
          | pair _ _ _ b =>
            obtain ⟨r0, h0, _⟩ := liftRes_ok_inv h
            exact ih rpw.val (by omega) h0
          | _ =>
            simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            obtain ⟨fw, rw_, hww⟩ := ih f' (by omega) hw
            refine ⟨fw + 1, ⟨rw_.val, by omega⟩, ?_⟩
            unfold whnf; dsimp only; rw [hww]; rfl
      | elimNat motive base step scrut =>
        dsimp only at h
        cases hw : whnf env scrut ud f' with
        | error err => rw [hw] at h; cases h
        | ok ps =>
          rcases ps with ⟨s, rs⟩
          rw [hw] at h; dsimp only at h
          cases s with
          | zero =>
            obtain ⟨r0, h0, _⟩ := liftRes_ok_inv h; exact ih rs.val (by omega) h0
          | natLit n =>
            by_cases hn : (n == 0) = true
            · simp only [hn, ↓reduceIte] at h
              obtain ⟨r0, h0, _⟩ := liftRes_ok_inv h; exact ih rs.val (by omega) h0
            · simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨r0, h0, _⟩ := liftRes_ok_inv h; exact ih rs.val (by omega) h0
          | succ k =>
            obtain ⟨r0, h0, _⟩ := liftRes_ok_inv h; exact ih rs.val (by omega) h0
          | _ =>
            simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            obtain ⟨fw, rw_, hww⟩ := ih f' (by omega) hw
            refine ⟨fw + 1, ⟨rw_.val, by omega⟩, ?_⟩
            unfold whnf; dsimp only; rw [hww]; rfl
      | case motive cl cr scrut =>
        dsimp only at h
        cases hw : whnf env scrut ud f' with
        | error err => rw [hw] at h; cases h
        | ok ps =>
          rcases ps with ⟨s, rs⟩
          rw [hw] at h; dsimp only at h
          cases s with
          | inl _ _ _ => obtain ⟨r0, h0, _⟩ := liftRes_ok_inv h; exact ih rs.val (by omega) h0
          | inr _ _ _ => obtain ⟨r0, h0, _⟩ := liftRes_ok_inv h; exact ih rs.val (by omega) h0
          | _ =>
            simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            obtain ⟨fw, rw_, hww⟩ := ih f' (by omega) hw
            refine ⟨fw + 1, ⟨rw_.val, by omega⟩, ?_⟩
            unfold whnf; dsimp only; rw [hww]; rfl
      | j motive base eq =>
        dsimp only at h
        cases hw : whnf env eq ud f' with
        | error err => rw [hw] at h; cases h
        | ok ps =>
          rcases ps with ⟨s, rs⟩
          rw [hw] at h; dsimp only at h
          cases s with
          | refl _ _ => obtain ⟨r0, h0, _⟩ := liftRes_ok_inv h; exact ih rs.val (by omega) h0
          | _ =>
            simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            obtain ⟨fw, rw_, hww⟩ := ih f' (by omega) hw
            refine ⟨fw + 1, ⟨rw_.val, by omega⟩, ?_⟩
            unfold whnf; dsimp only; rw [hww]; rfl
      | elimSquash motive case scrut =>
        dsimp only at h
        cases hw : whnf env scrut ud f' with
        | error err => rw [hw] at h; cases h
        | ok ps =>
          rcases ps with ⟨s, rs⟩
          rw [hw] at h; dsimp only at h
          cases s with
          | mkSquash _ _ => obtain ⟨r0, h0, _⟩ := liftRes_ok_inv h; exact ih rs.val (by omega) h0
          | _ =>
            simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            obtain ⟨fw, rw_, hww⟩ := ih f' (by omega) hw
            refine ⟨fw + 1, ⟨rw_.val, by omega⟩, ?_⟩
            unfold whnf; dsimp only; rw [hww]; rfl
      | unsquashEmpty scrut =>
        dsimp only at h
        cases hw : whnf env scrut ud f' with
        | error err => rw [hw] at h; cases h
        | ok ps =>
          rcases ps with ⟨s, rs⟩
          rw [hw] at h; dsimp only at h
          cases s with
          | mkSquash _ _ => obtain ⟨r0, h0, _⟩ := liftRes_ok_inv h; exact ih rs.val (by omega) h0
          | _ =>
            simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            obtain ⟨fw, rw_, hww⟩ := ih f' (by omega) hw
            refine ⟨fw + 1, ⟨rw_.val, by omega⟩, ?_⟩
            unfold whnf; dsimp only; rw [hww]; rfl
      | elimW motive step scrut =>
        dsimp only at h
        cases hw : whnf env scrut ud f' with
        | error err => rw [hw] at h; cases h
        | ok ps =>
          rcases ps with ⟨s, rs⟩
          rw [hw] at h; dsimp only at h
          cases s with
          | sup _ _ _ _ => obtain ⟨r0, h0, _⟩ := liftRes_ok_inv h; exact ih rs.val (by omega) h0
          | _ =>
            simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            obtain ⟨fw, rw_, hww⟩ := ih f' (by omega) hw
            refine ⟨fw + 1, ⟨rw_.val, by omega⟩, ?_⟩
            unfold whnf; dsimp only; rw [hww]; rfl
      | elimWf motive step scrut =>
        dsimp only at h
        cases hw : whnf env scrut ud f' with
        | error err => rw [hw] at h; cases h
        | ok ps =>
          rcases ps with ⟨s, rs⟩
          rw [hw] at h; dsimp only at h
          cases s with
          | supf _ _ _ _ _ => obtain ⟨r0, h0, _⟩ := liftRes_ok_inv h; exact ih rs.val (by omega) h0
          | _ =>
            simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            obtain ⟨fw, rw_, hww⟩ := ih f' (by omega) hw
            refine ⟨fw + 1, ⟨rw_.val, by omega⟩, ?_⟩
            unfold whnf; dsimp only; rw [hww]; rfl
      | _ =>
        simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact ⟨1, ⟨0, by omega⟩, by unfold whnf; rfl⟩

/-- `WhnfSim env ud e1 e2`: every `whnf` result of `e2` is also a `whnf` result of `e1`. -/
def WhnfSim (env : Env) (ud : Bool) (e1 e2 : Expr) : Prop :=
  ∀ w, WhnfWit env ud e2 w → WhnfWit env ud e1 w

theorem whnfWit_to_sim {env : Env} {ud : Bool} {e w : Expr}
    (h : WhnfWit env ud e w) : WhnfSim env ud e w := by
  intro w' hw'
  obtain ⟨f, r, hf⟩ := h
  have hidem := whnf_idem f hf
  have heq := whnf_det hidem hw'
  subst heq
  exact ⟨f, r, hf⟩

/-- Helper: compose a sub-reduction `whnf env sub ud f1 = .ok (s, r1)` and a continuation
    `whnf env next ud f2 = .ok (w, r2)` inside a fuel budget `f1 + f2 + 1`. -/
private theorem whnf_seq_budget {env : Env} {ud : Bool} {sub s next w : Expr}
    (h1 : WhnfWit env ud sub s) (h2 : WhnfWit env ud next w) :
    ∃ (f : Nat) (r1 : FuelRem f) (r2 : FuelRem r1.val),
      whnf env sub ud f = .ok (s, r1) ∧ whnf env next ud r1.val = .ok (w, r2) := by
  obtain ⟨f1, r1, hw1⟩ := h1
  obtain ⟨f2, r2, hw2⟩ := h2
  obtain ⟨r1', hw1', hr1'⟩ := whnf_fuel_mono f1 hw1 (Nat.le_add_right f1 f2)
  have hf2le : f2 ≤ r1'.val := by omega
  obtain ⟨r2', hw2', _⟩ := whnf_fuel_mono f2 hw2 hf2le
  exact ⟨f1 + f2, r1', r2', hw1', hw2'⟩

theorem whnfSim_app_congr {env : Env} {ud : Bool} {e1 e2 arg : Expr}
    (hsim : WhnfSim env ud e1 e2) : WhnfSim env ud (.app e1 arg) (.app e2 arg) := by
  intro w ⟨f2, r2, h2⟩
  cases f2 with
  | zero => unfold whnf at h2; cases h2
  | succ f2' =>
    unfold whnf at h2; dsimp only at h2
    cases hw : whnf env e2 ud f2' with
    | error err => rw [hw] at h2; cases h2
    | ok p =>
      rcases p with ⟨fn, rf⟩
      rw [hw] at h2; dsimp only at h2
      have hfn1 : WhnfWit env ud e1 fn := hsim fn ⟨f2', rf, hw⟩
      cases fn with
      | lam dom body =>
        obtain ⟨r0, h0, _⟩ := liftRes_ok_inv h2
        obtain ⟨f, r1, r2', hw1, hw2⟩ := whnf_seq_budget hfn1 ⟨rf.val, r0, h0⟩
        refine ⟨f + 1, ⟨r2'.val, by omega⟩, ?_⟩
        unfold whnf; dsimp only; rw [hw1]; dsimp only; rw [hw2]; rfl
      | _ =>
        simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, _⟩
        obtain ⟨f, r1, hw1⟩ := hfn1
        refine ⟨f + 1, ⟨r1.val, by omega⟩, ?_⟩
        unfold whnf; dsimp only; rw [hw1]; rfl

def mkAppSpine (head : Expr) (args : List Expr) : Expr :=
  args.foldl Expr.app head

theorem whnfSim_app_spine_congr {env : Env} {ud : Bool} {e1 e2 : Expr} (args : List Expr)
    (hsim : WhnfSim env ud e1 e2) :
    WhnfSim env ud (mkAppSpine e1 args) (mkAppSpine e2 args) := by
  induction args generalizing e1 e2 with
  | nil => exact hsim
  | cons a rest ih => exact ih (whnfSim_app_congr hsim)

theorem whnfSim_app_lam {env : Env} {ud : Bool} {head A b arg : Expr}
    (h : WhnfWit env ud head (.lam A b)) :
    WhnfSim env ud (.app head arg) (subst b arg) := by
  intro w hw
  obtain ⟨f, r1, r2, hw1, hw2⟩ := whnf_seq_budget h hw
  refine ⟨f + 1, ⟨r2.val, by omega⟩, ?_⟩
  unfold whnf; dsimp only; rw [hw1]; dsimp only; rw [hw2]; rfl

-- ============================================================================
-- Section 3: Spine Unrolling, Lambda Peeling, and Rebuilding Specs
-- ============================================================================

theorem unrollAppSpine_spec :
    ∀ (e : NodeId) (a : Arena) (acc : List NodeId) (head : NodeId) (args : List NodeId),
      a.WF → e.toNat < a.size → (∀ x ∈ acc, x.toNat < a.size) →
      unrollAppSpine a e acc = (head, args) →
      head.toNat < a.size ∧ (∀ x ∈ args, x.toNat < a.size) ∧
      mkAppSpine (a.decode head.toNat) (args.map (fun x => a.decode x.toNat)) =
      mkAppSpine (a.decode e.toNat) (acc.map (fun x => a.decode x.toNat)) := by
  intro e
  induction hnat : e.toNat using Nat.strongRecOn generalizing e with
  | ind k ih =>
    intro a acc head args hwf he hacc h
    subst hnat
    unfold unrollAppSpine at h
    by_cases ht : ((a.nodeAt e.toNat).tag == tagApp) = true
    · have htag : (a.nodeAt e.toNat).tag = tagApp := beq_iff_eq.mp ht
      have ha := hwf.acyclic e.toNat he
      unfold NodeAcyclic at ha
      have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htag]; decide)
      have hc1 : (a.nodeAt e.toNat).c1.toNat < e.toNat := ha.2.1 (by rw [htag]; decide)
      simp only [ht, ↓reduceIte, hc0, ↓reduceDIte] at h
      have hacc' : ∀ x ∈ ((a.nodeAt e.toNat).c1 :: acc), x.toNat < a.size := by
        intro x hx
        cases hx with
        | head => exact Nat.lt_trans hc1 he
        | tail _ hm => exact hacc x hm
      obtain ⟨hh, hargs, hsp⟩ := ih _ hc0 (a.nodeAt e.toNat).c0 rfl a _ head args hwf
        (Nat.lt_trans hc0 he) hacc' h
      refine ⟨hh, hargs, ?_⟩
      rw [hsp]
      have hdec : a.decode e.toNat = .app (a.decode (a.nodeAt e.toNat).c0.toNat) (a.decode (a.nodeAt e.toNat).c1.toNat) := by
        rw [decode_of_nodeAt hwf he, htag]; rfl
      rw [hdec]; rfl
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨he, hacc, rfl⟩

/-- Pure specification of `peelLamsFast`. -/
def peelLamsExpr (cur : Expr) (args : List Expr) (consumed : Array Expr) :
    Expr × Array Expr × List Expr :=
  match args with
  | [] => (cur, consumed, [])
  | arg :: rest =>
    match cur with
    | .lam _ b => peelLamsExpr b rest (consumed.push arg)
    | _ => (cur, consumed, arg :: rest)

private theorem substManyExpr_lam (A b : Expr) (vals : Array Expr) (d : Nat) :
    substManyExpr (.lam A b) vals d = .lam (substManyExpr A vals d) (substManyExpr b vals (d + 1)) := by
  by_cases hm : vals.size = 0
  · have he : vals = #[] := by cases vals with | mk l => cases l <;> simp_all
    subst he; simp [substManyExpr_empty]
  · have hne : (vals.size == 0) = false := by simp [hm]
    conv => lhs; unfold substManyExpr; simp only [hne, Bool.false_eq_true, ↓reduceIte]

/-- Core spine-batching simulation theorem: peeling lambdas with `substManyExpr` simulates
    nested single-argument β-reduction in reference `whnf`. -/
theorem peelLamsExpr_sim {env : Env} {ud : Bool} :
    ∀ (args : List Expr) (head cur : Expr) (consumed : Array Expr)
      (body : Expr) (consumed' : Array Expr) (rem : List Expr),
      WhnfSim env ud head (substManyExpr cur consumed 0) →
      peelLamsExpr cur args consumed = (body, consumed', rem) →
      WhnfSim env ud (mkAppSpine head args) (mkAppSpine (substManyExpr body consumed' 0) rem) := by
  intro args
  induction args with
  | nil =>
    intro head cur consumed body consumed' rem hsim h
    unfold peelLamsExpr at h; simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact hsim
  | cons arg rest ih =>
    intro head cur consumed body consumed' rem hsim h
    unfold peelLamsExpr at h
    cases cur with
    | lam A b =>
      dsimp only at h
      have hlamEq : substManyExpr (.lam A b) consumed 0 =
          .lam (substManyExpr A consumed 0) (substManyExpr b consumed 1) :=
        substManyExpr_lam A b consumed 0
      rw [hlamEq] at hsim
      have hHeadLam : WhnfWit env ud head (.lam (substManyExpr A consumed 0) (substManyExpr b consumed 1)) :=
        hsim _ ⟨1, ⟨0, by omega⟩, by unfold whnf; rfl⟩
      have hStep : WhnfSim env ud (.app head arg) (subst (substManyExpr b consumed 1) arg) :=
        whnfSim_app_lam hHeadLam
      rw [show subst (substManyExpr b consumed 1) arg = substManyExpr b (consumed.push arg) 0 from
        (substManyExpr_push b consumed arg 0).symm] at hStep
      exact ih (.app head arg) b (consumed.push arg) body consumed' rem hStep h
    | _ =>
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact whnfSim_app_spine_congr (arg :: rest) hsim

theorem peelLamsFast_spec :
    ∀ (args : List NodeId) (a : Arena) (cur : NodeId) (consumed : Array NodeId)
      (body : NodeId) (consumed' : Array NodeId) (rem : List NodeId),
      a.WF → cur.toNat < a.size →
      (∀ x ∈ args, x.toNat < a.size) →
      (∀ (j : Nat) (hj : j < consumed.size), consumed[j].toNat < a.size) →
      peelLamsFast a cur args consumed = (body, consumed', rem) →
      body.toNat < a.size ∧
      (∀ (j : Nat) (hj : j < consumed'.size), consumed'[j].toNat < a.size) ∧
      (∀ x ∈ rem, x.toNat < a.size) ∧
      peelLamsExpr (a.decode cur.toNat) (args.map (fun x => a.decode x.toNat))
        (consumed.map (fun x => a.decode x.toNat)) =
      (a.decode body.toNat, consumed'.map (fun x => a.decode x.toNat),
        rem.map (fun x => a.decode x.toNat)) := by
  intro args
  induction args with
  | nil =>
    intro a cur consumed body consumed' rem hwf hcur hargs hcons h
    unfold peelLamsFast at h; simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨hcur, hcons, (fun _ hm => nomatch hm), by unfold peelLamsExpr; rfl⟩
  | cons arg rest ih =>
    intro a cur consumed body consumed' rem hwf hcur hargs hcons h
    unfold peelLamsFast at h
    have hargLt : arg.toNat < a.size := hargs arg List.mem_cons_self
    have hrestLt : ∀ x ∈ rest, x.toNat < a.size := fun x hx => hargs x (List.mem_cons_of_mem _ hx)
    by_cases ht : ((a.nodeAt cur.toNat).tag == tagLam) = true
    · simp only [ht, ↓reduceIte] at h
      have htag : (a.nodeAt cur.toNat).tag = tagLam := beq_iff_eq.mp ht
      have ha := hwf.acyclic cur.toNat hcur
      unfold NodeAcyclic at ha
      have hc1 : (a.nodeAt cur.toNat).c1.toNat < cur.toNat := ha.2.1 (by rw [htag]; decide)
      have hcons' : ∀ (j : Nat) (hj : j < (consumed.push arg).size), (consumed.push arg)[j].toNat < a.size := by
        intro j hj
        by_cases hlt : j < consumed.size
        · rw [Array.getElem_push_lt hlt]; exact hcons j hlt
        · have heq : j = consumed.size := by simp at hj; omega
          subst heq; rw [Array.getElem_push_eq]; exact hargLt
      obtain ⟨hb, hc', hrem, hpeel⟩ := ih a (a.nodeAt cur.toNat).c1 (consumed.push arg) body consumed' rem
        hwf (Nat.lt_trans hc1 hcur) hrestLt hcons' h
      refine ⟨hb, hc', hrem, ?_⟩
      have hdec : a.decode cur.toNat =
          .lam (a.decode (a.nodeAt cur.toNat).c0.toNat) (a.decode (a.nodeAt cur.toNat).c1.toNat) := by
        rw [decode_of_nodeAt hwf hcur, htag]; rfl
      simp only [List.map_cons, hdec]; unfold peelLamsExpr; dsimp only
      rw [← hpeel, Array.map_push]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      refine ⟨hcur, hcons, hargs, ?_⟩
      have hneLam : ∀ A b, a.decode cur.toNat ≠ .lam A b := by
        intro A b heq
        rw [decode_of_nodeAt hwf hcur] at heq
        have hne : (a.nodeAt cur.toNat).tag.toNat ≠ 4 := by
          intro h4
          have : (a.nodeAt cur.toNat).tag = tagLam := UInt8.toNat_inj.mp h4
          rw [this] at ht; simp [tagLam] at ht
        split at heq <;> first | contradiction | cases heq
      unfold peelLamsExpr
      cases hd : a.decode cur.toNat with
      | lam A b => exact absurd hd (hneLam A b)
      | _ => rfl

theorem rebuildAppSpine_spec :
    ∀ (args : List NodeId) (a : Arena) (head : NodeId) (a' : Arena) (res : NodeId),
      a.WF → head.toNat < a.size → (∀ x ∈ args, x.toNat < a.size) →
      rebuildAppSpine a head args = .ok (a', res) →
      a'.WF ∧ a.Extends a' ∧ res.toNat < a'.size ∧
      a'.decode res.toNat = mkAppSpine (a.decode head.toNat) (args.map (fun x => a.decode x.toNat)) := by
  intro args
  induction args with
  | nil =>
    intro a head a' res hwf hh _ h
    unfold rebuildAppSpine at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hwf, Arena.Extends.refl a, hh, rfl⟩
  | cons arg rest ih =>
    intro a head a' res hwf hh hargs h
    unfold rebuildAppSpine at h
    obtain ⟨⟨a1, appNode⟩, happ, hrest⟩ := bind_ok_inv h
    have hargLt : arg.toNat < a.size := hargs arg List.mem_cons_self
    obtain ⟨hwf1, hext1, happLt, hdapp⟩ := mkApp_spec hwf hh hargLt happ
    have hrestLt : ∀ x ∈ rest, x.toNat < a1.size := fun x hx =>
      Nat.lt_of_lt_of_le (hargs x (List.mem_cons_of_mem _ hx)) hext1.sizeLe
    obtain ⟨hwf2, hext2, hresLt, hd2⟩ := ih a1 appNode a' res hwf1 happLt hrestLt hrest
    refine ⟨hwf2, hext1.trans hext2, hresLt, ?_⟩
    rw [hd2, hdapp]
    have hmap : rest.map (fun x => a1.decode x.toNat) = rest.map (fun x => a.decode x.toNat) := by
      apply List.map_congr_left
      intro x hx
      exact decode_extends hext1 _ (hargs x (List.mem_cons_of_mem _ hx))
    rw [hmap]; rfl

-- ============================================================================
-- Section 4: `WhnfMemoInv` and `whnfFast_spec`
-- ============================================================================

/-- Memo table invariant: every cached `k ↦ ⟨orig, res, ud⟩` is in bounds and witnessed by reference `whnf`. -/
def WhnfMemoInv (env : FastEnv) (a : Arena) (memo : WhnfMemo) : Prop :=
  ∀ (k : UInt64) (entry : WhnfEntry), memo[k]? = some entry →
    entry.orig.toNat < a.size ∧ entry.res.toNat < a.size ∧
    WhnfWit (a.decodeEnv env) entry.ud (a.decode entry.orig.toNat) (a.decode entry.res.toNat)

theorem whnfMemoInv_empty (env : FastEnv) (a : Arena) : WhnfMemoInv env a {} := by
  intro _ _ h; simp at h

theorem whnfMemoInv_extends {env : FastEnv} {a a' : Arena} {memo : WhnfMemo}
    (hext : a.Extends a') (henv : FastEnvWF a env) (hinv : WhnfMemoInv env a memo) :
    WhnfMemoInv env a' memo := by
  intro k entry hget
  obtain ⟨hk, hw, hwit⟩ := hinv k entry hget
  refine ⟨Nat.lt_of_lt_of_le hk hext.sizeLe, Nat.lt_of_lt_of_le hw hext.sizeLe, ?_⟩
  rw [decodeEnv_extends hext henv, decode_extends hext _ hk, decode_extends hext _ hw]
  exact hwit

theorem whnfMemoInv_insert {env : FastEnv} {a : Arena} {memo : WhnfMemo}
    (hinv : WhnfMemoInv env a memo) {k : UInt64} {e w : NodeId} {ud : Bool}
    (he : e.toNat < a.size) (hw : w.toNat < a.size)
    (hwit : WhnfWit (a.decodeEnv env) ud (a.decode e.toNat) (a.decode w.toNat)) :
    WhnfMemoInv env a (memo.insert k ⟨e, w, ud⟩) := by
  intro k' r hget
  rw [Std.HashMap.getElem?_insert] at hget
  by_cases hbeq : (k == k') = true
  · simp only [hbeq, ↓reduceIte, Option.some.injEq] at hget
    subst hget
    exact ⟨he, hw, hwit⟩
  · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hget
    exact hinv k' r hget

theorem isImmediateWhnf_sound {env : FastEnv} {a : Arena} {e : NodeId} {ud : Bool}
    (hwf : a.WF) (he : e.toNat < a.size) (him : isImmediateWhnf a e ud = true) :
    WhnfWit (a.decodeEnv env) ud (a.decode e.toNat) (a.decode e.toNat) := by
  refine ⟨1, ⟨0, by omega⟩, ?_⟩
  unfold isImmediateWhnf at him
  rw [decode_of_nodeAt hwf he]
  by_cases hconst : ((a.nodeAt e.toNat).tag == tagConst) = true
  · simp only [hconst, ↓reduceIte] at him
    have htag : (a.nodeAt e.toNat).tag = tagConst := beq_iff_eq.mp hconst
    have hud : ud = false := by cases ud <;> simp_all
    subst hud
    rw [htag]; unfold whnf; rfl
  · simp only [hconst, Bool.false_eq_true, ↓reduceIte] at him
    have hnotRed : ((a.nodeAt e.toNat).tag == tagApp || (a.nodeAt e.toNat).tag == tagFst ||
        (a.nodeAt e.toNat).tag == tagSnd || (a.nodeAt e.toNat).tag == tagElimNat ||
        (a.nodeAt e.toNat).tag == tagCase || (a.nodeAt e.toNat).tag == tagJ ||
        (a.nodeAt e.toNat).tag == tagElimSquash || (a.nodeAt e.toNat).tag == tagUnsquashEmpty ||
        (a.nodeAt e.toNat).tag == tagElimW || (a.nodeAt e.toNat).tag == tagElimWf) = false := by
      cases h : ((a.nodeAt e.toNat).tag == tagApp || (a.nodeAt e.toNat).tag == tagFst ||
        (a.nodeAt e.toNat).tag == tagSnd || (a.nodeAt e.toNat).tag == tagElimNat ||
        (a.nodeAt e.toNat).tag == tagCase || (a.nodeAt e.toNat).tag == tagJ ||
        (a.nodeAt e.toNat).tag == tagElimSquash || (a.nodeAt e.toNat).tag == tagUnsquashEmpty ||
        (a.nodeAt e.toNat).tag == tagElimW || (a.nodeAt e.toNat).tag == tagElimWf)
      · rfl
      · rw [h] at him; simp at him
    have hne : ∀ t : UInt8,
        (t = tagConst ∨ t = tagApp ∨ t = tagFst ∨ t = tagSnd ∨ t = tagElimNat ∨
         t = tagCase ∨ t = tagJ ∨ t = tagElimSquash ∨ t = tagUnsquashEmpty ∨
         t = tagElimW ∨ t = tagElimWf) →
        (a.nodeAt e.toNat).tag ≠ t := by
      intro t ht hc
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hc] at hconst; simp at hconst
      all_goals (rw [hc] at hnotRed; simp at hnotRed)
    generalize htn : (a.nodeAt e.toNat).tag.toNat = t
    match t with
    | 0 | 2 | 3 | 4 | 6 | 7 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 18 | 19 | 20 | 21
    | 23 | 24 | 26 | 27 | 28 | 29 | 30 | 31 | 34 | 35 | 37 | 38 | _ + 40 =>
      unfold whnf; rfl
    | 1 => exfalso; exact hne tagConst (Or.inl rfl) (UInt8.toNat_inj.mp htn)
    | 5 => exfalso; exact hne tagApp (by simp) (UInt8.toNat_inj.mp htn)
    | 8 => exfalso; exact hne tagFst (by simp) (UInt8.toNat_inj.mp htn)
    | 9 => exfalso; exact hne tagSnd (by simp) (UInt8.toNat_inj.mp htn)
    | 17 => exfalso; exact hne tagCase (by simp) (UInt8.toNat_inj.mp htn)
    | 22 => exfalso; exact hne tagElimNat (by simp) (UInt8.toNat_inj.mp htn)
    | 25 => exfalso; exact hne tagJ (by simp) (UInt8.toNat_inj.mp htn)
    | 32 => exfalso; exact hne tagElimSquash (by simp) (UInt8.toNat_inj.mp htn)
    | 33 => exfalso; exact hne tagUnsquashEmpty (by simp) (UInt8.toNat_inj.mp htn)
    | 36 => exfalso; exact hne tagElimW (by simp) (UInt8.toNat_inj.mp htn)
    | 39 => exfalso; exact hne tagElimWf (by simp) (UInt8.toNat_inj.mp htn)

-- Helper: non-tag proof for stuck eliminators
private theorem ne_of_beq_false {x y : UInt8} (h : ¬ (x == y) = true) : x ≠ y := by
  intro hc; subst hc; exact h (by simp)

private theorem tag_ne_of_ne {t : UInt8} {k : Nat} (h : t ≠ UInt8.ofNat k) (hk : k < 256) :
    t.toNat ≠ k := by
  intro hc; apply h; apply UInt8.toNat_inj.mp; rw [hc, UInt8.toNat_ofNat_of_lt' hk]

-- Helper: wrap a single-scrutinee stuck eliminator witness
private theorem whnfWit_stuck_fst {env : Env} {ud : Bool} {p pw : Expr}
    (hw : WhnfWit env ud p pw) (hnp : ∀ a b c d, pw ≠ .pair a b c d) :
    WhnfWit env ud (.fst p) (.fst pw) := by
  obtain ⟨f, r, h⟩ := hw
  refine ⟨f + 1, ⟨r.val, by omega⟩, ?_⟩
  unfold whnf; dsimp only; rw [h]; dsimp only
  cases pw with
  | pair a b c d => exact absurd rfl (hnp a b c d)
  | _ => rfl

private theorem whnfWit_stuck_snd {env : Env} {ud : Bool} {p pw : Expr}
    (hw : WhnfWit env ud p pw) (hnp : ∀ a b c d, pw ≠ .pair a b c d) :
    WhnfWit env ud (.snd p) (.snd pw) := by
  obtain ⟨f, r, h⟩ := hw
  refine ⟨f + 1, ⟨r.val, by omega⟩, ?_⟩
  unfold whnf; dsimp only; rw [h]; dsimp only
  cases pw with
  | pair a b c d => exact absurd rfl (hnp a b c d)
  | _ => rfl

private theorem whnfWit_stuck_elimNat {env : Env} {ud : Bool} {m b st s sw : Expr}
    (hw : WhnfWit env ud s sw)
    (hnz : sw ≠ .zero) (hnl : ∀ n, sw ≠ .natLit n) (hns : ∀ k, sw ≠ .succ k) :
    WhnfWit env ud (.elimNat m b st s) (.elimNat m b st sw) := by
  obtain ⟨f, r, h⟩ := hw
  refine ⟨f + 1, ⟨r.val, by omega⟩, ?_⟩
  unfold whnf; dsimp only; rw [h]; dsimp only
  cases sw with
  | zero => exact absurd rfl hnz
  | natLit n => exact absurd rfl (hnl n)
  | succ k => exact absurd rfl (hns k)
  | _ => rfl

private theorem whnfWit_stuck_case {env : Env} {ud : Bool} {m cl cr s sw : Expr}
    (hw : WhnfWit env ud s sw)
    (hnl : ∀ a b x, sw ≠ .inl a b x) (hnr : ∀ a b y, sw ≠ .inr a b y) :
    WhnfWit env ud (.case m cl cr s) (.case m cl cr sw) := by
  obtain ⟨f, r, h⟩ := hw
  refine ⟨f + 1, ⟨r.val, by omega⟩, ?_⟩
  unfold whnf; dsimp only; rw [h]; dsimp only
  cases sw with
  | inl a b x => exact absurd rfl (hnl a b x)
  | inr a b y => exact absurd rfl (hnr a b y)
  | _ => rfl

private theorem whnfWit_stuck_j {env : Env} {ud : Bool} {m b s sw : Expr}
    (hw : WhnfWit env ud s sw) (hnr : ∀ t a, sw ≠ .refl t a) :
    WhnfWit env ud (.j m b s) (.j m b sw) := by
  obtain ⟨f, r, h⟩ := hw
  refine ⟨f + 1, ⟨r.val, by omega⟩, ?_⟩
  unfold whnf; dsimp only; rw [h]; dsimp only
  cases sw with
  | refl t a => exact absurd rfl (hnr t a)
  | _ => rfl

private theorem whnfWit_stuck_elimSquash {env : Env} {ud : Bool} {m c s sw : Expr}
    (hw : WhnfWit env ud s sw) (hnm : ∀ t a, sw ≠ .mkSquash t a) :
    WhnfWit env ud (.elimSquash m c s) (.elimSquash m c sw) := by
  obtain ⟨f, r, h⟩ := hw
  refine ⟨f + 1, ⟨r.val, by omega⟩, ?_⟩
  unfold whnf; dsimp only; rw [h]; dsimp only
  cases sw with
  | mkSquash t a => exact absurd rfl (hnm t a)
  | _ => rfl

private theorem whnfWit_stuck_unsquashEmpty {env : Env} {ud : Bool} {s sw : Expr}
    (hw : WhnfWit env ud s sw) (hnm : ∀ t a, sw ≠ .mkSquash t a) :
    WhnfWit env ud (.unsquashEmpty s) (.unsquashEmpty sw) := by
  obtain ⟨f, r, h⟩ := hw
  refine ⟨f + 1, ⟨r.val, by omega⟩, ?_⟩
  unfold whnf; dsimp only; rw [h]; dsimp only
  cases sw with
  | mkSquash t a => exact absurd rfl (hnm t a)
  | _ => rfl

private theorem whnfWit_stuck_elimW {env : Env} {ud : Bool} {m st s sw : Expr}
    (hw : WhnfWit env ud s sw) (hns : ∀ a b c d, sw ≠ .sup a b c d) :
    WhnfWit env ud (.elimW m st s) (.elimW m st sw) := by
  obtain ⟨f, r, h⟩ := hw
  refine ⟨f + 1, ⟨r.val, by omega⟩, ?_⟩
  unfold whnf; dsimp only; rw [h]; dsimp only
  cases sw with
  | sup a b c d => exact absurd rfl (hns a b c d)
  | _ => rfl

private theorem whnfWit_stuck_elimWf {env : Env} {ud : Bool} {m st s sw : Expr}
    (hw : WhnfWit env ud s sw) (hns : ∀ l a b c d, sw ≠ .supf l a b c d) :
    WhnfWit env ud (.elimWf m st s) (.elimWf m st sw) := by
  obtain ⟨f, r, h⟩ := hw
  refine ⟨f + 1, ⟨r.val, by omega⟩, ?_⟩
  unfold whnf; dsimp only; rw [h]; dsimp only
  cases sw with
  | supf l a b c d => exact absurd rfl (hns l a b c d)
  | _ => rfl

private theorem decode_ne_pair {a : Arena} (hwf : a.WF) {id : NodeId} (hid : id.toNat < a.size)
    (hne : (a.nodeAt id.toNat).tag ≠ tagPair) : ∀ x y z w, a.decode id.toNat ≠ .pair x y z w := by
  intro x y z w hc; rw [decode_of_nodeAt hwf hid] at hc
  have htn := tag_ne_of_ne hne (by decide : 7 < 256)
  split at hc <;> first | contradiction | cases hc

private theorem decode_ne_zero {a : Arena} (hwf : a.WF) {id : NodeId} (hid : id.toNat < a.size)
    (hne : (a.nodeAt id.toNat).tag ≠ tagZero) : a.decode id.toNat ≠ .zero := by
  intro hc; rw [decode_of_nodeAt hwf hid] at hc
  have htn := tag_ne_of_ne hne (by decide : 19 < 256)
  split at hc <;> first | contradiction | cases hc

private theorem decode_ne_natLit {a : Arena} (hwf : a.WF) {id : NodeId} (hid : id.toNat < a.size)
    (hne : (a.nodeAt id.toNat).tag ≠ tagNatLit) : ∀ n, a.decode id.toNat ≠ .natLit n := by
  intro n hc; rw [decode_of_nodeAt hwf hid] at hc
  have htn := tag_ne_of_ne hne (by decide : 20 < 256)
  split at hc <;> first | contradiction | cases hc

private theorem decode_ne_succ {a : Arena} (hwf : a.WF) {id : NodeId} (hid : id.toNat < a.size)
    (hne : (a.nodeAt id.toNat).tag ≠ tagSucc) : ∀ k, a.decode id.toNat ≠ .succ k := by
  intro k hc; rw [decode_of_nodeAt hwf hid] at hc
  have htn := tag_ne_of_ne hne (by decide : 21 < 256)
  split at hc <;> first | contradiction | cases hc

private theorem decode_ne_inl {a : Arena} (hwf : a.WF) {id : NodeId} (hid : id.toNat < a.size)
    (hne : (a.nodeAt id.toNat).tag ≠ tagInl) : ∀ x y z, a.decode id.toNat ≠ .inl x y z := by
  intro x y z hc; rw [decode_of_nodeAt hwf hid] at hc
  have htn := tag_ne_of_ne hne (by decide : 15 < 256)
  split at hc <;> first | contradiction | cases hc

private theorem decode_ne_inr {a : Arena} (hwf : a.WF) {id : NodeId} (hid : id.toNat < a.size)
    (hne : (a.nodeAt id.toNat).tag ≠ tagInr) : ∀ x y z, a.decode id.toNat ≠ .inr x y z := by
  intro x y z hc; rw [decode_of_nodeAt hwf hid] at hc
  have htn := tag_ne_of_ne hne (by decide : 16 < 256)
  split at hc <;> first | contradiction | cases hc

private theorem decode_ne_refl {a : Arena} (hwf : a.WF) {id : NodeId} (hid : id.toNat < a.size)
    (hne : (a.nodeAt id.toNat).tag ≠ tagRefl) : ∀ t x, a.decode id.toNat ≠ .refl t x := by
  intro t x hc; rw [decode_of_nodeAt hwf hid] at hc
  have htn := tag_ne_of_ne hne (by decide : 24 < 256)
  split at hc <;> first | contradiction | cases hc

private theorem decode_ne_mkSquash {a : Arena} (hwf : a.WF) {id : NodeId} (hid : id.toNat < a.size)
    (hne : (a.nodeAt id.toNat).tag ≠ tagMkSquash) : ∀ t x, a.decode id.toNat ≠ .mkSquash t x := by
  intro t x hc; rw [decode_of_nodeAt hwf hid] at hc
  have htn := tag_ne_of_ne hne (by decide : 31 < 256)
  split at hc <;> first | contradiction | cases hc

private theorem decode_ne_sup {a : Arena} (hwf : a.WF) {id : NodeId} (hid : id.toNat < a.size)
    (hne : (a.nodeAt id.toNat).tag ≠ tagSup) : ∀ x y z w, a.decode id.toNat ≠ .sup x y z w := by
  intro x y z w hc; rw [decode_of_nodeAt hwf hid] at hc
  have htn := tag_ne_of_ne hne (by decide : 35 < 256)
  split at hc <;> first | contradiction | cases hc

private theorem decode_ne_supf {a : Arena} (hwf : a.WF) {id : NodeId} (hid : id.toNat < a.size)
    (hne : (a.nodeAt id.toNat).tag ≠ tagSupf) : ∀ l x y z w, a.decode id.toNat ≠ .supf l x y z w := by
  intro l x y z w hc; rw [decode_of_nodeAt hwf hid] at hc
  have htn := tag_ne_of_ne hne (by decide : 38 < 256)
  split at hc <;> first | contradiction | cases hc

set_option maxHeartbeats 1200000 in
/-- Main soundness theorem for `whnfFast`: preserves `Arena.WF`, `Arena.Extends`, and
    `WhnfMemoInv`, and produces a `whnf` witness in the decoded environment. -/
theorem whnfFast_spec :
    ∀ (fuel : Nat) {env : FastEnv} {a a' : Arena} {memo m' : WhnfMemo}
      {e w : NodeId} {ud : Bool} {rem : FuelRem fuel},
      a.WF → FastEnvWF a env → e.toNat < a.size → WhnfMemoInv env a memo →
      whnfFast env a memo e ud fuel = .ok ((a', w, m'), rem) →
      a'.WF ∧ a.Extends a' ∧ w.toNat < a'.size ∧ WhnfMemoInv env a' m' ∧
      WhnfWit (a.decodeEnv env) ud (a.decode e.toNat) (a'.decode w.toNat) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro env a a' memo m' e w ud rem hwf henv he hinv h
    unfold whnfFast at h
    by_cases him : isImmediateWhnf a e ud = true
    · simp only [him, ↓reduceIte, okFuel, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
      exact ⟨hwf, Arena.Extends.refl a, he, hinv, isImmediateWhnf_sound hwf he him⟩
    · simp only [him, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i cw hhit
        simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
        cases hget : memo[whnfKey (a.hashAt e.toNat) ud]? with
        | none => simp [hget] at hhit
        | some entry =>
          simp only [hget] at hhit
          by_cases hcond : (entry.ud == ud && sameNode a entry.orig e) = true
          · simp only [hcond, ↓reduceIte, Option.some.injEq] at hhit
            subst hhit
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨horig, hcw, hwit⟩ := hinv (whnfKey (a.hashAt e.toNat) ud) entry hget
            rw [hcond.1, sameNode_sound a hwf horig he hcond.2] at hwit
            exact ⟨hwf, Arena.Extends.refl a, hcw, hinv, hwit⟩
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hhit; cases hhit
      · rename_i _hhit
        let key : UInt64 := whnfKey (a.hashAt e.toNat) ud
        let memo0 : WhnfMemo := if memo.size ≥ 262144 then {} else memo
        have hinv0 : WhnfMemoInv env a memo0 := by
          dsimp only [memo0]; split
          · exact whnfMemoInv_empty env a
          · exact hinv
        cases fuel with
        | zero => cases h
        | succ fuel' =>
          dsimp only at h
          have ha := hwf.acyclic e.toNat he
          unfold NodeAcyclic at ha
          -- Helper to lift WhnfWit across an arena extension into WhnfMemoInv.insert
          have mkRes : ∀ {aF : Arena} {wF : NodeId} {mF : WhnfMemo},
              aF.WF → a.Extends aF → wF.toNat < aF.size → WhnfMemoInv env aF mF →
              WhnfWit (a.decodeEnv env) ud (a.decode e.toNat) (aF.decode wF.toNat) →
              aF.WF ∧ a.Extends aF ∧ wF.toNat < aF.size ∧
              WhnfMemoInv env aF (mF.insert key ⟨e, wF, ud⟩) ∧
              WhnfWit (a.decodeEnv env) ud (a.decode e.toNat) (aF.decode wF.toNat) := by
            intro aF wF mF hwfF hextF hwF hinvF hwitF
            refine ⟨hwfF, hextF, hwF, ?_, hwitF⟩
            apply whnfMemoInv_insert hinvF (Nat.lt_of_lt_of_le he hextF.sizeLe) hwF
            rw [decodeEnv_extends hextF henv, decode_extends hextF _ he]
            exact hwitF
          -- Dispatch by node tag
          by_cases hconst : ((a.nodeAt e.toNat).tag == tagConst) = true
          · simp only [hconst, ↓reduceIte] at h
            have htag : (a.nodeAt e.toNat).tag = tagConst := beq_iff_eq.mp hconst
            have hdecE : a.decode e.toNat = .const (a.nodeAt e.toNat).aux.toUInt32 := by
              rw [decode_of_nodeAt hwf he, htag]; rfl
            cases ud
            · simp only [Bool.false_eq_true, ↓reduceIte, okFuel, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
              exact mkRes hwf (Arena.Extends.refl a) he hinv0
                ⟨1, ⟨0, by omega⟩, by rw [hdecE]; unfold whnf; rfl⟩
            · simp only [↓reduceIte] at h
              cases hbd : env.body (a.nodeAt e.toNat).aux.toUInt32 with
              | none =>
                rw [hbd] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                have hbdE : (a.decodeEnv env).body (a.nodeAt e.toNat).aux.toUInt32 = none := by
                  rw [decodeEnv_body, hbd]; rfl
                exact mkRes hwf (Arena.Extends.refl a) he hinv0
                  ⟨1, ⟨0, by omega⟩, by rw [hdecE]; unfold whnf; simp [hbdE]; rfl⟩
              | some b =>
                rw [hbd] at h; dsimp only at h
                cases hrec : whnfFast env a memo0 b true fuel' with
                | error err => rw [hrec] at h; cases h
                | ok p1 =>
                  rcases p1 with ⟨⟨a1, w1, m1⟩, r1⟩
                  rw [hrec] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                  have hbLt : b.toNat < a.size := fastEnvWF_body_lt henv hbd
                  obtain ⟨hwf1, hext1, hw1, hm1, hwit1⟩ := ih fuel' (by omega) hwf henv hbLt hinv0 hrec
                  have hbdE : (a.decodeEnv env).body (a.nodeAt e.toNat).aux.toUInt32 = some (a.decode b.toNat) := by
                    rw [decodeEnv_body, hbd]; rfl
                  obtain ⟨fb, rb, hwb⟩ := hwit1
                  exact mkRes hwf1 hext1 hw1 hm1
                    ⟨fb + 1, ⟨rb.val, by omega⟩, by rw [hdecE]; unfold whnf; simp [hbdE, hwb]; rfl⟩
          · simp only [hconst, Bool.false_eq_true, ↓reduceIte] at h
            by_cases happ : ((a.nodeAt e.toNat).tag == tagApp) = true
            · simp only [happ, ↓reduceIte] at h
              cases hunr : unrollAppSpine a e [] with
              | mk head args =>
                rw [hunr] at h; dsimp only at h
                obtain ⟨hhead, hargs, hsp⟩ := unrollAppSpine_spec e a [] head args hwf he
                  (fun _ hm => by cases hm) hunr
                have hdecE : a.decode e.toNat =
                    mkAppSpine (a.decode head.toNat) (args.map (fun x => a.decode x.toNat)) := hsp.symm
                cases hwfH : whnfFast env a memo0 head ud fuel' with
                | error err => rw [hwfH] at h; cases h
                | ok p1 =>
                  rcases p1 with ⟨⟨a1, f, m1⟩, r1⟩
                  rw [hwfH] at h; dsimp only at h
                  obtain ⟨hwf1, hext1, hf1, hm1, hwitH⟩ := ih fuel' (by omega) hwf henv hhead hinv0 hwfH
                  have hargs1 : ∀ x ∈ args, x.toNat < a1.size :=
                    fun x hx => Nat.lt_of_lt_of_le (hargs x hx) hext1.sizeLe
                  have hmap1 : args.map (fun x => a1.decode x.toNat) = args.map (fun x => a.decode x.toNat) := by
                    apply List.map_congr_left; intro x hx; exact decode_extends hext1 _ (hargs x hx)
                  cases hpeel : peelLamsFast a1 f args #[] with
                  | mk body pr =>
                    rcases pr with ⟨consumed, rem⟩
                    rw [hpeel] at h; dsimp only at h
                    obtain ⟨hbody, hcons, hrem, hpeelE⟩ := peelLamsFast_spec args a1 f #[] body consumed rem
                      hwf1 hf1 hargs1 (fun _ hj => by simp at hj) hpeel
                    have hSim0 : WhnfSim (a.decodeEnv env) ud (a.decode head.toNat) (substManyExpr (a1.decode f.toNat) #[] 0) := by
                      rw [substManyExpr_empty]; exact whnfWit_to_sim hwitH
                    have hSim : WhnfSim (a.decodeEnv env) ud (a.decode e.toNat)
                        (mkAppSpine (substManyExpr (a1.decode body.toNat) (consumed.map (fun x => a1.decode x.toNat)) 0)
                          (rem.map (fun x => a1.decode x.toNat))) := by
                      rw [hdecE, ← hmap1]
                      exact peelLamsExpr_sim _ _ _ #[] _ _ _ hSim0 (by simpa using hpeelE)
                    by_cases hcz : consumed.size > 0
                    · simp only [hcz, ↓reduceIte] at h
                      cases hsm : substManyFast a1 body consumed with
                      | error err => rw [hsm] at h; cases h
                      | ok p2 =>
                        rcases p2 with ⟨a2, next0⟩
                        rw [hsm] at h; dsimp only at h
                        obtain ⟨hwf2, hext2, hnext0, hdnext0⟩ := substManyFast_spec hwf1 hbody hcons hsm
                        have hrem2 : ∀ x ∈ rem, x.toNat < a2.size :=
                          fun x hx => Nat.lt_of_lt_of_le (hrem x hx) hext2.sizeLe
                        cases hrb : rebuildAppSpine a2 next0 rem with
                        | error err => rw [hrb] at h; cases h
                        | ok p3 =>
                          rcases p3 with ⟨a3, next⟩
                          rw [hrb] at h; dsimp only at h
                          obtain ⟨hwf3, hext3, hnext, hdnext⟩ := rebuildAppSpine_spec rem a2 next0 a3 next
                            hwf2 hnext0 hrem2 hrb
                          have hext13 := hext2.trans hext3
                          have henv1 := fastEnvWF_extends hext1 henv
                          have henv3 := fastEnvWF_extends hext13 henv1
                          have hm3 := whnfMemoInv_extends hext13 henv1 hm1
                          cases hrec : whnfFast env a3 m1 next ud r1.val with
                          | error err => rw [hrec] at h; cases h
                          | ok p4 =>
                            rcases p4 with ⟨⟨a4, w4, m4⟩, r2⟩
                            rw [hrec] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                            obtain ⟨hwf4, hext4, hw4, hm4, hwit4⟩ :=
                              ih r1.val (by omega) hwf3 henv3 hnext hm3 hrec
                            have hext03 := hext1.trans hext13
                            rw [decodeEnv_extends hext03 henv, hdnext, hdnext0] at hwit4
                            have hremMap : rem.map (fun x => a2.decode x.toNat) = rem.map (fun x => a1.decode x.toNat) := by
                              apply List.map_congr_left; intro x hx; exact decode_extends hext2 _ (hrem x hx)
                            rw [hremMap] at hwit4
                            exact mkRes hwf4 (hext03.trans hext4) hw4 hm4 (hSim _ hwit4)
                    · simp only [hcz, ↓reduceIte] at h
                      -- consumed.size = 0 ⇒ body = f, consumed = #[], rem = args, and f is not a lam (if args ≠ [])
                      have hcons0 : consumed = #[] := by
                        cases consumed with | mk l => cases l with | nil => rfl | cons _ _ => simp at hcz
                      have hpeelNil : body = f ∧ rem = args := by
                        cases args with
                        | nil => unfold peelLamsFast at hpeel; simp at hpeel; exact ⟨hpeel.1.symm, hpeel.2.2⟩
                        | cons a0 rs =>
                          unfold peelLamsFast at hpeel
                          by_cases hl : ((a1.nodeAt f.toNat).tag == tagLam) = true
                          · simp only [hl, ↓reduceIte] at hpeel
                            -- Impossible since peelLamsFast only pushes onto consumed!
                            exfalso
                            have hsz : ∀ (l : List NodeId) (c : NodeId) (cs : Array NodeId),
                                cs.size ≤ (peelLamsFast a1 c l cs).2.1.size := by
                              intro l; induction l with
                              | nil => intro _ _; simp [peelLamsFast]
                              | cons _ _ ihl =>
                                intro c cs; unfold peelLamsFast; dsimp only; split
                                · exact Nat.le_trans (by simp) (ihl _ _)
                                · exact Nat.le_refl _
                            have hle := hsz rs (a1.nodeAt f.toNat).c1 (#[].push a0)
                            rw [hpeel, hcons0] at hle; simp at hle
                          · simp only [hl, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hpeel
                            exact ⟨hpeel.1.symm, hpeel.2.2.symm⟩
                      have hbodyEq : body = f := hpeelNil.1
                      have hremEq : rem = args := hpeelNil.2
                      rw [hbodyEq, hremEq] at hSim hpeelE
                      -- Also f is not a lam if args ≠ [], hence mkAppSpine f args is already a WHNF!
                      have hNotLam : args ≠ [] → ∀ A b, a1.decode f.toNat ≠ .lam A b := by
                        intro hne A b heq
                        cases args with
                        | nil => exact hne rfl
                        | cons a0 rs =>
                          unfold peelLamsExpr at hpeelE
                          rw [heq] at hpeelE
                          have hsz : ∀ (l : List Expr) (c : Expr) (cs : Array Expr),
                              cs.size ≤ (peelLamsExpr c l cs).2.1.size := by
                            intro l; induction l with
                            | nil => intro _ _; simp [peelLamsExpr]
                            | cons _ _ ihl =>
                              intro c cs; unfold peelLamsExpr; cases c with
                              | lam _ _ => exact Nat.le_trans (by simp) (ihl _ _)
                              | _ => exact Nat.le_refl _
                          have hle := hsz (rs.map (fun x => a1.decode x.toNat)) b (#[].push (a1.decode a0.toNat))
                          simp only [List.map_cons, Array.map_empty] at hpeelE
                          rw [hpeelE, hcons0] at hle; simp at hle
                      have hWhnfSpine : WhnfWit (a.decodeEnv env) ud
                          (mkAppSpine (a1.decode f.toNat) (args.map (fun x => a1.decode x.toNat)))
                          (mkAppSpine (a1.decode f.toNat) (args.map (fun x => a1.decode x.toNat))) := by
                        obtain ⟨ff, rf, hwfF⟩ := hwitH
                        have hidemF := whnf_idem ff hwfF
                        cases args with
                        | nil => exact hidemF
                        | cons a0 rs =>
                          have hnl := hNotLam (by simp)
                          -- Induction on rs starting from .app f a0
                          have hStep1 : WhnfWit (a.decodeEnv env) ud
                              (.app (a1.decode f.toNat) (a1.decode a0.toNat))
                              (.app (a1.decode f.toNat) (a1.decode a0.toNat)) := by
                            obtain ⟨fi, ri, hwi⟩ := hidemF
                            refine ⟨fi + 1, ⟨ri.val, by omega⟩, ?_⟩
                            unfold whnf; dsimp only; rw [hwi]; dsimp only
                            cases hfd : a1.decode f.toNat with
                            | lam A b => exact absurd hfd (hnl A b)
                            | _ => rfl
                          have hGrow : ∀ (l : List Expr) (hd : Expr),
                              WhnfWit (a.decodeEnv env) ud hd hd → (∀ A b, hd ≠ .lam A b) →
                              WhnfWit (a.decodeEnv env) ud (mkAppSpine hd l) (mkAppSpine hd l) := by
                            intro l; induction l with
                            | nil => intro _ hw _; exact hw
                            | cons x xs ihl =>
                              intro hd hw hnd
                              apply ihl (.app hd x) _ (fun _ _ hc => by cases hc)
                              obtain ⟨fi, ri, hwi⟩ := hw
                              refine ⟨fi + 1, ⟨ri.val, by omega⟩, ?_⟩
                              unfold whnf; dsimp only; rw [hwi]; dsimp only
                              cases hd with
                              | lam A b => exact absurd rfl (hnd A b)
                              | _ => rfl
                          exact hGrow (rs.map (fun x => a1.decode x.toNat)) _ hStep1 (fun _ _ hc => by cases hc)
                      have hWitRebuilt : WhnfWit (a.decodeEnv env) ud (a.decode e.toNat)
                          (mkAppSpine (a1.decode f.toNat) (args.map (fun x => a1.decode x.toNat))) := by
                        have hSim' := hSim _ (by simp only [hcons0, Array.map_empty, substManyExpr_empty]; exact hWhnfSpine)
                        exact hSim'
                      by_cases hfh : (f == head) = true
                      · simp only [hfh, ↓reduceIte, okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                        have hfEq : f = head := beq_iff_eq.mp hfh
                        subst hfEq
                        rw [decode_extends hext1 _ hhead, hmap1, ← hdecE] at hWitRebuilt
                        exact mkRes hwf1 hext1 (Nat.lt_of_lt_of_le he hext1.sizeLe) hm1 (by rw [decode_extends hext1 _ he]; exact hWitRebuilt)
                      · simp only [hfh, Bool.false_eq_true, ↓reduceIte] at h
                        cases hrb : rebuildAppSpine a1 f args with
                        | error err => rw [hrb] at h; cases h
                        | ok p2 =>
                          rcases p2 with ⟨a2, rebuilt⟩
                          rw [hrb] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                          obtain ⟨hwf2, hext2, hreb, hdreb⟩ := rebuildAppSpine_spec args a1 f a2 rebuilt
                            hwf1 hf1 hargs1 hrb
                          have hm2 := whnfMemoInv_extends hext2 (fastEnvWF_extends hext1 henv) hm1
                          rw [← hdreb] at hWitRebuilt
                          exact mkRes hwf2 (hext1.trans hext2) hreb hm2 hWitRebuilt
            · simp only [happ, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hfst : ((a.nodeAt e.toNat).tag == tagFst) = true
              · simp only [hfst, ↓reduceIte] at h
                have htag : (a.nodeAt e.toNat).tag = tagFst := beq_iff_eq.mp hfst
                have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htag]; decide)
                have hdecE : a.decode e.toNat = .fst (a.decode (a.nodeAt e.toNat).c0.toNat) := by
                  rw [decode_of_nodeAt hwf he, htag]; rfl
                cases hw0 : whnfFast env a memo0 (a.nodeAt e.toNat).c0 ud fuel' with
                | error err => rw [hw0] at h; cases h
                | ok p1 =>
                  rcases p1 with ⟨⟨a1, pw, m1⟩, r1⟩
                  rw [hw0] at h; dsimp only at h
                  obtain ⟨hwf1, hext1, hpw, hm1, hwit1⟩ :=
                    ih fuel' (by omega) hwf henv (Nat.lt_trans hc0 he) hinv0 hw0
                  by_cases hpair : ((a1.nodeAt pw.toNat).tag == tagPair) = true
                  · simp only [hpair, ↓reduceIte] at h
                    have hptag : (a1.nodeAt pw.toNat).tag = tagPair := beq_iff_eq.mp hpair
                    have hpa := hwf1.acyclic pw.toNat hpw; unfold NodeAcyclic at hpa
                    have hpc2 : (a1.nodeAt pw.toNat).c2.toNat < pw.toNat := hpa.2.2.1 (by rw [hptag]; decide)
                    have hdPair : a1.decode pw.toNat =
                        .pair (a1.decode (a1.nodeAt pw.toNat).c0.toNat) (a1.decode (a1.nodeAt pw.toNat).c1.toNat)
                              (a1.decode (a1.nodeAt pw.toNat).c2.toNat) (a1.decode (a1.nodeAt pw.toNat).c3.toNat) := by
                      rw [decode_of_nodeAt hwf1 hpw, hptag]; rfl
                    cases hrec : whnfFast env a1 m1 (a1.nodeAt pw.toNat).c2 ud r1.val with
                    | error err => rw [hrec] at h; cases h
                    | ok p2 =>
                      rcases p2 with ⟨⟨a2, w2, m2⟩, r2⟩
                      rw [hrec] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                      obtain ⟨hwf2, hext2, hw2, hm2, hwit2⟩ :=
                        ih r1.val (by omega) hwf1 (fastEnvWF_extends hext1 henv) (Nat.lt_trans hpc2 hpw) hm1 hrec
                      rw [decodeEnv_extends hext1 henv] at hwit2
                      rw [hdPair] at hwit1
                      obtain ⟨f, rf1, rf2, hwA, hwB⟩ := whnf_seq_budget hwit1 hwit2
                      exact mkRes hwf2 (hext1.trans hext2) hw2 hm2
                        ⟨f + 1, ⟨rf2.val, by omega⟩, by rw [hdecE]; unfold whnf; dsimp only; rw [hwA]; dsimp only; rw [hwB]; rfl⟩
                  · simp only [hpair, Bool.false_eq_true, ↓reduceIte] at h
                    have hnp := decode_ne_pair hwf1 hpw (ne_of_beq_false hpair)
                    have hStuck := whnfWit_stuck_fst hwit1 hnp
                    by_cases hsame : (pw == (a.nodeAt e.toNat).c0) = true
                    · simp only [hsame, ↓reduceIte, okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                      have hpeq := beq_iff_eq.mp hsame; subst hpeq
                      rw [decode_extends hext1 _ (Nat.lt_trans hc0 he), ← hdecE, ← decode_extends hext1 _ he] at hStuck
                      exact mkRes hwf1 hext1 (Nat.lt_of_lt_of_le he hext1.sizeLe) hm1 (by rw [decode_extends hext1 _ he]; exact by rw [decode_extends hext1 _ he] at hStuck; exact hStuck)
                    · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h
                      cases hmk : a1.mkFst pw with
                      | error err => rw [hmk] at h; cases h
                      | ok p2 =>
                        rcases p2 with ⟨a2, res⟩
                        rw [hmk] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                        obtain ⟨hwf2, hext2, hres, hdres⟩ := mkFst_spec hwf1 hpw hmk
                        have hm2 := whnfMemoInv_extends hext2 (fastEnvWF_extends hext1 henv) hm1
                        exact mkRes hwf2 (hext1.trans hext2) hres hm2 (by rw [hdecE, hdres]; exact hStuck)
              · simp only [hfst, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hsnd : ((a.nodeAt e.toNat).tag == tagSnd) = true
                · simp only [hsnd, ↓reduceIte] at h
                  have htag : (a.nodeAt e.toNat).tag = tagSnd := beq_iff_eq.mp hsnd
                  have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htag]; decide)
                  have hdecE : a.decode e.toNat = .snd (a.decode (a.nodeAt e.toNat).c0.toNat) := by
                    rw [decode_of_nodeAt hwf he, htag]; rfl
                  cases hw0 : whnfFast env a memo0 (a.nodeAt e.toNat).c0 ud fuel' with
                  | error err => rw [hw0] at h; cases h
                  | ok p1 =>
                    rcases p1 with ⟨⟨a1, pw, m1⟩, r1⟩
                    rw [hw0] at h; dsimp only at h
                    obtain ⟨hwf1, hext1, hpw, hm1, hwit1⟩ :=
                      ih fuel' (by omega) hwf henv (Nat.lt_trans hc0 he) hinv0 hw0
                    by_cases hpair : ((a1.nodeAt pw.toNat).tag == tagPair) = true
                    · simp only [hpair, ↓reduceIte] at h
                      have hptag : (a1.nodeAt pw.toNat).tag = tagPair := beq_iff_eq.mp hpair
                      have hpa := hwf1.acyclic pw.toNat hpw; unfold NodeAcyclic at hpa
                      have hpc3 : (a1.nodeAt pw.toNat).c3.toNat < pw.toNat := hpa.2.2.2 (by rw [hptag]; decide)
                      have hdPair : a1.decode pw.toNat =
                          .pair (a1.decode (a1.nodeAt pw.toNat).c0.toNat) (a1.decode (a1.nodeAt pw.toNat).c1.toNat)
                                (a1.decode (a1.nodeAt pw.toNat).c2.toNat) (a1.decode (a1.nodeAt pw.toNat).c3.toNat) := by
                        rw [decode_of_nodeAt hwf1 hpw, hptag]; rfl
                      cases hrec : whnfFast env a1 m1 (a1.nodeAt pw.toNat).c3 ud r1.val with
                      | error err => rw [hrec] at h; cases h
                      | ok p2 =>
                        rcases p2 with ⟨⟨a2, w2, m2⟩, r2⟩
                        rw [hrec] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                        obtain ⟨hwf2, hext2, hw2, hm2, hwit2⟩ :=
                          ih r1.val (by omega) hwf1 (fastEnvWF_extends hext1 henv) (Nat.lt_trans hpc3 hpw) hm1 hrec
                        rw [decodeEnv_extends hext1 henv] at hwit2
                        rw [hdPair] at hwit1
                        obtain ⟨f, rf1, rf2, hwA, hwB⟩ := whnf_seq_budget hwit1 hwit2
                        exact mkRes hwf2 (hext1.trans hext2) hw2 hm2
                          ⟨f + 1, ⟨rf2.val, by omega⟩, by rw [hdecE]; unfold whnf; dsimp only; rw [hwA]; dsimp only; rw [hwB]; rfl⟩
                    · simp only [hpair, Bool.false_eq_true, ↓reduceIte] at h
                      have hnp := decode_ne_pair hwf1 hpw (ne_of_beq_false hpair)
                      have hStuck := whnfWit_stuck_snd hwit1 hnp
                      by_cases hsame : (pw == (a.nodeAt e.toNat).c0) = true
                      · simp only [hsame, ↓reduceIte, okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                        have hpeq := beq_iff_eq.mp hsame; subst hpeq
                        rw [decode_extends hext1 _ (Nat.lt_trans hc0 he), ← hdecE, ← decode_extends hext1 _ he] at hStuck
                        exact mkRes hwf1 hext1 (Nat.lt_of_lt_of_le he hext1.sizeLe) hm1 (by rw [decode_extends hext1 _ he]; exact by rw [decode_extends hext1 _ he] at hStuck; exact hStuck)
                      · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h
                        cases hmk : a1.mkSnd pw with
                        | error err => rw [hmk] at h; cases h
                        | ok p2 =>
                          rcases p2 with ⟨a2, res⟩
                          rw [hmk] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                          obtain ⟨hwf2, hext2, hres, hdres⟩ := mkSnd_spec hwf1 hpw hmk
                          have hm2 := whnfMemoInv_extends hext2 (fastEnvWF_extends hext1 henv) hm1
                          exact mkRes hwf2 (hext1.trans hext2) hres hm2 (by rw [hdecE, hdres]; exact hStuck)
                · simp only [hsnd, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases helimNat : ((a.nodeAt e.toNat).tag == tagElimNat) = true
                  · simp only [helimNat, ↓reduceIte] at h
                    have htag : (a.nodeAt e.toNat).tag = tagElimNat := beq_iff_eq.mp helimNat
                    have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htag]; decide)
                    have hc1 : (a.nodeAt e.toNat).c1.toNat < e.toNat := ha.2.1 (by rw [htag]; decide)
                    have hc2 : (a.nodeAt e.toNat).c2.toNat < e.toNat := ha.2.2.1 (by rw [htag]; decide)
                    have hc3 : (a.nodeAt e.toNat).c3.toNat < e.toNat := ha.2.2.2 (by rw [htag]; decide)
                    have hdecE : a.decode e.toNat =
                        .elimNat (a.decode (a.nodeAt e.toNat).c0.toNat) (a.decode (a.nodeAt e.toNat).c1.toNat)
                                 (a.decode (a.nodeAt e.toNat).c2.toNat) (a.decode (a.nodeAt e.toNat).c3.toNat) := by
                      rw [decode_of_nodeAt hwf he, htag]; rfl
                    cases hw0 : whnfFast env a memo0 (a.nodeAt e.toNat).c3 ud fuel' with
                    | error err => rw [hw0] at h; cases h
                    | ok p1 =>
                      rcases p1 with ⟨⟨a1, s, m1⟩, r1⟩
                      rw [hw0] at h; dsimp only at h
                      obtain ⟨hwf1, hext1, hs1, hm1, hwit1⟩ :=
                        ih fuel' (by omega) hwf henv (Nat.lt_trans hc3 he) hinv0 hw0
                      have henv1 := fastEnvWF_extends hext1 henv
                      by_cases hzero : ((a1.nodeAt s.toNat).tag == tagZero) = true
                      · simp only [hzero, ↓reduceIte] at h
                        have hstag : (a1.nodeAt s.toNat).tag = tagZero := beq_iff_eq.mp hzero
                        have hds : a1.decode s.toNat = .zero := by rw [decode_of_nodeAt hwf1 hs1, hstag]; rfl
                        cases hrec : whnfFast env a1 m1 (a.nodeAt e.toNat).c1 ud r1.val with
                        | error err => rw [hrec] at h; cases h
                        | ok p2 =>
                          rcases p2 with ⟨⟨a2, w2, m2⟩, r2⟩
                          rw [hrec] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                          obtain ⟨hwf2, hext2, hw2, hm2, hwit2⟩ :=
                            ih r1.val (by omega) hwf1 henv1 (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) hext1.sizeLe) hm1 hrec
                          rw [decodeEnv_extends hext1 henv, decode_extends hext1 _ (Nat.lt_trans hc1 he)] at hwit2
                          rw [hds] at hwit1
                          obtain ⟨f, rf1, rf2, hwA, hwB⟩ := whnf_seq_budget hwit1 hwit2
                          exact mkRes hwf2 (hext1.trans hext2) hw2 hm2
                            ⟨f + 1, ⟨rf2.val, by omega⟩, by rw [hdecE]; unfold whnf; dsimp only; rw [hwA]; dsimp only; rw [hwB]; rfl⟩
                      · simp only [hzero, Bool.false_eq_true, ↓reduceIte] at h
                        by_cases hnatLit : ((a1.nodeAt s.toNat).tag == tagNatLit) = true
                        · simp only [hnatLit, ↓reduceIte] at h
                          have hstag : (a1.nodeAt s.toNat).tag = tagNatLit := beq_iff_eq.mp hnatLit
                          have hds : a1.decode s.toNat = .natLit (a1.nodeAt s.toNat).aux := by
                            rw [decode_of_nodeAt hwf1 hs1, hstag]; rfl
                          by_cases haux0 : ((a1.nodeAt s.toNat).aux == 0) = true
                          · simp only [haux0, ↓reduceIte] at h
                            cases hrec : whnfFast env a1 m1 (a.nodeAt e.toNat).c1 ud r1.val with
                            | error err => rw [hrec] at h; cases h
                            | ok p2 =>
                              rcases p2 with ⟨⟨a2, w2, m2⟩, r2⟩
                              rw [hrec] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                              rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                              obtain ⟨hwf2, hext2, hw2, hm2, hwit2⟩ :=
                                ih r1.val (by omega) hwf1 henv1 (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) hext1.sizeLe) hm1 hrec
                              rw [decodeEnv_extends hext1 henv, decode_extends hext1 _ (Nat.lt_trans hc1 he)] at hwit2
                              rw [hds] at hwit1
                              obtain ⟨f, rf1, rf2, hwA, hwB⟩ := whnf_seq_budget hwit1 hwit2
                              exact mkRes hwf2 (hext1.trans hext2) hw2 hm2
                                ⟨f + 1, ⟨rf2.val, by omega⟩, by rw [hdecE]; unfold whnf; dsimp only; rw [hwA]; simp only [haux0, ↓reduceIte]; rw [hwB]; rfl⟩
                          · simp only [haux0, Bool.false_eq_true, ↓reduceIte] at h
                            generalize hbuild : (do
                              let (a2, k) ← if (a1.nodeAt s.toNat).aux == 1 then a1.mkZero else a1.mkNatLit ((a1.nodeAt s.toNat).aux - 1)
                              let (a3, ih_) ← a2.mkElimNat (a.nodeAt e.toNat).c0 (a.nodeAt e.toNat).c1 (a.nodeAt e.toNat).c2 k
                              subst2Fast a3 (a.nodeAt e.toNat).c2 k ih_) = bres
                            rw [hbuild] at h
                            cases bres with
                            | error err => cases h
                            | ok p4 =>
                              rcases p4 with ⟨a4, next⟩
                              dsimp only at h
                              obtain ⟨a2, k, hwf2, hext2, hkLt, hdk, hrest1⟩ :
                                  ∃ a2 k, a2.WF ∧ a1.Extends a2 ∧ k.toNat < a2.size ∧
                                    a2.decode k.toNat = (if (a1.nodeAt s.toNat).aux == 1 then .zero else .natLit ((a1.nodeAt s.toNat).aux - 1)) ∧
                                    (do
                                      let (a3, ih_) ← a2.mkElimNat (a.nodeAt e.toNat).c0 (a.nodeAt e.toNat).c1 (a.nodeAt e.toNat).c2 k
                                      subst2Fast a3 (a.nodeAt e.toNat).c2 k ih_) = .ok (a4, next) := by
                                by_cases h1 : ((a1.nodeAt s.toNat).aux == 1) = true
                                · simp only [h1, ↓reduceIte] at hbuild ⊢
                                  obtain ⟨⟨a2, k⟩, hk, hr⟩ := bind_ok_inv hbuild
                                  obtain ⟨wf2, e2, kl, dk⟩ := mkZero_spec hwf1 hk
                                  exact ⟨a2, k, wf2, e2, kl, dk, hr⟩
                                · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hbuild ⊢
                                  obtain ⟨⟨a2, k⟩, hk, hr⟩ := bind_ok_inv hbuild
                                  obtain ⟨wf2, e2, kl, dk⟩ := mkNatLit_spec hwf1 hk
                                  exact ⟨a2, k, wf2, e2, kl, dk, hr⟩
                              obtain ⟨⟨a3, ihN⟩, hih, hsub⟩ := bind_ok_inv hrest1
                              have hext02 := hext1.trans hext2
                              obtain ⟨hwf3, hext3, hihLt, hdih⟩ := mkElimNat_spec hwf2
                                (Nat.lt_of_lt_of_le (Nat.lt_trans hc0 he) hext02.sizeLe)
                                (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) hext02.sizeLe)
                                (Nat.lt_of_lt_of_le (Nat.lt_trans hc2 he) hext02.sizeLe) hkLt hih
                              have hext03 := hext02.trans hext3
                              obtain ⟨hwf4, hext4, hnextLt, hdnext⟩ := subst2Fast_spec hwf3
                                (Nat.lt_of_lt_of_le (Nat.lt_trans hc2 he) hext03.sizeLe)
                                (Nat.lt_of_lt_of_le hkLt hext3.sizeLe) hihLt hsub
                              have hext14 := hext2.trans (hext3.trans hext4)
                              have henv4 := fastEnvWF_extends hext14 henv1
                              have hm4 := whnfMemoInv_extends hext14 henv1 hm1
                              cases hrec : whnfFast env a4 m1 next ud r1.val with
                              | error err => rw [hrec] at h; cases h
                              | ok p5 =>
                                rcases p5 with ⟨⟨a5, w5, m5⟩, r2⟩
                                rw [hrec] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                                rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                                obtain ⟨hwf5, hext5, hw5, hm5, hwit5⟩ := ih r1.val (by omega) hwf4 henv4 hnextLt hm4 hrec
                                have hext04 := hext1.trans hext14
                                rw [decodeEnv_extends hext04 henv, hdnext,
                                    decode_extends hext03 _ (Nat.lt_trans hc2 he),
                                    decode_extends hext3 _ hkLt, hdih,
                                    decode_extends hext02 _ (Nat.lt_trans hc0 he),
                                    decode_extends hext02 _ (Nat.lt_trans hc1 he),
                                    decode_extends hext02 _ (Nat.lt_trans hc2 he), hdk] at hwit5
                                rw [hds] at hwit1
                                obtain ⟨f, rf1, rf2, hwA, hwB⟩ := whnf_seq_budget hwit1 hwit5
                                exact mkRes hwf5 (hext04.trans hext5) hw5 hm5
                                  ⟨f + 1, ⟨rf2.val, by omega⟩, by rw [hdecE]; unfold whnf; dsimp only; rw [hwA]; simp only [haux0, Bool.false_eq_true, ↓reduceIte]; rw [hwB]; rfl⟩
                        · simp only [hnatLit, Bool.false_eq_true, ↓reduceIte] at h
                          by_cases hsucc : ((a1.nodeAt s.toNat).tag == tagSucc) = true
                          · simp only [hsucc, ↓reduceIte] at h
                            have hstag : (a1.nodeAt s.toNat).tag = tagSucc := beq_iff_eq.mp hsucc
                            have hsa := hwf1.acyclic s.toNat hs1; unfold NodeAcyclic at hsa
                            have hsc0 : (a1.nodeAt s.toNat).c0.toNat < s.toNat := hsa.1 (by rw [hstag]; decide)
                            have hds : a1.decode s.toNat = .succ (a1.decode (a1.nodeAt s.toNat).c0.toNat) := by
                              rw [decode_of_nodeAt hwf1 hs1, hstag]; rfl
                            generalize hbuild : (do
                              let (a2, ih_) ← a1.mkElimNat (a.nodeAt e.toNat).c0 (a.nodeAt e.toNat).c1 (a.nodeAt e.toNat).c2 (a1.nodeAt s.toNat).c0
                              subst2Fast a2 (a.nodeAt e.toNat).c2 (a1.nodeAt s.toNat).c0 ih_) = bres
                            rw [hbuild] at h
                            cases bres with
                            | error err => cases h
                            | ok p3 =>
                              rcases p3 with ⟨a3, next⟩
                              dsimp only at h
                              obtain ⟨⟨a2, ihN⟩, hih, hsub⟩ := bind_ok_inv hbuild
                              obtain ⟨hwf2, hext2, hihLt, hdih⟩ := mkElimNat_spec hwf1
                                (Nat.lt_of_lt_of_le (Nat.lt_trans hc0 he) hext1.sizeLe)
                                (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) hext1.sizeLe)
                                (Nat.lt_of_lt_of_le (Nat.lt_trans hc2 he) hext1.sizeLe)
                                (Nat.lt_trans hsc0 hs1) hih
                              have hext02 := hext1.trans hext2
                              obtain ⟨hwf3, hext3, hnextLt, hdnext⟩ := subst2Fast_spec hwf2
                                (Nat.lt_of_lt_of_le (Nat.lt_trans hc2 he) hext02.sizeLe)
                                (Nat.lt_of_lt_of_le (Nat.lt_trans hsc0 hs1) hext2.sizeLe) hihLt hsub
                              have hext13 := hext2.trans hext3
                              have henv3 := fastEnvWF_extends hext13 henv1
                              have hm3 := whnfMemoInv_extends hext13 henv1 hm1
                              cases hrec : whnfFast env a3 m1 next ud r1.val with
                              | error err => rw [hrec] at h; cases h
                              | ok p4 =>
                                rcases p4 with ⟨⟨a4, w4, m4⟩, r2⟩
                                rw [hrec] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                                rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                                obtain ⟨hwf4, hext4, hw4, hm4, hwit4⟩ := ih r1.val (by omega) hwf3 henv3 hnextLt hm3 hrec
                                have hext03 := hext1.trans hext13
                                rw [decodeEnv_extends hext03 henv, hdnext,
                                    decode_extends hext02 _ (Nat.lt_trans hc2 he),
                                    decode_extends hext2 _ (Nat.lt_trans hsc0 hs1), hdih,
                                    decode_extends hext1 _ (Nat.lt_trans hc0 he),
                                    decode_extends hext1 _ (Nat.lt_trans hc1 he),
                                    decode_extends hext1 _ (Nat.lt_trans hc2 he)] at hwit4
                                rw [hds] at hwit1
                                obtain ⟨f, rf1, rf2, hwA, hwB⟩ := whnf_seq_budget hwit1 hwit4
                                exact mkRes hwf4 (hext03.trans hext4) hw4 hm4
                                  ⟨f + 1, ⟨rf2.val, by omega⟩, by rw [hdecE]; unfold whnf; dsimp only; rw [hwA]; dsimp only; rw [hwB]; rfl⟩
                          · simp only [hsucc, Bool.false_eq_true, ↓reduceIte] at h
                            have hStuck := whnfWit_stuck_elimNat hwit1
                              (decode_ne_zero hwf1 hs1 (ne_of_beq_false hzero))
                              (decode_ne_natLit hwf1 hs1 (ne_of_beq_false hnatLit))
                              (decode_ne_succ hwf1 hs1 (ne_of_beq_false hsucc))
                              (m := a.decode (a.nodeAt e.toNat).c0.toNat)
                              (b := a.decode (a.nodeAt e.toNat).c1.toNat)
                              (st := a.decode (a.nodeAt e.toNat).c2.toNat)
                            by_cases hsame : (s == (a.nodeAt e.toNat).c3) = true
                            · simp only [hsame, ↓reduceIte, okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                              rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                              have hseq := beq_iff_eq.mp hsame; subst hseq
                              rw [decode_extends hext1 _ (Nat.lt_trans hc3 he), ← hdecE, ← decode_extends hext1 _ he] at hStuck
                              exact mkRes hwf1 hext1 (Nat.lt_of_lt_of_le he hext1.sizeLe) hm1 (by rw [decode_extends hext1 _ he]; exact by rw [decode_extends hext1 _ he] at hStuck; exact hStuck)
                            · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h
                              cases hmk : a1.mkElimNat (a.nodeAt e.toNat).c0 (a.nodeAt e.toNat).c1 (a.nodeAt e.toNat).c2 s with
                              | error err => rw [hmk] at h; cases h
                              | ok p2 =>
                                rcases p2 with ⟨a2, res⟩
                                rw [hmk] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                                rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                                obtain ⟨hwf2, hext2, hres, hdres⟩ := mkElimNat_spec hwf1
                                  (Nat.lt_of_lt_of_le (Nat.lt_trans hc0 he) hext1.sizeLe)
                                  (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) hext1.sizeLe)
                                  (Nat.lt_of_lt_of_le (Nat.lt_trans hc2 he) hext1.sizeLe) hs1 hmk
                                rw [decode_extends hext1 _ (Nat.lt_trans hc0 he),
                                    decode_extends hext1 _ (Nat.lt_trans hc1 he),
                                    decode_extends hext1 _ (Nat.lt_trans hc2 he)] at hdres
                                have hm2 := whnfMemoInv_extends hext2 henv1 hm1
                                exact mkRes hwf2 (hext1.trans hext2) hres hm2 (by rw [hdecE, hdres]; exact hStuck)
                  · simp only [helimNat, Bool.false_eq_true, ↓reduceIte] at h
                    by_cases hcase : ((a.nodeAt e.toNat).tag == tagCase) = true
                    · simp only [hcase, ↓reduceIte] at h
                      have htag : (a.nodeAt e.toNat).tag = tagCase := beq_iff_eq.mp hcase
                      have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htag]; decide)
                      have hc1 : (a.nodeAt e.toNat).c1.toNat < e.toNat := ha.2.1 (by rw [htag]; decide)
                      have hc2 : (a.nodeAt e.toNat).c2.toNat < e.toNat := ha.2.2.1 (by rw [htag]; decide)
                      have hc3 : (a.nodeAt e.toNat).c3.toNat < e.toNat := ha.2.2.2 (by rw [htag]; decide)
                      have hdecE : a.decode e.toNat =
                          .case (a.decode (a.nodeAt e.toNat).c0.toNat) (a.decode (a.nodeAt e.toNat).c1.toNat)
                                (a.decode (a.nodeAt e.toNat).c2.toNat) (a.decode (a.nodeAt e.toNat).c3.toNat) := by
                        rw [decode_of_nodeAt hwf he, htag]; rfl
                      cases hw0 : whnfFast env a memo0 (a.nodeAt e.toNat).c3 ud fuel' with
                      | error err => rw [hw0] at h; cases h
                      | ok p1 =>
                        rcases p1 with ⟨⟨a1, s, m1⟩, r1⟩
                        rw [hw0] at h; dsimp only at h
                        obtain ⟨hwf1, hext1, hs1, hm1, hwit1⟩ :=
                          ih fuel' (by omega) hwf henv (Nat.lt_trans hc3 he) hinv0 hw0
                        have henv1 := fastEnvWF_extends hext1 henv
                        by_cases hinl : ((a1.nodeAt s.toNat).tag == tagInl) = true
                        · simp only [hinl, ↓reduceIte] at h
                          have hstag : (a1.nodeAt s.toNat).tag = tagInl := beq_iff_eq.mp hinl
                          have hsa := hwf1.acyclic s.toNat hs1; unfold NodeAcyclic at hsa
                          have hsc2 : (a1.nodeAt s.toNat).c2.toNat < s.toNat := hsa.2.2.1 (by rw [hstag]; decide)
                          have hds : a1.decode s.toNat =
                              .inl (a1.decode (a1.nodeAt s.toNat).c0.toNat) (a1.decode (a1.nodeAt s.toNat).c1.toNat)
                                   (a1.decode (a1.nodeAt s.toNat).c2.toNat) := by
                            rw [decode_of_nodeAt hwf1 hs1, hstag]; rfl
                          cases hsub : substFast a1 (a.nodeAt e.toNat).c1 (a1.nodeAt s.toNat).c2 with
                          | error err => rw [hsub] at h; cases h
                          | ok p2 =>
                            rcases p2 with ⟨a2, next⟩
                            rw [hsub] at h; dsimp only at h
                            obtain ⟨hwf2, hext2, hnextLt, hdnext⟩ := substFast_spec hwf1
                              (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) hext1.sizeLe) (Nat.lt_trans hsc2 hs1) hsub
                            have hm2 := whnfMemoInv_extends hext2 henv1 hm1
                            cases hrec : whnfFast env a2 m1 next ud r1.val with
                            | error err => rw [hrec] at h; cases h
                            | ok p3 =>
                              rcases p3 with ⟨⟨a3, w3, m3⟩, r2⟩
                              rw [hrec] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                              rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                              obtain ⟨hwf3, hext3, hw3, hm3, hwit3⟩ :=
                                ih r1.val (by omega) hwf2 (fastEnvWF_extends hext2 henv1) hnextLt hm2 hrec
                              have hext02 := hext1.trans hext2
                              rw [decodeEnv_extends hext02 henv, hdnext, decode_extends hext1 _ (Nat.lt_trans hc1 he)] at hwit3
                              rw [hds] at hwit1
                              obtain ⟨f, rf1, rf2, hwA, hwB⟩ := whnf_seq_budget hwit1 hwit3
                              exact mkRes hwf3 (hext02.trans hext3) hw3 hm3
                                ⟨f + 1, ⟨rf2.val, by omega⟩, by rw [hdecE]; unfold whnf; dsimp only; rw [hwA]; dsimp only; rw [hwB]; rfl⟩
                        · simp only [hinl, Bool.false_eq_true, ↓reduceIte] at h
                          by_cases hinr : ((a1.nodeAt s.toNat).tag == tagInr) = true
                          · simp only [hinr, ↓reduceIte] at h
                            have hstag : (a1.nodeAt s.toNat).tag = tagInr := beq_iff_eq.mp hinr
                            have hsa := hwf1.acyclic s.toNat hs1; unfold NodeAcyclic at hsa
                            have hsc2 : (a1.nodeAt s.toNat).c2.toNat < s.toNat := hsa.2.2.1 (by rw [hstag]; decide)
                            have hds : a1.decode s.toNat =
                                .inr (a1.decode (a1.nodeAt s.toNat).c0.toNat) (a1.decode (a1.nodeAt s.toNat).c1.toNat)
                                     (a1.decode (a1.nodeAt s.toNat).c2.toNat) := by
                              rw [decode_of_nodeAt hwf1 hs1, hstag]; rfl
                            cases hsub : substFast a1 (a.nodeAt e.toNat).c2 (a1.nodeAt s.toNat).c2 with
                            | error err => rw [hsub] at h; cases h
                            | ok p2 =>
                              rcases p2 with ⟨a2, next⟩
                              rw [hsub] at h; dsimp only at h
                              obtain ⟨hwf2, hext2, hnextLt, hdnext⟩ := substFast_spec hwf1
                                (Nat.lt_of_lt_of_le (Nat.lt_trans hc2 he) hext1.sizeLe) (Nat.lt_trans hsc2 hs1) hsub
                              have hm2 := whnfMemoInv_extends hext2 henv1 hm1
                              cases hrec : whnfFast env a2 m1 next ud r1.val with
                              | error err => rw [hrec] at h; cases h
                              | ok p3 =>
                                rcases p3 with ⟨⟨a3, w3, m3⟩, r2⟩
                                rw [hrec] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                                rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                                obtain ⟨hwf3, hext3, hw3, hm3, hwit3⟩ :=
                                  ih r1.val (by omega) hwf2 (fastEnvWF_extends hext2 henv1) hnextLt hm2 hrec
                                have hext02 := hext1.trans hext2
                                rw [decodeEnv_extends hext02 henv, hdnext, decode_extends hext1 _ (Nat.lt_trans hc2 he)] at hwit3
                                rw [hds] at hwit1
                                obtain ⟨f, rf1, rf2, hwA, hwB⟩ := whnf_seq_budget hwit1 hwit3
                                exact mkRes hwf3 (hext02.trans hext3) hw3 hm3
                                  ⟨f + 1, ⟨rf2.val, by omega⟩, by rw [hdecE]; unfold whnf; dsimp only; rw [hwA]; dsimp only; rw [hwB]; rfl⟩
                          · simp only [hinr, Bool.false_eq_true, ↓reduceIte] at h
                            have hStuck := whnfWit_stuck_case hwit1
                              (decode_ne_inl hwf1 hs1 (ne_of_beq_false hinl))
                              (decode_ne_inr hwf1 hs1 (ne_of_beq_false hinr))
                              (m := a.decode (a.nodeAt e.toNat).c0.toNat)
                              (cl := a.decode (a.nodeAt e.toNat).c1.toNat)
                              (cr := a.decode (a.nodeAt e.toNat).c2.toNat)
                            by_cases hsame : (s == (a.nodeAt e.toNat).c3) = true
                            · simp only [hsame, ↓reduceIte, okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                              rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                              have hseq := beq_iff_eq.mp hsame; subst hseq
                              rw [decode_extends hext1 _ (Nat.lt_trans hc3 he), ← hdecE, ← decode_extends hext1 _ he] at hStuck
                              exact mkRes hwf1 hext1 (Nat.lt_of_lt_of_le he hext1.sizeLe) hm1 (by rw [decode_extends hext1 _ he]; exact by rw [decode_extends hext1 _ he] at hStuck; exact hStuck)
                            · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h
                              cases hmk : a1.mkCase (a.nodeAt e.toNat).c0 (a.nodeAt e.toNat).c1 (a.nodeAt e.toNat).c2 s with
                              | error err => rw [hmk] at h; cases h
                              | ok p2 =>
                                rcases p2 with ⟨a2, res⟩
                                rw [hmk] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                                rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                                obtain ⟨hwf2, hext2, hres, hdres⟩ := mkCase_spec hwf1
                                  (Nat.lt_of_lt_of_le (Nat.lt_trans hc0 he) hext1.sizeLe)
                                  (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) hext1.sizeLe)
                                  (Nat.lt_of_lt_of_le (Nat.lt_trans hc2 he) hext1.sizeLe) hs1 hmk
                                rw [decode_extends hext1 _ (Nat.lt_trans hc0 he),
                                    decode_extends hext1 _ (Nat.lt_trans hc1 he),
                                    decode_extends hext1 _ (Nat.lt_trans hc2 he)] at hdres
                                have hm2 := whnfMemoInv_extends hext2 henv1 hm1
                                exact mkRes hwf2 (hext1.trans hext2) hres hm2 (by rw [hdecE, hdres]; exact hStuck)
                    · simp only [hcase, Bool.false_eq_true, ↓reduceIte] at h
                      by_cases hj : ((a.nodeAt e.toNat).tag == tagJ) = true
                      · simp only [hj, ↓reduceIte] at h
                        have htag : (a.nodeAt e.toNat).tag = tagJ := beq_iff_eq.mp hj
                        have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htag]; decide)
                        have hc1 : (a.nodeAt e.toNat).c1.toNat < e.toNat := ha.2.1 (by rw [htag]; decide)
                        have hc2 : (a.nodeAt e.toNat).c2.toNat < e.toNat := ha.2.2.1 (by rw [htag]; decide)
                        have hdecE : a.decode e.toNat =
                            .j (a.decode (a.nodeAt e.toNat).c0.toNat) (a.decode (a.nodeAt e.toNat).c1.toNat)
                               (a.decode (a.nodeAt e.toNat).c2.toNat) := by
                          rw [decode_of_nodeAt hwf he, htag]; rfl
                        cases hw0 : whnfFast env a memo0 (a.nodeAt e.toNat).c2 ud fuel' with
                        | error err => rw [hw0] at h; cases h
                        | ok p1 =>
                          rcases p1 with ⟨⟨a1, s, m1⟩, r1⟩
                          rw [hw0] at h; dsimp only at h
                          obtain ⟨hwf1, hext1, hs1, hm1, hwit1⟩ :=
                            ih fuel' (by omega) hwf henv (Nat.lt_trans hc2 he) hinv0 hw0
                          have henv1 := fastEnvWF_extends hext1 henv
                          by_cases hrefl : ((a1.nodeAt s.toNat).tag == tagRefl) = true
                          · simp only [hrefl, ↓reduceIte] at h
                            have hstag : (a1.nodeAt s.toNat).tag = tagRefl := beq_iff_eq.mp hrefl
                            have hds : a1.decode s.toNat =
                                .refl (a1.decode (a1.nodeAt s.toNat).c0.toNat) (a1.decode (a1.nodeAt s.toNat).c1.toNat) := by
                              rw [decode_of_nodeAt hwf1 hs1, hstag]; rfl
                            cases hrec : whnfFast env a1 m1 (a.nodeAt e.toNat).c1 ud r1.val with
                            | error err => rw [hrec] at h; cases h
                            | ok p2 =>
                              rcases p2 with ⟨⟨a2, w2, m2⟩, r2⟩
                              rw [hrec] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                              rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                              obtain ⟨hwf2, hext2, hw2, hm2, hwit2⟩ :=
                                ih r1.val (by omega) hwf1 henv1 (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) hext1.sizeLe) hm1 hrec
                              rw [decodeEnv_extends hext1 henv, decode_extends hext1 _ (Nat.lt_trans hc1 he)] at hwit2
                              rw [hds] at hwit1
                              obtain ⟨f, rf1, rf2, hwA, hwB⟩ := whnf_seq_budget hwit1 hwit2
                              exact mkRes hwf2 (hext1.trans hext2) hw2 hm2
                                ⟨f + 1, ⟨rf2.val, by omega⟩, by rw [hdecE]; unfold whnf; dsimp only; rw [hwA]; dsimp only; rw [hwB]; rfl⟩
                          · simp only [hrefl, Bool.false_eq_true, ↓reduceIte] at h
                            have hStuck := whnfWit_stuck_j hwit1
                              (decode_ne_refl hwf1 hs1 (ne_of_beq_false hrefl))
                              (m := a.decode (a.nodeAt e.toNat).c0.toNat)
                              (b := a.decode (a.nodeAt e.toNat).c1.toNat)
                            by_cases hsame : (s == (a.nodeAt e.toNat).c2) = true
                            · simp only [hsame, ↓reduceIte, okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                              rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                              have hseq := beq_iff_eq.mp hsame; subst hseq
                              rw [decode_extends hext1 _ (Nat.lt_trans hc2 he), ← hdecE, ← decode_extends hext1 _ he] at hStuck
                              exact mkRes hwf1 hext1 (Nat.lt_of_lt_of_le he hext1.sizeLe) hm1 (by rw [decode_extends hext1 _ he]; exact by rw [decode_extends hext1 _ he] at hStuck; exact hStuck)
                            · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h
                              cases hmk : a1.mkJ (a.nodeAt e.toNat).c0 (a.nodeAt e.toNat).c1 s with
                              | error err => rw [hmk] at h; cases h
                              | ok p2 =>
                                rcases p2 with ⟨a2, res⟩
                                rw [hmk] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                                rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                                obtain ⟨hwf2, hext2, hres, hdres⟩ := mkJ_spec hwf1
                                  (Nat.lt_of_lt_of_le (Nat.lt_trans hc0 he) hext1.sizeLe)
                                  (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) hext1.sizeLe) hs1 hmk
                                rw [decode_extends hext1 _ (Nat.lt_trans hc0 he),
                                    decode_extends hext1 _ (Nat.lt_trans hc1 he)] at hdres
                                have hm2 := whnfMemoInv_extends hext2 henv1 hm1
                                exact mkRes hwf2 (hext1.trans hext2) hres hm2 (by rw [hdecE, hdres]; exact hStuck)
                      · simp only [hj, Bool.false_eq_true, ↓reduceIte] at h
                        by_cases hesq : ((a.nodeAt e.toNat).tag == tagElimSquash) = true
                        · simp only [hesq, ↓reduceIte] at h
                          have htag : (a.nodeAt e.toNat).tag = tagElimSquash := beq_iff_eq.mp hesq
                          have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htag]; decide)
                          have hc1 : (a.nodeAt e.toNat).c1.toNat < e.toNat := ha.2.1 (by rw [htag]; decide)
                          have hc2 : (a.nodeAt e.toNat).c2.toNat < e.toNat := ha.2.2.1 (by rw [htag]; decide)
                          have hdecE : a.decode e.toNat =
                              .elimSquash (a.decode (a.nodeAt e.toNat).c0.toNat) (a.decode (a.nodeAt e.toNat).c1.toNat)
                                          (a.decode (a.nodeAt e.toNat).c2.toNat) := by
                            rw [decode_of_nodeAt hwf he, htag]; rfl
                          cases hw0 : whnfFast env a memo0 (a.nodeAt e.toNat).c2 ud fuel' with
                          | error err => rw [hw0] at h; cases h
                          | ok p1 =>
                            rcases p1 with ⟨⟨a1, s, m1⟩, r1⟩
                            rw [hw0] at h; dsimp only at h
                            obtain ⟨hwf1, hext1, hs1, hm1, hwit1⟩ :=
                              ih fuel' (by omega) hwf henv (Nat.lt_trans hc2 he) hinv0 hw0
                            have henv1 := fastEnvWF_extends hext1 henv
                            by_cases hmkSq : ((a1.nodeAt s.toNat).tag == tagMkSquash) = true
                            · simp only [hmkSq, ↓reduceIte] at h
                              have hstag : (a1.nodeAt s.toNat).tag = tagMkSquash := beq_iff_eq.mp hmkSq
                              have hsa := hwf1.acyclic s.toNat hs1; unfold NodeAcyclic at hsa
                              have hsc1 : (a1.nodeAt s.toNat).c1.toNat < s.toNat := hsa.2.1 (by rw [hstag]; decide)
                              have hds : a1.decode s.toNat =
                                  .mkSquash (a1.decode (a1.nodeAt s.toNat).c0.toNat) (a1.decode (a1.nodeAt s.toNat).c1.toNat) := by
                                rw [decode_of_nodeAt hwf1 hs1, hstag]; rfl
                              cases hsub : substFast a1 (a.nodeAt e.toNat).c1 (a1.nodeAt s.toNat).c1 with
                              | error err => rw [hsub] at h; cases h
                              | ok p2 =>
                                rcases p2 with ⟨a2, next⟩
                                rw [hsub] at h; dsimp only at h
                                obtain ⟨hwf2, hext2, hnextLt, hdnext⟩ := substFast_spec hwf1
                                  (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) hext1.sizeLe) (Nat.lt_trans hsc1 hs1) hsub
                                have hm2 := whnfMemoInv_extends hext2 henv1 hm1
                                cases hrec : whnfFast env a2 m1 next ud r1.val with
                                | error err => rw [hrec] at h; cases h
                                | ok p3 =>
                                  rcases p3 with ⟨⟨a3, w3, m3⟩, r2⟩
                                  rw [hrec] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                                  rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                                  obtain ⟨hwf3, hext3, hw3, hm3, hwit3⟩ :=
                                    ih r1.val (by omega) hwf2 (fastEnvWF_extends hext2 henv1) hnextLt hm2 hrec
                                  have hext02 := hext1.trans hext2
                                  rw [decodeEnv_extends hext02 henv, hdnext, decode_extends hext1 _ (Nat.lt_trans hc1 he)] at hwit3
                                  rw [hds] at hwit1
                                  obtain ⟨f, rf1, rf2, hwA, hwB⟩ := whnf_seq_budget hwit1 hwit3
                                  exact mkRes hwf3 (hext02.trans hext3) hw3 hm3
                                    ⟨f + 1, ⟨rf2.val, by omega⟩, by rw [hdecE]; unfold whnf; dsimp only; rw [hwA]; dsimp only; rw [hwB]; rfl⟩
                            · simp only [hmkSq, Bool.false_eq_true, ↓reduceIte] at h
                              have hStuck := whnfWit_stuck_elimSquash hwit1
                                (decode_ne_mkSquash hwf1 hs1 (ne_of_beq_false hmkSq))
                                (m := a.decode (a.nodeAt e.toNat).c0.toNat)
                                (c := a.decode (a.nodeAt e.toNat).c1.toNat)
                              by_cases hsame : (s == (a.nodeAt e.toNat).c2) = true
                              · simp only [hsame, ↓reduceIte, okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                                rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                                have hseq := beq_iff_eq.mp hsame; subst hseq
                                rw [decode_extends hext1 _ (Nat.lt_trans hc2 he), ← hdecE, ← decode_extends hext1 _ he] at hStuck
                                exact mkRes hwf1 hext1 (Nat.lt_of_lt_of_le he hext1.sizeLe) hm1 (by rw [decode_extends hext1 _ he]; exact by rw [decode_extends hext1 _ he] at hStuck; exact hStuck)
                              · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h
                                cases hmk : a1.mkElimSquash (a.nodeAt e.toNat).c0 (a.nodeAt e.toNat).c1 s with
                                | error err => rw [hmk] at h; cases h
                                | ok p2 =>
                                  rcases p2 with ⟨a2, res⟩
                                  rw [hmk] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                                  rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                                  obtain ⟨hwf2, hext2, hres, hdres⟩ := mkElimSquash_spec hwf1
                                    (Nat.lt_of_lt_of_le (Nat.lt_trans hc0 he) hext1.sizeLe)
                                    (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) hext1.sizeLe) hs1 hmk
                                  rw [decode_extends hext1 _ (Nat.lt_trans hc0 he),
                                      decode_extends hext1 _ (Nat.lt_trans hc1 he)] at hdres
                                  have hm2 := whnfMemoInv_extends hext2 henv1 hm1
                                  exact mkRes hwf2 (hext1.trans hext2) hres hm2 (by rw [hdecE, hdres]; exact hStuck)
                        · simp only [hesq, Bool.false_eq_true, ↓reduceIte] at h
                          by_cases hunsq : ((a.nodeAt e.toNat).tag == tagUnsquashEmpty) = true
                          · simp only [hunsq, ↓reduceIte] at h
                            have htag : (a.nodeAt e.toNat).tag = tagUnsquashEmpty := beq_iff_eq.mp hunsq
                            have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htag]; decide)
                            have hdecE : a.decode e.toNat = .unsquashEmpty (a.decode (a.nodeAt e.toNat).c0.toNat) := by
                              rw [decode_of_nodeAt hwf he, htag]; rfl
                            cases hw0 : whnfFast env a memo0 (a.nodeAt e.toNat).c0 ud fuel' with
                            | error err => rw [hw0] at h; cases h
                            | ok p1 =>
                              rcases p1 with ⟨⟨a1, s, m1⟩, r1⟩
                              rw [hw0] at h; dsimp only at h
                              obtain ⟨hwf1, hext1, hs1, hm1, hwit1⟩ :=
                                ih fuel' (by omega) hwf henv (Nat.lt_trans hc0 he) hinv0 hw0
                              have henv1 := fastEnvWF_extends hext1 henv
                              by_cases hmkSq : ((a1.nodeAt s.toNat).tag == tagMkSquash) = true
                              · simp only [hmkSq, ↓reduceIte] at h
                                have hstag : (a1.nodeAt s.toNat).tag = tagMkSquash := beq_iff_eq.mp hmkSq
                                have hsa := hwf1.acyclic s.toNat hs1; unfold NodeAcyclic at hsa
                                have hsc1 : (a1.nodeAt s.toNat).c1.toNat < s.toNat := hsa.2.1 (by rw [hstag]; decide)
                                have hds : a1.decode s.toNat =
                                    .mkSquash (a1.decode (a1.nodeAt s.toNat).c0.toNat) (a1.decode (a1.nodeAt s.toNat).c1.toNat) := by
                                  rw [decode_of_nodeAt hwf1 hs1, hstag]; rfl
                                cases hrec : whnfFast env a1 m1 (a1.nodeAt s.toNat).c1 ud r1.val with
                                | error err => rw [hrec] at h; cases h
                                | ok p2 =>
                                  rcases p2 with ⟨⟨a2, w2, m2⟩, r2⟩
                                  rw [hrec] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                                  rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                                  obtain ⟨hwf2, hext2, hw2, hm2, hwit2⟩ :=
                                    ih r1.val (by omega) hwf1 henv1 (Nat.lt_trans hsc1 hs1) hm1 hrec
                                  rw [decodeEnv_extends hext1 henv] at hwit2
                                  rw [hds] at hwit1
                                  obtain ⟨f, rf1, rf2, hwA, hwB⟩ := whnf_seq_budget hwit1 hwit2
                                  exact mkRes hwf2 (hext1.trans hext2) hw2 hm2
                                    ⟨f + 1, ⟨rf2.val, by omega⟩, by rw [hdecE]; unfold whnf; dsimp only; rw [hwA]; dsimp only; rw [hwB]; rfl⟩
                              · simp only [hmkSq, Bool.false_eq_true, ↓reduceIte] at h
                                have hStuck := whnfWit_stuck_unsquashEmpty hwit1
                                  (decode_ne_mkSquash hwf1 hs1 (ne_of_beq_false hmkSq))
                                by_cases hsame : (s == (a.nodeAt e.toNat).c0) = true
                                · simp only [hsame, ↓reduceIte, okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                                  rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                                  have hseq := beq_iff_eq.mp hsame; subst hseq
                                  rw [decode_extends hext1 _ (Nat.lt_trans hc0 he), ← hdecE, ← decode_extends hext1 _ he] at hStuck
                                  exact mkRes hwf1 hext1 (Nat.lt_of_lt_of_le he hext1.sizeLe) hm1 (by rw [decode_extends hext1 _ he]; exact by rw [decode_extends hext1 _ he] at hStuck; exact hStuck)
                                · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h
                                  cases hmk : a1.mkUnsquashEmpty s with
                                  | error err => rw [hmk] at h; cases h
                                  | ok p2 =>
                                    rcases p2 with ⟨a2, res⟩
                                    rw [hmk] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                                    rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                                    obtain ⟨hwf2, hext2, hres, hdres⟩ := mkUnsquashEmpty_spec hwf1 hs1 hmk
                                    have hm2 := whnfMemoInv_extends hext2 henv1 hm1
                                    exact mkRes hwf2 (hext1.trans hext2) hres hm2 (by rw [hdecE, hdres]; exact hStuck)
                          · simp only [hunsq, Bool.false_eq_true, ↓reduceIte] at h
                            by_cases hew : ((a.nodeAt e.toNat).tag == tagElimW) = true
                            · simp only [hew, ↓reduceIte] at h
                              have htag : (a.nodeAt e.toNat).tag = tagElimW := beq_iff_eq.mp hew
                              have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htag]; decide)
                              have hc1 : (a.nodeAt e.toNat).c1.toNat < e.toNat := ha.2.1 (by rw [htag]; decide)
                              have hc2 : (a.nodeAt e.toNat).c2.toNat < e.toNat := ha.2.2.1 (by rw [htag]; decide)
                              have hdecE : a.decode e.toNat =
                                  .elimW (a.decode (a.nodeAt e.toNat).c0.toNat) (a.decode (a.nodeAt e.toNat).c1.toNat)
                                         (a.decode (a.nodeAt e.toNat).c2.toNat) := by
                                rw [decode_of_nodeAt hwf he, htag]; rfl
                              cases hw0 : whnfFast env a memo0 (a.nodeAt e.toNat).c2 ud fuel' with
                              | error err => rw [hw0] at h; cases h
                              | ok p1 =>
                                rcases p1 with ⟨⟨a1, s, m1⟩, r1⟩
                                rw [hw0] at h; dsimp only at h
                                obtain ⟨hwf1, hext1, hs1, hm1, hwit1⟩ :=
                                  ih fuel' (by omega) hwf henv (Nat.lt_trans hc2 he) hinv0 hw0
                                have henv1 := fastEnvWF_extends hext1 henv
                                by_cases hsup : ((a1.nodeAt s.toNat).tag == tagSup) = true
                                · simp only [hsup, ↓reduceIte] at h
                                  have hstag : (a1.nodeAt s.toNat).tag = tagSup := beq_iff_eq.mp hsup
                                  have hsa := hwf1.acyclic s.toNat hs1; unfold NodeAcyclic at hsa
                                  have hsc1 : (a1.nodeAt s.toNat).c1.toNat < s.toNat := hsa.2.1 (by rw [hstag]; decide)
                                  have hsc2 : (a1.nodeAt s.toNat).c2.toNat < s.toNat := hsa.2.2.1 (by rw [hstag]; decide)
                                  have hsc3 : (a1.nodeAt s.toNat).c3.toNat < s.toNat := hsa.2.2.2 (by rw [hstag]; decide)
                                  have hds : a1.decode s.toNat =
                                      .sup (a1.decode (a1.nodeAt s.toNat).c0.toNat) (a1.decode (a1.nodeAt s.toNat).c1.toNat)
                                           (a1.decode (a1.nodeAt s.toNat).c2.toNat) (a1.decode (a1.nodeAt s.toNat).c3.toNat) := by
                                    rw [decode_of_nodeAt hwf1 hs1, hstag]; rfl
                                  generalize hbuild : (do
                                    let (a2, dom) ← substFast a1 (a1.nodeAt s.toNat).c1 (a1.nodeAt s.toNat).c2
                                    let (a3, ml) ← liftFast a2 (a.nodeAt e.toNat).c0 1 1
                                    let (a4, sl) ← liftFast a3 (a.nodeAt e.toNat).c1 1 3
                                    let (a5, fl) ← liftFast a4 (a1.nodeAt s.toNat).c3 1 0
                                    let (a6, v0) ← a5.mkVar 0
                                    let (a7, fa) ← a6.mkApp fl v0
                                    let (a8, ihb) ← a7.mkElimW ml sl fa
                                    let (a9, ih_) ← a8.mkLam dom ihb
                                    subst3Fast a9 (a.nodeAt e.toNat).c1 (a1.nodeAt s.toNat).c2 (a1.nodeAt s.toNat).c3 ih_) = bres
                                  rw [hbuild] at h
                                  cases bres with
                                  | error err => cases h
                                  | ok p10 =>
                                    rcases p10 with ⟨a10, next⟩
                                    dsimp only at h
                                    obtain ⟨⟨a2, dom⟩, hdom, hb1⟩ := bind_ok_inv hbuild
                                    obtain ⟨wf2, e2, doml, ddom⟩ := substFast_spec hwf1 (Nat.lt_trans hsc1 hs1) (Nat.lt_trans hsc2 hs1) hdom
                                    obtain ⟨⟨a3, ml⟩, hml, hb2⟩ := bind_ok_inv hb1
                                    obtain ⟨wf3, e3, mll, dml⟩ := liftFast_spec wf2 (Nat.lt_of_lt_of_le (Nat.lt_trans hc0 he) (hext1.trans e2).sizeLe) hml
                                    rw [decode_extends (hext1.trans e2) _ (Nat.lt_trans hc0 he)] at dml
                                    obtain ⟨⟨a4, sl⟩, hsl, hb3⟩ := bind_ok_inv hb2
                                    have e13 := e2.trans e3
                                    obtain ⟨wf4, e4, sll, dsl⟩ := liftFast_spec wf3 (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) (hext1.trans e13).sizeLe) hsl
                                    rw [decode_extends (hext1.trans e13) _ (Nat.lt_trans hc1 he)] at dsl
                                    obtain ⟨⟨a5, fl⟩, hfl, hb4⟩ := bind_ok_inv hb3
                                    have e14 := e13.trans e4
                                    obtain ⟨wf5, e5, fll, dfl⟩ := liftFast_spec wf4 (Nat.lt_of_lt_of_le (Nat.lt_trans hsc3 hs1) e14.sizeLe) hfl
                                    rw [decode_extends e14 _ (Nat.lt_trans hsc3 hs1)] at dfl
                                    obtain ⟨⟨a6, v0⟩, hv0, hb5⟩ := bind_ok_inv hb4
                                    obtain ⟨wf6, e6, v0l, dv0⟩ := mkVar_spec wf5 hv0
                                    obtain ⟨⟨a7, fa⟩, hfa, hb6⟩ := bind_ok_inv hb5
                                    obtain ⟨wf7, e7, fal, dfa⟩ := mkApp_spec wf6 (Nat.lt_of_lt_of_le fll e6.sizeLe) v0l hfa
                                    rw [decode_extends e6 _ fll, dfl, dv0] at dfa
                                    obtain ⟨⟨a8, ihb⟩, hihb, hb7⟩ := bind_ok_inv hb6
                                    have e37 := e4.trans (e5.trans (e6.trans e7))
                                    have e47 := e5.trans (e6.trans e7)
                                    obtain ⟨wf8, e8, ihbl, dihb⟩ := mkElimW_spec wf7
                                      (Nat.lt_of_lt_of_le mll e37.sizeLe) (Nat.lt_of_lt_of_le sll e47.sizeLe) fal hihb
                                    rw [decode_extends e37 _ mll, dml, decode_extends e47 _ sll, dsl, dfa] at dihb
                                    obtain ⟨⟨a9, ihN⟩, hihN, hb8⟩ := bind_ok_inv hb7
                                    have e28 := e3.trans (e37.trans e8)
                                    obtain ⟨wf9, e9, ihNl, dihN⟩ := mkLam_spec wf8 (Nat.lt_of_lt_of_le doml e28.sizeLe) ihbl hihN
                                    rw [decode_extends e28 _ doml, ddom, dihb] at dihN
                                    have e19 := e2.trans (e28.trans e9)
                                    obtain ⟨wf10, e10, nextl, dnext⟩ := subst3Fast_spec wf9
                                      (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) (hext1.trans e19).sizeLe)
                                      (Nat.lt_of_lt_of_le (Nat.lt_trans hsc2 hs1) e19.sizeLe)
                                      (Nat.lt_of_lt_of_le (Nat.lt_trans hsc3 hs1) e19.sizeLe) ihNl hb8
                                    rw [decode_extends (hext1.trans e19) _ (Nat.lt_trans hc1 he),
                                        decode_extends e19 _ (Nat.lt_trans hsc2 hs1),
                                        decode_extends e19 _ (Nat.lt_trans hsc3 hs1), dihN] at dnext
                                    have e1_10 := e19.trans e10
                                    have henv10 := fastEnvWF_extends e1_10 henv1
                                    have hm10 := whnfMemoInv_extends e1_10 henv1 hm1
                                    cases hrec : whnfFast env a10 m1 next ud r1.val with
                                    | error err => rw [hrec] at h; cases h
                                    | ok p11 =>
                                      rcases p11 with ⟨⟨a11, w11, m11⟩, r2⟩
                                      rw [hrec] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                                      rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                                      obtain ⟨hwf11, hext11, hw11, hm11, hwit11⟩ :=
                                        ih r1.val (by omega) wf10 henv10 nextl hm10 hrec
                                      have e0_10 := hext1.trans e1_10
                                      rw [decodeEnv_extends e0_10 henv, dnext] at hwit11
                                      rw [hds] at hwit1
                                      obtain ⟨f, rf1, rf2, hwA, hwB⟩ := whnf_seq_budget hwit1 hwit11
                                      exact mkRes hwf11 (e0_10.trans hext11) hw11 hm11
                                        ⟨f + 1, ⟨rf2.val, by omega⟩, by rw [hdecE]; unfold whnf; dsimp only; rw [hwA]; dsimp only; rw [hwB]; rfl⟩
                                · simp only [hsup, Bool.false_eq_true, ↓reduceIte] at h
                                  have hStuck := whnfWit_stuck_elimW hwit1
                                    (decode_ne_sup hwf1 hs1 (ne_of_beq_false hsup))
                                    (m := a.decode (a.nodeAt e.toNat).c0.toNat)
                                    (st := a.decode (a.nodeAt e.toNat).c1.toNat)
                                  by_cases hsame : (s == (a.nodeAt e.toNat).c2) = true
                                  · simp only [hsame, ↓reduceIte, okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                                    rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                                    have hseq := beq_iff_eq.mp hsame; subst hseq
                                    rw [decode_extends hext1 _ (Nat.lt_trans hc2 he), ← hdecE, ← decode_extends hext1 _ he] at hStuck
                                    exact mkRes hwf1 hext1 (Nat.lt_of_lt_of_le he hext1.sizeLe) hm1 (by rw [decode_extends hext1 _ he]; exact by rw [decode_extends hext1 _ he] at hStuck; exact hStuck)
                                  · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h
                                    cases hmk : a1.mkElimW (a.nodeAt e.toNat).c0 (a.nodeAt e.toNat).c1 s with
                                    | error err => rw [hmk] at h; cases h
                                    | ok p2 =>
                                      rcases p2 with ⟨a2, res⟩
                                      rw [hmk] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                                      rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                                      obtain ⟨hwf2, hext2, hres, hdres⟩ := mkElimW_spec hwf1
                                        (Nat.lt_of_lt_of_le (Nat.lt_trans hc0 he) hext1.sizeLe)
                                        (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) hext1.sizeLe) hs1 hmk
                                      rw [decode_extends hext1 _ (Nat.lt_trans hc0 he),
                                          decode_extends hext1 _ (Nat.lt_trans hc1 he)] at hdres
                                      have hm2 := whnfMemoInv_extends hext2 henv1 hm1
                                      exact mkRes hwf2 (hext1.trans hext2) hres hm2 (by rw [hdecE, hdres]; exact hStuck)
                            · simp only [hew, Bool.false_eq_true, ↓reduceIte] at h
                              by_cases hewf : ((a.nodeAt e.toNat).tag == tagElimWf) = true
                              · simp only [hewf, ↓reduceIte] at h
                                have htag : (a.nodeAt e.toNat).tag = tagElimWf := beq_iff_eq.mp hewf
                                have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htag]; decide)
                                have hc1 : (a.nodeAt e.toNat).c1.toNat < e.toNat := ha.2.1 (by rw [htag]; decide)
                                have hc2 : (a.nodeAt e.toNat).c2.toNat < e.toNat := ha.2.2.1 (by rw [htag]; decide)
                                have hdecE : a.decode e.toNat =
                                    .elimWf (a.decode (a.nodeAt e.toNat).c0.toNat) (a.decode (a.nodeAt e.toNat).c1.toNat)
                                            (a.decode (a.nodeAt e.toNat).c2.toNat) := by
                                  rw [decode_of_nodeAt hwf he, htag]; rfl
                                cases hw0 : whnfFast env a memo0 (a.nodeAt e.toNat).c2 ud fuel' with
                                | error err => rw [hw0] at h; cases h
                                | ok p1 =>
                                  rcases p1 with ⟨⟨a1, s, m1⟩, r1⟩
                                  rw [hw0] at h; dsimp only at h
                                  obtain ⟨hwf1, hext1, hs1, hm1, hwit1⟩ :=
                                    ih fuel' (by omega) hwf henv (Nat.lt_trans hc2 he) hinv0 hw0
                                  have henv1 := fastEnvWF_extends hext1 henv
                                  by_cases hsupf : ((a1.nodeAt s.toNat).tag == tagSupf) = true
                                  · simp only [hsupf, ↓reduceIte] at h
                                    have hstag : (a1.nodeAt s.toNat).tag = tagSupf := beq_iff_eq.mp hsupf
                                    have hsa := hwf1.acyclic s.toNat hs1; unfold NodeAcyclic at hsa
                                    have hsc0 : (a1.nodeAt s.toNat).c0.toNat < s.toNat := hsa.1 (by rw [hstag]; decide)
                                    have hsc1 : (a1.nodeAt s.toNat).c1.toNat < s.toNat := hsa.2.1 (by rw [hstag]; decide)
                                    have hsc2 : (a1.nodeAt s.toNat).c2.toNat < s.toNat := hsa.2.2.1 (by rw [hstag]; decide)
                                    have hsc3 : (a1.nodeAt s.toNat).c3.toNat < s.toNat := hsa.2.2.2 (by rw [hstag]; decide)
                                    have hds : a1.decode s.toNat =
                                        .supf (a1.nodeAt s.toNat).aux
                                              (a1.decode (a1.nodeAt s.toNat).c0.toNat) (a1.decode (a1.nodeAt s.toNat).c1.toNat)
                                              (a1.decode (a1.nodeAt s.toNat).c2.toNat) (a1.decode (a1.nodeAt s.toNat).c3.toNat) := by
                                      rw [decode_of_nodeAt hwf1 hs1, hstag]; rfl
                                    generalize hbuild : (do
                                      let l := (a1.nodeAt s.toNat).aux
                                      let (a2, wfTy) ← a1.mkWf l (a1.nodeAt s.toNat).c0 (a1.nodeAt s.toNat).c1
                                      let (a3, nA) ← substFast a2 (a1.nodeAt s.toNat).c1 (a1.nodeAt s.toNat).c2
                                      let (a4, dom) ← mkFinFast a3 nA
                                      let (a5, wfL) ← liftFast a4 wfTy 1 0
                                      let (a6, nAL) ← liftFast a5 nA 1 0
                                      let (a7, csL) ← liftFast a6 (a1.nodeAt s.toNat).c3 1 0
                                      let (a8, v0) ← a7.mkVar 0
                                      let (a9, child) ← mkNthFast a8 l wfL nAL csL v0
                                      let (a10, ml) ← liftFast a9 (a.nodeAt e.toNat).c0 1 1
                                      let (a11, sl) ← liftFast a10 (a.nodeAt e.toNat).c1 1 3
                                      let (a12, ihb) ← a11.mkElimWf ml sl child
                                      let (a13, ih_) ← a12.mkLam dom ihb
                                      subst3Fast a13 (a.nodeAt e.toNat).c1 (a1.nodeAt s.toNat).c2 (a1.nodeAt s.toNat).c3 ih_) = bres
                                    rw [hbuild] at h
                                    cases bres with
                                    | error err => cases h
                                    | ok p14 =>
                                      rcases p14 with ⟨a14, next⟩
                                      dsimp only at h
                                      obtain ⟨⟨a2, wfTy⟩, hwfTy, hb1⟩ := bind_ok_inv hbuild
                                      obtain ⟨wf2, e2, wfTyl, dwfTy⟩ := mkWf_spec hwf1 (Nat.lt_trans hsc0 hs1) (Nat.lt_trans hsc1 hs1) hwfTy
                                      obtain ⟨⟨a3, nA⟩, hnA, hb2⟩ := bind_ok_inv hb1
                                      obtain ⟨wf3, e3, nAl, dnA⟩ := substFast_spec wf2
                                        (Nat.lt_of_lt_of_le (Nat.lt_trans hsc1 hs1) e2.sizeLe)
                                        (Nat.lt_of_lt_of_le (Nat.lt_trans hsc2 hs1) e2.sizeLe) hnA
                                      rw [decode_extends e2 _ (Nat.lt_trans hsc1 hs1), decode_extends e2 _ (Nat.lt_trans hsc2 hs1)] at dnA
                                      obtain ⟨⟨a4, dom⟩, hdom, hb3⟩ := bind_ok_inv hb2
                                      obtain ⟨wf4, e4, doml, ddom⟩ := mkFinFast_spec wf3 nAl hdom
                                      rw [dnA] at ddom
                                      obtain ⟨⟨a5, wfL⟩, hwfL, hb4⟩ := bind_ok_inv hb3
                                      have e24 := e3.trans e4
                                      obtain ⟨wf5, e5, wfLl, dwfL⟩ := liftFast_spec wf4 (Nat.lt_of_lt_of_le wfTyl e24.sizeLe) hwfL
                                      rw [decode_extends e24 _ wfTyl, dwfTy] at dwfL
                                      obtain ⟨⟨a6, nAL⟩, hnAL, hb5⟩ := bind_ok_inv hb4
                                      have e35 := e4.trans e5
                                      obtain ⟨wf6, e6, nALl, dnAL⟩ := liftFast_spec wf5 (Nat.lt_of_lt_of_le nAl e35.sizeLe) hnAL
                                      rw [decode_extends e35 _ nAl, dnA] at dnAL
                                      obtain ⟨⟨a7, csL⟩, hcsL, hb6⟩ := bind_ok_inv hb5
                                      have e16 := e2.trans (e24.trans (e5.trans e6))
                                      obtain ⟨wf7, e7, csLl, dcsL⟩ := liftFast_spec wf6 (Nat.lt_of_lt_of_le (Nat.lt_trans hsc3 hs1) e16.sizeLe) hcsL
                                      rw [decode_extends e16 _ (Nat.lt_trans hsc3 hs1)] at dcsL
                                      obtain ⟨⟨a8, v0⟩, hv0, hb7⟩ := bind_ok_inv hb6
                                      obtain ⟨wf8, e8, v0l, dv0⟩ := mkVar_spec wf7 hv0
                                      obtain ⟨⟨a9, child⟩, hchild, hb8⟩ := bind_ok_inv hb7
                                      have e58 := e6.trans (e7.trans e8)
                                      have e68 := e7.trans e8
                                      obtain ⟨wf9, e9, childl, dchild⟩ := mkNthFast_spec wf8
                                        (Nat.lt_of_lt_of_le wfLl e58.sizeLe) (Nat.lt_of_lt_of_le nALl e68.sizeLe)
                                        (Nat.lt_of_lt_of_le csLl e8.sizeLe) v0l hchild
                                      rw [decode_extends e58 _ wfLl, dwfL, decode_extends e68 _ nALl, dnAL,
                                          decode_extends e8 _ csLl, dcsL, dv0] at dchild
                                      obtain ⟨⟨a10, ml⟩, hml, hb9⟩ := bind_ok_inv hb8
                                      have e19 := e16.trans (e7.trans (e8.trans e9))
                                      obtain ⟨wf10, e10, mll, dml⟩ := liftFast_spec wf9
                                        (Nat.lt_of_lt_of_le (Nat.lt_trans hc0 he) (hext1.trans e19).sizeLe) hml
                                      rw [decode_extends (hext1.trans e19) _ (Nat.lt_trans hc0 he)] at dml
                                      obtain ⟨⟨a11, sl⟩, hsl, hb10⟩ := bind_ok_inv hb9
                                      have e1_10 := e19.trans e10
                                      obtain ⟨wf11, e11, sll, dsl⟩ := liftFast_spec wf10
                                        (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) (hext1.trans e1_10).sizeLe) hsl
                                      rw [decode_extends (hext1.trans e1_10) _ (Nat.lt_trans hc1 he)] at dsl
                                      obtain ⟨⟨a12, ihb⟩, hihb, hb11⟩ := bind_ok_inv hb10
                                      obtain ⟨wf12, e12, ihbl, dihb⟩ := mkElimWf_spec wf11
                                        (Nat.lt_of_lt_of_le mll e11.sizeLe) sll
                                        (Nat.lt_of_lt_of_le childl (e10.trans e11).sizeLe) hihb
                                      rw [decode_extends e11 _ mll, dml, dsl, decode_extends (e10.trans e11) _ childl, dchild] at dihb
                                      obtain ⟨⟨a13, ihN⟩, hihN, hb12⟩ := bind_ok_inv hb11
                                      have e4_12 := e5.trans (e58.trans (e9.trans (e10.trans (e11.trans e12))))
                                      obtain ⟨wf13, e13, ihNl, dihN⟩ := mkLam_spec wf12 (Nat.lt_of_lt_of_le doml e4_12.sizeLe) ihbl hihN
                                      rw [decode_extends e4_12 _ doml, ddom, dihb] at dihN
                                      have e1_13 := e1_10.trans (e11.trans (e12.trans e13))
                                      obtain ⟨wf14, e14, nextl, dnext⟩ := subst3Fast_spec wf13
                                        (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) (hext1.trans e1_13).sizeLe)
                                        (Nat.lt_of_lt_of_le (Nat.lt_trans hsc2 hs1) e1_13.sizeLe)
                                        (Nat.lt_of_lt_of_le (Nat.lt_trans hsc3 hs1) e1_13.sizeLe) ihNl hb12
                                      rw [decode_extends (hext1.trans e1_13) _ (Nat.lt_trans hc1 he),
                                          decode_extends e1_13 _ (Nat.lt_trans hsc2 hs1),
                                          decode_extends e1_13 _ (Nat.lt_trans hsc3 hs1), dihN] at dnext
                                      have e1_14 := e1_13.trans e14
                                      have henv14 := fastEnvWF_extends e1_14 henv1
                                      have hm14 := whnfMemoInv_extends e1_14 henv1 hm1
                                      cases hrec : whnfFast env a14 m1 next ud r1.val with
                                      | error err => rw [hrec] at h; cases h
                                      | ok p15 =>
                                        rcases p15 with ⟨⟨a15, w15, m15⟩, r2⟩
                                        rw [hrec] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                                        rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                                        obtain ⟨hwf15, hext15, hw15, hm15, hwit15⟩ :=
                                          ih r1.val (by omega) wf14 henv14 nextl hm14 hrec
                                        have e0_14 := hext1.trans e1_14
                                        rw [decodeEnv_extends e0_14 henv, dnext] at hwit15
                                        rw [hds] at hwit1
                                        obtain ⟨f, rf1, rf2, hwA, hwB⟩ := whnf_seq_budget hwit1 hwit15
                                        exact mkRes hwf15 (e0_14.trans hext15) hw15 hm15
                                          ⟨f + 1, ⟨rf2.val, by omega⟩, by rw [hdecE]; unfold whnf; dsimp only; rw [hwA]; dsimp only; rw [hwB]; rfl⟩
                                  · simp only [hsupf, Bool.false_eq_true, ↓reduceIte] at h
                                    have hStuck := whnfWit_stuck_elimWf hwit1
                                      (decode_ne_supf hwf1 hs1 (ne_of_beq_false hsupf))
                                      (m := a.decode (a.nodeAt e.toNat).c0.toNat)
                                      (st := a.decode (a.nodeAt e.toNat).c1.toNat)
                                    by_cases hsame : (s == (a.nodeAt e.toNat).c2) = true
                                    · simp only [hsame, ↓reduceIte, okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                                      rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                                      have hseq := beq_iff_eq.mp hsame; subst hseq
                                      rw [decode_extends hext1 _ (Nat.lt_trans hc2 he), ← hdecE, ← decode_extends hext1 _ he] at hStuck
                                      exact mkRes hwf1 hext1 (Nat.lt_of_lt_of_le he hext1.sizeLe) hm1 (by rw [decode_extends hext1 _ he]; exact by rw [decode_extends hext1 _ he] at hStuck; exact hStuck)
                                    · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h
                                      cases hmk : a1.mkElimWf (a.nodeAt e.toNat).c0 (a.nodeAt e.toNat).c1 s with
                                      | error err => rw [hmk] at h; cases h
                                      | ok p2 =>
                                        rcases p2 with ⟨a2, res⟩
                                        rw [hmk] at h; simp only [okFuel, Except.ok.injEq, Prod.mk.injEq] at h
                                        rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                                        obtain ⟨hwf2, hext2, hres, hdres⟩ := mkElimWf_spec hwf1
                                          (Nat.lt_of_lt_of_le (Nat.lt_trans hc0 he) hext1.sizeLe)
                                          (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) hext1.sizeLe) hs1 hmk
                                        rw [decode_extends hext1 _ (Nat.lt_trans hc0 he),
                                            decode_extends hext1 _ (Nat.lt_trans hc1 he)] at hdres
                                        have hm2 := whnfMemoInv_extends hext2 henv1 hm1
                                        exact mkRes hwf2 (hext1.trans hext2) hres hm2 (by rw [hdecE, hdres]; exact hStuck)
                              · -- Unreachable: `isImmediateWhnf` was false, so one of the 11 tags must hold
                                exfalso
                                unfold isImmediateWhnf at him
                                simp only [hconst, happ, hfst, hsnd, helimNat, hcase, hj, hesq, hunsq, hew, hewf,
                                  Bool.false_eq_true, Bool.false_or, ↓reduceIte] at him
                                exact him trivial

-- ============================================================================
-- Section 5: `deltaHeadFast_spec` and `unfoldHeadOnceFast_spec`
-- ============================================================================

theorem deltaHeadFast_spec :
    ∀ (e : NodeId) (env : FastEnv) (a : Arena),
      a.WF → e.toNat < a.size →
      deltaHeadFast env a e = deltaHead (a.decodeEnv env) (a.decode e.toNat) := by
  intro e
  induction hnat : e.toNat using Nat.strongRecOn generalizing e with
  | ind k ih =>
    intro env a hwf he
    subst hnat
    have ha := hwf.acyclic e.toNat he
    unfold NodeAcyclic at ha
    unfold deltaHeadFast
    rw [decode_of_nodeAt hwf he]
    have htagOf : (a.nodeAt e.toNat).tag = UInt8.ofNat (a.nodeAt e.toNat).tag.toNat :=
      UInt8.toNat_inj.mp (by rw [UInt8.toNat_ofNat_of_lt' (a.nodeAt e.toNat).tag.toNat_lt])
    generalize htn : (a.nodeAt e.toNat).tag.toNat = t at htagOf ⊢
    match t with
    | 1 =>
      have htag : (a.nodeAt e.toNat).tag = tagConst := htagOf
      simp only [htag, BEq.rfl, ↓reduceIte, deltaHead, decodeEnv_body]
      cases env.body (a.nodeAt e.toNat).aux.toUInt32 <;> rfl
    | 5 | 8 | 9 | 33 =>
      have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htagOf]; decide)
      simp [htagOf, hc0, deltaHead, tagConst, tagApp, tagFst, tagSnd, tagUnsquashEmpty]
      exact ih _ hc0 _ rfl env a hwf (Nat.lt_trans hc0 he)
    | 13 | 29 =>
      have hc1 : (a.nodeAt e.toNat).c1.toNat < e.toNat := ha.2.1 (by rw [htagOf]; decide)
      simp [htagOf, hc1, deltaHead, tagConst, tagApp, tagFst, tagSnd, tagUnsquashEmpty, tagElimEmpty, tagElimSEmpty]
      exact ih _ hc1 _ rfl env a hwf (Nat.lt_trans hc1 he)
    | 25 | 32 | 36 | 39 =>
      have hc2 : (a.nodeAt e.toNat).c2.toNat < e.toNat := ha.2.2.1 (by rw [htagOf]; decide)
      simp [htagOf, hc2, deltaHead, tagConst, tagApp, tagFst, tagSnd, tagUnsquashEmpty,
        tagElimEmpty, tagElimSEmpty, tagJ, tagElimSquash, tagElimW, tagElimWf]
      exact ih _ hc2 _ rfl env a hwf (Nat.lt_trans hc2 he)
    | 17 | 22 =>
      have hc3 : (a.nodeAt e.toNat).c3.toNat < e.toNat := ha.2.2.2 (by rw [htagOf]; decide)
      simp [htagOf, hc3, deltaHead, tagConst, tagApp, tagFst, tagSnd, tagUnsquashEmpty,
        tagElimEmpty, tagElimSEmpty, tagJ, tagElimSquash, tagElimW, tagElimWf, tagCase, tagElimNat]
      exact ih _ hc3 _ rfl env a hwf (Nat.lt_trans hc3 he)
    | 0 | 2 | 3 | 4 | 6 | 7 | 10 | 11 | 12 | 14 | 15 | 16 | 18 | 19 | 20 | 21
    | 23 | 24 | 26 | 27 | 28 | 30 | 31 | 34 | 35 | 37 | 38 =>
      simp [htagOf, deltaHead, tagConst, tagApp, tagFst, tagSnd, tagUnsquashEmpty,
        tagElimEmpty, tagElimSEmpty, tagJ, tagElimSquash, tagElimW, tagElimWf, tagCase, tagElimNat]
    | m + 40 =>
      have hbf : ∀ k : UInt8, k.toNat < 40 → ((a.nodeAt e.toNat).tag == k) = false := by
        intro k hk
        apply beq_false_of_ne
        intro hc
        have : (a.nodeAt e.toNat).tag.toNat = k.toNat := congrArg UInt8.toNat hc
        omega
      simp only [deltaHead,
        hbf tagConst (by decide), hbf tagApp (by decide), hbf tagFst (by decide),
        hbf tagSnd (by decide), hbf tagUnsquashEmpty (by decide),
        hbf tagElimEmpty (by decide), hbf tagElimSEmpty (by decide),
        hbf tagJ (by decide), hbf tagElimSquash (by decide),
        hbf tagElimW (by decide), hbf tagElimWf (by decide),
        hbf tagCase (by decide), hbf tagElimNat (by decide),
        Bool.or_false, Bool.false_eq_true, ↓reduceIte]

set_option maxHeartbeats 800000 in
theorem unfoldHeadOnceFast_spec :
    ∀ (e : NodeId) (env : FastEnv) (a a' : Arena) (res : Option NodeId),
      a.WF → FastEnvWF a env → e.toNat < a.size →
      unfoldHeadOnceFast env a e = .ok (a', res) →
      a'.WF ∧ a.Extends a' ∧ (∀ r, res = some r → r.toNat < a'.size) ∧
      res.map (fun r => a'.decode r.toNat) = unfoldHeadOnce (a.decodeEnv env) (a.decode e.toNat) := by
  intro e
  induction hnat : e.toNat using Nat.strongRecOn generalizing e with
  | ind k ih =>
    intro env a a' res hwf henv he h
    subst hnat
    have ha := hwf.acyclic e.toNat he
    unfold NodeAcyclic at ha
    unfold unfoldHeadOnceFast at h
    by_cases ht1 : ((a.nodeAt e.toNat).tag == tagConst) = true
    · simp only [ht1, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have htag : (a.nodeAt e.toNat).tag = tagConst := beq_iff_eq.mp ht1
      refine ⟨hwf, Arena.Extends.refl a, fun r hr => fastEnvWF_body_lt henv hr, ?_⟩
      rw [show a.decode e.toNat = .const (a.nodeAt e.toNat).aux.toUInt32 by rw [decode_of_nodeAt hwf he, htag]; rfl]
      exact (decodeEnv_body a env _).symm
    · simp only [ht1, Bool.false_eq_true, ↓reduceIte] at h
      -- Macro-like pattern: dispatch each spine tag
      by_cases ht5 : ((a.nodeAt e.toNat).tag == tagApp) = true
      · have htag : (a.nodeAt e.toNat).tag = tagApp := beq_iff_eq.mp ht5
        have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htag]; decide)
        have hc1 : (a.nodeAt e.toNat).c1.toNat < e.toNat := ha.2.1 (by rw [htag]; decide)
        simp only [ht5, ↓reduceIte, hc0, ↓reduceDIte] at h
        obtain ⟨⟨a1, r1⟩, hrec, hrest⟩ := bind_ok_inv h
        obtain ⟨hwf1, hext1, hr1, hd1⟩ := ih _ hc0 _ rfl env a a1 r1 hwf henv (Nat.lt_trans hc0 he) hrec
        rw [show a.decode e.toNat = .app (a.decode (a.nodeAt e.toNat).c0.toNat) (a.decode (a.nodeAt e.toNat).c1.toNat) by rw [decode_of_nodeAt hwf he, htag]; rfl]
        dsimp only [unfoldHeadOnce]; rw [← hd1]
        cases r1 with
        | none =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hrest; rcases hrest with ⟨rfl, rfl⟩
          exact ⟨hwf1, hext1, (fun _ hc => nomatch hc), rfl⟩
        | some f' =>
          obtain ⟨⟨a2, out⟩, hmk, hok⟩ := bind_ok_inv hrest
          simp only [Except.ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, rfl⟩
          obtain ⟨hwf2, hext2, hout, hdout⟩ := mkApp_spec hwf1 (hr1 f' rfl) (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) hext1.sizeLe) hmk
          refine ⟨hwf2, hext1.trans hext2, fun _ hq => by cases hq; exact hout, ?_⟩
          simp only [Option.map_some]; rw [hdout, decode_extends hext1 _ (Nat.lt_trans hc1 he)]
      · simp only [ht5, Bool.false_eq_true, ↓reduceIte] at h
        by_cases ht8 : ((a.nodeAt e.toNat).tag == tagFst) = true
        · have htag : (a.nodeAt e.toNat).tag = tagFst := beq_iff_eq.mp ht8
          have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htag]; decide)
          simp only [ht8, ↓reduceIte, hc0, ↓reduceDIte] at h
          obtain ⟨⟨a1, r1⟩, hrec, hrest⟩ := bind_ok_inv h
          obtain ⟨hwf1, hext1, hr1, hd1⟩ := ih _ hc0 _ rfl env a a1 r1 hwf henv (Nat.lt_trans hc0 he) hrec
          rw [show a.decode e.toNat = .fst (a.decode (a.nodeAt e.toNat).c0.toNat) by rw [decode_of_nodeAt hwf he, htag]; rfl]
          dsimp only [unfoldHeadOnce]; rw [← hd1]
          cases r1 with
          | none =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at hrest; rcases hrest with ⟨rfl, rfl⟩
            exact ⟨hwf1, hext1, (fun _ hc => nomatch hc), rfl⟩
          | some p' =>
            obtain ⟨⟨a2, out⟩, hmk, hok⟩ := bind_ok_inv hrest
            simp only [Except.ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, rfl⟩
            obtain ⟨hwf2, hext2, hout, hdout⟩ := mkFst_spec hwf1 (hr1 p' rfl) hmk
            exact ⟨hwf2, hext1.trans hext2, fun _ hq => by cases hq; exact hout, by simp only [Option.map_some, hdout]⟩
        · simp only [ht8, Bool.false_eq_true, ↓reduceIte] at h
          by_cases ht9 : ((a.nodeAt e.toNat).tag == tagSnd) = true
          · have htag : (a.nodeAt e.toNat).tag = tagSnd := beq_iff_eq.mp ht9
            have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htag]; decide)
            simp only [ht9, ↓reduceIte, hc0, ↓reduceDIte] at h
            obtain ⟨⟨a1, r1⟩, hrec, hrest⟩ := bind_ok_inv h
            obtain ⟨hwf1, hext1, hr1, hd1⟩ := ih _ hc0 _ rfl env a a1 r1 hwf henv (Nat.lt_trans hc0 he) hrec
            rw [show a.decode e.toNat = .snd (a.decode (a.nodeAt e.toNat).c0.toNat) by rw [decode_of_nodeAt hwf he, htag]; rfl]
            dsimp only [unfoldHeadOnce]; rw [← hd1]
            cases r1 with
            | none =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at hrest; rcases hrest with ⟨rfl, rfl⟩
              exact ⟨hwf1, hext1, (fun _ hc => nomatch hc), rfl⟩
            | some p' =>
              obtain ⟨⟨a2, out⟩, hmk, hok⟩ := bind_ok_inv hrest
              simp only [Except.ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, rfl⟩
              obtain ⟨hwf2, hext2, hout, hdout⟩ := mkSnd_spec hwf1 (hr1 p' rfl) hmk
              exact ⟨hwf2, hext1.trans hext2, fun _ hq => by cases hq; exact hout, by simp only [Option.map_some, hdout]⟩
          · simp only [ht9, Bool.false_eq_true, ↓reduceIte] at h
            by_cases ht13 : ((a.nodeAt e.toNat).tag == tagElimEmpty) = true
            · have htag : (a.nodeAt e.toNat).tag = tagElimEmpty := beq_iff_eq.mp ht13
              have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htag]; decide)
              have hc1 : (a.nodeAt e.toNat).c1.toNat < e.toNat := ha.2.1 (by rw [htag]; decide)
              simp only [ht13, ↓reduceIte, hc1, ↓reduceDIte] at h
              obtain ⟨⟨a1, r1⟩, hrec, hrest⟩ := bind_ok_inv h
              obtain ⟨hwf1, hext1, hr1, hd1⟩ := ih _ hc1 _ rfl env a a1 r1 hwf henv (Nat.lt_trans hc1 he) hrec
              rw [show a.decode e.toNat = .elimEmpty (a.decode (a.nodeAt e.toNat).c0.toNat) (a.decode (a.nodeAt e.toNat).c1.toNat) by rw [decode_of_nodeAt hwf he, htag]; rfl]
              dsimp only [unfoldHeadOnce]; rw [← hd1]
              cases r1 with
              | none =>
                simp only [Except.ok.injEq, Prod.mk.injEq] at hrest; rcases hrest with ⟨rfl, rfl⟩
                exact ⟨hwf1, hext1, (fun _ hc => nomatch hc), rfl⟩
              | some s' =>
                obtain ⟨⟨a2, out⟩, hmk, hok⟩ := bind_ok_inv hrest
                simp only [Except.ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, rfl⟩
                obtain ⟨hwf2, hext2, hout, hdout⟩ := mkElimEmpty_spec hwf1 (Nat.lt_of_lt_of_le (Nat.lt_trans hc0 he) hext1.sizeLe) (hr1 s' rfl) hmk
                exact ⟨hwf2, hext1.trans hext2, fun _ hq => by cases hq; exact hout, by simp only [Option.map_some, hdout, decode_extends hext1 _ (Nat.lt_trans hc0 he)]⟩
            · simp only [ht13, Bool.false_eq_true, ↓reduceIte] at h
              by_cases ht29 : ((a.nodeAt e.toNat).tag == tagElimSEmpty) = true
              · have htag : (a.nodeAt e.toNat).tag = tagElimSEmpty := beq_iff_eq.mp ht29
                have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htag]; decide)
                have hc1 : (a.nodeAt e.toNat).c1.toNat < e.toNat := ha.2.1 (by rw [htag]; decide)
                simp only [ht29, ↓reduceIte, hc1, ↓reduceDIte] at h
                obtain ⟨⟨a1, r1⟩, hrec, hrest⟩ := bind_ok_inv h
                obtain ⟨hwf1, hext1, hr1, hd1⟩ := ih _ hc1 _ rfl env a a1 r1 hwf henv (Nat.lt_trans hc1 he) hrec
                rw [show a.decode e.toNat = .elimSEmpty (a.decode (a.nodeAt e.toNat).c0.toNat) (a.decode (a.nodeAt e.toNat).c1.toNat) by rw [decode_of_nodeAt hwf he, htag]; rfl]
                dsimp only [unfoldHeadOnce]; rw [← hd1]
                cases r1 with
                | none =>
                  simp only [Except.ok.injEq, Prod.mk.injEq] at hrest; rcases hrest with ⟨rfl, rfl⟩
                  exact ⟨hwf1, hext1, (fun _ hc => nomatch hc), rfl⟩
                | some s' =>
                  obtain ⟨⟨a2, out⟩, hmk, hok⟩ := bind_ok_inv hrest
                  simp only [Except.ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, rfl⟩
                  obtain ⟨hwf2, hext2, hout, hdout⟩ := mkElimSEmpty_spec hwf1 (Nat.lt_of_lt_of_le (Nat.lt_trans hc0 he) hext1.sizeLe) (hr1 s' rfl) hmk
                  exact ⟨hwf2, hext1.trans hext2, fun _ hq => by cases hq; exact hout, by simp only [Option.map_some, hdout, decode_extends hext1 _ (Nat.lt_trans hc0 he)]⟩
              · simp only [ht29, Bool.false_eq_true, ↓reduceIte] at h
                by_cases ht17 : ((a.nodeAt e.toNat).tag == tagCase) = true
                · have htag : (a.nodeAt e.toNat).tag = tagCase := beq_iff_eq.mp ht17
                  have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htag]; decide)
                  have hc1 : (a.nodeAt e.toNat).c1.toNat < e.toNat := ha.2.1 (by rw [htag]; decide)
                  have hc2 : (a.nodeAt e.toNat).c2.toNat < e.toNat := ha.2.2.1 (by rw [htag]; decide)
                  have hc3 : (a.nodeAt e.toNat).c3.toNat < e.toNat := ha.2.2.2 (by rw [htag]; decide)
                  simp only [ht17, ↓reduceIte, hc3, ↓reduceDIte] at h
                  obtain ⟨⟨a1, r1⟩, hrec, hrest⟩ := bind_ok_inv h
                  obtain ⟨hwf1, hext1, hr1, hd1⟩ := ih _ hc3 _ rfl env a a1 r1 hwf henv (Nat.lt_trans hc3 he) hrec
                  rw [show a.decode e.toNat = .case (a.decode (a.nodeAt e.toNat).c0.toNat) (a.decode (a.nodeAt e.toNat).c1.toNat) (a.decode (a.nodeAt e.toNat).c2.toNat) (a.decode (a.nodeAt e.toNat).c3.toNat) by rw [decode_of_nodeAt hwf he, htag]; rfl]
                  dsimp only [unfoldHeadOnce]; rw [← hd1]
                  cases r1 with
                  | none =>
                    simp only [Except.ok.injEq, Prod.mk.injEq] at hrest; rcases hrest with ⟨rfl, rfl⟩
                    exact ⟨hwf1, hext1, (fun _ hc => nomatch hc), rfl⟩
                  | some s' =>
                    obtain ⟨⟨a2, out⟩, hmk, hok⟩ := bind_ok_inv hrest
                    simp only [Except.ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, rfl⟩
                    obtain ⟨hwf2, hext2, hout, hdout⟩ := mkCase_spec hwf1
                      (Nat.lt_of_lt_of_le (Nat.lt_trans hc0 he) hext1.sizeLe)
                      (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) hext1.sizeLe)
                      (Nat.lt_of_lt_of_le (Nat.lt_trans hc2 he) hext1.sizeLe) (hr1 s' rfl) hmk
                    exact ⟨hwf2, hext1.trans hext2, fun _ hq => by cases hq; exact hout, by
                      simp only [Option.map_some, hdout, decode_extends hext1 _ (Nat.lt_trans hc0 he),
                        decode_extends hext1 _ (Nat.lt_trans hc1 he), decode_extends hext1 _ (Nat.lt_trans hc2 he)]⟩
                · simp only [ht17, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases ht22 : ((a.nodeAt e.toNat).tag == tagElimNat) = true
                  · have htag : (a.nodeAt e.toNat).tag = tagElimNat := beq_iff_eq.mp ht22
                    have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htag]; decide)
                    have hc1 : (a.nodeAt e.toNat).c1.toNat < e.toNat := ha.2.1 (by rw [htag]; decide)
                    have hc2 : (a.nodeAt e.toNat).c2.toNat < e.toNat := ha.2.2.1 (by rw [htag]; decide)
                    have hc3 : (a.nodeAt e.toNat).c3.toNat < e.toNat := ha.2.2.2 (by rw [htag]; decide)
                    simp only [ht22, ↓reduceIte, hc3, ↓reduceDIte] at h
                    obtain ⟨⟨a1, r1⟩, hrec, hrest⟩ := bind_ok_inv h
                    obtain ⟨hwf1, hext1, hr1, hd1⟩ := ih _ hc3 _ rfl env a a1 r1 hwf henv (Nat.lt_trans hc3 he) hrec
                    rw [show a.decode e.toNat = .elimNat (a.decode (a.nodeAt e.toNat).c0.toNat) (a.decode (a.nodeAt e.toNat).c1.toNat) (a.decode (a.nodeAt e.toNat).c2.toNat) (a.decode (a.nodeAt e.toNat).c3.toNat) by rw [decode_of_nodeAt hwf he, htag]; rfl]
                    dsimp only [unfoldHeadOnce]; rw [← hd1]
                    cases r1 with
                    | none =>
                      simp only [Except.ok.injEq, Prod.mk.injEq] at hrest; rcases hrest with ⟨rfl, rfl⟩
                      exact ⟨hwf1, hext1, (fun _ hc => nomatch hc), rfl⟩
                    | some s' =>
                      obtain ⟨⟨a2, out⟩, hmk, hok⟩ := bind_ok_inv hrest
                      simp only [Except.ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, rfl⟩
                      obtain ⟨hwf2, hext2, hout, hdout⟩ := mkElimNat_spec hwf1
                        (Nat.lt_of_lt_of_le (Nat.lt_trans hc0 he) hext1.sizeLe)
                        (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) hext1.sizeLe)
                        (Nat.lt_of_lt_of_le (Nat.lt_trans hc2 he) hext1.sizeLe) (hr1 s' rfl) hmk
                      exact ⟨hwf2, hext1.trans hext2, fun _ hq => by cases hq; exact hout, by
                        simp only [Option.map_some, hdout, decode_extends hext1 _ (Nat.lt_trans hc0 he),
                          decode_extends hext1 _ (Nat.lt_trans hc1 he), decode_extends hext1 _ (Nat.lt_trans hc2 he)]⟩
                  · simp only [ht22, Bool.false_eq_true, ↓reduceIte] at h
                    by_cases ht25 : ((a.nodeAt e.toNat).tag == tagJ) = true
                    · have htag : (a.nodeAt e.toNat).tag = tagJ := beq_iff_eq.mp ht25
                      have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htag]; decide)
                      have hc1 : (a.nodeAt e.toNat).c1.toNat < e.toNat := ha.2.1 (by rw [htag]; decide)
                      have hc2 : (a.nodeAt e.toNat).c2.toNat < e.toNat := ha.2.2.1 (by rw [htag]; decide)
                      simp only [ht25, ↓reduceIte, hc2, ↓reduceDIte] at h
                      obtain ⟨⟨a1, r1⟩, hrec, hrest⟩ := bind_ok_inv h
                      obtain ⟨hwf1, hext1, hr1, hd1⟩ := ih _ hc2 _ rfl env a a1 r1 hwf henv (Nat.lt_trans hc2 he) hrec
                      rw [show a.decode e.toNat = .j (a.decode (a.nodeAt e.toNat).c0.toNat) (a.decode (a.nodeAt e.toNat).c1.toNat) (a.decode (a.nodeAt e.toNat).c2.toNat) by rw [decode_of_nodeAt hwf he, htag]; rfl]
                      dsimp only [unfoldHeadOnce]; rw [← hd1]
                      cases r1 with
                      | none =>
                        simp only [Except.ok.injEq, Prod.mk.injEq] at hrest; rcases hrest with ⟨rfl, rfl⟩
                        exact ⟨hwf1, hext1, (fun _ hc => nomatch hc), rfl⟩
                      | some s' =>
                        obtain ⟨⟨a2, out⟩, hmk, hok⟩ := bind_ok_inv hrest
                        simp only [Except.ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, rfl⟩
                        obtain ⟨hwf2, hext2, hout, hdout⟩ := mkJ_spec hwf1
                          (Nat.lt_of_lt_of_le (Nat.lt_trans hc0 he) hext1.sizeLe)
                          (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) hext1.sizeLe) (hr1 s' rfl) hmk
                        exact ⟨hwf2, hext1.trans hext2, fun _ hq => by cases hq; exact hout, by
                          simp only [Option.map_some, hdout, decode_extends hext1 _ (Nat.lt_trans hc0 he),
                            decode_extends hext1 _ (Nat.lt_trans hc1 he)]⟩
                    · simp only [ht25, Bool.false_eq_true, ↓reduceIte] at h
                      by_cases ht32 : ((a.nodeAt e.toNat).tag == tagElimSquash) = true
                      · have htag : (a.nodeAt e.toNat).tag = tagElimSquash := beq_iff_eq.mp ht32
                        have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htag]; decide)
                        have hc1 : (a.nodeAt e.toNat).c1.toNat < e.toNat := ha.2.1 (by rw [htag]; decide)
                        have hc2 : (a.nodeAt e.toNat).c2.toNat < e.toNat := ha.2.2.1 (by rw [htag]; decide)
                        simp only [ht32, ↓reduceIte, hc2, ↓reduceDIte] at h
                        obtain ⟨⟨a1, r1⟩, hrec, hrest⟩ := bind_ok_inv h
                        obtain ⟨hwf1, hext1, hr1, hd1⟩ := ih _ hc2 _ rfl env a a1 r1 hwf henv (Nat.lt_trans hc2 he) hrec
                        rw [show a.decode e.toNat = .elimSquash (a.decode (a.nodeAt e.toNat).c0.toNat) (a.decode (a.nodeAt e.toNat).c1.toNat) (a.decode (a.nodeAt e.toNat).c2.toNat) by rw [decode_of_nodeAt hwf he, htag]; rfl]
                        dsimp only [unfoldHeadOnce]; rw [← hd1]
                        cases r1 with
                        | none =>
                          simp only [Except.ok.injEq, Prod.mk.injEq] at hrest; rcases hrest with ⟨rfl, rfl⟩
                          exact ⟨hwf1, hext1, (fun _ hc => nomatch hc), rfl⟩
                        | some s' =>
                          obtain ⟨⟨a2, out⟩, hmk, hok⟩ := bind_ok_inv hrest
                          simp only [Except.ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, rfl⟩
                          obtain ⟨hwf2, hext2, hout, hdout⟩ := mkElimSquash_spec hwf1
                            (Nat.lt_of_lt_of_le (Nat.lt_trans hc0 he) hext1.sizeLe)
                            (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) hext1.sizeLe) (hr1 s' rfl) hmk
                          exact ⟨hwf2, hext1.trans hext2, fun _ hq => by cases hq; exact hout, by
                            simp only [Option.map_some, hdout, decode_extends hext1 _ (Nat.lt_trans hc0 he),
                              decode_extends hext1 _ (Nat.lt_trans hc1 he)]⟩
                      · simp only [ht32, Bool.false_eq_true, ↓reduceIte] at h
                        by_cases ht33 : ((a.nodeAt e.toNat).tag == tagUnsquashEmpty) = true
                        · have htag : (a.nodeAt e.toNat).tag = tagUnsquashEmpty := beq_iff_eq.mp ht33
                          have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htag]; decide)
                          simp only [ht33, ↓reduceIte, hc0, ↓reduceDIte] at h
                          obtain ⟨⟨a1, r1⟩, hrec, hrest⟩ := bind_ok_inv h
                          obtain ⟨hwf1, hext1, hr1, hd1⟩ := ih _ hc0 _ rfl env a a1 r1 hwf henv (Nat.lt_trans hc0 he) hrec
                          rw [show a.decode e.toNat = .unsquashEmpty (a.decode (a.nodeAt e.toNat).c0.toNat) by rw [decode_of_nodeAt hwf he, htag]; rfl]
                          dsimp only [unfoldHeadOnce]; rw [← hd1]
                          cases r1 with
                          | none =>
                            simp only [Except.ok.injEq, Prod.mk.injEq] at hrest; rcases hrest with ⟨rfl, rfl⟩
                            exact ⟨hwf1, hext1, (fun _ hc => nomatch hc), rfl⟩
                          | some s' =>
                            obtain ⟨⟨a2, out⟩, hmk, hok⟩ := bind_ok_inv hrest
                            simp only [Except.ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, rfl⟩
                            obtain ⟨hwf2, hext2, hout, hdout⟩ := mkUnsquashEmpty_spec hwf1 (hr1 s' rfl) hmk
                            exact ⟨hwf2, hext1.trans hext2, fun _ hq => by cases hq; exact hout, by simp only [Option.map_some, hdout]⟩
                        · simp only [ht33, Bool.false_eq_true, ↓reduceIte] at h
                          by_cases ht36 : ((a.nodeAt e.toNat).tag == tagElimW) = true
                          · have htag : (a.nodeAt e.toNat).tag = tagElimW := beq_iff_eq.mp ht36
                            have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htag]; decide)
                            have hc1 : (a.nodeAt e.toNat).c1.toNat < e.toNat := ha.2.1 (by rw [htag]; decide)
                            have hc2 : (a.nodeAt e.toNat).c2.toNat < e.toNat := ha.2.2.1 (by rw [htag]; decide)
                            simp only [ht36, ↓reduceIte, hc2, ↓reduceDIte] at h
                            obtain ⟨⟨a1, r1⟩, hrec, hrest⟩ := bind_ok_inv h
                            obtain ⟨hwf1, hext1, hr1, hd1⟩ := ih _ hc2 _ rfl env a a1 r1 hwf henv (Nat.lt_trans hc2 he) hrec
                            rw [show a.decode e.toNat = .elimW (a.decode (a.nodeAt e.toNat).c0.toNat) (a.decode (a.nodeAt e.toNat).c1.toNat) (a.decode (a.nodeAt e.toNat).c2.toNat) by rw [decode_of_nodeAt hwf he, htag]; rfl]
                            dsimp only [unfoldHeadOnce]; rw [← hd1]
                            cases r1 with
                            | none =>
                              simp only [Except.ok.injEq, Prod.mk.injEq] at hrest; rcases hrest with ⟨rfl, rfl⟩
                              exact ⟨hwf1, hext1, (fun _ hc => nomatch hc), rfl⟩
                            | some s' =>
                              obtain ⟨⟨a2, out⟩, hmk, hok⟩ := bind_ok_inv hrest
                              simp only [Except.ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, rfl⟩
                              obtain ⟨hwf2, hext2, hout, hdout⟩ := mkElimW_spec hwf1
                                (Nat.lt_of_lt_of_le (Nat.lt_trans hc0 he) hext1.sizeLe)
                                (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) hext1.sizeLe) (hr1 s' rfl) hmk
                              exact ⟨hwf2, hext1.trans hext2, fun _ hq => by cases hq; exact hout, by
                                simp only [Option.map_some, hdout, decode_extends hext1 _ (Nat.lt_trans hc0 he),
                                  decode_extends hext1 _ (Nat.lt_trans hc1 he)]⟩
                          · simp only [ht36, Bool.false_eq_true, ↓reduceIte] at h
                            by_cases ht39 : ((a.nodeAt e.toNat).tag == tagElimWf) = true
                            · have htag : (a.nodeAt e.toNat).tag = tagElimWf := beq_iff_eq.mp ht39
                              have hc0 : (a.nodeAt e.toNat).c0.toNat < e.toNat := ha.1 (by rw [htag]; decide)
                              have hc1 : (a.nodeAt e.toNat).c1.toNat < e.toNat := ha.2.1 (by rw [htag]; decide)
                              have hc2 : (a.nodeAt e.toNat).c2.toNat < e.toNat := ha.2.2.1 (by rw [htag]; decide)
                              simp only [ht39, ↓reduceIte, hc2, ↓reduceDIte] at h
                              obtain ⟨⟨a1, r1⟩, hrec, hrest⟩ := bind_ok_inv h
                              obtain ⟨hwf1, hext1, hr1, hd1⟩ := ih _ hc2 _ rfl env a a1 r1 hwf henv (Nat.lt_trans hc2 he) hrec
                              rw [show a.decode e.toNat = .elimWf (a.decode (a.nodeAt e.toNat).c0.toNat) (a.decode (a.nodeAt e.toNat).c1.toNat) (a.decode (a.nodeAt e.toNat).c2.toNat) by rw [decode_of_nodeAt hwf he, htag]; rfl]
                              dsimp only [unfoldHeadOnce]; rw [← hd1]
                              cases r1 with
                              | none =>
                                simp only [Except.ok.injEq, Prod.mk.injEq] at hrest; rcases hrest with ⟨rfl, rfl⟩
                                exact ⟨hwf1, hext1, (fun _ hc => nomatch hc), rfl⟩
                              | some s' =>
                                obtain ⟨⟨a2, out⟩, hmk, hok⟩ := bind_ok_inv hrest
                                simp only [Except.ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, rfl⟩
                                obtain ⟨hwf2, hext2, hout, hdout⟩ := mkElimWf_spec hwf1
                                  (Nat.lt_of_lt_of_le (Nat.lt_trans hc0 he) hext1.sizeLe)
                                  (Nat.lt_of_lt_of_le (Nat.lt_trans hc1 he) hext1.sizeLe) (hr1 s' rfl) hmk
                                exact ⟨hwf2, hext1.trans hext2, fun _ hq => by cases hq; exact hout, by
                                  simp only [Option.map_some, hdout, decode_extends hext1 _ (Nat.lt_trans hc0 he),
                                    decode_extends hext1 _ (Nat.lt_trans hc1 he)]⟩
                            · simp only [ht39, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                              rcases h with ⟨rfl, rfl⟩
                              refine ⟨hwf, Arena.Extends.refl a, (fun _ hc => nomatch hc), ?_⟩
                              rw [decode_of_nodeAt hwf he]
                              have hne1 := tag_ne_of_ne (ne_of_beq_false ht1) (by decide : 1 < 256)
                              have hne5 := tag_ne_of_ne (ne_of_beq_false ht5) (by decide : 5 < 256)
                              have hne8 := tag_ne_of_ne (ne_of_beq_false ht8) (by decide : 8 < 256)
                              have hne9 := tag_ne_of_ne (ne_of_beq_false ht9) (by decide : 9 < 256)
                              have hne13 := tag_ne_of_ne (ne_of_beq_false ht13) (by decide : 13 < 256)
                              have hne17 := tag_ne_of_ne (ne_of_beq_false ht17) (by decide : 17 < 256)
                              have hne22 := tag_ne_of_ne (ne_of_beq_false ht22) (by decide : 22 < 256)
                              have hne25 := tag_ne_of_ne (ne_of_beq_false ht25) (by decide : 25 < 256)
                              have hne29 := tag_ne_of_ne (ne_of_beq_false ht29) (by decide : 29 < 256)
                              have hne32 := tag_ne_of_ne (ne_of_beq_false ht32) (by decide : 32 < 256)
                              have hne33 := tag_ne_of_ne (ne_of_beq_false ht33) (by decide : 33 < 256)
                              have hne36 := tag_ne_of_ne (ne_of_beq_false ht36) (by decide : 36 < 256)
                              have hne39 := tag_ne_of_ne (ne_of_beq_false ht39) (by decide : 39 < 256)
                              split <;> first | contradiction | rfl

end CoreKernel.Spec
