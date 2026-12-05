import CoreKernel.Expr
import CoreKernel.Subst
import CoreKernel.Reduce
import CoreKernel.Spec.Reduction

/-!
Conservativity of `Expr.natLit`: syntactic desugaring into unary `zero`/`succ`
chains commutes with `lift`/`substAt`, eliminates every `natLit` node, and
maps every `Step` / `Reduces` / `whnf` run in `K0` to a `natLit`-free reduction.

Zero `sorry`, zero extra axioms.
-/

namespace CoreKernel.Spec

/-- Unary encoding of a natural number as `succ^n zero`. -/
def unaryNat : Nat → Expr
  | 0 => .zero
  | n + 1 => .succ (unaryNat n)

/-- Predicate stating that `e` contains no `Expr.natLit` nodes. -/
def NatLitFree : Expr → Prop
  | .natLit _ => False
  | .var _ | .const _ | .sort _ | .unit _ | .triv _ | .empty _ | .nat | .zero | .sEmpty _ => True
  | .fst a | .snd a | .succ a | .squash a | .unsquashEmpty a => NatLitFree a
  | .pi a b | .lam a b | .app a b | .sigma a b | .elimEmpty a b | .sum a b
  | .refl a b | .sRefl a b | .elimSEmpty a b | .mkSquash a b | .w a b | .wf _ a b =>
      NatLitFree a ∧ NatLitFree b
  | .inl a b c | .inr a b c | .id a b c | .j a b c | .sEq a b c
  | .elimSquash a b c | .elimW a b c | .elimWf a b c =>
      NatLitFree a ∧ NatLitFree b ∧ NatLitFree c
  | .pair a b c d | .case a b c d | .elimNat a b c d | .sup a b c d | .supf _ a b c d =>
      NatLitFree a ∧ NatLitFree b ∧ NatLitFree c ∧ NatLitFree d

/-- Pure syntactic desugaring eliminating `Expr.natLit`. -/
def desugar : Expr → Expr
  | .natLit n => unaryNat n.toNat
  | .var i => .var i
  | .const id => .const id
  | .sort l => .sort l
  | .pi a b => .pi (desugar a) (desugar b)
  | .lam a b => .lam (desugar a) (desugar b)
  | .app f a => .app (desugar f) (desugar a)
  | .sigma a b => .sigma (desugar a) (desugar b)
  | .pair at_ bt a b => .pair (desugar at_) (desugar bt) (desugar a) (desugar b)
  | .fst p => .fst (desugar p)
  | .snd p => .snd (desugar p)
  | .unit l => .unit l
  | .triv l => .triv l
  | .empty l => .empty l
  | .elimEmpty m s => .elimEmpty (desugar m) (desugar s)
  | .sum a b => .sum (desugar a) (desugar b)
  | .inl a b x => .inl (desugar a) (desugar b) (desugar x)
  | .inr a b y => .inr (desugar a) (desugar b) (desugar y)
  | .case m cl cr s => .case (desugar m) (desugar cl) (desugar cr) (desugar s)
  | .nat => .nat
  | .zero => .zero
  | .succ n => .succ (desugar n)
  | .elimNat m b st s => .elimNat (desugar m) (desugar b) (desugar st) (desugar s)
  | .id t a b => .id (desugar t) (desugar a) (desugar b)
  | .refl t a => .refl (desugar t) (desugar a)
  | .j m b eq => .j (desugar m) (desugar b) (desugar eq)
  | .sEq t a b => .sEq (desugar t) (desugar a) (desugar b)
  | .sRefl t a => .sRefl (desugar t) (desugar a)
  | .sEmpty l => .sEmpty l
  | .elimSEmpty m s => .elimSEmpty (desugar m) (desugar s)
  | .squash a => .squash (desugar a)
  | .mkSquash t a => .mkSquash (desugar t) (desugar a)
  | .elimSquash m c s => .elimSquash (desugar m) (desugar c) (desugar s)
  | .unsquashEmpty s => .unsquashEmpty (desugar s)
  | .w s p => .w (desugar s) (desugar p)
  | .sup s p a cs => .sup (desugar s) (desugar p) (desugar a) (desugar cs)
  | .elimW m st s => .elimW (desugar m) (desugar st) (desugar s)
  | .wf l s n => .wf l (desugar s) (desugar n)
  | .supf l s n a cs => .supf l (desugar s) (desugar n) (desugar a) (desugar cs)
  | .elimWf m st s => .elimWf (desugar m) (desugar st) (desugar s)

def desugarDecl (d : Decl) : Decl :=
  { name := d.name, ty := desugar d.ty, body := d.body.map desugar }

def desugarEnv (env : Env) : Env :=
  { slots := env.slots.map (·.map desugarDecl) }

theorem unaryNat_free : ∀ n, NatLitFree (unaryNat n)
  | 0 => trivial
  | n + 1 => unaryNat_free n

/-- The output of `desugar` contains zero `Expr.natLit` nodes. -/
theorem desugar_natLitFree : ∀ e, NatLitFree (desugar e)
  | .natLit n => unaryNat_free n.toNat
  | .var _ | .const _ | .sort _ | .unit _ | .triv _ | .empty _ | .nat | .zero | .sEmpty _ => trivial
  | .fst a | .snd a | .succ a | .squash a | .unsquashEmpty a => desugar_natLitFree a
  | .pi a b | .lam a b | .app a b | .sigma a b | .elimEmpty a b | .sum a b
  | .refl a b | .sRefl a b | .elimSEmpty a b | .mkSquash a b | .w a b | .wf _ a b =>
      ⟨desugar_natLitFree a, desugar_natLitFree b⟩
  | .inl a b c | .inr a b c | .id a b c | .j a b c | .sEq a b c
  | .elimSquash a b c | .elimW a b c | .elimWf a b c =>
      ⟨desugar_natLitFree a, desugar_natLitFree b, desugar_natLitFree c⟩
  | .pair a b c d | .case a b c d | .elimNat a b c d | .sup a b c d | .supf _ a b c d =>
      ⟨desugar_natLitFree a, desugar_natLitFree b, desugar_natLitFree c, desugar_natLitFree d⟩

theorem lift_unaryNat (n : Nat) (by_ c : UInt32) : lift (unaryNat n) by_ c = unaryNat n := by
  induction n with
  | zero => unfold lift; split <;> rfl
  | succ k ih =>
    unfold unaryNat lift
    split
    · rfl
    · exact congrArg Expr.succ ih

theorem substAt_unaryNat (n : Nat) (val : Expr) (d : UInt32) :
    substAt (unaryNat n) val d = unaryNat n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Expr.succ ih

/-- `desugar` commutes with de Bruijn lifting. -/
theorem desugar_lift (e : Expr) (by_ c : UInt32) :
    desugar (lift e by_ c) = lift (desugar e) by_ c := by
  by_cases hby : by_ = 0
  · subst hby; simp [lift_zero]
  · have hbeq : (by_ == 0) = false := beq_false_of_ne hby
    induction e generalizing c with
    | natLit n =>
      have hl : lift (.natLit n) by_ c = .natLit n := by unfold lift; simp [hbeq]
      rw [hl, desugar, lift_unaryNat]
    | var i =>
      by_cases hc : i ≥ c <;> simp [lift, hbeq, hc, desugar]
    | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | sEmpty _ =>
      unfold lift desugar; simp [hbeq]
    | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 | app _ _ ih1 ih2 | sigma _ _ ih1 ih2
    | elimEmpty _ _ ih1 ih2 | sum _ _ ih1 ih2 | refl _ _ ih1 ih2 | sRefl _ _ ih1 ih2
    | elimSEmpty _ _ ih1 ih2 | mkSquash _ _ ih1 ih2 | w _ _ ih1 ih2 | wf _ _ _ ih1 ih2 =>
      unfold lift desugar; simp [hbeq, ih1, ih2]
    | fst _ ih | snd _ ih | succ _ ih | squash _ ih | unsquashEmpty _ ih =>
      unfold lift desugar; simp [hbeq, ih]
    | inl _ _ _ ih1 ih2 ih3 | inr _ _ _ ih1 ih2 ih3 | id _ _ _ ih1 ih2 ih3
    | j _ _ _ ih1 ih2 ih3 | sEq _ _ _ ih1 ih2 ih3 | elimSquash _ _ _ ih1 ih2 ih3
    | elimW _ _ _ ih1 ih2 ih3 | elimWf _ _ _ ih1 ih2 ih3 =>
      unfold lift desugar; simp [hbeq, ih1, ih2, ih3]
    | pair _ _ _ _ ih1 ih2 ih3 ih4 | case _ _ _ _ ih1 ih2 ih3 ih4
    | elimNat _ _ _ _ ih1 ih2 ih3 ih4 | sup _ _ _ _ ih1 ih2 ih3 ih4
    | supf _ _ _ _ _ ih1 ih2 ih3 ih4 =>
      unfold lift desugar; simp [hbeq, ih1, ih2, ih3, ih4]

/-- `desugar` commutes with de Bruijn substitution. -/
theorem desugar_substAt (e val : Expr) (d : UInt32) :
    desugar (substAt e val d) = substAt (desugar e) (desugar val) d := by
  induction e generalizing d with
  | natLit n =>
    simp only [substAt, desugar, substAt_unaryNat]
  | var i =>
    simp only [substAt, desugar]
    split
    · exact desugar_lift val d 0
    · split <;> rfl
  | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | sEmpty _ => rfl
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 | app _ _ ih1 ih2 | sigma _ _ ih1 ih2
  | elimEmpty _ _ ih1 ih2 | sum _ _ ih1 ih2 | refl _ _ ih1 ih2 | sRefl _ _ ih1 ih2
  | elimSEmpty _ _ ih1 ih2 | mkSquash _ _ ih1 ih2 | w _ _ ih1 ih2 | wf _ _ _ ih1 ih2 =>
    simp only [substAt, desugar, ih1, ih2]
  | fst _ ih | snd _ ih | succ _ ih | squash _ ih | unsquashEmpty _ ih =>
    simp only [substAt, desugar, ih]
  | inl _ _ _ ih1 ih2 ih3 | inr _ _ _ ih1 ih2 ih3 | id _ _ _ ih1 ih2 ih3
  | j _ _ _ ih1 ih2 ih3 | sEq _ _ _ ih1 ih2 ih3 | elimSquash _ _ _ ih1 ih2 ih3
  | elimW _ _ _ ih1 ih2 ih3 | elimWf _ _ _ ih1 ih2 ih3 =>
    simp only [substAt, desugar, ih1, ih2, ih3]
  | pair _ _ _ _ ih1 ih2 ih3 ih4 | case _ _ _ _ ih1 ih2 ih3 ih4
  | elimNat _ _ _ _ ih1 ih2 ih3 ih4 | sup _ _ _ _ ih1 ih2 ih3 ih4
  | supf _ _ _ _ _ ih1 ih2 ih3 ih4 =>
    simp only [substAt, desugar, ih1, ih2, ih3, ih4]

theorem desugar_subst (e val : Expr) : desugar (subst e val) = subst (desugar e) (desugar val) :=
  desugar_substAt e val 0

theorem desugar_subst2 (e v1 v0 : Expr) :
    desugar (subst2 e v1 v0) = subst2 (desugar e) (desugar v1) (desugar v0) := by
  simp [subst2, desugar_subst, desugar_substAt]

theorem desugar_subst3 (e v2 v1 v0 : Expr) :
    desugar (subst3 e v2 v1 v0) = subst3 (desugar e) (desugar v2) (desugar v1) (desugar v0) := by
  simp [subst3, desugar_subst, desugar_substAt]

theorem desugar_mkVec (l : Level) (elem len : Expr) :
    desugar (mkVec l elem len) = mkVec l (desugar elem) (desugar len) := by
  simp [mkVec, desugar, desugar_lift]

theorem desugar_mkFin (len : Expr) :
    desugar (mkFin len) = mkFin (desugar len) := by
  simp [mkFin, desugar]

theorem desugar_mkNth (l : Level) (elem len cs idx : Expr) :
    desugar (mkNth l elem len cs idx) =
      mkNth l (desugar elem) (desugar len) (desugar cs) (desugar idx) := by
  simp [mkNth, desugar, desugar_mkVec, desugar_mkFin, desugar_lift]

theorem desugarEnv_body (env : Env) (id : UInt32) (body : Expr) :
    env.body id = some body → (desugarEnv env).body id = some (desugar body) := by
  intro h
  simp only [Env.body, Env.get, desugarEnv, Array.size_map, Array.getElem_map] at h ⊢
  split at h
  · rename_i hlt
    simp only [hlt, ↓reduceDIte]
    cases hslot : env.slots[id.toNat] with
    | none => rw [hslot] at h; cases h
    | some d =>
      rw [hslot] at h
      simp only [Option.bind_some] at h
      simp [desugarDecl, h]
  · cases h

private theorem unaryNat_pred {n : UInt64} (hn : n ≠ 0) :
    unaryNat n.toNat = .succ (desugar (if n == 1 then .zero else .natLit (n - 1))) := by
  have hn_pos : 0 < n.toNat := by
    cases h0 : n.toNat with
    | zero =>
      exfalso
      exact hn (UInt64.toNat_inj.mp (by simpa using h0))
    | succ _ => omega
  by_cases h1 : n = 1
  · subst h1
    simp [desugar, unaryNat]
  · have hbeq : (n == 1) = false := beq_false_of_ne h1
    have hsub : (n - 1).toNat = n.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le]
      · simp
      · exact UInt64.le_iff_toNat_le.mpr (by simp; omega)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, desugar, hsub]
    cases hk : n.toNat with
    | zero => omega
    | succ m => simp [unaryNat]

/-- Conservativity of `NatLit` for reduction: every `Step` in `K0` (including
    `iotaNatLitZero` and `iotaNatLitSucc`) maps to a `NatLit`-free `Step`. -/
theorem desugar_step {env : Env} {a b : Expr} (h : Step env a b) :
    Step (desugarEnv env) (desugar a) (desugar b) := by
  induction h with
  | delta hb => exact .delta (desugarEnv_body env _ _ hb)
  | betaApp => rw [desugar, desugar, desugar_subst]; exact .betaApp
  | betaFst => exact .betaFst
  | betaSnd => exact .betaSnd
  | iotaNatZero => exact .iotaNatZero
  | iotaNatLitZero => exact .iotaNatZero
  | @iotaNatLitSucc m b st n hn =>
    simp only [desugar, desugar_subst2]
    rw [unaryNat_pred hn]
    exact .iotaNatSucc
  | iotaNatSucc =>
    simp only [desugar, desugar_subst2]
    exact .iotaNatSucc
  | iotaCaseInl => simp only [desugar, desugar_subst]; exact .iotaCaseInl
  | iotaCaseInr => simp only [desugar, desugar_subst]; exact .iotaCaseInr
  | iotaJ => exact .iotaJ
  | iotaSquash => simp only [desugar, desugar_subst]; exact .iotaSquash
  | iotaUnsquashEmpty => exact .iotaUnsquashEmpty
  | iotaW =>
    simp only [desugar, desugar_subst3, desugar_subst, desugar_lift]
    exact .iotaW
  | iotaWf =>
    simp only [desugar, desugar_subst3, desugar_subst, desugar_lift, desugar_mkFin, desugar_mkNth]
    exact .iotaWf
  | congApp _ ih => exact .congApp ih
  | congFst _ ih => exact .congFst ih
  | congSnd _ ih => exact .congSnd ih
  | congElimEmpty _ ih => exact .congElimEmpty ih
  | congElimSEmpty _ ih => exact .congElimSEmpty ih
  | congElimNat _ ih => exact .congElimNat ih
  | congCase _ ih => exact .congCase ih
  | congJ _ ih => exact .congJ ih
  | congElimSquash _ ih => exact .congElimSquash ih
  | congUnsquashEmpty _ ih => exact .congUnsquashEmpty ih
  | congElimW _ ih => exact .congElimW ih
  | congElimWf _ ih => exact .congElimWf ih

/-- Multi-step conservativity of `NatLit`. -/
theorem desugar_reduces {env : Env} {a b : Expr} (h : Reduces env a b) :
    Reduces (desugarEnv env) (desugar a) (desugar b) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (desugar_step hs) ih

/-- Executable `CoreKernel.whnf` is sound with respect to `NatLit`-free reduction. -/
theorem desugar_whnf_sound {env : Env} {unfoldDelta : Bool} {fuel : Nat}
    {e w : Expr} {rem : { r : Nat // r ≤ fuel }}
    (h : whnf env e unfoldDelta fuel = .ok (w, rem)) :
    Reduces (desugarEnv env) (desugar e) (desugar w) :=
  desugar_reduces (whnf_sound env unfoldDelta fuel e w rem h)

end CoreKernel.Spec
