import CoreKernel.Expr
import CoreKernel.Subst
import CoreKernel.Reduce
import CoreKernel.Spec.Reduction
import CoreKernel.Spec.NatLitConservativity
import CoreKernel.Spec.Declarative
import CoreKernel.Spec.Soundness

/-!
Unconditional syntactic conservativity of `SEq` / `SRefl` / `sEqIrr` over `Squash` + `Id`:

  - `SEq T a b  ↦  Squash (Id T a b)`
  - `SRefl T a  ↦  MkSquash (Id T a a) (Refl T a)`
  - `sEqIrr     ↦  squashIrr`

Because `SEq` has no eliminator in `K0`, this translation commutes strictly with
`lift`, `substAt`, `mkVec`, `mkFin`, `mkNth`, `Step`, and `Reduces`, and preserves
all `HasType` and `DefEq` derivations with ZERO `SoundnessMeta` assumptions and
ZERO `sorry`.

Composing `elimSEq ∘ desugar` simultaneously eliminates both `NatLit` and `SEq`/`SRefl`
from any derivation or declaration accepted by executable `K0` (`checkDecl_pure_sound`).
-/

namespace CoreKernel.Spec

/-- Predicate stating that `e` contains no `Expr.sEq` or `Expr.sRefl` nodes. -/
def SEqFree : Expr → Prop
  | .sEq _ _ _ | .sRefl _ _ => False
  | .var _ | .const _ | .sort _ | .unit _ | .triv _ | .empty _ | .nat | .zero
  | .natLit _ | .sEmpty _ => True
  | .fst a | .snd a | .succ a | .squash a | .unsquashEmpty a => SEqFree a
  | .pi a b | .lam a b | .app a b | .sigma a b | .elimEmpty a b | .sum a b
  | .refl a b | .elimSEmpty a b | .mkSquash a b | .w a b | .wf _ a b =>
      SEqFree a ∧ SEqFree b
  | .inl a b c | .inr a b c | .id a b c | .j a b c
  | .elimSquash a b c | .elimW a b c | .elimWf a b c =>
      SEqFree a ∧ SEqFree b ∧ SEqFree c
  | .pair a b c d | .case a b c d | .elimNat a b c d | .sup a b c d | .supf _ a b c d =>
      SEqFree a ∧ SEqFree b ∧ SEqFree c ∧ SEqFree d

/-- Pure syntactic translation eliminating `SEq` and `SRefl` in favor of `Squash ∘ Id`. -/
def elimSEq : Expr → Expr
  | .var i => .var i
  | .const id => .const id
  | .sort l => .sort l
  | .pi a b => .pi (elimSEq a) (elimSEq b)
  | .lam a b => .lam (elimSEq a) (elimSEq b)
  | .app f a => .app (elimSEq f) (elimSEq a)
  | .sigma a b => .sigma (elimSEq a) (elimSEq b)
  | .pair at_ bt a b => .pair (elimSEq at_) (elimSEq bt) (elimSEq a) (elimSEq b)
  | .fst p => .fst (elimSEq p)
  | .snd p => .snd (elimSEq p)
  | .unit l => .unit l
  | .triv l => .triv l
  | .empty l => .empty l
  | .elimEmpty m s => .elimEmpty (elimSEq m) (elimSEq s)
  | .sum a b => .sum (elimSEq a) (elimSEq b)
  | .inl a b x => .inl (elimSEq a) (elimSEq b) (elimSEq x)
  | .inr a b y => .inr (elimSEq a) (elimSEq b) (elimSEq y)
  | .case m cl cr s => .case (elimSEq m) (elimSEq cl) (elimSEq cr) (elimSEq s)
  | .nat => .nat
  | .zero => .zero
  | .natLit n => .natLit n
  | .succ n => .succ (elimSEq n)
  | .elimNat m b st s => .elimNat (elimSEq m) (elimSEq b) (elimSEq st) (elimSEq s)
  | .id t a b => .id (elimSEq t) (elimSEq a) (elimSEq b)
  | .refl t a => .refl (elimSEq t) (elimSEq a)
  | .j m b eq => .j (elimSEq m) (elimSEq b) (elimSEq eq)
  | .sEq t a b => .squash (.id (elimSEq t) (elimSEq a) (elimSEq b))
  | .sRefl t a => .mkSquash (.id (elimSEq t) (elimSEq a) (elimSEq a)) (.refl (elimSEq t) (elimSEq a))
  | .sEmpty l => .sEmpty l
  | .elimSEmpty m s => .elimSEmpty (elimSEq m) (elimSEq s)
  | .squash a => .squash (elimSEq a)
  | .mkSquash t a => .mkSquash (elimSEq t) (elimSEq a)
  | .elimSquash m c s => .elimSquash (elimSEq m) (elimSEq c) (elimSEq s)
  | .unsquashEmpty s => .unsquashEmpty (elimSEq s)
  | .w s p => .w (elimSEq s) (elimSEq p)
  | .sup s p a cs => .sup (elimSEq s) (elimSEq p) (elimSEq a) (elimSEq cs)
  | .elimW m st s => .elimW (elimSEq m) (elimSEq st) (elimSEq s)
  | .wf l s n => .wf l (elimSEq s) (elimSEq n)
  | .supf l s n a cs => .supf l (elimSEq s) (elimSEq n) (elimSEq a) (elimSEq cs)
  | .elimWf m st s => .elimWf (elimSEq m) (elimSEq st) (elimSEq s)

def elimSEqDecl (d : Decl) : Decl :=
  { name := d.name, ty := elimSEq d.ty, body := d.body.map elimSEq }

def elimSEqEnv (env : Env) : Env :=
  { slots := env.slots.map (·.map elimSEqDecl) }

def elimSEqCtx (ctx : Ctx) : Ctx :=
  ctx.map elimSEq

/-- The output of `elimSEq` contains zero `Expr.sEq` or `Expr.sRefl` nodes. -/
theorem elimSEq_sEqFree : ∀ e, SEqFree (elimSEq e)
  | .var _ | .const _ | .sort _ | .unit _ | .triv _ | .empty _ | .nat | .zero
  | .natLit _ | .sEmpty _ => trivial
  | .fst a | .snd a | .succ a | .squash a | .unsquashEmpty a => elimSEq_sEqFree a
  | .pi a b | .lam a b | .app a b | .sigma a b | .elimEmpty a b | .sum a b
  | .refl a b | .elimSEmpty a b | .mkSquash a b | .w a b | .wf _ a b =>
      ⟨elimSEq_sEqFree a, elimSEq_sEqFree b⟩
  | .inl a b c | .inr a b c | .id a b c | .j a b c
  | .elimSquash a b c | .elimW a b c | .elimWf a b c =>
      ⟨elimSEq_sEqFree a, elimSEq_sEqFree b, elimSEq_sEqFree c⟩
  | .sEq t a b =>
      ⟨elimSEq_sEqFree t, elimSEq_sEqFree a, elimSEq_sEqFree b⟩
  | .sRefl t a =>
      ⟨⟨elimSEq_sEqFree t, elimSEq_sEqFree a, elimSEq_sEqFree a⟩,
       ⟨elimSEq_sEqFree t, elimSEq_sEqFree a⟩⟩
  | .pair a b c d | .case a b c d | .elimNat a b c d | .sup a b c d | .supf _ a b c d =>
      ⟨elimSEq_sEqFree a, elimSEq_sEqFree b, elimSEq_sEqFree c, elimSEq_sEqFree d⟩

/-- `elimSEq` preserves `NatLitFree`. -/
theorem elimSEq_natLitFree : ∀ {e : Expr}, NatLitFree e → NatLitFree (elimSEq e) := by
  intro e
  induction e with
  | natLit _ => intro h; exact False.elim h
  | var _ | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | sEmpty _ =>
      intro _; trivial
  | fst _ ih | snd _ ih | succ _ ih | squash _ ih | unsquashEmpty _ ih =>
      intro h; exact ih h
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 | app _ _ ih1 ih2 | sigma _ _ ih1 ih2
  | elimEmpty _ _ ih1 ih2 | sum _ _ ih1 ih2 | refl _ _ ih1 ih2
  | elimSEmpty _ _ ih1 ih2 | mkSquash _ _ ih1 ih2 | w _ _ ih1 ih2 | wf _ _ _ ih1 ih2 =>
      intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | inl _ _ _ ih1 ih2 ih3 | inr _ _ _ ih1 ih2 ih3 | id _ _ _ ih1 ih2 ih3
  | j _ _ _ ih1 ih2 ih3 | sEq _ _ _ ih1 ih2 ih3 | elimSquash _ _ _ ih1 ih2 ih3
  | elimW _ _ _ ih1 ih2 ih3 | elimWf _ _ _ ih1 ih2 ih3 =>
      intro ⟨h1, h2, h3⟩; exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | sRefl _ _ ih1 ih2 =>
      intro ⟨h1, h2⟩; exact ⟨⟨ih1 h1, ih2 h2, ih2 h2⟩, ⟨ih1 h1, ih2 h2⟩⟩
  | pair _ _ _ _ ih1 ih2 ih3 ih4 | case _ _ _ _ ih1 ih2 ih3 ih4
  | elimNat _ _ _ _ ih1 ih2 ih3 ih4 | sup _ _ _ _ ih1 ih2 ih3 ih4
  | supf _ _ _ _ _ ih1 ih2 ih3 ih4 =>
      intro ⟨h1, h2, h3, h4⟩; exact ⟨ih1 h1, ih2 h2, ih3 h3, ih4 h4⟩

/-- `elimSEq` commutes with de Bruijn lifting. -/
theorem elimSEq_lift (e : Expr) (by_ c : Nat) :
    elimSEq (lift e by_ c) = lift (elimSEq e) by_ c := by
  by_cases hby : by_ = 0
  · subst hby; simp [lift_zero]
  · have hne : (by_ == 0) = false := by simp [hby]
    induction e generalizing c with
    | var i =>
      unfold lift; simp only [hne, Bool.false_eq_true, ↓reduceIte, elimSEq]
      split <;> rfl
    | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
      simp [elimSEq, lift, hne]
    | fst _ ih | snd _ ih | succ _ ih | squash _ ih | unsquashEmpty _ ih =>
      simp [elimSEq, lift, hne, ih]
    | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 | app _ _ ih1 ih2 | sigma _ _ ih1 ih2
    | elimEmpty _ _ ih1 ih2 | sum _ _ ih1 ih2 | refl _ _ ih1 ih2 | sRefl _ _ ih1 ih2
    | elimSEmpty _ _ ih1 ih2 | mkSquash _ _ ih1 ih2 | w _ _ ih1 ih2 | wf _ _ _ ih1 ih2 =>
      simp [elimSEq, lift, hne, ih1, ih2]
    | inl _ _ _ ih1 ih2 ih3 | inr _ _ _ ih1 ih2 ih3 | id _ _ _ ih1 ih2 ih3
    | j _ _ _ ih1 ih2 ih3 | sEq _ _ _ ih1 ih2 ih3 | elimSquash _ _ _ ih1 ih2 ih3
    | elimW _ _ _ ih1 ih2 ih3 | elimWf _ _ _ ih1 ih2 ih3 =>
      simp [elimSEq, lift, hne, ih1, ih2, ih3]
    | pair _ _ _ _ ih1 ih2 ih3 ih4 | case _ _ _ _ ih1 ih2 ih3 ih4
    | elimNat _ _ _ _ ih1 ih2 ih3 ih4 | sup _ _ _ _ ih1 ih2 ih3 ih4
    | supf _ _ _ _ _ ih1 ih2 ih3 ih4 =>
      simp [elimSEq, lift, hne, ih1, ih2, ih3, ih4]

/-- `elimSEq` commutes with de Bruijn substitution. -/
theorem elimSEq_substAt (e val : Expr) (d : Nat) :
    elimSEq (substAt e val d) = substAt (elimSEq e) (elimSEq val) d := by
  induction e generalizing d with
  | var i =>
    simp only [substAt, elimSEq]
    split
    · exact elimSEq_lift val d 0
    · split <;> rfl
  | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
    rfl
  | fst _ ih | snd _ ih | succ _ ih | squash _ ih | unsquashEmpty _ ih =>
    simp [elimSEq, substAt, ih]
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 | app _ _ ih1 ih2 | sigma _ _ ih1 ih2
  | elimEmpty _ _ ih1 ih2 | sum _ _ ih1 ih2 | refl _ _ ih1 ih2 | sRefl _ _ ih1 ih2
  | elimSEmpty _ _ ih1 ih2 | mkSquash _ _ ih1 ih2 | w _ _ ih1 ih2 | wf _ _ _ ih1 ih2 =>
    simp [elimSEq, substAt, ih1, ih2]
  | inl _ _ _ ih1 ih2 ih3 | inr _ _ _ ih1 ih2 ih3 | id _ _ _ ih1 ih2 ih3
  | j _ _ _ ih1 ih2 ih3 | sEq _ _ _ ih1 ih2 ih3 | elimSquash _ _ _ ih1 ih2 ih3
  | elimW _ _ _ ih1 ih2 ih3 | elimWf _ _ _ ih1 ih2 ih3 =>
    simp [elimSEq, substAt, ih1, ih2, ih3]
  | pair _ _ _ _ ih1 ih2 ih3 ih4 | case _ _ _ _ ih1 ih2 ih3 ih4
  | elimNat _ _ _ _ ih1 ih2 ih3 ih4 | sup _ _ _ _ ih1 ih2 ih3 ih4
  | supf _ _ _ _ _ ih1 ih2 ih3 ih4 =>
    simp [elimSEq, substAt, ih1, ih2, ih3, ih4]

theorem elimSEq_subst (e val : Expr) :
    elimSEq (subst e val) = subst (elimSEq e) (elimSEq val) :=
  elimSEq_substAt e val 0

theorem elimSEq_subst2 (e v1 v2 : Expr) :
    elimSEq (subst2 e v1 v2) = subst2 (elimSEq e) (elimSEq v1) (elimSEq v2) := by
  simp only [subst2, subst, elimSEq_substAt]

theorem elimSEq_subst3 (e v1 v2 v3 : Expr) :
    elimSEq (subst3 e v1 v2 v3) = subst3 (elimSEq e) (elimSEq v1) (elimSEq v2) (elimSEq v3) := by
  simp only [subst3, subst, elimSEq_substAt]

theorem elimSEq_mkVec (l : Level) (elem len : Expr) :
    elimSEq (mkVec l elem len) = mkVec l (elimSEq elem) (elimSEq len) := by
  simp [mkVec, elimSEq, elimSEq_lift]

theorem elimSEq_mkFin (len : Expr) :
    elimSEq (mkFin len) = mkFin (elimSEq len) := by
  simp [mkFin, elimSEq]

theorem elimSEq_mkNth (l : Level) (elem len cs idx : Expr) :
    elimSEq (mkNth l elem len cs idx) =
      mkNth l (elimSEq elem) (elimSEq len) (elimSEq cs) (elimSEq idx) := by
  simp [mkNth, elimSEq, elimSEq_mkVec, elimSEq_mkFin, elimSEq_lift]

theorem elimSEqEnv_get (env : Env) (id : UInt32) :
    (elimSEqEnv env).get id = (env.get id).map elimSEqDecl := by
  simp only [elimSEqEnv, Env.get]
  by_cases h : id.toNat < env.slots.size
  · simp [h, Array.getElem_map]
  · simp [h]

theorem elimSEqEnv_body (env : Env) (id : UInt32) :
    (elimSEqEnv env).body id = (env.body id).map elimSEq := by
  simp only [Env.body, elimSEqEnv_get]
  cases env.get id with
  | none => rfl
  | some d => rfl

theorem elimSEqCtx_push (ctx : Ctx) (ty : Expr) :
    elimSEqCtx (ctx.push ty) = (elimSEqCtx ctx).push (elimSEq ty) := by
  simp [elimSEqCtx, Array.map_push]

theorem elimSEqCtx_lookup (ctx : Ctx) (i : Nat) :
    (elimSEqCtx ctx).lookup i = (ctx.lookup i).map elimSEq := by
  simp only [elimSEqCtx, Ctx.lookup, Array.size_map]
  split
  · simp only [Array.getElem_map, Option.map_some, elimSEq_lift]
  · rfl

/-- `elimSEq` preserves single-step reduction `Step`. -/
theorem elimSEq_step {env : Env} {a b : Expr} (h : Step env a b) :
    Step (elimSEqEnv env) (elimSEq a) (elimSEq b) := by
  induction h with
  | delta hb =>
    apply Step.delta
    rw [elimSEqEnv_body, hb]; rfl
  | betaApp =>
    rw [elimSEq_subst]; exact .betaApp
  | betaFst => exact .betaFst
  | betaSnd => exact .betaSnd
  | iotaNatZero => exact .iotaNatZero
  | iotaNatLitZero => exact .iotaNatLitZero
  | @iotaNatLitSucc m b st n hn =>
    have h1 := Step.iotaNatLitSucc (env := elimSEqEnv env)
      (m := elimSEq m) (b := elimSEq b) (st := elimSEq st) hn
    by_cases h1eq : (n == 1) = true
    · simpa [h1eq, elimSEq, elimSEq_subst2] using h1
    · simpa [h1eq, elimSEq, elimSEq_subst2] using h1
  | iotaNatSucc =>
    rw [elimSEq_subst2]; exact .iotaNatSucc
  | iotaCaseInl =>
    rw [elimSEq_subst]; exact .iotaCaseInl
  | iotaCaseInr =>
    rw [elimSEq_subst]; exact .iotaCaseInr
  | iotaJ => exact .iotaJ
  | iotaSquash =>
    rw [elimSEq_subst]; exact .iotaSquash
  | iotaUnsquashEmpty => exact .iotaUnsquashEmpty
  | iotaW =>
    simpa [elimSEq, elimSEq_subst, elimSEq_subst3, elimSEq_lift] using
      (Step.iotaW (env := elimSEqEnv env))
  | iotaWf =>
    simpa [elimSEq, elimSEq_subst, elimSEq_subst3, elimSEq_lift, elimSEq_mkFin, elimSEq_mkNth] using
      (Step.iotaWf (env := elimSEqEnv env))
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

/-- `elimSEq` preserves multi-step reduction `Reduces`. -/
theorem elimSEq_reduces {env : Env} {a b : Expr} (h : Reduces env a b) :
    Reduces (elimSEqEnv env) (elimSEq a) (elimSEq b) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (elimSEq_step hs) ih

mutual

/-- Unconditional context well-formedness preservation under `SEq`/`SRefl` elimination. -/
theorem elimSEq_ctxWF {env : Env} {ctx : Ctx}
    (h : CtxWF env ctx) :
    CtxWF (elimSEqEnv env) (elimSEqCtx ctx) :=
  match h with
  | .nil => by simp only [elimSEqCtx, Array.map_empty]; exact .nil
  | .cons hwf ha => by
    rw [elimSEqCtx_push]
    exact .cons (elimSEq_ctxWF hwf) (elimSEq_hasType ha)

/-- Unconditional typing preservation under `SEq`/`SRefl` elimination
    (zero `SoundnessMeta` assumptions). -/
theorem elimSEq_hasType {env : Env} {ctx : Ctx} {e ty : Expr}
    (h : HasType env ctx e ty) :
    HasType (elimSEqEnv env) (elimSEqCtx ctx) (elimSEq e) (elimSEq ty) :=
  match h with
  | .var hwf hLk => by
    apply HasType.var (elimSEq_ctxWF hwf)
    rw [elimSEqCtx_lookup, hLk]; rfl
  | @HasType.const _ _ id d hwf hGet => by
    have hGet' : (elimSEqEnv env).get id = some (elimSEqDecl d) := by
      rw [elimSEqEnv_get, hGet]; rfl
    exact .const (elimSEq_ctxWF hwf) hGet'
  | .sort hwf hl => .sort (elimSEq_ctxWF hwf) hl
  | .pi h1 h2 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    rw [elimSEqCtx_push] at ih2
    exact .pi ih1 ih2
  | .lam h1 h2 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    rw [elimSEqCtx_push] at ih2
    exact .lam ih1 ih2
  | .app h1 h2 => by
    rw [elimSEq_subst]
    exact .app (elimSEq_hasType h1) (elimSEq_hasType h2)
  | .sigma h1 h2 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    rw [elimSEqCtx_push] at ih2
    exact .sigma ih1 ih2
  | .pair h1 h2 h3 h4 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    have ih3 := elimSEq_hasType h3
    have ih4 := elimSEq_hasType h4
    rw [elimSEqCtx_push] at ih2; rw [elimSEq_subst] at ih4
    exact .pair ih1 ih2 ih3 ih4
  | .fst h1 => .fst (elimSEq_hasType h1)
  | .snd h1 => by
    rw [elimSEq_subst]
    exact .snd (elimSEq_hasType h1)
  | .unit hwf => .unit (elimSEq_ctxWF hwf)
  | .triv hwf => .triv (elimSEq_ctxWF hwf)
  | .empty hwf => .empty (elimSEq_ctxWF hwf)
  | .elimEmpty h1 h2 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    rw [elimSEqCtx_push] at ih2; rw [elimSEq_subst]
    exact .elimEmpty ih1 ih2
  | .sum h1 h2 => .sum (elimSEq_hasType h1) (elimSEq_hasType h2)
  | .inl h1 h2 h3 => .inl (elimSEq_hasType h1) (elimSEq_hasType h2) (elimSEq_hasType h3)
  | .inr h1 h2 h3 => .inr (elimSEq_hasType h1) (elimSEq_hasType h2) (elimSEq_hasType h3)
  | .case h1 h2 h3 h4 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    have ih3 := elimSEq_hasType h3
    have ih4 := elimSEq_hasType h4
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst, elimSEq_lift] at ih2 ih3 ih4 ⊢
    exact .case ih1 ih2 ih3 ih4
  | .nat hwf => .nat (elimSEq_ctxWF hwf)
  | .zero hwf => .zero (elimSEq_ctxWF hwf)
  | .natLit hwf => .natLit (elimSEq_ctxWF hwf)
  | .succ h1 => .succ (elimSEq_hasType h1)
  | .elimNat h1 h2 h3 h4 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    have ih3 := elimSEq_hasType h3
    have ih4 := elimSEq_hasType h4
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst, elimSEq_lift] at ih1 ih2 ih3 ⊢
    exact .elimNat ih1 ih2 ih3 ih4
  | .id h1 h2 h3 => .id (elimSEq_hasType h1) (elimSEq_hasType h2) (elimSEq_hasType h3)
  | .refl h1 h2 => .refl (elimSEq_hasType h1) (elimSEq_hasType h2)
  | .j h1 h2 h3 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    have ih3 := elimSEq_hasType h3
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst2, elimSEq_lift] at ih2 ih3 ⊢
    exact .j ih1 ih2 ih3
  | .sEq h1 h2 h3 =>
    .squash (.id (elimSEq_hasType h1) (elimSEq_hasType h2) (elimSEq_hasType h3))
  | .sRefl h1 h2 =>
    let ih1 := elimSEq_hasType h1
    let ih2 := elimSEq_hasType h2
    .mkSquash (.id ih1 ih2 ih2) (.refl ih1 ih2)
  | .sEmpty hwf => .sEmpty (elimSEq_ctxWF hwf)
  | .elimSEmpty h1 h2 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    rw [elimSEqCtx_push] at ih2; rw [elimSEq_subst]
    exact .elimSEmpty ih1 ih2
  | .squash h1 => .squash (elimSEq_hasType h1)
  | .mkSquash h1 h2 => .mkSquash (elimSEq_hasType h1) (elimSEq_hasType h2)
  | .elimSquash h1 h2 h3 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    have ih3 := elimSEq_hasType h3
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst, elimSEq_lift] at ih2 ih3 ⊢
    exact .elimSquash ih1 ih2 ih3
  | .unsquashEmpty h1 => .unsquashEmpty (elimSEq_hasType h1)
  | .w h1 h2 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    rw [elimSEqCtx_push] at ih2; exact .w ih1 ih2
  | .sup h1 h2 h3 h4 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    have ih3 := elimSEq_hasType h3
    have ih4 := elimSEq_hasType h4
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst, elimSEq_lift] at ih2 ih4 ⊢
    exact .sup ih1 ih2 ih3 ih4
  | .elimW h1 h2 h3 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    have ih3 := elimSEq_hasType h3
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst, elimSEq_lift] at ih2 ih3 ⊢
    exact .elimW ih1 ih2 ih3
  | .wf hl h1 h2 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    rw [elimSEqCtx_push] at ih2; exact .wf hl ih1 ih2
  | .supf hl h1 h2 h3 h4 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    have ih3 := elimSEq_hasType h3
    have ih4 := elimSEq_hasType h4
    simp only [elimSEqCtx_push, elimSEq, elimSEq_mkVec, elimSEq_subst] at ih2 ih4 ⊢
    exact .supf hl ih1 ih2 ih3 ih4
  | .elimWf h1 h2 h3 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    have ih3 := elimSEq_hasType h3
    simp only [elimSEqCtx_push, elimSEq, elimSEq_mkVec, elimSEq_mkFin, elimSEq_mkNth,
      elimSEq_subst, elimSEq_lift] at ih2 ih3 ⊢
    exact .elimWf ih1 ih2 ih3
  | .conv h1 h2 => .conv (elimSEq_hasType h1) (elimSEq_defEqTy h2)

/-- Unconditional type-conversion preservation under `SEq`/`SRefl` elimination. -/
theorem elimSEq_defEqTy {env : Env} {ctx : Ctx} {a b : Expr}
    (h : DefEqTy env ctx a b) :
    DefEqTy (elimSEqEnv env) (elimSEqCtx ctx) (elimSEq a) (elimSEq b) :=
  match h with
  | .ofSort h1 => .ofSort (elimSEq_defEq h1)
  | .topSort hwf => .topSort (elimSEq_ctxWF hwf)
  | .topPi h1 h2 h3 => by
    have ih1 := elimSEq_defEq h1
    have ih2 := elimSEq_defEqTy h2
    have ih3 := elimSEq_defEqTy h3
    rw [elimSEqCtx_push] at ih2 ih3
    exact .topPi ih1 ih2 ih3
  | .symm h1 => .symm (elimSEq_defEqTy h1)
  | .trans h1 h2 => .trans (elimSEq_defEqTy h1) (elimSEq_defEqTy h2)

/-- Unconditional definitional-equality preservation under `SEq`/`SRefl` elimination
    (mapping `sEqIrr` directly to `squashIrr`). -/
theorem elimSEq_defEq {env : Env} {ctx : Ctx} {ty a b : Expr}
    (h : DefEq env ctx ty a b) :
    DefEq (elimSEqEnv env) (elimSEqCtx ctx) (elimSEq ty) (elimSEq a) (elimSEq b) :=
  match h with
  | .refl h1 => .refl (elimSEq_hasType h1)
  | .symm h1 => .symm (elimSEq_defEq h1)
  | .trans h1 h2 => .trans (elimSEq_defEq h1) (elimSEq_defEq h2)
  | .conv h1 h2 => .conv (elimSEq_defEq h1) (elimSEq_defEqTy h2)
  | @DefEq.delta _ _ id d body hwf hGet hBody hWT => by
    have hGet' : (elimSEqEnv env).get id = some (elimSEqDecl d) := by
      rw [elimSEqEnv_get, hGet]; rfl
    have hBody' : (elimSEqDecl d).body = some (elimSEq body) := by
      simp [elimSEqDecl, hBody]
    have hWT' := elimSEq_hasType hWT
    simp only [elimSEqCtx, Array.map_empty] at hWT'
    exact .delta (elimSEq_ctxWF hwf) hGet' hBody' hWT'
  | .betaApp h1 h2 h3 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    have ih3 := elimSEq_hasType h3
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst] at ih2 ⊢
    exact .betaApp ih1 ih2 ih3
  | .betaFst h1 h2 h3 h4 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    have ih3 := elimSEq_hasType h3
    have ih4 := elimSEq_hasType h4
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst] at ih2 ih4 ⊢
    exact .betaFst ih1 ih2 ih3 ih4
  | .betaSnd h1 h2 h3 h4 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    have ih3 := elimSEq_hasType h3
    have ih4 := elimSEq_hasType h4
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst] at ih2 ih4 ⊢
    exact .betaSnd ih1 ih2 ih3 ih4
  | .natLitZero hwf => .natLitZero (elimSEq_ctxWF hwf)
  | @DefEq.natLitSucc _ _ n hn hwf => by
    have h1 := DefEq.natLitSucc (env := elimSEqEnv env) (ctx := elimSEqCtx ctx) hn (elimSEq_ctxWF hwf)
    by_cases h1eq : (n == 1) = true
    · simpa [h1eq, elimSEq] using h1
    · simpa [h1eq, elimSEq] using h1
  | .iotaNatZero h1 h2 h3 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    have ih3 := elimSEq_hasType h3
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst, elimSEq_lift] at ih1 ih2 ih3 ⊢
    exact .iotaNatZero ih1 ih2 ih3
  | .iotaNatLitZero h1 h2 h3 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    have ih3 := elimSEq_hasType h3
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst, elimSEq_lift] at ih1 ih2 ih3 ⊢
    exact .iotaNatLitZero ih1 ih2 ih3
  | @DefEq.iotaNatLitSucc _ _ m b st lm n hn h1 h2 h3 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    have ih3 := elimSEq_hasType h3
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst, elimSEq_lift] at ih1 ih2 ih3
    have hRes := DefEq.iotaNatLitSucc hn ih1 ih2 ih3
    by_cases h1eq : (n == 1) = true
    · simpa [h1eq, elimSEq, elimSEq_subst, elimSEq_subst2] using hRes
    · simpa [h1eq, elimSEq, elimSEq_subst, elimSEq_subst2] using hRes
  | .iotaNatSucc h1 h2 h3 h4 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    have ih3 := elimSEq_hasType h3
    have ih4 := elimSEq_hasType h4
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst, elimSEq_subst2, elimSEq_lift] at ih1 ih2 ih3 ⊢
    exact .iotaNatSucc ih1 ih2 ih3 ih4
  | .iotaCaseInl h1 h2 h3 h4 h5 h6 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    have ih3 := elimSEq_hasType h3
    have ih4 := elimSEq_hasType h4
    have ih5 := elimSEq_hasType h5
    have ih6 := elimSEq_hasType h6
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst, elimSEq_lift] at ih4 ih5 ih6 ⊢
    exact .iotaCaseInl ih1 ih2 ih3 ih4 ih5 ih6
  | .iotaCaseInr h1 h2 h3 h4 h5 h6 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    have ih3 := elimSEq_hasType h3
    have ih4 := elimSEq_hasType h4
    have ih5 := elimSEq_hasType h5
    have ih6 := elimSEq_hasType h6
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst, elimSEq_lift] at ih4 ih5 ih6 ⊢
    exact .iotaCaseInr ih1 ih2 ih3 ih4 ih5 ih6
  | .iotaJ h1 h2 h3 h4 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    have ih3 := elimSEq_hasType h3
    have ih4 := elimSEq_hasType h4
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst2, elimSEq_lift] at ih3 ih4 ⊢
    exact .iotaJ ih1 ih2 ih3 ih4
  | .iotaUnsquashEmpty h1 => .iotaUnsquashEmpty (elimSEq_hasType h1)
  | .iotaW h1 h2 h3 h4 h5 h6 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    have ih3 := elimSEq_hasType h3
    have ih4 := elimSEq_hasType h4
    have ih5 := elimSEq_hasType h5
    have ih6 := elimSEq_hasType h6
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst, elimSEq_subst3, elimSEq_lift] at ih2 ih4 ih5 ih6 ⊢
    exact .iotaW ih1 ih2 ih3 ih4 ih5 ih6
  | .iotaWf hl h1 h2 h3 h4 h5 h6 => by
    have ih1 := elimSEq_hasType h1
    have ih2 := elimSEq_hasType h2
    have ih3 := elimSEq_hasType h3
    have ih4 := elimSEq_hasType h4
    have ih5 := elimSEq_hasType h5
    have ih6 := elimSEq_hasType h6
    simp only [elimSEqCtx_push, elimSEq, elimSEq_mkVec, elimSEq_mkFin, elimSEq_mkNth,
      elimSEq_subst, elimSEq_subst3, elimSEq_lift] at ih2 ih4 ih5 ih6 ⊢
    exact .iotaWf hl ih1 ih2 ih3 ih4 ih5 ih6
  | .unitEta h1 h2 => .unitEta (elimSEq_hasType h1) (elimSEq_hasType h2)
  | .sEqIrr h1 h2 => .squashIrr (elimSEq_hasType h1) (elimSEq_hasType h2)
  | .sEmptyIrr h1 h2 => .sEmptyIrr (elimSEq_hasType h1) (elimSEq_hasType h2)
  | .squashIrr h1 h2 => .squashIrr (elimSEq_hasType h1) (elimSEq_hasType h2)
  | .piEta h1 h2 h3 h4 => by
    have ih4 := elimSEq_defEq h4
    simp only [elimSEqCtx_push, elimSEq, elimSEq_lift] at ih4
    exact .piEta (elimSEq_hasType h1) (elimSEq_hasType h2) (elimSEq_hasType h3) ih4
  | .sigmaEta h1 h2 h3 h4 h5 h6 => by
    have ih2 := elimSEq_hasType h2
    have ih6 := elimSEq_defEq h6
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst] at ih2 ih6
    exact .sigmaEta (elimSEq_hasType h1) ih2 (elimSEq_hasType h3) (elimSEq_hasType h4)
      (elimSEq_defEq h5) ih6
  | .congPi h1 h2 h3 => by
    have ih2 := elimSEq_defEq h2; have ih3 := elimSEq_hasType h3
    rw [elimSEqCtx_push] at ih2 ih3
    exact .congPi (elimSEq_defEq h1) ih2 ih3
  | .congSigma h1 h2 h3 => by
    have ih2 := elimSEq_defEq h2; have ih3 := elimSEq_hasType h3
    rw [elimSEqCtx_push] at ih2 ih3
    exact .congSigma (elimSEq_defEq h1) ih2 ih3
  | .congW h1 h2 h3 => by
    have ih2 := elimSEq_defEq h2; have ih3 := elimSEq_hasType h3
    rw [elimSEqCtx_push] at ih2 ih3
    exact .congW (elimSEq_defEq h1) ih2 ih3
  | .congSum h1 h2 => .congSum (elimSEq_defEq h1) (elimSEq_defEq h2)
  | .congId h1 h2 h3 => .congId (elimSEq_defEq h1) (elimSEq_defEq h2) (elimSEq_defEq h3)
  | .congSEq h1 h2 h3 => .congSquash (.congId (elimSEq_defEq h1) (elimSEq_defEq h2) (elimSEq_defEq h3))
  | .congSquash h1 => .congSquash (elimSEq_defEq h1)
  | .congWf hl h1 h2 h3 => by
    have ih2 := elimSEq_defEq h2; have ih3 := elimSEq_hasType h3
    rw [elimSEqCtx_push] at ih2 ih3
    exact .congWf hl (elimSEq_defEq h1) ih2 ih3
  | .congApp h1 h2 h3 => by
    have ih3 := elimSEq_defEqTy h3
    simp only [elimSEq_subst] at ih3 ⊢
    exact .congApp (elimSEq_defEq h1) (elimSEq_defEq h2) ih3
  | .congFst h1 => .congFst (elimSEq_defEq h1)
  | .congSnd h1 h2 => by
    have ih2 := elimSEq_defEqTy h2
    simp only [elimSEq, elimSEq_subst] at ih2 ⊢
    exact .congSnd (elimSEq_defEq h1) ih2
  | .congSucc h1 => .congSucc (elimSEq_defEq h1)
  | .congInl h1 h2 h3 => .congInl (elimSEq_defEq h1) (elimSEq_hasType h2) (elimSEq_hasType h3)
  | .congInr h1 h2 h3 => .congInr (elimSEq_defEq h1) (elimSEq_hasType h2) (elimSEq_hasType h3)
  | .congRefl h1 h2 h3 => .congRefl (elimSEq_defEq h1) (elimSEq_hasType h2) (elimSEq_hasType h3)
  | .congSup h1 h2 h3 h4 => by
    have ih2 := elimSEq_defEq h2
    simp only [elimSEq, elimSEq_subst, elimSEq_lift] at ih2
    exact .congSup (elimSEq_defEq h1) ih2 (elimSEq_hasType h3) (elimSEq_hasType h4)
  | .congSupf h1 h2 h3 h4 => by
    have ih2 := elimSEq_defEq h2
    simp only [elimSEq, elimSEq_mkVec, elimSEq_subst] at ih2
    exact .congSupf (elimSEq_defEq h1) ih2 (elimSEq_hasType h3) (elimSEq_hasType h4)
  | .congElimEmpty h1 h2 h3 => by
    have ih2 := elimSEq_defEq h2; have ih3 := elimSEq_defEqTy h3
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst] at ih2 ih3 ⊢
    exact .congElimEmpty (elimSEq_defEq h1) ih2 ih3
  | .congElimSEmpty h1 h2 h3 h4 => by
    have ih3 := elimSEq_defEq h3; have ih4 := elimSEq_defEqTy h4
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst] at ih3 ih4 ⊢
    exact .congElimSEmpty (elimSEq_hasType h1) (elimSEq_hasType h2) ih3 ih4
  | .congUnsquashEmpty h1 h2 =>
    .congUnsquashEmpty (elimSEq_hasType h1) (elimSEq_hasType h2)
  | .congCase h1 h2 h3 h4 h5 h6 h7 => by
    have ih4 := elimSEq_defEq h4; have ih5 := elimSEq_defEq h5
    have ih6 := elimSEq_defEq h6; have ih7 := elimSEq_hasType h7
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst, elimSEq_lift] at ih4 ih5 ih6 ih7 ⊢
    exact .congCase (elimSEq_hasType h1) (elimSEq_hasType h2) (elimSEq_defEq h3) ih4 ih5 ih6 ih7
  | .congElimNat h1 h2 h3 h4 h5 => by
    have ih2 := elimSEq_defEq h2; have ih3 := elimSEq_defEq h3
    have ih4 := elimSEq_defEq h4; have ih5 := elimSEq_hasType h5
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst, elimSEq_lift] at ih2 ih3 ih4 ih5 ⊢
    exact .congElimNat (elimSEq_defEq h1) ih2 ih3 ih4 ih5
  | .congJ h1 h2 h3 h4 h5 h6 => by
    have ih4 := elimSEq_defEq h4; have ih5 := elimSEq_defEq h5; have ih6 := elimSEq_hasType h6
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst2, elimSEq_lift] at ih4 ih5 ih6 ⊢
    exact .congJ (elimSEq_hasType h1) (elimSEq_hasType h2) (elimSEq_defEq h3) ih4 ih5 ih6
  | .congElimW h1 h2 h3 h4 h5 h6 => by
    have ih2 := elimSEq_hasType h2; have ih4 := elimSEq_defEq h4
    have ih5 := elimSEq_defEq h5; have ih6 := elimSEq_hasType h6
    simp only [elimSEqCtx_push, elimSEq, elimSEq_subst, elimSEq_lift] at ih2 ih4 ih5 ih6 ⊢
    exact .congElimW (elimSEq_hasType h1) ih2 (elimSEq_defEq h3) ih4 ih5 ih6
  | .congElimWf hl h1 h2 h3 h4 h5 h6 => by
    have ih2 := elimSEq_hasType h2; have ih4 := elimSEq_defEq h4
    have ih5 := elimSEq_defEq h5; have ih6 := elimSEq_hasType h6
    simp only [elimSEqCtx_push, elimSEq, elimSEq_mkVec, elimSEq_mkFin, elimSEq_mkNth,
      elimSEq_subst, elimSEq_lift] at ih2 ih4 ih5 ih6 ⊢
    exact .congElimWf hl (elimSEq_hasType h1) ih2 (elimSEq_defEq h3) ih4 ih5 ih6

end

/-- Corollary: `SEq` / `SRefl` / `sEqIrr` add zero logical strength
    (any proof of `Empty^l` in `K0` translates to an `SEq`-free proof of `Empty^l`). -/
theorem sEq_empty_conservative {env : Env} {e : Expr} {l : Level}
    (h : HasType env #[] e (.empty l)) :
    HasType (elimSEqEnv env) #[] (elimSEq e) (.empty l) ∧ SEqFree (elimSEq e) := by
  have h1 := elimSEq_hasType h
  simp only [elimSEqCtx, Array.map_empty, elimSEq] at h1
  exact ⟨h1, elimSEq_sEqFree e⟩

-- ============================================================================
-- Combined `NatLit` + `SEq` conservativity (`pureExpr := elimSEq ∘ desugar`)
-- ============================================================================

/-- Combined translation eliminating both `NatLit` and `SEq`/`SRefl`. -/
def pureExpr (e : Expr) : Expr := elimSEq (desugar e)

def pureEnv (env : Env) : Env := elimSEqEnv (desugarEnv env)

def pureCtx (ctx : Ctx) : Ctx := elimSEqCtx (desugarCtx ctx)

theorem pureExpr_free (e : Expr) : NatLitFree (pureExpr e) ∧ SEqFree (pureExpr e) :=
  ⟨elimSEq_natLitFree (desugar_natLitFree e), elimSEq_sEqFree (desugar e)⟩

theorem pure_hasType {env : Env} {ctx : Ctx} {e ty : Expr}
    (h : HasType env ctx e ty) :
    HasType (pureEnv env) (pureCtx ctx) (pureExpr e) (pureExpr ty) :=
  elimSEq_hasType (desugar_hasType h)

/-- Combined conservativity: `NatLit` and `SEq`/`SRefl`/`sEqIrr` jointly add zero
    logical strength to `K0`. -/
theorem natLit_sEq_conservative {env : Env} {e : Expr} {l : Level}
    (h : HasType env #[] e (.empty l)) :
    HasType (pureEnv env) #[] (pureExpr e) (.empty l) ∧
    NatLitFree (pureExpr e) ∧ SEqFree (pureExpr e) := by
  have h1 := pure_hasType h
  simp only [pureCtx, elimSEqCtx, desugarCtx, Array.map_empty, pureExpr, elimSEq, desugar] at h1
  exact ⟨h1, (pureExpr_free e).1, (pureExpr_free e).2⟩

/-- End-to-end soundness + dual conservativity: any declaration accepted by executable
    `K0` (`checkDecl`) translates to a `NatLit`-free and `SEq`-free declaration
    well-typed in declarative `HasType`. -/
theorem checkDecl_pure_sound {env : Env} (M : SoundnessMeta env) {d : Decl} {fuel : Nat}
    (h : checkDecl env d fuel = .ok ()) :
    (∃ l, HasType (pureEnv env) #[] (pureExpr d.ty) (.sort l)) ∧
    (∀ b, d.body = some b → HasType (pureEnv env) #[] (pureExpr b) (pureExpr d.ty)) ∧
    NatLitFree (pureExpr d.ty) ∧ SEqFree (pureExpr d.ty) ∧
    (∀ b, d.body = some b → NatLitFree (pureExpr b) ∧ SEqFree (pureExpr b)) := by
  obtain ⟨⟨l, hty⟩, hbody⟩ := checkDecl_sound M h
  refine ⟨⟨l, ?_⟩, fun b hb => ?_, (pureExpr_free d.ty).1, (pureExpr_free d.ty).2,
    fun b _ => pureExpr_free b⟩
  · have := pure_hasType hty
    simpa [pureCtx, elimSEqCtx, desugarCtx, pureExpr, elimSEq, desugar] using this
  · have := pure_hasType (hbody b hb)
    simpa [pureCtx, elimSEqCtx, desugarCtx] using this

end CoreKernel.Spec
