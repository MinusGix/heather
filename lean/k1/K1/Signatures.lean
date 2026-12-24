import K1.Corec

/-! Valid signatures: each entry is checked against the earlier ones. A signature can have
definitions, axioms with a value in the model, inductive blocks, structures with η
and coinductive records. In all of them no
closed term has an empty type. -/

namespace K1.Model
open ZFSet Nominal Classical
noncomputable section

variable {ν : Nat → Nat} {D : Signature} {γ : Globals} {G : Ctx} {x y A : Expr}

/-- Add slot n. The validity derivation supplies the fresh index. -/
def declare (d : Signature) (n arity : Nat) (ty : List Level → Expr)
    (body : List Level → Option Expr) : Signature where
  universes := d.universes
  arity i := if i = n then some arity else d.arity i
  typeAt i := if i = n then ty else d.typeAt i
  bodyAt i := if i = n then body else d.bodyAt i
  target i := if i = n then none else d.target i
  rule := d.rule
  struct i := if i = n then fun _ _ => none else d.struct i
  usable := d.usable
  top := d.top

def bindGlobal (g : Globals) (n : Nat) (value : List Level → V) : Globals :=
  fun i => if i = n then value else g i

def ClosedAt (d : Signature) (n : Nat) (e : Expr) :=
  Nominal.Raw ⟨n, d.universes⟩ 0 [] e

/-- Only a definition exports its checked term as a reduction rule. -/
inductive Entry (v : Nat → Nat) (d : Signature) (g : Globals) (n : Nat) (ty : Expr) :
    Option Expr → V → Prop where
  | axiomVal : a ∈' eval v g baseEnv ty → Entry v d g n ty none a
  | definition : ClosedAt d n e → HasType v d [] e ty →
      Entry v d g n ty (some e) (eval v g baseEnv e)
  | opaqueProof : ClosedAt d n e → HasType v d [] e ty →
      Entry v d g n ty none (eval v g baseEnv e)

def schematicSig (k : Nat) : Signature :=
  { universes := k, arity := fun _ => none, typeAt := fun _ _ => .Nat, bodyAt := fun _ _ => none }

def instantiate (e : Expr) (ls : List Level) : Expr :=
  e.substLevel (fun i => ls[i]?.getD .zero)

/-- A global-free declaration, checked at all numeric valuations with `P`. A type such as
`Sort u` only has a type here for `u ≤ 2`. -/
structure Scheme (k : Nat) (P : (Nat → Nat) → Prop) (ty e : Expr) : Prop where
  typeClosed : ClosedAt (schematicSig k) 0 ty
  bodyClosed : ClosedAt (schematicSig k) 0 e
  formation : ∀ w, P w → ∃ u, HasType w (schematicSig k) [] ty (.Sort u)
  typing : ∀ w, P w → HasType w (schematicSig k) [] e ty

/-- Formation, membership and δ agreement survive instantiation, even
when lookup takes place in a different global and local environment. -/
theorem poly_def_valid {k : Nat} {P : (Nat → Nat) → Prop} {ty e : Expr} (scheme : Scheme k P ty e)
    (v : Nat → Nat) (g δ : Globals) (ρ : Env) (ls : List Level)
    (hP : P fun j => (ls[j]?.getD .zero).eval v) :
    (∃ l, l ≤ 3 ∧ eval v δ ρ (instantiate ty ls) ∈' ULevel l) ∧
    eval v g baseEnv (instantiate e ls) ∈' eval v δ ρ (instantiate ty ls) ∧
    eval v g baseEnv (instantiate e ls) = eval v δ ρ (instantiate e ls) := by
  let σ := fun j : Nat => ls[j]?.getD Level.zero
  let w := fun j => (σ j).eval v
  let globals : Globals := fun i us => g i (us.map (·.subst σ))
  have stable {a} (raw : ClosedAt (schematicSig k) 0 a) (γ : Globals) (η : Env) :
      eval v γ η (instantiate a ls) = eval w globals baseEnv a := by
    rw [instantiate, eval_substLevel]
    exact eval_raw raw (by simp) (by simp)
  have ok : EnvValid w (schematicSig k) globals := by
    exact ⟨Nat.le_refl 2, fun inst => (by cases inst.1), nofun, fun _ _ => nofun⟩
  have mem := (fundamental ok (.nil (scheme.typing w hP)) baseEnv trivial).1.1
  obtain ⟨u, ht⟩ := scheme.formation w hP
  rw [stable scheme.typeClosed, stable scheme.bodyClosed, stable scheme.bodyClosed]
  exact ⟨⟨rank w u, bound w u, (fundamental ok (.nil ht) baseEnv trivial).1.1⟩, mem, rfl⟩

/-- Extend either by checking each instance that is used or by a uniform closed scheme.
`usable` says in advance which instances that is, for all globals. -/
inductive SigValid (v : Nat → Nat) : Nat → Signature → Globals → Prop where
  | empty (levels : Nat) (usable : Nat → List Level → Prop) {top : Nat} (le : top ≤ 2) :
      SigValid v 0 { universes := levels, arity := fun _ => none, typeAt := fun _ _ => .Nat,
                     bodyAt := fun _ _ => none, usable, top }
        (fun _ _ => emptySet)
  | add {n k : Nat} {d : Signature} {g : Globals} {ty : List Level → Expr}
      {body : List Level → Option Expr} {value : List Level → V} :
      SigValid v n d g →
      (∀ ls : List Level, ls.length = k → (∀ l ∈ ls, Valid d l) → d.usable n ls →
        ClosedAt d n (ty ls) ∧ (∃ u, HasType v d [] (ty ls) (.Sort u)) ∧
        Entry v d g n (ty ls) (body ls) (value ls)) →
      SigValid v (n+1) (declare d n k ty body) (bindGlobal g n value)
  | of_schematic {n k : Nat} {P : (Nat → Nat) → Prop} {d : Signature} {g : Globals} {ty e : Expr} :
      SigValid v n d g → Scheme k P ty e →
      (∀ ls, d.usable n ls → P fun j => (ls[j]?.getD .zero).eval v) →
      SigValid v (n+1) (declare d n k (instantiate ty) (fun ls => some (instantiate e ls)))
        (bindGlobal g n (fun ls => eval v g baseEnv (instantiate e ls)))
  /-- A block that passes the checks of `ind`. -/
  | ind {n k : Nat} {d : Signature} {g : Globals} {b : IndBlock} :
      SigValid v n d g → IndChecked v d n k (b.added n k).count b →
      SigValid v (n + (b.added n k).count) (d.extend n (b.added n k)) (indGlobals v g n k b)
  /-- The same for a structure with η. -/
  | struct {n k : Nat} {d : Signature} {g : Globals} {b : IndBlock} {m : IndDecl} {c : CtorDecl} :
      SigValid v n d g → IndChecked v d n k (b.structAdded n k).count b → Shape b m c →
      SigValid v (n + (b.structAdded n k).count) (d.extend n (b.structAdded n k))
        (structGlobals v g n k b)
  /-- A coinductive record that passes the checks of `coind`. -/
  | coind {n k : Nat} {d : Signature} {g : Globals} {b : CoIndDecl} :
      SigValid v n d g → CoIndChecked v d n k b →
      SigValid v (n + (b.added n k).count) (d.extend n (b.added n k)) (coGlobals v g n k b)

variable {n : Nat}

private theorem declare_rule {k ty body} {P : Nat → List Level → List Expr → Expr → Expr → Prop}
    (h : ∀ {i ls args a b}, InstanceOf D i ls → D.target i = some args.length →
      D.rule i ls args a = some b → P i ls args a b) {i ls args a b}
    (hi : InstanceOf (declare D n k ty body) i ls)
    (t : (declare D n k ty body).target i = some args.length)
    (r : D.rule i ls args a = some b) : P i ls args a b := by
  by_cases e : i = n
  · simp [declare, e] at t
  · simp only [declare, if_neg e] at t
    exact h ⟨by simpa [declare, e] using hi.1, hi.2⟩ t r

private theorem declare_struct {k ty body} {P : Nat → List Level → List Expr → List Expr → Prop}
    (h : ∀ {i ls ps fs}, InstanceOf D i ls → D.usable i ls → D.struct i ls ps = some fs → P i ls ps fs)
    {i ls ps fs} (hi : InstanceOf (declare D n k ty body) i ls) (use : D.usable i ls)
    (s : (declare D n k ty body).struct i ls ps = some fs) : P i ls ps fs := by
  by_cases e : i = n
  · simp [declare, e] at s
  · simp only [declare, if_neg e] at s
    exact h ⟨by simpa [declare, e] using hi.1, hi.2⟩ use s

-- `Extends` quantifies over future extensions, so old entries need no rechecking.
private theorem valid_extension (h : SigValid ν n D γ) : Extends ν D γ n := by
  induction h with
  | empty _ _ le =>
    intro δ _ _ _
    exact ⟨le, fun hi => (by cases hi.1), nofun, fun _ _ => nofun⟩
  | ind _ check ih => exact ind_valid ih check
  | struct _ check shape ih => exact struct_valid ih check shape
  | coind _ check ih => exact co_valid ih check
  | @of_schematic n k P d g ty e _ scheme hP ih =>
    intro δ u agree used
    have old : ∀ j, j < n → g j = δ j := by
      intro j hj
      simpa only [bindGlobal, if_neg (Nat.ne_of_lt hj)] using agree j (by omega)
    have before := ih δ u old fun i ls lt => used i ls (by omega)
    refine ⟨before.top, fun {i ls} hi use ρ => ?_, declare_rule before.rule, declare_struct before.struct⟩
    by_cases eq : i = n
    · subst i
      have atN : δ n ls = eval ν g baseEnv (instantiate e ls) := by
        simpa [bindGlobal] using congrFun (agree n (by omega)).symm ls
      obtain ⟨_, mem, body⟩ := poly_def_valid scheme ν g δ ρ ls (hP ls (used _ _ (by omega) use))
      simp only [declare, if_true, atN]
      exact ⟨mem, by rintro _ h; cases h; exact body⟩
    · have inst : InstanceOf d i ls := ⟨by simpa [declare, eq] using hi.1, hi.2⟩
      simpa only [declare, if_neg eq] using before.const inst use ρ
  | @add n k d g ty body value _ check ih =>
    intro δ u agree used
    have old : ∀ j, j < n → g j = δ j := by
      intro j hj
      simpa only [bindGlobal, if_neg (Nat.ne_of_lt hj)] using agree j (by omega)
    have before := ih δ u old fun i ls lt => used i ls (by omega)
    refine ⟨before.top, fun {i ls} hi use ρ => ?_, declare_rule before.rule, declare_struct before.struct⟩
    by_cases eq : i = n
    · subst i
      have len : ls.length = k := by
        simpa [declare] using hi.1.symm
      obtain ⟨ht, _, entry⟩ := check ls len hi.2 (used _ _ (by omega) use)
      have atN : δ n = value := by simpa [bindGlobal] using (agree n (by omega)).symm
      have stable : ∀ {e}, ClosedAt d n e → eval ν g baseEnv e = eval ν δ ρ e :=
        fun raw => eval_raw raw old (by simp)
      have typed : ∀ {e}, HasType ν d [] e (ty ls) →
          eval ν g baseEnv e ∈' eval ν g baseEnv (ty ls) :=
        fun t => (fundamental ih.self (.nil t) baseEnv trivial).1.1
      simp only [declare, if_true, atN, ← stable ht]
      generalize body ls = b, value ls = a at entry ⊢
      cases entry with
      | axiomVal ha => exact ⟨ha, by simp⟩
      | opaqueProof _ t => exact ⟨typed t, by simp⟩
      | definition raw t =>
        refine ⟨typed t, ?_⟩
        intro e he
        cases he
        exact stable raw
    · have inst : InstanceOf d i ls := ⟨by simpa [declare, eq] using hi.1, hi.2⟩
      simpa only [declare, if_neg eq] using before.const inst use ρ

theorem SigValid.env (h : SigValid ν n D γ) : EnvValid ν D γ :=
  (valid_extension h).self

theorem Conv.sound (h : Conv ν D G A x y) (ok : SigValid ν n D γ)
    (ρ : Env) (hρ : Sat ν γ G ρ) : eval ν γ ρ x = eval ν γ ρ y :=
  (fundamental ok.env h ρ hρ).2

theorem HasType.sound (h : HasType ν D G x A) (ok : SigValid ν n D γ)
    (ρ : Env) (hρ : Sat ν γ G ρ) : eval ν γ ρ x ∈' eval ν γ ρ A :=
  (fundamental ok.env (.nil h) ρ hρ).1.1

theorem consistent (ok : SigValid ν n D γ) (l : Level) (e : Expr) :
    ¬ HasType ν D [] e (.Empty l) := by
  intro h
  exact mem_emptySet (h.sound ok baseEnv trivial)

/-- A development that uses each constant at all levels up to 2. -/
def upTo2 (ν : Nat → Nat) (_ : Nat) (ls : List Level) : Prop := ∀ l ∈ ls, l.eval ν ≤ 2

/-! ## Examples -/

private def idTy : Expr := .Pi (.Sort (.param 0)) (.Pi (.Var 0) (.Var 1))
private def idFn : Expr := .Lam (.Sort (.param 0)) (.Lam (.Var 0) (.Var 0))

private theorem param_eval (w : Nat → Nat) : (Level.param 0).eval w = w 0 := by
  change Max.max (w 0 + 0) 0 = w 0; omega

private theorem id_scheme : Scheme 1 (fun w => w 0 ≤ 2) idTy idFn := by
  have h : Valid (schematicSig 1) (.param 0) := by
    simp [Valid, Level.Canonical, Level.param, schematicSig]
  have small {w : Nat → Nat} (hw : w 0 ≤ 2) : (Level.param 0).eval w ≤ 2 := by rwa [param_eval]
  refine ⟨?_, ?_, fun w hw => ?_, fun w hw => poly_id h (small hw)⟩
  · simpa [ClosedAt, idTy, Raw, Nominal.Raw] using h
  · simpa [ClosedAt, idFn, Raw, Nominal.Raw] using h
  · exact ⟨_, .direct (.pi (.direct (.sort h (small hw)))
      (.direct (.pi (.direct (.var (A := .Sort (.param 0)) rfl)) (.direct (.var (A := .Sort (.param 0)) rfl)))))⟩

-- `id.{u} : Π A : Sort u. A → A` after any valid signature. One proof covers all levels.
private theorem id_valid (ok : SigValid ν n D γ) (use : D.usable = upTo2 ν) :
    ∃ g, SigValid ν (n+1) (declare D n 1 (instantiate idTy) (fun ls => some (instantiate idFn ls))) g := by
  refine ⟨_, .of_schematic ok id_scheme fun ls h => ?_⟩
  rw [use] at h
  match ls with
  | [] => exact Nat.zero_le _
  | l :: _ => exact h l List.mem_cons_self

-- A one-parameter axiom, a transparent alias and an opaque proof.
-- The alias still unfolds after the proof is installed.
private def unitTy (ls : List Level) := Expr.Unit (ls.headD .zero)

private def units : Signature :=
  declare { universes := 1, arity := fun _ => none, typeAt := fun _ _ => .Nat, bodyAt := fun _ _ => none }
    0 1 unitTy (fun _ => none)

private def aliasSig : Signature :=
  declare units 1 1 unitTy (fun ls => some (.Const 0 ls))

private def proofSig : Signature :=
  declare aliasSig 2 1 unitTy (fun _ => none)

private theorem unit_instance {ls : List Level} (len : ls.length = 1)
    (good : ∀ l ∈ ls, Valid D l) :
    ClosedAt D n (unitTy ls) ∧ ∃ u, HasType ν D [] (unitTy ls) (.Sort u) := by
  match ls with
  | [u] =>
    have hu := good u (by simp)
    exact ⟨hu, u, .direct (.unit hu)⟩
  | [] | _ :: _ :: _ => simp at len

example (v : Nat → Nat) : ∃ g, SigValid v 3 proofSig g := by
  let g := bindGlobal (fun _ _ => emptySet) 0 (fun _ => unitVal)
  have first : SigValid v 1 units g := by
    apply SigValid.add (.empty 1 _ (Nat.le_refl 2))
    intro ls len good _
    obtain ⟨raw, ty⟩ := unit_instance (ν := v) (n := 0) len good
    exact ⟨raw, ty, .axiomVal (mem_unitSet.mpr rfl)⟩
  have second : SigValid v 2 aliasSig (bindGlobal g 1 (fun ls => g 0 ls)) := by
    apply SigValid.add first
    intro ls len good _
    obtain ⟨raw, ty⟩ := unit_instance (ν := v) (n := 1) len good
    exact ⟨raw, ty, .definition (e := .Const 0 ls) ⟨by decide, good⟩
      (.direct (.const ⟨by rw [len]; rfl, good⟩ trivial))⟩
  refine ⟨bindGlobal (bindGlobal g 1 (fun ls => g 0 ls)) 2 (fun ls => g 0 ls), ?_⟩
  apply SigValid.add second
  intro ls len good _
  obtain ⟨raw, ty⟩ := unit_instance (ν := v) (n := 2) len good
  exact ⟨raw, ty, .opaqueProof (e := .Const 1 ls) ⟨by decide, good⟩
    (.direct (.const ⟨by rw [len]; rfl, good⟩ trivial))⟩

example (v : Nat → Nat) (u : Level) (hu : Valid proofSig u) :
    Conv v proofSig G (.Unit u) (.Const 1 [u]) (.Const 0 [u]) := by
  have inst (i : Nat) (h : proofSig.arity i = some 1) : InstanceOf proofSig i [u] :=
    ⟨h, by simpa using hu⟩
  exact .link (.direct (.const (inst 1 rfl) trivial)) (.compute (.delta (inst 1 rfl) rfl))
    (.nil (.direct (.const (inst 0 rfl) trivial)))

/-- There is a signature to start from. -/
example : SigValid ν 0 { schematicSig k with usable := upTo2 ν } (fun _ _ => emptySet) := .empty k _ (Nat.le_refl 2)

end
end K1.Model
