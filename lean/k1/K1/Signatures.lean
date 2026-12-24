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

/-- A global-free declaration, checked at arbitrary numeric valuations. -/
structure Scheme (k : Nat) (ty e : Expr) : Prop where
  typeClosed : ClosedAt (schematicSig k) 0 ty
  bodyClosed : ClosedAt (schematicSig k) 0 e
  formation : ∀ w, ∃ u, HasType w (schematicSig k) [] ty (.Sort u)
  typing : ∀ w, HasType w (schematicSig k) [] e ty

/-- Formation, membership and δ agreement survive instantiation, even
when lookup takes place in a different global and local environment. -/
theorem poly_def_valid {k : Nat} {ty e : Expr} (scheme : Scheme k ty e)
    (v : Nat → Nat) (g δ : Globals) (ρ : Env) (ls : List Level) :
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
    exact ⟨fun inst => (by cases inst.1), nofun, fun _ => nofun⟩
  have mem := (fundamental ok (.nil (scheme.typing w)) baseEnv trivial).1.1
  obtain ⟨u, ht⟩ := scheme.formation w
  rw [stable scheme.typeClosed, stable scheme.bodyClosed, stable scheme.bodyClosed]
  exact ⟨⟨rank w u, bound w u, (fundamental ok (.nil ht) baseEnv trivial).1.1⟩, mem, rfl⟩

/-- Extend either by checking each instance or by a uniform closed scheme. -/
inductive SigValid (v : Nat → Nat) : Nat → Signature → Globals → Prop where
  | empty (levels : Nat) :
      SigValid v 0 { universes := levels, arity := fun _ => none, typeAt := fun _ _ => .Nat, bodyAt := fun _ _ => none }
        (fun _ _ => emptySet)
  | add {n k : Nat} {d : Signature} {g : Globals} {ty : List Level → Expr}
      {body : List Level → Option Expr} {value : List Level → V} :
      SigValid v n d g →
      (∀ ls : List Level, ls.length = k → (∀ l ∈ ls, Valid d l) →
        ClosedAt d n (ty ls) ∧ (∃ u, HasType v d [] (ty ls) (.Sort u)) ∧
        Entry v d g n (ty ls) (body ls) (value ls)) →
      SigValid v (n+1) (declare d n k ty body) (bindGlobal g n value)
  | of_schematic {n k : Nat} {d : Signature} {g : Globals} {ty e : Expr} :
      SigValid v n d g → Scheme k ty e →
      SigValid v (n+1) (declare d n k (instantiate ty) (fun ls => some (instantiate e ls)))
        (bindGlobal g n (fun ls => eval v g baseEnv (instantiate e ls)))

  /-- A block that passes the checks of `ind`. -/
  | ind {n k : Nat} {d : Signature} {g : Globals} {b : IndBlock} :
      SigValid v n d g → IndChecked v d n k b →
      SigValid v (n + (b.added n k).count) (d.extend n (b.added n k)) (indGlobals v g n k b)
  /-- The same for a structure with η. -/
  | struct {n k : Nat} {d : Signature} {g : Globals} {b : IndBlock} {m : IndDecl} {c : CtorDecl} :
      SigValid v n d g → IndChecked v d n k b → Shape b m c →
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
    (h : ∀ {i ls ps fs}, InstanceOf D i ls → D.struct i ls ps = some fs → P i ls ps fs)
    {i ls ps fs} (hi : InstanceOf (declare D n k ty body) i ls)
    (s : (declare D n k ty body).struct i ls ps = some fs) : P i ls ps fs := by
  by_cases e : i = n
  · simp [declare, e] at s
  · simp only [declare, if_neg e] at s
    exact h ⟨by simpa [declare, e] using hi.1, hi.2⟩ s

-- Quantify over future extensions so old entries need no rechecking.
private theorem valid_extension (h : SigValid ν n D γ) :
    ∀ δ : Globals, (∀ i, i < n → γ i = δ i) → EnvValid ν D δ := by
  induction h with
  | empty =>
    intro δ _
    exact ⟨fun hi => (by cases hi.1), nofun, fun _ => nofun⟩
  | ind _ check ih => exact fun δ agree => ind_valid ih check agree
  | struct _ check shape ih => exact fun δ agree => struct_valid ih check shape agree
  | coind _ check ih => exact fun δ agree => co_valid ih check agree
  | @of_schematic n k d g ty e _ scheme ih =>
    intro δ agree
    have old : ∀ j, j < n → g j = δ j := by
      intro j hj
      simpa only [bindGlobal, if_neg (Nat.ne_of_lt hj)] using agree j (by omega)
    refine ⟨fun {i ls} hi ρ => ?_, declare_rule (ih δ old).rule, declare_struct (ih δ old).struct⟩
    by_cases eq : i = n
    · subst i
      have atN : δ n ls = eval ν g baseEnv (instantiate e ls) := by
        simpa [bindGlobal] using congrFun (agree n (by omega)).symm ls
      obtain ⟨_, mem, body⟩ := poly_def_valid scheme ν g δ ρ ls
      simp only [declare, if_true, atN]
      exact ⟨mem, by rintro _ h; cases h; exact body⟩
    · have inst : InstanceOf d i ls := ⟨by simpa [declare, eq] using hi.1, hi.2⟩
      simpa only [declare, if_neg eq] using (ih δ old).const inst ρ
  | @add n k d g ty body value _ check ih =>
    intro δ agree
    have old : ∀ j, j < n → g j = δ j := by
      intro j hj
      simpa only [bindGlobal, if_neg (Nat.ne_of_lt hj)] using agree j (by omega)
    refine ⟨fun {i ls} hi ρ => ?_, declare_rule (ih δ old).rule, declare_struct (ih δ old).struct⟩
    by_cases eq : i = n
    · subst i
      have len : ls.length = k := by
        simpa [declare] using hi.1.symm
      obtain ⟨ht, _, entry⟩ := check ls len hi.2
      have atN : δ n = value := by simpa [bindGlobal] using (agree n (by omega)).symm
      have stable : ∀ {e}, ClosedAt d n e → eval ν g baseEnv e = eval ν δ ρ e :=
        fun raw => eval_raw raw old (by simp)
      have typed : ∀ {e}, HasType ν d [] e (ty ls) →
          eval ν g baseEnv e ∈' eval ν g baseEnv (ty ls) :=
        fun t => (fundamental (ih g (fun _ _ => rfl)) (.nil t) baseEnv trivial).1.1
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
      simpa only [declare, if_neg eq] using (ih δ old).const inst ρ

theorem SigValid.env (h : SigValid ν n D γ) : EnvValid ν D γ :=
  valid_extension h γ (fun _ _ => rfl)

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

-- One schematic proof installs all level instances in any valid prefix.
example (ok : SigValid ν n D γ) :
    ∃ g, SigValid ν (n+1)
      (declare D n 1 (instantiate (.Unit (.param 0)))
        (fun ls => some (instantiate (.Triv (.param 0)) ls))) g := by
  have h : Valid (schematicSig 1) (.param 0) := by
    simp [Valid, Level.Canonical, Level.param, schematicSig]
  exact ⟨_, .of_schematic ok ⟨h, h, fun _ => ⟨_, .direct (.unit h)⟩,
    fun _ => .direct (.triv h)⟩⟩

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
    apply SigValid.add (.empty 1)
    intro ls len good
    obtain ⟨raw, ty⟩ := unit_instance (ν := v) (n := 0) len good
    exact ⟨raw, ty, .axiomVal (mem_unitSet.mpr rfl)⟩
  have second : SigValid v 2 aliasSig (bindGlobal g 1 (fun ls => g 0 ls)) := by
    apply SigValid.add first
    intro ls len good
    obtain ⟨raw, ty⟩ := unit_instance (ν := v) (n := 1) len good
    exact ⟨raw, ty, .definition (e := .Const 0 ls) ⟨by decide, good⟩
      (.direct (.const ⟨by rw [len]; rfl, good⟩))⟩
  refine ⟨bindGlobal (bindGlobal g 1 (fun ls => g 0 ls)) 2 (fun ls => g 0 ls), ?_⟩
  apply SigValid.add second
  intro ls len good
  obtain ⟨raw, ty⟩ := unit_instance (ν := v) (n := 2) len good
  exact ⟨raw, ty, .opaqueProof (e := .Const 1 ls) ⟨by decide, good⟩
    (.direct (.const ⟨by rw [len]; rfl, good⟩))⟩

example (v : Nat → Nat) (u : Level) (hu : Valid proofSig u) :
    Conv v proofSig G (.Unit u) (.Const 1 [u]) (.Const 0 [u]) := by
  have inst (i : Nat) (h : proofSig.arity i = some 1) : InstanceOf proofSig i [u] :=
    ⟨h, by simpa using hu⟩
  exact .link (.direct (.const (inst 1 rfl))) (.compute (.delta (inst 1 rfl) rfl))
    (.nil (.direct (.const (inst 0 rfl))))

/-- `inductive N : Type { zero, succ (n : N) }` -/
private def peano : IndBlock :=
  ⟨[], [⟨[], .zero, [⟨[], []⟩, ⟨[(.Rec 0 [] [], .zero)], []⟩]⟩]⟩

-- The premises can be met: the block passes the checks after any valid signature.
private theorem peano_checked (D : Signature) (n : Nat) : IndChecked ν D n 0 peano := by
  intro ls len valid
  cases List.length_eq_zero_iff.mp len
  have fam (G) : HasType ν (D.extend n (familiesOnly peano 0)) G (.Const n []) (.Sort .zero) := by
    have inst : InstanceOf (D.extend n (familiesOnly peano 0)) n [] :=
      ⟨by simp [Signature.extend, familiesOnly, peano], by simp⟩
    have ty : (D.extend n (familiesOnly peano 0)).typeAt n [] = .Sort .zero := by
      simp only [Signature.extend, familiesOnly, Nat.sub_self]
      rw [if_pos ⟨Nat.le_refl _, Nat.lt_succ_self _⟩]
      rfl
    exact ty ▸ .direct (.const inst)
  have good : Good ⟨n, D.universes⟩ .zero := ⟨⟨.nil, nofun⟩, nofun⟩
  show IndTyped ν D _ n [] peano
  refine ⟨⟨nofun, fun d hd => ?_⟩, trivial, fun m hm => ?_, fun {c i d} hc => ?_⟩
  · cases List.mem_singleton.mp hd
    refine ⟨⟨good, trivial, nofun, trivial, nofun⟩, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨rfl, nofun⟩
    · cases List.mem_singleton.mp hc
      exact ⟨rfl, ⟨good, rfl⟩, ⟨rfl, trivial, nofun⟩, nofun⟩
  · cases List.mem_singleton.mp hm; exact trivial
  · match c, hc with
    | 0, hc => cases hc; exact ⟨_, fam _⟩
    | 1, hc => cases hc; exact ⟨fam _, _, fam _⟩
    | _+2, hc => cases hc

example (ok : SigValid ν n D γ) : ∃ g, SigValid ν (n+4) (D.extend n (peano.added n 0)) g :=
  ⟨_, .ind ok (peano_checked D n)⟩

private theorem fam_typed {b : IndBlock} {m : IndDecl} (D : Signature) (n : Nat) (G : Ctx)
    (hm : (b.inst []).members[0]? = some m) (len : 0 < b.members.length) (hp : (b.inst []).tele = [])
    (hi : m.indices = []) (hs : m.sort = .zero) :
    HasType ν (D.extend n (familiesOnly b 0)) G (.Const n []) (.Sort .zero) := by
  have inst : InstanceOf (D.extend n (familiesOnly b 0)) n [] :=
    ⟨by simp [Signature.extend, familiesOnly, len], by simp⟩
  have ty : (D.extend n (familiesOnly b 0)).typeAt n [] = .Sort .zero := by
    simp only [Signature.extend, familiesOnly, Nat.sub_self]
    rw [if_pos ⟨Nat.le_refl _, by omega⟩]
    simp only [hm, IndBlock.familyTy, hp, hi, hs]
    rfl
  exact ty ▸ .direct (.const inst)

/-- `structure Fixed { n : Nat, same : Id Nat n n }`, where a field uses an earlier one. -/
private def fixed : IndBlock :=
  ⟨[], [⟨[], .zero, [⟨[(.Plain .Nat, .zero), (.Plain (.Id .Nat (.Var 0) (.Var 0)), .zero)], []⟩]⟩]⟩

private theorem fixed_checked (D : Signature) (n : Nat) : IndChecked ν D n 0 fixed := by
  intro ls len valid
  cases List.length_eq_zero_iff.mp len
  have fam (G) := fam_typed (ν := ν) (b := fixed) D n G rfl (Nat.lt_succ_self 0) rfl rfl rfl
  have good : Good ⟨n, D.universes⟩ .zero := ⟨⟨.nil, nofun⟩, nofun⟩
  have var : HasType ν (D.extend n (familiesOnly fixed 0)) [.Nat] (.Var 0) .Nat := .direct (.var (A := .Nat) rfl)
  show IndTyped ν D _ n [] fixed
  refine ⟨⟨nofun, fun d hd => ?_⟩, trivial, fun m hm => ?_, fun {c i d} hc => ?_⟩
  · cases List.mem_singleton.mp hd
    refine ⟨⟨good, trivial, nofun, trivial, nofun⟩, fun c hc => ?_⟩
    cases List.mem_singleton.mp hc
    exact ⟨rfl, ⟨good, rfl⟩, trivial, ⟨good, rfl⟩, by simp [CheckField, Raw, advance], nofun⟩
  · cases List.mem_singleton.mp hm; exact trivial
  · match c, hc with
    | 0, hc => cases hc; exact ⟨.direct .nat, .direct (.id (.direct .nat) var var), _, fam _⟩
    | _+1, hc => cases hc

/-- `coinductive Stream { head : Nat, tail : Stream }` -/
private def stream : CoIndDecl := ⟨[], [], .zero, [(.Plain .Nat, .zero), (.Rec 0 [] [], .zero)]⟩

private theorem stream_checked (D : Signature) (n : Nat) : CoIndChecked ν D n 0 stream := by
  intro ls len valid
  cases List.length_eq_zero_iff.mp len
  have fam (G) := fam_typed (ν := ν) (b := coBlock stream) D n G rfl (Nat.lt_succ_self 0) rfl rfl rfl
  have good : Good ⟨n, D.universes⟩ .zero := ⟨⟨.nil, nofun⟩, nofun⟩
  show CoTyped ν D _ n [] stream
  refine ⟨⟨⟨good, trivial, nofun, trivial, nofun⟩, fun f hf => ?_⟩, trivial, trivial, fun f hf => ?_⟩
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨⟨good, rfl⟩, trivial⟩
    · cases List.mem_singleton.mp hf; exact ⟨⟨good, rfl⟩, rfl, trivial, nofun⟩
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact .direct .nat
    · cases List.mem_singleton.mp hf; exact fam _

/-- All three kinds of data in one signature, after any valid one. It's still consistent. -/
example (ok : SigValid ν n D γ) : ∃ (D' : Signature) (k : Nat) (g : Globals), SigValid ν k D' g ∧
    D'.arity n = some 0 ∧ D'.arity (n+4) = some 0 ∧ D'.arity (n+8) = some 0 ∧
    ∀ l e, ¬ HasType ν D' [] e (.Empty l) := by
  have s₁ := SigValid.ind ok (peano_checked D n)
  have s₂ := s₁.struct (fixed_checked _ _) (m := ⟨[], .zero, _⟩) ⟨rfl, rfl, rfl, by simp⟩
  have s₃ := s₂.coind (stream_checked _ _)
  refine ⟨_, _, _, s₃, ?_, ?_, ?_, consistent s₃⟩ <;>
    simp [Signature.extend, IndBlock.added, IndBlock.structAdded, CoIndDecl.added, IndBlock.allCtors,
      peano, fixed, stream] <;> omega

end
end K1.Model
