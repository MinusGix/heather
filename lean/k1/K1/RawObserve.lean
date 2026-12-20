import K1.RawElim

namespace K1.Raw

open Gpd.Interp.Test.Spine

/-! Probe a type tree with a reflexivity witness. We only need observations
ending in a domain edge: on an identity leaf this sees the base point's
class, and on a universe leaf the probe always fails, regardless of rank. -/

abbrev Trail := List (Option Expr)

def decode (A : Expr) : Tree := fun t x y => ∃ n, readTree n A t x y

variable {G H : Ctx} {A B C x y f p b m : Expr} {ρ σ : Env} {n k : Nat}
  {R : Tree} {u v : Level}

private theorem decode_eq (d : Decodes n A R) : decode A = R := by
  funext t x y
  apply propext
  constructor
  · rintro ⟨_,_,e,r⟩
    cases unique d e
    exact r
  · exact fun r => ⟨_,_,d,r⟩

def probe (D : Tree) (t : Trail) (a : Expr) :=
  D (t ++ [none]) (.Refl .Nat a) (.Refl .Nat a)

def slots : Ctx → Env → Env
  | [], _ => Expr.Var
  | A :: G, ρ => push (inst (fun i => ρ (i+1)) A) (slots G (fun i => ρ (i+1)))

/-- Follow eliminations back to their source. For J the motive telescope
identifies the result tree with the tree at the reflexivity branch. -/
def observe (ρ τ : Env) : Expr → Trail → Expr → Prop
  | .Var i => probe (decode (τ i))
  | .Lam A b => fun t a =>
    let D := decode (inst ρ A)
    match t with
    | [] => D [] (.Refl .Nat a) (.Refl .Nat a)
    | none :: s => probe D s a
    | some z :: s => D [] z z ∧ observe (push z ρ) (push (inst ρ A) τ) b s a
  | .App g z => fun t => observe ρ τ g (some (inst ρ z) :: t)
  | .Pair T _ _ => probe (decode (inst ρ T))
  | .Fst z => fun t => observe ρ τ z (none :: t)
  | .Snd z => fun t => observe ρ τ z (some (.Fst (inst ρ z)) :: t)
  | .Triv l => probe (decode (.Unit l))
  | .Refl A z => probe (decode (inst ρ (.Id A z z)))
  | .J _ r _ => observe ρ τ r
  | .SRefl A z => probe (decode (inst ρ (.SEq A z z)))
  | .MkSquash A _ => probe (decode (inst ρ (.Squash A)))
  | .ElimSquash g _ z => probe (decode (inst ρ (.Squash (.App g z))))
  | .Zero | .Succ _ | .NatLit _ => probe (decode .Nat)
  | .ElimNat g _ _ z => probe (decode (inst ρ (.App g z)))
  | _ => fun _ _ => False

/-- The type and the syntax give the same answer on every trail in a
realizing environment. The right side has no typing derivation as input. -/
def Observed (G : Ctx) (e A : Expr) :=
  ∀ {k ρ}, Fits k G ρ ρ → ∀ t a,
    probe (decode (inst ρ A)) t a ↔ observe ρ (slots G ρ) e t a

private def Skip (d : Nat) (ρ σ : Env) :=
  ∀ i, ρ (if i < d then i else i+1) = σ i

private theorem Skip.cons {d} (h : Skip d ρ σ) (z : Expr) :
    Skip (d+1) (push z ρ) (push z σ) := by
  intro i
  cases i with
  | zero => simp [push]
  | succ i => simpa only [Nat.succ_lt_succ_iff, ← apply_ite Nat.succ, push] using h i

private theorem inst_skip {d} (h : Skip d ρ σ) (e : Expr) (c := 0) :
    inst ρ (e.shift 1 (d+c)) c = inst σ e c := by
  unfold inst Expr.shift
  induction e generalizing c <;> simp only [Expr.mapVars, Nat.add_assoc, *] <;> try rfl
  case Var i =>
    by_cases l : i < c
    · simp [l, show i < d+c by omega, Expr.mapVars]
    rw [← h (i-c)]
    by_cases r : i < d+c
    · simp [r, l, Expr.mapVars, show i-c < d by omega]
    · simp [r, l, Expr.mapVars, show ¬ i+1 < c by omega, show ¬ i-c < d by omega,
        show i+1-c = i-c+1 by omega]

private theorem observe_skip {d} {τ υ : Env} (h : Skip d ρ σ) (g : Skip d τ υ) (e : Expr) :
    observe ρ τ (e.shift 1 d) = observe σ υ e := by
  have eq (a : Expr) : inst ρ (a.shift 1 d) = inst σ a := inst_skip h a
  induction e generalizing d ρ σ τ υ <;>
    simp only [Expr.shift, Expr.mapVars, observe] <;> try rfl
  case Var i =>
    have a := g i
    split <;> rename_i l <;> simp only [l, if_true, if_false] at a <;> simp only [observe, a]
  case Lam A b _ ih =>
    change observe ρ τ (.Lam (A.shift 1 d) (b.shift 1 (d+1))) = _
    funext t a
    cases t with
    | nil => simp only [observe, eq]
    | cons z t =>
      cases z with
      | none => simp only [observe, eq]
      | some z =>
        simp only [observe, eq, ih (h.cons z) (g.cons (inst σ A)) (fun a => inst_skip (h.cons z) a)]
  all_goals
    simp only [← Expr.shift.eq_def, eq]
  case App _ _ ih _ => rw [ih h g eq]
  case Fst _ ih => rw [ih h g eq]
  case Snd _ ih => rw [ih h g eq]
  case J _ _ _ _ ih _ => exact ih h g eq
  case Refl A x _ _ => exact congrArg (fun T => probe (decode T)) (eq (.Id A x x))
  case SRefl A x _ _ => exact congrArg (fun T => probe (decode T)) (eq (.SEq A x x))
  case MkSquash A _ _ _ => exact congrArg (fun T => probe (decode T)) (eq (.Squash A))
  case ElimSquash m _ p _ _ _ =>
    exact congrArg (fun T => probe (decode T)) (eq (.Squash (.App m p)))
  case ElimNat m _ _ p _ _ _ _ => exact congrArg (fun T => probe (decode T)) (eq (.App m p))


theorem Observed.var {i} (e : G[i]? = some A) : Observed G (.Var i) (A.shift (i+1) 0) := by
  intro k ρ h t a
  clear h
  have l : slots G ρ i = inst (fun j => ρ (j+(i+1))) A := by
    induction G generalizing i ρ with
    | nil => simp at e
    | cons B G ih =>
      cases i with
      | zero => simp at e; subst A; rfl
      | succ i => exact ih (ρ := fun j => ρ (j+1)) (by simpa using e)
  rw [inst_shift, observe, l]

theorem Observed.sort (h : ∀ ρ τ t a, observe ρ τ x t a = False) :
    Observed G x (.Sort u) := by
  intro k ρ _ t a
  have d : Decodes (rank u + 1) (inst ρ (.Sort u)) (leaf (universeRel (rank u))) :=
    .sort (Nat.lt_succ_self _)
  rw [decode_eq d, h]
  apply iff_false_intro
  intro z
  obtain ⟨_,w,_⟩ := universe_iff.mp (show universeRel (rank u) (.Refl .Nat a) (.Refl .Nat a) from z)
  cases w with | step s => cases s

theorem Observed.change (o : Observed G x A) (e : Agree G u A B) : Observed G x B := by
  intro k ρ h t a
  obtain ⟨_,l,r⟩ := universe_iff.mp (e h)
  rw [decode_eq r, ← decode_eq l]
  exact o h t a

theorem Observed.lam (s : Sound G (.Lam A b) (.Pi A B)) (o : Observed (A :: G) b B) :
    Observed G (.Lam A b) (.Pi A B) := by
  intro k ρ h t a
  obtain ⟨n,w⟩ := s k
  obtain ⟨_,d,_,_⟩ := w h
  rw [decode_eq d]
  change Decodes n (.Pi (inst ρ A) (inst ρ B 1)) _ at d
  cases d with
  | step e => cases e
  | pi l r =>
    simp only [observe, decode_eq l]
    cases t with
    | nil => rfl
    | cons z t =>
      cases z with
      | none => rfl
      | some z =>
        apply and_congr_right
        intro zz
        have g := Fits.cons (A := A) (h.lift (Nat.le_max_left k n))
          (At.lift (n := n) ⟨_,l,l,zz⟩ (Nat.le_max_right _ _))
        have p := o g t a
        rw [← inst_body, decode_eq (r z zz)] at p
        exact p

private theorem applyProbe {g z} (s : Sound G g (.Pi A B)) (o : Observed G g (.Pi A B))
    (h : Fits k G ρ ρ) (w : At n (inst ρ A) (inst ρ A) z z) (t : Trail) (a : Expr) :
    probe (decode ((inst ρ B 1).subst [z])) t a ↔
      observe ρ (slots G ρ) g (some z :: t) a := by
  obtain ⟨i,q⟩ := s k
  obtain ⟨_,d,_,_⟩ := q h
  rw [← o h, decode_eq d]
  change Decodes i (.Pi (inst ρ A) (inst ρ B 1)) _ at d
  cases d with
  | step e => cases e
  | pi l r =>
    obtain ⟨_,c,_,u⟩ := w
    cases unique l c
    rw [decode_eq (r z u)]
    exact ⟨fun v => ⟨u,v⟩,fun v => v.2⟩

theorem Observed.app (s : Sound G f (.Pi A B)) (o : Observed G f (.Pi A B))
    (w : Sound G x A) : Observed G (.App f x) (B.subst [x]) := by
  intro k ρ h t a
  obtain ⟨_,q⟩ := w k
  rw [inst_subst, ← inst_body, observe]
  exact applyProbe s o h (q h) t a

theorem Observed.fresh (s : Sound G f (.Pi A B)) (o : Observed G f (.Pi A B)) :
    Observed (A :: G) (K1.fresh f) B := by
  intro k ρ h t a
  suffices ∀ {σ}, Fits k (A :: G) ρ σ → (probe (decode (inst ρ B)) t a ↔
      observe ρ (slots (A :: G) ρ) (K1.fresh f) t a) from this h
  clear h
  intro σ h
  cases h with
  | @cons _ ρ _ _ z _ h w =>
    have skip (τ : Env) (x : Expr) : Skip 0 (push x τ) τ := fun i => by simp [push]
    unfold K1.fresh
    rw [observe, inst_var, ← inst_body]
    change _ ↔ observe (push z ρ) (push (inst ρ A) (slots G ρ)) (f.shift 1 0) (some z :: t) a
    rw [observe_skip (skip _ _) (skip _ _)]
    exact applyProbe s o h.left w.left t a

theorem Observed.projections (s : Sound G p (.Sigma A B)) (o : Observed G p (.Sigma A B)) :
    Observed G (.Fst p) A ∧ Observed G (.Snd p) (B.subst [.Fst p]) := by
  constructor <;> intro k ρ h t a
  all_goals
    obtain ⟨n,q⟩ := s k
    obtain ⟨_,d,_,w⟩ := q h
    simp only [observe]
    rw [← o h, decode_eq d]
    change Decodes n (.Sigma (inst ρ A) (inst ρ B 1)) _ at d
    cases d
    case step e _ => cases e
    rename_i l r _
  · rw [decode_eq l]; rfl
  · rw [inst_subst, ← inst_body]
    change probe (decode ((inst ρ B 1).subst [.Fst (inst ρ p)])) t a ↔ _
    rw [decode_eq (r _ w.1)]
    exact ⟨fun v => ⟨w.1,v⟩,fun v => v.2⟩

theorem Observed.j (w : Sound G p (.Id A x y)) (j : JScope G A x H)
    (s : Sound H (K1.fresh (K1.fresh m)) (.Sort v))
    (o : Observed G b (.App (.App m x) (.Refl A x))) :
    Observed G (.J m b p) (.App (.App m y) p) := by
  intro k ρ h t a
  obtain ⟨_,q⟩ := w k
  obtain ⟨_,l,r⟩ := universe_iff.mp (motiveJ j s h (q h)).2
  rw [decode_eq r, ← decode_eq l]
  exact o h t a


/-- Test each endpoint using the same raw Refl in both trees. The
annotation Nat is arbitrary because Based only inspects the witness. -/
theorem Observed.coherent {z w} (o : Observed G p (.Id A x y))
    (r : Observed G p (.Id C z w)) (s : Sound G p (.Id A x y))
    (h : Fits k G ρ ρ) (d : Decodes n (inst ρ C) R) :
    R [] (inst ρ z) (inst ρ x) ∧ R [] (inst ρ z) (inst ρ y) := by
  obtain ⟨i,q⟩ := s k
  obtain ⟨_,l,_,b⟩ := q h
  have transfer (a : Expr) := (o h [] a).trans (r h [] a).symm
  have c := Code.id (x := inst ρ z) (y := inst ρ w) d
  change Decodes n (inst ρ (.Id C z w)) _ at c
  simp only [decode_eq l, decode_eq c] at transfer
  change Decodes i (.Id (inst ρ A) (inst ρ x) (inst ρ y)) _ at l
  cases l with
  | step e => cases e
  | id e =>
    rename_i D _
    have go (a : Expr) (u : D [] (inst ρ x) a) : R [] (inst ρ z) a := by
      have v := (transfer a).mp ⟨b.1,⟨_,_,.done (by intro _ st; cases st),u⟩,
        ⟨_,_,.done (by intro _ st; cases st),u⟩⟩
      obtain ⟨_,_,wh,rel⟩ := v.2.1
      cases wh with
      | more st => cases st
      | done => exact rel
    exact ⟨go _ ((stable e).leftSelf b.1), go _ b.1⟩

end K1.Raw
