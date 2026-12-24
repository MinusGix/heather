import K1.RawSubst
import K1.Finite

/-! A derivation stays one when its variables get other names, or when terms take their places. So the checker can answer
a question in the smallest context that has all variables it needs, and use the answer wherever the same question comes up.
And an equation that holds for unknown numbers holds for all numbers. -/

namespace K1

/-- The term `ρ i` for each variable `i`. -/
abbrev Expr.put (ρ : Raw.Env) (e : Expr) : Expr := Raw.inst ρ e

/-- Variable `i` becomes `ρ i`. -/
abbrev Expr.rename (ρ : _root_.Nat → _root_.Nat) (e : Expr) : Expr := e.put fun i => .Var (ρ i)

/-- Each variable of `G` has its type in `H` too, under its new name. -/
def Renames (ρ : Nat → Nat) (G H : Ctx) : Prop :=
  ∀ i A, G[i]? = some A → ∃ B, H[ρ i]? = some B ∧ B.shift (ρ i + 1) 0 = (A.shift (i+1) 0).rename ρ

/-- What a signature needs for this: its terms are closed, and its reductions keep to the variables they are given. -/
structure Signature.Closed (D : Signature) : Prop where
  type : ∀ {i ls}, D.arity i = some ls.length → (∀ l ∈ ls, l.Canonical) → (D.typeAt i ls).looseBvars = 0
  body : ∀ {i ls e}, D.arity i = some ls.length → (∀ l ∈ ls, l.Canonical) → D.bodyAt i ls = some e → e.looseBvars = 0
  rule : ∀ (ρ : Raw.Env) {i ls args a b}, D.rule i ls args a = some b →
    D.rule i ls (args.map (.put ρ)) (a.put ρ) = some (b.put ρ)
  struct : ∀ (ρ : Raw.Env) {i ls ps fs}, D.struct i ls ps = some fs →
    D.struct i ls (ps.map (.put ρ)) = some (fs.map (.put ρ))

/-- The terms below a binder. -/
def lifted (ρ : Raw.Env) : Raw.Env
  | 0 => .Var 0
  | i+1 => (ρ i).shift 1 0

namespace Raw

theorem shift_shift (e : Expr) (a b k : Nat) : (e.shift a k).shift b k = e.shift (a+b) k := by
  unfold Expr.shift
  induction e generalizing k <;> simp only [Expr.mapVars, *]
  case Var i =>
    split
    · simp [Expr.mapVars, *]
    · simp [Expr.mapVars, show ¬ i+a < k by omega, Nat.add_assoc]

theorem inst_succ (ρ : Env) (e : Expr) (d : Nat) : inst ρ e (d+1) = inst (lifted ρ) e d := by
  unfold inst
  induction e generalizing d <;> simp only [Expr.mapVars, *]
  case Var i =>
    by_cases h : i < d
    · simp [h, show i < d+1 by omega]
    by_cases t : i = d
    · subst i; simp [lifted, Expr.shift, Expr.mapVars]
    · rw [if_neg h, if_neg (show ¬ i < d+1 by omega), show i-d = (i-(d+1))+1 by omega]
      simp only [lifted, shift_shift, Nat.add_comm 1]

theorem inst_closed (ρ : Env) (e : Expr) (d : Nat) (h : e.looseBvars ≤ d) : inst ρ e d = e :=
  Expr.mapVars_id e _ d 0 (fun _ _ h => if_pos h) ((Expr.looseBvars_sound ..).mp h)

theorem inst_apps (ρ : Env) (f : Expr) (as : List Expr) (d : Nat) :
    inst ρ (apps f as) d = apps (inst ρ f d) (as.map (inst ρ · d)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.App f a)

theorem inst_natStep (ρ : Env) (m : Expr) : (natStep m).put ρ = natStep (m.put ρ) := by
  change Expr.Pi .Nat (.Pi (.App (inst ρ (m.shift 1 0) 1) (.Var 0)) (.App (inst ρ (m.shift 2 0) 2) (.Succ (.Var 1)))) = _
  rw [weaken _ m 0 1, weaken _ m 0 2]; rfl

theorem inst_squashBranch (ρ : Env) (A m : Expr) : (squashBranch A m).put ρ = squashBranch (A.put ρ) (m.put ρ) := by
  change Expr.Pi _ (.Squash (.App (inst ρ (m.shift 1 0) 1) (.MkSquash (inst ρ (A.shift 1 0) 1) (.Var 0)))) = _
  rw [weaken _ m 0 1, weaken _ A 0 1]; rfl

theorem inst_under (ρ : Env) (e : Expr) : (e.shift 1 0).put (lifted ρ) = (e.put ρ).shift 1 0 := by
  rw [Expr.put, ← inst_succ]; exact weaken _ e 0 1

theorem inst_freshen (ρ : Env) (f : Expr) : (fresh f).put (lifted ρ) = fresh (f.put ρ) := by
  change Expr.App ((f.shift 1 0).put (lifted ρ)) (inst (lifted ρ) (.Var 0)) = _
  rw [inst_under, inst_var]; rfl

theorem inst_subst' (ρ : Env) (B a : Expr) : (B.subst [a]).put ρ = (inst ρ B 1).subst [a.put ρ] := by
  rw [Expr.put, inst_subst, inst_body]

/-- A body, as a term with `inst` has it. -/
theorem one (ρ : Env) (e : Expr) : e.put (lifted ρ) = inst ρ e 1 := (inst_succ ρ e 0).symm

end Raw
open Raw

variable {D : Signature} {G H : Ctx} {e x y A : Expr}

theorem Step.put (c : D.Closed) (ρ : Env) (s : Step D x y) : Step D (x.put ρ) (y.put ρ) := by
  induction s with
  | delta i b =>
    rw [show Expr.put ρ _ = _ from inst_closed _ _ 0 (Nat.le_of_eq (c.body i.1 (fun l h => (i.2 l h).1) b))]
    exact .delta i b
  | beta => rw [inst_subst']; exact .beta
  | fst => exact .fst
  | snd => exact .snd
  | j => exact .j
  | squash => exact .squash
  | unpack => exact .unpack
  | zero => exact .zero
  | litZero => exact .litZero
  | succ => exact .succ
  | litSucc => exact .litSucc
  | appFn _ ih => exact .appFn ih
  | fstArg _ ih => exact .fstArg ih
  | sndArg _ ih => exact .sndArg ih
  | path _ ih => exact .path ih
  | packed _ ih => exact .packed ih
  | inner _ ih => exact .inner ih
  | target _ ih => exact .target ih
  | rule i b t f r =>
    subst f
    exact .rule i b (by simpa using t) (inst_apps ρ _ _ 0) (c.rule ρ r)

/-- `P ρ G H`: in `H`, `ρ` has a term for each variable of `G`, with its type. -/
structure Terms (D : Signature) (P : Env → Ctx → Ctx → Prop) : Prop where
  term {ρ G H i A} : P ρ G H → G[i]? = some A → Direct D H (ρ i) ((A.shift (i+1) 0).put ρ)
  under {ρ G H A} : P ρ G H → P (lifted ρ) (A :: G) (A.put ρ :: H)
  tail {ρ G H A} : P ρ (A :: G) H → P (fun i => ρ (i+1)) G H

set_option hygiene false
/-- One case for each rule. `Terms.direct` and `Terms.conv` go through all of them, since the judgments use each other. -/
local macro "all_rules" : tactic => `(tactic| (
    all_goals
      intros
      intro H ρ r
    · rename_i a; exact .direct (a _ _ r)
    · rename_i a p; exact .change (a _ _ r) (p _ _ r)
    · rename_i h
      rw [Expr.put, inst_var]; exact P.term r h
    · rename_i i
      rw [show Expr.put ρ (D.typeAt ..) = _ from inst_closed _ _ 0 (Nat.le_of_eq (c.type i.1 fun l h => (i.2 l h).1))]
      exact .const i
    · rename_i h; exact .sort h
    · rename_i a b; have b := b _ _ (P.under r); simp only [one] at b; exact .pi (a _ _ r) b
    · rename_i a b; have b := b _ _ (P.under r); simp only [one] at b; exact .sigma (a _ _ r) b
    · rename_i a b; have b := b _ _ (P.under r); simp only [one] at b; exact .lam (a _ _ r) b
    · rename_i X B _ hf
      replace hf := hf _ _ (P.tail r)
      have hx := P.term (i := 0) (A := X) r rfl
      rw [Expr.put, inst_shift] at hx
      have : Direct D H _ ((inst (fun i => ρ (i+1)) B 1).subst _) := .app hf (.direct hx)
      have same : push (ρ 0) (fun i => ρ (i+1)) = ρ := by funext i; cases i <;> rfl
      rw [inst_body, same] at this
      rwa [← inst_fresh, same] at this
    · rename_i f a; rw [inst_subst']; exact .app (f _ _ r) (a _ _ r)
    · rename_i t p a b; have b := b _ _ r; rw [inst_subst'] at b; exact .pair (t _ _ r) (p _ _ r) (a _ _ r) b
    · rename_i p; exact .fst (p _ _ r)
    · rename_i p; rw [inst_subst']; exact .snd (p _ _ r)
    · rename_i h; exact .unit h
    · rename_i h; exact .triv h
    · rename_i h; exact .empty h
    · rename_i t m; have m := m _ _ (P.under r); rw [inst_freshen] at m; exact .elimEmpty (t _ _ r) m
    · rename_i a x y; exact .id (a _ _ r) (x _ _ r) (y _ _ r)
    · rename_i a x; exact .refl (a _ _ r) (x _ _ r)
    · rename_i j _ _ p' m' b'
      cases j
      have m' : HasType D _ _ (.Sort _) := m' _ _ (P.under (P.under r))
      rw [inst_freshen, inst_freshen] at m'
      change HasType D (.Id ((Expr.shift _ 1 0).put (lifted ρ)) ((Expr.shift _ 1 0).put (lifted ρ)) (.Var 0) :: _) _ _ at m'
      rw [inst_under, inst_under] at m'
      exact .j (p' _ _ r) .intro m' (b' _ _ r)
    · rename_i a x y; exact .seq (a _ _ r) (x _ _ r) (y _ _ r)
    · rename_i a x; exact .srefl (a _ _ r) (x _ _ r)
    · rename_i h; exact .sempty h
    · rename_i t m; have m := m _ _ (P.under r); rw [inst_freshen] at m; exact .elimSEmpty (t _ _ r) m
    · rename_i a; exact .squash (a _ _ r)
    · rename_i a x; exact .mkSquash (a _ _ r) (x _ _ r)
    · rename_i p m b; have m := m _ _ (P.under r); have b := b _ _ r
      rw [inst_freshen] at m; rw [inst_squashBranch] at b; exact .elimSquash (p _ _ r) m b
    · rename_i p; exact .unsquashEmpty (p _ _ r)
    · exact .nat
    · exact .zero
    · rename_i n; exact .succ (n _ _ r)
    · exact .natLit
    · rename_i m b s n; have m := m _ _ (P.under r); have s := s _ _ r
      rw [inst_freshen] at m; rw [inst_natStep] at s; exact .elimNat m (b _ _ r) s (n _ _ r)
    · rename_i h; exact .nil (h _ _ r)
    · rename_i h e p; exact .back (h _ _ r) (e _ _ r) (p _ _ r)
    · rename_i h e p; exact .link (h _ _ r) (e _ _ r) (p _ _ r)
    · rename_i s; exact .compute (s.put c ρ)
    · rename_i p q; exact .change (p _ _ r) (q _ _ r)
    · exact .unit
    · exact .empty
    · exact .sempty
    · exact .seqProof
    · exact .packed
    · rename_i p; have p := p _ _ (P.under r); rw [inst_freshen, inst_freshen, one] at p; exact .piEta p
    · rename_i p q; have q := q _ _ r; rw [inst_subst'] at q; exact .sigmaEta (p _ _ r) q
    · exact .litZero
    · exact .litSucc
    · rename_i p q; have q := q _ _ (P.under r); simp only [one] at q; exact .pi (p _ _ r) q
    · rename_i p q; have q := q _ _ (P.under r); simp only [one] at q; exact .sigma (p _ _ r) q
    · rename_i a x y; exact .id (a _ _ r) (x _ _ r) (y _ _ r)
    · rename_i a x y; exact .seq (a _ _ r) (x _ _ r) (y _ _ r)
    · rename_i a; exact .squash (a _ _ r)
    · rename_i a; exact .succ (a _ _ r)
    · rename_i p; exact .fst (p _ _ r)
    · rename_i p; rw [inst_subst']; exact .snd (p _ _ r)
    · rename_i f a; rw [inst_subst']; exact .app (f _ _ r) (a _ _ r)
    · rename_i a x; exact .refl (a _ _ r) (x _ _ r)
    · rename_i m x; exact .elimEmpty (m _ _ r) (x _ _ r)
    · rename_i m x; exact .elimSEmpty (m _ _ r) (x _ _ r)
    · rename_i m p b; exact .j (m _ _ r) (p _ _ r) (b _ _ r)
    · rename_i m b s n; have s := s _ _ r; rw [inst_natStep] at s; exact .elimNat (m _ _ r) (b _ _ r) s (n _ _ r)
    · rename_i fs _ _ _ F i t s _ all
      refine .struct (fun i => (F i).put ρ) i (by rw [t]; exact inst_apps ..) (c.struct ρ s) fun i f h => ?_
      obtain ⟨g, eq, rfl⟩ := (by simpa using h : ∃ g, fs[i]? = some g ∧ g.put ρ = f)
      exact all i g eq _ _ r))

set_option hygiene true

theorem Terms.direct {Q} (P : Terms D Q) (c : D.Closed) (r : Q ρ G H) (t : Direct D G e A) : Direct D H (e.put ρ) (A.put ρ) := by
  refine (?_ : ∀ H ρ, Q ρ G H → Direct D H (e.put ρ) (A.put ρ)) H ρ r
  apply Direct.rec
    (motive_1 := fun G e A _ => ∀ H ρ, Q ρ G H → HasType D H (e.put ρ) (A.put ρ))
    (motive_2 := fun G e A _ => ∀ H ρ, Q ρ G H → Direct D H (e.put ρ) (A.put ρ))
    (motive_3 := fun G A x y _ => ∀ H ρ, Q ρ G H → Conv D H (A.put ρ) (x.put ρ) (y.put ρ))
    (motive_4 := fun G A x y _ => ∀ H ρ, Q ρ G H → Edge D H (A.put ρ) (x.put ρ) (y.put ρ)) (t := t)
  all_rules

theorem Terms.conv {Q} (P : Terms D Q) (c : D.Closed) (r : Q ρ G H) (t : Conv D G A x y) : Conv D H (A.put ρ) (x.put ρ) (y.put ρ) := by
  refine (?_ : ∀ H ρ, Q ρ G H → Conv D H (A.put ρ) (x.put ρ) (y.put ρ)) H ρ r
  apply Conv.rec
    (motive_1 := fun G e A _ => ∀ H ρ, Q ρ G H → HasType D H (e.put ρ) (A.put ρ))
    (motive_2 := fun G e A _ => ∀ H ρ, Q ρ G H → Direct D H (e.put ρ) (A.put ρ))
    (motive_3 := fun G A x y _ => ∀ H ρ, Q ρ G H → Conv D H (A.put ρ) (x.put ρ) (y.put ρ))
    (motive_4 := fun G A x y _ => ∀ H ρ, Q ρ G H → Edge D H (A.put ρ) (x.put ρ) (y.put ρ)) (t := t)
  all_rules

/-! ## Other names -/

/-- The same below a binder. -/
def next (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => ρ i + 1

theorem next_var (ρ : Nat → Nat) : (fun i => Expr.Var (next ρ i)) = lifted fun i => .Var (ρ i) := by funext i; cases i <;> rfl

theorem rename_next (ρ : Nat → Nat) (e : Expr) : e.rename (next ρ) = e.put (lifted fun i => .Var (ρ i)) :=
  congrArg (Expr.put · e) (next_var ρ)

theorem Renames.under {ρ : Nat → Nat} (r : Renames ρ G H) (A : Expr) :
    Renames (next ρ) (A :: G) (A.rename ρ :: H) := by
  rintro (_ | i) B h
  · cases h; exact ⟨_, rfl, by rw [rename_next]; exact (inst_under _ A).symm⟩
  · obtain ⟨C, l, e⟩ := r i B h
    refine ⟨C, l, ?_⟩
    change C.shift (ρ i + 1 + 1) 0 = _
    rw [← shift_shift, e, ← shift_shift _ (i+1) 1, rename_next, inst_under]

theorem names : Terms D fun σ G H => ∃ ρ, Renames ρ G H ∧ σ = fun i => .Var (ρ i) where
  term := by
    rintro _ _ _ i _ ⟨ρ, r, rfl⟩ h
    obtain ⟨B, l, e⟩ := r _ _ h
    have := Direct.var (D := D) l
    rwa [e] at this
  under := by
    rintro _ _ _ A ⟨ρ, r, rfl⟩
    exact ⟨_, r.under A, (next_var ρ).symm⟩
  tail := by
    rintro A _ _ _ ⟨ρ, r, rfl⟩
    refine ⟨fun i => ρ (i+1), fun i B h => ?_, rfl⟩
    obtain ⟨C, l, e⟩ := r (i+1) B h
    exact ⟨C, l, e.trans (by rw [← shift_shift, Expr.rename, Expr.put, inst_shift])⟩

theorem Direct.rename {ρ : Nat → Nat} (c : D.Closed) (r : Renames ρ G H) (t : Direct D G e A) : Direct D H (e.rename ρ) (A.rename ρ) :=
  names.direct c ⟨ρ, r, rfl⟩ t

theorem Conv.rename {ρ : Nat → Nat} (c : D.Closed) (r : Renames ρ G H) (t : Conv D G A x y) :
    Conv D H (A.rename ρ) (x.rename ρ) (y.rename ρ) := names.conv c ⟨ρ, r, rfl⟩ t

theorem HasType.rename {ρ : Nat → Nat} (c : D.Closed) (r : Renames ρ G H) (t : HasType D G e A) : HasType D H (e.rename ρ) (A.rename ρ) :=
  ((Conv.nil t).rename c r).left

/-! ## Terms for the variables -/

theorem shift_rename (e : Expr) (n : Nat) : e.shift n 0 = e.rename (· + n) := by
  unfold Expr.shift Expr.rename Expr.put inst
  congr 1; funext c i
  split
  · rfl
  · simp only [Expr.shift, Expr.mapVars, Nat.not_lt_zero, if_false]; congr 1; omega

theorem Direct.shift (c : D.Closed) (B : Expr) (t : Direct D G e A) : Direct D (B :: G) (e.shift 1 0) (A.shift 1 0) := by
  rw [shift_rename, shift_rename]
  exact t.rename c fun i C h => ⟨C, h, by rw [← shift_shift, shift_rename _ 1]⟩

/-- `ρ` has a term of `H` for each variable of `G`. -/
def Puts (D : Signature) (ρ : Env) (G H : Ctx) : Prop :=
  ∀ i A, G[i]? = some A → Direct D H (ρ i) ((A.shift (i+1) 0).put ρ)

theorem puts (c : D.Closed) : Terms D (Puts D) where
  term r h := r _ _ h
  under {A ρ G H} r i B h := by
    cases i with
    | zero => cases h; rw [inst_under]; exact .var rfl
    | succ i => rw [← shift_shift _ (i+1) 1, inst_under]; exact (r i B h).shift c _
  tail {A ρ G H} r i B h := by
    have := r (i+1) B h
    rwa [← shift_shift, Expr.put, inst_shift] at this

theorem Conv.put (c : D.Closed) (r : Puts D ρ G H) (t : Conv D G A x y) : Conv D H (A.put ρ) (x.put ρ) (y.put ρ) :=
  (puts c).conv c r t

/-! ## Signatures that have what this needs -/

namespace Nominal
open Model (own own_at)
variable {ρ : Env} {d n : Nat}

/-- Each type of a telescope has only the variables before it, `n` of them before the first. -/
def Scopes (n : Nat) : List Expr → Prop
  | [] => True
  | t :: ts => t.looseBvars ≤ n ∧ Scopes (n+1) ts

/-- The same for what the recursor reads in a recursive field. -/
def FieldScope (n : Nat) : FieldDecl → Prop
  | .Plain _ => True
  | .Rec _ ts is => Scopes n ts ∧ ∀ i ∈ is, i.looseBvars ≤ n + ts.length

def FieldScopes (n : Nat) : List Field → Prop
  | [] => True
  | f :: fs => FieldScope n f.1 ∧ FieldScopes (n+1) fs

theorem spine_apps (c : Nat) (ls : List Level) (as : List Expr) : (apps (.Const c ls) as).spine = (.Const c ls, as) := by
  rw [← as.reverse_reverse]
  induction as.reverse with
  | nil => rfl
  | cons a as ih => rw [List.reverse_cons, apps_snoc, Expr.spine, ih]

theorem put_spine {e : Expr} {c : Nat} {ls : List Level} {as : List Expr} (h : e.spine = (.Const c ls, as)) :
    (e.put ρ).spine = (.Const c ls, as.map (.put ρ)) := by
  have := apps_spine e
  rw [h] at this
  rw [← this, Expr.put, inst_apps]; exact spine_apps ..

/-- Two maps of the variables one after the other. -/
theorem mapVars_mapVars {f g h : Nat → Nat → Expr} {n : Nat} (eq : ∀ c i, i < n + c → (f c i).mapVars g c = h c i)
    (t : Expr) (c : Nat) (s : t.Scoped (n + c)) : (t.mapVars f c).mapVars g c = t.mapVars h c := by
  induction t generalizing c with
  | Var i => exact eq c i s
  | Pi _ _ a b | Lam _ _ a b | Sigma _ _ a b => simp only [Expr.mapVars, a c s.1, b (c+1) s.2]
  | App _ _ a b | Refl _ _ a b | SRefl _ _ a b | MkSquash _ _ a b | ElimEmpty _ _ a b | ElimSEmpty _ _ a b =>
    simp only [Expr.mapVars, a c s.1, b c s.2]
  | Pair _ _ _ a b d | Id _ _ _ a b d | SEq _ _ _ a b d | J _ _ _ a b d | ElimSquash _ _ _ a b d =>
    simp only [Expr.mapVars, a c s.1, b c s.2.1, d c s.2.2]
  | Fst _ a | Snd _ a | Succ _ a | Squash _ a | UnsquashEmpty _ a => simp only [Expr.mapVars, a c s]
  | ElimNat _ _ _ _ a b d e => simp only [Expr.mapVars, a c s.1, b c s.2.1, d c s.2.2.1, e c s.2.2.2]
  | _ => rfl

/-- Replacing all variables that a term has, below `c` binders. -/
theorem inst_replace (ρ : Env) (t : Expr) (as : List Expr) (c : Nat) (h : t.looseBvars ≤ as.length + c) :
    inst ρ (t.replace as 0 c) c = t.replace (as.map (inst ρ · 0)) 0 c := by
  refine mapVars_mapVars (fun c i lt => ?_) t c ((Expr.looseBvars_sound ..).mp h)
  split
  · simp only [Expr.mapVars, if_pos ‹_›]
  · rw [dif_pos (by omega), dif_pos (by rw [List.length_map]; omega)]
    have := weaken ρ (as[as.length - 1 - (i-c)]'(by omega)) 0 c
    rw [Nat.zero_add] at this
    simpa [inst] using this

theorem inst_lams (ρ : Env) (ts : List Expr) (e : Expr) (d : Nat) :
    inst ρ (lams ts e) d = lams (ts.mapIdx fun i t => inst ρ t (d+i)) (inst ρ e (d + ts.length)) := by
  induction ts generalizing d with
  | nil => rfl
  | cons t ts ih =>
    change Expr.Lam (inst ρ t d) (inst ρ (lams ts e) (d+1)) = _
    rw [ih]
    simp [lams, List.mapIdx_cons, Nat.add_assoc, Nat.add_comm 1]

theorem inst_replaceTele (ρ : Env) (as : List Expr) {c : Nat} {ts : List Expr} (h : Scopes (as.length + c) ts) :
    (replaceTele as c ts).mapIdx (fun i t => inst ρ t (c+i)) = replaceTele (as.map (inst ρ · 0)) c ts := by
  induction ts generalizing c with
  | nil => rfl
  | cons t ts ih =>
    simp only [replaceTele, List.mapIdx_cons, Nat.add_zero, inst_replace ρ t as c h.1, List.cons.injEq, true_and]
    rw [← ih h.2]
    simp only [Nat.add_assoc, Nat.add_comm 1]

theorem length_replaceTele (as : List Expr) (c : Nat) (ts : List Expr) : (replaceTele as c ts).length = ts.length := by
  induction ts generalizing c <;> simp_all [replaceTele]

theorem inst_slots (ρ : Env) (n : Nat) : (slots n 0 n).map (inst ρ · n) = slots n 0 n := by
  simp only [slots, List.map_map]
  apply List.map_congr_left
  intro i h
  have := List.mem_range.mp h
  simp only [Function.comp_apply, inst, Expr.mapVars, if_pos (show n - 1 - (0 + i) < n by omega)]

theorem put_recursive (ρ : Env) {ts is as : List Expr} (f x : Expr)
    (t : Scopes as.length ts) (i : ∀ i ∈ is, i.looseBvars ≤ as.length + ts.length) :
    (recursive ts is as f x).put ρ = recursive ts is (as.map (.put ρ)) (f.put ρ) (x.put ρ) := by
  have up (e : Expr) := weaken ρ e 0 ts.length
  simp only [Nat.zero_add] at up
  have idx := inst_replaceTele ρ as (c := 0) t
  rw [Expr.put, recursive, inst_lams, length_replaceTele, Nat.zero_add, idx]
  rw [show ∀ (r : Env) a b n, inst r (.App a b) n = .App (inst r a n) (inst r b n) from fun _ _ _ _ => rfl]
  rw [inst_apps, inst_apps, inst_slots, up, up, List.map_map]
  simp only [recursive]
  congr 3
  apply List.map_congr_left
  intro e h
  exact inst_replace ρ e as _ (i e h)

theorem put_getD (vs : List Expr) (i : Nat) : (vs.map (.put ρ)).getD i .Zero = (vs.getD i .Zero).put ρ := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases vs[i]? <;> rfl

theorem recFields_scope {r : Nat} {fs : List Field} (h : FieldScopes (n+r) fs) {f : RecField} (m : f ∈ recFields r fs) :
    f.slot < r + fs.length ∧ Scopes (n + f.slot) f.tele ∧ ∀ i ∈ f.indices, i.looseBvars ≤ n + f.slot + f.tele.length := by
  induction fs generalizing r with
  | nil => cases m
  | cons g fs ih =>
    obtain ⟨g | ⟨j, ts, is⟩, u⟩ := g
    · have ⟨a, b⟩ := ih h.2 m
      exact ⟨by simp only [List.length_cons]; omega, b⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨by simp only [List.length_cons]; omega, h.1.1, h.1.2⟩
      · have ⟨a, b⟩ := ih h.2 m
        exact ⟨by simp only [List.length_cons]; omega, b⟩

/-! Putting in levels keeps the variables. -/

theorem loose_levels (σ : Nat → Level) (e : Expr) : (e.substLevel σ).looseBvars = e.looseBvars := by
  induction e <;> simp only [Expr.substLevel, Expr.looseBvars, *]

theorem Scopes.levels (σ : Nat → Level) {ts : List Expr} (h : Scopes n ts) : Scopes n (ts.map (.substLevel σ)) := by
  induction ts generalizing n with
  | nil => trivial
  | cons t ts ih => exact ⟨by rw [loose_levels]; exact h.1, ih h.2⟩

theorem FieldScope.levels (σ : Nat → Level) {f : FieldDecl} (h : FieldScope n f) : FieldScope n (f.substLevel σ) := by
  cases f with
  | Plain => trivial
  | Rec =>
    refine ⟨h.1.levels σ, fun i m => ?_⟩
    obtain ⟨_, m', rfl⟩ := List.mem_map.mp m
    rw [loose_levels, List.length_map]; exact h.2 _ m'

theorem FieldScopes.levels (σ : Nat → Level) {fs : List Field} (h : FieldScopes n fs) :
    FieldScopes n (fs.map fun f => (f.1.substLevel σ, f.2.subst σ)) := by
  induction fs generalizing n with
  | nil => trivial
  | cons f fs ih => exact ⟨h.1.levels σ, ih h.2⟩

def IndBlock.Scoped (b : IndBlock) : Prop := ∀ c ∈ b.allCtors, FieldScopes b.params.length c.2.fields
def CoIndDecl.Scoped (d : CoIndDecl) : Prop := ∀ f ∈ d.fields, FieldScope (d.params.length + d.indices.length) f.1

/-- The types that a declaration adds are closed. It is enough to look at them at the levels that it has itself. -/
def Added.Types (a : Added) : Prop := ∀ i < a.count, (a.ty i (own (a.arity i))).looseBvars = 0

structure Added.Closed (a : Added) : Prop where
  type : a.Types
  rule : ∀ (ρ : Env) {i ls args x b}, a.rule i ls args x = some b →
    a.rule i ls (args.map (.put ρ)) (x.put ρ) = some (b.put ρ)
  struct : ∀ (ρ : Env) {i ls ps fs}, a.struct i ls ps = some fs →
    a.struct i ls (ps.map (.put ρ)) = some (fs.map (.put ρ))

theorem put_iota (b : IndBlock) (h : b.Scoped) {base levels i : Nat} {us : List Level} {args : List Expr} {x r : Expr}
    (e : b.iota base levels i us args x = some r) :
    b.iota base levels i us (args.map (.put ρ)) (x.put ρ) = some (r.put ρ) := by
  simp only [IndBlock.iota] at e ⊢
  generalize hs : x.spine = s at e
  obtain ⟨f, vals⟩ := s
  cases f with
  | Const c ls =>
    rw [put_spine hs]
    simp only [show b.inst ls = b.substLevel (at' ls) from rfl,
      IndBlock.levels_ctors, List.getElem?_map] at e ⊢
    cases hc : b.allCtors[c - (base + b.members.length)]? with
    | none => rw [hc] at e; cases e
    | some cd =>
      rw [hc] at e
      cases hm : args[b.params.length + b.members.length + (c - (base + b.members.length))]? with
      | none => rw [hm] at e; cases e
      | some minor =>
        simp only [hm, Option.map_some'] at e ⊢
        split at e
        case isFalse => cases e
        rename_i cond
        rw [if_pos (by simpa using cond)]
        cases e
        have scope := (h cd (List.mem_of_getElem? hc)).levels (at' ls)
        congr 1
        rw [show Expr.put ρ (apps _ _) = _ from inst_apps .., List.map_append, List.map_drop, List.map_map]
        congr 2
        apply List.map_congr_left
        intro f m
        have ⟨lt, t, i⟩ := recFields_scope (r := 0) scope m
        have len : (vals.take (b.params.length + f.slot)).length = b.params.length + f.slot := by
          have := cond.2.2.2
          simp only [CtorDecl.substLevel, List.length_map] at this lt
          rw [List.length_take]; omega
        refine Eq.trans ?_ (put_recursive ρ _ _ (by rw [len]; exact t) (by rw [len]; exact i)).symm
        rw [put_getD, List.map_take, show Expr.put ρ (apps _ _) = _ from inst_apps .., List.map_take]
        rfl
  | _ => cases e

theorem put_observe (d : CoIndDecl) (h : d.Scoped) {base levels i : Nat} {x r : Expr}
    (e : d.observe base levels i x = some r) : d.observe base levels i (x.put ρ) = some (r.put ρ) := by
  simp only [CoIndDecl.observe] at e ⊢
  generalize hs : x.spine = s at e
  obtain ⟨f, vals⟩ := s
  cases f with
  | Const c us =>
    rw [put_spine hs]
    dsimp only at e ⊢
    rw [show (d.inst (us.take levels)).fields = d.fields.map _ from rfl, List.getElem?_map] at e ⊢
    cases hf : d.fields[i]? with
    | none => rw [hf] at e; cases e
    | some f =>
      simp only [hf, Option.map_some'] at e ⊢
      split at e
      case isFalse => cases e
      rename_i cond
      rw [if_pos (by simpa using cond)]
      have scope := (h f (List.mem_of_getElem? hf)).levels (at' (us.take levels))
      have len : (vals.take d.params.length ++ (vals.drop (d.params.length + 1 + d.fields.length)).take d.indices.length).length
          = d.params.length + d.indices.length := by
        have := cond.2.2
        simp only [List.length_append, List.length_take, List.length_drop]; omega
      cases hg : f.1.substLevel (at' (us.take levels)) with
      | Plain =>
        rw [hg] at e; cases e
        simp only [put_getD, ← List.map_drop]
        exact congrArg some (inst_apps ..).symm
      | Rec j ts is =>
        rw [hg] at e scope; cases e
        simp only [put_getD, ← List.map_drop, ← List.map_take, ← List.map_append]
        rw [put_recursive ρ _ _ (len ▸ scope.1) (len ▸ scope.2)]
        simp only [Expr.put, inst_apps]
        rfl
  | _ => cases e

theorem put_project (b : IndBlock) {base levels i : Nat} {x r : Expr}
    (e : b.project base levels i x = some r) : b.project base levels i (x.put ρ) = some (r.put ρ) := by
  simp only [IndBlock.project] at e ⊢
  generalize hs : x.spine = s at e
  obtain ⟨f, vals⟩ := s
  cases f with
  | Const c us =>
    rw [put_spine hs]
    dsimp only at e ⊢
    split at e
    case isFalse => cases e
    rename_i cond
    rw [if_pos (by simpa using cond), List.getElem?_map, e]; rfl
  | _ => cases e

theorem IndBlock.added_closed (b : IndBlock) (h : b.Scoped) {base k : Nat}
    (t : (b.added base k).Types) :
    (b.added base k).Closed where
  type := t
  rule _ := put_iota b h
  struct _ _ _ _ _ e := nomatch e

theorem IndBlock.struct_closed (b : IndBlock) {base k : Nat}
    (t : (b.structAdded base k).Types) :
    (b.structAdded base k).Closed where
  type := t
  rule _ := put_project b
  struct ρ i ls ps fs e := by
    simp only [IndBlock.structAdded] at e ⊢
    split at e
    case isFalse => cases e
    rename_i cond
    rw [if_pos (by simpa using cond)]
    cases e
    simp only [projections, List.map_map]
    exact congrArg some (List.map_congr_left fun j _ => (inst_apps ρ (.Const (base + 2 + j) ls) ps 0).symm)

theorem CoIndDecl.added_closed (d : CoIndDecl) (h : d.Scoped) {base k : Nat}
    (t : (d.added base k).Types) :
    (d.added base k).Closed where
  type := t
  rule _ := put_observe d h
  struct _ _ _ _ _ e := nomatch e

end Nominal

open Nominal
open Model (own own_at declare instantiate)

theorem at_canonical {ls : List Level} (h : ∀ l ∈ ls, l.Canonical) (i : Nat) : (at' ls i).Canonical := by
  rw [at']
  cases e : ls[i]? with
  | none => exact ⟨.nil, nofun⟩
  | some l => exact h l (List.mem_of_getElem? e)

theorem Signature.Closed.extend {n : Nat} {a : Added} (c : D.Closed) (nat : a.Natural) (h : a.Closed) :
    (D.extend n a).Closed where
  type {i ls} ar can := by
    simp only [Signature.extend] at ar ⊢
    split at ar
    · rename_i lt
      rw [if_pos lt, ← own_at (Option.some.inj ar).symm can, ← nat.ty (at_canonical can), loose_levels]
      exact h.type _ (by omega)
    · rename_i lt
      rw [if_neg lt]; exact c.type ar can
  body {i ls e} ar can b := by
    simp only [Signature.extend] at ar b
    split at b
    · cases b
    · rename_i lt
      rw [if_neg lt] at ar; exact c.body ar can b
  rule ρ {i ls args a b} := by
    simp only [Signature.extend]; split
    · exact h.rule ρ
    · exact c.rule ρ
  struct ρ {i ls ps fs} := by
    simp only [Signature.extend]; split
    · exact h.struct ρ
    · exact c.struct ρ

theorem Signature.Closed.declare {n k : Nat} {t e : Expr} (c : D.Closed) (ht : t.looseBvars = 0) (he : e.looseBvars = 0)
    (reducible : Bool) :
    (declare D n k (instantiate t) fun ls => if reducible then some (instantiate e ls) else none).Closed where
  type {i ls} ar can := by
    simp only [Model.declare] at ar ⊢
    split at ar
    · rename_i eq; rw [if_pos eq, instantiate, loose_levels, ht]
    · rename_i ne; rw [if_neg ne]; exact c.type ar can
  body {i ls b} ar can h := by
    simp only [Model.declare] at ar h
    split at ar
    · rename_i eq; rw [if_pos eq] at h; split at h
      · cases h; rw [instantiate, loose_levels, he]
      · cases h
    · rename_i ne; rw [if_neg ne] at h; exact c.body ar can h
  rule := c.rule
  struct ρ {i ls ps fs} := by
    simp only [Model.declare]; split
    · exact nofun
    · exact c.struct ρ

/-! The levels in scope don't matter, nor which instances are in use. -/

theorem Signature.Closed.params (c : D.Closed) (k : Nat) : (D.params k).Closed := ⟨c.type, c.body, c.rule, c.struct⟩

theorem Signature.Closed.usable (c : D.Closed) (use : Nat → List Level → Prop) : { D with usable := use }.Closed :=
  ⟨c.type, c.body, c.rule, c.struct⟩

namespace Nominal

/-! ## The same as decisions -/

instance decideScopes : {n : Nat} → {ts : List Expr} → Decidable (Scopes n ts)
  | _, [] => .isTrue trivial
  | _, _ :: _ => @instDecidableAnd _ _ _ decideScopes

instance {n : Nat} : {f : FieldDecl} → Decidable (FieldScope n f)
  | .Plain _ => .isTrue trivial
  | .Rec .. => by unfold FieldScope; infer_instance

instance decideFields : {n : Nat} → {fs : List Field} → Decidable (FieldScopes n fs)
  | _, [] => .isTrue trivial
  | _, _ :: _ => @instDecidableAnd _ _ _ decideFields

instance {b : IndBlock} : Decidable b.Scoped := by unfold IndBlock.Scoped; infer_instance
instance {d : CoIndDecl} : Decidable d.Scoped := by unfold CoIndDecl.Scoped; infer_instance
instance {a : Added} : Decidable a.Types := by unfold Added.Types; infer_instance

end Nominal

end K1
