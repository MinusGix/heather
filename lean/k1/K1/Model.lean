import K1.Conv
import K1.Nominal
import K1.Sets

namespace K1

/-- Global lookup commutes with substitution on legal instances. A global-free
source (all arities absent) makes the lookup obligations vacuous. -/
structure LevelSubst (D E : Signature) (σ : Nat → Level) : Prop where
  valid : ∀ i, Valid E (σ i)
  inst : ∀ {i ls}, InstanceOf D i ls → InstanceOf E i (ls.map (·.subst σ))
  typeAt : ∀ {i ls}, InstanceOf D i ls →
    (D.typeAt i ls).substLevel σ = E.typeAt i (ls.map (·.subst σ))
  bodyAt : ∀ {i ls e}, InstanceOf D i ls → D.bodyAt i ls = some e →
    E.bodyAt i (ls.map (·.subst σ)) = some (e.substLevel σ)
  bodyNone : ∀ {i ls}, InstanceOf D i ls → D.bodyAt i ls = none →
    E.bodyAt i (ls.map (·.subst σ)) = none
  target : ∀ {i n}, D.target i = some n → E.target i = some n
  rule : ∀ {i ls args a b}, InstanceOf D i ls → D.rule i ls args a = some b →
    E.rule i (ls.map (·.subst σ)) (args.map (Expr.substLevel σ)) (a.substLevel σ) =
      some (b.substLevel σ)
  struct : ∀ {i ls ps fs}, InstanceOf D i ls → D.struct i ls ps = some fs →
    E.struct i (ls.map (·.subst σ)) (ps.map (Expr.substLevel σ)) =
      some (fs.map (Expr.substLevel σ))

variable {D E : Signature} {σ : Nat → Level} {G : Ctx} {A x y : Expr}

theorem LevelSubst.ok (h : LevelSubst D E σ) (u : Level) : Valid E (u.subst σ) :=
  ⟨u.canonical_subst (fun i => (h.valid i).1), u.subst_bound (fun i => (h.valid i).2)⟩

private theorem LevelSubst.succ (h : LevelSubst D E σ) (u : Level) :
    u.succ.subst σ = (u.subst σ).succ := by
  apply (Level.eq_iff_eval (h.ok _).1 (Level.canonical_succ (h.ok _).1)).mpr
  intro v
  simp only [Level.eval_subst, Level.eval_succ]

private theorem LevelSubst.max (h : LevelSubst D E σ) (u v : Level) :
    (u.max v).subst σ = (u.subst σ).max (v.subst σ) := by
  apply (Level.eq_iff_eval (h.ok _).1 (Level.canonical_max (h.ok _).1 (h.ok _).1)).mpr
  intro w
  simp only [Level.eval_subst, Level.eval_max]

private theorem levels_map (σ : Nat → Level) (e : Expr) (c : Nat) (f g : Nat → Nat → Expr)
    (h : ∀ d i, (f d i).substLevel σ = g d i) :
    (e.mapVars f c).substLevel σ = (e.substLevel σ).mapVars g c := by
  induction e generalizing c <;> simp only [Expr.mapVars, Expr.substLevel, *]

theorem levels_shift (σ : Nat → Level) (e : Expr) (n c : Nat) :
    (e.shift n c).substLevel σ = (e.substLevel σ).shift n c := by
  apply levels_map
  intro d i
  split <;> rfl

theorem levels_subst (σ : Nat → Level) (e a : Expr) :
    (e.subst [a]).substLevel σ = (e.substLevel σ).subst [a.substLevel σ] := by
  apply levels_map
  intro d i
  simp only [List.length_cons, List.length_nil]
  split
  · rfl
  split
  · simp [levels_shift]
  · rfl

theorem levels_apps (σ : Nat → Level) (f : Expr) (as : List Expr) :
    (apps f as).substLevel σ = apps (f.substLevel σ) (as.map (Expr.substLevel σ)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.App f a)

theorem Step.substLevel (t : Step D x y) (h : LevelSubst D E σ) :
    Step E (x.substLevel σ) (y.substLevel σ) := by
  induction t with
  | delta hi hb => exact .delta (h.inst hi) (h.bodyAt hi hb)
  | beta => rw [levels_subst]; exact .beta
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
    exact .rule (h.inst i) (h.bodyNone i b) (by simpa using h.target t) (levels_apps ..) (h.rule i r)

theorem levels_fresh (σ : Nat → Level) (e : Expr) :
    (fresh e).substLevel σ = fresh (e.substLevel σ) := by
  simp only [fresh, Expr.substLevel, levels_shift]

theorem levels_branch (σ : Nat → Level) (a m : Expr) :
    (squashBranch a m).substLevel σ = squashBranch (a.substLevel σ) (m.substLevel σ) := by
  simp only [squashBranch, Expr.substLevel, levels_shift]

theorem levels_natStep (σ : Nat → Level) (m : Expr) :
    (natStep m).substLevel σ = natStep (m.substLevel σ) := by
  simp only [natStep, Expr.substLevel, levels_shift, levels_fresh]

theorem levels_scope {H : Ctx} (σ : Nat → Level) (j : JScope G A x H) :
    JScope (G.map (Expr.substLevel σ)) (A.substLevel σ) (x.substLevel σ)
      (H.map (Expr.substLevel σ)) := by
  cases j
  simp only [List.map_cons, Expr.substLevel, levels_shift]
  exact .intro

set_option maxHeartbeats 2000000 in
theorem Conv.substLevel (t : Conv D G A x y) (h : LevelSubst D E σ) :
    Conv E (G.map (Expr.substLevel σ)) (A.substLevel σ) (x.substLevel σ) (y.substLevel σ) := by
  let L := Expr.substLevel σ
  apply Conv.rec
    (motive_1 := fun g e a _ => HasType E (g.map L) (L e) (L a))
    (motive_2 := fun g e a _ => Direct E (g.map L) (L e) (L a))
    (motive_3 := fun g a e b _ => Conv E (g.map L) (L a) (L e) (L b))
    (motive_4 := fun g a e b _ => Edge E (g.map L) (L a) (L e) (L b)) (t := t)
  all_goals
    intros
    simp only [L, levels_subst, levels_shift, levels_fresh, levels_branch, levels_natStep,
      Expr.substLevel, h.succ, h.max, List.map_cons] at *
  · rename_i a; exact .direct a
  · rename_i a b; exact .change a b
  · rename_i lookup
    apply Direct.var
    rw [List.getElem?_map, lookup]
    rfl
  · rename_i hi
    rw [h.typeAt hi]
    exact .const (h.inst hi)
  · exact .sort (h.ok _)
  · rename_i a b; exact .pi a b
  · rename_i a b; exact .sigma a b
  · rename_i a b; exact .lam a b
  · rename_i a; exact .freshApp a
  · rename_i a b; exact .app a b
  · rename_i a b c d; exact .pair a b c d
  · rename_i a; exact .fst a
  · rename_i a; exact .snd a
  · exact .unit (h.ok _)
  · exact .triv (h.ok _)
  · exact .empty (h.ok _)
  · rename_i a b; exact .elimEmpty a b
  · rename_i a b c; exact .id a b c
  · rename_i a b; exact .refl a b
  · rename_i _ j _ _ path base motive
    exact .j path (levels_scope σ j) motive base
  · rename_i a b c; exact .seq a b c
  · rename_i a b; exact .srefl a b
  · exact .sempty (h.ok _)
  · rename_i a b; exact .elimSEmpty a b
  · rename_i a; exact .squash a
  · rename_i a b; exact .mkSquash a b
  · rename_i a b c; exact .elimSquash a b c
  · rename_i a; exact .unsquashEmpty a
  · exact .nat
  · exact .zero
  · rename_i a; exact .succ a
  · exact .natLit
  · apply Direct.elimNat <;> assumption
  · rename_i a; exact .nil a
  · rename_i a b c; exact .back a b c
  · rename_i a b c; exact .link a b c
  · rename_i step
    exact .compute (step.substLevel h)
  · rename_i a b; exact .change a b
  · exact .unit
  · exact .empty
  · exact .sempty
  · exact .seqProof
  · exact .packed
  · rename_i a; exact .piEta a
  · rename_i a b; exact .sigmaEta a b
  · exact .litZero
  · exact .litSucc
  · rename_i a b; exact .pi a b
  · rename_i a b; exact .sigma a b
  · rename_i a b c; exact .id a b c
  · rename_i a b c; exact .seq a b c
  · rename_i a; exact .squash a
  · rename_i a; exact .succ a
  · rename_i a; exact .fst a
  · rename_i a; exact .snd a
  · rename_i a b; exact .app a b
  · rename_i a b; exact .refl a b
  · rename_i a b; exact .elimEmpty a b
  · rename_i a b; exact .elimSEmpty a b
  · rename_i a b c; exact .j a b c
  · apply Edge.elimNat <;> assumption
  · rename_i fs _ _ _ F hi t s _ ih
    subst t
    refine .struct (fun i => (F i).substLevel σ) (h.inst hi) (levels_apps ..) (h.struct hi s) fun i f e => ?_
    obtain ⟨g, eq, rfl⟩ := (by simpa using e : ∃ g, fs[i]? = some g ∧ g.substLevel σ = f)
    exact ih i g eq

theorem HasType.substLevel (t : HasType D G x A) (h : LevelSubst D E σ) :
    HasType E (G.map (Expr.substLevel σ)) (x.substLevel σ) (A.substLevel σ) :=
  ((Conv.nil t).substLevel h).left

end K1

namespace K1.Model

/- The bounded calculus at a fixed level assignment. The only
universe-producing successor rule stops at U₃. Other lookups saturate
at U₃, preserving max. Erasure below forgets these restrictions. -/
mutual
inductive HasType (ν : Nat → Nat) (D : Signature) : Ctx → Expr → Expr → Prop where
  | direct : Direct ν D G e A → HasType ν D G e A
  | change : Direct ν D G e A → Conv ν D G (.Sort u) A B → HasType ν D G e B

inductive Direct (ν : Nat → Nat) (D : Signature) : Ctx → Expr → Expr → Prop where
  | var : G[i]? = some A → Direct ν D G (.Var i) (A.shift (i+1) 0)
  | const : InstanceOf D i ls → Direct ν D G (.Const i ls) (D.typeAt i ls)
  | sort : Valid D u → u.eval ν ≤ 2 → Direct ν D G (.Sort u) (.Sort u.succ)
  | pi : HasType ν D G A (.Sort u) → HasType ν D (A :: G) B (.Sort v) →
      Direct ν D G (.Pi A B) (.Sort (u.max v))
  | sigma : HasType ν D G A (.Sort u) → HasType ν D (A :: G) B (.Sort v) →
      Direct ν D G (.Sigma A B) (.Sort (u.max v))
  | lam : HasType ν D G A (.Sort u) → HasType ν D (A :: G) b B →
      Direct ν D G (.Lam A b) (.Pi A B)
  /-- Binder form of application (weakening and applying to the newest variable). -/
  | freshApp : HasType ν D G f (.Pi A B) → Direct ν D (A :: G) (fresh f) B
  | app : HasType ν D G f (.Pi A B) → HasType ν D G a A → Direct ν D G (.App f a) (B.subst [a])
  | pair : HasType ν D G T (.Sort u) → Conv ν D G (.Sort u) T (.Sigma A B) →
      HasType ν D G a A → HasType ν D G b (B.subst [a]) → Direct ν D G (.Pair T a b) T
  | fst : HasType ν D G p (.Sigma A B) → Direct ν D G (.Fst p) A
  | snd : HasType ν D G p (.Sigma A B) → Direct ν D G (.Snd p) (B.subst [.Fst p])
  | unit : Valid D u → Direct ν D G (.Unit u) (.Sort u)
  | triv : Valid D u → Direct ν D G (.Triv u) (.Unit u)
  | empty : Valid D u → Direct ν D G (.Empty u) (.Sort u)
  | elimEmpty : HasType ν D G t (.Empty u) → HasType ν D (.Empty u :: G) (fresh m) (.Sort v) →
      Direct ν D G (.ElimEmpty m t) (.App m t)
  | id : HasType ν D G A (.Sort u) → HasType ν D G x A → HasType ν D G y A →
      Direct ν D G (.Id A x y) (.Sort u)
  | refl : HasType ν D G A (.Sort u) → HasType ν D G x A →
      Direct ν D G (.Refl A x) (.Id A x x)
  | j : HasType ν D G p (.Id A x y) → JScope G A x H →
      HasType ν D H (fresh (fresh m)) (.Sort v) →
      HasType ν D G b (.App (.App m x) (.Refl A x)) →
      Direct ν D G (.J m b p) (.App (.App m y) p)
  | seq : HasType ν D G A (.Sort u) → HasType ν D G x A → HasType ν D G y A →
      Direct ν D G (.SEq A x y) (.Sort u)
  | srefl : HasType ν D G A (.Sort u) → HasType ν D G x A →
      Direct ν D G (.SRefl A x) (.SEq A x x)
  | sempty : Valid D u → Direct ν D G (.SEmpty u) (.Sort u)
  | elimSEmpty : HasType ν D G t (.SEmpty u) → HasType ν D (.SEmpty u :: G) (fresh m) (.Sort v) →
      Direct ν D G (.ElimSEmpty m t) (.App m t)
  | squash : HasType ν D G A (.Sort u) → Direct ν D G (.Squash A) (.Sort u)
  | mkSquash : HasType ν D G A (.Sort u) → HasType ν D G a A →
      Direct ν D G (.MkSquash A a) (.Squash A)
  | elimSquash : HasType ν D G p (.Squash A) → HasType ν D (.Squash A :: G) (fresh m) (.Sort v) →
      HasType ν D G b (squashBranch A m) → Direct ν D G (.ElimSquash m b p) (.Squash (.App m p))
  | unsquashEmpty : HasType ν D G p (.Squash (.Empty u)) →
      Direct ν D G (.UnsquashEmpty p) (.Empty u)
  | nat : Direct ν D G .Nat (.Sort .zero)
  | zero : Direct ν D G .Zero .Nat
  | succ : HasType ν D G n .Nat → Direct ν D G (.Succ n) .Nat
  | natLit : Direct ν D G (.NatLit n) .Nat
  | elimNat : HasType ν D (.Nat :: G) (fresh m) (.Sort v) → HasType ν D G b (.App m .Zero) →
      HasType ν D G s (natStep m) → HasType ν D G n .Nat → Direct ν D G (.ElimNat m b s n) (.App m n)

/-- Finite paths. A link can traverse an elementary comparison either way.
The index order is signature, context, common type, left, right. -/
inductive Conv (ν : Nat → Nat) (D : Signature) : Ctx → Expr → Expr → Expr → Prop where
  | nil : HasType ν D G a A → Conv ν D G A a a
  | back : HasType ν D G a A → Edge ν D G A b a →
      Conv ν D G A b c → Conv ν D G A a c
  | link : HasType ν D G a A → Edge ν D G A a b →
      Conv ν D G A b c → Conv ν D G A a c

/-- Elementary comparisons. Only a typed link admits them to conversion. -/
inductive Edge (ν : Nat → Nat) (D : Signature) : Ctx → Expr → Expr → Expr → Prop where
  | compute : Step D a b → Edge ν D G T a b
  | change : Conv ν D G (.Sort u) A B → Conv ν D G A x y → Edge ν D G B x y
  | unit : Edge ν D G (.Unit u) x y
  | empty : Edge ν D G (.Empty u) x y
  | sempty : Edge ν D G (.SEmpty u) x y
  | seqProof : Edge ν D G (.SEq A a b) x y
  | packed : Edge ν D G (.Squash A) x y
  | piEta : Conv ν D (A :: G) B (fresh f) (fresh g) → Edge ν D G (.Pi A B) f g
  | sigmaEta : Conv ν D G A (.Fst p) (.Fst q) →
      Conv ν D G (B.subst [.Fst p]) (.Snd p) (.Snd q) → Edge ν D G (.Sigma A B) p q
  | litZero : Edge ν D G .Nat (.NatLit 0) .Zero
  | litSucc : Edge ν D G .Nat (.NatLit (n+1)) (.Succ (.NatLit n))
  | pi : Conv ν D G (.Sort u) A C → Conv ν D (A :: G) (.Sort v) B E →
      Edge ν D G (.Sort (u.max v)) (.Pi A B) (.Pi C E)
  | sigma : Conv ν D G (.Sort u) A C → Conv ν D (A :: G) (.Sort v) B E →
      Edge ν D G (.Sort (u.max v)) (.Sigma A B) (.Sigma C E)
  | id : Conv ν D G (.Sort u) A C → Conv ν D G A x z → Conv ν D G A y w →
      Edge ν D G (.Sort u) (.Id A x y) (.Id C z w)
  | seq : Conv ν D G (.Sort u) A C → Conv ν D G A x z → Conv ν D G A y w →
      Edge ν D G (.Sort u) (.SEq A x y) (.SEq C z w)
  | squash : Conv ν D G (.Sort u) A C → Edge ν D G (.Sort u) (.Squash A) (.Squash C)
  | succ : Conv ν D G .Nat x y → Edge ν D G .Nat (.Succ x) (.Succ y)
  | fst : Conv ν D G (.Sigma A B) p q → Edge ν D G A (.Fst p) (.Fst q)
  | snd : Conv ν D G (.Sigma A B) p q → Edge ν D G (B.subst [.Fst p]) (.Snd p) (.Snd q)
  | app : Conv ν D G (.Pi A B) f g → Conv ν D G A x y →
      Edge ν D G (B.subst [x]) (.App f x) (.App g y)
  | refl : Conv ν D G (.Sort u) A C → Conv ν D G A x y →
      Edge ν D G (.Id A x x) (.Refl A x) (.Refl C y)
  | elimEmpty : Conv ν D G F m n → Conv ν D G (.Empty u) x y →
      Edge ν D G (.App m x) (.ElimEmpty m x) (.ElimEmpty n y)
  | elimSEmpty : Conv ν D G F m n → Conv ν D G (.SEmpty u) x y →
      Edge ν D G (.App m x) (.ElimSEmpty m x) (.ElimSEmpty n y)
  | j : Conv ν D G F m n → Conv ν D G (.Id A x y) p q →
      Conv ν D G (.App (.App m x) (.Refl A x)) b c →
      Edge ν D G (.App (.App m y) p) (.J m b p) (.J n c q)
  | elimNat : Conv ν D G F m n → Conv ν D G (.App m .Zero) b c →
      Conv ν D G (natStep m) s r → Conv ν D G .Nat x y →
      Edge ν D G (.App m x) (.ElimNat m b s x) (.ElimNat n c r y)
  | struct (F : Nat → Expr) : InstanceOf D i ls → T = apps (.Const i ls) ps →
      D.struct i ls ps = some fs →
      (∀ i f, fs[i]? = some f → Conv ν D G (F i) (.App f x) (.App f y)) → Edge ν D G T x y
end

variable {ν : Nat → Nat} {D : Signature} {G : Ctx} {A x y : Expr}

set_option maxHeartbeats 1000000 in
theorem Conv.erase (h : Conv ν D G A x y) : K1.Conv D G A x y := by
  apply Conv.rec
    (motive_1 := fun g e t _ => K1.HasType D g e t)
    (motive_2 := fun g e t _ => K1.Direct D g e t)
    (motive_3 := fun g t a b _ => K1.Conv D g t a b)
    (motive_4 := fun g t a b _ => K1.Edge D g t a b) (t := h)
  · intros; apply K1.HasType.direct <;> assumption
  · intros; apply K1.HasType.change <;> assumption
  · intros; apply K1.Direct.var <;> assumption
  · intros; apply K1.Direct.const <;> assumption
  · intros; apply K1.Direct.sort <;> assumption
  · intros; apply K1.Direct.pi <;> assumption
  · intros; apply K1.Direct.sigma <;> assumption
  · intros; apply K1.Direct.lam <;> assumption
  · intros; apply K1.Direct.freshApp <;> assumption
  · intros; apply K1.Direct.app <;> assumption
  · intros; apply K1.Direct.pair <;> assumption
  · intros; apply K1.Direct.fst <;> assumption
  · intros; apply K1.Direct.snd <;> assumption
  · intros; apply K1.Direct.unit <;> assumption
  · intros; apply K1.Direct.triv <;> assumption
  · intros; apply K1.Direct.empty <;> assumption
  · intros; apply K1.Direct.elimEmpty <;> assumption
  · intros; apply K1.Direct.id <;> assumption
  · intros; apply K1.Direct.refl <;> assumption
  · intros; apply K1.Direct.j <;> assumption
  · intros; apply K1.Direct.seq <;> assumption
  · intros; apply K1.Direct.srefl <;> assumption
  · intros; apply K1.Direct.sempty <;> assumption
  · intros; apply K1.Direct.elimSEmpty <;> assumption
  · intros; apply K1.Direct.squash <;> assumption
  · intros; apply K1.Direct.mkSquash <;> assumption
  · intros; apply K1.Direct.elimSquash <;> assumption
  · intros; apply K1.Direct.unsquashEmpty <;> assumption
  · intros; apply K1.Direct.nat <;> assumption
  · intros; apply K1.Direct.zero <;> assumption
  · intros; apply K1.Direct.succ <;> assumption
  · intros; apply K1.Direct.natLit <;> assumption
  · intros; apply K1.Direct.elimNat <;> assumption
  · intros; apply K1.Conv.nil <;> assumption
  · intros; apply K1.Conv.back <;> assumption
  · intros; apply K1.Conv.link <;> assumption
  · intros; apply K1.Edge.compute <;> assumption
  · intros; apply K1.Edge.change <;> assumption
  · intros; apply K1.Edge.unit <;> assumption
  · intros; apply K1.Edge.empty <;> assumption
  · intros; apply K1.Edge.sempty <;> assumption
  · intros; apply K1.Edge.seqProof <;> assumption
  · intros; apply K1.Edge.packed <;> assumption
  · intros; apply K1.Edge.piEta <;> assumption
  · intros; apply K1.Edge.sigmaEta <;> assumption
  · intros; apply K1.Edge.litZero <;> assumption
  · intros; apply K1.Edge.litSucc <;> assumption
  · intros; apply K1.Edge.pi <;> assumption
  · intros; apply K1.Edge.sigma <;> assumption
  · intros; apply K1.Edge.id <;> assumption
  · intros; apply K1.Edge.seq <;> assumption
  · intros; apply K1.Edge.squash <;> assumption
  · intros; apply K1.Edge.succ <;> assumption
  · intros; apply K1.Edge.fst <;> assumption
  · intros; apply K1.Edge.snd <;> assumption
  · intros; apply K1.Edge.app <;> assumption
  · intros; apply K1.Edge.refl <;> assumption
  · intros; apply K1.Edge.elimEmpty <;> assumption
  · intros; apply K1.Edge.elimSEmpty <;> assumption
  · intros; apply K1.Edge.j <;> assumption
  · intros; apply K1.Edge.elimNat <;> assumption
  · intros; apply K1.Edge.struct <;> assumption

theorem HasType.erase (h : HasType ν D G x A) : K1.HasType D G x A :=
  (Conv.erase (.nil h)).left

/-- A closed polymorphic identity, with an actual universe as its domain. -/
theorem poly_id {u : Level} (hu : Valid D u) (small : u.eval ν ≤ 2) :
    HasType ν D [] (.Lam (.Sort u) (.Lam (.Var 0) (.Var 0)))
      (.Pi (.Sort u) (.Pi (.Var 0) (.Var 1))) := by
  apply HasType.direct
  apply Direct.lam (.direct (.sort hu small))
  apply HasType.direct
  apply Direct.lam (u := u)
  · exact .direct (.var (A := .Sort u) rfl)
  · exact .direct (.var (A := .Var 0) rfl)

open ZFSet
noncomputable section

abbrev V := ZFSet.{4}
abbrev Env := Nat → V
abbrev Globals := Nat → List Level → V

variable {γ : Globals}

def push (a : V) (ρ : Env) : Env
  | 0 => a
  | i+1 => ρ i

def drop (n : Nat) (ρ : Env) : Env := fun i => ρ (i+n)

def rank (v : Nat → Nat) (l : Level) := min (l.eval v) 3

def eval (v : Nat → Nat) (γ : Globals) (ρ : Env) : Expr → V
  | .Var i => ρ i
  | .Const i ls => γ i ls
  | .Sort u => ULevel (rank v u)
  | .Pi a b => piSet (eval v γ ρ a) (fun x => eval v γ (push x ρ) b)
  | .Sigma a b => sigmaSet (eval v γ ρ a) (fun x => eval v γ (push x ρ) b)
  | .Lam a b => lamSet (eval v γ ρ a) (fun x => eval v γ (push x ρ) b)
  | .App f a => appSet (eval v γ ρ f) (eval v γ ρ a)
  | .Pair _ a b => pairSet (eval v γ ρ a) (eval v γ ρ b)
  | .Fst p => fstSet (eval v γ ρ p)
  | .Snd p => sndSet (eval v γ ρ p)
  | .Unit _ => unitSet
  | .Id _ a b | .SEq _ a b => idSet (eval v γ ρ a) (eval v γ ρ b)
  | .J _ b _ => eval v γ ρ b
  | .Squash a => squashSet (eval v γ ρ a)
  | .Nat => natSet
  | .Zero => natOfNat 0
  | .NatLit n => natOfNat n
  | .Succ n => succSet (eval v γ ρ n)
  | .ElimNat _ b s n => elimNatSet (eval v γ ρ b)
      (fun i ih => appSet (appSet (eval v γ ρ s) i) ih) (eval v γ ρ n)
  | .Empty _ | .SEmpty _ | .ElimEmpty .. | .ElimSEmpty .. | .UnsquashEmpty _ => emptySet
  | .Triv _ | .Refl .. | .SRefl .. | .MkSquash .. | .ElimSquash .. => unitVal

/-- Global tables are indexed by syntax, so lookup must follow substitution. -/
theorem eval_substLevel (v : Nat → Nat) (g : Globals) (ρ : Env) (σ : Nat → Level) (e : Expr) :
    eval v g ρ (e.substLevel σ) =
      eval (fun k => (σ k).eval v) (fun i ls => g i (ls.map (·.subst σ))) ρ e := by
  induction e generalizing ρ <;> simp_all only [Expr.substLevel, eval, rank, Level.eval_subst]

theorem map_eval (f : Nat → Nat → Expr) (R : Nat → Env → Env → Prop)
    (var : ∀ c ρ σ, R c ρ σ → ∀ i, eval ν γ ρ (f c i) = σ i)
    (ext : ∀ c ρ σ, R c ρ σ → ∀ a, R (c+1) (push a ρ) (push a σ))
    (e : Expr) (c : Nat) (ρ σ : Env) (h : R c ρ σ) :
    eval ν γ ρ (e.mapVars f c) = eval ν γ σ e := by
  induction e generalizing c ρ σ with
  | Var i => exact var c ρ σ h i
  | _ =>
    simp only [Expr.mapVars, eval]
    all_goals
      first
      | rename_i _ _ ih jh
        rw [ih c ρ σ h]
        exact congrArg _ (funext fun a => jh _ _ _ (ext c ρ σ h a))
      | rename_i i j k l
        simp only [j c ρ σ h, k c ρ σ h, l c ρ σ h]
      | rename_i i j k
        simp only [j c ρ σ h, k c ρ σ h]
      | rename_i i j
        simp only [i c ρ σ h, j c ρ σ h]
      | rename_i i
        exact congrArg _ (i c ρ σ h)

theorem shift_eval (v : Nat → Nat) (ρ : Env) (e : Expr) (n : Nat) :
    eval v γ ρ (e.shift n 0) = eval v γ (drop n ρ) e := by
  apply map_eval _ (fun c r s => ∀ i, s i = r (if i < c then i else i+n))
  · intro c r s h i
    rw [h]; split <;> rfl
  · intro c r s h a i
    cases i with
    | zero => simp [push]
    | succ i => simp [push, Nat.succ_add, h, apply_ite r]; split <;> rfl
  · intro i; simp [drop]

theorem subst_eval (v : Nat → Nat) (ρ : Env) (e a : Expr) :
    eval v γ ρ (e.subst [a]) = eval v γ (push (eval v γ ρ a) ρ) e := by
  apply map_eval _ (fun c r s =>
    s c = eval v γ (drop c r) a ∧ ∀ i, i ≠ c → s i = r (if i < c then i else i-1))
  · intro c r s h i
    by_cases hi : i = c
    · subst i; simp [h.1, shift_eval]
    · rw [h.2 i hi]
      by_cases lt : i < c
      · simp [lt, eval]
      · have ge : ¬ i - c < 1 := by omega
        simp [lt, ge, eval]
  · intro c r s h b
    constructor
    · exact h.1
    · intro i hi
      cases i with
      | zero => simp [push]
      | succ i =>
        simp only [push, Nat.succ_lt_succ_iff, Nat.succ_sub_one]
        rw [h.2 i (by omega)]
        split
        · rfl
        · cases i <;> first | rfl | omega
  · constructor
    · rfl
    · intro i hi; cases i <;> simp_all [push]


def Sat (v : Nat → Nat) (γ : Globals) : Ctx → Env → Prop
  | [], _ => True
  | a :: g, ρ => Sat v γ g (drop 1 ρ) ∧ ρ 0 ∈' eval v γ (drop 1 ρ) a

theorem lookup {ρ : Env} {i : Nat} (h : Sat ν γ G ρ) (hi : G[i]? = some A) :
    ρ i ∈' eval ν γ (drop (i+1) ρ) A := by
  induction G generalizing ρ i with
  | nil => simp at hi
  | cons a g ih =>
    rw [Sat] at h
    cases i with
    | zero => cases hi; exact h.2
    | succ i => exact ih (ρ := drop 1 ρ) (i := i) h.1 hi

theorem extend {ρ : Env} {a : V} (h : Sat ν γ G ρ) (ha : a ∈' eval ν γ ρ A) :
    Sat ν γ (A :: G) (push a ρ) := by
  rw [Sat]; exact ⟨h, ha⟩

private theorem fresh_eval (v : Nat → Nat) (ρ : Env) (f : Expr) :
    eval v γ ρ (fresh f) = appSet (eval v γ (drop 1 ρ) f) (ρ 0) := by
  simp only [fresh, eval, shift_eval]

private theorem squash_branch {ρ : Env} {b m : Expr}
    (hb : eval ν γ ρ b ∈' eval ν γ ρ (squashBranch A m)) :
    eval ν γ ρ b ∈' piSet (eval ν γ ρ A)
      (fun _ => squashSet (appSet (eval ν γ ρ m) unitVal)) := by
  simpa only [squashBranch, eval, shift_eval] using hb

private theorem nat_elim {ρ : Env} {b s m n : Expr}
    (hb : eval ν γ ρ b ∈' eval ν γ ρ (.App m .Zero))
    (hs : eval ν γ ρ s ∈' eval ν γ ρ (natStep m))
    (hn : eval ν γ ρ n ∈' natSet) :
    eval ν γ ρ (.ElimNat m b s n) ∈' eval ν γ ρ (.App m n) := by
  simp only [natStep, fresh_eval, eval, shift_eval] at hs
  obtain ⟨i, hi⟩ := mem_natSet.mp hn
  simp only [eval, hi]
  clear hi
  induction i with
  | zero => rw [elimNatSet_zero]; exact hb
  | succ i ih =>
    rw [natOfNat, elimNatSet_succ]
    exact appSet_mem (appSet_mem hs (mem_natSet.mpr ⟨i,rfl⟩)) ih

theorem bound (v : Nat → Nat) (u : Level) : rank v u ≤ 3 := Nat.min_le_right _ _

theorem left_le (v : Nat → Nat) (u w : Level) : rank v u ≤ rank v (u.max w) := by
  simp only [rank, Level.eval_max]; omega

theorem right_le (v : Nat → Nat) (u w : Level) : rank v w ≤ rank v (u.max w) := by
  simp only [rank, Level.eval_max]; omega

/-- Each part of a term that a reduction can reach has a value of the right shape, and
constants there have valid levels.
A reduction doesn't come with types for the parts of its redex, and in sets they
can't be read off the type of the whole, because Π isn't injective there. A
typed term fits, whatever its type was converted to. -/
def Fits (u : Nat) (v : Nat → Nat) (γ : Globals) (ρ : Env) : Expr → Prop
  | .App f a => Fits u v γ ρ f ∧ Fits u v γ ρ a ∧
      ∃ (A : V) (B : V → V), eval v γ ρ f ∈' piSet A B ∧ eval v γ ρ a ∈' A
  | .Const _ ls => ∀ l ∈ ls, l.Canonical ∧ ∀ p ∈ l.params, p.1 < u
  | .Fst p | .Snd p => Fits u v γ ρ p
  | .ElimSquash _ b _ => ∃ A C : V, eval v γ ρ b ∈' piSet A fun _ => squashSet C
  | .UnsquashEmpty p => eval v γ ρ p ∈' squashSet emptySet
  | .Succ n => eval v γ ρ n ∈' natSet
  | .ElimNat _ _ _ n => Fits u v γ ρ n
  | _ => True

theorem fits_shift {u : Nat} (v : Nat → Nat) (ρ : Env) (e : Expr) (n : Nat) :
    Fits u v γ ρ (e.shift n 0) ↔ Fits u v γ (drop n ρ) e := by
  induction e <;> simp_all only [Expr.shift, Expr.mapVars, Fits, ← shift_eval]
  split <;> exact .rfl

/-- What data types add must be true at the values of the terms it is used on. -/
structure EnvValid (v : Nat → Nat) (d : Signature) (g : Globals) : Prop where
  const : ∀ {i ls}, InstanceOf d i ls → ∀ ρ : Env,
    g i ls ∈' eval v g ρ (d.typeAt i ls) ∧
    ∀ {e}, d.bodyAt i ls = some e → g i ls = eval v g ρ e
  rule : ∀ {i ls args a b}, InstanceOf d i ls → d.target i = some args.length →
    d.rule i ls args a = some b → ∀ ρ : Env, Fits d.universes v g ρ (.App (apps (.Const i ls) args) a) →
    eval v g ρ (.App (apps (.Const i ls) args) a) = eval v g ρ b
  struct : ∀ {i ls ps fs}, InstanceOf d i ls → d.struct i ls ps = some fs → ∀ (ρ : Env) {x y : V},
    x ∈' eval v g ρ (apps (.Const i ls) ps) → y ∈' eval v g ρ (apps (.Const i ls) ps) →
    (∀ (i : Nat) (f : Expr), fs[i]? = some f → appSet (eval v g ρ f) x = appSet (eval v g ρ f) y) → x = y

/-- A reduction keeps the value, if the terms before and after it fit. -/
private theorem step_sound (ok : EnvValid ν D γ) {ρ : Env} {a b : Expr}
    (h : Step D a b) (ha : Fits D.universes ν γ ρ a) (hb : Fits D.universes ν γ ρ b) :
    eval ν γ ρ a = eval ν γ ρ b := by
  induction h with
  | delta hi he => exact (ok.const hi ρ).2 he
  | beta =>
    obtain ⟨_, _, _, _, hf, hx⟩ := ha
    rw [eval] at hf
    rw [eval, eval, subst_eval]
    exact appSet_lamSet (lamSet_domain hf ▸ hx)
  | fst => exact fstSet_pairSet _ _
  | snd => exact sndSet_pairSet _ _
  | j | path | packed | inner => rfl
  | squash =>
    obtain ⟨_, _, hf⟩ := ha
    obtain ⟨_, _, _, _, hf', hx⟩ := hb
    exact (mem_squashSet.mp (appSet_mem (B := fun _ => squashSet _) hf (piSet_domain hf' hf ▸ hx))).2.symm
  | unpack => exact (mem_emptySet (mem_squashSet.mp ha).1.choose_spec).elim
  | zero | litZero => simp only [eval, elimNatSet_zero]
  | succ =>
    obtain ⟨i, eq⟩ := mem_natSet.mp ha
    simp only [eval, eq, elimNatSet_succ]
  | litSucc => simp only [eval, natOfNat, elimNatSet_succ]
  | appFn _ ih => simp only [eval, ih ha.1 hb.1]
  | fstArg _ ih => exact congrArg fstSet (ih ha hb)
  | sndArg _ ih => exact congrArg sndSet (ih ha hb)
  | target _ ih => simp only [eval, ih ha hb]
  | rule i _ t f r => subst f; exact ok.rule i t r ρ ha

def Typed (d : Signature) (v : Nat → Nat) (γ : Globals) (g : Ctx) (e t : Expr) :=
  ∀ ρ, Sat v γ g ρ → eval v γ ρ e ∈' eval v γ ρ t ∧ Fits d.universes v γ ρ e

def Related (d : Signature) (v : Nat → Nat) (γ : Globals) (g : Ctx) (t a b : Expr) :=
  ∀ ρ, Sat v γ g ρ →
    (eval v γ ρ a ∈' eval v γ ρ t ∧ Fits d.universes v γ ρ a) ∧ eval v γ ρ a = eval v γ ρ b

def Compatible (d : Signature) (v : Nat → Nat) (γ : Globals) (g : Ctx) (t a b : Expr) :=
  ∀ ρ, Sat v γ g ρ → eval v γ ρ a ∈' eval v γ ρ t ∧ Fits d.universes v γ ρ a →
    eval v γ ρ b ∈' eval v γ ρ t ∧ Fits d.universes v γ ρ b → eval v γ ρ a = eval v γ ρ b

set_option maxHeartbeats 3000000 in
theorem fundamental (ok : EnvValid ν D γ) (h : Conv ν D G A x y) : Related D ν γ G A x y := by
  apply Conv.rec
    (motive_1 := fun g e t _ => Typed D ν γ g e t)
    (motive_2 := fun g e t _ => Typed D ν γ g e t)
    (motive_3 := fun g t a b _ => Related D ν γ g t a b)
    (motive_4 := fun g t a b _ => Compatible D ν γ g t a b) (t := h)
  all_goals intros
  · assumption
  · rename_i d c
    intro ρ hρ
    rw [← (c ρ hρ).2]; exact d ρ hρ
  · rename_i i a hi
    intro ρ hρ
    rw [eval, shift_eval]; exact ⟨lookup hρ hi, trivial⟩
  · rename_i hi
    exact fun ρ _ => ⟨(ok.const hi ρ).1, hi.2⟩
  · rename_i u _ _ hu
    intro ρ _
    simp only [eval, rank, Level.eval_succ, Nat.min_eq_left (show u.eval ν ≤ 3 by omega),
      Nat.min_eq_left (show u.eval ν + 1 ≤ 3 by omega)]
    exact ⟨ULevel_succ_mem hu, trivial⟩
  · rename_i u _ v _ _ a b
    intro ρ hρ
    simp only [eval]
    exact ⟨piSet_mem_ULevel (bound _ _)
      (ULevel_sub (left_le ν u v) (bound _ _) (a ρ hρ).1)
      (fun z hz => ULevel_sub (right_le ν u v) (bound _ _) (b _ (extend hρ hz)).1), trivial⟩
  · rename_i u _ v _ _ a b
    intro ρ hρ
    simp only [eval]
    exact ⟨sigmaSet_mem_ULevel (bound _ _)
      (ULevel_sub (left_le ν u v) (bound _ _) (a ρ hρ).1)
      (fun z hz => ULevel_sub (right_le ν u v) (bound _ _) (b _ (extend hρ hz)).1), trivial⟩
  · rename_i body
    intro ρ hρ
    simp only [eval]
    exact ⟨lamSet_mem_piSet fun z hz => (body _ (extend hρ hz)).1, trivial⟩
  · rename_i f
    intro ρ hρ
    rw [Sat] at hρ
    obtain ⟨hf, fits⟩ := f _ hρ.1
    rw [eval] at hf
    refine ⟨?_, (fits_shift ..).mpr fits, trivial, _, _, (shift_eval ..).symm ▸ hf, hρ.2⟩
    rw [fresh_eval]
    have eq : push (ρ 0) (drop 1 ρ) = ρ := by funext i; cases i <;> rfl
    simpa only [eq] using appSet_mem hf hρ.2
  · rename_i f a
    intro ρ hρ
    obtain ⟨hf, ff⟩ := f ρ hρ
    obtain ⟨ha, fa⟩ := a ρ hρ
    rw [eval] at hf
    refine ⟨?_, ff, fa, _, _, hf, ha⟩
    rw [eval, subst_eval]
    exact appSet_mem hf ha
  · rename_i c a b
    intro ρ hρ
    rw [(c ρ hρ).2, eval, eval]
    have hb := (b ρ hρ).1
    rw [subst_eval] at hb
    exact ⟨mem_sigmaSet.mpr ⟨_, (a ρ hρ).1, _, hb, rfl⟩, trivial⟩
  · rename_i p
    intro ρ hρ
    obtain ⟨hp, fits⟩ := p ρ hρ
    rw [eval] at hp
    obtain ⟨_, ha, _, _, eq⟩ := mem_sigmaSet.mp hp
    refine ⟨?_, fits⟩
    rw [eval, eq, fstSet_pairSet]; exact ha
  · rename_i p
    intro ρ hρ
    obtain ⟨hp, fits⟩ := p ρ hρ
    rw [eval] at hp
    obtain ⟨_, _, _, hb, eq⟩ := mem_sigmaSet.mp hp
    refine ⟨?_, fits⟩
    rw [eval, subst_eval, eval, eq, fstSet_pairSet, sndSet_pairSet]; exact hb
  · intro ρ _; exact ⟨unitSet_mem_ULevel (bound _ _), trivial⟩
  · intro ρ _; exact ⟨mem_unitSet.mpr rfl, trivial⟩
  · intro ρ _; exact ⟨emptySet_mem_ULevel (bound _ _), trivial⟩
  · rename_i t _
    intro ρ hρ; exact (mem_emptySet (t ρ hρ).1).elim
  · intro ρ _; exact ⟨idSet_mem_ULevel (bound _ _) _ _, trivial⟩
  · intro ρ _; exact ⟨mem_idSet.mpr ⟨rfl,rfl⟩, trivial⟩
  · rename_i p _ b
    intro ρ hρ
    have hp := (p ρ hρ).1
    rw [eval] at hp
    obtain ⟨he, hp'⟩ := mem_idSet.mp hp
    refine ⟨?_, trivial⟩
    simp only [eval, ← he, hp']
    exact (b ρ hρ).1
  · intro ρ _; exact ⟨idSet_mem_ULevel (bound _ _) _ _, trivial⟩
  · intro ρ _; exact ⟨mem_idSet.mpr ⟨rfl,rfl⟩, trivial⟩
  · intro ρ _; exact ⟨emptySet_mem_ULevel (bound _ _), trivial⟩
  · rename_i t _
    intro ρ hρ; exact (mem_emptySet (t ρ hρ).1).elim
  · intro ρ _; exact ⟨squashSet_mem_ULevel (bound _ _) _, trivial⟩
  · rename_i a
    intro ρ hρ; exact ⟨mem_squashSet.mpr ⟨⟨_, (a ρ hρ).1⟩,rfl⟩, trivial⟩
  · rename_i p _ b
    intro ρ hρ
    have hp := (p ρ hρ).1
    have hb := (b ρ hρ).1
    rw [eval] at hp
    obtain ⟨⟨z,hz⟩,eq⟩ := mem_squashSet.mp hp
    refine ⟨?_, _, _, squash_branch hb⟩
    simp only [eval, eq]
    exact mem_squashSet.mpr ⟨(mem_squashSet.mp (appSet_mem (B := fun _ => squashSet _) (squash_branch hb) hz)).1,rfl⟩
  · rename_i p
    intro ρ hρ
    have hp := (p ρ hρ).1
    simp only [eval, mem_squashSet] at hp
    obtain ⟨⟨_,ha⟩,_⟩ := hp
    exact (mem_emptySet ha).elim
  · intro ρ _; exact ⟨natSet_mem_U0, trivial⟩
  · intro ρ _; exact ⟨mem_natSet.mpr ⟨0,rfl⟩, trivial⟩
  · rename_i n
    intro ρ hρ
    have hn := (n ρ hρ).1
    obtain ⟨i,eq⟩ := mem_natSet.mp hn
    exact ⟨mem_natSet.mpr ⟨i+1, by rw [eval, eq]; rfl⟩, hn⟩
  · rename_i i
    intro ρ _; exact ⟨mem_natSet.mpr ⟨i,rfl⟩, trivial⟩
  · rename_i b s n
    intro ρ hρ; exact ⟨nat_elim (b ρ hρ).1 (s ρ hρ).1 (n ρ hρ).1, (n ρ hρ).2⟩
  -- Paths retain what is known of their left endpoint.
  · rename_i a
    exact fun ρ hρ => ⟨a ρ hρ, rfl⟩
  · rename_i a e c
    intro ρ hρ
    obtain ⟨hb,eq⟩ := c ρ hρ
    exact ⟨a ρ hρ, (e ρ hρ hb (a ρ hρ)).symm.trans eq⟩
  · rename_i a e c
    intro ρ hρ
    obtain ⟨hb,eq⟩ := c ρ hρ
    exact ⟨a ρ hρ, (e ρ hρ (a ρ hρ) hb).trans eq⟩
  -- Edges use membership of both vertices for eta and irrelevance, and that
  -- both fit for reductions.
  · rename_i step
    exact fun ρ hρ a b => step_sound ok step a.2 b.2
  · rename_i c
    exact fun ρ hρ _ _ => (c ρ hρ).2
  · intro ρ _ a b; exact (mem_unitSet.mp a.1).trans (mem_unitSet.mp b.1).symm
  · intro ρ _ a _; exact (mem_emptySet a.1).elim
  · intro ρ _ a _; exact (mem_emptySet a.1).elim
  · intro ρ _ a b
    exact (mem_idSet.mp a.1).2.trans (mem_idSet.mp b.1).2.symm
  · intro ρ _ a b
    exact (mem_squashSet.mp a.1).2.trans (mem_squashSet.mp b.1).2.symm
  · rename_i c
    intro ρ hρ a b
    apply piSet_eta a.1 b.1
    intro z hz
    have eq := (c _ (extend hρ hz)).2
    rw [fresh_eval, fresh_eval] at eq
    exact eq
  · rename_i p q
    intro ρ hρ a b
    obtain ⟨_,_,_,_,ea⟩ := mem_sigmaSet.mp a.1
    obtain ⟨_,_,_,_,eb⟩ := mem_sigmaSet.mp b.1
    have ep := (p ρ hρ).2
    have eq := (q ρ hρ).2
    simp only [eval, ea, eb, fstSet_pairSet, sndSet_pairSet] at ep eq
    rw [ea, eb, ep, eq]
  · intro ρ _ _ _; rfl
  · intro ρ _ _ _; rfl
  · rename_i a b
    intro ρ hρ _ _
    simp only [eval]
    exact piSet_congr (a ρ hρ).2 fun z hz => (b _ (extend hρ hz)).2
  · rename_i a b
    intro ρ hρ _ _
    simp only [eval]
    exact sigmaSet_congr (a ρ hρ).2 fun z hz => (b _ (extend hρ hz)).2
  · rename_i a b
    intro ρ hρ _ _; simp only [eval, (a ρ hρ).2, (b ρ hρ).2]
  · rename_i a b
    intro ρ hρ _ _; simp only [eval, (a ρ hρ).2, (b ρ hρ).2]
  · rename_i a
    intro ρ hρ _ _; exact congrArg squashSet (a ρ hρ).2
  · rename_i a
    intro ρ hρ _ _; exact congrArg succSet (a ρ hρ).2
  · rename_i a
    intro ρ hρ _ _; exact congrArg fstSet (a ρ hρ).2
  · rename_i a
    intro ρ hρ _ _; exact congrArg sndSet (a ρ hρ).2
  · rename_i a b
    intro ρ hρ _ _; simp only [eval, (a ρ hρ).2, (b ρ hρ).2]
  · intro ρ _ _ _; rfl
  · intro ρ _ _ _; rfl
  · intro ρ _ _ _; rfl
  · rename_i b
    intro ρ hρ _ _; exact (b ρ hρ).2
  · rename_i b s n
    intro ρ hρ _ _; simp only [eval, (b ρ hρ).2, (s ρ hρ).2, (n ρ hρ).2]
  · rename_i i t s _ c
    subst t
    exact fun ρ hρ a b => ok.struct i s ρ a.1 b.1 fun i f e => (c i f e ρ hρ).2

/-- Restricting the local and global environments to the scope of an
expression suffices, and forbidden slots don't matter. In particular adding a fresh global preserves old values. -/
theorem eval_raw {p : Nominal.Prefix} {n : Nat} {bad : List Nat}
    {δ : Globals} {ρ σ : Env} (h : Nominal.Raw p n bad x)
    (globals : ∀ i, i < p.base → γ i = δ i) (locals : ∀ i, i < n → i ∉ bad → ρ i = σ i) :
    eval ν γ ρ x = eval ν δ σ x := by
  induction x generalizing n bad ρ σ <;> simp only [Nominal.Raw, eval] at *
  all_goals first
    | exact locals _ h.1 h.2
    | rw [globals _ h.1]
    | rename_i _ _ a b
      rw [a h.1 locals]
      apply congrArg
      funext z
      apply b h.2
      intro i hi free
      cases i with
      | zero => rfl
      | succ i =>
        exact locals i (Nat.lt_of_succ_lt_succ hi) fun m => free (List.mem_map_of_mem m)
    | rename_i _ _ _ _ a b c d
      rw [b h.2.1 locals, c h.2.2.1 locals, d h.2.2.2 locals]
    | rename_i _ _ _ a b c
      simp only [a h.1 locals, b h.2.1 locals, c h.2.2 locals]
    | rename_i _ _ a b
      simp only [a h.1 locals, b h.2 locals]
    | rename_i _ a
      rw [a h locals]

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

def baseEnv : Env := fun _ => emptySet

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

end
end K1.Model
