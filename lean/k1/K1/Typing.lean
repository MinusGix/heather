import K1.Syntax

namespace K1

/-- A validated global prefix, presented by lookup at actual universe arguments.
Only transparent definitions supply a body. Validity of this interface (including
closedness and level substitution) is a separate obligation. -/
structure Signature where
  universes : Nat
  arity : Nat → Option Nat
  typeAt : Nat → List Level → Expr
  bodyAt : Nat → List Level → Option Expr

def Valid (D : Signature) (u : Level) :=
  u.Canonical ∧ ∀ p ∈ u.params, p.1 < D.universes

def InstanceOf (D : Signature) (i : Nat) (ls : List Level) :=
  D.arity i = some ls.length ∧ ∀ l ∈ ls, Valid D l

/-- Newest first. A stored domain lives in the tail of its slot. -/
abbrev Ctx := List Expr

/-- Weak head contractions and their forcing positions. Bare literals stay
compact. No descent under binders or through an empty eliminator. -/
inductive Step (D : Signature) : Expr → Expr → Prop where
  | delta : InstanceOf D i ls → D.bodyAt i ls = some e → Step D (.Const i ls) e
  | beta : Step D (.App (.Lam A b) x) (b.subst [x])
  | fst : Step D (.Fst (.Pair T a b)) a
  | snd : Step D (.Snd (.Pair T a b)) b
  | j : Step D (.J m b (.Refl A x)) b
  | squash : Step D (.ElimSquash m b (.MkSquash A x)) (.App b x)
  | unpack : Step D (.UnsquashEmpty (.MkSquash A x)) x
  | zero : Step D (.ElimNat m b s .Zero) b
  | litZero : Step D (.ElimNat m b s (.NatLit 0)) b
  | succ : Step D (.ElimNat m b s (.Succ n)) (.App (.App s n) (.ElimNat m b s n))
  | litSucc : Step D (.ElimNat m b s (.NatLit (n+1)))
      (.App (.App s (.NatLit n)) (.ElimNat m b s (.NatLit n)))
  | appFn : Step D f g → Step D (.App f a) (.App g a)
  | fstArg : Step D p q → Step D (.Fst p) (.Fst q)
  | sndArg : Step D p q → Step D (.Snd p) (.Snd q)
  | path : Step D p q → Step D (.J m b p) (.J m b q)
  | packed : Step D p q → Step D (.ElimSquash m b p) (.ElimSquash m b q)
  | inner : Step D p q → Step D (.UnsquashEmpty p) (.UnsquashEmpty q)
  | target : Step D p q → Step D (.ElimNat m b s p) (.ElimNat m b s q)

def fresh (f : Expr) := Expr.App (f.shift 1 0) (.Var 0)

def natStep (m : Expr) :=
  Expr.Pi .Nat (.Pi (fresh m) (.App (m.shift 2 0) (.Succ (.Var 1))))

def squashBranch (A m : Expr) :=
  Expr.Pi A (.Squash (.App (m.shift 1 0) (.MkSquash (A.shift 1 0) (.Var 0))))

/-- The only permitted telescope for the J motive, even on a loop. -/
inductive JScope (G : Ctx) (A x : Expr) : Ctx → Prop where
  | intro : JScope G A x (.Id (A.shift 1 0) (x.shift 1 0) (.Var 0) :: A :: G)

theorem no_fixed_endpoint (G : Ctx) (A x : Expr) :
    ¬ JScope G A x (.Id (A.shift 1 0) (x.shift 1 0) (x.shift 1 0) :: A :: G) := by
  cases x <;> simp [Expr.shift, Expr.mapVars] <;> intro h <;> cases h

-- These judgments share one least fixed point. Direct records the last
-- syntax rule separately so inversion can expose the final change of type.
mutual
inductive HasType (D : Signature) : Ctx → Expr → Expr → Prop where
  | direct : Direct D G e A → HasType D G e A
  | change : Direct D G e A → Conv D G (.Sort u) A B → HasType D G e B

inductive Direct (D : Signature) : Ctx → Expr → Expr → Prop where
  | var : G[i]? = some A → Direct D G (.Var i) (A.shift (i+1) 0)
  | const : InstanceOf D i ls → Direct D G (.Const i ls) (D.typeAt i ls)
  | sort : Valid D u → Direct D G (.Sort u) (.Sort u.succ)
  | pi : HasType D G A (.Sort u) → HasType D (A :: G) B (.Sort v) →
      Direct D G (.Pi A B) (.Sort (u.max v))
  | sigma : HasType D G A (.Sort u) → HasType D (A :: G) B (.Sort v) →
      Direct D G (.Sigma A B) (.Sort (u.max v))
  | lam : HasType D G A (.Sort u) → HasType D (A :: G) b B →
      Direct D G (.Lam A b) (.Pi A B)
  /-- Binder form of application (weakening and applying to the newest variable). -/
  | freshApp : HasType D G f (.Pi A B) → Direct D (A :: G) (fresh f) B
  | app : HasType D G f (.Pi A B) → HasType D G a A → Direct D G (.App f a) (B.subst [a])
  | pair : HasType D G T (.Sort u) → Conv D G (.Sort u) T (.Sigma A B) →
      HasType D G a A → HasType D G b (B.subst [a]) → Direct D G (.Pair T a b) T
  | fst : HasType D G p (.Sigma A B) → Direct D G (.Fst p) A
  | snd : HasType D G p (.Sigma A B) → Direct D G (.Snd p) (B.subst [.Fst p])
  | unit : Valid D u → Direct D G (.Unit u) (.Sort u)
  | triv : Valid D u → Direct D G (.Triv u) (.Unit u)
  | empty : Valid D u → Direct D G (.Empty u) (.Sort u)
  | elimEmpty : HasType D G t (.Empty u) → HasType D (.Empty u :: G) (fresh m) (.Sort v) →
      Direct D G (.ElimEmpty m t) (.App m t)
  | id : HasType D G A (.Sort u) → HasType D G x A → HasType D G y A →
      Direct D G (.Id A x y) (.Sort u)
  | refl : HasType D G A (.Sort u) → HasType D G x A →
      Direct D G (.Refl A x) (.Id A x x)
  | j : HasType D G p (.Id A x y) → JScope G A x H →
      HasType D H (fresh (fresh m)) (.Sort v) →
      HasType D G b (.App (.App m x) (.Refl A x)) →
      Direct D G (.J m b p) (.App (.App m y) p)
  | seq : HasType D G A (.Sort u) → HasType D G x A → HasType D G y A →
      Direct D G (.SEq A x y) (.Sort u)
  | srefl : HasType D G A (.Sort u) → HasType D G x A →
      Direct D G (.SRefl A x) (.SEq A x x)
  | sempty : Valid D u → Direct D G (.SEmpty u) (.Sort u)
  | elimSEmpty : HasType D G t (.SEmpty u) → HasType D (.SEmpty u :: G) (fresh m) (.Sort v) →
      Direct D G (.ElimSEmpty m t) (.App m t)
  | squash : HasType D G A (.Sort u) → Direct D G (.Squash A) (.Sort u)
  | mkSquash : HasType D G A (.Sort u) → HasType D G a A →
      Direct D G (.MkSquash A a) (.Squash A)
  | elimSquash : HasType D G p (.Squash A) → HasType D (.Squash A :: G) (fresh m) (.Sort v) →
      HasType D G b (squashBranch A m) → Direct D G (.ElimSquash m b p) (.Squash (.App m p))
  | unsquashEmpty : HasType D G p (.Squash (.Empty u)) →
      Direct D G (.UnsquashEmpty p) (.Empty u)
  | nat : Direct D G .Nat (.Sort .zero)
  | zero : Direct D G .Zero .Nat
  | succ : HasType D G n .Nat → Direct D G (.Succ n) .Nat
  | natLit : Direct D G (.NatLit n) .Nat
  | elimNat : HasType D (.Nat :: G) (fresh m) (.Sort v) → HasType D G b (.App m .Zero) →
      HasType D G s (natStep m) → HasType D G n .Nat → Direct D G (.ElimNat m b s n) (.App m n)

/-- Finite paths. A link can traverse an elementary comparison either way.
The index order is signature, context, common type, left, right. -/
inductive Conv (D : Signature) : Ctx → Expr → Expr → Expr → Prop where
  | nil : HasType D G a A → Conv D G A a a
  | back : HasType D G a A → Edge D G A b a →
      Conv D G A b c → Conv D G A a c
  | link : HasType D G a A → Edge D G A a b →
      Conv D G A b c → Conv D G A a c

/-- Elementary comparisons. Only a typed link admits them to conversion. -/
inductive Edge (D : Signature) : Ctx → Expr → Expr → Expr → Prop where
  | compute : Step D a b → Edge D G T a b
  | change : Conv D G (.Sort u) A B → Conv D G A x y → Edge D G B x y
  | unit : Edge D G (.Unit u) x y
  | empty : Edge D G (.Empty u) x y
  | sempty : Edge D G (.SEmpty u) x y
  | seqProof : Edge D G (.SEq A a b) x y
  | packed : Edge D G (.Squash A) x y
  | piEta : Conv D (A :: G) B (fresh f) (fresh g) → Edge D G (.Pi A B) f g
  | sigmaEta : Conv D G A (.Fst p) (.Fst q) →
      Conv D G (B.subst [.Fst p]) (.Snd p) (.Snd q) → Edge D G (.Sigma A B) p q
  | litZero : Edge D G .Nat (.NatLit 0) .Zero
  | litSucc : Edge D G .Nat (.NatLit (n+1)) (.Succ (.NatLit n))
  | pi : Conv D G (.Sort u) A C → Conv D (A :: G) (.Sort v) B E →
      Edge D G (.Sort (u.max v)) (.Pi A B) (.Pi C E)
  | sigma : Conv D G (.Sort u) A C → Conv D (A :: G) (.Sort v) B E →
      Edge D G (.Sort (u.max v)) (.Sigma A B) (.Sigma C E)
  | id : Conv D G (.Sort u) A C → Conv D G A x z → Conv D G A y w →
      Edge D G (.Sort u) (.Id A x y) (.Id C z w)
  | seq : Conv D G (.Sort u) A C → Conv D G A x z → Conv D G A y w →
      Edge D G (.Sort u) (.SEq A x y) (.SEq C z w)
  | squash : Conv D G (.Sort u) A C → Edge D G (.Sort u) (.Squash A) (.Squash C)
  | succ : Conv D G .Nat x y → Edge D G .Nat (.Succ x) (.Succ y)
  | fst : Conv D G (.Sigma A B) p q → Edge D G A (.Fst p) (.Fst q)
  | snd : Conv D G (.Sigma A B) p q → Edge D G (B.subst [.Fst p]) (.Snd p) (.Snd q)
  | app : Conv D G (.Pi A B) f g → Conv D G A x y →
      Edge D G (B.subst [x]) (.App f x) (.App g y)
  | refl : Conv D G (.Sort u) A C → Conv D G A x y →
      Edge D G (.Id A x x) (.Refl A x) (.Refl C y)
  | elimEmpty : Conv D G F m n → Conv D G (.Empty u) x y →
      Edge D G (.App m x) (.ElimEmpty m x) (.ElimEmpty n y)
  | elimSEmpty : Conv D G F m n → Conv D G (.SEmpty u) x y →
      Edge D G (.App m x) (.ElimSEmpty m x) (.ElimSEmpty n y)
  | j : Conv D G F m n → Conv D G (.Id A x y) p q →
      Conv D G (.App (.App m x) (.Refl A x)) b c →
      Edge D G (.App (.App m y) p) (.J m b p) (.J n c q)
  | elimNat : Conv D G F m n → Conv D G (.App m .Zero) b c →
      Conv D G (natStep m) s r → Conv D G .Nat x y →
      Edge D G (.App m x) (.ElimNat m b s x) (.ElimNat n c r y)
end

inductive Context (D : Signature) : Ctx → Prop where
  | empty : Context D []
  | extend : Context D G → HasType D G A (.Sort u) → Context D (A :: G)

variable {D : Signature} {G : Ctx} {T A B x y : Expr} {u : Level}

/-- Recover the syntax rule and any final conversion, including its universe. -/
theorem HasType.invert (h : HasType D G x T) :
    ∃ S, Direct D G x S ∧ (S = T ∨ ∃ v, Conv D G (.Sort v) S T) := by
  cases h with
  | direct d => exact ⟨_, d, .inl rfl⟩
  | change d c => exact ⟨_, d, .inr ⟨_, c⟩⟩

def TypeMatch (D : Signature) (G : Ctx) (S T : Expr) :=
  S = T ∨ ∃ v, Conv D G (.Sort v) S T

theorem sort_inv (h : HasType D G (.Sort u) T) :
    Valid D u ∧ TypeMatch D G (.Sort u.succ) T := by
  obtain ⟨_, d, c⟩ := h.invert
  cases d with | sort v => exact ⟨v, c⟩

theorem pi_inv (h : HasType D G (.Pi A B) T) :
    ∃ i j, HasType D G A (.Sort i) ∧ HasType D (A :: G) B (.Sort j) ∧
      TypeMatch D G (.Sort (i.max j)) T := by
  obtain ⟨_, d, c⟩ := h.invert
  cases d with | pi a b => exact ⟨_, _, a, b, c⟩

theorem sigma_inv (h : HasType D G (.Sigma A B) T) :
    ∃ i j, HasType D G A (.Sort i) ∧ HasType D (A :: G) B (.Sort j) ∧
      TypeMatch D G (.Sort (i.max j)) T := by
  obtain ⟨_, d, c⟩ := h.invert
  cases d with | sigma a b => exact ⟨_, _, a, b, c⟩

theorem id_inv (h : HasType D G (.Id A x y) T) :
    ∃ i, HasType D G A (.Sort i) ∧ HasType D G x A ∧ HasType D G y A ∧
      TypeMatch D G (.Sort i) T := by
  obtain ⟨_, d, c⟩ := h.invert
  cases d with | id a l r => exact ⟨_, a, l, r, c⟩

theorem nat_inv (h : HasType D G .Nat T) : TypeMatch D G (.Sort .zero) T := by
  obtain ⟨_, d, c⟩ := h.invert
  cases d
  exact c

theorem j_inv (h : HasType D G (.J m b p) T) :
    ∃ A x y v, HasType D G p (.Id A x y) ∧
      HasType D (.Id (A.shift 1 0) (x.shift 1 0) (.Var 0) :: A :: G)
        (fresh (fresh m)) (.Sort v) := by
  obtain ⟨_, d, _⟩ := h.invert
  cases d with
  | j path scope motive _ =>
    cases scope
    exact ⟨_, _, _, _, path, motive⟩

def trivialFn (u : Level) := Expr.Lam .Nat (.Triv u)

theorem trivialFn_typed (hu : Valid D u) :
    HasType D G (trivialFn u) (.Pi .Nat (.Unit u)) :=
  .direct (.lam (.direct .nat) (.direct (.triv hu)))

theorem unit_beta (hu : Valid D u) (hn : HasType D G x .Nat) :
    HasType D G (.App (trivialFn u) x) (.Unit u) ∧
    Step D (.App (trivialFn u) x) (.Triv u) ∧ HasType D G (.Triv u) (.Unit u) :=
  ⟨.direct (.app (trivialFn_typed hu) hn), .beta, .direct (.triv hu)⟩

end K1
