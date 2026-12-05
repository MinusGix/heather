/-!
Core syntax of `K0` (Lean 4 twin of `crates/core-kernel/src/expr.rs`).

One Russell-style `Expr` sort with closed `UInt64` universe levels and
absolute `UInt32` global constant indices. `Vec`, `Fin`, and `nth` are
derived from `elimNat`, not primitives.
-/

namespace CoreKernel

abbrev Level := UInt64

inductive Expr where
  | var (i : UInt32)
  | const (id : UInt32)
  | sort (l : Level)
  -- Dependent functions (β, η)
  | pi (dom cod : Expr)
  | lam (dom body : Expr)
  | app (fun_ arg : Expr)
  -- Dependent pairs (β, η)
  | sigma (fstTy sndTy : Expr)
  | pair (fstTy sndTy fst snd : Expr)
  | fst (p : Expr)
  | snd (p : Expr)
  -- Unit (η) and Empty
  | unit (l : Level)
  | triv (l : Level)
  | empty (l : Level)
  | elimEmpty (motive scrut : Expr)
  -- Binary sums (positive, ι)
  | sum (lhs rhs : Expr)
  | inl (lhs rhs val : Expr)
  | inr (lhs rhs val : Expr)
  | case (motive caseL caseR scrut : Expr)
  -- Natural numbers (ι); Vec and Fin are derived
  | nat
  | zero
  | natLit (n : UInt64)
  | succ (n : Expr)
  | elimNat (motive base step scrut : Expr)
  -- Proof-relevant identity (Paulin-Mohring J, no K)
  | id (ty lhs rhs : Expr)
  | refl (ty tm : Expr)
  | j (motive base eq : Expr)
  -- Irrelevant / strict formers
  | sEq (ty lhs rhs : Expr)
  | sRefl (ty tm : Expr)
  | sEmpty (l : Level)
  | elimSEmpty (motive scrut : Expr)
  | squash (ty : Expr)
  | mkSquash (ty tm : Expr)
  | elimSquash (motive case scrut : Expr)
  | unsquashEmpty (scrut : Expr)
  -- Well-founded trees (W) and finitary branching trees (Wf)
  | w (shape pos : Expr)
  | sup (shape pos label children : Expr)
  | elimW (motive step scrut : Expr)
  | wf (l : Level) (shape arity : Expr)
  | supf (l : Level) (shape arity label children : Expr)
  | elimWf (motive step scrut : Expr)
  deriving Repr, Inhabited

/-- A closed top-level declaration. -/
structure Decl where
  name : String
  ty : Expr
  body : Option Expr
  deriving Inhabited

/-- Checked global environment. Slot `i` is `some d` iff declaration `i` was
    accepted; skipped or rejected declarations remain `none`. -/
structure Env where
  slots : Array (Option Decl) := #[]
  deriving Inhabited

namespace Env

def get (env : Env) (id : UInt32) : Option Decl :=
  let i := id.toNat
  if h : i < env.slots.size then env.slots[i] else none

def body (env : Env) (id : UInt32) : Option Expr :=
  (env.get id).bind (·.body)

def push (env : Env) (slot : Option Decl) : Env :=
  { slots := env.slots.push slot }

end Env

end CoreKernel
