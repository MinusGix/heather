import K1.Level

namespace K1

/-- The Node grammar with sharing erased and unbounded indices and literals. -/
inductive Expr where
  | Var : _root_.Nat → Expr
  | Const : _root_.Nat → (List Level) → Expr
  | Sort : Level → Expr
  | Pi : Expr → Expr → Expr
  | Lam : Expr → Expr → Expr
  | App : Expr → Expr → Expr
  | Sigma : Expr → Expr → Expr
  | Pair : Expr → Expr → Expr → Expr
  | Fst : Expr → Expr
  | Snd : Expr → Expr
  | Unit : Level → Expr
  | Triv : Level → Expr
  | Empty : Level → Expr
  | ElimEmpty : Expr → Expr → Expr
  | Id : Expr → Expr → Expr → Expr
  | Refl : Expr → Expr → Expr
  | J : Expr → Expr → Expr → Expr
  | SEq : Expr → Expr → Expr → Expr
  | SRefl : Expr → Expr → Expr
  | SEmpty : Level → Expr
  | ElimSEmpty : Expr → Expr → Expr
  | Squash : Expr → Expr
  | MkSquash : Expr → Expr → Expr
  | ElimSquash : Expr → Expr → Expr → Expr
  | UnsquashEmpty : Expr → Expr
  | Nat : Expr
  | Zero : Expr
  | Succ : Expr → Expr
  | NatLit : _root_.Nat → Expr
  | ElimNat : Expr → Expr → Expr → Expr → Expr
  deriving Repr

namespace Expr

def looseBvars : Expr → _root_.Nat
  | .Var a => a + 1
  | .Const _ _ | .Sort _ | .Unit _ | .Triv _ | .Empty _ | .SEmpty _ | .Nat | .Zero | .NatLit _ => 0
  | .Pi a b | .Lam a b | .Sigma a b => max (looseBvars a) (looseBvars b - 1)
  | .App a b | .ElimEmpty a b | .Refl a b | .SRefl a b | .ElimSEmpty a b | .MkSquash a b => max (looseBvars a) (looseBvars b)
  | .Pair a b c | .Id a b c | .J a b c | .SEq a b c | .ElimSquash a b c => max (max (looseBvars a) (looseBvars b)) (looseBvars c)
  | .Fst a | .Snd a | .Squash a | .UnsquashEmpty a | .Succ a => looseBvars a
  | .ElimNat a b c d => max (max (max (looseBvars a) (looseBvars b)) (looseBvars c)) (looseBvars d)

/-- Every variable is bound by the ambient context or a local binder. -/
def Scoped (depth : _root_.Nat) : Expr → Prop
  | .Var a => a < depth
  | .Const _ _ | .Sort _ | .Unit _ | .Triv _ | .Empty _ | .SEmpty _ | .Nat | .Zero | .NatLit _ => True
  | .Pi a b | .Lam a b | .Sigma a b => Scoped depth a ∧ Scoped (depth + 1) b
  | .App a b | .ElimEmpty a b | .Refl a b | .SRefl a b | .ElimSEmpty a b | .MkSquash a b => Scoped depth a ∧ Scoped depth b
  | .Pair a b c | .Id a b c | .J a b c | .SEq a b c | .ElimSquash a b c => Scoped depth a ∧ Scoped depth b ∧ Scoped depth c
  | .Fst a | .Snd a | .Squash a | .UnsquashEmpty a | .Succ a => Scoped depth a
  | .ElimNat a b c d => Scoped depth a ∧ Scoped depth b ∧ Scoped depth c ∧ Scoped depth d

theorem looseBvars_sound (e : Expr) (depth : _root_.Nat) :
    e.looseBvars ≤ depth ↔ Scoped depth e := by
  induction e generalizing depth <;>
    simp only [looseBvars, Scoped, Nat.max_le, Nat.sub_le_iff_le_add, Nat.zero_le,
      Nat.add_one_le_iff, and_assoc, *]

/-- The cutoff increases only for the bodies of Pi, Lam and Sigma. -/
def mapVars (f : _root_.Nat → _root_.Nat → Expr) (cut : _root_.Nat) : Expr → Expr
  | .Var a => f cut a
  | .Pi a b => .Pi (mapVars f cut a) (mapVars f (cut + 1) b)
  | .Lam a b => .Lam (mapVars f cut a) (mapVars f (cut + 1) b)
  | .App a b => .App (mapVars f cut a) (mapVars f cut b)
  | .Sigma a b => .Sigma (mapVars f cut a) (mapVars f (cut + 1) b)
  | .Pair a b c => .Pair (mapVars f cut a) (mapVars f cut b) (mapVars f cut c)
  | .Fst a => .Fst (mapVars f cut a)
  | .Snd a => .Snd (mapVars f cut a)
  | .ElimEmpty a b => .ElimEmpty (mapVars f cut a) (mapVars f cut b)
  | .Id a b c => .Id (mapVars f cut a) (mapVars f cut b) (mapVars f cut c)
  | .Refl a b => .Refl (mapVars f cut a) (mapVars f cut b)
  | .J a b c => .J (mapVars f cut a) (mapVars f cut b) (mapVars f cut c)
  | .SEq a b c => .SEq (mapVars f cut a) (mapVars f cut b) (mapVars f cut c)
  | .SRefl a b => .SRefl (mapVars f cut a) (mapVars f cut b)
  | .ElimSEmpty a b => .ElimSEmpty (mapVars f cut a) (mapVars f cut b)
  | .Squash a => .Squash (mapVars f cut a)
  | .MkSquash a b => .MkSquash (mapVars f cut a) (mapVars f cut b)
  | .ElimSquash a b c => .ElimSquash (mapVars f cut a) (mapVars f cut b) (mapVars f cut c)
  | .UnsquashEmpty a => .UnsquashEmpty (mapVars f cut a)
  | .Succ a => .Succ (mapVars f cut a)
  | .ElimNat a b c d => .ElimNat (mapVars f cut a) (mapVars f cut b) (mapVars f cut c) (mapVars f cut d)
  | e => e

def shift (e : Expr) (n cut : _root_.Nat) : Expr :=
  mapVars (fun c i => if i < c then .Var i else .Var (i + n)) cut e

/-- Arguments are outermost first. Inserted expressions are lifted across
the local binders but are never recursively substituted into. -/
def replace (e : Expr) (args : List Expr) (up cut : _root_.Nat) : Expr :=
  mapVars (fun c i =>
    if i < c then .Var i
    else if h : i - c < args.length then
      shift (args[args.length - 1 - (i - c)]'(by omega)) c 0
    else .Var (i - args.length + up)) cut e

def subst (e : Expr) (args : List Expr) (cut : _root_.Nat := 0) := replace e args 0 cut

private theorem mapVars_id (e : Expr) (f : _root_.Nat → _root_.Nat → Expr)
    (cut extra : _root_.Nat) (h : ∀ c i, i < c + extra → f c i = .Var i)
    (hs : Scoped (cut + extra) e) : mapVars f cut e = e := by
  induction e generalizing cut <;>
    simp only [mapVars, Scoped, Nat.add_right_comm _ extra 1] at * <;>
    first | rfl | exact h _ _ hs | simp_all

theorem shift_zero (e : Expr) (cut : _root_.Nat) : shift e 0 cut = e := by
  apply mapVars_id e _ cut e.looseBvars
  · intros; simp
  · exact (looseBvars_sound ..).mp (by omega)

theorem replace_closed (e : Expr) (args : List Expr) (up cut : _root_.Nat)
    (h : e.looseBvars ≤ cut) : replace e args up cut = e := by
  apply mapVars_id e _ cut 0
  · intro c i hi; simp [show i < c from hi]
  · exact (looseBvars_sound ..).mp h

theorem subst_nil (e : Expr) (cut : _root_.Nat) : subst e [] cut = e := by
  apply mapVars_id e _ cut e.looseBvars
  · intros; simp
  · exact (looseBvars_sound ..).mp (by omega)

theorem subst_slot (args : List Expr) (cut j : _root_.Nat) (h : j < args.length) :
    subst (.Var (cut + j)) args cut =
      shift (args[args.length - 1 - j]'(by omega)) cut 0 := by
  simp [subst, replace, mapVars, show ¬ cut + j < cut by omega, Nat.add_sub_cancel_left, h]

theorem shift_closed (e : Expr) (n cut : _root_.Nat) (h : e.looseBvars ≤ cut) :
    shift e n cut = e := by
  apply mapVars_id e _ cut 0
  · intro c i hi; simp [show i < c from hi]
  · exact (looseBvars_sound ..).mp h

theorem subst_closed (e : Expr) (args : List Expr) (cut : _root_.Nat)
    (h : e.looseBvars ≤ cut) : subst e args cut = e :=
  replace_closed e args 0 cut h

theorem replace_above (args : List Expr) (up cut i : _root_.Nat)
    (h : cut + args.length ≤ i) :
    replace (.Var i) args up cut = .Var (i - args.length + up) := by
  simp [replace, mapVars, show ¬ i < cut by omega, show ¬ i - cut < args.length by omega]

-- Under a binder, keep the local variable, lift the inner argument,
-- insert the outer argument, and lower the variable beyond the telescope.
example : subst (.Lam .Nat (.ElimNat (.Var 0) (.Var 1) (.Var 2) (.Var 3)))
    [.Zero, .Var 4] = .Lam .Nat (.ElimNat (.Var 0) (.Var 5) .Zero (.Var 1)) := by
  rfl

example : looseBvars (.Var 4294967295) = 4294967296 := by rfl

end Expr
end K1

open K1 in
/-- Substitute in every level annotation, including global arguments. -/
def K1.Expr.substLevel (σ : _root_.Nat → Level) : Expr → Expr
  | .Var a => .Var a
  | .Const a ls => .Const a (ls.map (·.subst σ))
  | .Sort a => .Sort (a.subst σ)
  | .Pi a b => .Pi (substLevel σ a) (substLevel σ b)
  | .Lam a b => .Lam (substLevel σ a) (substLevel σ b)
  | .App a b => .App (substLevel σ a) (substLevel σ b)
  | .Sigma a b => .Sigma (substLevel σ a) (substLevel σ b)
  | .Pair a b c => .Pair (substLevel σ a) (substLevel σ b) (substLevel σ c)
  | .Fst a => .Fst (substLevel σ a)
  | .Snd a => .Snd (substLevel σ a)
  | .Unit a => .Unit (a.subst σ)
  | .Triv a => .Triv (a.subst σ)
  | .Empty a => .Empty (a.subst σ)
  | .ElimEmpty a b => .ElimEmpty (substLevel σ a) (substLevel σ b)
  | .Id a b c => .Id (substLevel σ a) (substLevel σ b) (substLevel σ c)
  | .Refl a b => .Refl (substLevel σ a) (substLevel σ b)
  | .J a b c => .J (substLevel σ a) (substLevel σ b) (substLevel σ c)
  | .SEq a b c => .SEq (substLevel σ a) (substLevel σ b) (substLevel σ c)
  | .SRefl a b => .SRefl (substLevel σ a) (substLevel σ b)
  | .SEmpty a => .SEmpty (a.subst σ)
  | .ElimSEmpty a b => .ElimSEmpty (substLevel σ a) (substLevel σ b)
  | .Squash a => .Squash (substLevel σ a)
  | .MkSquash a b => .MkSquash (substLevel σ a) (substLevel σ b)
  | .ElimSquash a b c => .ElimSquash (substLevel σ a) (substLevel σ b) (substLevel σ c)
  | .UnsquashEmpty a => .UnsquashEmpty (substLevel σ a)
  | .Nat => .Nat
  | .Zero => .Zero
  | .Succ a => .Succ (substLevel σ a)
  | .NatLit a => .NatLit a
  | .ElimNat a b c d => .ElimNat (substLevel σ a) (substLevel σ b) (substLevel σ c) (substLevel σ d)
