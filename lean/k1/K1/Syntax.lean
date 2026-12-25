import K1.Level
import Std.Data.HashMap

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
with
  /-- Kept in each term, so that a checker can tell two of them apart in one step. -/
  @[computed_field] key : Expr → UInt64
    | .Var i => mixHash 1 (hash i)
    | .Const i ls => mixHash 2 (mixHash (hash i) (hash ls))
    | .Sort u => mixHash 3 (hash u)
    | .Pi a b => mixHash 4 (mixHash a.key b.key)
    | .Lam a b => mixHash 5 (mixHash a.key b.key)
    | .App a b => mixHash 6 (mixHash a.key b.key)
    | .Sigma a b => mixHash 7 (mixHash a.key b.key)
    | .Pair a b c => mixHash 8 (mixHash a.key (mixHash b.key c.key))
    | .Fst a => mixHash 9 a.key
    | .Snd a => mixHash 10 a.key
    | .Unit u => mixHash 11 (hash u)
    | .Triv u => mixHash 12 (hash u)
    | .Empty u => mixHash 13 (hash u)
    | .ElimEmpty a b => mixHash 14 (mixHash a.key b.key)
    | .Id a b c => mixHash 15 (mixHash a.key (mixHash b.key c.key))
    | .Refl a b => mixHash 16 (mixHash a.key b.key)
    | .J a b c => mixHash 17 (mixHash a.key (mixHash b.key c.key))
    | .SEq a b c => mixHash 18 (mixHash a.key (mixHash b.key c.key))
    | .SRefl a b => mixHash 19 (mixHash a.key b.key)
    | .SEmpty u => mixHash 20 (hash u)
    | .ElimSEmpty a b => mixHash 21 (mixHash a.key b.key)
    | .Squash a => mixHash 22 a.key
    | .MkSquash a b => mixHash 23 (mixHash a.key b.key)
    | .ElimSquash a b c => mixHash 24 (mixHash a.key (mixHash b.key c.key))
    | .UnsquashEmpty a => mixHash 25 a.key
    | .Nat => 26
    | .Zero => 27
    | .Succ a => mixHash 28 a.key
    | .NatLit n => mixHash 29 (hash n)
    | .ElimNat a b c d => mixHash 30 (mixHash (mixHash a.key b.key) (mixHash c.key d.key))
  /-- All free variables are below this. -/
  @[computed_field] looseBvars : Expr → _root_.Nat
    | .Var a => a + 1
    | .Const _ _ | .Sort _ | .Unit _ | .Triv _ | .Empty _ | .SEmpty _ | .Nat | .Zero | .NatLit _ => 0
    | .Pi a b | .Lam a b | .Sigma a b => max a.looseBvars (b.looseBvars - 1)
    | .App a b | .ElimEmpty a b | .Refl a b | .SRefl a b | .ElimSEmpty a b | .MkSquash a b => max a.looseBvars b.looseBvars
    | .Pair a b c | .Id a b c | .J a b c | .SEq a b c | .ElimSquash a b c => max (max a.looseBvars b.looseBvars) c.looseBvars
    | .Fst a | .Snd a | .Squash a | .UnsquashEmpty a | .Succ a => a.looseBvars
    | .ElimNat a b c d => max (max (max a.looseBvars b.looseBvars) c.looseBvars) d.looseBvars
  /-- Bit `i` is set if variable `i` is free. -/
  @[computed_field] free : Expr → _root_.Nat
    | .Var a => 1 <<< a
    | .Const _ _ | .Sort _ | .Unit _ | .Triv _ | .Empty _ | .SEmpty _ | .Nat | .Zero | .NatLit _ => 0
    | .Pi a b | .Lam a b | .Sigma a b => a.free ||| (b.free >>> 1)
    | .App a b | .ElimEmpty a b | .Refl a b | .SRefl a b | .ElimSEmpty a b | .MkSquash a b => a.free ||| b.free
    | .Pair a b c | .Id a b c | .J a b c | .SEq a b c | .ElimSquash a b c => a.free ||| (b.free ||| c.free)
    | .Fst a | .Snd a | .Squash a | .UnsquashEmpty a | .Succ a => a.free
    | .ElimNat a b c d => a.free ||| (b.free ||| (c.free ||| d.free))
  /-- The number of parts, up to a million. -/
  @[computed_field] size : Expr → _root_.Nat
    | .Var _ | .Const _ _ | .Sort _ | .Unit _ | .Triv _ | .Empty _ | .SEmpty _ | .Nat | .Zero | .NatLit _ => 1
    | .Pi a b | .Lam a b | .Sigma a b | .App a b | .ElimEmpty a b | .Refl a b | .SRefl a b | .ElimSEmpty a b | .MkSquash a b => min 1000000 (a.size + b.size + 1)
    | .Pair a b c | .Id a b c | .J a b c | .SEq a b c | .ElimSquash a b c => min 1000000 (a.size + b.size + c.size + 1)
    | .Fst a | .Snd a | .Squash a | .UnsquashEmpty a | .Succ a => min 1000000 (a.size + 1)
    | .ElimNat a b c d => min 1000000 (a.size + b.size + c.size + d.size + 1)
  deriving Repr

namespace Expr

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

theorem mapVars_id (e : Expr) (f : _root_.Nat → _root_.Nat → Expr)
    (cut extra : _root_.Nat) (h : ∀ c i, i < c + extra → f c i = .Var i)
    (hs : Scoped (cut + extra) e) : mapVars f cut e = e := by
  induction e generalizing cut <;>
    simp only [mapVars, Scoped, Nat.add_right_comm _ extra 1] at * <;>
    first | rfl | exact h _ _ hs | simp_all

/-! ## The same functions for programs

The compiler uses these. They don't enter a term when its `looseBvars` or its `key` settles the question, or when
both terms are the same object in memory. -/

/-- `mapVars` for an `f` that keeps bound variables. -/
def mapOpen (f : _root_.Nat → _root_.Nat → Expr) (cut : _root_.Nat) : Expr → Expr
  | .Var a => if a < cut then .Var a else f cut a
  | e@(.Pi a b) => if e.looseBvars ≤ cut then e else .Pi (mapOpen f cut a) (mapOpen f (cut + 1) b)
  | e@(.Lam a b) => if e.looseBvars ≤ cut then e else .Lam (mapOpen f cut a) (mapOpen f (cut + 1) b)
  | e@(.App a b) => if e.looseBvars ≤ cut then e else .App (mapOpen f cut a) (mapOpen f cut b)
  | e@(.Sigma a b) => if e.looseBvars ≤ cut then e else .Sigma (mapOpen f cut a) (mapOpen f (cut + 1) b)
  | e@(.Pair a b c) => if e.looseBvars ≤ cut then e else .Pair (mapOpen f cut a) (mapOpen f cut b) (mapOpen f cut c)
  | e@(.Fst a) => if e.looseBvars ≤ cut then e else .Fst (mapOpen f cut a)
  | e@(.Snd a) => if e.looseBvars ≤ cut then e else .Snd (mapOpen f cut a)
  | e@(.ElimEmpty a b) => if e.looseBvars ≤ cut then e else .ElimEmpty (mapOpen f cut a) (mapOpen f cut b)
  | e@(.Id a b c) => if e.looseBvars ≤ cut then e else .Id (mapOpen f cut a) (mapOpen f cut b) (mapOpen f cut c)
  | e@(.Refl a b) => if e.looseBvars ≤ cut then e else .Refl (mapOpen f cut a) (mapOpen f cut b)
  | e@(.J a b c) => if e.looseBvars ≤ cut then e else .J (mapOpen f cut a) (mapOpen f cut b) (mapOpen f cut c)
  | e@(.SEq a b c) => if e.looseBvars ≤ cut then e else .SEq (mapOpen f cut a) (mapOpen f cut b) (mapOpen f cut c)
  | e@(.SRefl a b) => if e.looseBvars ≤ cut then e else .SRefl (mapOpen f cut a) (mapOpen f cut b)
  | e@(.ElimSEmpty a b) => if e.looseBvars ≤ cut then e else .ElimSEmpty (mapOpen f cut a) (mapOpen f cut b)
  | e@(.Squash a) => if e.looseBvars ≤ cut then e else .Squash (mapOpen f cut a)
  | e@(.MkSquash a b) => if e.looseBvars ≤ cut then e else .MkSquash (mapOpen f cut a) (mapOpen f cut b)
  | e@(.ElimSquash a b c) => if e.looseBvars ≤ cut then e else .ElimSquash (mapOpen f cut a) (mapOpen f cut b) (mapOpen f cut c)
  | e@(.UnsquashEmpty a) => if e.looseBvars ≤ cut then e else .UnsquashEmpty (mapOpen f cut a)
  | e@(.Succ a) => if e.looseBvars ≤ cut then e else .Succ (mapOpen f cut a)
  | e@(.ElimNat a b c d) => if e.looseBvars ≤ cut then e else .ElimNat (mapOpen f cut a) (mapOpen f cut b) (mapOpen f cut c) (mapOpen f cut d)
  | .Const i ls => .Const i ls | .Sort u => .Sort u | .Unit u => .Unit u | .Triv u => .Triv u | .Empty u => .Empty u
  | .SEmpty u => .SEmpty u | .Nat => .Nat | .Zero => .Zero | .NatLit n => .NatLit n

theorem mapOpen_eq {f : _root_.Nat → _root_.Nat → Expr} (keep : ∀ c i, i < c → f c i = .Var i) (e : Expr)
    (cut : _root_.Nat) : mapOpen f cut e = mapVars f cut e := by
  have closed (e : Expr) (cut) (h : e.looseBvars ≤ cut) : e = mapVars f cut e :=
    (mapVars_id e f cut 0 keep ((looseBvars_sound ..).mp h)).symm
  induction e generalizing cut with
  | Var a => rw [mapOpen, mapVars]; split; exact (keep _ _ ‹_›).symm; rfl
  | _ => first | rfl | (rw [mapOpen]; split; exact closed _ _ ‹_›; rw [mapVars]; simp only [*])

def shiftOpen (e : Expr) (n cut : _root_.Nat) : Expr :=
  mapOpen (fun c i => if i < c then .Var i else .Var (i + n)) cut e

@[csimp] theorem shift_eq : shift = shiftOpen := by
  funext e n cut
  exact (mapOpen_eq (by intros; simp [*]) e cut).symm

def replaceOpen (e : Expr) (args : List Expr) (up cut : _root_.Nat) : Expr :=
  mapOpen (fun c i =>
    if i < c then .Var i
    else if h : i - c < args.length then
      shift (args[args.length - 1 - (i - c)]'(by omega)) c 0
    else .Var (i - args.length + up)) cut e

@[csimp] theorem replace_eq : replace = replaceOpen := by
  funext e args up cut
  exact (mapOpen_eq (by intros; simp [*]) e cut).symm

def subst (e : Expr) (args : List Expr) (cut : _root_.Nat := 0) := replace e args 0 cut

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

deriving instance DecidableEq for Expr

/-- Pairs that were found equal, by their addresses. Two equal terms can share most of their parts, each in its own way. Comparing the same
parts again and again would take a time that doubles with each level. -/
structure Seen where
  pairs : Std.HashMap (USize × USize) (PSigma fun a : Expr => PSigma fun b : Expr => a = b) := {}

/-- An answer that uses and extends the table. The addresses, and so the table, are different in each run. The `Squash` says that nothing can
depend on them: the answer is the same. -/
def Compare (p : Prop) := Squash Seen → Squash (Decidable p × Seen)

namespace Compare
variable {p q : Prop} {a b : Expr}

def pure (d : Decidable p) : Compare p := fun s => s.lift fun s => Squash.mk (d, s)

def bind (h : p ↔ q) (x : Compare p) : Compare q := fun s =>
  (x s).lift fun (d, s) => Squash.mk (@decidable_of_iff _ _ h d, s)

def and (x : Compare p) (y : Compare q) : Compare (p ∧ q) := fun s =>
  (x s).lift fun
    | (.isTrue h, s) => (y (Squash.mk s)).lift fun (d, s) => Squash.mk (@decidable_of_iff _ _ ⟨fun k => ⟨h, k⟩, And.right⟩ d, s)
    | (.isFalse h, s) => Squash.mk (.isFalse fun k => h k.1, s)

/-- What the table has. This and `keep` are functions of their own, so that the table is changed in place. -/
@[noinline] def look (u v : USize) (a b : Expr) (s : Seen) : Option (Decidable (a = b)) × Seen :=
  match s.pairs[(u, v)]? with
  | some ⟨x, y, e⟩ =>
    (some (match withPtrEqDecEq a x (fun _ => instDecidableEqExpr a x), withPtrEqDecEq b y (fun _ => instDecidableEqExpr b y) with
      | .isTrue f, .isTrue g => .isTrue (f.trans (e.trans g.symm))
      | _, _ => instDecidableEqExpr a b), s)
  | none => (none, s)

@[noinline] def keep (u v : USize) (a b : Expr) (r : Decidable (a = b) × Seen) : Decidable (a = b) × Seen :=
  match r with
  | (.isTrue h, ⟨pairs⟩) => (.isTrue h, ⟨pairs.insert (u, v) ⟨a, b, h⟩⟩)
  | r => r

/-- Compare `a` and `b`, which are at `u` and `v`, with `k` unless the addresses or the table have the answer. -/
def nodeAt (u v : USize) (a b : Expr) (k : _root_.Unit → Compare (a = b)) : Compare (a = b) := fun s =>
  if u = v then pure (withPtrEqDecEq a b fun _ => instDecidableEqExpr a b) s
  else if key : a.key = b.key then
    s.lift fun s =>
      match look u v a b s with
      | (some d, s) => Squash.mk (d, s)
      | (none, s) => (k () (Squash.mk s)).lift fun r => Squash.mk (keep u v a b r)
  else pure (.isFalse fun h => key (by rw [h])) s

/-- The table isn't part of what the addresses are asked for. Otherwise it would be copied each time. -/
def node (a b : Expr) (k : _root_.Unit → Compare (a = b)) : Compare (a = b) :=
  withPtrAddr a (fun u => withPtrAddr b (fun v => nodeAt u v a b k) fun _ _ => funext fun _ => Subsingleton.elim _ _)
    fun _ _ => funext fun _ => Subsingleton.elim _ _

def run (x : Compare p) : Decidable p := (x (Squash.mk {})).lift Prod.fst
end Compare

namespace Expr

/-- For small terms. Mostly the parts are the same objects. -/
def sameSmall (a b : Expr) : Decidable (a = b) := withPtrEqDecEq a b fun _ =>
  if key : a.key = b.key then match a, b with
    | .Pi a b, .Pi w x => @decidable_of_iff _ (a = w ∧ b = x) (by simp) (@instDecidableAnd _ _ (a.sameSmall w) (b.sameSmall x))
    | .Lam a b, .Lam w x => @decidable_of_iff _ (a = w ∧ b = x) (by simp) (@instDecidableAnd _ _ (a.sameSmall w) (b.sameSmall x))
    | .App a b, .App w x => @decidable_of_iff _ (a = w ∧ b = x) (by simp) (@instDecidableAnd _ _ (a.sameSmall w) (b.sameSmall x))
    | .Sigma a b, .Sigma w x => @decidable_of_iff _ (a = w ∧ b = x) (by simp) (@instDecidableAnd _ _ (a.sameSmall w) (b.sameSmall x))
    | .Pair a b c, .Pair w x y => @decidable_of_iff _ (a = w ∧ b = x ∧ c = y) (by simp) (@instDecidableAnd _ _ (a.sameSmall w) (@instDecidableAnd _ _ (b.sameSmall x) (c.sameSmall y)))
    | .Fst a, .Fst w => @decidable_of_iff _ (a = w) (by simp) (a.sameSmall w)
    | .Snd a, .Snd w => @decidable_of_iff _ (a = w) (by simp) (a.sameSmall w)
    | .ElimEmpty a b, .ElimEmpty w x => @decidable_of_iff _ (a = w ∧ b = x) (by simp) (@instDecidableAnd _ _ (a.sameSmall w) (b.sameSmall x))
    | .Id a b c, .Id w x y => @decidable_of_iff _ (a = w ∧ b = x ∧ c = y) (by simp) (@instDecidableAnd _ _ (a.sameSmall w) (@instDecidableAnd _ _ (b.sameSmall x) (c.sameSmall y)))
    | .Refl a b, .Refl w x => @decidable_of_iff _ (a = w ∧ b = x) (by simp) (@instDecidableAnd _ _ (a.sameSmall w) (b.sameSmall x))
    | .J a b c, .J w x y => @decidable_of_iff _ (a = w ∧ b = x ∧ c = y) (by simp) (@instDecidableAnd _ _ (a.sameSmall w) (@instDecidableAnd _ _ (b.sameSmall x) (c.sameSmall y)))
    | .SEq a b c, .SEq w x y => @decidable_of_iff _ (a = w ∧ b = x ∧ c = y) (by simp) (@instDecidableAnd _ _ (a.sameSmall w) (@instDecidableAnd _ _ (b.sameSmall x) (c.sameSmall y)))
    | .SRefl a b, .SRefl w x => @decidable_of_iff _ (a = w ∧ b = x) (by simp) (@instDecidableAnd _ _ (a.sameSmall w) (b.sameSmall x))
    | .ElimSEmpty a b, .ElimSEmpty w x => @decidable_of_iff _ (a = w ∧ b = x) (by simp) (@instDecidableAnd _ _ (a.sameSmall w) (b.sameSmall x))
    | .Squash a, .Squash w => @decidable_of_iff _ (a = w) (by simp) (a.sameSmall w)
    | .MkSquash a b, .MkSquash w x => @decidable_of_iff _ (a = w ∧ b = x) (by simp) (@instDecidableAnd _ _ (a.sameSmall w) (b.sameSmall x))
    | .ElimSquash a b c, .ElimSquash w x y => @decidable_of_iff _ (a = w ∧ b = x ∧ c = y) (by simp) (@instDecidableAnd _ _ (a.sameSmall w) (@instDecidableAnd _ _ (b.sameSmall x) (c.sameSmall y)))
    | .UnsquashEmpty a, .UnsquashEmpty w => @decidable_of_iff _ (a = w) (by simp) (a.sameSmall w)
    | .Succ a, .Succ w => @decidable_of_iff _ (a = w) (by simp) (a.sameSmall w)
    | .ElimNat a b c d, .ElimNat w x y z => @decidable_of_iff _ (a = w ∧ b = x ∧ c = y ∧ d = z) (by simp) (@instDecidableAnd _ _ (a.sameSmall w) (@instDecidableAnd _ _ (b.sameSmall x) (@instDecidableAnd _ _ (c.sameSmall y) (d.sameSmall z))))
    | a, b => instDecidableEqExpr a b
  else isFalse fun h => key (h ▸ rfl)

def compare (a b : Expr) : Compare (a = b) := if a.size < 256 then .pure (a.sameSmall b) else .node a b fun _ =>
  match a, b with
  | .Pi a b, .Pi w x => .bind (by simp) (.and (a.compare w) (b.compare x))
  | .Lam a b, .Lam w x => .bind (by simp) (.and (a.compare w) (b.compare x))
  | .App a b, .App w x => .bind (by simp) (.and (a.compare w) (b.compare x))
  | .Sigma a b, .Sigma w x => .bind (by simp) (.and (a.compare w) (b.compare x))
  | .Pair a b c, .Pair w x y => .bind (by simp) (.and (a.compare w) (.and (b.compare x) (c.compare y)))
  | .Fst a, .Fst w => .bind (by simp) (a.compare w)
  | .Snd a, .Snd w => .bind (by simp) (a.compare w)
  | .ElimEmpty a b, .ElimEmpty w x => .bind (by simp) (.and (a.compare w) (b.compare x))
  | .Id a b c, .Id w x y => .bind (by simp) (.and (a.compare w) (.and (b.compare x) (c.compare y)))
  | .Refl a b, .Refl w x => .bind (by simp) (.and (a.compare w) (b.compare x))
  | .J a b c, .J w x y => .bind (by simp) (.and (a.compare w) (.and (b.compare x) (c.compare y)))
  | .SEq a b c, .SEq w x y => .bind (by simp) (.and (a.compare w) (.and (b.compare x) (c.compare y)))
  | .SRefl a b, .SRefl w x => .bind (by simp) (.and (a.compare w) (b.compare x))
  | .ElimSEmpty a b, .ElimSEmpty w x => .bind (by simp) (.and (a.compare w) (b.compare x))
  | .Squash a, .Squash w => .bind (by simp) (a.compare w)
  | .MkSquash a b, .MkSquash w x => .bind (by simp) (.and (a.compare w) (b.compare x))
  | .ElimSquash a b c, .ElimSquash w x y => .bind (by simp) (.and (a.compare w) (.and (b.compare x) (c.compare y)))
  | .UnsquashEmpty a, .UnsquashEmpty w => .bind (by simp) (a.compare w)
  | .Succ a, .Succ w => .bind (by simp) (a.compare w)
  | .ElimNat a b c d, .ElimNat w x y z => .bind (by simp) (.and (a.compare w) (.and (b.compare x) (.and (c.compare y) (d.compare z))))
  | a, b => .pure (instDecidableEqExpr a b)

/-- The first `i` levels without the table. -/
def near (i : _root_.Nat) (a b : Expr) : Decidable (a = b) := withPtrEqDecEq a b fun _ =>
  if key : a.key = b.key then
    if a.size < 256 then a.sameSmall b else
    match i with
    | 0 => (a.compare b).run
    | i+1 => match a, b with
      | .Pi a b, .Pi w x => @decidable_of_iff _ (a = w ∧ b = x) (by simp) (@instDecidableAnd _ _ (a.near i w) (b.near i x))
      | .Lam a b, .Lam w x => @decidable_of_iff _ (a = w ∧ b = x) (by simp) (@instDecidableAnd _ _ (a.near i w) (b.near i x))
      | .App a b, .App w x => @decidable_of_iff _ (a = w ∧ b = x) (by simp) (@instDecidableAnd _ _ (a.near i w) (b.near i x))
      | .Sigma a b, .Sigma w x => @decidable_of_iff _ (a = w ∧ b = x) (by simp) (@instDecidableAnd _ _ (a.near i w) (b.near i x))
      | .Pair a b c, .Pair w x y => @decidable_of_iff _ (a = w ∧ b = x ∧ c = y) (by simp) (@instDecidableAnd _ _ (a.near i w) (@instDecidableAnd _ _ (b.near i x) (c.near i y)))
      | .Fst a, .Fst w => @decidable_of_iff _ (a = w) (by simp) (a.near i w)
      | .Snd a, .Snd w => @decidable_of_iff _ (a = w) (by simp) (a.near i w)
      | .ElimEmpty a b, .ElimEmpty w x => @decidable_of_iff _ (a = w ∧ b = x) (by simp) (@instDecidableAnd _ _ (a.near i w) (b.near i x))
      | .Id a b c, .Id w x y => @decidable_of_iff _ (a = w ∧ b = x ∧ c = y) (by simp) (@instDecidableAnd _ _ (a.near i w) (@instDecidableAnd _ _ (b.near i x) (c.near i y)))
      | .Refl a b, .Refl w x => @decidable_of_iff _ (a = w ∧ b = x) (by simp) (@instDecidableAnd _ _ (a.near i w) (b.near i x))
      | .J a b c, .J w x y => @decidable_of_iff _ (a = w ∧ b = x ∧ c = y) (by simp) (@instDecidableAnd _ _ (a.near i w) (@instDecidableAnd _ _ (b.near i x) (c.near i y)))
      | .SEq a b c, .SEq w x y => @decidable_of_iff _ (a = w ∧ b = x ∧ c = y) (by simp) (@instDecidableAnd _ _ (a.near i w) (@instDecidableAnd _ _ (b.near i x) (c.near i y)))
      | .SRefl a b, .SRefl w x => @decidable_of_iff _ (a = w ∧ b = x) (by simp) (@instDecidableAnd _ _ (a.near i w) (b.near i x))
      | .ElimSEmpty a b, .ElimSEmpty w x => @decidable_of_iff _ (a = w ∧ b = x) (by simp) (@instDecidableAnd _ _ (a.near i w) (b.near i x))
      | .Squash a, .Squash w => @decidable_of_iff _ (a = w) (by simp) (a.near i w)
      | .MkSquash a b, .MkSquash w x => @decidable_of_iff _ (a = w ∧ b = x) (by simp) (@instDecidableAnd _ _ (a.near i w) (b.near i x))
      | .ElimSquash a b c, .ElimSquash w x y => @decidable_of_iff _ (a = w ∧ b = x ∧ c = y) (by simp) (@instDecidableAnd _ _ (a.near i w) (@instDecidableAnd _ _ (b.near i x) (c.near i y)))
      | .UnsquashEmpty a, .UnsquashEmpty w => @decidable_of_iff _ (a = w) (by simp) (a.near i w)
      | .Succ a, .Succ w => @decidable_of_iff _ (a = w) (by simp) (a.near i w)
      | .ElimNat a b c d, .ElimNat w x y z => @decidable_of_iff _ (a = w ∧ b = x ∧ c = y ∧ d = z) (by simp) (@instDecidableAnd _ _ (a.near i w) (@instDecidableAnd _ _ (b.near i x) (@instDecidableAnd _ _ (c.near i y) (d.near i z))))
      | a, b => instDecidableEqExpr a b
  else isFalse fun h => key (h ▸ rfl)

def same (a b : Expr) : Decidable (a = b) := near 3 a b

instance : DecidableEq Expr := same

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
