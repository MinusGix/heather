import K1.Read

/-! Writes declarations in the format that `Read.lean` reads. `check` compares the result with the file, byte by byte.
So the declarations that it checks are all of the file, with nothing left out or exchanged. A mistake that both
directions have in common wouldn't be found, such as the same wrong number for `Fst` and `Snd`. -/

namespace K1.Write
open Nominal Checker

structure State where
  /-- What each term got written as: its place in the list. -/
  seen : Std.HashMap Expr Nat := {}
  /-- The terms, each after its parts. -/
  terms : ByteArray := .empty
  decls : ByteArray := .empty

abbrev W := StateM State

/-- `n` as `k` bytes, the lowest first. -/
def number : Nat → Nat → ByteArray → ByteArray
  | 0, _, b => b
  | k+1, n, b => number k (n / 256) (b.push (.ofNat (n % 256)))

def level (l : Level) (b : ByteArray) : ByteArray :=
  l.params.foldl (fun b (i, k) => number 8 k (number 2 i b)) (number 4 l.params.length (number 8 l.floor b))

/-- A number as digits of 64 bits, the lowest first. -/
partial def digits (n : Nat) : List Nat := if n = 0 then [] else n % 2^64 :: digits (n / 2^64)

/-- The place of `e` in the list. A term that isn't there yet is put there, after its parts. -/
partial def term (e : Expr) : W Nat := do
  if let some i := (← get).seen[e]? then return i
  let node (tag : UInt8) (parts : List Expr) : W ByteArray := do
    return (← parts.mapM term).foldl (fun b i => number 4 i b) ⟨#[tag]⟩
  let plain (tag : UInt8) (l : Level) : W ByteArray := return level l ⟨#[tag]⟩
  let bytes ← match e with
    | .Var i => pure (number 4 i ⟨#[0]⟩)
    | .Const c ls => pure (ls.foldl (fun b l => level l b) (number 4 ls.length (number 4 c ⟨#[1]⟩)))
    | .Sort l => plain 2 l
    | .Pi a b => node 3 [a, b]
    | .Lam a b => node 4 [a, b]
    | .App f a => node 5 [f, a]
    | .Sigma a b => node 6 [a, b]
    | .Pair t a b => node 7 [t, a, b]
    | .Fst p => node 8 [p]
    | .Snd p => node 9 [p]
    | .Unit l => plain 10 l
    | .Triv l => plain 11 l
    | .Empty l => plain 12 l
    | .ElimEmpty m t => node 13 [m, t]
    | .Id t a b => node 14 [t, a, b]
    | .Refl t x => node 15 [t, x]
    | .J m b p => node 16 [m, b, p]
    | .SEq t a b => node 17 [t, a, b]
    | .SRefl t x => node 18 [t, x]
    | .SEmpty l => plain 19 l
    | .ElimSEmpty m t => node 20 [m, t]
    | .Squash t => node 21 [t]
    | .MkSquash t x => node 22 [t, x]
    | .ElimSquash m b p => node 23 [m, b, p]
    | .UnsquashEmpty t => node 24 [t]
    | .Nat => node 25 []
    | .Zero => node 26 []
    | .Succ t => node 27 [t]
    | .NatLit n => pure <|
      if n < 2^64 then number 8 n ⟨#[28]⟩
      else let ds := digits n; ds.foldl (fun b d => number 8 d b) (number 4 ds.length ⟨#[30]⟩)
    | .ElimNat m b s t => node 29 [m, b, s, t]
  modifyGet fun s => (s.seen.size, { s with seen := s.seen.insert e s.seen.size, terms := s.terms ++ bytes })

def put (f : ByteArray → ByteArray) : W Unit := modify fun s => { s with decls := f s.decls }
def tag (b : UInt8) : W Unit := put (·.push b)
def use (e : Expr) : W Unit := do let i ← term e; put (number 4 i)
def list {α : Type} (f : α → W Unit) (xs : List α) : W Unit := do put (number 4 xs.length); xs.forM f

def field : FieldDecl → W Unit
  | .Plain t => do tag 0; use t
  | .Rec j ts is => do tag 1; put (number 2 j); list use ts; list use is

def ctor (c : CtorDecl) : W Unit := do list (field ·.1) c.fields; list use c.results

def member (m : IndDecl) : W Unit := do list (use ·.1) m.indices; put (level m.sort); list ctor m.ctors

def block (k : Nat) (eta : UInt8) (b : IndBlock) : W Unit := do
  tag 2; put (number 2 k); tag eta; list (use ·.1) b.params; list member b.members

def decl : Decl → W Unit
  | .defn k t v r => do tag 1; put (number 2 k); use t; use v; tag (if r then 1 else 0)
  | .ind k b => block k 0 b
  | .struct k b => block k 1 b
  | .coind k d => do
    tag 3; put (number 2 k); list (use ·.1) d.params; list (use ·.1) d.indices; put (level d.sort)
    list (field ·.1) d.fields

def file (ds : List Decl) : ByteArray :=
  let ((), s) := (list decl ds).run {}
  number 4 s.seen.size "K1\x00\x02".toUTF8 ++ s.terms ++ s.decls

/-- Every kind of term and declaration comes back as it was. -/
def sample : List Decl :=
  let (x, y, l) := (Expr.Var 0, Expr.Var 1, (⟨1, [(0, 2), (3, 0)]⟩ : Level))
  let all : List Expr := [.Const 7 [l, .zero], .Sort l, .Pi x y, .Lam x y, .App x y, .Sigma x y, .Pair x y x, .Fst x, .Snd x,
    .Unit l, .Triv l, .Empty l, .ElimEmpty x y, .Id x y x, .Refl x y, .J x y x, .SEq x y x, .SRefl x y, .SEmpty l,
    .ElimSEmpty x y, .Squash x, .MkSquash x y, .ElimSquash x y x, .UnsquashEmpty x, .Nat, .Zero, .Succ x, .NatLit 300,
    .NatLit (2^64 - 1), .NatLit (2^64), .NatLit (3^200), .ElimNat x y x y]
  let fields := [(.Plain x, .zero), (.Rec 2 [x, y] [y], .zero)]
  let b := ⟨[(x, .zero), (y, .zero)], [⟨[(y, .zero)], l, [⟨fields, [x]⟩, ⟨[], []⟩]⟩]⟩
  all.map (.defn 2 x · true) ++ [.defn 0 y x false, .ind 1 b, .struct 300 b, .coind 1 ⟨[(x, .zero)], [], l, fields⟩]

def terms : List Decl → List Expr
  | .defn _ t v _ :: ds => t :: v :: terms ds
  | _ :: ds => terms ds
  | [] => []

#guard ((Read.file (file sample)).toOption.map fun ds => (terms ds, (file ds).data)) = some (terms sample, (file sample).data)
#guard (Read.file ((file sample).push 0)).toOption.isNone

end K1.Write
