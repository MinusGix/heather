import K1.Accept

/-! Reads the files that `heather check --wire-out` writes (`crates/k1/src/wire.rs`): first all terms, each with the
numbers of its parts, then the declarations. Nothing is proved about this. Whether the declarations are the ones
that a source file means is up to it and to the elaborator. -/

namespace K1.Read
open Nominal Checker

structure State where
  data : ByteArray
  pos : Nat := 0
  terms : Array Expr := #[]

abbrev R := StateT State (Except String)

def byte : R UInt8 := do
  let s ← get
  if h : s.pos < s.data.size then
    set { s with pos := s.pos + 1 }
    return s.data[s.pos]
  else throw "the file ends too early"

/-- `n` bytes, the lowest first. -/
def number : Nat → R Nat
  | 0 => return 0
  | n+1 => do
    let b ← byte
    return b.toNat + 256 * (← number n)

def list {α : Type} (x : R α) : R (List α) := do
  let mut out := #[]
  for _ in [0:← number 4] do out := out.push (← x)
  return out.toList

def level : R Level := do
  let floor ← number 8
  return ⟨floor, ← list (return (← number 2, ← number 8))⟩

def term : R Expr := do
  let some e := (← get).terms[← number 4]? | throw "a term that comes later"
  return e

def node : R Expr := do
  match ← byte with
  | 0 => return .Var (← number 4)
  | 1 => return .Const (← number 4) (← list level)
  | 2 => return .Sort (← level)
  | 3 => return .Pi (← term) (← term)
  | 4 => return .Lam (← term) (← term)
  | 5 => return .App (← term) (← term)
  | 6 => return .Sigma (← term) (← term)
  | 7 => return .Pair (← term) (← term) (← term)
  | 8 => return .Fst (← term)
  | 9 => return .Snd (← term)
  | 10 => return .Unit (← level)
  | 11 => return .Triv (← level)
  | 12 => return .Empty (← level)
  | 13 => return .ElimEmpty (← term) (← term)
  | 14 => return .Id (← term) (← term) (← term)
  | 15 => return .Refl (← term) (← term)
  | 16 => return .J (← term) (← term) (← term)
  | 17 => return .SEq (← term) (← term) (← term)
  | 18 => return .SRefl (← term) (← term)
  | 19 => return .SEmpty (← level)
  | 20 => return .ElimSEmpty (← term) (← term)
  | 21 => return .Squash (← term)
  | 22 => return .MkSquash (← term) (← term)
  | 23 => return .ElimSquash (← term) (← term) (← term)
  | 24 => return .UnsquashEmpty (← term)
  | 25 => return .Nat
  | 26 => return .Zero
  | 27 => return .Succ (← term)
  | 28 => return .NatLit (← number 8)
  | 29 => return .ElimNat (← term) (← term) (← term) (← term)
  | 30 => return .NatLit ((← list (number 8)).foldr (fun d n => d + 2^64 * n) 0)
  | t => throw s!"no term has the tag {t}"

/-- The sorts aren't in the file. `Decl.fill` finds them. -/
def bare {α : Type} (x : R α) : R (α × Level) := return (← x, .zero)

def field : R FieldDecl := do
  match ← byte with
  | 0 => return .Plain (← term)
  | 1 => return .Rec (← number 2) (← list term) (← list term)
  | t => throw s!"no field has the tag {t}"

def ctor : R CtorDecl := return ⟨← list (bare field), ← list term⟩

def member : R IndDecl := return ⟨← list (bare term), ← level, ← list ctor⟩

def decl : R Decl := do
  match ← byte with
  | 0 => throw "an axiom"
  | 1 => return .defn (← number 2) (← term) (← term) ((← byte) == 1)
  | 2 => do
    let k ← number 2
    let eta := (← byte) == 1
    let b := ⟨← list (bare term), ← list member⟩
    return if eta then .struct k b else .ind k b
  | 3 => return .coind (← number 2) ⟨← list (bare term), ← list (bare term), ← level, ← list (bare field)⟩
  | t => throw s!"no declaration has the tag {t}"

def file (data : ByteArray) : Except String (List Decl) :=
  let read : R (List Decl) := do
    for b in "K1\x00\x02".toUTF8 do
      if (← byte) != b then throw "not a file of declarations"
    for _ in [0:← number 4] do
      let e ← node
      modify fun s => { s with terms := s.terms.push e }
    let out ← list decl
    if (← get).pos ≠ data.size then throw "something follows the declarations"
    return out
  (read.run { data }).map (·.1)

end K1.Read
