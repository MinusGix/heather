-- Copyright 2026 The Heather Authors
-- SPDX-License-Identifier: Apache-2.0
--
-- Writes lib/_tests/x86/x86_bits_tests.hthr: the results the upstream Lean
-- definitions of X86/Base/Bits.lean give on chosen inputs, as Heather
-- theorems about the copy in lib/x86/base/bits.hthr. Run from
-- x86-model/x86/lean of the upstream checkout (lib/x86/README.md §5).
import X86.Base.Bits

open X86

/-- A Heather word: `Bits::ofNat(n, v)`. -/
def hw (n v : Nat) : String := s!"Bits::ofNat({n}, {v})"

def hbool (b : Bool) : String := if b then "True" else "False"

def hint (i : Int) : String := if i < 0 then s!"(-{i.natAbs}: Int)" else s!"({i}: Int)"

def hlist (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

/-- One theorem, proved by evaluation. -/
def row (name expr value : String) : String :=
  s!"theorem {name}(): {expr} = {value} " ++ "{ refl }"

def number (stem : String) (rows : List (String × String)) : List String :=
  rows.zipIdx.map fun r => row s!"{stem}_{r.2}" r.1.1 r.1.2

def cross {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x, y)

/-- Words at the edges a translation gets wrong: no bits, one bit, the sign bit alone, all ones,
a mixed pattern, and the same at 64 and 128 bits. -/
def words : List (Nat × Nat) :=
  [(0, 0), (1, 0), (1, 1), (8, 0), (8, 0x80), (8, 0xFF), (8, 0xA5), (16, 0x8001), (32, 0xDEADBEEF),
   (64, 0), (64, 0x8000000000000000), (64, 0xFFFFFFFFFFFFFFFF), (64, 0x0123456789ABCDEF),
   (128, 0x80000000000000000000000000000001)]

def small : List (Nat × Nat) := [(0, 0), (1, 1), (8, 0x80), (8, 0xA5), (16, 0x8001), (64, 0x0123456789ABCDEF)]

def counts : List Nat := [0, 1, 7, 8, 63, 64, 65]

def widths : List Nat := [0, 1, 8, 16, 64, 128]

def ints : List Int := [0, 1, -1, 127, -128, 128, -129, 255, -256, 9223372036854775807, -9223372036854775808]

def pairs : List ((Nat × Nat) × (Nat × Nat)) :=
  [((8, 0), (8, 0)), ((8, 1), (8, 2)), ((8, 2), (8, 1)), ((8, 0x7F), (8, 0x80)), ((8, 0x80), (8, 0x7F)),
   ((8, 0xFF), (8, 0)), ((8, 0xFF), (8, 0xFF)), ((0, 0), (0, 0)),
   ((64, 0x7FFFFFFFFFFFFFFF), (64, 0x8000000000000000)), ((64, 0xFFFFFFFFFFFFFFFF), (64, 1))]

/-- A fixed pseudo-random sequence, so that the operators also meet operands nobody chose. -/
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

def mixed (n : Nat) (seed count : Nat) : List ((Nat × Nat) × (Nat × Nat)) :=
  (List.range count).map fun i =>
    let a := lcg (seed + 2 * i)
    let b := lcg (lcg (seed + 2 * i + 1))
    ((n, (a * 2 ^ 64 + b) % 2 ^ n), (n, (b * 2 ^ 64 + a) % 2 ^ n >>> (i % 3 * (n / 3))))

def operands : List ((Nat × Nat) × (Nat × Nat)) :=
  pairs ++ mixed 1 1 4 ++ mixed 8 2 8 ++ mixed 16 3 8 ++ mixed 32 4 8 ++ mixed 64 5 12 ++ mixed 128 6 8

def flagLists : List (List (Nat × Bool)) :=
  [[], [(0, true)], [(7, true), (0, true)], [(3, true), (3, false)], [(3, false), (3, true)],
   [(8, true)], [(63, true), (64, true), (1, true)]]

def hflags (fs : List (Nat × Bool)) : String :=
  hlist (fs.map fun f => s!"Pair({f.1}, {hbool f.2})")

def laneLists : List (Nat × List Nat) :=
  [(8, []), (8, [0x12]), (8, [0x12, 0x34]), (8, [0xFF, 0xFF, 0xFF]), (4, [0xF, 0x1, 0x2]), (1, [1, 0, 1, 1]),
   (0, [0, 0]), (16, [0xBEEF, 0xDEAD, 0x1])]

def hwords (w : Nat) (xs : List Nat) : String := hlist (xs.map (hw w))

def wordsOf (w : Nat) (xs : List Nat) : List (Bits w) := xs.map (Bits.ofNat w)

def masks : List ((Nat × Nat) × Nat) :=
  [((8, 0xA5), 0x0F), ((8, 0xA5), 0xF0), ((8, 0xA5), 0x55), ((8, 0xFF), 0x00), ((8, 0x00), 0xFF),
   ((0, 0), 0), ((64, 0x0123456789ABCDEF), 0xFF00FF00FF00FF00), ((64, 0xFFFFFFFFFFFFFFFF), 0x8000000000000001)]

def rows : List String :=
  number "ofNat" ((cross widths [0, 1, 255, 256, 65535, 18446744073709551616 + 5]).map fun (n, v) =>
    (s!"{hw n v}.toNat()", toString (Bits.ofNat n v).toNat))
  ++ number "ofBool" ((cross [0, 1, 8] [false, true]).map fun (n, b) =>
    (s!"Bits::ofBool({n}, {hbool b}).toNat()", toString (Bits.ofBool n b).toNat))
  ++ number "allOnes" (widths.map fun n => (s!"Bits::allOnes({n}).toNat()", toString (Bits.allOnes n).toNat))
  ++ number "bit" ((cross words counts).map fun ((n, v), i) =>
    (s!"{hw n v}.bit({i})", hbool ((Bits.ofNat n v).bit i)))
  ++ number "msb" (words.map fun (n, v) => (s!"{hw n v}.msb()", hbool (Bits.ofNat n v).msb))
  ++ number "toInt" (words.map fun (n, v) => (s!"{hw n v}.toInt()", hint (Bits.ofNat n v).toInt))
  ++ number "ofInt" ((cross [0, 1, 8, 64] ints).map fun (n, i) =>
    (s!"Bits::ofInt({n}, {hint i}).toNat()", toString (Bits.ofInt n i).toNat))
  ++ number "ult" (operands.map fun ((n, a), (_, b)) =>
    (s!"{hw n a}.ult({hw n b})", hbool ((Bits.ofNat n a).ult (Bits.ofNat n b))))
  ++ number "ule" (operands.map fun ((n, a), (_, b)) =>
    (s!"{hw n a}.ule({hw n b})", hbool ((Bits.ofNat n a).ule (Bits.ofNat n b))))
  ++ number "slt" (operands.map fun ((n, a), (_, b)) =>
    (s!"{hw n a}.slt({hw n b})", hbool ((Bits.ofNat n a).slt (Bits.ofNat n b))))
  ++ number "sle" (operands.map fun ((n, a), (_, b)) =>
    (s!"{hw n a}.sle({hw n b})", hbool ((Bits.ofNat n a).sle (Bits.ofNat n b))))
  ++ number "sshiftRight" ((cross small counts).map fun ((n, v), k) =>
    (s!"{hw n v}.sshiftRight({k}).toNat()", toString ((Bits.ofNat n v).sshiftRight k).toNat))
  ++ number "zext" ((cross small widths).map fun ((n, v), m) =>
    (s!"{hw n v}.zext({m}).toNat()", toString ((Bits.ofNat n v).zext m).toNat))
  ++ number "sext" ((cross small widths).map fun ((n, v), m) =>
    (s!"{hw n v}.sext({m}).toNat()", toString ((Bits.ofNat n v).sext m).toNat))
  ++ number "slice" ((cross (cross small [0, 1, 4, 8, 63, 64]) [0, 1, 4, 8, 64]).map fun (((n, v), lo), len) =>
    (s!"Bits::slice({hw n v}, {lo}, {len}).toNat()", toString ((Bits.ofNat n v).slice lo len).toNat))
  ++ number "field" ((cross (cross small [0, 3, 60]) [0, 1, 5, 12]).map fun (((n, v), lo), len) =>
    (s!"{hw n v}.field({lo}, {len})", toString ((Bits.ofNat n v).field lo len)))
  ++ number "splice" ((cross (cross small [0, 3, 8, 60, 64]) [(0, 0), (1, 1), (1, 0), (4, 0x9), (8, 0xFF)]).map fun (((n, v), lo), (m, y)) =>
    (s!"{hw n v}.splice({lo}, {hw m y}).toNat()",
      toString ((Bits.ofNat n v).splice lo (Bits.ofNat m y)).toNat))
  ++ number "setBit" ((cross (cross small [0, 1, 7, 15, 63, 64]) [false, true]).map fun (((n, v), i), b) =>
    (s!"{hw n v}.setBit({i}, {hbool b}).toNat()", toString ((Bits.ofNat n v).setBit i b).toNat))
  ++ number "ofFlags" ((cross [0, 8, 64] flagLists).map fun (n, fs) =>
    (s!"Bits::ofFlags({n}, {hflags fs}).toNat()", toString (Bits.ofFlags n fs).toNat))
  ++ number "lane" ((cross (cross small [0, 1, 8, 16]) [0, 1, 3, 7, 8]).map fun (((n, v), w), i) =>
    (s!"{hw n v}.lane({w}, {i}).toNat()", toString ((Bits.ofNat n v).lane w i).toNat))
  ++ number "ofList" ((cross [0, 8, 16, 64] laneLists).map fun (n, (w, xs)) =>
    (s!"Bits::ofList({n}, {hwords w xs}, w := {w}).toNat()", toString (Bits.ofList n (wordsOf w xs)).toNat))
  ++ number "ofLanes" ([(64, 8), (64, 16), (16, 8), (8, 8), (8, 16), (8, 0), (0, 8), (12, 8)].map fun (n, w) =>
    (s!"Bits::ofLanes({n}, {w}, λ i => Bits::ofNat({w}, 3 * i + 1)).toNat()",
      toString (Bits.ofLanes n w fun i => Bits.ofNat w (3 * i + 1)).toNat))
  ++ number "toBytes" (words.map fun (n, v) =>
    (s!"{hw n v}.toBytes().map(λ b => b.toNat())", hlist ((Bits.ofNat n v).toBytes.map fun b => toString b.toNat)))
  ++ number "ofBytes" ((cross [0, 8, 16, 64] (laneLists.filter (·.1 == 8))).map fun (n, (w, xs)) =>
    (s!"Bits::ofBytes({n}, {hwords w xs}).toNat()", toString (Bits.ofBytes n (wordsOf 8 xs)).toNat))
  ++ number "subsetOf" ([(0, 0), (0, 5), (5, 0), (5, 5), (5, 7), (7, 5), (0x8000000000000000, 0xFFFFFFFFFFFFFFFF),
      (0xFFFFFFFFFFFFFFFF, 0x7FFFFFFFFFFFFFFF)].map fun (a, b) =>
    (s!"{hw 64 a}.subsetOf({hw 64 b})", hbool ((Bits.ofNat 64 a).subsetOf (Bits.ofNat 64 b))))
  ++ number "onePositions" (words.map fun (n, v) =>
    (s!"{hw n v}.onePositions()", hlist ((Bits.ofNat n v).onePositions.map toString)))
  ++ number "pdep" (masks.map fun ((n, v), m) =>
    (s!"{hw n v}.pdep({hw n m}).toNat()", toString ((Bits.ofNat n v).pdep (Bits.ofNat n m)).toNat))
  ++ number "pext" (masks.map fun ((n, v), m) =>
    (s!"{hw n v}.pext({hw n m}).toNat()", toString ((Bits.ofNat n v).pext (Bits.ofNat n m)).toNat))

/-- The operators the model uses on words, on the same inputs. -/
def operatorRows : List String :=
  let bin (stem : String) (h : String → String → String) (f : (n : Nat) → Bits n → Bits n → Bits n) :=
    number stem (operands.map fun ((n, a), (_, b)) =>
      (s!"({h (hw n a) (hw n b)}).toNat()", toString (f n (Bits.ofNat n a) (Bits.ofNat n b)).toNat))
  let infixOp (op : String) : String → String → String := fun a b => s!"{a} {op} {b}"
  bin "add" (infixOp "+") (fun _ x y => x + y) ++ bin "sub" (infixOp "-") (fun _ x y => x - y)
  ++ bin "mul" (infixOp "*") (fun _ x y => x * y)
  ++ bin "div" (fun a b => s!"Bits::udiv({a}, {b})") (fun _ x y => x / y)
  ++ bin "mod" (infixOp "%") (fun _ x y => x % y)
  ++ bin "and" (infixOp "&") (fun _ x y => x &&& y) ++ bin "or" (infixOp "|") (fun _ x y => x ||| y)
  ++ bin "xor" (infixOp "⊕") (fun _ x y => x ^^^ y)
  ++ number "neg" (words.map fun (n, v) => (s!"(-{hw n v}).toNat()", toString (-(Bits.ofNat n v)).toNat))
  ++ number "not" (words.map fun (n, v) => (s!"(~{hw n v}).toNat()", toString (~~~(Bits.ofNat n v)).toNat))
  ++ number "shl" ((cross small counts).map fun ((n, v), k) =>
    (s!"({hw n v} << {k}).toNat()", toString ((Bits.ofNat n v) <<< k).toNat))
  ++ number "shr" ((cross small counts).map fun ((n, v), k) =>
    (s!"({hw n v} >> {k}).toNat()", toString ((Bits.ofNat n v) >>> k).toNat))
  ++ number "append" ((cross small [(0, 0), (1, 1), (8, 0x5A), (64, 0xFFFFFFFFFFFFFFFF)]).map fun ((n, a), (m, b)) =>
    (s!"Bits::append({hw n a}, {hw m b}).toNat()", toString ((Bits.ofNat n a) ++ (Bits.ofNat m b)).toNat))
  ++ number "beq" (operands.map fun ((n, a), (_, b)) =>
    (s!"({hw n a} == {hw n b})", hbool ((Bits.ofNat n a) == (Bits.ofNat n b))))
  ++ number "bne" (operands.map fun ((n, a), (_, b)) =>
    (s!"({hw n a} != {hw n b})", hbool ((Bits.ofNat n a) != (Bits.ofNat n b))))

def header : String :=
"// Generated by lib/x86/evidence/lean/BitsVectors.lean from the upstream Lean
// model (lib/x86/README.md has the commit). Do not edit: regenerate.
//
// Each theorem states a result the upstream definition of
// X86/Base/Bits.lean, or a Lean operator the model uses on words, gives on
// one input, and is proved of the copy in lib/x86/base/bits.hthr by
// evaluation.

import bool;
import nat;
import int;
import list;
import pair;
import bitvec;
import x86::base::bits;
"

def main : IO Unit := do
  IO.println header
  IO.println "// The model's functions."
  for r in rows do IO.println r
  IO.println ""
  IO.println "// The operators."
  for r in operatorRows do IO.println r
