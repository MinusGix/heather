-- Copyright 2026 The Heather Authors
-- SPDX-License-Identifier: Apache-2.0
--
-- Writes lib/_tests/x86/x86_base_tests.hthr: the results the upstream Lean
-- definitions of X86/Base/{Size,Table,Address}.lean, and the functions of
-- Lean's core library the copy's prelude restates, give on chosen inputs,
-- as Heather theorems about lib/x86/base. Run from x86-model/x86/lean of the
-- upstream checkout (lib/x86/README.md §5).
import X86.Base.Address

open X86

def hw (n v : Nat) : String := s!"Bits::ofNat({n}, {v})"

def hbool (b : Bool) : String := if b then "True" else "False"

def hlist (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

def hnats (xs : List Nat) : String := hlist (xs.map toString)

def row (name expr value : String) : String :=
  s!"theorem {name}(): {expr} = {value} " ++ "{ refl }"

def number (stem : String) (rows : List (String × String)) : List String :=
  rows.zipIdx.map fun r => row s!"{stem}_{r.2}" r.1.1 r.1.2

def cross {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x, y)

/-! The sizes, with the names the copy gives their cases. -/

def hSize : Size → String
  | .b8 => "B8" | .b16 => "B16" | .b32 => "B32" | .b64 => "B64"

def hSize16Up : Size16Up → String
  | .b16 => "Size16Up_B16" | .b32 => "Size16Up_B32" | .b64 => "Size16Up_B64"

def hSize32Up : Size32Up → String
  | .b32 => "Size32Up_B32" | .b64 => "Size32Up_B64"

def hSize32Down : Size32Down → String
  | .b8 => "Size32Down_B8" | .b16 => "Size32Down_B16" | .b32 => "Size32Down_B32"

def hSize16Down : Size16Down → String
  | .b8 => "Size16Down_B8" | .b16 => "Size16Down_B16"

def hSize16To32 : Size16To32 → String
  | .b16 => "Size16To32_B16" | .b32 => "Size16To32_B32"

def sizeRows : List String :=
  number "size_bits" ([Size.b8, .b16, .b32, .b64].map fun s => (s!"{hSize s}.bits()", toString s.bits))
  ++ number "size_bytes" ([Size.b8, .b16, .b32, .b64].map fun s => (s!"{hSize s}.bytes()", toString s.bytes))
  ++ number "size16up" ([Size16Up.b16, .b32, .b64].flatMap fun s =>
      [(s!"{hSize16Up s}.size()", hSize s.size), (s!"{hSize16Up s}.bits()", toString s.bits),
       (s!"{hSize16Up s}.bytes()", toString s.bytes)])
  ++ number "size32up" ([Size32Up.b32, .b64].flatMap fun s =>
      [(s!"{hSize32Up s}.size()", hSize s.size), (s!"{hSize32Up s}.bits()", toString s.bits),
       (s!"{hSize32Up s}.bytes()", toString s.bytes), (s!"{hSize32Up s}.embed()", hSize16Up s.embed)])
  ++ number "size32down" ([Size32Down.b8, .b16, .b32].map fun s => (s!"{hSize32Down s}.size()", hSize s.size))
  ++ number "size16down" ([Size16Down.b8, .b16].map fun s => (s!"{hSize16Down s}.size()", hSize s.size))
  ++ number "size16to32" ([Size16To32.b16, .b32].map fun s => (s!"{hSize16To32 s}.size()", hSize s.size))

/-! Tables. Each is built by the same calls on both sides and read at keys around the change. -/

def keys : List Nat := [0, 4, 5, 6, 7, 8, 9, 100]

def tableRows : List String :=
  let base : Table Nat Nat := Table.ofFn fun k => k + 1
  let hbase := "Table::ofFn(λ (k: Nat) => k + 1)"
  number "table_ofFn" (keys.map fun k => (s!"{hbase}.get({k})", toString (base.get k)))
  ++ number "table_const" (keys.map fun k =>
      (s!"Table::const<Nat, Nat>(7).get({k})", toString ((Table.const 7 : Table Nat Nat).get k)))
  ++ number "table_set" (keys.map fun k =>
      (s!"{hbase}.set(5, 50).set(7, 70).set(5, 51).get({k})", toString ((((base.set 5 50).set 7 70).set 5 51).get k)))
  ++ number "table_map" (keys.map fun k =>
      (s!"{hbase}.set(5, 50).map(λ v => v * 2).get({k})", toString (((base.set 5 50).map fun v => v * 2).get k)))
  ++ number "table_cover" ((cross [(5, 3), (5, 0), (0, 1), (8, 100)] keys).map fun ((first, count), k) =>
      (s!"{hbase}.cover({first}, {count}, λ j => j * 10).get({k})",
        toString ((base.cover first count fun j => j * 10).get k)))

/-! Addresses and bytes. -/

def locs : List Loc := [[], [10], [10, 11, 12], [12, 11, 10], [4095, 4096], [7, 7]]

def hbytes (bs : Bytes) : String := hlist (bs.map fun b => s!"Pair({b.1}, {hw 8 b.2.toNat})")

def shownBytes (bs : Bytes) : String := hlist (bs.map fun b => s!"Pair({b.1}, {b.2.toNat})")

def byteLists : List Bytes :=
  [[], [(10, 0x11#8)], [(10, 0x11#8), (11, 0x22#8)], [(10, 0x11#8), (10, 0x33#8)], [(12, 0xFF#8), (10, 0x00#8)]]

/-- Memory holding the low byte of each address plus one. -/
def memory : Contents := Table.ofFn fun a => Bits.ofNat 8 (a + 1)

def hmemory : String := "Table::ofFn(λ (a: PAddr) => Bits::ofNat(8, a + 1))"

def addressRows : List String :=
  number "overlap" ((cross locs locs).map fun (l, m) =>
      (s!"overlap({hnats l}, {hnats m})", hbool (overlap l m)))
  ++ number "place" ((cross locs [(24, 0x123456), (8, 0xAB), (64, 0x0123456789ABCDEF), (0, 0)]).map fun (l, (n, v)) =>
      (s!"Loc::place({hnats l}, {hw n v}).map(λ b => Pair(b.fst, b.snd.toNat()))",
        shownBytes (Loc.place l (Bits.ofNat n v))))
  ++ number "change" ((cross locs [((16, 0x1234), 0xABCD), ((8, 0), 0xFF)]).map fun (l, ((n, a), b)) =>
      (s!"Loc::change({hnats l}, {hw n a}, {hw n b}).map(λ c => Pair(c.addr, Pair(c.old.toNat(), c.new.toNat())))",
        hlist ((Loc.change l (Bits.ofNat n a) (Bits.ofNat n b)).map fun c =>
          s!"Pair({c.addr}, Pair({c.old.toNat}, {c.new.toNat}))")))
  ++ number "bytes_loc" (byteLists.map fun bs => (s!"Bytes::loc({hbytes bs})", hnats bs.loc))
  ++ number "old_new" (locs.flatMap fun l =>
      let cs := Loc.change l (Bits.ofNat 16 0x1234) (Bits.ofNat 16 0xABCD)
      let hcs := s!"Loc::change({hnats l}, {hw 16 0x1234}, {hw 16 0xABCD})"
      [(s!"oldBytes({hcs}).map(λ b => Pair(b.fst, b.snd.toNat()))", shownBytes (oldBytes cs)),
       (s!"newBytes({hcs}).map(λ b => Pair(b.fst, b.snd.toNat()))", shownBytes (newBytes cs))])
  ++ number "byteAfter" ((cross [9, 10, 11, 12] byteLists).map fun (a, bs) =>
      (s!"byteAfter({a}, {hw 8 0x77}, {hbytes bs}).toNat()", toString (byteAfter a (0x77#8) bs).toNat))
  ++ number "holds" (([[], [(10, 11#8)], [(10, 11#8), (11, 12#8)], [(10, 11#8), (11, 13#8)], [(255, 0#8)], [(255, 1#8)]] :
      List Bytes).map fun bs => (s!"Contents::holds({hmemory}, {hbytes bs})", hbool (memory.holds bs)))
  ++ number "write" ((cross byteLists [9, 10, 11, 12]).map fun (bs, a) =>
      (s!"Contents::write({hmemory}, {hbytes bs}).get({a}).toNat()", toString ((memory.write bs).get a).toNat))
  ++ number "read" ((cross [0, 8, 16, 24, 64] locs).map fun (n, l) =>
      (s!"Contents::read({hmemory}, {n}, {hnats l}).toNat()", toString (memory.read n l).toNat))
  ++ number "canonicalAt" ((cross [0, 1, 48, 57, 64, 65]
      [0, 0x00007FFFFFFFFFFF, 0x0000800000000000, 0xFFFF800000000000, 0xFFFF7FFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF,
       0x00FFFFFFFFFFFFFF, 0x0100000000000000, 0xFF00000000000000, 0x8000000000000000]).map fun (w, la) =>
      (s!"canonicalAt({w}, {hw 64 la})", hbool (canonicalAt w (Bits.ofNat 64 la))))
  ++ number "wrap" ((cross [Size32Up.b32, .b64] [0, 0xFFFFFFFF, 0x100000000, 0x0123456789ABCDEF, 0xFFFFFFFFFFFFFFFF]).map
      fun (s, x) => (s!"{hSize32Up s}.wrap({hw 64 x}).toNat()", toString (s.wrap (Bits.ofNat 64 x)).toNat))

/-! What the copy's prelude restates from Lean's core library, and the core functions the base files
call under a Heather name. -/

def coreRows : List String :=
  number "zipIdx" ([[], [5], [5, 6, 7]].map fun (xs : List Nat) =>
      (s!"({hnats xs}: List<Nat>).zipIdx()", hlist (xs.zipIdx.map fun p => s!"Pair({p.1}, {p.2})")))
  ++ number "contains" ((cross [[], [5], [5, 6, 7]] [5, 7, 8]).map fun ((xs : List Nat), a) =>
      (s!"({hnats xs}: List<Nat>).contains({a})", hbool (xs.contains a)))
  ++ number "getD" ((cross [[], [5], [5, 6, 7]] [0, 1, 2, 3]).map fun ((xs : List Nat), i) =>
      (s!"({hnats xs}: List<Nat>).getD({i}, 9)", toString (xs.getD i 9)))
  ++ number "nat_div" ((cross [0, 1, 7, 64, 255] [0, 1, 2, 8, 300]).map fun ((a : Nat), (b : Nat)) =>
      (s!"({a}: Nat) / {b}", toString (a / b)))
  ++ number "nat_mod" ((cross [0, 1, 7, 64, 255] [0, 1, 2, 8, 300]).map fun ((a : Nat), (b : Nat)) =>
      (s!"({a}: Nat) % {b}", toString (a % b)))
  ++ number "nat_sub" ((cross [0, 1, 7] [0, 1, 8]).map fun ((a : Nat), (b : Nat)) =>
      (s!"({a}: Nat) - {b}", toString (a - b)))
  ++ number "nat_pow" ((cross [0, 1, 2, 10] [0, 1, 8, 64]).map fun ((a : Nat), (b : Nat)) =>
      (s!"({a}: Nat) ^ {b}", toString (a ^ b)))
  ++ number "range" ([0, 1, 4].map fun n => (s!"List::range({n})", hnats (List.range n)))
  ++ number "foldl" ([[], [1], [1, 2, 3]].map fun (xs : List Nat) =>
      (s!"({hnats xs}: List<Nat>).foldl(λ acc x => 10 * acc + x, 0)", toString (xs.foldl (fun acc x => 10 * acc + x) 0)))
  ++ number "foldr" ([[], [1], [1, 2, 3]].map fun (xs : List Nat) =>
      (s!"({hnats xs}: List<Nat>).foldr(λ x acc => 10 * acc + x, 0)", toString (xs.foldr (fun x acc => 10 * acc + x) 0)))

/-! The rest of the core functions the model calls. Those the prelude restates carry Lean's name;
the others are the standard library's under the name in the row. -/

def hopt (o : Option String) : String := match o with | none => "None" | some s => s!"Some({s})"

def hnat (o : Option Nat) : String := hopt (o.map toString)

def hpairs (xs : List (Nat × Nat)) : String := hlist (xs.map fun p => s!"Pair({p.1}, {p.2})")

def lists : List (List Nat) := [[], [5], [5, 6, 7], [7, 5, 7, 6]]

def hl (xs : List Nat) : String := s!"({hnats xs}: List<Nat>)"

def ho (o : Option Nat) : String := s!"({hnat o}: Option<Nat>)"

def pairLists : List (List (Nat × Nat)) := [[], [(1, 10)], [(1, 10), (2, 20), (1, 30)]]

def opts : List (Option Nat) := [none, some 3, some 8]

def moreCoreRows : List String :=
  number "flatMap" (lists.map fun xs =>
      (s!"{hl xs}.flatMap(λ x => List::range_from(x, 2))", hnats (xs.flatMap fun x => [x, x + 1])))
  ++ number "flatten" ([[], [[]], [[1], [2, 3]], [[], [4], [], [5, 6]]].map fun (xss : List (List Nat)) =>
      (s!"({hlist (xss.map hnats)}: List<List<Nat>>).flatten()", hnats xss.flatten))
  ++ number "isEmpty" (lists.map fun xs => (s!"{hl xs}.isEmpty()", hbool xs.isEmpty))
  ++ number "takeWhile" ((cross lists [5, 6, 8]).map fun (xs, a) =>
      (s!"{hl xs}.takeWhile(λ x => x < {a})", hnats (xs.takeWhile (· < a))))
  ++ number "idxOf" ((cross lists [5, 7, 8]).map fun (xs, a) => (s!"{hl xs}.idxOf({a})", toString (xs.idxOf a)))
  ++ number "lookup" ((cross pairLists [1, 2, 3]).map fun (xs, a) =>
      (s!"({hpairs xs}: List<Pair<Nat, Nat>>).lookup({a})", hnat (xs.lookup a)))
  ++ number "filterMap" (lists.map fun xs =>
      (s!"{hl xs}.filterMap(λ x => if x % 2 == 1 " ++ "{ Some(x * 10) } else { None })",
        hnats (xs.filterMap fun x => if x % 2 == 1 then some (x * 10) else none)))
  ++ number "findSome" (lists.map fun xs =>
      (s!"{hl xs}.findSome(λ x => if x % 2 == 0 " ++ "{ Some(x * 10) } else { None })",
        hnat (xs.findSome? fun x => if x % 2 == 0 then some (x * 10) else none)))
  ++ number "eraseIdx" ((cross lists [0, 1, 3, 4]).map fun (xs, i) =>
      (s!"{hl xs}.eraseIdx({i})", hnats (xs.eraseIdx i)))
  ++ number "reverse" (lists.map fun xs => (s!"{hl xs}.rev()", hnats xs.reverse))
  ++ number "take" ((cross lists [0, 1, 3, 9]).map fun (xs, n) => (s!"{hl xs}.take({n})", hnats (xs.take n)))
  ++ number "drop" ((cross lists [0, 1, 3, 9]).map fun (xs, n) => (s!"{hl xs}.drop({n})", hnats (xs.drop n)))
  ++ number "range_from" ((cross [0, 3] [0, 1, 4]).map fun ((s : Nat), (n : Nat)) =>
      (s!"List::range_from({s}, {n})", hnats (List.range' s n)))
  ++ number "find" ((cross lists [4, 5, 7]).map fun (xs, a) =>
      (s!"{hl xs}.find(λ x => {a} < x)", hnat (xs.find? (· > a))))
  ++ number "head" (lists.map fun xs => (s!"{hl xs}.head()", hnat xs.head?))
  ++ number "headD" (lists.map fun xs => (s!"{hl xs}.head_or(9)", toString (xs.headD 9)))
  ++ number "nth" ((cross lists [0, 1, 3, 4]).map fun (xs, i) => (s!"{hl xs}.nth({i})", hnat xs[i]?))
  ++ number "zip" ((cross lists lists).map fun (xs, ys) =>
      (s!"{hl xs}.zip({hl ys})", hpairs (xs.zip ys)))
  ++ number "option_any" (opts.map fun o => (s!"{ho o}.any(λ x => x < 5)", hbool (o.any (· < 5))))
  ++ number "option_all" (opts.map fun o => (s!"{ho o}.all(λ x => x < 5)", hbool (o.all (· < 5))))
  ++ number "option_filter" (opts.map fun o => (s!"{ho o}.filter(λ x => x < 5)", hnat (o.filter (· < 5))))
  ++ number "option_or" ((cross opts opts).map fun (o, q) => (s!"{ho o}.or({ho q})", hnat (o.or q)))
  ++ number "option_toList" (opts.map fun o => (s!"{ho o}.toList()", hnats o.toList))
  ++ number "bool_toNat" ([true, false].map fun b => (s!"{hbool b}.toNat()", toString b.toNat))
  ++ number "log2" ([0, 1, 2, 3, 4, 7, 8, 255, 256, 4095, 4096, 2 ^ 32, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 200 + 5].map fun (n : Nat) =>
      (s!"({n}: Nat).log2()", toString n.log2))
  ++ number "nat_min" ((cross [0, 3, 7] [0, 3, 9]).map fun ((a : Nat), (b : Nat)) =>
      (s!"({a}: Nat).min({b})", toString (min a b)))
  ++ number "nat_max" ((cross [0, 3, 7] [0, 3, 9]).map fun ((a : Nat), (b : Nat)) =>
      (s!"({a}: Nat).max({b})", toString (max a b)))

def header : String :=
"// Generated by lib/x86/evidence/lean/BaseVectors.lean from the upstream Lean
// model (lib/x86/README.md has the commit). Do not edit: regenerate.
//
// Each theorem states a result the upstream definitions of
// X86/Base/Size.lean, Table.lean and Address.lean, or a function of Lean's
// core library the copy calls under a Heather name, give on one input, and
// is proved of the copy in lib/x86/base by evaluation.

import bool;
import nat;
import list;
import option;
import pair;
import x86::base::prelude;
import x86::base::bits;
import x86::base::size;
import x86::base::table;
import x86::base::address;
"

def main : IO Unit := do
  IO.println header
  IO.println "// Sizes."
  for r in sizeRows do IO.println r
  IO.println ""
  IO.println "// Tables."
  for r in tableRows do IO.println r
  IO.println ""
  IO.println "// Addresses and bytes."
  for r in addressRows do IO.println r
  IO.println ""
  IO.println "// Lean's core library."
  for r in coreRows do IO.println r
  for r in moreCoreRows do IO.println r
