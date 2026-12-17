/-!
The lexical layer of the `.k0` wire format, shared by both decoders
(`Wire.lean` and `FastWire.lean`) so that they cannot read a line differently.

It follows `crates/core-kernel/src/wire.rs` rule for rule: the file begins
with the bytes `k0 1`, fields are separated by spaces and tabs only, one
carriage return may close a line, a number is ASCII digits and nothing else,
and a line carries exactly the fields its tag takes. `crates/core-kernel/tests/conformance/` holds the files the two
implementations must classify alike.

Nothing here is covered by a theorem: the soundness results in `Spec/` start
from the decoded arena and declarations.
-/

namespace CoreKernel

private structure LexState where
  toks : Array String := #[]
  cur : String := ""
  /-- A carriage return has been read. -/
  cr : Bool := false
  /-- A character followed a carriage return. -/
  bad : Bool := false

/-- The fields of one line: maximal runs of characters other than space and
    tab. One carriage return may end the line; `none` if one occurs anywhere
    else, where one reader would take it for a separator and another for part
    of a token. -/
def wireTokens? (raw : String) : Option (Array String) :=
  let st := raw.foldl (init := ({} : LexState)) fun st c =>
    if st.cr then { st with bad := true }
    else if c == '\r' then { st with cr := true }
    else if c == ' ' || c == '\t' then
      if st.cur.isEmpty then st else { st with toks := st.toks.push st.cur, cur := "" }
    else { st with cur := st.cur.push c }
  if st.bad then none
  else some (if st.cur.isEmpty then st.toks else st.toks.push st.cur)

/-- Whether `raw` is the header line: the characters `k0 1`, then spaces and
    tabs only, then at most one carriage return. Nothing may come before the
    `k`, because the K0.5 executable takes its input for text only when it
    begins with exactly those four bytes. -/
def wireHeader (raw : String) : Bool :=
  match raw.toList with
  | 'k' :: '0' :: ' ' :: '1' :: rest =>
    let rest := match rest.reverse with
      | '\r' :: more => more
      | all => all
    rest.all fun c => c == ' ' || c == '\t'
  | _ => false

/-- A number as the wire spells it: one or more ASCII digits, no sign and no
    separator. Values past `2^64` are clamped to `2^64`, which every caller
    rejects as out of range, so a long digit string costs no big arithmetic. -/
def wireNat? (s : String) : Option Nat :=
  if s.isEmpty then none
  else
    s.foldl (init := some 0) fun acc c =>
      match acc with
      | none => none
      | some n =>
        if c.isDigit then some (min (n * 10 + (c.toNat - '0'.toNat)) UInt64.size)
        else none

/-- How many fields follow a node tag; `none` for an unknown tag. -/
def wireTagFields : String → Option Nat
  | "nat" | "zero" => some 0
  | "var" | "const" | "sort" | "fst" | "snd" | "unit" | "triv" | "empty" | "nat_lit"
  | "succ" | "sempty" | "squash" | "unsquash_empty" => some 1
  | "pi" | "lam" | "app" | "sigma" | "elim_empty" | "sum" | "refl" | "srefl"
  | "elim_sempty" | "mk_squash" | "w" => some 2
  | "inl" | "inr" | "id" | "j" | "seq" | "elim_squash" | "elim_w" | "wf" | "elim_wf" => some 3
  | "pair" | "case" | "elim_nat" | "sup" => some 4
  | "supf" => some 5
  | _ => none

/-- Refuse a node line that carries more tokens than its tag reads. A line
    with fewer fails where the missing field is read. -/
def wireCheckNodeLine (toks : Array String) (tag : String) (lineNo : Nat) : Except String Unit :=
  match wireTagFields tag with
  | some k =>
    if toks.size > k + 2 then
      throw s!"line {lineNo}: unexpected token after the node's last field"
    else pure ()
  | none => pure ()

end CoreKernel
