import CoreKernel.Expr
import CoreKernel.WireLex
import Std.Data.HashSet

/-!
Line-oriented `.k0` DAG decoder (Lean 4 twin of `crates/core-kernel/src/wire.rs`),
for the tree-based checker behind `--legacy`. It reads the files Rust's
`wire::encode` writes, with the lexical rules of `WireLex.lean`. No theorem
covers it.
-/

namespace CoreKernel

def maxWireDepth : Nat := 2048

private def parseU32 (toks : Array String) (i lineNo : Nat) : Except String UInt32 := do
  let some s := toks[i]? | throw s!"line {lineNo}: missing u32"
  let some n := wireNat? s | throw s!"line {lineNo}: invalid u32 `{s}`"
  if n >= UInt32.size then throw s!"line {lineNo}: u32 out of range `{s}`"
  return n.toUInt32

private def parseU64 (toks : Array String) (i lineNo : Nat) : Except String UInt64 := do
  let some s := toks[i]? | throw s!"line {lineNo}: missing u64"
  let some n := wireNat? s | throw s!"line {lineNo}: invalid u64 `{s}`"
  if n >= UInt64.size then throw s!"line {lineNo}: u64 out of range `{s}`"
  return n.toUInt64

private def parseNode (toks : Array String) (i lineNo : Nat)
    (nodes : Array Expr) (depths : Array Nat) : Except String (Expr × Nat) := do
  let id ← parseU32 toks i lineNo
  let idx := id.toNat
  if h : idx < nodes.size then
    return (nodes[idx], depths[idx]!)
  else
    throw s!"line {lineNo}: node index {idx} out of range (have {nodes.size})"

/-- Decode a `.k0` DAG document into declarations, enforcing `maxWireDepth`. -/
def decodeWire (input : String) : Except String (Array Decl) := do
  let lines := input.splitOn "\n"
  match lines with
  | [] => throw "expected the file to begin with the header `k0 1`"
  | header :: rest =>
    if !wireHeader header then
      throw "expected the file to begin with the header `k0 1`"
    let mut nodes : Array Expr := #[]
    let mut depths : Array Nat := #[]
    let mut decls : Array Decl := #[]
    let mut names : Std.HashSet String := {}
    let mut lineNo : Nat := 1
    for raw in rest do
      lineNo := lineNo + 1
      let some toks := wireTokens? raw
        | throw s!"line {lineNo}: carriage return inside a line"
      if toks.isEmpty || toks[0]!.startsWith "#" then
        continue
      match toks[0]? with
      | some "n" =>
        let some tag := toks[1]? | throw s!"line {lineNo}: missing node tag"
        wireCheckNodeLine toks tag lineNo
        let (node, depth) ← match tag with
          | "var" => pure (.var (← parseU32 toks 2 lineNo).toNat, 1)
          | "const" => pure (.const (← parseU32 toks 2 lineNo), 1)
          | "sort" => pure (.sort (← parseU64 toks 2 lineNo), 1)
          | "pi" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            pure (.pi a b, max da db + 1)
          | "lam" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            pure (.lam a b, max da db + 1)
          | "app" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            pure (.app a b, max da db + 1)
          | "sigma" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            pure (.sigma a b, max da db + 1)
          | "pair" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            let (c, dc) ← parseNode toks 4 lineNo nodes depths
            let (d, dd) ← parseNode toks 5 lineNo nodes depths
            pure (.pair a b c d, max (max da db) (max dc dd) + 1)
          | "fst" =>
            let (p, dp) ← parseNode toks 2 lineNo nodes depths
            pure (.fst p, dp + 1)
          | "snd" =>
            let (p, dp) ← parseNode toks 2 lineNo nodes depths
            pure (.snd p, dp + 1)
          | "unit" => pure (.unit (← parseU64 toks 2 lineNo), 1)
          | "triv" => pure (.triv (← parseU64 toks 2 lineNo), 1)
          | "empty" => pure (.empty (← parseU64 toks 2 lineNo), 1)
          | "elim_empty" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            pure (.elimEmpty a b, max da db + 1)
          | "sum" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            pure (.sum a b, max da db + 1)
          | "inl" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            let (c, dc) ← parseNode toks 4 lineNo nodes depths
            pure (.inl a b c, max da (max db dc) + 1)
          | "inr" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            let (c, dc) ← parseNode toks 4 lineNo nodes depths
            pure (.inr a b c, max da (max db dc) + 1)
          | "case" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            let (c, dc) ← parseNode toks 4 lineNo nodes depths
            let (d, dd) ← parseNode toks 5 lineNo nodes depths
            pure (.case a b c d, max (max da db) (max dc dd) + 1)
          | "nat" => pure (.nat, 1)
          | "zero" => pure (.zero, 1)
          | "nat_lit" => pure (.natLit (← parseU64 toks 2 lineNo), 1)
          | "succ" =>
            let (n, dn) ← parseNode toks 2 lineNo nodes depths
            pure (.succ n, dn + 1)
          | "elim_nat" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            let (c, dc) ← parseNode toks 4 lineNo nodes depths
            let (d, dd) ← parseNode toks 5 lineNo nodes depths
            pure (.elimNat a b c d, max (max da db) (max dc dd) + 1)
          | "id" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            let (c, dc) ← parseNode toks 4 lineNo nodes depths
            pure (.id a b c, max da (max db dc) + 1)
          | "refl" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            pure (.refl a b, max da db + 1)
          | "j" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            let (c, dc) ← parseNode toks 4 lineNo nodes depths
            pure (.j a b c, max da (max db dc) + 1)
          | "seq" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            let (c, dc) ← parseNode toks 4 lineNo nodes depths
            pure (.sEq a b c, max da (max db dc) + 1)
          | "srefl" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            pure (.sRefl a b, max da db + 1)
          | "sempty" => pure (.sEmpty (← parseU64 toks 2 lineNo), 1)
          | "elim_sempty" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            pure (.elimSEmpty a b, max da db + 1)
          | "squash" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            pure (.squash a, da + 1)
          | "mk_squash" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            pure (.mkSquash a b, max da db + 1)
          | "elim_squash" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            let (c, dc) ← parseNode toks 4 lineNo nodes depths
            pure (.elimSquash a b c, max da (max db dc) + 1)
          | "unsquash_empty" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            pure (.unsquashEmpty a, da + 1)
          | "w" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            pure (.w a b, max da db + 1)
          | "sup" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            let (c, dc) ← parseNode toks 4 lineNo nodes depths
            let (d, dd) ← parseNode toks 5 lineNo nodes depths
            pure (.sup a b c d, max (max da db) (max dc dd) + 1)
          | "elim_w" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            let (c, dc) ← parseNode toks 4 lineNo nodes depths
            pure (.elimW a b c, max da (max db dc) + 1)
          | "wf" =>
            let l ← parseU64 toks 2 lineNo
            let (a, da) ← parseNode toks 3 lineNo nodes depths
            let (b, db) ← parseNode toks 4 lineNo nodes depths
            pure (.wf l a b, max da db + 1)
          | "supf" =>
            let l ← parseU64 toks 2 lineNo
            let (a, da) ← parseNode toks 3 lineNo nodes depths
            let (b, db) ← parseNode toks 4 lineNo nodes depths
            let (c, dc) ← parseNode toks 5 lineNo nodes depths
            let (d, dd) ← parseNode toks 6 lineNo nodes depths
            pure (.supf l a b c d, max (max da db) (max dc dd) + 1)
          | "elim_wf" =>
            let (a, da) ← parseNode toks 2 lineNo nodes depths
            let (b, db) ← parseNode toks 3 lineNo nodes depths
            let (c, dc) ← parseNode toks 4 lineNo nodes depths
            pure (.elimWf a b c, max da (max db dc) + 1)
          | other => throw s!"line {lineNo}: unknown node tag `{other}`"
        if depth > maxWireDepth then
          throw s!"line {lineNo}: AST depth exceeds limit {maxWireDepth}"
        nodes := nodes.push node
        depths := depths.push depth
      | some "d" =>
        let some name := toks[1]? | throw s!"line {lineNo}: missing decl name"
        let (ty, _) ← parseNode toks 2 lineNo nodes depths
        let some bodyTok := toks[3]? | throw s!"line {lineNo}: missing decl body"
        let body ←
          if bodyTok == "-" then pure none
          else do
            let (b, _) ← parseNode toks 3 lineNo nodes depths
            pure (some b)
        if toks.size > 4 then
          throw s!"line {lineNo}: unexpected token after the declaration's body"
        if names.contains name then
          throw s!"line {lineNo}: duplicate declaration name `{name}`"
        names := names.insert name
        decls := decls.push { name, ty, body }
      | some other => throw s!"line {lineNo}: expected `n` or `d`, got `{other}`"
      | none => continue
    return decls

end CoreKernel
