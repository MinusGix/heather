import CoreKernel.FastArena
import CoreKernel.WireLex
import Std.Data.HashSet

/-!
The `.k0` decoder for the arena-backed checker: text to
`BaseArena × Array FastDecl`, with the lexical rules of `WireLex.lean`.

This module is outside every theorem in `Spec/`. Those start from the arena
and the declarations it returns; that the pair is what the text says is
checked by reading this file and by the conformance tests, not by proof.
-/

namespace CoreKernel

-- ---- Fast wire decoder directly into `BaseArena × Array FastDecl` ----

private def parseU32Fast (toks : Array String) (i lineNo : Nat) : Except String UInt32 := do
  let some s := toks[i]? | throw s!"line {lineNo}: missing u32"
  let some n := wireNat? s | throw s!"line {lineNo}: invalid u32 `{s}`"
  if n >= UInt32.size then throw s!"line {lineNo}: u32 out of range `{s}`"
  return n.toUInt32

private def parseU64Fast (toks : Array String) (i lineNo : Nat) : Except String UInt64 := do
  let some s := toks[i]? | throw s!"line {lineNo}: missing u64"
  let some n := wireNat? s | throw s!"line {lineNo}: invalid u64 `{s}`"
  if n >= UInt64.size then throw s!"line {lineNo}: u64 out of range `{s}`"
  return n.toUInt64

private def parseNodeFast (toks : Array String) (i lineNo : Nat)
    (numNodes : Nat) (depths : Array Nat) : Except String (NodeId × Nat) := do
  let id ← parseU32Fast toks i lineNo
  let idx := id.toNat
  if idx < numNodes then
    return (id, depths[idx]!)
  else
    throw s!"line {lineNo}: node index {idx} out of range (have {numNodes})"

/-- Decode a `.k0` wire document directly into a flat `BaseArena` and `Array FastDecl`,
    preserving exact DAG sharing without building expanded `Expr` trees. -/
def decodeWireFast (input : String) : Except String (BaseArena × Array FastDecl) := do
  let lines := input.splitOn "\n"
  match lines with
  | [] => throw "expected the file to begin with the header `k0 1`"
  | header :: rest =>
    if !wireHeader header then
      throw "expected the file to begin with the header `k0 1`"
    let mut arena : Arena := {}
    let mut depths : Array Nat := #[]
    let mut decls : Array FastDecl := #[]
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
        let nSz := arena.size
        let (node, depth) ← match tag with
          | "var" =>
            let v ← parseU32Fast toks 2 lineNo
            pure ({ tag := tagVar, aux := v.toUInt64 : FastNode }, 1)
          | "const" =>
            let c ← parseU32Fast toks 2 lineNo
            pure ({ tag := tagConst, aux := c.toUInt64 : FastNode }, 1)
          | "sort" =>
            let l ← parseU64Fast toks 2 lineNo
            pure ({ tag := tagSort, aux := l : FastNode }, 1)
          | "pi" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            pure ({ tag := tagPi, c0 := a, c1 := b }, max da db + 1)
          | "lam" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            pure ({ tag := tagLam, c0 := a, c1 := b }, max da db + 1)
          | "app" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            pure ({ tag := tagApp, c0 := a, c1 := b }, max da db + 1)
          | "sigma" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            pure ({ tag := tagSigma, c0 := a, c1 := b }, max da db + 1)
          | "pair" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            let (c, dc) ← parseNodeFast toks 4 lineNo nSz depths
            let (d, dd) ← parseNodeFast toks 5 lineNo nSz depths
            pure ({ tag := tagPair, c0 := a, c1 := b, c2 := c, c3 := d }, max (max da db) (max dc dd) + 1)
          | "fst" =>
            let (p, dp) ← parseNodeFast toks 2 lineNo nSz depths
            pure ({ tag := tagFst, c0 := p }, dp + 1)
          | "snd" =>
            let (p, dp) ← parseNodeFast toks 2 lineNo nSz depths
            pure ({ tag := tagSnd, c0 := p }, dp + 1)
          | "unit" => pure ({ tag := tagUnit, aux := ← parseU64Fast toks 2 lineNo }, 1)
          | "triv" => pure ({ tag := tagTriv, aux := ← parseU64Fast toks 2 lineNo }, 1)
          | "empty" => pure ({ tag := tagEmpty, aux := ← parseU64Fast toks 2 lineNo }, 1)
          | "elim_empty" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            pure ({ tag := tagElimEmpty, c0 := a, c1 := b }, max da db + 1)
          | "sum" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            pure ({ tag := tagSum, c0 := a, c1 := b }, max da db + 1)
          | "inl" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            let (c, dc) ← parseNodeFast toks 4 lineNo nSz depths
            pure ({ tag := tagInl, c0 := a, c1 := b, c2 := c }, max da (max db dc) + 1)
          | "inr" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            let (c, dc) ← parseNodeFast toks 4 lineNo nSz depths
            pure ({ tag := tagInr, c0 := a, c1 := b, c2 := c }, max da (max db dc) + 1)
          | "case" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            let (c, dc) ← parseNodeFast toks 4 lineNo nSz depths
            let (d, dd) ← parseNodeFast toks 5 lineNo nSz depths
            pure ({ tag := tagCase, c0 := a, c1 := b, c2 := c, c3 := d }, max (max da db) (max dc dd) + 1)
          | "nat" => pure ({ tag := tagNat }, 1)
          | "zero" => pure ({ tag := tagZero }, 1)
          | "nat_lit" => pure ({ tag := tagNatLit, aux := ← parseU64Fast toks 2 lineNo }, 1)
          | "succ" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            pure ({ tag := tagSucc, c0 := a }, da + 1)
          | "elim_nat" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            let (c, dc) ← parseNodeFast toks 4 lineNo nSz depths
            let (d, dd) ← parseNodeFast toks 5 lineNo nSz depths
            pure ({ tag := tagElimNat, c0 := a, c1 := b, c2 := c, c3 := d }, max (max da db) (max dc dd) + 1)
          | "id" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            let (c, dc) ← parseNodeFast toks 4 lineNo nSz depths
            pure ({ tag := tagId, c0 := a, c1 := b, c2 := c }, max da (max db dc) + 1)
          | "refl" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            pure ({ tag := tagRefl, c0 := a, c1 := b }, max da db + 1)
          | "j" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            let (c, dc) ← parseNodeFast toks 4 lineNo nSz depths
            pure ({ tag := tagJ, c0 := a, c1 := b, c2 := c }, max da (max db dc) + 1)
          | "seq" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            let (c, dc) ← parseNodeFast toks 4 lineNo nSz depths
            pure ({ tag := tagSEq, c0 := a, c1 := b, c2 := c }, max da (max db dc) + 1)
          | "srefl" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            pure ({ tag := tagSRefl, c0 := a, c1 := b }, max da db + 1)
          | "sempty" => pure ({ tag := tagSEmpty, aux := ← parseU64Fast toks 2 lineNo }, 1)
          | "elim_sempty" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            pure ({ tag := tagElimSEmpty, c0 := a, c1 := b }, max da db + 1)
          | "squash" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            pure ({ tag := tagSquash, c0 := a }, da + 1)
          | "mk_squash" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            pure ({ tag := tagMkSquash, c0 := a, c1 := b }, max da db + 1)
          | "elim_squash" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            let (c, dc) ← parseNodeFast toks 4 lineNo nSz depths
            pure ({ tag := tagElimSquash, c0 := a, c1 := b, c2 := c }, max da (max db dc) + 1)
          | "unsquash_empty" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            pure ({ tag := tagUnsquashEmpty, c0 := a }, da + 1)
          | "w" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            pure ({ tag := tagW, c0 := a, c1 := b }, max da db + 1)
          | "sup" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            let (c, dc) ← parseNodeFast toks 4 lineNo nSz depths
            let (d, dd) ← parseNodeFast toks 5 lineNo nSz depths
            pure ({ tag := tagSup, c0 := a, c1 := b, c2 := c, c3 := d }, max (max da db) (max dc dd) + 1)
          | "elim_w" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            let (c, dc) ← parseNodeFast toks 4 lineNo nSz depths
            pure ({ tag := tagElimW, c0 := a, c1 := b, c2 := c }, max da (max db dc) + 1)
          | "wf" =>
            let l ← parseU64Fast toks 2 lineNo
            let (a, da) ← parseNodeFast toks 3 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 4 lineNo nSz depths
            pure ({ tag := tagWf, aux := l, c0 := a, c1 := b }, max da db + 1)
          | "supf" =>
            let l ← parseU64Fast toks 2 lineNo
            let (a, da) ← parseNodeFast toks 3 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 4 lineNo nSz depths
            let (c, dc) ← parseNodeFast toks 5 lineNo nSz depths
            let (d, dd) ← parseNodeFast toks 6 lineNo nSz depths
            pure ({ tag := tagSupf, aux := l, c0 := a, c1 := b, c2 := c, c3 := d }, max (max da db) (max dc dd) + 1)
          | "elim_wf" =>
            let (a, da) ← parseNodeFast toks 2 lineNo nSz depths
            let (b, db) ← parseNodeFast toks 3 lineNo nSz depths
            let (c, dc) ← parseNodeFast toks 4 lineNo nSz depths
            pure ({ tag := tagElimWf, c0 := a, c1 := b, c2 := c }, max da (max db dc) + 1)
          | other => throw s!"line {lineNo}: unknown node tag `{other}`"
        if depth > 2048 then
          throw s!"line {lineNo}: AST depth exceeds limit 2048"
        match arena.pushNode node with
        | .ok (arena', _) =>
          arena := arena'
          depths := depths.push depth
        | .error err =>
          throw s!"line {lineNo}: arena push failed: {err}"
      | some "d" =>
        let some name := toks[1]? | throw s!"line {lineNo}: missing decl name"
        let (ty, _) ← parseNodeFast toks 2 lineNo arena.size depths
        let some bodyTok := toks[3]? | throw s!"line {lineNo}: missing decl body"
        let body ←
          if bodyTok == "-" then pure none
          else do
            let (b, _) ← parseNodeFast toks 3 lineNo arena.size depths
            pure (some b)
        if toks.size > 4 then
          throw s!"line {lineNo}: unexpected token after the declaration's body"
        if names.contains name then
          throw s!"line {lineNo}: duplicate declaration name `{name}`"
        names := names.insert name
        decls := decls.push { name, ty, body }
      | some other => throw s!"line {lineNo}: expected `n` or `d`, got `{other}`"
      | none => continue
    let base : BaseArena := {
      nodes := arena.localNodes
      loose := arena.localLoose
      hash := arena.localHash
    }
    return (base, decls)

end CoreKernel
