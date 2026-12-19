-- Copyright 2026 The Heather Authors
-- SPDX-License-Identifier: Apache-2.0
--
-- Writes Heather theorems that hold the copy of x86-model modules to the Lean: for each
-- definition of the modules named whose arguments can be sampled (numbers, Booleans, words,
-- integers, enumerations, and options and lists of them), the value Lean reduces it to at each
-- sample, as `theorem <name>_<k>(): ⟦d:<Lean name>⟧(<arguments>) = <value> { refl }`. A
-- definition whose value is not data (a function, a proof, a table), or that Lean does not
-- reduce to data within the limit, is left out, and each one left out is counted on stderr.
-- scripts/lean-import/vectors.sh runs it and spells the names (lib/x86/README.md §5).
--
--   lake env lean --run ModuleVectors.lean X86.Arith.Lanes X86.State.Mode …
import Lean
open Lean Meta

/-- How many rows one definition gets at most, and how much work one row may take. -/
def maxRows : Nat := 24
def rowHeartbeats : Nat := 400000

/-! ## Values as Heather -/

/-- What a printed value needs the test module to import. -/
structure Needs where
  int : Bool := false
  list : Bool := false
  option : Bool := false
  pair : Bool := false

mutual
/-- `e` as Heather, if it reduces to data: numbers, Booleans, words, integers, constructors of
the model, options, lists and pairs of them. -/
partial def showValue (e : Expr) : StateT Needs MetaM (Option String) := do
  -- the kernel's reduction first, the elaborator's where the kernel's fails
  let e ← match Kernel.whnf (← getEnv) {} e with
    | .ok v => pure v
    | .error _ => whnf e
  if let .lit (.natVal n) := e then return some (toString n)
  let .const c _ := e.getAppFn | return none
  let args := e.getAppArgs
  match c, args.size with
  | ``Bool.true, 0 => return some "True"
  | ``Bool.false, 0 => return some "False"
  | ``Nat.zero, 0 => return some "0"
  | ``Nat.succ, 1 =>
    let some n ← showValue args[0]! | return none
    return (n.toNat?.map fun k => toString (k + 1))
  | ``Int.ofNat, 1 =>
    modify ({ · with int := true })
    let some n ← showValue args[0]! | return none
    return some s!"OfNat({n})"
  | ``Int.negSucc, 1 =>
    modify ({ · with int := true })
    let some n ← showValue args[0]! | return none
    return some s!"NegSucc({n})"
  | ``BitVec.ofFin, 2 =>
    let some w ← showValue args[0]! | return none
    let fin ← whnf args[1]!
    let #[_, v, _] := fin.getAppArgs | return none
    let some v ← showValue v | return none
    return some s!"Bits::ofNat({w}, {v})"
  | ``Option.none, 1 =>
    modify ({ · with option := true })
    return some "None"
  | ``Option.some, 2 =>
    modify ({ · with option := true })
    let some x ← showValue args[1]! | return none
    return some s!"Some({x})"
  | ``List.nil, 1 =>
    modify ({ · with list := true })
    return some "[]"
  | ``List.cons, 3 =>
    modify ({ · with list := true })
    let mut items := #[]
    let mut cur := e
    repeat
      let cur' ← whnf cur
      match cur'.getAppFn, cur'.getAppArgs.size with
      | .const ``List.cons _, 3 =>
        let some x ← showValue cur'.getAppArgs[1]! | return none
        items := items.push x
        cur := cur'.getAppArgs[2]!
      | .const ``List.nil _, 1 => break
      | _, _ => return none
    return some ("[" ++ ", ".intercalate items.toList ++ "]")
  | ``Prod.mk, 4 =>
    modify ({ · with pair := true })
    let some a ← showValue args[2]! | return none
    let some b ← showValue args[3]! | return none
    return some s!"Pair({a}, {b})"
  | _, _ =>
    let some (.ctorInfo cv) := (← getEnv).find? c | return none
    unless cv.name.getRoot == `X86 do return none
    let some parts ← showFields cv args | return none
    let name := s!"⟦c:{c}⟧"
    return some (if parts.isEmpty then name else name ++ "(" ++ ", ".intercalate parts.toList ++ ")")

/-- A constructor's fields as Heather writes them. A structure's parent (`toPhysFrame` in
`Page`) is one field in Lean and its fields in Heather, whose `extends` flattens them, in
the same order; so a parent's fields are printed in its place. -/
partial def showFields (cv : ConstructorVal) (args : Array Expr) :
    StateT Needs MetaM (Option (Array String)) := do
  let env ← getEnv
  let fields := if isStructure env cv.induct then getStructureFields env cv.induct else #[]
  let mut parts := #[]
  for i in [cv.numParams:args.size] do
    let a := args[i]!
    if ← isProof a then return none
    if let some f := fields[i - cv.numParams]? then
      if (isSubobjectField? env cv.induct f).isSome then
        let a ← match Kernel.whnf env {} a with
          | .ok v => pure v
          | .error _ => whnf a
        let .const pc _ := a.getAppFn | return none
        let some (.ctorInfo pcv) := env.find? pc | return none
        let some inner ← showFields pcv a.getAppArgs | return none
        parts := parts ++ inner
        continue
    let some x ← showValue a | return none
    parts := parts.push x
  return some parts
end

/-! ## Arguments -/

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- Words of `n` bits: none, the lowest, all, the highest, every other, and two chosen by
no one. Wider than `wideWord` bits only words of at most 64 bits: Heather's kernel takes minutes
to read a field out of a 16384-bit literal of full size, where it takes a second at a small one
(issues/bitvector-literal-entry-cost.md), so the high fields of a VMCB are not compared. -/
def wideWord : Nat := 256

def wordSamples (n : Nat) : List Nat :=
  if n > wideWord then [0, 1, 2 ^ 64 - 1, lcg n % 2 ^ 64]
  else ([0, 1, 2 ^ n - 1, 2 ^ (n - 1), (2 ^ n - 1) / 3, lcg n % 2 ^ n, lcg (lcg n) % 2 ^ n]).eraseDups

def natSamples : List Nat := [0, 1, 2, 3, 4, 5, 7, 8, 15, 16, 31, 32, 63, 64, 100, 255, 256, 4095]

def widthSamples : List Nat := [8, 16, 32, 64]

def intSamples : List Int := [-1000, -129, -128, -1, 0, 1, 127, 128, 1000]

/-- Each argument as a Lean term and as Heather. -/
structure Arg where
  e : Expr
  h : String

def natArg (n : Nat) : Arg := ⟨mkNatLit n, toString n⟩

/-- A spread of at most `k` of `xs`, the first and last among them. -/
def spread {α : Type} (k : Nat) (xs : List α) : List α :=
  if xs.length ≤ k then xs
  else (List.range k).filterMap fun i => xs[i * (xs.length - 1) / (k - 1)]?

/-- The model's named values of each of its types: `X86.FloatFormat.double`, the processors. -/
abbrev Named := Std.HashMap Name (Array Name)

def collectNamed (env : Environment) : Named := Id.run do
  let mut m : Std.HashMap Name (Array Name) := {}
  for (n, ci) in env.constants.toList do
    if n.getRoot != `X86 || n.isInternalDetail then continue
    let .defnInfo _ := ci | continue
    let .const ty [] := ci.type | continue
    if ty.getRoot != `X86 then continue
    m := m.insert ty ((m.getD ty #[]).push n)
  return m.map fun _ ns => ns.qsort (·.toString < ·.toString)

/-- Samples of a value of `t`, if it is a type this program can sample: by its named values, by
its constructors that take nothing, or else by its constructors at samples of their fields,
`depth` levels down. -/
partial def samplesOf (named : Named) (t : Expr) (depth : Nat := 2) : MetaM (Option (List Arg)) := do
  let t ← whnfR t
  match t.getAppFn, t.getAppArgs with
  | .const ``Bool _, #[] => return some [⟨mkConst ``Bool.false, "False"⟩, ⟨mkConst ``Bool.true, "True"⟩]
  | .const ``Nat _, #[] => return some (natSamples.map natArg)
  | .const ``Int _, #[] =>
    return some (intSamples.map fun i =>
      ⟨toExpr i, if i < 0 then s!"NegSucc({i.natAbs - 1})" else s!"OfNat({i.toNat})"⟩)
  | .const ``BitVec _, #[w] =>
    let w ← whnf w
    let .lit (.natVal n) := w | return none
    return some ((wordSamples n).map fun v =>
      ⟨mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit n) (mkNatLit v), s!"Bits::ofNat({n}, {v})"⟩)
  | .const ``Option _, #[a] =>
    let some xs ← samplesOf named a | return none
    let lvl ← getLevel a
    let lvl ← match lvl with
      | .succ l => pure l
      | _ => return none
    return some (⟨mkApp (mkConst ``Option.none [lvl]) a, "None"⟩ ::
      (xs.take 3).map fun x => ⟨mkApp2 (mkConst ``Option.some [lvl]) a x.e, s!"Some({x.h})"⟩)
  | .const c _, #[] =>
    let some (.inductInfo iv) := (← getEnv).find? c | return none
    unless c.getRoot == `X86 && iv.numIndices == 0 && iv.numParams == 0 do return none
    let byName := named.getD c #[]
    if !byName.isEmpty then
      return some (byName.toList.map fun n => ⟨mkConst n, s!"⟦d:{n}⟧"⟩)
    let mut out := []
    let mut whole := true
    for k in iv.ctors do
      let some (.ctorInfo cv) := (← getEnv).find? k | return none
      if cv.numFields == 0 then
        out := out ++ [⟨mkConst k, s!"⟦c:{k}⟧"⟩]
        continue
      whole := false
      if depth == 0 then continue
      -- a constructor with fields: each field's samples, a few of them, one after the other
      let built? : Option (List (Array Expr × Array String)) ← forallTelescopeReducing cv.type fun fs _ => do
        let mut combos : List (Array Expr × Array String) := [(#[], #[])]
        for f in fs, i in [0:fs.size] do
          let mut next := []
          for (vals, hs) in combos do
            let ft := (← inferType f).replaceFVars fs[:i] vals
            if ← isProp ft then return none
            let some xs ← samplesOf named ft (depth - 1) | return none
            for x in spread 3 xs do next := next ++ [(vals.push x.e, hs.push x.h)]
          combos := spread 6 next
        return some combos
      let some built := built? | continue
      for (vals, hs) in built do
        out := out ++ [⟨mkAppN (mkConst k) vals, s!"⟦c:{k}⟧(" ++ ", ".intercalate hs.toList ++ ")"⟩]
    if out.isEmpty then return none
    return some (if whole then out else spread 8 out)
  | _, _ => return none

/-! ## Definitions -/

/-- The rows of one definition: Heather's call and Lean's value, or why there are none. -/
def rowsOf (named : Named) (c : ConstantInfo) : MetaM (Except String (List (String × String × Needs))) := do
  forallTelescopeReducing c.type fun xs body => do
    if (← isProp body) || (← whnfR body).isSort then return .error "a proposition or a type"
    -- which binders a later binder's type, or the value's, names
    let mut widths : Array Bool := #[]
    let mut inferable : Array Bool := #[]
    for x in xs, i in [0:xs.size] do
      let mut used := body.containsFVar x.fvarId!
      let mut seen := false
      for y in xs[i+1:] do
        if (← inferType y).containsFVar x.fvarId! then
          used := true
          if (← y.fvarId!.getDecl).binderInfo == .default then seen := true
      widths := widths.push used
      inferable := inferable.push seen
    -- each binder's samples, one after the other, an earlier binder's value put in a later's type
    let mut combos : List (Array Expr × Array String) := [(#[], #[])]
    for x in xs, i in [0:xs.size] do
      let d ← x.fvarId!.getDecl
      let explicit := d.binderInfo == .default
      if d.binderInfo == .instImplicit then
        let mut next := []
        for (vals, hs) in combos do
          let t := (← inferType x).replaceFVars xs[:i] vals
          let some inst ← (synthInstance? t : MetaM (Option Expr)) | return .error "no instance"
          next := next ++ [(vals.push inst, hs)]
        combos := next
        continue
      let mut next := []
      for (vals, hs) in combos do
        let t := (← inferType x).replaceFVars xs[:i] vals
        let t ← whnfR t
        let samples ←
          if t.isConstOf ``Nat && widths[i]! then pure (some (widthSamples.map natArg))
          else samplesOf named t
        let some samples := samples | return .error s!"argument {d.userName} cannot be sampled: {(← whnfR t).getAppFn}"
        if !explicit && !inferable[i]! then return .error s!"implicit {d.userName} is not determined"
        for s in samples do
          next := next ++ [(vals.push s.e, if explicit then hs.push s.h else hs)]
      combos := spread (maxRows * 4) next
    let mut rows := []
    for (vals, hs) in spread maxRows combos do
      let call := mkAppN (mkConst c.name (c.levelParams.map fun _ => Level.zero)) vals
      -- a timeout is a runtime exception, which a plain `catch` lets through
      let r ← tryCatchRuntimeEx
          (withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := rowHeartbeats }) <|
            withCurrHeartbeats <| withTransparency .all <| (showValue call).run {})
          (fun _ => pure (none, {}))
      let (some v, needs) := r | continue
      let callH := if hs.isEmpty then s!"⟦d:{c.name}⟧" else s!"⟦d:{c.name}⟧(" ++ ", ".intercalate hs.toList ++ ")"
      rows := rows ++ [(callH, v, needs)]
    if rows.isEmpty then return .error "no sample reduces to data"
    return .ok rows

/-- Whether a constant is one the source writes as a definition of data. -/
def wanted (env : Environment) (c : ConstantInfo) : MetaM Bool := do
  let .defnInfo _ := c | return false
  if c.name.isInternalDetail || c.name.isInternal then return false
  if (← findDeclarationRanges? c.name).isNone then return false
  if isInstanceCore env c.name then return false
  if (← getProjectionFnInfo? c.name).isSome then return false
  -- what Lean makes beside an inductive or a `deriving`: its eliminators, `noConfusion`, the
  -- constructor index, and the derived instances and their helpers
  if isAuxRecursor env c.name || isNoConfusion env c.name then return false
  let derived (p : String) := p.startsWith "inst" && ((p.drop 4).front).isUpper
  if c.name.components.any (fun p => derived p.toString) then return false
  if c.name.isStr && ["ctorIdx", "toCtorIdx", "ctorElim", "ctorElimType"].contains c.name.getString!
  then return false
  return true

/-- A theorem's name: the Lean name after `X86`, its parts joined by `_`. -/
def stem (n : Name) : String :=
  let parts := n.components.map toString
  let parts := if parts.head? == some "X86" then parts.tail else parts
  let parts := if parts.head? == some "Insn" && parts.length > 1 then parts.tail else parts
  "_".intercalate (parts.map fun p => (p.replace "?" "_opt").replace "'" "_1")

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  let env ← importModules (mods.map fun m => { module := m }).toArray {} (level := .private)
  let named := collectNamed env
  let ctx : Core.Context := { fileName := "ModuleVectors", fileMap := default, maxHeartbeats := 0 }
  let run : MetaM (List String × Needs × List String) := do
    let mut out := []
    let mut needs : Needs := {}
    let mut skipped := []
    for m in mods do
      let some idx := env.getModuleIdx? m | throwError "{m} is not loaded"
      out := out ++ ["", s!"// {m}"]
      for c in env.header.moduleData[idx.toNat]!.constants do
        unless ← wanted env c do continue
        let res ← tryCatchRuntimeEx (withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := rowHeartbeats * 20 }) <|
            withCurrHeartbeats <| rowsOf named c) (fun _ => pure (.error "the samples took too long"))
        match res with
        | .error why => skipped := skipped ++ [s!"{c.name}: {why}"]
        | .ok rows =>
          for (callH, v, n) in rows, k in [0:rows.length] do
            out := out ++ [s!"theorem {stem c.name}_{k}(): {callH} = {v} " ++ "{ refl }"]
            needs := { int := needs.int || n.int, list := needs.list || n.list,
                       option := needs.option || n.option, pair := needs.pair || n.pair }
    return (out, needs, skipped)
  let ((out, needs, skipped), _) ← (run.run' {} {}).toIO ctx { env }
  let imports := ["bool", "nat"] ++ (if needs.int then ["int"] else []) ++ (if needs.list then ["list"] else [])
    ++ (if needs.option then ["option"] else []) ++ (if needs.pair then ["pair"] else [])
  IO.println "// Generated by lib/x86/evidence/lean/ModuleVectors.lean from the"
  IO.println "// upstream Lean model (lib/x86/README.md has the commit). Do not edit:"
  IO.println "// regenerate with scripts/lean-import/vectors.sh, giving these modules:"
  for m in mods do IO.println s!"//   {m}"
  IO.println "//"
  IO.println "// Each theorem states the value an upstream definition has at sampled"
  IO.println "// arguments, and is proved of the copy by evaluation (lib/x86/README.md §5)."
  IO.println "// A row Heather cannot decide yet is a comment naming the issue that stops it."
  IO.println ""
  for i in imports do IO.println s!"import {i};"
  IO.println "import x86;"
  for l in out do IO.println l
  IO.eprintln s!"{skipped.length} definitions left out"
  for s in skipped do IO.eprintln s!"  {s}"
  return 0
