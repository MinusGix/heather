-- Copyright 2026 The Heather Authors
-- SPDX-License-Identifier: Apache-2.0
--
-- Writes what Lean knows of one module as JSON, for translate.py: the syntax
-- tree of each command, the constant and type Lean resolved each term to, and
-- the signature of each constant named. README.md beside this file.
--
-- Run from the root of the Lean package:
--   lake env lean --run Dump.lean X86/State/Cet.lean X86.State.Cet out.json
import Lean
open Lean Elab Meta

/-- JSON of a syntax tree: nodes with kind and children, atoms and identifiers with positions. -/
partial def stxJson : Syntax → Json
  | .missing => Json.null
  | .node _ kind args =>
    Json.mkObj [("k", toString kind), ("a", Json.arr (args.map stxJson))]
  | .atom info val => Json.mkObj ([("t", Json.str val)] ++ infoFields info)
  | .ident info raw val _ =>
    Json.mkObj ([("i", Json.str (toString val)), ("raw", Json.str raw.toString)] ++ infoFields info)
where
  infoFields : SourceInfo → List (String × Json)
    | .original leading pos trailing endPos =>
      [("p", toJson pos.byteIdx), ("e", toJson endPos.byteIdx)] ++
      (if leading.toString.all Char.isWhitespace then [] else [("l", Json.str leading.toString)]) ++
      (if trailing.toString.all Char.isWhitespace then [] else [("r", Json.str trailing.toString)])
    | _ => []

def headOf (e : Expr) : String :=
  match e.getAppFn with
  | .const n _ => toString n
  | .fvar _ => "$fvar"
  | .proj s i _ => s!"$proj.{s}.{i}"
  | .lit (.natVal n) => s!"$nat.{n}"
  | .lit (.strVal _) => "$str"
  | .lam .. => "$lam"
  | .forallE .. => "$pi"
  | .sort .. => "$sort"
  | .mvar .. => "$mvar"
  | .letE .. => "$let"
  | .mdata .. => "$mdata"
  | .bvar .. => "$bvar"
  | _ => "$other"

def binderInfoStr : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "implicit"
  | .instImplicit => "inst"

/-- A type or term as a tree the printer can read: constants applied to arguments, local names,
numerals, function types with their binders. Anything else, or anything deeper than `fuel`, is
given as Lean prints it, under `pp`. -/
partial def exprJson (e : Expr) (fuel : Nat := 8) : MetaM Json := do
  let e ← instantiateMVars e
  let pp : MetaM Json := do
    let s ← try (do pure (toString (← ppExpr e))) catch _ => pure "?"
    pure (Json.mkObj [("pp", Json.str s)])
  if fuel == 0 then return ← pp
  match e with
  | .sort .zero => pure (Json.mkObj [("sort", Json.str "Prop")])
  | .sort _ => pure (Json.mkObj [("sort", Json.str "Type")])
  | .lit (.natVal n) => pure (Json.mkObj [("nat", toJson n)])
  | .mdata _ b => exprJson b fuel
  | .forallE .. =>
    forallTelescope e fun xs body => do
      let mut bs := #[]
      for h : i in [0:xs.size] do
        let x := xs[i]
        let d ← x.fvarId!.getDecl
        let mut dep := body.containsFVar x.fvarId!
        for y in xs[i+1:] do
          if (← instantiateMVars (← y.fvarId!.getDecl).type).containsFVar x.fvarId! then dep := true
        bs := bs.push (Json.mkObj [("n", toString d.userName), ("bi", binderInfoStr d.binderInfo),
          ("ty", ← exprJson d.type (fuel - 1)), ("dep", toJson dep)])
      pure (Json.mkObj [("pi", Json.arr bs), ("ret", ← exprJson body (fuel - 1))])
  | _ =>
    let args := e.getAppArgs
    match e.getAppFn with
    | .const n _ =>
      if n == ``OfNat.ofNat && args.size == 3 then
        if let .lit (.natVal k) := args[1]! then
          return Json.mkObj [("nat", toJson k), ("of", ← exprJson args[0]! (fuel - 1))]
      let mut as := #[]
      for a in args do as := as.push (← exprJson a (fuel - 1))
      pure (Json.mkObj [("c", toString n), ("a", Json.arr as)])
    | .fvar id =>
      let d ← id.getDecl
      let mut as := #[]
      for a in args do as := as.push (← exprJson a (fuel - 1))
      pure (Json.mkObj [("v", toString d.userName), ("a", Json.arr as)])
    | _ => pp

partial def infoJson (ctx : ContextInfo) (t : InfoTree) (acc : IO.Ref (Array Json)) (used : IO.Ref NameSet) :
    IO Unit := do
  match t with
  | .context c t => infoJson (c.mergeIntoOuter? ctx |>.getD ctx) t acc used
  | .node info children =>
    (match info with
    | .ofTermInfo ti => do
      -- where a nested action `(← e)` was bound: Lean names the value `__do_lift` and puts
      -- the name where the action stood, so a type that mentions it can be traced to it
      if let .fvar id := ti.expr then
        if let some d := ti.lctx.find? id then
          if d.userName.eraseMacroScopes == `__do_lift then
            if let (some p, some e) := (ti.stx.getPos? false, ti.stx.getTailPos? false) then
              acc.modify (·.push (Json.mkObj [("lift", Json.str (toString d.userName)),
                ("p", toJson p.byteIdx), ("e", toJson e.byteIdx), ("binder", toJson ti.isBinder)]))
      match ti.stx.getPos? true, ti.stx.getTailPos? true with
      | some p, some e => do
        let j ← ctx.runMetaM ti.lctx do
          let ex ← instantiateMVars ti.expr
          let ty ← try (do let t ← inferType ex; instantiateMVars t) catch _ => pure (mkConst `_error)
          let tyS ← try (do pure (toString (← ppExpr ty))) catch _ => pure "?"
          let tyW ← try whnfR ty catch _ => pure ty
          let (exp, expHead) ← match ti.expectedType? with
            | some t => (do
                let t ← instantiateMVars t
                pure (toString (← ppExpr t), headOf t))
            | none => pure ("", "")
          let tyX ← try exprJson ty catch _ => pure Json.null
          used.modify fun s => ty.getUsedConstants.foldl (fun s n => s.insert n) s
          -- The term itself where the source leaves part of it unwritten: a `_`, and a
          -- constructor with implicit fields.
          let unwritten ← if ti.stx.getKind == ``Lean.Parser.Term.hole then pure true else
            match ex.getAppFn with
            | .const n _ =>
              match (← getEnv).find? n with
              | some (.ctorInfo c) => forallTelescope c.type fun xs _ => do
                  let mut any := false
                  for x in xs[c.numParams:] do
                    if (← x.fvarId!.getDecl).binderInfo != .default then any := true
                  pure any
              -- a function with a type parameter that none of its explicit parameters' types
              -- names, called where the type expected of it is spelled otherwise than its own:
              -- only unfolding one of them fixes the parameter
              -- (or where nothing is expected of it, as the receiver of `(f x).g`, and its type
              -- is a type-level function's)
              | some (.defnInfo d) => do
                let env ← getEnv
                let alias := match ty.getAppFn with
                  | .const m _ => match env.find? m with
                    | some (.defnInfo _) => true
                    | _ => false
                  | _ => false
                if (expHead == "" && !alias) || expHead == headOf ty then pure false else
                forallTelescope d.type fun xs _ => do
                  let mut any := false
                  for x in xs do
                    let decl ← x.fvarId!.getDecl
                    if decl.binderInfo == .implicit && (← whnf decl.type).isSort then
                      let mut named := false
                      for y in xs do
                        let dy ← y.fvarId!.getDecl
                        if dy.binderInfo == .default && dy.type.containsFVar x.fvarId! then named := true
                      if !named then any := true
                  pure any
              | _ => pure false
            | _ => pure false
          let exX ← if unwritten then
              (do
                used.modify fun s => ex.getUsedConstants.foldl (fun s n => s.insert n) s
                let j ← try exprJson ex catch _ => pure Json.null
                pure [("exX", j)])
            else pure []
          pure <| Json.mkObj ([("p", toJson p.byteIdx), ("e", toJson e.byteIdx),
            ("sk", toString ti.stx.getKind), ("head", headOf ex), ("n", toJson ex.getAppNumArgs),
            ("ty", tyS), ("tyHead", headOf ty), ("tyW", headOf tyW), ("tyX", tyX), ("exp", exp),
            ("expHead", expHead),
            ("binder", toJson ti.isBinder), ("elab", toString ti.elaborator)] ++ exX)
        acc.modify (·.push j)
      | _, _ => pure ()
    | _ => pure ())
    for c in children do infoJson ctx c acc used
  | .hole _ => pure ()

/-- What the printer needs to know of a constant: its kind, where it is declared, its binders. -/
def constJson (env : Environment) (n : Name) : MetaM Json := do
  let some ci := env.find? n | return Json.null
  let modName : String := match env.getModuleIdxFor? n with
    | some idx => toString env.header.moduleNames[idx.toNat]!
    | none => ""
  let (binders, ret, retHead) ← forallTelescope ci.type fun xs body => do
    let mut bs := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let ty ← instantiateMVars d.type
      let tyS ← try (do pure (toString (← ppExpr ty))) catch _ => pure "?"
      bs := bs.push <| Json.mkObj [("n", toString d.userName), ("bi", binderInfoStr d.binderInfo),
        ("ty", tyS), ("tyHead", headOf ty), ("tyX", ← try exprJson ty catch _ => pure Json.null)]
    let retS ← try (do pure (toString (← ppExpr body))) catch _ => pure "?"
    pure (bs, (retS, ← try exprJson body catch _ => pure Json.null), headOf body)
  let (ret, retX) := ret
  let base : List (String × Json) := [("name", toString n), ("mod", modName),
    ("binders", Json.arr binders), ("ret", ret), ("retX", retX), ("retHead", retHead),
    ("reducible", toJson (← isReducible n))]
  let extra : List (String × Json) ← match ci with
    | .ctorInfo c => pure [("kind", Json.str "ctor"), ("induct", toString c.induct), ("cidx", toJson c.cidx),
        ("nparams", toJson c.numParams), ("nfields", toJson c.numFields)]
    | .inductInfo i =>
      let isS := isStructure env n
      let fields : Array Name := if isS then getStructureFields env n else #[]
      let flat : Array Name := if isS then getStructureFieldsFlattened env n (includeSubobjectFields := false)
        else #[]
      let parents : Array Json := if isS then (getStructureParentInfo env n).map fun p =>
          Json.mkObj [("struct", toString p.structName), ("proj", toString p.projFn),
            ("subobject", toJson p.subobject)]
        else #[]
      pure [("kind", Json.str "induct"), ("ctors", toJson (i.ctors.map toString)), ("nparams", toJson i.numParams),
        ("nindices", toJson i.numIndices), ("isStruct", toJson isS),
        ("isClass", toJson (isClass env n)), ("fields", toJson (fields.map toString)),
        ("flat", toJson (flat.map toString)), ("parents", Json.arr parents),
        ("isRec", toJson i.isRec)]
    | .defnInfo d =>
      let isType := retHead == "$sort"
      let valHead ← if isType then
          lambdaTelescope d.value fun _ b => pure (headOf b)
        else pure ""
      let proj ← match ← getProjectionFnInfo? n with
        | some p => pure [("proj", toJson true), ("projCtor", Json.str (toString p.ctorName))]
        | none => pure []
      -- the parameter structural recursion descends on, which the copy may not name in the
      -- arms of its own match (issues/fn-recursion-means-the-function.md)
      let recArg := match Lean.Elab.Structural.eqnInfoExt.find? env n with
        | some info => [("recArg", toJson info.recArgPos)]
        | none => []
      pure ([("kind", Json.str "defn"), ("valHead", Json.str valHead)] ++ proj ++ recArg)
    | .thmInfo _ => pure [("kind", Json.str "thm")]
    | .opaqueInfo _ => pure [("kind", Json.str "opaque")]
    | .axiomInfo _ => pure [("kind", Json.str "axiom")]
    | .recInfo _ => pure [("kind", Json.str "rec")]
    | .quotInfo _ => pure [("kind", Json.str "quot")]
  return Json.mkObj (base ++ extra)

unsafe def main (args : List String) : IO UInt32 := do
  enableInitializersExecution
  let fname := args[0]!
  let modName := args[1]!.toName
  let input ← IO.FS.readFile fname
  initSearchPath (← findSysroot)
  let inputCtx := Parser.mkInputContext input fname
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx (mainModule := modName)
  let cmdState := Command.mkState env messages {}
  let cmdState := { cmdState with infoState.enabled := true }
  let st ← IO.processCommands inputCtx parserState cmdState
  let msgs := st.commandState.messages
  for m in msgs.toList do
    if m.severity == .error then IO.eprintln (← m.toString)
  let acc ← IO.mkRef #[]
  let used ← IO.mkRef ({} : NameSet)
  for t in st.commandState.infoState.trees do
    match t with
    | .context c t =>
      match c.mergeIntoOuter? none with
      | some ctx => infoJson ctx t acc used
      | none => pure ()
    | _ => pure ()
  let infos ← acc.get
  let env := st.commandState.env
  -- every constant an info names or a type mentions, every constant this file declares, the
  -- constants in the types of those of the model, and their owners
  let mut names : NameSet := ← used.get
  for i in infos do
    for key in ["head", "tyHead", "tyW"] do
      match i.getObjValAs? String key with
      | .ok h => if !h.startsWith "$" then names := names.insert h.toName
      | .error _ => pure ()
  for (n, _) in env.constants.map₂.toList do
    if !n.isInternal then names := names.insert n
  for n in names do
    if n.getRoot == `X86 then
      if let some ci := env.find? n then
        for m in ci.type.getUsedConstants do names := names.insert m
  let mut more : NameSet := names
  for n in names do
    match env.find? n with
    | some (.ctorInfo c) => more := more.insert c.induct
    | some (.inductInfo i) => for c in i.ctors do more := more.insert c
    | _ => pure ()
    if !n.getPrefix.isAnonymous && (env.find? n.getPrefix).isSome then more := more.insert n.getPrefix
  let coreCtx : Core.Context := { fileName := fname, fileMap := inputCtx.fileMap }
  let coreSt : Core.State := { env := env }
  let mut consts := #[]
  for n in more do
    let (j, _) ← ((constJson env n).run' {} {}).toIO coreCtx coreSt
    if !j.isNull then consts := consts.push j
  let out := Json.mkObj [("module", Json.str args[1]!), ("commands", Json.arr (st.commands.map stxJson)),
    ("infos", Json.arr infos), ("consts", Json.arr consts)]
  IO.FS.writeFile args[2]! out.compress
  return 0
