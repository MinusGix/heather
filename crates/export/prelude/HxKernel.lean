/-
The kernel route for an export (docs/library/export-fragment-design.md §5.6): read
the hash-consed `.hxk` file `heather_export::print_kernel` writes and add each
declaration to an environment that imports `Hx`, through the kernel's
`addDecl` alone. No parser and no elaborator sees an exported term, so what
this accepts is what Lean's kernel accepts.

This file is the reader, shared by two entry points that import it:
`Import.lean` reports what Lean's kernel accepted, and `Ndjson.lean` also
writes the resulting environment in the lean4export format, for other
kernels to check.

Line format, tab-separated; node lines are numbered from 0 in order:
  v i        bound variable (de Bruijn index)
  s l        `Type l`
  p a b      `(x : #a) → #b`
  l a b      `fun (x : #a) => #b`
  a f x      application
  j i e      field `i` of the `Hx.Sig` pair `#e` (`Expr.proj`: the kernel
             reads the pair's type off `#e`)
  c n l…     prelude constant `Hx.n` at levels l…
  g k l…     an exported declaration, Heather key `k` (`nat::Nat::add`), at
             raw levels l… (only a native inductive's recursor has any)
  n d        natural-number literal
  d k t v    definition `Heather.k : #t := #v` (reducible)
  ax k t     assumption `Heather.k : #t`
  i k p t (c ct)…
             inductive `Heather.k : #t` with `p` parameters and constructors
             `Heather.c : #ct` (a realised `Wf`, crates/export/src/wf.rs)
  x k why    skipped by the exporter
-/
import Lean
open Lean

def heatherName (key : String) : Name :=
  (key.splitOn "::").foldl Name.str `Heather

structure St where
  env : Environment
  nodes : Array Expr := #[]
  /-- For each node, how deeply binders nest inside it. A binder is named
  `x<height of its body>`, so no binder shares a name with one it is in the
  scope of, and a statement printed from the environment (by Lean, or by
  another kernel's printer from the NDJSON) can be read. The kernel ignores
  the names. -/
  heights : Array Nat := #[]
  defs : Nat := 0
  axioms : Nat := 0
  skipped : Nat := 0
  failed : Nat := 0
  /-- What the kernel accepted, in file order: the roots `Ndjson.lean` exports. -/
  names : Array Name := #[]

def node (st : St) (s : String) : Except String Expr :=
  match s.toNat? with
  | some i => match st.nodes[i]? with
    | some e => .ok e
    | none => .error s!"node {i} not yet defined"
  | none => .error s!"bad node id {s}"

def height (st : St) (s : String) : Nat :=
  match s.toNat? with
  | some i => st.heights.getD i 0
  | none => 0

def lit (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"bad number {s}"

/-- `Environment.addDeclCore` with no heartbeat limit. Lean 4.35 takes a
recursion-depth limit after the heartbeats and earlier versions do not, so
this takes whichever application elaborates. -/
def addDeclUnlimited (env : Environment) (decl : Declaration) : Except Kernel.Exception Environment := by
  first
    | exact env.addDeclCore 0 0 decl none
    | exact env.addDeclCore 0 decl none

def add (st : St) (k : String) (decl : Declaration) : IO St := do
  match addDeclUnlimited st.env decl with
  | .ok env =>
    let st := { st with env, names := st.names.push (heatherName k) }
    match decl with
    | .axiomDecl _ => pure { st with axioms := st.axioms + 1 }
    | _ => pure { st with defs := st.defs + 1 }
  | .error ex =>
    let msg ← (ex.toMessageData {}).toString
    IO.eprintln s!"{heatherName k}: kernel rejected: {msg}"
    pure { st with failed := st.failed + 1 }

def step (st : St) (line : String) : IO St := do
  if line.isEmpty then return st
  let fs := line.splitOn "\t"
  let push (h : Nat) (e : Except String Expr) : IO St := match e with
    | .ok e => pure { st with nodes := st.nodes.push e, heights := st.heights.push h }
    | .error m => throw (IO.userError s!"{m} in: {line}")
  let binder (b : String) : Name := Name.mkSimple s!"x{height st b}"
  let under (a b : String) : Nat := max (height st a) (height st b + 1)
  match fs with
  | ["v", i] => push 0 (return .bvar (← lit i))
  | ["s", l] => push 0 (return .sort (.succ (.ofNat (← lit l))))
  | ["p", a, b] => push (under a b) (return .forallE (binder b) (← node st a) (← node st b) .default)
  | ["l", a, b] => push (under a b) (return .lam (binder b) (← node st a) (← node st b) .default)
  | ["a", f, x] => push (max (height st f) (height st x)) (return .app (← node st f) (← node st x))
  | ["j", i, e] => push (height st e) (return .proj `Hx.Sig (← lit i) (← node st e))
  | "c" :: n :: ls => push 0 (return .const (Name.str `Hx n) (← ls.mapM fun l => return .ofNat (← lit l)))
  | "g" :: k :: ls => push 0 (return .const (heatherName k) (← ls.mapM fun l => return .ofNat (← lit l)))
  | ["n", d] => push 0 (return .lit (.natVal (← lit d)))
  | ["d", k, t, v] =>
    match (do pure (← node st t, ← node st v)) with
    | .ok (ty, val) => add st k (.defnDecl
        { name := heatherName k, levelParams := [], type := ty, value := val,
          hints := .abbrev, safety := .safe })
    | .error m => throw (IO.userError m)
  | ["ax", k, t] =>
    match node st t with
    | .ok ty => add st k (.axiomDecl { name := heatherName k, levelParams := [], type := ty, isUnsafe := false })
    | .error m => throw (IO.userError m)
  | "i" :: k :: np :: t :: cs =>
    let rec ctors : List String → Except String (List Constructor)
      | c :: ct :: rest => do pure ({ name := heatherName c, type := ← node st ct } :: (← ctors rest))
      | [] => pure []
      | _ => .error "odd constructor list"
    match (do pure (← lit np, ← node st t, ← ctors cs)) with
    | .ok (np, ty, ctors) => add st k (.inductDecl [] np [{ name := heatherName k, type := ty, ctors }] false)
    | .error m => throw (IO.userError s!"{m} in: {line}")
  | "x" :: k :: why => do
    IO.eprintln s!"{heatherName k}: skipped: {String.intercalate "\t" why}"
    pure { st with skipped := st.skipped + 1 }
  | _ => throw (IO.userError s!"bad line: {line}")

/-- Read `path` into an environment that imports `Hx`. -/
def load (path : System.FilePath) : IO St := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Hx }] {} 0
  let mut st : St := { env }
  for line in (← IO.FS.lines path) do
    st ← step st line
  return st

def St.summary (st : St) : String :=
  s!"kernel: {st.defs} definitions, {st.axioms} assumptions, {st.skipped} skipped, {st.failed} rejected"
