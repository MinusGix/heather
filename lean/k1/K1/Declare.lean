import K1.Nominal

/-! What a data type adds to a signature: the types of its constants, and what its
recursors and projections reduce to. The terms are built like in `nominal.rs` and
`reduce.rs`, with the same shifts, so that both can be compared (`Generated.lean`).

`base` is the first new global. `ls` are the levels the block is used at, and the block
itself already has them in place of its parameters. -/

namespace K1

deriving instance DecidableEq for Expr

/-- The head and its arguments, outermost first. -/
def Expr.spine : Expr → Expr × List Expr
  | .App f a => (f.spine.1, f.spine.2 ++ [a])
  | e => (e, [])

theorem spine_apps (i : Nat) (ls : List Level) (as : List Expr) :
    (apps (.Const i ls) as).spine = (.Const i ls, as) := by
  induction h : as.length generalizing as with
  | zero => rw [List.length_eq_zero_iff.mp h]; rfl
  | succ n ih =>
    rcases as.eq_nil_or_concat with rfl | ⟨as, a, rfl⟩
    · cases h
    · rw [List.concat_eq_append, apps_snoc, Expr.spine, ih as (by simpa using h)]

theorem apps_spine (e : Expr) : apps e.spine.1 e.spine.2 = e := by
  induction e with
  | App f a ih => rw [Expr.spine, apps_snoc, ih]
  | _ => rfl

namespace Nominal

def pis (ts : List Expr) (e : Expr) := ts.foldr .Pi e
def lams (ts : List Expr) (e : Expr) := ts.foldr .Lam e

/-- `len` variables from slot `start` in a context with `n` slots. -/
def slots (n start len : Nat) : List Expr :=
  (List.range len).map fun i => .Var (n - 1 - (start + i))

/-- Insert `n` slots below a telescope that already has `c` binders of its own. -/
def shiftTele (n c : Nat) : List Expr → List Expr
  | [] => []
  | t :: ts => t.shift n c :: shiftTele n (c+1) ts

def replaceTele (args : List Expr) (c : Nat) : List Expr → List Expr
  | [] => []
  | t :: ts => t.replace args 0 c :: replaceTele args (c+1) ts

/-- Closed over a common context, but bound one after the other. -/
def stack (j : Nat) : List Expr → List Expr
  | [] => []
  | t :: ts => t.shift j 0 :: stack (j+1) ts

def FieldDecl.substLevel (σ : Nat → Level) : FieldDecl → FieldDecl
  | .Plain t => .Plain (t.substLevel σ)
  | .Rec j ts is => .Rec j (ts.map (.substLevel σ)) (is.map (.substLevel σ))

def CtorDecl.substLevel (σ : Nat → Level) (c : CtorDecl) : CtorDecl where
  fields := c.fields.map fun f => (f.1.substLevel σ, f.2.subst σ)
  results := c.results.map (.substLevel σ)

def substDomains (σ : Nat → Level) (ts : List Domain) : List Domain :=
  ts.map fun t => (t.1.substLevel σ, t.2.subst σ)

def IndDecl.substLevel (σ : Nat → Level) (d : IndDecl) : IndDecl where
  indices := substDomains σ d.indices
  sort := d.sort.subst σ
  ctors := d.ctors.map (.substLevel σ)

/-- The levels of an instance. The lookup of a missing one is never used. -/
def at' (ls : List Level) (i : Nat) : Level := ls[i]?.getD .zero

def IndBlock.inst (b : IndBlock) (ls : List Level) : IndBlock where
  params := substDomains (at' ls) b.params
  members := b.members.map (.substLevel (at' ls))

def CoIndDecl.inst (b : CoIndDecl) (ls : List Level) : CoIndDecl where
  params := substDomains (at' ls) b.params
  indices := substDomains (at' ls) b.indices
  sort := b.sort.subst (at' ls)
  fields := b.fields.map fun f => (f.1.substLevel (at' ls), f.2.subst (at' ls))

/-- The types of the fields, the first of them in a context with `n` slots. -/
def fieldTys (base : Nat) (ls : List Level) (p n : Nat) : List Field → List Expr
  | [] => []
  | f :: fs => fieldTy base ls p n f.1 :: fieldTys base ls p (n+1) fs

structure RecField where
  slot : Nat
  member : Nat
  tele : List Expr
  indices : List Expr

/-- The recursive fields with their positions. -/
def recFields (r : Nat) : List Field → List RecField
  | [] => []
  | (.Plain _, _) :: fs => recFields (r+1) fs
  | (.Rec j ts is, _) :: fs => ⟨r, j, ts, is⟩ :: recFields (r+1) fs

/-- λ xs. builder (indices xs) (child xs), for hypotheses and recursive observations. -/
def recursive (ts is : List Expr) (actual : List Expr) (builder child : Expr) : Expr :=
  let n := ts.length
  lams (replaceTele actual 0 ts) (.App
    (apps (builder.shift n 0) (is.map fun i => i.replace actual 0 n))
    (apps (child.shift n 0) (slots n 0 n)))

namespace IndBlock
variable (b : IndBlock) (base : Nat) (ls : List Level)

def tele : List Expr := b.params.map Prod.fst

/-- All constructors in member order, each with its member. -/
def allCtors : List (Nat × CtorDecl) :=
  (b.members.mapIdx fun i d => d.ctors.map fun c => (i, c)).flatten

def familyTy (d : IndDecl) : Expr := pis (b.tele ++ d.indices.map Prod.fst) (.Sort d.sort)

def ctorTy (i : Nat) (c : CtorDecl) : Expr :=
  let p := b.params.length
  pis (b.tele ++ fieldTys base ls p p c.fields)
    (apps (.Const (base + i) ls) (slots (p + c.fields.length) 0 p ++ c.results))

/-- A member applied to the parameters and indices that are in scope. -/
def self (i : Nat) (d : IndDecl) : Expr :=
  let n := b.params.length + d.indices.length
  apps (.Const (base + i) ls) (slots n 0 n)

def motiveTy (v : Level) (i : Nat) (d : IndDecl) : Expr :=
  pis (d.indices.map Prod.fst ++ [b.self base ls i d]) (.Sort v)

/-- The hypothesis for a recursive field, after `k` fields and `h` hypotheses. -/
def hypTy (k h : Nat) (f : RecField) : Expr :=
  let m := b.members.length
  let later := k + h - f.slot
  let t := f.tele.length
  let n := k + h + t
  pis (shiftTele later 0 (shiftTele m f.slot f.tele)) (.App
    (apps (.Var (n + m - 1 - f.member))
      (f.indices.map fun i => (i.shift m (f.slot + t)).shift later t))
    (apps (.Var (n - 1 - f.slot)) (slots n (k + h) t)))

def hypTys (k h : Nat) : List RecField → List Expr
  | [] => []
  | f :: fs => b.hypTy k h f :: hypTys k (h+1) fs

def minorTy (j : Nat) (c : Nat × CtorDecl) : Expr :=
  let p := b.params.length
  let m := b.members.length
  let k := c.2.fields.length
  let hs := b.hypTys k 0 (recFields 0 c.2.fields)
  let n := p + m + k + hs.length
  pis (shiftTele m 0 (fieldTys base ls p p c.2.fields) ++ hs) (.App
    (apps (.Var (k + hs.length + m - 1 - c.1))
      (c.2.results.map fun t => (t.shift m k).shift hs.length 0))
    (apps (.Const (base + m + j) ls) (slots n 0 p ++ slots n (p + m) k)))

/-- Parameters, motives and minor premises. All recursors of the block start with them. -/
def common (v : Level) : List Expr :=
  b.tele ++ stack 0 (b.members.mapIdx (b.motiveTy base ls v)) ++
    stack 0 (b.allCtors.mapIdx (b.minorTy base ls))

def recTy (v : Level) (i : Nat) (d : IndDecl) : Expr :=
  let m := b.members.length
  let c := b.allCtors.length
  let r := d.indices.length
  pis (b.common base ls v ++
      shiftTele (m + c) 0 (d.indices.map Prod.fst ++ [b.self base ls i d]))
    (apps (.Var (r + 1 + c + m - 1 - i)) (slots (r+1) 0 (r+1)))

def prefixLen : Nat := b.params.length + b.members.length + b.allCtors.length

/-- ι. The hypotheses use the levels and parameters of the constructor, and nothing
compares them with those of the recursor. -/
def iota (levels i : Nat) (us : List Level) (args : List Expr) (x : Expr) : Option Expr :=
  let p := b.params.length
  let m := b.members.length
  match x.spine with
  | (.Const c ls, vals) =>
    match (b.inst ls).allCtors[c - (base + m)]?, args[p + m + (c - (base + m))]? with
    | some (i', d), some minor =>
      if base + m ≤ c ∧ i' = i ∧ ls.length = levels ∧ vals.length = p + d.fields.length then
        some (apps minor (vals.drop p ++ (recFields 0 d.fields).map fun f =>
          recursive f.tele f.indices (vals.take (p + f.slot))
            (apps (.Const (base + m + b.allCtors.length + f.member) us) (args.take b.prefixLen))
            (vals.getD (p + f.slot) .Zero)))
      else none
    | _, _ => none
  | _ => none

/-! A structure with η has one member without indices and one constructor with plain
fields. It has projections in place of a recursor. -/

def projections (base : Nat) (ls : List Level) (ps : List Expr) (n : Nat) : List Expr :=
  (List.range n).map fun j => apps (.Const (base + 2 + j) ls) ps

def projTy (i : Nat) (t : Expr) : Expr :=
  let p := b.params.length
  let prev := (projections base ls (slots (p+1) 0 p) i).map fun f => .App f (.Var 0)
  pis (b.tele ++ [apps (.Const base ls) (slots p 0 p)]) (t.replace prev 1 0)

def project (levels i : Nat) (x : Expr) : Option Expr :=
  match x.spine with
  | (.Const c ls, vals) =>
    let k := (b.allCtors.headD (0, ⟨[], []⟩)).2.fields.length
    if c = base + 1 ∧ ls.length = levels ∧ vals.length = b.params.length + k then
      vals[b.params.length + i]?
    else none
  | _ => none

end IndBlock

namespace CoIndDecl
variable (d : CoIndDecl) (base : Nat) (ls : List Level)

def tele : List Expr := d.params.map Prod.fst ++ d.indices.map Prod.fst

def self : Expr :=
  let n := d.params.length + d.indices.length
  apps (.Const base ls) (slots n 0 n)

def familyTy : Expr := pis d.tele (.Sort d.sort)

def projTy (f : FieldDecl) : Expr :=
  let p := d.params.length
  pis (d.tele ++ [d.self base ls])
    ((fieldTy base ls p (p + d.indices.length) f).shift 1 0)

/-- What a step returns, in the context of the parameters, S, the indices and the state. -/
def stepTy : FieldDecl → Expr
  | .Plain t => (t.shift 1 d.indices.length).shift 1 0
  | .Rec _ ts is =>
    let r := d.indices.length
    let t := ts.length
    pis (shiftTele 1 0 (shiftTele 1 r ts))
      (apps (.Var (r + 1 + t)) (is.map fun i => (i.shift 1 (r + t)).shift 1 t))

def inputs : List Expr :=
  let r := d.indices.length
  shiftTele 1 0 (d.indices.map Prod.fst) ++ [apps (.Var r) (slots r 0 r)]

def corecTy (v : Level) : Expr :=
  let r := d.indices.length
  pis (d.params.map Prod.fst ++ pis (d.indices.map Prod.fst) (.Sort v) ::
      stack 0 (d.fields.map fun f => pis d.inputs (d.stepTy f.1)))
    ((pis d.inputs (((d.self base ls).shift 1 r).shift 1 0)).shift d.fields.length 0)

/-- A projection of a `Corec`. The levels and parameters are those of the `Corec`, and
nothing compares them with those of the projection. -/
def observe (levels i : Nat) (x : Expr) : Option Expr :=
  let p := d.params.length
  let r := d.indices.length
  let pre := p + 1 + d.fields.length
  match x.spine with
  | (.Const c us, vals) =>
    match (d.inst (us.take levels)).fields[i]? with
    | none => none
    | some (f, _) =>
    if c = base + 1 + d.fields.length ∧ us.length = levels + 1 ∧ vals.length = pre + r + 1 then
      let next := apps (vals.getD (p + 1 + i) .Zero) (vals.drop pre)
      match f with
      | .Plain _ => some next
      | .Rec _ ts is => some (recursive ts is (vals.take p ++ (vals.drop pre).take r)
          (apps (.Const c us) (vals.take pre)) next)
    else none
  | _ => none

end CoIndDecl

/-- The new part of a signature. Globals count from the first new one. -/
structure Added where
  count : Nat
  arity : Nat → Nat
  ty : Nat → List Level → Expr
  target : Nat → Option Nat
  rule : Nat → List Level → List Expr → Expr → Option Expr
  struct : Nat → List Level → List Expr → Option (List Expr)

/-- A data type with `k` level parameters: its families, constructors and recursors.
A recursor has the level of the motives as its last one. -/
def IndBlock.added (b : IndBlock) (base k : Nat) : Added :=
  let m := b.members.length
  let c := b.allCtors.length
  { count := m + c + m
    arity i := if i < m + c then k else k + 1
    ty i ls :=
      let e := b.inst (ls.take k)
      let us := ls.take k
      match e.members[i]?, e.allCtors[i - m]?, e.members[i - (m + c)]? with
      | some d, _, _ => e.familyTy d
      | none, some (j, d), _ => e.ctorTy base us j d
      | none, none, some d => e.recTy base us (at' ls k) (i - (m + c)) d
      | none, none, none => .Nat
    target i := if i < m + c then none else
      (b.members[i - (m + c)]?).map fun d => b.prefixLen + d.indices.length
    rule i us args x := b.iota base k (i - (m + c)) us args x
    struct _ _ _ := none }

/-- A structure with η: its type, its constructor and its projections. -/
def IndBlock.structAdded (b : IndBlock) (base k : Nat) : Added :=
  let fields := (b.allCtors.headD (0, ⟨[], []⟩)).2.fields
  { count := 2 + fields.length
    arity _ := k
    ty i ls :=
      let e := b.inst ls
      match i, e.members, e.allCtors with
      | 0, d :: _, _ => e.familyTy d
      | 1, _, (j, d) :: _ => e.ctorTy base ls j d
      | i+2, _, (_, d) :: _ =>
        e.projTy base ls i ((fieldTys base ls b.params.length b.params.length d.fields).getD i .Nat)
      | _, _, _ => .Nat
    target i := if i < 2 then none else some b.params.length
    rule i _ _ x := b.project base k (i - 2) x
    struct i ls ps :=
      if i = 0 ∧ ps.length = b.params.length then some (projections base ls ps fields.length)
      else none }

/-- A coinductive record: its type, its projections and `Corec`, which has the level of
the states as its last one. -/
def CoIndDecl.added (d : CoIndDecl) (base k : Nat) : Added :=
  let n := d.fields.length
  { count := n + 2
    arity i := if i < n + 1 then k else k + 1
    ty i ls :=
      let e := d.inst (ls.take k)
      match i with
      | 0 => e.familyTy
      | i+1 => match e.fields[i]? with
        | some f => e.projTy base (ls.take k) f.1
        | none => e.corecTy base (ls.take k) (at' ls k)
    target i := if 0 < i ∧ i ≤ n then some (d.params.length + d.indices.length) else none
    rule i _ _ x := d.observe base k (i - 1) x
    struct _ _ _ := none }

end Nominal

/-- Add the globals `n`, …, `n + a.count - 1`. -/
def Signature.extend (D : Signature) (n : Nat) (a : Nominal.Added) : Signature where
  universes := D.universes
  arity i := if n ≤ i ∧ i < n + a.count then some (a.arity (i - n)) else D.arity i
  typeAt i := if n ≤ i ∧ i < n + a.count then a.ty (i - n) else D.typeAt i
  bodyAt i := if n ≤ i ∧ i < n + a.count then fun _ => none else D.bodyAt i
  target i := if n ≤ i ∧ i < n + a.count then a.target (i - n) else D.target i
  rule i := if n ≤ i ∧ i < n + a.count then a.rule (i - n) else D.rule i
  struct i := if n ≤ i ∧ i < n + a.count then a.struct (i - n) else D.struct i
  usable := D.usable
  top := D.top

end K1
