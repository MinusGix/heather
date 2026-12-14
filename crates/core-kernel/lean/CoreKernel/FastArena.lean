import CoreKernel.Expr
import CoreKernel.Subst
import CoreKernel.Fuel
import CoreKernel.Check
import CoreKernel.Spec.DeBruijn
import Std.Data.HashMap

/-!
Arena-backed flat DAG representation (`BaseArena` + per-task `Arena` overlay)
for fast, zero-RC-contention `K0` typechecking with exact decoding back to
`CoreKernel.Expr`.

Every node is stored as an unboxed scalar `FastNode` addressed by `NodeId := UInt32`.
A read-only `BaseArena` holds the decoded `.k0` DAG shared across all worker threads;
each worker appends newly constructed terms to its private `Arena` overlay.
-/

namespace CoreKernel

abbrev NodeId := UInt32

-- ---- Tag constants for all 40 `Expr` constructors ----
def tagVar : UInt8 := 0
def tagConst : UInt8 := 1
def tagSort : UInt8 := 2
def tagPi : UInt8 := 3
def tagLam : UInt8 := 4
def tagApp : UInt8 := 5
def tagSigma : UInt8 := 6
def tagPair : UInt8 := 7
def tagFst : UInt8 := 8
def tagSnd : UInt8 := 9
def tagUnit : UInt8 := 10
def tagTriv : UInt8 := 11
def tagEmpty : UInt8 := 12
def tagElimEmpty : UInt8 := 13
def tagSum : UInt8 := 14
def tagInl : UInt8 := 15
def tagInr : UInt8 := 16
def tagCase : UInt8 := 17
def tagNat : UInt8 := 18
def tagZero : UInt8 := 19
def tagNatLit : UInt8 := 20
def tagSucc : UInt8 := 21
def tagElimNat : UInt8 := 22
def tagId : UInt8 := 23
def tagRefl : UInt8 := 24
def tagJ : UInt8 := 25
def tagSEq : UInt8 := 26
def tagSRefl : UInt8 := 27
def tagSEmpty : UInt8 := 28
def tagElimSEmpty : UInt8 := 29
def tagSquash : UInt8 := 30
def tagMkSquash : UInt8 := 31
def tagElimSquash : UInt8 := 32
def tagUnsquashEmpty : UInt8 := 33
def tagW : UInt8 := 34
def tagSup : UInt8 := 35
def tagElimW : UInt8 := 36
def tagWf : UInt8 := 37
def tagSupf : UInt8 := 38
def tagElimWf : UInt8 := 39

/-- Number of child `NodeId`s used by a tag (`0..4`). -/
@[inline] def tagArity (tag : UInt8) : Nat :=
  match tag.toNat with
  | 0 | 1 | 2 | 10 | 11 | 12 | 18 | 19 | 20 | 28 => 0
  | 8 | 9 | 21 | 30 | 33 => 1
  | 3 | 4 | 5 | 6 | 13 | 14 | 24 | 27 | 29 | 31 | 34 | 37 => 2
  | 15 | 16 | 23 | 25 | 26 | 32 | 36 | 39 => 3
  | 7 | 17 | 22 | 35 | 38 => 4
  | _ => 0

/-- Binder depth increment for each child slot `(b0, b1, b2, b3)` of a tag. -/
@[inline] def tagBinders (tag : UInt8) : Nat × Nat × Nat × Nat :=
  match tag.toNat with
  | 3 | 4 | 6 | 7 | 34 | 35 | 37 | 38 => (0, 1, 0, 0)
  | 13 | 29 => (1, 0, 0, 0)
  | 17 => (1, 1, 1, 0)
  | 22 => (1, 0, 2, 0)
  | 25 => (2, 0, 0, 0)
  | 32 => (1, 1, 0, 0)
  | 36 | 39 => (1, 3, 0, 0)
  | _ => (0, 0, 0, 0)

/-- Flat scalar DAG node (zero heap pointers). -/
structure FastNode where
  tag : UInt8
  aux : UInt64 := 0
  c0 : UInt32 := 0
  c1 : UInt32 := 0
  c2 : UInt32 := 0
  c3 : UInt32 := 0
  deriving BEq, Repr, Inhabited

/-- Sentinel `loose` value indicating overflow / unknown upper bound. -/
def looseUnknown : UInt32 := 0xFFFFFFFF

@[inline] def looseMax (a b : UInt32) : UInt32 :=
  if a == looseUnknown || b == looseUnknown then looseUnknown
  else if a ≥ b then a else b

@[inline] def looseSub (a : UInt32) (k : Nat) : UInt32 :=
  if a == looseUnknown then looseUnknown
  else if a.toNat ≤ k then 0
  else (a.toNat - k).toUInt32

@[inline] def mixHash (h x : UInt64) : UInt64 :=
  let h' := h ^^^ (x + (0x9e3779b97f4a7c15 : UInt64) + (h <<< (6 : UInt64)) + (h >>> (2 : UInt64)))
  h' * (0xbf58476d1ce4e5b9 : UInt64)

/-- Read-only decoded `.k0` base DAG shared across all parallel workers. -/
structure BaseArena where
  nodes : Array FastNode := #[]
  loose : Array UInt32 := #[]
  hash : Array UInt64 := #[]
  deriving Inhabited

/-- Per-worker arena overlay on top of a shared read-only `BaseArena`. -/
structure Arena where
  base : BaseArena := {}
  localNodes : Array FastNode := #[]
  localLoose : Array UInt32 := #[]
  localHash : Array UInt64 := #[]
  deriving Inhabited

structure FastDecl where
  name : String
  ty : NodeId
  body : Option NodeId
  deriving Inhabited

structure FastEnv where
  slots : Array (Option FastDecl) := #[]
  limit : Nat := 0
  deriving Inhabited

namespace FastEnv

@[inline] def size (env : FastEnv) : Nat :=
  min env.limit env.slots.size

@[inline] def get (env : FastEnv) (id : UInt32) : Option FastDecl :=
  let i := id.toNat
  if h : i < env.size then
    env.slots[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_right _ _))
  else none

@[inline] def body (env : FastEnv) (id : UInt32) : Option NodeId :=
  (env.get id).bind (·.body)

@[inline] def ofSlots (slots : Array (Option FastDecl)) : FastEnv :=
  { slots, limit := slots.size }

@[inline] def prefixOf (slots : Array (Option FastDecl)) (k : Nat) : FastEnv :=
  { slots, limit := k }

@[inline] def push (env : FastEnv) (slot : Option FastDecl) : FastEnv :=
  if h : env.limit < env.slots.size then
    { slots := env.slots.set env.limit slot, limit := env.limit + 1 }
  else
    { slots := env.slots.push slot, limit := env.slots.size + 1 }

end FastEnv

namespace Arena

@[inline] def ofBase (base : BaseArena) : Arena := { base }

@[inline] def size (a : Arena) : Nat :=
  a.base.nodes.size + a.localNodes.size

@[inline] def nodeAt (a : Arena) (i : Nat) : FastNode :=
  if h : i < a.base.nodes.size then a.base.nodes[i]
  else
    let j := i - a.base.nodes.size
    if h2 : j < a.localNodes.size then a.localNodes[j]
    else default

@[inline] def looseAt (a : Arena) (i : Nat) : UInt32 :=
  if h : i < a.base.loose.size then a.base.loose[i]
  else
    let j := i - a.base.loose.size
    if h2 : j < a.localLoose.size then a.localLoose[j]
    else looseUnknown

@[inline] def hashAt (a : Arena) (i : Nat) : UInt64 :=
  if h : i < a.base.hash.size then a.base.hash[i]
  else
    let j := i - a.base.hash.size
    if h2 : j < a.localHash.size then a.localHash[j]
    else 0

@[inline] def isClosed (a : Arena) (id : NodeId) : Bool :=
  a.looseAt id.toNat == 0

/-- Compute `loose` bound for a node whose children already reside in `a`. -/
@[inline] def computeLoose (a : Arena) (n : FastNode) : UInt32 :=
  if n.tag == tagVar then
    if n.aux.toNat + 1 < looseUnknown.toNat then (n.aux.toNat + 1).toUInt32
    else looseUnknown
  else
    let ar := tagArity n.tag
    let (b0, b1, b2, b3) := tagBinders n.tag
    let r0 := if ar > 0 then looseSub (a.looseAt n.c0.toNat) b0 else 0
    let r1 := if ar > 1 then looseMax r0 (looseSub (a.looseAt n.c1.toNat) b1) else r0
    let r2 := if ar > 2 then looseMax r1 (looseSub (a.looseAt n.c2.toNat) b2) else r1
    if ar > 3 then looseMax r2 (looseSub (a.looseAt n.c3.toNat) b3) else r2

/-- Compute structural 64-bit hash for a node whose children already reside in `a`. -/
@[inline] def computeHash (a : Arena) (n : FastNode) : UInt64 :=
  let ar := tagArity n.tag
  let h0 := mixHash n.tag.toUInt64 n.aux
  let h1 := if ar > 0 then mixHash h0 (a.hashAt n.c0.toNat) else h0
  let h2 := if ar > 1 then mixHash h1 (a.hashAt n.c1.toNat) else h1
  let h3 := if ar > 2 then mixHash h2 (a.hashAt n.c2.toNat) else h2
  if ar > 3 then mixHash h3 (a.hashAt n.c3.toNat) else h3

/-- Push a node onto the local overlay, enforcing acyclicity and `UInt32` capacity. -/
def pushNode (a : Arena) (n : FastNode) : Except Error (Arena × NodeId) :=
  let sz := a.size
  if sz ≥ looseUnknown.toNat then
    .error .outOfFuel
  else
    let ar := tagArity n.tag
    if (ar > 0 && n.c0.toNat ≥ sz) ||
       (ar > 1 && n.c1.toNat ≥ sz) ||
       (ar > 2 && n.c2.toNat ≥ sz) ||
       (ar > 3 && n.c3.toNat ≥ sz) then
      .error .outOfFuel
    else
      let l := a.computeLoose n
      let h := a.computeHash n
      let ⟨base, localNodes, localLoose, localHash⟩ := a
      let a' : Arena := {
        base := base
        localNodes := localNodes.push n
        localLoose := localLoose.push l
        localHash := localHash.push h
      }
      .ok (a', sz.toUInt32)

-- ---- Smart constructors ----
@[inline] def mkVar (a : Arena) (i : Nat) : Except Error (Arena × NodeId) :=
  if i ≥ UInt64.size then .error .outOfFuel
  else a.pushNode { tag := tagVar, aux := i.toUInt64 }

@[inline] def mkConst (a : Arena) (id : UInt32) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagConst, aux := id.toUInt64 }

@[inline] def mkSort (a : Arena) (l : Level) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagSort, aux := l }

@[inline] def mkPi (a : Arena) (dom cod : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagPi, c0 := dom, c1 := cod }

@[inline] def mkLam (a : Arena) (dom body : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagLam, c0 := dom, c1 := body }

@[inline] def mkApp (a : Arena) (f x : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagApp, c0 := f, c1 := x }

@[inline] def mkSigma (a : Arena) (f s : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagSigma, c0 := f, c1 := s }

@[inline] def mkPair (a : Arena) (ft st x y : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagPair, c0 := ft, c1 := st, c2 := x, c3 := y }

@[inline] def mkFst (a : Arena) (p : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagFst, c0 := p }

@[inline] def mkSnd (a : Arena) (p : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagSnd, c0 := p }

@[inline] def mkUnit (a : Arena) (l : Level) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagUnit, aux := l }

@[inline] def mkTriv (a : Arena) (l : Level) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagTriv, aux := l }

@[inline] def mkEmpty (a : Arena) (l : Level) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagEmpty, aux := l }

@[inline] def mkElimEmpty (a : Arena) (m s : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagElimEmpty, c0 := m, c1 := s }

@[inline] def mkSum (a : Arena) (l r : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagSum, c0 := l, c1 := r }

@[inline] def mkInl (a : Arena) (l r x : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagInl, c0 := l, c1 := r, c2 := x }

@[inline] def mkInr (a : Arena) (l r y : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagInr, c0 := l, c1 := r, c2 := y }

@[inline] def mkCase (a : Arena) (m cl cr s : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagCase, c0 := m, c1 := cl, c2 := cr, c3 := s }

@[inline] def mkNat (a : Arena) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagNat }

@[inline] def mkZero (a : Arena) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagZero }

@[inline] def mkNatLit (a : Arena) (n : UInt64) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagNatLit, aux := n }

@[inline] def mkSucc (a : Arena) (n : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagSucc, c0 := n }

@[inline] def mkElimNat (a : Arena) (m b st s : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagElimNat, c0 := m, c1 := b, c2 := st, c3 := s }

@[inline] def mkId (a : Arena) (ty l r : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagId, c0 := ty, c1 := l, c2 := r }

@[inline] def mkRefl (a : Arena) (ty x : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagRefl, c0 := ty, c1 := x }

@[inline] def mkJ (a : Arena) (m b eq : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagJ, c0 := m, c1 := b, c2 := eq }

@[inline] def mkSEq (a : Arena) (ty l r : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagSEq, c0 := ty, c1 := l, c2 := r }

@[inline] def mkSRefl (a : Arena) (ty x : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagSRefl, c0 := ty, c1 := x }

@[inline] def mkSEmpty (a : Arena) (l : Level) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagSEmpty, aux := l }

@[inline] def mkElimSEmpty (a : Arena) (m s : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagElimSEmpty, c0 := m, c1 := s }

@[inline] def mkSquash (a : Arena) (ty : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagSquash, c0 := ty }

@[inline] def mkMkSquash (a : Arena) (ty x : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagMkSquash, c0 := ty, c1 := x }

@[inline] def mkElimSquash (a : Arena) (m c s : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagElimSquash, c0 := m, c1 := c, c2 := s }

@[inline] def mkUnsquashEmpty (a : Arena) (s : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagUnsquashEmpty, c0 := s }

@[inline] def mkW (a : Arena) (sh pos : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagW, c0 := sh, c1 := pos }

@[inline] def mkSup (a : Arena) (sh pos l cs : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagSup, c0 := sh, c1 := pos, c2 := l, c3 := cs }

@[inline] def mkElimW (a : Arena) (m st s : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagElimW, c0 := m, c1 := st, c2 := s }

@[inline] def mkWf (a : Arena) (l : Level) (sh ar : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagWf, aux := l, c0 := sh, c1 := ar }

@[inline] def mkSupf (a : Arena) (l : Level) (sh ar lbl cs : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagSupf, aux := l, c0 := sh, c1 := ar, c2 := lbl, c3 := cs }

@[inline] def mkElimWf (a : Arena) (m st s : NodeId) : Except Error (Arena × NodeId) :=
  a.pushNode { tag := tagElimWf, c0 := m, c1 := st, c2 := s }

-- ---- Total decoding back to `CoreKernel.Expr` ----

/-- Total decoding of node `id` in `a` to `CoreKernel.Expr`.
    Guarded by `c < id` so termination is unconditional (`termination_by id`). -/
def decode (a : Arena) (id : Nat) : Expr :=
  let n := a.nodeAt id
  let d0 := if _ : n.c0.toNat < id then decode a n.c0.toNat else .nat
  let d1 := if _ : n.c1.toNat < id then decode a n.c1.toNat else .nat
  let d2 := if _ : n.c2.toNat < id then decode a n.c2.toNat else .nat
  let d3 := if _ : n.c3.toNat < id then decode a n.c3.toNat else .nat
  match n.tag.toNat with
  | 0 => .var n.aux.toNat
  | 1 => .const n.aux.toUInt32
  | 2 => .sort n.aux
  | 3 => .pi d0 d1
  | 4 => .lam d0 d1
  | 5 => .app d0 d1
  | 6 => .sigma d0 d1
  | 7 => .pair d0 d1 d2 d3
  | 8 => .fst d0
  | 9 => .snd d0
  | 10 => .unit n.aux
  | 11 => .triv n.aux
  | 12 => .empty n.aux
  | 13 => .elimEmpty d0 d1
  | 14 => .sum d0 d1
  | 15 => .inl d0 d1 d2
  | 16 => .inr d0 d1 d2
  | 17 => .case d0 d1 d2 d3
  | 18 => .nat
  | 19 => .zero
  | 20 => .natLit n.aux
  | 21 => .succ d0
  | 22 => .elimNat d0 d1 d2 d3
  | 23 => .id d0 d1 d2
  | 24 => .refl d0 d1
  | 25 => .j d0 d1 d2
  | 26 => .sEq d0 d1 d2
  | 27 => .sRefl d0 d1
  | 28 => .sEmpty n.aux
  | 29 => .elimSEmpty d0 d1
  | 30 => .squash d0
  | 31 => .mkSquash d0 d1
  | 32 => .elimSquash d0 d1 d2
  | 33 => .unsquashEmpty d0
  | 34 => .w d0 d1
  | 35 => .sup d0 d1 d2 d3
  | 36 => .elimW d0 d1 d2
  | 37 => .wf n.aux d0 d1
  | 38 => .supf n.aux d0 d1 d2 d3
  | 39 => .elimWf d0 d1 d2
  | _ => .nat
termination_by id

/-- Decode a `FastDecl` using `a`. -/
def decodeDecl (a : Arena) (d : FastDecl) : Decl :=
  { name := d.name
    ty := a.decode d.ty.toNat
    body := d.body.map (fun b => a.decode b.toNat) }

/-- Decode a `FastEnv` using `a` (restricted to its visible prefix `0..env.size`). -/
def decodeEnv (a : Arena) (env : FastEnv) : Env :=
  { slots := (env.slots.extract 0 env.size).map (fun s => s.map (a.decodeDecl)) }

-- ---- Well-formedness and monotonic extension invariants ----

/-- `loose` bound invariant: whenever `l ≠ looseUnknown`, `looseBvars e ≤ l.toNat`. -/
def looseOk (l : UInt32) (e : Expr) : Prop :=
  l ≠ looseUnknown → Spec.looseBvars e ≤ l.toNat

/-- Acyclicity of node `n` at index `i`. -/
def NodeAcyclic (i : Nat) (n : FastNode) : Prop :=
  (tagArity n.tag > 0 → n.c0.toNat < i) ∧
  (tagArity n.tag > 1 → n.c1.toNat < i) ∧
  (tagArity n.tag > 2 → n.c2.toNat < i) ∧
  (tagArity n.tag > 3 → n.c3.toNat < i)

/-- Well-formedness of an `Arena`: aligned arrays, acyclic children, accurate `loose` bounds. -/
structure WF (a : Arena) : Prop where
  baseSizes : a.base.loose.size = a.base.nodes.size ∧ a.base.hash.size = a.base.nodes.size
  localSizes : a.localLoose.size = a.localNodes.size ∧ a.localHash.size = a.localNodes.size
  sizeLt : a.size ≤ looseUnknown.toNat
  acyclic : ∀ i, i < a.size → NodeAcyclic i (a.nodeAt i)
  looseValid : ∀ i, i < a.size → looseOk (a.looseAt i) (a.decode i)

/-- Monotonic arena extension: `a'` preserves all existing nodes `< a.size`. -/
structure Extends (a a' : Arena) : Prop where
  baseEq : a'.base = a.base
  sizeLe : a.size ≤ a'.size
  nodeEq : ∀ i, i < a.size → a'.nodeAt i = a.nodeAt i
  looseEq : ∀ i, i < a.size → a'.looseAt i = a.looseAt i

theorem Extends.refl (a : Arena) : a.Extends a :=
  ⟨rfl, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Extends.trans {a b c : Arena} (h1 : a.Extends b) (h2 : b.Extends c) : a.Extends c :=
  ⟨h2.baseEq.trans h1.baseEq, Nat.le_trans h1.sizeLe h2.sizeLe,
   fun i hi => (h2.nodeEq i (Nat.lt_of_lt_of_le hi h1.sizeLe)).trans (h1.nodeEq i hi),
   fun i hi => (h2.looseEq i (Nat.lt_of_lt_of_le hi h1.sizeLe)).trans (h1.looseEq i hi)⟩

/-- Decoding is invariant under monotonic `Arena.Extends`! -/
theorem decode_extends {a a' : Arena} (hext : a.Extends a') :
    ∀ id, id < a.size → a'.decode id = a.decode id := by
  intro id
  induction id using Nat.strongRecOn with
  | ind id ih =>
    intro hid
    unfold decode
    rw [hext.nodeEq id hid]
    have hsub : ∀ c : UInt32,
        (if h : c.toNat < id then a'.decode c.toNat else .nat) =
        (if h : c.toNat < id then a.decode c.toNat else .nat) := by
      intro c
      split
      · rename_i hlt
        exact ih c.toNat hlt (Nat.lt_trans hlt hid)
      · rfl
    simp only [hsub]

theorem decodeDecl_extends {a a' : Arena} (hext : a.Extends a') (d : FastDecl)
    (hty : d.ty.toNat < a.size) (hb : ∀ b, d.body = some b → b.toNat < a.size) :
    a'.decodeDecl d = a.decodeDecl d := by
  unfold decodeDecl
  congr 1
  · exact decode_extends hext d.ty.toNat hty
  · cases h : d.body with
    | none => rfl
    | some b =>
      simp only [Option.map_some]
      congr 1
      exact decode_extends hext b.toNat (hb b h)

private theorem looseMax_ok {a b : UInt32} {x y : Nat}
    (ha : a ≠ looseUnknown → x ≤ a.toNat) (hb : b ≠ looseUnknown → y ≤ b.toNat) :
    looseMax a b ≠ looseUnknown → max x y ≤ (looseMax a b).toNat := by
  unfold looseMax
  by_cases h1 : (a == looseUnknown || b == looseUnknown) = true
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have ha' : a ≠ looseUnknown := by
      intro hc; rw [hc] at h1; simp at h1
    have hb' : b ≠ looseUnknown := by
      intro hc; rw [hc] at h1; simp at h1
    have hx := ha ha'
    have hy := hb hb'
    intro _
    split
    · rename_i hge
      have hge' : b.toNat ≤ a.toNat := hge
      omega
    · rename_i hlt
      have hlt' : a.toNat ≤ b.toNat := by
        have : ¬ (b ≤ a) := hlt
        exact Nat.le_of_not_le (fun h => this h)
      omega

private theorem looseSub_ok {a : UInt32} {x k : Nat}
    (ha : a ≠ looseUnknown → x ≤ a.toNat) :
    looseSub a k ≠ looseUnknown → x - k ≤ (looseSub a k).toNat := by
  unfold looseSub
  by_cases hu : (a == looseUnknown) = true
  · simp [hu]
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    have ha' : a ≠ looseUnknown := by
      intro hc; rw [hc] at hu; simp at hu
    have hx := ha ha'
    intro _
    by_cases hle : a.toNat ≤ k
    · simp only [hle, ↓reduceIte]
      omega
    · simp only [hle, ↓reduceIte]
      have hlt : a.toNat - k < UInt32.size := Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.toNat_lt
      rw [UInt32.toNat_ofNat_of_lt' hlt]
      omega

private theorem nodeAt_push_lt (a : Arena) (n : FastNode) (l : UInt32) (h : UInt64)
    (i : Nat) (hi : i < a.size) :
    ({ base := a.base, localNodes := a.localNodes.push n,
       localLoose := a.localLoose.push l, localHash := a.localHash.push h : Arena }).nodeAt i =
      a.nodeAt i := by
  unfold nodeAt size at *
  by_cases h1 : i < a.base.nodes.size
  · simp [h1]
  · simp only [h1, ↓reduceDIte]
    have h2 : i - a.base.nodes.size < a.localNodes.size := by omega
    simp only [Array.size_push, show i - a.base.nodes.size < a.localNodes.size + 1 by omega,
      h2, ↓reduceDIte, Array.getElem_push_lt h2]

private theorem nodeAt_push_eq (a : Arena) (n : FastNode) (l : UInt32) (h : UInt64) :
    ({ base := a.base, localNodes := a.localNodes.push n,
       localLoose := a.localLoose.push l, localHash := a.localHash.push h : Arena }).nodeAt a.size = n := by
  unfold nodeAt size
  have h1 : ¬ (a.base.nodes.size + a.localNodes.size < a.base.nodes.size) := by omega
  simp only [h1, ↓reduceDIte, Nat.add_sub_cancel_left, Array.size_push, Nat.lt_succ_self,
    Array.getElem_push_eq]

private theorem looseAt_push_lt (a : Arena) (hwf : a.WF) (n : FastNode) (l : UInt32) (h : UInt64)
    (i : Nat) (hi : i < a.size) :
    ({ base := a.base, localNodes := a.localNodes.push n,
       localLoose := a.localLoose.push l, localHash := a.localHash.push h : Arena }).looseAt i =
      a.looseAt i := by
  unfold looseAt size at *
  have hb := hwf.baseSizes.1
  have hl := hwf.localSizes.1
  by_cases h1 : i < a.base.loose.size
  · simp [h1]
  · simp only [h1, ↓reduceDIte]
    have h2 : i - a.base.loose.size < a.localLoose.size := by omega
    simp only [Array.size_push, show i - a.base.loose.size < a.localLoose.size + 1 by omega,
      h2, ↓reduceDIte, Array.getElem_push_lt h2]

private theorem looseAt_push_eq (a : Arena) (hwf : a.WF) (n : FastNode) (l : UInt32) (h : UInt64) :
    ({ base := a.base, localNodes := a.localNodes.push n,
       localLoose := a.localLoose.push l, localHash := a.localHash.push h : Arena }).looseAt a.size = l := by
  unfold looseAt size
  have hb := hwf.baseSizes.1
  have hl := hwf.localSizes.1
  have h1 : ¬ (a.base.nodes.size + a.localNodes.size < a.base.loose.size) := by omega
  have h2 : a.base.nodes.size + a.localNodes.size - a.base.loose.size = a.localLoose.size := by omega
  simp only [h1, ↓reduceDIte, h2, Array.size_push, Nat.lt_succ_self, Array.getElem_push_eq]

set_option maxHeartbeats 800000 in
private theorem looseOk_computeLoose (a : Arena) (i : Nat) (n : FastNode)
    (hacyc : NodeAcyclic i n) (hnode : a.nodeAt i = n)
    (hl0 : tagArity n.tag > 0 → looseOk (a.looseAt n.c0.toNat) (a.decode n.c0.toNat))
    (hl1 : tagArity n.tag > 1 → looseOk (a.looseAt n.c1.toNat) (a.decode n.c1.toNat))
    (hl2 : tagArity n.tag > 2 → looseOk (a.looseAt n.c2.toNat) (a.decode n.c2.toNat))
    (hl3 : tagArity n.tag > 3 → looseOk (a.looseAt n.c3.toNat) (a.decode n.c3.toNat)) :
    looseOk (a.computeLoose n) (a.decode i) := by
  intro hne
  have hdec : ∀ (c : UInt32), c.toNat < i →
      (if _ : c.toNat < i then a.decode c.toNat else .nat) = a.decode c.toNat :=
    fun c hc => by simp [hc]
  have hmax : ∀ (u v : UInt32) (x y : Nat),
      (u ≠ looseUnknown → x ≤ u.toNat) → (v ≠ looseUnknown → y ≤ v.toNat) →
      looseMax u v ≠ looseUnknown → max x y ≤ (looseMax u v).toNat :=
    fun _ _ _ _ hu hv => looseMax_ok hu hv
  have hsub : ∀ (u : UInt32) (x k : Nat),
      (u ≠ looseUnknown → x ≤ u.toNat) →
      looseSub u k ≠ looseUnknown → x - k ≤ (looseSub u k).toNat :=
    fun _ _ _ hu => looseSub_ok hu
  unfold decode
  rw [hnode]
  unfold computeLoose at hne ⊢
  rcases n with ⟨tag, aux, c0, c1, c2, c3⟩
  by_cases ht0 : tag = tagVar
  · subst ht0
    simp only [tagVar, BEq.rfl, ↓reduceIte] at hne ⊢
    by_cases hlt : aux.toNat + 1 < looseUnknown.toNat
    · simp only [hlt, ↓reduceIte] at hne ⊢
      have hlt32 : aux.toNat + 1 < UInt32.size := by
        have : looseUnknown.toNat < UInt32.size := looseUnknown.toNat_lt
        omega
      rw [UInt32.toNat_ofNat_of_lt' hlt32]
      simp [Spec.looseBvars]
    · simp [hlt] at hne
  · have hneVar : (tag == tagVar) = false := by
      cases h : (tag == tagVar)
      · rfl
      · exact absurd (beq_iff_eq.mp h) ht0
    simp only [hneVar, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    unfold NodeAcyclic at hacyc
    dsimp only at hacyc hl0 hl1 hl2 hl3
    split
    all_goals try (rename_i htn)
    · exfalso; apply ht0; exact UInt8.toNat_inj.mp ‹_›
    · simp [Spec.looseBvars]
    · simp [Spec.looseBvars]
    · -- 3: pi
      have hc0 := hacyc.1 (by simp [tagArity, htn])
      have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, Spec.looseBvars] at hne ⊢
      exact hmax _ _ _ _ (fun h => by simpa using hsub _ _ 0 (hl0 (by simp [tagArity, htn])) h)
        (fun h => hsub _ _ 1 (hl1 (by simp [tagArity, htn])) h) hne
    · -- 4: lam
      have hc0 := hacyc.1 (by simp [tagArity, htn])
      have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, Spec.looseBvars] at hne ⊢
      exact hmax _ _ _ _ (fun h => by simpa using hsub _ _ 0 (hl0 (by simp [tagArity, htn])) h)
        (fun h => hsub _ _ 1 (hl1 (by simp [tagArity, htn])) h) hne
    · -- 5: app
      have hc0 := hacyc.1 (by simp [tagArity, htn])
      have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, Spec.looseBvars] at hne ⊢
      exact hmax _ _ _ _ (fun h => by simpa using hsub _ _ 0 (hl0 (by simp [tagArity, htn])) h)
        (fun h => by simpa using hsub _ _ 0 (hl1 (by simp [tagArity, htn])) h) hne
    · -- 6: sigma
      have hc0 := hacyc.1 (by simp [tagArity, htn])
      have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, Spec.looseBvars] at hne ⊢
      exact hmax _ _ _ _ (fun h => by simpa using hsub _ _ 0 (hl0 (by simp [tagArity, htn])) h)
        (fun h => hsub _ _ 1 (hl1 (by simp [tagArity, htn])) h) hne
    · -- 7: pair
      have hc0 := hacyc.1 (by simp [tagArity, htn]); have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      have hc2 := hacyc.2.2.1 (by simp [tagArity, htn]); have hc3 := hacyc.2.2.2 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, hdec c2 hc2, hdec c3 hc3, Spec.looseBvars] at hne ⊢
      have h4 := hmax _ _ _ _ (hmax _ _ _ _ (hmax _ _ _ _
        (fun h => by simpa using hsub _ _ 0 (hl0 (by simp [tagArity, htn])) h)
        (fun h => hsub _ _ 1 (hl1 (by simp [tagArity, htn])) h))
        (fun h => by simpa using hsub _ _ 0 (hl2 (by simp [tagArity, htn])) h))
        (fun h => by simpa using hsub _ _ 0 (hl3 (by simp [tagArity, htn])) h) hne
      omega
    · -- 8: fst
      have hc0 := hacyc.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, Spec.looseBvars] at hne ⊢
      simpa using hsub _ _ 0 (hl0 (by simp [tagArity, htn])) hne
    · -- 9: snd
      have hc0 := hacyc.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, Spec.looseBvars] at hne ⊢
      simpa using hsub _ _ 0 (hl0 (by simp [tagArity, htn])) hne
    · simp [Spec.looseBvars] -- 10
    · simp [Spec.looseBvars] -- 11
    · simp [Spec.looseBvars] -- 12
    · -- 13: elimEmpty
      have hc0 := hacyc.1 (by simp [tagArity, htn]); have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, Spec.looseBvars] at hne ⊢
      exact hmax _ _ _ _ (fun h => hsub _ _ 1 (hl0 (by simp [tagArity, htn])) h)
        (fun h => by simpa using hsub _ _ 0 (hl1 (by simp [tagArity, htn])) h) hne
    · -- 14: sum
      have hc0 := hacyc.1 (by simp [tagArity, htn]); have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, Spec.looseBvars] at hne ⊢
      exact hmax _ _ _ _ (fun h => by simpa using hsub _ _ 0 (hl0 (by simp [tagArity, htn])) h)
        (fun h => by simpa using hsub _ _ 0 (hl1 (by simp [tagArity, htn])) h) hne
    · -- 15: inl
      have hc0 := hacyc.1 (by simp [tagArity, htn]); have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      have hc2 := hacyc.2.2.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, hdec c2 hc2, Spec.looseBvars] at hne ⊢
      exact hmax _ _ _ _ (hmax _ _ _ _
        (fun h => by simpa using hsub _ _ 0 (hl0 (by simp [tagArity, htn])) h)
        (fun h => by simpa using hsub _ _ 0 (hl1 (by simp [tagArity, htn])) h))
        (fun h => by simpa using hsub _ _ 0 (hl2 (by simp [tagArity, htn])) h) hne
    · -- 16: inr
      have hc0 := hacyc.1 (by simp [tagArity, htn]); have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      have hc2 := hacyc.2.2.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, hdec c2 hc2, Spec.looseBvars] at hne ⊢
      exact hmax _ _ _ _ (hmax _ _ _ _
        (fun h => by simpa using hsub _ _ 0 (hl0 (by simp [tagArity, htn])) h)
        (fun h => by simpa using hsub _ _ 0 (hl1 (by simp [tagArity, htn])) h))
        (fun h => by simpa using hsub _ _ 0 (hl2 (by simp [tagArity, htn])) h) hne
    · -- 17: case
      have hc0 := hacyc.1 (by simp [tagArity, htn]); have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      have hc2 := hacyc.2.2.1 (by simp [tagArity, htn]); have hc3 := hacyc.2.2.2 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, hdec c2 hc2, hdec c3 hc3, Spec.looseBvars] at hne ⊢
      have h4 := hmax _ _ _ _ (hmax _ _ _ _ (hmax _ _ _ _
        (fun h => hsub _ _ 1 (hl0 (by simp [tagArity, htn])) h)
        (fun h => hsub _ _ 1 (hl1 (by simp [tagArity, htn])) h))
        (fun h => hsub _ _ 1 (hl2 (by simp [tagArity, htn])) h))
        (fun h => by simpa using hsub _ _ 0 (hl3 (by simp [tagArity, htn])) h) hne
      omega
    · simp [Spec.looseBvars] -- 18
    · simp [Spec.looseBvars] -- 19
    · simp [Spec.looseBvars] -- 20
    · -- 21: succ
      have hc0 := hacyc.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, Spec.looseBvars] at hne ⊢
      simpa using hsub _ _ 0 (hl0 (by simp [tagArity, htn])) hne
    · -- 22: elimNat
      have hc0 := hacyc.1 (by simp [tagArity, htn]); have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      have hc2 := hacyc.2.2.1 (by simp [tagArity, htn]); have hc3 := hacyc.2.2.2 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, hdec c2 hc2, hdec c3 hc3, Spec.looseBvars] at hne ⊢
      have h4 := hmax _ _ _ _ (hmax _ _ _ _ (hmax _ _ _ _
        (fun h => hsub _ _ 1 (hl0 (by simp [tagArity, htn])) h)
        (fun h => by simpa using hsub _ _ 0 (hl1 (by simp [tagArity, htn])) h))
        (fun h => hsub _ _ 2 (hl2 (by simp [tagArity, htn])) h))
        (fun h => by simpa using hsub _ _ 0 (hl3 (by simp [tagArity, htn])) h) hne
      omega
    · -- 23: id
      have hc0 := hacyc.1 (by simp [tagArity, htn]); have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      have hc2 := hacyc.2.2.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, hdec c2 hc2, Spec.looseBvars] at hne ⊢
      exact hmax _ _ _ _ (hmax _ _ _ _
        (fun h => by simpa using hsub _ _ 0 (hl0 (by simp [tagArity, htn])) h)
        (fun h => by simpa using hsub _ _ 0 (hl1 (by simp [tagArity, htn])) h))
        (fun h => by simpa using hsub _ _ 0 (hl2 (by simp [tagArity, htn])) h) hne
    · -- 24: refl
      have hc0 := hacyc.1 (by simp [tagArity, htn]); have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, Spec.looseBvars] at hne ⊢
      exact hmax _ _ _ _ (fun h => by simpa using hsub _ _ 0 (hl0 (by simp [tagArity, htn])) h)
        (fun h => by simpa using hsub _ _ 0 (hl1 (by simp [tagArity, htn])) h) hne
    · -- 25: j
      have hc0 := hacyc.1 (by simp [tagArity, htn]); have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      have hc2 := hacyc.2.2.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, hdec c2 hc2, Spec.looseBvars] at hne ⊢
      exact hmax _ _ _ _ (hmax _ _ _ _
        (fun h => hsub _ _ 2 (hl0 (by simp [tagArity, htn])) h)
        (fun h => by simpa using hsub _ _ 0 (hl1 (by simp [tagArity, htn])) h))
        (fun h => by simpa using hsub _ _ 0 (hl2 (by simp [tagArity, htn])) h) hne
    · -- 26: sEq
      have hc0 := hacyc.1 (by simp [tagArity, htn]); have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      have hc2 := hacyc.2.2.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, hdec c2 hc2, Spec.looseBvars] at hne ⊢
      exact hmax _ _ _ _ (hmax _ _ _ _
        (fun h => by simpa using hsub _ _ 0 (hl0 (by simp [tagArity, htn])) h)
        (fun h => by simpa using hsub _ _ 0 (hl1 (by simp [tagArity, htn])) h))
        (fun h => by simpa using hsub _ _ 0 (hl2 (by simp [tagArity, htn])) h) hne
    · -- 27: sRefl
      have hc0 := hacyc.1 (by simp [tagArity, htn]); have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, Spec.looseBvars] at hne ⊢
      exact hmax _ _ _ _ (fun h => by simpa using hsub _ _ 0 (hl0 (by simp [tagArity, htn])) h)
        (fun h => by simpa using hsub _ _ 0 (hl1 (by simp [tagArity, htn])) h) hne
    · simp [Spec.looseBvars] -- 28
    · -- 29: elimSEmpty
      have hc0 := hacyc.1 (by simp [tagArity, htn]); have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, Spec.looseBvars] at hne ⊢
      exact hmax _ _ _ _ (fun h => hsub _ _ 1 (hl0 (by simp [tagArity, htn])) h)
        (fun h => by simpa using hsub _ _ 0 (hl1 (by simp [tagArity, htn])) h) hne
    · -- 30: squash
      have hc0 := hacyc.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, Spec.looseBvars] at hne ⊢
      simpa using hsub _ _ 0 (hl0 (by simp [tagArity, htn])) hne
    · -- 31: mkSquash
      have hc0 := hacyc.1 (by simp [tagArity, htn]); have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, Spec.looseBvars] at hne ⊢
      exact hmax _ _ _ _ (fun h => by simpa using hsub _ _ 0 (hl0 (by simp [tagArity, htn])) h)
        (fun h => by simpa using hsub _ _ 0 (hl1 (by simp [tagArity, htn])) h) hne
    · -- 32: elimSquash
      have hc0 := hacyc.1 (by simp [tagArity, htn]); have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      have hc2 := hacyc.2.2.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, hdec c2 hc2, Spec.looseBvars] at hne ⊢
      exact hmax _ _ _ _ (hmax _ _ _ _
        (fun h => hsub _ _ 1 (hl0 (by simp [tagArity, htn])) h)
        (fun h => hsub _ _ 1 (hl1 (by simp [tagArity, htn])) h))
        (fun h => by simpa using hsub _ _ 0 (hl2 (by simp [tagArity, htn])) h) hne
    · -- 33: unsquashEmpty
      have hc0 := hacyc.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, Spec.looseBvars] at hne ⊢
      simpa using hsub _ _ 0 (hl0 (by simp [tagArity, htn])) hne
    · -- 34: w
      have hc0 := hacyc.1 (by simp [tagArity, htn]); have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, Spec.looseBvars] at hne ⊢
      exact hmax _ _ _ _ (fun h => by simpa using hsub _ _ 0 (hl0 (by simp [tagArity, htn])) h)
        (fun h => hsub _ _ 1 (hl1 (by simp [tagArity, htn])) h) hne
    · -- 35: sup
      have hc0 := hacyc.1 (by simp [tagArity, htn]); have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      have hc2 := hacyc.2.2.1 (by simp [tagArity, htn]); have hc3 := hacyc.2.2.2 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, hdec c2 hc2, hdec c3 hc3, Spec.looseBvars] at hne ⊢
      have h4 := hmax _ _ _ _ (hmax _ _ _ _ (hmax _ _ _ _
        (fun h => by simpa using hsub _ _ 0 (hl0 (by simp [tagArity, htn])) h)
        (fun h => hsub _ _ 1 (hl1 (by simp [tagArity, htn])) h))
        (fun h => by simpa using hsub _ _ 0 (hl2 (by simp [tagArity, htn])) h))
        (fun h => by simpa using hsub _ _ 0 (hl3 (by simp [tagArity, htn])) h) hne
      omega
    · -- 36: elimW
      have hc0 := hacyc.1 (by simp [tagArity, htn]); have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      have hc2 := hacyc.2.2.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, hdec c2 hc2, Spec.looseBvars] at hne ⊢
      exact hmax _ _ _ _ (hmax _ _ _ _
        (fun h => hsub _ _ 1 (hl0 (by simp [tagArity, htn])) h)
        (fun h => hsub _ _ 3 (hl1 (by simp [tagArity, htn])) h))
        (fun h => by simpa using hsub _ _ 0 (hl2 (by simp [tagArity, htn])) h) hne
    · -- 37: wf
      have hc0 := hacyc.1 (by simp [tagArity, htn]); have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, Spec.looseBvars] at hne ⊢
      exact hmax _ _ _ _ (fun h => by simpa using hsub _ _ 0 (hl0 (by simp [tagArity, htn])) h)
        (fun h => hsub _ _ 1 (hl1 (by simp [tagArity, htn])) h) hne
    · -- 38: supf
      have hc0 := hacyc.1 (by simp [tagArity, htn]); have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      have hc2 := hacyc.2.2.1 (by simp [tagArity, htn]); have hc3 := hacyc.2.2.2 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, hdec c2 hc2, hdec c3 hc3, Spec.looseBvars] at hne ⊢
      have h4 := hmax _ _ _ _ (hmax _ _ _ _ (hmax _ _ _ _
        (fun h => by simpa using hsub _ _ 0 (hl0 (by simp [tagArity, htn])) h)
        (fun h => hsub _ _ 1 (hl1 (by simp [tagArity, htn])) h))
        (fun h => by simpa using hsub _ _ 0 (hl2 (by simp [tagArity, htn])) h))
        (fun h => by simpa using hsub _ _ 0 (hl3 (by simp [tagArity, htn])) h) hne
      omega
    · -- 39: elimWf
      have hc0 := hacyc.1 (by simp [tagArity, htn]); have hc1 := hacyc.2.1 (by simp [tagArity, htn])
      have hc2 := hacyc.2.2.1 (by simp [tagArity, htn])
      simp only [tagArity, tagBinders, htn, gt_iff_lt, Nat.reduceLT, ↓reduceIte, hdec c0 hc0, hdec c1 hc1, hdec c2 hc2, Spec.looseBvars] at hne ⊢
      exact hmax _ _ _ _ (hmax _ _ _ _
        (fun h => hsub _ _ 1 (hl0 (by simp [tagArity, htn])) h)
        (fun h => hsub _ _ 3 (hl1 (by simp [tagArity, htn])) h))
        (fun h => by simpa using hsub _ _ 0 (hl2 (by simp [tagArity, htn])) h) hne
    · simp [Spec.looseBvars]

private theorem computeLoose_extends {a a' : Arena} (hext : a.Extends a') (n : FastNode)
    (hacyc : NodeAcyclic a.size n) :
    a'.computeLoose n = a.computeLoose n := by
  unfold computeLoose
  split
  · rfl
  · have h0 : tagArity n.tag > 0 → a'.looseAt n.c0.toNat = a.looseAt n.c0.toNat :=
      fun h => hext.looseEq _ (hacyc.1 h)
    have h1 : tagArity n.tag > 1 → a'.looseAt n.c1.toNat = a.looseAt n.c1.toNat :=
      fun h => hext.looseEq _ (hacyc.2.1 h)
    have h2 : tagArity n.tag > 2 → a'.looseAt n.c2.toNat = a.looseAt n.c2.toNat :=
      fun h => hext.looseEq _ (hacyc.2.2.1 h)
    have h3 : tagArity n.tag > 3 → a'.looseAt n.c3.toNat = a.looseAt n.c3.toNat :=
      fun h => hext.looseEq _ (hacyc.2.2.2 h)
    by_cases c0 : tagArity n.tag > 0
    · simp only [c0, ↓reduceIte, h0 c0]
      by_cases c1 : tagArity n.tag > 1
      · simp only [c1, ↓reduceIte, h1 c1]
        by_cases c2 : tagArity n.tag > 2
        · simp only [c2, ↓reduceIte, h2 c2]
          by_cases c3 : tagArity n.tag > 3
          · simp only [c3, ↓reduceIte, h3 c3]
          · simp [c3]
        · simp [c2, show ¬ (tagArity n.tag > 3) by omega]
      · simp [c1, show ¬ (tagArity n.tag > 2) by omega, show ¬ (tagArity n.tag > 3) by omega]
    · simp [c0, show ¬ (tagArity n.tag > 1) by omega, show ¬ (tagArity n.tag > 2) by omega,
            show ¬ (tagArity n.tag > 3) by omega]

/-- `pushNode` preserves `WF`, extends `a`, places `n` at `id = a.size`, and `id.toNat < a'.size`. -/
theorem pushNode_spec {a : Arena} (hwf : a.WF) {n : FastNode} {a' : Arena} {id : NodeId}
    (h : a.pushNode n = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat = a.size ∧ id.toNat < a'.size ∧ a'.nodeAt id.toNat = n := by
  unfold pushNode at h
  by_cases hcap : a.size ≥ looseUnknown.toNat
  · simp [hcap] at h
  · simp only [hcap, ↓reduceIte] at h
    by_cases hbad :
        ((tagArity n.tag > 0 && n.c0.toNat ≥ a.size) ||
         (tagArity n.tag > 1 && n.c1.toNat ≥ a.size) ||
         (tagArity n.tag > 2 && n.c2.toNat ≥ a.size) ||
         (tagArity n.tag > 3 && n.c3.toNat ≥ a.size)) = true
    · simp [hbad] at h
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hlt32 : a.size < UInt32.size := by
        have : looseUnknown.toNat < UInt32.size := looseUnknown.toNat_lt
        omega
      have hid : a.size.toUInt32.toNat = a.size := UInt32.toNat_ofNat_of_lt' hlt32
      have hacyc : NodeAcyclic a.size n := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at hbad
        refine ⟨fun h0 => by omega, fun h1 => by omega, fun h2 => by omega, fun h3 => by omega⟩
      have hext : a.Extends
          { base := a.base, localNodes := a.localNodes.push n,
            localLoose := a.localLoose.push (a.computeLoose n),
            localHash := a.localHash.push (a.computeHash n) } := by
        refine ⟨rfl, by simp [size], fun i hi => nodeAt_push_lt a n _ _ i hi,
                fun i hi => looseAt_push_lt a hwf n _ _ i hi⟩
      have hnodeEq := nodeAt_push_eq a n (a.computeLoose n) (a.computeHash n)
      let a' : Arena := {
        base := a.base, localNodes := a.localNodes.push n,
        localLoose := a.localLoose.push (a.computeLoose n),
        localHash := a.localHash.push (a.computeHash n)
      }
      have hwf' : a'.WF := by
        refine ⟨hwf.baseSizes,
          ⟨by simp [a', hwf.localSizes.1], by simp [a', hwf.localSizes.2]⟩,
          by simp only [a', size, Array.size_push]; unfold size at hcap; omega,
          fun i hi => ?_, fun i hi => ?_⟩
        · simp only [a', size, Array.size_push] at hi
          by_cases hlt : i < a.size
          · rw [nodeAt_push_lt a n _ _ i hlt]
            exact hwf.acyclic i hlt
          · have heq : i = a.size := by unfold size at hlt ⊢; omega
            subst heq; rw [hnodeEq]; exact hacyc
        · simp only [a', size, Array.size_push] at hi
          by_cases hlt : i < a.size
          · rw [looseAt_push_lt a hwf n _ _ i hlt, decode_extends hext i hlt]
            exact hwf.looseValid i hlt
          · have heq : i = a.size := by unfold size at hlt ⊢; omega
            subst heq
            rw [looseAt_push_eq a hwf n _ _, ← computeLoose_extends hext n hacyc]
            exact looseOk_computeLoose a' a.size n hacyc hnodeEq
              (fun hp => by rw [hext.looseEq _ (hacyc.1 hp), decode_extends hext _ (hacyc.1 hp)]; exact hwf.looseValid _ (hacyc.1 hp))
              (fun hp => by rw [hext.looseEq _ (hacyc.2.1 hp), decode_extends hext _ (hacyc.2.1 hp)]; exact hwf.looseValid _ (hacyc.2.1 hp))
              (fun hp => by rw [hext.looseEq _ (hacyc.2.2.1 hp), decode_extends hext _ (hacyc.2.2.1 hp)]; exact hwf.looseValid _ (hacyc.2.2.1 hp))
              (fun hp => by rw [hext.looseEq _ (hacyc.2.2.2 hp), decode_extends hext _ (hacyc.2.2.2 hp)]; exact hwf.looseValid _ (hacyc.2.2.2 hp))
      exact ⟨hwf', hext, hid, by rw [hid]; simp [size], by rw [hid]; exact hnodeEq⟩

-- ---- DAG-aware structural equality with cache ----

/-- Pack two `NodeId`s injectively into a single unboxed `UInt64` cache key. -/
@[inline] def packNodePair (id1 id2 : NodeId) : UInt64 :=
  id1.toUInt64 * (4294967296 : UInt64) + id2.toUInt64

private theorem packNodePair_toNat (id1 id2 : NodeId) :
    (packNodePair id1 id2).toNat = id1.toNat * 4294967296 + id2.toNat := by
  unfold packNodePair
  have h1 : id1.toNat < 4294967296 := id1.toNat_lt
  have h2 : id2.toNat < 4294967296 := id2.toNat_lt
  have h4 : (4294967296 : UInt64).toNat = 4294967296 := rfl
  have hmul : (id1.toUInt64 * (4294967296 : UInt64)).toNat = id1.toNat * 4294967296 := by
    rw [UInt64.toNat_mul, UInt32.toNat_toUInt64, h4]
    exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, hmul, UInt32.toNat_toUInt64]
  exact Nat.mod_eq_of_lt (by omega)

private theorem packNodePair_inj {a1 b1 a2 b2 : NodeId}
    (h : packNodePair a1 b1 = packNodePair a2 b2) : a1 = a2 ∧ b1 = b2 := by
  have hnat : (packNodePair a1 b1).toNat = (packNodePair a2 b2).toNat := congrArg UInt64.toNat h
  rw [packNodePair_toNat, packNodePair_toNat] at hnat
  have hb1 : b1.toNat < 4294967296 := b1.toNat_lt
  have hb2 : b2.toNat < 4294967296 := b2.toNat_lt
  exact ⟨UInt32.toNat_inj.mp (by omega), UInt32.toNat_inj.mp (by omega)⟩

/-- Zero-allocation bounded structural equality for small subtrees (`≤ 16` nodes).
    Returns `(rem, some b)` if decided within `fuel` node visits, or `(0, none)` to
    fall back to DAG-cached `sameNodeAux`. -/
def sameNodeSmall (fuel : Nat) (a : Arena) (id1 id2 : NodeId) : Nat × Option Bool :=
  if id1 == id2 then (fuel, some true)
  else if a.hashAt id1.toNat != a.hashAt id2.toNat then (fuel, some false)
  else
    match fuel with
    | 0 => (0, none)
    | fuel' + 1 =>
      let n1 := a.nodeAt id1.toNat
      let n2 := a.nodeAt id2.toNat
      if n1.tag != n2.tag || n1.aux != n2.aux then (fuel', some false)
      else
        let ar := tagArity n1.tag
        if ar == 0 then (fuel', some true)
        else if _ : n1.c0.toNat < id1.toNat then
          match sameNodeSmall fuel' a n1.c0 n2.c0 with
          | (f0, some false) => (f0, some false)
          | (_, none) => (0, none)
          | (f0, some true) =>
            if ar == 1 then (f0, some true)
            else if _ : n1.c1.toNat < id1.toNat then
              match sameNodeSmall f0 a n1.c1 n2.c1 with
              | (f1, some false) => (f1, some false)
              | (_, none) => (0, none)
              | (f1, some true) =>
                if ar == 2 then (f1, some true)
                else if _ : n1.c2.toNat < id1.toNat then
                  match sameNodeSmall f1 a n1.c2 n2.c2 with
                  | (f2, some false) => (f2, some false)
                  | (_, none) => (0, none)
                  | (f2, some true) =>
                    if ar == 3 then (f2, some true)
                    else if _ : n1.c3.toNat < id1.toNat then
                      sameNodeSmall f2 a n1.c3 n2.c3
                    else (f2, some false)
                else (f1, some false)
            else (f0, some false)
        else (fuel', some false)
termination_by id1.toNat

/-- Cached structural equality over `a` with unboxed `UInt64`-packed keys. Inserts
    `packNodePair id1 id2` into `cache` ONLY after verifying equality, so soundness
    holds by induction on `id1.toNat`. -/
def sameNodeAux (a : Arena) (id1 id2 : NodeId)
    (cache : Std.HashMap UInt64 Unit) :
    Bool × Std.HashMap UInt64 Unit :=
  if id1 == id2 then (true, cache)
  else if a.hashAt id1.toNat != a.hashAt id2.toNat then (false, cache)
  else
    let key := packNodePair id1 id2
    if cache.contains key then (true, cache)
    else
      let n1 := a.nodeAt id1.toNat
      let n2 := a.nodeAt id2.toNat
      if n1.tag != n2.tag || n1.aux != n2.aux then (false, cache)
      else
        let ar := tagArity n1.tag
        if ar == 0 then
          (true, cache.insert key ())
        else
          if _ : n1.c0.toNat < id1.toNat then
            let (ok0, c0) := sameNodeAux a n1.c0 n2.c0 cache
            if !ok0 then (false, c0)
            else if ar == 1 then (true, c0.insert key ())
            else if _ : n1.c1.toNat < id1.toNat then
              let (ok1, c1) := sameNodeAux a n1.c1 n2.c1 c0
              if !ok1 then (false, c1)
              else if ar == 2 then (true, c1.insert key ())
              else if _ : n1.c2.toNat < id1.toNat then
                let (ok2, c2) := sameNodeAux a n1.c2 n2.c2 c1
                if !ok2 then (false, c2)
                else if ar == 3 then (true, c2.insert key ())
                else if _ : n1.c3.toNat < id1.toNat then
                  let (ok3, c3) := sameNodeAux a n1.c3 n2.c3 c2
                  if !ok3 then (false, c3)
                  else (true, c3.insert key ())
                else (false, c2)
              else (false, c1)
            else (false, c0)
          else (false, cache)
termination_by id1.toNat

def EqCacheInv (a : Arena) (cache : Std.HashMap UInt64 Unit) : Prop :=
  ∀ id1 id2 : NodeId, cache.contains (packNodePair id1 id2) = true →
    a.decode id1.toNat = a.decode id2.toNat

private theorem eqCacheInv_insert {a : Arena} {cache : Std.HashMap UInt64 Unit}
    (hinv : EqCacheInv a cache) {id1 id2 : NodeId}
    (heq : a.decode id1.toNat = a.decode id2.toNat) :
    EqCacheInv a (cache.insert (packNodePair id1 id2) ()) := by
  intro x1 x2 hp
  rw [Std.HashMap.contains_insert] at hp
  by_cases hbeq : (packNodePair id1 id2 == packNodePair x1 x2) = true
  · have ⟨h1, h2⟩ := packNodePair_inj (beq_iff_eq.mp hbeq)
    subst h1; subst h2; exact heq
  · simp only [hbeq, Bool.false_or] at hp
    exact hinv x1 x2 hp

set_option maxHeartbeats 800000 in
private theorem decode_eq_of_parts (a : Arena) (hwf : a.WF)
    {id1 id2 : NodeId} (h1 : id1.toNat < a.size) (h2 : id2.toNat < a.size)
    (htag : (a.nodeAt id1.toNat).tag = (a.nodeAt id2.toNat).tag)
    (haux : (a.nodeAt id1.toNat).aux = (a.nodeAt id2.toNat).aux)
    (hc0 : tagArity (a.nodeAt id1.toNat).tag > 0 →
      a.decode (a.nodeAt id1.toNat).c0.toNat = a.decode (a.nodeAt id2.toNat).c0.toNat)
    (hc1 : tagArity (a.nodeAt id1.toNat).tag > 1 →
      a.decode (a.nodeAt id1.toNat).c1.toNat = a.decode (a.nodeAt id2.toNat).c1.toNat)
    (hc2 : tagArity (a.nodeAt id1.toNat).tag > 2 →
      a.decode (a.nodeAt id1.toNat).c2.toNat = a.decode (a.nodeAt id2.toNat).c2.toNat)
    (hc3 : tagArity (a.nodeAt id1.toNat).tag > 3 →
      a.decode (a.nodeAt id1.toNat).c3.toNat = a.decode (a.nodeAt id2.toNat).c3.toNat) :
    a.decode id1.toNat = a.decode id2.toNat := by
  have ha1 := hwf.acyclic id1.toNat h1
  have ha2 := hwf.acyclic id2.toNat h2
  unfold NodeAcyclic at ha1 ha2
  rw [← htag] at ha2
  unfold decode; dsimp only
  rw [← htag, ← haux]
  split
  all_goals try rfl
  all_goals (
    rename_i htn
    first
    | (have h0 := ha1.1 (by simp [tagArity, htn]); have h0' := ha2.1 (by simp [tagArity, htn])
       simp only [h0, h0', ↓reduceDIte, hc0 (by simp [tagArity, htn])]; done)
    | (have h0 := ha1.1 (by simp [tagArity, htn]); have h0' := ha2.1 (by simp [tagArity, htn])
       have h1 := ha1.2.1 (by simp [tagArity, htn]); have h1' := ha2.2.1 (by simp [tagArity, htn])
       simp only [h0, h0', h1, h1', ↓reduceDIte, hc0 (by simp [tagArity, htn]), hc1 (by simp [tagArity, htn])]; done)
    | (have h0 := ha1.1 (by simp [tagArity, htn]); have h0' := ha2.1 (by simp [tagArity, htn])
       have h1 := ha1.2.1 (by simp [tagArity, htn]); have h1' := ha2.2.1 (by simp [tagArity, htn])
       have h2 := ha1.2.2.1 (by simp [tagArity, htn]); have h2' := ha2.2.2.1 (by simp [tagArity, htn])
       simp only [h0, h0', h1, h1', h2, h2', ↓reduceDIte,
         hc0 (by simp [tagArity, htn]), hc1 (by simp [tagArity, htn]), hc2 (by simp [tagArity, htn])]; done)
    | (have h0 := ha1.1 (by simp [tagArity, htn]); have h0' := ha2.1 (by simp [tagArity, htn])
       have h1 := ha1.2.1 (by simp [tagArity, htn]); have h1' := ha2.2.1 (by simp [tagArity, htn])
       have h2 := ha1.2.2.1 (by simp [tagArity, htn]); have h2' := ha2.2.2.1 (by simp [tagArity, htn])
       have h3 := ha1.2.2.2 (by simp [tagArity, htn]); have h3' := ha2.2.2.2 (by simp [tagArity, htn])
       simp only [h0, h0', h1, h1', h2, h2', h3, h3', ↓reduceDIte,
         hc0 (by simp [tagArity, htn]), hc1 (by simp [tagArity, htn]),
         hc2 (by simp [tagArity, htn]), hc3 (by simp [tagArity, htn])]; done))

private theorem sameNodeSmall_sound (a : Arena) (hwf : a.WF) :
    ∀ (id1 id2 : NodeId) (fuel : Nat),
      id1.toNat < a.size → id2.toNat < a.size →
      (sameNodeSmall fuel a id1 id2).2 = some true →
      a.decode id1.toNat = a.decode id2.toNat := by
  intro id1
  induction hnat : id1.toNat using Nat.strongRecOn generalizing id1 with
  | ind k ih =>
    intro id2 fuel h1 h2 hok
    subst hnat
    unfold sameNodeSmall at hok
    by_cases heq : (id1 == id2) = true
    · have : id1 = id2 := beq_iff_eq.mp heq
      subst this; rfl
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hh : (a.hashAt id1.toNat != a.hashAt id2.toNat) = true
      · simp [hh] at hok
      · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hok
        cases fuel with
        | zero => simp at hok
        | succ fuel' =>
          dsimp only at hok
          by_cases hta : ((a.nodeAt id1.toNat).tag != (a.nodeAt id2.toNat).tag ||
                          (a.nodeAt id1.toNat).aux != (a.nodeAt id2.toNat).aux) = true
          · simp [hta] at hok
          · simp only [hta, Bool.false_eq_true, ↓reduceIte] at hok
            simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Classical.not_not] at hta
            rcases hta with ⟨htag, haux⟩
            have ha1 := hwf.acyclic id1.toNat h1
            have ha2 := hwf.acyclic id2.toNat h2
            unfold NodeAcyclic at ha1 ha2
            rw [← htag] at ha2
            by_cases har0 : (tagArity (a.nodeAt id1.toNat).tag == 0) = true
            · have harEq : tagArity (a.nodeAt id1.toNat).tag = 0 := beq_iff_eq.mp har0
              exact decode_eq_of_parts a hwf h1 h2 htag haux
                (by omega) (by omega) (by omega) (by omega)
            · simp only [har0, Bool.false_eq_true, ↓reduceIte] at hok
              have harPos0 : tagArity (a.nodeAt id1.toNat).tag > 0 := by
                have : tagArity (a.nodeAt id1.toNat).tag ≠ 0 := fun hc => by rw [hc] at har0; simp at har0
                omega
              have h0lt : (a.nodeAt id1.toNat).c0.toNat < id1.toNat := ha1.1 harPos0
              have h0lt2 : (a.nodeAt id2.toNat).c0.toNat < id2.toNat := ha2.1 harPos0
              simp only [h0lt, ↓reduceDIte] at hok
              cases hres0 : sameNodeSmall fuel' a (a.nodeAt id1.toNat).c0 (a.nodeAt id2.toNat).c0 with
              | mk f0 b0 =>
                rw [hres0] at hok
                cases b0 with
                | none => cases hok
                | some b0 =>
                  cases b0 with
                  | false => cases hok
                  | true =>
                    dsimp only at hok
                    have hd0 := ih _ h0lt _ rfl (a.nodeAt id2.toNat).c0 fuel'
                      (Nat.lt_trans h0lt h1) (Nat.lt_trans h0lt2 h2) (by rw [hres0])
                    by_cases har1 : (tagArity (a.nodeAt id1.toNat).tag == 1) = true
                    · have harEq : tagArity (a.nodeAt id1.toNat).tag = 1 := beq_iff_eq.mp har1
                      exact decode_eq_of_parts a hwf h1 h2 htag haux
                        (fun _ => hd0) (by omega) (by omega) (by omega)
                    · simp only [har1, Bool.false_eq_true, ↓reduceIte] at hok
                      have harPos1 : tagArity (a.nodeAt id1.toNat).tag > 1 := by
                        have : tagArity (a.nodeAt id1.toNat).tag ≠ 1 := fun hc => by rw [hc] at har1; simp at har1
                        omega
                      have h1lt : (a.nodeAt id1.toNat).c1.toNat < id1.toNat := ha1.2.1 harPos1
                      have h1lt2 : (a.nodeAt id2.toNat).c1.toNat < id2.toNat := ha2.2.1 harPos1
                      simp only [h1lt, ↓reduceDIte] at hok
                      cases hres1 : sameNodeSmall f0 a (a.nodeAt id1.toNat).c1 (a.nodeAt id2.toNat).c1 with
                      | mk f1 b1 =>
                        rw [hres1] at hok
                        cases b1 with
                        | none => cases hok
                        | some b1 =>
                          cases b1 with
                          | false => cases hok
                          | true =>
                            dsimp only at hok
                            have hd1 := ih _ h1lt _ rfl (a.nodeAt id2.toNat).c1 f0
                              (Nat.lt_trans h1lt h1) (Nat.lt_trans h1lt2 h2) (by rw [hres1])
                            by_cases har2 : (tagArity (a.nodeAt id1.toNat).tag == 2) = true
                            · have harEq : tagArity (a.nodeAt id1.toNat).tag = 2 := beq_iff_eq.mp har2
                              exact decode_eq_of_parts a hwf h1 h2 htag haux
                                (fun _ => hd0) (fun _ => hd1) (by omega) (by omega)
                            · simp only [har2, Bool.false_eq_true, ↓reduceIte] at hok
                              have harPos2 : tagArity (a.nodeAt id1.toNat).tag > 2 := by
                                have : tagArity (a.nodeAt id1.toNat).tag ≠ 2 := fun hc => by rw [hc] at har2; simp at har2
                                omega
                              have h2lt : (a.nodeAt id1.toNat).c2.toNat < id1.toNat := ha1.2.2.1 harPos2
                              have h2lt2 : (a.nodeAt id2.toNat).c2.toNat < id2.toNat := ha2.2.2.1 harPos2
                              simp only [h2lt, ↓reduceDIte] at hok
                              cases hres2 : sameNodeSmall f1 a (a.nodeAt id1.toNat).c2 (a.nodeAt id2.toNat).c2 with
                              | mk f2 b2 =>
                                rw [hres2] at hok
                                cases b2 with
                                | none => cases hok
                                | some b2 =>
                                  cases b2 with
                                  | false => cases hok
                                  | true =>
                                    dsimp only at hok
                                    have hd2 := ih _ h2lt _ rfl (a.nodeAt id2.toNat).c2 f1
                                      (Nat.lt_trans h2lt h1) (Nat.lt_trans h2lt2 h2) (by rw [hres2])
                                    by_cases har3 : (tagArity (a.nodeAt id1.toNat).tag == 3) = true
                                    · have harEq : tagArity (a.nodeAt id1.toNat).tag = 3 := beq_iff_eq.mp har3
                                      exact decode_eq_of_parts a hwf h1 h2 htag haux
                                        (fun _ => hd0) (fun _ => hd1) (fun _ => hd2) (by omega)
                                    · simp only [har3, Bool.false_eq_true, ↓reduceIte] at hok
                                      have harPos3 : tagArity (a.nodeAt id1.toNat).tag > 3 := by
                                        have : tagArity (a.nodeAt id1.toNat).tag ≠ 3 := fun hc => by rw [hc] at har3; simp at har3
                                        omega
                                      have h3lt : (a.nodeAt id1.toNat).c3.toNat < id1.toNat := ha1.2.2.2 harPos3
                                      have h3lt2 : (a.nodeAt id2.toNat).c3.toNat < id2.toNat := ha2.2.2.2 harPos3
                                      simp only [h3lt, ↓reduceDIte] at hok
                                      have hd3 := ih _ h3lt _ rfl (a.nodeAt id2.toNat).c3 f2
                                        (Nat.lt_trans h3lt h1) (Nat.lt_trans h3lt2 h2) hok
                                      exact decode_eq_of_parts a hwf h1 h2 htag haux
                                        (fun _ => hd0) (fun _ => hd1) (fun _ => hd2) (fun _ => hd3)

theorem sameNodeAux_sound (a : Arena) (hwf : a.WF) :
    ∀ (id1 id2 : NodeId) (cache : Std.HashMap UInt64 Unit),
      id1.toNat < a.size → id2.toNat < a.size → EqCacheInv a cache →
      let (ok, cache') := sameNodeAux a id1 id2 cache
      EqCacheInv a cache' ∧ (ok = true → a.decode id1.toNat = a.decode id2.toNat) := by
  intro id1
  induction hnat : id1.toNat using Nat.strongRecOn generalizing id1 with
  | ind k ih =>
    intro id2 cache h1 h2 hinv
    subst hnat
    unfold sameNodeAux
    by_cases heq : (id1 == id2) = true
    · simp only [heq, ↓reduceIte]
      have : id1 = id2 := beq_iff_eq.mp heq
      subst this; exact ⟨hinv, fun _ => rfl⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      by_cases hh : (a.hashAt id1.toNat != a.hashAt id2.toNat) = true
      · simp [hh, hinv]
      · simp only [hh, Bool.false_eq_true, ↓reduceIte]
        by_cases hc : cache.contains (packNodePair id1 id2) = true
        · simp only [hc, ↓reduceIte]
          exact ⟨hinv, fun _ => hinv id1 id2 hc⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          by_cases hta : ((a.nodeAt id1.toNat).tag != (a.nodeAt id2.toNat).tag ||
                          (a.nodeAt id1.toNat).aux != (a.nodeAt id2.toNat).aux) = true
          · simp [hta, hinv]
          · simp only [hta, Bool.false_eq_true, ↓reduceIte]
            simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Classical.not_not] at hta
            rcases hta with ⟨htag, haux⟩
            have ha1 := hwf.acyclic id1.toNat h1
            have ha2 := hwf.acyclic id2.toNat h2
            unfold NodeAcyclic at ha1 ha2
            rw [← htag] at ha2
            by_cases har0 : (tagArity (a.nodeAt id1.toNat).tag == 0) = true
            · simp only [har0, ↓reduceIte]
              have harEq : tagArity (a.nodeAt id1.toNat).tag = 0 := beq_iff_eq.mp har0
              have hdec := decode_eq_of_parts a hwf h1 h2 htag haux
                (by omega) (by omega) (by omega) (by omega)
              exact ⟨eqCacheInv_insert hinv hdec, fun _ => hdec⟩
            · simp only [har0, Bool.false_eq_true, ↓reduceIte]
              have harPos0 : tagArity (a.nodeAt id1.toNat).tag > 0 := by
                have : tagArity (a.nodeAt id1.toNat).tag ≠ 0 := by
                  intro h; rw [h] at har0; simp at har0
                omega
              have h0lt : (a.nodeAt id1.toNat).c0.toNat < id1.toNat := ha1.1 harPos0
              have h0lt2 : (a.nodeAt id2.toNat).c0.toNat < id2.toNat := ha2.1 harPos0
              simp only [h0lt, ↓reduceDIte]
              have r0 := ih _ h0lt _ rfl (a.nodeAt id2.toNat).c0 cache
                (Nat.lt_trans h0lt h1) (Nat.lt_trans h0lt2 h2) hinv
              rcases hres0 : sameNodeAux a (a.nodeAt id1.toNat).c0 (a.nodeAt id2.toNat).c0 cache with ⟨ok0, c0⟩
              rw [hres0] at r0; dsimp only at r0 ⊢
              cases ok0 with
              | false => simp [r0.1]
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hd0 := r0.2 rfl
                by_cases har1 : (tagArity (a.nodeAt id1.toNat).tag == 1) = true
                · simp only [har1, ↓reduceIte]
                  have harEq : tagArity (a.nodeAt id1.toNat).tag = 1 := beq_iff_eq.mp har1
                  have hdec := decode_eq_of_parts a hwf h1 h2 htag haux
                    (fun _ => hd0) (by omega) (by omega) (by omega)
                  exact ⟨eqCacheInv_insert r0.1 hdec, fun _ => hdec⟩
                · simp only [har1, Bool.false_eq_true, ↓reduceIte]
                  have harPos1 : tagArity (a.nodeAt id1.toNat).tag > 1 := by
                    have : tagArity (a.nodeAt id1.toNat).tag ≠ 1 := by
                      intro h; rw [h] at har1; simp at har1
                    omega
                  have h1lt : (a.nodeAt id1.toNat).c1.toNat < id1.toNat := ha1.2.1 harPos1
                  have h1lt2 : (a.nodeAt id2.toNat).c1.toNat < id2.toNat := ha2.2.1 harPos1
                  simp only [h1lt, ↓reduceDIte]
                  have r1 := ih _ h1lt _ rfl (a.nodeAt id2.toNat).c1 c0
                    (Nat.lt_trans h1lt h1) (Nat.lt_trans h1lt2 h2) r0.1
                  rcases hres1 : sameNodeAux a (a.nodeAt id1.toNat).c1 (a.nodeAt id2.toNat).c1 c0 with ⟨ok1, c1⟩
                  rw [hres1] at r1; dsimp only at r1 ⊢
                  cases ok1 with
                  | false => simp [r1.1]
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    have hd1 := r1.2 rfl
                    by_cases har2 : (tagArity (a.nodeAt id1.toNat).tag == 2) = true
                    · simp only [har2, ↓reduceIte]
                      have harEq : tagArity (a.nodeAt id1.toNat).tag = 2 := beq_iff_eq.mp har2
                      have hdec := decode_eq_of_parts a hwf h1 h2 htag haux
                        (fun _ => hd0) (fun _ => hd1) (by omega) (by omega)
                      exact ⟨eqCacheInv_insert r1.1 hdec, fun _ => hdec⟩
                    · simp only [har2, Bool.false_eq_true, ↓reduceIte]
                      have harPos2 : tagArity (a.nodeAt id1.toNat).tag > 2 := by
                        have : tagArity (a.nodeAt id1.toNat).tag ≠ 2 := by
                          intro h; rw [h] at har2; simp at har2
                        omega
                      have h2lt : (a.nodeAt id1.toNat).c2.toNat < id1.toNat := ha1.2.2.1 harPos2
                      have h2lt2 : (a.nodeAt id2.toNat).c2.toNat < id2.toNat := ha2.2.2.1 harPos2
                      simp only [h2lt, ↓reduceDIte]
                      have r2 := ih _ h2lt _ rfl (a.nodeAt id2.toNat).c2 c1
                        (Nat.lt_trans h2lt h1) (Nat.lt_trans h2lt2 h2) r1.1
                      rcases hres2 : sameNodeAux a (a.nodeAt id1.toNat).c2 (a.nodeAt id2.toNat).c2 c1 with ⟨ok2, c2⟩
                      rw [hres2] at r2; dsimp only at r2 ⊢
                      cases ok2 with
                      | false => simp [r2.1]
                      | true =>
                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        have hd2 := r2.2 rfl
                        by_cases har3 : (tagArity (a.nodeAt id1.toNat).tag == 3) = true
                        · simp only [har3, ↓reduceIte]
                          have harEq : tagArity (a.nodeAt id1.toNat).tag = 3 := beq_iff_eq.mp har3
                          have hdec := decode_eq_of_parts a hwf h1 h2 htag haux
                            (fun _ => hd0) (fun _ => hd1) (fun _ => hd2) (by omega)
                          exact ⟨eqCacheInv_insert r2.1 hdec, fun _ => hdec⟩
                        · simp only [har3, Bool.false_eq_true, ↓reduceIte]
                          have harPos3 : tagArity (a.nodeAt id1.toNat).tag > 3 := by
                            have : tagArity (a.nodeAt id1.toNat).tag ≠ 3 := by
                              intro h; rw [h] at har3; simp at har3
                            omega
                          have h3lt : (a.nodeAt id1.toNat).c3.toNat < id1.toNat := ha1.2.2.2 harPos3
                          have h3lt2 : (a.nodeAt id2.toNat).c3.toNat < id2.toNat := ha2.2.2.2 harPos3
                          simp only [h3lt, ↓reduceDIte]
                          have r3 := ih _ h3lt _ rfl (a.nodeAt id2.toNat).c3 c2
                            (Nat.lt_trans h3lt h1) (Nat.lt_trans h3lt2 h2) r2.1
                          rcases hres3 : sameNodeAux a (a.nodeAt id1.toNat).c3 (a.nodeAt id2.toNat).c3 c2 with ⟨ok3, c3⟩
                          rw [hres3] at r3; dsimp only at r3 ⊢
                          cases ok3 with
                          | false => simp [r3.1]
                          | true =>
                            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                            have hd3 := r3.2 rfl
                            have hdec := decode_eq_of_parts a hwf h1 h2 htag haux
                              (fun _ => hd0) (fun _ => hd1) (fun _ => hd2) (fun _ => hd3)
                            exact ⟨eqCacheInv_insert r3.1 hdec, fun _ => hdec⟩

/-- Fast cached DAG structural equality (zero-alloc for small subtrees ≤ 16 nodes). -/
@[inline] def sameNode (a : Arena) (id1 id2 : NodeId) : Bool :=
  if id1 == id2 then true
  else if a.hashAt id1.toNat != a.hashAt id2.toNat then false
  else
    match (sameNodeSmall 16 a id1 id2).2 with
    | some b => b
    | none => (sameNodeAux a id1 id2 {}).1

theorem sameNode_sound (a : Arena) (hwf : a.WF) {id1 id2 : NodeId}
    (h1 : id1.toNat < a.size) (h2 : id2.toNat < a.size)
    (h : sameNode a id1 id2 = true) :
    a.decode id1.toNat = a.decode id2.toNat := by
  unfold sameNode at h
  by_cases heq : (id1 == id2) = true
  · have : id1 = id2 := beq_iff_eq.mp heq
    subst this; rfl
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hh : (a.hashAt id1.toNat != a.hashAt id2.toNat) = true
    · simp [hh] at h
    · simp only [hh, Bool.false_eq_true, ↓reduceIte] at h
      cases hsm : (sameNodeSmall 16 a id1 id2).2 with
      | some b =>
        rw [hsm] at h
        cases b with
        | false => cases h
        | true => exact sameNodeSmall_sound a hwf id1 id2 16 h1 h2 hsm
      | none =>
        rw [hsm] at h
        have hs := sameNodeAux_sound a hwf id1 id2 {} h1 h2 (by intro x1 x2 hp; simp at hp)
        exact hs.2 h

-- ---- DAG-aware `collectConstsFast` and `exprLevelsWithinFast` ----

/-- Visit reachable DAG nodes from `id`, collecting every `.const` into `acc`
    with an O(DAG) visited set (`Std.HashSet` / `HashMap` over `UInt32` for
    O(reachable) work instead of allocating an O(2.5M) bitmap per decl!). -/
def collectConstsAux (a : Arena) (id : NodeId)
    (vis : Std.HashMap UInt32 Unit) (acc : Array UInt32) :
    Std.HashMap UInt32 Unit × Array UInt32 :=
  if vis.contains id then (vis, acc)
  else
    let n := a.nodeAt id.toNat
    if n.tag == tagConst then
      (vis.insert id (), acc.push n.aux.toUInt32)
    else
      let ar := tagArity n.tag
      let (vis1, acc1) :=
        if _h0 : ar > 0 ∧ n.c0.toNat < id.toNat then collectConstsAux a n.c0 vis acc
        else (vis, acc)
      let (vis2, acc2) :=
        if _h1 : ar > 1 ∧ n.c1.toNat < id.toNat then collectConstsAux a n.c1 vis1 acc1
        else (vis1, acc1)
      let (vis3, acc3) :=
        if _h2 : ar > 2 ∧ n.c2.toNat < id.toNat then collectConstsAux a n.c2 vis2 acc2
        else (vis2, acc2)
      let (vis4, acc4) :=
        if _h3 : ar > 3 ∧ n.c3.toNat < id.toNat then collectConstsAux a n.c3 vis3 acc3
        else (vis3, acc3)
      (vis4.insert id (), acc4)
termination_by id.toNat
decreasing_by
  · exact _h0.2
  · exact _h1.2
  · exact _h2.2
  · exact _h3.2

def declRefsFast (a : Arena) (d : FastDecl) : Array UInt32 :=
  let (vis1, acc1) := collectConstsAux a d.ty {} #[]
  match d.body with
  | none => acc1
  | some b => (collectConstsAux a b vis1 acc1).2

/-- DAG-aware `exprLevelsWithin` with O(reachable) visited map. -/
def exprLevelsWithinAux (a : Arena) (ml : Level) (id : NodeId)
    (vis : Std.HashMap UInt32 Unit) : Bool × Std.HashMap UInt32 Unit :=
  if vis.contains id then (true, vis)
  else
    let n := a.nodeAt id.toNat
    let headOk : Bool :=
      if n.tag == tagSort || n.tag == tagWf || n.tag == tagSupf then
        decide (n.aux < ml)
      else if n.tag == tagUnit || n.tag == tagTriv || n.tag == tagEmpty || n.tag == tagSEmpty then
        decide (n.aux ≤ ml)
      else
        true
    if !headOk then (false, vis)
    else
      let ar := tagArity n.tag
      let (ok0, v0) :=
        if _h0 : ar > 0 ∧ n.c0.toNat < id.toNat then exprLevelsWithinAux a ml n.c0 vis
        else (ar == 0, vis)
      if !ok0 then (false, v0)
      else
        let (ok1, v1) :=
          if _h1 : ar > 1 ∧ n.c1.toNat < id.toNat then exprLevelsWithinAux a ml n.c1 v0
          else (ar ≤ 1, v0)
        if !ok1 then (false, v1)
        else
          let (ok2, v2) :=
            if _h2 : ar > 2 ∧ n.c2.toNat < id.toNat then exprLevelsWithinAux a ml n.c2 v1
            else (ar ≤ 2, v1)
          if !ok2 then (false, v2)
          else
            let (ok3, v3) :=
              if _h3 : ar > 3 ∧ n.c3.toNat < id.toNat then exprLevelsWithinAux a ml n.c3 v2
              else (ar ≤ 3, v2)
            if !ok3 then (false, v3)
            else (true, v3.insert id ())
termination_by id.toNat
decreasing_by
  · exact _h0.2
  · exact _h1.2
  · exact _h2.2
  · exact _h3.2

def exprLevelsWithinFast (a : Arena) (ml : Level) (id : NodeId) : Bool :=
  (exprLevelsWithinAux a ml id {}).1

def declLevelsWithinFast (a : Arena) (ml : Level) (d : FastDecl) : Bool :=
  let (ok1, vis1) := exprLevelsWithinAux a ml d.ty {}
  if !ok1 then false
  else match d.body with
  | none => true
  | some b => (exprLevelsWithinAux a ml b vis1).1

def declAllowedByMaxLevelFast (a : Arena) (cfg : CheckConfig) (d : FastDecl) : Bool :=
  match cfg.maxLevel with
  | none => true
  | some ml => declLevelsWithinFast a ml d

/-- Soundness of `exprLevelsWithinAux`: every visited node satisfies `exprLevelsWithin ml`. -/
def LvVisInv (a : Arena) (ml : Level) (vis : Std.HashMap UInt32 Unit) : Prop :=
  ∀ id, vis.contains id = true → exprLevelsWithin ml (a.decode id.toNat) = true

theorem exprLevelsWithinAux_sound (a : Arena) (hwf : a.WF) (ml : Level) :
    ∀ (id : NodeId) (vis : Std.HashMap UInt32 Unit),
      id.toNat < a.size → LvVisInv a ml vis →
      let (ok, vis') := exprLevelsWithinAux a ml id vis
      LvVisInv a ml vis' ∧ (ok = true → exprLevelsWithin ml (a.decode id.toNat) = true) := by
  intro id
  induction hnat : id.toNat using Nat.strongRecOn generalizing id with
  | ind k ih =>
    intro vis hid hinv
    subst hnat
    unfold exprLevelsWithinAux
    by_cases hv : vis.contains id = true
    · simp only [hv, ↓reduceIte]
      exact ⟨hinv, fun _ => hinv id hv⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      generalize hHead :
        (if (a.nodeAt id.toNat).tag == tagSort || (a.nodeAt id.toNat).tag == tagWf ||
            (a.nodeAt id.toNat).tag == tagSupf then
          decide ((a.nodeAt id.toNat).aux < ml)
        else if (a.nodeAt id.toNat).tag == tagUnit || (a.nodeAt id.toNat).tag == tagTriv ||
            (a.nodeAt id.toNat).tag == tagEmpty || (a.nodeAt id.toNat).tag == tagSEmpty then
          decide ((a.nodeAt id.toNat).aux ≤ ml)
        else true) = headOk
      cases headOk with
      | false => simp [hinv]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have ha := hwf.acyclic id.toNat hid
        have step : ∀ (c : NodeId) (v : Std.HashMap UInt32 Unit) (p : Prop) [Decidable p],
            LvVisInv a ml v → (p → c.toNat < id.toNat) →
            let r := if h : p ∧ c.toNat < id.toNat then exprLevelsWithinAux a ml c v
                     else (decide (¬ p), v)
            LvVisInv a ml r.2 ∧ (r.1 = true → p → exprLevelsWithin ml (a.decode c.toNat) = true) := by
          intro c v p _ hv' hlt
          by_cases hp : p
          · have hclt : c.toNat < id.toNat := hlt hp
            simp only [hp, hclt, and_self, ↓reduceDIte]
            have hr := ih _ hclt c rfl v (Nat.lt_trans hclt hid) hv'
            exact ⟨hr.1, fun hok _ => hr.2 hok⟩
          · simp only [hp, false_and, ↓reduceDIte]
            exact ⟨hv', fun _ h => False.elim h⟩
        -- Run all 4 children cleanly
        have r0 := step (a.nodeAt id.toNat).c0 vis (tagArity (a.nodeAt id.toNat).tag > 0) hinv ha.1
        rcases h0 : (if h : tagArity (a.nodeAt id.toNat).tag > 0 ∧ (a.nodeAt id.toNat).c0.toNat < id.toNat
                     then exprLevelsWithinAux a ml (a.nodeAt id.toNat).c0 vis
                     else (tagArity (a.nodeAt id.toNat).tag == 0, vis)) with ⟨ok0, v0⟩
        have h0eq : (if h : tagArity (a.nodeAt id.toNat).tag > 0 ∧ (a.nodeAt id.toNat).c0.toNat < id.toNat
                     then exprLevelsWithinAux a ml (a.nodeAt id.toNat).c0 vis
                     else (decide (¬ tagArity (a.nodeAt id.toNat).tag > 0), vis)) = (ok0, v0) := by
          rw [← h0]
          by_cases h : tagArity (a.nodeAt id.toNat).tag > 0 ∧ (a.nodeAt id.toNat).c0.toNat < id.toNat
          · simp [h]
          · simp only [h, ↓reduceDIte, Prod.mk.injEq, and_true]
            cases tagArity (a.nodeAt id.toNat).tag <;> simp
        rw [h0eq] at r0; dsimp only at r0 ⊢
        cases ok0 with
        | false => simp [r0.1]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have r1 := step (a.nodeAt id.toNat).c1 v0 (tagArity (a.nodeAt id.toNat).tag > 1) r0.1 ha.2.1
          rcases h1 : (if h : tagArity (a.nodeAt id.toNat).tag > 1 ∧ (a.nodeAt id.toNat).c1.toNat < id.toNat
                       then exprLevelsWithinAux a ml (a.nodeAt id.toNat).c1 v0
                       else (decide (tagArity (a.nodeAt id.toNat).tag ≤ 1), v0)) with ⟨ok1, v1⟩
          have h1eq : (if h : tagArity (a.nodeAt id.toNat).tag > 1 ∧ (a.nodeAt id.toNat).c1.toNat < id.toNat
                       then exprLevelsWithinAux a ml (a.nodeAt id.toNat).c1 v0
                       else (decide (¬ tagArity (a.nodeAt id.toNat).tag > 1), v0)) = (ok1, v1) := by
            rw [← h1]
            by_cases h : tagArity (a.nodeAt id.toNat).tag > 1 ∧ (a.nodeAt id.toNat).c1.toNat < id.toNat
            · simp [h]
            · simp only [h, ↓reduceDIte, Prod.mk.injEq, and_true]; apply decide_eq_decide.mpr; omega
          rw [h1eq] at r1; dsimp only at r1 ⊢
          cases ok1 with
          | false => simp [r1.1]
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have r2 := step (a.nodeAt id.toNat).c2 v1 (tagArity (a.nodeAt id.toNat).tag > 2) r1.1 ha.2.2.1
            rcases h2 : (if h : tagArity (a.nodeAt id.toNat).tag > 2 ∧ (a.nodeAt id.toNat).c2.toNat < id.toNat
                         then exprLevelsWithinAux a ml (a.nodeAt id.toNat).c2 v1
                         else (decide (tagArity (a.nodeAt id.toNat).tag ≤ 2), v1)) with ⟨ok2, v2⟩
            have h2eq : (if h : tagArity (a.nodeAt id.toNat).tag > 2 ∧ (a.nodeAt id.toNat).c2.toNat < id.toNat
                         then exprLevelsWithinAux a ml (a.nodeAt id.toNat).c2 v1
                         else (decide (¬ tagArity (a.nodeAt id.toNat).tag > 2), v1)) = (ok2, v2) := by
              rw [← h2]
              by_cases h : tagArity (a.nodeAt id.toNat).tag > 2 ∧ (a.nodeAt id.toNat).c2.toNat < id.toNat
              · simp [h]
              · simp only [h, ↓reduceDIte, Prod.mk.injEq, and_true]; apply decide_eq_decide.mpr; omega
            rw [h2eq] at r2; dsimp only at r2 ⊢
            cases ok2 with
            | false => simp [r2.1]
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have r3 := step (a.nodeAt id.toNat).c3 v2 (tagArity (a.nodeAt id.toNat).tag > 3) r2.1 ha.2.2.2
              rcases h3 : (if h : tagArity (a.nodeAt id.toNat).tag > 3 ∧ (a.nodeAt id.toNat).c3.toNat < id.toNat
                           then exprLevelsWithinAux a ml (a.nodeAt id.toNat).c3 v2
                           else (decide (tagArity (a.nodeAt id.toNat).tag ≤ 3), v2)) with ⟨ok3, v3⟩
              have h3eq : (if h : tagArity (a.nodeAt id.toNat).tag > 3 ∧ (a.nodeAt id.toNat).c3.toNat < id.toNat
                           then exprLevelsWithinAux a ml (a.nodeAt id.toNat).c3 v2
                           else (decide (¬ tagArity (a.nodeAt id.toNat).tag > 3), v2)) = (ok3, v3) := by
                rw [← h3]
                by_cases h : tagArity (a.nodeAt id.toNat).tag > 3 ∧ (a.nodeAt id.toNat).c3.toNat < id.toNat
                · simp [h]
                · simp only [h, ↓reduceDIte, Prod.mk.injEq, and_true]; apply decide_eq_decide.mpr; omega
              rw [h3eq] at r3; dsimp only at r3 ⊢
              cases ok3 with
              | false => simp [r3.1]
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hlv : exprLevelsWithin ml (a.decode id.toNat) = true := by
                  have hAuxLt : (a.nodeAt id.toNat).tag = tagSort ∨ (a.nodeAt id.toNat).tag = tagWf ∨ (a.nodeAt id.toNat).tag = tagSupf →
                      decide ((a.nodeAt id.toNat).aux < ml) = true := by
                    intro hor
                    rcases hor with h | h | h <;> simp [h] at hHead <;> exact decide_eq_true hHead
                  have hAuxLe : (a.nodeAt id.toNat).tag = tagUnit ∨ (a.nodeAt id.toNat).tag = tagTriv ∨
                      (a.nodeAt id.toNat).tag = tagEmpty ∨ (a.nodeAt id.toNat).tag = tagSEmpty →
                      decide ((a.nodeAt id.toNat).aux ≤ ml) = true := by
                    intro hor
                    rcases hor with h | h | h | h <;> simp [h, tagSort, tagWf, tagSupf, tagUnit, tagTriv, tagEmpty, tagSEmpty] at hHead <;> exact decide_eq_true hHead
                  have hStep : ∀ (d0 d1 d2 d3 : Expr),
                      (tagArity (a.nodeAt id.toNat).tag > 0 → exprLevelsWithin ml d0 = true) →
                      (tagArity (a.nodeAt id.toNat).tag > 1 → exprLevelsWithin ml d1 = true) →
                      (tagArity (a.nodeAt id.toNat).tag > 2 → exprLevelsWithin ml d2 = true) →
                      (tagArity (a.nodeAt id.toNat).tag > 3 → exprLevelsWithin ml d3 = true) →
                      exprLevelsWithin ml (match (a.nodeAt id.toNat).tag.toNat with
                        | 0 => .var (a.nodeAt id.toNat).aux.toNat
                        | 1 => .const (a.nodeAt id.toNat).aux.toUInt32
                        | 2 => .sort (a.nodeAt id.toNat).aux
                        | 3 => .pi d0 d1
                        | 4 => .lam d0 d1
                        | 5 => .app d0 d1
                        | 6 => .sigma d0 d1
                        | 7 => .pair d0 d1 d2 d3
                        | 8 => .fst d0
                        | 9 => .snd d0
                        | 10 => .unit (a.nodeAt id.toNat).aux
                        | 11 => .triv (a.nodeAt id.toNat).aux
                        | 12 => .empty (a.nodeAt id.toNat).aux
                        | 13 => .elimEmpty d0 d1
                        | 14 => .sum d0 d1
                        | 15 => .inl d0 d1 d2
                        | 16 => .inr d0 d1 d2
                        | 17 => .case d0 d1 d2 d3
                        | 18 => .nat
                        | 19 => .zero
                        | 20 => .natLit (a.nodeAt id.toNat).aux
                        | 21 => .succ d0
                        | 22 => .elimNat d0 d1 d2 d3
                        | 23 => .id d0 d1 d2
                        | 24 => .refl d0 d1
                        | 25 => .j d0 d1 d2
                        | 26 => .sEq d0 d1 d2
                        | 27 => .sRefl d0 d1
                        | 28 => .sEmpty (a.nodeAt id.toNat).aux
                        | 29 => .elimSEmpty d0 d1
                        | 30 => .squash d0
                        | 31 => .mkSquash d0 d1
                        | 32 => .elimSquash d0 d1 d2
                        | 33 => .unsquashEmpty d0
                        | 34 => .w d0 d1
                        | 35 => .sup d0 d1 d2 d3
                        | 36 => .elimW d0 d1 d2
                        | 37 => .wf (a.nodeAt id.toNat).aux d0 d1
                        | 38 => .supf (a.nodeAt id.toNat).aux d0 d1 d2 d3
                        | 39 => .elimWf d0 d1 d2
                        | _ => .nat) = true := by
                    intro d0 d1 d2 d3 m0 m1 m2 m3
                    split
                    all_goals try (simp [exprLevelsWithin]; done)
                    all_goals (
                      rename_i htn
                      dsimp only [exprLevelsWithin]
                      first
                      | exact hAuxLt (Or.inl (UInt8.toNat_inj.mp htn))
                      | exact hAuxLe (Or.inl (UInt8.toNat_inj.mp htn))
                      | exact hAuxLe (Or.inr (Or.inl (UInt8.toNat_inj.mp htn)))
                      | exact hAuxLe (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp htn))))
                      | exact hAuxLe (Or.inr (Or.inr (Or.inr (UInt8.toNat_inj.mp htn))))
                      | exact m0 (by simp [tagArity, htn])
                      | (rw [Bool.and_eq_true]; exact ⟨m0 (by simp [tagArity, htn]), m1 (by simp [tagArity, htn])⟩)
                      | (simp only [Bool.and_eq_true]
                         first
                         | exact ⟨⟨hAuxLt (Or.inr (Or.inl (UInt8.toNat_inj.mp htn))), m0 (by simp [tagArity, htn])⟩, m1 (by simp [tagArity, htn])⟩
                         | exact ⟨⟨m0 (by simp [tagArity, htn]), m1 (by simp [tagArity, htn])⟩, m2 (by simp [tagArity, htn])⟩
                         | exact ⟨⟨⟨m0 (by simp [tagArity, htn]), m1 (by simp [tagArity, htn])⟩, m2 (by simp [tagArity, htn])⟩, m3 (by simp [tagArity, htn])⟩
                         | exact ⟨⟨⟨⟨hAuxLt (Or.inr (Or.inr (UInt8.toNat_inj.mp htn))), m0 (by simp [tagArity, htn])⟩, m1 (by simp [tagArity, htn])⟩, m2 (by simp [tagArity, htn])⟩, m3 (by simp [tagArity, htn])⟩))
                  unfold decode; dsimp only
                  unfold NodeAcyclic at ha
                  exact hStep _ _ _ _
                    (fun hp => by simp only [ha.1 hp, ↓reduceDIte]; exact r0.2 rfl hp)
                    (fun hp => by simp only [ha.2.1 hp, ↓reduceDIte]; exact r1.2 rfl hp)
                    (fun hp => by simp only [ha.2.2.1 hp, ↓reduceDIte]; exact r2.2 rfl hp)
                    (fun hp => by simp only [ha.2.2.2 hp, ↓reduceDIte]; exact r3.2 rfl hp)
                refine ⟨fun j hj => ?_, fun _ => hlv⟩
                rw [Std.HashMap.contains_insert] at hj
                by_cases heqj : (id == j) = true
                · have : id = j := beq_iff_eq.mp heqj; subst this; exact hlv
                · simp only [heqj, Bool.false_or] at hj; exact r3.1 j hj

theorem declLevelsWithinFast_sound (a : Arena) (hwf : a.WF) (ml : Level) (d : FastDecl)
    (hty : d.ty.toNat < a.size) (hb : ∀ b, d.body = some b → b.toNat < a.size)
    (h : declLevelsWithinFast a ml d = true) :
    declLevelsWithin ml (a.decodeDecl d) = true := by
  unfold declLevelsWithinFast at h
  have r1 := exprLevelsWithinAux_sound a hwf ml d.ty {} hty (by intro id hid; simp at hid)
  rcases h1 : exprLevelsWithinAux a ml d.ty {} with ⟨ok1, vis1⟩
  rw [h1] at r1 h; dsimp only at r1 h
  cases ok1 with
  | false => simp at h
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    unfold declLevelsWithin decodeDecl
    simp only [r1.2 rfl, Bool.true_and]
    cases hdb : d.body with
    | none => rfl
    | some b =>
      rw [hdb] at h
      have r2 := exprLevelsWithinAux_sound a hwf ml b vis1 (hb b hdb) r1.1
      exact r2.2 h

/-- Every constant occurring in `a.decode id.toNat` is collected by `collectConstsAux`. -/
def RefsVisInv (a : Arena) (vis : Std.HashMap UInt32 Unit) (acc : Array UInt32) : Prop :=
  ∀ id, vis.contains id = true →
    ∀ c, c ∈ collectConsts (a.decode id.toNat) → c ∈ acc

private theorem collectConsts_mono (e : Expr) (a1 a2 : Array UInt32)
    (h : ∀ x, x ∈ a1 → x ∈ a2) :
    ∀ x, x ∈ collectConsts e a1 → x ∈ collectConsts e a2 := by
  induction e generalizing a1 a2 with
  | const id =>
    intro x hx; simp only [collectConsts, Array.mem_push] at hx ⊢
    rcases hx with hx | rfl
    · exact Or.inl (h x hx)
    · exact Or.inr rfl
  | var _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
    exact h
  | fst a iha | snd a iha | succ a iha | squash a iha | unsquashEmpty a iha =>
    exact iha a1 a2 h
  | pi a b iha ihb | lam a b iha ihb | app a b iha ihb | sigma a b iha ihb
  | elimEmpty a b iha ihb | sum a b iha ihb | refl a b iha ihb | sRefl a b iha ihb
  | elimSEmpty a b iha ihb | mkSquash a b iha ihb | w a b iha ihb | wf _ a b iha ihb =>
    exact ihb _ _ (iha a1 a2 h)
  | inl a b c iha ihb ihc | inr a b c iha ihb ihc | id a b c iha ihb ihc
  | j a b c iha ihb ihc | sEq a b c iha ihb ihc | elimSquash a b c iha ihb ihc
  | elimW a b c iha ihb ihc | elimWf a b c iha ihb ihc =>
    exact ihc _ _ (ihb _ _ (iha a1 a2 h))
  | pair a b c d iha ihb ihc ihd | case a b c d iha ihb ihc ihd
  | elimNat a b c d iha ihb ihc ihd | sup a b c d iha ihb ihc ihd
  | supf _ a b c d iha ihb ihc ihd =>
    exact ihd _ _ (ihc _ _ (ihb _ _ (iha a1 a2 h)))

private theorem collectConsts_mem_acc (e : Expr) (acc : Array UInt32) :
    (∀ x, x ∈ acc → x ∈ collectConsts e acc) ∧
    (∀ x, x ∈ collectConsts e acc → x ∈ acc ∨ x ∈ collectConsts e #[]) := by
  induction e generalizing acc with
  | const id =>
    constructor
    · intro x hx; simp [collectConsts, hx]
    · intro x hx
      simp only [collectConsts, Array.mem_push] at hx ⊢
      rcases hx with h | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inr rfl)
  | var _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
    exact ⟨fun _ hx => hx, fun _ hx => Or.inl hx⟩
  | fst a iha | snd a iha | succ a iha | squash a iha | unsquashEmpty a iha =>
    exact iha acc
  | pi a b iha ihb | lam a b iha ihb | app a b iha ihb | sigma a b iha ihb
  | elimEmpty a b iha ihb | sum a b iha ihb | refl a b iha ihb | sRefl a b iha ihb
  | elimSEmpty a b iha ihb | mkSquash a b iha ihb | w a b iha ihb | wf _ a b iha ihb =>
    constructor
    · intro x hx; exact (ihb _).1 x ((iha acc).1 x hx)
    · intro x hx
      rcases (ihb _).2 x hx with h1 | h2
      · rcases (iha acc).2 x h1 with h1a | h1b
        · exact Or.inl h1a
        · exact Or.inr ((ihb _).1 x h1b)
      · exact Or.inr (collectConsts_mono b #[] (collectConsts a #[]) (by intro _ hy; simp at hy) x h2)
  | inl a b c iha ihb ihc | inr a b c iha ihb ihc | id a b c iha ihb ihc
  | j a b c iha ihb ihc | sEq a b c iha ihb ihc | elimSquash a b c iha ihb ihc
  | elimW a b c iha ihb ihc | elimWf a b c iha ihb ihc =>
    constructor
    · intro x hx; exact (ihc _).1 x ((ihb _).1 x ((iha acc).1 x hx))
    · intro x hx
      rcases (ihc _).2 x hx with h1 | h2
      · rcases (ihb _).2 x h1 with h1b | h2b
        · rcases (iha acc).2 x h1b with h1a | h2a
          · exact Or.inl h1a
          · exact Or.inr ((ihc _).1 x ((ihb _).1 x h2a))
        · exact Or.inr ((ihc _).1 x (collectConsts_mono b #[] (collectConsts a #[]) (by intro _ hy; simp at hy) x h2b))
      · exact Or.inr (collectConsts_mono c #[] _ (by intro _ hy; simp at hy) x h2)
  | pair a b c d iha ihb ihc ihd | case a b c d iha ihb ihc ihd
  | elimNat a b c d iha ihb ihc ihd | sup a b c d iha ihb ihc ihd
  | supf _ a b c d iha ihb ihc ihd =>
    constructor
    · intro x hx; exact (ihd _).1 x ((ihc _).1 x ((ihb _).1 x ((iha acc).1 x hx)))
    · intro x hx
      rcases (ihd _).2 x hx with h1 | h2
      · rcases (ihc _).2 x h1 with h1c | h2c
        · rcases (ihb _).2 x h1c with h1b | h2b
          · rcases (iha acc).2 x h1b with h1a | h2a
            · exact Or.inl h1a
            · exact Or.inr ((ihd _).1 x ((ihc _).1 x ((ihb _).1 x h2a)))
          · exact Or.inr ((ihd _).1 x ((ihc _).1 x
              (collectConsts_mono b #[] _ (by intro _ hy; simp at hy) x h2b)))
        · exact Or.inr ((ihd _).1 x
            (collectConsts_mono c #[] _ (by intro _ hy; simp at hy) x h2c))
      · exact Or.inr (collectConsts_mono d #[] _ (by intro _ hy; simp at hy) x h2)

theorem collectConstsAux_sound (a : Arena) (hwf : a.WF) :
    ∀ (id : NodeId) (vis : Std.HashMap UInt32 Unit) (acc : Array UInt32),
      id.toNat < a.size → RefsVisInv a vis acc →
      let (vis', acc') := collectConstsAux a id vis acc
      (∀ x, x ∈ acc → x ∈ acc') ∧
      (∀ j, vis.contains j = true → vis'.contains j = true) ∧
      RefsVisInv a vis' acc' ∧
      (∀ c, c ∈ collectConsts (a.decode id.toNat) #[] → c ∈ acc') := by
  intro id
  induction hnat : id.toNat using Nat.strongRecOn generalizing id with
  | ind k ih =>
    intro vis acc hid hinv
    subst hnat
    unfold collectConstsAux
    by_cases hv : vis.contains id = true
    · simp only [hv, ↓reduceIte]
      exact ⟨fun _ hx => hx, fun _ hx => hx, hinv, hinv id hv⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      by_cases hct : ((a.nodeAt id.toNat).tag == tagConst) = true
      · simp only [hct, ↓reduceIte]
        have htag : (a.nodeAt id.toNat).tag = tagConst := beq_iff_eq.mp hct
        have hdec : a.decode id.toNat = .const (a.nodeAt id.toNat).aux.toUInt32 := by
          unfold decode; dsimp only; rw [htag]; rfl
        refine ⟨fun x hx => Array.mem_push.mpr (Or.inl hx),
                fun j hj => by rw [Std.HashMap.contains_insert]; simp [hj],
                fun j hj c hc => ?_,
                fun c hc => ?_⟩
        · rw [Std.HashMap.contains_insert] at hj
          by_cases heqj : (id == j) = true
          · have : id = j := beq_iff_eq.mp heqj; subst this
            rw [hdec] at hc; simp only [collectConsts, Array.mem_push] at hc ⊢
            rcases hc with h | rfl
            · simp at h
            · exact Or.inr rfl
          · simp only [heqj, Bool.false_or] at hj
            exact Array.mem_push.mpr (Or.inl (hinv j hj c hc))
        · rw [hdec] at hc; simp only [collectConsts, Array.mem_push] at hc ⊢
          rcases hc with h | rfl
          · simp at h
          · exact Or.inr rfl
      · simp only [hct, Bool.false_eq_true, ↓reduceIte]
        have hneConst : (a.nodeAt id.toNat).tag ≠ tagConst := by
          intro h; rw [h] at hct; simp at hct
        have ha := hwf.acyclic id.toNat hid
        have step : ∀ (c : NodeId) (v : Std.HashMap UInt32 Unit) (ac : Array UInt32) (p : Prop) [Decidable p],
            RefsVisInv a v ac → (p → c.toNat < id.toNat) →
            let r := if h : p ∧ c.toNat < id.toNat then collectConstsAux a c v ac else (v, ac)
            (∀ x, x ∈ ac → x ∈ r.2) ∧
            (∀ j, v.contains j = true → r.1.contains j = true) ∧
            RefsVisInv a r.1 r.2 ∧
            (p → ∀ x, x ∈ collectConsts (a.decode c.toNat) #[] → x ∈ r.2) := by
          intro c v ac p _ hv' hlt
          by_cases hp : p
          · have hclt : c.toNat < id.toNat := hlt hp
            simp only [hp, hclt, and_self, ↓reduceDIte]
            have hr := ih _ hclt c rfl v ac (Nat.lt_trans hclt hid) hv'
            exact ⟨hr.1, hr.2.1, hr.2.2.1, fun _ => hr.2.2.2⟩
          · simp only [hp, false_and, ↓reduceDIte]
            exact ⟨fun _ hx => hx, fun _ hx => hx, hv', fun h => False.elim h⟩
        have r0 := step (a.nodeAt id.toNat).c0 vis acc (tagArity (a.nodeAt id.toNat).tag > 0) hinv ha.1
        rcases h0 : (if h : tagArity (a.nodeAt id.toNat).tag > 0 ∧ (a.nodeAt id.toNat).c0.toNat < id.toNat
                     then collectConstsAux a (a.nodeAt id.toNat).c0 vis acc else (vis, acc)) with ⟨v1, ac1⟩
        rw [h0] at r0; dsimp only at r0 ⊢
        have r1 := step (a.nodeAt id.toNat).c1 v1 ac1 (tagArity (a.nodeAt id.toNat).tag > 1) r0.2.2.1 ha.2.1
        rcases h1 : (if h : tagArity (a.nodeAt id.toNat).tag > 1 ∧ (a.nodeAt id.toNat).c1.toNat < id.toNat
                     then collectConstsAux a (a.nodeAt id.toNat).c1 v1 ac1 else (v1, ac1)) with ⟨v2, ac2⟩
        rw [h1] at r1; dsimp only at r1 ⊢
        have r2 := step (a.nodeAt id.toNat).c2 v2 ac2 (tagArity (a.nodeAt id.toNat).tag > 2) r1.2.2.1 ha.2.2.1
        rcases h2 : (if h : tagArity (a.nodeAt id.toNat).tag > 2 ∧ (a.nodeAt id.toNat).c2.toNat < id.toNat
                     then collectConstsAux a (a.nodeAt id.toNat).c2 v2 ac2 else (v2, ac2)) with ⟨v3, ac3⟩
        rw [h2] at r2; dsimp only at r2 ⊢
        have r3 := step (a.nodeAt id.toNat).c3 v3 ac3 (tagArity (a.nodeAt id.toNat).tag > 3) r2.2.2.1 ha.2.2.2
        rcases h3 : (if h : tagArity (a.nodeAt id.toNat).tag > 3 ∧ (a.nodeAt id.toNat).c3.toNat < id.toNat
                     then collectConstsAux a (a.nodeAt id.toNat).c3 v3 ac3 else (v3, ac3)) with ⟨v4, ac4⟩
        rw [h3] at r3; dsimp only at r3 ⊢
        have hc0 : tagArity (a.nodeAt id.toNat).tag > 0 →
            ∀ x, x ∈ collectConsts (a.decode (a.nodeAt id.toNat).c0.toNat) #[] → x ∈ ac4 :=
          fun hp x hx => r3.1 x (r2.1 x (r1.1 x (r0.2.2.2 hp x hx)))
        have hc1 : tagArity (a.nodeAt id.toNat).tag > 1 →
            ∀ x, x ∈ collectConsts (a.decode (a.nodeAt id.toNat).c1.toNat) #[] → x ∈ ac4 :=
          fun hp x hx => r3.1 x (r2.1 x (r1.2.2.2 hp x hx))
        have hc2 : tagArity (a.nodeAt id.toNat).tag > 2 →
            ∀ x, x ∈ collectConsts (a.decode (a.nodeAt id.toNat).c2.toNat) #[] → x ∈ ac4 :=
          fun hp x hx => r3.1 x (r2.2.2.2 hp x hx)
        have hc3 : tagArity (a.nodeAt id.toNat).tag > 3 →
            ∀ x, x ∈ collectConsts (a.decode (a.nodeAt id.toNat).c3.toNat) #[] → x ∈ ac4 :=
          fun hp x hx => r3.2.2.2 hp x hx
        have hself : ∀ c, c ∈ collectConsts (a.decode id.toNat) #[] → c ∈ ac4 := by
          intro c hc
          have hStep : ∀ (d0 d1 d2 d3 : Expr),
              (tagArity (a.nodeAt id.toNat).tag > 0 → ∀ x, x ∈ collectConsts d0 #[] → x ∈ ac4) →
              (tagArity (a.nodeAt id.toNat).tag > 1 → ∀ x, x ∈ collectConsts d1 #[] → x ∈ ac4) →
              (tagArity (a.nodeAt id.toNat).tag > 2 → ∀ x, x ∈ collectConsts d2 #[] → x ∈ ac4) →
              (tagArity (a.nodeAt id.toNat).tag > 3 → ∀ x, x ∈ collectConsts d3 #[] → x ∈ ac4) →
              c ∈ collectConsts (match (a.nodeAt id.toNat).tag.toNat with
                | 0 => .var (a.nodeAt id.toNat).aux.toNat
                | 1 => .const (a.nodeAt id.toNat).aux.toUInt32
                | 2 => .sort (a.nodeAt id.toNat).aux
                | 3 => .pi d0 d1
                | 4 => .lam d0 d1
                | 5 => .app d0 d1
                | 6 => .sigma d0 d1
                | 7 => .pair d0 d1 d2 d3
                | 8 => .fst d0
                | 9 => .snd d0
                | 10 => .unit (a.nodeAt id.toNat).aux
                | 11 => .triv (a.nodeAt id.toNat).aux
                | 12 => .empty (a.nodeAt id.toNat).aux
                | 13 => .elimEmpty d0 d1
                | 14 => .sum d0 d1
                | 15 => .inl d0 d1 d2
                | 16 => .inr d0 d1 d2
                | 17 => .case d0 d1 d2 d3
                | 18 => .nat
                | 19 => .zero
                | 20 => .natLit (a.nodeAt id.toNat).aux
                | 21 => .succ d0
                | 22 => .elimNat d0 d1 d2 d3
                | 23 => .id d0 d1 d2
                | 24 => .refl d0 d1
                | 25 => .j d0 d1 d2
                | 26 => .sEq d0 d1 d2
                | 27 => .sRefl d0 d1
                | 28 => .sEmpty (a.nodeAt id.toNat).aux
                | 29 => .elimSEmpty d0 d1
                | 30 => .squash d0
                | 31 => .mkSquash d0 d1
                | 32 => .elimSquash d0 d1 d2
                | 33 => .unsquashEmpty d0
                | 34 => .w d0 d1
                | 35 => .sup d0 d1 d2 d3
                | 36 => .elimW d0 d1 d2
                | 37 => .wf (a.nodeAt id.toNat).aux d0 d1
                | 38 => .supf (a.nodeAt id.toNat).aux d0 d1 d2 d3
                | 39 => .elimWf d0 d1 d2
                | _ => .nat) #[] → c ∈ ac4 := by
            intro d0 d1 d2 d3 m0 m1 m2 m3 hcm
            split at hcm
            · simp [collectConsts] at hcm
            · rename_i htn; exfalso; apply hneConst; exact UInt8.toNat_inj.mp htn
            · simp [collectConsts] at hcm
            all_goals try (simp [collectConsts] at hcm; done)
            all_goals (
              rename_i htn
              dsimp only [collectConsts] at hcm
              first
              | exact m0 (by simp [tagArity, htn]) c hcm
              | (rcases (collectConsts_mem_acc _ _).2 c hcm with h | h
                 · exact m0 (by simp [tagArity, htn]) c h
                 · exact m1 (by simp [tagArity, htn]) c h)
              | (rcases (collectConsts_mem_acc _ _).2 c hcm with h | h
                 · rcases (collectConsts_mem_acc _ _).2 c h with h' | h'
                   · exact m0 (by simp [tagArity, htn]) c h'
                   · exact m1 (by simp [tagArity, htn]) c h'
                 · exact m2 (by simp [tagArity, htn]) c h)
              | (rcases (collectConsts_mem_acc _ _).2 c hcm with h | h
                 · rcases (collectConsts_mem_acc _ _).2 c h with h' | h'
                   · rcases (collectConsts_mem_acc _ _).2 c h' with h'' | h''
                     · exact m0 (by simp [tagArity, htn]) c h''
                     · exact m1 (by simp [tagArity, htn]) c h''
                   · exact m2 (by simp [tagArity, htn]) c h'
                 · exact m3 (by simp [tagArity, htn]) c h))
          unfold decode at hc; dsimp only at hc
          unfold NodeAcyclic at ha
          exact hStep _ _ _ _
            (fun hp x hx => by simp only [ha.1 hp, ↓reduceDIte] at hx; exact hc0 hp x hx)
            (fun hp x hx => by simp only [ha.2.1 hp, ↓reduceDIte] at hx; exact hc1 hp x hx)
            (fun hp x hx => by simp only [ha.2.2.1 hp, ↓reduceDIte] at hx; exact hc2 hp x hx)
            (fun hp x hx => by simp only [ha.2.2.2 hp, ↓reduceDIte] at hx; exact hc3 hp x hx)
            hc
        refine ⟨fun x hx => r3.1 x (r2.1 x (r1.1 x (r0.1 x hx))),
                fun j hj => by
                  rw [Std.HashMap.contains_insert]
                  simp [r3.2.1 j (r2.2.1 j (r1.2.1 j (r0.2.1 j hj)))],
                fun j hj c hc => ?_,
                hself⟩
        rw [Std.HashMap.contains_insert] at hj
        by_cases heqj : (id == j) = true
        · have : id = j := beq_iff_eq.mp heqj; subst this; exact hself c hc
        · simp only [heqj, Bool.false_or] at hj
          exact r3.2.2.1 j hj c hc

theorem declRefsFast_sound (a : Arena) (hwf : a.WF) (d : FastDecl)
    (hty : d.ty.toNat < a.size) (hb : ∀ b, d.body = some b → b.toNat < a.size) :
    ∀ c, c ∈ declRefs (a.decodeDecl d) → c ∈ declRefsFast a d := by
  intro c hc
  unfold declRefs decodeDecl at hc
  unfold declRefsFast
  have r1 := collectConstsAux_sound a hwf d.ty {} #[] hty (by intro _ h; simp at h)
  rcases h1 : collectConstsAux a d.ty {} #[] with ⟨vis1, acc1⟩
  rw [h1] at r1; dsimp only at r1 ⊢
  cases hdb : d.body with
  | none =>
    rw [hdb] at hc; simp only [Option.map_none] at hc
    exact r1.2.2.2 c hc
  | some b =>
    rw [hdb] at hc; simp only [Option.map_some] at hc
    have r2 := collectConstsAux_sound a hwf b vis1 acc1 (hb b hdb) r1.2.2.1
    rcases (collectConsts_mem_acc _ _).2 c hc with h | h
    · exact r2.1 c (r1.2.2.2 c h)
    · exact r2.2.2.2 c h

-- ---- Linear-time `BaseArena` well-formedness checker ----

/-- Check that node `i` in `b` is acyclic and has matching `loose` bound. -/
private def checkNodeWF (b : BaseArena) (i : Nat) : Bool :=
  if h : i < b.nodes.size then
    let n := b.nodes[i]
    let ar := tagArity n.tag
    let acyc :=
      (ar == 0 || n.c0.toNat < i) &&
      (ar ≤ 1 || n.c1.toNat < i) &&
      (ar ≤ 2 || n.c2.toNat < i) &&
      (ar ≤ 3 || n.c3.toNat < i)
    if !acyc then false
    else
      let a := Arena.ofBase b
      a.looseAt i == a.computeLoose n
  else false

private def checkBaseLoop (b : BaseArena) (i : Nat) : Bool :=
  if i < b.nodes.size then
    if checkNodeWF b i then checkBaseLoop b (i + 1) else false
  else true
termination_by b.nodes.size - i

/-- O(|b|) check verifying that `b` satisfies `(Arena.ofBase b).WF`. -/
def checkBaseWF (b : BaseArena) : Bool :=
  b.loose.size == b.nodes.size &&
  b.hash.size == b.nodes.size &&
  b.nodes.size ≤ looseUnknown.toNat &&
  checkBaseLoop b 0

private theorem checkBaseLoop_sound (b : BaseArena) (i : Nat)
    (h : checkBaseLoop b i = true) :
    ∀ j, i ≤ j → j < b.nodes.size → checkNodeWF b j = true := by
  unfold checkBaseLoop at h
  split at h
  · rename_i hlt
    cases hn : checkNodeWF b i with
    | false => simp [hn] at h
    | true =>
      simp only [hn, ↓reduceIte] at h
      intro j hge hj
      by_cases heq : j = i
      · subst heq; exact hn
      · exact checkBaseLoop_sound b (i + 1) h j (by omega) hj
  · rename_i hge
    intro j hj1 hj2; omega
termination_by b.nodes.size - i

theorem checkBaseWF_sound (b : BaseArena) (h : checkBaseWF b = true) :
    (Arena.ofBase b).WF := by
  unfold checkBaseWF at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hL, hH⟩, hCap⟩, hLoop⟩
  have hAll := checkBaseLoop_sound b 0 hLoop
  have hAcyc : ∀ i, i < (Arena.ofBase b).size → NodeAcyclic i ((Arena.ofBase b).nodeAt i) := by
    intro i hi
    simp only [ofBase, size, Array.size_empty, Nat.add_zero] at hi
    have hni := hAll i (Nat.zero_le i) hi
    unfold checkNodeWF at hni
    simp only [hi, ↓reduceDIte] at hni
    have hnode : (Arena.ofBase b).nodeAt i = b.nodes[i] := by simp [ofBase, nodeAt, hi]
    rw [hnode]
    generalize ha :
      ((tagArity b.nodes[i].tag == 0 || decide (b.nodes[i].c0.toNat < i)) &&
       (decide (tagArity b.nodes[i].tag ≤ 1) || decide (b.nodes[i].c1.toNat < i)) &&
       (decide (tagArity b.nodes[i].tag ≤ 2) || decide (b.nodes[i].c2.toNat < i)) &&
       (decide (tagArity b.nodes[i].tag ≤ 3) || decide (b.nodes[i].c3.toNat < i))) = acyc at hni
    cases acyc with
    | false => simp at hni
    | true =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
      rcases ha with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
      refine ⟨fun hp => by omega, fun hp => by omega, fun hp => by omega, fun hp => by omega⟩
  -- Prove `looseValid` by strong induction on `i`
  have hLoose : ∀ i, i < (Arena.ofBase b).size →
      looseOk ((Arena.ofBase b).looseAt i) ((Arena.ofBase b).decode i) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      have hi' : i < b.nodes.size := by simpa [ofBase, size] using hi
      have hni := hAll i (Nat.zero_le i) hi'
      unfold checkNodeWF at hni
      simp only [hi', ↓reduceDIte] at hni
      split at hni
      · cases hni
      · have hEq : (Arena.ofBase b).looseAt i = (Arena.ofBase b).computeLoose b.nodes[i] :=
          beq_iff_eq.mp hni
        have hnode : (Arena.ofBase b).nodeAt i = b.nodes[i] := by simp [ofBase, nodeAt, hi']
        rw [hEq]
        have ha := hAcyc i hi
        rw [hnode] at ha
        exact looseOk_computeLoose (Arena.ofBase b) i b.nodes[i] ha hnode
          (fun hp => ih _ (ha.1 hp) (Nat.lt_trans (ha.1 hp) hi))
          (fun hp => ih _ (ha.2.1 hp) (Nat.lt_trans (ha.2.1 hp) hi))
          (fun hp => ih _ (ha.2.2.1 hp) (Nat.lt_trans (ha.2.2.1 hp) hi))
          (fun hp => ih _ (ha.2.2.2 hp) (Nat.lt_trans (ha.2.2.2 hp) hi))
  exact ⟨⟨hL, hH⟩, ⟨rfl, rfl⟩, by simpa [ofBase, size] using hCap, hAcyc, hLoose⟩

/-- Check that a `FastDecl`'s `ty` and optional `body` are valid indices in an arena of size `sz`. -/
@[inline] def FastDecl.inBounds (sz : Nat) (d : FastDecl) : Bool :=
  d.ty.toNat < sz &&
  match d.body with
  | none => true
  | some b => b.toNat < sz

end Arena

-- ---- Fast wire decoder directly into `BaseArena × Array FastDecl` ----

private def parseU32Fast (toks : Array String) (i lineNo : Nat) : Except String UInt32 := do
  let some s := toks[i]? | throw s!"line {lineNo}: missing u32"
  let some n := s.toNat? | throw s!"line {lineNo}: invalid u32 `{s}`"
  if n >= UInt32.size then throw s!"line {lineNo}: u32 out of range `{s}`"
  return n.toUInt32

private def parseU64Fast (toks : Array String) (i lineNo : Nat) : Except String UInt64 := do
  let some s := toks[i]? | throw s!"line {lineNo}: missing u64"
  let some n := s.toNat? | throw s!"line {lineNo}: invalid u64 `{s}`"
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

private def trimStrFast (s : String) : String :=
  s.trimAscii.toString

private def splitWsFast (s : String) : Array String :=
  (s.splitToList (·.isWhitespace) |>.filter (!·.isEmpty)).toArray

/-- Decode a `.k0` wire document directly into a flat `BaseArena` and `Array FastDecl`,
    preserving exact DAG sharing without building expanded `Expr` trees. -/
def decodeWireFast (input : String) : Except String (BaseArena × Array FastDecl) := do
  let lines := input.splitOn "\n"
  match lines with
  | [] => throw "expected header `k0 1`"
  | header :: rest =>
    if trimStrFast header != "k0 1" then
      throw s!"expected header `k0 1`, got `{trimStrFast header}`"
    let mut arena : Arena := {}
    let mut depths : Array Nat := #[]
    let mut decls : Array FastDecl := #[]
    let mut lineNo : Nat := 1
    for raw in rest do
      lineNo := lineNo + 1
      let line := trimStrFast raw
      if line.isEmpty || line.startsWith "#" then
        continue
      let toks := splitWsFast line
      match toks[0]? with
      | some "n" =>
        let some tag := toks[1]? | throw s!"line {lineNo}: missing node tag"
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
