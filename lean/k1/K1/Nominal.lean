import K1.Typing

namespace K1.Nominal

/-- Size of the old global prefix and number of schematic levels. -/
structure Prefix where
  base : Nat
  levels : Nat

def Good (p : Prefix) (u : Level) : Prop :=
  u.Canonical ∧ ∀ i ∈ u.params, i.1 < p.levels

/-- Combine raw_inner's prefix and forbidden checks with ordinary scope.
The forbidden slots are relative to the current binder depth. -/
def Raw (p : Prefix) (n : Nat) (bad : List Nat) : Expr → Prop
  | .Var i => i < n ∧ i ∉ bad
  | .Const i ls => i < p.base ∧ ∀ l ∈ ls, Good p l
  | .Sort u | .Unit u | .Empty u | .Triv u | .SEmpty u => Good p u
  | .Pi a b | .Lam a b | .Sigma a b =>
    Raw p n bad a ∧ Raw p (n+1) (bad.map Nat.succ) b
  | .App a b | .Refl a b | .SRefl a b | .MkSquash a b | .ElimEmpty a b | .ElimSEmpty a b =>
    Raw p n bad a ∧ Raw p n bad b
  | .Pair a b c | .Id a b c | .SEq a b c | .J a b c | .ElimSquash a b c =>
    Raw p n bad a ∧ Raw p n bad b ∧ Raw p n bad c
  | .Fst a | .Snd a | .Succ a | .Squash a | .UnsquashEmpty a => Raw p n bad a
  | .ElimNat a b c d => Raw p n bad a ∧ Raw p n bad b ∧ Raw p n bad c ∧ Raw p n bad d
  | .Zero | .Nat | .NatLit _ => True

theorem raw_scoped {p : Prefix} {n : Nat} {bad : List Nat} {e : Expr}
    (h : Raw p n bad e) : e.Scoped n := by
  induction e generalizing n bad <;> simp only [Raw, Expr.Scoped] at * <;>
    first | trivial | exact h.1 | solve_by_elim |
      ((first | (rcases h with ⟨a,b,c,d⟩) | (rcases h with ⟨a,b,c⟩) | (rcases h with ⟨a,b⟩)) <;>
       (repeat' first | constructor | solve_by_elim))

def Tele (p : Prefix) (n : Nat) (bad : List Nat) : List Expr → Prop
  | [] => True
  | a :: ts => Raw p n bad a ∧ Tele p (n+1) (bad.map Nat.succ) ts

inductive FieldDecl where
  | Plain (ty : Expr)
  | Rec (member : Nat) (tele indices : List Expr)

/-- Instantiate the family only in the final codomain. All parameters
are synthesized in declaration order, never supplied by the field. -/
def fieldTy (p : Prefix) (params n : Nat) : FieldDecl → Expr
  | .Plain t => t
  | .Rec j ts is =>
    let head := Expr.Const (p.base + j) ((List.range p.levels).map Level.param)
    let args := (List.range params).map fun i => Expr.Var (n + ts.length - 1 - i)
    ts.foldr Expr.Pi ((args ++ is).foldl Expr.App head)

-- Sorts annotate the results of Rust's sort calls, including on fieldTy.
abbrev Domain := Expr × Level
abbrev Field := FieldDecl × Level

structure CtorDecl where
  fields : List Field
  results : List Expr

structure IndDecl where
  indices : List Domain
  sort : Level
  ctors : List CtorDecl

structure IndBlock where
  params : List Domain
  members : List IndDecl

structure CoIndDecl where
  params : List Domain
  indices : List Domain
  sort : Level
  fields : List Field

def Small (p : Prefix) (s u : Level) := Good p u ∧ u.isLeq s = true

def Header (p : Prefix) (ps is : List Domain) (s : Level) :=
  Good p s ∧ Tele p 0 [] (ps.map Prod.fst) ∧ (∀ a ∈ ps, Good p a.2) ∧
  Tele p ps.length [] (is.map Prod.fst) ∧ ∀ a ∈ is, Small p s a.2

def CheckField (p : Prefix) (arities : List Nat) (n : Nat) (bad : List Nat) :
    FieldDecl → Prop
  | .Plain t => Raw p n bad t
  | .Rec j ts is =>
    arities[j]? = some is.length ∧ Tele p n bad ts ∧
    ∀ i ∈ is, Raw p (n + ts.length) (bad.map (· + ts.length)) i

def advance (bad : List Nat) : FieldDecl → List Nat
  | .Plain _ => bad.map Nat.succ
  | .Rec .. => 0 :: bad.map Nat.succ

def Fields (p : Prefix) (arities : List Nat) (s : Level) (n : Nat)
    (bad : List Nat) (results : List Expr) : List Field → Prop
  | [] => ∀ i ∈ results, Raw p n bad i
  | (f,u) :: fs => Small p s u ∧ CheckField p arities n bad f ∧
    Fields p arities s (n+1) (advance bad f) results fs

def Positive (p : Prefix) (b : IndBlock) :=
  b.members ≠ [] ∧ ∀ d ∈ b.members,
    Header p b.params d.indices d.sort ∧ ∀ c ∈ d.ctors,
      c.results.length = d.indices.length ∧
      Fields p (b.members.map fun m => m.indices.length) d.sort b.params.length [] c.results c.fields

def CoPositive (p : Prefix) (d : CoIndDecl) :=
  Header p d.params d.indices d.sort ∧ ∀ f ∈ d.fields, Small p d.sort f.2 ∧
    CheckField p [d.indices.length] (d.params.length + d.indices.length) [] f.1

variable {p : Prefix} {n : Nat} {bad ar : List Nat} {s u v : Level}
  {j : Nat} {ts is rs : List Expr} {fs : List Field}

theorem negative_arrow (t : Expr) :
    ¬ CheckField p ar n bad (.Plain (.Pi (.Const p.base []) t)) := by
  simp [CheckField, Raw]

theorem to_empty : ¬ CheckField p ar n bad
    (.Plain (.Pi (.Const p.base []) (.Empty u))) := negative_arrow _

theorem indirect : ¬ CheckField p ar n bad
    (.Plain (.Pi (.Pi (.Const p.base []) .Nat) .Nat)) := by
  simp [CheckField, Raw]

theorem nested (outer : Expr) : ¬ CheckField p ar n bad
    (.Plain (.App outer (.Const p.base []))) := by
  simp [CheckField, Raw]

theorem forbidden_later : ¬ Fields p ar s n bad rs
    ((.Rec j ts is,u) :: (.Plain (.Var 0),v) :: fs) := by
  simp [Fields, advance, CheckField, Raw]

private theorem excluded {i : Nat} (hi : i ∈ bad) (h : Fields p ar s n bad rs fs) :
    Expr.Var (i + fs.length) ∉ rs := by
  induction fs generalizing i bad n with
  | nil =>
    intro hx
    simp only [Fields] at h
    have hv := h _ hx
    rw [Raw] at hv
    exact hv.2 hi
  | cons f fs ih =>
    obtain ⟨f, u⟩ := f
    rw [Fields] at h
    have hnext : i+1 ∈ advance bad f := by
      cases f <;> simp [advance, hi]
    simpa only [List.length_cons, Nat.succ_add, Nat.add_succ] using ih hnext h.2.2

/-- The recursive child stays forbidden after any suffix of fields. -/
theorem forbidden_result (h : Fields p ar s n bad rs ((.Rec j ts is,u) :: fs)) :
    Expr.Var fs.length ∉ rs := by
  rw [Fields] at h
  simpa using excluded (i := 0) (by simp [advance]) h.2.2

theorem forbidden_index (ds : List Expr) : ¬ Fields p ar s n bad rs
    ((.Rec j ts is,u) :: (.Rec j ds [.Var ds.length],v) :: fs) := by
  intro h
  rw [Fields, Fields] at h
  have r := h.2.2.2.1
  rw [CheckField] at r
  have w := r.2.2 _ List.mem_cons_self
  rw [Raw] at w
  exact w.2 (List.mem_map.mpr ⟨0,List.mem_cons_self,Nat.zero_add _⟩)

theorem index_bound {ps ix : List Domain} {a : Domain} (h : Header p ps ix s)
    (ha : a ∈ ix) : a.2.isLeq s = true := (h.2.2.2.2 a ha).2

theorem independent {d : CoIndDecl} {f : Field} (h : CoPositive p d) (hf : f ∈ d.fields) :
    CheckField p [d.indices.length] (d.params.length + d.indices.length) [] f.1 :=
  (h.2 f hf).2

private def param : Domain := (.Sort .zero, .constant 1)

def listBlock : IndBlock :=
  ⟨[param], [⟨[], .zero, [⟨[], []⟩,
    ⟨[(.Plain (.Var 0), .zero), (.Rec 0 [] [], .zero)], []⟩]⟩]⟩

def vecBlock : IndBlock :=
  ⟨[param], [⟨[(.Nat, .zero)], .zero, [⟨[], [.Zero]⟩,
    ⟨[(.Plain .Nat, .zero), (.Plain (.Var 1), .zero), (.Rec 0 [] [.Var 1], .zero)],
      [.Succ (.Var 2)]⟩]⟩]⟩

theorem list_positive (q : Prefix) : Positive q listBlock := by
  simp [Positive, listBlock, param, Header, Good, Tele, Small, Fields, advance,
    CheckField, Raw, Level.Canonical, Level.zero, Level.constant, Level.isLeq]

theorem vec_positive (q : Prefix) : Positive q vecBlock := by
  simp [Positive, vecBlock, param, Header, Good, Tele, Small, Fields, advance,
    CheckField, Raw, Level.Canonical, Level.zero, Level.constant, Level.isLeq]

/-- A saturated producer with the corecursor already applied through the
steps. Its remaining arguments are the indices and initial state. -/
structure Producer where
  builder : Expr
  params : List Expr
  steps : List Expr
  indices : List Expr
  state : Expr

inductive Demand where
  | openHead
  | proj (field : Nat)

/-- Substitute parameters and indices under the earlier recursive binders. -/
private def bindChild (args : List Expr) (body : Expr) (k : Nat) : List Expr → Expr
  | [] => body
  | t :: ts => .Lam (t.subst args k) (bindChild args body (k+1) ts)

def observe (d : CoIndDecl) (c : Producer) : Demand → Option Expr
  | .openHead => none
  | .proj i => do
    let (f, _) ← d.fields[i]?
    let step ← c.steps[i]?
    let next := Expr.App (c.indices.foldl Expr.App step) c.state
    match f with
    | .Plain _ => return next
    | .Rec _ ds qs =>
      let k := ds.length
      let args := c.params ++ c.indices
      let vars := (List.range k).reverse.map Expr.Var
      let state := vars.foldl Expr.App (next.shift k 0)
      let target := (qs.map fun q => q.subst args k).foldl Expr.App (c.builder.shift k 0)
      return bindChild args (.App target state) 0 ds

theorem only_proj {d : CoIndDecl} {c : Producer} {r : Demand} {e : Expr}
    (h : observe d c r = some e) :
    ∃ i, r = .proj i ∧ i < d.fields.length ∧ i < c.steps.length := by
  cases r with
  | openHead => cases h
  | proj i =>
    refine ⟨i,rfl, ?_, ?_⟩
    · apply Nat.lt_of_not_ge; intro hi
      simp [observe, List.getElem?_eq_none hi] at h
    · apply Nat.lt_of_not_ge; intro hi
      cases hf : d.fields[i]? <;> simp [observe, hf, List.getElem?_eq_none hi] at h

/-! The flag is an argument to the checker so old IndBlock literals still
describe ordinary inductives. As for Positive, levels annotate sort checks.
We model successful allocation with unbounded global identifiers. -/

def plainDomains : List Field → Option (List Expr)
  | [] => some []
  | (.Plain t, _) :: tail => List.cons t <$> plainDomains tail
  | (.Rec .., _) :: _ => none

theorem plain_iff :
    (∃ ts, plainDomains fs = some ts) ↔ ∀ f ∈ fs, ∃ t, f.1 = .Plain t := by
  induction fs with
  | nil => simp [plainDomains]
  | cons f fs ih =>
    obtain ⟨f,u⟩ := f
    cases f <;> simp [plainDomains] at *
    rw [← ih]
    exact ⟨fun ⟨_,a,h,_⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨_,a,h,rfl⟩⟩

def etaShape (b : IndBlock) : Option (List Expr) :=
  match b.members with
  | [⟨[], _, [c]⟩] =>
    if b.params.length + 2 ≤ 160 ∧ c.fields.length ≤ 160 then
      plainDomains c.fields
    else none
  | _ => none

def Checked (p : Prefix) (b : IndBlock) (eta : Bool) :=
  Positive p b ∧ (eta = true → ∃ ts, etaShape b = some ts)

theorem eta_iff {b : IndBlock} {ts : List Expr} :
    etaShape b = some ts ↔
      ∃ s c, b.members = [⟨[],s,[c]⟩] ∧ b.params.length + 2 ≤ 160 ∧
        c.fields.length ≤ 160 ∧ plainDomains c.fields = some ts := by
  unfold etaShape
  split
  · rename_i s c e
    rw [e]
    constructor
    · split
      · rename_i h
        exact fun a => ⟨s,c,rfl,h.1,h.2,a⟩
      · simp
    · rintro ⟨s',c',h,a,b,r⟩
      cases h
      exact (if_pos ⟨a,b⟩).trans r
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    rintro ⟨s,c,e,_⟩
    exact h s c e

structure StructDesc (p : Prefix) (b : IndBlock) where
  domains : List Expr
  positive : Positive p b
  shape : etaShape b = some domains

theorem checked_eta {b : IndBlock} : Checked p b true ↔ Nonempty (StructDesc p b) := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨ts,e⟩ := h rfl
    exact ⟨⟨ts,a,e⟩⟩
  · rintro ⟨d⟩
    exact ⟨d.positive, fun _ => ⟨_,d.shape⟩⟩

structure StructProj where
  ctor : Nat
  params : Nat
  field : Nat
  ty : Expr

namespace StructDesc
variable {b : IndBlock} (d : StructDesc p b)

private def vars (k : Nat) := (List.range k).reverse.map Expr.Var

def project (p : Prefix) (ls : List Level) (ps : List Expr) (x : Expr) (i : Nat) :=
  Expr.App (ps.foldl Expr.App (.Const (p.base + 2 + i) ls)) x

/-- Only projection declarations follow the constructor in the eta branch.
Previous projections and the target live under one extra binder. -/
def emit (i : Nat) : Option StructProj := do
  let t ← d.domains[i]?
  let n := b.params.length
  let ls := (List.range p.levels).map Level.param
  let target := (vars n).foldl Expr.App (.Const p.base ls)
  let prev := (List.range i).map fun j =>
    (vars (n+1)).foldl Expr.App (.Const (p.base + 2 + j) ls)
  let ty := (b.params.map Prod.fst).foldr Expr.Pi (.Pi target (t.replace prev 1 0))
  return ⟨p.base + 1,n,i,ty⟩

theorem emit_iff {i : Nat} :
    (∃ ty, d.emit i = some ⟨p.base+1,b.params.length,i,ty⟩) ↔ i < d.domains.length := by
  by_cases h : i < d.domains.length
  · simp [emit, List.getElem?_eq_getElem h,h]
  · simp [emit, List.getElem?_eq_none (Nat.le_of_not_lt h),h]

/-- The target is presented as a head id and its application spine. -/
def reduce (head : Nat) (args : List Expr) : Demand → Option Expr
  | .openHead => none
  | .proj i => do
    let decl ← d.emit i
    if head = decl.ctor then args[decl.params + decl.field]? else none

theorem only_struct_proj {head : Nat} {args : List Expr} {r : Demand} {v : Expr} :
    d.reduce head args r = some v ↔
      ∃ i, r = .proj i ∧ i < d.domains.length ∧ head = p.base + 1 ∧
        args[b.params.length + i]? = some v := by
  cases r with
  | openHead => simp [reduce]
  | proj i =>
    by_cases h : i < d.domains.length
    · obtain ⟨ty,e⟩ := (d.emit_iff).mpr h
      simp [reduce,e,h]
    · simp [reduce,emit,List.getElem?_eq_none (Nat.le_of_not_lt h),h]

variable (σ : Nat → Level) (ps : List Expr)

def levels (p : Prefix) (σ : Nat → Level) := (List.range p.levels).map σ

def projections (p : Prefix) (σ : Nat → Level) (ps : List Expr) (x : Expr) (n : Nat) :=
  (List.range n).map (project p (levels p σ) ps x)

def rebuild (x : Expr) :=
  (ps ++ projections p σ ps x d.domains.length).foldl Expr.App
    (.Const (p.base + 1) (levels p σ))

theorem project_rebuild (x : Expr) (arity : ps.length = b.params.length)
    {i : Nat} (hi : i < d.domains.length) :
    d.reduce (p.base+1) (ps ++ projections p σ ps x d.domains.length) (.proj i) =
      some (project p (levels p σ) ps x i) := by
  apply d.only_struct_proj.mpr
  refine ⟨i,rfl,hi,rfl,?_⟩
  rw [← arity, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  rw [projections,List.getElem?_map,List.getElem?_eq_getElem (by simpa using hi)]
  simp

/-- The local recursive equality test takes the expected type first.
Instantiate the dependent telescope using only earlier left projections. -/
def EqualAt (eq : Expr → Expr → Expr → Prop) (T x y : Expr) :=
  ps.length = b.params.length ∧ T = ps.foldl Expr.App (.Const p.base (levels p σ)) ∧
    ∀ i (hi : i < d.domains.length),
      eq ((d.domains[i].substLevel σ).subst (ps ++ projections p σ ps x i))
        (project p (levels p σ) ps x i) (project p (levels p σ) ps y i)

variable {eq : Expr → Expr → Expr → Prop} {T x y : Expr}

theorem zero_eta (empty : d.domains = []) (arity : ps.length = b.params.length) :
    d.EqualAt σ ps eq (ps.foldl Expr.App (.Const p.base (levels p σ))) x y :=
  ⟨arity,rfl,by simp [empty]⟩

/-- Any field comparison admitting a projection contraction on the right
validates eta reconstruction, including for a neutral left operand. -/
theorem struct_eta (x : Expr) (arity : ps.length = b.params.length)
    (contract : ∀ A args i v, d.reduce (p.base+1) args (.proj i) = some v →
      eq A v (project p (levels p σ) ps
        (args.foldl Expr.App (.Const (p.base+1) (levels p σ))) i)) :
    d.EqualAt σ ps eq (ps.foldl Expr.App (.Const p.base (levels p σ))) x
      (d.rebuild σ ps x) :=
  ⟨arity,rfl,fun _ hi => contract _ _ _ _ (d.project_rebuild σ ps x arity hi)⟩

/-- Extend a field comparison by the primitive contraction on its right.
The result type is fixed by EqualAt before the field comparison runs. -/
inductive Compare (d : StructDesc p b) (σ : Nat → Level) (ps : List Expr)
    (cmp : Expr → Expr → Expr → Prop) (U : Expr) (v : Expr) : Expr → Prop where
  | field : cmp U v w → Compare d σ ps cmp U v w
  | proj : d.reduce (p.base + 1) args (.proj i) = some v →
      Compare d σ ps cmp U v (project p (levels p σ) ps
        (args.foldl Expr.App (.Const (p.base + 1) (levels p σ))) i)

theorem eta_rebuild (x : Expr) (arity : ps.length = b.params.length) :
    d.EqualAt σ ps (d.Compare σ ps eq) (ps.foldl Expr.App (.Const p.base (levels p σ))) x
      (d.rebuild σ ps x) :=
  d.struct_eta σ ps x arity (fun _ _ _ _ h => .proj h)

end StructDesc

/-- The second field depends on the first, so its projection returns
the result of applying the previous projection to the same target. -/
def dependentBlock : IndBlock :=
  ⟨[],[⟨[],.constant 1,[⟨[(.Plain (.Sort .zero),.constant 1),
    (.Plain (.Var 0),.zero)],[]⟩]⟩]⟩

def dependentStruct : StructDesc p dependentBlock where
  domains := [.Sort .zero, .Var 0]
  positive := by
    simp [Positive, dependentBlock, Header, Good, Tele, Small, Fields, advance,
      CheckField, Raw, Level.Canonical, Level.zero, Level.constant, Level.isLeq]
  shape := rfl

theorem dependent_projection (p : Prefix) :
    let ls := (List.range p.levels).map Level.param
    (dependentStruct (p := p)).emit 1 =
      some ⟨p.base+1,0,1,.Pi (.Const p.base ls) (.App (.Const (p.base+2) ls) (.Var 0))⟩ := by
  simp [StructDesc.emit,dependentStruct,dependentBlock,StructDesc.vars,
    Expr.replace,Expr.mapVars,Expr.shift_zero,List.range_succ]

end K1.Nominal
