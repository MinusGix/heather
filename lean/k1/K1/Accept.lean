import K1.Checker

/-! Checks declarations with `Checker.lean`. `accept` gives a proof that what it accepts is
`Checked`, so by `Checked.empty_needs` no proof of `Empty` is in it, unless one uses `Sort 3`. -/

namespace K1.Checker
open Nominal Std
open Model (declare instantiate ClosedAt Domains FieldsTyped IndTyped CoTyped Shape withFamilies familiesOnly coBlock own)

/-! ## Scopes and positivity -/

section
variable {p : Prefix}

instance (u : Level) : Decidable (Good p u) := by unfold Good Level.Canonical; infer_instance

def inScope : (n : Nat) → (bad : List Nat) → (e : Expr) → Decidable (Raw p n bad e)
  | n, bad, .Var i => inferInstanceAs (Decidable (i < n ∧ i ∉ bad))
  | _, _, .Const i ls => inferInstanceAs (Decidable (i < p.base ∧ ∀ l ∈ ls, Good p l))
  | _, _, .Sort u | _, _, .Unit u | _, _, .Empty u | _, _, .Triv u | _, _, .SEmpty u => inferInstanceAs (Decidable (Good p u))
  | n, bad, .Pi a b | n, bad, .Lam a b | n, bad, .Sigma a b =>
    @instDecidableAnd _ _ (inScope n bad a) (inScope (n+1) (bad.map Nat.succ) b)
  | n, bad, .App a b | n, bad, .Refl a b | n, bad, .SRefl a b | n, bad, .MkSquash a b
  | n, bad, .ElimEmpty a b | n, bad, .ElimSEmpty a b => @instDecidableAnd _ _ (inScope n bad a) (inScope n bad b)
  | n, bad, .Pair a b c | n, bad, .Id a b c | n, bad, .SEq a b c | n, bad, .J a b c | n, bad, .ElimSquash a b c =>
    @instDecidableAnd _ _ (inScope n bad a) (@instDecidableAnd _ _ (inScope n bad b) (inScope n bad c))
  | n, bad, .Fst a | n, bad, .Snd a | n, bad, .Succ a | n, bad, .Squash a | n, bad, .UnsquashEmpty a => inScope n bad a
  | n, bad, .ElimNat a b c d => @instDecidableAnd _ _ (inScope n bad a)
      (@instDecidableAnd _ _ (inScope n bad b) (@instDecidableAnd _ _ (inScope n bad c) (inScope n bad d)))
  | _, _, .Zero | _, _, .Nat | _, _, .NatLit _ => .isTrue trivial

instance {n : Nat} {bad : List Nat} {e : Expr} : Decidable (Raw p n bad e) := inScope n bad e

instance tele : {n : Nat} → {bad : List Nat} → {ts : List Expr} → Decidable (Tele p n bad ts)
  | _, _, [] => .isTrue trivial
  | _, _, _ :: _ => @instDecidableAnd _ _ _ tele

instance {s u : Level} : Decidable (Small p s u) := by unfold Small; infer_instance
instance {ps is : List Domain} {s : Level} : Decidable (Header p ps is s) := by unfold Header; infer_instance

instance {ar bad : List Nat} {n : Nat} : {f : FieldDecl} → Decidable (CheckField p ar n bad f)
  | .Plain _ => inferInstanceAs (Decidable (Raw ..))
  | .Rec .. => by unfold CheckField; infer_instance

instance positiveFields {ar : List Nat} {s : Level} {rs : List Expr} :
    {n : Nat} → {bad : List Nat} → {fs : List Field} → Decidable (Fields p ar s n bad rs fs)
  | _, _, [] => by unfold Fields; infer_instance
  | _, _, _ :: _ => @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ positiveFields)

instance {b : IndBlock} : Decidable (Positive p b) :=
  haveI : Decidable (b.members ≠ []) := decidable_of_iff (¬ b.members.isEmpty) (by simp)
  by unfold Positive; infer_instance
instance {d : CoIndDecl} : Decidable (CoPositive p d) := by unfold CoPositive; infer_instance
instance {d : Signature} {n : Nat} {e : Expr} : Decidable (ClosedAt d n e) := by unfold ClosedAt; infer_instance

end

/-! ## Data types -/

variable {D : Signature}

def need (p : Prop) [Decidable p] (why : String) : M D (PLift p) :=
  if h : p then return ⟨h⟩ else refuse why

def all {α : Type} {P : α → Prop} (f : (a : α) → M D (PLift (P a))) : (l : List α) → M D (PLift (∀ a ∈ l, P a))
  | [] => return ⟨nofun⟩
  | a :: l => do
    let ⟨h⟩ ← f a
    let ⟨t⟩ ← all f l
    return ⟨List.forall_mem_cons.mpr ⟨h, t⟩⟩

def domains : (G : Ctx) → (ts : List Domain) → M D (PLift (Domains (HasType D) G ts))
  | _, [] => return ⟨trivial⟩
  | G, (t, u) :: ts => do
    let ⟨h⟩ ← verify G t (.Sort u)
    let ⟨r⟩ ← domains (t :: G) ts
    return ⟨h, r⟩

def typedFields (base : Nat) (us : List Level) (p : Nat) {R : Ctx → Nat → Prop}
    (last : (G : Ctx) → (n : Nat) → M D (PLift (R G n))) :
    (G : Ctx) → (n : Nat) → (F : List Field) → M D (PLift (FieldsTyped (HasType D) base us p R G n F))
  | G, n, [] => last G n
  | G, n, (f, u) :: F => do
    let ⟨h⟩ ← verify G (fieldTy base us p n f) (.Sort u)
    let ⟨r⟩ ← typedFields base us p last _ (n+1) F
    return ⟨h, r⟩

/-- The sort of each type in a telescope. The declarations that come from `heather` don't have them. -/
def sorts (G : Ctx) : List Expr → M D (List Domain)
  | [] => return []
  | t :: ts => do
    let ⟨u, _⟩ ← formation G t
    return (t, u) :: (← sorts (t :: G) ts)

def fieldSorts (base : Nat) (us : List Level) (p : Nat) (G : Ctx) (n : Nat) : List FieldDecl → M D (List Field)
  | [] => return []
  | f :: fs => do
    let t := fieldTy base us p n f
    let ⟨u, _⟩ ← formation G t
    return (f, u) :: (← fieldSorts base us p (t :: G) (n+1) fs)

/-- How many steps one check may take without the machine. If that isn't enough, the machine and the checker without it take turns with more. -/
structure Budget where
  steps : Nat
  /-- The turns, by how many times `steps` each takes. Those of the machine have `true`. Its steps are shorter. -/
  turns : List (Bool × Nat) := [(true, 2), (false, 10), (true, 20)]

/-- Whether all globals so far are closed. Without the proof, the checker works too, but slower. -/
abbrev Tidy (D : Signature) := Option (PLift D.Closed)

/-- Where a declaration with `k` level parameters is checked. -/
def Tidy.params {D : Signature} (c : Tidy D) (k : Nat) : Tidy (D.params k) := c.map fun ⟨c⟩ => ⟨c.params k⟩

/-- The same while the constructors are checked. -/
def Tidy.families {D : Signature} (c : Tidy D) (n : Nat) (b : IndBlock) (k : Nat) : Tidy (withFamilies D n b k) :=
  if h : ∀ i < b.members.length, ((familiesOnly b k).ty i (own k)).looseBvars = 0 then
    c.map fun ⟨c⟩ => ⟨(c.extend (Model.families_natural b k) (n := n) ⟨h, nofun, nofun⟩).usable _⟩
  else none

def run {α : Type} (budget : Budget) {D : Signature} (c : Tidy D) (x : M D α) : Except Stop α :=
  (x.run.run { steps := budget.steps, closed := c, plain := true }).1

def fillInd (budget : Budget) {D : Signature} (c : Tidy D) (n k : Nat) (b : IndBlock) : Except Stop IndBlock := do
  let params ← run budget c (sorts [] b.tele)
  let G := b.tele.reverse
  let members ← b.members.mapM fun m => do
    return { m with indices := ← run budget c (sorts G (m.indices.map Prod.fst)) }
  let b := { params, members }
  let c' := c.families n b k
  let members ← members.mapM fun m => do
    let ctors ← m.ctors.mapM fun d => do
      return { d with fields := ← run budget c' (fieldSorts n (own k) params.length G params.length (d.fields.map Prod.fst)) }
    return { m with ctors }
  return { params, members }

def fillCo (budget : Budget) {D : Signature} (c : Tidy D) (n k : Nat) (d : CoIndDecl) : Except Stop CoIndDecl := do
  let params ← run budget c (sorts [] (d.params.map Prod.fst))
  let indices ← run budget c (sorts (d.params.map Prod.fst).reverse (d.indices.map Prod.fst))
  let d := { d with params, indices }
  let fields ← d.fields.mapM fun f => run budget (c.families n (coBlock d) k) do
    let ⟨u, _⟩ ← formation d.tele.reverse (fieldTy n (own k) params.length (params.length + indices.length) f.1)
    return (f.1, u)
  return { d with fields }

def checkInd (budget : Budget) {D : Signature} (c : Tidy D) (n k : Nat) (b : IndBlock) :
    Except Stop (PLift (IndTyped (HasType D) (HasType (withFamilies D n b k)) k n (own k) b)) := do
  let ⟨positive⟩ ← run budget c (need (Positive ⟨n, k⟩ b) "not positive")
  let ⟨params⟩ ← run budget c (domains [] b.params)
  let ⟨indices⟩ ← run budget c (all (P := fun m => Domains (HasType D) b.tele.reverse m.indices)
    (fun m => domains _ m.indices) b.members)
  let ⟨ctors⟩ ← run budget (c.families n b k) (all (P := fun c : Nat × CtorDecl =>
      FieldsTyped (HasType (withFamilies D n b k)) n (own k) b.params.length (fun G m => ∃ u, HasType (withFamilies D n b k) G
        (apps (.Const (n + c.1) (own k)) (slots m 0 b.params.length ++ c.2.results)) (.Sort u))
        b.tele.reverse b.params.length c.2.fields)
    (fun d => typedFields n (own k) _ (fun G m => do
      let ⟨u, h⟩ ← formation G (apps (.Const (n + d.1) (own k)) (slots m 0 b.params.length ++ d.2.results))
      return ⟨u, h⟩) _ _ _) b.allCtors)
  return ⟨positive, params, indices, fun h => ctors _ (List.mem_of_getElem? h)⟩

def checkCo (budget : Budget) {D : Signature} (c : Tidy D) (n k : Nat) (d : CoIndDecl) :
    Except Stop (PLift (CoTyped (HasType D) (HasType (withFamilies D n (coBlock d) k)) k n (own k) d)) := do
  let ⟨positive⟩ ← run budget c (need (CoPositive ⟨n, k⟩ d) "not positive")
  let ⟨params⟩ ← run budget c (domains [] d.params)
  let ⟨indices⟩ ← run budget c (domains _ d.indices)
  let ⟨fields⟩ ← run budget (c.families n (coBlock d) k)
    (all (P := fun f : Field => HasType (withFamilies D n (coBlock d) k) d.tele.reverse
      (fieldTy n (own k) d.params.length (d.params.length + d.indices.length) f.1) (.Sort f.2)) (fun _ => verify _ _ _) d.fields)
  return ⟨positive, params, indices, fields⟩

def shape (b : IndBlock) : Option { s : IndDecl × CtorDecl // Shape b s.1 s.2 } :=
  match hm : b.members with
  | [m] => match hc : m.ctors with
    | [c] =>
      if h : m.indices.isEmpty ∧ ∀ f ∈ c.fields, f.1 matches .Plain _ then
        some ⟨(m, c), hm, List.isEmpty_iff.mp h.1, hc, fun f hf => by
          have := h.2 f hf
          match hx : f.1 with
          | .Plain t => exact ⟨t, rfl⟩
          | .Rec .. => simp [hx] at this⟩
      else none
    | _ => none
  | _ => none

/-! ## Developments -/

inductive Decl where
  | defn (levels : Nat) (type value : Expr) (reducible : Bool)
  | ind (levels : Nat) (b : IndBlock)
  | struct (levels : Nat) (b : IndBlock)
  | coind (levels : Nat) (d : CoIndDecl)

structure Global where
  arity : Nat
  ty : List Level → Expr
  body : List Level → Option Expr := fun _ => none
  target : Option Nat := none
  rule : List Level → List Expr → Expr → Option Expr := fun _ _ _ => none
  struct : List Level → List Expr → Option (List Expr) := fun _ _ => none

/-- The globals so far. -/
abbrev Dev := Array Global

/-- `Checked` adds each declaration as a new function around the old signature. This is the same signature, but it
finds a global in one step. -/
def Dev.signature (a : Dev) : Signature where
  universes := 0
  arity i := a[i]?.map (·.arity)
  typeAt i := (a[i]?.map (·.ty)).getD fun _ => .Nat
  bodyAt i := (a[i]?.map (·.body)).getD fun _ => none
  target i := (a[i]?.map (·.target)).getD none
  rule i := (a[i]?.map (·.rule)).getD fun _ _ _ => none
  struct i := (a[i]?.map (·.struct)).getD fun _ _ => none

def globals (a : Added) : Dev :=
  Array.ofFn (n := a.count) fun i => ⟨a.arity i, a.ty i, fun _ => none, a.target i, a.rule i, a.struct i⟩

def Dev.add (d : Dev) : Decl → Dev
  | .defn k t e reducible => d.push { arity := k, ty := instantiate t, body := fun ls => if reducible then some (instantiate e ls) else none }
  | .ind k b => d ++ globals (b.added d.size k)
  | .struct k b => d ++ globals (b.structAdded d.size k)
  | .coind k b => d ++ globals (b.added d.size k)

theorem push_signature (d : Dev) (k : Nat) (ty : List Level → Expr) (body : List Level → Option Expr) :
    Dev.signature (d.push { arity := k, ty, body }) = declare d.signature d.size k ty body := by
  simp only [Dev.signature, declare, Signature.mk.injEq, true_and, and_true, Array.getElem?_push]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;> split <;> simp_all

theorem append_signature (d : Dev) (a : Added) : Dev.signature (d ++ globals a) = d.signature.extend d.size a := by
  have at' (i : Nat) : (d ++ globals a)[i]? = if d.size ≤ i ∧ i < d.size + a.count then
      some ⟨a.arity (i - d.size), a.ty (i - d.size), fun _ => none, a.target (i - d.size), a.rule (i - d.size), a.struct (i - d.size)⟩
      else d[i]? := by
    rw [Array.getElem?_append]
    split
    · rw [if_neg (by omega)]
    · split
      · rw [Array.getElem?_eq_getElem (by simp [globals]; omega)]; simp [globals]
      · rw [Array.getElem?_eq_none (by simp [globals]; omega), Array.getElem?_eq_none (by omega)]
  simp only [Dev.signature, Signature.extend, Signature.mk.injEq, true_and, and_true, at']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;> split <;> rfl

/-- What the kernel's rules accept (`Finite.lean`). -/
def Dev.Good (d : Dev) : Prop := Checked d.size d.signature

theorem Dev.good_empty : Dev.Good #[] := .empty 0 _ _

theorem Dev.good_push {d : Dev} {k : Nat} {ty : List Level → Expr} {body : List Level → Option Expr}
    (h : Checked (d.size + 1) (declare d.signature d.size k ty body)) : Dev.Good (d.push { arity := k, ty, body }) := by
  rw [Good, push_signature, Array.size_push]; exact h

theorem Dev.good_append {d : Dev} {a : Added} (h : Checked (d.size + a.count) (d.signature.extend d.size a)) :
    Dev.Good (d ++ globals a) := by
  rw [Good, append_signature, Array.size_append, globals, Array.size_ofFn]; exact h

/-- Whether everything is still closed with one more declaration. -/
def Tidy.add {d : Dev} (c : Tidy d.signature) : (x : Decl) → Tidy (d.add x).signature
  | .defn k t e r => do
    let ⟨c⟩ ← c
    if h : t.looseBvars = 0 ∧ e.looseBvars = 0 then
      return ⟨by rw [Dev.add, push_signature]; exact c.declare h.1 h.2 r⟩
    else none
  | .ind k b => do
    let ⟨c⟩ ← c
    if h : b.Scoped ∧ (b.added d.size k).Types then
      return ⟨by rw [Dev.add, append_signature]; exact c.extend (added_natural b _ k) (b.added_closed h.1 h.2)⟩
    else none
  | .struct k b => do
    let ⟨c⟩ ← c
    if h : (b.structAdded d.size k).Types then
      return ⟨by rw [Dev.add, append_signature]; exact c.extend (struct_natural b _ k) (b.struct_closed h)⟩
    else none
  | .coind k b => do
    let ⟨c⟩ ← c
    if h : b.Scoped ∧ (b.added d.size k).Types then
      return ⟨by rw [Dev.add, append_signature]; exact c.extend (record_natural b _ k) (b.added_closed h.1 h.2)⟩
    else none

theorem closed_empty : (Dev.signature #[]).Closed := ⟨nofun, nofun, nofun, nofun⟩

/-- Write the missing sorts into a data type. -/
def Decl.fill (budget : Budget) (d : Dev) (c : Tidy d.signature) : Decl → Except Stop Decl
  | .ind k b => .ind k <$> fillInd budget (c.params k) d.size k b
  | .struct k b => .struct k <$> fillInd budget (c.params k) d.size k b
  | .coind k b => .coind k <$> fillCo budget (c.params k) d.size k b
  | x => return x

/-- What the check of a declaration found out about the definitions that it uses. -/
abbrev Gained (d : Dev) := Option (Σ k, Memo (d.signature.params k))

/-- One more declaration. What it returns is the proof. The earlier ones can be checked before or after it. -/
def accept (budget : Budget) (d : Dev) (c : Tidy d.signature) (older : ∀ k, Older (d.signature.params k) := fun _ => {}) :
    (x : Decl) → Except Stop (PLift (d.Good → (d.add x).Good)) × Gained d
  | .defn k t e r =>
    let D := d.signature.params k
    let work : M D (PLift (ClosedAt D d.size t ∧ ClosedAt D d.size e ∧ (∃ u, HasType D [] t (.Sort u)) ∧ HasType D [] e t)) := do
      let ⟨a⟩ ← need (ClosedAt D d.size t) "scope of the type"
      let ⟨b⟩ ← need (ClosedAt D d.size e) "scope of the value"
      let ⟨u, c⟩ ← formation [] t
      let ⟨h⟩ ← verify [] e t
      return ⟨a, b, ⟨u, c⟩, h⟩
    -- Most need few steps. For the others, some are quick with the machine, and some without it but with more steps.
    let rec go : List (Bool × Nat) → Memo D → Except Stop _ × Memo D
      | [], m => (.error .late, m)
      | (machine, times) :: turns, m =>
        -- What wasn't recognized may only have run out of steps.
        let quick := m.quick.filter (fun _ => Option.isSome)
        let words := m.words.filter (fun _ => Option.isSome)
        let ops := m.ops.filter (fun _ => Option.isSome)
        let m := { steps := times * budget.steps, closed := m.closed, older := m.older, types := m.types, quick, words, ops, plain := !machine }
        match work.run.run m with
        | (.error .late, m) => go turns m
        | (.error (.refused why), m) => if machine then go turns m else (.error (.refused why), m)
        | r => r
    let (p, memo) := go ((false, 1) :: budget.turns) { steps := 0, closed := c.params k, older := older k }
    (p.map fun ⟨p⟩ => ⟨fun h => let ⟨a, b, ⟨_, c⟩, e⟩ := p; Dev.good_push (.defn r h a b c e)⟩, some ⟨k, memo⟩)
  | x => (block budget d c x, none)
where block (budget : Budget) (d : Dev) (c : Tidy d.signature) : (x : Decl) → Except Stop (PLift (d.Good → (d.add x).Good))
  | .defn .. => throw (.refused "not a data type")
  | .ind k b => do
    let ⟨t⟩ ← checkInd budget (c.params k) d.size k b
    return ⟨fun h => Dev.good_append (.ind h t)⟩
  | .struct k b => do
    let some ⟨_, s⟩ := shape b | throw (.refused "not a structure")
    let ⟨t⟩ ← checkInd budget (c.params k) d.size k b
    return ⟨fun h => Dev.good_append (.struct h t s)⟩
  | .coind k b => do
    let ⟨t⟩ ← checkCo budget (c.params k) d.size k b
    return ⟨fun h => Dev.good_append (.coind h t)⟩

/-- So a file is good if each of its declarations was accepted, in whatever order. -/
theorem good_all (ds : List Decl) (each : ∀ i, (h : i < ds.length) →
      ((ds.take i).foldl Dev.add #[]).Good → (((ds.take i).foldl Dev.add #[]).add ds[i]).Good) :
    (ds.foldl Dev.add #[]).Good := by
  have (n : Nat) (le : n ≤ ds.length) : ((ds.take n).foldl Dev.add #[]).Good := by
    induction n with
    | zero => exact Dev.good_empty
    | succ n ih =>
      rw [List.take_succ_eq_append_getElem le, List.foldl_append]
      exact each n le (ih (Nat.le_of_lt le))
  simpa using this ds.length (Nat.le_refl _)

/-! ## One run

A run goes through the declarations `ds` of a file. `stage ds n` is what there is after `n` of them. A fact that was found there
also holds later, so it is kept for the declarations that follow. -/

def stage (ds : Array Decl) (n : Nat) : Dev := (ds.toList.take n).foldl Dev.add #[]

theorem stage_succ {ds : Array Decl} {n : Nat} (h : n < ds.size) : stage ds (n+1) = (stage ds n).add ds[n] := by
  rw [stage, List.take_succ_eq_append_getElem (by simpa using h), List.foldl_append]; rfl

theorem Dev.add_get (d : Dev) (x : Decl) {i : Nat} (h : i < d.size) : (d.add x)[i]? = d[i]? := by
  cases x <;> simp only [Dev.add]
  · rw [Array.getElem?_push, if_neg (by omega)]
  all_goals rw [Array.getElem?_append, if_pos h]

theorem Dev.grows {d e : Dev} (h : ∀ i < d.size, e[i]? = d[i]?) {k l : Nat} (u : k ≤ l) : Grows (d.signature.params k) (e.signature.params l) := by
  have old {i n} (a : (d.signature.params k).arity i = some n) : e[i]? = d[i]? := by
    refine h i (Nat.lt_of_not_le fun l => ?_)
    simp [Signature.params, Dev.signature, Array.getElem?_eq_none l] at a
  constructor
  · exact u
  · intro i n a; rw [← a]; simp only [Signature.params, Dev.signature, old a]
  all_goals intro i n a; simp only [Signature.params, Dev.signature, old a]

theorem stage_grows (ds : Array Decl) {n m k l : Nat} (h : n ≤ m) (u : k ≤ l) : Grows ((stage ds n).signature.params k) ((stage ds m).signature.params l) := by
  apply Dev.grows _ u
  induction h with
  | refl => intros; rfl
  | step le ih =>
    rename_i m
    intro i lt
    by_cases r : m < ds.size
    · have eq := ih i lt
      have : i < (stage ds m).size := by
        refine Nat.lt_of_not_le fun l => ?_
        rw [Array.getElem?_eq_none l, eq_comm, Array.getElem?_eq_none_iff] at eq
        omega
      rw [stage_succ r, Dev.add_get _ _ this, eq]
    · rw [show stage ds (m+1) = stage ds m by simp only [stage]; rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]]
      exact ih i lt

/-- A fact from after `n` declarations, with `k` universes. -/
structure Fact (ds : Array Decl) (T : Signature → Type) where
  (n k : Nat)
  is : T ((stage ds n).signature.params k)

structure Store (ds : Array Decl) where
  calls : DHashMap (Ctx × Expr × Expr) fun k => Fact ds fun D => Machine.Call D k.1 k.2.1 k.2.2 := {}
  fns : DHashMap (Ctx × Expr) fun k => Fact ds fun D => Machine.Fn D k.1 k.2 := {}
  reds : DHashMap (Ctx × Expr × Expr × Level) fun k => Fact ds fun D => Machine.Red D k.1 k.2.1 k.2.2.1 k.2.2.2 := {}

def Store.older {ds : Array Decl} (s : Store ds) (n k : Nat) : Older ((stage ds n).signature.params k) where
  call key := do let f ← s.calls.get? key; if h : f.n ≤ n ∧ f.k ≤ k then some (f.is.grow (stage_grows ds h.1 h.2)) else none
  fn key := do let f ← s.fns.get? key; if h : f.n ≤ n ∧ f.k ≤ k then some (f.is.grow (stage_grows ds h.1 h.2)) else none
  red key := do let f ← s.reds.get? key; if h : f.n ≤ n ∧ f.k ≤ k then some (f.is.grow (stage_grows ds h.1 h.2)) else none

def Store.keep {ds : Array Decl} (s : Store ds) (n : Nat) : Gained (stage ds n) → Store ds
  | none => s
  | some ⟨k, m⟩ =>
    let ⟨calls, fns, reds⟩ := s
    { calls := m.calls.fold (fun s key f => s.insertIfNew key ⟨n, k, f⟩) calls
      fns := m.fns.fold (fun s key f => s.insertIfNew key ⟨n, k, f⟩) fns
      reds := m.reds.fold (fun s key f => match f with | some f => s.insertIfNew key ⟨n, k, f⟩ | none => s) reds }

/-- Where a run is. -/
structure Run (ds : Array Decl) where
  n : Nat := 0
  dev : Dev := #[]
  at' : dev = stage ds n
  tidy : Tidy dev.signature
  store : Store ds := {}

def Run.start (ds : Array Decl) : Run ds := { n := 0, dev := #[], at' := rfl, tidy := some ⟨closed_empty⟩ }

/-- Check the next declaration, and keep what was found out. -/
def Run.check {ds : Array Decl} (r : Run ds) (budget : Budget) (h : r.n < ds.size) : Except Stop (PLift (r.dev.Good → (r.dev.add ds[r.n]).Good)) × Run ds :=
  let ⟨n, dev, at', tidy, store⟩ := r
  let (result, gained) := accept budget dev tidy (fun k => at' ▸ store.older n k) ds[n]
  (result, ⟨n, dev, at', tidy, store.keep n (at' ▸ gained)⟩)

def Run.next {ds : Array Decl} (r : Run ds) (h : r.n < ds.size) : Run ds :=
  let ⟨n, dev, at', tidy, store⟩ := r
  let tidy := tidy.add ds[n]
  ⟨n+1, dev.add ds[n], (congrArg (Dev.add · ds[n]) at').trans (stage_succ h).symm, tidy, store⟩

/-! ## Examples -/

private def says (ds : List Decl) : Bool := go #[] (some ⟨closed_empty⟩) ds where
  go (d : Dev) (c : Tidy d.signature) : List Decl → Bool
    | [] => c.isSome
    | x :: xs => match (do let x ← x.fill { steps := 10000 } d c; let _ ← (accept { steps := 10000 } d c (x := x)).1; return x : Except Stop Decl) with
      | .ok x => go (d.add x) (c.add x) xs
      | .error _ => false

private def plain (ts : List Expr) : List Field := ts.map fun t => (.Plain t, .zero)

/-- `Bool`, `false`, `true` and the recursor are the globals 0 to 3. -/
private def bool : Decl := .ind 0 ⟨[], [⟨[], .zero, [⟨[], []⟩, ⟨[], []⟩]⟩]⟩

private def isTrue (e : Expr) : Expr := .Id (.Const 0 []) e (.Const 2 [])
private def not' (e : Expr) : Expr :=
  apps (.Const 3 [.zero]) [.Lam (.Const 0 []) (.Const 0 []), .Const 2 [], .Const 1 [], e]
private def trivially : Expr := .Refl (.Const 0 []) (.Const 2 [])

#guard says [bool, .defn 0 (isTrue (not' (.Const 1 []))) trivially false]
#guard !says [bool, .defn 0 (isTrue (not' (.Const 2 []))) trivially false]
-- A theorem doesn't unfold.
#guard says [bool, .defn 0 (.Const 0 []) (.Const 2 []) true, .defn 0 (isTrue (.Const 4 [])) trivially false]
#guard !says [bool, .defn 0 (.Const 0 []) (.Const 2 []) false, .defn 0 (isTrue (.Const 4 [])) trivially false]
-- A constructor that takes a function from its own type.
#guard says [.ind 0 ⟨[], [⟨[], .zero, [⟨[(.Rec 0 [.Nat] [], .zero)], []⟩]⟩]⟩]
#guard !says [.ind 0 ⟨[], [⟨[], .zero, [⟨plain [.Pi (.Const 0 []) .Nat], []⟩]⟩]⟩]
-- A field that is larger than the sort of its type.
#guard says [.ind 0 ⟨[], [⟨[], .constant 1, [⟨plain [.Sort .zero], []⟩]⟩]⟩]
#guard !says [.ind 0 ⟨[], [⟨[], .zero, [⟨plain [.Sort .zero], []⟩]⟩]⟩]
-- η: two terms of a structure without fields are equal, but not two of the same type as an `ind`.
private def one : IndBlock := ⟨[], [⟨[], .zero, [⟨[], []⟩]⟩]⟩
private def eta : Decl := .defn 0
  (.Pi (.Const 0 []) (.Pi (.Const 0 []) (.Id (.Const 0 []) (.Var 0) (.Var 1))))
  (.Lam (.Const 0 []) (.Lam (.Const 0 []) (.Refl (.Const 0 []) (.Var 0)))) false
#guard says [.struct 0 one, eta]
#guard !says [.ind 0 one, eta]
-- η where the type of the second field mentions the first: `x.0 = (mk x.0 x.1).0`, and then `x = mk x.0 x.1`. The first
-- question leads to the second and back to itself, and that no isn't an answer to the second.
private def two : IndBlock :=
  ⟨[], [⟨[], .zero, [⟨plain [.Nat, .ElimNat (.Lam .Nat (.Sort .zero)) .Nat (.Lam .Nat (.Lam (.Sort .zero) .Nat)) (.Var 0)], []⟩]⟩]⟩
private def again : Decl :=
  let x := .Var 0
  let made := apps (.Const 1 []) [.App (.Const 2 []) x, .App (.Const 3 []) x]
  let first := .Id .Nat (.App (.Const 2 []) x) (.App (.Const 2 []) made)
  let all := .Sigma first ((Expr.Id (.Const 0 []) x made).shift 1 0)
  .defn 0 (.Pi (.Const 0 []) all)
    (.Lam (.Const 0 []) (.Pair all (.Refl .Nat (.App (.Const 2 []) x)) (.Refl (.Const 0 []) x))) false
#guard says [.struct 0 two, again]
#guard !says [.ind 0 two, again]
-- A declaration can't use itself.
#guard !says [.defn 0 (.Empty .zero) (.Const 0 []) true]

end K1.Checker
