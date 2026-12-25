import K1.Thin
import K1.Grow
import Std.Data.DHashMap
import Std.Data.HashSet

/-! A checker for the rules in `Typing.lean`, with data types. It is a program: `main` in
`Main.lean` reads declarations that `heather` wrote, and checks them.

**What is proved.** Each function returns its answer together with a proof that the rules give
it, so no answer can be wrong. `infer` returns a type and a derivation of it, and
`accept` returns that the new signature is `Checked`. The compiler erases the proofs.
**What isn't proved** is that it finds an answer when there is one: a refusal can be a gap in the search.

**How it searches.** Terms compute only as far as a question needs (`force`), and a definition
unfolds when nothing else is left (`whnf`). Each term on the way is typed again, since that
computation keeps types isn't proved for these rules. `Memo` makes that affordable: it keeps the type of each term
and the outcome of each comparison. -/

namespace K1.Checker

open Std

instance : Hashable Expr := ⟨Expr.key⟩

inductive Stop where
  /-- No derivation was found. -/
  | refused (why : String)
  /-- The steps were used up. -/
  | late

/-- What is known from earlier declarations. -/
structure Older (D : Signature) where
  call : (k : Ctx × Expr × Expr) → Option (Machine.Call D k.1 k.2.1 k.2.2) := fun _ => none
  fn : (k : Ctx × Expr) → Option (Machine.Fn D k.1 k.2) := fun _ => none
  red : (k : Ctx × Expr × Expr × Level) → Option (Machine.Red D k.1 k.2.1 k.2.2.1 k.2.2.2) := fun _ => none

/-- What is known already about the signature `D`. -/
structure Memo (D : Signature) where
  steps : Nat
  /-- With this, `short` may answer a question in a smaller context. -/
  closed : Option (PLift D.Closed) := none
  types : DHashMap (Ctx × Expr) fun k => { A // Direct D k.1 k.2 A } := {}
  heads : DHashMap (Ctx × Expr × Expr) fun k => { t // Conv D k.1 k.2.1 k.2.2 t } := {}
  forced : DHashMap (Ctx × Expr × Expr) fun k => { t // Conv D k.1 k.2.1 k.2.2 t } := {}
  same : DHashMap (Ctx × Expr × Expr × Expr) fun k => PLift (Conv D k.1 k.2.1 k.2.2.1 k.2.2.2) := {}
  /-- Comparisons that failed. -/
  apart : HashSet (Ctx × Expr × Expr × Expr) := {}
  /-- Those that `limited` has to take back. -/
  recent : List (Ctx × Expr × Expr × Expr) := []
  /-- Questions that wait for others, each with how many it waits below. Coming back to one of them is a no for now. -/
  asking : HashMap (Ctx × Expr × Expr × Expr) Nat := {}
  /-- The outermost of these that a no since then rests on. Such a no isn't remembered, since it can turn out to be a yes. -/
  rests : Option Nat := none
  /-- What is known about functions on numbers. -/
  quick : DHashMap Nat fun i => Option (Count.Quick D i) := {}
  /-- The word types, by their number. -/
  words : HashMap Nat (Option { P // Word.Words D P }) := {}
  /-- What is known about functions on words. The gate matters for `zip_with(Bool::and, x, y)`. -/
  ops : DHashMap (Word.Parts × Nat × Option Expr) fun k => Option (Word.Op D k.1 k.2.1 k.2.2) := {}
  /-- For the machine: what was computed, by its number, and what is known about places in definitions. -/
  done : HashMap Nat (Machine.Done D) := {}
  calls : DHashMap (Ctx × Expr × Expr) fun k => Machine.Call D k.1 k.2.1 k.2.2 := {}
  fns : DHashMap (Ctx × Expr) fun k => Machine.Fn D k.1 k.2 := {}
  full : HashMap Nat (Machine.Full D) := {}
  /-- The values of closed terms. A table is computed once, and each of its entries too. -/
  closedDone : HashMap Expr (Machine.Done D) := {}
  /-- Without the machine. -/
  plain : Bool := false
  plainTypes : DHashMap (Ctx × Expr × Level) fun k => { B // Conv D k.1 (.Sort k.2.2) k.2.1 B } := {}
  /-- Places that were made without variables. What is computed for them holds under all variables. -/
  born : HashMap Nat ((c : Machine.Clo) × PLift (Machine.Good D [] c)) := {}
  older : Older D := {}
  next : Nat := 0
  reds : DHashMap (Ctx × Expr × Expr × Level) fun k => Option (Machine.Red D k.1 k.2.1 k.2.2.1 k.2.2.2) := {}

/-- Two equal terms with their type. -/
structure Equal (D : Signature) (G : Ctx) where
  type : Expr
  left : Expr
  right : Expr
  same : Conv D G type left right

/-- A failure keeps the memo. -/
abbrev M (D : Signature) := ExceptT Stop (StateM (Memo D))

variable {D : Signature}

instance {α : Type} : Inhabited (M D α) := ⟨throw .late⟩

def refuse {α : Type} (why : String) : M D α := throw (.refused why)

/-- `none` if there is no derivation. -/
def attempt {α : Type} (x : M D α) : M D (Option α) :=
  tryCatch (some <$> x) fun
    | .refused _ => return none
    | .late => throw .late

/-- Nothing if this fails or takes more than `n` steps. -/
def limited {α : Type} (n : Nat) (x : M D α) : M D (Option α) := do
  -- To hold on to the whole state would copy every table at its next change.
  let steps := (← get).steps
  let recent := (← get).recent
  let rests := (← get).rests
  modify fun m => { m with steps := min n m.steps, recent := [] }
  let r ← tryCatch (some <$> x) fun _ => return none
  modify fun m => { m with steps := steps - (min n steps - m.steps), apart := m.recent.foldl .erase m.apart, recent, rests }
  return r

/-- What recognizes a function goes by how a term looks after some steps. The machine would write it in another way. -/
def plainly {α : Type} (x : M D α) : M D (Option α) := do
  let plain := (← get).plain
  let heads := (← get).heads
  modify fun m => { m with plain := true, heads := {} }
  let r ← limited 10000 x
  modify fun m => { m with plain, heads }
  return r

/-- Try `x` for a while, then `y`, and then `x` to the end. -/
def guess {α : Type} (x y : M D α) : M D α := do
  if (← get).plain then
    if let some r ← attempt x then return r
    return ← y
  if let some r ← limited 3000 x then return r
  if let some r ← attempt y then return r
  x

/-- Whether a constructor or a literal is at the head. -/
def built (D : Signature) (e : Expr) : Bool :=
  match e with
  | .NatLit _ | .Zero | .Succ _ => true
  | e => match e.spine.1 with
    | .Const i ls => (D.bodyAt i ls).isNone && (D.target i).isNone && !((D.typeAt i ls) matches .Sort _)
    | _ => false

/-- A term without variables. -/
def fixed (e : Expr) : M D (PLift (Count.Fixed e)) :=
  if h : e.looseBvars = 0 then return ⟨Count.fixed h⟩ else refuse "a variable"

def tick : M D _root_.Unit := do
  if (← get).steps = 0 then throw .late
  modify fun m => { m with steps := m.steps - 1 }

instance (D : Signature) (u : Level) : Decidable (Valid D u) := by
  unfold Valid Level.Canonical
  infer_instance

instance (D : Signature) (i : Nat) (ls : List Level) : Decidable (InstanceOf D i ls) := by
  unfold InstanceOf
  infer_instance

/-- The smaller context for a question about the variables `m`, if there is one. -/
def short (G : Ctx) (m : Nat) : M D (Option (PLift D.Closed × Thin G m)) := do
  let some c := (← get).closed | return none
  return (thin? G m).map (c, ·)

/-! ## One step of computation -/

/-- Any step at the head except to unfold a definition. -/
def contract (D : Signature) : (e : Expr) → Option { t // Step D e t }
  | .App (.Lam _ b) x => some ⟨b.subst [x], .beta⟩
  | .App f a =>
    match eq : f.spine with
    | (.Const i ls, args) =>
      if h : InstanceOf D i ls ∧ D.target i = some args.length then
        match body : D.bodyAt i ls, rule : D.rule i ls args a with
        | none, some b => some ⟨b, .rule h.1 body h.2 (by have := apps_spine f; rw [eq] at this; exact this.symm) rule⟩
        | _, _ => none
      else none
    | _ => none
  | .Fst (.Pair _ a _) => some ⟨a, .fst⟩
  | .Snd (.Pair _ _ b) => some ⟨b, .snd⟩
  | .J _ b (.Refl ..) => some ⟨b, .j⟩
  | .ElimSquash _ b (.MkSquash _ x) => some ⟨.App b x, .squash⟩
  | .UnsquashEmpty (.MkSquash _ x) => some ⟨x, .unpack⟩
  | .ElimNat _ b _ .Zero => some ⟨b, .zero⟩
  | .ElimNat _ b _ (.NatLit 0) => some ⟨b, .litZero⟩
  | .ElimNat m b s (.Succ n) => some ⟨.App (.App s n) (.ElimNat m b s n), .succ⟩
  | .ElimNat m b s (.NatLit (n+1)) => some ⟨.App (.App s (.NatLit n)) (.ElimNat m b s (.NatLit n)), .litSucc⟩
  | _ => none

/-- The definition at the head of an application. -/
def head : Expr → Option Nat
  | .Const i _ => some i
  | .App f _ => head f
  | _ => none

def unfold? (D : Signature) : (e : Expr) → Option { t // Step D e t }
  | .Const i ls =>
    if h : InstanceOf D i ls then
      match eq : D.bodyAt i ls with
      | some t => some ⟨t, .delta h eq⟩
      | none => none
    else none
  | .App f a => (unfold? D f).map fun ⟨g, h⟩ => ⟨.App g a, .appFn h⟩
  | _ => none

/-- Whether `App f a` computes once `a` has a constructor at its head. -/
def waits (D : Signature) (f : Expr) : Bool :=
  match f.spine with
  | (.Const i _, args) => D.target i == some args.length
  | _ => false

/-! ## Functions on numbers

`Count.lean` has a theorem for each kind of function. These find out whether its equations hold. The terms in them that are read
off are only guesses. -/

/-- What they need from the checker. -/
structure Tools (D : Signature) where
  same : ∀ (G : Ctx) (T a b : Expr), M D (PLift (Conv D G T a b))
  verify : ∀ (G : Ctx) (e A : Expr), M D (PLift (HasType D G e A))
  value : Ctx → (T e : Expr) → M D Expr
  /-- The value after the first definition is unfolded, where the next one stops it. -/
  opened : Ctx → (T e : Expr) → M D Expr
  typeOf : Expr → M D Expr
  quick : ∀ i, M D (Option (Count.Quick D i))

instance : Inhabited (Tools D) := ⟨fun _ _ _ _ => default, fun _ _ _ => default, fun _ _ _ => default, fun _ _ _ => default, fun _ => default, fun _ => default⟩

namespace Tools
open Count (Law Two One Quick Fixed X Y call fixed_nat fixed_const)
variable (t : Tools D) (c : D.Closed) (i : Nat)

private abbrev unknown : Ctx := .replicate 2 .Nat
private abbrev self := Expr.Const i []

def law (A l r : Expr) : M D (PLift (Law D A l r)) := t.same _ A l r

def closed (e A : Expr) : M D (PLift (∀ G, HasType D G e A)) := do
  let ⟨fe⟩ ← fixed e
  let ⟨fA⟩ ← fixed A
  let ⟨h⟩ ← t.verify [] e A
  return ⟨fun _ => Count.everywhere c fe fA h⟩

def add (f : Two D (self i) .Nat) : M D (Quick D i) := do
  let ⟨z⟩ ← t.law .Nat (call (self i) .Zero Y) Y
  let ⟨s⟩ ← t.law .Nat (call (self i) (.Succ X) Y) (.Succ (call (self i) X Y))
  return .add f (Count.add c f z s)

def sub (f : Two D (self i) .Nat) : M D (Quick D i) := do
  let ⟨z⟩ ← t.law .Nat (call (self i) X .Zero) X
  let ⟨zs⟩ ← t.law .Nat (call (self i) .Zero (.Succ Y)) .Zero
  let ⟨ss⟩ ← t.law .Nat (call (self i) (.Succ X) (.Succ Y)) (call (self i) X Y)
  return .other _ _ fixed_nat f (Count.sub c f z zs ss)

def mul (f : Two D (self i) .Nat) : M D (Quick D i) := do
  let ⟨z⟩ ← t.law .Nat (call (self i) .Zero Y) .Zero
  let .App (.App (.Const g []) _) _ ← t.opened unknown .Nat (call (self i) (.Succ X) Y) | refuse "not a product"
  let some (.add tg sum) ← t.quick g | refuse "not a sum"
  let ⟨s⟩ ← t.law .Nat (call (self i) (.Succ X) Y) (call (.Const g []) Y (call (self i) X Y))
  return .mul f (Count.mul c f tg (fixed_const g []) sum z s)

def pow (f : Two D (self i) .Nat) : M D (Quick D i) := do
  let ⟨z⟩ ← t.law .Nat (call (self i) X .Zero) (.Succ .Zero)
  let .App (.App (.Const g []) _) _ ← t.opened unknown .Nat (call (self i) X (.Succ Y)) | refuse "not a power"
  let some (.mul tg product) ← t.quick g | refuse "not a product"
  let ⟨s⟩ ← t.law .Nat (call (self i) X (.Succ Y)) (call (.Const g []) (call (self i) X Y) X)
  return .pow f (Count.pow c f tg (fixed_const g []) product z s)

variable (R : Expr) (hR : Fixed R)
include hR

def leb (f : Two D (self i) R) : M D (Quick D i) := do
  let T ← t.value unknown R (call (self i) .Zero Y)
  let F ← t.value unknown R (call (self i) (.Succ X) .Zero)
  let ⟨hT⟩ ← fixed T
  let ⟨hF⟩ ← fixed F
  let ⟨z⟩ ← t.law R (call (self i) .Zero Y) T
  let ⟨sz⟩ ← t.law R (call (self i) (.Succ X) .Zero) F
  let ⟨ss⟩ ← t.law R (call (self i) (.Succ X) (.Succ Y)) (call (self i) X Y)
  return .leb R T F hR hT hF f (Count.leb c hR hT hF f z sz ss)

def equal (f : Two D (self i) R) : M D (Quick D i) := do
  let T ← t.value unknown R (call (self i) .Zero .Zero)
  let F ← t.value unknown R (call (self i) .Zero (.Succ Y))
  let ⟨hT⟩ ← fixed T
  let ⟨hF⟩ ← fixed F
  let ⟨zz⟩ ← t.law R (call (self i) .Zero .Zero) T
  let ⟨zs⟩ ← t.law R (call (self i) .Zero (.Succ Y)) F
  let ⟨sz⟩ ← t.law R (call (self i) (.Succ X) .Zero) F
  let ⟨ss⟩ ← t.law R (call (self i) (.Succ X) (.Succ Y)) (call (self i) X Y)
  return .other _ _ hR f (Count.same c hR hT hF f zz zs sz ss)

def divmod (f : Two D (self i) R) : M D (Quick D i) := do
  let .App (.App P _) _ ← t.value unknown R (call (self i) .Zero Y) | refuse "not a pair"
  let ⟨hP⟩ ← fixed P
  let ⟨tP⟩ ← t.closed c P (.Pi .Nat (.Pi .Nat R))
  let ⟨z⟩ ← t.law R (call (self i) .Zero Y) (call P .Zero .Zero)
  let ⟨sz⟩ ← t.law R (call (self i) (.Succ X) .Zero) (call P .Zero (.Succ X))
  let .App (.App K _) _ ← t.opened unknown R (call (self i) (.Succ X) (.Succ Y)) | refuse "not a division"
  let ⟨hK⟩ ← fixed K
  let ⟨tK⟩ ← t.closed c K (.Pi .Nat (.Pi R R))
  let ⟨ss⟩ ← t.law R (call (self i) (.Succ X) (.Succ Y)) (call K Y (call (self i) X (.Succ Y)))
  let .App (.App (.App S (.App (.App (.Const g []) _) _)) _) _ ←
    t.opened (.replicate 3 .Nat) R (call K (.Var 2) (call P (.Var 1) (.Var 0))) | refuse "not a division"
  let some (.leb B T F _ hT hF _ le) ← t.quick g | refuse "not a comparison"
  let ⟨hS⟩ ← fixed S
  let ⟨tS⟩ ← t.closed c S (.Pi B (.Pi R (.Pi R R)))
  let ⟨k⟩ ← t.same _ _ _ _
  let ⟨yes⟩ ← t.law R (.App (call S T (call P (.Succ X) .Zero)) (call P X (.Succ Y))) (call P (.Succ X) .Zero)
  let ⟨no⟩ ← t.law R (.App (call S F (call P (.Succ X) .Zero)) (call P X (.Succ Y))) (call P X (.Succ Y))
  return .other _ _ hR f (Count.divmod c hR hP hK hS (fixed_const g []) hT hF f tP tK tS le z sz ss k yes no)

def digit (f : One D (self i) R) : M D (Quick D i) := do
  let .App (.App P _) F ← t.value unknown R (.App (self i) .Zero) | refuse "not a pair"
  let .App K _ ← t.opened unknown R (.App (self i) (.Succ X)) | refuse "not a step"
  let .App _ T ← t.value unknown R (.App K (call P X F)) | refuse "not a pair"
  let B ← t.typeOf F
  let ⟨hP⟩ ← fixed P
  let ⟨hK⟩ ← fixed K
  let ⟨hT⟩ ← fixed T
  let ⟨hF⟩ ← fixed F
  let ⟨hB⟩ ← fixed B
  let ⟨tP⟩ ← t.closed c P (.Pi .Nat (.Pi B R))
  let ⟨tK⟩ ← t.closed c K (.Pi R R)
  let ⟨tF⟩ ← t.closed c F B
  let ⟨z⟩ ← t.law R (.App (self i) .Zero) (call P .Zero F)
  let ⟨s⟩ ← t.law R (.App (self i) (.Succ X)) (.App K (.App (self i) X))
  let ⟨even⟩ ← t.law R (.App K (call P X F)) (call P X T)
  let ⟨odd⟩ ← t.law R (.App K (call P X T)) (call P (.Succ X) F)
  return .digit R P T F hR hP f fun _ => Count.digit c hR hB hP hK hT hF f tP tK tF z s even odd
omit hR

/-- The first that works. -/
def first {α : Type} : List (M D α) → M D α
  | [] => refuse "none of these"
  | x :: xs => do
    if let some r ← attempt x then return r
    first xs

def recognize (h : InstanceOf D i []) : M D (Quick D i) := do
  match eq : D.typeAt i [] with
  | .Pi .Nat (.Pi .Nat .Nat) =>
    let f : Two D (self i) .Nat := fun _ => eq ▸ .direct (.const h)
    first [t.add c i f, t.sub c i f, t.mul c i f, t.pow c i f]
  | .Pi .Nat (.Pi .Nat R) =>
    let ⟨hR⟩ ← fixed R
    let f : Two D (self i) R := fun _ => eq ▸ .direct (.const h)
    first [t.leb c i R hR f, t.equal c i R hR f, t.divmod c i R hR f]
  | .Pi .Nat R =>
    let ⟨hR⟩ ← fixed R
    t.digit c i R hR fun _ => eq ▸ .direct (.const h)
  | _ => refuse "not a function on numbers"

/-! ## Functions on words

`Word.lean` has a theorem for each kind of function. -/

section
open Word (Parts Words Op)
open Word.Words (K A B call4)
variable {P : Parts}

/-- Whether the definition `i` has the type `T`. -/
def constant (i : Nat) (T : Expr) : M D (PLift (∀ G, HasType D G (.Const i []) T)) :=
  if h : InstanceOf D i [] ∧ D.typeAt i [] = T then return ⟨fun _ => h.2 ▸ .direct (.const h.1)⟩ else refuse "another type"

/-- An equation without variables. -/
def always (T l r : Expr) : M D (PLift (∀ G, Conv D G T l r)) := do
  let ⟨fT⟩ ← fixed T
  let ⟨fl⟩ ← fixed l
  let ⟨fr⟩ ← fixed r
  let ⟨h⟩ ← t.same [] T l r
  return ⟨fun _ => Word.anywhere c fT fl fr h⟩

/-- For both bits. -/
def each {p : Bool → Prop} (f : ∀ v, M D (PLift (p v))) : M D (PLift (∀ v, p v)) := do
  let ⟨no⟩ ← f false
  let ⟨yes⟩ ← f true
  return ⟨fun | false => no | true => yes⟩

/-- `ofNat` for the word type `w`: the first definition after it that has the right type. -/
def findOf (w : Nat) : Option Nat :=
  (List.range 300).map (w + 3 + ·) |>.find? fun o => D.arity o == some 0 && (D.bodyAt o []).isSome && Word.shape? (D.typeAt o []) == some (.of, w)

/-- Recognize a chain of bits. -/
def wordType (w : Nat) : M D { P // Words D P } := do
  let .Pi .Nat (.Pi (.Const b []) _) := D.typeAt (w+2) [] | refuse "not a chain of bits"
  let some o := findOf (D := D) w | refuse "no conversion from numbers"
  let P : Parts := ⟨w, b, o⟩
  let ⟨consTy⟩ ← constant (D := D) (w+2) (.Pi .Nat (.Pi P.B (.Pi (.App P.W (.Var 1)) (.App P.W (.Succ (.Var 2))))))
  let ⟨ofTy⟩ ← constant (D := D) o (.Pi .Nat (.Pi .Nat (.App P.W (.Var 1))))
  let .Pi .Nat (.Sort u) := D.typeAt w [] | refuse "not a family"
  let ⟨family⟩ ← constant (D := D) w (.Pi .Nat (.Sort u))
  let .Sort v := D.typeAt b [] | refuse "not a type"
  let ⟨bitTy⟩ ← constant (D := D) b (.Sort v)
  let ⟨bits⟩ ← each fun v => constant (D := D) (b + 1 + v.toNat) P.B
  let ⟨empty⟩ ← t.same (.replicate 1 .Nat) (P.T 0) (P.of (.NatLit 0) (.Var 0)) P.nil
  -- `cons x (O (d y)) (ofNat x (H (d y)))`
  let .App (.App (.App _ _) odd) (.App _ rest) ← t.value unknown (.App P.W (.Succ X)) (P.of (.Succ X) Y) | refuse "not a chain"
  let .App O (.App (.Const d []) _) ← t.value unknown P.B odd | refuse "not a bit of a half"
  let .App H _ ← t.value unknown .Nat rest | refuse "not a half"
  let some (.digit R C T F _ hC _ half) ← t.quick d | refuse "not a half"
  if eq : T = P.bit true ∧ F = P.bit false then
    let ⟨hO⟩ ← fixed O
    let ⟨hH⟩ ← fixed H
    let ⟨tO⟩ ← t.closed c O (.Pi R P.B)
    let ⟨tH⟩ ← t.closed c H (.Pi R .Nat)
    let ⟨l⟩ ← t.law (.App P.W (.Succ X)) (P.of (.Succ X) Y) (P.put X (.App O (.App (.Const d []) Y)) (P.of X (.App H (.App (.Const d []) Y))))
    let ⟨o⟩ ← each fun v => t.same unknown _ _ (P.bit v)
    let ⟨h⟩ ← each fun v => t.same unknown _ (.App H (call C X (P.bit v))) X
    return ⟨P, {
      closed := c, family := ⟨u, family⟩, bitTy := ⟨v, bitTy⟩, bits := fun G v => bits v G, consTy, ofTy
      empty := fun G a => Count.at_known c [a] empty
      first := Word.first_of c consTy ofTy hO hH hC tO tH (by simpa only [eq.1, eq.2] using half) l o h }⟩
  else refuse "other bits"

/-- A bit, if the term is one. -/
def bit (P : Parts) (e : Expr) (G : Ctx := .replicate 3 .Nat) : M D Bool := do
  match ← t.value G P.B e with
  | .Const j [] => if j = P.b + 1 then return false else if j = P.b + 2 then return true else refuse "not a bit"
  | _ => refuse "not a bit"

variable (W : Words D P)
include W

def toNat (f : ∀ G, HasType D G (self i) (.Pi .Nat (.Pi (.App P.W (.Var 0)) .Nat))) : M D (Op D P i g) := do
  let ⟨z⟩ ← t.always c .Nat (.App (.App (self i) (.NatLit 0)) P.nil) (.NatLit 0)
  let .App (.App (.Const s []) _) _ ← t.opened (.replicate 3 .Nat) .Nat (.App (.App (self i) (.Succ K)) (P.put K (P.bit false) (P.of K A)))
    | refuse "not a sum"
  let some (.add ts sum) ← t.quick s | refuse "not a sum"
  let ⟨s⟩ ← each fun v => t.same (.replicate 3 .Nat) _ _ (call (.Const s []) _ (.NatLit v.toNat))
  return .toNat (W.toNat (fixed_const i []) f (fixed_const _ []) ts sum z s)

def get (f : ∀ G, HasType D G (self i) (.Pi .Nat (.Pi (.App P.W (.Var 0)) (.Pi .Nat P.B)))) : M D (Op D P i g) := do
  let ⟨z⟩ ← t.same _ _ _ _
  let ⟨s0⟩ ← each fun _ => t.same _ _ _ _
  let ⟨s⟩ ← each fun _ => t.same _ _ _ _
  return .get (W.get (fixed_const i []) f z s0 s)

/-- What a function of two words and a carry does to one bit of each: the bit it gives, and the next carry. -/
def table (L : Expr) (i j v : Bool) : M D (Bool × Bool) := do
  let .App (.App _ x) rest ← t.value (.replicate 3 .Nat) (.App P.W (.Succ K))
      (call4 L (.Succ K) (P.put K (P.bit i) (P.of K A)) (P.put K (P.bit j) (P.of K B)) (P.bit v)) | refuse "not a chain"
  let x ← bit t P x
  let .App _ next := rest | return (x, false)
  let some next ← attempt (bit t P next) | return (x, false)
  return (x, next)

def scan (L : Expr) (hL : Fixed L) (tL : ∀ G, HasType D G L (.Pi .Nat P.Scan)) : M D { out : Bool → Nat → Nat → Nat → Nat // ∀ G n a b v,
    Conv D G (P.T n) (call4 L (.NatLit n) (P.num n a) (P.num n b) (P.bit v)) (P.num n (out v n a b)) } := do
  let ⟨z⟩ ← each fun v => t.always c (P.T 0) (call4 L (.NatLit 0) P.nil P.nil (P.bit v)) P.nil
  let mut rows := #[]
  for i in [false, true] do for j in [false, true] do for v in [false, true] do rows := rows.push (← table (P := P) t L i j v)
  let row (i j v : Bool) := rows.getD (4 * i.toNat + 2 * j.toNat + v.toNat) (false, false)
  let ⟨s⟩ ← each fun _ => each fun _ => each fun _ => t.same _ _ _ _
  return ⟨fun v n a b => Words.scanned (row · · · |>.1) (row · · · |>.2) n a b v, fun _ n a b v => W.scan hL tL _ _ (fun _ v => z v _) s n a b v⟩

/-- A function that has no carry, written as one that has. -/
def carried (P : Parts) (body : Expr) : Expr := .Lam .Nat (.Lam (.App P.W (.Var 0)) (.Lam (.App P.W (.Var 1)) (.Lam P.B body)))

def map : M D (Op D P i g) := do
  let L := carried P (.App (.App (self i) (.Var 3)) (.Var 2))
  let ⟨hL⟩ ← fixed L
  let ⟨tL⟩ ← t.closed c L (.Pi .Nat P.Scan)
  let ⟨link⟩ ← t.same (.replicate 3 .Nat) (.App P.W K) (.App (.App (self i) K) (P.of K A)) (call4 L K (P.of K A) (P.of K A) (P.bit false))
  let ⟨_, gives⟩ ← scan t c W L hL tL
  return .one _ (W.map (fixed_const i []) hL link gives)

def zip : M D (Op D P i g) := do
  let some g' := g | refuse "no gate"
  let L := carried P (call4 (self i) (.Var 3) g' (.Var 2) (.Var 1))
  let ⟨hg⟩ ← fixed g'
  let ⟨hL⟩ ← fixed L
  let ⟨tL⟩ ← t.closed c L (.Pi .Nat P.Scan)
  let ⟨link⟩ ← t.same (.replicate 3 .Nat) (.App P.W K) (call4 (self i) K g' (P.of K A) (P.of K B)) (call4 L K (P.of K A) (P.of K B) (P.bit false))
  let ⟨_, gives⟩ ← scan t c W L hL tL
  return .zip _ fun f G n a b h => by cases h; exact W.zip (fixed_const i []) hg hL link gives G n a b

def up (f : ∀ G, HasType D G (self i) (.Pi .Nat P.Map)) : M D (Op D P i g) := do
  let ⟨z⟩ ← t.always c (P.T 0) (.App (.App (self i) (.NatLit 0)) P.nil) P.nil
  let G := [.App P.W (.Succ (.Var 0)), .Nat]
  let .App (.App _ x) rest ← t.value G (.App P.W (.Succ (.Var 1))) (.App (.App (self i) (.Succ (.Var 1))) (.Var 0))
    | refuse "not a chain"
  let v ← bit t P x G
  let R := Expr.Lam .Nat (.Lam (.App P.W (.Succ (.Var 0))) rest)
  let ⟨hR⟩ ← fixed R
  let ⟨tR⟩ ← t.closed c R (.Pi .Nat (.Pi (.App P.W (.Succ (.Var 0))) (.App P.W (.Var 1))))
  let ⟨s⟩ ← t.same _ _ _ _
  let ⟨rz⟩ ← t.same _ _ _ _
  let ⟨rs⟩ ← each fun _ => t.same _ _ _ _
  return .one _ (W.up (v := v) (fixed_const i []) f hR tR z s rz rs)

def down (f : ∀ G, HasType D G (self i) (.Pi .Nat P.Map)) : M D (Op D P i g) := do
  let ⟨z⟩ ← t.always c (P.T 0) (.App (.App (self i) (.NatLit 0)) P.nil) P.nil
  let top (v : Bool) : M D Bool := do
    let .App (.App _ x) _ ← t.value [] (P.T' 0) (.App (.App (self i) (.Succ (.NatLit 0))) (P.put (.NatLit 0) (P.bit v) P.nil)) | refuse "not a chain"
    bit t P x
  let no ← top false
  let yes ← top true
  let ⟨one⟩ ← each fun v => t.always c (P.T' 0) (.App (.App (self i) (.Succ (.NatLit 0))) (P.put (.NatLit 0) (P.bit v) P.nil))
    (P.put (.NatLit 0) (P.bit (cond v yes no)) P.nil)
  let ⟨s⟩ ← each fun _ => each fun _ => t.same _ _ _ _
  return .one _ (W.down (top := fun v => cond v yes no) (fixed_const i []) f z (fun G v => one v G) s)

def operation (g : Option Expr) : M D (Op D P i g) := do
  match Word.shape? (D.typeAt i []) with
  | some (.toNat, _) => let ⟨f⟩ ← constant i _; toNat t c i W f
  | some (.get, _) => let ⟨f⟩ ← constant i _; get t i W f
  | some (.one, _) =>
    let ⟨f⟩ ← constant i _
    first [map t c i W, up t c i W f, down t c i W f]
  | some (.zip, _) => zip t c i W
  | some (.scan, _) =>
    let ⟨f⟩ ← constant i _
    let ⟨out, gives⟩ ← scan t c W (self i) (fixed_const i []) f
    return .scan out gives
  | _ => refuse "not a function on words"
end

end Tools

/-- The cell for an argument. A variable has one already. -/
def cell (cl : D.Closed) {H G : Ctx} {a Sa : Expr} {ua : Level} {s : Machine.Env} (ha : Machine.Good D H (.mk G a Sa ua s)) :
    M D { r : Nat × Machine.Clo // Machine.Result D H (.mk G a Sa ua s) r.2 } := do
  if let some r := Machine.entry ha then return r
  let n := (← get).next
  modify fun m => { m with next := n + 1 }
  if own : H = [] then modify fun m => { m with born := m.born.insert n ⟨_, ⟨own ▸ ha⟩⟩ }
  return ⟨(n, _), .refl cl ha⟩

/-- Whether the place `n` was made without variables, and is used under some now. -/
def without (H : Ctx) (n : Nat) (c : Machine.Clo) : M D (Option (PLift (Machine.Good D [] c))) := do
  if H.isEmpty then return none
  let some ⟨c', g⟩ := (← get).born.get? n | return none
  return if eq : c' = c then some ⟨eq ▸ g.down⟩ else none

/-- Whether a value can go in front of another context. -/
def loose {H K : Ctx} {t Tt : Expr} {ut : Level} {r : Machine.Env} (h : Machine.Good D H (.mk K t Tt ut r)) : Option (PLift (Machine.Loose D H K r t)) :=
  if l : r.size = K.length ∧ Machine.Tele K ∧ t.looseBvars ≤ K.length then some ⟨⟨h.fits, l.1, l.2.1, l.2.2⟩⟩ else none

/-! ## Types, values and comparisons -/

mutual

partial def infer (G : Ctx) (e : Expr) : M D { A // Direct D G e A } := do
  if let some r := (← get).types.get? (G, e) then return r
  let r ← if let some (⟨c⟩, t) ← short G e.free then do
      let ⟨_, h⟩ ← infer t.ctx (t.down e)
      pure ⟨_, t.typed c h⟩
    else do
      tick
      -- Very large terms take long. The machine is the better one for those.
      if e.size ≥ 65536 then modify fun m => { m with steps := m.steps - e.size / 65536 }
      synthesize G e
  modify fun m => { m with types := m.types.insert (G, e) r }
  return r

/-- A type of `e` that shows its head. -/
partial def view (G : Ctx) (e : Expr) : M D { A // HasType D G e A } := do
  let ⟨A, h⟩ ← infer G e
  match A with
  | .Sort _ | .Pi .. | .Sigma .. | .Nat | .Id .. => return ⟨_, .direct h⟩
  | A =>
    let ⟨_, hA⟩ ← formation G A
    let ⟨B, p⟩ ← whnf G _ A hA
    return ⟨B, .change h p⟩

partial def formation (G : Ctx) (A : Expr) : M D { u // HasType D G A (.Sort u) } := do
  let ⟨.Sort u, h⟩ ← view G A | refuse "not a type"
  return ⟨u, h⟩

partial def verify (G : Ctx) (e A : Expr) : M D (PLift (HasType D G e A)) := do
  let ⟨B, h⟩ ← infer G e
  if eq : B = A then return ⟨eq ▸ .direct h⟩
  let ⟨_, p⟩ ← sameType G B A
  return ⟨.change h p⟩

partial def synthesize (G : Ctx) (e : Expr) : M D { A // Direct D G e A } := do
  match e with
  | .Var i =>
    match eq : G[i]? with
    | some A => return ⟨A.shift (i+1) 0, .var eq⟩
    | none => refuse "a variable without a binder"
  | .Const i ls => if h : InstanceOf D i ls then return ⟨_, .const h⟩ else refuse s!"no such instance of {i}"
  | .Sort u => if h : Valid D u then return ⟨_, .sort h⟩ else refuse "level"
  | .Unit u => if h : Valid D u then return ⟨_, .unit h⟩ else refuse "level"
  | .Triv u => if h : Valid D u then return ⟨_, .triv h⟩ else refuse "level"
  | .Empty u => if h : Valid D u then return ⟨_, .empty h⟩ else refuse "level"
  | .SEmpty u => if h : Valid D u then return ⟨_, .sempty h⟩ else refuse "level"
  | .Pi A B =>
    let ⟨_, a⟩ ← formation G A
    let ⟨_, b⟩ ← formation (A :: G) B
    return ⟨_, .pi a b⟩
  | .Sigma A B =>
    let ⟨_, a⟩ ← formation G A
    let ⟨_, b⟩ ← formation (A :: G) B
    return ⟨_, .sigma a b⟩
  | .Lam A b =>
    let ⟨_, a⟩ ← formation G A
    let ⟨_, h⟩ ← infer (A :: G) b
    return ⟨_, .lam a (.direct h)⟩
  | .App f x =>
    let ⟨.Pi A _, hf⟩ ← view G f | refuse "not a function"
    let ⟨hx⟩ ← verify G x A
    return ⟨_, .app hf hx⟩
  | .Pair T x y =>
    let ⟨_, t⟩ ← formation G T
    let ⟨.Sigma A B, p⟩ ← whnf G _ T t | refuse "not a type of pairs"
    let ⟨a⟩ ← verify G x A
    let ⟨b⟩ ← verify G y (B.subst [x])
    return ⟨_, .pair t p a b⟩
  | .Fst p =>
    let ⟨.Sigma .., h⟩ ← view G p | refuse "not a pair"
    return ⟨_, .fst h⟩
  | .Snd p =>
    let ⟨.Sigma .., h⟩ ← view G p | refuse "not a pair"
    return ⟨_, .snd h⟩
  | .ElimEmpty m t =>
    let ⟨.Empty u, h⟩ ← view G t | refuse "not empty"
    let ⟨_, f⟩ ← formation (.Empty u :: G) (fresh m)
    return ⟨_, .elimEmpty h f⟩
  | .ElimSEmpty m t =>
    let ⟨.SEmpty u, h⟩ ← view G t | refuse "not empty"
    let ⟨_, f⟩ ← formation (.SEmpty u :: G) (fresh m)
    return ⟨_, .elimSEmpty h f⟩
  | .Id A x y =>
    let ⟨_, a⟩ ← formation G A
    let ⟨l⟩ ← verify G x A
    let ⟨r⟩ ← verify G y A
    return ⟨_, .id a l r⟩
  | .Refl A x =>
    let ⟨_, a⟩ ← formation G A
    let ⟨l⟩ ← verify G x A
    return ⟨_, .refl a l⟩
  | .J m b p =>
    let ⟨.Id A x _, h⟩ ← view G p | refuse "not an equality"
    let ⟨_, f⟩ ← formation (.Id (A.shift 1 0) (x.shift 1 0) (.Var 0) :: A :: G) (fresh (fresh m))
    let ⟨c⟩ ← verify G b (.App (.App m x) (.Refl A x))
    return ⟨_, .j h .intro f c⟩
  | .SEq A x y =>
    let ⟨_, a⟩ ← formation G A
    let ⟨l⟩ ← verify G x A
    let ⟨r⟩ ← verify G y A
    return ⟨_, .seq a l r⟩
  | .SRefl A x =>
    let ⟨_, a⟩ ← formation G A
    let ⟨l⟩ ← verify G x A
    return ⟨_, .srefl a l⟩
  | .Squash A =>
    let ⟨_, a⟩ ← formation G A
    return ⟨_, .squash a⟩
  | .MkSquash A x =>
    let ⟨_, a⟩ ← formation G A
    let ⟨l⟩ ← verify G x A
    return ⟨_, .mkSquash a l⟩
  | .ElimSquash m b p =>
    let ⟨.Squash A, h⟩ ← view G p | refuse "not squashed"
    let ⟨_, f⟩ ← formation (.Squash A :: G) (fresh m)
    let ⟨c⟩ ← verify G b (squashBranch A m)
    return ⟨_, .elimSquash h f c⟩
  | .UnsquashEmpty p =>
    let ⟨.Squash E, _⟩ ← view G p | refuse "not squashed"
    let ⟨_, hE⟩ ← formation G E
    let ⟨.Empty u, _⟩ ← whnf G _ E hE | refuse "not empty"
    let ⟨h'⟩ ← verify G p (.Squash (.Empty u))
    return ⟨_, .unsquashEmpty h'⟩
  | .Nat => return ⟨_, .nat⟩
  | .Zero => return ⟨_, .zero⟩
  | .NatLit _ => return ⟨_, .natLit⟩
  | .Succ n =>
    let ⟨h⟩ ← verify G n .Nat
    return ⟨_, .succ h⟩
  | .ElimNat m b s n =>
    let ⟨_, f⟩ ← formation (.Nat :: G) (fresh m)
    let ⟨z⟩ ← verify G b (.App m .Zero)
    let ⟨c⟩ ← verify G s (natStep m)
    let ⟨h⟩ ← verify G n .Nat
    return ⟨_, .elimNat f z c h⟩

/- The machine. `eval` computes a closure (`K1/Machine.lean`). Each step is one of the theorems there. -/

/-- Two types in the same universe. -/
partial def agree (H : Ctx) {u : Level} {X Y : Expr} (hX : HasType D H X (.Sort u)) (hY : HasType D H Y (.Sort u)) : M D (PLift (Conv D H (.Sort u) X Y)) := do
  if eq : X = Y then return ⟨eq ▸ .nil hX⟩
  same H (.Sort u) X Y hX hY

/-- A type without a redex at its head. It is the same wherever the type is used. -/
partial def settledType (G : Ctx) (A : Expr) (u : Level) (h : HasType D G A (.Sort u)) : M D { B // Conv D G (.Sort u) A B } := do
  unless A matches .App (.Lam ..) _ do return ⟨A, .nil h⟩
  if let some r := (← get).plainTypes.get? (G, A, u) then return r
  let r ← match contract D A with
    | none => pure ⟨A, .nil h⟩
    | some ⟨B, st⟩ => do
      let ⟨hB⟩ ← verify G B (.Sort u)
      let ⟨C, p⟩ ← settledType G B u hB
      pure ⟨C, .link h (.compute st) p⟩
  modify fun m => { m with plainTypes := m.plainTypes.insert (G, A, u) r }
  return r

/-- Whether two types agree where they are used. What a type doesn't depend on is dropped before it is filled in. -/
partial def agreeAt (cl : D.Closed) (H : Ctx) {G G' : Ctx} {s s' : Machine.Env} {u : Level} {A A' : Expr} (f : Machine.Fits D H G s) (h : HasType D G A (.Sort u))
    (f' : Machine.Fits D H G' s') (h' : HasType D G' A' (.Sort u)) : M D (PLift (Conv D H (.Sort u) (A.put s.read) (A'.put s'.read))) := do
  let ⟨_, p⟩ ← settledType G A u h
  let ⟨_, q⟩ ← settledType G' A' u h'
  have p := p.put cl f.puts
  have q := q.put cl f'.puts
  let ⟨r⟩ ← agree H p.right q.right
  return ⟨p.trans (r.trans q.symm)⟩

partial def callAt (G : Ctx) (f a : Expr) : M D (Machine.Call D G f a) := do
  if let some r := (← get).calls.get? (G, f, a) then return r
  if let some r := (← get).older.call (G, f, a) then
    modify fun m => { m with calls := m.calls.insert (G, f, a) r }
    return r
  let ⟨F, hF⟩ ← infer G f
  let ⟨uF, tF⟩ ← formation G F
  let ⟨P, p⟩ ← whnf G (.Sort uF) F tF
  match P, p with
  | .Pi A B, p =>
    let ⟨Sa, ha⟩ ← infer G a
    let ⟨ua, ta⟩ ← formation G Sa
    let ⟨tA⟩ ← verify G A (.Sort ua)
    let ⟨dom⟩ ← agree G ta tA
    let ⟨u, tB⟩ ← formation G (B.subst [a])
    let r : Machine.Call D G f a := ⟨F, A, B, Sa, uF, ua, u, hF, tF, p, ha, ta, dom, .app (.change hF p) (.change ha dom), tB⟩
    modify fun m => { m with calls := m.calls.insert (G, f, a) r }
    return r
  | _, _ => refuse "not a function"

partial def fnAt (G : Ctx) (e : Expr) : M D (Machine.Fn D G e) := do
  if let some r := (← get).fns.get? (G, e) then return r
  if let some r := (← get).older.fn (G, e) then
    modify fun m => { m with fns := m.fns.insert (G, e) r }
    return r
  let ⟨T, d⟩ ← infer G e
  let ⟨w, tT⟩ ← formation G T
  let ⟨.Pi A B, p⟩ ← whnf G (.Sort w) T tT | refuse "not a function"
  let ⟨ua, tA⟩ ← formation G A
  let ⟨u, tB⟩ ← formation (A :: G) B
  if eq : w = ua.max u then
    let r : Machine.Fn D G e := ⟨A, B, ua, u, ⟨T, d, eq ▸ p⟩, tA, tB⟩
    modify fun m => { m with fns := m.fns.insert (G, e) r }
    return r
  else refuse "another universe"

/-- One step from a term, whatever its variables stand for. -/
partial def redAt (G : Ctx) (e A : Expr) (u : Level) (hA : HasType D G A (.Sort u)) : M D (Option (Machine.Red D G e A u)) := do
  if let some r := (← get).reds.get? (G, e, A, u) then return r
  if let some r := (← get).older.red (G, e, A, u) then
    modify fun m => { m with reds := m.reds.insert (G, e, A, u) (some r) }
    return some r
  let r ← match (contract D e).orElse fun _ => unfold? D e with
    | none => pure none
    | some ⟨t, st⟩ => do
      let ⟨B, h⟩ ← infer G t
      let ⟨tB⟩ ← verify G B (.Sort u)
      let ⟨p⟩ ← agree G tB hA
      pure (some ⟨t, B, st, h, tB, p⟩)
  modify fun m => { m with reds := m.reds.insert (G, e, A, u) r }
  return r

/-- A closure for a term. -/
partial def closure (H G : Ctx) (e : Expr) (s : Machine.Env) (f : Machine.Fits D H G s) : M D { c : Machine.Clo // Machine.Good D H c ∧ ∃ A u, c = .mk G e A u s } := do
  let ⟨A, h⟩ ← infer G e
  let ⟨u, t⟩ ← formation G A
  return ⟨.mk G e A u s, .mk f h t, A, u, rfl⟩

/-- The value of a closure that has the number `n`. -/
partial def value (cl : D.Closed) (H : Ctx) (n : Nat) (c : Machine.Clo) (h : Machine.Good D H c) : M D { v // Machine.Result D H c v } := do
  if let some r := (← get).done.get? n then
    if eq : r.from' = c then
      if at' : r.ctx = H then return ⟨r.to, at' ▸ eq ▸ r.good⟩
      if at' : r.ctx = [] then return ⟨r.to, (at' ▸ eq ▸ r.good : Machine.Result D [] c r.to).up cl⟩
  if let some g ← without H n c then
    let ⟨v, p⟩ ← value cl [] n c g.down
    return ⟨v, p.up cl⟩
  let ⟨v, p⟩ ← eval cl H c h
  modify fun m => { m with done := m.done.insert n ⟨H, c, v, p⟩ }
  return ⟨v, p⟩

/-- Take a step that is known for the term, and go on. -/
partial def reduce (cl : D.Closed) (H : Ctx) (c : Machine.Clo) (h : Machine.Good D H c) : M D { v // Machine.Result D H c v } := do
  match c, h with
  | .mk G e A u s, h =>
    let ⟨tA⟩ : PLift (HasType D G A (.Sort u)) := ⟨match h with | .mk _ _ t => t⟩
    let some r ← redAt G e A u tA | return ⟨_, .refl cl h⟩
    let p := r.result cl h
    let ⟨v, q⟩ ← eval cl H _ p.good
    return ⟨v, p.trans cl q⟩

/-- A function on numbers or words that has a theorem. -/
partial def special (i : Nat) (ls : List Level) : M D (Option Nat) := do
  unless ls.isEmpty do return none
  match Word.shape? (D.typeAt i []) with
  | some (s, w) =>
    if (D.bodyAt i []).isNone || (← words w).isNone then return none
    return some (match s with | .of | .toNat | .one => 2 | .get => 3 | .zip | .scan => 4)
  | none =>
    match ← quick i with
    | some (.digit ..) => return some 1
    | some _ => return some 2
    | none => return none

partial def eval (cl : D.Closed) (H : Ctx) (c : Machine.Clo) (h : Machine.Good D H c) : M D { v // Machine.Result D H c v } := do
  unless c.ctx.isEmpty && (c.e matches .Const .. | .App ..) do return ← evalOnce cl H c h
  if let some r := (← get).closedDone.get? c.e then
    if eq : r.ctx = [] ∧ r.from' = c then return ⟨r.to, (eq.1 ▸ eq.2 ▸ r.good : Machine.Result D [] c r.to).up cl⟩
  match c, h with
  | .mk [] e A u s, h =>
    let ⟨v, p⟩ ← evalOnce cl [] _ h.own
    modify fun m => { m with closedDone := m.closedDone.insert e ⟨[], _, v, p⟩ }
    return ⟨v, p.up cl⟩
  | _, h => evalOnce cl H _ h

partial def evalOnce (cl : D.Closed) (H : Ctx) (c : Machine.Clo) (h : Machine.Good D H c) : M D { v // Machine.Result D H c v } := do
  tick
  match c, h with
  | .mk G e A u s, h =>
    have fits : Machine.Fits D H G s := h.fits
    match e, h with
    | .Var i, h =>
      match g : s.get? i with
      | some (x, n, c) =>
        if l : c.u = u then
          let r := Machine.look_up h g l
          let ⟨v, p⟩ ← value cl H n c r.good
          return ⟨v, r.trans cl p⟩
        else refuse "another universe"
      | none => return ⟨_, .refl cl h⟩
    | .Const i ls, h =>
      -- A constant leaves the context where it is used.
      if G != [] then
        if closed : (Expr.Const i ls).looseBvars = 0 ∧ A.looseBvars = 0 then
          let ⟨B, d⟩ ← infer [] (.Const i ls)
          if eq : B = A then
            let ⟨t⟩ ← verify [] A (.Sort u)
            have r := Machine.alone cl h closed.1 closed.2 (eq ▸ d) t
            let ⟨v, p⟩ ← eval cl H _ r.good
            return ⟨v, r.trans cl p⟩
      if (← special i ls).isSome then return ⟨_, .refl cl h⟩
      reduce cl H _ h
    | .App f a, h =>
      let k ← callAt G f a
      have h₀ := h
      if eq : A = k.B.subst [a] ∧ u = k.u then
        have h : Machine.Good D H (.mk G (.App f a) (k.B.subst [a]) k.u s) := eq.1 ▸ eq.2 ▸ h
        have good : Machine.Good D H (.mk G f k.F k.uF s) := .mk fits k.typeF k.sortF
        let ⟨⟨Gv, ev, Tv, uv, sv⟩, rf⟩ ← eval cl H _ good
        have ha : Machine.Good D H (.mk G a k.Sa k.ua s) := .mk fits k.typeA k.sortA
        let ⟨(n, c), ra⟩ ← cell cl ha
        -- A function that waits for a variable can have a type that does, too.
        let some q ← attempt (fnAt Gv ev) | return ⟨_, .refl cl h₀⟩
        if us : q.ua = k.ua ∧ q.u = k.u then
          have fv : Machine.Fits D H Gv sv := rf.good.fits
          have sortA : HasType D H (q.A.put sv.read) (.Sort k.ua) := us.1 ▸ ((Conv.nil q.sortA).put cl fv.puts).left
          have lc : c.u = k.ua := ra.level
          let ⟨types⟩ ← (match c, lc, ra.good with
            | .mk _ _ _ v _, lc, g => agreeAt cl H g.fits ((show v = k.ua from lc) ▸ g.sorted) fv (us.1 ▸ q.sortA) : M D (PLift (Conv D H (.Sort k.ua) c.type (q.A.put sv.read))))
          let ⟨x, dx, ex⟩ : { x : Thunk Expr // Direct D H x.get (q.A.put sv.read) ∧ Conv D H (q.A.put sv.read) x.get c.read } :=
            if eq : c.type = q.A.put sv.read then ⟨⟨fun _ => c.read⟩, eq ▸ ra.good.direct cl, .nil (.direct (eq ▸ ra.good.direct cl))⟩
            else ⟨⟨fun _ => .App (.Lam (q.A.put sv.read) (.Var 0)) c.read⟩, Machine.wrap (ra.good.direct cl) types⟩
          have fn : Machine.Fits D H (q.A :: Gv) (.cons x n c sv) := .cons fv ra.good dx ex (lc.symm ▸ types)
          have sortB : HasType D (q.A :: Gv) q.B (.Sort k.u) := us.2 ▸ q.sortB
          let ⟨out⟩ ← agreeAt cl H fn sortB fits k.sort
          have r := Machine.enter cl h good k.pi rf ha k.dom ra q.has.typed sortB types dx ex out
          let ⟨v, p⟩ ← applied cl H n ev sv r.good (us.1 ▸ us.2 ▸ q.has) (us.1 ▸ q.sortA) sortB
          return ⟨v, eq.1 ▸ eq.2 ▸ r.trans cl p⟩
        else refuse "another universe"
      else refuse "another type"
    | .Fst p, h =>
      let ⟨Sp, hp⟩ ← infer G p
      let ⟨up, tp⟩ ← formation G Sp
      let ⟨.Sigma A' B, pair⟩ ← whnf G _ Sp tp | refuse "not a pair"
      if eq : A' = A then
        have good : Machine.Good D H (.mk G p Sp up s) := .mk fits hp tp
        let ⟨⟨K, t, Tt, ut, r⟩, rt⟩ ← eval cl H _ good
        unless t matches .Pair .. do return ⟨_, .refl cl h⟩
        let ⟨T, d⟩ ← infer K (.Fst t)
        let ⟨dT⟩ ← verify K T (.Sort u)
        let ⟨out⟩ ← agreeAt cl H rt.good.fits dT fits h.sorted
        have r := Machine.graft_fst cl h good (eq ▸ pair) rt d dT out
        let ⟨v, p⟩ ← reduce cl H _ r.good
        return ⟨v, r.trans cl p⟩
      else refuse "another type"
    | .Snd p, h =>
      let ⟨Sp, hp⟩ ← infer G p
      let ⟨up, tp⟩ ← formation G Sp
      let ⟨.Sigma A' B, pair⟩ ← whnf G _ Sp tp | refuse "not a pair"
      if eq : A = B.subst [.Fst p] then
        have h₀ := h
        have h : Machine.Good D H (.mk G (.Snd p) (B.subst [.Fst p]) u s) := eq ▸ h
        have good : Machine.Good D H (.mk G p Sp up s) := .mk fits hp tp
        let ⟨⟨K, t, Tt, ut, r⟩, rt⟩ ← eval cl H _ good
        unless t matches .Pair .. do return ⟨_, .refl cl h₀⟩
        let ⟨T, d⟩ ← infer K (.Snd t)
        let ⟨dT⟩ ← verify K T (.Sort u)
        let ⟨out⟩ ← agreeAt cl H rt.good.fits dT fits h.sorted
        have r := Machine.graft_snd cl h good pair rt d dT out
        let ⟨v, p⟩ ← reduce cl H _ r.good
        return ⟨v, eq ▸ r.trans cl p⟩
      else refuse "another type"
    | .ElimNat (.Lam .Nat .Nat) b (.Lam .Nat (.Lam .Nat (.Succ (.Var 0)))) k, h =>
      let sum : M D (Option { v // Machine.Result D H (.mk G (.ElimNat Machine.plusM b Machine.plusZ k) A u s) v }) := do
        let some ⟨n, hk⟩ ← literal cl H fits k | return none
        let some ⟨j, hb⟩ ← literal cl H fits b | return none
        reading cl H _ h .Nat _ (Machine.plus (h.direct cl) hb hk)
      if let some r ← sum then return r
      recursion cl H fits h
    | .ElimNat .., h => recursion cl H fits h
    | .J m b k, h =>
      let ⟨Sk, hk⟩ ← infer G k
      let ⟨uk, tk⟩ ← formation G Sk
      let ⟨.Id Y y z, path⟩ ← whnf G _ Sk tk | refuse "not an equality"
      if eq : A = .App (.App m z) k then
        have h₀ := h
        have h : Machine.Good D H (.mk G (.J m b k) (.App (.App m z) k) u s) := eq ▸ h
        let ⟨_, tm⟩ ← infer G m
        let ⟨tb⟩ ← verify G b (.App (.App m y) (.Refl Y y))
        let ⟨_, scope⟩ ← formation (.Id (Y.shift 1 0) (y.shift 1 0) (.Var 0) :: Y :: G) (fresh (fresh m))
        have good : Machine.Good D H (.mk G k Sk uk s) := .mk fits hk tk
        let ⟨v, rt⟩ ← eval cl H _ good
        match v, rt with
        | .mk _ (.Refl Z w) _ _ r, rt =>
          let ⟨mid⟩ ← sameTerm H (.Sort u) (.App ((Expr.App m z).put s.read) ((Expr.Refl Z w).put r.read)) ((Expr.App (.App m z) k).put s.read)
          let ⟨Tb, d⟩ ← infer G b
          let ⟨dT⟩ ← verify G Tb (.Sort u)
          let ⟨out⟩ ← agreeAt cl H fits dT fits h.sorted
          have r := Machine.path_step cl h (.direct tm) scope tb good path rt mid d dT out
          let ⟨v, p⟩ ← eval cl H _ r.good
          return ⟨v, eq ▸ r.trans cl p⟩
        | _, _ => return ⟨_, .refl cl h₀⟩
      else refuse "another type"
    | _, h => return ⟨_, .refl cl h⟩

/-- The term as a number, if it computes to one. -/
partial def literal (cl : D.Closed) (H : Ctx) {G : Ctx} {s : Machine.Env} (f : Machine.Fits D H G s) (e : Expr) :
    M D (Option { n // Conv D H .Nat (e.put s.read) (.NatLit n) }) := do
  let ⟨A, d⟩ ← infer G e
  let ⟨tA⟩ ← verify G A (.Sort .zero)
  let ⟨q⟩ ← agree G tA (.direct .nat)
  have g : Machine.Good D H (.mk G e A .zero s) := .mk f d tA
  let ⟨(n, c), r⟩ ← cell cl g
  let ⟨w, r'⟩ ← settled cl H n c r.good
  match w, r.trans cl r' with
  | .mk _ (.NatLit n) _ _ _, r => return some ⟨n, Machine.cast r.same (g.has cl) (r.has cl) (q.put cl f.puts)⟩
  | _, _ => return none

/-- A number so that a recursion looks the same for each: a literal without a context, or the successor of the newest variable. -/
partial def successor (cl : D.Closed) (H : Ctx) {c : Machine.Clo} (v : Machine.Clo) (r : Machine.Result D H c v) : M D { v // Machine.Result D H c v } := do
  match v, r with
  | .mk _ (.NatLit (k+1)) _ u _, r =>
    if z : u = .zero then
      let ⟨(n, _), _⟩ ← cell cl (Machine.lit_good (D := D) (H := H) (n := k))
      return ⟨_, r.trans cl (Machine.succ_lit (n := n) cl r.good z)⟩
    else return ⟨_, r⟩
  | .mk _ (.NatLit 0) _ u _, r => if z : u = .zero then return ⟨_, r.trans cl (Machine.lit_alone r.good z)⟩ else return ⟨_, r⟩
  | .mk _ .Zero .Nat .zero _, r => return ⟨_, r.trans cl Machine.zero_lit⟩
  | .mk G (.Succ e) .Nat .zero s, r =>
    let ⟨A, d⟩ ← infer G e
    let ⟨tA⟩ ← verify G A (.Sort .zero)
    let ⟨q⟩ ← agree G tA (.direct .nat)
    have g : Machine.Good D H (.mk G e A .zero s) := .mk r.good.fits d tA
    let ⟨(n, c), r'⟩ ← cell cl g
    return ⟨_, r.trans cl (Machine.succ_cell (n := n) cl g q r.good r')⟩
  | _, r => return ⟨_, r⟩

/-- Recursion on a number. -/
partial def recursion (cl : D.Closed) (H : Ctx) {G : Ctx} {s : Machine.Env} (fits : Machine.Fits D H G s) {m b z k A : Expr} {u : Level}
    (h : Machine.Good D H (.mk G (.ElimNat m b z k) A u s)) : M D { v // Machine.Result D H (.mk G (.ElimNat m b z k) A u s) v } := do
  if eq : A = .App m k then
    have h₀ := h
    have h : Machine.Good D H (.mk G (.ElimNat m b z k) (.App m k) u s) := eq ▸ h
    let ⟨Sk, hk⟩ ← infer G k
    let ⟨uk, tk⟩ ← formation G Sk
    let ⟨nat⟩ ← agree G tk (← verify G .Nat (.Sort uk)).down
    have good : Machine.Good D H (.mk G k Sk uk s) := .mk fits hk tk
    unless G.length = 4 && Expr.ElimNat m b z k == Machine.natRec do
      let ⟨.Pi .Nat (.Sort v), hm⟩ ← infer G m | return ⟨_, .refl cl h₀⟩
      let ⟨_, tm⟩ ← formation G (.Pi .Nat (.Sort v))
      let ⟨Sb, hb⟩ ← infer G b
      let ⟨ub, tb⟩ ← formation G Sb
      let ⟨db⟩ ← agree G tb (← verify G (.App m .Zero) (.Sort ub)).down
      let ⟨Sz, hz⟩ ← infer G z
      let ⟨uz, tz⟩ ← formation G Sz
      let ⟨dz⟩ ← agree G tz (← verify G (natStep m) (.Sort uz)).down
      let gb : Machine.Good D H (.mk G b Sb ub s) := .mk fits hb tb
      let gz : Machine.Good D H (.mk G z Sz uz s) := .mk fits hz tz
      let gm : Machine.Good D H (.mk G m (.Pi .Nat (.Sort v)) _ s) := .mk fits hm tm
      let xb := Machine.hold cl gb db (← cell cl gb)
      let xz := Machine.hold cl gz dz (← cell cl gz)
      let xk := Machine.hold cl good nat (← cell cl good)
      let ⟨(nm, _), _⟩ ← cell cl gm
      let ⟨T, d⟩ ← infer (Machine.frame v) Machine.natRec
      if eT : T = .App (.Var 3) (.Var 0) then
        let ⟨dT⟩ ← verify (Machine.frame v) (.App (.Var 3) (.Var 0)) (.Sort u)
        let ⟨out⟩ ← (if ek : xk.x.get = k.put s.read then pure ⟨by rw [ek]; exact .nil (h.typed cl)⟩ else sameTerm H _ _ _ :
          M D (PLift (Conv D H (.Sort u) (.App (m.put s.read) xk.x.get) (.App (m.put s.read) (k.put s.read)))))
        have r := Machine.enter_nat cl h gm nm xb xz xk (eT ▸ d) dT out
        let ⟨v, p⟩ ← eval cl H _ r.good
        return ⟨v, eq ▸ r.trans cl p⟩
      else return ⟨_, .refl cl h₀⟩
    let ⟨_, tm⟩ ← infer G m
    let ⟨tb⟩ ← verify G b (.App m .Zero)
    let ⟨tz⟩ ← verify G z (natStep m)
    let ⟨v, rt⟩ ← eval cl H _ good
    let ⟨⟨K, t, _, _, r⟩, rt⟩ ← successor cl H v rt
    unless t matches .NatLit _ | .Zero | .Succ _ do return ⟨_, .refl cl h₀⟩
    let some l := loose rt.good | return ⟨_, .refl cl h₀⟩
    let n := K.length
    let ⟨T, d⟩ ← infer (K ++ G) (.ElimNat (m.shift n 0) (b.shift n 0) (z.shift n 0) t)
    let ⟨dT⟩ ← verify (K ++ G) T (.Sort u)
    let ⟨out⟩ ← agreeAt cl H (l.down.fits.append l.down.size l.down.tele fits) dT fits h.sorted
    have r := Machine.graft_nat cl h (.direct tm) tb tz good nat rt l.down d dT out
    let ⟨v, p⟩ ← reduce cl H _ r.good
    return ⟨v, eq ▸ r.trans cl p⟩
  else refuse "another type"

/-- `f` with one more argument, which is the newest variable. Its value has the number `n`. -/
partial def applied (cl : D.Closed) (H : Ctx) {G : Ctx} {A B : Expr} {u ua : Level} {x : Thunk Expr} {c : Machine.Clo} (n : Nat) (f : Expr) (s : Machine.Env)
    (h : Machine.Good D H (.mk (A :: G) (fresh f) B u (.cons x n c s))) (tf : Machine.Has D G (ua.max u) (.Pi A B) f)
    (tA : HasType D G A (.Sort ua)) (tB : HasType D (A :: G) B (.Sort u)) :
    M D { v // Machine.Result D H (.mk (A :: G) (fresh f) B u (.cons x n c s)) v } := do
  if f matches .Lam .. then return ← reduce cl H _ h
  let (.Const i ls, args) := f.spine | return ⟨_, .refl cl h⟩
  let count := args.length + 1
  if let some k ← special i ls then
    if count < k then return ⟨_, .refl cl h⟩
    if count = k then
      if let some r ← fast cl H _ h then return r
    return ← reduce cl H _ h
  if D.target i != some args.length then return ⟨_, .refl cl h⟩
  have fits : Machine.Fits D H G s := match h with | .mk (.cons f _ _ _ _) _ _ => f
  have good : Machine.Good D H c := match h with | .mk (.cons _ g _ _ _) _ _ => g
  let ⟨v, rt⟩ ← value cl H n c good
  let ⟨v, rt⟩ ← spelled cl H v rt
  match v, rt with
  | .mk K t Tt ut r, rt =>
    let (.Const j js, cargs) := t.spine | return ⟨_, .refl cl h⟩
    if cargs.length != K.length then return ⟨_, .refl cl h⟩
    let params := min args.length (min K.length (Machine.common (D.typeAt i ls) (D.typeAt j js)))
    let k := K.length - params
    let d := G.length - params
    let ⟨(K', r'), fits'⟩ ← refit cl H fits d k K r rt.good.fits
    let t' := t.shift d k
    let f' := f.shift k 0
    let some ⟨z, st⟩ := contract D (.App f' t') | return ⟨_, .refl cl h⟩
    have all : Machine.Fits D H (A :: G) (.cons x n c s) := h.fits
    if cu : c.u = ua then
      have lt := cu ▸ Machine.received_has cl all rt
      let ⟨same⟩ ← (if et : t'.put r'.read = t.put r.read then pure ⟨by rw [et]; exact ⟨.nil lt.typed, lt⟩⟩
        else do
          let ⟨Q, dQ⟩ ← infer K' t'
          let ⟨tQ⟩ ← verify K' Q (.Sort ua)
          let ⟨p⟩ ← agreeAt cl H fits'.1 tQ fits tA
          have lt' : Machine.Has D H ua (A.put s.read) (t'.put r'.read) := ⟨_, (K1.puts cl).direct cl fits'.1.puts dQ, p⟩
          let ⟨e⟩ ← same H _ _ _ lt.typed lt'.typed
          pure ⟨e, lt'⟩ : M D (PLift (Conv D H (A.put s.read) (t.put r.read) (t'.put r'.read) ∧ Machine.Has D H ua (A.put s.read) (t'.put r'.read))))
      let ⟨T, d⟩ ← infer K' z
      let ⟨dT⟩ ← verify K' T (.Sort u)
      let ⟨out⟩ ← agreeAt cl H fits'.1 dT all tB
      have r := Machine.graft_app cl h tf tA tB rt fits'.1 (Machine.put_past fits'.2 f) same.1 same.2 st d dT out
      let ⟨v, p⟩ ← eval cl H _ r.good
      return ⟨v, r.trans cl p⟩
    else return ⟨_, .refl cl h⟩

/-- The newest `k` entries of a constructor's list, in front of `G`. They are its fields. Its parameters are the oldest entries of both
lists, `d` places farther out in `G`. -/
partial def refit (cl : D.Closed) (H : Ctx) {G : Ctx} {s : Machine.Env} (hs : Machine.Fits D H G s) (d k : Nat) (K : Ctx) (r : Machine.Env)
    (h : Machine.Fits D H K r) : M D { p : Ctx × Machine.Env // Machine.Fits D H p.1 p.2 ∧ ∀ i, p.2.read (i + k) = s.read i } := do
  match k, K, r, h with
  | 0, _, _, _ => return ⟨(G, s), hs, fun _ => rfl⟩
  | k+1, A :: K, .cons x n c r, h =>
    let ⟨(G', s'), f⟩ ← refit cl H hs d k K r (match h with | .cons f _ _ _ _ => f)
    if eq : (A.shift d k).put s'.read = A.put r.read then
      return ⟨(A.shift d k :: G', .cons x n c s'), match h with | .cons _ g dx ex t => .cons f.1 g (eq ▸ dx) (eq ▸ ex) (eq ▸ t), f.2⟩
    else
      let ⟨tA⟩ ← verify G' (A.shift d k) (.Sort c.u)
      let ⟨q⟩ ← agree H h.sort ((Conv.nil tA).put cl f.1.puts).left
      return ⟨(A.shift d k :: G', _), h.other cl f.1 q, f.2⟩
  | _, _, _, _ => refuse "not a constructor"

/-- A closed term that the closure `c` is equal to. -/
partial def reading (cl : D.Closed) (H : Ctx) (c : Machine.Clo) (h : Machine.Good D H c) (R t : Expr) (p : Conv D H R c.read t) :
    M D (Option { v // Machine.Result D H c v }) := do
  let make (G : Ctx) (f : Machine.Fits D H G .top) : M D (Option { v // Machine.Result D H c v }) := do
    let ⟨A, d⟩ ← infer G t
    let ⟨tA⟩ ← verify G A (.Sort c.u)
    have g : Machine.Good D H (.mk G t A c.u .top) := .mk f d tA
    let ⟨q⟩ ← agree H (g.typed cl) (h.typed cl : HasType D H c.type (.Sort c.u))
    let ⟨R', hR⟩ ← formation H R
    if eq : R' = c.u then
      let ⟨o⟩ ← agree H (eq ▸ hR) (h.typed cl)
      return some ⟨_, Machine.read_as cl h g q o p⟩
    else return none
  if t.looseBvars = 0 then make [] .closed else make H .base

/-- A known word as a constructor. -/
partial def spelled (cl : D.Closed) (H : Ctx) {c : Machine.Clo} (v : Machine.Clo) (r : Machine.Result D H c v) : M D { v // Machine.Result D H c v } := do
  unless v.e matches .App (.App (.Const _ []) (.NatLit _)) (.NatLit _) do return ⟨v, r⟩
  let some ⟨(R, t), p⟩ ← opened H v.read | return ⟨v, r⟩
  let some ⟨w, q⟩ ← reading cl H v r.good R t p | return ⟨v, r⟩
  let ⟨z, q'⟩ ← eval cl H w q.good
  return ⟨z, r.trans cl (q.trans cl q')⟩

/-- `0`, or a successor of a successor and so on, as a literal. -/
partial def numeral (cl : D.Closed) (H : Ctx) (v : Machine.Clo) (h : Machine.Good D H v) : M D (Option { w // Machine.Result D H v w }) := do
  match v, h with
  | .mk G (.Succ e) .Nat .zero s, h =>
    let ⟨A, d⟩ ← infer G e
    let ⟨tA⟩ ← verify G A (.Sort .zero)
    let ⟨q⟩ ← agree G tA (.direct .nat)
    have g : Machine.Good D H (.mk G e A .zero s) := .mk h.fits d tA
    let ⟨w, r⟩ ← eval cl H _ g
    match w, r with
    | .mk _ (.NatLit n) _ _ _, r => return some ⟨_, Machine.next_lit cl g q r⟩
    | w, r =>
      let some ⟨x, r'⟩ ← numeral cl H w r.good | return none
      match x, r.trans cl r' with
      | .mk _ (.NatLit n) _ _ _, r => return some ⟨_, Machine.next_lit cl g q r⟩
      | _, _ => return none
  | .mk G .Zero .Nat .zero s, h => return some ⟨_, Machine.zero_lit⟩
  | .mk _ (.Const (w+1) []) _ _ _, h =>
    -- The empty word
    let some ⟨P, W⟩ ← words w | return none
    if eq : P.w = w then
      return ← reading cl H _ h (P.T 0) (P.num 0 0) (by subst eq; exact (W.empty H 0).symm)
    else return none
  | .mk G (.App (.App (.App (.Const (w+2) []) e₁) e₂) e₃) A u s, h =>
    -- A bit and a word
    let some ⟨P, W⟩ ← words w | return none
    let some ps ← settledAll cl H G s h.fits [] | return none
    if ps.length != 3 then return none
    let ⟨_, tc⟩ ← infer H (.Const (w+2) [])
    let q ← along H ⟨_, _, _, .nil (.direct tc)⟩ ps
    let .App (.App (.App _ (.NatLit n)) (.Const v [])) (.App _ (.NatLit a)) := q.right | return none
    let b := v == P.b + 2
    if eq : q.left = (Machine.Clo.mk G (.App (.App (.App (.Const (w+2) []) e₁) e₂) e₃) A u s).read ∧ q.right = P.put (.NatLit n) (P.bit b) (P.num n a) then
      let p := W.join (G := H) b (.nil (W.bits H b)) (.nil (.direct (W.num_direct n a)))
      let ⟨_, tq⟩ ← sameType H (P.T (n+1)) q.type
      let ⟨l⟩ ← verify H q.right q.type
      let ⟨r⟩ ← verify H (P.num (n+1) (2 * a + b.toNat)) q.type
      return ← reading cl H _ h q.type _ (eq.1 ▸ q.same.trans (.single l r (.change tq (eq.2 ▸ p))))
    else return none
  | _, _ => return none

/-- The same as `value`, but a number is a literal if it can be. -/
partial def settled (cl : D.Closed) (H : Ctx) (n : Nat) (c : Machine.Clo) (h : Machine.Good D H c) : M D { v // Machine.Result D H c v } := do
  if let some g ← without H n c then
    let ⟨v, p⟩ ← settled cl [] n c g.down
    return ⟨v, p.up cl⟩
  let ⟨v, r⟩ ← value cl H n c h
  let some ⟨w, q⟩ ← numeral cl H v r.good | return ⟨v, r⟩
  let r := r.trans cl q
  modify fun m => { m with done := m.done.insert n ⟨H, c, w, r⟩ }
  return ⟨w, r⟩

/-- The entries of a list with their values, the oldest first. Nothing if one isn't known. -/
partial def settledAll (cl : D.Closed) (H : Ctx) (G : Ctx) (s : Machine.Env) (f : Machine.Fits D H G s) (rest : List (Equal D H)) :
    M D (Option (List (Equal D H))) := do
  match G, s, f with
  | A :: G, .cons x n c s, f =>
    have g : Machine.Good D H c := match f with | .cons _ g _ _ _ => g
    have fs : Machine.Fits D H G s := match f with | .cons f _ _ _ _ => f
    have ex : Conv D H (A.put s.read) x.get c.read := match f with | .cons _ _ _ e _ => e
    have types : Conv D H (.Sort c.u) c.type (A.put s.read) := match f with | .cons _ _ _ _ t => t
    let one : Equal D H ← if A matches .Pi .. then pure ⟨_, _, _, .nil ex.left⟩ else do
      let ⟨v, r⟩ ← settled cl H n c g
      pure ⟨A.put s.read, x.get, v.read, ex.trans (Machine.cast r.same (g.has cl) (r.has cl) types)⟩
    if one.right.looseBvars > 0 then return none
    unless (match one.right with | .NatLit _ | .Zero | .Const .. | .App (.App (.Const _ []) (.NatLit _)) (.NatLit _) => true | _ => A matches .Pi ..) do return none
    settledAll cl H G s fs (one :: rest)
  | [], .top, _ => return some rest
  | _, _, _ => return none

/-- A function on numbers or words, with all of its arguments. -/
partial def fast (cl : D.Closed) (H : Ctx) (c : Machine.Clo) (h : Machine.Good D H c) : M D (Option { v // Machine.Result D H c v }) := do
  let (.Const i [], args) := c.e.spine | return none
  let some ps ← settledAll cl H c.ctx c.env (match c, h with | .mk .., .mk f _ _ => f) [] | return none
  if ps.length != args.length then return none
  let ⟨_, tc⟩ ← infer H (.Const i [])
  let q ← along H ⟨_, _, _, .nil (.direct tc)⟩ ps
  if eq : q.left = c.read then
    let some ⟨(R, t), p⟩ ← counted H q.right | -- It is written as short as it can be already, or it isn't known.
      let some (.of, _) := Word.shape? (D.typeAt i []) | return none
      unless q.right matches .App (.App _ (.NatLit _)) (.NatLit _) do return none
      return ← reading cl H c h q.type q.right (eq ▸ q.same)
    let ⟨hR⟩ ← verify H q.left R
    let ⟨hr⟩ ← verify H q.right R
    let ⟨u, tR⟩ ← formation H R
    let ⟨o⟩ ← agree H (← verify H q.type (.Sort u)).down tR
    let some ⟨w, r⟩ ← reading cl H c h R t (eq ▸ (Conv.single hR hr (.change o q.same)).trans p) | return none
    let ⟨v, r'⟩ ← eval cl H w r.good
    return some ⟨v, r.trans cl r'⟩
  else return none

/-- Compute data to the end: a constructor with its arguments. Functions, types and proofs in it stay as they are. -/
partial def deep (cl : D.Closed) (H : Ctx) (n : Nat) (c : Machine.Clo) (h : Machine.Good D H c) : M D { t // Conv D H c.type c.read t } := do
  if let some r := (← get).full.get? n then
    if eq : r.from' = c then
      if at' : r.ctx = H then return ⟨r.to, at' ▸ eq ▸ r.good⟩
      if at' : r.ctx = [] then return ⟨r.to, Machine.up_conv cl (at' ▸ eq ▸ r.good : Conv D [] c.type c.read r.to)⟩
  if let some g ← without H n c then
    let ⟨t, p⟩ ← deep cl [] n c g.down
    return ⟨t, Machine.up_conv cl p⟩
  let ⟨v, r⟩ ← settled cl H n c h
  let ⟨t, p⟩ ← parts v r
  modify fun m => { m with full := m.full.insert n ⟨H, c, t, p⟩ }
  return ⟨t, p⟩
where
  parts (v : Machine.Clo) (r : Machine.Result D H c v) : M D { t // Conv D H c.type c.read t } := do
    let (.Const i ls, args) := v.e.spine | return ⟨_, r.same⟩
    if args.isEmpty || (D.bodyAt i ls).isSome || (D.target i).isSome then return ⟨_, r.same⟩
    let some ps ← entries v.ctx v.env (match v, r.good with | .mk .., .mk f _ _ => f) [] | return ⟨_, r.same⟩
    let ⟨_, tc⟩ ← infer H (.Const i ls)
    let q ← along H ⟨_, _, _, .nil (.direct tc)⟩ ps
    if eq : q.left = v.read then
      let ⟨o⟩ ← agree H (← verify H q.type (.Sort c.u)).down (h.typed cl)
      let ⟨ht⟩ ← verify H q.right c.type
      return ⟨q.right, r.same.trans (.single r.same.right ht (.change o (eq ▸ q.same)))⟩
    else return ⟨_, r.same⟩
  entries (G : Ctx) (s : Machine.Env) (f : Machine.Fits D H G s) (rest : List (Equal D H)) : M D (Option (List (Equal D H))) := do
    match G, s, f with
    | A :: G, .cons x n c s, f =>
      have g : Machine.Good D H c := match f with | .cons _ g _ _ _ => g
      have fs : Machine.Fits D H G s := match f with | .cons f _ _ _ _ => f
      have ex : Conv D H (A.put s.read) x.get c.read := match f with | .cons _ _ _ e _ => e
      have types : Conv D H (.Sort c.u) c.type (A.put s.read) := match f with | .cons _ _ _ _ t => t
      let one : Equal D H ← match ← whnf H _ (A.put s.read) types.right with
        | ⟨.Pi .., _⟩ | ⟨.Sort _, _⟩ | ⟨.Squash _, _⟩ | ⟨.SEq .., _⟩ | ⟨.Unit _, _⟩ | ⟨.Id .., _⟩ => pure ⟨_, _, _, .nil ex.left⟩
        | _ => do
          let ⟨t, p⟩ ← deep cl H n c g
          let ⟨ht⟩ ← verify H t (A.put s.read)
          pure ⟨A.put s.read, x.get, t, ex.trans (.single ex.right ht (.change types p))⟩
      entries G s fs (one :: rest)
    | [], .top, _ => return some rest
    | _, _, _ => return none

/-- The value of a term by the machine. It has the type by construction. -/
partial def machined (G : Ctx) (T e : Expr) (_ : HasType D G e T) : M D (Option { t // Conv D G T e t }) := do
  let some ⟨cl⟩ := (← get).closed | return none
  let ⟨A, d⟩ ← infer G e
  let ⟨u, tA⟩ ← formation G A
  let ⟨u', tT⟩ ← formation G T
  if eq : u' = u then
    let ⟨q⟩ ← agree G tA (eq ▸ tT)
    have good : Machine.Good D G (.mk G e A u .top) := .mk .base d tA
    let ⟨v, r⟩ ← eval cl G _ good
    let ⟨v, r⟩ : { v // Machine.Result D G (.mk G e A u .top) v } := match ← numeral cl G v r.good with
      | some ⟨w, q⟩ => ⟨w, r.trans cl q⟩
      | none => ⟨v, r⟩
    return some ⟨v.read, by
      have := Machine.cast r.same (good.has cl) (r.has cl) (by rw [show (Machine.Clo.mk G e A u .top).type = A from Machine.put_var A]; exact q)
      rwa [show (Machine.Clo.mk G e A u .top).read = e from Machine.put_var e] at this⟩
  else return none

/-- Whether two terms compute to the same data. -/
partial def computed (G : Ctx) (T a b : Expr) (ha : HasType D G a T) (hb : HasType D G b T) : M D (Option (PLift (Conv D G T a b))) := do
  let some ⟨cl⟩ := (← get).closed | return none
  let full (a : Expr) (ha : HasType D G a T) : M D { t // Conv D G T a t } := do
    let ⟨c, h⟩ ← closure G G a .top .base
    let n := (← get).next
    modify fun m => { m with next := n + 1 }
    let ⟨t, p⟩ ← deep cl G n c h.1
    let ⟨_, q⟩ ← sameType G c.type T
    let ⟨ht⟩ ← verify G t T
    return ⟨t, .single ha ht (.change q (by
      obtain ⟨_, A, u, rfl⟩ := h
      rwa [show (Machine.Clo.mk G a A u .top).read = a from Machine.put_var a] at p))⟩
  let ⟨x, p⟩ ← full a ha
  let ⟨y, q⟩ ← full b hb
  if eq : x = y then return some ⟨p.trans (eq ▸ q.symm)⟩ else return none

/-- An elementary comparison, used at a type that may only be equal to its own. -/
partial def settle (G : Ctx) (T a b : Expr) (ha : HasType D G a T) (hb : HasType D G b T)
    (e : { U // Edge D G U a b }) : M D (PLift (Conv D G T a b)) := do
  let ⟨U, e⟩ := e
  if eq : U = T then return ⟨.single ha hb (eq ▸ e)⟩
  let ⟨_, p⟩ ← sameType G U T
  let ⟨l⟩ ← verify G a U
  let ⟨r⟩ ← verify G b U
  return ⟨.single ha hb (.change p (.single l r e))⟩

/-- Compute until the head is stuck or a definition. The part that blocks the head is computed as far as it
goes, but if that doesn't help, the term keeps it as it was. -/
partial def force (G : Ctx) (T e : Expr) (h : HasType D G e T) : M D { t // Conv D G T e t } := do
  if let some r := (← get).forced.get? (G, T, e) then return r
  let r ← if let some (⟨c⟩, t) ← short G (T.free ||| e.free) then do
      let ⟨h⟩ ← verify t.ctx (t.down e) (t.down T)
      let ⟨_, p⟩ ← force t.ctx _ _ h
      pure ⟨_, t.becomes c p⟩
    else do
      tick
      compute G T e h
  modify fun m => { m with forced := m.forced.insert (G, T, e) r }
  return r

/-- A value that was found at another type. -/
partial def retype (G : Ctx) {T e : Expr} (h : HasType D G e T) (r : { r : Expr × Expr // Conv D G r.1 e r.2 }) : M D { t // Conv D G T e t } := do
  let ⟨(R, t), p⟩ := r
  if eq : R = T then return ⟨t, eq ▸ p⟩
  let ⟨_, q⟩ ← sameType G R T
  let ⟨ht⟩ ← verify G t T
  return ⟨t, .single h ht (.change q p)⟩

partial def compute (G : Ctx) (T e : Expr) (h : HasType D G e T) : M D { t // Conv D G T e t } := do
  let next (e : Expr) (h : HasType D G e T) : M D { t // Conv D G T e t } := do
    let some ⟨t, s⟩ := contract D e | return ⟨e, .nil h⟩
    let ⟨ht⟩ ← verify G t T
    let ⟨r, p⟩ ← force G T t ht
    return ⟨r, .link h (.compute s) p⟩
  /- Continue with `t`, if it computes. -/
  let try' (e : Expr) (h : HasType D G e T) (t : Expr) (edge : { U // Edge D G U e t }) :
      M D { t // Conv D G T e t } := do
    if (contract D t).isNone then return ⟨e, .nil h⟩
    let ⟨ht⟩ ← verify G t T
    let ⟨p⟩ ← settle G T e t h ht edge
    let ⟨r, q⟩ ← next t ht
    return ⟨r, p.trans q⟩
  if (contract D e).isSome then return ← next e h
  if let some r ← counted G e then return ← retype G h r
  match e with
  | .App f a =>
    let ⟨.Pi A B, hf⟩ ← view G f | refuse "not a function"
    let ⟨ha⟩ ← verify G a A
    let ⟨g, p⟩ ← force G _ f hf
    let edge : Edge D G (B.subst [a]) (.App f a) (.App g a) := .app p (.nil ha)
    let ⟨hg⟩ ← verify G (.App g a) T
    let ⟨p⟩ ← if eq : g = f then pure ⟨by rw [eq]; exact .nil h⟩ else settle G T _ _ h hg ⟨_, edge⟩
    let ⟨r, q⟩ ← if (contract D (.App g a)).isSome then next _ hg
      else if waits D g then do
        let ⟨.Pi A B, hg'⟩ ← view G g | refuse "not a function"
        let ⟨ha⟩ ← verify G a A
        let ⟨x, q⟩ ← whnf G A a ha
        try' _ hg (.App g x) ⟨B.subst [a], .app (.nil hg') q⟩
      else pure ⟨_, .nil hg⟩
    return ⟨r, p.trans q⟩
  | .Fst p =>
    let ⟨.Sigma A B, hp⟩ ← view G p | refuse "not a pair"
    let ⟨q, c⟩ ← whnf G _ p hp
    try' _ h (.Fst q) ⟨A, .fst c⟩
  | .Snd p =>
    let ⟨.Sigma A B, hp⟩ ← view G p | refuse "not a pair"
    let ⟨q, c⟩ ← whnf G _ p hp
    try' _ h (.Snd q) ⟨B.subst [.Fst p], .snd c⟩
  | .J m b p =>
    let ⟨F, hm⟩ ← infer G m
    let ⟨.Id A x y, hp⟩ ← view G p | refuse "not an equality"
    let ⟨hb⟩ ← verify G b (.App (.App m x) (.Refl A x))
    let ⟨q, c⟩ ← whnf G _ p hp
    try' _ h (.J m b q) ⟨_, .j (.nil (.direct hm)) c (.nil hb)⟩
  | .ElimNat m b s n =>
    let ⟨F, hm⟩ ← infer G m
    let ⟨hb⟩ ← verify G b (.App m .Zero)
    let ⟨hs⟩ ← verify G s (natStep m)
    let ⟨hn⟩ ← verify G n .Nat
    let ⟨k, c⟩ ← whnf G _ n hn
    try' _ h (.ElimNat m b s k) ⟨_, .elimNat (.nil (.direct hm)) (.nil hb) (.nil hs) c⟩
  | e => return ⟨e, .nil h⟩

/-- Work out a function on known numbers. -/
partial def counted (G : Ctx) (e : Expr) : M D (Option { r : Expr × Expr // Conv D G r.1 e r.2 }) := do
  unless e.free = 0 do return none
  match e with
  | .App (.App (.Const i []) x) y =>
    match Word.shape? (D.typeAt i []) with
    | some (s, w) => worded G _ i s w [x, y]
    | none =>
      let some q ← quick i | return none
      let some ⟨a, hx⟩ ← known G x | return none
      let some ⟨b, hy⟩ ← known G y | return none
      return q.at2 a b hx hy
  | .App (.Const i []) x =>
    let some q ← quick i | return none
    let some ⟨a, hx⟩ ← known G x | return none
    return q.at1 a hx
  | .App (.App (.App (.Const i []) x) y) z =>
    let some (s, w) := Word.shape? (D.typeAt i []) | return none
    worded G _ i s w [x, y, z]
  | .App (.App (.App (.App (.Const i []) x) y) z) v =>
    let some (s, w) := Word.shape? (D.typeAt i []) | return none
    worded G _ i s w [x, y, z, v]
  | _ => return none

/-- Work out a function on known words. -/
partial def worded (G : Ctx) (e : Expr) (i : Nat) (s : Word.Shape) (w : Nat) (args : List Expr) :
    M D (Option { r : Expr × Expr // Conv D G r.1 e r.2 }) := do
  let some ⟨P, W⟩ ← words w | return none
  let some ⟨n, hn⟩ ← known G (args.headD .Zero) | return none
  if n > 16384 then return none
  let f := Expr.App (.Const i []) (.NatLit n)
  /- `t` is the call with known arguments, and `ps` says that they are the same as those of `e`. -/
  let finish {T r : Expr} (t : Expr) (h : Conv D G T t r) (ps : List (Equal D G)) : M D (Option { r : Expr × Expr // Conv D G r.1 e r.2 }) := do
    if eq : t = e then return some ⟨(T, r), eq ▸ h⟩
    let ⟨F, hf⟩ ← infer G (.Const i [])
    let c ← along G ⟨_, _, _, .nil (.direct hf)⟩ (⟨_, _, _, hn⟩ :: ps)
    if eq : c.left = e ∧ c.right = t then
      let p : Conv D G c.type e t := eq.1 ▸ eq.2 ▸ c.same
      if eq : c.type = T then return some ⟨(T, r), (eq ▸ p).trans h⟩
      let ⟨_, q⟩ ← sameType G T c.type
      let ⟨ht⟩ ← verify G t c.type
      let ⟨hr⟩ ← verify G r c.type
      return some ⟨(c.type, r), p.trans (.single ht hr (.change q h))⟩
    else return none
  let op (g : Option Expr) : M D (Option (Word.Op D P i g)) := operation P W i g
  match s, args with
  | .of, [m, x] =>
    if eq : P.o = i then
      let some ⟨a, ha⟩ ← known G x | return none
      if m = .NatLit n ∧ x = .NatLit a ∧ a < 2^n then return none
      finish (T := P.T n) (r := P.num n (a % 2^n)) (.App f (.NatLit a)) (by subst eq; exact W.num_mod n a) [⟨_, _, _, ha⟩]
    else return none
  | .toNat, [_, x] =>
    let some ⟨a, ha⟩ ← word G W n x | return none
    let some (.toNat h) ← op none | return none
    finish _ (h G n a) [⟨_, _, _, ha⟩]
  | .one, [_, x] =>
    let some ⟨a, ha⟩ ← word G W n x | return none
    let some (.one _ h) ← op none | return none
    finish _ (h G n a) [⟨_, _, _, ha⟩]
  | .get, [_, x, j] =>
    let some ⟨a, ha⟩ ← word G W n x | return none
    let some ⟨j, hj⟩ ← known G j | return none
    let some (.get h) ← op none | return none
    finish _ (h G n a j) [⟨_, _, _, ha⟩, ⟨_, _, _, hj⟩]
  | .zip, [_, g, x, y] =>
    let some ⟨a, ha⟩ ← word G W n x | return none
    let some ⟨b, hb⟩ ← word G W n y | return none
    let some (.zip _ h) ← op (some g) | return none
    let ⟨_, hg⟩ ← infer G g
    finish _ (h g G n a b rfl) [⟨_, _, _, .nil (.direct hg)⟩, ⟨_, _, _, ha⟩, ⟨_, _, _, hb⟩]
  | .scan, [_, x, y, v] =>
    let some ⟨a, ha⟩ ← word G W n x | return none
    let some ⟨b, hb⟩ ← word G W n y | return none
    let some ⟨v, hv⟩ ← bit G P v | return none
    let some (.scan _ h) ← op none | return none
    finish _ (h G n a b v) [⟨_, _, _, ha⟩, ⟨_, _, _, hb⟩, ⟨_, _, _, hv⟩]
  | _, _ => return none

/-- Equal functions at equal arguments. -/
partial def along (G : Ctx) (f : Equal D G) (ps : List (Equal D G)) : M D (Equal D G) := do
  match ps with
  | [] => return f
  | ⟨C, x, y, p⟩ :: ps =>
    let ⟨.Pi A B, _, h, q⟩ := f | refuse "not a function"
    let ⟨p⟩ ← if eq : C = A then pure (f := M D) (PLift.up (eq ▸ p)) else do
      let ⟨_, t⟩ ← sameType G C A
      let ⟨hx⟩ ← verify G x A
      let ⟨hy⟩ ← verify G y A
      pure (PLift.up (.single hx hy (.change t p) : Conv D G A x y))
    let ⟨hy⟩ ← verify G (.App h y) (B.subst [x])
    along G ⟨_, _, _, .single (.direct (.app q.left p.left)) hy (.app q p)⟩ ps

partial def bit (G : Ctx) (P : Word.Parts) (x : Expr) : M D (Option { v // Conv D G P.B x (P.bit v) }) := do
  let some ⟨h⟩ ← attempt (verify G x P.B) | return none
  let ⟨y, p⟩ ← whnf G P.B x h
  if eq : y = P.bit false then return some ⟨false, eq ▸ p⟩
  if eq : y = P.bit true then return some ⟨true, eq ▸ p⟩
  return none

/-- The number that a word of the width `n` stands for, if all its bits are known. -/
partial def word {P : Word.Parts} (G : Ctx) (W : Word.Words D P) (n : Nat) (x : Expr) : M D (Option { a // Conv D G (P.T n) x (P.num n a) }) := do
  let some ⟨h⟩ ← attempt (verify G x (P.T n)) | return none
  let ⟨y, p⟩ ← force G _ x h
  let a := match y with | .App _ (.NatLit a) => a | _ => 0
  if eq : y = P.num n a then return some ⟨a, eq ▸ p⟩
  let ⟨y, q⟩ ← whnf G _ y p.right
  match n with
  | 0 => if eq : y = P.nil then return some ⟨0, p.trans ((eq ▸ q).trans (W.empty G 0).symm)⟩ else return none
  | n+1 =>
    let (.App (.App (.App (.Const c []) _) b) r) := id y | return none
    unless c = P.w + 2 do return none
    let some ⟨v, hb⟩ ← bit G P b | return none
    let some ⟨_, hr⟩ ← word G W n r | return none
    let ⟨c⟩ ← sameTerm G (P.T (n+1)) y (P.put (.NatLit n) b r)
    return some ⟨_, p.trans (q.trans (c.trans (W.join v hb hr)))⟩

/-- The word type `w`, if it is a chain of bits with a conversion from numbers. -/
partial def words (w : Nat) : M D (Option { P // Word.Words D P }) := do
  if let some r := (← get).words.get? w then return r
  modify fun m => { m with words := m.words.insert w none }
  let some ⟨c⟩ := (← get).closed | return none
  let r ← plainly (tools.wordType c w)
  modify fun m => { m with words := m.words.insert w r }
  return r

partial def operation (P : Word.Parts) (W : Word.Words D P) (i : Nat) (g : Option Expr) : M D (Option (Word.Op D P i g)) := do
  if let some r := (← get).ops.get? (P, i, g) then return r
  modify fun m => { m with ops := m.ops.insert (P, i, g) none }
  let r ← plainly (tools.operation W.closed i W g)
  modify fun m => { m with ops := m.ops.insert (P, i, g) r }
  return r

/-- The first bit of a known word and the rest, or the empty word. -/
partial def opened (G : Ctx) (e : Expr) : M D (Option { r : Expr × Expr // Conv D G r.1 e r.2 }) := do
  let .App (.App (.Const o []) (.NatLit n)) (.NatLit a) := e | return none
  let some (.of, w) := Word.shape? (D.typeAt o []) | return none
  let some ⟨P, W⟩ ← words w | return none
  if eq : P.o = o then
    match n with
    | 0 => return some ⟨(P.T 0, P.nil), by subst eq; exact W.empty G a⟩
    | n+1 => return some ⟨(P.T (n+1), P.put (.NatLit n) (P.bit (Word.low a)) (P.num n (a / 2))), by subst eq; exact W.num_succ n a⟩
  else return none

/-- The checker, for the parts above that recognize functions. -/
partial def tools : Tools D := {
  same := sameTerm
  verify := verify
  value := fun G T e => do
    let ⟨h⟩ ← verify G e T
    return (← whnf G T e h).1
  opened := fun G T e => do
    let some ⟨e, _⟩ := unfold? D e | refuse "not a definition"
    let ⟨h⟩ ← verify G e T
    return (← force G T e h).1
  typeOf := fun e => return (← infer [] e).1
  quick := fun i => quick i }

partial def known (G : Ctx) (e : Expr) : M D (Option { n // Conv D G .Nat e (.NatLit n) }) := do
  let some ⟨h⟩ ← attempt (verify G e .Nat) | return none
  match ← whnf G .Nat e h with
  | ⟨.NatLit n, p⟩ => return some ⟨n, p⟩
  | ⟨.Zero, p⟩ => return some ⟨0, p.trans Count.lit_zero.symm⟩
  | ⟨.Succ x, p⟩ =>
    let some ⟨n, q⟩ ← known G x | return none
    return some ⟨n+1, p.trans (q.succ.trans (Count.lit_succ n).symm)⟩
  | _ => return none

/-- Whether the definition `i` is a function on numbers that `Count.lean` has a theorem about. -/
partial def quick (i : Nat) : M D (Option (Count.Quick D i)) := do
  if let some r := (← get).quick.get? i then return r
  -- Below, it computes as any other definition.
  modify fun m => { m with quick := m.quick.insert i none }
  let some ⟨c⟩ := (← get).closed | return none
  if h : InstanceOf D i [] then
    if Count.shape D i then
      let r ← plainly (tools.recognize c i h)
      modify fun m => { m with quick := m.quick.insert i r }
      return r
  return none

/-- Unfold definitions too. -/
partial def whnf (G : Ctx) (T e : Expr) (h : HasType D G e T) : M D { t // Conv D G T e t } := do
  if e matches .Pi .. | .Sort _ | .Sigma .. | .Lam .. | .Nat | .NatLit _ | .Zero | .Succ _ | .Id .. | .Unit _ | .Pair .. | .Refl .. then return ⟨e, .nil h⟩
  if let some r := (← get).heads.get? (G, T, e) then return r
  let r ← if let some (⟨c⟩, t) ← short G (T.free ||| e.free) then do
      let ⟨h⟩ ← verify t.ctx (t.down e) (t.down T)
      let ⟨_, p⟩ ← whnf t.ctx _ _ h
      pure ⟨_, t.becomes c p⟩
    else do
      let ⟨t, p⟩ ← match ← (if !(← get).plain && ((head T).isSome || T matches .Nat) then attempt (machined G T e h) else return none) with
        | some (some r) => pure r
        | _ => force G T e h
      if let some r ← opened G t then
        let ⟨r, q⟩ ← retype G p.right r
        pure ⟨r, p.trans q⟩
      else match unfold? D t with
      | none => pure ⟨t, p⟩
      | some ⟨u, s⟩ => do
        let ⟨hu⟩ ← verify G u T
        let ⟨r, q⟩ ← whnf G T u hu
        pure ⟨r, p.trans (.link p.right (.compute s) q)⟩
  modify fun m => { m with heads := m.heads.insert (G, T, e) r }
  return r

/-- Two types, with the universe that both are in. -/
partial def sameType (G : Ctx) (A B : Expr) : M D { u // Conv D G (.Sort u) A B } := do
  let ⟨u, hA⟩ ← formation G A
  let ⟨v, hB⟩ ← formation G B
  if eq : v = u then
    let ⟨p⟩ ← same G (.Sort u) A B hA (eq ▸ hB)
    return ⟨u, p⟩
  else refuse "types in two universes"

partial def same (G : Ctx) (T a b : Expr) (ha : HasType D G a T) (hb : HasType D G b T) :
    M D (PLift (Conv D G T a b)) := do
  if eq : a = b then return ⟨eq ▸ .nil ha⟩
  if let some p := (← get).same.get? (G, T, a, b) then return p
  if let some ⟨p⟩ := (← get).same.get? (G, T, b, a) then return ⟨p.symm⟩
  let question := (G, T, a, b)
  if (← get).apart.contains question then refuse "different terms"
  let earlier := (← get).rests
  if let some n := (← get).asking.get? question then
    modify fun m => { m with rests := some (min n (earlier.getD n)) }
    refuse "different terms"
  let depth := (← get).asking.size
  modify fun m => { m with asking := m.asking.insert question depth, rests := none }
  let work : M D (PLift (Conv D G T a b)) := do
    if let some (⟨c⟩, t) ← short G (T.free ||| (a.free ||| b.free)) then
      let ⟨ha⟩ ← verify t.ctx (t.down a) (t.down T)
      let ⟨hb⟩ ← verify t.ctx (t.down b) (t.down T)
      let ⟨p⟩ ← same t.ctx _ _ _ ha hb
      return ⟨t.equal c p⟩
    tick
    compare G T a b ha hb
  let p ← tryCatch work fun e => do
    modify fun m =>
      let final := m.rests.all (depth ≤ ·)
      let no := final && e matches .refused _
      { m with
        asking := m.asking.erase question
        apart := if no then m.apart.insert question else m.apart
        recent := if no then question :: m.recent else m.recent
        rests := if final then earlier else some (min (m.rests.getD depth) (earlier.getD depth)) }
    throw e
  modify fun m => { m with asking := m.asking.erase question, same := m.same.insert question p, rests := earlier }
  return p

/-- First whether the two are built alike, then by the head of their type. -/
partial def compare (G : Ctx) (T a b : Expr) (ha : HasType D G a T) (hb : HasType D G b T) :
    M D (PLift (Conv D G T a b)) := do
  let byHead : M D (PLift (Conv D G T a b)) := do
    let ⟨_, hT⟩ ← formation G T
    let ⟨S, p⟩ ← whnf G _ T hT
    let ⟨l⟩ ← verify G a S
    let ⟨r⟩ ← verify G b S
    let ⟨q⟩ ← compareAt G S a b l r
    return ⟨.single ha hb (.change p.symm q)⟩
  -- `f x = f y` doesn't need `x = y`, and to find that out can take much longer than to compute both.
  if (head a).isSome && head a == head b then guess (alike G T a b ha hb) byHead else byHead

/-- At a type that shows its head. Terms of some types are equal without a look at them. -/
partial def compareAt (G : Ctx) (T a b : Expr) (ha : HasType D G a T) (hb : HasType D G b T) :
    M D (PLift (Conv D G T a b)) := do
  match T with
  | .Unit _ => return ⟨.single ha hb .unit⟩
  | .Empty _ => return ⟨.single ha hb .empty⟩
  | .SEmpty _ => return ⟨.single ha hb .sempty⟩
  | .SEq .. => return ⟨.single ha hb .seqProof⟩
  | .Squash _ => return ⟨.single ha hb .packed⟩
  | T =>
    if !(← get).plain && (G.isEmpty || built D a || built D b) && ((head T).isSome || T matches .Nat) then
      if let some (some p) ← attempt (computed G T a b ha hb) then return p
    let ⟨x, p⟩ ← force G T a ha
    let ⟨y, q⟩ ← force G T b hb
    let ⟨r⟩ ← meet G T x y p.right q.right
    return ⟨p.trans (r.trans q.symm)⟩

/-- Unfold the later definition of the two, since it can use the other. -/
partial def meet (G : Ctx) (T a b : Expr) (ha : HasType D G a T) (hb : HasType D G b T) :
    M D (PLift (Conv D G T a b)) := do
  if eq : a = b then return ⟨eq ▸ .nil ha⟩
  let left (x : Expr) (s : Step D a x) : M D (PLift (Conv D G T a b)) := do
    let ⟨hx⟩ ← verify G x T
    let ⟨p⟩ ← compareAt G T x b hx hb
    return ⟨.link ha (.compute s) p⟩
  let right (y : Expr) (s : Step D b y) : M D (PLift (Conv D G T a b)) := do
    let ⟨hy⟩ ← verify G y T
    let ⟨p⟩ ← compareAt G T a y ha hy
    return ⟨(Conv.link hb (.compute s) p.symm).symm⟩
  match unfold? D a, unfold? D b with
  | some ⟨x, s⟩, some ⟨y, t⟩ =>
    let next := if (head a).getD 0 < (head b).getD 0 then right y t else left x s
    if head a == head b then guess (alike G T a b ha hb) next else next
  | some ⟨x, s⟩, none => left x s
  | none, some ⟨y, t⟩ => right y t
  | none, none => stuck G T a b ha hb

/-- Nothing computes any more. -/
partial def stuck (G : Ctx) (T a b : Expr) (ha : HasType D G a T) (hb : HasType D G b T) :
    M D (PLift (Conv D G T a b)) := do
  match T with
  | .Pi A B =>
    unless a matches .Lam .. || b matches .Lam .. do
      if let some p ← attempt (alike G _ a b ha hb) then return p
    let ⟨p⟩ ← same (A :: G) B (fresh a) (fresh b) (.direct (.freshApp ha)) (.direct (.freshApp hb))
    return ⟨.pi_eta ha hb p⟩
  | .Sigma A B =>
    unless a matches .Pair .. || b matches .Pair .. do
      if let some p ← attempt (alike G _ a b ha hb) then return p
    let ⟨p⟩ ← same G A (.Fst a) (.Fst b) (.direct (.fst ha)) (.direct (.fst hb))
    let ⟨hy⟩ ← verify G (.Snd b) (B.subst [.Fst a])
    let ⟨q⟩ ← same G (B.subst [.Fst a]) (.Snd a) (.Snd b) (.direct (.snd ha)) hy
    return ⟨.sigma_eta ha hb p q⟩
  | .Nat =>
    match a, b with
    | .NatLit 0, .Zero => return ⟨.single ha hb .litZero⟩
    | .Zero, .NatLit 0 => return ⟨(Conv.single hb ha .litZero).symm⟩
    | .NatLit (n+1), .Succ y =>
      let ⟨hy⟩ ← verify G y .Nat
      let ⟨p⟩ ← same G .Nat (.NatLit n) y (.direct .natLit) hy
      return ⟨.link ha .litSucc p.succ⟩
    | .Succ x, .NatLit (n+1) =>
      let ⟨hx⟩ ← verify G x .Nat
      let ⟨p⟩ ← same G .Nat (.NatLit n) x (.direct .natLit) hx
      return ⟨(Conv.link hb .litSucc p.succ).symm⟩
    | a, b => alike G _ a b ha hb
  | T =>
    let (.Const i ls, ps) := T.spine | alike G T a b ha hb
    if h : InstanceOf D i ls ∧ T = apps (.Const i ls) ps then
      match s : D.struct i ls ps with
      | some fs =>
        if let some p ← attempt (alike G T a b ha hb) then return p
        let ⟨F, all⟩ ← fields G a b fs
        return ⟨.single ha hb (.struct F h.1 h.2 s all)⟩
      | none => alike G T a b ha hb
    else alike G T a b ha hb

/-- The fields of a structure with η, each by its projection. -/
partial def fields (G : Ctx) (a b : Expr) (fs : List Expr) : M D { F : Nat → Expr //
    ∀ i f, fs[i]? = some f → Conv D G (F i) (.App f a) (.App f b) } := do
  match fs with
  | [] => return ⟨fun _ => .Nat, by simp⟩
  | f :: fs =>
    let ⟨U, hx⟩ ← infer G (.App f a)
    let ⟨hy⟩ ← verify G (.App f b) U
    let ⟨p⟩ ← same G U _ _ (.direct hx) hy
    let ⟨F, all⟩ ← fields G a b fs
    return ⟨fun i => if i = 0 then U else F (i-1), fun i g h => by
      cases i with
      | zero => cases h; exact p
      | succ i => exact all i g h⟩

/-- Built by the same rule from equal parts. -/
partial def alike (G : Ctx) (T a b : Expr) (ha : HasType D G a T) (hb : HasType D G b T) :
    M D (PLift (Conv D G T a b)) := do
  if eq : a = b then return ⟨eq ▸ .nil ha⟩
  settle G T a b ha hb (← congruence G a b)

partial def congruence (G : Ctx) (a b : Expr) : M D { U // Edge D G U a b } := do
  match a, b with
  | .App f x, .App g y =>
    let ⟨.Pi A B, hf⟩ ← view G f | refuse "not a function"
    let ⟨hx⟩ ← verify G x A
    let ⟨hg⟩ ← verify G g (.Pi A B)
    let ⟨p⟩ ← alike G _ f g hf hg
    let ⟨hy⟩ ← verify G y A
    let ⟨q⟩ ← same G A x y hx hy
    return ⟨_, .app p q⟩
  | .Fst p, .Fst q =>
    let ⟨.Sigma A B, hp⟩ ← view G p | refuse "not a pair"
    let ⟨hq⟩ ← verify G q (.Sigma A B)
    let ⟨c⟩ ← same G _ p q hp hq
    return ⟨_, .fst c⟩
  | .Snd p, .Snd q =>
    let ⟨.Sigma A B, hp⟩ ← view G p | refuse "not a pair"
    let ⟨hq⟩ ← verify G q (.Sigma A B)
    let ⟨c⟩ ← same G _ p q hp hq
    return ⟨_, .snd c⟩
  | .Succ x, .Succ y =>
    let ⟨hx⟩ ← verify G x .Nat
    let ⟨hy⟩ ← verify G y .Nat
    let ⟨p⟩ ← same G .Nat x y hx hy
    return ⟨_, .succ p⟩
  | .Pi A B, .Pi C E =>
    let ⟨_, p⟩ ← sameType G A C
    let ⟨_, q⟩ ← sameType (A :: G) B E
    return ⟨_, .pi p q⟩
  | .Sigma A B, .Sigma C E =>
    let ⟨_, p⟩ ← sameType G A C
    let ⟨_, q⟩ ← sameType (A :: G) B E
    return ⟨_, .sigma p q⟩
  | .Id A x y, .Id C z w =>
    let ⟨_, p⟩ ← sameType G A C
    let ⟨l⟩ ← sameTerm G A x z
    let ⟨r⟩ ← sameTerm G A y w
    return ⟨_, .id p l r⟩
  | .SEq A x y, .SEq C z w =>
    let ⟨_, p⟩ ← sameType G A C
    let ⟨l⟩ ← sameTerm G A x z
    let ⟨r⟩ ← sameTerm G A y w
    return ⟨_, .seq p l r⟩
  | .Squash A, .Squash C =>
    let ⟨_, p⟩ ← sameType G A C
    return ⟨_, .squash p⟩
  | .Refl A x, .Refl C y =>
    let ⟨_, p⟩ ← sameType G A C
    let ⟨q⟩ ← sameTerm G A x y
    return ⟨_, .refl p q⟩
  | .ElimEmpty m x, .ElimEmpty n y =>
    let ⟨F, _⟩ ← infer G m
    let ⟨.Empty u, _⟩ ← view G x | refuse "not empty"
    let ⟨p⟩ ← sameTerm G F m n
    let ⟨q⟩ ← sameTerm G (.Empty u) x y
    return ⟨_, .elimEmpty p q⟩
  | .ElimSEmpty m x, .ElimSEmpty n y =>
    let ⟨F, _⟩ ← infer G m
    let ⟨.SEmpty u, _⟩ ← view G x | refuse "not empty"
    let ⟨p⟩ ← sameTerm G F m n
    let ⟨q⟩ ← sameTerm G (.SEmpty u) x y
    return ⟨_, .elimSEmpty p q⟩
  | .ElimNat m b s x, .ElimNat n c r y =>
    let ⟨F, _⟩ ← infer G m
    let ⟨p⟩ ← sameTerm G F m n
    let ⟨z⟩ ← sameTerm G (.App m .Zero) b c
    let ⟨t⟩ ← sameTerm G (natStep m) s r
    let ⟨q⟩ ← sameTerm G .Nat x y
    return ⟨_, .elimNat p z t q⟩
  | .J m b p, .J n c q =>
    let ⟨F, _⟩ ← infer G m
    let ⟨.Id A x y, _⟩ ← view G p | refuse "not an equality"
    let ⟨f⟩ ← sameTerm G F m n
    let ⟨e⟩ ← sameTerm G (.Id A x y) p q
    let ⟨d⟩ ← sameTerm G (.App (.App m x) (.Refl A x)) b c
    return ⟨_, .j f e d⟩
  | _, _ => refuse "different terms"

partial def sameTerm (G : Ctx) (T a b : Expr) : M D (PLift (Conv D G T a b)) := do
  let ⟨ha⟩ ← verify G a T
  let ⟨hb⟩ ← verify G b T
  same G T a b ha hb

end

/-! ## Examples -/

private def yes {α : Type} (x : M D α) : Bool := (x.run.run { steps := 10000 }).1 matches .ok _

private def check (D : Signature) (G : Ctx) (e A : Expr) := yes (D := D) (verify G e A)
private def infers (D : Signature) (G : Ctx) (e : Expr) := yes (D := D) (infer G e)
private def convert (D : Signature) (G : Ctx) (A B : Expr) := yes (D := D) (sameType G A B)
private def convertAt (D : Signature) (G : Ctx) (T a b : Expr) := yes (D := D) (sameTerm G T a b)

private def nothing : Signature :=
  { universes := 0, arity := fun _ => none, typeAt := fun _ _ => .Nat, bodyAt := fun _ _ => none }

/-- The same, with short contexts. -/
private def shortly {α : Type} (x : M nothing α) : Bool :=
  (x.run.run { steps := 10000, closed := some ⟨⟨nofun, nofun, nofun, nofun⟩⟩ }).1 matches .ok _

#guard shortly (verify [.Unit .zero, .Nat, .Nat] (.Succ (.Var 2)) .Nat)
#guard !shortly (verify [.Unit .zero, .Nat, .Nat] (.Succ (.Var 0)) .Nat)
#guard shortly (sameTerm [.Nat, .Unit .zero, .Id .Nat (.Var 0) .Zero, .Nat] (.Id .Nat (.Var 3) (.NatLit 0)) (.Var 2) (.Var 2))
-- Variables without a binder.
#guard !shortly (infer [.Nat] (.App (.Var 0) (.Var 5)))
#guard !shortly (infer [.Nat, .Nat] (.Var 2))

#guard check nothing [] (.Lam (.Sort .zero) (.Lam (.Var 0) (.Var 0)))
  (.Pi (.Sort .zero) (.Pi (.Var 0) (.Var 1)))
#guard check nothing [] (.ElimNat (.Lam .Nat .Nat) (.NatLit 2)
  (.Lam .Nat (.Lam .Nat (.Succ (.Var 0)))) (.NatLit 3)) .Nat
#guard check nothing [] (.J (.Lam .Nat (.Lam (.Id .Nat .Zero (.Var 0)) .Nat))
  .Zero (.Refl .Nat .Zero)) .Nat
#guard !check nothing [] (.J (.Lam .Nat (.Lam (.Id .Nat .Zero .Zero) .Nat))
  .Zero (.Refl .Nat .Zero)) .Nat
#guard check nothing [] (.ElimSquash (.Lam (.Squash .Nat) .Nat)
  (.Lam .Nat (.MkSquash .Nat (.Var 0))) (.MkSquash .Nat .Zero)) (.Squash .Nat)
#guard !check nothing [] (.App (.Lam .Nat (.Var 0)) (.Triv .zero)) .Nat
#guard !check nothing [] (.Unit (.param 0)) (.Sort (.param 0))
#guard convert nothing [] (.App (.Lam .Nat .Nat) .Zero) .Nat
-- A raw beta contraction here would discard an ill-typed argument.
#guard !convert nothing [] (.App (.Lam .Nat .Nat) (.Triv .zero)) .Nat
#guard check nothing [] (.Snd (.Pair (.Sigma .Nat .Nat) .Zero (.NatLit 1))) .Nat
#guard check nothing [.Squash (.Empty .zero)] (.UnsquashEmpty (.Var 0)) (.Empty .zero)

private def aliasSig : Signature :=
  { universes := 0, arity := fun i => if i = 0 then some 0 else none,
    typeAt := fun _ _ => .Sort .zero, bodyAt := fun _ _ => some .Nat }

#guard check aliasSig [] .Zero (.Const 0 [])
#guard !infers aliasSig [] (.Const 0 [.zero])

-- Typed comparisons, including non-identical terms inside types.
#guard convertAt nothing [] .Nat (.Succ (.Succ .Zero)) (.NatLit 2)
#guard convertAt nothing [] .Nat (.NatLit 2) (.Succ (.NatLit 1))
#guard !convertAt nothing [] .Nat (.NatLit 2) (.Succ .Zero)
#guard check nothing [] (.Refl .Nat .Zero) (.Id .Nat (.NatLit 0) .Zero)
#guard convertAt nothing [] (.Id .Nat .Zero .Zero) (.Refl .Nat .Zero) (.Refl .Nat (.NatLit 0))
#guard check nothing [] (.SRefl .Nat (.NatLit 1)) (.SEq .Nat (.Succ .Zero) (.NatLit 1))
#guard convert nothing [] (.Sigma .Nat (.Id .Nat (.Var 0) .Zero))
  (.Sigma .Nat (.Id .Nat (.Var 0) (.NatLit 0)))
#guard convert nothing [.Pi .Nat (.Sort .zero)]
  (.App (.Var 0) .Zero) (.App (.Var 0) (.NatLit 0))

#guard convertAt nothing [.Unit .zero] (.Unit .zero) (.Var 0) (.Triv .zero)
#guard !convertAt nothing [] (.Unit .zero) (.Triv .zero) .Zero
#guard !convertAt nothing [] (.Unit .zero) .Zero .Zero
#guard convertAt nothing [] (.Squash .Nat)
  (.MkSquash .Nat .Zero) (.MkSquash .Nat (.NatLit 5))
#guard convertAt nothing [.Pi .Nat .Nat] (.Pi .Nat .Nat)
  (.Var 0) (.Lam .Nat (.App (.Var 1) (.Var 0)))
#guard convertAt nothing [.Pi .Nat (.Unit .zero), .Pi .Nat (.Unit .zero)]
  (.Pi .Nat (.Unit .zero)) (.Var 0) (.Var 1)
#guard !convertAt nothing [.Pi .Nat .Nat, .Pi .Nat .Nat] (.Pi .Nat .Nat) (.Var 0) (.Var 1)

private def product := Expr.Sigma .Nat .Nat
#guard convertAt nothing [product] product
  (.Pair product (.Fst (.Var 0)) (.Snd (.Var 0))) (.Var 0)
#guard !convertAt nothing [] product
  (.Pair product .Zero .Zero) (.Pair product (.NatLit 0) (.NatLit 1))
#guard convertAt nothing [.Pi .Nat product] .Nat
  (.Fst (.App (.Var 0) .Zero)) (.Fst (.App (.Var 0) (.NatLit 0)))
#guard convertAt nothing [.Pi .Nat product] .Nat
  (.Snd (.App (.Var 0) .Zero)) (.Snd (.App (.Var 0) (.NatLit 0)))

-- Stuck eliminators have a motive application as their direct result type.
private def count (b : Expr) :=
  Expr.ElimNat (.Lam .Nat .Nat) b (.Lam .Nat (.Lam .Nat (.Succ (.Var 0)))) (.Var 0)

private def transport (b : Expr) :=
  Expr.J (.Lam .Nat (.Lam (.Id .Nat .Zero (.Var 0)) .Nat)) b (.Var 0)

#guard convertAt nothing [.Nat] .Nat (count .Zero) (count (.NatLit 0))
#guard !convertAt nothing [.Nat] .Nat (count .Zero) (count (.NatLit 1))
#guard convertAt nothing [.Id .Nat .Zero .Zero] .Nat (transport .Zero) (transport (.NatLit 0))
#guard convertAt nothing [.Empty .zero, .Empty .zero] .Nat
  (.ElimEmpty (.Lam (.Empty .zero) .Nat) (.Var 0)) (.ElimEmpty (.Lam (.Empty .zero) .Nat) (.Var 1))
#guard convertAt nothing [.SEmpty .zero, .SEmpty .zero] .Nat
  (.ElimSEmpty (.Lam (.SEmpty .zero) .Nat) (.Var 0)) (.ElimSEmpty (.Lam (.SEmpty .zero) .Nat) (.Var 1))
#guard convertAt aliasSig [] (.Const 0 []) .Zero (.NatLit 0)

/-! Functions on numbers. `sums` has addition, then `f` with `f 0 y = zero` and `f (x+1) y = y + f x y`, then `leb`. -/

private def sums (zero : Expr) : List (Expr × Expr) :=
  let N := Expr.Nat
  let N2 := Expr.Pi N (.Pi N N)
  let rec' (b s : Expr) := Expr.Lam N (.Lam N (.ElimNat (.Lam N N) b (.Lam N (.Lam N s)) (.Var 1)))
  let bool := Expr.Sigma N N
  let yes := Expr.Pair bool (.NatLit 1) (.NatLit 0)
  let no := Expr.Pair bool (.NatLit 0) (.NatLit 1)
  [(N2, rec' (.Var 0) (.Succ (.Var 0))),
   (N2, rec' zero (.App (.App (.Const 0 []) (.Var 2)) (.Var 0))),
   (.Pi N (.Pi N bool), .Lam N (.Lam N (.App (.ElimNat (.Lam N (.Pi N bool)) (.Lam N yes)
      (.Lam N (.Lam (.Pi N bool) (.Lam N (.ElimNat (.Lam N bool) no (.Lam N (.Lam bool (.App (.Var 3) (.Var 1)))) (.Var 0)))))
      (.Var 1)) (.Var 0))))]

private def sumSig (zero : Expr) : Signature where
  universes := 0
  arity i := (sums zero)[i]?.map fun _ => 0
  typeAt i _ := ((sums zero)[i]?.map (·.1)).getD .Nat
  bodyAt i _ := (sums zero)[i]?.map (·.2)

private theorem sumSig_closed (zero : Expr) (h : ∀ p ∈ sums zero, p.1.looseBvars = 0 ∧ p.2.looseBvars = 0) : (sumSig zero).Closed where
  type {i ls} _ _ := by
    simp only [sumSig]
    cases e : (sums zero)[i]? with
    | none => rfl
    | some p => exact (h p (List.mem_of_getElem? e)).1
  body {i ls b} _ _ eq := by
    simp only [sumSig, Option.map_eq_some'] at eq
    obtain ⟨p, e, rfl⟩ := eq
    exact (h p (List.mem_of_getElem? e)).2
  rule _ _ _ _ _ _ e := nomatch e
  struct _ _ _ _ _ e := nomatch e

/-- Whether `f a b` is `c` at the type `T`, in few steps. -/
private def calls (zero : Expr) (f a b : Nat) (T c : Expr) : Bool :=
  if h : ∀ p ∈ sums zero, p.1.looseBvars = 0 ∧ p.2.looseBvars = 0 then
    let x : M (sumSig zero) _ := sameTerm [] T (.App (.App (.Const f []) (.NatLit a)) (.NatLit b)) c
    (x.run.run { steps := 1500, closed := some ⟨sumSig_closed zero h⟩ }).1 matches .ok _
  else false

private def big := 10^30
#guard calls .Zero 0 big big .Nat (.NatLit (2 * big))
#guard !calls .Zero 0 big big .Nat (.NatLit (2 * big + 1))
#guard calls .Zero 1 big big .Nat (.NatLit (big * big))
#guard !calls .Zero 1 big big .Nat (.NatLit (big * big + 1))
#guard calls .Zero 2 big (big+1) (.Sigma .Nat .Nat) (.Pair (.Sigma .Nat .Nat) (.NatLit 1) (.NatLit 0))
#guard calls .Zero 2 (big+1) big (.Sigma .Nat .Nat) (.Pair (.Sigma .Nat .Nat) (.NatLit 0) (.NatLit 1))
#guard !calls .Zero 2 (big+1) big (.Sigma .Nat .Nat) (.Pair (.Sigma .Nat .Nat) (.NatLit 1) (.NatLit 0))
-- `1 + x * y` isn't multiplication. It computes step by step.
#guard calls (.NatLit 1) 1 3 5 .Nat (.NatLit 16)
#guard !calls (.NatLit 1) 1 3 5 .Nat (.NatLit 15)
#guard !calls (.NatLit 1) 1 big big .Nat (.NatLit (big * big + 1))

end K1.Checker
