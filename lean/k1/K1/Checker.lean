import K1.Thin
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

/-- What is known already about the signature `D`. -/
structure Memo (D : Signature) where
  steps : Nat
  /-- With this, `short` may answer a question in a smaller context. -/
  closed : Option (PLift D.Closed) := none
  types : DHashMap (Ctx × Expr) fun k => { A // Direct D k.1 k.2 A } := {}
  heads : DHashMap (Ctx × Expr × Expr) fun k => { t // Conv D k.1 k.2.1 k.2.2 t } := {}
  forced : DHashMap (Ctx × Expr × Expr) fun k => { t // Conv D k.1 k.2.1 k.2.2 t } := {}
  same : DHashMap (Ctx × Expr × Expr × Expr) fun k => PLift (Conv D k.1 k.2.1 k.2.2.1 k.2.2.2) := {}
  /-- Comparisons that failed, and those that are open. So a question that comes up again below itself fails there. -/
  apart : HashSet (Ctx × Expr × Expr × Expr) := {}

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

/-! ## Types, values and comparisons -/

mutual

partial def infer (G : Ctx) (e : Expr) : M D { A // Direct D G e A } := do
  if let some r := (← get).types.get? (G, e) then return r
  let r ← if let some (⟨c⟩, t) ← short G e.free then do
      let ⟨_, h⟩ ← infer t.ctx (t.down e)
      pure ⟨_, t.typed c h⟩
    else do
      tick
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

/-- Unfold definitions too. -/
partial def whnf (G : Ctx) (T e : Expr) (h : HasType D G e T) : M D { t // Conv D G T e t } := do
  if let some r := (← get).heads.get? (G, T, e) then return r
  let r ← if let some (⟨c⟩, t) ← short G (T.free ||| e.free) then do
      let ⟨h⟩ ← verify t.ctx (t.down e) (t.down T)
      let ⟨_, p⟩ ← whnf t.ctx _ _ h
      pure ⟨_, t.becomes c p⟩
    else do
      let ⟨t, p⟩ ← force G T e h
      match unfold? D t with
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
  if (← get).apart.contains (G, T, a, b) then refuse "different terms"
  modify fun m => { m with apart := m.apart.insert (G, T, a, b) }
  let p ← if let some (⟨c⟩, t) ← short G (T.free ||| (a.free ||| b.free)) then do
      let ⟨ha⟩ ← verify t.ctx (t.down a) (t.down T)
      let ⟨hb⟩ ← verify t.ctx (t.down b) (t.down T)
      let ⟨p⟩ ← same t.ctx _ _ _ ha hb
      pure ⟨t.equal c p⟩
    else do
      tick
      compare G T a b ha hb
  modify fun m => { m with apart := m.apart.erase (G, T, a, b), same := m.same.insert (G, T, a, b) p }
  return p

/-- First whether the two are built alike, then by the head of their type. -/
partial def compare (G : Ctx) (T a b : Expr) (ha : HasType D G a T) (hb : HasType D G b T) :
    M D (PLift (Conv D G T a b)) := do
  if (head a).isSome && head a == head b then
    if let some p ← attempt (alike G T a b ha hb) then return p
  let ⟨_, hT⟩ ← formation G T
  let ⟨S, p⟩ ← whnf G _ T hT
  let ⟨l⟩ ← verify G a S
  let ⟨r⟩ ← verify G b S
  let ⟨q⟩ ← compareAt G S a b l r
  return ⟨.single ha hb (.change p.symm q)⟩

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
    if head a == head b then
      if let some p ← attempt (alike G T a b ha hb) then return p
    if (head a).getD 0 < (head b).getD 0 then right y t else left x s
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

end K1.Checker
