import K1.Conv

namespace K1.CheckSound

/- Search returns data paired with proofs erased by the compiler. In particular
synthesis keeps the Direct rule available for a final HasType.change. -/
deriving instance DecidableEq for Expr

variable {D : Signature}

private instance (D : Signature) (u : Level) : Decidable (Valid D u) := by
  unfold Valid Level.Canonical
  infer_instance

private instance (D : Signature) (i : Nat) (ls : List Level) :
    Decidable (InstanceOf D i ls) := by
  unfold InstanceOf
  infer_instance

private abbrev Synth (D : Signature) :=
  (G : Ctx) → (e : Expr) → Option { A // Direct D G e A }

private abbrev Compare (D : Signature) :=
  (G : Ctx) → (A B : Expr) → Option { u // Types D G u A B }

private def formation (s : Synth D) (G : Ctx) (A : Expr) :
    Option { u // HasType D G A (.Sort u) } := do
  let ⟨.Sort u, h⟩ ← s G A | none
  return ⟨u, .direct h⟩

private def verify (s : Synth D) (c : Compare D) (G : Ctx) (e A : Expr) :
    Option (PLift (HasType D G e A)) := do
  let ⟨B, h⟩ ← s G e
  if eq : B = A then return ⟨eq ▸ HasType.direct h⟩
  let ⟨_, path⟩ ← c G B A
  return ⟨.change h path⟩

private abbrev Next (D : Signature) (e : Expr) := Option { t // Step D e t }

private def contract (D : Signature) : (e : Expr) → Next D e
  | .Const i ls => do
    if h : InstanceOf D i ls then
      match eq : D.bodyAt i ls with
      | some t => return ⟨t, .delta h eq⟩
      | none => none
    else none
  | .App (.Lam _ b) x => some ⟨b.subst [x], .beta⟩
  | .Fst (.Pair _ a _) => some ⟨a, .fst⟩
  | .Snd (.Pair _ _ b) => some ⟨b, .snd⟩
  | .J _ b (.Refl ..) => some ⟨b, .j⟩
  | .ElimSquash _ b (.MkSquash _ x) => some ⟨.App b x, .squash⟩
  | .UnsquashEmpty (.MkSquash _ x) => some ⟨x, .unpack⟩
  | .ElimNat _ b _ .Zero => some ⟨b, .zero⟩
  | .ElimNat _ b _ (.NatLit 0) => some ⟨b, .litZero⟩
  | .ElimNat m b s (.Succ n) => some ⟨.App (.App s n) (.ElimNat m b s n), .succ⟩
  | .ElimNat m b s (.NatLit (n+1)) =>
    some ⟨.App (.App s (.NatLit n)) (.ElimNat m b s (.NatLit n)), .litSucc⟩
  | _ => none

private def step (D : Signature) (e : Expr) : Next D e :=
  contract D e <|> match e with
  | .App f a => (step D f).map fun ⟨g, h⟩ => ⟨.App g a, .appFn h⟩
  | .Fst p => (step D p).map fun ⟨q, h⟩ => ⟨.Fst q, .fstArg h⟩
  | .Snd p => (step D p).map fun ⟨q, h⟩ => ⟨.Snd q, .sndArg h⟩
  | .J m b p => (step D p).map fun ⟨q, h⟩ => ⟨.J m b q, .path h⟩
  | .ElimSquash m b p => (step D p).map fun ⟨q, h⟩ => ⟨.ElimSquash m b q, .packed h⟩
  | .UnsquashEmpty p => (step D p).map fun ⟨q, h⟩ => ⟨.UnsquashEmpty q, .inner h⟩
  | .ElimNat m b s p => (step D p).map fun ⟨q, h⟩ => ⟨.ElimNat m b s q, .target h⟩
  | _ => none

/- A raw Step is insufficient. Re-synthesize every vertex at the very
universe returned by the rest of the path, in either direction. -/
private def compareTypes (s : Synth D) (c : Compare D) : Compare D := fun G A B => do
  if eq : A = B then
    let ⟨u, h⟩ ← formation s G A
    return ⟨u, eq ▸ Conv.nil h⟩
  if let some ⟨a, ha⟩ := step D A then
    let ⟨u, h⟩ ← formation s G A
    let ⟨v, p⟩ ← c G a B
    if eq : u = v then return ⟨v, .link (eq ▸ h) (.compute ha) p⟩
    else none
  else if let some ⟨b, hb⟩ := step D B then
    let ⟨u, h⟩ ← formation s G B
    let ⟨v, p⟩ ← c G b A
    if eq : u = v then return ⟨v, Conv.symm (.link (eq ▸ h) (.compute hb) p)⟩
    else none
  else
    match A, B with
    | .Pi X Y, .Pi Z W => do
      let ⟨u, dom⟩ ← c G X Z
      let ⟨v, cod⟩ ← c (X :: G) Y W
      let ⟨w, hw⟩ ← formation s (Z :: G) W
      if eq : w = v then return ⟨u.max v, .pi dom cod (eq ▸ hw)⟩
      else none
    | .Squash X, .Squash Y => do
      let ⟨u, p⟩ ← c G X Y
      return ⟨u, .squash p⟩
    | _, _ => none

private def synthesize (s : Synth D) (c : Compare D) : Synth D := fun G e =>
  match e with
  | .Var i =>
    match eq : G[i]? with
    | some A => some ⟨A.shift (i+1) 0, .var eq⟩
    | none => none
  | .Const i ls => if h : InstanceOf D i ls then some ⟨_, .const h⟩ else none
  | .Sort u => if h : Valid D u then some ⟨_, .sort h⟩ else none
  | .Unit u => if h : Valid D u then some ⟨_, .unit h⟩ else none
  | .Triv u => if h : Valid D u then some ⟨_, .triv h⟩ else none
  | .Empty u => if h : Valid D u then some ⟨_, .empty h⟩ else none
  | .SEmpty u => if h : Valid D u then some ⟨_, .sempty h⟩ else none
  | .Pi A B => do
    let ⟨_, a⟩ ← formation s G A
    let ⟨_, b⟩ ← formation s (A :: G) B
    return ⟨_, .pi a b⟩
  | .Sigma A B => do
    let ⟨_, a⟩ ← formation s G A
    let ⟨_, b⟩ ← formation s (A :: G) B
    return ⟨_, .sigma a b⟩
  | .Lam A b => do
    let ⟨_, a⟩ ← formation s G A
    let ⟨_, body⟩ ← s (A :: G) b
    return ⟨_, .lam a (.direct body)⟩
  | .App f x => do
    let ⟨.Pi A _, fn⟩ ← s G f | none
    let ⟨arg⟩ ← verify s c G x A
    return ⟨_, .app (.direct fn) arg⟩
  | .Pair T x y => do
    let ⟨_, t⟩ ← formation s G T
    match T with
    | .Sigma A B =>
      let ⟨a⟩ ← verify s c G x A
      let ⟨b⟩ ← verify s c G y (B.subst [x])
      return ⟨_, .pair t (.nil t) a b⟩
    | _ => none
  | .Fst p => do
    let ⟨.Sigma .., h⟩ ← s G p | none
    return ⟨_, .fst (.direct h)⟩
  | .Snd p => do
    let ⟨.Sigma .., h⟩ ← s G p | none
    return ⟨_, .snd (.direct h)⟩
  | .ElimEmpty m t => do
    let ⟨.Empty u, h⟩ ← s G t | none
    let ⟨_, fam⟩ ← formation s (.Empty u :: G) (fresh m)
    return ⟨_, .elimEmpty (.direct h) fam⟩
  | .ElimSEmpty m t => do
    let ⟨.SEmpty u, h⟩ ← s G t | none
    let ⟨_, fam⟩ ← formation s (.SEmpty u :: G) (fresh m)
    return ⟨_, .elimSEmpty (.direct h) fam⟩
  | .Id A x y => do
    let ⟨_, a⟩ ← formation s G A
    let ⟨l⟩ ← verify s c G x A
    let ⟨r⟩ ← verify s c G y A
    return ⟨_, .id a l r⟩
  | .Refl A x => do
    let ⟨_, a⟩ ← formation s G A
    let ⟨l⟩ ← verify s c G x A
    return ⟨_, .refl a l⟩
  | .J m b p => do
    let ⟨.Id A x _, path⟩ ← s G p | none
    let H := .Id (A.shift 1 0) (x.shift 1 0) (.Var 0) :: A :: G
    let ⟨_, fam⟩ ← formation s H (fresh (fresh m))
    let ⟨base⟩ ← verify s c G b (.App (.App m x) (.Refl A x))
    return ⟨_, .j (.direct path) .intro fam base⟩
  | .SEq A x y => do
    let ⟨_, a⟩ ← formation s G A
    let ⟨l⟩ ← verify s c G x A
    let ⟨r⟩ ← verify s c G y A
    return ⟨_, .seq a l r⟩
  | .SRefl A x => do
    let ⟨_, a⟩ ← formation s G A
    let ⟨l⟩ ← verify s c G x A
    return ⟨_, .srefl a l⟩
  | .Squash A => do
    let ⟨_, a⟩ ← formation s G A
    return ⟨_, .squash a⟩
  | .MkSquash A x => do
    let ⟨_, a⟩ ← formation s G A
    let ⟨l⟩ ← verify s c G x A
    return ⟨_, .mkSquash a l⟩
  | .ElimSquash m b p => do
    let ⟨.Squash A, h⟩ ← s G p | none
    let ⟨_, fam⟩ ← formation s (.Squash A :: G) (fresh m)
    let ⟨branch⟩ ← verify s c G b (squashBranch A m)
    return ⟨_, .elimSquash (.direct h) fam branch⟩
  | .UnsquashEmpty p => do
    let ⟨.Squash (.Empty _), h⟩ ← s G p | none
    return ⟨_, .unsquashEmpty (.direct h)⟩
  | .Nat => some ⟨_, .nat⟩
  | .Zero => some ⟨_, .zero⟩
  | .NatLit _ => some ⟨_, .natLit⟩
  | .Succ n => do
    let ⟨h⟩ ← verify s c G n .Nat
    return ⟨_, .succ h⟩
  | .ElimNat m b f n => do
    let ⟨_, fam⟩ ← formation s (.Nat :: G) (fresh m)
    let ⟨base⟩ ← verify s c G b (.App m .Zero)
    let ⟨branch⟩ ← verify s c G f (natStep m)
    let ⟨h⟩ ← verify s c G n .Nat
    return ⟨_, .elimNat fam base branch h⟩

private def search (D : Signature) : Nat → Synth D × Compare D
  | 0 => (fun _ _ => none, fun _ _ _ => none)
  | n+1 =>
    let (s, c) := search D n
    (synthesize s c, compareTypes s c)

/-- Suggested search depth. Each recursive synthesis or comparison uses
the preceding layer. Siblings share the same depth allowance. -/
def fuel : Nat := 64

def infer (D : Signature) (n : Nat) (G : Ctx) (e : Expr) : Option Expr :=
  ((search D n).1 G e).map Subtype.val

/-- Compare types, returning the common universe on success. -/
def convert (D : Signature) (n : Nat) (G : Ctx) (A B : Expr) : Option Level :=
  ((search D n).2 G A B).map Subtype.val

def check (D : Signature) (n : Nat) (G : Ctx) (e A : Expr) : Bool :=
  (verify (search D n).1 (search D n).2 G e A).isSome

variable {n : Nat} {G : Ctx} {e A B : Expr} {u : Level}

private theorem recover {α : Type} {P : α → Prop} {x : α} {r : Option (Subtype P)}
    (h : r.map Subtype.val = some x) : P x := by
  cases r with
  | none => contradiction
  | some y =>
    cases h
    exact y.property

theorem infer_sound (h : infer D n G e = some A) : HasType D G e A :=
  .direct (recover h)

theorem convert_sound (h : convert D n G A B = some u) : Conv D G (.Sort u) A B :=
  recover (P := fun v => Types D G v A B) h

theorem check_sound (h : check D n G e A = true) : HasType D G e A :=
  ((verify (search D n).1 (search D n).2 G e A).get h).down

/- Executable regressions. -/
private def emptySig : Signature := ⟨0, fun _ => none, fun _ _ => .Nat, fun _ _ => none⟩

#guard check emptySig fuel [] (.Lam (.Sort .zero) (.Lam (.Var 0) (.Var 0)))
  (.Pi (.Sort .zero) (.Pi (.Var 0) (.Var 1)))
#guard check emptySig fuel [] (.ElimNat (.Lam .Nat .Nat) (.NatLit 2)
  (.Lam .Nat (.Lam .Nat (.Succ (.Var 0)))) (.NatLit 3)) .Nat
#guard check emptySig fuel [] (.J (.Lam .Nat (.Lam (.Id .Nat .Zero (.Var 0)) .Nat))
  .Zero (.Refl .Nat .Zero)) .Nat
#guard !check emptySig fuel [] (.J (.Lam .Nat (.Lam (.Id .Nat .Zero .Zero) .Nat))
  .Zero (.Refl .Nat .Zero)) .Nat
#guard check emptySig fuel [] (.ElimSquash (.Lam (.Squash .Nat) .Nat)
  (.Lam .Nat (.MkSquash .Nat (.Var 0))) (.MkSquash .Nat .Zero)) (.Squash .Nat)
#guard !check emptySig fuel [] (.App (.Lam .Nat (.Var 0)) (.Triv .zero)) .Nat
#guard !check emptySig fuel [] (.Unit (.param 0)) (.Sort (.param 0))
#guard !check emptySig 0 [] .Zero .Nat
#guard (convert emptySig 1 [] (.App (.Lam .Nat .Nat) .Zero) .Nat).isNone
#guard (convert emptySig fuel [] (.App (.Lam .Nat .Nat) .Zero) .Nat) == some Level.zero
-- A raw beta contraction here would discard an ill-typed argument.
#guard (convert emptySig fuel [] (.App (.Lam .Nat .Nat) (.Triv .zero)) .Nat).isNone
#guard check emptySig fuel [] (.Snd (.Pair (.Sigma .Nat .Nat) .Zero (.NatLit 1))) .Nat
#guard check emptySig fuel [.Squash (.Empty .zero)] (.UnsquashEmpty (.Var 0)) (.Empty .zero)

private def aliasSig : Signature :=
  ⟨0, fun i => if i = 0 then some 0 else none, fun _ _ => .Sort .zero, fun _ _ => some .Nat⟩

#guard check aliasSig fuel [] .Zero (.Const 0 [])
#guard (infer aliasSig fuel [] (.Const 0 [.zero])).isNone

end K1.CheckSound
