import K1.Typing

namespace K1
/-- A finite weak-head trace. Forcing frames can also normalize the operand
of a stuck eliminator. Rust may retain that original operand instead. -/
inductive Whnf (D : Signature) : Expr → Expr → Prop where
  | done : (∀ y, ¬ Step D x y) → Whnf D x x
  | more : Step D x y → Whnf D y z → Whnf D x z

/-- Only these heads dispatch to extensionality or irrelevance. -/
def usesRigid : Expr → Prop
  | .Pi .. | .Sigma .. | .Unit .. | .Empty .. | .SEq .. | .SEmpty .. | .Squash .. => False
  | _ => True

/-
Comparison traces, separate from the typed equivalence closure below.
S is the graph of synthesis (not arbitrary checking at a chosen type).
These are success rules on already checked inputs, not typing evidence.
-/
namespace Check
mutual
inductive Equal (D : Signature) (S : Ctx → Expr → Expr → Prop) :
    Ctx → Expr → Expr → Expr → Prop where
  | same : Equal D S G T a a
  | unit : Whnf D T (.Unit u) → Equal D S G T a b
  | empty : Whnf D T (.Empty u) → Equal D S G T a b
  | sempty : Whnf D T (.SEmpty u) → Equal D S G T a b
  | seq : Whnf D T (.SEq A x y) → Equal D S G T a b
  | squash : Whnf D T (.Squash A) → Equal D S G T a b
  | pi : Whnf D T (.Pi A B) → Equal D S (A :: G) B (fresh f) (fresh g) →
      Equal D S G T f g
  | sigma : Whnf D T (.Sigma A B) → Equal D S G A (.Fst p) (.Fst q) →
      Equal D S G (B.subst [.Fst p]) (.Snd p) (.Snd q) → Equal D S G T p q
  | rigid : Whnf D T H → usesRigid H → Rigid D S G a b → Equal D S G T a b

inductive Term (D : Signature) (S : Ctx → Expr → Expr → Prop) : Ctx → Expr → Expr → Prop where
  | intro : S G a T → Equal D S G T a b → Term D S G a b

inductive Family (D : Signature) (S : Ctx → Expr → Expr → Prop) : Ctx → Expr → Expr → Prop where
  | intro : S G a T → S G b U → Rigid D S G T U → Equal D S G T a b → Family D S G a b

inductive Rigid (D : Signature) (S : Ctx → Expr → Expr → Prop) : Ctx → Expr → Expr → Prop where
  | same : Rigid D S G a a
  | heads : Whnf D a x → Whnf D b y → MatchHead D S G x y → Rigid D S G a b

inductive MatchHead (D : Signature) (S : Ctx → Expr → Expr → Prop) :
    Ctx → Expr → Expr → Prop where
  | var : MatchHead D S G (.Var i) (.Var i)
  | const : MatchHead D S G (.Const i ls) (.Const i ls)
  | sort : MatchHead D S G (.Sort u) (.Sort u)
  | unit : MatchHead D S G (.Unit u) (.Unit u)
  | triv : MatchHead D S G (.Triv u) (.Triv u)
  | empty : MatchHead D S G (.Empty u) (.Empty u)
  | sempty : MatchHead D S G (.SEmpty u) (.SEmpty u)
  | pi : Rigid D S G A C → Rigid D S (A :: G) B E → MatchHead D S G (.Pi A B) (.Pi C E)
  | sigma : Rigid D S G A C → Rigid D S (A :: G) B E →
      MatchHead D S G (.Sigma A B) (.Sigma C E)
  -- Traverse matching spines from the head out. Prefixes stay rigid.
  | app : Rigid D S G f g → Term D S G x y → MatchHead D S G (.App f x) (.App g y)
  | fst : Rigid D S G p q → MatchHead D S G (.Fst p) (.Fst q)
  | snd : Rigid D S G p q → MatchHead D S G (.Snd p) (.Snd q)
  | squash : Rigid D S G A C → MatchHead D S G (.Squash A) (.Squash C)
  | id : Rigid D S G A C → Equal D S G A x z → Equal D S G A y w →
      MatchHead D S G (.Id A x y) (.Id C z w)
  | seq : Rigid D S G A C → Equal D S G A x z → Equal D S G A y w →
      MatchHead D S G (.SEq A x y) (.SEq C z w)
  | refl : Rigid D S G A C → Equal D S G A x y → MatchHead D S G (.Refl A x) (.Refl C y)
  | elimEmpty : Family D S G m n → Term D S G x y →
      MatchHead D S G (.ElimEmpty m x) (.ElimEmpty n y)
  | elimSEmpty : Family D S G m n → Term D S G x y →
      MatchHead D S G (.ElimSEmpty m x) (.ElimSEmpty n y)
  | unsquash : MatchHead D S G (.UnsquashEmpty p) (.UnsquashEmpty q)
  | j : Family D S G m n → Term D S G p q → Term D S G b c →
      MatchHead D S G (.J m b p) (.J n c q)
  | nat : MatchHead D S G .Nat .Nat
  | zero : MatchHead D S G .Zero .Zero
  | lit : MatchHead D S G (.NatLit n) (.NatLit n)
  | zeroLit : MatchHead D S G .Zero (.NatLit 0)
  | litZero : MatchHead D S G (.NatLit 0) .Zero
  | succ : Rigid D S G x y → MatchHead D S G (.Succ x) (.Succ y)
  | succLit : Rigid D S G x (.NatLit n) → MatchHead D S G (.Succ x) (.NatLit (n+1))
  | litSucc : Rigid D S G x (.NatLit n) → MatchHead D S G (.NatLit (n+1)) (.Succ x)
  | elimNat : Family D S G m n → Term D S G b c → Term D S G s r → Rigid D S G x y →
      MatchHead D S G (.ElimNat m b s x) (.ElimNat n c r y)
end

abbrev Types := Rigid

end Check

variable {D : Signature} {G : Ctx} {A B C E a b c x y z w p q f g : Expr} {u v : Level}

/-- Type comparison uses a common universe. -/
abbrev Types (D : Signature) (G : Ctx) (u : Level) := Conv D G (.Sort u)

namespace Conv

-- Project the path induction principle out of the mutual recursor.
private theorem pathInd {P : Ctx → Expr → Expr → Expr → Prop}
    (base : ∀ {H t r}, HasType D H r t → P H t r r)
    (forward : ∀ {H t r s l}, HasType D H r t → Edge D H t r s →
      Conv D H t s l → P H t s l → P H t r l)
    (reverse : ∀ {H t r s l}, HasType D H r t → Edge D H t s r →
      Conv D H t s l → P H t s l → P H t r l)
    (h : Conv D G A a b) : P G A a b := by
  apply Conv.rec (motive_1 := fun _ _ _ _ => True) (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun H t r s _ => P H t r s) (motive_4 := fun _ _ _ _ _ => True)
    (t := h)
  all_goals intros
  all_goals first | trivial | apply base; assumption | apply forward <;> assumption |
    apply reverse <;> assumption

theorem left (h : Conv D G A a b) : HasType D G a A := by
  cases h <;> assumption

theorem right (h : Conv D G A a b) : HasType D G b A := by
  apply pathInd (P := fun H t _ r => HasType D H r t) _ _ _ h <;> intros <;> assumption

/-- An interpretation indexed by typing evidence need only agree on
edges whose two endpoints are typed at the common type. -/
theorem invariant {α : Sort _} (h : Conv D G A a b)
    (F : ∀ x, HasType D G x A → α)
    (step : ∀ {x y} (l : HasType D G x A) (r : HasType D G y A),
      Edge D G A x y → F x l = F y r) :
    F a h.left = F b h.right := by
  refine pathInd (P := fun H t x y =>
    ∀ (f : ∀ z, HasType D H z t → α),
      (∀ {i j} (l : HasType D H i t) (r : HasType D H j t),
        Edge D H t i j → f i l = f j r) →
      ∀ (l : HasType D H x t) (r : HasType D H y t), f x l = f y r)
    ?_ ?_ ?_ h F step h.left h.right
  · intro _ _ _ _ _ _ _ _; rfl
  · intro _ _ _ _ _ l e c ih f d _ r
    exact (d l c.left e).trans (ih f d c.left r)
  · intro _ _ _ _ _ l e c ih f d _ r
    exact (d c.left l e).symm.trans (ih f d c.left r)

theorem refl (ha : HasType D G a A) : Conv D G A a a := .nil ha

theorem trans (h : Conv D G A a b) (k : Conv D G A b c) : Conv D G A a c := by
  refine pathInd (P := fun H t r s => ∀ l, Conv D H t s l → Conv D H t r l) ?_ ?_ ?_ h c k
  · exact fun _ _ k => k
  · exact fun hr e _ ih _ k => .link hr e (ih _ k)
  · exact fun hr e _ ih _ k => .back hr e (ih _ k)

theorem symm (h : Conv D G A a b) : Conv D G A b a := by
  apply pathInd (P := fun H t r s => Conv D H t s r) _ _ _ h
  · exact fun hr => .nil hr
  · exact fun hr e tail ih => ih.trans (.back tail.left e (.nil hr))
  · exact fun hr e tail ih => ih.trans (.link tail.left e (.nil hr))

theorem equivalence (D : Signature) (G : Ctx) (A : Expr) :
    Equivalence (fun a b : {e // HasType D G e A} => Conv D G A a.val b.val) :=
  ⟨fun a => refl a.property, fun h => symm h, fun h k => trans h k⟩

theorem single (ha : HasType D G a A) (hb : HasType D G b A)
    (e : Edge D G A a b) : Conv D G A a b := .link ha e (.nil hb)

theorem pi (h : Types D G u A C) (k : Types D (A :: G) v B E)
    (he : HasType D (C :: G) E (.Sort v)) :
    Types D G (u.max v) (.Pi A B) (.Pi C E) :=
  single (.direct (.pi h.left k.left)) (.direct (.pi h.right he)) (.pi h k)

theorem sigma (h : Types D G u A C) (k : Types D (A :: G) v B E)
    (he : HasType D (C :: G) E (.Sort v)) :
    Types D G (u.max v) (.Sigma A B) (.Sigma C E) :=
  single (.direct (.sigma h.left k.left)) (.direct (.sigma h.right he)) (.sigma h k)

theorem id (h : Types D G u A C) (l : Conv D G A x z) (r : Conv D G A y w)
    (hz : HasType D G z C) (hw : HasType D G w C) :
    Types D G u (.Id A x y) (.Id C z w) :=
  single (.direct (.id h.left l.left r.left)) (.direct (.id h.right hz hw)) (.id h l r)

theorem seq (h : Types D G u A C) (l : Conv D G A x z) (r : Conv D G A y w)
    (hz : HasType D G z C) (hw : HasType D G w C) :
    Types D G u (.SEq A x y) (.SEq C z w) :=
  single (.direct (.seq h.left l.left r.left)) (.direct (.seq h.right hz hw)) (.seq h l r)

theorem squash (h : Types D G u A C) : Types D G u (.Squash A) (.Squash C) :=
  single (.direct (.squash h.left)) (.direct (.squash h.right)) (.squash h)

theorem succ (h : Conv D G .Nat a b) : Conv D G .Nat (.Succ a) (.Succ b) :=
  single (.direct (.succ h.left)) (.direct (.succ h.right)) (.succ h)

theorem fst (h : Conv D G (.Sigma A B) p q) : Conv D G A (.Fst p) (.Fst q) :=
  single (.direct (.fst h.left)) (.direct (.fst h.right)) (.fst h)

theorem snd (h : Conv D G (.Sigma A B) p q)
    (hq : HasType D G (.Snd q) (B.subst [.Fst p])) :
    Conv D G (B.subst [.Fst p]) (.Snd p) (.Snd q) :=
  single (.direct (.snd h.left)) hq (.snd h)

theorem pi_eta (hf : HasType D G f (.Pi A B)) (hg : HasType D G g (.Pi A B))
    (k : Conv D (A :: G) B (fresh f) (fresh g)) : Conv D G (.Pi A B) f g :=
  single hf hg (.piEta k)

theorem sigma_eta (hp : HasType D G p (.Sigma A B)) (hq : HasType D G q (.Sigma A B))
    (l : Conv D G A (.Fst p) (.Fst q))
    (r : Conv D G (B.subst [.Fst p]) (.Snd p) (.Snd q)) : Conv D G (.Sigma A B) p q :=
  single hp hq (.sigmaEta l r)

end Conv

def iterSucc : Nat → Expr
  | 0 => .Zero
  | n + 1 => .Succ (iterSucc n)

theorem natLit_eq_iterSucc (D : Signature) (G : Ctx) (n : Nat) :
    Conv D G .Nat (.NatLit n) (iterSucc n) := by
  induction n with
  | zero => exact .single (.direct .natLit) (.direct .zero) .litZero
  | succ n ih =>
    exact Conv.trans (.single (.direct .natLit) (.direct (.succ (.direct .natLit))) .litSucc)
      ih.succ

theorem unit_functions (hf : HasType D G f (.Pi .Nat (.Unit u)))
    (hg : HasType D G g (.Pi .Nat (.Unit u))) : Conv D G (.Pi .Nat (.Unit u)) f g :=
  .pi_eta hf hg (.single (.direct (.freshApp hf)) (.direct (.freshApp hg)) .unit)

theorem unit_triangle (hu : Valid D u) (hf : HasType D G f (.Pi .Nat (.Unit u)))
    (hg : HasType D G g (.Pi .Nat (.Unit u))) :
    Conv D G (.Pi .Nat (.Unit u)) f (trivialFn u) ∧
    Conv D G (.Pi .Nat (.Unit u)) g (trivialFn u) ∧ Conv D G (.Pi .Nat (.Unit u)) f g := by
  have l := unit_functions hf (trivialFn_typed hu)
  have r := unit_functions hg (trivialFn_typed hu)
  exact ⟨l, r, l.trans r.symm⟩

/-- The same regression at the comparison layer, without using transitivity. -/
theorem Check.unit_functions (D : Signature) (S : Ctx → Expr → Expr → Prop)
    (G : Ctx) (u : Level) (f g : Expr) : Check.Equal D S G (.Pi .Nat (.Unit u)) f g := by
  apply Check.Equal.pi (A := .Nat) (B := .Unit u)
  · exact .done (by intro y h; cases h)
  · exact .unit (.done (by intro y h; cases h))

/-- Sigma eta observes both components even when neither pair is a constructor. -/
theorem unit_pairs (hp : HasType D G p (.Sigma (.Unit u) (.Unit v)))
    (hq : HasType D G q (.Sigma (.Unit u) (.Unit v))) :
    Conv D G (.Sigma (.Unit u) (.Unit v)) p q :=
  .sigma_eta hp hq
    (.single (.direct (.fst hp)) (.direct (.fst hq)) .unit)
    (.single (.direct (.snd hp)) (.direct (.snd hq)) (.unit (u := v)))

end K1
