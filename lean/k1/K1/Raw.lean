import K1.GpdNat

namespace K1.Raw

open Gpd.Interp.Test.Spine

/-! Realizers are raw expressions. Each decoded type carries a partial
equivalence relation on realizers. Universe equality means decoding to
the same relation. Only Sort consults the table of smaller universes. -/

abbrev Rel := Expr → Expr → Prop

structure Stable (R : Rel) : Prop where
  symm : ∀ {x y}, R x y → R y x
  trans : ∀ {x y z}, R x y → R y z → R x z
  step : ∀ {x y z}, Step bare x y → (R x z ↔ R y z)

section
variable {R S : Rel} {x y z A B : Expr} {n m : Nat}

theorem Stable.right (p : Stable R) (s : Step bare x y) : R z x ↔ R z y :=
  ⟨fun h => p.symm ((p.step s).mp (p.symm h)),
   fun h => p.symm ((p.step s).mpr (p.symm h))⟩

end
inductive Number : Expr → Nat → Prop where
  | zero : Number .Zero 0
  | lit : Number (.NatLit k) k
  | succ : Number x k → Number (.Succ x) (k+1)
  | step : Step bare x y → Number y k → Number x k

section
variable {x y : Expr} {n m : Nat}
theorem Number.after (s : Step bare x y) : Number x n ↔ Number y n := by
  refine ⟨?_, .step s⟩
  intro h
  cases h with
  | step t h => cases step_unique s t; exact h
  | _ => cases s

theorem Number.unique (h : Number x n) (k : Number x m) : n = m := by
  induction h generalizing m with
  | step s _ ih => exact ih ((after s).mp k)
  | zero | lit => cases k with
    | step s => cases s
    | _ => rfl
  | succ _ ih => cases k with
    | step s => cases s
    | succ h => rw [ih h]

end
def numbers : Rel := fun a b => ∃ i, Number a i ∧ Number b i

def functions (D : Rel) (F : Expr → Rel) : Rel :=
  fun f g => ∀ a b, D a b → F a (.App f a) (.App g b)

def pairs (D : Rel) (F : Expr → Rel) : Rel :=
  fun p q => D (.Fst p) (.Fst q) ∧ F (.Fst p) (.Snd p) (.Snd q)

def path (p : Expr) := ∃ C a, Whnf bare p (.Refl C a)
def Based (D : Rel) (x p : Expr) := ∃ C a, Whnf bare p (.Refl C a) ∧ D x a

theorem Based.path {D x p} (h : Based D x p) : path p := by
  obtain ⟨_,_,w,_⟩ := h
  exact ⟨_,_,w⟩

theorem Based.align {D x y p} (d : Stable D) (h : Based D x p) (g : Based D y p) :
    D x y := by
  obtain ⟨_,_,l,a⟩ := h
  obtain ⟨_,_,r,b⟩ := g
  cases whnf_unique l r
  exact d.trans a (d.symm b)

theorem Stable.based {D x y} (d : Stable D) (r : D x y) : Based D x = Based D y := by
  funext p
  apply propext
  constructor
  · rintro ⟨_,_,w,a⟩; exact ⟨_,_,w,d.trans (d.symm r) a⟩
  · rintro ⟨_,_,w,a⟩; exact ⟨_,_,w,d.trans r a⟩

def packed (D : Rel) (p : Expr) := ∃ C a, Whnf bare p (.MkSquash C a) ∧ D a a

def rank (u : Level) := u.eval (fun _ => 0)

/-- A finite observation follows domain edges (none) and fiber edges
(some a). Ignore fibers outside the domain. This retains the information
needed for dependent elimination even when a function space is empty. -/
abbrev Tree := List (Option Expr) → Rel

def leaf (r : Rel) : Tree := fun _ => r

def node (r : Rel) (D : Tree) (F : Expr → Tree) : Tree
  | [] => r
  | none :: t => D t
  | some a :: t => fun x y => D [] a a ∧ F a t x y

def fnTree (D : Tree) (F : Expr → Tree) :=
  node (functions (D []) (fun a => F a [])) D F

def pairTree (D : Tree) (F : Expr → Tree) :=
  node (pairs (D []) (fun a => F a [])) D F

inductive Code (n : Nat) (lower : ∀ i, i < n → Rel) : Expr → Tree → Prop where
  | step : Step bare A B → Code n lower B R → Code n lower A R
  | sort (h : rank u < n) : Code n lower (.Sort u) (leaf (lower (rank u) h))
  | pi {D : Tree} {F : Expr → Tree} : Code n lower A D →
      (∀ a, D [] a a → Code n lower (B.subst [a]) (F a)) →
      (∀ a b, D [] a b → F a = F b) → Code n lower (.Pi A B) (fnTree D F)
  | sigma {D : Tree} {F : Expr → Tree} : Code n lower A D →
      (∀ a, D [] a a → Code n lower (B.subst [a]) (F a)) →
      (∀ a b, D [] a b → F a = F b) → Code n lower (.Sigma A B) (pairTree D F)
  | unit : Code n lower (.Unit u) (leaf fun _ _ => True)
  | empty : Code n lower (.Empty u) (leaf fun _ _ => False)
  | sempty : Code n lower (.SEmpty u) (leaf fun _ _ => False)
  | id : Code n lower A R → Code n lower (.Id A x y) (leaf fun p q => R [] x y ∧ Based (R []) x p ∧ Based (R []) x q)
  | seq : Code n lower A R → Code n lower (.SEq A x y) (leaf fun _ _ => R [] x y)
  | squash : Code n lower A R → Code n lower (.Squash A) (leaf fun p q => packed (R []) p ∧ packed (R []) q)
  | nat : Code n lower .Nat (leaf numbers)

variable {R S : Tree} {x y z A B : Expr} {n m : Nat}
def universeRel (n : Nat) : Rel :=
  fun a b => ∃ R, Code n (fun i _ => universeRel i) a R ∧ Code n (fun i _ => universeRel i) b R
termination_by n

abbrev Decodes (n : Nat) := Code n (fun i _ => universeRel i)

theorem universe_iff : universeRel n A B ↔ ∃ R, Decodes n A R ∧ Decodes n B R := by
  rw [universeRel]

variable {L : ∀ i, i < n → Rel}

theorem Code.after (s : Step bare A B) : Code n L A R ↔ Code n L B R := by
  refine ⟨?_, .step s⟩
  intro h
  cases h with
  | step t h => cases step_unique s t; exact h
  | _ => cases s

theorem liftCode (h : Decodes n A R) (le : n ≤ m) : Decodes m A R := by
  induction h with
  | sort t => exact .sort (Nat.lt_of_lt_of_le t le)
  | step s _ ih => exact .step s ih
  | pi _ _ e d f => exact .pi d f e
  | sigma _ _ e d f => exact .sigma d f e
  | id _ ih => exact .id ih
  | seq _ ih => exact .seq ih
  | squash _ ih => exact .squash ih
  | unit => exact .unit
  | empty => exact .empty
  | sempty => exact .sempty
  | nat => exact .nat

private theorem whnfAfter (s : Step bare x y) : Whnf bare x z ↔ Whnf bare y z := by
  refine ⟨?_, .more s⟩
  intro h
  cases h with
  | done d => exact False.elim (d _ s)
  | more t h => cases step_unique s t; exact h

private theorem pathAfter {D a} (s : Step bare x y) : Based D a x ↔ Based D a y := by
  simp only [Based, whnfAfter s]

private theorem packedAfter {T : Rel} (s : Step bare x y) : packed T x ↔ packed T y := by
  simp only [packed, whnfAfter s]

theorem Stable.leftSelf {R : Rel} (p : Stable R) (h : R x y) : R x x := p.trans h (p.symm h)

private theorem stableFunctions {R : Rel} {F : Expr → Rel} (d : Stable R)
    (f : ∀ a, R a a → Stable (F a)) (e : ∀ a b, R a b → F a = F b) :
    Stable (functions R F) where
  symm h a b r := by
    have k := h b a (d.symm r)
    rw [← e a b r] at k
    exact (f a (d.leftSelf r)).symm k
  trans h k a b r :=
    (f a (d.leftSelf r)).trans (h a a (d.leftSelf r)) (k a b r)
  step s := by
    constructor <;> intro h a b r
    · exact ((f a (d.leftSelf r)).step (.appFn s)).mp (h a b r)
    · exact ((f a (d.leftSelf r)).step (.appFn s)).mpr (h a b r)

private theorem stablePairs {R : Rel} {F : Expr → Rel} (d : Stable R)
    (f : ∀ a, R a a → Stable (F a)) (e : ∀ a b, R a b → F a = F b) :
    Stable (pairs R F) where
  symm h := by
    refine ⟨d.symm h.1, ?_⟩
    rw [← e _ _ h.1]
    exact (f _ (d.leftSelf h.1)).symm h.2
  trans h k := by
    refine ⟨d.trans h.1 k.1, (f _ (d.leftSelf h.1)).trans h.2 ?_⟩
    rw [e _ _ h.1]
    exact k.2
  step := by
    intro p q t s
    have a := d.step (z := .Fst t) (.fstArg s)
    unfold pairs
    rw [a]
    apply and_congr_right
    intro h
    have r := d.leftSelf h
    rw [e _ _ ((d.step (.fstArg s)).mpr r)]
    exact (f _ r).step (.sndArg s)

private theorem stableCode (low : ∀ i h, Stable (L i h)) (h : Code n L A R) :
    Stable (R []) := by
  induction h with
  | step _ _ ih => exact ih
  | sort t => exact low _ t
  | pi _ _ e d f =>
    rename_i D F _ _
    exact stableFunctions (F := fun a => F a []) d f (fun a b h => congrFun (e a b h) [])
  | sigma _ _ e d f =>
    rename_i D F _ _
    exact stablePairs (F := fun a => F a []) d f (fun a b h => congrFun (e a b h) [])
  | unit | empty | sempty | seq => exact ⟨fun h => h, fun h _ => h, fun _ => Iff.rfl⟩
  | id =>
    exact ⟨fun h => ⟨h.1,h.2.2,h.2.1⟩, fun h k => ⟨h.1,h.2.1,k.2.2⟩,
      fun s => and_congr_right' (and_congr_left' (pathAfter s))⟩
  | squash =>
    exact ⟨fun h => h.symm, fun h k => ⟨h.1,k.2⟩, fun s => and_congr_left' (packedAfter s)⟩
  | nat =>
    constructor
    · rintro _ _ ⟨i,a,b⟩; exact ⟨i,b,a⟩
    · rintro _ _ _ ⟨i,a,b⟩ ⟨j,c,d⟩
      cases b.unique c
      exact ⟨i,a,d⟩
    · intro x y z s
      simp only [leaf, numbers, Number.after s]

private theorem uniqueCode (low : ∀ i h, Stable (L i h)) (h : Code n L A R)
    (k : Code n L A S) : R = S := by
  induction h generalizing S with
  | step s _ ih => exact ih ((Code.after s).mp k)
  | pi d _ _ idom ifib =>
    cases k with
    | step s => cases s
    | pi d' f' =>
      cases idom d'
      funext t
      cases t with
      | cons a t =>
        cases a with
        | none => rfl
        | some a =>
          funext x y
          apply propext
          apply and_congr_right
          intro h
          rw [ifib a h (f' a h)]
      | nil =>
          funext p q
          apply propext
          simp only [fnTree, pairTree, node, functions, pairs]
          refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun r => ?_
          have t := (stableCode low d).leftSelf r
          rw [ifib a t (f' a t)]
  | sigma d _ _ idom ifib =>
    cases k with
    | step s => cases s
    | sigma d' f' =>
      cases idom d'
      funext t
      cases t with
      | cons a t =>
        cases a with
        | none => rfl
        | some a =>
          funext x y
          apply propext
          apply and_congr_right
          intro h
          rw [ifib a h (f' a h)]
      | nil =>
          funext p q
          apply propext
          simp only [fnTree, pairTree, node, functions, pairs]
          apply and_congr_right
          intro r
          have t := (stableCode low d).leftSelf r
          rw [ifib _ t (f' _ t)]
  | id _ ih | seq _ ih | squash _ ih =>
    cases k with
    | step s => cases s
    | _ => rename_i d; rw [ih d]
  | sort | nat | unit | empty | sempty =>
    cases k with
    | step s => cases s
    | _ => rfl

theorem stableUniverse (n : Nat) : Stable (universeRel n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    constructor
    · intro x y h
      obtain ⟨R,a,b⟩ := universe_iff.mp h
      exact universe_iff.mpr ⟨R,b,a⟩
    · intro x y z h k
      obtain ⟨R,a,b⟩ := universe_iff.mp h
      obtain ⟨S,c,d⟩ := universe_iff.mp k
      cases uniqueCode ih b c
      exact universe_iff.mpr ⟨R,a,d⟩
    · intro x y z s
      simp only [universe_iff, Code.after s]

theorem stable (h : Decodes n A R) : Stable (R []) := stableCode (fun i _ => stableUniverse i) h

theorem unique (h : Decodes n A R) (k : Decodes m A S) : R = S :=
  uniqueCode (fun i _ => stableUniverse i) (liftCode h (Nat.le_max_left n m))
    (liftCode k (Nat.le_max_right n m))

end K1.Raw
