import K1.GpdNat

namespace K1.RawOpen

open Gpd.Interp.Test.Spine

/-! A second interpretation of K1, following Raw's partial equivalence
relations and universe hierarchy. We keep free variables and neutral
eliminations. Neutral types, Empty and proof-irrelevant types have the
total relation. This model tests conversion, not consistency.

At identity types, reflexivity and neutral proofs are disjoint. Two
neutral proofs must agree on every variable head. Slot zero is unrestricted.
Slot two records a loop at the unknown number, separated from zero.
Other positive variable indices witness unrelated endpoints. This lets a test
separate a fresh path from a loop even after changing the ambient type.
Eliminating either one by J produces a neutral that cannot have a variable head, so the
result is related at any decoded motive, including a universe. -/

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
/-- A neutral head, including eliminations whose scrutinee is neutral. -/
inductive Head : Expr → Prop where
  | var : Head (.Var i)
  | app : Head f → Head (.App f a)
  | fst : Head p → Head (.Fst p)
  | snd : Head p → Head (.Snd p)
  | j : Head p → Head (.J m b p)
  | nat : Head p → Head (.ElimNat m b s p)
  | empty : Head (.ElimEmpty m p)
  | sempty : Head (.ElimSEmpty m p)

theorem Head.stop {x} (h : Head x) : ∀ y, ¬ Step bare x y := by
  induction h <;> intro y s <;> cases s <;>
    first | solve | apply_assumption; assumption | rename_i h; cases h | rename_i h _; cases h

def Neutral (x : Expr) := ∃ y, Whnf bare x y ∧ Head y

theorem Head.neutral {x} (h : Head x) : Neutral x := ⟨_,.done h.stop,h⟩

theorem Neutral.frame {x} {F : Expr → Expr} (h : Neutral x)
    (s : ∀ {a b}, Step bare a b → Step bare (F a) (F b))
    (f : ∀ {a}, Head a → Head (F a)) : Neutral (F x) := by
  obtain ⟨_,w,d⟩ := h
  induction w with
  | done => exact (f d).neutral
  | more e _ ih =>
    obtain ⟨_,t,r⟩ := ih d
    exact ⟨_,.more (s e) t,r⟩

theorem Neutral.after {x y} (s : Step bare x y) : Neutral x ↔ Neutral y := by
  constructor
  · rintro ⟨_,w,d⟩
    cases w with
    | done h => exact (h _ s).elim
    | more e w => cases step_unique e s; exact ⟨_,w,d⟩
  · exact fun ⟨_,w,d⟩ => ⟨_,.more s w,d⟩

def NoVar (x : Expr) := ∀ i, ¬ Whnf bare x (.Var i)

theorem Neutral.noVarFrame {x} {F : Expr → Expr} (h : Neutral x)
    (s : ∀ {a b}, Step bare a b → Step bare (F a) (F b))
    (f : ∀ {a}, Head a → Head (F a))
    (v : ∀ a i, F a ≠ .Var i) : NoVar (F x) := by
  obtain ⟨_,w,d⟩ := h
  induction w with
  | done => exact fun i t => v _ i (whnf_unique (.done (f d).stop) t)
  | more e _ ih =>
    intro i t
    generalize eq : Expr.Var i = y at t
    cases t with
    | done n => exact n _ (s e)
    | more r u => cases step_unique r (s e); exact ih d i (eq.symm ▸ u)

inductive Num where
  | base
  | unknown
  | next (i : Num)

def numeral : Nat → Num
  | 0 => .base
  | n+1 => .next (numeral n)

inductive Number : Expr → Num → Prop where
  | zero : Number .Zero .base
  | lit : Number (.NatLit k) (numeral k)
  | succ : Number x k → Number (.Succ x) (.next k)
  | dark : Head x → Number x .unknown
  | step : Step bare x y → Number y k → Number x k

section
variable {x y : Expr} {n m : Num}
theorem Number.after (s : Step bare x y) : Number x n ↔ Number y n := by
  refine ⟨?_, .step s⟩
  intro h
  cases h with
  | step t h => cases step_unique s t; exact h
  | dark h => exact (h.stop _ s).elim
  | _ => cases s

theorem Number.unique (h : Number x n) (k : Number x m) : n = m := by
  induction h generalizing m with
  | step s _ ih => exact ih ((after s).mp k)
  | dark h =>
    cases k with
    | step s => exact (h.stop _ s).elim
    | dark => rfl
    | _ => cases h
  | zero | lit => cases k with
    | dark h => cases h
    | step s => cases s
    | _ => rfl
  | succ _ ih => cases k with
    | dark h => cases h
    | step s => cases s
    | succ h => rw [ih h]

theorem Neutral.number (h : Neutral x) : Number x .unknown := by
  obtain ⟨_,w,d⟩ := h
  induction w with
  | done => exact .dark d
  | more e _ ih => exact .step e (ih d)

end
def numbers : Rel := fun a b => ∃ i, Number a i ∧ Number b i

def functions (D : Rel) (F : Expr → Rel) : Rel :=
  fun f g => ∀ a b, D a b → F a (.App f a) (.App g b)

def pairs (D : Rel) (F : Expr → Rel) : Rel :=
  fun p q => D (.Fst p) (.Fst q) ∧ F (.Fst p) (.Snd p) (.Snd q)

def path (p : Expr) := ∃ C a, Whnf bare p (.Refl C a)
theorem Neutral.noPath {x} (n : Neutral x) (p : path x) : False := by
  obtain ⟨_,w,h⟩ := n
  obtain ⟨_,_,t⟩ := p
  cases whnf_unique w t
  cases h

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

/-- The root compares proofs. A single domain edge probes the target
class, longer domain trails probe the source, and a fiber edge exposes
the whole underlying tree. This lets J recover its endpoint and domain
even when the principal argument has been converted. -/
def ident (D : Tree) (x y : Expr) : Tree
  | [] => fun p q => (D [] x y ∧ path p ∧ path q) ∨ (Neutral p ∧ Neutral q ∧
      (∀ i, Whnf bare p (.Var i) ↔ Whnf bare q (.Var i)) ∧
      (∀ i, Whnf bare p (.Var (i+1)) →
        if i = 1 then D = leaf numbers ∧ D [] x (.Var 1) ∧ D [] y (.Var 1)
        else ¬ D [] x y))
  | none :: t => fun p _ => ∃ a, p = .Refl .Nat a ∧
      (if t.isEmpty then D [] y a else D [] x a)
  | some _ :: t => D t

theorem Stable.identEq {D : Tree} {x y z w} (d : Stable (D [])) (l : D [] x z) (r : D [] y w) :
    ident D x y = ident D z w := by
  have e : D [] x y = D [] z w := propext ⟨fun h => d.trans (d.symm l) (d.trans h r),
    fun h => d.trans l (d.trans h (d.symm r))⟩
  have f : D [] y = D [] w := funext fun a => propext
    ⟨fun h => d.trans (d.symm r) h,fun h => d.trans r h⟩
  have g : D [] x = D [] z := funext fun a => propext
    ⟨fun h => d.trans (d.symm l) h,fun h => d.trans l h⟩
  funext t
  cases t with
  | nil => simp only [ident,e,f,g]
  | cons a t => cases a <;> simp only [ident,f,g]

inductive Code (n : Nat) (lower : ∀ i, i < n → Rel) : Expr → Tree → Prop where
  | dark : Head A → Code n lower A (leaf fun _ _ => True)
  | step : Step bare A B → Code n lower B R → Code n lower A R
  | sort (h : rank u < n) : Code n lower (.Sort u) (leaf (lower (rank u) h))
  | pi {D : Tree} {F : Expr → Tree} : Code n lower A D →
      (∀ a, D [] a a → Code n lower (B.subst [a]) (F a)) →
      (∀ a b, D [] a b → F a = F b) → Code n lower (.Pi A B) (fnTree D F)
  | sigma {D : Tree} {F : Expr → Tree} : Code n lower A D →
      (∀ a, D [] a a → Code n lower (B.subst [a]) (F a)) →
      (∀ a b, D [] a b → F a = F b) → Code n lower (.Sigma A B) (pairTree D F)
  | unit : Code n lower (.Unit u) (leaf fun _ _ => True)
  | empty : Code n lower (.Empty u) (leaf fun _ _ => True)
  | sempty : Code n lower (.SEmpty u) (leaf fun _ _ => True)
  | id {R : Tree} : Code n lower A R → R [] x x → R [] y y →
      Code n lower (.Id A x y) (ident R x y)
  | seq : Code n lower A R → Code n lower (.SEq A x y) (leaf fun _ _ => True)
  | squash : Code n lower A R → Code n lower (.Squash A) (leaf fun _ _ => True)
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
  | dark h => exact (h.stop _ s).elim
  | _ => cases s

theorem liftCode (h : Decodes n A R) (le : n ≤ m) : Decodes m A R := by
  induction h with
  | sort t => exact .sort (Nat.lt_of_lt_of_le t le)
  | step s _ ih => exact .step s ih
  | pi _ _ e d f => exact .pi d f e
  | sigma _ _ e d f => exact .sigma d f e
  | id _ x y ih => exact .id ih x y
  | dark h => exact .dark h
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
  | unit | empty | sempty | seq | squash | dark => exact ⟨fun h => h, fun h _ => h, fun _ => Iff.rfl⟩
  | id =>
    constructor
    · intro x y h
      exact h.imp (fun z => ⟨z.1,z.2.2,z.2.1⟩) (fun z => ⟨z.2.1,z.1,fun i => (z.2.2.1 i).symm,
        fun i w => z.2.2.2 i ((z.2.2.1 _).mpr w)⟩)
    · intro x y z h k
      rcases h with h|h <;> rcases k with k|k
      · exact .inl ⟨h.1,h.2.1,k.2.2⟩
      · exact (k.1.noPath h.2.2).elim
      · exact (h.2.1.noPath k.2.1).elim
      · exact .inr ⟨h.1,k.2.1,fun i => (h.2.2.1 i).trans (k.2.2.1 i),h.2.2.2⟩
    · intro x y z s
      simp only [ident,path,whnfAfter s,Neutral.after s]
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
    | dark h => cases h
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
    | dark h => cases h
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
  | dark h =>
    cases k with
    | step s => exact (h.stop _ s).elim
    | dark => rfl
    | _ => cases h
  | id _ _ _ ih =>
    cases k with
    | dark h => cases h
    | step s => cases s
    | id d => rw [ih d]
  | seq | squash =>
    cases k with
    | dark h => cases h
    | step s => cases s
    | _ => rfl
  | sort | nat | unit | empty | sempty =>
    cases k with
    | dark h => cases h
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

theorem neutral (d : Decodes n A R) {x y} (l : Neutral x) (r : Neutral y)
    (lx : NoVar x) (ry : NoVar y) : R [] x y := by
  induction d generalizing x y with
  | step _ _ ih => exact ih l r lx ry
  | sort =>
    have go {z} (h : Neutral z) (i : Nat) : Decodes i z (leaf fun _ _ => True) := by
      obtain ⟨_,w,a⟩ := h
      induction w with
      | done => exact .dark a
      | more s _ ih => exact .step s (ih a)
    exact universe_iff.mpr ⟨_,go l _,go r _⟩
  | pi d _ _ _ ih =>
    intro a b e
    exact ih a ((stable d).leftSelf e)
      (l.frame (F := fun t => .App t a) .appFn .app)
      (r.frame (F := fun t => .App t b) .appFn .app)
      (l.noVarFrame (F := fun t => .App t a) .appFn .app (by intros; intro eq; cases eq))
      (r.noVarFrame (F := fun t => .App t b) .appFn .app (by intros; intro eq; cases eq))
  | sigma d _ _ f ih =>
    have p := f (l.frame (F := Expr.Fst) .fstArg .fst) (r.frame (F := Expr.Fst) .fstArg .fst)
      (l.noVarFrame (F := Expr.Fst) .fstArg .fst (by intros; intro eq; cases eq))
      (r.noVarFrame (F := Expr.Fst) .fstArg .fst (by intros; intro eq; cases eq))
    exact ⟨p,ih _ ((stable d).leftSelf p) (l.frame (F := Expr.Snd) .sndArg .snd)
      (r.frame (F := Expr.Snd) .sndArg .snd)
      (l.noVarFrame (F := Expr.Snd) .sndArg .snd (by intros; intro eq; cases eq))
      (r.noVarFrame (F := Expr.Snd) .sndArg .snd (by intros; intro eq; cases eq))⟩
  | id => exact .inr ⟨l,r,fun i => iff_of_false (lx i) (ry i),fun _ w => (lx _ w).elim⟩
  | nat => exact ⟨_,l.number,r.number⟩
  | _ => trivial

end K1.RawOpen
