import K1.GpdSpine

namespace K1.Gpd.Interp.Test.Spine

open GpdFam

/-! Negative tests for raw types. Only a finite observation can fail.
In particular we never assume that every raw term has a weak head form.
A function is tested by opening its binder, so domain changes require
context conversion, even when the codomain expressions are identical. -/

abbrev TestRel := Ctx → Expr → Prop

inductive Elimination : Expr → Prop where
  | app : Elimination (.App f a)
  | fst : Elimination (.Fst p)
  | snd : Elimination (.Snd p)
  | j : Elimination (.J m b p)
  | squash : Elimination (.ElimSquash m b p)
  | unpack : Elimination (.UnsquashEmpty p)
  | nat : Elimination (.ElimNat m b s n)
  | empty : Elimination (.ElimEmpty m t)
  | sempty : Elimination (.ElimSEmpty m t)

inductive Atomic (D : Signature) : Expr → Prop where
  | var : Atomic D (.Var i)
  | sigma : Atomic D (.Sigma A B)
  | empty : Atomic D (.Empty u)
  | sempty : Atomic D (.SEmpty u)
  | id : x ≠ y → Atomic D (.Id A x y)
  | seq : x ≠ y → Atomic D (.SEq A x y)
  | squash : Atomic D (.Squash A)
  | neutral : Elimination t → (∀ y, ¬ Step D t y) → Atomic D t

inductive Reject (D : Signature) (R : TestRel) : Ctx → Expr → Prop where
  | loop : ¬ Nonempty KFam.Section → Reject D R loops.raw kGoal
  | atom : Atomic D T → R G T → Reject D R G T
  | step : Step D S T → Reject D R G T → Reject D R G S
  | pi : Reject D R (A :: G) B → Reject D R G (.Pi A B)

variable {D : Signature} {R : TestRel} {G : Ctx} {S T : Expr}

private theorem rigidAtom (a : Atomic D T) : ∀ y, ¬ Step D T y := by
  cases a <;> first | assumption | intro y s; cases s

theorem reject_step (s : Step D S T) : Reject D R G S ↔ Reject D R G T := by
  refine ⟨?_, .step s⟩
  intro h
  cases h with
  | step t r => cases step_unique s t; exact r
  | loop => cases s
  | atom a _ => exact False.elim (rigidAtom a _ s)
  | pi => cases s

theorem reject_whnf (w : Whnf D S T) : Reject D R G S ↔ Reject D R G T := by
  induction w with
  | done => exact Iff.rfl
  | more s _ ih => exact (reject_step s).trans ih

theorem reject_pi {A B : Expr} : Reject D R G (.Pi A B) ↔ Reject D R (A :: G) B := by
  refine ⟨?_, .pi⟩
  intro h
  cases h with
  | step s => cases s
  | atom a _ => cases a with | neutral b _ => cases b
  | pi r => exact r

theorem reject_schema : Reject D R [] kSchema :=
  .pi (.pi (.pi (.loop no_k_section)))

/-- The two alignments use one motive over the full based path telescope.
The target comparison allows an arbitrary functor into the telescope. -/
def PathDiagram (source target : Prop) :=
  ∃ (C : Groupoid.{1}) (F : GpdFam.{1,0} C) (x : F.Section)
    (M : GpdFam.{1,0} (F.Id x).ext) (p : C ⥤ (F.Id x).ext),
    (source ↔ ¬ Nonempty (M.reindex (F.introId x)).Section) ∧
    (target ↔ ¬ Nonempty (M.reindex p).Section)

theorem reject_branch {s t} (d : PathDiagram s t) (h : t) : s := by
  obtain ⟨_,F,x,M,p,l,r⟩ := d
  apply l.mpr
  rintro ⟨b⟩
  exact r.mp h ⟨(F.depJ x M b).reindex p⟩

def NatDiagram (source target : Prop) :=
  ∃ (C : Groupoid.{1}) (M : GpdFam.{1,0} (natTy C).ext)
    (n : (natTy C).Section), Nonempty (StepTy M).Section ∧
    (source ↔ ¬ Nonempty (atNat M (lit C 0)).Section) ∧
    (target ↔ ¬ Nonempty (atNat M n).Section)

theorem reject_zero {s t} (d : NatDiagram s t) (h : t) : s := by
  obtain ⟨_,M,n,⟨step⟩,l,r⟩ := d
  apply l.mpr
  rintro ⟨z⟩
  exact r.mp h ⟨elimNat M z step n⟩

/-- On sort edges the only tests left apart from binder transport.
The raw common type of a change need not itself be syntactically a sort. -/
inductive Residual (D : Signature) (G : Ctx) : Expr → Expr → Prop where
  | change : Conv D G (.Sort u) A (.Sort v) → Conv D G A x y → Residual D G x y
  | app : Conv D G (.Pi A B) f g → Conv D G A x y →
      B.subst [x] = .Sort v → Residual D G (.App f x) (.App g y)
  | fst : Conv D G (.Sigma (.Sort v) B) p q → Residual D G (.Fst p) (.Fst q)
  | snd : Conv D G (.Sigma A B) p q → B.subst [.Fst p] = .Sort v →
      Residual D G (.Snd p) (.Snd q)
  | sigma : Conv D G (.Sort u) A C → Conv D (A :: G) (.Sort v) B E →
      Residual D G (.Sigma A B) (.Sigma C E)
  | id : Conv D G (.Sort u) A C → Conv D G A x z → Conv D G A y w →
      Residual D G (.Id A x y) (.Id C z w)
  | seq : Conv D G (.Sort u) A C → Conv D G A x z → Conv D G A y w →
      Residual D G (.SEq A x y) (.SEq C z w)
  | squash : Conv D G (.Sort u) A C → Residual D G (.Squash A) (.Squash C)

structure Stable (D : Signature) (R : TestRel) : Prop where
  residual : ∀ {G u S T}, HasType D G S (.Sort u) → HasType D G T (.Sort u) →
    Residual D G S T → (Reject D R G S ↔ Reject D R G T)
  binder : ∀ {G u v A C E}, Conv D G (.Sort u) A C →
    HasType D (A :: G) E (.Sort v) →
    (Reject D R (A :: G) E ↔ Reject D R (C :: G) E)

private def Respects (R : TestRel) (G : Ctx) (U S T : Expr) :=
  ∀ u, U = .Sort u → (R G S ↔ R G T)

set_option maxHeartbeats 800000 in
theorem conv_of_residual [Bare D]
    (step : ∀ {G S T}, Step D S T → (R G S ↔ R G T))
    (pi : ∀ {G A B}, R G (.Pi A B) ↔ R (A :: G) B)
    (residual : ∀ {G u S T}, HasType D G S (.Sort u) → HasType D G T (.Sort u) →
      Residual D G S T → (R G S ↔ R G T))
    (binder : ∀ {G u v A C E}, Conv D G (.Sort u) A C →
      HasType D (A :: G) E (.Sort v) → (R (A :: G) E ↔ R (C :: G) E))
    {u} (h : Conv D G (.Sort u) S T) :
    R G S ↔ R G T := by
  suffices ∀ {H U x y}, Conv D H U x y → Respects R H U x y from this h u rfl
  intro H U x y c
  apply Conv.rec (motive_1 := fun _ _ _ _ => True) (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun g t a b _ => Respects R g t a b)
    (motive_4 := fun g t a b _ => HasType D g a t → HasType D g b t →
      Respects R g t a b) (t := c)
  all_goals intros
  all_goals try exact True.intro
  · exact fun _ _ => Iff.rfl
  · rename_i a _ d _ edge ih
    exact fun v e => (edge d.left a v e).symm.trans (ih v e)
  · rename_i a _ d _ edge ih
    exact fun v e => (edge a d.left v e).trans (ih v e)
  all_goals intro a b v eq
  all_goals try contradiction
  · rename_i s; exact step s
  · rename_i c d _ _
    cases eq
    exact residual a b (.change c d)
  · rename_i c d _ ih
    exact pi.trans (((ih _ rfl).trans (binder c d.right)).trans pi.symm)
  · rename_i c d _ _
    exact residual a b (.sigma c d)
  · rename_i c d f _ _ _
    exact residual a b (.id c d f)
  · rename_i c d f _ _ _
    exact residual a b (.seq c d f)
  · rename_i c _
    exact residual a b (.squash c)
  · rename_i c _
    cases eq
    exact residual a b (.fst c)
  · rename_i c _
    rw [eq] at a b
    exact residual a b (.snd c eq)
  · rename_i c d _ _
    rw [eq] at a b
    exact residual a b (.app c d eq)
  · exact (Bare.struct (by assumption)).elim

theorem reject_conv [Bare D] (ok : Stable D R) {u} (h : Conv D G (.Sort u) S T) :
    Reject D R G S ↔ Reject D R G T :=
  conv_of_residual reject_step reject_pi ok.residual ok.binder h

/-- Local obligations on raw syntax. The missing premise of a search
frame is guarded by its typing, so no substitution principle for arbitrary
ill-formed codomains is required. -/
structure Frames (D : Signature) (R : TestRel) : Prop extends Stable D R where
  app : ∀ {G A B f a}, HasType D G f (.Pi A B) → HasType D G a A →
    Reject D R G (B.subst [a]) → Reject D R (A :: G) B
  fst : ∀ {G A B p}, HasType D G p (.Sigma A B) →
    Reject D R G A → Reject D R G (.Sigma A B)
  snd : ∀ {G A B p}, HasType D G p (.Sigma A B) →
    Reject D R G (B.subst [.Fst p]) → Reject D R G (.Sigma A B)
  pair : ∀ {G A B a b u}, HasType D G a A → HasType D G b (B.subst [a]) →
    HasType D G (.Sigma A B) (.Sort u) →
    Reject D R G (.Sigma A B) → Reject D R G (B.subst [a])
  pack : ∀ {G A x u}, HasType D G A (.Sort u) → HasType D G x A →
    Reject D R G (.Squash A) → Reject D R G A
  unpack : ∀ {G u p}, HasType D G p (.Squash (.Empty u)) →
    Reject D R G (.Empty u) → Reject D R G (.Squash (.Empty u))
  squashCase : ∀ {G A p m v b}, HasType D G p (.Squash A) →
    HasType D (.Squash A :: G) (fresh m) (.Sort v) → HasType D G b (squashBranch A m) →
    Reject D R G (.Squash (.App m p)) → Reject D R G (squashBranch A m)
  path : ∀ {G A x y p H m v}, HasType D G p (.Id A x y) → JScope G A x H →
    HasType D H (fresh (fresh m)) (.Sort v) →
    PathDiagram (Reject D R G (.App (.App m x) (.Refl A x)))
      (Reject D R G (.App (.App m y) p))
  nat : ∀ {G m v s n}, HasType D (.Nat :: G) (fresh m) (.Sort v) →
    HasType D G s (natStep m) → HasType D G n .Nat →
    NatDiagram (Reject D R G (.App m .Zero)) (Reject D R G (.App m n))

private theorem cross [Bare D] (ok : Frames D R) (c : TypeMatch D G S T)
    (h : Reject D R G T) : Reject D R G S := by
  rcases c with rfl | ⟨_,v⟩
  · exact h
  exact (reject_conv ok.toStable v).mpr h

private theorem change {e} (h : Direct D G e S) (c : TypeMatch D G S T) : HasType D G e T := by
  rcases c with rfl | ⟨_,v⟩
  · exact .direct h
  exact .change h v

/-- Propagate failure down the entire search path. Typing the hole
lets us reconstruct all intermediate witnesses without normalizing them. -/
theorem reject_need [Bare D] (ok : Frames D R) (d : Need D G T) {e} (h : HasType D G e T) :
    Reject D R G T := by
  induction d generalizing e with
  | goal => exact .loop no_k_section
  | branch _ c p j m ih =>
    exact reject_branch (ok.path p j m) (cross ok c (ih (change (.j p j m h) c)))
  | fn _ c a ih => exact .pi (ok.app h a (cross ok c (ih (change (.app h a) c))))
  | freshFn _ c ih => exact .pi (cross ok c (ih (change (.freshApp h) c)))
  | body _ c a ih => exact reject_pi.mp (cross ok c (ih (change (.lam a h) c)))
  | first _ c ih => exact ok.fst h (cross ok c (ih (change (.fst h) c)))
  | project _ c eq ih =>
    have p := Direct.snd h
    rw [eq] at p
    apply ok.snd h
    rw [eq]
    exact cross ok c (ih (change p c))
  | second _ c r v a ih =>
    exact ok.pair a h v.right ((reject_conv ok.toStable v).mp
      (cross ok c (ih (change (.pair r v a h) c))))
  | pack _ c a ih => exact ok.pack a h (cross ok c (ih (change (.mkSquash a h) c)))
  | unpack _ c ih => exact ok.unpack h (cross ok c (ih (change (.unsquashEmpty h) c)))
  | squashCase _ c p m ih =>
    exact ok.squashCase p m h (cross ok c (ih (change (.elimSquash p m h) c)))
  | natCase _ c m s n ih =>
    exact reject_zero (ok.nat m s n) (cross ok c (ih (change (.elimNat m h s n) c)))

/-- Even after arbitrarily many reductions and binder openings, the only
possible rejected seeds without globals involve a lookup, a dependent
projection or an empty eliminator. -/
inductive Boundary (D : Signature) (G : Ctx) : Expr → Prop where
  | slot {A : Expr} : G[i]? = some A → Boundary D G (A.shift (i+1) 0)
  | snd : HasType D G p (.Sigma A B) → hasFst (B.subst [.Fst p]) = true →
      Boundary D G (B.subst [.Fst p])
  | empty : HasType D G t (.Empty u) → HasType D (.Empty u :: G) (fresh m) (.Sort v) →
      Boundary D G (.App m t)
  | sempty : HasType D G t (.SEmpty u) → HasType D (.SEmpty u :: G) (fresh m) (.Sort v) →
      Boundary D G (.App m t)

private theorem absent {i ls} (ng : ∀ i, D.arity i = none) (h : InstanceOf D i ls) : False := by
  have e := h.1
  rw [ng] at e
  contradiction

private inductive Canonical : Expr → Prop where
  | sort : Canonical (.Sort u)
  | unit : Canonical (.Unit u)
  | number : Canonical .Nat
  | diag : Canonical (.Id A x x)
  | strict : Canonical (.SEq A x x)

private theorem canonical (c : Canonical S) : ¬ Reject D R G S := by
  intro r
  cases c <;> cases r
  all_goals first
    | solve | rename_i s; cases s
    | rename_i a _; cases a <;> first | apply_assumption; rfl | rename_i e _; cases e

theorem rejected_seed (ng : ∀ i, D.arity i = none) (s : Seed D G S)
    (r : Reject D R G S) : Boundary D G S := by
  cases s with
  | slot h => exact .slot h
  | global h => exact False.elim (absent ng h)
  | snd p f => exact .snd p f
  | empty t m => exact .empty t m
  | sempty t m => exact .sempty t m
  | formation => exact False.elim (canonical .sort r)
  | unit => exact False.elim (canonical .unit r)
  | number => exact False.elim (canonical .number r)
  | diag => exact False.elim (canonical .diag r)
  | strict => exact False.elim (canonical .strict r)

theorem hit_boundary [Bare D] (ng : ∀ i, D.arity i = none) (ok : Frames D R) (h : Hit D) :
    ∃ G T S, Need D G T ∧ TypeMatch D G S T ∧ Reject D R G S ∧ Boundary D G S := by
  obtain ⟨G,T,S,d,c,s⟩ := h
  obtain ⟨_,a⟩ := seed_direct s
  have r := cross ok c (reject_need ok d (change a c))
  exact ⟨G,T,S,d,c,r,rejected_seed ng s r⟩

/-- Slots and empty eliminations complete the local obligations.
The dependent projection in Boundary is handled by descent on its
actual operand, even when the result mentions that operand. -/
structure Invariant (D : Signature) (R : TestRel) : Prop extends Frames D R where
  slot : ∀ {G : Ctx} {i : Nat} {A : Expr}, G[i]? = some A → ¬ Reject D R G (A.shift (i+1) 0)
  empty : ∀ {G t u m v}, HasType D G t (.Empty u) →
    HasType D (.Empty u :: G) (fresh m) (.Sort v) →
    Reject D R G (.App m t) → Reject D R G (.Empty u)
  sempty : ∀ {G t u m v}, HasType D G t (.SEmpty u) →
    HasType D (.SEmpty u :: G) (fresh m) (.Sort v) →
    Reject D R G (.App m t) → Reject D R G (.SEmpty u)

set_option maxHeartbeats 1000000 in
theorem reject_sound [Bare D] (ng : ∀ i, D.arity i = none) (ok : Invariant D R)
    {e} (h : HasType D G e T) : ¬ Reject D R G T := by
  apply HasType.rec
    (motive_1 := fun g _ t _ => ¬ Reject D R g t)
    (motive_2 := fun g _ t _ => ¬ Reject D R g t)
    (motive_3 := fun _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := h)
  all_goals intros
  all_goals try exact True.intro
  all_goals try exact canonical .sort
  all_goals try exact canonical .number
  all_goals try exact canonical .unit
  all_goals try exact canonical .diag
  all_goals try exact canonical .strict
  · assumption
  · rename_i v ih _
    exact fun r => ih ((reject_conv ok.toStable v).mpr r)
  · rename_i l; exact ok.slot l
  · rename_i i; exact False.elim (absent ng i)
  · rename_i ih; exact fun r => ih (reject_pi.mp r)
  · rename_i ih; exact fun r => ih (.pi r)
  · rename_i f a ih _; exact fun r => ih (.pi (ok.app f a r))
  · rename_i v a b _ _ _ ih
    exact fun r => ih (ok.pair a b v.right ((reject_conv ok.toStable v).mp r))
  · rename_i p ih; exact fun r => ih (ok.fst p r)
  · rename_i p ih; exact fun r => ih (ok.snd p r)
  · rename_i t m ih _; exact fun r => ih (ok.empty t m r)
  · rename_i p j m _ _ _ ih; exact fun r => ih (reject_branch (ok.path p j m) r)
  · rename_i t m ih _; exact fun r => ih (ok.sempty t m r)
  · rename_i a x _ ih; exact fun r => ih (ok.pack a x r)
  · rename_i p m b _ _ ih; exact fun r => ih (ok.squashCase p m b r)
  · rename_i p ih; exact fun r => ih (ok.unpack p r)
  · rename_i m _ s n _ ih _ _; exact fun r => ih (reject_zero (ok.nat m s n) r)

theorem no_hit_of_invariant [Bare D] (ng : ∀ i, D.arity i = none) (ok : Invariant D R) : ¬ Hit D := by
  intro h
  obtain ⟨G,T,S,_,_,r,b⟩ := hit_boundary ng ok.toFrames h
  cases b with
  | slot l => exact ok.slot l r
  | snd p _ => exact reject_sound ng ok p (ok.snd p r)
  | empty t m => exact reject_sound ng ok t (ok.empty t m r)
  | sempty t m => exact reject_sound ng ok t (ok.sempty t m r)

/-! An unconditional fragment. Follow an arbitrary finite zigzag of
computations, including under a common Pi binder. No normalization or
semantic reconstruction is needed for any of these comparisons. -/

inductive CompEq (D : Signature) : Expr → Expr → Prop where
  | refl : CompEq D t t
  | step : Step D s t → CompEq D s t
  | symm : CompEq D s t → CompEq D t s
  | trans : CompEq D s t → CompEq D t U → CompEq D s U
  | pi : CompEq D B C → CompEq D (.Pi A B) (.Pi A C)

theorem reject_compEq (c : CompEq D S T) : Reject D R G S ↔ Reject D R G T := by
  induction c generalizing G with
  | refl => exact Iff.rfl
  | step s => exact reject_step s
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | pi _ ih => exact reject_pi.trans (ih.trans reject_pi.symm)

/-- A restriction of Need. The comparison evidence supplements each
original TypeMatch. -/
inductive ComputeNeed (D : Signature) : Ctx → Expr → Prop where
  | goal : ComputeNeed D loops.raw kGoal
  | branch : ComputeNeed D g t → TypeMatch D g (.App (.App m y) p) t →
      HasType D g p (.Id A x y) → JScope g A x H →
      HasType D H (fresh (fresh m)) (.Sort v) →
      CompEq D (.App (.App m y) p) t →
      CompEq D (.App (.App m x) (.Refl A x)) (.App (.App m y) p) →
      ComputeNeed D g (.App (.App m x) (.Refl A x))
  | freshFn : ComputeNeed D (A :: g) t → TypeMatch D (A :: g) B t →
      CompEq D B t → ComputeNeed D g (.Pi A B)
  | body : ComputeNeed D g t → TypeMatch D g (.Pi A B) t → HasType D g A (.Sort u) →
      CompEq D (.Pi A B) t → ComputeNeed D (A :: g) B
  | natCase : ComputeNeed D g t → TypeMatch D g (.App m n) t →
      HasType D (.Nat :: g) (fresh m) (.Sort v) → HasType D g s (natStep m) →
      HasType D g n .Nat → CompEq D (.App m n) t → CompEq D (.App m .Zero) (.App m n) →
      ComputeNeed D g (.App m .Zero)

theorem compute_need (d : ComputeNeed D G T) : Need D G T := by
  induction d with
  | goal => exact .goal
  | branch _ c p j m _ _ ih => exact .branch ih c p j m
  | freshFn _ c _ ih => exact .freshFn ih c
  | body _ c a _ ih => exact .body ih c a
  | natCase _ c m s n _ _ ih => exact .natCase ih c m s n

theorem reject_compute (d : ComputeNeed D G T) : Reject D R G T := by
  induction d with
  | goal => exact .loop no_k_section
  | branch _ _ _ _ _ c b ih | natCase _ _ _ _ _ c b ih =>
    exact (reject_compEq (.trans b c)).mpr ih
  | freshFn _ _ c ih => exact .pi ((reject_compEq c).mpr ih)
  | body _ _ _ c ih => exact reject_pi.mp ((reject_compEq c).mpr ih)

private theorem tail (r : Reject D (fun _ _ => False) G T) : G <:+ loops.raw := by
  induction r with
  | loop => exact List.suffix_refl _
  | atom _ h => exact False.elim h
  | step _ _ ih => exact ih
  | pi _ ih => exact (List.suffix_cons _ _).trans ih

private theorem simpleSlot {i : Nat} {A : Expr} (t : G <:+ loops.raw)
    (l : G[i]? = some A) : Simple A := by
  obtain ⟨L,e⟩ := t
  have q : loops.raw[L.length + i]? = some A := by
    rw [← e, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact l
  generalize L.length + i = j at q
  match j with
  | 0 | 1 | 2 | _ + 3 =>
    simp [loops, points, types, bindSort, extend, nil] at q <;> subst_vars <;> constructor

private theorem noSlot {i : Nat} {A : Expr} (l : G[i]? = some A)
    (r : Reject D (fun _ _ => False) G (A.shift (i+1) 0)) : False := by
  cases simpleSlot (tail r) l <;>
    simp only [Expr.shift, Expr.mapVars, Nat.not_lt_zero, ↓reduceIte] at r <;>
    cases r <;> first | contradiction | rename_i s; cases s

/-- A computation at the head, possibly after opening function binders. -/
inductive Fires (D : Signature) : Expr → Prop where
  | step : Step D s t → Fires D s
  | pi : Fires D B → Fires D (.Pi A B)

private theorem projectionStep (f : hasFst S = true)
    (r : Reject D (fun _ _ => False) G S) : Fires D S := by
  induction r with
  | loop => contradiction
  | atom _ h => contradiction
  | step s _ _ => exact .step s
  | @pi A H B b ih =>
    have a : hasFst A = false := by
      obtain ⟨L,e⟩ := tail b
      have q : loops.raw[L.length]? = some A := by
        rw [← e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      generalize L.length = j at q
      match j with
      | 0 | 1 | 2 | _ + 3 =>
        simp [loops, points, types, bindSort, extend, nil] at q <;> subst_vars <;> rfl
    exact .pi (ih (by simpa [hasFst,a] using f))

/-- Any hit through this fragment has to use a genuinely reducing
dependent projection type or a genuinely reducing empty motive instance. -/
theorem compute_boundary (ng : ∀ i, D.arity i = none) (d : ComputeNeed D G T)
    (c : CompEq D S T) (s : Seed D G S) :
    Fires D S ∧
    ((∃ p A B, HasType D G p (.Sigma A B) ∧ S = B.subst [.Fst p] ∧ hasFst S = true) ∨
      (∃ t m u, S = .App m t ∧ (HasType D G t (.Empty u) ∨ HasType D G t (.SEmpty u)))) := by
  have r : Reject D (fun _ _ => False) G S := (reject_compEq c).mpr (reject_compute d)
  cases rejected_seed ng s r with
  | slot l => exact False.elim (noSlot l r)
  | snd p f =>
    refine ⟨?_,.inl ⟨_,_,_,p,rfl,f⟩⟩
    exact projectionStep f r
  | empty t m | sempty t m =>
    refine ⟨?_,?_⟩
    · cases r with
      | atom _ h => contradiction
      | step s _ => exact .step s
    · first | exact .inr ⟨_,_,_,rfl,.inl t⟩ | exact .inr ⟨_,_,_,rfl,.inr t⟩

theorem no_normal_seed (ng : ∀ i, D.arity i = none) (d : ComputeNeed D G T)
    (c : CompEq D S T) (normal : ¬ Fires D S) : ¬ Seed D G S :=
  fun s => normal (compute_boundary ng d c s).1

/-- The branch test applies to the actual generic loop. Both motive
instances compute to K, and the second comparison permits repeating
the same descent from the branch type. -/
theorem loop_branch (D : Signature) :
    ∃ m, let b := Expr.App (.App m (.Var 1)) (.Refl (.Var 2) (.Var 1))
         ComputeNeed D loops.raw b ∧
         TypeMatch D loops.raw (.App (.App m (.Var 1)) (.Var 0)) b ∧
         CompEq D b kGoal := by
  let F := Expr.Id (.Var 3) (.Var 2) (.Var 0)
  let m := Expr.Lam (.Var 2) (.Lam F (kGoal.shift 2 0))
  have a : HasType D loops.raw (.Var 2) (.Sort .zero) :=
    .direct (.var (A := .Sort .zero) rfl)
  have x : HasType D loops.raw (.Var 1) (.Var 2) := .direct (.var (A := .Var 0) rfl)
  have p : HasType D loops.raw (.Var 0) nextDomain := .direct (.var (A := loopDomain) rfl)
  have f : HasType D (.Var 2 :: loops.raw) F (.Sort .zero) :=
    .direct (.id (.direct (.var (A := .Sort .zero) rfl))
      (.direct (.var (A := .Var 0) rfl)) (.direct (.var (A := .Var 2) rfl)))
  have mt : HasType D loops.raw m (.Pi (.Var 2) (.Pi F (.Sort .zero))) :=
    .direct (.lam a (.direct (.lam f (k_shift [F,.Var 2]))))
  have one := k_shift (D := D) [nextDomain]
  have eval : ∀ {z}, HasType D loops.raw z nextDomain →
      Conv D loops.raw (.Sort .zero) (.App (.App m (.Var 1)) z) kGoal ∧
      CompEq D (.App (.App m (.Var 1)) z) kGoal := by
    intro z hz
    have s : Step D (.App (.App m (.Var 1)) z)
        (.App (.Lam nextDomain (kGoal.shift 1 0)) z) :=
      .appFn (.beta (A := .Var 2) (b := .Lam F (kGoal.shift 2 0)) (x := .Var 1))
    have t : Step D (.App (.Lam nextDomain (kGoal.shift 1 0)) z) kGoal :=
      .beta (b := kGoal.shift 1 0)
    have mx : HasType D loops.raw (.App m (.Var 1)) (.Pi nextDomain (.Sort .zero)) :=
      .direct (.app mt x)
    have mid := HasType.direct (Direct.lam (.direct (.id a x x)) one)
    exact ⟨.link (.direct (.app mx hz)) (.compute s)
      (.single (.direct (.app mid hz)) (typed k_type) (.compute t)),
      .trans (.step s) (.step t)⟩
  obtain ⟨c,u⟩ := eval p
  obtain ⟨d,v⟩ := eval (.direct (.refl a x))
  exact ⟨m,.branch .goal (.inr ⟨_,c⟩) p .intro
    (.direct (.freshApp (.direct (.freshApp mt)))) u (.trans v (.symm u)),
    .inr ⟨_,c.trans d.symm⟩,v⟩

end K1.Gpd.Interp.Test.Spine
