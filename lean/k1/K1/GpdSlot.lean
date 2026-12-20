import K1.GpdInvariant
import K1.Model

namespace K1.Gpd.Interp.Test.Spine

section
variable {D E : Signature} {G : Ctx} {S T : Expr} {σ : Nat → Level}

/-- A demanded inhabited type with formation forces Nat. Project from the
pair (x,0), then follow the pair rule into its constant second component. -/
theorem forced_nat_of_inhabited {x u} (a : HasType D G T (.Sort u))
    (t : HasType D G x T) (r : forced D G T) : forced D G .Nat := by
  have c := forced_closed D
  have s := HasType.direct (Direct.sigma a (.direct .nat))
  have z : HasType D G .Zero (Expr.Nat.subst [x]) := .direct .zero
  have p := HasType.direct (Direct.pair s (.nil s) t z)
  exact c.pair t z s (c.fst p r)

/-- Apply the identity function to zero and open its codomain. -/
theorem forced_nat_slot (r : forced D G .Nat) : forced D (.Nat :: G) .Nat := by
  have f : HasType D G (.Lam .Nat (.Var 0)) (.Pi .Nat .Nat) :=
    .direct (.lam (.direct .nat) (.direct (.var (A := .Nat) rfl)))
  exact (forced_closed D).app f (.direct .zero) r

theorem SlotFree.no_nat (s : SlotFree D) (G : Ctx) : ¬ forced D G .Nat :=
  fun r => s (G := .Nat :: G) (i := 0) (A := .Nat) rfl (forced_nat_slot r)

private theorem residualLevels (h : LevelSubst D E σ) (r : Residual D G S T) :
    Residual E (G.map (Expr.substLevel σ)) (S.substLevel σ) (T.substLevel σ) := by
  cases r with
  | change a b => exact .change (a.substLevel h) (b.substLevel h)
  | app a b e =>
    exact .app (a.substLevel h) (b.substLevel h) (by rw [← levels_subst, e]; rfl)
  | fst a => exact .fst (a.substLevel h)
  | snd a e =>
    have q := congrArg (Expr.substLevel σ) e
    rw [levels_subst] at q
    exact .snd (a.substLevel h) q
  | sigma a b => exact .sigma (a.substLevel h) (b.substLevel h)
  | id a b c => exact .id (a.substLevel h) (b.substLevel h) (c.substLevel h)
  | seq a b c => exact .seq (a.substLevel h) (b.substLevel h) (c.substLevel h)
  | squash a => exact .squash (a.substLevel h)

/-- Pull tests back along a substitution of universe levels. -/
theorem ClosedTests.levels {P} (c : ClosedTests E P) (h : LevelSubst D E σ) :
    ClosedTests D (fun g t => P (g.map (Expr.substLevel σ)) (t.substLevel σ)) where
  loop := c.loop
  step e := c.step (e.substLevel h)
  pi := c.pi
  conv e := c.conv (e.substLevel h)
  residual a b r := c.residual (a.substLevel h) (b.substLevel h) (residualLevels h r)
  binder e a := c.binder (e.substLevel h) (a.substLevel h)
  app f a r := c.app (f.substLevel h) (a.substLevel h) (by rwa [← levels_subst])
  fst p := c.fst (p.substLevel h)
  snd p r := c.snd (p.substLevel h) (by rwa [levels_subst] at r)
  pair a b u r := by
    rw [levels_subst]
    have b' := b.substLevel h
    rw [levels_subst] at b'
    exact c.pair (a.substLevel h) b' (u.substLevel h) r
  pack a x := c.pack (a.substLevel h) (x.substLevel h)
  unpack p := c.unpack (p.substLevel h)
  squashCase p m b r := by
    have m' := m.substLevel h
    have b' := b.substLevel h
    rw [levels_fresh] at m'
    rw [levels_branch] at b' ⊢
    exact c.squashCase (p.substLevel h) m' b' r
  path p j m := by
    have m' := m.substLevel h
    rw [levels_fresh, levels_fresh] at m'
    exact c.path (p.substLevel h) (levels_scope σ j) m'
  nat m s n := by
    have m' := m.substLevel h
    have s' := s.substLevel h
    rw [levels_fresh] at m'
    rw [levels_natStep] at s'
    exact c.nat m' s' (n.substLevel h)
  empty t m := by
    have m' := m.substLevel h
    rw [levels_fresh] at m'
    exact c.empty (t.substLevel h) m'
  sempty t m := by
    have m' := m.substLevel h
    rw [levels_fresh] at m'
    exact c.sempty (t.substLevel h) m'

theorem forced_levels (h : LevelSubst D E σ) (r : forced D G T) :
    forced E (G.map (Expr.substLevel σ)) (T.substLevel σ) :=
  r _ ((forced_closed E).levels h)

private theorem zeroLevels (ng : ∀ i, D.arity i = none) :
    LevelSubst D D (fun _ => .zero) where
  valid _ := ⟨⟨.nil, by simp [Level.zero, Level.constant]⟩,
    by simp [Level.zero, Level.constant]⟩
  inst i := by have e := i.1; rw [ng] at e; contradiction
  typeAt i := by have e := i.1; rw [ng] at e; contradiction
  bodyAt i := by have e := i.1; rw [ng] at e; contradiction

/-- A raw context may supply a term at an invalid sort. Substituting zero
for every parameter makes even that level valid, preserving the demand. -/
theorem SlotFree.no_sort (s : SlotFree D) (ng : ∀ i, D.arity i = none)
    {x u} (a : HasType D G x (.Sort u)) : ¬ forced D G (.Sort u) := by
  intro r
  have h := zeroLevels ng
  exact s.no_nat _ (forced_nat_of_inhabited (.direct (.sort (h.ok u)))
    (a.substLevel h) (forced_levels h r))

/-- In the absence of globals the six terminal exclusions are equivalent
to just the lookup exclusion. No normalization or Exposure premise. -/
theorem no_clash_iff_slotFree (ng : ∀ i, D.arity i = none) :
    ¬ TerminalClash D ↔ SlotFree D := by
  constructor
  · exact fun n {_ _ _} l r => n ⟨_,_,r,.slot l⟩
  rintro s ⟨G,T,r,t⟩
  cases t with
  | slot l => exact s l r
  | sort a => exact s.no_sort ng (.direct a) r
  | number => exact s.no_nat G r
  | unit u => exact s.no_nat G (forced_nat_of_inhabited (.direct (.unit u)) (.direct (.triv u)) r)
  | diag a x => exact s.no_nat G (forced_nat_of_inhabited
      (.direct (.id a x x)) (.direct (.refl a x)) r)
  | strict a x => exact s.no_nat G (forced_nat_of_inhabited
      (.direct (.seq a x x)) (.direct (.srefl a x)) r)

theorem no_hit_of_slotFree (ng : ∀ i, D.arity i = none) (s : SlotFree D) : ¬ Hit D :=
  fun h => (no_clash_iff_slotFree ng).mpr s (clash_of_hit ng h)

theorem exclude_both_of_slotFree (ng : ∀ i, D.arity i = none) (s : SlotFree D) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) :=
  exclude_both_of_no_clash ng ((no_clash_iff_slotFree ng).mpr s)

end

/-- Finite paths of positive implications. Unlike ClosedTests, these
constructors do not require stability under double negation. -/
inductive Trace (D : Signature) : Ctx → Expr → Prop where
  | loop : Trace D loops.raw kGoal
  | step : Step D S T → Trace D G S → Trace D G T
  | back : Step D S T → Trace D G T → Trace D G S
  | body : Trace D G (.Pi A B) → Trace D (A :: G) B
  | pi : Trace D (A :: G) B → Trace D G (.Pi A B)
  | conv : Conv D G (.Sort u) S T → Trace D G S → Trace D G T
  | residual : HasType D G S (.Sort u) → HasType D G T (.Sort u) →
      Residual D G S T → Trace D G S → Trace D G T
  | reverse : HasType D G S (.Sort u) → HasType D G T (.Sort u) →
      Residual D G S T → Trace D G T → Trace D G S
  | binder : Conv D G (.Sort u) A C → HasType D (A :: G) E' (.Sort v) →
      Trace D (A :: G) E' → Trace D (C :: G) E'
  | restore : Conv D G (.Sort u) A C → HasType D (A :: G) E' (.Sort v) →
      Trace D (C :: G) E' → Trace D (A :: G) E'
  | app : HasType D G f (.Pi A B) → HasType D G a A →
      Trace D G (B.subst [a]) → Trace D (A :: G) B
  | fst : HasType D G p (.Sigma A B) → Trace D G A → Trace D G (.Sigma A B)
  | snd : HasType D G p (.Sigma A B) → Trace D G (B.subst [.Fst p]) → Trace D G (.Sigma A B)
  | pair : HasType D G a A → HasType D G b (B.subst [a]) → HasType D G (.Sigma A B) (.Sort u) →
      Trace D G (.Sigma A B) → Trace D G (B.subst [a])
  | pack : HasType D G A (.Sort u) → HasType D G x A → Trace D G (.Squash A) → Trace D G A
  | unpack : HasType D G p (.Squash (.Empty u)) →
      Trace D G (.Empty u) → Trace D G (.Squash (.Empty u))
  | squashCase : HasType D G p (.Squash A) → HasType D (.Squash A :: G) (fresh m) (.Sort v) →
      HasType D G b (squashBranch A m) →
      Trace D G (.Squash (.App m p)) → Trace D G (squashBranch A m)
  | path : HasType D G p (.Id A x y) → JScope G A x H →
      HasType D H (fresh (fresh m)) (.Sort v) →
      Trace D G (.App (.App m y) p) → Trace D G (.App (.App m x) (.Refl A x))
  | nat : HasType D (.Nat :: G) (fresh m) (.Sort v) → HasType D G s (natStep m) →
      HasType D G n .Nat → Trace D G (.App m n) → Trace D G (.App m .Zero)
  | empty : HasType D G t (.Empty u) → HasType D (.Empty u :: G) (fresh m) (.Sort v) →
      Trace D G (.App m t) → Trace D G (.Empty u)
  | sempty : HasType D G t (.SEmpty u) → HasType D (.SEmpty u :: G) (fresh m) (.Sort v) →
      Trace D G (.App m t) → Trace D G (.SEmpty u)

variable {D : Signature} {G : Ctx} {T : Expr}

theorem Trace.forces (r : Trace D G T) : forced D G T := by
  have c := forced_closed D
  induction r with
  | loop => exact c.loop
  | step e _ ih => exact (c.step e).mp ih
  | back e _ ih => exact (c.step e).mpr ih
  | body _ ih => exact c.pi.mp ih
  | pi _ ih => exact c.pi.mpr ih
  | conv e _ ih => exact (c.conv e).mp ih
  | residual a b e _ ih => exact (c.residual a b e).mp ih
  | reverse a b e _ ih => exact (c.residual a b e).mpr ih
  | binder e a _ ih => exact (c.binder e a).mp ih
  | restore e a _ ih => exact (c.binder e a).mpr ih
  | app f a _ ih => exact c.app f a ih
  | fst p _ ih => exact c.fst p ih
  | snd p _ ih => exact c.snd p ih
  | pair a b u _ ih => exact c.pair a b u ih
  | pack a x _ ih => exact c.pack a x ih
  | unpack p _ ih => exact c.unpack p ih
  | squashCase p m b _ ih => exact c.squashCase p m b ih
  | path p j m _ ih => exact (c.path p j m).pull ih
  | nat m s n _ ih => exact (c.nat m s n).pull ih
  | empty t m _ ih => exact c.empty t m ih
  | sempty t m _ ih => exact c.sempty t m ih

private theorem liftImp {a b : Prop} (f : a → b) : (¬ ¬ a) → ¬ ¬ b :=
  fun h n => h fun x => n (f x)

private theorem liftPull {a b : Prop} (f : b → a) : PullbackTest (¬ ¬ a) (¬ ¬ b) :=
  ⟨fun h n => h fun k => k n, fun h n => h fun k => k n, liftImp f⟩

private theorem traceClosed (D : Signature) : ClosedTests D (fun G T => ¬ ¬ Trace D G T) where
  loop n := n .loop
  step e := ⟨liftImp (.step e ·), liftImp (.back e ·)⟩
  pi := ⟨liftImp (.body ·), liftImp (.pi ·)⟩
  conv e := ⟨liftImp (.conv e ·), liftImp (.conv e.symm ·)⟩
  residual a b e := ⟨liftImp (.residual a b e ·), liftImp (.reverse a b e ·)⟩
  binder e a := ⟨liftImp (.binder e a ·), liftImp (.restore e a ·)⟩
  app f a := liftImp (.app f a ·)
  fst p := liftImp (.fst p ·)
  snd p := liftImp (.snd p ·)
  pair a b u := liftImp (.pair a b u ·)
  pack a x := liftImp (.pack a x ·)
  unpack p := liftImp (.unpack p ·)
  squashCase p m b := liftImp (.squashCase p m b ·)
  path p j m := liftPull (.path p j m ·)
  nat m s n := liftPull (.nat m s n ·)
  empty t m := liftImp (.empty t m ·)
  sempty t m := liftImp (.sempty t m ·)

/-- Negative separation sees precisely the finite paths. -/
theorem not_forced_iff : ¬ forced D G T ↔ ¬ Trace D G T :=
  ⟨fun n t => n t.forces, fun n r => r _ (traceClosed D) n⟩

theorem slotFree_iff_no_trace : SlotFree D ↔
    ∀ {G : Ctx} {i : Nat} {A : Expr}, G[i]? = some A → ¬ Trace D G (A.shift (i+1) 0) :=
  ⟨fun s {_ _ _} l => not_forced_iff.mp (s l),
   fun s {_ _ _} l => not_forced_iff.mpr (s l)⟩

/-- The point slot in loops has stored type Var 0 and shifted type Var 2.
A witness for the loop goal gives a two-edge path to that very slot. -/
theorem point_trace_of_k {x} (h : HasType D loops.raw x kGoal) :
    Trace D loops.raw (.Var 2) := by
  have a : HasType D (kGoal :: loops.raw) (.Var 3) (.Sort .zero) :=
    .direct (.var (A := .Sort .zero) rfl)
  have b : HasType D loops.raw (.Var 1) ((Expr.Var 3).subst [x]) :=
    .direct (.var (i := 1) (A := .Var 0) rfl)
  have s := HasType.direct (Direct.sigma (typed k_type) a)
  have p := HasType.direct (Direct.pair s (.nil s) h b)
  exact .pair h b s (.fst p .loop)

theorem exclude_both_of_no_point_trace (n : ¬ Trace D loops.raw (.Var 2)) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) :=
  ⟨fun _ h => n (point_trace_of_k (specialize_k h)),
   fun _ h => n (point_trace_of_k (specialize_uip_k h))⟩

end K1.Gpd.Interp.Test.Spine
