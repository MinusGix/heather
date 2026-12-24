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

theorem zeroLevels [Bare D] {F : Signature} (ng : ∀ i, D.arity i = none) :
    LevelSubst D F (fun _ => .zero) where
  valid _ := ⟨⟨.nil, by simp [Level.zero, Level.constant]⟩,
    by simp [Level.zero, Level.constant]⟩
  inst i := by have e := i.1; rw [ng] at e; contradiction
  typeAt i := by have e := i.1; rw [ng] at e; contradiction
  bodyAt i := by have e := i.1; rw [ng] at e; contradiction
  bodyNone i := by have e := i.1; rw [ng] at e; contradiction
  target t := (Bare.target t).elim
  rule i := by have e := i.1; rw [ng] at e; contradiction
  struct _ s := (Bare.struct s).elim

/-- A raw context may supply a term at an invalid sort. Substituting zero
for every parameter makes even that level valid, preserving the demand. -/
theorem SlotFree.no_sort [Bare D] (s : SlotFree D) (ng : ∀ i, D.arity i = none)
    {x u} (a : HasType D G x (.Sort u)) : ¬ forced D G (.Sort u) := by
  intro r
  have h := zeroLevels (F := D) ng
  exact s.no_nat _ (forced_nat_of_inhabited (.direct (.sort (h.ok u)))
    (a.substLevel h) (forced_levels h r))

/-- In the absence of globals the six terminal exclusions are equivalent
to just the lookup exclusion. No normalization or Exposure premise. -/
theorem no_clash_iff_slotFree [Bare D] (ng : ∀ i, D.arity i = none) :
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

theorem no_hit_of_slotFree [Bare D] (ng : ∀ i, D.arity i = none) (s : SlotFree D) : ¬ Hit D :=
  fun h => (no_clash_iff_slotFree ng).mpr s (clash_of_hit ng h)

theorem exclude_both_of_slotFree [Bare D] (ng : ∀ i, D.arity i = none) (s : SlotFree D) :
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

section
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

end

/-- Follow head contractions and open exposed Pi binders. We can stop
at any finite depth, even when the expression has no normal form. -/
inductive Descent (D : Signature) : Ctx → Expr → Ctx → Expr → Prop where
  | stop : Descent D G T G T
  | step : Step D S T → Descent D G T H U → Descent D G S H U
  | body : Descent D (A :: G) B H U → Descent D G (.Pi A B) H U

def Meet (D : Signature) (G : Ctx) (S : Expr) (H : Ctx) (T : Expr) :=
  ∃ I U, Descent D G S I U ∧ Descent D H T I U

section
variable {D : Signature} {G H I : Ctx} {S T U : Expr}
private theorem Descent.append (a : Descent D G S H T) (b : Descent D H T I U) :
    Descent D G S I U := by
  induction a with
  | stop => exact b
  | step e _ ih => exact .step e (ih b)
  | body _ ih => exact .body (ih b)

private theorem fork (a : Descent D G S H T) (b : Descent D G S I U) :
    Meet D H T I U := by
  induction a generalizing I U with
  | stop => exact ⟨_,_,b,.stop⟩
  | step e d ih =>
    cases b with
    | stop => exact ⟨_,_,.stop,.step e d⟩
    | step f r => cases step_unique e f; exact ih r
    | body => cases e
  | body d ih =>
    cases b with
    | stop => exact ⟨_,_,.stop,.body d⟩
    | step e => cases e
    | body r => exact ih r

theorem Meet.trans (a : Meet D G S H T) (b : Meet D H T I U) : Meet D G S I U := by
  obtain ⟨_,_,p,q⟩ := a
  obtain ⟨_,_,r,s⟩ := b
  obtain ⟨_,_,x,y⟩ := fork q r
  exact ⟨_,_,p.append x,s.append y⟩

private theorem Descent.trace (d : Descent D G S H T) : Trace D G S ↔ Trace D H T := by
  induction d with
  | stop => exact Iff.rfl
  | step e _ ih => exact Iff.trans ⟨Trace.step e, Trace.back e⟩ ih
  | body _ ih => exact Iff.trans ⟨Trace.body, Trace.pi⟩ ih

theorem Meet.trace (m : Meet D G S H T) : Trace D G S ↔ Trace D H T := by
  obtain ⟨_,_,a,b⟩ := m
  exact a.trace.trans b.trace.symm

theorem no_point_meet : ¬ Meet D loops.raw kGoal loops.raw (.Var 2) := by
  rintro ⟨_,_,a,b⟩
  cases a with
  | step e => cases e
  | stop => cases b with | step e => cases e

end
/-- Only the typed transitions between runs of head computation and Pi
opening. In particular there is no constructor for arbitrary conversion. -/
inductive Jump (D : Signature) : Ctx → Expr → Ctx → Expr → Prop where
  | residual : HasType D G S (.Sort u) → HasType D G T (.Sort u) →
      Residual D G S T → Jump D G S G T
  | reverse : HasType D G S (.Sort u) → HasType D G T (.Sort u) →
      Residual D G S T → Jump D G T G S
  | binder : Conv D G (.Sort u) A C → HasType D (A :: G) E (.Sort v) →
      Jump D (A :: G) E (C :: G) E
  | restore : Conv D G (.Sort u) A C → HasType D (A :: G) E (.Sort v) →
      Jump D (C :: G) E (A :: G) E
  | path : HasType D G p (.Id A x y) → JScope G A x H →
      HasType D H (fresh (fresh m)) (.Sort v) →
      Jump D G (.App (.App m y) p) G (.App (.App m x) (.Refl A x))
  | nat : HasType D (.Nat :: G) (fresh m) (.Sort v) → HasType D G s (natStep m) →
      HasType D G n .Nat → Jump D G (.App m n) G (.App m .Zero)

inductive Route (D : Signature) : Ctx → Expr → Prop where
  | start : Meet D loops.raw kGoal G S → Route D G S
  | next : Route D G S → Jump D G S H T → Meet D H T I U → Route D I U

variable {D : Signature} {G H I : Ctx} {S T U : Expr}
theorem Route.trace (r : Route D G S) : Trace D G S := by
  induction r with
  | start m => exact m.trace.mp .loop
  | next _ j meet ih =>
    apply meet.trace.mp
    cases j with
    | residual a b e => exact .residual a b e ih
    | reverse a b e => exact .reverse a b e ih
    | binder c a => exact .binder c a ih
    | restore c a => exact .restore c a ih
    | path p j m => exact .path p j m ih
    | nat m s n => exact .nat m s n ih

private theorem Route.move (r : Route D G S) (m : Meet D G S H T) : Route D H T := by
  cases r with
  | start a => exact .start (a.trans m)
  | next q j a => exact .next q j (a.trans m)

private theorem Route.jump (r : Route D G S) (j : Jump D G S H T) : Route D H T :=
  .next r j ⟨_,_,.stop,.stop⟩

private theorem routePi {A B} : Route D G (.Pi A B) ↔ Route D (A :: G) B :=
  ⟨fun r => r.move ⟨_,_,.body .stop,.stop⟩, fun r => r.move ⟨_,_,.stop,.body .stop⟩⟩

private theorem routeStep (e : Step D S T) : Route D G S ↔ Route D G T :=
  ⟨fun r => r.move ⟨_,_,.step e .stop,.stop⟩, fun r => r.move ⟨_,_,.stop,.step e .stop⟩⟩

theorem route_conv [Bare D] {u} (e : Conv D G (.Sort u) S T) : Route D G S ↔ Route D G T :=
  conv_of_residual routeStep routePi
    (fun a b c => ⟨fun r => r.jump (.residual a b c), fun r => r.jump (.reverse a b c)⟩)
    (fun c a => ⟨fun r => r.jump (.binder c a), fun r => r.jump (.restore c a)⟩) e

def RouteHit (D : Signature) := ∃ G T x, Route D G T ∧ Direct D G x T

private theorem stopAt [Bare D] {x} (h : HasType D G x T) (r : Route D G T) : RouteHit D := by
  cases h with
  | direct d => exact ⟨_,_,_,r,d⟩
  | change d c => exact ⟨_,_,_,(route_conv c).mpr r,d⟩

/-- Before using any of the nine omitted rules, its typing premises
already give an inhabitant at the input. Stop there and undo any final
conversion on that inhabitant. -/
theorem Trace.cut [Bare D] (t : Trace D G T) : Route D G T ∨ RouteHit D := by
  induction t with
  | loop => exact .inl (.start ⟨_,_,.stop,.stop⟩)
  | step e _ ih => exact ih.imp_left (routeStep e).mp
  | back e _ ih => exact ih.imp_left (routeStep e).mpr
  | body _ ih => exact ih.imp_left routePi.mp
  | pi _ ih => exact ih.imp_left routePi.mpr
  | conv e _ ih => exact ih.imp_left (route_conv e).mp
  | residual a b c _ ih => exact ih.imp_left fun r => r.jump (.residual a b c)
  | reverse a b c _ ih => exact ih.imp_left fun r => r.jump (.reverse a b c)
  | binder c a _ ih => exact ih.imp_left fun r => r.jump (.binder c a)
  | restore c a _ ih => exact ih.imp_left fun r => r.jump (.restore c a)
  | path p j m _ ih => exact ih.imp_left fun r => r.jump (.path p j m)
  | nat m s n _ ih => exact ih.imp_left fun r => r.jump (.nat m s n)
  | app f a _ ih => exact .inr (ih.elim (stopAt (.direct (.app f a))) id)
  | fst p _ ih => exact .inr (ih.elim (stopAt (.direct (.fst p))) id)
  | snd p _ ih => exact .inr (ih.elim (stopAt (.direct (.snd p))) id)
  | pair a b s _ ih => exact .inr (ih.elim (stopAt (.direct (.pair s (.nil s) a b))) id)
  | pack a x _ ih => exact .inr (ih.elim (stopAt (.direct (.mkSquash a x))) id)
  | unpack p _ ih => exact .inr (ih.elim (stopAt (.direct (.unsquashEmpty p))) id)
  | squashCase p m b _ ih => exact .inr (ih.elim (stopAt (.direct (.elimSquash p m b))) id)
  | empty t m _ ih => exact .inr (ih.elim (stopAt (.direct (.elimEmpty t m))) id)
  | sempty t m _ ih => exact .inr (ih.elim (stopAt (.direct (.elimSEmpty t m))) id)

theorem routeHit_of_point_trace [Bare D] (t : Trace D loops.raw (.Var 2)) : RouteHit D :=
  t.cut.elim (stopAt (.direct (.var (i := 1) (A := .Var 0) rfl))) id

theorem slotFree_iff_no_routeHit [Bare D] (ng : ∀ i, D.arity i = none) : SlotFree D ↔ ¬ RouteHit D := by
  constructor
  · rintro s ⟨_,_,_,r,d⟩
    exact (no_clash_iff_slotFree ng).mpr s (forced_terminal ng (.direct d) r.trace.forces)
  intro n
  apply slotFree_iff_no_trace.mpr
  intro G i A l t
  exact n (t.cut.elim (stopAt (.direct (.var l))) id)

/-- Abstract a well-formed telescope, then project from the pair of
the resulting closed function and zero. -/
theorem Trace.closed_nat {x u} (c : K1.Context D G) (a : HasType D G T (.Sort u))
    (b : HasType D G x T) (t : Trace D G T) : Trace D [] .Nat := by
  induction c generalizing x T u with
  | empty =>
    have z : HasType D [] .Zero (Expr.Nat.subst [x]) := .direct .zero
    have s := HasType.direct (Direct.sigma a (.direct .nat))
    have p := HasType.direct (Direct.pair s (.nil s) b z)
    exact .pair b z s (.fst p t)
  | extend _ h ih =>
    exact ih (.direct (.pi h a)) (.direct (.lam h b)) (.pi t)

/-- The closed function returning the generic point can be formed under
the Nat binder without invoking weakening for arbitrary judgments. -/
theorem point_trace_iff_closed_nat : Trace D loops.raw (.Var 2) ↔ Trace D [] .Nat := by
  have v : Valid D .zero := by simp [Valid, Level.Canonical, Level.zero, Level.constant]
  have a : HasType D types.raw (.Var 0) (.Sort .zero) := .direct (.var (A := .Sort .zero) rfl)
  have l : HasType D points.raw loopDomain (.Sort .zero) := typed loop_type
  have x : HasType D loops.raw (.Var 1) (.Var 2) := .direct (.var (i := 1) (A := .Var 0) rfl)
  constructor
  · exact fun t => t.closed_nat (.extend (.extend (.extend .empty (.direct (.sort v))) a) l)
      (.direct (.var (A := .Sort .zero) rfl)) x
  intro t
  let B := Expr.Pi (.Sort .zero) (.Pi (.Var 0) (.Pi loopDomain (.Var 2)))
  have f : HasType D [] (.Lam (.Sort .zero) (.Lam (.Var 0) (.Lam loopDomain (.Var 1))))
      (B.subst [.Zero]) := .direct (.lam (.direct (.sort v)) (.direct (.lam a (.direct (.lam l x)))))
  have a' : HasType D [.Sort .zero,.Nat] (.Var 0) (.Sort .zero) :=
    .direct (.var (A := .Sort .zero) rfl)
  have l' : HasType D [.Var 0,.Sort .zero,.Nat] loopDomain (.Sort .zero) :=
    .direct (.id (.direct (.var (A := .Sort .zero) rfl))
      (.direct (.var (A := .Var 0) rfl)) (.direct (.var (A := .Var 0) rfl)))
  have b := HasType.direct (Direct.pi (.direct (.sort v)) (.direct (.pi a' (.direct
    (.pi l' (.direct (.var (i := 2) (A := .Sort .zero) rfl)))))))
  have s := HasType.direct (Direct.sigma (.direct .nat) b)
  have z : HasType D [] .Zero .Nat := .direct .zero
  have p := HasType.direct (Direct.pair s (.nil s) z f)
  have r : Trace D [] B := .pair z f s (.fst p t)
  exact .body (.body (.body r))

theorem point_trace_iff_inhabited :
    Trace D loops.raw (.Var 2) ↔
      ∃ G T x u, K1.Context D G ∧ HasType D G T (.Sort u) ∧ HasType D G x T ∧ Trace D G T := by
  constructor
  · exact fun t => ⟨[],.Nat,.Zero,.zero,.empty,.direct .nat,.direct .zero,
      point_trace_iff_closed_nat.mp t⟩
  rintro ⟨_,_,_,_,c,a,b,t⟩
  exact point_trace_iff_closed_nat.mpr (t.closed_nat c a b)

/-- The remaining exclusion can be tested at one signature with no
universe parameters. Level substitution preserves the closed Nat demand. -/
def bare : Signature :=
  { universes := 0, arity := fun _ => none, typeAt := fun _ _ => .Nat, bodyAt := fun _ _ => none }

instance : Bare bare := ⟨nofun, nofun⟩

theorem no_point_trace_iff_bare :
    (∀ {E : Signature} [Bare E], (∀ i, E.arity i = none) → ¬ Trace E loops.raw (.Var 2)) ↔
      ¬ Trace bare [] .Nat := by
  constructor
  · exact fun h t => h (E := bare) (fun _ => rfl) (point_trace_iff_closed_nat.mpr t)
  intro n E _ ng t
  exact not_forced_iff.mpr n
    (forced_levels (zeroLevels (F := bare) ng) (point_trace_iff_closed_nat.mp t).forces)

end K1.Gpd.Interp.Test.Spine
