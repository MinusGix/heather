import K1.GpdSlot

namespace K1.Gpd.Interp.Test.Spine

/-! Work backwards from the destination. Only head steps can be
discarded at the empty telescope. In particular the body of a Pi which
returns Nat is not itself a closed Nat observation. -/

inductive ToNat (D : Signature) : Expr → Prop where
  | done : ToNat D .Nat
  | step : Step D S T → ToNat D T → ToNat D S

variable {D : Signature} {G : Ctx} {S T : Expr}

theorem ToNat.after (e : Step D S T) : ToNat D S ↔ ToNat D T := by
  refine ⟨?_, .step e⟩
  intro h
  cases h with
  | done => cases e
  | step f t => cases step_unique e f; exact t

theorem ToNat.trace (h : ToNat D T) (r : Trace D G T) : Trace D G .Nat := by
  induction h with
  | done => exact r
  | step e _ ih => exact ih (.step e r)

/-- The four residual shapes whose target can compute. The other
four compare two rigid heads different from Nat. -/
inductive Active (D : Signature) : Expr → Expr → Prop where
  | change : Conv D [] (.Sort u) A (.Sort v) → Conv D [] A x y → Active D x y
  | app : Conv D [] (.Pi A B) f g → Conv D [] A x y →
      B.subst [x] = .Sort v → Active D (.App f x) (.App g y)
  | fst : Conv D [] (.Sigma (.Sort v) B) p q → Active D (.Fst p) (.Fst q)
  | snd : Conv D [] (.Sigma A B) p q → B.subst [.Fst p] = .Sort v →
      Active D (.Snd p) (.Snd q)

theorem Active.residual (e : Active D S T) : Residual D [] S T := by
  cases e with
  | change c d => exact .change c d
  | app c d h => exact .app c d h
  | fst c => exact .fst c
  | snd c h => exact .snd c h

theorem Residual.active (e : Residual D [] S T) (h : ToNat D S ∨ ToNat D T) :
    Active D S T := by
  cases e with
  | change c d => exact .change c d
  | app c d b => exact .app c d b
  | fst c => exact .fst c
  | snd c b => exact .snd c b
  | sigma | id | seq | squash =>
    rcases h with h | h <;> cases h with | step s => cases s

/-- Possible last transitions before a closed head computation.
The direction of a dependent comparison matters for the substitution. -/
inductive IntoNat (D : Signature) : Expr → Expr → Prop where
  | compare {S T} : HasType D [] S (.Sort u) → HasType D [] T (.Sort u) →
      (Active D S T ∨ Active D T S) → IntoNat D S T
  | pair : HasType D [] a A → HasType D [] b (B.subst [a]) →
      HasType D [] (.Sigma A B) (.Sort u) → IntoNat D (.Sigma A B) (B.subst [a])
  | pack : HasType D [] A (.Sort u) → HasType D [] x A → IntoNat D (.Squash A) A
  | path : HasType D [] p (.Id A x y) → JScope [] A x H →
      HasType D H (fresh (fresh m)) (.Sort v) →
      IntoNat D (.App (.App m y) p) (.App (.App m x) (.Refl A x))
  | nat : HasType D [.Nat] (fresh m) (.Sort v) → HasType D [] s (natStep m) →
      HasType D [] n .Nat → IntoNat D (.App m n) (.App m .Zero)

theorem IntoNat.trace (e : IntoNat D S T) (r : Trace D [] S) : Trace D [] T := by
  cases e with
  | compare a b c =>
    exact c.elim (fun x => .residual a b x.residual r) (fun x => .reverse b a x.residual r)
  | pair a b c => exact .pair a b c r
  | pack a x => exact .pack a x r
  | path p j m => exact .path p j m r
  | nat m s n => exact .nat m s n r

/-- A counterexample to backwards preservation at one reached input. -/
def NatEntry (D : Signature) :=
  ∃ S T, Trace D [] S ∧ IntoNat D S T ∧ ToNat D T ∧ ¬ ToNat D S

section
variable {P : Prop}

private def Cut (D : Signature) (P : Prop) :=
  ∀ {S T}, Trace D [] S → IntoNat D S T → ToNat D T → (ToNat D S → P) → P

private def Safe (D : Signature) (P : Prop) (G : Ctx) (T : Expr) :=
  Trace D G T ∧ (G = [] → ToNat D T → P)

private theorem safeStep (e : Step D S T) : Safe D P G S ↔ Safe D P G T :=
  ⟨fun ⟨r,h⟩ => ⟨.step e r, fun g t => h g ((ToNat.after e).mpr t)⟩,
   fun ⟨r,h⟩ => ⟨.back e r, fun g t => h g ((ToNat.after e).mp t)⟩⟩

private theorem safePi {A B} : Safe D P G (.Pi A B) ↔ Safe D P (A :: G) B := by
  constructor
  · exact fun h => ⟨.body h.1, by simp⟩
  · exact fun h => ⟨.pi h.1, by intro _ t; cases t with | step e => cases e⟩

private theorem safeBinder {A C E u v} (c : Conv D G (.Sort u) A C)
    (a : HasType D (A :: G) E (.Sort v)) : Safe D P (A :: G) E ↔ Safe D P (C :: G) E :=
  ⟨fun h => ⟨.binder c a h.1, by simp⟩, fun h => ⟨.restore c a h.1, by simp⟩⟩

private theorem safeResidual (ok : Cut D P) {u} (a : HasType D G S (.Sort u))
    (b : HasType D G T (.Sort u)) (e : Residual D G S T) : Safe D P G S ↔ Safe D P G T := by
  constructor
  · rintro ⟨r,h⟩
    refine ⟨.residual a b e r, ?_⟩
    rintro rfl t
    exact ok r (.compare a b (.inl (e.active (.inr t)))) t (h rfl)
  · rintro ⟨r,h⟩
    refine ⟨.reverse a b e r, ?_⟩
    rintro rfl t
    exact ok r (.compare b a (.inr (e.active (.inl t)))) t (h rfl)

private theorem cutAux [Bare D] (ok : Cut D P) (r : Trace D G T) (g : G = []) :
    ToNat D T → P := by
  suffices Safe D P G T from this.2 g
  clear g
  induction r with
  | loop => exact ⟨.loop, by simp [loops, extend]⟩
  | step e _ ih => exact (safeStep e).mp ih
  | back e _ ih => exact (safeStep e).mpr ih
  | pi _ ih => exact safePi.mpr ih
  | body _ ih => exact safePi.mp ih
  | conv c _ ih =>
    exact (conv_of_residual (R := Safe D P) safeStep safePi (safeResidual ok) safeBinder c).mp ih
  | residual a b c _ ih => exact (safeResidual ok a b c).mp ih
  | reverse a b c _ ih => exact (safeResidual ok a b c).mpr ih
  | binder c a _ ih => exact (safeBinder c a).mp ih
  | restore c a _ ih => exact (safeBinder c a).mpr ih
  | app f a r => exact ⟨.app f a r, by simp⟩
  | fst p r => exact ⟨.fst p r, by intro _ t; cases t with | step e => cases e⟩
  | snd p r => exact ⟨.snd p r, by intro _ t; cases t with | step e => cases e⟩
  | unpack p r => exact ⟨.unpack p r, by intro _ t; cases t with | step e => cases e⟩
  | squashCase p m b r =>
    exact ⟨.squashCase p m b r, by intro _ t; cases t with | step e => cases e⟩
  | empty t m r => exact ⟨.empty t m r, by intro _ h; cases h with | step e => cases e⟩
  | sempty t m r => exact ⟨.sempty t m r, by intro _ h; cases h with | step e => cases e⟩
  | pair a b c r ih =>
    refine ⟨.pair a b c r, ?_⟩
    rintro rfl t
    exact ok r (.pair a b c) t (ih.2 rfl)
  | pack a x r ih =>
    refine ⟨.pack a x r, ?_⟩
    rintro rfl t
    exact ok r (.pack a x) t (ih.2 rfl)
  | path p j m r ih =>
    refine ⟨.path p j m r, ?_⟩
    rintro rfl t
    exact ok r (.path p j m) t (ih.2 rfl)
  | nat m s n r ih =>
    refine ⟨.nat m s n r, ?_⟩
    rintro rfl t
    exact ok r (.nat m s n) t (ih.2 rfl)

/-- In a backwards proof one may either stop at the current entry
or continue from its source with a shorter trace. No decision about
normalization of the source is necessary. -/
theorem Trace.natCut [Bare D] (r : Trace D [] .Nat)
    (cut : ∀ {S T}, Trace D [] S → IntoNat D S T → ToNat D T → (ToNat D S → P) → P) :
    P :=
  cutAux cut r rfl .done

end

/-- Any decidable collection of known computations can be skipped
constructively, retaining a positive witness outside the collection. -/
theorem Trace.entry_outside [Bare D] (r : Trace D [] .Nat) (known : Expr → Prop)
    [DecidablePred known] (sound : ∀ S, known S → ToNat D S) :
    ∃ S T, Trace D [] S ∧ IntoNat D S T ∧ ToNat D T ∧ ¬ known S := by
  apply r.natCut
  intro S T q e t next
  by_cases h : known S
  · exact next (sound S h)
  · exact ⟨S,T,q,e,t,h⟩

theorem NatEntry.trace (h : NatEntry D) : Trace D [] .Nat := by
  obtain ⟨_,_,q,e,t,_⟩ := h
  exact t.trace (e.trace q)

private theorem pairZeros (r : Trace D [] .Nat) : Trace D [] (.Sigma .Nat .Nat) := by
  have s := HasType.direct (D := D) (G := []) (Direct.sigma (.direct .nat) (.direct .nat))
  exact .fst (.direct (.pair s (.nil s) (.direct .zero) (.direct .zero))) r

/-- The last edge can always be chosen to be the second component of
a pair of zeros. This may extend the trace, without testing normalization. -/
theorem natEntry_iff_pair_trace : NatEntry D ↔ Trace D [] (.Sigma .Nat .Nat) := by
  refine ⟨fun e => pairZeros e.trace, fun r => ?_⟩
  refine ⟨_,_,r,.pair (.direct .zero) (.direct .zero) (.direct (.sigma (.direct .nat)
    (.direct .nat))),.done,?_⟩
  intro h
  cases h with | step e => cases e

/-- Positive reachability suffices even constructively. There is no need
to locate the first crossing into the terms that compute to Nat. -/
theorem trace_nat_iff_entry : Trace D [] .Nat ↔ NatEntry D :=
  ⟨fun r => natEntry_iff_pair_trace.mpr (pairZeros r), NatEntry.trace⟩

theorem no_trace_nat_iff_no_entry : (¬ Trace D [] .Nat) ↔ ¬ NatEntry D :=
  not_congr trace_nat_iff_entry

theorem no_point_trace_iff_no_entry :
    (∀ {E : Signature} [Bare E], (∀ i, E.arity i = none) → ¬ Trace E loops.raw (.Var 2)) ↔
      ¬ NatEntry bare :=
  no_point_trace_iff_bare.trans no_trace_nat_iff_no_entry

/-- A single exclusion at the bare signature covers all signatures
without globals, including those with universe parameters. -/
theorem exclude_both_of_no_nat_entry [Bare D] (h : ¬ NatEntry bare) (ng : ∀ i, D.arity i = none) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) :=
  exclude_both_of_no_point_trace (no_point_trace_iff_no_entry.mpr h ng)

/-- The strength of the missing exclusion includes consistency of the
unbounded raw judgment. Eliminate a hypothetical empty term into the
constant K schema, then follow the trace back to the empty type. -/
theorem entry_of_empty {u t} (v : Valid D u) (h : HasType D [] t (.Empty u)) :
    NatEntry D := by
  have z : Valid D .zero := by simp [Valid, Level.Canonical, Level.zero, Level.constant]
  have schema : HasType D [.Empty u] kSchema
      (.Sort (Level.zero.succ.max (.max .zero (.max .zero .zero)))) := by
    have a : HasType D [.Var 0,.Sort .zero,.Empty u] (.Var 1) (.Sort .zero) :=
      .direct (.var (A := .Sort .zero) rfl)
    have x : HasType D [.Var 0,.Sort .zero,.Empty u] (.Var 0) (.Var 1) :=
      .direct (.var (A := .Var 0) rfl)
    have b : HasType D [loopDomain,.Var 0,.Sort .zero,.Empty u] (.Var 2) (.Sort .zero) :=
      .direct (.var (A := .Sort .zero) rfl)
    have y : HasType D [loopDomain,.Var 0,.Sort .zero,.Empty u] (.Var 1) (.Var 2) :=
      .direct (.var (A := .Var 0) rfl)
    have p : HasType D [loopDomain,.Var 0,.Sort .zero,.Empty u] (.Var 0) nextDomain :=
      .direct (.var (A := loopDomain) rfl)
    exact .direct (.pi (.direct (.sort z)) (.direct (.pi (.direct (.var (A := .Sort .zero) rfl))
      (.direct (.pi (.direct (.id a x x)) (.direct (.id (.direct (.id b y y)) p
        (.direct (.refl b y)))))))))
  have m := HasType.direct (Direct.lam (.direct (.empty v)) schema)
  have r : Trace D [] kSchema := .pi (.pi (.pi .loop))
  have e : Trace D [] (.Empty u) :=
    .empty h (.direct (.freshApp m)) (.back (.beta (b := kSchema)) r)
  exact trace_nat_iff_entry.mp (e.closed_nat .empty (.direct (.empty v)) h)

end K1.Gpd.Interp.Test.Spine
