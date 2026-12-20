import K1.RawEntry

namespace K1.Raw

open Gpd.Interp Gpd.Interp.Test Gpd.Interp.Test.Spine

/-! Semantic formation along arbitrary traces. The raw step rules carry no
typing premises. In particular, after a backwards step the usual inversion
lemmas for HasType need not apply. -/

inductive Telescope : Ctx → Prop where
  | nil : Telescope []
  | cons : Telescope G → Sound G A (.Sort u) → Telescope (A :: G)

section
variable {G : Ctx} {A B C S T x : Expr} {u : Level} {n : Nat}

/-- A single bound suffices for all substitutions into this telescope. -/
theorem Telescope.bound (c : Telescope G) :
    ∃ k, ∀ {i ρ σ}, Fits i G ρ σ → Fits k G ρ σ := by
  induction c with
  | nil => exact ⟨0, fun h => by cases h; exact .nil⟩
  | @cons G A v _ a ih =>
    obtain ⟨k,t⟩ := ih
    refine ⟨max k (rank v), ?_⟩
    intro i ρ σ h
    cases h with
    | cons g w =>
      exact .cons ((t g).lift (Nat.le_max_left _ _))
        ((w.cast (a.type g.left) (a.type g.symm.left)).lift (Nat.le_max_right _ _))

theorem Sound.formed (t : Sound G x T) (c : Telescope G) :
    ∃ v, Sound G T (.Sort v) := by
  obtain ⟨k,b⟩ := c.bound
  obtain ⟨m,f⟩ := t k
  refine ⟨.constant m, soundType fun h => ?_⟩
  obtain ⟨_,l,r,_⟩ := f (b h)
  exact universe_iff.mpr ⟨_,l,r⟩

private theorem splitPi {D : Expr}
    (h : universeRel n (.Pi A B) (.Pi C D)) :
    universeRel n A C ∧
      ∀ {k y}, At k A C x y → universeRel n (B.subst [x]) (D.subst [y]) := by
  obtain ⟨_,l,r⟩ := universe_iff.mp h
  cases l with
  | step s => cases s
  | pi d i e =>
    generalize eq : fnTree _ _ = R at r
    cases r with
    | step s => cases s
    | pi c j _ =>
      cases domain eq
      refine ⟨universe_iff.mpr ⟨_,d,c⟩, ?_⟩
      intro k y a
      obtain ⟨_,w,_,z⟩ := a
      cases unique d w
      have yy := (stable d).leftSelf ((stable d).symm z)
      refine universe_iff.mpr ⟨_,i x ((stable d).leftSelf z),?_⟩
      rw [e x y z, fiber eq yy]
      exact j y yy

theorem Sound.pi_inv (t : Sound G (.Pi A B) (.Sort u)) :
    Sound G A (.Sort u) ∧ Sound (A :: G) B (.Sort u) := by
  constructor
  · exact soundType fun h => (splitPi (x := .Zero) (t.type h)).1
  apply soundType
  intro k ρ σ h
  cases h with
  | cons g a =>
    rw [← inst_body, ← inst_body]
    exact (splitPi (t.type g)).2 a

def Formed (G : Ctx) (T : Expr) := Telescope G ∧ ∃ u, Sound G T (.Sort u)

private theorem viaTerm (c : Telescope G) (t : HasType bare G x T) : Formed G T :=
  ⟨c,(fundamental t).formed c⟩

private theorem stepFormed (s : Step bare S T) : Formed G S ↔ Formed G T := by
  have shift (ρ : Env) := inst_step (fun _ => rfl) ρ s
  constructor
  · rintro ⟨c,v,t⟩
    exact ⟨c,v,soundType fun h => ((stableUniverse _).right (shift _)).mp
      (((stableUniverse _).step (shift _)).mp (t.type h))⟩
  · rintro ⟨c,v,t⟩
    exact ⟨c,v,soundType fun h => ((stableUniverse _).right (shift _)).mpr
      (((stableUniverse _).step (shift _)).mpr (t.type h))⟩

private theorem changeSound (e : Conv bare G (.Sort u) A C) (s : Sound (A :: G) x T) :
    Sound (C :: G) x T := by
  intro k
  obtain ⟨n,f⟩ := s (max k (rank u))
  refine ⟨n,fun h => ?_⟩
  cases h with
  | cons l a =>
    have d : Agree G u C A := (fundamentalConv e.symm).agree
    exact f (.cons (l.lift (Nat.le_max_left _ _))
      ((a.cast (d l.left) (d l.symm.left)).lift (Nat.le_max_right _ _)))

private theorem changeBinder (e : Conv bare G (.Sort u) A C)
    (r : Formed (A :: G) T) : Formed (C :: G) T := by
  obtain ⟨c,v,t⟩ := r
  cases c with
  | cons g _ =>
    exact ⟨.cons g (fundamental e.right),v,changeSound e t⟩

theorem trace_formed (r : Trace bare G T) : Formed G T := by
  induction r with
  | loop =>
    have v : Valid bare .zero := by simp [Valid, Level.Canonical, Level.zero, Level.constant]
    have a : HasType bare types.raw (.Var 0) (.Sort .zero) :=
      .direct (.var (A := .Sort .zero) rfl)
    exact ⟨.cons (.cons (.cons .nil (fundamental (.direct (.sort v)))) (fundamental a))
      (fundamental (typed loop_type)),_,fundamental (typed k_type)⟩
  | step s _ ih => exact (stepFormed s).mp ih
  | back s _ ih => exact (stepFormed s).mpr ih
  | body _ ih =>
    obtain ⟨c,_,t⟩ := ih
    exact ⟨.cons c t.pi_inv.1,_,t.pi_inv.2⟩
  | pi _ ih =>
    obtain ⟨c,_,t⟩ := ih
    cases c with | cons g a => exact ⟨g,_,(a.binders t).1⟩
  | conv e _ ih => exact ⟨ih.1,_,fundamental e.right⟩
  | residual _ b _ _ ih | reverse b _ _ _ ih => exact ⟨ih.1,_,fundamental b⟩
  | binder e _ _ ih => exact changeBinder e ih
  | restore e _ _ ih => exact changeBinder e.symm ih
  | app f _ _ ih =>
    obtain ⟨_,t⟩ := (fundamental f).formed ih.1
    exact ⟨.cons ih.1 t.pi_inv.1,_,t.pi_inv.2⟩
  | fst p _ ih | snd p _ ih => exact viaTerm ih.1 p
  | pair _ b _ _ ih | squashCase _ _ b _ ih => exact viaTerm ih.1 b
  | pack a _ _ ih => exact ⟨ih.1,_,fundamental a⟩
  | unpack p _ ih | empty p _ _ ih | sempty p _ _ ih => exact viaTerm ih.1 p
  | @path _ _ _ _ _ _ _ v p j m _ ih =>
    obtain ⟨c,_,t⟩ := ih
    refine ⟨c,v,soundType ?_⟩
    intro k ρ σ h
    obtain ⟨_,f⟩ := fundamental p k
    have l := (motiveJ j (fundamental m) h.left (f h.left)).2
    have r := (motiveJ j (fundamental m) h.symm.left (f h.symm.left)).2
    obtain ⟨_,a,b⟩ := universe_iff.mp (t.type h)
    obtain ⟨_,d,e⟩ := universe_iff.mp l
    obtain ⟨_,i,o⟩ := universe_iff.mp r
    cases unique a e
    cases unique b o
    exact universe_iff.mpr ⟨_,d,i⟩
  | @nat _ _ v _ _ m _ _ _ ih =>
    refine ⟨ih.1,v,soundType ?_⟩
    intro k ρ σ h
    have a := (fundamental m).type (.cons h ⟨_,.nat,.nat,0,.zero,.zero⟩)
    rwa [inst_fresh,inst_fresh] at a

end

/-- A term built from one direct derivation by changing types and
binders, abstracting or applying to a fresh variable, and filling J
and Nat base cases. There is no trace premise and no special K rule. -/
inductive Replay : Ctx → Expr → Expr → Prop where
  | direct : Direct bare G x T → Replay G x T
  | step : Step bare S T → Replay G x S → Replay G x T
  | back : Step bare S T → Replay G x T → Replay G x S
  | lam : Replay (A :: G) b B → Replay G (.Lam A b) (.Pi A B)
  | fresh : Replay G f (.Pi A B) → Replay (A :: G) (K1.fresh f) B
  | cast : HasType bare G S (.Sort u) → HasType bare G T (.Sort u) →
      (Residual bare G S T ∨ Residual bare G T S) → Replay G x S → Replay G x T
  | binder : Conv bare G (.Sort u) A C →
      (HasType bare (A :: G) T (.Sort v) ∨ HasType bare (C :: G) T (.Sort v)) →
      Replay (A :: G) x T → Replay (C :: G) x T
  | j : HasType bare G p (.Id A x y) → JScope G A x H →
      HasType bare H (K1.fresh (K1.fresh m)) (.Sort v) →
      Replay G b (.App (.App m x) (.Refl A x)) → Replay G (.J m b p) (.App (.App m y) p)
  | nat : HasType bare (.Nat :: G) (K1.fresh m) (.Sort v) → HasType bare G s (natStep m) →
      HasType bare G t .Nat → Replay G b (.App m .Zero) → Replay G (.ElimNat m b s t) (.App m t)

variable {G H : Ctx} {A B C S T x : Expr} {u : Level}

private def Built (G : Ctx) (T : Expr) := ∃ x, Replay G x T

private theorem descendBuilt (d : Descent bare G S H T) : Built G S ↔ Built H T := by
  induction d with
  | stop => exact Iff.rfl
  | step e _ ih =>
    exact Iff.trans ⟨fun ⟨_,r⟩ => ⟨_,.step e r⟩,fun ⟨_,r⟩ => ⟨_,.back e r⟩⟩ ih
  | body _ ih =>
    exact Iff.trans ⟨fun ⟨_,r⟩ => ⟨_,.fresh r⟩,fun ⟨_,r⟩ => ⟨_,.lam r⟩⟩ ih

private theorem meetBuilt (m : Meet bare G S H T) : Built G S ↔ Built H T := by
  obtain ⟨_,_,p,q⟩ := m
  exact (descendBuilt p).trans (descendBuilt q).symm

private theorem replayJump (j : Jump bare G S H T) : Built H T → Built G S := by
  rintro ⟨_,r⟩
  cases j with
  | residual a b c => exact ⟨_,.cast b a (.inr c) r⟩
  | reverse a b c => exact ⟨_,.cast a b (.inl c) r⟩
  | binder e a => exact ⟨_,.binder e.symm (.inr a) r⟩
  | restore e a => exact ⟨_,.binder e (.inl a) r⟩
  | path p j m => exact ⟨_,.j p j m r⟩
  | nat m s n => exact ⟨_,.nat m s n r⟩

private theorem replayRoute (r : Route bare G T) : Built G T → Built loops.raw kGoal := by
  induction r with
  | start m => exact (meetBuilt m).mpr
  | next _ j m ih => exact fun b => ih (replayJump j ((meetBuilt m).mpr b))

private theorem Replay.hit (r : Replay G x T) (t : Trace bare G T) : RouteHit bare := by
  induction r with
  | direct d => exact t.cut.elim (fun q => ⟨_,_,_,q,d⟩) id
  | step s _ ih => exact ih (.back s t)
  | back s _ ih => exact ih (.step s t)
  | lam _ ih => exact ih (.body t)
  | fresh _ ih => exact ih (.pi t)
  | cast a b e _ ih =>
    exact ih (e.elim (fun h => .reverse a b h t) (fun h => .residual b a h t))
  | binder e a _ ih =>
    exact ih (a.elim (fun h => .restore e h t) (fun h => .binder e.symm h t))
  | j p j m _ ih => exact ih (.path p j m t)
  | nat m s n _ ih => exact ih (.nat m s n t)

theorem routeHit_iff_replay : RouteHit bare ↔ ∃ f, Replay [] f kSchema := by
  constructor
  · rintro ⟨_,_,_,r,d⟩
    obtain ⟨_,p⟩ := replayRoute r ⟨_,.direct d⟩
    exact ⟨_,.lam (.lam (.lam p))⟩
  · rintro ⟨_,p⟩
    exact p.hit (.pi (.pi (.pi .loop)))

private theorem residualAt {ρ k} (h : Fits k G ρ ρ) (r : Residual bare G S T) :
    ∃ i, universeRel i (inst ρ S) (inst ρ T) := by
  cases r with
  | change c d =>
    obtain ⟨_,a,b⟩ := universe_iff.mp ((fundamentalConv c).agree h)
    exact ⟨_,Same.sort ⟨_,_,b,b,((fundamentalConv d).2 h).get a⟩⟩
  | @app _ B _ _ _ _ _ c d e =>
    obtain ⟨_,a⟩ := (fundamentalConv c).2 h
    obtain ⟨_,b⟩ := (fundamentalConv d).2 h
    obtain ⟨_,l,_,z⟩ := At.app (B := inst ρ B 1) (E := inst ρ B 1) a b
    rw [inst_body, ← inst_subst, e] at l
    exact ⟨_,At.sort ⟨_,l,l,z⟩⟩
  | fst c =>
    obtain ⟨_,a⟩ := (fundamentalConv c).2 h
    exact ⟨_,a.projections.1.sort⟩
  | @snd _ B _ _ _ c e =>
    obtain ⟨_,a⟩ := (fundamentalConv c).2 h
    obtain ⟨_,l,_,z⟩ := (At.projections (B := inst ρ B 1) (E := inst ρ B 1) a).2
    rw [inst_body] at l
    have e_inst := congrArg (fun z => inst ρ z) e
    dsimp only at e_inst
    rw [inst_subst] at e_inst
    erw [e_inst] at l
    exact ⟨_,At.sort ⟨_,l,l,z⟩⟩
  | sigma a b => exact ⟨_,(Related.binders (fundamentalConv a) (fundamentalConv b) h).2⟩
  | id a b c | seq a b c =>
    have q := Related.identities (fundamentalConv a) (fundamentalConv b) (fundamentalConv c) h
    first | exact ⟨_,q.1⟩ | exact ⟨_,q.2⟩
  | squash a =>
    obtain ⟨_,d,e⟩ := universe_iff.mp ((fundamentalConv a).agree h)
    exact ⟨_,universe_iff.mpr ⟨_,.squash d,.squash e⟩⟩

private theorem residualAgree (a : HasType bare G S (.Sort u))
    (b : HasType bare G T (.Sort u)) (r : Residual bare G S T) : Agree G u S T := by
  intro k ρ σ h
  obtain ⟨_,p,q⟩ := universe_iff.mp ((fundamental a).type h)
  obtain ⟨_,_,t⟩ := universe_iff.mp ((fundamental b).type h)
  obtain ⟨_,e⟩ := residualAt h.symm.left r
  obtain ⟨_,l,m⟩ := universe_iff.mp e
  cases unique q l
  cases unique m t
  exact universe_iff.mpr ⟨_,p,t⟩

private theorem stepSound (s : Step bare S T) : Sound G x S ↔ Sound G x T := by
  have shift (ρ : Env) := inst_step (fun _ => rfl) ρ s
  constructor <;> intro t k <;> obtain ⟨n,f⟩ := t k <;> refine ⟨n,fun h => ?_⟩
  · obtain ⟨_,a,b,r⟩ := f h
    exact ⟨_,(Code.after (shift _)).mp a,(Code.after (shift _)).mp b,r⟩
  · obtain ⟨_,a,b,r⟩ := f h
    exact ⟨_,.step (shift _) a,.step (shift _) b,r⟩

/-- The trace supplies semantic formation for the otherwise unguarded
lambda rule. All J and Nat steps build actual raw eliminators. -/
theorem Replay.sound (r : Replay G x T) (t : Trace bare G T) : Sound G x T := by
  induction r with
  | direct d => exact fundamental (.direct d)
  | step s _ ih => exact (stepSound s).mp (ih (.back s t))
  | back s _ ih => exact (stepSound s).mpr (ih (.step s t))
  | lam _ ih =>
    obtain ⟨_,a⟩ := (trace_formed t).2
    exact a.pi_inv.1.lam (ih (.body t))
  | fresh _ ih => exact (ih (.pi t)).fresh
  | cast a b e _ ih =>
    cases e with
    | inl h => exact (ih (.reverse a b h t)).change (residualAgree a b h)
    | inr h => exact (ih (.residual b a h t)).change (Agree.symm (residualAgree b a h))
  | binder e a _ ih =>
    exact changeSound e (ih (a.elim (fun h => .restore e h t) (fun h => .binder e.symm h t)))
  | j p j m _ ih => exact (fundamental p).j j (fundamental m) (ih (.path p j m t))
  | nat m s n _ ih =>
    exact (fundamental m).elimNat (ih (.nat m s n t)) (fundamental s) (fundamental n)

/-- A witness has to realize K using the restricted term construction.
The existence of an arbitrary raw realizer does not supply this derivation. -/
theorem replay_of_identity_trace (t : Trace bare [] (.Pi .Nat .Nat)) :
    ∃ f, Replay [] f kSchema ∧ Sound [] f kSchema := by
  have e := entry_iff_crossing.mpr (crossing_iff_identity_trace.mpr t)
  obtain ⟨f,r⟩ := routeHit_iff_replay.mp
    (routeHit_of_point_trace (point_trace_iff_closed_nat.mpr e.trace))
  exact ⟨f,r,r.sound (.pi (.pi (.pi .loop)))⟩

theorem replay_of_first_exit (h : FirstExit) :
    ∃ f, Replay [] f kSchema ∧ Sound [] f kSchema :=
  replay_of_identity_trace (crossing_iff_identity_trace.mp (crossing_iff_first_exit.mpr h))

/-- Discarding the ill-typed argument (0 0) is legal for raw head
computation, even in the empty context with no globals. -/
private def discard (T : Expr) := Expr.App (.Lam .Nat T) (.App .Zero .Zero)

private theorem discard_untyped : ¬ HasType bare [] (discard T) A := by
  intro h
  obtain ⟨_,d,_⟩ := h.invert
  cases d with
  | app _ a =>
    obtain ⟨_,e,_⟩ := a.invert
    cases e with
    | app f _ =>
      cases f with
      | direct d => cases d
      | change d c =>
        cases d
        have t := (toNat_iff_of_universe (closedConv c).sort).mp .done
        cases t with | step s => cases s

/-- Semantic formation cannot be replaced with syntactic formation,
even for a single backwards step from the closed schema. -/
theorem trace_untyped :
    ∃ T, Trace bare [] T ∧ Step bare T kSchema ∧ ∀ A, ¬ HasType bare [] T A := by
  have e : Step bare (discard kSchema) kSchema := .beta (b := kSchema)
  exact ⟨_,.back e (.pi (.pi (.pi .loop))),e,fun _ => discard_untyped⟩

/-- Even at a semantically formed closed type, a replayed zero can fail
to type-check. Inverting the final change would type the target. -/
theorem replay_untyped :
    ∃ T, Replay [] .Zero T ∧ Sound [] .Zero T ∧ ¬ HasType bare [] .Zero T := by
  have e : Step bare (discard .Nat) .Nat := .beta (b := .Nat)
  refine ⟨_,.back e (.direct .zero),(stepSound e).mpr (fundamental (.direct .zero)),?_⟩
  intro h
  cases h with
  | direct d => cases d
  | change _ c => exact discard_untyped c.right

end K1.Raw
