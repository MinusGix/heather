import K1.GpdReject

namespace K1.Gpd.Interp.Test.Spine

open GpdFam

/-- The exact propositional content of either diagram. -/
structure PullbackTest (s t : Prop) : Prop where
  source : (¬ ¬ s) → s
  target : (¬ ¬ t) → t
  pull : t → s

private theorem stableAbsence {s : Prop} {X : Type _} (e : s ↔ ¬ Nonempty X) :
    (¬ ¬ s) → s :=
  fun h => e.mpr fun x => h fun a => e.mp a x

private abbrev baseCtx := nil.ctx
private abbrev indices := (natTy baseCtx).ext
private def predAt (s t : Prop) (n : Nat) : Prop := if n = 0 then s else t

/-- The zero fibre tests the source. All successor fibres test the target. -/
private def tests (s t : Prop) : Family indices where
  fibre i := PLift (¬ predAt s t i.2)
  transport p a := ⟨fun h => a.down ((congrArg (predAt s t) p.2.down).mpr h)⟩
  unit _ _ := Subsingleton.elim _ _
  comp _ _ _ := Subsingleton.elim _ _

private def idx (n : Nat) : baseCtx ⥤ indices :=
  (natTy baseCtx).diag (lit baseCtx n)

private def pt : baseCtx.Obj := ⟨()⟩

private theorem align {s t : Prop} (h : PullbackTest s t) {C : Groupoid.{1}}
    (f : C ⥤ indices) (c : C.Obj) (n : Nat) (e : (f.obj c).2 = n)
    (all : ∀ i, predAt s t (f.obj i).2 → predAt s t n) :
    predAt s t n ↔ ¬ Nonempty ((tests s t).toGpd.reindex f).Section := by
  constructor
  · rintro a ⟨b⟩
    exact (b.val c).down ((congrArg (predAt s t) e).mpr a)
  · intro none
    have nn : ¬ ¬ predAt s t n := fun neg =>
      none ⟨strictSection _ (fun i => ⟨fun r => neg (all i r)⟩)
        (fun _ => rfl)⟩
    cases n with
    | zero => exact h.source nn
    | succ => exact h.target nn

theorem pathDiagram_iff {s t : Prop} : PathDiagram s t ↔ PullbackTest s t := by
  constructor
  · intro d
    have pull := reject_branch d
    obtain ⟨_,_,_,_,_,a,b⟩ := d
    exact ⟨stableAbsence a, stableAbsence b, pull⟩
  · intro h
    let F := unitTy indices
    let x := triv indices
    let one := (natTy baseCtx).proj.comp (idx 1)
    refine ⟨indices,F,x,(tests s t).toGpd.reindex (F.forget x),
      one.comp (F.introId x),?_,?_⟩
    · apply align h ((F.introId x).comp (F.forget x)) ((idx 0).obj pt) 0 rfl
      intro i
      change predAt s t i.2 → s
      unfold predAt
      split
      · exact id
      · exact h.pull
    · exact align h ((one.comp (F.introId x)).comp (F.forget x))
        ((idx 0).obj pt) 1 rfl (fun _ => id)

theorem natDiagram_iff {s t : Prop} : NatDiagram s t ↔ PullbackTest s t := by
  constructor
  · intro d
    have pull := reject_zero d
    obtain ⟨_,_,_,_,a,b⟩ := d
    exact ⟨stableAbsence a, stableAbsence b, pull⟩
  · intro h
    refine ⟨baseCtx,(tests s t).toGpd,lit baseCtx 1,?_,
      align h (idx 0) pt 0 rfl (fun _ => id), align h (idx 1) pt 1 rfl (fun _ => id)⟩
    refine ⟨strictSection _ (fun i => ⟨fun r => i.2.down ?_⟩)
      (fun _ => rfl)⟩
    change t at r
    change predAt s t i.1.2
    unfold predAt
    split
    · exact h.pull r
    · exact r


/-- Closure rules before imposing the finite observation required by Reject.
No negative slot condition is used to generate demands. -/
structure ClosedTests (D : Signature) (P : TestRel) : Prop where
  loop : P loops.raw kGoal
  step : ∀ {G S T}, Step D S T → (P G S ↔ P G T)
  pi : ∀ {G A B}, P G (.Pi A B) ↔ P (A :: G) B
  conv : ∀ {G u S T}, Conv D G (.Sort u) S T → (P G S ↔ P G T)
  residual : ∀ {G u S T}, HasType D G S (.Sort u) → HasType D G T (.Sort u) →
    Residual D G S T → (P G S ↔ P G T)
  binder : ∀ {G u v A C E}, Conv D G (.Sort u) A C →
    HasType D (A :: G) E (.Sort v) →
    (P (A :: G) E ↔ P (C :: G) E)
  app : ∀ {G A B f a}, HasType D G f (.Pi A B) → HasType D G a A →
    P G (B.subst [a]) → P (A :: G) B
  fst : ∀ {G A B p}, HasType D G p (.Sigma A B) →
    P G A → P G (.Sigma A B)
  snd : ∀ {G A B p}, HasType D G p (.Sigma A B) →
    P G (B.subst [.Fst p]) → P G (.Sigma A B)
  pair : ∀ {G A B a b u}, HasType D G a A → HasType D G b (B.subst [a]) →
    HasType D G (.Sigma A B) (.Sort u) →
    P G (.Sigma A B) → P G (B.subst [a])
  pack : ∀ {G A x u}, HasType D G A (.Sort u) → HasType D G x A →
    P G (.Squash A) → P G A
  unpack : ∀ {G u p}, HasType D G p (.Squash (.Empty u)) →
    P G (.Empty u) → P G (.Squash (.Empty u))
  squashCase : ∀ {G A p m v b}, HasType D G p (.Squash A) →
    HasType D (.Squash A :: G) (fresh m) (.Sort v) → HasType D G b (squashBranch A m) →
    P G (.Squash (.App m p)) → P G (squashBranch A m)
  path : ∀ {G A x y p H m v}, HasType D G p (.Id A x y) → JScope G A x H →
    HasType D H (fresh (fresh m)) (.Sort v) →
    PullbackTest (P G (.App (.App m x) (.Refl A x)))
      (P G (.App (.App m y) p))
  nat : ∀ {G m v s n}, HasType D (.Nat :: G) (fresh m) (.Sort v) →
    HasType D G s (natStep m) → HasType D G n .Nat →
    PullbackTest (P G (.App m .Zero)) (P G (.App m n))
  empty : ∀ {G t u m v}, HasType D G t (.Empty u) →
    HasType D (.Empty u :: G) (fresh m) (.Sort v) →
    P G (.App m t) → P G (.Empty u)
  sempty : ∀ {G t u m v}, HasType D G t (.SEmpty u) →
    HasType D (.SEmpty u :: G) (fresh m) (.Sort v) →
    P G (.App m t) → P G (.SEmpty u)

variable {D : Signature} {G : Ctx} {S T : Expr} {R : TestRel}

/-- The least closed test, defined by intersection. -/
def forced (D : Signature) : TestRel :=
  fun G T => ∀ P, ClosedTests D P → P G T

private theorem pullInter {s t : TestRel → Prop}
    (d : ∀ P, ClosedTests D P → PullbackTest (s P) (t P)) :
    PullbackTest (∀ P, ClosedTests D P → s P) (∀ P, ClosedTests D P → t P) :=
  ⟨fun nn P c => (d P c).source fun n => nn fun a => n (a P c),
   fun nn P c => (d P c).target fun n => nn fun a => n (a P c),
   fun a P c => (d P c).pull (a P c)⟩

theorem forced_closed (D : Signature) : ClosedTests D (forced D) where
  loop _ c := c.loop
  step e := ⟨fun h P c => (c.step e).mp (h P c), fun h P c => (c.step e).mpr (h P c)⟩
  pi := ⟨fun h P c => c.pi.mp (h P c), fun h P c => c.pi.mpr (h P c)⟩
  conv e := ⟨fun h P c => (c.conv e).mp (h P c), fun h P c => (c.conv e).mpr (h P c)⟩
  residual a b r := ⟨fun h P c => (c.residual a b r).mp (h P c),
    fun h P c => (c.residual a b r).mpr (h P c)⟩
  binder e a := ⟨fun h P c => (c.binder e a).mp (h P c),
    fun h P c => (c.binder e a).mpr (h P c)⟩
  app f a h P c := c.app f a (h P c)
  fst p h P c := c.fst p (h P c)
  snd p h P c := c.snd p (h P c)
  pair a b u h P c := c.pair a b u (h P c)
  pack a x h P c := c.pack a x (h P c)
  unpack p h P c := c.unpack p (h P c)
  squashCase p m b h P c := c.squashCase p m b (h P c)
  path p j m := pullInter (fun _ c => c.path p j m)
  nat m s n := pullInter (fun _ c => c.nat m s n)
  empty t m h P c := c.empty t m (h P c)
  sempty t m h P c := c.sempty t m (h P c)

theorem invariant_closed [Bare D] (ok : Invariant D R) : ClosedTests D (Reject D R) where
  loop := .loop no_k_section
  step := reject_step
  pi := reject_pi
  conv := reject_conv ok.toStable
  residual := ok.residual
  binder := ok.binder
  app := ok.app
  fst := ok.fst
  snd := ok.snd
  pair := ok.pair
  pack := ok.pack
  unpack := ok.unpack
  squashCase := ok.squashCase
  path p j m := pathDiagram_iff.mp (ok.path p j m)
  nat m s n := natDiagram_iff.mp (ok.nat m s n)
  empty := ok.empty
  sempty := ok.sempty

/-- A finite route to an atomic test, independent of context. -/
inductive Observable (D : Signature) : Expr → Prop where
  | atom : Atomic D t → Observable D t
  | step : Step D s t → Observable D t → Observable D s
  | pi : Observable D B → Observable D (.Pi A B)

theorem reject_observable (h : Reject D R G T) : Observable D T := by
  induction h with
  | loop => exact .atom (.id (by intro e; cases e))
  | atom a _ => exact .atom a
  | step e _ ih => exact .step e ih
  | pi _ ih => exact .pi ih

theorem reject_forced : Reject D (forced D) G T ↔ forced D G T ∧ Observable D T := by
  have c := forced_closed D
  constructor
  · intro h
    refine ⟨?_, reject_observable h⟩
    induction h with
    | loop => exact c.loop
    | atom _ r => exact r
    | step e _ ih => exact (c.step e).mpr ih
    | pi _ ih => exact c.pi.mpr ih
  · rintro ⟨h,a⟩
    induction a generalizing G with
    | atom a => exact .atom a h
    | step e _ ih => exact .step e (ih ((c.step e).mp h))
    | pi _ ih => exact .pi (ih (c.pi.mp h))


theorem forced_binder {u v A C E} (e : Conv D G (.Sort u) A C)
    (a : HasType D (A :: G) E (.Sort v)) :
    Reject D (forced D) (A :: G) E ↔ Reject D (forced D) (C :: G) E := by
  rw [reject_forced, reject_forced, (forced_closed D).binder e a]

theorem forced_fst {A B p} (p' : HasType D G p (.Sigma A B))
    (h : Reject D (forced D) G A) : Reject D (forced D) G (.Sigma A B) :=
  .atom .sigma ((forced_closed D).fst p' (reject_forced.mp h).1)

theorem forced_snd {A B p} (p' : HasType D G p (.Sigma A B))
    (h : Reject D (forced D) G (B.subst [.Fst p])) : Reject D (forced D) G (.Sigma A B) :=
  .atom .sigma ((forced_closed D).snd p' (reject_forced.mp h).1)

theorem forced_unpack {u p} (p' : HasType D G p (.Squash (.Empty u)))
    (h : Reject D (forced D) G (.Empty u)) : Reject D (forced D) G (.Squash (.Empty u)) :=
  .atom .squash ((forced_closed D).unpack p' (reject_forced.mp h).1)

theorem forced_squashCase {A p m v b} (p' : HasType D G p (.Squash A))
    (m' : HasType D (.Squash A :: G) (fresh m) (.Sort v))
    (b' : HasType D G b (squashBranch A m))
    (h : Reject D (forced D) G (.Squash (.App m p))) :
    Reject D (forced D) G (squashBranch A m) :=
  reject_forced.mpr ⟨(forced_closed D).squashCase p' m' b' (reject_forced.mp h).1,
    .pi (.atom .squash)⟩

theorem forced_empty {t u m v} (a : HasType D G t (.Empty u))
    (b : HasType D (.Empty u :: G) (fresh m) (.Sort v))
    (h : Reject D (forced D) G (.App m t)) : Reject D (forced D) G (.Empty u) :=
  .atom .empty ((forced_closed D).empty a b (reject_forced.mp h).1)

theorem forced_sempty {t u m v} (a : HasType D G t (.SEmpty u))
    (b : HasType D (.SEmpty u :: G) (fresh m) (.Sort v))
    (h : Reject D (forced D) G (.App m t)) : Reject D (forced D) G (.SEmpty u) :=
  .atom .sempty ((forced_closed D).sempty a b (reject_forced.mp h).1)

theorem forced_residual_observable {u} (x : HasType D G S (.Sort u))
    (y : HasType D G T (.Sort u)) (c : Residual D G S T)
    (a : Observable D S) (b : Observable D T) :
    Reject D (forced D) G S ↔ Reject D (forced D) G T := by
  rw [reject_forced, reject_forced, (forced_closed D).residual x y c]
  exact ⟨fun h => ⟨h.1,b⟩, fun h => ⟨h.1,a⟩⟩

def Exposure (D : Signature) :=
  ∀ {G T}, forced D G T → Observable D T

def SlotFree (D : Signature) :=
  ∀ {G : Ctx} {i : Nat} {A : Expr}, G[i]? = some A → ¬ forced D G (A.shift (i+1) 0)

private theorem expose (e : Exposure D) : Reject D (forced D) G T ↔ forced D G T :=
  reject_forced.trans ⟨And.left, fun h => ⟨h,e h⟩⟩

theorem forced_frames (e : Exposure D) : Frames D (forced D) where
  residual a b r := by
    rw [expose e, expose e]
    exact (forced_closed D).residual a b r
  binder := forced_binder
  app f a h := (expose e).mpr ((forced_closed D).app f a ((expose e).mp h))
  fst := forced_fst
  snd := forced_snd
  pair a b u h := (expose e).mpr ((forced_closed D).pair a b u ((expose e).mp h))
  pack a x h := (expose e).mpr ((forced_closed D).pack a x ((expose e).mp h))
  unpack := forced_unpack
  squashCase := forced_squashCase
  path p j m := by
    rw [expose e, expose e, pathDiagram_iff]
    exact (forced_closed D).path p j m
  nat m s n := by
    rw [expose e, expose e, natDiagram_iff]
    exact (forced_closed D).nat m s n


theorem forced_invariant (e : Exposure D) (s : SlotFree D) : Invariant D (forced D) where
  toFrames := forced_frames e
  slot l h := s l (reject_forced.mp h).1
  empty := forced_empty
  sempty := forced_sempty

/-- Any solution must already realize every forced demand. -/
theorem forced_le [Bare D] (ok : Invariant D R) (h : forced D G T) : Reject D R G T :=
  h _ (invariant_closed ok)

theorem invariant_exists_iff [Bare D] :
    (∃ R : TestRel, Invariant D R) ↔ Exposure D ∧ SlotFree D := by
  constructor
  · rintro ⟨_,ok⟩
    exact ⟨fun h => reject_observable (forced_le ok h), fun l h => ok.slot l (forced_le ok h)⟩
  · exact fun ⟨e,s⟩ => ⟨_,forced_invariant e s⟩

theorem no_hit_of_forced [Bare D] (ng : ∀ i, D.arity i = none) (e : Exposure D) (s : SlotFree D) :
    ¬ Hit D :=
  no_hit_of_invariant ng (forced_invariant e s)


/-- Only these terminal types are needed for a direct syntactic exclusion.
Keep the typing evidence, even for a sort or a diagonal. -/
inductive Terminal (D : Signature) (G : Ctx) : Expr → Prop where
  | slot {A : Expr} : G[i]? = some A → Terminal D G (A.shift (i+1) 0)
  | sort : Direct D G a (.Sort u) → Terminal D G (.Sort u)
  | unit : Valid D u → Terminal D G (.Unit u)
  | number : Terminal D G .Nat
  | diag : HasType D G A (.Sort u) → HasType D G x A → Terminal D G (.Id A x x)
  | strict : HasType D G A (.Sort u) → HasType D G x A → Terminal D G (.SEq A x x)

def TerminalClash (D : Signature) := ∃ G T, forced D G T ∧ Terminal D G T

/- Follow the typed witness down to a terminal. This descent never needs
an observation of an intermediate type, even at a conversion or J. -/
set_option maxHeartbeats 1000000 in
theorem forced_terminal (ng : ∀ i, D.arity i = none) {x} (h : HasType D G x T) :
    forced D G T → TerminalClash D := by
  have c := forced_closed D
  have stop : ∀ {g t}, Terminal D g t → forced D g t → TerminalClash D :=
    fun {_ _} a r => ⟨_,_,r,a⟩
  apply HasType.rec
    (motive_1 := fun g _ t _ => forced D g t → TerminalClash D)
    (motive_2 := fun g a t _ => Direct D g a t → forced D g t → TerminalClash D)
    (motive_3 := fun _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := h)
  all_goals intros
  all_goals try exact True.intro
  all_goals repeat intro
  all_goals try exact stop (.sort (by assumption)) (by assumption)
  all_goals try exact stop .number (by assumption)
  · rename_i d ih r; exact ih d r
  · rename_i d v ih _ r; exact ih d ((c.conv v).mpr r)
  · rename_i l _ r; exact stop (.slot l) r
  · rename_i i _ _
    have a := i.1
    rw [ng] at a
    contradiction
  · rename_i ih _ r; exact ih (c.pi.mp r)
  · rename_i ih _ r; exact ih (c.pi.mpr r)
  · rename_i f a ih _ _ r; exact ih (c.pi.mpr (c.app f a r))
  · rename_i v a b _ _ _ ih _ r
    exact ih (c.pair a b v.right ((c.conv v).mp r))
  · rename_i p ih _ r; exact ih (c.fst p r)
  · rename_i p ih _ r; exact ih (c.snd p r)
  · rename_i u _ r; exact stop (.unit u) r
  · rename_i t m ih _ _ r; exact ih (c.empty t m r)
  · rename_i a x _ _ _ r; exact stop (.diag a x) r
  · rename_i p j m _ _ _ ih _ r; exact ih ((c.path p j m).pull r)
  · rename_i a x _ _ _ r; exact stop (.strict a x) r
  · rename_i t m ih _ _ r; exact ih (c.sempty t m r)
  · rename_i a x _ ih _ r; exact ih (c.pack a x r)
  · rename_i p m b _ _ ih _ r; exact ih (c.squashCase p m b r)
  · rename_i p ih _ r; exact ih (c.unpack p r)
  · rename_i m _ s n _ ih _ _ _ r; exact ih ((c.nat m s n).pull r)

theorem clash_of_hit (ng : ∀ i, D.arity i = none) (h : Hit D) : TerminalClash D := by
  obtain ⟨_,a⟩ := hit_iff.mp h
  exact forced_terminal ng (specialize_k a) (forced_closed D).loop

theorem exclude_both_of_no_clash (ng : ∀ i, D.arity i = none) (n : ¬ TerminalClash D) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) := by
  have noHit : ¬ Hit D := fun h => n (clash_of_hit ng h)
  exact ⟨fun _ => exclude_k_no_hit noHit, fun _ => exclude_uip_no_hit noHit⟩

end K1.Gpd.Interp.Test.Spine
