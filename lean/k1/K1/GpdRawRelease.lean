import K1.GpdRawOpen

namespace K1.GpdRaw

open Gpd.Interp.Test Gpd.Interp.Test.Spine RawOpen
open Raw (inst inst_step inst_var)

/-- Contract just the J forced by the loop slot, leaving all other
occurrences of that slot untouched. This is not a K1 reduction. -/
inductive Release : Expr → Expr → Prop where
  | slot : Release (.J m b (.Var 0)) b
  | app : Release f g → Release (.App f a) (.App g a)
  | fst : Release f g → Release (.Fst f) (.Fst g)
  | snd : Release f g → Release (.Snd f) (.Snd g)
  | path : Release f g → Release (.J m b f) (.J m b g)
  | packed : Release f g → Release (.ElimSquash m b f) (.ElimSquash m b g)
  | inner : Release f g → Release (.UnsquashEmpty f) (.UnsquashEmpty g)
  | target : Release f g → Release (.ElimNat m b s f) (.ElimNat m b s g)

section
variable {f g : Expr}

theorem Release.frozen (r : Release f g) : Frozen (erase oneLoop) f := by
  induction r with
  | slot => exact .slot rfl
  | app _ ih => exact .app ih
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | path _ ih => exact .path ih
  | packed _ ih => exact .packed ih
  | inner _ ih => exact .inner ih
  | target _ ih => exact .target ih

theorem Frozen.release (w : Frozen (erase oneLoop) f) : ∃ g, Release f g := by
  induction w with
  | @slot i _ _ _ _ e =>
    match i with
    | 0 => exact ⟨_,.slot⟩
    | 1 | 2 | _+3 => contradiction
  | app _ ih => exact ih.elim fun _ r => ⟨_,.app r⟩
  | fst _ ih => exact ih.elim fun _ r => ⟨_,.fst r⟩
  | snd _ ih => exact ih.elim fun _ r => ⟨_,.snd r⟩
  | path _ ih => exact ih.elim fun _ r => ⟨_,.path r⟩
  | packed _ ih => exact ih.elim fun _ r => ⟨_,.packed r⟩
  | inner _ ih => exact ih.elim fun _ r => ⟨_,.inner r⟩
  | target _ ih => exact ih.elim fun _ r => ⟨_,.target r⟩

theorem Release.erase_step (r : Release f g) :
    Step bare (inst (erase oneLoop) f) (inst (erase oneLoop) g) := by
  induction r with
  | slot => exact .j
  | app _ ih => exact .appFn ih
  | fst _ ih => exact .fstArg ih
  | snd _ ih => exact .sndArg ih
  | path _ ih => exact .path ih
  | packed _ ih => exact .packed ih
  | inner _ ih => exact .inner ih
  | target _ ih => exact .target ih

/-- The open interpretation of the fixed goal is preserved at every
ordinary step, including a step witnessing LoopBreak.loss. -/
theorem loop_step {n} (t : At n kGoal kGoal f f) (s : Step bare f g) :
    At n kGoal kGoal g g := by
  obtain ⟨_,d,e,z⟩ := t
  exact ⟨_,d,e,((stable d).right s).mp (((stable d).step s).mp z)⟩

end

/-- Reachable by ordinary steps and earlier releases. At an earlier
release the result must still reduce to a frozen J. -/
inductive Reach : Expr → Expr → Prop where
  | start : Reach f f
  | step : Reach f g → Step bare g h → Reach f h
  | release : Reach f g → Release g h →
      (∃ z, Whnf bare h z ∧ Frozen (erase oneLoop) z) → Reach f h

/-- Exactly one final release, followed solely by ordinary computation.
The argument of the exposed constructor is itself an open path result. -/
def LastRelease (f : Expr) : Prop :=
  ∃ g h C a z, Reach f g ∧ Release g h ∧ Whnf bare h (.Refl C a) ∧
    Whnf bare a z ∧ Result (erase oneLoop) z

private def Exposed (f : Expr) :=
  ∃ C a z, Whnf bare f (.Refl C a) ∧ Whnf bare a z ∧ Result (erase oneLoop) z

private def Blocked (f : Expr) :=
  ∃ z, Whnf bare f z ∧ Frozen (erase oneLoop) z

private theorem divide {t v : Expr} (w : Whnf bare t v)
    (out : ∃ C a, v = .Refl C a ∧ Raw.path a) :
    ∀ f, inst (erase oneLoop) f = t →
      Exposed f ∨ (Blocked f ∧ ∀ a, Reach a f → LastRelease a) := by
  induction w with
  | done =>
    intro f eq
    obtain ⟨C,a,rfl,p⟩ := out
    cases f <;> try contradiction
    · rw [inst_var] at eq
      rename_i i
      match i with
      | 0 =>
        change Expr.Refl (.Unit .zero) (.Triv .zero) = .Refl C a at eq
        cases eq
        obtain ⟨_,_,t⟩ := p
        cases t with | more s => cases s
      | 1 | 2 | _+3 => contradiction
    · injection eq with e d
      rw [← d] at p
      obtain ⟨_,t,r⟩ := loop_collapse.reflect_path p
      exact .inl ⟨_,_,_,.done (by intro _ s; cases s),t,r⟩
  | more s _ ih =>
    intro f eq
    rcases loop_collapse.progress s eq with ⟨g,k⟩|b
    · have p := inst_step (fun _ => rfl) (erase oneLoop) k
      rw [eq] at p
      rcases ih out g (step_unique p s) with ⟨_,_,_,t,r⟩|⟨⟨_,t,r⟩,l⟩
      · exact .inl ⟨_,_,_,.more k t,r⟩
      · exact .inr ⟨⟨_,.more k t,r⟩,fun a u => l a (.step u k)⟩
    · obtain ⟨g,k⟩ := b.release
      have p := k.erase_step
      rw [eq] at p
      refine .inr ⟨⟨_,.done b.stuck,b⟩,?_⟩
      intro a u
      rcases ih out g (step_unique p s) with ⟨_,_,_,t,r⟩|⟨z,l⟩
      · exact ⟨_,_,_,_,_,u,k,t,r⟩
      · exact l a (.release u k z)

theorem testedLastRelease {f T} (h : HasType bare loops.raw f T) (d : LoopTest T) :
    LastRelease f := by
  obtain ⟨_,_,w,p⟩ := testedDoublePath h d
  rcases divide w ⟨_,_,rfl,p⟩ f rfl with ⟨_,_,_,t,_⟩|⟨_,l⟩
  · exact (testedChain (.finish ⟨_,_,t⟩) h d).elim
  · exact l f .start

theorem loop_last_release {f} (h : HasType bare loops.raw f kGoal) : LastRelease f :=
  testedLastRelease h loopTest_goal

theorem no_last_release_iff_exclusion {D : Signature} (ng : ∀ i, D.arity i = none) :
    (∀ f, HasType bare loops.raw f kGoal → ¬ LastRelease f) ↔
      (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) := by
  rw [← no_loopBreak_iff_exclusion ng, no_loopBreak_iff]
  exact ⟨fun law _ h => law _ h (loop_last_release h),fun law _ h => (law _ h).elim⟩

/-- The open relation and the closed computation together are too weak
to exclude the last release. This raw example has no typing premise. -/
theorem release_counterexample :
    ∃ f g C a, At 0 kGoal kGoal f f ∧ Release f g ∧ LastRelease f ∧
      Whnf bare (inst (erase oneLoop) f) (.Refl C a) ∧ Raw.path a ∧
      ¬ At 0 kGoal kGoal g g := by
  let g := Expr.Refl .Nat (.Refl .Nat .Zero)
  let f := Expr.J .Nat g (.Var 0)
  have r : Release f g := .slot
  have stop {T x : Expr} : Whnf bare (.Refl T x) (.Refl T x) :=
    .done (by intro _ s; cases s)
  have p : path (.Refl (.Var 2) (.Var 1)) := ⟨_,_,stop⟩
  have d : Decodes 0 kGoal (ident (ident (leaf fun _ _ => True) (.Var 1) (.Var 1))
      (.Var 0) (.Refl (.Var 2) (.Var 1))) :=
    .id (.id (.dark .var) trivial trivial) slotZero (.inl ⟨trivial,p,p⟩)
  have n : Neutral f := (Head.j Head.var).neutral
  refine ⟨f,g,.Nat,.Refl .Nat .Zero,⟨_,d,d,.inr ⟨n,n,fun _ => Iff.rfl,
    fun i w => by cases whnf_unique (.done (Head.j Head.var).stop) w⟩⟩,r,
    ⟨_,_,_,_,_,.start,r,stop,stop,.refl⟩,.more r.erase_step stop,⟨_,_,stop⟩,?_⟩
  rintro ⟨_,e,_,z⟩
  cases unique d e
  rcases z with ⟨h,_⟩|⟨q,_⟩
  · rcases h with ⟨_,q,_⟩|⟨_,q,_⟩
    · exact Head.var.neutral.noPath q
    · exact q.noPath p
  · exact q.noPath ⟨_,_,stop⟩

theorem release_counterexample_untyped :
    ¬ HasType bare loops.raw (.J .Nat (.Refl .Nat (.Refl .Nat .Zero)) (.Var 0)) kGoal :=
  fun h => loop_no_slot_branch h ⟨_,_,.done (by intro _ s; cases s)⟩

/-- After stripping consecutive root releases, a typed candidate still
has a typed subterm with distinct path heads. Its next contraction must
be an ordinary step or a release under a nonempty forcing context. -/
def Remaining (f : Expr) : Prop :=
  ∃ g T, Reach f g ∧ HasType bare loops.raw g T ∧ LoopTest T ∧ LastRelease g ∧
    (∀ m b, g ≠ .J m b (.Var 0))

private theorem rootCases (g : Expr) :
    (∃ m b, g = .J m b (.Var 0)) ∨ (∀ m b, g ≠ .J m b (.Var 0)) := by
  cases g <;> try solve | right; intro _ _ h; cases h
  rename_i m b p
  cases p <;> try solve | right; intro _ _ h; cases h
  rename_i i
  cases i with
  | zero => exact .inl ⟨_,_,rfl⟩
  | succ => right; intro _ _ h; cases h

private theorem stripSlots {f t z} (w : Whnf bare t z)
    (out : ∃ C a, z = .Refl C a ∧ Raw.path a) :
    ∀ g T, Reach f g → HasType bare loops.raw g T → LoopTest T →
      inst (erase oneLoop) g = t → Remaining f := by
  induction w with
  | done h =>
    intro g T _ ht d e
    rcases divide (.done h) out g e with ⟨_,_,_,v,_⟩|⟨⟨_,v,b⟩,_⟩
    · exact (testedChain (.finish ⟨_,_,v⟩) ht d).elim
    · cases v with
      | more s => exact (h _ (e ▸ inst_step (fun _ => rfl) (erase oneLoop) s)).elim
      | done =>
        obtain ⟨_,r⟩ := b.release
        exact (h _ (e ▸ r.erase_step)).elim
  | more s w ih =>
    intro g T reach ht d e
    rcases divide (.more s w) out g e with ⟨_,_,_,v,_⟩|⟨_,last⟩
    · exact (testedChain (.finish ⟨_,_,v⟩) ht d).elim
    rcases rootCases g with root|other
    · obtain ⟨m,b,rfl⟩ := root
      obtain ⟨U,bt,u⟩ := slotBranch ht d
      have k := (show Release (.J m b (.Var 0)) b from .slot).erase_step
      rw [e] at k
      have eq := step_unique k s
      rcases divide w out b eq with ⟨_,_,_,v,_⟩|⟨blocked,_⟩
      · exact (testedChain (.finish ⟨_,_,v⟩) bt u).elim
      exact ih out b U (.release reach .slot blocked) bt u eq
    · exact ⟨g,T,reach,ht,d,last _ .start,other⟩

theorem loop_remaining {f} (h : HasType bare loops.raw f kGoal) : Remaining f := by
  obtain ⟨_,_,w,p⟩ := double_path h
  exact stripSlots w ⟨_,_,rfl,p⟩ f kGoal .start h loopTest_goal rfl

private theorem noShiftRelease {f g} (r : Release f g) :
    ∀ a : Expr, f ≠ a.shift 1 0 := by
  induction r <;> intro a e <;> cases a <;> try contradiction
  all_goals injection e
  all_goals try solve | apply_assumption; assumption
  rename_i p _ _ _
  cases p <;> try contradiction
  rename_i i e
  change Expr.Var 0 = .Var (i+1) at e
  cases e

/-- Each forcing position carries the actual type required by its parent.
The slot includes the typed branch at its own (possibly different) type. -/
inductive TypedSpine : Expr → Expr → Prop where
  | slot : HasType bare loops.raw (.J m b (.Var 0)) T →
      HasType bare loops.raw b S → TypedSpine (.J m b (.Var 0)) T
  | app : HasType bare loops.raw (.App f a) T → HasType bare loops.raw a A →
      TypedSpine f (.Pi A B) → TypedSpine (.App f a) T
  | fst : HasType bare loops.raw (.Fst f) T → TypedSpine f (.Sigma A B) → TypedSpine (.Fst f) T
  | snd : HasType bare loops.raw (.Snd f) T → TypedSpine f (.Sigma A B) → TypedSpine (.Snd f) T
  | path : HasType bare loops.raw (.J m b p) T → TypedSpine p (.Id A x y) →
      TypedSpine (.J m b p) T
  | target : HasType bare loops.raw (.ElimNat m b s p) T → TypedSpine p .Nat →
      TypedSpine (.ElimNat m b s p) T

theorem Release.spine {f g} (r : Release f g) (k : Head f) :
    ∀ {T}, HasType bare loops.raw f T → TypedSpine f T := by
  induction r with
  | slot =>
    intro T h
    obtain ⟨_,t,_⟩ := h.invert
    cases t with | j _ _ _ bt => exact .slot h bt
  | app r ih =>
    intro T h
    obtain ⟨_,t,_⟩ := h.invert
    cases k with | app k =>
      cases t with
      | freshApp => exact (noShiftRelease r _ rfl).elim
      | app ft at' => exact .app h at' (ih k ft)
  | fst _ ih =>
    intro T h
    obtain ⟨_,t,_⟩ := h.invert
    cases k with | fst k => cases t with | fst ft => exact .fst h (ih k ft)
  | snd _ ih =>
    intro T h
    obtain ⟨_,t,_⟩ := h.invert
    cases k with | snd k => cases t with | snd ft => exact .snd h (ih k ft)
  | path _ ih =>
    intro T h
    obtain ⟨_,t,_⟩ := h.invert
    cases k with | j k => cases t with | j pt _ _ _ => exact .path h (ih k pt)
  | target _ ih =>
    intro T h
    obtain ⟨_,t,_⟩ := h.invert
    cases k with | nat k => cases t with | elimNat _ _ _ pt => exact .target h (ih k pt)
  | packed | inner => cases k

/-- The four possible outer frames after descent. In the path case
the very typing used for the input must separate its endpoints. -/
inductive Outer : Expr → Prop where
  | app : Outer (.App f a)
  | fst : Outer (.Fst p)
  | snd : Outer (.Snd p)
  | path : HasType bare loops.raw p (.Id A x y) → (¬ LoopRelated A x y) →
      Outer (.J m b p)

/-- A smaller tested term need not have the same type or lie on the same trace. -/
def MinimalTest (f : Expr) :=
  ∀ g U, sizeOf g < sizeOf f → HasType bare loops.raw g U → LoopTest U → False

def Obstruction (f T : Expr) :=
  HasType bare loops.raw f T ∧ LoopTest T ∧ LastRelease f ∧ MinimalTest f ∧
    ((∃ g, Step bare f g) ∨ (TypedSpine f T ∧ Outer f))

/-- Branch descent is structural, not a claim that a release preserves
typing. A newly selected branch gets its own erased trace. -/
theorem testedDescent (exclude : ∀ f T, ¬ Obstruction f T) {f T}
    (h : HasType bare loops.raw f T) (d : LoopTest T) : False := by
  suffices ∀ n g U, sizeOf g < n → HasType bare loops.raw g U → LoopTest U → False from
    this _ f T (Nat.lt_succ_self _) h d
  intro n
  induction n with
  | zero => intro g U lt; omega
  | succ n ih =>
    intro g U lt ht test
    have small : MinimalTest g :=
      fun x A l => ih x A (Nat.lt_of_lt_of_le l (Nat.le_of_lt_succ lt))
    have last := testedLastRelease ht test
    obtain ⟨_,_,w,p⟩ := testedDoublePath ht test
    rcases divide w ⟨_,_,rfl,p⟩ g rfl with ⟨_,_,_,v,_⟩|⟨⟨_,v,fr⟩,_⟩
    · exact testedChain (.finish ⟨_,_,v⟩) ht test
    cases v with
    | more s => exact exclude g U ⟨ht,test,last,small,.inl ⟨_,s⟩⟩
    | done =>
      obtain ⟨_,r⟩ := fr.release
      have k := testedHead ht test fr
      have stop : Outer g → False :=
        fun o => exclude g U ⟨ht,test,last,small,.inr ⟨r.spine k ht,o⟩⟩
      cases r with
      | slot =>
        obtain ⟨_,bt,t⟩ := slotBranch ht test
        exact small _ _ (by simp only [Expr.J.sizeOf_spec]; omega) bt t
      | app => exact stop .app
      | fst => exact stop .fst
      | snd => exact stop .snd
      | packed | inner => cases k
      | target a =>
        obtain ⟨bt,t⟩ := natBranch ht test a.frozen
        exact small _ _ (by simp only [Expr.ElimNat.sizeOf_spec]; omega) bt t
      | path a =>
        obtain ⟨_,t,c⟩ := ht.invert
        cases t with
        | j pt j mt bt =>
          apply stop
          apply Outer.path pt
          intro rel
          exact small _ _ (by simp only [Expr.J.sizeOf_spec]; omega) bt
            (pathBranch pt j mt c test a.frozen rel)

theorem exclude_of_no_obstruction {D : Signature} (ng : ∀ i, D.arity i = none)
    (exclude : ∀ f T, ¬ Obstruction f T) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) :=
  (no_last_release_iff_exclusion ng).mp fun _ h _ => testedDescent exclude h loopTest_goal

/-- Minimality transfers to the principal input of a frame. For dependent
second projections the replacement must still pass the fiber test. -/
def LeastInput (p A : Expr) (accept : Expr → Prop) :=
  ∀ q, sizeOf q < sizeOf p → HasType bare loops.raw q A → accept q → False

inductive Critical : Expr → Prop where
  | app : HasType bare loops.raw f (.Pi A B) → HasType bare loops.raw a A →
      LoopTest (B.subst [a]) → LeastInput f (.Pi A B) (fun _ => True) →
      Critical (.App f a)
  | fresh : loops.raw = A :: G → HasType bare G f (.Pi A B) → LoopTest B →
      Critical (fresh f)
  | fst : HasType bare loops.raw p (.Sigma A B) → LoopTest A →
      LeastInput p (.Sigma A B) (fun _ => True) →
      (∀ P a b, p ≠ .Pair P a b) → Critical (.Fst p)
  | snd : HasType bare loops.raw p (.Sigma A B) → LoopTest (B.subst [.Fst p]) →
      LeastInput p (.Sigma A B) (fun q => LoopTest (B.subst [.Fst q])) →
      (∀ P a b, p ≠ .Pair P a b) → Critical (.Snd p)
  | path : HasType bare loops.raw p (.Id A x y) → LoopStuck A x y p →
      (¬ LoopTest (.Id A x y)) → Critical (.J m b p)
  | target : LoopSuccessor p → Critical (.ElimNat m b s p)

private theorem criticalApp {f a T} (h : HasType bare loops.raw (.App f a) T)
    (d : LoopTest T) (small : MinimalTest (.App f a)) : Critical (.App f a) := by
  obtain ⟨_,t,c⟩ := h.invert
  cases t with
  | freshApp ft => exact .fresh rfl ft (directTest c d)
  | app ft at' =>
    have test := directTest c d
    exact .app ft at' test fun q lt qt _ =>
      small (.App q a) _ (by simp only [Expr.App.sizeOf_spec]; omega)
        (.direct (.app qt at')) test

private theorem criticalFst {p T} (h : HasType bare loops.raw (.Fst p) T)
    (d : LoopTest T) (small : MinimalTest (.Fst p)) : Critical (.Fst p) := by
  obtain ⟨_,t,c⟩ := h.invert
  cases t with
  | fst pt =>
    have test := directTest c d
    refine .fst pt test (fun q lt qt _ => small (.Fst q) _
      (by simp only [Expr.Fst.sizeOf_spec]; omega) (.direct (.fst qt)) test) ?_
    rintro P a b rfl
    obtain ⟨_,ht,u⟩ := (pairTests pt).1 test
    exact small a _ (by simp only [Expr.Fst.sizeOf_spec,Expr.Pair.sizeOf_spec]; omega) ht u

private theorem criticalSnd {p T} (h : HasType bare loops.raw (.Snd p) T)
    (d : LoopTest T) (small : MinimalTest (.Snd p)) : Critical (.Snd p) := by
  obtain ⟨_,t,c⟩ := h.invert
  cases t with
  | snd pt =>
    have test := directTest c d
    refine .snd pt test (fun q lt qt v => small (.Snd q) _
      (by simp only [Expr.Snd.sizeOf_spec]; omega) (.direct (.snd qt)) v) ?_
    rintro P a b rfl
    obtain ⟨_,ht,u⟩ := (pairTests pt).2 test
    exact small b _ (by simp only [Expr.Snd.sizeOf_spec,Expr.Pair.sizeOf_spec]; omega) ht u

private theorem criticalJ {m b p T} (h : HasType bare loops.raw (.J m b p) T)
    (d : LoopTest T) (small : MinimalTest (.J m b p)) : Critical (.J m b p) := by
  obtain ⟨_,t,c⟩ := h.invert
  cases t with
  | j pt j mt bt =>
    exact .path pt (jCases pt j mt c d (small b _
      (by simp only [Expr.J.sizeOf_spec]; omega) bt))
      (small p _ (by simp only [Expr.J.sizeOf_spec]; omega) pt)

private theorem criticalNat {m b s p T} (h : HasType bare loops.raw (.ElimNat m b s p) T)
    (d : LoopTest T) (small : MinimalTest (.ElimNat m b s p)) :
    Critical (.ElimNat m b s p) := by
  rcases testedNat h d with u|⟨bt,t⟩
  · exact .target u
  · exact (small b _ (by simp only [Expr.ElimNat.sizeOf_spec]; omega) bt t).elim

/-- Ordinary steps and frozen frames satisfy the same restrictions.
In particular no pair projection, squash or unpack redex survives. -/
theorem Obstruction.critical {f T} (o : Obstruction f T) : Critical f := by
  obtain ⟨h,d,_,small,⟨_,s⟩|⟨_,frame⟩⟩ := o
  · cases s with
    | delta _ e => contradiction
    | beta | appFn => exact criticalApp h d small
    | fst | fstArg => exact criticalFst h d small
    | snd | sndArg => exact criticalSnd h d small
    | j | path => exact criticalJ h d small
    | zero | litZero | succ | litSucc | target => exact criticalNat h d small
    | squash | packed =>
      obtain ⟨_,t,c⟩ := h.invert
      cases t with | elimSquash => exact (noTestSquash (directTest c d)).elim
    | unpack | inner =>
      obtain ⟨_,t,c⟩ := h.invert
      cases t with | unsquashEmpty => exact (noTestEmpty (directTest c d)).elim
  · cases frame with
    | app => exact criticalApp h d small
    | fst => exact criticalFst h d small
    | snd => exact criticalSnd h d small
    | path => exact criticalJ h d small

theorem Release.smaller {f g} (r : Release f g) : sizeOf g < sizeOf f := by
  induction r <;> simp only [Expr.J.sizeOf_spec, Expr.App.sizeOf_spec, Expr.Fst.sizeOf_spec,
    Expr.Snd.sizeOf_spec, Expr.ElimSquash.sizeOf_spec, Expr.UnsquashEmpty.sizeOf_spec,
    Expr.ElimNat.sizeOf_spec] <;> omega

/-- Follow the actual release through every application and first projection.
At a dependent frame, retyping the input would force a mismatch between
the new direct result type and the type demanded by the parent. -/
inductive ReleaseBoundary : Expr → Expr → Expr → Prop where
  | slot : HasType bare loops.raw (.J m b (.Var 0)) T →
      HasType bare loops.raw b S → (¬ HasType bare loops.raw b T) →
      ReleaseBoundary (.J m b (.Var 0)) b T
  | app : HasType bare loops.raw a A → TypeMatch bare loops.raw (B.subst [a]) T →
      ReleaseBoundary f g (.Pi A B) →
      ReleaseBoundary (.App f a) (.App g a) T
  | fst : TypeMatch bare loops.raw A T → ReleaseBoundary f g (.Sigma A B) → ReleaseBoundary (.Fst f) (.Fst g) T
  | snd : TypeMatch bare loops.raw (B.subst [.Fst p]) T →
      TypedSpine p (.Sigma A B) → Release p q →
      (HasType bare loops.raw q (.Sigma A B) →
        ¬ TypeMatch bare loops.raw (B.subst [.Fst q]) T) →
      ReleaseBoundary (.Snd p) (.Snd q) T
  | path : TypeMatch bare loops.raw (.App (.App m y) p) T →
      TypedSpine p (.Id A x y) → Release p q →
      (HasType bare loops.raw q (.Id A x y) →
        ¬ TypeMatch bare loops.raw (.App (.App m y) q) T) →
      ReleaseBoundary (.J m b p) (.J m b q) T
  | target : TypeMatch bare loops.raw (.App m p) T →
      TypedSpine p .Nat → Release p q →
      (HasType bare loops.raw q .Nat → ¬ TypeMatch bare loops.raw (.App m q) T) →
      ReleaseBoundary (.ElimNat m b s p) (.ElimNat m b s q) T

private theorem retype {f S T} (t : Direct bare loops.raw f S)
    (c : TypeMatch bare loops.raw S T) : HasType bare loops.raw f T := by
  rcases c with rfl|⟨_,v⟩
  · exact .direct t
  · exact .change t v

private theorem releaseBoundary {f g} (r : Release f g) (k : Head f) :
    ∀ {T}, HasType bare loops.raw f T → (¬ HasType bare loops.raw g T) →
      ReleaseBoundary f g T := by
  induction r with
  | slot =>
    intro T h no
    obtain ⟨_,t,_⟩ := h.invert
    cases t with | j _ _ _ bt => exact .slot h bt no
  | app r ih =>
    intro T h no
    obtain ⟨_,t,c⟩ := h.invert
    cases k with | app k =>
      cases t with
      | freshApp => exact (noShiftRelease r _ rfl).elim
      | app ft a => exact .app a c (ih k ft fun u => no (retype (.app u a) c))
  | fst _ ih =>
    intro T h no
    obtain ⟨_,t,c⟩ := h.invert
    cases k with | fst k =>
      cases t with | fst pt => exact .fst c (ih k pt fun u => no (retype (.fst u) c))
  | snd r _ =>
    intro T h no
    obtain ⟨_,t,orig⟩ := h.invert
    cases k with | snd k =>
      cases t with | snd pt =>
        exact .snd orig (r.spine k pt) r fun u c => no (retype (.snd u) c)
  | path r _ =>
    intro T h no
    obtain ⟨_,t,orig⟩ := h.invert
    cases k with | j k =>
      cases t with | j pt j mt bt =>
        exact .path orig (r.spine k pt) r fun u c => no (retype (.j u j mt bt) c)
  | target r _ =>
    intro T h no
    obtain ⟨_,t,orig⟩ := h.invert
    cases k with | nat k =>
      cases t with | elimNat mt bt st pt =>
        exact .target orig (r.spine k pt) r fun u c => no (retype (.elimNat mt bt st u) c)
  | packed | inner => cases k

theorem Obstruction.boundary {f T g} (o : Obstruction f T) (r : Release f g) :
    ReleaseBoundary f g T := by
  obtain ⟨h,d,_,small,_⟩ := o
  exact releaseBoundary r (testedHead h d r.frozen) h fun u => small g T r.smaller u d

theorem exclude_of_no_critical {D : Signature} (ng : ∀ i, D.arity i = none)
    (exclude : ∀ f T, Obstruction f T → Critical f →
      (∀ g, Release f g → ReleaseBoundary f g T) → False) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) :=
  exclude_of_no_obstruction ng fun f T o => exclude f T o o.critical fun _ => o.boundary

end K1.GpdRaw
