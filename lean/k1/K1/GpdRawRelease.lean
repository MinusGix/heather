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

theorem loop_last_release {f} (h : HasType bare loops.raw f kGoal) : LastRelease f := by
  obtain ⟨_,_,w,p⟩ := double_path h
  rcases divide w ⟨_,_,rfl,p⟩ f rfl with ⟨_,_,_,t,_⟩|⟨_,l⟩
  · exact (loop_no_refl h t).elim
  · exact l f .start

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

end K1.GpdRaw
