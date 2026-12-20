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

/-- Maximum nesting of Nat eliminators. Repeating a step branch in
an application tree does not increase its depth. -/
def natDepth : Expr → Nat
  | .ElimNat m b s p => max (max (natDepth m) (natDepth b)) (max (natDepth s) (natDepth p)) + 1
  | .Lam a b | .App a b | .Pi a b | .Sigma a b | .ElimEmpty a b | .ElimSEmpty a b
  | .Refl a b | .SRefl a b | .MkSquash a b => max (natDepth a) (natDepth b)
  | .Pair a b c | .Id a b c | .J a b c | .SEq a b c | .ElimSquash a b c =>
      max (max (natDepth a) (natDepth b)) (natDepth c)
  | .Fst a | .Snd a | .Squash a | .UnsquashEmpty a | .Succ a => natDepth a
  | _ => 0

def Smaller (g f : Expr) :=
  natDepth g < natDepth f ∨ (natDepth g ≤ natDepth f ∧ sizeOf g < sizeOf f)

private theorem shiftDepth (b : Expr) (d : Nat) : natDepth (b.shift 1 d) = natDepth b := by
  unfold Expr.shift
  induction b generalizing d <;> simp [Expr.mapVars, natDepth, *]
  split <;> rfl

private theorem iterateDepth (s b : Expr) (n : Nat) :
    natDepth (iterateNat s b n) ≤ max (natDepth s) (natDepth b) := by
  have zero (k) : natDepth (prefixNat k .Zero) = 0 := by
    induction k <;> simp [prefixNat,natDepth, *]
  induction n with
  | zero => exact Nat.le_max_right _ _
  | succ n ih =>
    simp only [iterateNat,natDepth,zero]
    omega

/-- A smaller tested term need not have the same type or lie on the same trace. -/
def MinimalTest (f : Expr) :=
  ∀ g U, Smaller g f → HasType bare loops.raw g U → LoopTest U → False

def Obstruction (f T : Expr) :=
  HasType bare loops.raw f T ∧ LoopTest T ∧ LastRelease f ∧ MinimalTest f ∧
    ((∃ g, Step bare f g) ∨ (TypedSpine f T ∧ Outer f))

/-- Branch descent is structural, not a claim that a release preserves
typing. A newly selected branch gets its own erased trace. -/
theorem testedDescent (exclude : ∀ f T, ¬ Obstruction f T) {f T}
    (h : HasType bare loops.raw f T) (d : LoopTest T) : False := by
  suffices ∀ n g U, natDepth g < n → HasType bare loops.raw g U → LoopTest U → False from
    this _ f T (Nat.lt_succ_self _) h d
  intro n
  induction n with
  | zero => intro g U lt; omega
  | succ n outer =>
    suffices ∀ k g U, sizeOf g < k → natDepth g ≤ n →
        HasType bare loops.raw g U → LoopTest U → False from
      fun g U lt => this _ g U (Nat.lt_succ_self _) (Nat.le_of_lt_succ lt)
    intro k
    induction k with
    | zero => intro g U lt; omega
    | succ k ih =>
      intro g U lt depth ht test
      have small : MinimalTest g := by
        rintro x A (lower|⟨le,l⟩)
        · exact outer x A (by omega)
        · exact ih x A (by omega) (by omega)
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
          exact small _ _ (by right; simp only [natDepth,Expr.J.sizeOf_spec]; constructor <;> omega) bt t
        | app => exact stop .app
        | fst => exact stop .fst
        | snd => exact stop .snd
        | packed | inner => cases k
        | target a =>
          obtain ⟨bt,t⟩ := natBranch ht test a.frozen
          exact small _ _ (by right; simp only [natDepth,Expr.ElimNat.sizeOf_spec]; constructor <;> omega) bt t
        | path a =>
          obtain ⟨_,t,c⟩ := ht.invert
          cases t with
          | j pt j mt bt =>
            apply stop
            apply Outer.path pt
            intro rel
            exact small _ _ (by right; simp only [natDepth,Expr.J.sizeOf_spec]; constructor <;> omega) bt
              (pathBranch pt j mt c test a.frozen rel)

theorem exclude_of_no_obstruction {D : Signature} (ng : ∀ i, D.arity i = none)
    (exclude : ∀ f T, ¬ Obstruction f T) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) :=
  (no_last_release_iff_exclusion ng).mp fun _ h _ => testedDescent exclude h loopTest_goal

/-- Minimality transfers to the principal input of a frame. For dependent
second projections the replacement must still pass the fiber test. -/
def LeastInput (p A : Expr) (accept : Expr → Prop) :=
  ∀ q, natDepth q ≤ natDepth p → sizeOf q < sizeOf p → HasType bare loops.raw q A → accept q → False

abbrev LeastTyped (p A : Expr) := LeastInput p A (fun _ => True)

private theorem shiftSize (b : Expr) (d : Nat) : sizeOf b ≤ sizeOf (b.shift 1 d) := by
  unfold Expr.shift
  induction b generalizing d <;> simp [Expr.mapVars]
  case Var => split <;> simp
  all_goals repeat' first | apply Nat.add_le_add | exact Nat.le_refl _ | apply_assumption

/-- Descend through one or more based eliminations. A slot release and
a path computing to reflexivity may alternate in either order. -/
inductive JBranches : Expr → Expr → Prop where
  | slot : JBranches (.J m b (.Var 0)) b
  | refl : path p → JBranches (.J m b p) b
  | trans : JBranches p q → JBranches q r → JBranches p r

private theorem JBranches.descend {p q} (j : JBranches p q) :
    ∀ {T}, HasType bare loops.raw p T → DomainTest T →
      natDepth q ≤ natDepth p ∧ sizeOf q < sizeOf p ∧
      ∃ S, HasType bare loops.raw q S ∧ DomainTest S := by
  induction j with
  | slot =>
    intro T h d
    exact ⟨by simp only [natDepth]; omega, by simp only [Expr.J.sizeOf_spec]; omega, slotDomain h d⟩
  | refl w =>
    intro T h d
    exact ⟨by simp only [natDepth]; omega, by simp only [Expr.J.sizeOf_spec]; omega, pathDomain h d w⟩
  | trans _ _ ih ih' =>
    intro T h d
    obtain ⟨a,b,_,u,t⟩ := ih h d
    obtain ⟨c,e,r⟩ := ih' u t
    exact ⟨Nat.le_trans c a,Nat.lt_trans e b,r⟩

def BlockedDomains (p : Expr) :=
  ∀ q, JBranches p q → ∃ S, Direct bare loops.raw q S ∧ DomainTest S ∧
    ∀ A B, ¬ TypeMatch bare loops.raw S (.Sigma A B)

private theorem blockedDomains {p A B} (h : HasType bare loops.raw p (.Sigma A B))
    (t : LoopTest A) (small : MinimalTest (.Fst p)) : BlockedDomains p := by
  intro q j
  obtain ⟨a,b,_,u,d⟩ := j.descend h (sigmaDomain h t)
  obtain ⟨_,v,e⟩ := directDomain u d
  refine ⟨_,v,e,?_⟩
  intro A B c
  have qt : HasType bare loops.raw q (.Sigma A B) := by
    rcases c with rfl|⟨_,conv⟩
    · exact .direct v
    · exact .change v conv
  exact small (.Fst q) A (.inr ⟨a,by simp only [Expr.Fst.sizeOf_spec]; omega⟩)
    (.direct (.fst qt)) (e.sigma c)

private theorem freshSmaller (A b : Expr) : Smaller b (fresh (.Lam A b)) := by
  have le := shiftSize b 1
  right
  constructor
  · change natDepth b ≤ max (max _ (natDepth (b.shift 1 1))) _
    rw [shiftDepth]
    omega
  · simp only [Nat.zero_add, fresh, Expr.App.sizeOf_spec, Expr.shift, Expr.mapVars, Expr.Lam.sizeOf_spec]
    unfold Expr.shift at le
    omega

inductive Critical : Expr → Prop where
  | app : HasType bare loops.raw f (.Pi A B) → HasType bare loops.raw a A →
      LoopTest (B.subst [a]) → LeastInput f (.Pi A B) (fun _ => True) →
      (LoopNeutral a → LoopNonVar a → LeastTyped a A) →
      (∀ C i, f ≠ .Lam C (.Var i)) → Critical (.App f a)
  | fresh : loops.raw = A :: G → HasType bare G f (.Pi A B) → LoopTest B →
      (∀ b, f ≠ .Lam A b) → (∀ C i, f ≠ .Lam C (.Var i)) → Critical (fresh f)
  | fst : HasType bare loops.raw p (.Sigma A B) → LoopTest A →
      LeastInput p (.Sigma A B) (fun _ => True) →
      (∀ P a b, p ≠ .Pair P a b) → BlockedDomains p → Critical (.Fst p)
  | snd : HasType bare loops.raw p (.Sigma A B) → LoopTest (B.subst [.Fst p]) →
      LeastInput p (.Sigma A B) (fun q => LoopTest (B.subst [.Fst q])) →
      (LoopNeutral p → LeastTyped p (.Sigma A B)) →
      (∀ P a b, p ≠ .Pair P a b) → Critical (.Snd p)
  | path : HasType bare loops.raw p (.Id A x y) → LoopStuck A x y p →
      (¬ LoopTest (.Id A x y)) → (LoopNonVar p → LeastTyped p (.Id A x y)) → Critical (.J m b p)

private theorem criticalApp {f a T} (h : HasType bare loops.raw (.App f a) T)
    (d : LoopTest T) (small : MinimalTest (.App f a)) : Critical (.App f a) := by
  obtain ⟨_,t,c⟩ := h.invert
  cases t with
  | freshApp ft =>
    refine .fresh rfl ft (directTest c d) ?_ ?_
    · rintro b rfl
      obtain ⟨_,bt,test⟩ := freshLamTest rfl ft (directTest c d)
      exact small b _ (freshSmaller _ _) bt test
    · rintro C i rfl
      obtain ⟨_,u,test,no⟩ := freshBodyTest rfl ft (directTest c d)
      cases i with
      | zero => exact no rfl
      | succ i =>
        cases u with
        | var h => exact small _ _ (freshSmaller _ _) (.direct (.var h)) test
  | app ft at' =>
    have test := directTest c d
    refine .app ft at' test (fun q depth lt qt _ =>
      small (.App q a) _ (by right; simp only [natDepth,Expr.App.sizeOf_spec]; constructor <;> omega)
        (.direct (.app qt at')) test) ?_ ?_
    case refine_2 =>
      rintro C i rfl
      obtain ⟨_,u,t,v⟩ := betaBodyTest ft at' test
      cases i with
      | zero =>
        exact small a _ (by right; simp only [natDepth,Expr.App.sizeOf_spec]; constructor <;> omega)
          at' (v rfl)
      | succ i =>
        cases u with
        | var h =>
          exact small (.Var i) _ (by right; simp only [natDepth,Expr.App.sizeOf_spec,
            Expr.Lam.sizeOf_spec,Expr.Var.sizeOf_spec,sizeOf_nat]; constructor <;> omega)
            (.direct (.var h)) (dropVarTest t)
    intro n v q depth lt qt _
    exact small (.App _ q) _ (by right; simp only [natDepth,Expr.App.sizeOf_spec]; constructor <;> omega)
      (.direct (.app ft qt)) (replaceApp ft n v qt test)

private theorem criticalFst {p T} (h : HasType bare loops.raw (.Fst p) T)
    (d : LoopTest T) (small : MinimalTest (.Fst p)) : Critical (.Fst p) := by
  obtain ⟨_,t,c⟩ := h.invert
  cases t with
  | fst pt =>
    have test := directTest c d
    refine .fst pt test (fun q depth lt qt _ => small (.Fst q) _
      (by right; simp only [natDepth,Expr.Fst.sizeOf_spec]; constructor <;> omega) (.direct (.fst qt)) test) ?_ (blockedDomains pt test small)
    rintro P a b rfl
    obtain ⟨_,ht,u⟩ := (pairTests pt).1 test
    exact small a _ (by right; simp only [natDepth,Expr.Fst.sizeOf_spec,Expr.Pair.sizeOf_spec]; constructor <;> omega) ht u

private theorem criticalSnd {p T} (h : HasType bare loops.raw (.Snd p) T)
    (d : LoopTest T) (small : MinimalTest (.Snd p)) : Critical (.Snd p) := by
  obtain ⟨_,t,c⟩ := h.invert
  cases t with
  | snd pt =>
    have test := directTest c d
    refine .snd pt test (fun q depth lt qt v => small (.Snd q) _
      (by right; simp only [natDepth,Expr.Snd.sizeOf_spec]; constructor <;> omega) (.direct (.snd qt)) v) ?_ ?_
    · intro n q depth lt qt _
      exact small (.Snd q) _ (by right; simp only [natDepth,Expr.Snd.sizeOf_spec]; constructor <;> omega)
        (.direct (.snd qt)) (replaceSnd pt n qt test)
    rintro P a b rfl
    obtain ⟨_,ht,u⟩ := (pairTests pt).2 test
    exact small b _ (by right; simp only [natDepth,Expr.Snd.sizeOf_spec,Expr.Pair.sizeOf_spec]; constructor <;> omega) ht u

private theorem criticalJ {m b p T} (h : HasType bare loops.raw (.J m b p) T)
    (d : LoopTest T) (small : MinimalTest (.J m b p)) : Critical (.J m b p) := by
  obtain ⟨_,t,c⟩ := h.invert
  cases t with
  | j pt j mt bt =>
    have stuck := jCases pt j mt c d (small b _
      (by right; simp only [natDepth,Expr.J.sizeOf_spec]; constructor <;> omega) bt)
    refine .path pt stuck (small p _ (by right; simp only [natDepth,Expr.J.sizeOf_spec]; constructor <;> omega) pt) ?_
    intro nv q depth lt qt _
    exact small (.J m b q) _ (by right; simp only [natDepth,Expr.J.sizeOf_spec]; constructor <;> omega)
      (.direct (.j qt j mt bt)) (replacePath qt j mt stuck.1 nv (directTest c d))

theorem noMinimalNat {m b s p T} (h : HasType bare loops.raw (.ElimNat m b s p) T)
    (d : LoopTest T) (small : MinimalTest (.ElimNat m b s p)) :
    False := by
  rcases testedNat h d with u|⟨bt,t⟩
  · obtain ⟨n,ht,t⟩ := unrollSuccessor h d u
    apply small _ _ _ ht t
    left
    have le := iterateDepth s b (n+1)
    rw [natDepth]
    omega
  · exact small b _ (by right; simp only [natDepth,Expr.ElimNat.sizeOf_spec]; constructor <;> omega) bt t

/-- Ordinary steps and frozen frames satisfy the same restrictions.
No Nat elimination, pair projection, squash or unpack redex survives. -/
theorem Obstruction.critical {f T} (o : Obstruction f T) : Critical f := by
  obtain ⟨h,d,_,small,⟨_,s⟩|⟨_,frame⟩⟩ := o
  · cases s with
    | delta _ e => contradiction
    | beta | appFn => exact criticalApp h d small
    | fst | fstArg => exact criticalFst h d small
    | snd | sndArg => exact criticalSnd h d small
    | j | path => exact criticalJ h d small
    | zero | litZero | succ | litSucc | target => exact (noMinimalNat h d small).elim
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

/-- No Sigma conversion of the selected direct type is possible, even
to a Sigma with a different domain and fiber from the original one. -/
theorem Obstruction.fstBranch {p q T} (o : Obstruction (.Fst p) T) (j : JBranches p q) :
    ∃ S, Direct bare loops.raw q S ∧ DomainTest S ∧
      ∀ A B, ¬ TypeMatch bare loops.raw S (.Sigma A B) := by
  cases o.critical with
  | fst _ _ _ _ blocked => exact blocked q j

theorem Obstruction.noFstPair {p P a b T} (o : Obstruction (.Fst p) T)
    (j : JBranches p (.Pair P a b)) : False := by
  obtain ⟨_,v,_,no⟩ := o.fstBranch j
  cases v with
  | pair _ c => exact no _ _ (.inr ⟨_,c⟩)

theorem Release.smaller {f g} (r : Release f g) : sizeOf g < sizeOf f := by
  induction r <;> simp only [Expr.J.sizeOf_spec, Expr.App.sizeOf_spec, Expr.Fst.sizeOf_spec,
    Expr.Snd.sizeOf_spec, Expr.ElimSquash.sizeOf_spec, Expr.UnsquashEmpty.sizeOf_spec,
    Expr.ElimNat.sizeOf_spec] <;> omega

theorem Release.depth {f g} (r : Release f g) : natDepth g ≤ natDepth f := by
  induction r <;> simp only [natDepth] <;> omega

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
  exact releaseBoundary r (testedHead h d r.frozen) h fun u => small g T (.inr ⟨r.depth,r.smaller⟩) u d

/-- The immediate input is already minimal at its own type. Thus its
release fails before any conversion of the enclosing result is needed. -/
structure InputFailure (p q S : Expr) : Prop where
  typed : HasType bare loops.raw p S
  least : LeastTyped p S
  release : Release p q
  failed : ¬ HasType bare loops.raw q S
  boundary : ReleaseBoundary p q S

inductive FrozenFailure : Expr → Expr → Prop where
  | app : InputFailure p q (.Pi A B) → HasType bare loops.raw a A →
      LoopTest (B.subst [a]) → FrozenFailure (.App p a) (.App q a)
  | fst : InputFailure p q (.Sigma A B) → LoopTest A →
      FrozenFailure (.Fst p) (.Fst q)
  | snd : InputFailure p q (.Sigma A B) → LoopTest (B.subst [.Fst p]) →
      FrozenFailure (.Snd p) (.Snd q)
  | path : InputFailure p q (.Id A x y) → (¬ LoopRelated A x y) →
      (¬ LoopTest (.Id A x y)) → FrozenFailure (.J m b p) (.J m b q)

private theorem inputFailure {p q S} (r : Release p q) (k : Head p)
    (pt : HasType bare loops.raw p S) (least : LeastTyped p S) : InputFailure p q S := by
  have no : ¬ HasType bare loops.raw q S := fun qt => least q r.depth r.smaller qt trivial
  exact ⟨pt,least,r,no,releaseBoundary r k pt no⟩

theorem Obstruction.frozenFailure {f T g} (o : Obstruction f T) (r : Release f g) :
    FrozenFailure f g := by
  have k := testedHead o.1 o.2.1 r.frozen
  have cr := o.critical
  have small := o.2.2.2.1
  cases r with
  | slot =>
    obtain ⟨_,bt,t⟩ := slotBranch o.1 o.2.1
    exact (small _ _ (by right; simp only [natDepth,Expr.J.sizeOf_spec]; constructor <;> omega) bt t).elim
  | target => cases cr
  | inner | packed => cases k
  | app r =>
    cases k with | app k =>
      cases cr with
      | fresh => exact (noShiftRelease r _ rfl).elim
      | app ft a t least _ _ => exact .app (inputFailure r k ft least) a t
  | fst r =>
    cases k with | fst k =>
      cases cr with | fst pt t least _ _ => exact .fst (inputFailure r k pt least) t
  | snd r =>
    cases k with | snd k =>
      cases cr with | snd pt t _ least _ =>
        exact .snd (inputFailure r k pt (least (frozenNeutral r.frozen k).1)) t
  | path r =>
    cases k with | j k =>
      cases cr with | path pt stuck no least =>
        have nv := (frozenNeutral r.frozen k).2
        exact .path (inputFailure r k pt (least nv)) (stuck.2 nv) no

theorem exclude_of_no_critical {D : Signature} (ng : ∀ i, D.arity i = none)
    (exclude : ∀ f T, Obstruction f T → Critical f →
      (∀ g, Release f g → ReleaseBoundary f g T) → False) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) :=
  exclude_of_no_obstruction ng fun f T o => exclude f T o o.critical fun _ => o.boundary

/-- Separate the remaining ordinary contractions from failures at the
immediate input of a frozen frame. -/
theorem exclude_of_no_input_failure {D : Signature} (ng : ∀ i, D.arity i = none)
    (ordinary : ∀ f T g, Obstruction f T → Critical f → Step bare f g → False)
    (frozen : ∀ f T g, Obstruction f T → Critical f → ReleaseBoundary f g T →
      FrozenFailure f g → False) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) := by
  apply exclude_of_no_critical ng
  intro f T o cr boundary
  rcases o.2.2.2.2 with ⟨g,s⟩|⟨sp,_⟩
  · exact ordinary f T g o cr s
  have fr : ∀ {p A}, TypedSpine p A → Frozen (erase oneLoop) p := by
    intro p A spine
    induction spine with
    | slot => exact .slot rfl
    | app _ _ _ ih => exact .app ih
    | fst _ _ ih => exact .fst ih
    | snd _ _ ih => exact .snd ih
    | path _ _ ih => exact .path ih
    | target _ _ ih => exact .target ih
  obtain ⟨g,r⟩ := (fr sp).release
  exact frozen f T g o cr (boundary g r) (o.frozenFailure r)

end K1.GpdRaw
