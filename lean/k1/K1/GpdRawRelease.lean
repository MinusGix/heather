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

theorem no_last_release_iff_exclusion {D : Signature} [Bare D] (ng : ∀ i, D.arity i = none) :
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

theorem exclude_of_no_obstruction {D : Signature} [Bare D] (ng : ∀ i, D.arity i = none)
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

theorem JBranches.descend {p q probe} (j : JBranches p q) :
    ∀ {T}, HasType bare loops.raw p T → FocusTest probe T →
      natDepth q ≤ natDepth p ∧ sizeOf q < sizeOf p ∧
      ∃ S, HasType bare loops.raw q S ∧ FocusTest probe S := by
  induction j with
  | slot =>
    intro T h d
    exact ⟨by simp only [natDepth]; omega, by simp only [Expr.J.sizeOf_spec]; omega, slotFocus h d⟩
  | refl w =>
    intro T h d
    exact ⟨by simp only [natDepth]; omega, by simp only [Expr.J.sizeOf_spec]; omega, pathFocus h d w⟩
  | trans _ _ ih ih' =>
    intro T h d
    obtain ⟨a,b,_,u,t⟩ := ih h d
    obtain ⟨c,e,r⟩ := ih' u t
    exact ⟨Nat.le_trans c a,Nat.lt_trans e b,r⟩

theorem JBranches.endpoint {p q T right} (j : JBranches p q)
    (h : HasType bare loops.raw p T) (d : EndpointTest right T) :
    ∃ S, HasType bare loops.raw q S ∧ EndpointTest right S := by
  induction j generalizing T with
  | slot => exact slotEndpoint h d
  | refl w => exact pathEndpoint h d w
  | trans _ _ ih ih' =>
    obtain ⟨_,u,t⟩ := ih h d
    exact ih' u t

private theorem Smaller.trans {a b c} (h : Smaller a b) (k : Smaller b c) : Smaller a c := by
  rcases h with h|⟨u,v⟩ <;> rcases k with k|⟨x,y⟩
  · exact .inl (Nat.lt_trans h k)
  · exact .inl (Nat.lt_of_lt_of_le h x)
  · exact .inl (Nat.lt_of_le_of_lt u k)
  · exact .inr ⟨Nat.le_trans u x,Nat.lt_trans v y⟩

/-- A smaller typed witness at a specified observation. Keeping the
original bound allows successive descents to change the direct type. -/
def FocusedBelow (probe : Probe) (bound q : Expr) :=
  Smaller q bound ∧ ∃ S, Direct bare loops.raw q S ∧ FocusTest probe S

namespace FocusedBelow

variable {p : Probe} {f q r T : Expr}

private theorem make (s : Smaller q f) (h : HasType bare loops.raw q T)
    (t : FocusTest p T) : FocusedBelow p f q := ⟨s,directFocus h t⟩

theorem branch (h : FocusedBelow p f q) (j : JBranches q r) :
    FocusedBelow p f r := by
  obtain ⟨s,_,v,d⟩ := h
  obtain ⟨a,b,_,u,t⟩ := j.descend (.direct v) d
  exact make (Smaller.trans (.inr ⟨a,b⟩) s) u t

theorem fst (h : FocusedBelow p f (.Fst q)) : FocusedBelow (.domain p) f q := by
  obtain ⟨s,_,v,d⟩ := h
  cases v with
  | fst u => exact make (Smaller.trans (by right; simp [natDepth]) s) u (fstFocus u d)

theorem snd (h : FocusedBelow p f (.Snd q)) (n : LoopNeutral q) :
    FocusedBelow (.fiber p) f q := by
  obtain ⟨s,_,v,d⟩ := h
  cases v with
  | snd u => exact make (Smaller.trans (by right; simp [natDepth]) s) u (sndFocus u n d)

theorem app {a} (h : FocusedBelow p f (.App q a)) (n : LoopNeutral a) (nv : LoopNonVar a) :
    FocusedBelow (.fiber p) f q := by
  obtain ⟨s,_,v,d⟩ := h
  cases v with
  | freshApp => exact (nv 0 (.done Head.var.stop)).elim
  | app u =>
    exact make (Smaller.trans (by right; simp only [natDepth,Expr.App.sizeOf_spec]; constructor <;> omega) s)
      u (appFocus u n nv d)

theorem first {P a b} (h : FocusedBelow (.domain p) f (.Pair P a b)) :
    FocusedBelow p f a := by
  obtain ⟨s,_,v,d⟩ := h
  cases v with
  | pair _ c u =>
    exact make (Smaller.trans (by right; simp only [natDepth,Expr.Pair.sizeOf_spec]; constructor <;> omega) s)
      u (d.sigmaDomain (.inr ⟨_,c⟩))

theorem second {P a b} (h : FocusedBelow (.fiber p) f (.Pair P a b)) :
    FocusedBelow p f b := by
  obtain ⟨s,_,v,d⟩ := h
  cases v with
  | pair _ c u w =>
    exact make (Smaller.trans (by right; simp only [natDepth,Expr.Pair.sizeOf_spec]; constructor <;> omega) s)
      w (d.sigmaFiber (.inr ⟨_,c⟩) u)

theorem sndRedex {P a b} (h : FocusedBelow p f (.Snd (.Pair P a b))) :
    FocusedBelow p f b := by
  obtain ⟨s,_,v,d⟩ := h
  cases v with
  | snd u =>
    obtain ⟨_,w,t⟩ := (pairFocus u).2 d
    refine make (Smaller.trans ?_ s) w t
    right
    simp only [natDepth,Expr.Snd.sizeOf_spec,Expr.Pair.sizeOf_spec]
    constructor <;> omega

theorem identity {C a} (h : FocusedBelow p f (.App (.Lam C (.Var 0)) a))
    (ordinary : a ≠ .Var 0) : FocusedBelow p f a := by
  obtain ⟨s,_,v,d⟩ := h
  generalize eq : Expr.Lam C (.Var 0) = g at v
  cases v with
  | freshApp => exact (ordinary rfl).elim
  | app u w =>
    subst g
    obtain ⟨_,_,_,t⟩ := betaBodyFocus u w d
    refine make (Smaller.trans ?_ s) w (t rfl)
    right
    simp only [natDepth,Expr.App.sizeOf_spec]
    constructor <;> omega

theorem pathCases {m b} (h : FocusedBelow p f (.J m b q)) :
    FocusedBelow p f b ∨ ∃ A x y, HasType bare loops.raw q (.Id A x y) ∧
      LoopNeutral q ∧ (LoopNonVar q → LoopRelated A x y → FocusedBelow p f b) := by
  obtain ⟨s,_,v,d⟩ := h
  cases v with
  | j u j mt bt =>
    have next := make (p := p) (Smaller.trans (b := .J m b q)
      (by right; simp only [natDepth,Expr.J.sizeOf_spec]; constructor <;> omega) s) bt
    rcases testedJ u j mt (.inl rfl) d with t|⟨n,k⟩
    · exact .inl (next t)
    -- Keep this constructive: a related nonvariable path gives descent.
    exact .inr ⟨_,_,_,u,n,fun nv r => next (k nv r)⟩

theorem nat {m b s} (h : FocusedBelow p f (.ElimNat m b s q)) :
    ∃ n, FocusedBelow p f (iterateNat s b n) := by
  obtain ⟨lt,_,v,d⟩ := h
  rcases testedNatFocus (.direct v) d with u|⟨bt,t⟩
  · obtain ⟨n,ht,t⟩ := unrollFocus (.direct v) d u
    refine ⟨n+1,make (Smaller.trans (.inl ?_) lt) ht t⟩
    have le := iterateDepth s b (n+1)
    rw [natDepth]
    omega
  · exact ⟨0,make (Smaller.trans (by right; simp only [iterateNat,natDepth,Expr.ElimNat.sizeOf_spec]; constructor <;> omega) lt) bt t⟩

end FocusedBelow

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

theorem Rebuild.tightBounds {A a b q S} (r : Rebuild A a b q S) :
    natDepth q ≤ max (natDepth b) (natDepth a) ∧ sizeOf q + 1 ≤ sizeOf b + sizeOf a := by
  induction r with
  | param => simp [natDepth,Nat.add_comm]
  | change _ _ _ ih => exact ih
  | fst _ ih | snd _ ih =>
    simp only [natDepth, Expr.Fst.sizeOf_spec, Expr.Snd.sizeOf_spec]
    constructor <;> omega
  | appSub _ _ depth size ih =>
    simp only [natDepth, Expr.App.sizeOf_spec]
    constructor <;> omega
  | @app _ _ _ _ x _ _ ih =>
    have le := shiftSize x 0
    simp only [natDepth, shiftDepth, Expr.App.sizeOf_spec]
    constructor <;> omega

theorem Rebuild.bounds {A a b q S} (r : Rebuild A a b q S) :
    natDepth q ≤ max (natDepth b) (natDepth a) ∧ sizeOf q ≤ sizeOf b + sizeOf a := by
  obtain ⟨d,s⟩ := r.tightBounds
  exact ⟨d,by omega⟩

theorem Rebuild.smaller {A a b q S C} (r : Rebuild A a b q S) :
    Smaller q (.App (.Lam C b) a) := by
  obtain ⟨d,s⟩ := r.bounds
  right
  simp only [natDepth, Expr.App.sizeOf_spec, Expr.Lam.sizeOf_spec]
  constructor <;> omega

theorem Rebuild.focused {A a b q S C B probe} (r : Rebuild A a b q S)
    (ft : HasType bare loops.raw (.Lam C b) (.Pi A B))
    (at' : HasType bare loops.raw a A) (t : FocusTest probe (B.subst [a])) :
    FocusedBelow probe (.App (.Lam C b) a) q :=
  FocusedBelow.make r.smaller (r.typed at') (r.focus ft at' t)

/-- Even under an enclosing observation, ordinary beta on a rebuilt
spine gives a smaller focused term at the original bound. -/
theorem FocusedBelow.beta {p f C b a}
    (h : FocusedBelow p f (.App (.Lam C b) a)) (ordinary : a ≠ .Var 0) :
    ∃ A B, HasType bare loops.raw (.Lam C b) (.Pi A B) ∧ HasType bare loops.raw a A ∧
      ∀ q S, Rebuild A a b q S → FocusedBelow p f q := by
  obtain ⟨s,_,v,d⟩ := h
  generalize eq : Expr.Lam C b = g at v
  cases v with
  | freshApp => exact (ordinary rfl).elim
  | app ft at' =>
    subst g
    refine ⟨_,_,ft,at',?_⟩
    intro q S r
    obtain ⟨l,e⟩ := r.focused ft at' d
    exact ⟨l.trans s,e⟩

/-- At arbitrary bodies, isolate the missing substitution judgment at
the actual direct type, independently of the demanded Pi annotation. -/
theorem MinimalTest.beta {C b a A B} (small : MinimalTest (.App (.Lam C b) a))
    (ft : HasType bare loops.raw (.Lam C b) (.Pi A B))
    (at' : HasType bare loops.raw a A) (t : LoopTest (B.subst [a])) :
    (∀ q S, ¬ Rebuild A a b q S) ∧
    ∃ E, Direct bare (C :: loops.raw) b E ∧ LoopTest (E.subst [a]) ∧
      (Smaller (b.subst [a]) (.App (.Lam C b) a) →
        ¬ HasType bare loops.raw (b.subst [a]) (E.subst [a])) := by
  obtain ⟨_,u,d,_⟩ := betaBodyTest ft at' t
  exact ⟨fun _ _ r => small _ _ r.smaller (r.typed at') (r.focus ft at' t),
    _,u,d,fun s h => small _ _ s h d⟩

/-- A term that fits in the space of the variable at every binder depth.
The condition is independent of the number of occurrences in the body. -/
def FitsSlot (a : Expr) :=
  ∀ d, natDepth (a.shift d 0) = 0 ∧ sizeOf (a.shift d 0) ≤ sizeOf (Expr.Var d)

theorem FitsSlot.slot : FitsSlot (.Var 0) := by
  intro d
  simp [Expr.shift, Expr.mapVars, natDepth]

theorem FitsSlot.zero : FitsSlot .Zero := by
  intro d
  simp [Expr.shift, Expr.mapVars, natDepth]

theorem FitsSlot.nat : FitsSlot .Nat := by
  intro d
  simp [Expr.shift, Expr.mapVars, natDepth]

theorem FitsSlot.depth {a} (h : FitsSlot a) (b : Expr) (d : Nat) :
    natDepth (b.subst [a] d) = natDepth b := by
  unfold Expr.subst Expr.replace
  induction b generalizing d <;> simp only [Expr.mapVars, natDepth, *] <;> try rfl
  simp
  split
  · rfl
  split
  · exact (h d).1
  · rfl

theorem FitsSlot.size {a} (h : FitsSlot a) (b : Expr) (d : Nat) :
    sizeOf (b.subst [a] d) ≤ sizeOf b := by
  unfold Expr.subst Expr.replace
  induction b generalizing d <;> simp [Expr.mapVars] at *
  case Var i =>
    split
    · exact Nat.le_refl _
    split
    · have e : i = d := by omega
      subst i
      simpa using (h d).2
    · simp
  all_goals repeat' first | apply Nat.add_le_add | exact Nat.le_refl _ | apply_assumption

theorem FitsSlot.smaller {a} (h : FitsSlot a) (C b : Expr) :
    Smaller (b.subst [a]) (.App (.Lam C b) a) := by
  have le := h.size b 0
  right
  simp only [h.depth,natDepth,Expr.App.sizeOf_spec,Expr.Lam.sizeOf_spec]
  constructor <;> omega

/-- Rebuild both children of an application. In particular the parameter
can occur on both sides and at arbitrary depth in the argument. -/
theorem Rebuild.both {A a b q U V x y} (f : Rebuild A a b q (.Pi U V))
    (r : Rebuild A a x y U) (at' : HasType bare loops.raw a A) (h : FitsSlot a) :
    Rebuild A a (.App b x) (.App q y) (V.subst [y]) := by
  rw [← r.subst]
  exact .appSub f (r.subst.symm ▸ r.typed at')
    (by rw [h.depth]; exact Nat.le_max_left _ _) (h.size x 0)

/-- Two rebuilt subterms can spend the space freed by the binder and its
annotation on a second copy. The bound counts both erased variables. -/
theorem Rebuild.bothSmaller {A a b q U V x y C} (f : Rebuild A a b q (.Pi U V))
    (r : Rebuild A a x y U) (budget : sizeOf a ≤ sizeOf C + 3) :
    Smaller (.App q y) (.App (.Lam C (.App b x)) a) := by
  obtain ⟨d,s⟩ := f.tightBounds
  obtain ⟨e,t⟩ := r.tightBounds
  right
  simp only [natDepth,Expr.App.sizeOf_spec,Expr.Lam.sizeOf_spec]
  constructor <;> omega

theorem MinimalTest.noBoth {C b x a A B q U V y}
    (small : MinimalTest (.App (.Lam C (.App b x)) a))
    (ft : HasType bare loops.raw (.Lam C (.App b x)) (.Pi A B))
    (at' : HasType bare loops.raw a A) (t : LoopTest (B.subst [a]))
    (f : Rebuild A a b q (.Pi U V)) (r : Rebuild A a x y U) :
    sizeOf C + 3 < sizeOf a := by
  apply Nat.lt_of_not_ge
  intro budget
  have xt := r.typed at'
  have test := f.applyFocus ft at' (r.subst.symm ▸ xt) t
  rw [r.subst] at test
  exact small _ _ (f.bothSmaller r budget) (.direct (.app (f.typed at') xt)) test

theorem MinimalTest.fitsBeta {C b a A B} (small : MinimalTest (.App (.Lam C b) a))
    (ft : HasType bare loops.raw (.Lam C b) (.Pi A B))
    (at' : HasType bare loops.raw a A) (t : LoopTest (B.subst [a])) (h : FitsSlot a) :
    ∃ E, Direct bare (C :: loops.raw) b E ∧ LoopTest (E.subst [a]) ∧
      ¬ HasType bare loops.raw (b.subst [a]) (E.subst [a]) := by
  obtain ⟨_,u,d,no⟩ := (small.beta ft at' t).2
  exact ⟨_,u,d,no (h.smaller C b)⟩

/-- In a fresh application body, the binder rule gives a function
already typed in the outer context. Its reapplication costs just one
copy of the argument, regardless of the argument's size or Nat depth. -/
theorem freshBetaSmaller (C f a : Expr) :
    Smaller (.App f a) (.App (.Lam C (fresh f)) a) := by
  have le := shiftSize f 0
  right
  simp only [fresh,natDepth,shiftDepth,Expr.App.sizeOf_spec,Expr.Lam.sizeOf_spec]
  constructor <;> omega

theorem MinimalTest.freshBody {C f a A B}
    (small : MinimalTest (.App (.Lam C (fresh f)) a))
    (ft : HasType bare loops.raw (.Lam C (fresh f)) (.Pi A B))
    (at' : HasType bare loops.raw a A) (t : LoopTest (B.subst [a]))
    (ann : HasType bare loops.raw a C) :
    ∃ U V, HasType bare (C :: loops.raw) (f.shift 1 0) (.Pi U V) ∧
      HasType bare (C :: loops.raw) (.Var 0) U ∧ LoopTest ((V.subst [.Var 0]).subst [a]) := by
  obtain ⟨_,u,d,_⟩ := betaBodyTest ft at' t
  generalize eq : fresh f = z at u
  cases u with
  | app v x =>
    unfold fresh at eq
    cases eq
    exact ⟨_,_,v,x,d⟩
  | freshApp v =>
    rw [eq] at small
    exact (small _ _ (freshBetaSmaller _ _ _) (.direct (.app v ann)) d).elim
  | _ => cases eq

/-- Substitution of slot zero is a renaming even under binders. Every
free index above the replaced slot decreases, including repeated uses. -/
theorem slotSubstDepth (b : Expr) (d : Nat) :
    natDepth (b.subst [.Var 0] d) = natDepth b :=
  FitsSlot.slot.depth b d

theorem slotSubstSize (b : Expr) (d : Nat) :
    sizeOf (b.subst [.Var 0] d) ≤ sizeOf b :=
  FitsSlot.slot.size b d

theorem slotBetaSmaller (C b : Expr) :
    Smaller (b.subst [.Var 0]) (.App (.Lam C b) (.Var 0)) :=
  FitsSlot.slot.smaller C b

theorem MinimalTest.slotBeta {C b A B} (small : MinimalTest (.App (.Lam C b) (.Var 0)))
    (ft : HasType bare loops.raw (.Lam C b) (.Pi A B))
    (at' : HasType bare loops.raw (.Var 0) A) (t : LoopTest (B.subst [.Var 0])) :
    ∃ E, Direct bare (C :: loops.raw) b E ∧ LoopTest (E.subst [.Var 0]) ∧
      ¬ HasType bare loops.raw (b.subst [.Var 0]) (E.subst [.Var 0]) :=
  small.fitsBeta ft at' t FitsSlot.slot

/-- For a demanded Sigma domain either projection of the parameter
would retype on the argument, strictly decreasing size. -/
def BetaLimit (f A : Expr) :=
  ∀ C U V, A = .Sigma U V → f ≠ .Lam C (.Fst (.Var 0)) ∧ f ≠ .Lam C (.Snd (.Var 0))

inductive Critical : Expr → Prop where
  | app : HasType bare loops.raw f (.Pi A B) → HasType bare loops.raw a A →
      LoopTest (B.subst [a]) → LeastInput f (.Pi A B) (fun _ => True) →
      (LoopNeutral a → LoopNonVar a → LeastTyped a A) →
      (∀ C i, f ≠ .Lam C (.Var i)) → BetaLimit f A →
      (∀ C b q S, f = .Lam C b → ¬ Rebuild A a b q S) → Critical (.App f a)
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
        (.direct (.app qt at')) test) ?_ ?_ ?_ ?_
    case refine_4 =>
      rintro C b q S rfl
      exact (small.beta ft at' test).1 q S
    case refine_3 =>
      rintro C U V rfl
      constructor <;> rintro rfl
      · exact small (.Fst a) _ (by right; simp only [natDepth,Expr.App.sizeOf_spec,
          Expr.Lam.sizeOf_spec,Expr.Fst.sizeOf_spec]; constructor <;> omega)
          (.direct (.fst at')) ((betaProjection ft at' test).1 rfl)
      · exact small (.Snd a) _ (by right; simp only [natDepth,Expr.App.sizeOf_spec,
          Expr.Lam.sizeOf_spec,Expr.Snd.sizeOf_spec]; constructor <;> omega)
          (.direct (.snd at')) ((betaProjection ft at' test).2 rfl)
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
    | rule => contradiction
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

theorem Obstruction.noRoot {f T q} (o : Obstruction f T) (h : FocusedBelow .root f q) : False := by
  obtain ⟨s,_,u,t⟩ := h
  exact o.2.2.2.1 _ _ s (.direct u) t

theorem Obstruction.fstBelow {p q T} (o : Obstruction (.Fst p) T) (j : JBranches p q) :
    FocusedBelow (.domain .root) p q := by
  cases o.critical with
  | fst u t =>
    obtain ⟨a,b,_,v,d⟩ := j.descend u (sigmaDomain u t)
    exact FocusedBelow.make (.inr ⟨a,b⟩) v d

theorem Obstruction.sndBelow {p q T} (o : Obstruction (.Snd p) T)
    (n : LoopNeutral p) (j : JBranches p q) : FocusedBelow (.fiber .root) p q := by
  cases o.critical with
  | snd u t =>
    obtain ⟨a,b,_,v,d⟩ := j.descend u (sndFocus u n t)
    exact FocusedBelow.make (.inr ⟨a,b⟩) v d

theorem Obstruction.noFstMatch {p q T S A B} (o : Obstruction (.Fst p) T)
    (s : Smaller q p) (v : Direct bare loops.raw q S) (t : DomainTest S)
    (c : TypeMatch bare loops.raw S (.Sigma A B)) : False := by
  apply o.2.2.2.1 (.Fst q) _ _ (.direct (.fst (retype v c))) (t.sigma c)
  rcases s with h|⟨le,lt⟩
  · exact .inl h
  · exact .inr ⟨le,by simp only [Expr.Fst.sizeOf_spec]; omega⟩

theorem Obstruction.noSndMatch {p q T S A B} (o : Obstruction (.Snd p) T)
    (s : Smaller q p) (v : Direct bare loops.raw q S) (t : FocusTest (.fiber .root) S)
    (c : TypeMatch bare loops.raw S (.Sigma A B)) : False := by
  have u := retype v c
  apply o.2.2.2.1 (.Snd q) _ _ (.direct (.snd u)) (t.sigmaFiber c (.direct (.fst u)))
  rcases s with h|⟨le,lt⟩
  · exact .inl h
  · exact .inr ⟨le,by simp only [Expr.Snd.sizeOf_spec]; omega⟩

theorem Obstruction.noSndPair {p P a b T} (o : Obstruction (.Snd p) T)
    (n : LoopNeutral p) (j : JBranches p (.Pair P a b)) : False := by
  obtain ⟨s,_,v,t⟩ := (o.sndBelow n j).second
  exact o.2.2.2.1 _ _ (s.trans (by right; simp [natDepth])) (.direct v) t

theorem Obstruction.noAppMatch {f a q r T S A B} (o : Obstruction (.App f a) T)
    (s : Smaller (.App q r) (.App f a)) (v : Direct bare loops.raw q S)
    (t : FocusTest (.fiber .root) S) (c : TypeMatch bare loops.raw S (.Pi A B))
    (u : HasType bare loops.raw r A) : False :=
  o.2.2.2.1 _ _ s (.direct (.app (retype v c) u)) (t.piFiber c u)
/-- Descending from a neutral second projection excludes every Sigma
match, even if the original domain and fiber have both changed. -/
theorem Obstruction.sndBranch {p q T} (o : Obstruction (.Snd p) T)
    (n : LoopNeutral p) (j : JBranches p q) :
    ∃ S, Direct bare loops.raw q S ∧ FocusTest (.fiber .root) S ∧
      ∀ A B, ¬ TypeMatch bare loops.raw S (.Sigma A B) := by
  obtain ⟨s,_,u,d⟩ := o.sndBelow n j
  exact ⟨_,u,d,fun _ _ => o.noSndMatch s u d⟩

/-- The new Pi domain may differ, provided it still types the argument. -/
theorem Obstruction.appBranch {f a q T} (o : Obstruction (.App f a) T)
    (n : LoopNeutral a) (nv : LoopNonVar a) (j : JBranches f q) :
    ∃ S, Direct bare loops.raw q S ∧ FocusTest (.fiber .root) S ∧
      ∀ A B, HasType bare loops.raw a A → ¬ TypeMatch bare loops.raw S (.Pi A B) := by
  cases o.critical with
  | fresh => exact (nv 0 (.done Head.var.stop)).elim
  | app ft _ t =>
    obtain ⟨le,lt,_,u,d⟩ := j.descend ft (appFocus ft n nv t)
    obtain ⟨_,v,e⟩ := directFocus u d
    refine ⟨_,v,e,?_⟩
    intro A B at' c
    exact o.noAppMatch (by right; simp only [natDepth,Expr.App.sizeOf_spec]; constructor <;> omega)
      v e c at'

theorem Obstruction.noFstNatPair {p T m b s q} (o : Obstruction (.Fst p) T)
    (j : JBranches p (.ElimNat m b s q)) (base : ∃ P a c, b = .Pair P a c)
    (target : ¬ LoopSuccessor q) : False := by
  obtain ⟨lt,_,v,d⟩ := o.fstBelow j
  rcases testedNatFocus (.direct v) d with u|⟨bt,t⟩
  · exact target u
  obtain ⟨_,_,_,rfl⟩ := base
  have h := FocusedBelow.make (Smaller.trans (by
    right
    simp only [natDepth,Expr.ElimNat.sizeOf_spec]
    constructor <;> omega) lt) bt t
  obtain ⟨s,_,w,e⟩ := h.first
  exact o.2.2.2.1 _ _ (s.trans (by right; simp [natDepth])) (.direct w) e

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
  head : Head p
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

theorem InputFailure.appBranch {f g a q A B} (h : InputFailure f g (.Pi A B))
    (t : LoopTest (B.subst [a])) (n : LoopNeutral a) (nv : LoopNonVar a)
    (j : JBranches f q) : FocusedBelow (.fiber .root) f q := by
  obtain ⟨u,v,_,w,d⟩ := j.descend h.typed (appFocus h.typed n nv t)
  exact FocusedBelow.make (.inr ⟨u,v⟩) w d

theorem InputFailure.pathBranch {p g q A x y} {right : Bool}
    (h : InputFailure p g (.Id A x y)) (inner : ∃ B a b, Whnf bare A (.Id B a b))
    (w : path (if right then y else x)) (j : JBranches p q) :
    ∃ S, HasType bare loops.raw q S ∧ ∃ C l r B a b,
      Whnf bare S (.Id C l r) ∧ Whnf bare C (.Id B a b) ∧ path (if right then r else l) := by
  obtain ⟨_,u,t⟩ := j.endpoint h.typed (identityEndpoint (right := right) h.typed inner w)
  exact ⟨_,u,t.head⟩

private theorem inputFailure {p q S} (r : Release p q) (k : Head p)
    (pt : HasType bare loops.raw p S) (least : LeastTyped p S) : InputFailure p q S := by
  have no : ¬ HasType bare loops.raw q S := fun qt => least q r.depth r.smaller qt trivial
  exact ⟨pt,least,r,no,k,releaseBoundary r k pt no⟩

/-- The failure propagates through every application and first projection.
At a dependent frame the guard is precisely the new result type match.
It constrains *every* smaller replacement, including terms off the trace. -/
inductive InputCut : Expr → Expr → Expr → Prop where
  | slot : InputFailure (.J m b (.Var 0)) b T →
      (∀ q S, JBranches (.J m b (.Var 0)) q → Direct bare loops.raw q S →
        ¬ TypeMatch bare loops.raw S T) → InputCut (.J m b (.Var 0)) b T
  | app : HasType bare loops.raw a A → TypeMatch bare loops.raw (B.subst [a]) T →
      InputFailure f g (.Pi A B) → InputCut f g (.Pi A B) →
      InputCut (.App f a) (.App g a) T
  | fst : TypeMatch bare loops.raw A T → InputFailure p q (.Sigma A B) →
      InputCut p q (.Sigma A B) → InputCut (.Fst p) (.Fst q) T
  | snd : Release p q → HasType bare loops.raw p (.Sigma A B) →
      TypeMatch bare loops.raw (B.subst [.Fst p]) T →
      LeastInput p (.Sigma A B) (fun r => TypeMatch bare loops.raw (B.subst [.Fst r]) T) →
      InputCut (.Snd p) (.Snd q) T
  | path : Release p q → HasType bare loops.raw p (.Id A x y) →
      TypeMatch bare loops.raw (.App (.App m y) p) T →
      LeastInput p (.Id A x y) (fun r => TypeMatch bare loops.raw (.App (.App m y) r) T) →
      InputCut (.J m b p) (.J m b q) T
  | target : Release p q → HasType bare loops.raw p .Nat →
      TypeMatch bare loops.raw (.App m p) T →
      LeastInput p .Nat (fun r => TypeMatch bare loops.raw (.App m r) T) →
      (¬ TypeMatch bare loops.raw (.App m .Zero) T) →
      InputCut (.ElimNat m b s p) (.ElimNat m b s q) T

theorem JBranches.bounds {p q} (j : JBranches p q) :
    natDepth q ≤ natDepth p ∧ sizeOf q < sizeOf p := by
  induction j with
  | slot | refl => simp only [natDepth,Expr.J.sizeOf_spec]; constructor <;> omega
  | trans _ _ h k => exact ⟨Nat.le_trans k.1 h.1,Nat.lt_trans k.2 h.2⟩

theorem InputFailure.noBranchMatch {p g T q S} (h : InputFailure p g T)
    (j : JBranches p q) (u : Direct bare loops.raw q S) (c : TypeMatch bare loops.raw S T) :
    False :=
  h.least q j.bounds.1 j.bounds.2 (retype u c) trivial

theorem Release.zeroSmaller {p q} (r : Release p q) : sizeOf Expr.Zero < sizeOf p := by
  apply Nat.lt_of_le_of_lt _ r.smaller
  cases q <;> simp <;> omega

private theorem cut {p q} (r : Release p q) (k : Head p) :
    ∀ {T}, InputFailure p q T → InputCut p q T := by
  induction r with
  | slot =>
    intro T h
    exact .slot h fun _ _ j u => h.noBranchMatch j u
  | @app f g a r ih =>
    intro T h
    obtain ⟨_,t,c⟩ := h.typed.invert
    cases k with | app k =>
      cases t with
      | freshApp => exact (noShiftRelease r _ rfl).elim
      | app ft at' =>
        have sub := inputFailure r k ft (by
          intro w depth lt wt _
          exact h.least (.App w a) (by simp only [natDepth]; omega)
            (by simp only [Expr.App.sizeOf_spec]; omega) (retype (.app wt at') c) trivial)
        exact .app at' c sub (ih k sub)
  | fst r ih =>
    intro T h
    obtain ⟨_,t,c⟩ := h.typed.invert
    cases k with | fst k =>
      cases t with | fst pt =>
        have sub := inputFailure r k pt (by
          intro w depth lt wt _
          exact h.least (.Fst w) depth (by simp only [Expr.Fst.sizeOf_spec]; omega)
            (retype (.fst wt) c) trivial)
        exact .fst c sub (ih k sub)
  | snd r _ =>
    intro T h
    obtain ⟨_,t,c⟩ := h.typed.invert
    cases t with | snd pt =>
      refine .snd r pt c ?_
      intro w depth lt wt match'
      exact h.least (.Snd w) depth (by simp only [Expr.Snd.sizeOf_spec]; omega)
        (retype (.snd wt) match') trivial
  | @path p q m b r _ =>
    intro T h
    obtain ⟨_,t,c⟩ := h.typed.invert
    cases t with | j pt j mt bt =>
      refine .path r pt c ?_
      intro w depth lt wt match'
      exact h.least (.J m b w) (by simp only [natDepth]; omega)
        (by simp only [Expr.J.sizeOf_spec]; omega) (retype (.j wt j mt bt) match') trivial
  | @target p q m b s r _ =>
    intro T h
    obtain ⟨_,t,c⟩ := h.typed.invert
    cases t with | elimNat mt bt st pt =>
      have least : LeastInput p .Nat (fun w => TypeMatch bare loops.raw (.App m w) T) := by
        intro w depth lt wt match'
        exact h.least (.ElimNat m b s w) (by simp only [natDepth]; omega)
          (by simp only [Expr.ElimNat.sizeOf_spec]; omega)
          (retype (.elimNat mt bt st wt) match') trivial
      exact .target r pt c least (least .Zero (Nat.zero_le _) r.zeroSmaller (.direct .zero))
  | packed | inner => cases k

theorem InputFailure.cut {p q T} (h : InputFailure p q T) : InputCut p q T :=
  K1.GpdRaw.cut h.release h.head h

/-- Follow a frozen input from the outside in. P is the conjunction of
the dependent result matches above the current hole. The indices retain
both the original input and its release, even below dependent frames. -/
inductive Demand (f g U : Expr) : Expr → Expr → Expr → (Expr → Prop) → Prop where
  | root : InputFailure f g U → Demand f g U f g U (fun _ => True)
  | app : Demand f g U (.App p a) (.App q a) T P →
      HasType bare loops.raw a A → TypeMatch bare loops.raw (B.subst [a]) T →
      Demand f g U p q (.Pi A B) (fun w => P (.App w a))
  | fst : Demand f g U (.Fst p) (.Fst q) T P → TypeMatch bare loops.raw A T →
      Demand f g U p q (.Sigma A B) (fun w => P (.Fst w))
  | snd : Demand f g U (.Snd p) (.Snd q) T P →
      TypeMatch bare loops.raw (B.subst [.Fst p]) T →
      Demand f g U p q (.Sigma A B)
        (fun w => TypeMatch bare loops.raw (B.subst [.Fst w]) T ∧ P (.Snd w))
  | path : Demand f g U (.J m b p) (.J m b q) T P →
      TypeMatch bare loops.raw (.App (.App m y) p) T →
      (∀ w, HasType bare loops.raw w (.Id A x y) →
        Direct bare loops.raw (.J m b w) (.App (.App m y) w)) →
      Demand f g U p q (.Id A x y)
        (fun w => TypeMatch bare loops.raw (.App (.App m y) w) T ∧ P (.J m b w))
  | target : Demand f g U (.ElimNat m b s p) (.ElimNat m b s q) T P →
      TypeMatch bare loops.raw (.App m p) T →
      (∀ w, HasType bare loops.raw w .Nat →
        Direct bare loops.raw (.ElimNat m b s w) (.App m w)) →
      Demand f g U p q .Nat
        (fun w => TypeMatch bare loops.raw (.App m w) T ∧ P (.ElimNat m b s w))

namespace Demand

variable {f g U p q T : Expr} {P : Expr → Prop}

theorem original (d : Demand f g U p q T P) : P p := by
  induction d with
  | root => trivial
  | app _ _ _ ih | fst _ _ ih => exact ih
  | snd _ c ih | path _ c _ ih | target _ c _ ih => exact ⟨c,ih⟩

theorem least (d : Demand f g U p q T P) : LeastInput p T P := by
  induction d with
  | root h => exact h.least
  | @app p a _ _ _ _ _ _ at' c ih =>
    intro w depth lt wt pass
    exact ih (.App w a) (by simp only [natDepth]; omega)
      (by simp only [Expr.App.sizeOf_spec]; omega) (retype (.app wt at') c) pass
  | fst _ c ih =>
    intro w depth lt wt pass
    exact ih (.Fst w) depth (by simp only [Expr.Fst.sizeOf_spec]; omega) (retype (.fst wt) c) pass
  | snd _ _ ih =>
    intro w depth lt wt pass
    exact ih (.Snd w) depth (by simp only [Expr.Snd.sizeOf_spec]; omega)
      (retype (.snd wt) pass.1) pass.2
  | path _ _ lift ih =>
    intro w depth lt wt pass
    exact ih _ (by simp only [natDepth]; omega)
      (by simp only [Expr.J.sizeOf_spec]; omega) (retype (lift w wt) pass.1) pass.2
  | target _ _ lift ih =>
    intro w depth lt wt pass
    exact ih _ (by simp only [natDepth]; omega)
      (by simp only [Expr.ElimNat.sizeOf_spec]; omega) (retype (lift w wt) pass.1) pass.2

theorem noBranch (d : Demand f g U p q T P) {w S} (j : JBranches p w)
    (t : Direct bare loops.raw w S) (c : TypeMatch bare loops.raw S T) : ¬ P w :=
  d.least w j.bounds.1 j.bounds.2 (retype t c)

theorem noZero (d : Demand f g U p q .Nat P) (r : Release p q) : ¬ P .Zero :=
  d.least .Zero (Nat.zero_le _) r.zeroSmaller (.direct .zero)

/-- The slot is reached without deciding typability of any intermediate
reduct. Every dependent frame contributes its own guard. -/
theorem slot (r : Release p q) (k : Head p) :
    ∀ {T P}, HasType bare loops.raw p T → Demand f g U p q T P →
      ∃ m b S V Q, Demand f g U (.J m b (.Var 0)) b S Q ∧
        HasType bare loops.raw (.J m b (.Var 0)) S ∧ HasType bare loops.raw b V := by
  induction r with
  | slot =>
    intro T P h d
    obtain ⟨_,t,_⟩ := h.invert
    cases t with | j _ _ _ bt => exact ⟨_,_,_,_,_,d,h,bt⟩
  | app r ih =>
    intro T P h d
    obtain ⟨_,t,c⟩ := h.invert
    cases k with | app k =>
      cases t with
      | freshApp => exact (noShiftRelease r _ rfl).elim
      | app ft at' => exact ih k ft (.app d at' c)
  | fst _ ih =>
    intro T P h d
    obtain ⟨_,t,c⟩ := h.invert
    cases k with | fst k => cases t with | fst pt => exact ih k pt (.fst d c)
  | snd _ ih =>
    intro T P h d
    obtain ⟨_,t,c⟩ := h.invert
    cases k with | snd k => cases t with | snd pt => exact ih k pt (.snd d c)
  | path _ ih =>
    intro T P h d
    obtain ⟨_,t,c⟩ := h.invert
    cases k with | j k =>
      cases t with | j pt j mt bt => exact ih k pt (.path d c fun _ wt => .j wt j mt bt)
  | target _ ih =>
    intro T P h d
    obtain ⟨_,t,c⟩ := h.invert
    cases k with | nat k =>
      cases t with
      | elimNat mt bt st pt => exact ih k pt (.target d c fun _ wt => .elimNat mt bt st wt)
  | packed | inner => cases k

end Demand

theorem InputFailure.slot {f g U} (h : InputFailure f g U) :
    ∃ m b S V Q, Demand f g U (.J m b (.Var 0)) b S Q ∧
      HasType bare loops.raw (.J m b (.Var 0)) S ∧ HasType bare loops.raw b V ∧
      (HasType bare loops.raw b S → ¬ Q b) ∧ ((∀ w, Q w) → InputFailure (.J m b (.Var 0)) b S) := by
  obtain ⟨m,b,S,_,_,d,t,bt⟩ := Demand.slot h.release h.head h.typed (.root h)
  have r : Release (.J m b (.Var 0)) b := .slot
  exact ⟨_,_,_,_,_,d,t,bt,fun u => d.least _ r.depth r.smaller u,
    fun pass => inputFailure r (.j .var) t fun w depth lt wt _ => d.least w depth lt wt (pass w)⟩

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
      | app ft a t least _ _ _ _ => exact .app (inputFailure r k ft least) a t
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

theorem exclude_of_no_critical {D : Signature} [Bare D] (ng : ∀ i, D.arity i = none)
    (exclude : ∀ f T, Obstruction f T → Critical f →
      (∀ g, Release f g → ReleaseBoundary f g T) → False) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) :=
  exclude_of_no_obstruction ng fun f T o => exclude f T o o.critical fun _ => o.boundary

theorem TypedSpine.frozen {p A} (spine : TypedSpine p A) : Frozen (erase oneLoop) p := by
  induction spine with
  | slot => exact .slot rfl
  | app _ _ _ ih => exact .app ih
  | fst _ _ ih => exact .fst ih
  | snd _ _ ih => exact .snd ih
  | path _ _ ih => exact .path ih
  | target _ _ ih => exact .target ih

/-- Separate the remaining ordinary contractions from failures at the
immediate input of a frozen frame. -/
theorem exclude_of_no_input_failure {D : Signature} [Bare D] (ng : ∀ i, D.arity i = none)
    (ordinary : ∀ f T g, Obstruction f T → Critical f → Step bare f g → False)
    (frozen : ∀ f T g, Obstruction f T → Critical f → ReleaseBoundary f g T →
      FrozenFailure f g → False) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) := by
  apply exclude_of_no_critical ng
  intro f T o cr boundary
  rcases o.2.2.2.2 with ⟨g,s⟩|⟨sp,_⟩
  · exact ordinary f T g o cr s
  obtain ⟨g,r⟩ := sp.frozen.release
  exact frozen f T g o cr (boundary g r) (o.frozenFailure r)

/-- Use the whole tested term as the bound. This retains the guards
of the outermost frame as well as those inside its input. -/
theorem Obstruction.slot {f T g} (o : Obstruction f T) (r : Release f g) :
    ∃ m b S V Q, Demand f g T (.J m b (.Var 0)) b S Q ∧
      HasType bare loops.raw (.J m b (.Var 0)) S ∧ HasType bare loops.raw b V ∧
      (HasType bare loops.raw b S → ¬ Q b) ∧
      ((∀ w, Q w) → InputFailure (.J m b (.Var 0)) b S) := by
  have h := inputFailure r (testedHead o.1 o.2.1 r.frozen) o.1
    (fun _ depth lt wt _ => o.2.2.2.1 _ _ (.inr ⟨depth,lt⟩) wt o.2.1)
  exact h.slot

/-- A sufficient local replacement problem for all frozen frames.
The replacement need not be the branch or even lie on the trace. -/
theorem exclude_of_slot_repair {D : Signature} [Bare D] (ng : ∀ i, D.arity i = none)
    (ordinary : ∀ f T g, Obstruction f T → Critical f → Step bare f g → False)
    (repair : ∀ f T g m b S V Q, Obstruction f T → Critical f → FrozenFailure f g →
      Demand f g T (.J m b (.Var 0)) b S Q →
      HasType bare loops.raw (.J m b (.Var 0)) S → HasType bare loops.raw b V →
      ∃ w, natDepth w ≤ natDepth (.J m b (.Var 0)) ∧ sizeOf w < sizeOf (Expr.J m b (.Var 0)) ∧
        HasType bare loops.raw w S ∧ Q w) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) := by
  apply exclude_of_no_input_failure ng ordinary
  intro f T g o cr _ frozen
  have r : Release f g := by
    cases frozen with
    | app h _ _ => exact .app h.release
    | fst h _ => exact .fst h.release
    | snd h _ => exact .snd h.release
    | path h _ _ => exact .path h.release
  obtain ⟨_,_,_,_,_,d,t,bt,_⟩ := o.slot r
  obtain ⟨w,depth,lt,wt,pass⟩ := repair _ _ _ _ _ _ _ _ o cr frozen d t bt
  exact d.least w depth lt wt pass

/-- The input has already been repaired at the very same type. Only
these three frames can still change the direct result type. -/
inductive DependentFrame : Expr → Expr → Expr → Expr → Expr → Prop where
  | snd : HasType bare loops.raw p (.Sigma A B) → HasType bare loops.raw w (.Sigma A B) →
      (B.subst [.Fst p] ≠ B.subst [.Fst w]) →
      DependentFrame (.Snd p) (.Snd q) (.Snd w) (B.subst [.Fst p]) (B.subst [.Fst w])
  | path : HasType bare loops.raw p (.Id A x y) → HasType bare loops.raw w (.Id A x y) →
      DependentFrame (.J m b p) (.J m b q) (.J m b w)
        (.App (.App m y) p) (.App (.App m y) w)
  | target : HasType bare loops.raw p .Nat →
      DependentFrame (.ElimNat m b s p) (.ElimNat m b s q) (.ElimNat m b s .Zero)
        (.App m p) (.App m .Zero)

/-- A local failure rules out *all* derivations for the replacement,
including ones using a different typing of the input. -/
structure FrameGap (f g U p q w S R T : Expr) (P : Expr → Prop) : Prop where
  demand : Demand f g U p q T P
  frame : DependentFrame p q w S R
  old : Direct bare loops.raw p S
  new : Direct bare loops.raw w R
  matched : TypeMatch bare loops.raw S T
  depth : natDepth w ≤ natDepth p
  smaller : sizeOf w < sizeOf p
  input : InputFailure p q T

def NoFrameGap (f g U : Expr) :=
  ∀ p q w S R T P, ¬ FrameGap f g U p q w S R T P

namespace FrameGap
variable {f g U p q w S R T : Expr} {P : Expr → Prop}

theorem failed (h : FrameGap f g U p q w S R T P) : ¬ HasType bare loops.raw w T :=
  fun t => h.input.least _ h.depth h.smaller t trivial

theorem noMatch (h : FrameGap f g U p q w S R T P) {V}
    (t : Direct bare loops.raw w V) : ¬ TypeMatch bare loops.raw V T :=
  fun c => h.failed (retype t c)

theorem changed (h : FrameGap f g U p q w S R T P) : S ≠ R := by
  rintro rfl
  exact h.noMatch h.new h.matched

/-- A typed computation to the old result suffices when the old
match is at the same universe or is literal equality. -/
theorem noBridge (h : FrameGap f g U p q w S R T P) {u}
    (bridge : Conv bare loops.raw (.Sort u) R S) :
    ¬ (S = T ∨ Conv bare loops.raw (.Sort u) S T) := by
  rintro (rfl | c)
  · exact h.failed (.change h.new bridge)
  · exact h.failed (.change h.new (bridge.trans c))

theorem noCommon (h : FrameGap f g U p q w S R T P) {u V}
    (r : Conv bare loops.raw (.Sort u) R V) (t : Conv bare loops.raw (.Sort u) T V) : False :=
  h.failed (.change h.new (r.trans t.symm))

end FrameGap

/-- Propagate an arbitrary replacement. At each dependent frame we
can restart from any typing of the rebuilt term. The induction proves
a contradiction, so it needs no decision procedure for typing. -/
theorem Demand.refute {f g U p q T P} (d : Demand f g U p q T P)
    (clear : NoFrameGap f g U) (pt : HasType bare loops.raw p T) :
    Release p q → Head p → LeastTyped p T := by
  induction d with
  | root h => exact fun _ _ => h.least
  | app _ at' c ih =>
    intro r k w depth lt wt _
    exact ih (retype (.app pt at') c) (.app r) (.app k) _ (by simp only [natDepth]; omega)
      (by simp only [Expr.App.sizeOf_spec]; omega) (retype (.app wt at') c) trivial
  | fst _ c ih =>
    intro r k w depth lt wt _
    exact ih (retype (.fst pt) c) (.fst r) (.fst k) (.Fst w) depth (by simp only [Expr.Fst.sizeOf_spec]; omega)
      (retype (.fst wt) c) trivial
  | @snd p _ _ _ A B parent c ih =>
    intro r k w depth lt wt _
    have l : sizeOf (Expr.Snd w) < sizeOf (Expr.Snd p) := by simp only [Expr.Snd.sizeOf_spec]; omega
    have least := ih (retype (.snd pt) c) (.snd r) (.snd k)
    have ne : B.subst [.Fst p] ≠ B.subst [.Fst w] := by
      intro e
      rw [e] at c
      exact least (.Snd w) depth l (retype (.snd wt) c) trivial
    exact clear _ _ _ _ _ _ _ ⟨parent,.snd pt wt ne,.snd pt,.snd wt,c,depth,l,
      inputFailure (.snd r) (.snd k) (retype (.snd pt) c) least⟩
  | path parent c lift ih =>
    intro r k w depth lt wt _
    have old := retype (lift _ pt) c
    have h := inputFailure (.path r) (.j k) old (ih old (.path r) (.j k))
    exact clear _ _ _ _ _ _ _ ⟨parent,.path pt wt,lift _ pt,lift _ wt,c,
      by simp only [natDepth]; omega,by simp only [Expr.J.sizeOf_spec]; omega,h⟩
  | target parent c lift ih =>
    intro r k _ _ _ _ _
    have old := retype (lift _ pt) c
    have h := inputFailure (.target r) (.nat k) old (ih old (.target r) (.nat k))
    have lt := r.zeroSmaller
    exact clear _ _ _ _ _ _ _ ⟨parent,.target pt,lift _ pt,lift _ (.direct .zero),c,
      by simp only [natDepth]; omega,by simp only [Expr.ElimNat.sizeOf_spec]; omega,h⟩

theorem Demand.failure {f g U p q T P} (d : Demand f g U p q T P)
    (clear : NoFrameGap f g U) (pt : HasType bare loops.raw p T)
    (r : Release p q) (k : Head p) : InputFailure p q T :=
  inputFailure r k pt (d.refute clear pt r k)

theorem InputFailure.slotFailure {f g U} (h : InputFailure f g U)
    (clear : NoFrameGap f g U) :
    ∃ m b S Q, Demand f g U (.J m b (.Var 0)) b S Q ∧
      InputFailure (.J m b (.Var 0)) b S := by
  obtain ⟨_,_,_,_,_,d,t,_⟩ := h.slot
  exact ⟨_,_,_,_,d,d.failure clear t .slot (.j .var)⟩


theorem MinimalTest.noAlternate {C b a A B U q S}
    (small : MinimalTest (.App (.Lam C b) a))
    (ft : HasType bare loops.raw (.Lam C b) (.Pi A B))
    (at' : HasType bare loops.raw a A) (t : LoopTest (B.subst [a]))
    (ut : HasType bare loops.raw a U)
    (vt : HasType bare (C :: loops.raw) (.Var 0) (U.shift 1 0)) (r : Rebuild U a b q S) :
    False :=
  small q S r.smaller (r.typed ut) (r.alternateFocus ft at' t ut vt)

theorem MinimalTest.noAnnotation {C b a A B q S}
    (small : MinimalTest (.App (.Lam C b) a))
    (ft : HasType bare loops.raw (.Lam C b) (.Pi A B))
    (at' : HasType bare loops.raw a A) (t : LoopTest (B.subst [a]))
    (r : Rebuild C a b q S) : ¬ HasType bare loops.raw a C :=
  fun ct => small q S r.smaller (r.typed ct) (r.annotationFocus ft at' t ct)

/-- Even when the argument was converted, its direct type cannot
reach the annotation in any universe. -/
theorem MinimalTest.annotationMismatch {C b a A B q S V}
    (small : MinimalTest (.App (.Lam C b) a))
    (ft : HasType bare loops.raw (.Lam C b) (.Pi A B))
    (at' : HasType bare loops.raw a A) (t : LoopTest (B.subst [a]))
    (r : Rebuild C a b q S) (v : Direct bare loops.raw a V) :
    ¬ TypeMatch bare loops.raw V C :=
  fun c => small.noAnnotation ft at' t r (retype v c)

theorem MinimalTest.convertedDomain {C b a A B q S V u}
    (small : MinimalTest (.App (.Lam C b) a))
    (ft : HasType bare loops.raw (.Lam C b) (.Pi A B))
    (at' : Direct bare loops.raw a V) (t : LoopTest (B.subst [a]))
    (r : Rebuild C a b q S) (v : Conv bare loops.raw (.Sort u) V A)
    (domain : Conv bare loops.raw (.Sort u) C A) : False :=
  small.noAnnotation ft (.change at' v) t r (.change at' (v.trans domain.symm))

/-- Contract the eta wrapper by transporting the original function
itself. This does not need any typing of the argument at C. -/
theorem MinimalTest.noEta {C f a A B V}
    (small : MinimalTest (.App (.Lam C (fresh f)) a))
    (at' : HasType bare loops.raw a A) (t : LoopTest (B.subst [a]))
    (v : Direct bare loops.raw f V) (c : TypeMatch bare loops.raw V (.Pi A B)) : False :=
  small _ _ (freshBetaSmaller _ _ _) (.direct (.app (retype v c) at')) t

theorem MinimalTest.noFreshEta {C f A B V G}
    (small : MinimalTest (fresh (.Lam C (fresh f))))
    (ctx : loops.raw = A :: G) (t : LoopTest B)
    (v : Direct bare G f V) (c : TypeMatch bare G V (.Pi A B)) : False := by
  have h : HasType bare G f (.Pi A B) := by
    rcases c with rfl | ⟨_,conv⟩
    · exact .direct v
    · exact .change v conv
  exact small _ _ (freshSmaller _ _) (ctx.symm ▸ HasType.direct (.freshApp h)) t


theorem InputFailure.noZero {p q T} (h : InputFailure p q T) :
    ¬ TypeMatch bare loops.raw .Nat T :=
  fun c => h.least _ (Nat.zero_le _) h.release.zeroSmaller (retype .zero c) trivial

theorem InputFailure.noVariable {m b T i} (h : InputFailure (.J m b (.Var 0)) b T)
    (bound : i ≤ 2) : ¬ HasType bare loops.raw (.Var i) T := by
  intro t
  apply h.least _ (Nat.zero_le _) _ t trivial
  simp only [Expr.J.sizeOf_spec,Expr.Var.sizeOf_spec,sizeOf_nat]
  have pos (x : Expr) : 0 < sizeOf x := by cases x <;> simp <;> omega
  have := pos m
  have := pos b
  omega

/-- The argument can vary freely if the result ignores the binder.
Both endpoints of the beta link must be typed at the same universe. -/
theorem constantBeta {A V x : Expr} {u}
    (t : HasType bare loops.raw (.App (.Lam A (V.shift 1 0)) x) (.Sort u))
    (v : HasType bare loops.raw V (.Sort u)) :
    Conv bare loops.raw (.Sort u) (.App (.Lam A (V.shift 1 0)) x) V := by
  apply Conv.single t v
  apply Edge.compute
  have s := Step.beta (D := bare) (A := A) (b := V.shift 1 0) (x := x)
  rwa [cancelBinder] at s

theorem constantMotive {A C V x p : Expr} {u}
    (t : HasType bare loops.raw
      (.App (.App (.Lam A ((Expr.Lam C (V.shift 1 0)).shift 1 0)) x) p) (.Sort u))
    (mid : HasType bare loops.raw (.App (.Lam C (V.shift 1 0)) p) (.Sort u))
    (v : HasType bare loops.raw V (.Sort u)) :
    Conv bare loops.raw (.Sort u)
      (.App (.App (.Lam A ((Expr.Lam C (V.shift 1 0)).shift 1 0)) x) p) V := by
  refine .link t (.compute (.appFn ?_)) (constantBeta mid v)
  have s := Step.beta (D := bare) (A := A) (b := (Expr.Lam C (V.shift 1 0)).shift 1 0) (x := x)
  rwa [cancelBinder] at s

/-- The direct branch type and slot demand cannot compute to a
common type by typed links in a single universe. -/
theorem InputFailure.noCommon {m b T S V u} (h : InputFailure (.J m b (.Var 0)) b T)
    (bt : Direct bare loops.raw b S) (s : Conv bare loops.raw (.Sort u) S V)
    (t : Conv bare loops.raw (.Sort u) T V) : False :=
  h.failed (.change bt (s.trans t.symm))

theorem InputFailure.noConstantMotive {m b T A C V x y a : Expr} {u}
    (h : InputFailure (.J m b (.Var 0)) b T)
    (eq : m = .Lam A ((Expr.Lam C (V.shift 1 0)).shift 1 0))
    (bt : Direct bare loops.raw b (.App (.App m x) a))
    (branch : HasType bare loops.raw (.App (.App m x) a) (.Sort u))
    (slot : HasType bare loops.raw (.App (.App m y) (.Var 0)) (.Sort u))
    (left : HasType bare loops.raw (.App (.Lam C (V.shift 1 0)) a) (.Sort u))
    (right : HasType bare loops.raw (.App (.Lam C (V.shift 1 0)) (.Var 0)) (.Sort u))
    (v : HasType bare loops.raw V (.Sort u))
    (c : Conv bare loops.raw (.Sort u) (.App (.App m y) (.Var 0)) T) : False := by
  subst m
  exact h.noCommon bt (constantMotive branch left v) (c.symm.trans (constantMotive slot right v))

/-- Start below the outermost frame, whose result match has already
been discharged by the semantic test. -/
theorem FrozenFailure.input {f g} (h : FrozenFailure f g) :
    ∃ p q U, sizeOf p < sizeOf f ∧ natDepth p ≤ natDepth f ∧ InputFailure p q U := by
  cases h with
  | app h _ _ | fst h _ | snd h _ | path h _ _ =>
    refine ⟨_,_,_,?_,?_,h⟩ <;>
      simp only [Expr.App.sizeOf_spec,Expr.Fst.sizeOf_spec,Expr.Snd.sizeOf_spec,
        Expr.J.sizeOf_spec,natDepth] <;> omega

theorem exclude_of_local_gaps {D : Signature} [Bare D] (ng : ∀ i, D.arity i = none)
    (ordinary : ∀ f T g, Obstruction f T → Critical f → Step bare f g → False)
    (frames : ∀ f T g p q U, Obstruction f T → Critical f → FrozenFailure f g →
      sizeOf p < sizeOf f → natDepth p ≤ natDepth f → InputFailure p q U → NoFrameGap p q U)
    (slot : ∀ f T g p q U m b S Q, Obstruction f T → Critical f → FrozenFailure f g →
      sizeOf p < sizeOf f → natDepth p ≤ natDepth f → InputFailure p q U →
      Demand p q U (.J m b (.Var 0)) b S Q → InputFailure (.J m b (.Var 0)) b S → False) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) := by
  apply exclude_of_no_input_failure ng ordinary
  intro f T g o cr _ fr
  obtain ⟨p,q,U,lt,depth,h⟩ := fr.input
  obtain ⟨_,_,_,_,d,k⟩ := h.slotFailure (frames _ _ _ _ _ _ o cr fr lt depth h)
  exact slot _ _ _ _ _ _ _ _ _ _ o cr fr lt depth h d k


/-- Branch descent can precede any route, including a nested beta
descent under a projection. -/
theorem JBranches.route {f g p} (j : JBranches f g) (r : LoopRoute p g) :
    LoopRoute p f := by
  induction j with
  | slot => exact .slot r
  | refl h => exact .path h r
  | trans _ _ left right => exact left (right r)

theorem FocusedBelow.noRoute {p f q} (h : FocusedBelow p f q) :
    ¬ LoopRoute p q := by
  obtain ⟨_,_,u,t⟩ := h
  exact noLoopRoute (.direct u) t

/-- Neither a syntactic Sigma match on the branch nor a typing
of the released projection is needed. -/
theorem Obstruction.noFstRoute {p q T} (o : Obstruction (.Fst p) T)
    (j : JBranches p q) : ¬ LoopRoute (.domain .root) q :=
  (o.fstBelow j).noRoute

theorem Obstruction.noSndRoute {p q T} (o : Obstruction (.Snd p) T)
    (n : LoopNeutral p) (j : JBranches p q) : ¬ LoopRoute (.fiber .root) q :=
  (o.sndBelow n j).noRoute

/-- Sampling a neutral argument also dispenses with retyping that
argument at the domain of a lambda reached after the release. -/
theorem Obstruction.noAppRoute {f a q T} (o : Obstruction (.App f a) T)
    (n : LoopNeutral a) (nv : LoopNonVar a) (j : JBranches f q) :
    ¬ LoopRoute (.fiber .root) q := by
  obtain ⟨_,v,t,_⟩ := o.appBranch n nv j
  exact noLoopRoute (.direct v) t

/-- A neutral release spine is rooted at the loop. -/
theorem Release.routeHead {f g} (r : Release f g) (h : Head f) : RouteHead f := by
  induction r with
  | slot => exact .j .loop
  | app _ ih => cases h with | app k => exact .app (ih k)
  | fst _ ih => cases h with | fst k => exact .fst (ih k)
  | snd _ ih => cases h with | snd k => exact .snd (ih k)
  | path _ ih => cases h with | j k => exact .j (ih k)
  | target _ ih => cases h with | nat k => exact .nat (ih k)
  | packed | inner => cases h

/-- Local obligations along a tested input. Each clause can use the
accumulated guards P. Projections have no clause, even for a dependent
second projection. At a Nat frame only the zero branch is needed. -/
structure DemandCover (f g U : Expr) : Prop where
  slot : ∀ {m b T P probe}, Demand f g U (.J m b (.Var 0)) b T P →
    FocusTest probe T → LoopRoute probe b
  app : ∀ {p q a T P probe}, Demand f g U (.App p a) (.App q a) T P →
    FocusTest probe T → LoopNeutral a ∧ LoopNonVar a
  path : ∀ {m b p q A x y T P probe}, Demand f g U (.J m b p) (.J m b q) T P →
    HasType bare loops.raw p (.Id A x y) → TypeMatch bare loops.raw (.App (.App m y) p) T →
    FocusTest probe T → LoopRelated A x y ∧ LoopRoute probe b
  target : ∀ {m b s p q T P probe},
    Demand f g U (.ElimNat m b s p) (.ElimNat m b s q) T P →
    FocusTest probe T → LoopRoute probe b

theorem Demand.reject {f g U p q} (cover : DemandCover f g U)
    (r : Release p q) (k : Head p) :
    ∀ {T P probe}, HasType bare loops.raw p T → Demand f g U p q T P →
      FocusTest probe T → False := by
  induction r with
  | slot =>
    intro T P probe h d t
    exact noLoopRoute h t (.slot (cover.slot d t))
  | app r ih =>
    intro T P probe h d t
    obtain ⟨n,v⟩ := cover.app d t
    obtain ⟨_,u,c⟩ := h.invert
    cases k with | app k =>
      cases u with
      | freshApp => exact (noShiftRelease r _ rfl).elim
      | app ft at' =>
        exact ih k ft (.app d at' c) (appFocus ft n v (directFocusTest c t))
  | fst _ ih =>
    intro T P probe h d t
    obtain ⟨_,u,c⟩ := h.invert
    cases k with | fst k =>
      cases u with | fst pt => exact ih k pt (.fst d c) (fstFocus pt (directFocusTest c t))
  | snd r ih =>
    intro T P probe h d t
    obtain ⟨_,u,c⟩ := h.invert
    cases k with | snd k =>
      cases u with
      | snd pt =>
        have n := (frozenNeutral r.frozen k).1
        exact ih k pt (.snd d c) (sndFocus pt n (directFocusTest c t))
  | path r _ =>
    intro T P probe h d t
    obtain ⟨_,u,c⟩ := h.invert
    cases k with | j k =>
      cases u with
      | j pt j mt bt =>
        obtain ⟨rel,route⟩ := cover.path d pt c t
        rcases testedJ pt j mt c t with v|⟨_,v⟩
        · exact noLoopRoute bt v route
        · exact noLoopRoute bt (v (frozenNeutral r.frozen k).2 rel) route
  | target r _ =>
    intro T P probe h d t
    cases k with | nat k =>
      exact natRoute h t (.stuck (r.routeHead k)) (cover.target d t)
  | packed | inner => cases k

theorem InputFailure.noCover {f g U probe} (h : InputFailure f g U)
    (t : FocusTest probe U) : ¬ DemandCover f g U :=
  fun c => Demand.reject c h.release h.head h.typed (.root h) t

theorem InputFailure.noFstCover {f g A B} (h : InputFailure f g (.Sigma A B))
    (t : LoopTest A) : ¬ DemandCover f g (.Sigma A B) :=
  h.noCover (fstFocus h.typed t)

theorem InputFailure.noSndCover {f g A B} (h : InputFailure f g (.Sigma A B))
    (t : LoopTest (B.subst [.Fst f])) : ¬ DemandCover f g (.Sigma A B) :=
  h.noCover (sndFocus h.typed (frozenNeutral h.release.frozen h.head).1 t)

theorem InputFailure.noAppCover {f g A B a} (h : InputFailure f g (.Pi A B))
    (t : LoopTest (B.subst [a])) (n : LoopNeutral a) (v : LoopNonVar a) :
    ¬ DemandCover f g (.Pi A B) :=
  h.noCover (appFocus h.typed n v t)

/-- After covering tested demands, only ordinary steps, applications
without a usable sample and unrelated outer J endpoints remain. -/
theorem exclude_of_demand_cover {D : Signature} [Bare D] (ng : ∀ i, D.arity i = none)
    (ordinary : ∀ f T g, Obstruction f T → Critical f → Step bare f g → False)
    (cover : ∀ f T g p q U probe, Obstruction f T → FrozenFailure f g →
      InputFailure p q U → FocusTest probe U → DemandCover p q U)
    (app : ∀ p q a T A B, Obstruction (.App p a) T → InputFailure p q (.Pi A B) →
      HasType bare loops.raw a A → LoopTest (B.subst [a]) →
      (LoopNeutral a → LoopNonVar a → False) → False)
    (path : ∀ m b p q T A x y, Obstruction (.J m b p) T → InputFailure p q (.Id A x y) →
      (¬ LoopRelated A x y) → (¬ LoopTest (.Id A x y)) → False) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) := by
  apply exclude_of_no_input_failure ng ordinary
  intro f T g o _ _ fr
  have reject {p q U probe} (h : InputFailure p q U) (t : FocusTest probe U) : False :=
    h.noCover t (cover _ _ _ _ _ _ _ o fr h t)
  cases fr with
  | fst h t => exact reject h (fstFocus h.typed t)
  | snd h t => exact reject h (sndFocus h.typed (frozenNeutral h.release.frozen h.head).1 t)
  | app h a t =>
    exact app _ _ _ _ _ _ o h a t fun n v => reject h (appFocus h.typed n v t)
  | path h u v => exact path _ _ _ _ _ _ _ _ o h u v

/-- It suffices to cover the remaining ordinary and frozen cases by
routes. Neither premise requires preservation of typing by reduction. -/
theorem exclude_of_routes {D : Signature} [Bare D] (ng : ∀ i, D.arity i = none)
    (ordinary : ∀ f T g, Obstruction f T → Critical f → Step bare f g → LoopRoute .root f)
    (frozen : ∀ f T g, Obstruction f T → Critical f → ReleaseBoundary f g T →
      FrozenFailure f g → LoopRoute .root f) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) := by
  apply exclude_of_no_input_failure ng
  · intro f T g o c s
    exact noLoopRoute o.1 o.2.1 (ordinary f T g o c s)
  · intro f T g o c b h
    exact noLoopRoute o.1 o.2.1 (frozen f T g o c b h)

/-- Any sampled fiber suffices, even if the actual argument is canonical.
The sample need not itself be typable in the loop context. -/
def SampleGap (probe : Probe) (B a : Expr) :=
  FocusTest probe (B.subst [a]) ∧
  ∀ z, LoopNeutral z → LoopNonVar z → ¬ FocusTest probe (B.subst [z])

theorem SampleGap.noMatch {probe B a} (h : SampleGap probe B a) {z}
    (n : LoopNeutral z) (v : LoopNonVar z) :
    ¬ TypeMatch bare loops.raw (B.subst [z]) (B.subst [a]) :=
  fun c => h.2 z n v (directFocusTest c h.1)

theorem SampleGap.dependent {probe B a} (h : SampleGap probe B a) (C : Expr) :
    B ≠ C.shift 1 0 := by
  rintro rfl
  have t := h.1
  rw [cancelBinder] at t
  apply h.2 (.ElimEmpty .Nat .Zero) Head.empty.neutral
  · intro i w
    cases whnf_unique (.done Head.empty.stop) w
  · rwa [cancelBinder]

/-- A branch can return to the root test without a complete route.
Nat recursion may choose its iteration after the typing is inspected. -/
inductive FocusExit : Probe → Expr → Prop where
  | root : FocusExit .root q
  | route : LoopRoute p q → FocusExit p q
  | branch : JBranches q r → FocusExit p r → FocusExit p q
  | fst : FocusExit (.domain p) q → FocusExit p (.Fst q)
  | snd : LoopNeutral q → FocusExit (.fiber p) q → FocusExit p (.Snd q)
  | sndPair : FocusExit p b → FocusExit p (.Snd (.Pair P a b))
  | app : LoopNeutral a → LoopNonVar a → FocusExit (.fiber p) q → FocusExit p (.App q a)
  | first : FocusExit p a → FocusExit (.domain p) (.Pair P a b)
  | second : FocusExit p b → FocusExit (.fiber p) (.Pair P a b)
  | beta : a ≠ .Var 0 →
      (∀ A B, HasType bare loops.raw (.Lam C b) (.Pi A B) → HasType bare loops.raw a A →
        ∃ S, Rebuild A a b q S) → FocusExit p q → FocusExit p (.App (.Lam C b) a)
  | nat : (∀ n, FocusExit p (iterateNat s b n)) → FocusExit p (.ElimNat m b s q)
  | path : LoopNonVar q →
      (∀ A x y, HasType bare loops.raw q (.Id A x y) → LoopRelated A x y) →
      FocusExit p b → FocusExit p (.J m b q)

theorem FocusedBelow.noExit {p f q} (h : FocusedBelow p f q) (small : MinimalTest f) :
    ¬ FocusExit p q := by
  intro e
  induction e with
  | root =>
    obtain ⟨s,_,t,d⟩ := h
    exact small _ _ s (.direct t) d
  | route r => exact h.noRoute r
  | branch j _ ih => exact ih (h.branch j)
  | fst _ ih => exact ih h.fst
  | snd n _ ih => exact ih (h.snd n)
  | sndPair _ ih => exact ih h.sndRedex
  | app n v _ ih => exact ih (h.app n v)
  | first _ ih => exact ih h.first
  | second _ ih => exact ih h.second
  | beta ne build _ ih =>
    obtain ⟨_,_,ft,at',next⟩ := h.beta ne
    obtain ⟨S,r⟩ := build _ _ ft at'
    exact ih (next _ S r)
  | nat _ ih =>
    obtain ⟨n,t⟩ := h.nat
    exact ih n t
  | path nv rel _ ih =>
    rcases h.pathCases with t|⟨_,_,_,u,_,k⟩
    · exact ih t
    · exact ih (k nv (rel _ _ _ u))

theorem Demand.bounds {f g U p q T P} (d : Demand f g U p q T P) :
    natDepth p ≤ natDepth f ∧ sizeOf p ≤ sizeOf f := by
  induction d with
  | root => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | app | fst | snd | path | target =>
    simp only [natDepth, Expr.App.sizeOf_spec, Expr.Fst.sizeOf_spec, Expr.Snd.sizeOf_spec,
      Expr.J.sizeOf_spec, Expr.ElimNat.sizeOf_spec] at *
    constructor <;> omega

/-- Extract a component from a computed binder without converting the
selected term to that binder. A separate term can realize this test. -/
inductive Component : Probe → Expr → Probe → Expr → Prop where
  | domain : (Whnf bare S (.Pi A B) ∨ Whnf bare S (.Sigma A B)) →
      Component (.domain j) S j A
  | sample : (Whnf bare S (.Pi A B) ∨ Whnf bare S (.Sigma A B)) →
      Component (.fiber j) S j (B.subst [.ElimEmpty .Nat .Zero])
  | fiber : (Whnf bare S (.Pi A B) ∨ Whnf bare S (.Sigma A B)) →
      HasType bare loops.raw a A → Component (.fiber j) S j (B.subst [a])
  | raw : (Whnf bare S (.Pi A B) ∨ Whnf bare S (.Sigma A B)) →
      Component (.fiber j) S j (B.subst [a])
  | map : LoopMap i S U → Component i U j T → Component i S j T
  | trans : Component i S k U → Component k U j T → Component i S j T

/-- Follow several exposed binders without typing the intermediate
components. Only the final replacement needs a typing derivation. -/
theorem Component.follow {i S j T} (c : Component i S j T) (t : LoopTrace i S) :
    LoopTrace j T := by
  induction c with
  | map l _ ih => exact ih (l.trace t)
  | trans _ _ first second => exact second (first t)
  | domain w =>
    rcases w with w|w
    all_goals
      have k := ((Joins.ofWhnf w (.done (by intro _ s; cases s))).loopMap _).trace t
      obtain ⟨_,_,v|v,r⟩ := k
      all_goals cases whnf_unique (.done (by intro _ s; cases s)) v
      exact r
  | sample w | fiber w _ | raw w =>
    apply LoopTrace.allFibers
    unfold LoopTrace
    rw [Raw.inst_subst, ← Raw.inst_body]
    rcases w with w|w
    all_goals
      have k := ((Joins.ofWhnf w (.done (by intro _ s; cases s))).loopMap _).trace t
      obtain ⟨_,_,v|v,r⟩ := k
      all_goals cases whnf_unique (.done (by intro _ s; cases s)) v
      exact r

theorem Component.trace {i S j T} (c : Component i S j T) (t : FocusTest i S) :
    LoopTrace j T := c.follow t.trace

/-- Consume any prefix of the probe using new typed frames. A fiber can
be realized by either a second projection or an application. -/
inductive Replug : Probe → Expr → Expr → Probe → Expr → Expr → Prop where
  | done : Replug i b S i b S
  | fst : TypeMatch bare loops.raw S (.Sigma A B) → Replug i (.Fst b) A j w V →
      Replug (.domain i) b S j w V
  | snd : TypeMatch bare loops.raw S (.Sigma A B) →
      Replug i (.Snd b) (B.subst [.Fst b]) j w V → Replug (.fiber i) b S j w V
  | app : TypeMatch bare loops.raw S (.Pi A B) → HasType bare loops.raw a A →
      Replug i (.App b a) (B.subst [a]) j w V → Replug (.fiber i) b S j w V
  | component : Component i S k T → LoopMap k T W → TypeMatch bare loops.raw U W → Direct bare loops.raw a U →
      Replug k a U j w V → Replug i b S j w V

theorem Replug.transfer {i b S j w V} (r : Replug i b S j w V)
    (h : Direct bare loops.raw b S) (t : FocusTest i S) :
    Direct bare loops.raw w V ∧ FocusTest j V := by
  induction r with
  | done => exact ⟨h,t⟩
  | component c r m v _ ih => exact ih v (directFocusTest m ((r.trace (c.trace t)).focus (retype v m)))
  | fst c _ ih => exact ih (.fst (retype h c)) (t.sigmaDomain c)
  | snd c _ ih =>
    have u := retype h c
    exact ih (.snd u) (t.sigmaFiber c (.direct (.fst u)))
  | app c a _ ih => exact ih (.app (retype h c) a) (t.piFiber c a)

theorem MinimalTest.noReplug {f i b S j w V} (small : MinimalTest f)
    (h : Direct bare loops.raw b S) (t : FocusTest i S)
    (r : Replug i b S j w V) (s : Smaller w f) : ¬ FocusExit j w := by
  obtain ⟨v,d⟩ := r.transfer h t
  exact FocusedBelow.noExit ⟨s,_,v,d⟩ small

/-- A tested branch has to escape both the accumulated typing guards
and every return to the root test below the original bound. -/
structure BranchGap (f b T : Expr) (P : Expr → Prop) (probe : Probe) : Prop where
  below : FocusedBelow probe f b
  room : sizeOf b + 1 < sizeOf f
  mismatch : HasType bare loops.raw b T → ¬ P b
  stuck : ∀ {S j w V}, Direct bare loops.raw b S → FocusTest probe S →
    Replug probe b S j w V → Smaller w f → ¬ FocusExit j w

theorem BranchGap.blocked {f b T P probe} (gap : BranchGap f b T P probe) :
    ¬ FocusExit probe b := by
  obtain ⟨s,_,v,d⟩ := gap.below
  exact gap.stuck v d .done s

/-- A single pending projection always fits, even at equal Nat depth. -/
theorem BranchGap.noSigma {f b T P i} (gap : BranchGap f b T P i)
    (one : i = .domain .root ∨ i = .fiber .root) :
    ∃ S, Direct bare loops.raw b S ∧ FocusTest i S ∧
      ∀ A B, ¬ TypeMatch bare loops.raw S (.Sigma A B) := by
  obtain ⟨s,_,v,d⟩ := gap.below
  refine ⟨_,v,d,?_⟩
  intro A B c
  have le : natDepth b ≤ natDepth f := by
    rcases s with l|⟨l,_⟩
    · exact Nat.le_of_lt l
    · exact l
  have room := gap.room
  rcases one with rfl|rfl
  · exact gap.stuck v d (.fst c .done)
      (.inr ⟨le,by simp only [Expr.Fst.sizeOf_spec]; omega⟩) .root
  · exact gap.stuck v d (.snd c .done)
      (.inr ⟨le,by simp only [Expr.Snd.sizeOf_spec]; omega⟩) .root

theorem Demand.branchGap {f g U p q T P probe b V} (d : Demand f g U p q T P)
    (small : MinimalTest f) (le : natDepth b ≤ natDepth p) (lt : sizeOf b + 1 < sizeOf p)
    (h : HasType bare loops.raw b V) (t : FocusTest probe V) : BranchGap f b T P probe := by
  have strict := Nat.lt_trans (Nat.lt_succ_self _) lt
  have below : FocusedBelow probe f b :=
    ⟨.inr ⟨Nat.le_trans le d.bounds.1,Nat.lt_of_lt_of_le strict d.bounds.2⟩,directFocus h t⟩
  exact ⟨below,Nat.lt_of_lt_of_le lt d.bounds.2,
    d.least b le strict,fun h t r s => small.noReplug h t r s⟩

/-- Only projections and sampled applications precede the first branch
or failed sample. Record exactly which probe arrived at that frame. -/
inductive TestedDemand (f g U : Expr) : Expr → Expr → Expr → (Expr → Prop) → Probe → Prop where
  | root : InputFailure f g U → LoopTest U → TestedDemand f g U f g U (fun _ => True) .root
  | app : TestedDemand f g U (.App p a) (.App q a) T P i →
      HasType bare loops.raw a A → TypeMatch bare loops.raw (B.subst [a]) T →
      FocusTest (.fiber i) (.Pi A B) →
      TestedDemand f g U p q (.Pi A B) (fun w => P (.App w a)) (.fiber i)
  | fst : TestedDemand f g U (.Fst p) (.Fst q) T P i → TypeMatch bare loops.raw A T →
      FocusTest (.domain i) (.Sigma A B) →
      TestedDemand f g U p q (.Sigma A B) (fun w => P (.Fst w)) (.domain i)
  | snd : TestedDemand f g U (.Snd p) (.Snd q) T P i →
      TypeMatch bare loops.raw (B.subst [.Fst p]) T → FocusTest (.fiber i) (.Sigma A B) →
      TestedDemand f g U p q (.Sigma A B)
        (fun w => TypeMatch bare loops.raw (B.subst [.Fst w]) T ∧ P (.Snd w)) (.fiber i)

theorem TestedDemand.demand {f g U p q T P i} (d : TestedDemand f g U p q T P i) :
    Demand f g U p q T P := by
  induction d with
  | root h _ => exact .root h
  | app _ a c _ ih => exact .app ih a c
  | fst _ c _ ih => exact .fst ih c
  | snd _ c _ ih => exact .snd ih c

theorem TestedDemand.test {f g U p q T P i} (d : TestedDemand f g U p q T P i) :
    FocusTest i T := by
  cases d <;> assumption

/-- The outer frame and all inner frames use the same demand. The
application and path cases record failure of the *next* test. -/
inductive DemandGap (f g U : Expr) : Prop where
  | app : TestedDemand f g U (.App p a) (.App q a) T P i →
      HasType bare loops.raw p (.Pi A B) → Release p q → Head p →
      HasType bare loops.raw a A → TypeMatch bare loops.raw (B.subst [a]) T →
      SampleGap i B a →
      (¬ FocusTest (.fiber i) (.Pi A B)) → DemandGap f g U
  | path : TestedDemand f g U (.J m b p) (.J m b q) T P i →
      HasType bare loops.raw p (.Id A x y) → Release p q → Head p →
      JScope loops.raw A x H → HasType bare H (fresh (fresh m)) (.Sort v) →
      TypeMatch bare loops.raw (.App (.App m y) p) T →
      HasType bare loops.raw b (.App (.App m x) (.Refl A x)) →
      (¬ FocusTest i (.App (.App m x) (.Refl A x))) →
      (¬ LoopRelated A x y) → (¬ LoopTest (.Id A x y)) → DemandGap f g U
  | jBranch : TestedDemand f g U (.J m b p) r T P i →
      HasType bare loops.raw (.J m b p) T → Release (.J m b p) r → Head p →
      BranchGap f b T P i → DemandGap f g U
  | base : TestedDemand f g U (.ElimNat m b s p) (.ElimNat m b s q) T P i →
      HasType bare loops.raw (.ElimNat m b s p) T → Release p q → Head p →
      BranchGap f b T P i → DemandGap f g U

/-- Descent uses a continuation so that a failed test never has to be
decided. In particular the path case first tries the branch itself. -/
theorem Demand.rejectGap {f g U p q} (small : MinimalTest f) (clear : ¬ DemandGap f g U)
    (r : Release p q) (k : Head p) :
    ∀ {T P probe}, HasType bare loops.raw p T → TestedDemand f g U p q T P probe → False := by
  induction r with
  | slot =>
    intro T P probe h d
    have t := d.test
    obtain ⟨_,bt,v⟩ := slotFocus h t
    exact clear (.jBranch d h .slot .var (d.demand.branchGap small (by simp only [natDepth]; omega)
      (by simp only [Expr.J.sizeOf_spec, Expr.Var.sizeOf_spec]; omega) bt v))
  | app r ih =>
    intro T P probe h d
    have t := d.test
    obtain ⟨_,u,c⟩ := h.invert
    cases k with | app k =>
      cases u with
      | freshApp => exact (noShiftRelease r _ rfl).elim
      | app ft at' =>
        have no := fun v => ih k ft (.app d at' c v)
        exact clear (.app d ft r k at' c
          ⟨directFocusTest c t,fun _ n v test => no (appFocus ft n v test)⟩ no)
  | fst _ ih =>
    intro T P probe h d
    have t := d.test
    obtain ⟨_,u,c⟩ := h.invert
    cases k with | fst k =>
      cases u with | fst pt => exact ih k pt (.fst d c (fstFocus pt (directFocusTest c t)))
  | snd r ih =>
    intro T P probe h d
    have t := d.test
    obtain ⟨_,u,c⟩ := h.invert
    cases k with | snd k =>
      cases u with
      | snd pt =>
        exact ih k pt (.snd d c (sndFocus pt (frozenNeutral r.frozen k).1 (directFocusTest c t)))
  | path r _ =>
    intro T P probe h d
    have t := d.test
    obtain ⟨_,u,c⟩ := h.invert
    cases k with | j k =>
      cases u with
      | j pt j mt bt =>
        have no := fun v => clear (.jBranch d h (.path r) k (d.demand.branchGap small
          (by simp only [natDepth]; omega) (by have lt := r.smaller; simp only [Expr.J.sizeOf_spec]; omega) bt v))
        rcases testedJ pt j mt c t with v|⟨_,v⟩
        · exact no v
        have sub := (Demand.path d.demand c (fun _ wt => .j wt j mt bt)).bounds
        exact clear (.path d pt r k j mt c bt no (fun rel => no (v (frozenNeutral r.frozen k).2 rel))
          (small _ _ (.inr ⟨sub.1, Nat.lt_of_lt_of_le
            (by simp only [Expr.J.sizeOf_spec]; omega) d.demand.bounds.2⟩) pt))
  | target r _ =>
    intro T P probe h d
    have t := d.test
    cases k with | nat k =>
      rcases testedNatFocus h t with ⟨_,l⟩|⟨bt,v⟩
      · cases Number.unique (Neutral.number (frozenNeutral r.frozen k).1) l
      exact clear (.base d h r k (d.demand.branchGap small (by simp only [natDepth]; omega)
        (by have lt := r.smaller; simp only [Expr.ElimNat.sizeOf_spec]; omega) bt v))
  | packed | inner => cases k

theorem Obstruction.demandGap {f T g} (o : Obstruction f T) (r : Release f g) :
    ¬ ¬ DemandGap f g T := by
  intro clear
  have small := o.2.2.2.1
  have k := testedHead o.1 o.2.1 r.frozen
  have h := inputFailure r k o.1
    (fun _ depth lt wt _ => small _ _ (.inr ⟨depth,lt⟩) wt o.2.1)
  exact Demand.rejectGap small clear r k o.1 (.root h o.2.1)

theorem exclude_of_demand_gaps {D : Signature} [Bare D] (ng : ∀ i, D.arity i = none)
    (ordinary : ∀ f T g, Obstruction f T → Critical f → Step bare f g → False)
    (gaps : ∀ f T g, Obstruction f T → FrozenFailure f g → ¬ DemandGap f g T) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) := by
  apply exclude_of_no_input_failure ng ordinary
  intro f T g o _ _ fr
  apply o.demandGap _ (gaps f T g o fr)
  cases fr with
  | fst h _ => exact .fst h.release
  | snd h _ => exact .snd h.release
  | app h _ _ => exact .app h.release
  | path h _ _ => exact .path h.release

/-- One unit of size per remaining projection. Applications can spend
additional space, or use the strict decrease in Nat depth. -/
def Probe.cost : Probe → Nat
  | .root => 0
  | .domain i | .fiber i => i.cost + 1

theorem Component.decreases {i S j T} (c : Component i S j T) : j.cost < i.cost := by
  induction c with
  | map _ _ ih => exact ih
  | trans _ _ l r => exact Nat.lt_trans r l
  | _ => exact Nat.lt_succ_self _

/-- The actual prefix from the obstruction, including the typing of
each argument and the test that licenses each descent. -/
inductive Within (f : Expr) : Probe → Expr → Prop where
  | root : Within f .root f
  | app : Within f i (.App p a) → HasType bare loops.raw a A →
      FocusTest (.fiber i) (.Pi A B) → Within f (.fiber i) p
  | fst : Within f i (.Fst p) → FocusTest (.domain i) (.Sigma A B) → Within f (.domain i) p
  | snd : Within f i (.Snd p) → FocusTest (.fiber i) (.Sigma A B) → Within f (.fiber i) p

theorem Within.bounds {f i p} (r : Within f i p) :
    natDepth p ≤ natDepth f ∧ sizeOf p + i.cost ≤ sizeOf f := by
  induction r with
  | root => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | app _ _ _ ih | fst _ _ ih | snd _ _ ih =>
    obtain ⟨l,s⟩ := ih
    simp only [natDepth,Expr.App.sizeOf_spec,Expr.Fst.sizeOf_spec,Expr.Snd.sizeOf_spec] at l s
    rw [Probe.cost]
    constructor <;> omega

def Room (f : Expr) (i : Probe) (b : Expr) :=
  natDepth b < natDepth f ∨ (natDepth b ≤ natDepth f ∧ sizeOf b + i.cost < sizeOf f)

theorem Within.sub {f i p q} (h : Within f i p) (le : natDepth q ≤ natDepth p)
    (lt : sizeOf q < sizeOf p) : Room f i q :=
  .inr ⟨Nat.le_trans le h.bounds.1,Nat.lt_of_lt_of_le (Nat.add_lt_add_right lt _) h.bounds.2⟩

theorem Within.smaller {f i p q} (r : Within f i p) (s : Smaller q p) :
    Room f i q := by
  rcases s with l|⟨d,h⟩
  · exact .inl (Nat.lt_of_lt_of_le l r.bounds.1)
  · exact r.sub d h

theorem TestedDemand.within {f g T p q S P i} (d : TestedDemand f g T p q S P i) :
    Within f i p := by
  induction d with
  | root => exact .root
  | app _ a _ t ih => exact .app ih a t
  | fst _ _ t ih => exact .fst ih t
  | snd _ _ t ih => exact .snd ih t

/-- Even after changing the projections and arguments, the next
projection is impossible, and a fiber cannot afford any typed argument. -/
structure Frontier (f : Expr) (i : Probe) (w S : Expr) : Prop where
  room : Room f i w
  typed : Direct bare loops.raw w S
  tested : FocusTest i S
  blocked : ¬ FocusExit i w
  missing : ∀ j T U a, Component i S j T → LoopMap j T U →
    HasType bare loops.raw a U → ¬ Room f j a
  sigma : ∀ A B, ¬ TypeMatch bare loops.raw S (.Sigma A B)
  pi : ∀ j A B a, i = .fiber j → TypeMatch bare loops.raw S (.Pi A B) →
    HasType bare loops.raw a A → ¬ Room f j (.App w a)

theorem Room.smaller {f i b} (r : Room f i b) : Smaller b f := by
  rcases r with l|⟨l,s⟩
  · exact .inl l
  · exact .inr ⟨l,by omega⟩

theorem MinimalTest.frontier {f i b S} (small : MinimalTest f) (r : Room f i b)
    (v : Direct bare loops.raw b S) (t : FocusTest i S)
    (clear : ∀ j w V, Replug i b S j w V → Frontier f j w V → False) : False := by
  suffices ∀ n, ∀ {k : Probe} {x U}, k.cost < n → Room f k x → Direct bare loops.raw x U →
      FocusTest k U → (∀ j w V, Replug k x U j w V → Frontier f j w V → False) → False from
    this _ (Nat.lt_succ_self _) r v t clear
  intro n
  induction n with
  | zero => intro k x U lt; omega
  | succ n ih =>
    intro i b S lt r v t clear
    have missing : ∀ j T U a, Component i S j T → LoopMap j T U →
        HasType bare loops.raw a U → ¬ Room f j a := by
      intro j T U a c l h room
      have test := (l.trace (c.trace t)).focus h
      obtain ⟨_,d,m⟩ := h.invert
      exact ih (Nat.lt_of_lt_of_le c.decreases (Nat.le_of_lt_succ lt)) room d
        (directFocusTest m test) (fun _ _ _ u => clear _ _ _ (.component c l m d u))
    cases i with
    | root => exact small _ _ r.smaller (.direct v) t
    | domain i =>
      apply clear _ _ _ .done
      rw [Probe.cost] at lt
      refine ⟨r,v,t,small.noReplug v t .done r.smaller,missing,?_,by intros; contradiction⟩
      intro A B c
      have room : Room f i (.Fst b) := by
        rcases r with l|⟨l,s⟩
        · exact .inl l
        · rw [Probe.cost] at s
          exact .inr ⟨l,by simp only [Expr.Fst.sizeOf_spec]; omega⟩
      exact ih (by omega) room (.fst (retype v c)) (t.sigmaDomain c)
        (fun _ _ _ u => clear _ _ _ (.fst c u))
    | fiber i =>
      apply clear _ _ _ .done
      rw [Probe.cost] at lt
      refine ⟨r,v,t,small.noReplug v t .done r.smaller,missing,?_,?_⟩
      · intro A B c
        have room : Room f i (.Snd b) := by
          rcases r with l|⟨l,s⟩
          · exact .inl l
          · rw [Probe.cost] at s
            exact .inr ⟨l,by simp only [Expr.Snd.sizeOf_spec]; omega⟩
        have h := retype v c
        exact ih (by omega) room (.snd h) (t.sigmaFiber c (.direct (.fst h)))
          (fun _ _ _ u => clear _ _ _ (.snd c u))
      · rintro j A B a e c at' room
        cases e
        exact ih (by omega) room (.app (retype v c) at') (t.piFiber c at')
          (fun _ _ _ u => clear _ _ _ (.app c at' u))

/-- The tested term computes the required heads, but replacing the
argument by a neutral, or by a generic variable, loses a computation. -/
structure FiberLoss (i : Probe) (B a : Expr) : Prop where
  actual : LoopTrace i (B.subst [a])
  sample : ¬ LoopTrace i (B.subst [.ElimEmpty .Nat .Zero])
  generic : ¬ GenericFiber i B
  gap : SampleGap i B a
  active : InertIndex a → IsLoopSlot a ∧ ReadsArgument i B
  separated : ¬ LoopMap i (B.subst [a]) (B.subst [.ElimEmpty .Nat .Zero])

theorem fiberLoss {i B a} (t : FocusTest i (B.subst [a]))
    (miss : ¬ LoopTrace i (B.subst [.ElimEmpty .Nat .Zero]))
    (gap : SampleGap i B a) : FiberLoss i B a :=
  ⟨t.trace,miss,fun h => miss (h.specialize _),gap,
    fun h => h.fiber t.trace (fun g => miss (g.specialize _)),fun p => miss (p.trace t.trace)⟩

structure MotiveLoss (i : Probe) (m A x y p : Expr) : Prop where
  actual : LoopTrace i (.App (.App m y) p)
  branch : ¬ LoopTrace i (.App (.App m x) (.Refl A x))
  generic : ¬ GenericMotive i m
  unrelated : LoopNonVar p → ¬ LoopRelated A x y
  active : InertIndex p → InertIndex y →
    (IsLoopSlot y ∧ ReadsMotive i m false) ∨ (IsLoopSlot p ∧ ReadsMotive i m true)
  separated : ¬ LoopMap i (.App (.App m y) p) (.App (.App m x) (.Refl A x))

theorem motiveLoss {i m A x y p b} (t : FocusTest i (.App (.App m y) p))
    (bt : HasType bare loops.raw b (.App (.App m x) (.Refl A x)))
    (no : ¬ FocusTest i (.App (.App m x) (.Refl A x)))
    (rel : LoopNonVar p → ¬ LoopRelated A x y) : MotiveLoss i m A x y p := by
  have miss := fun (h : LoopTrace i (.App (.App m x) (.Refl A x))) => no (h.focus bt)
  exact ⟨t.trace,miss,fun h => miss (h.specialize _ _),rel,
    fun hp hy => hy.motive hp t.trace (fun g => miss (g.specialize _ _)),fun r => miss (r.trace t.trace)⟩

theorem FiberLoss.quiet {i B a A f} (h : FiberLoss i B a)
    (ft : HasType bare loops.raw f (.Pi A B) ∨ HasType bare loops.raw f (.Sigma A B))
    (q : QuietIndex a) : SuppliesLoop a ∧ ReadsArgument i B ∧ LoopIdentity A := by
  obtain ⟨w,r⟩ := q.fiber h.actual h.generic
  exact ⟨w,r,r.identity ft⟩

theorem FiberLoss.slot {i B a A f} (h : FiberLoss i B a)
    (ft : HasType bare loops.raw f (.Pi A B) ∨ HasType bare loops.raw f (.Sigma A B))
    (at' : HasType bare loops.raw a A) (q : QuietIndex a) :
    Whnf bare a (.Var 0) ∧ LoopCode A := by
  obtain ⟨w,_,d⟩ := h.quiet ft q
  exact d.slot (fundamental at') w

theorem MotiveLoss.nonVar {i m A x y p H v} (h : MotiveLoss i m A x y p)
    (pt : HasType bare loops.raw p (.Id A x y)) (j : JScope loops.raw A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v))
    (t : FocusTest i (.App (.App m y) p)) : LoopNonVar p :=
  fun _ w => h.branch (computedSlotFocus pt j mt t w).trace

/-- Even replacing the target by a related quiet index must read the
target slot. The source cannot compute to that slot. -/
theorem MotiveLoss.target {i m A x y p H v z} (h : MotiveLoss i m A x y p)
    (pt : HasType bare loops.raw p (.Id A x y)) (j : JScope loops.raw A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v)) (np : LoopNeutral p)
    (t : FocusTest i (.App (.App m y) p)) (rel : LoopRelated A y z) (q : QuietIndex z) :
    SuppliesLoop z ∧ ReadsMotive i m false ∧ LoopIdentity A ∧ ¬ SuppliesLoop x := by
  have nv := h.nonVar pt j mt t
  rcases q.motive np.quiet (rel.retarget pt j mt t).trace h.generic with ⟨w,r⟩|⟨w,_⟩
  · exact ⟨w,r,r.identity pt j mt,fun u => h.branch (r.branch u)⟩
  · exact (nv 0 w).elim

theorem MotiveLoss.slot {i m A x y p H v} (h : MotiveLoss i m A x y p)
    (pt : HasType bare loops.raw p (.Id A x y)) (j : JScope loops.raw A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v)) (np : LoopNeutral p)
    (t : FocusTest i (.App (.App m y) p)) (q : QuietIndex y) :
    Whnf bare y (.Var 0) ∧ LoopCode A ∧ ReadsMotive i m false ∧ ¬ SuppliesLoop x := by
  rcases q.motive np.quiet h.actual h.generic with ⟨w,r⟩|⟨w,_⟩
  · obtain ⟨l,c⟩ := (r.identity pt j mt).target pt w
    exact ⟨l,c,r,fun u => h.branch (r.branch u)⟩
  · exact (h.nonVar pt j mt t 0 w).elim

theorem MotiveLoss.source {i m A x y p H v} (h : MotiveLoss i m A x y p)
    (pt : HasType bare loops.raw p (.Id A x y)) (j : JScope loops.raw A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v)) (np : LoopNeutral p)
    (t : FocusTest i (.App (.App m y) p)) (q : QuietIndex y) :
    LoopNonVar x ∧ (Sampled A x ∨ LoopRelated A x (.Refl .Nat .Zero)) := by
  obtain ⟨_,code,read,no⟩ := h.slot pt j mt np t q
  exact (read.identity pt j mt).source pt code no

/-- Types available for an independent return. Instantiating a family
here is purely syntactic. The test and final typing are checked separately. -/
inductive ReturnSite : Expr → Expr → Prop where
  | app : HasType bare loops.raw p (.Pi A B) → ReturnSite (.App p a) (B.subst [z])
  | snd : HasType bare loops.raw p (.Sigma A B) → ReturnSite (.Snd p) (B.subst [z])
  | motive : ReturnSite (.J m b p) (.App (.App m z) q)
  | body : Direct bare (C :: loops.raw) b E → ReturnSite (.App (.Lam C b) a) (E.subst [z])
  | fresh : loops.raw = A :: G → HasType bare G p (.Pi A B) → ReturnSite (K1.fresh p) B
  | annotation : loops.raw = A :: G → Direct bare (C :: G) b E →
      ReturnSite (K1.fresh (.Lam C b)) E

/-- The smaller term selected at the end of a forcing prefix. -/
inductive Selected : Expr → Expr → Prop where
  | independent : ReturnSite p T → LoopTrace i T → LoopMap i T V →
      HasType bare loops.raw q V → Selected p q
  | replay : HasType bare loops.raw (.Lam C b) (.Pi A B) →
      HasType bare loops.raw z A → FocusTest i (B.subst [z]) →
      Rebuild.BetaReplay C z b q S → Selected (.App (.Lam C b) a) q
  | tail : loops.raw = A :: G → HasType bare G (.Lam C b) (.Pi A B) →
      Rebuild.TailReplay C G b q S → Selected (fresh (.Lam C b)) q
  | expansion : HasType bare loops.raw (.Lam C b) (.Pi A B) →
      HasType bare loops.raw z A → FocusTest i (B.subst [z]) →
      Rebuild.Expansion U z b q S → Selected (.App (.Lam C b) a) q
  | alternate : HasType bare loops.raw (.Lam C b) (.Pi A B) →
      HasType bare loops.raw z A → FocusTest i (B.subst [z]) →
      Rebuild A z b q S → Selected (.App (.Lam C b) a) q
  | path : Selected (.J m b p) b
  | nat : Selected (.ElimNat m b s p) (iterateNat s b n)
  | fst : Selected (.Fst (.Pair P a b)) a
  | snd : Selected (.Snd (.Pair P a b)) b
  | beta : Selected (.App (.Lam C b) a) (b.subst [a])
  | relatedJoin : HasType bare loops.raw (.Lam C b) (.Pi A B) → LoopRelated A a z →
      Joins (b.subst [z]) q → Selected (.App (.Lam C b) a) q
  | bodyJoin : Joins b q → Selected (fresh (.Lam C b)) q
  | stepJoin : Step bare p r → Joins (fresh r) q → Selected (fresh p) q
  | appResult : Whnf bare p (.Lam C b) → Rebuild.BetaReplay C z b q S →
      Selected (.App p a) q
  | sndResult : Whnf bare p (.Pair P a b) → Selected (.Snd p) b
  | endpoint : Whnf bare p (.Lam C b) → Selected (fresh p) b
  | endpointReplay : Whnf bare p (.Lam C b) → Rebuild.TailReplay C G b q S →
      Selected (fresh p) q
  | freshBody : Selected (fresh (.Lam C b)) b
  | outerVar : Selected (.App (.Lam C (.Var (k+1))) a) (.Var k)
  | eta : Selected (.App (.Lam C (fresh p)) a) (.App p a)
  | rebuild : Rebuild A a b q S → Selected (.App (.Lam C b) a) q

/-- Prefix of an actual weak-head computation at a fixed universe. -/
inductive CheckedPrefix (u : Level) (S : Expr) : Expr → Prop where
  | start : HasType bare loops.raw S (.Sort u) → CheckedPrefix u S S
  | next : CheckedPrefix u S src → Step bare src dst → HasType bare loops.raw dst (.Sort u) →
      CheckedPrefix u S dst

theorem CheckedPrefix.conv {u S src} (p : CheckedPrefix u S src) :
    Conv bare loops.raw (.Sort u) S src := by
  induction p with
  | start h => exact .nil h
  | next _ s h ih => exact ih.trans (.link ih.right (.compute s) (.nil h))

/-- A type that computes to a binder but cannot be matched to it.
For each available universe, locate the first loss on that trace. -/
structure BinderLoss (V Z : Expr) : Prop where
  trace : Whnf bare V Z
  mismatch : ¬ TypeMatch bare loops.raw V Z
  loss : ∀ u, HasType bare loops.raw V (.Sort u) →
    ¬ ¬ ∃ src dst, CheckedPrefix u V src ∧ Step bare src dst ∧ Whnf bare dst Z ∧
      ¬ HasType bare loops.raw dst (.Sort u)

theorem binderLoss {V Z} (w : Whnf bare V Z) (no : ¬ TypeMatch bare loops.raw V Z) :
    BinderLoss V Z := by
  refine ⟨w,no,?_⟩
  intro u h clear
  suffices ∀ src, Whnf bare src Z → CheckedPrefix u V src → False from this V w (.start h)
  intro src t
  generalize eq : Z = z at t
  induction t with
  | done => intro p; cases eq; exact no (.inr ⟨u,p.conv⟩)
  | more s t ih =>
    intro p
    cases eq
    exact clear ⟨_,_,p,s,t,fun ht => ih rfl (.next p s ht)⟩

inductive BinderStop (f : Expr) : Probe → Expr → Expr → Prop where
  | sigma : BinderLoss V (.Sigma A B) → BinderStop f j w V
  | pi : BinderLoss V (.Pi A B) → BinderStop f j w V
  | domain : Whnf bare V (.Pi A B) → TypeMatch bare loops.raw V (.Pi A B) →
      (∀ a, HasType bare loops.raw a A → ¬ Room f j a) →
      BinderStop f (.domain j) w V
  | fiber : Whnf bare V (.Pi A B) → TypeMatch bare loops.raw V (.Pi A B) →
      (∀ a, HasType bare loops.raw a A → ¬ Room f j (.App w a)) →
      BinderStop f (.fiber j) w V

theorem Frontier.binderStop {f j w V} (h : Frontier f j w V) : ¬ ¬ BinderStop f j w V := by
  intro clear
  have pending : j ≠ .root := by rintro rfl; exact h.blocked .root
  obtain ⟨A,B,t|t⟩ := h.tested.binderTrace pending
  · apply clear
    apply BinderStop.pi (A := A) (B := B)
    apply binderLoss t
    intro c
    cases j with
    | root => contradiction
    | domain => exact clear (.domain t c (fun a => h.missing _ _ _ a (.domain (.inl t)) (Joins.same.loopMap _)))
    | fiber => exact clear (.fiber t c (fun _ => h.pi _ _ _ _ rfl c))
  · exact clear (.sigma (binderLoss t (h.sigma _ _)))

/-- The subject and its tested types can be changed independently.
Only the final representative must fit and have a typing. -/
def FailedReturn (f : Expr) (i : Probe) (b E B : Expr) :=
  ∀ q V, Joins b q → Room f i q → LoopMap i E V ∨ LoopMap i B V →
    ¬ HasType bare loops.raw q V

/-- Even changing the argument within its semantic class cannot produce
an affordable typed instance. The witness E may depend on the argument. -/
def SubstitutionLoss (f : Expr) (i : Probe) (C b A B a : Expr) :=
  ∀ z, LoopRelated A a z → ∃ E, Direct bare (C :: loops.raw) b E ∧
    FocusTest i (B.subst [z]) ∧ FocusTest i (E.subst [z]) ∧
    FailedReturn f i (b.subst [z]) (E.subst [z]) (B.subst [z])

theorem SubstitutionLoss.fits {f i C b A B a z} (h : SubstitutionLoss f i C b A B a)
    (r : Within f i (.App (.Lam C b) a)) (at' : HasType bare loops.raw a A)
    (j : Joins a z) (fit : FitsSlot z) :
    ∀ V, LoopMap i (B.subst [z]) V → ¬ HasType bare loops.raw (b.subst [z]) V := by
  obtain ⟨_,_,_,_,miss⟩ := h z (j.related at')
  have room : Room f i (b.subst [z]) := by
    have s := fit.size b 0
    apply r.sub
    · simp only [fit.depth,natDepth]; omega
    · simp only [Expr.App.sizeOf_spec,Expr.Lam.sizeOf_spec]; omega
  exact fun V m => miss _ V .same room (.inr m)

/-- No affordable typed representative, even one unrelated to the redex. -/
def Missing (f : Expr) (i : Probe) (T : Expr) :=
  ∀ q V, Room f i q → LoopMap i T V → ¬ HasType bare loops.raw q V

theorem Missing.direct {f i T q} (h : Missing f i T) (r : Room f i q) :
    ¬ HasType bare loops.raw q T := h q T r (Joins.same.loopMap _)

def MissingFiber (f : Expr) (i : Probe) (B : Expr) :=
  ∀ z, LoopTrace i (B.subst [z]) → Missing f i (B.subst [z])

theorem MissingFiber.slot {f i B z} (h : MissingFiber f i B) (read : ReadsArgument i B)
    (w : SuppliesLoop z) : Missing f i (B.subst [z]) :=
  h z ((read.exactly z).mpr w)

private theorem stepLarger {a z} (s : Step bare a z) : sizeOf (Expr.Var 0) < sizeOf a := by
  have pos (x : Expr) : 0 < sizeOf x := by cases x <;> simp <;> omega
  induction s with
  | rule => contradiction
  | delta _ e => contradiction
  | _ => simp <;> omega

/-- At a domain admitting the actual slot, a quiet application loss
cannot hide the slot behind even one ordinary step. -/
theorem MissingFiber.canonical {f i p a A B} (h : MissingFiber f i B)
    (r : Within f i (.App p a)) (ft : HasType bare loops.raw p (.Pi A B))
    (at' : HasType bare loops.raw a A) (loss : FiberLoss i B a)
    (quiet : QuietIndex a) (slot : HasType bare loops.raw (.Var 0) A) : a = .Var 0 := by
  obtain ⟨w,_⟩ := loss.slot (.inl ft) at' quiet
  obtain ⟨_,read,_⟩ := loss.quiet (.inl ft) quiet
  have no := h.slot (z := .Var 0) read (.done Head.var.stop)
  have split {x y} (l : Whnf bare x y) : x = y ∨ ∃ z, Step bare x z := by
    cases l with
    | done => exact .inl rfl
    | more s => exact .inr ⟨_,s⟩
  rcases split w with e|⟨_,s⟩
  · exact e
  exfalso
  apply no.direct _ (.direct (.app ft slot))
  apply r.sub
  · simp [natDepth]; omega
  · have lt := stepLarger s
    simp only [Expr.App.sizeOf_spec]
    omega

def MissingMotive (f : Expr) (i : Probe) (m : Expr) :=
  ∀ z q, LoopTrace i (.App (.App m z) q) → Missing f i (.App (.App m z) q)

theorem MissingMotive.slot {f i m z} (h : MissingMotive f i m) (read : ReadsMotive i m false)
    (w : SuppliesLoop z) (q : Expr) : Missing f i (.App (.App m z) q) :=
  h z q ((read.exactly z q).mpr w)

/-- One direct body type works throughout the domain. Both families
also exclude independent returns outside the original argument class. -/
structure UniformLoss (f : Expr) (i : Probe) (C b A B E : Expr) : Prop where
  body : Direct bare (C :: loops.raw) b E
  uniform : ∀ z j, LoopRelated A z z →
    (LoopTrace j (B.subst [z]) ↔ LoopTrace j (E.subst [z])) ∧
    (LoopTrace j (B.subst [z]) → FocusTest j (E.subst [z]))
  demanded : MissingFiber f i B
  direct : MissingFiber f i E
  rebuild : ∀ z q S, HasType bare loops.raw z A → FocusTest i (B.subst [z]) →
    Room f i q → ¬ Rebuild A z b q S
  replay : ∀ z q S, HasType bare loops.raw z A → FocusTest i (B.subst [z]) →
    Room f i q → ¬ Rebuild.BetaReplay C z b q S
  expand : ∀ z U q S, HasType bare loops.raw z A → FocusTest i (B.subst [z]) →
    (U = A ∨ (HasType bare loops.raw z U ∧
      HasType bare (C :: loops.raw) (.Var 0) (U.shift 1 0))) →
    Room f i q → ¬ Rebuild.Expansion U z b q S

theorem UniformLoss.related {f i C b A B E a z} (h : UniformLoss f i C b A B E)
    (ft : HasType bare loops.raw (.Lam C b) (.Pi A B)) (t : FocusTest i (B.subst [a]))
    (rel : LoopRelated A a z) :
    FocusTest i (E.subst [z]) ∧ Missing f i (E.subst [z]) ∧ Missing f i (B.subst [z]) := by
  have tz := (rel.fiber (.inl ft) t).trace
  have te := (h.uniform z i rel.selfRight).2 tz
  exact ⟨te,h.direct z te.trace,h.demanded z tz⟩

theorem UniformLoss.fits {f i C b A B E a z} (h : UniformLoss f i C b A B E)
    (r : Within f i (.App (.Lam C b) a)) (fit : FitsSlot z)
    (t : LoopTrace i (B.subst [z])) (self : LoopRelated A z z) :
    ¬ HasType bare loops.raw (b.subst [z]) (E.subst [z]) := by
  apply (h.direct z ((h.uniform z i self).1.mp t)).direct
  have s := fit.size b 0
  apply r.sub
  · simp only [fit.depth,natDepth]; omega
  · simp only [Expr.App.sizeOf_spec,Expr.Lam.sizeOf_spec]; omega

/-- A slot rebuild fits the original beta budget regardless of the
size or depth of the actual argument. -/
theorem UniformLoss.noSlotRebuild {f i C b A B E a} (h : UniformLoss f i C b A B E)
    (r : Within f i (.App (.Lam C b) a)) (ft : HasType bare loops.raw (.Lam C b) (.Pi A B))
    (slot : HasType bare loops.raw (.Var 0) A) (t : LoopTrace i (B.subst [.Var 0])) :
    ∀ q S, ¬ Rebuild A (.Var 0) b q S := by
  intro q S build
  apply h.rebuild _ _ _ slot (t.focus (.direct (.app ft slot))) _ build
  obtain ⟨d,s⟩ := build.tightBounds
  apply r.sub
  · simp only [natDepth] at d ⊢; omega
  · simp only [Expr.App.sizeOf_spec,Expr.Lam.sizeOf_spec,Expr.Var.sizeOf_spec,sizeOf_nat] at s ⊢
    omega

/-- Expansion costs are charged only at the final result, including
when the original argument is replaced by a different tested index. -/
theorem UniformLoss.expansionBound {f i C b A B E a z q S} (h : UniformLoss f i C b A B E)
    (r : Within f i (.App (.Lam C b) a)) (zt : HasType bare loops.raw z A)
    (t : FocusTest i (B.subst [z])) (build : Rebuild.Expansion A z b q S)
    (depth : natDepth q ≤ natDepth (.App (.Lam C b) a)) :
    sizeOf (.App (.Lam C b) a : Expr) ≤ sizeOf q :=
  Nat.le_of_not_gt fun lt => h.expand _ _ _ _ zt t (.inl rfl) (r.sub depth lt) build

theorem UniformLoss.noFitExpansion {f i C b A B E a z} (h : UniformLoss f i C b A B E)
    (r : Within f i (.App (.Lam C b) a)) (zt : HasType bare loops.raw z A)
    (t : FocusTest i (B.subst [z])) (fit : FitsSlot z) :
    ∀ q S, ¬ Rebuild.Expansion A z b q S := by
  intro q S build
  have d := fit.depth b 0
  have s := fit.size b 0
  rw [build.subst] at d s
  have bound := h.expansionBound r zt t build (by simp only [natDepth]; omega)
  simp only [Expr.App.sizeOf_spec,Expr.Lam.sizeOf_spec] at bound
  omega

/-- Number of uses of the eliminated variable, including annotations
and the bodies of nested binders. -/
def usesAt (d : Nat) : Expr → Nat
  | .Var k => if k = d then 1 else 0
  | .Pi a b | .Lam a b | .Sigma a b => usesAt d a + usesAt (d+1) b
  | .App a b | .ElimEmpty a b | .ElimSEmpty a b | .Refl a b | .SRefl a b
  | .MkSquash a b => usesAt d a + usesAt d b
  | .Pair a b c | .Id a b c | .J a b c | .SEq a b c | .ElimSquash a b c =>
    usesAt d a + usesAt d b + usesAt d c
  | .Fst a | .Snd a | .Squash a | .UnsquashEmpty a | .Succ a => usesAt d a
  | .ElimNat m b s p => usesAt d m + usesAt d b + usesAt d s + usesAt d p
  | _ => 0

/-- A uniform upper bound on the extra size at one use, accounting
for de Bruijn shifts under binders. -/
def LiftCost (z : Expr) (k : Nat) :=
  ∀ d, sizeOf (z.shift d 0) ≤ sizeOf (Expr.Var d) + k

theorem LiftCost.var (i : Nat) : LiftCost (.Var i) i := by
  intro d
  simp [Expr.shift,Expr.mapVars,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem LiftCost.closed {z : Expr} (h : z.looseBvars ≤ 0) : LiftCost z (sizeOf z - 1) := by
  intro d
  rw [Expr.shift_closed _ _ _ h]
  simp
  omega

theorem LiftCost.size {z k} (h : LiftCost z k) (b : Expr) (d : Nat) :
    sizeOf (b.subst [z] d) ≤ sizeOf b + usesAt d b * k := by
  unfold Expr.subst Expr.replace
  induction b generalizing d <;> simp [Expr.mapVars,usesAt,Nat.add_mul] at *
  case Var i =>
    split
    · simp
    split
    · have e : i = d := by omega
      subst i
      simpa using h d
    · simp; omega
  all_goals
    first
    | (rename_i x y; have u := x d; have v := y (d+1); omega)
    | (rename_i x y; have u := x d; have v := y d; omega)
    | (rename_i x y w; have u := x d; have v := y d; have t := w d; omega)
    | (rename_i x y w l; have u := x d; have v := y d; have t := w d; have r := l d; omega)
    | (rename_i x; have u := x d; omega)

theorem natDepth_shift (z : Expr) (n d : Nat) : natDepth (z.shift n d) = natDepth z := by
  unfold Expr.shift
  induction z generalizing d <;> simp [Expr.mapVars,natDepth, *]
  split <;> rfl

theorem natDepth_subst (b z : Expr) (d : Nat) :
    natDepth (b.subst [z] d) ≤ natDepth b + natDepth z := by
  unfold Expr.subst Expr.replace
  induction b generalizing d <;> simp [Expr.mapVars,natDepth] at *
  case Var =>
    split
    · simp [natDepth]
    split <;> simp [natDepth,natDepth_shift]
  all_goals
    first
    | (rename_i x y; have u := x d; have v := y (d+1); omega)
    | (rename_i x y; have u := x d; have v := y d; omega)
    | (rename_i x y w; have u := x d; have v := y d; have t := w d; omega)
    | (rename_i x y w l; have u := x d; have v := y d; have t := w d; have r := l d; omega)
    | apply_assumption

/-- Even a replacement unrelated to the substituted body must exhaust
the budget if its type can be compared throughout the spine. -/
theorem UniformLoss.replayBound {f i C b A B E a z q S} (h : UniformLoss f i C b A B E)
    (r : Within f i (.App (.Lam C b) a)) (zt : HasType bare loops.raw z A)
    (t : FocusTest i (B.subst [z])) (p : Rebuild.BetaReplay C z b q S)
    (depth : natDepth q ≤ natDepth (.App (.Lam C b) a)) :
    sizeOf (.App (.Lam C b) a : Expr) ≤ sizeOf q :=
  Nat.le_of_not_gt fun lt => h.replay _ _ _ zt t (r.sub depth lt) p

theorem LiftCost.bound {z k} (h : LiftCost z k) {a b C : Expr}
    (l : sizeOf (.App (.Lam C b) a : Expr) ≤ sizeOf (b.subst [z])) :
    sizeOf C + sizeOf a + 2 ≤ usesAt 0 b * k := by
  have s := h.size b 0
  simp only [Expr.App.sizeOf_spec,Expr.Lam.sizeOf_spec] at l
  omega

/-- The same count applies when the candidate is cheaper than literal
substitution, including after contracting duplicated arguments. -/
theorem UniformLoss.replayUses {f i C b A B E a z q S k} (h : UniformLoss f i C b A B E)
    (r : Within f i (.App (.Lam C b) a)) (zt : HasType bare loops.raw z A)
    (t : FocusTest i (B.subst [z])) (p : Rebuild.BetaReplay C z b q S)
    (cost : LiftCost z k) (depth : natDepth q ≤ natDepth (.App (.Lam C b) a))
    (s : sizeOf q ≤ sizeOf (b.subst [z])) :
    sizeOf C + sizeOf a + 2 ≤ usesAt 0 b * k :=
  cost.bound (Nat.le_trans (h.replayBound r zt t p depth) s)

/-- For arbitrary bodies a cheap literal substitution must lose typing
at every type reached from the direct or demanded fiber. -/
theorem UniformLoss.typingLoss {f i C b A B E a z k} (h : UniformLoss f i C b A B E)
    (r : Within f i (.App (.Lam C b) a)) (zt : HasType bare loops.raw z A)
    (t : LoopTrace i (B.subst [z])) (cost : LiftCost z k)
    (d : natDepth b + natDepth z ≤ natDepth (.App (.Lam C b) a))
    (s : usesAt 0 b * k < sizeOf C + sizeOf a + 2)
    {V} (map : LoopMap i (E.subst [z]) V ∨ LoopMap i (B.subst [z]) V) :
    ¬ HasType bare loops.raw (b.subst [z]) V := by
  have room := r.sub (Nat.le_trans (natDepth_subst b z 0) d)
    (Nat.lt_of_not_ge fun l => Nat.not_le_of_gt s (cost.bound l))
  rcases map with l|l
  · exact h.direct z ((h.uniform z i (Joins.same.related zt)).1.mp t) _ _ room l
  · exact h.demanded z t _ _ room l

theorem UniformLoss.uses {f i C b A B E a z q S k} (h : UniformLoss f i C b A B E)
    (r : Within f i (.App (.Lam C b) a)) (zt : HasType bare loops.raw z A)
    (t : FocusTest i (B.subst [z])) (build : Rebuild.Expansion A z b q S)
    (cost : LiftCost z k) (d : natDepth b + natDepth z ≤ natDepth (.App (.Lam C b) a)) :
    sizeOf C + sizeOf a + 2 ≤ usesAt 0 b * k := by
  apply cost.bound
  have le := Nat.le_trans (natDepth_subst b z 0) d
  rw [build.subst] at le ⊢
  exact h.expansionBound r zt t build le

/-- A single use cannot pay for the erased lambda and application when
the replacement is closed, has no Nat eliminator and fits the argument. -/
theorem UniformLoss.duplicate {f i C b A B E a z q S} (h : UniformLoss f i C b A B E)
    (r : Within f i (.App (.Lam C b) a)) (zt : HasType bare loops.raw z A)
    (t : FocusTest i (B.subst [z])) (build : Rebuild.Expansion A z b q S)
    (closed : z.looseBvars ≤ 0) (d : natDepth z = 0) (s : sizeOf z ≤ sizeOf a) :
    2 ≤ usesAt 0 b := by
  have l := h.uses r zt t build (LiftCost.closed closed) (by simp only [natDepth,d]; omega)
  apply Nat.le_of_not_gt
  intro lt
  have le := Nat.mul_le_mul_right (sizeOf z - 1) (show usesAt 0 b ≤ 1 by omega)
  rw [Nat.one_mul] at le
  omega

/-- Count uses of the parameter in an application/projection tree.
A weakened subtree is opaque and may contain arbitrary binders or Nat
eliminations. No typing hypotheses are needed for this count. -/
inductive Copies : Expr → Nat → Prop where
  | param : Copies (.Var 0) 1
  | fixed (x : Expr) : Copies (x.shift 1 0) 0
  | fst : Copies b n → Copies (.Fst b) n
  | snd : Copies b n → Copies (.Snd b) n
  | app : Copies b n → Copies x k → Copies (.App b x) (n + k)

theorem Copies.bounds {b n} (h : Copies b n) (z : Expr) :
    natDepth (b.subst [z]) ≤ max (natDepth b) (natDepth z) ∧
    sizeOf (b.subst [z]) + n ≤ sizeOf b + n * sizeOf z := by
  induction h with
  | param =>
    have e : (Expr.Var 0).subst [z] = z := (Rebuild.param (A := .Nat)).subst
    rw [e]
    simp [natDepth,Nat.add_comm]
  | fixed x =>
    rw [cancelBinder,shiftDepth,Nat.zero_mul,Nat.add_zero,Nat.add_zero]
    exact ⟨Nat.le_max_left _ _,shiftSize x 0⟩
  | @fst b _ _ ih =>
    change natDepth (.Fst (b.subst [z])) ≤ _ ∧ sizeOf (Expr.Fst (b.subst [z])) + _ ≤ _
    simp only [natDepth,Expr.Fst.sizeOf_spec]
    constructor <;> omega
  | @snd b _ _ ih =>
    change natDepth (.Snd (b.subst [z])) ≤ _ ∧ sizeOf (Expr.Snd (b.subst [z])) + _ ≤ _
    simp only [natDepth,Expr.Snd.sizeOf_spec]
    constructor <;> omega
  | @app b _ x _ _ _ ih ik =>
    change natDepth (.App (b.subst [z]) (x.subst [z])) ≤ _ ∧
      sizeOf (Expr.App (b.subst [z]) (x.subst [z])) + _ ≤ _
    simp only [natDepth,Expr.App.sizeOf_spec,Nat.add_mul]
    constructor <;> omega

/-- At any tested replacement, charge one unit for each erased variable.
For two copies of the original argument this recovers the annotation
size plus three bound, now at arbitrary depth in the tree. -/
theorem UniformLoss.copyBound {f i C b A B E a z q S n} (h : UniformLoss f i C b A B E)
    (r : Within f i (.App (.Lam C b) a)) (zt : HasType bare loops.raw z A)
    (t : FocusTest i (B.subst [z])) (build : Rebuild.Expansion A z b q S)
    (count : Copies b n) (le : natDepth z ≤ natDepth (.App (.Lam C b) a)) :
    sizeOf C + sizeOf a + n + 2 ≤ n * sizeOf z := by
  obtain ⟨d,s⟩ := count.bounds z
  rw [build.subst] at d s
  have bound := h.expansionBound r zt t build (by simp only [natDepth] at le ⊢; omega)
  simp only [Expr.App.sizeOf_spec,Expr.Lam.sizeOf_spec] at bound
  omega

/-- Prefixes with no application frame, read from the outside in. -/
inductive Projected (f : Expr) : Probe → Expr → Prop where
  | root : Projected f .root f
  | fst : Projected f i (.Fst p) → Projected f (.domain i) p
  | snd : Projected f i (.Snd p) → Projected f (.fiber i) p

theorem Projected.exact {f i p} (h : Projected f i p) :
    natDepth p = natDepth f ∧ sizeOf p + i.cost = sizeOf f := by
  induction h with
  | root => exact ⟨rfl,rfl⟩
  | fst _ ih | snd _ ih =>
    simp only [natDepth,Expr.Fst.sizeOf_spec,Expr.Snd.sizeOf_spec] at ih
    rw [Probe.cost]
    exact ⟨ih.1,by omega⟩

theorem Projected.room {f i p} (h : Projected f i p) (q : Expr) :
    Room f i q ↔ Smaller q p := by
  obtain ⟨d,s⟩ := h.exact
  unfold Room Smaller
  rw [← d,← s,Nat.add_lt_add_iff_right]

/-- Even one application pays for the current term at the residual
probe. Projections preserve that strict inequality. -/
theorem Within.split {f i p} (h : Within f i p) :
    Projected f i p ∨ Room f i p := by
  induction h with
  | root => exact .inl .root
  | @app i p a A B r _ _ _ =>
    obtain ⟨d,s⟩ := r.bounds
    have pos : 0 < sizeOf a := by cases a <;> simp <;> omega
    simp only [natDepth,Expr.App.sizeOf_spec] at d s
    exact .inr (.inr ⟨by omega,by rw [Probe.cost]; omega⟩)
  | fst _ _ ih | snd _ _ ih =>
    rcases ih with u|r
    · first | exact .inl (.fst u) | exact .inl (.snd u)
    · right
      rcases r with l|⟨d,s⟩
      · exact .inl l
      · simp only [Expr.Fst.sizeOf_spec,Expr.Snd.sizeOf_spec] at s
        exact .inr ⟨d,by rw [Probe.cost]; omega⟩

theorem Missing.projected {f i p T} (h : Missing f i T) (r : Within f i p)
    (t : HasType bare loops.raw p T) : Projected f i p :=
  r.split.resolve_right (fun room => h.direct room t)

/-- The whole target class accepts every path, whereas the source
class rejects every quiet path that does not supply the slot. -/
structure PathSeparation (i : Probe) (m A x y : Expr) : Prop where
  target : ∀ z, LoopRelated A y z → ∀ q, LoopTrace i (.App (.App m z) q)
  source : ∀ z, LoopRelated A x z → ∀ q, QuietIndex q → ¬ SuppliesLoop q →
    ¬ LoopTrace i (.App (.App m z) q)
  sound : ∀ z, LoopRelated A x z → ∀ q, Sound loops.raw q (.Id A x z) →
    ¬ LoopTrace i (.App (.App m z) q)

theorem MotiveLoss.separation {i m A x y p H v} (h : MotiveLoss i m A x y p)
    (pt : HasType bare loops.raw p (.Id A x y)) (j : JScope loops.raw A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v)) (n : LoopNeutral p)
    (t : FocusTest i (.App (.App m y) p)) : PathSeparation i m A x y :=
  ⟨fun _ r => r.allPaths pt j mt t n (h.nonVar pt j mt t),
    fun _ r _ q no u => h.branch (r.branchTrace pt j mt u q no),
    fun _ r _ s u => h.branch (r.soundBranch pt j mt u s)⟩

theorem MissingMotive.noShorter {f i m b p A x y H v} (h : MissingMotive f i m)
    (r : Within f i (.J m b p)) (sep : PathSeparation i m A x y)
    (j : JScope loops.raw A x H) (mt : HasType bare H (fresh (fresh m)) (.Sort v))
    {z q c} (rel : LoopRelated A y z) (qt : HasType bare loops.raw q (.Id A x z))
    (ct : HasType bare loops.raw c (.App (.App m x) (.Refl A x)))
    (depth : max (natDepth c) (natDepth q) ≤ max (natDepth b) (natDepth p)) :
    sizeOf b + sizeOf p ≤ sizeOf c + sizeOf q := by
  apply Nat.le_of_not_gt
  intro lt
  apply (h _ _ (sep.target z rel q)).direct _ (.direct (.j qt j mt ct))
  apply r.sub
  · simp only [natDepth]; omega
  · simp only [Expr.J.sizeOf_spec]; omega

/-- The replacement function can even have a different domain. Only
the tested family and the combined size and depth matter. -/
theorem MissingFiber.appBound {f i p a B} (h : MissingFiber f i B)
    (r : Within f i (.App p a)) {q z C} (ft : HasType bare loops.raw q (.Pi C B))
    (zt : HasType bare loops.raw z C) (t : LoopTrace i (B.subst [z]))
    (depth : max (natDepth q) (natDepth z) ≤ max (natDepth p) (natDepth a)) :
    sizeOf p + sizeOf a ≤ sizeOf q + sizeOf z := by
  apply Nat.le_of_not_gt
  intro lt
  apply (h _ t).direct _ (.direct (.app ft zt))
  apply r.sub
  · exact depth
  · simp only [Expr.App.sizeOf_spec]; omega

theorem MissingFiber.argumentBound {f i p a A B} (h : MissingFiber f i B)
    (r : Within f i (.App p a)) (ft : HasType bare loops.raw p (.Pi A B))
    (t : FocusTest i (B.subst [a])) {z} (rel : LoopRelated A a z)
    (zt : HasType bare loops.raw z A) (depth : natDepth z ≤ natDepth (.App p a)) :
    sizeOf a ≤ sizeOf z := by
  have le := h.appBound r ft zt (rel.fiber (.inl ft) t).trace
    (by simp only [natDepth] at depth; omega)
  omega

theorem MissingFiber.sndBound {f i p A B} (h : MissingFiber f i B)
    (r : Within f i (.Snd p)) (pt : HasType bare loops.raw p (.Sigma A B))
    (t : FocusTest i (B.subst [.Fst p])) {q C} (qt : HasType bare loops.raw q (.Sigma C B))
    (rel : LoopRelated A (.Fst p) (.Fst q)) (depth : natDepth q ≤ natDepth p) :
    sizeOf p ≤ sizeOf q := by
  apply Nat.le_of_not_gt
  intro lt
  apply (h _ (rel.fiber (.inr pt) t).trace).direct _ (.direct (.snd qt))
  exact r.sub depth (by simp only [Expr.Snd.sizeOf_spec]; omega)

/-- A replacement in the shorter context only needs a mapped codomain.
The budget counts its actual weakening, including shifted indices. -/
theorem Missing.freshBound {f i p A G B} (h : Missing f i B)
    (r : Within f i (fresh p)) (ctx : loops.raw = A :: G)
    {q V} (l : LoopMap i B V) (ft : HasType bare G q (.Pi A V))
    (depth : natDepth q ≤ natDepth p) : sizeOf (p.shift 1 0) ≤ sizeOf (q.shift 1 0) := by
  apply Nat.le_of_not_gt
  intro lt
  apply h _ _ _ l (ctx.symm ▸ HasType.direct (.freshApp ft))
  apply r.sub
  · simp only [fresh,natDepth,shiftDepth]; omega
  · simp only [fresh,Expr.App.sizeOf_spec]; omega

/-- A fresh body obtained by the binder rule cannot be hidden inside
beta if the argument checks at the annotation. -/
theorem UniformLoss.noFreshBody {f i C b A B E a} (h : UniformLoss f i C b A B E)
    (r : Within f i (.App (.Lam C b) a)) (t : FocusTest i (E.subst [a]))
    (ann : HasType bare loops.raw a C) {p} (eq : b = fresh p) :
    ¬ HasType bare loops.raw p (.Pi C E) := by
  subst b
  exact fun ft => (h.direct a t.trace).direct (r.smaller (freshBetaSmaller _ _ _))
    (.direct (.app ft ann))

/-- A frontier excludes independently typed pairs, even at a changed
binder. Neither the term nor the unobserved part has to match. -/
theorem Frontier.noPair {f i w S} (h : Frontier f i w S)
    {A B p} (l : LoopMap i S (.Sigma A B)) (pt : HasType bare loops.raw p (.Sigma A B)) :
    ¬ Room f i p := by
  intro room
  cases i with
  | root => exact h.blocked .root
  | domain j =>
    have c : Component (.domain j) S j A :=
      .map l (.domain (.inr (.done (by intro _ s; cases s))))
    apply h.missing _ _ _ _ c (Joins.same.loopMap _) (.direct (.fst pt))
    simpa only [Room,natDepth,Probe.cost,Expr.Fst.sizeOf_spec,Nat.add_assoc,Nat.add_comm,
      Nat.add_left_comm] using room
  | fiber j =>
    have c : Component (.fiber j) S j (B.subst [.Fst p]) :=
      .map l (.raw (.inr (.done (by intro _ s; cases s))))
    apply h.missing _ _ _ _ c (Joins.same.loopMap _) (.direct (.snd pt))
    simpa only [Room,natDepth,Probe.cost,Expr.Snd.sizeOf_spec,Nat.add_assoc,Nat.add_comm,
      Nat.add_left_comm] using room

theorem Frontier.noApplication {f i w S} (h : Frontier f (.fiber i) w S)
    {A B p a} (l : LoopMap (.fiber i) S (.Pi A B))
    (pt : HasType bare loops.raw p (.Pi A B)) (at' : HasType bare loops.raw a A) :
    ¬ Room f i (.App p a) :=
  h.missing _ _ _ _ (.map l (.raw (.inl (.done (by intro _ s; cases s)))))
    (Joins.same.loopMap _) (.direct (.app pt at'))

/-- The path itself fits the root budget even when J occurs under
a nonempty probe. A slot-to-reflexivity crossing would be a smaller
root witness, regardless of the motive or the branch. -/
theorem MinimalTest.identityPath {f i m b p A x y} (small : MinimalTest f)
    (r : Within f i (.J m b p)) (pt : HasType bare loops.raw p (.Id A x y))
    (diff : ¬ LoopRelated A x y) (apart : DistinctSample A y) :
    ∀ C l u, Whnf bare A (.Id C l u) → IdentityCrossing A x y := by
  intro C l u w
  apply identityCrossing pt w diff apart
  exact fun t => small _ _ (r.sub (by simp only [natDepth]; omega)
    (by simp only [Expr.J.sizeOf_spec]; omega) (q := p)).smaller pt t

/-- Follow exactly the projections still pending at a forcing site.
Open evaluation can freeze early. Erased evaluation must consume every
projection and end at a reflexivity whose argument is itself a path. -/
inductive ProbeRun : Bool → Probe → Expr → Prop where
  | step : Step bare p q → ProbeRun e i q → ProbeRun e i p
  | first : ProbeRun e i a → ProbeRun e (.domain i) (.Pair P a b)
  | second : ProbeRun e i b → ProbeRun e (.fiber i) (.Pair P a b)
  | freeze : Frozen (erase oneLoop) p → Head p → ProbeRun false i p
  | finish : Raw.path a → ProbeRun true .root (.Refl C a)

namespace ProbeRun

theorem before {e i p q} (w : Whnf bare p q) (r : ProbeRun e i q) : ProbeRun e i p := by
  induction w with
  | done => exact r
  | more s _ ih => exact .step s (ih r)

theorem after {e i p q} (r : ProbeRun e i p) (s : Step bare p q) : ProbeRun e i q := by
  cases r with
  | step t u => cases step_unique s t; exact u
  | freeze h _ => exact (h.stuck _ s).elim
  | _ => cases s

theorem fst {e i p} (r : ProbeRun e i (.Fst p)) : ProbeRun e (.domain i) p := by
  generalize eq : Expr.Fst p = z at r
  induction r generalizing p with
  | step s u ih =>
    subst_vars
    cases s with
    | fst => exact .first u
    | fstArg t => exact .step t (ih rfl)
  | freeze h k =>
    subst_vars
    cases h with | fst f => cases k with | fst l => exact .freeze f l
  | _ => contradiction

theorem snd {e i p} (r : ProbeRun e i (.Snd p)) : ProbeRun e (.fiber i) p := by
  generalize eq : Expr.Snd p = z at r
  induction r generalizing p with
  | step s u ih =>
    subst_vars
    cases s with
    | snd => exact .second u
    | sndArg t => exact .step t (ih rfl)
  | freeze h k =>
    subst_vars
    cases h with | snd f => cases k with | snd l => exact .freeze f l
  | _ => contradiction

theorem app {i p a} (r : ProbeRun true i (.App p a)) :
    ∃ C b, Whnf bare p (.Lam C b) ∧ ProbeRun true i (b.subst [a]) := by
  generalize eq : Expr.App p a = z at r
  generalize he : true = e at r
  induction r generalizing p with
  | step s u ih =>
    subst_vars
    cases s with
    | rule => contradiction
    | beta => exact ⟨_,_,.done (by intro _ l; cases l),u⟩
    | appFn t =>
      obtain ⟨_,_,w,v⟩ := ih rfl rfl
      exact ⟨_,_,.more t w,v⟩
  | _ => contradiction

theorem path {i m b p} (r : ProbeRun true i (.J m b p)) :
    Raw.path p ∧ ProbeRun true i b := by
  generalize eq : Expr.J m b p = z at r
  generalize he : true = e at r
  induction r generalizing p with
  | step s u ih =>
    subst_vars
    cases s with
    | j => exact ⟨⟨_,_,.done (by intro _ l; cases l)⟩,u⟩
    | path t =>
      obtain ⟨⟨_,_,w⟩,v⟩ := ih rfl rfl
      exact ⟨⟨_,_,.more t w⟩,v⟩
  | _ => contradiction

theorem pair {i p} (r : ProbeRun true (.fiber i) p) :
    ∃ P a b, Whnf bare p (.Pair P a b) ∧ ProbeRun true i b := by
  generalize he : true = e at r
  generalize hi : Probe.fiber i = j at r
  induction r with
  | step s _ ih =>
    obtain ⟨_,_,_,w,v⟩ := ih he hi
    exact ⟨_,_,_,.more s w,v⟩
  | second u => cases hi; cases he; exact ⟨_,_,_,.done (by intro _ l; cases l),u⟩
  | _ => contradiction

end ProbeRun

/-- Both runs use the very same pending projection stack. -/
structure SplitRun (i : Probe) (p : Expr) : Prop where
  live : ProbeRun false i p
  erased : ProbeRun true i (inst (erase oneLoop) p)

theorem SplitRun.after {i p q} (r : SplitRun i p) (s : Step bare p q) : SplitRun i q :=
  ⟨r.live.after s,r.erased.after (inst_step (fun _ => rfl) _ s)⟩

theorem Obstruction.splitRun {f T i p} (o : Obstruction f T) (r : Projected f i p) :
    SplitRun i p := by
  induction r with
  | root =>
    obtain ⟨_,_,w,h⟩ := testedDoublePath o.1 o.2.1
    refine ⟨?_,.before w (.finish h)⟩
    rcases divide w ⟨_,_,rfl,h⟩ f rfl with ⟨_,_,_,v,_⟩|⟨⟨_,v,z⟩,_⟩
    · exact (testedChain (.finish ⟨_,_,v⟩) o.1 o.2.1).elim
    exact .before v (.freeze z (testedReductHead o.1 o.2.1 v z))
  | @fst i p _ ih =>
    exact ⟨ih.live.fst,ProbeRun.fst (p := inst (erase oneLoop) p) ih.erased⟩
  | @snd i p _ ih =>
    exact ⟨ih.live.snd,ProbeRun.snd (p := inst (erase oneLoop) p) ih.erased⟩

theorem freshContract (C b : Expr) : Step bare (fresh (.Lam C b)) b := by
  have s : Step bare (fresh (.Lam C b)) ((b.shift 1 1).subst [.Var 0]) := .beta
  rwa [freshCancel] at s

private theorem liftStep {p q} (s : Step bare p q) :
    Step bare (p.shift 1 0) (q.shift 1 0) := by
  have eq (x : Expr) (d : Nat) : inst (fun i => .Var (i+1)) x d = x.shift 1 d := by
    unfold inst Expr.shift
    congr 1
    funext c i
    split
    · rfl
    · simp [Expr.mapVars, show i-c+1+c = i+1 by omega]
  simpa only [eq] using inst_step (fun _ => rfl) (fun i => .Var (i+1)) s

/-- A shifted function cannot freeze on the loop slot. Follow all its
ordinary steps in the shorter context, even if typing is lost. -/
theorem SplitRun.freshLambda {i p} (r : SplitRun i (fresh p)) :
    ∃ C b, Whnf bare p (.Lam C b) ∧ SplitRun i b := by
  obtain ⟨u,v⟩ := r
  generalize eq : fresh p = z at u
  generalize he : false = e at u
  induction u generalizing p with
  | step s u ih =>
    subst_vars
    have run : SplitRun _ (fresh p) := ⟨.step s u,v⟩
    unfold fresh at s
    generalize l : p.shift 1 0 = g at s
    cases s with
    | rule => contradiction
    | beta =>
      cases p <;> try contradiction
      exact ⟨_,_,.done (by intro _ t; cases t),run.after (freshContract _ _)⟩
    | appFn t =>
      subst g
      obtain ⟨q,h⟩ := unshiftStep t
      have a : Step bare (fresh p) (fresh q) := .appFn (liftStep h)
      obtain ⟨_,_,w,k⟩ := ih (run.after a).erased (step_unique a (.appFn t)) rfl
      exact ⟨_,_,.more h w,k⟩
  | freeze h _ =>
    subst_vars
    cases h with
    | app f =>
      obtain ⟨_,l⟩ := f.release
      exact (noShiftRelease l p rfl).elim
  | _ => contradiction

/-- Even under arbitrarily many projections, the selected computation
must actually use the loop. This includes terms produced by substitution. -/
theorem ProbeRun.noShift {i p} (u : ProbeRun false i p) (x : Expr) : p ≠ x.shift 1 0 := by
  generalize he : false = e at u
  induction u generalizing x with
  | step s _ ih =>
    intro eq
    subst_vars
    obtain ⟨q,t⟩ := unshiftStep s
    exact ih q rfl (step_unique s (liftStep t))
  | first _ ih | second _ ih =>
    intro eq
    cases x <;> try contradiction
    injection eq
    apply ih _ he
    assumption
  | freeze h _ =>
    obtain ⟨_,r⟩ := h.release
    exact noShiftRelease r x
  | finish => contradiction

theorem SplitRun.whnf {i p q} (r : SplitRun i p) (w : Whnf bare p q) : SplitRun i q := by
  induction w with
  | done => exact r
  | more s _ ih => exact ih (r.after s)

/-- An ordinary endpoint is either already frozen or a pair whose
selected field still has both runs. No typing of the endpoint is needed. -/
theorem SplitRun.head {i p q} (r : SplitRun i p) (w : Whnf bare p q) :
    Frozen (erase oneLoop) q ∨
    (∃ j P a b, i = .domain j ∧ q = .Pair P a b ∧ SplitRun j a) ∨
    (∃ j P a b, i = .fiber j ∧ q = .Pair P a b ∧ SplitRun j b) := by
  obtain ⟨u,v⟩ := r.whnf w
  have stop : ∀ y, ¬ Step bare q y := by
    clear u v r
    induction w with
    | done h => exact h
    | more _ _ ih => exact ih
  cases u with
  | step s => exact (stop _ s).elim
  | freeze h _ => exact .inl h
  | @first _ j a P b h =>
    change ProbeRun true _ (.Pair _ (inst (erase oneLoop) a) _) at v
    cases v with
    | step s => cases s
    | first t => exact .inr (.inl ⟨_,_,_,_,rfl,rfl,h,t⟩)
  | @second _ j b P a h =>
    change ProbeRun true _ (.Pair _ _ (inst (erase oneLoop) b)) at v
    cases v with
    | step s => cases s
    | second t => exact .inr (.inr ⟨_,_,_,_,rfl,rfl,h,t⟩)

theorem SplitRun.beta {i C b a} (r : SplitRun i (.App (.Lam C b) a)) :
    SplitRun i (b.subst [a]) := r.after .beta

theorem SplitRun.annotation {i C b} (r : SplitRun i (fresh (.Lam C b))) :
    SplitRun i b := r.after (freshContract C b)

/-- At a fresh step, even a much larger final lambda can be used if
just its body (or a replacement) fits the original budget. -/
structure LambdaLoss (f : Expr) (i : Probe) (p A : Expr) (G : Ctx) : Prop where
  matching : ∀ b B, Whnf bare p (.Lam A b) → HasType bare G (.Lam A b) (.Pi A B) →
    FocusTest i B → ¬ Room f i b
  replay : ∀ C b B, Whnf bare p (.Lam C b) → HasType bare G (.Lam C b) (.Pi A B) →
    FocusTest i B → ∀ q S, Room f i q → ¬ Rebuild.TailReplay C G b q S

theorem LambdaLoss.endpoint {f i p A G q} (h : LambdaLoss f i p A G)
    (r : SplitRun i (fresh p)) (s : Step bare p q) :
    ∃ C b, Whnf bare q (.Lam C b) ∧ SplitRun i b ∧
      (∀ x : Expr, b ≠ x.shift 1 0) ∧
      (∀ B, HasType bare G (.Lam C b) (.Pi A B) → FocusTest i B →
        (C = A → ¬ Room f i b) ∧
        ∀ w S, Room f i w → ¬ Rebuild.TailReplay C G b w S) := by
  obtain ⟨C,b,w,u⟩ := (r.after (.appFn (liftStep s))).freshLambda
  refine ⟨C,b,w,u,u.live.noShift,?_⟩
  intro B ft t
  exact ⟨by rintro rfl; exact h.matching b B (.more s w) ft t,
    h.replay C b B (.more s w) ft t⟩

theorem Frontier.notPair {f i w S} (h : Frontier f i w S) (P a b : Expr) :
    w ≠ .Pair P a b := by
  rintro rfl
  cases h.typed with
  | pair _ c => exact h.sigma _ _ (.inr ⟨_,c⟩)

/-- Non-neutral second projections have an open pair endpoint.
Only the selected field has to continue to the loop. -/
theorem ProbeRun.openPair {i p} (r : ProbeRun false (.fiber i) p) :
    LoopNeutral p ∨ ∃ P a b, Whnf bare p (.Pair P a b) := by
  generalize he : false = e at r
  generalize hi : Probe.fiber i = j at r
  induction r with
  | step s _ ih =>
    rcases ih he hi with n|⟨_,_,_,w⟩
    · exact .inl ((Neutral.after (inst_step (fun _ => rfl) natLoop s)).mpr n)
    · exact .inr ⟨_,_,_,.more s w⟩
  | second => exact .inr ⟨_,_,_,.done (by intro _ s; cases s)⟩
  | freeze h k => exact .inl (frozenNeutral h k).1
  | _ => contradiction

theorem SplitRun.snd {i p} (r : SplitRun i (.Snd p)) (n : ¬ LoopNeutral p) :
    ∃ P a b, Whnf bare p (.Pair P a b) ∧ SplitRun i b := by
  obtain ⟨P,a,b,w⟩ := r.live.snd.openPair.resolve_left n
  have u : SplitRun (.fiber i) p :=
    ⟨r.live.snd,ProbeRun.snd (p := inst (erase oneLoop) p) r.erased⟩
  rcases u.head w with h|⟨_,_,_,_,e,_⟩|⟨_,_,_,_,e,l,t⟩
  · cases h
  · contradiction
  · cases e; cases l; exact ⟨_,_,_,w,t⟩

/-- The analogous application dichotomy allows a frozen function. -/
theorem SplitRun.app {i p a} (r : SplitRun i (.App p a)) :
    LoopNeutral p ∨ ∃ C b, Whnf bare p (.Lam C b) ∧ SplitRun i (b.subst [a]) := by
  obtain ⟨u,v⟩ := r
  generalize eq : Expr.App p a = z at u
  generalize he : false = e at u
  induction u generalizing p with
  | step s u ih =>
    subst_vars
    have run : SplitRun _ (.App p a) := ⟨.step s u,v⟩
    cases s with
    | rule => contradiction
    | beta => exact .inr ⟨_,_,.done (by intro _ t; cases t),run.beta⟩
    | appFn t =>
      have next := run.after (.appFn t)
      rcases ih next.erased rfl rfl with n|⟨_,_,w,h⟩
      · exact .inl ((Neutral.after (inst_step (fun _ => rfl) natLoop t)).mpr n)
      · exact .inr ⟨_,_,.more t w,h⟩
  | freeze h k =>
    subst_vars
    cases h with
    | app f => cases k with | app l => exact .inl (frozenNeutral f l).1
  | _ => contradiction

/-- A failed J test forces a genuine release inside its path.
After erasure the path must contract and the branch must finish
every projection still pending at the J. -/
theorem SplitRun.path {i m b p} (r : SplitRun i (.J m b p))
    (n : LoopNeutral p) (nv : LoopNonVar p) :
    (∃ z q, Whnf bare p z ∧ Release z q ∧ Head z) ∧
    Raw.path (inst (erase oneLoop) p) ∧ ProbeRun true i (inst (erase oneLoop) b) := by
  refine ⟨?_,ProbeRun.path (m := inst (erase oneLoop) m) r.erased⟩
  have u := r.live
  clear r
  generalize eq : Expr.J m b p = z at u
  generalize he : false = e at u
  induction u generalizing p with
  | step s _ ih =>
    subst_vars
    cases s with
    | j => exact (n.noPath ⟨_,_,.done (by intro _ l; cases l)⟩).elim
    | path t =>
      have step := inst_step (fun _ => rfl) natLoop t
      obtain ⟨_,_,w,h,k⟩ := ih ((Neutral.after step).mp n)
        (fun j v => nv j (.more step v)) rfl rfl
      exact ⟨_,_,.more t w,h,k⟩
  | freeze h k =>
    subst_vars
    cases k with
    | j l =>
      obtain ⟨_,s⟩ := h.release
      cases s with
      | slot => exact (nv 0 (.done Head.var.stop)).elim
      | path a => exact ⟨_,_,.done l.stop,a,l⟩
  | _ => contradiction

def PairLoss (f : Expr) (i : Probe) (p : Expr) :=
  ∀ P a b A B, Whnf bare p (.Pair P a b) →
    HasType bare loops.raw (.Pair P a b) (.Sigma A B) →
    FocusTest i (B.subst [.Fst (.Pair P a b)]) → ¬ Room f i b

theorem PairLoss.endpoint {f i p A B} (h : PairLoss f i p) (r : SplitRun i (.Snd p))
    (n : ¬ LoopNeutral p) (pt : HasType bare loops.raw p (.Sigma A B))
    (t : FocusTest i (B.subst [.Fst p])) :
    ∃ P a b, Whnf bare p (.Pair P a b) ∧ SplitRun i b ∧
      (Room f i b → ¬ HasType bare loops.raw (.Pair P a b) (.Sigma A B)) := by
  obtain ⟨P,a,b,w,u⟩ := r.snd n
  have frame {x y} (j : Joins x y) : Joins (.Fst x) (.Fst y) := by
    induction j with
    | same => exact .same
    | left s _ ih => exact .left (.fstArg s) ih
    | right s _ ih => exact .right (.fstArg s) ih
  have rel := (frame (Joins.ofWhnf w (.done (by intro _ s; cases s)))).related (.direct (.fst pt))
  exact ⟨_,_,_,w,u,fun room qt => h _ _ _ _ _ w qt (rel.fiber (.inr pt) t) room⟩

def ApplicationLoss (f : Expr) (i : Probe) (p : Expr) :=
  ∀ C b A B z q S, Whnf bare p (.Lam C b) →
    HasType bare loops.raw (.Lam C b) (.Pi A B) → HasType bare loops.raw z A →
    FocusTest i (B.subst [z]) → Room f i q → ¬ Rebuild.BetaReplay C z b q S

/-- Common outcomes of ordinary and frozen descent. The fresh and beta
cases retain the actual binder context and the tested body type. -/
inductive ForcingGap (f : Expr) : Prop where
  | frontier : Within f i p → Selected p b → Room f i b →
      Direct bare loops.raw b S → FocusTest i S →
      Replug i b S j w V → Frontier f j w V → BinderStop f j w V → ForcingGap f
  | app : Within f i (.App p a) →
      Projected f i (.App p a) → HasType bare loops.raw p (.Pi A B) →
      HasType bare loops.raw a A → FiberLoss i B a → DistinctSample A a →
      MissingFiber f i B → ApplicationLoss f i p → ForcingGap f
  | snd : Within f i (.Snd p) →
      Projected f i (.Snd p) → HasType bare loops.raw p (.Sigma A B) →
      (¬ LoopNeutral p) → FiberLoss i B (.Fst p) → DistinctSample A (.Fst p) →
      MissingFiber f i B → PairLoss f i p → ForcingGap f
  | path : Within f i (.J m b p) →
      Projected f i (.J m b p) → HasType bare loops.raw p (.Id A x y) →
      HasType bare loops.raw b (.App (.App m x) (.Refl A x)) →
      JScope loops.raw A x H → HasType bare H (fresh (fresh m)) (.Sort v) →
      FocusTest i (.App (.App m y) p) → LoopNeutral p → LoopNonVar p →
      MotiveLoss i m A x y p → PathSeparation i m A x y →
      DistinctSample A y → (∀ C l u, Whnf bare A (.Id C l u) → IdentityCrossing A x y) →
      MissingMotive f i m → ForcingGap f
  | fresh : Within f i (K1.fresh p) →
      Projected f i (K1.fresh p) → loops.raw = A :: G →
      HasType bare G p (.Pi A B) → FocusTest i B →
      Step bare p q → LambdaLoss f i p A G →
      FailedReturn f i (K1.fresh q) B B → Missing f i B → ForcingGap f
  | annotation : Within f i (K1.fresh (.Lam C b)) →
      Projected f i (K1.fresh (.Lam C b)) → loops.raw = A :: G →
      HasType bare G (.Lam C b) (.Pi A B) → FocusTest i B →
      Direct bare (C :: G) b E → FocusTest i E → TailIdentity C → TailForm C → C ≠ A → (∀ k, b ≠ .Var k) →
      (∀ q S, Room f i q → ¬ Rebuild.TailReplay C G b q S) →
      FailedReturn f i b E B → Missing f i B → Missing f i E → ForcingGap f
  | beta : Within f i (.App (.Lam C b) a) →
      Projected f i (.App (.Lam C b) a) → HasType bare loops.raw (.Lam C b) (.Pi A B) →
      HasType bare loops.raw a A → Direct bare (C :: loops.raw) b E →
      FocusTest i (B.subst [a]) → FocusTest i (E.subst [a]) →
      (∀ k, b ≠ .Var k) → (∀ p, b = K1.fresh p → ¬ HasType bare loops.raw p (.Pi A B)) →
      (∀ q S, ¬ Rebuild A a b q S) →
      (∀ U q S, HasType bare loops.raw a U →
        HasType bare (C :: loops.raw) (.Var 0) (U.shift 1 0) → ¬ Rebuild U a b q S) →
      (Room f i (b.subst [a]) → ∀ V, LoopMap i (E.subst [a]) V ∨ LoopMap i (B.subst [a]) V →
        ¬ HasType bare loops.raw (b.subst [a]) V) →
      SubstitutionLoss f i C b A B a → UniformLoss f i C b A B E → ForcingGap f

private theorem returnGap {f i p b S} (small : MinimalTest f) (clear : ¬ ForcingGap f)
    (prefixFrame : Within f i p) (select : Selected p b) (r : Room f i b) (h : HasType bare loops.raw b S) (t : FocusTest i S) : False := by
  obtain ⟨_,v,d⟩ := directFocus h t
  exact small.frontier r v d (fun _ _ _ u gap =>
    gap.binderStop (fun stop => clear (.frontier prefixFrame select r v d u gap stop)))

private theorem missingAt {f i p T} (small : MinimalTest f) (clear : ¬ ForcingGap f)
    (r : Within f i p) (site : ReturnSite p T) (t : LoopTrace i T) : Missing f i T :=
  fun _ _ room l h => returnGap small clear r (.independent site t l h) room h ((l.trace t).focus h)

private theorem projectedAt {f i p T} (small : MinimalTest f) (clear : ¬ ForcingGap f)
    (r : Within f i p) (site : ReturnSite p T) (t : FocusTest i T)
    (h : Direct bare loops.raw p T) : Projected f i p :=
  (missingAt small clear r site t.trace).projected r (.direct h)

private theorem applicationLoss {f i p a} (small : MinimalTest f) (clear : ¬ ForcingGap f)
    (r : Within f i (.App p a)) : ApplicationLoss f i p := by
  intro C b A B z q S w ft at' test room replay
  exact returnGap small clear r (.appResult w replay) room replay.typed (replay.beta ft at' test)

private theorem pairLoss {f i p} (small : MinimalTest f) (clear : ¬ ForcingGap f)
    (r : Within f i (.Snd p)) : PairLoss f i p := by
  intro P a b A B w pt test room
  obtain ⟨_,ht,t⟩ := (pairFocus pt).2 test
  exact returnGap small clear r (.sndResult w) room ht t

theorem DemandGap.forcing {f g T} (d : DemandGap f g T) (small : MinimalTest f) :
    ¬ ¬ ForcingGap f := by
  intro clear
  cases d with
  | app e ft _ _ a _ gap no =>
    exact clear (.app e.within
      (projectedAt small clear e.within (.app ft) gap.1 (.app ft a)) ft a
      (fiberLoss gap.1 (fun h => no (h.sampleFiber ft)) gap)
      (distinctSample a (fun h => gap.2 (.ElimEmpty .Nat .Zero) Head.empty.neutral
        (by intro l w; cases whnf_unique (.done Head.empty.stop) w)
        (sampledFocus (.inl ft) h gap.1)))
      (fun _ => missingAt small clear e.within (.app ft)) (applicationLoss small clear e.within))
  | path e pt r k j mt c bt no rel _ =>
    have t := directFocusTest c e.test
    have loss := motiveLoss t bt no (fun _ => rel)
    have n := (frozenNeutral r.frozen k).1
    have apart := distinctTarget pt (fun s => sampleNoLoop (loss.target pt j mt n t s sampleQuiet).1)
    exact clear (.path e.within
      (projectedAt small clear e.within .motive t (.j pt j mt bt))
      pt bt j mt t n (loss.nonVar pt j mt t) loss (loss.separation pt j mt n t)
      apart (small.identityPath e.within pt (loss.unrelated (loss.nonVar pt j mt t)) apart)
      (fun _ _ => missingAt small clear e.within .motive))
  | jBranch e _ _ _ gap =>
    obtain ⟨_,_,v,t⟩ := gap.below
    exact returnGap small clear e.within .path (e.within.sub (by simp only [natDepth]; omega)
      (by simp only [Expr.J.sizeOf_spec]; omega)) (.direct v) t
  | base e _ _ _ gap =>
    obtain ⟨_,_,v,t⟩ := gap.below
    exact returnGap small clear e.within (.nat (n := 0)) (e.within.sub
      (by simp only [iterateNat,natDepth]; omega)
      (by simp only [iterateNat,Expr.ElimNat.sizeOf_spec]; omega)) (.direct v) t

private theorem natReturn {f i m b s p T} (small : MinimalTest f) (clear : ¬ ForcingGap f)
    (r : Within f i (.ElimNat m b s p)) (h : HasType bare loops.raw (.ElimNat m b s p) T)
    (t : FocusTest i T) : False := by
  rcases testedNatFocus h t with u|⟨bt,v⟩
  · obtain ⟨n,ht,v⟩ := unrollFocus h t u
    apply returnGap small clear r (.nat (n := n+1)) _ ht v
    left
    have le := iterateDepth s b (n+1)
    have depth := r.bounds.1
    rw [natDepth] at depth
    omega
  · exact returnGap small clear r (.nat (n := 0)) (r.sub (by simp only [iterateNat,natDepth]; omega)
      (by simp only [iterateNat,Expr.ElimNat.sizeOf_spec]; omega)) bt v

private theorem freshReturn {f i p A G B q} (small : MinimalTest f) (clear : ¬ ForcingGap f)
    (r : Within f i (fresh p)) (ctx : loops.raw = A :: G)
    (ft : HasType bare G p (.Pi A B)) (d : FocusTest i B)
    (s : Step bare (fresh p) q) : False := by
  have body {C b} (e : p = .Lam C b) : False := by
    subst p
    obtain ⟨E,u,t,v⟩ := freshBodyFocus ctx ft d
    have room := r.smaller (freshSmaller C b)
    have back {V} (h : HasType bare loops.raw b V) (test : FocusTest i V) :=
      returnGap small clear r .freshBody room h test
    apply clear
    have tail := freshAnnotation ctx ft d
    refine .annotation r (projectedAt small clear r (.fresh ctx ft) d (ctx.symm ▸ Direct.freshApp ft))
      ctx ft d u t tail (freshForm ctx ft tail) ?_ ?_ ?_ ?_
      (missingAt small clear r (.fresh ctx ft) d.trace)
      (missingAt small clear r (.annotation ctx u) t.trace)
    · rintro rfl
      exact back (ctx.symm ▸ HasType.direct u) t
    · rintro k rfl
      cases k with
      | zero =>
        exact returnGap small clear r .freshBody room (.direct (.var (i := 0) rfl)) (v rfl)
      | succ k =>
        cases u with
        | var h =>
          have eq : A :: G = loops.raw := ctx.symm
          exact back (eq ▸ HasType.direct (.var (G := A :: G) (i := k+1) h)) t
    · intro q S room replay
      exact returnGap small clear r (.tail ctx ft replay) room replay.typed (replay.tail ctx ft d)
    · intro q V j room rel h
      exact returnGap small clear r (.bodyJoin j) room h
        (rel.elim (fun l => l.focus t h) (fun l => l.focus d h))
  unfold fresh at s
  generalize e : p.shift 1 0 = z at s
  cases s with
  | rule => contradiction
  | beta =>
    cases p <;> try contradiction
    exact body rfl
  | appFn step =>
    subst z
    obtain ⟨w,l⟩ := unshiftStep step
    apply clear
    refine .fresh r (projectedAt small clear r (.fresh ctx ft) d (ctx.symm ▸ Direct.freshApp ft))
      ctx ft d l ⟨?_,?_⟩ ?_ (missingAt small clear r (.fresh ctx ft) d.trace)
    · intro b B w t test room
      obtain ⟨_,v,u,_⟩ := freshBodyFocus ctx t test
      exact returnGap small clear r (.endpoint w) room (ctx.symm ▸ HasType.direct v) u
    · intro C b B w t test q S room replay
      exact returnGap small clear r (.endpointReplay w replay) room replay.typed
        (replay.tail ctx t test)
    intro q V j room rel h
    exact returnGap small clear r (.stepJoin l j) room h ((rel.elim id id).focus d h)

private theorem betaReturn {f i C b a A B} (small : MinimalTest f) (clear : ¬ ForcingGap f)
    (r : Within f i (.App (.Lam C b) a)) (ft : HasType bare loops.raw (.Lam C b) (.Pi A B))
    (at' : HasType bare loops.raw a A) (t : FocusTest i (B.subst [a])) : False := by
  obtain ⟨E,u,uniform⟩ := uniformBeta ft
  have v := (uniform a i (Joins.same.related at')).2 t.trace
  have back {U q S} (build : Rebuild U a b q S) (ut : HasType bare loops.raw a U)
      (test : FocusTest i S) : False :=
    returnGap small clear r (.rebuild build) (r.smaller build.smaller) (build.typed ut) test
  apply clear
  refine .beta r (projectedAt small clear r (.app ft) t (.app ft at')) ft at' u t v ?_ ?_
    (fun _ _ z => back z at' (z.focus ft at' t))
    (fun _ _ _ ut vt z => back z ut (z.alternateFocus ft at' t ut vt))
    (fun room _ rel h => returnGap small clear r .beta room h
      (rel.elim (fun l => l.focus v h) (fun l => l.focus t h))) ?_ ?_
  · rintro k rfl
    cases k with
    | zero => exact back .param at' (Rebuild.param.focus ft at' t)
    | succ k =>
      cases u with
      | var h =>
        exact returnGap small clear r .outerVar (r.sub (Nat.zero_le _) (by
          rw [Expr.App.sizeOf_spec,Expr.Lam.sizeOf_spec,Expr.Var.sizeOf_spec,
            Expr.Var.sizeOf_spec,sizeOf_nat,sizeOf_nat]
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_self k) 1)
            (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_left _ _)
              (Nat.le_add_right _ _)))))
          (.direct (.var h)) (dropVarFocus v)
  · rintro p rfl h
    exact returnGap small clear r .eta (r.smaller (freshBetaSmaller _ _ _))
      (.direct (.app h at')) t

  · intro z rel
    have tz := rel.fiber (.inl ft) t
    have te := (uniform z i rel.selfRight).2 tz.trace
    refine ⟨E,u,tz,te,?_⟩
    intro q V j room m h
    exact returnGap small clear r (.relatedJoin ft rel j) room h
      (m.elim (fun l => l.focus te h) (fun l => l.focus tz h))

  · refine ⟨u,uniform,(fun _ => missingAt small clear r (.app ft)),
      (fun _ => missingAt small clear r (.body u)),?_,?_,?_⟩
    · intro z q S zt tz room build
      exact returnGap small clear r (.alternate ft zt tz build) room (build.typed zt)
        (build.focus ft zt tz)
    · intro z q S zt tz room replay
      exact returnGap small clear r (.replay ft zt tz replay) room replay.typed
        (replay.beta ft zt tz)
    · intro z U q S zt tz start room build
      have sel := Selected.expansion (a := a) ft zt tz build
      rcases start with rfl|⟨ut,vt⟩
      · exact returnGap small clear r sel room (build.typed zt) (build.focus ft zt tz)
      · exact returnGap small clear r sel room (build.typed ut) (build.alternateFocus ft zt tz ut vt)

/-- Follow the ordinary contraction down to its redex unless a test
fails first. Pair and J redexes always return a smaller tested term.
For Nat the returned iteration need only decrease Nat depth. -/
theorem MinimalTest.ordinary {f p q} (small : MinimalTest f) (clear : ¬ ForcingGap f)
    (step : Step bare p q) :
    ∀ {i T}, Within f i p → HasType bare loops.raw p T → FocusTest i T → False := by
  induction step with
  | rule => contradiction
  | delta _ e => contradiction
  | @beta C b a =>
    intro i T r h t
    obtain ⟨_,v,d⟩ := directFocus h t
    have s : Step bare (.App (.Lam C b) a) (b.subst [a]) := .beta
    generalize eq : Expr.Lam C b = g at v r s
    cases v with
    | freshApp ft => exact freshReturn small clear r rfl ft d s
    | app ft at' =>
      subst g
      exact betaReturn small clear r ft at' d
  | fst =>
    intro i T r h t
    obtain ⟨_,v,d⟩ := directFocus h t
    cases v with
    | fst u =>
      obtain ⟨_,w,test⟩ := (pairFocus u).1 d
      exact returnGap small clear r .fst (r.sub (by simp only [natDepth]; omega)
        (by simp only [Expr.Fst.sizeOf_spec,Expr.Pair.sizeOf_spec]; omega)) w test
  | snd =>
    intro i T r h t
    obtain ⟨_,v,d⟩ := directFocus h t
    cases v with
    | snd u =>
      obtain ⟨_,w,test⟩ := (pairFocus u).2 d
      exact returnGap small clear r .snd (r.sub (by simp only [natDepth]; omega)
        (by simp only [Expr.Snd.sizeOf_spec,Expr.Pair.sizeOf_spec]; omega)) w test
  | j =>
    intro i T r h t
    obtain ⟨_,bt,v⟩ := pathFocus h t ⟨_,_,.done (by intro _ s; cases s)⟩
    exact returnGap small clear r .path (r.sub (by simp only [natDepth]; omega)
      (by simp only [Expr.J.sizeOf_spec]; omega)) bt v
  | zero | litZero | succ | litSucc | target =>
    intro i T r h t
    exact natReturn small clear r h t
  | squash | packed =>
    intro i T _ h t
    obtain ⟨_,v,d⟩ := directFocus h t
    cases v with | elimSquash => exact noFocusSquash d
  | unpack | inner =>
    intro i T _ h t
    obtain ⟨_,v,d⟩ := directFocus h t
    cases v with | unsquashEmpty => exact noFocusEmpty d
  | appFn s ih =>
    intro i T r h t
    obtain ⟨_,v,d⟩ := directFocus h t
    cases v with
    | freshApp ft => exact freshReturn small clear r rfl ft d (.appFn s)
    | app ft at' =>
      have no := fun test => ih (.app r at' test) ft test
      exact clear (.app r (projectedAt small clear r (.app ft) d (.app ft at')) ft at'
        (fiberLoss d (fun h => no (h.sampleFiber ft))
        ⟨d,fun _ n v t => no (appFocus ft n v t)⟩)
        (distinctSample at' (fun h => no ((sampledFocus (.inl ft) h d).trace.sampleFiber ft)))
        (fun _ => missingAt small clear r (.app ft)) (applicationLoss small clear r))
  | fstArg _ ih =>
    intro i T r h t
    obtain ⟨_,v,d⟩ := directFocus h t
    cases v with
    | fst u =>
      exact ih (.fst r (fstFocus u d)) u (fstFocus u d)
  | sndArg _ ih =>
    intro i T r h t
    obtain ⟨_,v,d⟩ := directFocus h t
    cases v with
    | snd u =>
      have no := fun test => ih (.snd r test) u test
      exact clear (.snd r (projectedAt small clear r (.snd u) d (.snd u)) u (fun n => no (sndFocus u n d))
        (fiberLoss d (fun h => no (h.sndFiber u)) ⟨d,fun _ n v t => no (sigmaSampleFocus u n v t)⟩)
        (distinctSample (.direct (.fst u)) (fun h => no ((sampledFocus (.inr u) h d).trace.sndFiber u)))
        (fun _ => missingAt small clear r (.snd u)) (pairLoss small clear r))
  | path =>
    intro i T r h t
    obtain ⟨_,v,d⟩ := directFocus h t
    cases v with
    | j pt j mt bt =>
      have no := fun test => returnGap small clear r .path (r.sub (by simp only [natDepth]; omega)
        (by simp only [Expr.J.sizeOf_spec]; omega)) bt test
      rcases testedJ pt j mt (.inl rfl) d with test|⟨n,k⟩
      · exact no test
      have loss := motiveLoss d bt no (fun nv rel => no (k nv rel))
      have apart := distinctTarget pt (fun s => sampleNoLoop (loss.target pt j mt n d s sampleQuiet).1)
      exact clear (.path r (projectedAt small clear r .motive d (.j pt j mt bt))
        pt bt j mt d n (loss.nonVar pt j mt d) loss (loss.separation pt j mt n d)
        apart (small.identityPath r pt (loss.unrelated (loss.nonVar pt j mt d)) apart)
        (fun _ _ => missingAt small clear r .motive))

theorem Obstruction.forcingGap {f T} (o : Obstruction f T) : ¬ ¬ ForcingGap f := by
  intro clear
  have small := o.2.2.2.1
  rcases o.2.2.2.2 with ⟨_,s⟩|⟨spine,_⟩
  · exact small.ordinary clear s .root o.1 o.2.1
  obtain ⟨_,r⟩ := spine.frozen.release
  exact o.demandGap r (fun gap => gap.forcing small clear)

theorem no_last_release_of_forcing_gaps
    (clear : ∀ f T, Obstruction f T → Critical f → ¬ ForcingGap f) :
    ∀ f, HasType bare loops.raw f kGoal → ¬ LastRelease f :=
  fun _ h _ => testedDescent (fun f T o => o.forcingGap (clear f T o o.critical)) h loopTest_goal

theorem exclude_of_forcing_gaps {D : Signature} [Bare D] (ng : ∀ i, D.arity i = none)
    (clear : ∀ f T, Obstruction f T → Critical f → ¬ ForcingGap f) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) :=
  (no_last_release_iff_exclusion ng).mp (no_last_release_of_forcing_gaps clear)

/-- Charge two ticks for a weak-head contraction and one for selecting a
field from a pair. Moving a projection onto the probe saves one tick. -/
inductive Timed : Nat → Probe → Expr → Prop where
  | step : Step bare p q → Timed n i q → Timed (n+2) i p
  | first : Timed n i a → Timed (n+1) (.domain i) (.Pair P a b)
  | second : Timed n i b → Timed (n+1) (.fiber i) (.Pair P a b)
  | finish : Raw.path a → Timed 0 .root (.Refl C a)

theorem ProbeRun.timed {i p} (r : ProbeRun true i p) : ∃ n, Timed n i p := by
  generalize h : true = e at r
  induction r with
  | step s _ ih => obtain ⟨_,t⟩ := ih h; exact ⟨_,.step s t⟩
  | first _ ih => obtain ⟨_,t⟩ := ih h; exact ⟨_,.first t⟩
  | second _ ih => obtain ⟨_,t⟩ := ih h; exact ⟨_,.second t⟩
  | finish p => exact ⟨_,.finish p⟩
  | freeze => contradiction

namespace Timed

theorem run {n i p} (r : Timed n i p) : ProbeRun true i p := by
  induction r with
  | step s _ ih => exact .step s ih
  | first _ ih => exact .first ih
  | second _ ih => exact .second ih
  | finish p => exact .finish p

theorem after {n i p q} (r : Timed n i p) (s : Step bare p q) :
    ∃ m, m < n ∧ Timed m i q := by
  cases r with
  | step t h => cases step_unique s t; exact ⟨_,by omega,h⟩
  | _ => cases s

theorem fst {n i p} (r : Timed n i (.Fst p)) :
    ∃ m, m < n ∧ Timed m (.domain i) p := by
  generalize e : Expr.Fst p = z at r
  induction r generalizing p with
  | step s t ih =>
    subst_vars
    cases s with
    | fst => exact ⟨_,by omega,.first t⟩
    | fstArg u =>
      obtain ⟨_,l,v⟩ := ih rfl
      exact ⟨_,by omega,.step u v⟩
  | _ => contradiction

theorem snd {n i p} (r : Timed n i (.Snd p)) :
    ∃ m, m < n ∧ Timed m (.fiber i) p := by
  generalize e : Expr.Snd p = z at r
  induction r generalizing p with
  | step s t ih =>
    subst_vars
    cases s with
    | snd => exact ⟨_,by omega,.second t⟩
    | sndArg u =>
      obtain ⟨_,l,v⟩ := ih rfl
      exact ⟨_,by omega,.step u v⟩
  | _ => contradiction

theorem branch {n i m b p} (r : Timed n i (.J m b p)) :
    ∃ k, k < n ∧ Timed k i b := by
  generalize e : Expr.J m b p = z at r
  induction r generalizing p with
  | step s t ih =>
    subst_vars
    cases s with
    | j => exact ⟨_,by omega,t⟩
    | path =>
      obtain ⟨_,l,v⟩ := ih rfl
      exact ⟨_,by omega,v⟩
  | _ => contradiction

end Timed

abbrev ErasedTime (n : Nat) (i : Probe) (p : Expr) :=
  Timed n i (inst (erase oneLoop) p)

/-- Minimal across all probes, subjects and types. There is no term
size, Nat depth, conversion or reconstruction requirement. -/
def MinimalTime (n : Nat) :=
  ∀ {k i p T}, k < n → ErasedTime k i p → HasType bare loops.raw p T → FocusTest i T → False

structure ShortestRun (n : Nat) (i : Probe) (p : Expr) : Prop where
  time : ErasedTime n i p
  least : MinimalTime n

namespace ShortestRun

theorem shorter {n i p q} (r : ShortestRun n i p)
    (s : Step bare (inst (erase oneLoop) p) (inst (erase oneLoop) q)) :
    ∃ k, k < n ∧ ErasedTime k i q := r.time.after s

theorem loss {n i p q T} (r : ShortestRun n i p) (s : Step bare p q ∨ Release p q)
    (h : HasType bare loops.raw q T) : ¬ FocusTest i T := by
  obtain ⟨_,l,t⟩ := r.shorter (q := q)
    (s.elim (inst_step (fun _ => rfl) (erase oneLoop)) Release.erase_step)
  exact r.least l t h

theorem noFst {n i p A B} (r : ShortestRun n i (.Fst p))
    (pt : HasType bare loops.raw p (.Sigma A B)) (t : FocusTest i A) : False := by
  obtain ⟨_,l,u⟩ := Timed.fst (p := inst (erase oneLoop) p) r.time
  exact r.least l u pt (fstFocus pt t)

theorem sndLoss {n i p A B} (r : ShortestRun n i (.Snd p))
    (pt : HasType bare loops.raw p (.Sigma A B)) (t : FocusTest i (B.subst [.Fst p])) :
    FiberLoss i B (.Fst p) ∧ DistinctSample A (.Fst p) ∧ ¬ LoopNeutral p := by
  obtain ⟨_,l,u⟩ := Timed.snd (p := inst (erase oneLoop) p) r.time
  have no := fun test => r.least l u pt test
  exact ⟨fiberLoss t (fun h => no (h.sndFiber pt))
    ⟨t,fun _ a v h => no (sigmaSampleFocus pt a v h)⟩,
    distinctSample (.direct (.fst pt)) (fun h => no ((sampledFocus (.inr pt) h t).trace.sndFiber pt)),
    fun a => no (sndFocus pt a t)⟩

theorem pathLoss {n i m b p A x y H v} (r : ShortestRun n i (.J m b p))
    (pt : HasType bare loops.raw p (.Id A x y)) (j : JScope loops.raw A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v))
    (bt : HasType bare loops.raw b (.App (.App m x) (.Refl A x)))
    (t : FocusTest i (.App (.App m y) p)) :
    MotiveLoss i m A x y p ∧ LoopNeutral p ∧ LoopNonVar p ∧
      PathSeparation i m A x y ∧ DistinctSample A y := by
  obtain ⟨_,l,u⟩ := Timed.branch (m := inst (erase oneLoop) m)
    (p := inst (erase oneLoop) p) (b := inst (erase oneLoop) b) r.time
  have no := fun test => r.least l u bt test
  rcases testedJ pt j mt (.inl rfl) t with h|⟨a,k⟩
  · exact (no h).elim
  have loss := motiveLoss t bt no (fun nv rel => no (k nv rel))
  exact ⟨loss,a,loss.nonVar pt j mt t,loss.separation pt j mt a t,
    distinctTarget pt (fun s => sampleNoLoop (loss.target pt j mt a t s sampleQuiet).1)⟩

end ShortestRun

theorem ErasedTime.advance {n i p q} (r : ErasedTime n i p)
    (s : Step bare p q ∨ Release p q) : ∃ k, k < n ∧ ErasedTime k i q :=
  r.after (s.elim (inst_step (fun _ => rfl) (erase oneLoop)) Release.erase_step)

theorem ErasedTime.frame {n i p q} {F : Expr → Expr} (r : ErasedTime n i (F p))
    (lift : ∀ {a b}, Step bare a b → Step bare (F a) (F b)) (w : Whnf bare p q) :
    ∃ k, k ≤ n ∧ ErasedTime k i (F q) := by
  induction w generalizing n with
  | done => exact ⟨_,Nat.le_refl _,r⟩
  | more s _ ih =>
    obtain ⟨_,l,v⟩ := r.advance (.inl (lift s))
    obtain ⟨_,h,t⟩ := ih v
    exact ⟨_,by omega,t⟩

/-- Continue through arbitrary function computation before charging beta.
A frozen function must admit a release in its own right. -/
theorem ErasedTime.application {n i p a} (r : ErasedTime n i (.App p a)) :
    (∃ z q, Whnf bare p z ∧ Release z q) ∨
    ∃ C b k, Whnf bare p (.Lam C b) ∧ k < n ∧ ErasedTime k i (b.subst [a]) := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    have progress : Progress (erase oneLoop) (.App p a) := by
      have u := r.run
      change ProbeRun true _ (.App _ _) at u
      cases u with | step s => exact loop_collapse.progress s rfl
    rcases progress with ⟨_,s⟩|fr
    · obtain ⟨_,l,v⟩ := r.advance (.inl s)
      cases s with
      | rule => contradiction
      | beta => exact .inr ⟨_,_,_,.done (by intro _ t; cases t),l,v⟩
      | appFn t =>
        rcases ih _ l v with ⟨_,_,w,h⟩|⟨_,_,_,w,u,h⟩
        · exact .inl ⟨_,_,.more t w,h⟩
        exact .inr ⟨_,_,_,.more t w,by omega,h⟩
    cases fr with
    | app h =>
      obtain ⟨_,s⟩ := h.release
      exact .inl ⟨_,_,.done h.stuck,s⟩

theorem ErasedTime.freshBody {n i p} (r : ErasedTime n i (fresh p)) :
    ∃ C b k, Whnf bare p (.Lam C b) ∧ k < n ∧ ErasedTime k i b := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    have progress : Progress (erase oneLoop) (fresh p) := by
      have u := r.run
      change ProbeRun true _ (.App _ _) at u
      cases u with | step s => exact loop_collapse.progress s rfl
    rcases progress with ⟨_,s⟩|fr
    · unfold fresh at s
      generalize e : p.shift 1 0 = z at s
      cases s with
      | rule => contradiction
      | beta =>
        cases p <;> try contradiction
        obtain ⟨_,l,v⟩ := r.advance (.inl (freshContract _ _))
        exact ⟨_,_,_,.done (by intro _ t; cases t),l,v⟩
      | appFn step =>
        subst z
        obtain ⟨w,l⟩ := unshiftStep step
        obtain ⟨_,lt,v⟩ := r.advance (q := fresh w) (.inl (.appFn (liftStep l)))
        obtain ⟨_,_,_,u,h,t⟩ := ih _ lt v
        exact ⟨_,_,_,.more l u,by omega,t⟩
    cases fr with
    | app h =>
      obtain ⟨_,s⟩ := h.release
      exact (noShiftRelease s _ rfl).elim

namespace ShortestRun

theorem noPair {n i P a b T} (r : ShortestRun n i (.Pair P a b))
    (h : Direct bare loops.raw (.Pair P a b) T) (t : FocusTest i T) : False := by
  have u := r.time
  change Timed _ _ (.Pair _ _ _) at u
  cases h with
  | pair _ c x y =>
    cases u with
    | step s => cases s
    | first v => exact r.least (Nat.lt_succ_self _) v x (t.sigmaDomain (.inr ⟨_,c⟩))
    | second v => exact r.least (Nat.lt_succ_self _) v y (t.sigmaFiber (.inr ⟨_,c⟩) x)

/-- At a computed pair the original typing is impossible, even when
the selected field is larger than the entire starting term. -/
theorem pairEndpoint {n i p A B P a b} (r : ShortestRun n i (.Snd p))
    (pt : HasType bare loops.raw p (.Sigma A B)) (t : FocusTest i (B.subst [.Fst p]))
    (w : Whnf bare p (.Pair P a b)) : ¬ HasType bare loops.raw (.Pair P a b) (.Sigma A B) := by
  intro qt
  have frame {x y} (j : Joins x y) : Joins (.Fst x) (.Fst y) := by
    induction j with
    | same => exact .same
    | left s _ ih => exact .left (.fstArg s) ih
    | right s _ ih => exact .right (.fstArg s) ih
  have rel := (frame (Joins.ofWhnf w (.done (by intro _ s; cases s)))).related (.direct (.fst pt))
  obtain ⟨_,ht,d⟩ := (pairFocus qt).2 (rel.fiber (.inr pt) t)
  obtain ⟨_,l,v⟩ := r.time.frame (F := Expr.Snd) Step.sndArg w
  obtain ⟨_,k,u⟩ := v.advance (.inl .snd)
  exact r.least (by omega) u ht d

theorem freshEndpoint {n i p A G C b} (r : ShortestRun n i (fresh p))
    (ctx : loops.raw = A :: G) (w : Whnf bare p (.Lam C b)) :
    ∀ B, HasType bare G (.Lam C b) (.Pi A B) → FocusTest i B →
      C ≠ A ∧ ∀ q S, inst (erase oneLoop) q = inst (erase oneLoop) b →
        ¬ Rebuild.TailReplay C G b q S := by
  obtain ⟨_,l,v⟩ := r.time.frame (F := fresh) (fun s => .appFn (liftStep s)) w
  obtain ⟨_,k,u⟩ := v.advance (.inl (freshContract _ _))
  intro B ft d
  constructor
  · rintro rfl
    obtain ⟨_,h,t,_⟩ := freshBodyFocus ctx ft d
    exact r.least (by omega) u (ctx.symm ▸ HasType.direct h) t
  intro q S e replay
  unfold ErasedTime at u
  rw [← e] at u
  exact r.least (by omega) u replay.typed (replay.tail ctx ft d)

theorem betaEndpoint {n i p a C b A B} (r : ShortestRun n i (.App p a))
    (w : Whnf bare p (.Lam C b)) (ft : HasType bare loops.raw (.Lam C b) (.Pi A B))
    (at' : HasType bare loops.raw a A) (d : FocusTest i (B.subst [a])) :
    ∀ q S, inst (erase oneLoop) q = inst (erase oneLoop) (b.subst [a]) →
      ¬ Rebuild.BetaReplay C a b q S := by
  obtain ⟨_,l,v⟩ := r.time.frame (F := fun f => .App f a) Step.appFn w
  obtain ⟨_,k,u⟩ := v.advance (.inl .beta)
  intro q S e replay
  unfold ErasedTime at u
  rw [← e] at u
  exact r.least (by omega) u replay.typed (replay.beta ft at' d)

end ShortestRun

theorem ErasedTime.progress {n i p} (r : ErasedTime n i p) :
    Progress (erase oneLoop) p ∨ (∃ P a b, p = .Pair P a b) ∨
      (i = .root ∧ ∃ C a, p = .Refl C a) := by
  unfold ErasedTime at r
  generalize eq : inst (erase oneLoop) p = z at r
  cases r with
  | step s => exact .inl (loop_collapse.progress s eq)
  | first | second =>
    right; left
    cases p <;> try contradiction
    · rw [inst_var] at eq
      rename_i j
      match j with
      | 0 | 1 | 2 | _+3 => contradiction
    exact ⟨_,_,_,rfl⟩
  | @finish a C h =>
    right; right
    cases p <;> try contradiction
    · rw [inst_var] at eq
      rename_i j
      match j with
      | 0 =>
        change Expr.Refl (.Unit .zero) (.Triv .zero) = .Refl C a at eq
        cases eq
        obtain ⟨_,_,t⟩ := h
        cases t with | more s => cases s
      | 1 | 2 | _+3 => contradiction
    exact ⟨rfl,_,_,rfl⟩

def ForcingMove (p q : Expr) := Step bare p q ∨ Release p q

theorem ShortestRun.natLoss {n i m b s p v} (r : ShortestRun n i (.ElimNat m b s p))
    (mt : HasType bare (.Nat :: loops.raw) (fresh m) (.Sort v))
    (bt : HasType bare loops.raw b (.App m .Zero))
    (st : HasType bare loops.raw s (natStep m)) (pt : HasType bare loops.raw p .Nat)
    (t : FocusTest i (.App m p)) :
    ∃ q, ForcingMove p q ∧ ¬ HasType bare loops.raw q .Nat := by
  have target {q} (s : ForcingMove p q) : ¬ HasType bare loops.raw q .Nat := by
    intro qt
    exact r.loss (s.imp Step.target Release.target) (.direct (.elimNat mt bt st qt))
      (natIndexFocus mt pt qt t (s.imp_right Release.frozen))
  rcases r.time.progress with (⟨q,u⟩|fr)|⟨_,_,_,e⟩|⟨_,_,_,w⟩
  · have stop (h : ∀ z, ¬ Step bare p z) : False := by
      obtain ⟨_,a,d⟩ := natContractFocus mt bt st pt t u h
      exact r.loss (.inl u) a d
    cases u with
    | target l => exact ⟨_,.inl l,target (.inl l)⟩
    | _ => exact (stop (by intro _ l; cases l)).elim
  · cases fr with
    | target h =>
      obtain ⟨_,u⟩ := h.release
      exact ⟨_,.inr u,target (.inr u)⟩
  · contradiction
  · contradiction

/-- A term may precompute weak-head steps at any depth. In particular,
the substitution lemma must allow an argument to be copied or dropped. -/
inductive Ahead : Expr → Expr → Prop where
  | var : Ahead (.Var i) (.Var i)
  | const : Ahead (.Const i l) (.Const i l)
  | sort : Ahead (.Sort u) (.Sort u)
  | pi : Ahead A A' → Ahead B B' → Ahead (.Pi A B) (.Pi A' B')
  | lam : Ahead A A' → Ahead b b' → Ahead (.Lam A b) (.Lam A' b')
  | app : Ahead f f' → Ahead a a' → Ahead (.App f a) (.App f' a')
  | sigma : Ahead A A' → Ahead B B' → Ahead (.Sigma A B) (.Sigma A' B')
  | pair : Ahead P P' → Ahead a a' → Ahead b b' → Ahead (.Pair P a b) (.Pair P' a' b')
  | fst : Ahead p p' → Ahead (.Fst p) (.Fst p')
  | snd : Ahead p p' → Ahead (.Snd p) (.Snd p')
  | unit : Ahead (.Unit u) (.Unit u)
  | triv : Ahead (.Triv u) (.Triv u)
  | empty : Ahead (.Empty u) (.Empty u)
  | elimEmpty : Ahead m m' → Ahead p p' → Ahead (.ElimEmpty m p) (.ElimEmpty m' p')
  | id : Ahead A A' → Ahead x x' → Ahead y y' → Ahead (.Id A x y) (.Id A' x' y')
  | refl : Ahead A A' → Ahead x x' → Ahead (.Refl A x) (.Refl A' x')
  | j : Ahead m m' → Ahead b b' → Ahead p p' → Ahead (.J m b p) (.J m' b' p')
  | sEq : Ahead A A' → Ahead x x' → Ahead y y' → Ahead (.SEq A x y) (.SEq A' x' y')
  | sRefl : Ahead A A' → Ahead x x' → Ahead (.SRefl A x) (.SRefl A' x')
  | sEmpty : Ahead (.SEmpty u) (.SEmpty u)
  | elimSEmpty : Ahead m m' → Ahead p p' → Ahead (.ElimSEmpty m p) (.ElimSEmpty m' p')
  | squash : Ahead A A' → Ahead (.Squash A) (.Squash A')
  | mkSquash : Ahead A A' → Ahead x x' → Ahead (.MkSquash A x) (.MkSquash A' x')
  | elimSquash : Ahead m m' → Ahead b b' → Ahead p p' → Ahead (.ElimSquash m b p) (.ElimSquash m' b' p')
  | unsquashEmpty : Ahead p p' → Ahead (.UnsquashEmpty p) (.UnsquashEmpty p')
  | nat : Ahead (.Nat) (.Nat)
  | zero : Ahead (.Zero) (.Zero)
  | succ : Ahead p p' → Ahead (.Succ p) (.Succ p')
  | natLit : Ahead (.NatLit i) (.NatLit i)
  | elimNat : Ahead m m' → Ahead b b' → Ahead s s' → Ahead p p' → Ahead (.ElimNat m b s p) (.ElimNat m' b' s' p')
  | skip : Step bare p q → Ahead q z → Ahead p z

namespace Ahead

theorem same (p : Expr) : Ahead p p := by
  induction p <;> constructor <;> assumption

private theorem addShift (p : Expr) (a b d : Nat) :
    (p.shift a d).shift b d = p.shift (a+b) d := by
  simp only [Expr.shift]
  induction p generalizing d <;> simp only [Expr.mapVars, *] <;> try rfl
  rename_i i
  split
  · simp [Expr.mapVars, *]
  · simp [Expr.mapVars,show ¬ i + a < d by omega,Nat.add_assoc]

private theorem under (ρ : Raw.Env) (d : Nat) (p : Expr) (k : Nat) :
    inst (fun i => if i < d then .Var i else (ρ (i-d)).shift d 0) p k =
      inst ρ p (d+k) := by
  unfold inst
  induction p generalizing k <;> simp only [Expr.mapVars,Nat.add_assoc, *] <;> try rfl
  case Var i =>
    by_cases h : i < k
    · simp [h,show i < d+k by omega]
    by_cases l : i < d+k
    · simp [h,l,show i-k < d by omega,Expr.shift,Expr.mapVars,show i-k+k=i by omega]
    simp [h,l,show ¬ i-k < d by omega,addShift,show i-k-d=i-(d+k) by omega]

private theorem underStep {p q} (s : Step bare p q) (ρ : Raw.Env) (d : Nat) :
    Step bare (inst ρ p d) (inst ρ q d) := by
  simpa only [under,Nat.add_zero] using inst_step (fun _ => rfl)
    (fun i => if i < d then .Var i else (ρ (i-d)).shift d 0) s

theorem shift {p q} (h : Ahead p q) (n d : Nat) :
    Ahead (p.shift n d) (q.shift n d) := by
  have eq (x : Expr) (k : Nat) : inst (fun i => .Var (i+n)) x k = x.shift n k := by
    unfold inst Expr.shift
    congr 1
    funext c i
    split
    · rfl
    · simp [Expr.mapVars, show i-c+n+c = i+n by omega]
  induction h generalizing d with
  | skip s _ ih =>
    apply skip _ (ih d)
    simpa only [eq] using underStep s (fun i => .Var (i+n)) d
  | var => exact same _
  | _ => constructor <;> apply_assumption

theorem instantiate {p q} (h : Ahead p q) {ρ σ : Raw.Env}
    (e : ∀ i, Ahead (ρ i) (σ i)) (d : Nat) : Ahead (inst ρ p d) (inst σ q d) := by
  induction h generalizing d with
  | skip s _ ih => exact .skip (underStep s ρ d) (ih d)
  | var =>
    simp only [inst,Expr.mapVars]
    split
    · exact .var
    · exact (e _).shift _ _
  | _ => constructor <;> apply_assumption

theorem beta {b c x y : Expr} (h : Ahead b c) (a : Ahead x y) :
    Ahead (b.subst [x]) (c.subst [y]) := by
  have id (p : Expr) (d : Nat) : inst Expr.Var p d = p := by
    unfold inst
    induction p generalizing d <;> simp only [Expr.mapVars, *] <;> try rfl
    rename_i i
    split
    · rfl
    · simp [Expr.shift,Expr.mapVars, Nat.sub_add_cancel (by omega : d ≤ i)]
  rw [← id b 1,← id c 1,Raw.inst_body,Raw.inst_body]
  apply h.instantiate
  intro i
  cases i
  · exact a
  · exact .var


/-- Each source contraction is matched by zero or one contractions. -/
theorem step {p q z} (s : Step bare p q) (h : Ahead p z) :
    Ahead q z ∨ ∃ w, Step bare z w ∧ Ahead q w := by
  induction s generalizing z with
  | rule => contradiction
  | delta _ e => contradiction
  | beta =>
    cases h with
    | skip t h => cases step_unique Step.beta t; exact .inl h
    | app f a =>
      cases f with
      | skip t => cases t
      | lam _ b => exact .inr ⟨_,.beta,b.beta a⟩
  | fst =>
    cases h with
    | skip t h => cases step_unique Step.fst t; exact .inl h
    | fst p =>
      cases p with
      | skip t => cases t
      | pair _ a _ => exact .inr ⟨_,.fst,a⟩
  | snd =>
    cases h with
    | skip t h => cases step_unique Step.snd t; exact .inl h
    | snd p =>
      cases p with
      | skip t => cases t
      | pair _ _ b => exact .inr ⟨_,.snd,b⟩
  | j =>
    cases h with
    | skip t h => cases step_unique Step.j t; exact .inl h
    | j _ b p =>
      cases p with
      | skip t => cases t
      | refl => exact .inr ⟨_,.j,b⟩
  | squash =>
    cases h with
    | skip t h => cases step_unique Step.squash t; exact .inl h
    | elimSquash _ b p =>
      cases p with
      | skip t => cases t
      | mkSquash _ a => exact .inr ⟨_,.squash,.app b a⟩
  | unpack =>
    cases h with
    | skip t h => cases step_unique Step.unpack t; exact .inl h
    | unsquashEmpty p =>
      cases p with
      | skip t => cases t
      | mkSquash _ a => exact .inr ⟨_,.unpack,a⟩
  | zero =>
    cases h with
    | skip t h => cases step_unique Step.zero t; exact .inl h
    | elimNat _ b _ p =>
      cases p with
      | skip t => cases t
      | zero => exact .inr ⟨_,.zero,b⟩
  | litZero =>
    cases h with
    | skip t h => cases step_unique Step.litZero t; exact .inl h
    | elimNat _ b _ p =>
      cases p with
      | skip t => cases t
      | natLit => exact .inr ⟨_,.litZero,b⟩
  | succ =>
    cases h with
    | skip t h => cases step_unique Step.succ t; exact .inl h
    | elimNat m b s p =>
      cases p with
      | skip t => cases t
      | succ a => exact .inr ⟨_,.succ,.app (.app s a) (.elimNat m b s a)⟩
  | litSucc =>
    cases h with
    | skip t h => cases step_unique Step.litSucc t; exact .inl h
    | elimNat m b s p =>
      cases p with
      | skip t => cases t
      | natLit => exact .inr ⟨_,.litSucc,.app (.app s .natLit) (.elimNat m b s .natLit)⟩
  | appFn u ih =>
    cases h with
    | skip t h => cases step_unique (Step.appFn u) t; exact .inl h
    | app p a =>
      rcases ih p with v|⟨_,t,v⟩
      · exact .inl (.app v a)
      · exact .inr ⟨_,.appFn t,.app v a⟩
  | fstArg u ih =>
    cases h with
    | skip t h => cases step_unique (Step.fstArg u) t; exact .inl h
    | fst p =>
      rcases ih p with v|⟨_,t,v⟩
      · exact .inl (.fst v)
      · exact .inr ⟨_,.fstArg t,.fst v⟩
  | sndArg u ih =>
    cases h with
    | skip t h => cases step_unique (Step.sndArg u) t; exact .inl h
    | snd p =>
      rcases ih p with v|⟨_,t,v⟩
      · exact .inl (.snd v)
      · exact .inr ⟨_,.sndArg t,.snd v⟩
  | path u ih =>
    cases h with
    | skip t h => cases step_unique (Step.path u) t; exact .inl h
    | j m b p =>
      rcases ih p with v|⟨_,t,v⟩
      · exact .inl (.j m b v)
      · exact .inr ⟨_,.path t,.j m b v⟩
  | packed u ih =>
    cases h with
    | skip t h => cases step_unique (Step.packed u) t; exact .inl h
    | elimSquash m b p =>
      rcases ih p with v|⟨_,t,v⟩
      · exact .inl (.elimSquash m b v)
      · exact .inr ⟨_,.packed t,.elimSquash m b v⟩
  | inner u ih =>
    cases h with
    | skip t h => cases step_unique (Step.inner u) t; exact .inl h
    | unsquashEmpty p =>
      rcases ih p with v|⟨_,t,v⟩
      · exact .inl (.unsquashEmpty v)
      · exact .inr ⟨_,.inner t,.unsquashEmpty v⟩
  | target u ih =>
    cases h with
    | skip t h => cases step_unique (Step.target u) t; exact .inl h
    | elimNat m b s p =>
      rcases ih p with v|⟨_,t,v⟩
      · exact .inl (.elimNat m b s v)
      · exact .inr ⟨_,.target t,.elimNat m b s v⟩

theorem path {p q} (h : Ahead p q) (a : Raw.path p) : Raw.path q := by
  obtain ⟨C,x,w⟩ := a
  generalize e : Expr.Refl C x = z at w
  induction w generalizing q with
  | done =>
    subst_vars
    cases h with
    | skip t => cases t
    | refl => exact ⟨_,_,.done (by intro _ s; cases s)⟩
  | more s _ ih =>
    rcases step s h with v|⟨_,t,v⟩
    · exact ih v e
    obtain ⟨_,_,u⟩ := ih v e
    exact ⟨_,_,.more t u⟩

theorem timed {n i p q} (h : Ahead p q) (r : Timed n i p) :
    ∃ k, k ≤ n ∧ Timed k i q := by
  induction r generalizing q with
  | step s _ ih =>
    rcases step s h with v|⟨_,t,v⟩
    · obtain ⟨_,l,u⟩ := ih v
      exact ⟨_,by omega,u⟩
    obtain ⟨_,l,u⟩ := ih v
    exact ⟨_,by omega,.step t u⟩
  | first _ ih =>
    cases h with
    | skip t => cases t
    | pair _ a _ =>
      obtain ⟨_,l,u⟩ := ih a
      exact ⟨_,by omega,.first u⟩
  | second _ ih =>
    cases h with
    | skip t => cases t
    | pair _ _ b =>
      obtain ⟨_,l,u⟩ := ih b
      exact ⟨_,by omega,.second u⟩
  | finish a =>
    cases h with
    | skip t => cases t
    | refl _ b => exact ⟨_,Nat.le_refl _,.finish (b.path a)⟩

end Ahead

theorem NumEval.ahead {p q} (h : NumEval p q) : Ahead p q := by
  induction h with
  | zero => exact .zero
  | lit => exact .natLit
  | succ _ ih => exact .succ ih
  | step s _ ih => exact .skip s ih

/-- A typed tested replacement may precompute anywhere inside the
remaining erased term, including under lambdas and inside arguments. -/
theorem ShortestRun.precomputed {n i p q z T} (r : ShortestRun n i p)
    (s : ForcingMove p q) (a : Ahead (inst (erase oneLoop) q) (inst (erase oneLoop) z))
    (h : HasType bare loops.raw z T) : ¬ FocusTest i T := by
  obtain ⟨_,l,u⟩ := r.time.advance s
  obtain ⟨_,k,v⟩ := a.timed u
  exact r.least (by omega) v h

/-- Normalize the erased target after spending the first two ticks.
The resulting literal/constructor spine is typable in the open context,
even if the immediate reduct was not. -/
theorem ShortestRun.noNat {n i m b s p v} (r : ShortestRun n i (.ElimNat m b s p))
    (mt : HasType bare (.Nat :: loops.raw) (fresh m) (.Sort v))
    (bt : HasType bare loops.raw b (.App m .Zero))
    (st : HasType bare loops.raw s (natStep m)) (pt : HasType bare loops.raw p .Nat)
    (t : FocusTest i (.App m p)) : False := by
  obtain ⟨q,u,_⟩ := r.natLoss mt bt st pt t
  obtain ⟨z,h⟩ := NumEval.exists_of_typed pt
  have a := (h.after (u.elim (inst_step (fun _ => rfl) (erase oneLoop)) Release.erase_step)).ahead
  apply r.precomputed (u.imp Step.target Release.target) _
    (.direct (.elimNat mt bt st h.typed)) (h.focus mt pt t)
  rw [← h.fixedBy (erase oneLoop)] at a
  exact .elimNat (.same _) (.same _) (.same _) a


/-- Charge the path separately from the branch. The argument of the
final reflexivity is unrestricted, unlike a completed root probe. -/
inductive PathTime : Nat → Expr → Prop where
  | refl : PathTime 0 (.Refl C x)
  | step : Step bare p q → PathTime k q → PathTime (k+2) p

theorem PathTime.plug {p b k l i} (h : PathTime k p) (t : Timed l i b) (m : Expr) :
    Timed (l+2+k) i (.J m b p) := by
  induction h with
  | refl => exact .step .j t
  | step s _ ih => rw [← Nat.add_assoc]; exact .step (.path s) ih

theorem Timed.splitJ {n i m b p} (r : Timed n i (.J m b p)) :
    ∃ k l, n = l+2+k ∧ PathTime k p ∧ Timed l i b := by
  generalize e : Expr.J m b p = z at r
  induction r generalizing p with
  | step s t ih =>
    subst_vars
    cases s with
    | j => exact ⟨_,_,rfl,.refl,t⟩
    | path s =>
      obtain ⟨_,_,eq,h,v⟩ := ih rfl
      exact ⟨_,_,by omega,.step s h,v⟩
  | _ => contradiction

/-- Even changing the endpoint within its semantic class and replacing
the branch independently cannot save any time in total. -/
def JMinimum (n : Nat) (i : Probe) (m b p A x y : Expr) :=
  ∃ k l, n = l+2+k ∧ PathTime k (inst (erase oneLoop) p) ∧ ErasedTime l i b ∧
    ∀ z q c u v, LoopRelated A y z → HasType bare loops.raw q (.Id A x z) →
      HasType bare loops.raw c (.App (.App m x) (.Refl A x)) →
      PathTime u (inst (erase oneLoop) q) → ErasedTime v i c → l+k ≤ v+u

theorem ShortestRun.jMinimum {n i m b p A x y H v} (r : ShortestRun n i (.J m b p))
    (j : JScope loops.raw A x H) (mt : HasType bare H (fresh (fresh m)) (.Sort v))
    (sep : PathSeparation i m A x y) : JMinimum n i m b p A x y := by
  obtain ⟨_,_,e,h,t⟩ := Timed.splitJ (m := inst (erase oneLoop) m)
    (p := inst (erase oneLoop) p) (b := inst (erase oneLoop) b) r.time
  refine ⟨_,_,e,h,t,?_⟩
  intro z q c u w rel qt ct a d
  have ht := HasType.direct (Direct.j qt j mt ct)
  exact Nat.le_of_not_gt fun lt => r.least (by omega : w+2+u < n)
    (a.plug d (inst (erase oneLoop) m)) ht ((sep.target z rel q).focus ht)

/-- In a failed test, the path itself must first reach a release.
The outer J cannot simply read the loop variable. -/
theorem ErasedTime.pathRelease {n i m b p} (r : ErasedTime n i (.J m b p))
    (h : LoopNeutral p) (nv : LoopNonVar p) :
    ∃ z q, Whnf bare p z ∧ Release z q := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    rcases r.progress with (⟨_,s⟩|fr)|⟨_,_,_,e⟩|⟨_,_,_,e⟩
    · obtain ⟨_,l,u⟩ := r.advance (.inl s)
      cases s with
      | j => exact (h.noPath ⟨_,_,.done (by intro _ t; cases t)⟩).elim
      | path t =>
        have a := inst_step (fun _ => rfl) natLoop t
        obtain ⟨_,_,w,v⟩ := ih _ l u ((Neutral.after a).mp h) (fun j x => nv j (.more a x))
        exact ⟨_,_,.more t w,v⟩
    · obtain ⟨_,u⟩ := fr.release
      cases u with
      | slot => exact (nv 0 (.done Head.var.stop)).elim
      | path t => exact ⟨_,_,.done t.frozen.stuck,t⟩
    · contradiction
    · contradiction

abbrev ErasedAhead (p q : Expr) := Ahead (inst (erase oneLoop) p) (inst (erase oneLoop) q)

/-- A replay may replace the argument by a related typed term and
precompute inside the substituted result. -/
theorem ShortestRun.betaReplay {n i p a A B C b} (r : ShortestRun n i (.App p a))
    (w : Whnf bare p (.Lam C b)) (ft : HasType bare loops.raw (.Lam C b) (.Pi A B))
    (t : FocusTest i (B.subst [a])) {z q S} (zt : HasType bare loops.raw z A)
    (rel : LoopRelated A a z) (pre : ErasedAhead (b.subst [a]) q) :
    ¬ Rebuild.BetaReplay C z b q S := by
  intro replay
  obtain ⟨_,l,v⟩ := r.time.frame (F := fun f => .App f a) Step.appFn w
  obtain ⟨_,k,u⟩ := v.advance (.inl .beta)
  obtain ⟨_,j,h⟩ := pre.timed u
  exact r.least (by omega) h replay.typed (replay.beta ft zt (rel.fiber (.inl ft) t))

theorem ShortestRun.tailReplay {n i p A G B C b} (r : ShortestRun n i (fresh p))
    (ctx : loops.raw = A :: G) (w : Whnf bare p (.Lam C b))
    (ft : HasType bare G (.Lam C b) (.Pi A B)) (t : FocusTest i B)
    {q S} (pre : ErasedAhead b q) : ¬ Rebuild.TailReplay C G b q S := by
  intro replay
  obtain ⟨_,l,v⟩ := r.time.frame (F := fresh) (fun s => .appFn (liftStep s)) w
  obtain ⟨_,k,u⟩ := v.advance (.inl (freshContract _ _))
  obtain ⟨_,j,h⟩ := pre.timed u
  exact r.least (by omega) h replay.typed (replay.tail ctx ft t)

/-- A repaired Sigma input need only agree on the first field in the
open model. Its erased computation can also precompute either field. -/
theorem ShortestRun.sndRepair {n i p A B} (r : ShortestRun n i (.Snd p))
    (pt : HasType bare loops.raw p (.Sigma A B)) (t : FocusTest i (B.subst [.Fst p]))
    {q z} (u : ForcingMove p q) (pre : ErasedAhead q z)
    (rel : LoopRelated A (.Fst p) (.Fst z)) : ¬ HasType bare loops.raw z (.Sigma A B) :=
  fun zt => r.precomputed (z := .Snd z) (u.imp Step.sndArg Release.snd) (.snd pre)
    (.direct (.snd zt)) (rel.fiber (.inr pt) t)

/-- The first projection need not be typable at the endpoint. Its
ordinary computation still transports the test to the selected fiber. -/
theorem ShortestRun.fieldRepair {n i p A B P a b} (r : ShortestRun n i (.Snd p))
    (pt : HasType bare loops.raw p (.Sigma A B)) (t : FocusTest i (B.subst [.Fst p]))
    (w : Whnf bare p (.Pair P a b)) {z} (pre : ErasedAhead b z) :
    ¬ HasType bare loops.raw z (B.subst [a]) := by
  have j : Joins (.Fst p) a := by
    clear r pt t
    generalize e : Expr.Pair P a b = q at w
    induction w with
    | done => subst_vars; exact .left .fst .same
    | more s _ ih => exact .left (.fstArg s) (ih e)
  obtain ⟨_,l,v⟩ := r.time.frame (F := Expr.Snd) Step.sndArg w
  obtain ⟨_,k,u⟩ := v.advance (.inl .snd)
  obtain ⟨_,d,h⟩ := pre.timed u
  exact fun zt => r.least (by omega) h zt
    ((j.related (.direct (.fst pt))).fiber (.inr pt) t)

namespace Weakening

variable {r : Nat}

private def insertAt (r : Nat) (d : Nat) : Raw.Env :=
  fun i => if i < d then .Var i else .Var (i+r)

private theorem insertEq (e : Expr) (d k : Nat) :
    inst (insertAt r d) e k = e.shift r (d+k) := by
  unfold inst Expr.shift
  induction e generalizing k <;> simp only [Expr.mapVars, Nat.add_assoc, *] <;> try rfl
  case Var i =>
    by_cases h : i < k
    · simp [h,show i < d+k by omega]
    by_cases l : i < d+k
    · simp [h,l,insertAt,show i-k < d by omega,Expr.mapVars,show i-k+k=i by omega]
    simp [h,l,insertAt,show ¬ i-k < d by omega,Expr.mapVars,show i-k+r+k=i+r by omega]

theorem shiftSubst (b a : Expr) (d : Nat) :
    (b.subst [a]).shift r d = (b.shift r (d+1)).subst [a.shift r d] := by
  rw [← insertEq b d 1, ← Nat.add_zero d, ← insertEq, ← insertEq, Raw.inst_subst, Raw.inst_body]
  rfl

theorem shiftStep {p q} (s : Step bare p q) (d : Nat) :
    Step bare (p.shift r d) (q.shift r d) := by
  simpa only [insertEq,Nat.add_zero] using inst_step (fun _ => rfl) (insertAt r d) s

private theorem commute (e : Expr) (n d k : Nat) :
    (e.shift n k).shift r (d+(n+k)) = (e.shift r (d+k)).shift n k := by
  simp only [Expr.shift]
  induction e generalizing k <;> simp only [Expr.mapVars,Nat.add_assoc, *] <;> try rfl
  case Var i =>
    by_cases h : i < k
    · simp [h,Expr.mapVars,show i < d+k by omega,show i < d+(n+k) by omega]
    by_cases l : i < d+k
    · simp [h,l,Expr.mapVars,show i+n < d+(n+k) by omega]
    simp [h,l,Expr.mapVars,show ¬ i+n < d+(n+k) by omega,show ¬ i+r < k by omega,show i+n+r=i+r+n by omega]

private theorem raise (e : Expr) (n k : Nat) :
    (e.shift n k).shift r k = e.shift (n+r) k := by
  simp only [Expr.shift]
  induction e generalizing k <;> simp only [Expr.mapVars, *] <;> try rfl
  case Var i =>
    split
    · simp [Expr.mapVars, *]
    · simp [Expr.mapVars,show ¬ i+n < k by omega,Nat.add_assoc]

theorem shiftFresh (f : Expr) (d : Nat) :
    (fresh f).shift r (d+1) = fresh (f.shift r d) := by
  have v : (Expr.Var 0).shift r (d+1) = .Var 0 := by simp [Expr.shift,Expr.mapVars]
  unfold fresh
  change Expr.App ((f.shift 1 0).shift r (d+1)) ((Expr.Var 0).shift r (d+1)) = _
  rw [v,commute f 1 d 0]
  rfl

/-- Insert an arbitrary prefix below d binders and shift their stored domains. -/
inductive Insert : Ctx → Ctx → Nat → Nat → Prop where
  | here (L : Ctx) : Insert G (L ++ G) 0 L.length
  | there : Insert G H d count → Insert (A :: G) (A.shift count d :: H) (d+1) count

theorem Insert.slot {G H d i A} (w : Insert G H d r) (h : G[i]? = some A) :
    Direct bare H ((Expr.Var i).shift r d) ((A.shift (i+1) 0).shift r d) := by
  induction w generalizing i A with
  | here L =>
    rw [raise, show i+1+L.length = i+L.length+1 by omega]
    apply Direct.var (i := i+L.length)
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel]
    exact h
  | @there G H d r B w ih =>
    cases i with
    | zero =>
      simp at h
      subst A
      rw [commute B 1 d 0]
      simpa [Expr.shift,Expr.mapVars] using
        (Direct.var (D := bare) (G := B.shift r d :: H) (i := 0) (A := B.shift r d) rfl)
    | succ i =>
      have a := ih (i := i) h
      rw [← raise (r := 1) A (i+1) 0, commute (A.shift (i+1) 0) 1 d 0]
      have lift {j T} (u : Direct bare H (.Var j) T) :
          Direct bare (B.shift r d :: H) (.Var (j+1)) (T.shift 1 0) := by
        cases u with
        | var l => rw [raise]; exact .var (i := j+1) l
      by_cases l : i < d
      · simp only [Expr.shift,Expr.mapVars,l,Nat.succ_lt_succ_iff,if_true] at a ⊢
        exact lift a
      simp only [Expr.shift,Expr.mapVars,l,Nat.succ_lt_succ_iff,if_false,
        show i+1+r=i+r+1 by omega] at a ⊢
      exact lift a

private theorem shiftNatStep (m : Expr) (d : Nat) :
    (natStep m).shift r d = natStep (m.shift r d) := by
  change Expr.Pi .Nat (.Pi ((fresh m).shift r (d+1))
    (.App ((m.shift 2 0).shift r (d+2)) ((Expr.Succ (.Var 1)).shift r (d+2)))) = _
  rw [shiftFresh,commute m 2 d 0]
  simp [natStep,Expr.shift,Expr.mapVars]

private theorem shiftBranch (A m : Expr) (d : Nat) :
    (squashBranch A m).shift r d = squashBranch (A.shift r d) (m.shift r d) := by
  change Expr.Pi (A.shift r d) (.Squash (.App ((m.shift 1 0).shift r (d+1))
    (.MkSquash ((A.shift 1 0).shift r (d+1)) ((Expr.Var 0).shift r (d+1))))) = _
  rw [commute m 1 d 0,commute A 1 d 0]
  simp [squashBranch,Expr.shift,Expr.mapVars]

private theorem scope {G H L A x d} (w : Insert G H d r) (j : JScope G A x L) :
    ∃ M, Insert L M (d+2) r ∧ JScope H (A.shift r d) (x.shift r d) M := by
  cases j
  refine ⟨_,.there (.there w),?_⟩
  change JScope _ _ _ (.Id ((A.shift 1 0).shift r (d+1))
    ((x.shift 1 0).shift r (d+1)) ((Expr.Var 0).shift r (d+1)) :: _)
  rw [commute A 1 d 0,commute x 1 d 0,
    show (Expr.Var 0).shift r (d+1) = .Var 0 by simp [Expr.shift,Expr.mapVars]]
  exact .intro

/- Weakening simultaneously preserves typing, direct typing, conversion and edges.
The fresh rule at depth zero requires one additional slot in the prefix. -/
set_option maxHeartbeats 2000000 in
theorem typed {G p T} (h : HasType bare G p T) :
    ∀ {H d r}, Insert G H d r → HasType bare H (p.shift r d) (T.shift r d) := by
  intro H d r w
  apply HasType.rec
    (motive_1 := fun g a t _ => ∀ {H d r}, Insert g H d r → HasType bare H (a.shift r d) (t.shift r d))
    (motive_2 := fun g a t _ => ∀ {H d r}, Insert g H d r → Direct bare H (a.shift r d) (t.shift r d))
    (motive_3 := fun g t a b _ => ∀ {H d r}, Insert g H d r →
      Conv bare H (t.shift r d) (a.shift r d) (b.shift r d))
    (motive_4 := fun g t a b _ => ∀ {H d r}, Insert g H d r →
      Edge bare H (t.shift r d) (a.shift r d) (b.shift r d)) (t := h)
  all_goals try exact w
  all_goals repeat intro
  · rename_i a _ _ _ w
    exact .direct (a w)
  · rename_i a b _ _ _ w
    exact .change (a w) (b w)
  · rename_i l _ _ _ w; exact w.slot l
  · rename_i l _ _ _ _; cases l.1
  · exact .sort (by assumption)
  · rename_i a b _ _ _ w
    exact .pi (a w) (b (.there w))
  · rename_i a b _ _ _ w
    exact .sigma (a w) (b (.there w))
  · rename_i a b _ _ _ w
    exact .lam (a w) (b (.there w))
  · rename_i G f A B ft ih H d r w
    cases w with
    | here L =>
      have u := ih (.here (L ++ [A]))
      simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at u
      have a : HasType bare (L ++ A :: G) (.Var L.length) (A.shift (L.length+1) 0) :=
        .direct (.var (by simp [List.getElem?_append_right]))
      have eq : (B.shift (L.length+1) 1).subst [.Var L.length] = B.shift L.length 0 := by
        rw [← insertEq (r := L.length+1) B 0 1,Raw.inst_body,← insertEq (r := L.length) B 0 0]
        congr 1
        funext j
        cases j <;> simp [Raw.push,insertAt,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      change Direct _ _ (.App ((f.shift 1 0).shift L.length 0) ((Expr.Var 0).shift L.length 0)) _
      rw [raise,Nat.add_comm 1,← eq]
      simpa only [Expr.shift,Expr.mapVars,Nat.zero_add,ite_false,Nat.not_lt_zero] using
        (Direct.app (B := B.shift (L.length+1) 1) u a)
    | there u =>
      rw [shiftFresh]
      exact .freshApp (ih u)
  · rename_i a b _ _ _ w
    rw [shiftSubst]
    exact .app (a w) (b w)
  · rename_i a b c d _ _ _ w
    have t := d w
    rw [shiftSubst] at t
    exact .pair (a w) (b w) (c w) t
  · rename_i a _ _ _ w
    exact .fst (a w)
  · rename_i a _ _ _ w
    rw [shiftSubst]
    exact .snd (a w)
  · exact .unit (by assumption)
  · exact .triv (by assumption)
  · exact .empty (by assumption)
  · rename_i a b _ _ _ w
    have t := b (.there w)
    rw [shiftFresh] at t
    exact .elimEmpty (a w) t
  · rename_i a b c _ _ _ w
    exact .id (a w) (b w) (c w)
  · rename_i a b _ _ _ w
    exact .refl (a w) (b w)
  · rename_i _ j _ _ a b c _ _ _ w
    obtain ⟨_,u,v⟩ := scope w j
    have t := b u
    rw [shiftFresh,shiftFresh] at t
    exact .j (a w) v t (c w)
  · rename_i a b c _ _ _ w
    exact .seq (a w) (b w) (c w)
  · rename_i a b _ _ _ w
    exact .srefl (a w) (b w)
  · exact .sempty (by assumption)
  · rename_i a b _ _ _ w
    have t := b (.there w)
    rw [shiftFresh] at t
    exact .elimSEmpty (a w) t
  · rename_i a _ _ _ w
    exact .squash (a w)
  · rename_i a b _ _ _ w
    exact .mkSquash (a w) (b w)
  · rename_i a b c _ _ _ w
    have t := c w
    have u := b (.there w)
    rw [shiftFresh] at u
    rw [shiftBranch] at t
    exact .elimSquash (a w) u t
  · rename_i a _ _ _ w
    exact .unsquashEmpty (a w)
  · exact .nat
  · exact .zero
  · rename_i a _ _ _ w
    exact .succ (a w)
  · exact .natLit
  · rename_i a b c d _ _ _ w
    have t := c w
    rw [shiftNatStep] at t
    have u := a (.there w)
    rw [shiftFresh] at u
    exact .elimNat u (b w) t (d w)
  · rename_i a _ _ _ w
    exact .nil (a w)
  · rename_i a b c _ _ _ w
    exact .back (a w) (b w) (c w)
  · rename_i a b c _ _ _ w
    exact .link (a w) (b w) (c w)
  · rename_i s _ _ _ _; exact .compute (shiftStep s _)
  · rename_i a b _ _ _ w
    exact .change (a w) (b w)
  · exact .unit
  · exact .empty
  · exact .sempty
  · exact .seqProof
  · exact .packed
  · rename_i a _ _ _ w
    have t := a (.there w)
    rw [shiftFresh,shiftFresh] at t
    exact .piEta t
  · rename_i a b _ _ _ w
    have t := b w
    rw [shiftSubst] at t
    exact .sigmaEta (a w) t
  · exact .litZero
  · exact .litSucc
  · rename_i a b _ _ _ w
    exact .pi (a w) (b (.there w))
  · rename_i a b _ _ _ w
    exact .sigma (a w) (b (.there w))
  · rename_i a b c _ _ _ w
    exact .id (a w) (b w) (c w)
  · rename_i a b c _ _ _ w
    exact .seq (a w) (b w) (c w)
  · rename_i a _ _ _ w
    exact .squash (a w)
  · rename_i a _ _ _ w
    exact .succ (a w)
  · rename_i a _ _ _ w
    exact .fst (a w)
  · rename_i a _ _ _ w
    rw [shiftSubst]
    exact .snd (a w)
  · rename_i a b _ _ _ w
    rw [shiftSubst]
    exact .app (a w) (b w)
  · rename_i a b _ _ _ w
    exact .refl (a w) (b w)
  · rename_i a b _ _ _ w
    exact .elimEmpty (a w) (b w)
  · rename_i a b _ _ _ w
    exact .elimSEmpty (a w) (b w)
  · rename_i a b c _ _ _ w
    exact .j (a w) (b w) (c w)
  · rename_i a b c d _ _ _ w
    have t := c w
    rw [shiftNatStep] at t
    exact .elimNat (a w) (b w) t (d w)
  · intros; exact (Bare.struct (by assumption)).elim
end Weakening

theorem weakenBare {G p T} (h : HasType bare G p T) (A : Expr) :
    HasType bare (A :: G) (p.shift 1 0) (T.shift 1 0) :=
  Weakening.typed h (.here [A])

/-- The ordinary application rule gives the identical subject and result type. -/
theorem freshOrdinary {G p A B} (h : HasType bare G p (.Pi A B)) :
    HasType bare (A :: G) (p.shift 1 0) (.Pi (A.shift 1 0) (B.shift 1 1)) ∧
    HasType bare (A :: G) (.Var 0) (A.shift 1 0) ∧
    (B.shift 1 1).subst [.Var 0] = B :=
  ⟨weakenBare h A,.direct (.var (i := 0) (A := A) rfl),freshCancel B⟩

/-- The first erased head step pays for arbitrary subsequent precomputation.
Its result need not be the erasure of a typed term. -/
def StrictAhead (p z : Expr) :=
  ∃ q, Step bare (inst (erase oneLoop) p) q ∧ Ahead q (inst (erase oneLoop) z)

theorem StrictAhead.move {p q z} (s : ForcingMove p q) (a : ErasedAhead q z) :
    StrictAhead p z :=
  ⟨_,s.elim (inst_step (fun _ => rfl) (erase oneLoop)) Release.erase_step,a⟩

theorem StrictAhead.release {p q z u} (w : Whnf bare p q) (s : Release q z)
    (a : ErasedAhead z u) : StrictAhead p u := by
  induction w with
  | done => exact .move (.inr s) a
  | more t _ ih =>
    obtain ⟨_,l,h⟩ := ih s
    exact .move (.inl t) (.skip l h)

theorem ShortestRun.strict {n i p z T} (r : ShortestRun n i p) (a : StrictAhead p z)
    (h : HasType bare loops.raw z T) : ¬ FocusTest i T := by
  obtain ⟨_,s,u⟩ := a
  obtain ⟨_,l,t⟩ := r.time.after s
  obtain ⟨_,k,v⟩ := u.timed t
  exact r.least (by omega) v h

theorem ShortestRun.appRepair {n i p a A B} (r : ShortestRun n i (.App p a))
    (ft : HasType bare loops.raw p (.Pi A B)) (t : FocusTest i (B.subst [a]))
    {q z} (pre : StrictAhead p q) (arg : ErasedAhead a z) (rel : LoopRelated A a z)
    (zt : HasType bare loops.raw z A) : ¬ HasType bare loops.raw q (.Pi A B) := by
  obtain ⟨_,s,u⟩ := pre
  intro qt
  exact r.strict (z := .App q z) ⟨_,.appFn (a := inst (erase oneLoop) a) s,.app u arg⟩
    (.direct (.app qt zt)) (rel.fiber (.inl ft) t)

theorem ShortestRun.sigmaRepair {n i p A B} (r : ShortestRun n i (.Snd p))
    (pt : HasType bare loops.raw p (.Sigma A B)) (t : FocusTest i (B.subst [.Fst p]))
    {q} (pre : StrictAhead p q) (rel : LoopRelated A (.Fst p) (.Fst q)) :
    ¬ HasType bare loops.raw q (.Sigma A B) := by
  obtain ⟨_,s,u⟩ := pre
  intro qt
  exact r.strict (z := .Snd q) ⟨_,.sndArg s,.snd u⟩ (.direct (.snd qt))
    (rel.fiber (.inr pt) t)

theorem ShortestRun.pathRepair {n i m b p A x y H v} (r : ShortestRun n i (.J m b p))
    (j : JScope loops.raw A x H) (mt : HasType bare H (fresh (fresh m)) (.Sort v))
    (bt : HasType bare loops.raw b (.App (.App m x) (.Refl A x)))
    (sep : PathSeparation i m A x y) {q z} (pre : StrictAhead p q) (rel : LoopRelated A y z) :
    ¬ HasType bare loops.raw q (.Id A x z) := by
  obtain ⟨_,s,u⟩ := pre
  intro qt
  have h := HasType.direct (Direct.j qt j mt bt)
  exact r.strict (z := .J m b q)
    ⟨_,.path (m := inst (erase oneLoop) m) (b := inst (erase oneLoop) b) s,
      .j (.same _) (.same _) u⟩ h ((sep.target z rel q).focus h)

/-- An erased second projection either selects an open field or first
needs a release in its operand. No live probe is assumed. -/
theorem ErasedTime.secondInput {n i p} (r : ErasedTime n i (.Snd p)) :
    (∃ z q, Whnf bare p z ∧ Release z q) ∨
    ∃ P a b k, Whnf bare p (.Pair P a b) ∧ k < n ∧ ErasedTime k i b := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    rcases r.progress with (⟨_,s⟩|fr)|⟨_,_,_,e⟩|⟨_,_,_,e⟩
    · obtain ⟨_,l,v⟩ := r.advance (.inl s)
      cases s with
      | snd => exact .inr ⟨_,_,_,_,.done (by intro _ t; cases t),l,v⟩
      | sndArg t =>
        rcases ih _ l v with ⟨_,_,w,h⟩|⟨_,_,_,_,w,u,h⟩
        · exact .inl ⟨_,_,.more t w,h⟩
        exact .inr ⟨_,_,_,_,.more t w,by omega,h⟩
    · cases fr with
      | snd h =>
        obtain ⟨_,s⟩ := h.release
        exact .inl ⟨_,_,.done h.stuck,s⟩
    · contradiction
    · contradiction

theorem LoopNeutral.before {p z} (w : Whnf bare p z) : LoopNeutral z → LoopNeutral p := by
  induction w with
  | done => exact id
  | more s _ ih => exact fun l => (Neutral.after (inst_step (fun _ => rfl) natLoop s)).mpr (ih l)

/-- A release is still stuck under the open loop assignment, including
when its spine passes through squash elimination. -/
theorem Release.openLoop {p q} (s : Release p q) :
    Release (inst natLoop p) (inst natLoop q) := by
  induction s with
  | slot => exact .slot
  | app _ ih => exact .app ih
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | path _ ih => exact .path ih
  | packed _ ih => exact .packed ih
  | inner _ ih => exact .inner ih
  | target _ ih => exact .target ih

theorem Release.head {p q} (s : Release p q) (h : Head (inst natLoop p)) : Head p := by
  induction s with
  | slot => exact .j .var
  | app _ ih => cases h; exact .app (ih ‹_›)
  | fst _ ih => cases h; exact .fst (ih ‹_›)
  | snd _ ih => cases h; exact .snd (ih ‹_›)
  | path _ ih => cases h; exact .j (ih ‹_›)
  | target _ ih => cases h; exact .nat (ih ‹_›)
  | packed | inner => cases h

theorem LoopNeutral.releaseHead {p z q} (h : LoopNeutral p) (w : Whnf bare p z)
    (s : Release z q) : Head z := by
  induction w with
  | done =>
    obtain ⟨_,v,k⟩ := h
    rw [← whnf_unique (.done s.openLoop.frozen.stuck) v] at k
    exact s.head k
  | more t _ ih => exact ih ((Neutral.after (inst_step (fun _ => rfl) natLoop t)).mp h) s

/-- A frozen first projection is quiet even without a neutral head.
Consequently a lost fiber would force the stuck projection to be a variable. -/
theorem FiberLoss.noRelease {i B p A z q} (loss : FiberLoss i B (.Fst p))
    (pt : HasType bare loops.raw p (.Sigma A B)) (w : Whnf bare p z)
    (s : Release z q) : False := by
  have quiet : QuietIndex (.Fst p) := by
    intro y v h
    have u : Whnf bare (inst natLoop (.Fst p)) (inst natLoop (.Fst z)) := by
      clear loss pt v h
      induction w with
      | done => exact .done (Release.fst s).openLoop.frozen.stuck
      | more t _ ih => exact .more (inst_step (fun _ => rfl) natLoop (.fstArg t)) (ih s)
    cases whnf_unique u v
    cases h
  obtain ⟨v,_⟩ := loss.slot (.inr pt) (.direct (.fst pt)) quiet
  have u : Whnf bare (.Fst p) (.Fst z) := by
    clear loss pt quiet v
    induction w with
    | done => exact .done (Release.fst s).frozen.stuck
    | more t _ ih => exact .more (.fstArg t) (ih s)
  cases whnf_unique u v

/-- The input must take an ordinary step, and even its eventual pair
cannot be retyped at the original Sigma. -/
theorem ShortestRun.secondPair {n i p A B} (r : ShortestRun n i (.Snd p))
    (pt : HasType bare loops.raw p (.Sigma A B)) (t : FocusTest i (B.subst [.Fst p])) :
    ∃ q P a b k, Step bare p q ∧ Whnf bare q (.Pair P a b) ∧ k < n ∧ ErasedTime k i b := by
  rcases r.time.secondInput with ⟨_,_,w,s⟩|⟨_,_,_,_,w,l,u⟩
  · exact ((r.sndLoss pt t).1.noRelease pt w s).elim
  cases w with
  | done stop => exact (r.pairEndpoint pt t (.done stop) pt).elim
  | more s w => exact ⟨_,_,_,_,_,s,w,l,u⟩

/-- Precomputing the second field can change its type too. Only a map
of the observed trace from a related fiber is needed. -/
theorem ShortestRun.fieldMap {n i p A B P a b} (r : ShortestRun n i (.Snd p))
    (pt : HasType bare loops.raw p (.Sigma A B)) (t : FocusTest i (B.subst [.Fst p]))
    (w : Whnf bare p (.Pair P a b)) {z q S} (rel : LoopRelated A (.Fst p) z)
    (pre : ErasedAhead b q) (h : HasType bare loops.raw q S) :
    ¬ LoopMap i (B.subst [z]) S := by
  obtain ⟨_,l,v⟩ := r.time.frame (F := Expr.Snd) Step.sndArg w
  obtain ⟨_,k,u⟩ := v.advance (.inl .snd)
  obtain ⟨_,d,y⟩ := pre.timed u
  exact fun m => r.least (by omega) y h (m.focus (rel.fiber (.inr pt) t) h)

/-- At a direct beta redex, the body cannot be any variable, even
when conversion changed the lambda's domain. -/
theorem ShortestRun.noVarBody {n i C a A B k} (r : ShortestRun n i (.App (.Lam C (.Var k)) a))
    (ft : HasType bare loops.raw (.Lam C (.Var k)) (.Pi A B))
    (at' : HasType bare loops.raw a A) (t : FocusTest i (B.subst [a])) : False := by
  have s := Step.beta (D := bare) (A := C) (b := .Var k) (x := a)
  cases k with
  | zero =>
    simp [Expr.subst,Expr.replace,Expr.mapVars,Expr.shift_zero] at s
    exact r.loss (.inl s) at' (Rebuild.param.focus ft at' t)
  | succ k =>
    obtain ⟨_,u,v⟩ := uniformBeta ft
    have d := (v a i (Joins.same.related at')).2 t.trace
    cases u with
    | var h =>
      simp [Expr.subst,Expr.replace,Expr.mapVars] at s
      exact r.loss (.inl s) (.direct (.var h)) (dropVarFocus d)

theorem ShortestRun.noEtaBody {n i C a A B f} (r : ShortestRun n i (.App (.Lam C (fresh f)) a))
    (ft : HasType bare loops.raw f (.Pi A B))
    (at' : HasType bare loops.raw a A) (t : FocusTest i (B.subst [a])) : False := by
  have s := Step.beta (D := bare) (A := C) (b := fresh f) (x := a)
  change Step _ _ (.App ((f.shift 1 0).subst [a]) ((Expr.Var 0).subst [a])) at s
  rw [cancelBinder] at s
  simp [Expr.subst,Expr.replace,Expr.mapVars,Expr.shift_zero] at s
  exact r.loss (.inl s) (.direct (.app ft at')) t

/-- A beta return may be typed at any type reached by a probe map,
using either the body or the requested fiber at a related argument.
There is no typing requirement on that argument. -/
theorem ShortestRun.betaMap {n i C b a A B} (r : ShortestRun n i (.App (.Lam C b) a))
    (ft : HasType bare loops.raw (.Lam C b) (.Pi A B)) (t : FocusTest i (B.subst [a])) :
    ∃ E, Direct bare (C :: loops.raw) b E ∧
      ∀ z q S, LoopRelated A a z → ErasedAhead (b.subst [a]) q → HasType bare loops.raw q S →
        ¬ (LoopMap i (E.subst [z]) S ∨ LoopMap i (B.subst [z]) S) := by
  obtain ⟨E,d,u⟩ := uniformBeta ft
  refine ⟨E,d,?_⟩
  intro z q S rel pre ht m
  have tz := rel.fiber (.inl ft) t
  have te := (u z i rel.selfRight).2 tz.trace
  exact r.strict (.move (.inl .beta) pre) ht
    (m.elim (fun l => l.focus te ht) (fun l => l.focus tz ht))

/-- A computed lambda that retains the Pi typing was already present
at the start. Its body therefore faces all the direct beta tests. -/
theorem ShortestRun.lambdaStart {n i p C b a A B} (r : ShortestRun n i (.App p a))
    (at' : HasType bare loops.raw a A) (t : FocusTest i (B.subst [a]))
    (w : Whnf bare p (.Lam C b)) (ft : HasType bare loops.raw (.Lam C b) (.Pi A B)) :
    p = .Lam C b := by
  cases w with
  | done => rfl
  | more s v =>
    obtain ⟨_,l,u⟩ := r.time.advance (.inl (.appFn s))
    obtain ⟨_,k,h⟩ := u.frame (F := fun g => .App g a) Step.appFn v
    exact (r.least (by omega) h (.direct (.app ft at')) t).elim

/-- Precomputation does not increase the time to the first reflexivity.
No condition is imposed on its argument. -/
theorem Ahead.pathTime {k p q} (h : Ahead p q) (r : PathTime k p) :
    ∃ l, l ≤ k ∧ PathTime l q := by
  induction r generalizing q with
  | refl =>
    cases h with
    | skip s => cases s
    | refl => exact ⟨0,by omega,.refl⟩
  | step s _ ih =>
    rcases Ahead.step s h with v|⟨_,t,v⟩
    · obtain ⟨_,l,u⟩ := ih v
      exact ⟨_,by omega,u⟩
    obtain ⟨_,l,u⟩ := ih v
    exact ⟨_,by omega,.step t u⟩

theorem StrictAhead.pathTime {k p q} (h : StrictAhead p q)
    (r : PathTime k (inst (erase oneLoop) p)) :
    ∃ l, l < k ∧ PathTime l (inst (erase oneLoop) q) := by
  obtain ⟨_,s,u⟩ := h
  generalize e : inst (erase oneLoop) p = z at s r
  cases r with
  | refl => cases s
  | step t v =>
    cases step_unique s t
    obtain ⟨_,l,w⟩ := u.pathTime v
    exact ⟨_,by omega,w⟩

/-- Changing the motive, the entire identity type and even the probe
is allowed. The replacement branch need only fit the original branch's
budget, independently of its syntax or its relationship to the old one. -/
def PathBudget (n : Nat) (i : Probe) (b p : Expr) :=
  ∃ k l, n = l+2+k ∧ PathTime k (inst (erase oneLoop) p) ∧ ErasedTime l i b ∧
    ∀ q m c j S v, StrictAhead p q → v ≤ l → ErasedTime v j c →
      HasType bare loops.raw (.J m c q) S → ¬ FocusTest j S

theorem ShortestRun.pathBudget {n i m b p} (r : ShortestRun n i (.J m b p)) :
    PathBudget n i b p := by
  obtain ⟨_,_,e,h,t⟩ := Timed.splitJ (m := inst (erase oneLoop) m)
    (p := inst (erase oneLoop) p) (b := inst (erase oneLoop) b) r.time
  refine ⟨_,_,e,h,t,?_⟩
  intro q M c j S v pre le u ht
  obtain ⟨_,l,w⟩ := pre.pathTime h
  exact r.least (by omega) (w.plug u (inst (erase oneLoop) M)) ht

namespace Substitution

variable {ρ : Raw.Env} {d : Nat}

private theorem bind (e : Expr) (n k : Nat) :
    inst ρ (e.shift n k) (d+k+n) = (inst ρ e (d+k)).shift n k := by
  simp only [inst,Expr.shift]
  induction e generalizing k <;>
    simp only [Expr.mapVars, show d+k+n+1 = d+(k+1)+n by omega,show d+k+1=d+(k+1) by omega, *] <;> try rfl
  case Var i =>
    by_cases l : i < k
    · simp [Expr.mapVars,l,show i < d+k+n by omega,show i < d+k by omega]
    by_cases h : i < d+k
    · simp [Expr.mapVars,l,h,show i+n < d+k+n by omega]
    simp only [if_neg l,Expr.mapVars,Nat.add_lt_add_iff_right,if_neg h,Nat.add_sub_add_right]
    have sh (a : Expr) (j : Nat) :
        (a.shift (d+k) j).shift n (k+j) = a.shift (d+k+n) j := by
      simp only [Expr.shift]
      induction a generalizing j <;> simp only [Expr.mapVars,show k+j+1=k+(j+1) by omega, *] <;> try rfl
      rename_i u
      split
      · simp [Expr.mapVars,show u < k+j by omega]
      · simp [Expr.mapVars,show ¬ u+(d+k) < k+j by omega,Nat.add_assoc]
    exact (sh _ 0).symm

private theorem shift (e : Expr) (n : Nat) :
    inst ρ (e.shift n 0) (d+n) = (inst ρ e d).shift n 0 := bind e n 0

private theorem body (b a : Expr) :
    inst ρ (b.subst [a]) d = (inst ρ b (d+1)).subst [inst ρ a d] := by
  let σ : Raw.Env := fun i => if i < d then .Var i else (ρ (i-d)).shift d 0
  simpa only [σ,Ahead.under,Nat.add_zero] using
    ((Raw.inst_subst σ b a).trans (Raw.inst_body σ b (inst σ a)).symm)

private theorem binder (f : Expr) :
    inst ρ (fresh f) (d+1) = fresh (inst ρ f d) := by
  change Expr.App (inst ρ (f.shift 1 0) (d+1)) (inst ρ (.Var 0) (d+1)) = _
  rw [shift]
  simp [fresh,inst,Expr.mapVars]

/-- Check variables under arbitrary extra prefixes so the hypothesis can
be reused under a binder. Direct typing is needed for the change rule. -/
def ValidEnv (G H : Ctx) (d : Nat) (ρ : Raw.Env) :=
  ∀ {i A}, G[i]? = some A → ∀ L : Ctx, Direct bare (L ++ H)
    ((inst ρ (.Var i) d).shift L.length 0) ((inst ρ (A.shift (i+1) 0) d).shift L.length 0)

variable {G H : Ctx}

private theorem ValidEnv.slot (w : ValidEnv G H d ρ) {i A} (h : G[i]? = some A) :
    Direct bare H (inst ρ (.Var i) d) (inst ρ (A.shift (i+1) 0) d) := by
  simpa only [List.length_nil,List.nil_append,Expr.shift_zero] using w h []

private theorem ValidEnv.there (w : ValidEnv G H d ρ) {B} :
    ValidEnv (B :: G) (inst ρ B d :: H) (d+1) ρ := by
  intro i A h L
  cases i with
  | zero =>
    simp at h
    subst A
    rw [shift,Ahead.addShift, Nat.add_comm 1]
    have v : inst ρ (.Var 0) (d+1) = .Var 0 := by simp [inst,Expr.mapVars]
    rw [v, show (Expr.Var 0).shift L.length 0 = .Var L.length by simp [Expr.shift,Expr.mapVars]]
    exact .var (by simp [List.getElem?_append_right])
  | succ i =>
    have t := w (i := i) h (L ++ [inst ρ B d])
    rw [← Ahead.addShift A (i+1) 1 0,shift,
      show Expr.Var (i+1) = (Expr.Var i).shift 1 0 by simp [Expr.shift,Expr.mapVars],shift,
      Ahead.addShift,Ahead.addShift,Nat.add_comm 1]
    simpa only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] using t

private theorem ValidEnv.tail {A} (w : ValidEnv (A :: G) H 0 ρ) :
    ValidEnv G H 0 (fun i => ρ (i+1)) := by
  intro i T h L
  have t := w (i := i+1) h L
  rw [← Ahead.addShift T (i+1) 1 0,Raw.inst_shift,inst_var] at t
  rw [inst_var]
  exact t

private theorem scope {L A x} (w : ValidEnv G H d ρ) (j : JScope G A x L) :
    ∃ M, ValidEnv L M (d+2) ρ ∧ JScope H (inst ρ A d) (inst ρ x d) M := by
  cases j
  refine ⟨_,ValidEnv.there (ValidEnv.there w),?_⟩
  change JScope _ _ _ (.Id (inst ρ (A.shift 1 0) (d+1))
    (inst ρ (x.shift 1 0) (d+1)) (inst ρ (.Var 0) (d+1)) :: _)
  rw [shift,shift,show inst ρ (.Var 0) (d+1) = .Var 0 by simp [inst,Expr.mapVars]]
  exact .intro

private theorem nat (m : Expr) :
    inst ρ (natStep m) d = natStep (inst ρ m d) := by
  change Expr.Pi .Nat (.Pi (inst ρ (fresh m) (d+1))
    (.App (inst ρ (m.shift 2 0) (d+2)) (inst ρ (.Succ (.Var 1)) (d+2)))) = _
  rw [binder,shift]
  simp [natStep,inst,Expr.mapVars]

private theorem packed (A m : Expr) :
    inst ρ (squashBranch A m) d = squashBranch (inst ρ A d) (inst ρ m d) := by
  change Expr.Pi _ (.Squash (.App (inst ρ (m.shift 1 0) (d+1))
    (.MkSquash (inst ρ (A.shift 1 0) (d+1)) (inst ρ (.Var 0) (d+1))))) = _
  rw [shift,shift]
  simp [squashBranch,inst,Expr.mapVars]

set_option maxHeartbeats 3000000 in
theorem direct {G p T} (h : Direct bare G p T) :
    ∀ {H d ρ}, ValidEnv G H d ρ → Direct bare H (inst ρ p d) (inst ρ T d) := by
  intro H d ρ w
  apply Direct.rec
    (motive_1 := fun g a t _ => ∀ {H d ρ}, ValidEnv g H d ρ → HasType bare H (inst ρ a d) (inst ρ t d))
    (motive_2 := fun g a t _ => ∀ {H d ρ}, ValidEnv g H d ρ → Direct bare H (inst ρ a d) (inst ρ t d))
    (motive_3 := fun g t a b _ => ∀ {H d ρ}, ValidEnv g H d ρ →
      Conv bare H (inst ρ t d) (inst ρ a d) (inst ρ b d))
    (motive_4 := fun g t a b _ => ∀ {H d ρ}, ValidEnv g H d ρ →
      Edge bare H (inst ρ t d) (inst ρ a d) (inst ρ b d)) (t := h)
  all_goals try exact w
  all_goals repeat intro
  · rename_i a _ _ _ w
    exact .direct (a w)
  · rename_i a b _ _ _ w
    exact .change (a w) (b w)
  · rename_i l _ _ _ w; exact w.slot l
  · rename_i l _ _ _ _; cases l.1
  · exact .sort (by assumption)
  · rename_i a b _ _ _ w
    exact .pi (a w) (b (ValidEnv.there w))
  · rename_i a b _ _ _ w
    exact .sigma (a w) (b (ValidEnv.there w))
  · rename_i a b _ _ _ w
    exact .lam (a w) (b (ValidEnv.there w))
  · rename_i G f A B ft ih H d ρ w
    let σ : Raw.Env := fun i => if i < d then .Var i else (ρ (i-d)).shift d 0
    have v : ValidEnv (A :: G) H 0 σ := by
      intro i T h L
      simpa only [σ,Ahead.under,Nat.add_zero] using w h L
    have a := v.slot (i := 0) (A := A) rfl
    rw [inst_var,Raw.inst_shift] at a
    have eq : (inst (fun i => σ (i+1)) B 1).subst [σ 0] = inst σ B := by
      rw [Raw.inst_body]
      congr 1
      funext i
      cases i <;> rfl
    have u : Direct bare H (inst σ (fresh f)) (inst σ B) := by
      change Direct _ _ (.App (inst σ (f.shift 1 0)) (inst σ (.Var 0))) _
      rw [Raw.inst_shift,inst_var,← eq]
      exact .app (ih v.tail) (.direct a)
    simpa only [σ,Ahead.under,Nat.add_zero] using u
  · rename_i a b _ _ _ w
    rw [body]
    exact .app (a w) (b w)
  · rename_i a b c d _ _ _ w
    have t := d w
    rw [body] at t
    exact .pair (a w) (b w) (c w) t
  · rename_i a _ _ _ w
    exact .fst (a w)
  · rename_i a _ _ _ w
    rw [body]
    exact .snd (a w)
  · exact .unit (by assumption)
  · exact .triv (by assumption)
  · exact .empty (by assumption)
  · rename_i a b _ _ _ w
    have t := b (ValidEnv.there w)
    rw [binder] at t
    exact .elimEmpty (a w) t
  · rename_i a b c _ _ _ w
    exact .id (a w) (b w) (c w)
  · rename_i a b _ _ _ w
    exact .refl (a w) (b w)
  · rename_i _ j _ _ a b c _ _ _ w
    obtain ⟨_,u,v⟩ := scope w j
    have t := b u
    rw [binder,binder] at t
    exact .j (a w) v t (c w)
  · rename_i a b c _ _ _ w
    exact .seq (a w) (b w) (c w)
  · rename_i a b _ _ _ w
    exact .srefl (a w) (b w)
  · exact .sempty (by assumption)
  · rename_i a b _ _ _ w
    have t := b (ValidEnv.there w)
    rw [binder] at t
    exact .elimSEmpty (a w) t
  · rename_i a _ _ _ w
    exact .squash (a w)
  · rename_i a b _ _ _ w
    exact .mkSquash (a w) (b w)
  · rename_i a b c _ _ _ w
    have t := c w
    have u := b (ValidEnv.there w)
    rw [binder] at u
    rw [packed] at t
    exact .elimSquash (a w) u t
  · rename_i a _ _ _ w
    exact .unsquashEmpty (a w)
  · exact .nat
  · exact .zero
  · rename_i a _ _ _ w
    exact .succ (a w)
  · exact .natLit
  · rename_i a b c d _ _ _ w
    have t := c w
    rw [nat] at t
    have u := a (ValidEnv.there w)
    rw [binder] at u
    exact .elimNat u (b w) t (d w)
  · rename_i a _ _ _ w
    exact .nil (a w)
  · rename_i a b c _ _ _ w
    exact .back (a w) (b w) (c w)
  · rename_i a b c _ _ _ w
    exact .link (a w) (b w) (c w)
  · rename_i s _ _ _ _; exact .compute (Ahead.underStep s _ _)
  · rename_i a b _ _ _ w
    exact .change (a w) (b w)
  · exact .unit
  · exact .empty
  · exact .sempty
  · exact .seqProof
  · exact .packed
  · rename_i a _ _ _ w
    have t := a (ValidEnv.there w)
    rw [binder,binder] at t
    exact .piEta t
  · rename_i a b _ _ _ w
    have t := b w
    rw [body] at t
    exact .sigmaEta (a w) t
  · exact .litZero
  · exact .litSucc
  · rename_i a b _ _ _ w
    exact .pi (a w) (b (ValidEnv.there w))
  · rename_i a b _ _ _ w
    exact .sigma (a w) (b (ValidEnv.there w))
  · rename_i a b c _ _ _ w
    exact .id (a w) (b w) (c w)
  · rename_i a b c _ _ _ w
    exact .seq (a w) (b w) (c w)
  · rename_i a _ _ _ w
    exact .squash (a w)
  · rename_i a _ _ _ w
    exact .succ (a w)
  · rename_i a _ _ _ w
    exact .fst (a w)
  · rename_i a _ _ _ w
    rw [body]
    exact .snd (a w)
  · rename_i a b _ _ _ w
    rw [body]
    exact .app (a w) (b w)
  · rename_i a b _ _ _ w
    exact .refl (a w) (b w)
  · rename_i a b _ _ _ w
    exact .elimEmpty (a w) (b w)
  · rename_i a b _ _ _ w
    exact .elimSEmpty (a w) (b w)
  · rename_i a b c _ _ _ w
    exact .j (a w) (b w) (c w)
  · rename_i a b c d _ _ _ w
    have t := c w
    rw [nat] at t
    exact .elimNat (a w) (b w) t (d w)
  · intros; exact (Bare.struct (by assumption)).elim

private theorem identity (p : Expr) (d : Nat) : inst Expr.Var p d = p := by
  unfold inst
  induction p generalizing d <;> simp only [Expr.mapVars, *] <;> try rfl
  rename_i i
  split
  · rfl
  · simp [Expr.shift,Expr.mapVars, Nat.sub_add_cancel (by omega : d ≤ i)]

theorem weaken {p T} (h : Direct bare G p T) (L : Ctx) :
    Direct bare (L ++ G) (p.shift L.length 0) (T.shift L.length 0) := by
  let σ := fun i => Expr.Var (i+L.length)
  have eq (x : Expr) : inst σ x = x.shift L.length 0 := by
    unfold inst Expr.shift
    congr 1
    funext c i
    split
    · rfl
    · simp [σ,Expr.mapVars, show i-c+L.length+c = i+L.length by omega]
  rw [← eq,← eq]
  apply direct h
  intro i A l M
  rw [eq,eq,Ahead.addShift,Ahead.addShift,Ahead.addShift,
    show i+1+(L.length+M.length) = i+(L.length+M.length)+1 by omega]
  simp only [Expr.shift,Expr.mapVars,Nat.not_lt_zero,ite_false]
  apply Direct.var (i := i+(L.length+M.length))
  rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
    show i+(L.length+M.length)-M.length-L.length = i by omega]
  exact l

theorem single {p T a A} (h : Direct bare (A :: G) p T) (v : Direct bare G a A) :
    Direct bare G (p.subst [a]) (T.subst [a]) := by
  rw [← identity p 1,← identity T 1,Raw.inst_body,Raw.inst_body]
  apply direct h
  intro i B l L
  rw [inst_var]
  cases i with
  | zero =>
    simp at l
    subst B
    rw [Raw.inst_shift]
    change Direct _ _ _ ((inst Expr.Var A).shift _ _)
    rw [identity]
    exact weaken v L
  | succ i =>
    rw [← Ahead.addShift B (i+1) 1 0,Raw.inst_shift]
    change Direct _ _ _ ((inst Expr.Var (B.shift (i+1) 0)).shift _ _)
    rw [identity]
    exact weaken (.var (i := i) l) L

end Substitution

/-- Precompute the argument independently at every occurrence in a body. -/
theorem ErasedAhead.substitute {a z} (u : ErasedAhead a z) (b : Expr) :
    ErasedAhead (b.subst [a]) (b.subst [z]) := by
  unfold ErasedAhead
  rw [Raw.inst_subst,Raw.inst_subst]
  apply (Ahead.same b).instantiate
  intro k
  cases k
  · exact u
  · exact .same _

/-- The annotation cannot directly type even a precomputed representative
of the argument class. It need not type-check at the requested domain. -/
theorem ShortestRun.noDirectArgument {n i C b a A B}
    (r : ShortestRun n i (.App (.Lam C b) a))
    (ft : HasType bare loops.raw (.Lam C b) (.Pi A B)) (t : FocusTest i (B.subst [a]))
    {z} (pre : ErasedAhead a z) (rel : LoopRelated A a z) :
    ¬ Direct bare loops.raw z C := by
  intro d
  obtain ⟨_,h,u⟩ := uniformBeta ft
  have test := (u z i rel.selfRight).2 (rel.fiber (.inl ft) t).trace
  exact r.strict (.move (.inl .beta) (pre.substitute b))
    (.direct (Substitution.single h d)) test

/-- Any number of ordinary head steps followed by beta. Only the
argument, body and final type comparison have typing premises. -/
inductive BetaPrefix (T : Expr) : Expr → Prop where
  | beta : Direct bare loops.raw a C → Direct bare (C :: loops.raw) b E →
      TypeMatch bare loops.raw (E.subst [a]) T → BetaPrefix T (.App (.Lam C b) a)
  | step : Step bare p q → BetaPrefix T q → BetaPrefix T p

theorem BetaPrefix.result {T p} (h : BetaPrefix T p) :
    ∃ q, StrictAhead p q ∧ Joins (.Fst p) (.Fst q) ∧ HasType bare loops.raw q T := by
  induction h with
  | beta a b c =>
    exact ⟨_,.move (.inl .beta) (.same _),.left (.fstArg .beta) .same,
      retype (Substitution.single b a) c⟩
  | step s _ ih =>
    obtain ⟨_,⟨_,u,v⟩,j,t⟩ := ih
    exact ⟨_,.move (.inl s) (.skip u v),.left (.fstArg s) j,t⟩

theorem ShortestRun.noSigmaBeta {n i p A B} (r : ShortestRun n i (.Snd p))
    (pt : HasType bare loops.raw p (.Sigma A B)) (t : FocusTest i (B.subst [.Fst p])) :
    ¬ BetaPrefix (.Sigma A B) p := by
  intro h
  obtain ⟨_,u,j,v⟩ := h.result
  exact r.sigmaRepair pt t u (j.related (.direct (.fst pt))) v

theorem ShortestRun.noPiBeta {n i p a A B} (r : ShortestRun n i (.App p a))
    (ft : HasType bare loops.raw p (.Pi A B)) (at' : HasType bare loops.raw a A)
    (t : FocusTest i (B.subst [a])) : ¬ BetaPrefix (.Pi A B) p := by
  intro h
  obtain ⟨_,u,_,v⟩ := h.result
  exact r.appRepair ft t u (.same _) (Joins.same.related at') at' v

/-- A typed root test supplies exactly the missing final argument check
for the path clock, without charging for evaluation inside reflexivity. -/
theorem PathTime.root {k p T} (h : PathTime k (inst (erase oneLoop) p))
    (pt : HasType bare loops.raw p T) (t : LoopTest T) : ErasedTime k .root p := by
  obtain ⟨_,_,w,u⟩ := testedDoublePath pt t
  unfold ErasedTime
  generalize inst (erase oneLoop) p = z at h w ⊢
  induction h with
  | refl =>
    cases whnf_unique (.done (by intro _ s; cases s)) w
    exact .finish u
  | step s _ ih =>
    cases w with
    | done stop => exact (stop _ s).elim
    | more v w =>
      cases step_unique s v
      exact .step s (ih w)

theorem ShortestRun.pathRoot {n i m b p} (r : ShortestRun n i (.J m b p))
    {q T} (pre : ErasedAhead p q) (qt : HasType bare loops.raw q T) :
    ¬ LoopTest T := by
  obtain ⟨_,_,e,h,_⟩ := Timed.splitJ (m := inst (erase oneLoop) m)
    (p := inst (erase oneLoop) p) (b := inst (erase oneLoop) b) r.time
  obtain ⟨_,l,v⟩ := Ahead.pathTime pre h
  exact fun t => r.least (by omega) (PathTime.root v qt t) qt t

theorem ShortestRun.identityPath {n i m b p A x y} (r : ShortestRun n i (.J m b p))
    (pt : HasType bare loops.raw p (.Id A x y)) (diff : ¬ LoopRelated A x y)
    (apart : DistinctSample A y) {C l u} (w : Whnf bare A (.Id C l u)) :
    IdentityCrossing A x y :=
  identityCrossing pt w diff apart (r.pathRoot (.same _) pt)

theorem ShortestRun.noPathBeta {n i m b p A x y H v} (r : ShortestRun n i (.J m b p))
    (j : JScope loops.raw A x H) (mt : HasType bare H (fresh (fresh m)) (.Sort v))
    (bt : HasType bare loops.raw b (.App (.App m x) (.Refl A x)))
    (sep : PathSeparation i m A x y) {z} (rel : LoopRelated A y z) :
    ¬ BetaPrefix (.Id A x z) p := by
  intro h
  obtain ⟨_,u,_,v⟩ := h.result
  exact r.pathRepair j mt bt sep u rel v

namespace Recovery

/-- Ordinary evaluation. Counting contractions lets us recurse both on
the forced input and on the continuation after the head contraction. -/
private inductive Steps : Nat → Expr → Expr → Prop where
  | done : Steps 0 p p
  | more : Step bare p q → Steps n q z → Steps (n+1) p z

variable {n : Nat} {p q z : Expr}

private theorem counted (w : Whnf bare p z) : ∃ n, Steps n p z := by
  induction w with
  | done => exact ⟨_,.done⟩
  | more s _ ih => obtain ⟨_,u⟩ := ih; exact ⟨_,.more s u⟩

private theorem Steps.finish (w : Steps n p z) (h : ∀ q, ¬ Step bare z q) :
    Whnf bare p z := by
  induction w with
  | done => exact .done h
  | more s _ ih => exact .more s (ih h)

private theorem Steps.split (w : Steps n p z) (F : Expr → Expr)
    (decomp : ∀ x y, Step bare (F x) y →
      (∀ a, ¬ Step bare x a) ∨ ∃ a, Step bare x a ∧ y = F a) :
    ∀ u, p = F u → (∃ y, Steps n u y ∧ F y = z) ∨ ∃ k l x y, k < n ∧ l < n ∧ Steps k u x ∧
      (∀ a, ¬ Step bare x a) ∧ Step bare (F x) y ∧ Steps l y z := by
  induction w with
  | done => exact fun u h => .inl ⟨_,.done,h.symm⟩
  | more s rest ih =>
    rintro u rfl
    rcases decomp _ _ s with stop|⟨a,t,e⟩
    · exact .inr ⟨0,_,_,_,by omega,Nat.lt_succ_self _,.done,stop,s,rest⟩
    rcases ih a e with ⟨_,r,b⟩|⟨_,_,_,_,i,j,b,c,d,f⟩
    · exact .inl ⟨_,.more t r,b⟩
    exact .inr ⟨_,_,_,_,Nat.succ_lt_succ i,Nat.lt.step j,.more t b,c,d,f⟩

/-- Descend only into positions forced by ordinary evaluation. -/
inductive Visit : Expr → Expr → Prop where
  | here : Visit input input
  | step : Step bare input next → Visit next site → Visit input site
  | app : Visit input site → Visit (.App input a) site
  | fst : Visit input site → Visit (.Fst input) site
  | snd : Visit input site → Visit (.Snd input) site
  | path : Visit input site → Visit (.J m b input) site
  | target : Visit input site → Visit (.ElimNat m b s input) site

private theorem Steps.resume {F : Expr → Expr} {a b}
    (w : Steps n p q) (lift : ∀ {u v}, Step bare u v → Step bare (F u) (F v))
    (s : Step bare (F q) b) (v : Visit b a) : Visit (F p) a := by
  induction w with
  | done => exact .step s v
  | more t _ ih => exact .step (lift t) (ih s)

/-- Exclude the constant true tree, in particular the interpretations
of Empty and Squash. A domain or an inhabited fiber can witness this. -/
def Live (R : Tree) := R ≠ leaf (fun _ _ => True)

def Checked (p : Expr) (R : Tree) :=
  ∃ T k, HasType bare loops.raw p T ∧ Decodes k (inst natLoop T) R

/-- The function has actually reached a typed lambda with the same
interpretation as the caller's Pi. The argument fails direct checking
at that lambda's annotation, and no typing of the return has the
requested fiber tree. -/
def BetaFault (p : Expr) :=
  ∃ f a A B C b R k, Visit p (.App f a) ∧
    HasType bare loops.raw f (.Pi A B) ∧ HasType bare loops.raw a A ∧
    Whnf bare f (.Lam C b) ∧ Decodes k (inst natLoop (.Pi A B)) R ∧
    Checked (.Lam C b) R ∧ (¬ Direct bare loops.raw a C) ∧
    ∃ j S, Decodes j (inst natLoop (B.subst [a])) S ∧ Live S ∧ ¬ Checked (b.subst [a]) S

private theorem BetaFault.lift (h : BetaFault q)
    (f : ∀ {a}, Visit q a → Visit p a) : BetaFault p := by
  obtain ⟨_,_,_,_,_,_,_,_,v,t⟩ := h
  exact ⟨_,_,_,_,_,_,_,_,f v,t⟩

/-- A typed J actually visited by evaluation, with a computed loop
slot and a result whose decoded type is not indiscrete everywhere. -/
def SlotSite (p : Expr) :=
  ∃ m b a T k R, Visit p (.J m b a) ∧ Direct bare loops.raw (.J m b a) T ∧
    Whnf bare a (.Var 0) ∧ Decodes k (inst natLoop T) R ∧ Live R ∧
    ∀ i, FocusTest i T → ∃ U, HasType bare loops.raw b U ∧ FocusTest i U

variable {M : Prop}

/-- Enable slot sites only when looking for a release. In particular,
ordinary computations to a pair or lambda cannot stop at a slot site. -/
private def Fault (M : Prop) (p : Expr) := BetaFault p ∨ (M ∧ SlotSite p)

private theorem Fault.lift (h : Fault M q)
    (f : ∀ {a}, Visit q a → Visit p a) : Fault M p := by
  rcases h with b|⟨m,_,_,_,_,_,_,v,t⟩
  · exact .inl (b.lift f)
  exact .inr ⟨m,_,_,_,_,_,_,f v,t⟩

private theorem typed {T} (h : HasType bare loops.raw p T) :
    ∃ k R, Decodes k (inst natLoop T) R ∧ R [] (inst natLoop p) (inst natLoop p) := by
  obtain ⟨_,f⟩ := fundamental h 1
  obtain ⟨_,d,_,u⟩ := f natFits
  exact ⟨_,_,d,u⟩

private theorem Checked.direct {R} (h : Checked p R) :
    ∃ T k, Direct bare loops.raw p T ∧ Decodes k (inst natLoop T) R := by
  obtain ⟨_,_,t,d⟩ := h
  cases t with
  | direct a => exact ⟨_,_,a,d⟩
  | change a c =>
    obtain ⟨_,l,r⟩ := universe_iff.mp ((fundamentalConv c).agree natFits)
    cases unique r d
    exact ⟨_,_,a,l⟩

private theorem Live.dom {r D F} (l : Live D) : Live (node r D F) := by
  intro e
  exact l (funext fun t => congrFun e (none :: t))

private theorem Live.cod {r D F x} (l : Live (F x)) : Live (node r D F) := by
  intro e
  apply l
  funext t a b
  apply propext
  exact ⟨fun _ => trivial,fun _ => (show D [] x x ∧ F x t a b by
    change node r D F (some x :: t) a b
    rw [e]
    trivial).2⟩

private theorem subCode {B a k R} (d : Decodes k ((inst natLoop B 1).subst [inst natLoop a]) R) :
    Decodes k (inst natLoop (B.subst [a])) R := by
  rwa [Raw.inst_subst,← Raw.inst_body]

private theorem fields {P a b D F}
    (h : Checked (.Pair P a b) (pairTree D F)) :
    Checked a D ∧ Checked b (F (inst natLoop a)) := by
  obtain ⟨_,_,u,c⟩ := h.direct
  cases u with
  | pair _ conv ha hb =>
    obtain ⟨_,l,r⟩ := universe_iff.mp ((fundamentalConv conv).agree natFits)
    cases unique l c
    change Decodes _ (.Sigma _ _) _ at r
    generalize eq : pairTree D F = R at r
    cases r with
    | dark t => cases t
    | step s => cases s
    | sigma x i =>
      cases domain eq
      obtain ⟨_,_,e,aa⟩ := typed ha
      cases unique x e
      rw [fiber eq aa]
      exact ⟨⟨_,_,ha,x⟩,_,_,hb,subCode (i _ aa)⟩

private theorem body {C b a D F} (h : Checked (.Lam C b) (fnTree D F))
    (ha : Direct bare loops.raw a C) : Checked (b.subst [a]) (F (inst natLoop a)) := by
  obtain ⟨_,_,u,c⟩ := h.direct
  cases u with
  | @lam _ _ _ _ U _ bt =>
    change Decodes _ (.Pi _ _) _ at c
    generalize eq : fnTree D F = R at c
    cases c with
    | dark t => cases t
    | step s => cases s
    | pi x i =>
      cases domain eq
      obtain ⟨_,_,e,aa⟩ := typed (.direct ha)
      cases unique x e
      rw [fiber eq aa]
      have fit := Fits.cons (A := C) (a := inst natLoop a) (b := inst natLoop a)
        (natFits.lift (Nat.le_max_left 1 _))
        (At.lift ⟨_,x,x,aa⟩ (Nat.le_max_right 1 _))
      have r := subCode (B := U) (a := a) (i _ aa)
      rw [Raw.inst_subst] at r
      obtain ⟨E,v,m⟩ := bt.invert
      have ht := HasType.direct (Substitution.single v ha)
      rcases m with rfl|⟨_,cv⟩
      · rw [← Raw.inst_subst] at r; exact ⟨_,_,ht,r⟩
      obtain ⟨_,l,t⟩ := universe_iff.mp ((fundamentalConv cv).agree fit)
      cases unique t r
      rw [← Raw.inst_subst] at l
      exact ⟨_,_,ht,l⟩

private inductive Value : Expr → Prop where
  | pair : Value (.Pair P a b)
  | lam : Value (.Lam C b)
  | succ : Value (.Succ a)

private def EndAt (M : Prop) (z : Expr) := Value z ∨ M ∧ ∃ q, Release z q

private theorem released {R} (s : Release z q) : ¬ (Value z ∧ Checked z R) := by
  rintro ⟨v,_⟩
  cases v <;> cases s

private theorem idLive {A x y R j} (d : Decodes j (inst natLoop (.Id A x y)) R) :
    Live R := by
  change Decodes _ (.Id _ _ _) _ at d
  cases d with
  | dark t => cases t
  | step t => cases t
  | id =>
    intro e
    have h := congrFun (congrFun (congrFun e [none]) .Nat) .Nat
    obtain ⟨_,bad,_⟩ := h.mpr trivial
    cases bad

private def Subruns (M : Prop) (n : Nat) (p : Expr) :=
  ∀ {u v R q}, sizeOf u < sizeOf p → Steps n u v → M → Release v q →
    Checked u R → Live R → (¬ Fault M u) → False

private def SmallerRuns (M : Prop) (n : Nat) :=
  ∀ {k u v R}, k < n → Steps k u v → EndAt M v → Checked u R → Live R →
    (¬ Fault M u) → ¬ ¬ (Value v ∧ Checked v R)

private theorem appRun {f a A B R j} (ih : SmallerRuns M n)
    (sub : Subruns M n (.App f a)) (w : Steps n (.App f a) z)
    (out : EndAt M z) (ft : HasType bare loops.raw f (.Pi A B))
    (at' : HasType bare loops.raw a A) (d : Decodes j (inst natLoop (B.subst [a])) R)
    (live : Live R) (safe : ¬ Fault M (.App f a)) : ¬ ¬ (Value z ∧ Checked z R) := by
  rcases w.split (fun x => .App x a)
    (by
      intro x y t
      cases t with
      | rule => contradiction
      | beta => exact .inl (by intro _ r; cases r)
      | appFn r => exact .inr ⟨_,r,rfl⟩) f rfl with ⟨_,a0,rfl⟩|⟨_,_,_,_,l,k,u,stop,s,v⟩
  · rcases out with bad|⟨mode,_,rel⟩
    · cases bad
    cases rel with
    | app r =>
      obtain ⟨_,_,c,_⟩ := typed ft
      change Decodes _ (.Pi (inst natLoop A) (inst natLoop B 1)) _ at c
      cases c with
      | dark h => cases h
      | step h => cases h
      | pi x i e =>
        obtain ⟨_,_,y,aa⟩ := typed at'
        cases unique x y
        cases unique (subCode (B := B) (a := a) (i _ aa)) d
        exact (sub (by simp; omega) a0 mode r ⟨_,_,ft,.pi x i e⟩ (Live.cod live)
          (fun h => safe (h.lift Visit.app))).elim
  cases s with
  | rule => contradiction
  | appFn r => exact (stop _ r).elim
  | beta =>
    obtain ⟨j',S,c,_⟩ := typed ft
    change Decodes _ (.Pi (inst natLoop A) (inst natLoop B 1)) _ at c
    cases c with
    | dark h => cases h
    | step h => cases h
    | pi x i e =>
      obtain ⟨_,_,y,aa⟩ := typed at'
      cases unique x y
      cases unique (subCode (B := B) (a := a) (i _ aa)) d
      intro miss
      apply ih l u (.inl .lam) ⟨_,_,ft,.pi x i e⟩ (Live.cod live)
        (fun h => safe (h.lift Visit.app))
      rintro ⟨_,lam⟩
      have no := fun ht => ih k v out ht live
        (fun h => safe (h.lift (u.resume (F := fun x => .App x a) Step.appFn .beta))) miss
      exact safe (.inl ⟨_,_,_,_,_,_,_,_,.here,ft,at',u.finish stop,.pi x i e,lam,
        fun aC => no (body lam aC),_,_,d,live,no⟩)

private theorem pairCode {A B} (pt : HasType bare loops.raw p (.Sigma A B)) :
    ∃ j D F, Decodes j (inst natLoop (.Sigma A B)) (pairTree D F) ∧
      Decodes j (inst natLoop A) D ∧
      Decodes j (inst natLoop (B.subst [.Fst p])) (F (inst natLoop (.Fst p))) ∧
      ∀ a, Joins (.Fst p) a → F (inst natLoop (.Fst p)) = F (inst natLoop a) := by
  obtain ⟨_,_,c,r⟩ := typed pt
  change Decodes _ (.Sigma (inst natLoop A) (inst natLoop B 1)) _ at c
  cases c with
  | dark h => cases h
  | step h => cases h
  | sigma x i e =>
    exact ⟨_,_,_,.sigma x i e,x,subCode (i _ r.1),
      fun _ h => e _ _ ((h.instantiate natLoop).move (stable x) r.1)⟩

private theorem Steps.first {P a b} (w : Steps n p (.Pair P a b)) : Joins (.Fst p) a := by
  generalize h : Expr.Pair P a b = y at w
  induction w with
  | done => cases h; exact .left .fst .same
  | more t _ ih => exact .left (.fstArg t) (ih h)

private theorem fstRun {A B R j} (ih : SmallerRuns M n)
    (sub : Subruns M n (.Fst p)) (w : Steps n (.Fst p) z)
    (out : EndAt M z) (pt : HasType bare loops.raw p (.Sigma A B))
    (d : Decodes j (inst natLoop A) R)
    (live : Live R) (safe : ¬ Fault M (.Fst p)) : ¬ ¬ (Value z ∧ Checked z R) := by
  rcases w.split Expr.Fst
    (by
      intro x y t
      cases t with
      | fst => exact .inl (by intro _ r; cases r)
      | fstArg r => exact .inr ⟨_,r,rfl⟩) p rfl with ⟨_,a0,rfl⟩|⟨_,_,_,_,l,k,u,stop,s,v⟩
  · rcases out with bad|⟨mode,_,rel⟩
    · cases bad
    cases rel with
    | fst r =>
      obtain ⟨_,_,_,c,x,_⟩ := pairCode pt
      cases unique x d
      exact (sub (by simp) a0 mode r ⟨_,_,pt,c⟩ (Live.dom live)
        (fun h => safe (h.lift Visit.fst))).elim
  cases s with
  | fstArg r => exact (stop _ r).elim
  | fst =>
    obtain ⟨_,_,_,c,x,_⟩ := pairCode pt
    cases unique x d
    intro miss
    apply ih l u (.inl .pair) ⟨_,_,pt,c⟩ (Live.dom live) (fun h => safe (h.lift Visit.fst))
    rintro ⟨_,pair⟩
    exact ih k v out (fields pair).1 live
      (fun h => safe (h.lift (u.resume (F := Expr.Fst) Step.fstArg .fst))) miss

private theorem sndRun {A B R j} (ih : SmallerRuns M n)
    (sub : Subruns M n (.Snd p)) (w : Steps n (.Snd p) z)
    (out : EndAt M z) (pt : HasType bare loops.raw p (.Sigma A B))
    (d : Decodes j (inst natLoop (B.subst [.Fst p])) R)
    (live : Live R) (safe : ¬ Fault M (.Snd p)) : ¬ ¬ (Value z ∧ Checked z R) := by
  rcases w.split Expr.Snd
    (by
      intro x y t
      cases t with
      | snd => exact .inl (by intro _ r; cases r)
      | sndArg r => exact .inr ⟨_,r,rfl⟩) p rfl with ⟨_,a0,rfl⟩|⟨_,_,_,_,l,k,u,stop,s,v⟩
  · rcases out with bad|⟨mode,_,rel⟩
    · cases bad
    cases rel with
    | snd r =>
      obtain ⟨_,_,_,c,_,x,_⟩ := pairCode pt
      cases unique x d
      exact (sub (by simp) a0 mode r ⟨_,_,pt,c⟩ (Live.cod live)
        (fun h => safe (h.lift Visit.snd))).elim
  cases s with
  | sndArg r => exact (stop _ r).elim
  | snd =>
    obtain ⟨_,_,_,c,_,x,e⟩ := pairCode pt
    cases unique x d
    intro miss
    apply ih l u (.inl .pair) ⟨_,_,pt,c⟩ (Live.cod live) (fun h => safe (h.lift Visit.snd))
    rintro ⟨_,pair⟩
    have b := (fields pair).2
    rw [← e _ u.first] at b
    exact ih k v out b live
      (fun h => safe (h.lift (u.resume (F := Expr.Snd) Step.sndArg .snd))) miss

private theorem jRun {m b A x y H v R j} (ih : SmallerRuns M n)
    (sub : Subruns M n (.J m b p)) (w : Steps n (.J m b p) z)
    (out : EndAt M z) (pt : HasType bare loops.raw p (.Id A x y)) (scope : JScope loops.raw A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v))
    (bt : HasType bare loops.raw b (.App (.App m x) (.Refl A x)))
    (d : Decodes j (inst natLoop (.App (.App m y) p)) R)
    (live : Live R) (safe : ¬ Fault M (.J m b p)) : ¬ ¬ (Value z ∧ Checked z R) := by
  rcases w.split (Expr.J m b)
    (by
      intro x y t
      cases t with
      | j => exact .inl (by intro _ r; cases r)
      | path r => exact .inr ⟨_,r,rfl⟩) p rfl with ⟨_,a0,rfl⟩|⟨_,_,_,_,_,k,u,stop,s,t⟩
  · rcases out with bad|⟨mode,_,rel⟩
    · cases bad
    cases rel with
    | slot => exact (safe (.inr ⟨mode,_,_,_,_,_,_,.here,.j pt scope mt bt,
        a0.finish Head.var.stop,d,live,fun _ test => ⟨_,bt,
          computedSlotFocus pt scope mt test
            (map_trace (a0.finish Head.var.stop) natLoop Head.var.stop)⟩⟩)).elim
    | path r =>
      obtain ⟨_,_,c,_⟩ := typed pt
      exact (sub (by simp; omega) a0 mode r ⟨_,_,pt,c⟩ (idLive c)
        (fun h => safe (h.lift Visit.path))).elim
  cases s with
  | path r => exact (stop _ r).elim
  | j =>
    obtain ⟨_,a⟩ := fundamental pt 1
    obtain ⟨_,l,r⟩ := universe_iff.mp (motiveJ (p := p) (y := y) scope (fundamental mt)
      natFits (a natFits) ⟨_,_,map_trace (u.finish stop) natLoop (by intro _ h; cases h)⟩)
    cases unique r d
    exact ih k t out ⟨_,_,bt,l⟩ live
      (fun h => safe (h.lift (u.resume (F := Expr.J m b) Step.path .j)))

private theorem Steps.join (w : Steps n p q) : Joins p q := by
  induction w with
  | done => exact .same
  | more s _ ih => exact .left s ih

private theorem natCode {m v R j}
    (mt : HasType bare (.Nat :: loops.raw) (fresh m) (.Sort v))
    (pt : HasType bare loops.raw p .Nat) (u : Steps n p q)
    (d : Decodes j (inst natLoop (.App m p)) R)
    {a} (rel : numbers (inst natLoop q) (inst natLoop a)) :
    Decodes (rank v) (inst natLoop (.App m a)) R := by
  obtain ⟨_,_,e,r⟩ := typed pt
  have c : Decodes 0 (inst natLoop .Nat) (leaf numbers) := .nat
  cases unique c e
  have pa := (stable c).trans ((u.join.instantiate natLoop).move (stable c) r) rel
  have eq := (fundamental mt).type (Fits.cons (A := .Nat)
    (a := inst natLoop p) (b := inst natLoop a) natFits ⟨_,.nat,.nat,pa⟩)
  rw [Raw.inst_fresh,Raw.inst_fresh] at eq
  obtain ⟨_,l,t⟩ := universe_iff.mp eq
  cases unique d l
  exact t

private theorem natLive : Live (leaf numbers) := by
  intro e
  have h : leaf numbers [] .Nat .Nat := by rw [e]; trivial
  obtain ⟨_,a,_⟩ := h
  cases a with
  | dark h => cases h
  | step h => cases h

private theorem natRun {m b s v R j} (ih : SmallerRuns M n)
    (sub : Subruns M n (.ElimNat m b s p))
    (w : Steps n (.ElimNat m b s p) z) (out : EndAt M z)
    (mt : HasType bare (.Nat :: loops.raw) (fresh m) (.Sort v))
    (bt : HasType bare loops.raw b (.App m .Zero))
    (st : HasType bare loops.raw s (natStep m)) (pt : HasType bare loops.raw p .Nat)
    (d : Decodes j (inst natLoop (.App m p)) R)
    (live : Live R) (safe : ¬ Fault M (.ElimNat m b s p)) : ¬ ¬ (Value z ∧ Checked z R) := by
  rcases w.split (Expr.ElimNat m b s)
    (by
      intro x y r
      cases r with
      | target a => exact .inr ⟨_,a,rfl⟩
      | _ => exact .inl (by intro _ a; cases a)) p rfl with ⟨_,a0,rfl⟩|⟨_,_,_,_,l,k,u,stop,h,t⟩
  · rcases out with bad|⟨mode,_,rel⟩
    · cases bad
    cases rel with
    | target r =>
      exact (sub (by simp; omega) a0 mode r ⟨_,0,pt,.nat⟩ natLive
        (fun h => safe (h.lift Visit.target))).elim
  have go := ih (R := R) k t out
  have next := fun a => safe (Fault.lift a
    (u.resume (F := Expr.ElimNat m b s) Step.target h))
  cases h with
  | target r => exact (stop _ r).elim
  | zero => exact go ⟨_,_,bt,natCode mt pt u d ⟨_,.zero,.zero⟩⟩ live next
  | litZero => exact go ⟨_,_,bt,natCode mt pt u d ⟨_,.lit,.zero⟩⟩ live next
  | litSucc =>
    rename_i i
    have a : HasType bare loops.raw (.NatLit i) .Nat := .direct .natLit
    exact go ⟨_,_,applyNatStep st a (.direct (.elimNat mt bt st a)),
      natCode mt pt u d ⟨_,.lit,.succ .lit⟩⟩ live next
  | succ =>
    intro miss
    apply ih l u (.inl .succ) ⟨_,0,pt,.nat⟩ natLive (fun a => safe (a.lift Visit.target))
    rintro ⟨_,r⟩
    obtain ⟨_,_,a,_⟩ := r.direct
    cases a with
    | succ a =>
      obtain ⟨_,_,e,x⟩ := typed a
      cases unique (show Decodes 0 (inst natLoop .Nat) (leaf numbers) from .nat) e
      obtain ⟨_,x,y⟩ := x
      exact go ⟨_,_,applyNatStep st a (.direct (.elimNat mt bt st a)),
        natCode mt pt u d ⟨_,.succ x,.succ y⟩⟩ live next miss

/-- A head contraction shortens the run. If the frame stays frozen,
the forced operand has the same run length and smaller syntax. -/
private theorem recover {R} (w : Steps n p z) (out : EndAt M z)
    (h : Checked p R) (live : Live R) (safe : ¬ Fault M p) :
    ¬ ¬ (Value z ∧ Checked z R) := by
  induction n using Nat.strongRecOn generalizing p z R with
  | ind n ih =>
    have recs : SmallerRuns M n := fun l => ih _ l
    generalize eqp : sizeOf p = d
    induction d using Nat.strongRecOn generalizing p z R with
    | ind d inner =>
      have sub : Subruns M n p := by
        intro u v T q lt a m s t l f
        exact inner (sizeOf u) (by omega) a (.inr ⟨m,_,s⟩) t l f rfl (released s)
      obtain ⟨_,_,a,d⟩ := h.direct
      generalize eq : loops.raw = G at a
      cases a <;> try subst G
      case app f x => exact appRun recs sub w out f x d live safe
      case freshApp f =>
        obtain ⟨g,x,e⟩ := freshOrdinary f
        rw [← e] at d
        exact appRun recs sub w out (eq.symm ▸ g) (eq.symm ▸ x) d live safe
      case fst t => exact fstRun recs sub w out t d live safe
      case snd t => exact sndRun recs sub w out t d live safe
      case j m t j b => exact jRun recs sub w out t j m b d live safe
      case elimNat m b s t => exact natRun recs sub w out m b s t d live safe
      case elimSquash =>
        change Decodes _ (.Squash _) _ at d
        cases d with
        | dark x => cases x
        | step x => cases x
        | squash => exact (live rfl).elim
      case unsquashEmpty =>
        change Decodes _ (.Empty _) _ at d
        cases d with
        | dark x => cases x
        | step x => cases x
        | empty => exact (live rfl).elim
      case const l => cases l.1
      all_goals
        cases w with
        | more s => cases s
        | done =>
          rcases out with yes|⟨_,_,s⟩
          · exact fun miss => miss ⟨yes,h⟩
          · cases s

/-- A computed pair can lose its syntactic Sigma typing. Recovery only
needs the decoded tree, at the actual first field. -/
theorem second {P a b A B i} (pt : HasType bare loops.raw p (.Sigma A B))
    (test : FocusTest i (B.subst [.Fst p])) (w : Whnf bare p (.Pair P a b))
    (safe : ¬ BetaFault p) :
    ¬ ¬ ∃ T, HasType bare loops.raw b T ∧ FocusTest i T := by
  obtain ⟨_,u⟩ := counted w
  obtain ⟨_,_,_,c,_,x,e⟩ := pairCode pt
  intro miss
  apply recover (M := False) u (.inl .pair) ⟨_,_,pt,c⟩ (Live.cod (test.nontrivial x))
    (fun f => safe (f.resolve_right (fun a => a.1)))
  rintro ⟨_,h⟩
  obtain ⟨_,_,bt,d⟩ := (fields h).2
  rw [← e _ u.first] at d
  obtain ⟨_,_,y,m⟩ := test
  cases unique x y
  exact miss ⟨_,bt,_,_,d,m⟩

/-- A frozen computation at a nontrivial decoded type reaches either a
beta failure or a typed J whose path computes to the loop variable. -/
theorem frozen {T k R} (pt : HasType bare loops.raw p T)
    (d : Decodes k (inst natLoop T) R) (l : Live R)
    (w : Whnf bare p z) (s : Release z q) : ¬ ¬ (BetaFault p ∨ SlotSite p) := by
  obtain ⟨_,u⟩ := counted w
  intro no
  exact recover (M := True) u (.inr ⟨trivial,_,s⟩) ⟨_,_,pt,d⟩ l
    (fun h => no (h.imp_right And.right)) (released s)

theorem path {A x y} (pt : HasType bare loops.raw p (.Id A x y))
    (w : Whnf bare p z) (s : Release z q) : ¬ ¬ (BetaFault p ∨ SlotSite p) := by
  obtain ⟨_,_,d,_⟩ := typed pt
  exact frozen pt d (idLive d) w s

theorem function {A B a i} (ft : HasType bare loops.raw p (.Pi A B))
    (at' : HasType bare loops.raw a A) (test : FocusTest i (B.subst [a]))
    (w : Whnf bare p z) (s : Release z q) : ¬ ¬ (BetaFault p ∨ SlotSite p) := by
  obtain ⟨_,_,c,_⟩ := typed ft
  change Decodes _ (.Pi (inst natLoop A) (inst natLoop B 1)) _ at c
  cases c with
  | dark h => cases h
  | step h => cases h
  | pi x i e =>
    obtain ⟨_,_,y,aa⟩ := typed at'
    cases unique x y
    exact frozen ft (.pi x i e) (Live.cod (test.nontrivial (subCode (i _ aa)))) w s

theorem application {A B a i C b} (ft : HasType bare loops.raw p (.Pi A B))
    (at' : HasType bare loops.raw a A) (test : FocusTest i (B.subst [a]))
    (w : Whnf bare p (.Lam C b)) (safe : ¬ BetaFault (.App p a)) :
    ¬ ¬ ∃ T, HasType bare loops.raw (b.subst [a]) T ∧ FocusTest i T := by
  obtain ⟨_,_,c,_⟩ := typed ft
  change Decodes _ (.Pi (inst natLoop A) (inst natLoop B 1)) _ at c
  cases c with
  | dark h => cases h
  | step h => cases h
  | pi x i e =>
    rename_i _ F _
    obtain ⟨_,_,y,aa⟩ := typed at'
    cases unique x y
    have d := subCode (B := B) (a := a) (i _ aa)
    have live := test.nontrivial d
    obtain ⟨_,u⟩ := counted w
    intro miss
    apply recover (M := False) u (.inl .lam) ⟨_,_,ft,.pi x i e⟩ (Live.cod live)
      (fun f => safe ((f.resolve_right (fun t => t.1)).lift Visit.app))
    rintro ⟨_,lam⟩
    have no : ¬ Checked (b.subst [a]) (F (inst natLoop a)) := by
      rintro ⟨_,_,ht,r⟩
      obtain ⟨_,_,j,m⟩ := test
      cases unique d j
      exact miss ⟨_,ht,_,_,r,m⟩
    exact safe ⟨_,_,_,_,_,_,_,_,.here,ft,at',w,.pi x i e,lam,
      fun aC => no (body lam aC),_,_,d,live,no⟩

end Recovery

theorem ShortestRun.secondFault {n i p A B} (r : ShortestRun n i (.Snd p))
    (pt : HasType bare loops.raw p (.Sigma A B)) (t : FocusTest i (B.subst [.Fst p])) :
    ¬ ¬ Recovery.BetaFault p := by
  obtain ⟨_,_,_,_,_,s,w,l,v⟩ := r.secondPair pt t
  intro safe
  exact Recovery.second pt t (.more s w) safe fun ⟨_,h,d⟩ => r.least l v h d

theorem ShortestRun.applicationFault {n i p a A B C b} (r : ShortestRun n i (.App p a))
    (ft : HasType bare loops.raw p (.Pi A B)) (at' : HasType bare loops.raw a A)
    (t : FocusTest i (B.subst [a])) (w : Whnf bare p (.Lam C b)) :
    ¬ ¬ Recovery.BetaFault (.App p a) := by
  obtain ⟨_,l,u⟩ := r.time.frame (F := fun x => .App x a) Step.appFn w
  obtain ⟨_,k,v⟩ := u.advance (.inl .beta)
  intro safe
  exact Recovery.application ft at' t w safe fun ⟨_,h,d⟩ => r.least (by omega) v h d

/-- The alternatives at a shortest tested erased run. Each is local to
the displayed subject. No reconstruction frontier is needed. -/
inductive TimedGap (n : Nat) (i : Probe) : Expr → Prop where
  | app : HasType bare loops.raw p (.Pi A B) → HasType bare loops.raw a A →
      FocusTest i (B.subst [a]) →
      (∀ q, ForcingMove p q → ¬ HasType bare loops.raw q (.Pi A B)) →
      (∀ q z, StrictAhead p q → ErasedAhead a z → LoopRelated A a z →
        HasType bare loops.raw z A → ¬ HasType bare loops.raw q (.Pi A B)) →
      ((∃ z q, Whnf bare p z ∧ Release z q) ∨
        ∃ C b k, Whnf bare p (.Lam C b) ∧ k < n ∧ ErasedTime k i (b.subst [a])) →
      (∀ C b, Whnf bare p (.Lam C b) → HasType bare loops.raw (.Lam C b) (.Pi A B) →
        ∀ z q S, HasType bare loops.raw z A → LoopRelated A a z → ErasedAhead (b.subst [a]) q →
          ¬ Rebuild.BetaReplay C z b q S) →
      (∀ C b, Whnf bare p (.Lam C b) → HasType bare loops.raw (.Lam C b) (.Pi A B) →
        p = .Lam C b ∧ (∀ k, b ≠ .Var k) ∧ (∀ f, b = fresh f → ¬ HasType bare loops.raw f (.Pi A B)) ∧
        (∀ z, ErasedAhead a z → LoopRelated A a z → ¬ Direct bare loops.raw z C) ∧
        ∃ E, Direct bare (C :: loops.raw) b E ∧
          ∀ z q S, LoopRelated A a z → ErasedAhead (b.subst [a]) q → HasType bare loops.raw q S →
            ¬ (LoopMap i (E.subst [z]) S ∨ LoopMap i (B.subst [z]) S)) →
      (¬ BetaPrefix (.Pi A B) p) →
      (∀ C b, Whnf bare p (.Lam C b) → ¬ ¬ Recovery.BetaFault (.App p a)) →
      (∀ z q, Whnf bare p z → Release z q → ¬ ¬ (Recovery.BetaFault p ∨ Recovery.SlotSite p)) →
      TimedGap n i (.App p a)
  | snd : HasType bare loops.raw p (.Sigma A B) → FocusTest i (B.subst [.Fst p]) →
      FiberLoss i B (.Fst p) → DistinctSample A (.Fst p) → (¬ LoopNeutral p) →
      (∃ q P a b k, Step bare p q ∧ Whnf bare q (.Pair P a b) ∧ k < n ∧ ErasedTime k i b) →
      (∀ q, StrictAhead p q → LoopRelated A (.Fst p) (.Fst q) →
        ¬ HasType bare loops.raw q (.Sigma A B)) →
      (∀ P a b, Whnf bare p (.Pair P a b) → ¬ HasType bare loops.raw (.Pair P a b) (.Sigma A B)) →
      (∀ P a b z, Whnf bare p (.Pair P a b) → ErasedAhead b z →
        ¬ HasType bare loops.raw z (B.subst [a])) →
      (∀ P a b z q S, Whnf bare p (.Pair P a b) → LoopRelated A (.Fst p) z →
        ErasedAhead b q → HasType bare loops.raw q S → ¬ LoopMap i (B.subst [z]) S) →
      (¬ BetaPrefix (.Sigma A B) p) →
      (¬ ¬ Recovery.BetaFault p) →
      TimedGap n i (.Snd p)
  | path : HasType bare loops.raw p (.Id A x y) → JScope loops.raw A x H →
      HasType bare H (K1.fresh (K1.fresh m)) (.Sort v) →
      HasType bare loops.raw b (.App (.App m x) (.Refl A x)) →
      FocusTest i (.App (.App m y) p) → MotiveLoss i m A x y p → LoopNeutral p →
      LoopNonVar p → PathSeparation i m A x y → DistinctSample A y →
      (∃ z q, Whnf bare p z ∧ Release z q ∧ Head z) →
      JMinimum n i m b p A x y → PathBudget n i b p →
      (∀ q z, StrictAhead p q → LoopRelated A y z → ¬ HasType bare loops.raw q (.Id A x z)) →
      (∀ q T, ErasedAhead p q → HasType bare loops.raw q T → ¬ LoopTest T) →
      (∀ C l u, Whnf bare A (.Id C l u) → IdentityCrossing A x y) →
      (∀ z, LoopRelated A y z → ¬ BetaPrefix (.Id A x z) p) →
      (¬ ¬ (Recovery.BetaFault p ∨ Recovery.SlotSite p)) →
      TimedGap n i (.J m b p)

theorem ShortestRun.appGap {n i p a A B} (r : ShortestRun n i (.App p a))
    (ft : HasType bare loops.raw p (.Pi A B)) (at' : HasType bare loops.raw a A)
    (t : FocusTest i (B.subst [a])) : TimedGap n i (.App p a) :=
  .app ft at' t (fun _ s qt =>
    r.loss (s.imp Step.appFn Release.app) (.direct (.app qt at')) t)
    (fun _ _ => r.appRepair ft t) r.time.application
    (fun _ _ w ht _ _ _ zt => r.betaReplay w ht t zt) (by
      intro C b w ht
      have e := r.lambdaStart at' t w ht
      subst p
      refine ⟨rfl,?_,?_,fun _ => r.noDirectArgument ht t,r.betaMap ht t⟩
      · rintro k rfl
        exact r.noVarBody ht at' t
      · rintro f rfl h
        exact r.noEtaBody h at' t) (r.noPiBeta ft at' t)
    (fun _ _ => r.applicationFault ft at' t) (fun _ _ => Recovery.function ft at' t)

theorem ShortestRun.gap {n i p T} (r : ShortestRun n i p)
    (h : HasType bare loops.raw p T) (t : FocusTest i T) : TimedGap n i p := by
  obtain ⟨_,d,u⟩ := directFocus h t
  rcases r.time.progress with pr|⟨_,_,_,rfl⟩|⟨rfl,_,_,rfl⟩
  · generalize ctx : loops.raw = G at d
    cases d <;> try subst G
    case fst pt => exact (r.noFst pt u).elim
    case snd pt =>
      obtain ⟨a,b,c⟩ := r.sndLoss pt u
      exact .snd pt u a b c (r.secondPair pt u) (fun _ => r.sigmaRepair pt u)
        (fun _ _ _ => r.pairEndpoint pt u) (fun _ _ _ _ w => r.fieldRepair pt u w)
        (fun _ _ _ _ _ _ w => r.fieldMap pt u w) (r.noSigmaBeta pt u) (r.secondFault pt u)
    case app ft at' => exact r.appGap ft at' u
    case freshApp ft =>
      obtain ⟨f,a,e⟩ := freshOrdinary ft
      exact r.appGap (ctx.symm ▸ f) (ctx.symm ▸ a) (e.symm ▸ u)
    case j mt pt j bt =>
      obtain ⟨a,b,c,d,e⟩ := r.pathLoss pt j mt bt u
      obtain ⟨_,_,w,s⟩ := r.time.pathRelease b c
      exact .path pt j mt bt u a b c d e ⟨_,_,w,s,b.releaseHead w s⟩ (r.jMinimum j mt d) r.pathBudget
        (fun _ _ => r.pathRepair j mt bt d) (fun _ _ => r.pathRoot)
        (fun _ _ _ => r.identityPath pt (a.unrelated c) e)
        (fun _ => r.noPathBeta j mt bt d) (Recovery.path pt w s)
    case elimNat mt bt st pt =>
      exact (r.noNat mt bt st pt u).elim
    case elimSquash => exact (noFocusSquash u).elim
    case unsquashEmpty => exact (noFocusEmpty u).elim
    all_goals rcases pr with ⟨_,s⟩|fr <;> first | cases fr | cases s
    all_goals contradiction
  · exact (r.noPair d u).elim
  · exact (testedChain (.finish ⟨_,_,.done (by intro _ s; cases s)⟩) h t).elim

/-- Descent is constructive. A smaller run may change all three of
the probe, the tested type and the subject. -/
theorem ErasedTime.descent {n i p T} (r : ErasedTime n i p)
    (h : HasType bare loops.raw p T) (t : FocusTest i T)
    (clear : ∀ k j q, k ≤ n → ShortestRun k j q → ¬ TimedGap k j q) : False := by
  induction n using Nat.strongRecOn generalizing i p T with
  | ind n ih =>
    have least : MinimalTime n := fun l u a b =>
      ih _ l u a b (fun _ _ _ le => clear _ _ _ (by omega))
    have v : ShortestRun n i p := ⟨r,least⟩
    exact clear n i p (Nat.le_refl _) v (v.gap h t)

theorem ProbeRun.descent {i p T} (r : ProbeRun true i (inst (erase oneLoop) p))
    (h : HasType bare loops.raw p T) (t : FocusTest i T)
    (clear : ∀ n j q, ShortestRun n j q → ¬ TimedGap n j q) : False := by
  obtain ⟨_,u⟩ := r.timed
  exact ErasedTime.descent u h t fun _ _ _ _ => clear _ _ _

theorem no_last_release_of_timed_gaps
    (clear : ∀ n i p, ShortestRun n i p → ¬ TimedGap n i p) :
    ∀ f, HasType bare loops.raw f kGoal → ¬ LastRelease f := by
  intro f h _
  obtain ⟨_,_,w,a⟩ := testedDoublePath h loopTest_goal
  exact ProbeRun.descent (.before w (.finish a)) h loopTest_goal clear

theorem exclude_of_timed_gaps {D : Signature} [Bare D] (ng : ∀ i, D.arity i = none)
    (clear : ∀ n i p, ShortestRun n i p → ¬ TimedGap n i p) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) :=
  (no_last_release_iff_exclusion ng).mp (no_last_release_of_timed_gaps clear)

/-- A nonempty computation of the input cannot keep its required
typing at the endpoint, even if intermediate typings are discarded. -/
theorem ShortestRun.inputLoss {n i p q z T} {F : Expr → Expr} (r : ShortestRun n i (F p))
    (lift : ∀ {a b}, Step bare a b → Step bare (F a) (F b))
    (s : Step bare p q) (w : Whnf bare q z)
    (h : HasType bare loops.raw (F z) T) : ¬ FocusTest i T := by
  obtain ⟨_,lt,v⟩ := r.time.advance (.inl (lift s))
  obtain ⟨_,le,u⟩ := v.frame lift w
  exact r.least (by omega) u h

theorem ShortestRun.appInput {n i p q z a A B} (r : ShortestRun n i (.App p a))
    (s : Step bare p q) (w : Whnf bare q z)
    (at' : HasType bare loops.raw a A) (t : FocusTest i (B.subst [a])) :
    ¬ HasType bare loops.raw z (.Pi A B) :=
  fun ft => r.inputLoss (F := fun g => .App g a) Step.appFn s w (.direct (.app ft at')) t

theorem ShortestRun.freshInput {n i p q z A G B} (r : ShortestRun n i (fresh p))
    (ctx : loops.raw = A :: G) (s : Step bare p q) (w : Whnf bare q z)
    (t : FocusTest i B) : ¬ HasType bare G z (.Pi A B) :=
  fun ft => r.inputLoss (F := fresh) (fun u => .appFn (liftStep u)) s w
    (ctx.symm ▸ HasType.direct (.freshApp ft)) t

/-- Start the time descent inside KQ's projection stack. The bound
comes from this site, even when the final shortest run is unrelated. -/
theorem Obstruction.timedGap {f T i p S} (o : Obstruction f T) (site : Projected f i p)
    (h : HasType bare loops.raw p S) (t : FocusTest i S) :
    ∃ n, ErasedTime n i p ∧ ¬ ¬ ∃ k j q, k ≤ n ∧ ShortestRun k j q ∧ TimedGap k j q := by
  obtain ⟨n,u⟩ := (o.splitRun site).erased.timed
  exact ⟨n,u,fun no => ErasedTime.descent u h t fun _ _ _ l v gap => no ⟨_,_,_,l,v,gap⟩⟩

theorem exclude_of_joint_gaps {D : Signature} [Bare D] (ng : ∀ i, D.arity i = none)
    (clear : ∀ f T n i p, Obstruction f T → Critical f → ForcingGap f →
      ShortestRun n i p → ¬ TimedGap n i p) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) := by
  apply exclude_of_forcing_gaps ng
  intro f T o c gap
  obtain ⟨_,_,u⟩ := o.timedGap .root o.1 o.2.1
  exact u fun ⟨_,_,_,_,r,g⟩ => clear _ _ _ _ _ o c gap r g

end K1.GpdRaw
