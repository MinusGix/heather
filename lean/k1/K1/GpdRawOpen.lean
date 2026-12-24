import K1.GpdRawMain
import K1.RawOpenConv

namespace K1.GpdRaw

open Gpd.Interp.Test Gpd.Interp.Test.Spine RawOpen
open Raw (inst push Env inst_step)

private def openLoop : Env := push (.Var 0) (push (.Var 1) (push (.Var 2) (fun i => .Var (i+3))))

private theorem inst_openLoop (t : Expr) (k := 0) : inst openLoop t k = t := by
  have eq : openLoop = Expr.Var := by
    funext i
    match i with
    | 0 | 1 | 2 | _+3 => rfl
  rw [eq]
  unfold inst
  induction t generalizing k <;> simp only [Expr.mapVars, *] <;> try rfl
  case Var i =>
    split
    · rfl
    · simp [Expr.shift,Expr.mapVars,show i-k+k = i by omega]

theorem slotZero {D : Tree} {x y} : ident D x y [] (.Var 0) (.Var 0) := by
  refine .inr ⟨Head.var.neutral,Head.var.neutral,fun _ => Iff.rfl,?_⟩
  intro i w
  cases whnf_unique (.done Head.var.stop) w

private theorem fitsOpen : Fits 1 loops.raw openLoop openLoop := by
  have u : At 1 (.Sort .zero) (.Sort .zero) (.Var 2) (.Var 2) :=
    ⟨_,.sort (by decide),.sort (by decide),universe_iff.mpr ⟨_,(.dark .var),(.dark .var)⟩⟩
  have x : At 1 (.Var 2) (.Var 2) (.Var 1) (.Var 1) :=
    ⟨_,(.dark .var),(.dark .var),trivial⟩
  have p : At 1 (.Id (.Var 2) (.Var 1) (.Var 1))
      (.Id (.Var 2) (.Var 1) (.Var 1)) (.Var 0) (.Var 0) :=
    ⟨_,.id (.dark .var) trivial trivial,.id (.dark .var) trivial trivial,slotZero⟩
  exact .cons (.cons (.cons .nil u) x) p

private theorem goal_neutral {n D f} (d : Decodes n (inst openLoop kGoal) D)
    (r : D [] f f) : Neutral f := by
  change Decodes n (.Id (.Id (.Var 2) (.Var 1) (.Var 1))
    (.Var 0) (.Refl (.Var 2) (.Var 1))) D at d
  cases d with
  | step s => cases s
  | dark h => cases h
  | id a =>
    cases a with
    | step s => cases s
    | dark h => cases h
    | id =>
      rcases r with ⟨h,_⟩|h
      · rcases h with ⟨_,p,_⟩|⟨_,q,_⟩
        · exact (Head.var.neutral.noPath p).elim
        · exact (q.noPath ⟨_,_,.done (by intro _ s; cases s)⟩).elim
      · exact h.1

/-- Even the conversion premise of LoopBreak.change alone is impossible. -/
theorem no_diagonal_conversion {C a u} :
    ¬ Conv bare loops.raw (.Sort u) (.Id C a a) kGoal := by
  intro c
  obtain ⟨_,l,r⟩ := universe_iff.mp ((fundamentalConv c).agree fitsOpen)
  change Decodes _ (.Id (inst openLoop C) (inst openLoop a) (inst openLoop a)) _ at l
  cases l with
  | step s => cases s
  | dark h => cases h
  | id _ _ aa =>
    have p : path (.Refl .Nat .Zero) := ⟨_,_,.done (by intro _ s; cases s)⟩
    exact (goal_neutral (f := .Refl .Nat .Zero) r (.inl ⟨aa,p,p⟩)).noPath p

/-- The entire trace is covered, even if the intermediate terms lose typing. -/
theorem loop_no_refl {f C a} (h : HasType bare loops.raw f kGoal) :
    ¬ Whnf bare f (.Refl C a) := by
  obtain ⟨_,q⟩ := fundamental h 1
  obtain ⟨_,d,_,z⟩ := q fitsOpen
  have n := goal_neutral d z
  clear h q d z
  intro w
  generalize eq : Expr.Refl C a = t at w
  induction w with
  | done =>
    cases eq
    exact n.noPath ⟨_,_,.done (by intro _ s; cases s)⟩
  | more s _ ih =>
    exact ih ((Neutral.after (inst_step (fun _ => rfl) openLoop s)).mp n) eq

theorem loop_frozen {f} (h : HasType bare loops.raw f kGoal) :
    ∃ g, Whnf bare f g ∧ Frozen (erase oneLoop) g := by
  obtain ⟨g,w,r⟩ := loop_normal h
  rcases r with b|⟨_,_,_,rfl,_⟩
  · exact ⟨_,w,b⟩
  · exact (loop_no_refl h w).elim

private def test := Expr.ElimEmpty .Nat .Zero

private theorem idHead {n T R} (d : Decodes n T R)
    (miss : ¬ R [none] test test) :
    ∃ A x y D, Whnf bare T (.Id A x y) ∧ R = ident D x y ∧ Decodes n A D := by
  have point {n A D} (e : Decodes n A D) : D [] test test := by
    have no : NoVar test := by
      intro i w
      have eq := whnf_unique (Whnf.done (x := test) Head.empty.stop) w
      contradiction
    exact neutral e Head.empty.neutral Head.empty.neutral no no
  induction d with
  | step s _ ih =>
    obtain ⟨_,_,_,_,w,e⟩ := ih miss
    exact ⟨_,_,_,_,.more s w,e⟩
  | id d => exact ⟨_,_,_,_,.done (by intro _ s; cases s),rfl,d⟩
  | pi d | sigma d => exact (miss (point d)).elim
  | sort => exact (miss (universe_iff.mpr ⟨_,.dark .empty,.dark .empty⟩)).elim
  | nat => exact (miss ⟨_,.dark .empty,.dark .empty⟩).elim
  | _ => exact (miss trivial).elim

private theorem identEndpoints {A B x y z w} (e : ident A x y = ident B z w)
    (l : B [] z z) (r : B [] w w) : B [] x z ∧ B [] y w := by
  have dom : A = B := funext fun t => congrFun e (some .Nat :: t)
  cases dom
  have left := congrFun (congrFun (congrFun e [none,none]) (.Refl .Nat z)) .Nat
  have right := congrFun (congrFun (congrFun e [none]) (.Refl .Nat w)) .Nat
  simp [ident] at left right
  exact ⟨left.mpr l,right.mpr r⟩

private def pointTree := leaf (fun _ _ => True)
private def pathTree := ident pointTree (.Var 1) (.Var 1)
private def goalTree := ident pathTree (.Var 0) (.Refl (.Var 2) (.Var 1))

private theorem goalCode (n : Nat) : Decodes n kGoal goalTree :=
  .id (.id (.dark .var) trivial trivial) slotZero (.inl ⟨trivial,
    ⟨_,_,.done (by intro _ s; cases s)⟩,⟨_,_,.done (by intro _ s; cases s)⟩⟩)

/-- The type tree remembers the two distinct path heads even when the
underlying point type changes during a release. -/
private def Marked (R : Tree) :=
  ∃ D a b l r, R = ident (ident D a b) l r ∧ Whnf bare l (.Var 0) ∧ path r ∧ D [] a b

private theorem markedGoal : Marked goalTree :=
  ⟨_,_,_,_,_,rfl,.done Head.var.stop,⟨_,_,.done (by intro _ s; cases s)⟩,trivial⟩

private theorem heads {n T R} (mark : Marked R) (l : Decodes n T R) :
    ∃ A x y B a b, Whnf bare T (.Id A x y) ∧ Whnf bare A (.Id B a b) ∧
      Whnf bare x (.Var 0) ∧ path y := by
  obtain ⟨D,i,j,f,g,rfl,t,p,xx⟩ := mark
  obtain ⟨A,x,y,E,w,e,d⟩ := idHead l (by rintro ⟨_,h,_⟩; contradiction)
  have nf : Neutral f := ⟨_,t,.var⟩
  obtain ⟨a,b⟩ := identEndpoints (B := ident D i j) (z := f) (w := g) e.symm
    (.inr ⟨nf,nf,fun _ => Iff.rfl,fun _ u => by cases whnf_unique t u⟩) (.inl ⟨xx,p,p⟩)
  have dom : ident D i j = E := funext fun t => congrFun e (some .Nat :: t)
  rw [← dom] at d
  obtain ⟨_,_,_,_,inner,_⟩ := idHead d (by rintro ⟨_,h,_⟩; contradiction)
  refine ⟨A,x,y,_,_,_,w,inner,?_,?_⟩
  · rcases a with ⟨_,_,h⟩|⟨_,_,h⟩
    · exact (nf.noPath h).elim
    · exact (h.1 0).mpr t
  · rcases b with ⟨_,h,_⟩|⟨_,h,_⟩
    · exact h
    · exact (h.noPath p).elim

/-- Sort conversion to the loop goal forces the identity head and both
endpoint computations, without requiring typing of any reduct. -/
theorem loop_conversion {T u} (c : Conv bare loops.raw (.Sort u) T kGoal) :
    ∃ A x y B a b, Whnf bare T (.Id A x y) ∧ Whnf bare A (.Id B a b) ∧
      Whnf bare x (.Var 0) ∧ path y := by
  obtain ⟨_,l,r⟩ := universe_iff.mp ((fundamentalConv c).agree fitsOpen)
  rw [inst_openLoop] at l r
  cases unique (goalCode 0) r
  exact heads markedGoal l

/-- A root J must expose both identity constructors in its applied motive.
No final conversion can hide a stuck computation in either endpoint. -/
theorem loop_j_motive {m b p} (h : HasType bare loops.raw (.J m b p) kGoal) :
    ∃ A x y C l r B a c, HasType bare loops.raw p (.Id A x y) ∧
      HasType bare loops.raw b (.App (.App m x) (.Refl A x)) ∧
      Whnf bare (.App (.App m y) p) (.Id C l r) ∧ Whnf bare C (.Id B a c) ∧
      Whnf bare l (.Var 0) ∧ path r := by
  cases h with
  | direct d => cases d
  | change d e =>
    cases d with
    | j t _ _ branch =>
      obtain ⟨_,_,_,_,_,_,w⟩ := loop_conversion e
      exact ⟨_,_,_,_,_,_,_,_,_,t,branch,w⟩

/-- One operational obligation covers both remaining cases. The term
whose trace is tested is the original candidate, with no typing required
of the final frozen expression. -/
theorem no_frozen_trace_iff_exclusion {D : Signature} [Bare D] (ng : ∀ i, D.arity i = none) :
    (∀ f g, HasType bare loops.raw f kGoal → Whnf bare f g → ¬ Frozen (erase oneLoop) g) ↔
      (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) := by
  rw [← no_loopBreak_iff_exclusion ng, no_loopBreak_iff]
  constructor
  · intro law f h
    obtain ⟨g,t,k⟩ := loop_frozen h
    exact law f g h t k
  · exact fun law f _ h => (law f h).elim

private theorem fixed {ρ : Env} {i} (e : ∀ j, j < i → ρ j = .Var j) (t : Expr)
    (d : Nat) (h : t.Scoped (d+i)) : inst ρ t d = t := by
  unfold inst
  induction t generalizing d <;>
    simp only [Expr.mapVars, Expr.Scoped, Nat.add_right_comm _ i 1] at * <;>
    first | rfl | simp_all
  case Var j =>
    intro h
    rw [e _ (by omega)]
    simp [Expr.shift,Expr.mapVars,show j-d+d = j by omega]

theorem map_trace {t z} (w : Whnf bare t z) (ρ : Env)
    (stop : ∀ a, ¬ Step bare (inst ρ z) a) :
    Whnf bare (inst ρ t) (inst ρ z) := by
  induction w with
  | done => exact .done stop
  | more s _ ih => exact .more (inst_step (fun _ => rfl) ρ s) (ih stop)

private theorem trace_code {n t z R} (w : Whnf bare t z) (d : Decodes n t R) :
    Decodes n z R := by
  induction w with
  | done => exact d
  | more s _ ih => exact ih ((Code.after s).mp d)

/-- If the motive at a fresh stuck J still exhibits the two distinct
heads, the branch cannot compute to reflexivity. The fresh variable can
be released without changing the motive, the endpoint or the loop. -/
private theorem fresh_branch {m x b i n D}
    (mx : max m.looseBvars x.looseBvars < i)
    (d : Decodes n (.App (.App m x) (.J .Nat (.Refl .Nat .Zero) (.Var i))) goalTree)
    (base : Decodes n (.App (.App m x) (.J .Nat (.Refl .Nat .Zero) (.Refl .Nat .Zero))) D)
    (z : D [] b b) : ¬ path b := by
  let ρ : Env := fun j => if j = i then .Refl .Nat .Zero else .Var j
  have fix : ∀ j, j < i → ρ j = .Var j := fun j h => if_neg (Nat.ne_of_lt h)
  have same (t : Expr) (h : t.looseBvars < i) : inst ρ t = t :=
    fixed fix t 0 ((Expr.looseBvars_sound ..).mp (by omega))
  obtain ⟨T,l,r,B,a,c,w,v,u,C,y,p⟩ := heads markedGoal d
  have w' := map_trace w ρ (by intro _ s; cases s)
  change Whnf bare (.App (.App (inst ρ m) (inst ρ x))
    (.J .Nat (.Refl .Nat .Zero) (inst ρ (.Var i)))) _ at w'
  rw [same m (by omega),same x (by omega),Raw.inst_var,show ρ i = .Refl .Nat .Zero by simp [ρ]] at w'
  have v' := map_trace v ρ (by intro _ s; cases s)
  have u' := map_trace u ρ (by rw [Raw.inst_var,fix 0 (by omega)]; intro _ s; cases s)
  rw [Raw.inst_var,fix 0 (by omega)] at u'
  have p' : path (inst ρ r) := ⟨_,_,map_trace p ρ (by intro _ s; cases s)⟩
  have out := trace_code w' base
  change Decodes _ (.Id (inst ρ T) (inst ρ l) (inst ρ r)) _ at out
  cases out with
  | dark h => cases h
  | step s => cases s
  | id t =>
    have inner := trace_code v' t
    change Decodes _ (.Id _ _ _) _ at inner
    cases inner with
    | dark h => cases h
    | step s => cases s
    | id =>
      intro pb
      rcases z with ⟨h,_⟩|⟨q,_⟩
      · rcases h with ⟨_,q,_⟩|⟨_,q,_⟩
        · exact Neutral.noPath ⟨_,u',.var⟩ q
        · exact q.noPath p'
      · exact q.noPath pb

/-- A based J on a loop with a nonvariable neutral scrutinee cannot
finish the computation by returning a branch that exposes reflexivity.
The endpoint is the same expression at both ends of the input type. -/
theorem loop_no_neutral_branch {p A x H m b u v}
    (t : HasType bare loops.raw p (.Id A x x))
    (j : JScope loops.raw A x H)
    (mty : HasType bare H (fresh (fresh m)) (.Sort v))
    (bt : HasType bare loops.raw b (.App (.App m x) (.Refl A x)))
    (c : Conv bare loops.raw (.Sort u) (.App (.App m x) p) kGoal)
    (np : Neutral p) (nv : NoVar p) : ¬ path b := by
  obtain ⟨n,w⟩ := fundamental t 1
  obtain ⟨_,d,_,_⟩ := w fitsOpen
  rw [inst_openLoop] at d
  cases d with
  | dark h => cases h
  | step s => cases s
  | id a _ xx =>
    let i := max m.looseBvars x.looseBvars + 1
    let q := Expr.J .Nat (.Refl .Nat .Zero) (.Var i)
    let r := Expr.J .Nat (.Refl .Nat .Zero) (.Refl .Nat .Zero)
    have applyM {l k} (e : At n (.Id A x x) (.Id A x x) l k) :
        universeRel (rank v) (.App (.App m x) l) (.App (.App m x) k) := by
      rw [← inst_openLoop A,← inst_openLoop x] at e
      have h := motive (y := inst openLoop x) (z := inst openLoop x) j
        (fundamental mty) fitsOpen e
      rwa [inst_openLoop,inst_openLoop] at h
    have qh : Head q := .j .var
    have nq : NoVar q := by
      intro k s
      have bad := whnf_unique (.done qh.stop) s
      contradiction
    obtain ⟨_,dp,dq⟩ := universe_iff.mp (applyM (l := p) (k := q)
      ⟨_,.id a xx xx,.id a xx xx,.inr ⟨np,qh.neutral,fun k => iff_of_false (nv k) (nq k),fun _ w => (nv _ w).elim⟩⟩)
    obtain ⟨_,dc,dg⟩ := universe_iff.mp ((fundamentalConv c).agree fitsOpen)
    rw [inst_openLoop] at dc dg
    cases unique (goalCode 0) dg
    cases unique dc dp
    have rp : path r := ⟨_,_,.more .j (.done (by intro _ s; cases s))⟩
    obtain ⟨_,db,dr⟩ := universe_iff.mp (applyM (l := .Refl A x) (k := r)
      ⟨_,.id a xx xx,.id a xx xx,.inl ⟨xx,⟨_,_,.done (by intro _ s; cases s)⟩,rp⟩⟩)
    obtain ⟨_,s⟩ := fundamental bt 1
    obtain ⟨_,e,_,z⟩ := s fitsOpen
    rw [inst_openLoop] at e z
    cases unique db e
    exact fresh_branch (Nat.lt_succ_self _) dq dr z

private def args (y p : Expr) := push p (push y openLoop)

private theorem applyArgs (m y p : Expr) :
    inst (args y p) (fresh (fresh m)) = .App (.App m y) p := by
  unfold args
  rw [Raw.inst_fresh,Raw.inst_fresh,inst_openLoop]

private abbrev merge := args (.Var 1) (.Var 0)

private theorem mergeVar (i : Nat) : ∃ j, merge i = .Var j := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | _+5 => exact ⟨_,rfl⟩

private theorem reflectInert {ρ : Env} (env : ∀ i, ρ i = .Nat ∨ (∃ j, ρ i = .Var j) ∨ ∃ A x y, ρ i = .Id A x y)
    {t z} (w : Whnf bare t z) :
    ∀ f, inst ρ f = t → ∃ g, Whnf bare f g ∧ inst ρ g = z := by
  induction w with
  | done h =>
    intro f e
    exact ⟨_,.done (fun _ s => h _ (e ▸ inst_step (fun _ => rfl) ρ s)),e⟩
  | more s _ ih =>
    intro f e
    rcases inert_progress_id (ρ := ρ) (fun i => .inr (env i)) s e with ⟨g,k⟩|b
    · have p := inst_step (fun _ => rfl) ρ k
      rw [e] at p
      obtain ⟨_,u,r⟩ := ih g (step_unique p s)
      exact ⟨_,.more k u,r⟩
    · suffices ∀ a, Frozen ρ a → False from (this _ b).elim
      intro a h
      induction h with
      | @slot i _ _ _ _ r => rcases env i with q|⟨_,q⟩|⟨_,_,_,q⟩ <;> rw [q] at r <;> contradiction
      | _ => assumption

private theorem reflectTrace {ρ : Env} (env : ∀ i, ρ i = .Nat ∨ ∃ j, ρ i = .Var j)
    {t z} (w : Whnf bare t z) :
    ∀ f, inst ρ f = t → ∃ g, Whnf bare f g ∧ inst ρ g = z := by
  exact reflectInert (fun i => (env i).imp_right Or.inl) w

private theorem reflectId {ρ : Env} (env : ∀ i, ρ i = .Nat ∨ ∃ j, ρ i = .Var j)
    {t A x y f} (w : Whnf bare t (.Id A x y)) (e : inst ρ f = t) :
    ∃ B l r, Whnf bare f (.Id B l r) ∧ inst ρ B = A ∧ inst ρ l = x ∧ inst ρ r = y := by
  obtain ⟨g,u,q⟩ := reflectTrace env w f e
  cases g <;> try contradiction
  · rw [Raw.inst_var] at q
    rename_i i
    rcases env i with r|⟨_,r⟩ <;> rw [r] at q <;> contradiction
  · injection q with a b c
    exact ⟨_,_,_,u,a,b,c⟩

private theorem mergeEnv (i) : merge i = .Nat ∨ ∃ j, merge i = .Var j := .inr (mergeVar i)

/-- A fiber is sampled at a closed nonvariable neutral, admissible in
every decoded domain. -/
inductive Probe where
  | root
  | domain (rest : Probe)
  | fiber (rest : Probe)

private theorem testNV : NoVar test := by
  intro i w
  cases whnf_unique (Whnf.done (x := test) Head.empty.stop) w

private theorem sample {n A D} (d : Decodes n A D) : D [] test test :=
  neutral d Head.empty.neutral Head.empty.neutral testNV testNV

private def Observed : Probe → Tree → Prop
  | .root, R => Marked R
  | .domain p, R => R [none] test test ∧ Observed p (fun t => R (none :: t))
  | .fiber p, R => R [none] test test ∧ Observed p (fun t => R (some test :: t))

private theorem missLeaf {p r} (h : Observed p (leaf r)) : False := by
  induction p with
  | root =>
    change Marked (leaf r) at h
    obtain ⟨_,_,_,_,_,e,_⟩ := h
    have yes : leaf r [] (.Var 0) (.Var 0) := by rw [e]; exact slotZero
    have no : leaf r [none] (.Var 0) (.Var 0) := yes
    rw [e] at no
    obtain ⟨_,h,_⟩ := no
    contradiction
  | domain _ ih | fiber _ ih => exact ih h.2

private theorem binderHead {n T R p} (d : Decodes n T R)
    (m : Observed (.domain p) R ∨ Observed (.fiber p) R) :
    ∃ A B, Whnf bare T (.Pi A B) ∨ Whnf bare T (.Sigma A B) := by
  induction d with
  | step s _ ih =>
    obtain ⟨_,_,w|w⟩ := ih m
    · exact ⟨_,_,.inl (.more s w)⟩
    · exact ⟨_,_,.inr (.more s w)⟩
  | pi => exact ⟨_,_,.inl (.done (by intro _ s; cases s))⟩
  | sigma => exact ⟨_,_,.inr (.done (by intro _ s; cases s))⟩
  | id => rcases m with m|m <;> obtain ⟨_,h,_⟩ := m.1 <;> contradiction
  | _ => rcases m with m|m <;> exact (missLeaf m).elim

private theorem sampleEq {n A D} (d : Decodes n A D) (F : Expr → Tree) :
    (fun t x y => D [] test test ∧ F test t x y) = F test := by
  funext t x y
  exact propext ⟨And.right,fun h => ⟨sample d,h⟩⟩

private theorem fiberObs {n A D} (d : Decodes n A D) (F : Expr → Tree) (r : Rel) (p) :
    Observed (.fiber p) (node r D F) ↔ Observed p (F test) := by
  change D [] test test ∧ Observed p (fun t x y => D [] test test ∧ F test t x y) ↔ _
  rw [sampleEq d F]
  exact and_iff_right (sample d)

private theorem domainObs {n A D} (d : Decodes n A D) (F : Expr → Tree) (r : Rel) (p) :
    Observed (.domain p) (node r D F) ↔ Observed p D :=
  and_iff_right (sample d)

private def Selects (p : Probe) (f g : Expr) :=
  ∀ ρ k S, Decodes k (inst ρ f) S →
    ∃ U, Decodes k (inst ρ g) U ∧ (Observed p S ↔ Marked U)

private theorem peel {n R f ρ p} (env : ∀ i, ∃ j, ρ i = .Var j)
    (d : Decodes n (inst ρ f) R) (edge : Probe → Probe)
    (which : edge = Probe.domain ∨ edge = Probe.fiber) (m : Observed (edge p) R) :
    ∃ a, ∀ σ k S, Decodes k (inst σ f) S →
      ∃ U, Decodes k (inst σ a) U ∧ (Observed (edge p) S ↔ Observed p U) := by
  have head := binderHead (p := p) d (by rcases which with rfl|rfl; exact .inl m; exact .inr m)
  obtain ⟨_,_,w|w⟩ := head
  all_goals
    obtain ⟨g,u,q⟩ := reflectTrace (fun i => .inr (env i)) w f rfl
    cases g <;> try contradiction
    · rw [Raw.inst_var] at q
      rename_i i
      obtain ⟨_,e⟩ := env i
      rw [e] at q
      contradiction
    · rename_i A B
      rcases which with rfl|rfl
      · refine ⟨A,?_⟩
        intro σ k S h
        have out := trace_code (map_trace u σ (by intro _ s; cases s)) h
        clear h
        cases out
        case dark l => cases l
        case step l _ => cases l
        rename_i e a i
        exact ⟨_,a,domainObs a _ _ _⟩
      · refine ⟨B.subst [test],?_⟩
        intro σ k S h
        have out := trace_code (map_trace u σ (by intro _ s; cases s)) h
        rw [Raw.inst_subst, ← Raw.inst_body]
        clear h
        cases out
        case dark l => cases l
        case step l _ => cases l
        rename_i e a i
        exact ⟨_,i test (sample a),fiberObs a _ _ _⟩

private theorem focusTerm {dom n R f ρ} (env : ∀ i, ∃ j, ρ i = .Var j)
    (d : Decodes n (inst ρ f) R) (m : Observed dom R) :
    ∃ g, Selects dom f g := by
  induction dom generalizing f R with
  | root => exact ⟨f,fun _ _ _ h => ⟨_,h,Iff.rfl⟩⟩
  | domain p ih | fiber p ih =>
    first | have step := peel (p := p) env d Probe.domain (.inl rfl) m
          | have step := peel (p := p) env d Probe.fiber (.inr rfl) m
    obtain ⟨a,get⟩ := step
    obtain ⟨_,da,e⟩ := get _ _ _ d
    obtain ⟨b,useB⟩ := ih da (e.mp m)
    refine ⟨b,?_⟩
    intro σ k S h
    obtain ⟨_,v,r⟩ := get _ _ _ h
    obtain ⟨_,z,t⟩ := useB _ _ _ v
    exact ⟨_,z,r.trans t⟩

/-- Undo the identification of the two endpoint slots and the two path
slots. Only the path argument (0) and the ambient loop (2) map to 0. -/
private theorem origins {m n R} (xx : Marked R)
    (d : Decodes n (inst merge m) R) :
    ∃ A x y B a b i, Whnf bare m (.Id A x y) ∧
      Whnf bare A (.Id B a b) ∧ Whnf bare x (.Var i) ∧ path y ∧ (i = 0 ∨ i = 2) := by
  obtain ⟨_,_,_,_,_,_,w,v,u,_,_,r⟩ := heads xx d
  obtain ⟨_,_,y,h,e,l,q⟩ := reflectId mergeEnv w rfl
  obtain ⟨_,_,_,k,_⟩ := reflectId mergeEnv v e
  obtain ⟨z,t,g⟩ := reflectTrace mergeEnv r _ q
  have py : path y := by
    cases z <;> try contradiction
    · rw [Raw.inst_var] at g
      rename_i i
      obtain ⟨_,s⟩ := mergeVar i
      rw [s] at g
      contradiction
    · exact ⟨_,_,t⟩
  obtain ⟨j,b,c⟩ := reflectTrace mergeEnv u _ l
  cases j <;> try contradiction
  rw [Raw.inst_var] at c
  rename_i i
  refine ⟨_,_,_,_,_,_,i,h,k,b,py,?_⟩
  match i with
  | 0 => exact .inl rfl
  | 2 => exact .inr rfl
  | 1 | 3 | 4 | _+5 => cases c

private theorem checkOrigin {m A x y B a b i n R z p j}
    (h : Whnf bare m (.Id A x y))
    (k : Whnf bare A (.Id B a b)) (u : Whnf bare x (.Var i)) (r : path y)
    (e : args z p i = .Var j) (d : Decodes n (inst (args z p) m) R) :
    j ≠ 2 → j = 0 ∧ Marked R := by
  intro ne
  let ρ := args z p
  have w := map_trace h ρ (by intro _ s; cases s)
  have v := map_trace k ρ (by intro _ s; cases s)
  change ρ i = .Var j at e
  have t := map_trace u ρ (by rw [Raw.inst_var,e]; exact Head.var.stop)
  rw [Raw.inst_var,e] at t
  obtain ⟨_,_,s⟩ := r
  have q : path (inst ρ y) := ⟨_,_,map_trace s ρ (by intro _ l; cases l)⟩
  have out := trace_code w d
  change Decodes _ (.Id (inst ρ A) (inst ρ x) (inst ρ y)) _ at out
  cases out with
  | dark l => cases l
  | step l => cases l
  | id dt xx yy =>
    have inner := trace_code v dt
    change Decodes _ (.Id _ _ _) _ at inner
    cases inner with
    | dark l => cases l
    | step l => cases l
    | id =>
      have nx : Neutral (inst ρ x) := ⟨_,t,.var⟩
      rcases yy with ⟨ab,_⟩|bad
      · cases j with
        | zero => exact ⟨rfl,_,_,_,_,_,rfl,t,q,ab⟩
        | succ i =>
          rcases xx with ⟨_,l,_⟩|l
          · exact (nx.noPath l).elim
          · have no := l.2.2.2 i t
            rw [if_neg (show i ≠ 1 by omega)] at no
            exact (no ab).elim
      · exact (bad.1.noPath q).elim

def natLoop := push (.Var 0) (push (.Var 1) (push .Nat openLoop))
private abbrev numTree := leaf numbers
private abbrev numPath := ident numTree (.Var 1) (.Var 1)
private theorem unknownSelf : numbers (.Var 1) (.Var 1) := ⟨_,.dark .var,.dark .var⟩

theorem natFits : Fits 1 loops.raw natLoop natLoop := by
  have u : At 1 (.Sort .zero) (.Sort .zero) .Nat .Nat :=
    ⟨_,.sort (by decide),.sort (by decide),universe_iff.mpr ⟨_,.nat,.nat⟩⟩
  have x : At 1 .Nat .Nat (.Var 1) (.Var 1) := ⟨_,.nat,.nat,unknownSelf⟩
  have p : At 1 (.Id .Nat (.Var 1) (.Var 1)) (.Id .Nat (.Var 1) (.Var 1)) (.Var 0) (.Var 0) :=
    ⟨_,.id .nat unknownSelf unknownSelf,.id .nat unknownSelf unknownSelf,slotZero⟩
  exact .cons (.cons (.cons .nil u) x) p

private theorem slotCode {T} (h : HasType bare loops.raw (.Var 0) T) :
    ∃ n, Decodes n (inst natLoop T) numPath := by
  have d (n) : Decodes n (.Id .Nat (.Var 1) (.Var 1)) numPath :=
    .id .nat unknownSelf unknownSelf
  cases h with
  | direct t =>
    cases t with
    | var a => cases a; exact ⟨0,d 0⟩
  | change t c =>
    cases t with
    | var a =>
      cases a
      obtain ⟨_,l,r⟩ := universe_iff.mp ((fundamentalConv c).agree natFits)
      change Decodes _ (.Id .Nat (.Var 1) (.Var 1)) _ at l
      cases unique (d 0) l
      exact ⟨_,r⟩

private def Sees (ρ : Env) (p : Probe) (T : Expr) :=
  ∃ n R, Decodes n (inst ρ T) R ∧ Observed p R

def FocusTest (dom : Probe) (T : Expr) :=
  ∃ n R, Decodes n (inst natLoop T) R ∧ Observed dom R

def LoopTest := FocusTest .root

/-- Observe the domain of a decoded Pi or Sigma, even through conversion. -/
def DomainTest := FocusTest (.domain .root)

private theorem slotCodesAt {A x y H m v}
    {G ρ k z} (fit : Fits k G ρ ρ)
    (fix : inst ρ z = .Var 0)
    (code : ∃ n, Decodes n (inst ρ (.Id A x y)) numPath)
    (j : JScope G A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v))
    : ∃ f R S, Decodes (rank v) (inst ρ (.App (.App m y) z)) R ∧
      Decodes (rank v) (inst merge f) R ∧
      (∃ U, Decodes (rank v) (inst (args .Zero (.Var 1)) f) U) ∧
      Decodes (rank v) (inst (args (.Var 1) (.Refl .Nat (.Var 1))) f) S ∧
      Decodes (rank v) (inst ρ (.App (.App m x) (.Refl A x))) S := by
  obtain ⟨n,d⟩ := code
  change Decodes n (.Id (inst ρ A) (inst ρ x) (inst ρ y)) numPath at d
  generalize eq : numPath = E at d
  cases d with
  | step s => cases s
  | dark h => cases h
  | id a xx yy =>
    rename_i D
    have dom : numTree = D := funext fun t => congrFun eq (some .Nat :: t)
    subst D
    obtain ⟨xl,yl⟩ := identEndpoints eq.symm unknownSelf unknownSelf
    have st := stable a
    have useM {l r p q} (w : At n (.Id (inst ρ A) (inst ρ x) l)
        (.Id (inst ρ A) (inst ρ x) r) p q) :=
      motive (y := l) (z := r) j (fundamental mt) fit w
    obtain ⟨L,dl,dr⟩ := universe_iff.mp (useM (l := inst ρ y) (r := .Var 1)
      (p := .Var 0) (q := .Var 0)
      ⟨_,.id a xx yy,by rw [st.identEq xx yl]; exact .id a xx unknownSelf,slotZero⟩)
    have specialize (z p : Expr) {k S} (d : Decodes k (.App (.App (inst ρ m) z) p) S) :
        Decodes k (inst (args z p) (fresh (fresh (inst ρ m)))) S := by
      rwa [applyArgs]
    have diff : ¬ numbers (inst ρ x) .Zero := by
      intro e
      obtain ⟨_,l,z⟩ := st.trans (st.symm xl) e
      cases Number.unique l (.dark .var)
      cases Number.unique z .zero
    have zz : numbers .Zero .Zero := ⟨_,.zero,.zero⟩
    obtain ⟨_,dz,_⟩ := universe_iff.mp (useM (l := .Zero) (r := .Zero)
      (p := .Var 1) (q := .Var 1)
      ⟨_,.id a xx zz,.id a xx zz,.inr ⟨Head.var.neutral,Head.var.neutral,fun _ => Iff.rfl,
        by
          intro i w
          have hi := Expr.Var.inj (whnf_unique (.done Head.var.stop) w)
          rw [if_neg (show i ≠ 1 by omega)]
          exact diff⟩⟩)
    obtain ⟨_,db,de⟩ := universe_iff.mp (useM (l := inst ρ x) (r := .Var 1)
      (p := inst ρ (.Refl A x)) (q := .Refl .Nat (.Var 1))
      ⟨_,.id a xx xx,by rw [st.identEq xx xl]; exact .id a xx unknownSelf,
        .inl ⟨xx,⟨_,_,.done (by intro _ l; cases l)⟩,⟨_,_,.done (by intro _ l; cases l)⟩⟩⟩)
    have left : Decodes (rank v) (inst ρ (.App (.App m y) z)) L := by
      change Decodes _ (.App (.App (inst ρ m) (inst ρ y)) (inst ρ z)) _
      rw [fix]
      exact dl
    exact ⟨_,_,_,left,specialize _ _ dr,⟨_,specialize _ _ dz⟩,specialize _ _ de,db⟩

private theorem slotTestAt {dom A x y H m v}
    {G ρ k z} (fit : Fits k G ρ ρ)
    (fix : inst ρ z = .Var 0)
    (code : ∃ n, Decodes n (inst ρ (.Id A x y)) numPath)
    (j : JScope G A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v))
    (c : ∃ n R, Decodes n (inst ρ (.App (.App m y) z)) R ∧ Observed dom R) :
    ∃ n R, Decodes n (inst ρ (.App (.App m x) (.Refl A x))) R ∧ Observed dom R := by
  obtain ⟨_,_,dc,mark⟩ := c
  obtain ⟨_,_,_,dl,merged,⟨_,dz⟩,de,db⟩ := slotCodesAt fit fix code j mt
  cases unique dc dl
  obtain ⟨_,get⟩ := focusTerm mergeVar merged mark
  obtain ⟨_,md,me⟩ := get merge _ _ merged
  obtain ⟨_,_,_,_,_,_,i,h,k,s,r,o⟩ := origins (me.mp mark) md
  rcases o with rfl|rfl
  · obtain ⟨_,z,_⟩ := get _ _ _ dz
    cases (checkOrigin h k s r (j := 1) rfl z (by decide)).1
  · obtain ⟨_,z,eqz⟩ := get _ _ _ de
    exact ⟨_,_,db,eqz.mpr (checkOrigin h k s r (j := 0) rfl z (by decide)).2⟩

theorem slotFocus {dom T m b} (h : HasType bare loops.raw (.J m b (.Var 0)) T)
    (d : FocusTest dom T) : ∃ S, HasType bare loops.raw b S ∧ FocusTest dom S := by
  cases h with
  | direct t =>
    cases t with
    | j p j mt bt => exact ⟨_,bt,slotTestAt (dom := dom) (z := .Var 0) natFits rfl (slotCode p) j mt d⟩
  | change t c =>
    obtain ⟨_,_,dc,mark⟩ := d
    obtain ⟨_,dl,dr⟩ := universe_iff.mp ((fundamentalConv c).agree natFits)
    cases unique dc dr
    cases t with
    | j p j mt bt => exact ⟨_,bt,slotTestAt (dom := dom) (z := .Var 0) natFits rfl (slotCode p) j mt ⟨_,_,dl,mark⟩⟩

theorem slotBranch {T m b} (h : HasType bare loops.raw (.J m b (.Var 0)) T)
    (d : LoopTest T) : ∃ S, HasType bare loops.raw b S ∧ LoopTest S :=
  slotFocus h d

theorem slotDomain {T m b} (h : HasType bare loops.raw (.J m b (.Var 0)) T)
    (d : DomainTest T) : ∃ S, HasType bare loops.raw b S ∧ DomainTest S :=
  slotFocus h d

/-- In an identity between paths, remember which endpoint computes
to reflexivity. The other endpoint may change during a release. -/
private def EndMark (right : Bool) (R : Tree) :=
  ∃ D x y, R = ident D x y ∧ (¬ D [none] test test) ∧ D [] x x ∧ D [] y y ∧
    path (if right then y else x)

def EndpointTest (right : Bool) (T : Expr) :=
  ∃ n R, Decodes n (inst natLoop T) R ∧ EndMark right R

private theorem endHeads {n T R right} (d : Decodes n T R) (m : EndMark right R) :
    ∃ A x y B a b, Whnf bare T (.Id A x y) ∧ Whnf bare A (.Id B a b) ∧
      path (if right then y else x) := by
  obtain ⟨D,l,r,rfl,miss,ll,rr,p⟩ := m
  obtain ⟨A,x,y,E,w,e,u⟩ := idHead d (by rintro ⟨_,h,_⟩; contradiction)
  have eq : D = E := funext fun t => congrFun e (some .Nat :: t)
  subst E
  obtain ⟨_,_,_,_,v,ed,_⟩ := idHead u miss
  obtain ⟨a,b⟩ := identEndpoints e.symm ll rr
  have rel : D [] (if right then y else x) (if right then r else l) := by
    cases right <;> assumption
  rw [ed] at rel
  refine ⟨_,_,_,_,_,_,w,v,?_⟩
  rcases rel with ⟨_,h,_⟩|h
  · exact h
  · exact (h.2.1.noPath p).elim

private theorem transferEnd {n f R S right ρ} (d : Decodes n (inst merge f) R)
    (m : EndMark right R) (e : Decodes n (inst ρ f) S) : EndMark right S := by
  obtain ⟨_,x₀,y₀,_,_,_,w,v,_,_,p⟩ := endHeads d m
  obtain ⟨_,x,y,h,a,l,r⟩ := reflectId mergeEnv w rfl
  obtain ⟨_,_,_,k,_⟩ := reflectId mergeEnv v a
  have eq : inst merge (if right then y else x) = (if right then y₀ else x₀) := by
    cases right <;> assumption
  obtain ⟨z,u,g⟩ := reflectTrace mergeEnv p _ eq
  have q : path (inst ρ (if right then y else x)) := by
    cases z <;> try contradiction
    · rw [Raw.inst_var] at g
      rename_i i
      obtain ⟨_,s⟩ := mergeVar i
      rw [s] at g
      contradiction
    · exact ⟨_,_,map_trace u ρ (by intro _ s; cases s)⟩
  simp only [apply_ite (inst _)] at q
  have out := trace_code (map_trace h ρ (by intro _ s; cases s)) e
  change Decodes _ (.Id _ _ _) _ at out
  cases out with
  | dark l => cases l
  | step l => cases l
  | id dt xx yy =>
    have inner := trace_code (map_trace k ρ (by intro _ s; cases s)) dt
    change Decodes _ (.Id _ _ _) _ at inner
    cases inner with
    | dark l => cases l
    | step l => cases l
    | id => exact ⟨_,_,_,rfl,by rintro ⟨_,h,_⟩; contradiction,xx,yy,q⟩

private theorem directEnd {p T right} (h : HasType bare loops.raw p T) (t : EndpointTest right T) :
    ∃ S, Direct bare loops.raw p S ∧ EndpointTest right S := by
  obtain ⟨_,u,rfl|⟨_,c⟩⟩ := h.invert
  · exact ⟨_,u,t⟩
  obtain ⟨_,_,d,m⟩ := t
  obtain ⟨_,a,b⟩ := universe_iff.mp ((fundamentalConv c).agree natFits)
  cases unique d b
  exact ⟨_,u,_,_,a,m⟩

theorem slotEndpoint {m b T right} (h : HasType bare loops.raw (.J m b (.Var 0)) T)
    (t : EndpointTest right T) : ∃ S, HasType bare loops.raw b S ∧ EndpointTest right S := by
  obtain ⟨_,u,_,_,dc,mark⟩ := directEnd h t
  cases u with
  | j pt j mt bt =>
    obtain ⟨_,_,_,dl,merged,_,de,db⟩ := slotCodesAt (z := .Var 0) natFits rfl (slotCode pt) j mt
    cases unique dc dl
    exact ⟨_,bt,_,_,db,transferEnd merged mark de⟩

theorem pathEndpoint {m b p T right} (h : HasType bare loops.raw (.J m b p) T)
    (t : EndpointTest right T) (w : path p) :
    ∃ S, HasType bare loops.raw b S ∧ EndpointTest right S := by
  obtain ⟨_,u,_,_,dc,mark⟩ := directEnd h t
  cases u with
  | j pt j mt bt =>
    obtain ⟨_,a⟩ := fundamental pt 1
    obtain ⟨_,_,r⟩ := w
    have l : path (inst natLoop p) := ⟨_,_,map_trace r natLoop (by intro _ s; cases s)⟩
    obtain ⟨_,db,de⟩ := universe_iff.mp (motiveJ j (fundamental mt) natFits (a natFits) l)
    cases unique dc de
    exact ⟨_,bt,_,_,db,mark⟩

theorem identityEndpoint {A x y p} {right : Bool} (h : HasType bare loops.raw p (.Id A x y))
    (inner : ∃ B a b, Whnf bare A (.Id B a b))
    (w : path (if right then y else x)) : EndpointTest right (.Id A x y) := by
  obtain ⟨_,a⟩ := fundamental h 1
  obtain ⟨_,d,_⟩ := a natFits
  refine ⟨_,_,d,?_⟩
  obtain ⟨_,_,_,k⟩ := inner
  change Decodes _ (.Id (inst natLoop A) (inst natLoop x) (inst natLoop y)) _ at d
  cases d with
  | dark l => cases l
  | step l => cases l
  | id dt xx yy =>
    have u := trace_code (map_trace k natLoop (by intro _ s; cases s)) dt
    change Decodes _ (.Id _ _ _) _ at u
    cases u with
    | dark l => cases l
    | step l => cases l
    | id =>
      obtain ⟨_,_,v⟩ := w
      have q := map_trace v natLoop (by intro _ s; cases s)
      simp only [apply_ite (inst _)] at q
      exact ⟨_,_,_,rfl,by rintro ⟨_,h,_⟩; contradiction,xx,yy,_,_,q⟩

private theorem natEnv (i) : natLoop i = .Nat ∨ ∃ j, natLoop i = .Var j := by
    match i with
    | 2 => exact .inl rfl
    | 0 | 1 => exact .inr ⟨_,rfl⟩
    | i+3 => exact .inr ⟨i,show openLoop i = .Var i from by match i with | 0 | 1 | 2 | _+3 => rfl⟩

theorem EndpointTest.head {right T} (t : EndpointTest right T) :
    ∃ A x y B a b, Whnf bare T (.Id A x y) ∧ Whnf bare A (.Id B a b) ∧
      path (if right then y else x) := by
  obtain ⟨_,_,d,m⟩ := t
  obtain ⟨_,x₀,y₀,_,_,_,w,v,_,_,p⟩ := endHeads d m
  obtain ⟨_,x,y,h,a,l,r⟩ := reflectId natEnv w rfl
  obtain ⟨_,_,_,k,_⟩ := reflectId natEnv v a
  have eq : inst natLoop (if right then y else x) = (if right then y₀ else x₀) := by
    cases right <;> assumption
  obtain ⟨z,u,g⟩ := reflectTrace natEnv p _ eq
  refine ⟨_,_,_,_,_,_,h,k,?_⟩
  cases z <;> try contradiction
  · rw [Raw.inst_var] at g
    rename_i i
    rcases natEnv i with s|⟨_,s⟩ <;> rw [s] at g <;> contradiction
  · exact ⟨_,_,u⟩

/-- Consecutive root releases followed by ordinary computation. -/
inductive SlotChain : Expr → Prop where
  | finish : path b → SlotChain b
  | slot : SlotChain b → SlotChain (.J m b (.Var 0))

private theorem testedChainAt {G ρ k f} (fit : Fits k G ρ ρ)
    (fix : inst ρ (.Var 0) = .Var 0)
    (code : ∀ T, HasType bare G (.Var 0) T → ∃ n, Decodes n (inst ρ T) numPath) (chain : SlotChain f) :
    ∀ {T}, HasType bare G f T → (∃ n R, Decodes n (inst ρ T) R ∧ Marked R) → False := by
  induction chain with
  | slot _ ih =>
    intro T h d
    obtain ⟨_,u,c⟩ := h.invert
    cases u with
    | j pt j mt bt =>
      apply ih bt
      apply slotTestAt (dom := .root) fit fix (code _ pt) j mt
      rcases c with rfl | ⟨_,conv⟩
      · exact d
      obtain ⟨_,_,dc,mark⟩ := d
      obtain ⟨_,l,r⟩ := universe_iff.mp ((fundamentalConv conv).agree fit)
      cases unique dc r
      exact ⟨_,_,l,mark⟩
  | finish p =>
    intro T h d
    obtain ⟨_,_,dc,mark⟩ := d
    obtain ⟨_,w⟩ := fundamental h k
    obtain ⟨_,e,_,z⟩ := w fit
    cases unique dc e
    obtain ⟨_,_,_,_,_,rfl,t,q,_⟩ := mark
    obtain ⟨_,_,v⟩ := p
    rcases z with ⟨l,_⟩|l
    · rcases l with ⟨_,a,_⟩|l
      · exact Neutral.noPath ⟨_,t,.var⟩ a
      · exact l.2.1.noPath q
    · exact l.1.noPath ⟨_,_,map_trace v ρ (by intro _ s; cases s)⟩

theorem testedChain {f} (chain : SlotChain f) :
    ∀ {T}, HasType bare loops.raw f T → LoopTest T → False :=
  fun h t => testedChainAt natFits rfl (fun _ => slotCode) chain h t

theorem loopTest_goal : LoopTest kGoal := by
  have code : Decodes 0 (inst natLoop kGoal)
      (ident numPath (.Var 0) (.Refl .Nat (.Var 1))) :=
    .id (.id .nat unknownSelf unknownSelf) slotZero
      (.inl ⟨unknownSelf,⟨_,_,.done (by intro _ s; cases s)⟩,⟨_,_,.done (by intro _ s; cases s)⟩⟩)
  exact ⟨_,_,code,_,_,_,_,_,rfl,.done Head.var.stop,
    ⟨_,_,.done (by intro _ s; cases s)⟩,unknownSelf⟩

/-- No number of consecutive root releases suffices, even allowing
conversion at every J and arbitrary final weak head computation. -/
theorem loop_no_slot_chain {f} (h : HasType bare loops.raw f kGoal) : ¬ SlotChain f := by
  exact fun c => testedChain c h loopTest_goal

theorem loop_no_slot_branch {m b} (h : HasType bare loops.raw (.J m b (.Var 0)) kGoal) :
    ¬ path b := fun p => loop_no_slot_chain h (.slot (.finish p))

theorem directFocusTest {probe S T} (c : TypeMatch bare loops.raw S T)
    (d : FocusTest probe T) : FocusTest probe S := by
  rcases c with rfl|⟨_,c⟩
  · exact d
  obtain ⟨_,_,dc,mark⟩ := d
  obtain ⟨_,dl,dr⟩ := universe_iff.mp ((fundamentalConv c).agree natFits)
  cases unique dc dr
  exact ⟨_,_,dl,mark⟩

theorem directTest {S T} (c : TypeMatch bare loops.raw S T)
    (d : LoopTest T) : LoopTest S :=
  directFocusTest c d

/-- Substitution away from slot zero preserves the two observed heads.
The new decoding supplies related endpoints for the inner identity. -/
private theorem mapMarked {T n R k S} (ρ : Env) (fix : ρ 0 = .Var 0)
    (d : Decodes n T R) (mark : Marked R) (e : Decodes k (inst ρ T) S) :
    Marked S := by
  obtain ⟨_,_,_,_,_,_,w,v,u,_,_,p⟩ := heads mark d
  have t := map_trace u ρ (by rw [Raw.inst_var,fix]; exact Head.var.stop)
  rw [Raw.inst_var,fix] at t
  have out := trace_code (map_trace w ρ (by intro _ s; cases s)) e
  change Decodes _ (.Id (inst ρ _) (inst ρ _) (inst ρ _)) _ at out
  cases out with
  | dark h => cases h
  | step s => cases s
  | id a _ yy =>
    have inner := trace_code (map_trace v ρ (by intro _ s; cases s)) a
    change Decodes _ (.Id _ _ _) _ at inner
    cases inner with
    | dark h => cases h
    | step s => cases s
    | id =>
      have q : path (inst ρ _) := ⟨_,_,map_trace p ρ (by intro _ s; cases s)⟩
      rcases yy with ⟨ab,_⟩|bad
      · exact ⟨_,_,_,_,_,rfl,t,q,ab⟩
      · exact (bad.1.noPath q).elim

private theorem mapObserved {T n R k S p} (ρ : Env) (fix : ρ 0 = .Var 0)
    (d : Decodes n T R) (mark : Observed p R) (e : Decodes k (inst ρ T) S) :
    Observed p S := by
  have init : Decodes n (inst openLoop T) R := by rwa [inst_openLoop]
  obtain ⟨g,get⟩ := focusTerm (ρ := openLoop) (fun i => ⟨i,by
    match i with | 0 | 1 | 2 | _+3 => rfl⟩) init mark
  obtain ⟨_,l,a⟩ := get _ _ _ init
  obtain ⟨_,r,b⟩ := get _ _ _ e
  rw [inst_openLoop] at l
  exact b.mpr (mapMarked ρ fix l (a.mp mark) r)

private theorem freshMarked {probe M z n R k S}
    (d : Decodes n (.App M (.Var (M.looseBvars + 1))) R) (mark : Observed probe R)
    (e : Decodes k (.App M z) S) : Observed probe S := by
  let i := M.looseBvars + 1
  let ρ : Env := fun j => if j = i then z else .Var j
  have fix : ∀ j, j < i → ρ j = .Var j := fun j h => if_neg (Nat.ne_of_lt h)
  have same : inst ρ M = M := fixed fix M 0 ((Expr.looseBvars_sound ..).mp (by unfold i; omega))
  apply mapObserved ρ (fix 0 (by unfold i; omega)) d mark
  change Decodes _ (.App (inst ρ M) (inst ρ (.Var i))) _
  rwa [same,Raw.inst_var,show ρ i = z by simp [ρ]]

/-- The loop substitution leaves every frozen forcing spine intact. -/
private theorem natFrozen {p} (w : Frozen (erase oneLoop) p) :
    Frozen (erase oneLoop) (inst natLoop p) := by
  induction w with
  | @slot i _ _ _ _ e =>
    match i with
    | 0 => exact .slot rfl
    | 1 | 2 | _+3 => contradiction
  | app _ ih => exact .app ih
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | path _ ih => exact .path ih
  | packed _ ih => exact .packed ih
  | inner _ ih => exact .inner ih
  | target _ ih => exact .target ih

/-- Only a semantic successor can prevent descent to the base case. -/
def LoopSuccessor (p : Expr) := ∃ i, Number (inst natLoop p) (.next i)

private theorem natBase {probe m p v T}
    (mt : HasType bare (.Nat :: loops.raw) (fresh m) (.Sort v))
    (c : TypeMatch bare loops.raw (.App m p) T) (d : FocusTest probe T)
    (u : Number (inst natLoop p) .unknown ∨ Number (inst natLoop p) .base) :
    FocusTest probe (.App m .Zero) := by
  obtain ⟨_,_,dc,mark⟩ := directFocusTest c d
  have useM {x y} (r : numbers x y) :=
    (fundamental mt).type (Fits.cons (A := .Nat) (a := x) (b := y) natFits
      ⟨_,.nat,.nat,r⟩)
  rcases u with u|u
  · let M := inst natLoop m
    have eq := useM (x := inst natLoop p) (y := .Var (M.looseBvars + 1))
      ⟨_,u,.dark .var⟩
    have base := useM (x := .Zero) (y := .Zero) ⟨_,.zero,.zero⟩
    rw [Raw.inst_fresh,Raw.inst_fresh] at eq
    rw [Raw.inst_fresh] at base
    obtain ⟨_,dl,dr⟩ := universe_iff.mp eq
    obtain ⟨_,db,_⟩ := universe_iff.mp base
    change Decodes _ (.App M (inst natLoop p)) _ at dc
    cases unique dc dl
    exact ⟨_,_,db,freshMarked dr mark db⟩
  · have eq := useM (x := inst natLoop p) (y := .Zero) ⟨_,u,.zero⟩
    rw [Raw.inst_fresh,Raw.inst_fresh] at eq
    obtain ⟨_,dl,dr⟩ := universe_iff.mp eq
    cases unique dc dl
    exact ⟨_,_,dr,mark⟩

theorem testedNatFocus {probe T m b s p} (h : HasType bare loops.raw (.ElimNat m b s p) T)
    (d : FocusTest probe T) : LoopSuccessor p ∨
    (HasType bare loops.raw b (.App m .Zero) ∧ FocusTest probe (.App m .Zero)) := by
  obtain ⟨_,t,c⟩ := h.invert
  cases t with
  | elimNat mt bt _ pt =>
    obtain ⟨_,q⟩ := fundamental pt 1
    obtain ⟨_,a,_,z⟩ := q natFits
    change Decodes _ .Nat _ at a
    cases a with
    | dark l => cases l
    | step l => cases l
    | nat =>
      obtain ⟨i,l,_⟩ := z
      cases i with
      | base => exact .inr ⟨bt,natBase mt c d (.inr l)⟩
      | unknown => exact .inr ⟨bt,natBase mt c d (.inl l)⟩
      | next => exact .inl ⟨_,l⟩

theorem testedNat {T m b s p} (h : HasType bare loops.raw (.ElimNat m b s p) T)
    (d : LoopTest T) : LoopSuccessor p ∨
    (HasType bare loops.raw b (.App m .Zero) ∧ LoopTest (.App m .Zero)) :=
  testedNatFocus h d

/-- A frozen natural can be replaced by a fresh neutral in the motive.
Specializing the fresh slot to zero keeps the test on the base case. -/
theorem natBranch {T m b s p} (h : HasType bare loops.raw (.ElimNat m b s p) T)
    (d : LoopTest T) (w : Frozen (erase oneLoop) p) :
    HasType bare loops.raw b (.App m .Zero) ∧ LoopTest (.App m .Zero) := by
  rcases testedNat h d with ⟨i,l⟩|out
  · have fr := natFrozen w
    generalize inst natLoop p = x at fr l
    generalize eq : Num.next i = n at l
    cases l with
    | dark => contradiction
    | step e => exact (fr.stuck _ e).elim
    | _ => cases fr
  · exact out

/-- The input identity admits reflexivity in the same open interpretation
used by LoopTest. This condition allows converted, distinct endpoints. -/
def LoopRelated (A x y : Expr) :=
  ∃ n D, Decodes n (inst natLoop A) D ∧ D [] (inst natLoop x) (inst natLoop y)

private theorem frozenNoVar {p} (fr : Frozen (erase oneLoop) p) : NoVar p := by
  intro i w
  cases whnf_unique (.done fr.stuck) w
  cases fr

/-- The open path computes to a nonvariable head. -/
def LoopNonVar (p : Expr) := NoVar (inst natLoop p)

/-- A reflexive result always permits descent. For neutral results,
the fresh-path argument needs related endpoints and no variable head. -/
theorem testedJ {probe A x y H m p v T}
    (pt : HasType bare loops.raw p (.Id A x y))
    (j : JScope loops.raw A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v))
    (c : TypeMatch bare loops.raw (.App (.App m y) p) T)
    (d : FocusTest probe T) :
    FocusTest probe (.App (.App m x) (.Refl A x)) ∨
    (Neutral (inst natLoop p) ∧ (LoopNonVar p → LoopRelated A x y →
      FocusTest probe (.App (.App m x) (.Refl A x)))) := by
  obtain ⟨_,_,dc,mark⟩ := directFocusTest c d
  obtain ⟨n,t⟩ := fundamental pt 1
  obtain ⟨_,a,_,z⟩ := t natFits
  change Decodes _ (.Id (inst natLoop A) (inst natLoop x) (inst natLoop y)) _ at a
  cases a with
  | dark l => cases l
  | step l => cases l
  | id da xx yy =>
    rcases z with ⟨_,l,_⟩|⟨np,_⟩
    · obtain ⟨_,db,de⟩ := universe_iff.mp (motiveJ (p := p) (y := y) j (fundamental mt)
        natFits (t natFits) l)
      cases unique dc de
      exact .inl ⟨_,_,db,mark⟩
    refine .inr ⟨np,?_⟩
    intro nv rel
    obtain ⟨_,_,e,xy⟩ := rel
    cases unique da e
    let M := Expr.App (inst natLoop m) (inst natLoop x)
    let i := M.looseBvars + 1
    let q := Expr.J .Nat (.Refl .Nat .Zero) (.Var i)
    let r := Expr.J .Nat (.Refl .Nat .Zero) (.Refl .Nat .Zero)
    have qh : Head q := .j .var
    have nq : NoVar q := by
      intro k s
      have bad := whnf_unique (.done qh.stop) s
      contradiction
    have eq := motive (n := n) (y := inst natLoop y) (z := inst natLoop x)
      (p := inst natLoop p) (q := q) j (fundamental mt) natFits
      ⟨_,.id da xx yy,by rw [(stable da).identEq xx ((stable da).symm xy)]; exact .id da xx xx,
        .inr ⟨np,qh.neutral,fun k => iff_of_false (nv k) (nq k),fun _ h => (nv _ h).elim⟩⟩
    have rp : path r := ⟨_,_,.more .j (.done (by intro _ s; cases s))⟩
    have base := motive (n := n) (y := inst natLoop x) (z := inst natLoop x)
      (p := inst natLoop (.Refl A x)) (q := r) j (fundamental mt) natFits
      ⟨_,.id da xx xx,.id da xx xx,.inl ⟨xx,⟨_,_,.done (by intro _ s; cases s)⟩,rp⟩⟩
    obtain ⟨_,dl,dr⟩ := universe_iff.mp eq
    obtain ⟨_,db,de⟩ := universe_iff.mp base
    cases unique dc dl
    let ρ : Env := fun k => if k = i then .Refl .Nat .Zero else .Var k
    have fix : ∀ k, k < i → ρ k = .Var k := fun k h => if_neg (Nat.ne_of_lt h)
    have same : inst ρ M = M := fixed fix M 0 ((Expr.looseBvars_sound ..).mp (by unfold i; omega))
    refine ⟨_,_,db,mapObserved (k := rank v) ρ (fix 0 (by unfold i; omega)) dr mark ?_⟩
    change Decodes _ (.App (inst ρ M) (.J .Nat (.Refl .Nat .Zero) (inst ρ (.Var i)))) _
    rw [same,Raw.inst_var,show ρ i = .Refl .Nat .Zero by simp [ρ]]
    exact de

theorem pathBranch {A x y H m p v T}
    (pt : HasType bare loops.raw p (.Id A x y))
    (j : JScope loops.raw A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v))
    (c : TypeMatch bare loops.raw (.App (.App m y) p) T)
    (d : LoopTest T) (w : Frozen (erase oneLoop) p) (rel : LoopRelated A x y) :
    LoopTest (.App (.App m x) (.Refl A x)) := by
  rcases testedJ pt j mt c d with t|⟨_,k⟩
  · exact t
  · exact k (frozenNoVar (natFrozen w)) rel

private theorem rawTrace {t z n R} (w : Whnf bare t z) (d : Raw.Decodes n t R) :
    Raw.Decodes n z R := by
  induction w with
  | done => exact d
  | more s _ ih => exact ih ((Raw.Code.after s).mp d)

/-- The test alone recovers both identity heads before closing the term.
Thus a branch selected by typing can start a new erased computation. -/
theorem testedDoublePath {T f} (h : HasType bare loops.raw f T) (d : LoopTest T) :
    ∃ C a, Whnf bare (inst (erase oneLoop) f) (.Refl C a) ∧ Raw.path a := by
  obtain ⟨_,_,dt,mark⟩ := d
  obtain ⟨_,_,_,_,_,_,w,v,_⟩ := heads mark dt
  obtain ⟨_,_,_,u,e,_⟩ := reflectId natEnv w rfl
  obtain ⟨_,_,_,l,_⟩ := reflectId natEnv v e
  obtain ⟨k,fit⟩ := assignedOne.fits
  obtain ⟨_,t⟩ := Raw.fundamental h k
  obtain ⟨_,a,_,z⟩ := t fit
  have out := rawTrace (map_trace u (erase oneLoop) (by intro _ s; cases s)) a
  change Raw.Decodes _ (.Id (inst (erase oneLoop) _) _ _) _ at out
  cases out with
  | step s => cases s
  | id b =>
    have inner := rawTrace (map_trace l (erase oneLoop) (by intro _ s; cases s)) b
    change Raw.Decodes _ (.Id _ _ _) _ at inner
    cases inner with
    | step s => cases s
    | id =>
      obtain ⟨_,⟨_,_,r,_,_,based⟩,_⟩ := z
      exact ⟨_,_,r,based.path⟩

/-- Squash elimination and unpacking cannot occur anywhere on a tested
frozen spine, since neither is a neutral head in the open model. -/
theorem testedReductHead {T f g} (h : HasType bare loops.raw f T) (d : LoopTest T)
    (v : Whnf bare f g) (w : Frozen (erase oneLoop) g) : Head g := by
  obtain ⟨_,_,dc,mark⟩ := d
  obtain ⟨_,t⟩ := fundamental h 1
  obtain ⟨_,e,_,z⟩ := t natFits
  cases unique dc e
  obtain ⟨_,_,_,_,_,rfl,u,q,_⟩ := mark
  have nf : Neutral (inst natLoop f) := by
    rcases z with ⟨l,_⟩|l
    · rcases l with ⟨_,a,_⟩|l
      · exact (Neutral.noPath ⟨_,u,.var⟩ a).elim
      · exact (l.2.1.noPath q).elim
    · exact l.1
  have move {p q} (t : Whnf bare p q) :
      Neutral (inst natLoop p) → Neutral (inst natLoop q) := by
    induction t with
    | done => exact id
    | more s _ ih => exact fun n => ih ((Neutral.after (inst_step (fun _ => rfl) natLoop s)).mp n)
  obtain ⟨_,r,k⟩ := move v nf
  rw [← whnf_unique (.done (natFrozen w).stuck) r] at k
  suffices ∀ g, Frozen (erase oneLoop) g → Head (inst natLoop g) → Head g from this g w k
  intro g fr
  induction fr with
  | slot => exact fun _ => .j .var
  | app _ ih => intro a; cases a; exact .app (ih ‹_›)
  | fst _ ih => intro a; cases a; exact .fst (ih ‹_›)
  | snd _ ih => intro a; cases a; exact .snd (ih ‹_›)
  | path _ ih => intro a; cases a; exact .j (ih ‹_›)
  | target _ ih => intro a; cases a; exact .nat (ih ‹_›)
  | packed | inner => intro a; cases a

theorem testedHead {T f} (h : HasType bare loops.raw f T) (d : LoopTest T)
    (w : Frozen (erase oneLoop) f) : Head f := by
  exact testedReductHead h d (.done w.stuck) w

private theorem matchAt {G ρ l S T n R} (fit : Fits l G ρ ρ) (c : TypeMatch bare G S T)
    (d : Decodes n (inst ρ S) R) : ∃ k, Decodes k (inst ρ T) R := by
  rcases c with rfl|⟨_,c⟩
  · exact ⟨_,d⟩
  obtain ⟨_,a,b⟩ := universe_iff.mp ((fundamentalConv c).agree fit)
  cases unique d a
  exact ⟨_,b⟩

private theorem matchCode {S T n R} (c : TypeMatch bare loops.raw S T)
    (d : Decodes n (inst natLoop S) R) : ∃ k, Decodes k (inst natLoop T) R :=
  matchAt natFits c d

theorem fstFocus {probe p A B} (h : HasType bare loops.raw p (.Sigma A B))
    (t : FocusTest probe A) : FocusTest (.domain probe) (.Sigma A B) := by
  obtain ⟨_,w⟩ := fundamental h 1
  obtain ⟨_,d,_,_⟩ := w natFits
  change Decodes _ (.Sigma (inst natLoop A) (inst natLoop B 1)) _ at d
  obtain ⟨_,_,a,m⟩ := t
  refine ⟨_,_,d,?_⟩
  cases d with
  | dark l => cases l
  | step l => cases l
  | sigma e => cases unique e a; exact ⟨sample a,m⟩

theorem FocusTest.sigmaDomain {probe S A B} (t : FocusTest (.domain probe) S)
    (c : TypeMatch bare loops.raw S (.Sigma A B)) : FocusTest probe A := by
  obtain ⟨_,_,d,m⟩ := t
  obtain ⟨_,e⟩ := matchCode c d
  change Decodes _ (.Sigma (inst natLoop A) (inst natLoop B 1)) _ at e
  cases e with
  | dark l => cases l
  | step l => cases l
  | sigma a => exact ⟨_,_,a,m.2⟩

theorem sigmaDomain {p A B} (h : HasType bare loops.raw p (.Sigma A B))
    (t : LoopTest A) : DomainTest (.Sigma A B) :=
  fstFocus h t

theorem DomainTest.sigma {S A B} (t : DomainTest S)
    (c : TypeMatch bare loops.raw S (.Sigma A B)) : LoopTest A :=
  FocusTest.sigmaDomain t c

theorem directFocus {probe p T} (h : HasType bare loops.raw p T) (t : FocusTest probe T) :
    ∃ S, Direct bare loops.raw p S ∧ FocusTest probe S := by
  obtain ⟨_,u,rfl|⟨_,c⟩⟩ := h.invert
  · exact ⟨_,u,t⟩
  obtain ⟨_,_,d,m⟩ := t
  obtain ⟨_,a,b⟩ := universe_iff.mp ((fundamentalConv c).agree natFits)
  cases unique d b
  exact ⟨_,u,_,_,a,m⟩

theorem directDomain {p T} (h : HasType bare loops.raw p T) (t : DomainTest T) :
    ∃ S, Direct bare loops.raw p S ∧ DomainTest S :=
  directFocus h t

/-- Ordinary path computation preserves the entire decoding of the
motive. The path may take any number of steps to expose reflexivity. -/
theorem pathFocus {probe m b p T} (h : HasType bare loops.raw (.J m b p) T)
    (t : FocusTest probe T) (w : path p) :
    ∃ S, HasType bare loops.raw b S ∧ FocusTest probe S := by
  obtain ⟨_,u,_,_,dc,mark⟩ := directFocus h t
  cases u with
  | j pt j mt bt =>
    obtain ⟨_,a⟩ := fundamental pt 1
    obtain ⟨_,_,r⟩ := w
    have l : path (inst natLoop p) := ⟨_,_,map_trace r natLoop (by intro _ s; cases s)⟩
    obtain ⟨_,db,de⟩ := universe_iff.mp (motiveJ j (fundamental mt) natFits (a natFits) l)
    cases unique dc de
    exact ⟨_,bt,_,_,db,mark⟩

theorem pathDomain {m b p T} (h : HasType bare loops.raw (.J m b p) T)
    (t : DomainTest T) (w : path p) :
    ∃ S, HasType bare loops.raw b S ∧ DomainTest S :=
  pathFocus h t w

/-- Both projections survive conversion of the pair annotation. For the
second projection we must also change the index of the dependent fiber. -/
private theorem pairAt {G ρ l probe P a b A B}
    (fit : Fits l G ρ ρ) (h : HasType bare G (.Pair P a b) (.Sigma A B)) :
    (Sees ρ probe A → ∃ U, HasType bare G a U ∧ Sees ρ probe U) ∧
    (Sees ρ probe (B.subst [.Fst (.Pair P a b)]) →
      ∃ U, HasType bare G b U ∧ Sees ρ probe U) := by
  obtain ⟨_,t,c⟩ := h.invert
  cases t with
  | @pair _ _ level C E _ _ _ conv ha hb =>
    obtain ⟨_,dp,ds⟩ := universe_iff.mp ((fundamentalConv conv).agree fit)
    obtain ⟨k,dt⟩ := matchAt fit c dp
    change Decodes _ (.Sigma (inst ρ C) (inst ρ E 1)) _ at ds
    change Decodes k (.Sigma (inst ρ A) (inst ρ B 1)) _ at dt
    cases ds with
    | dark l => cases l
    | step l => cases l
    | sigma d i e =>
      generalize eq : pairTree _ _ = R at dt
      cases dt with
      | dark l => cases l
      | step l => cases l
      | sigma d' i' _ =>
        cases domain eq
        constructor
        · rintro ⟨_,_,w,m⟩
          cases unique d' w
          exact ⟨_,ha,_,_,d,m⟩
        · rintro ⟨_,_,w,m⟩
          obtain ⟨_,u⟩ := fundamental ha l
          obtain ⟨_,v,_,r⟩ := u fit
          cases unique d v
          let x := Expr.Fst (inst ρ (.Pair P a b))
          have xa := ((stable d).step (x := x) .fst).mpr r
          have xx := (stable d).leftSelf xa
          rw [Raw.inst_subst, ← Raw.inst_body] at w
          cases unique (i' x xx) w
          refine ⟨_,hb,rank level,_,?_,m⟩
          rw [Raw.inst_subst, ← Raw.inst_body, ← fiber eq xx, e _ _ xa]
          exact i _ r

theorem pairFocus {probe P a b A B}
    (h : HasType bare loops.raw (.Pair P a b) (.Sigma A B)) :
    (FocusTest probe A → ∃ U, HasType bare loops.raw a U ∧ FocusTest probe U) ∧
    (FocusTest probe (B.subst [.Fst (.Pair P a b)]) →
      ∃ U, HasType bare loops.raw b U ∧ FocusTest probe U) :=
  pairAt natFits h

theorem pairTests {P a b A B}
    (h : HasType bare loops.raw (.Pair P a b) (.Sigma A B)) :
    (LoopTest A → ∃ U, HasType bare loops.raw a U ∧ LoopTest U) ∧
    (LoopTest (B.subst [.Fst (.Pair P a b)]) →
      ∃ U, HasType bare loops.raw b U ∧ LoopTest U) :=
  pairFocus h

/-- A tested elimination cannot return a squash or an empty type,
even when its principal argument takes ordinary steps. -/
theorem noTestSquash {A} (d : LoopTest (.Squash A)) : False := by
  obtain ⟨_,_,dc,m⟩ := d
  obtain ⟨_,_,_,_,_,_,w,_⟩ := heads m dc
  cases w with | more s => cases s

theorem noTestEmpty {u} (d : LoopTest (.Empty u)) : False := by
  obtain ⟨_,_,dc,m⟩ := d
  obtain ⟨_,_,_,_,_,_,w,_⟩ := heads m dc
  cases w with | more s => cases s

/-- In a residual J the path is neutral. A nonvariable head forces
unrelated endpoints. -/
def LoopStuck (A x y p : Expr) :=
  Neutral (inst natLoop p) ∧ (LoopNonVar p → ¬ LoopRelated A x y)

theorem jCases {A x y H m p v T}
    (pt : HasType bare loops.raw p (.Id A x y))
    (j : JScope loops.raw A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v))
    (c : TypeMatch bare loops.raw (.App (.App m y) p) T)
    (d : LoopTest T) (no : ¬ LoopTest (.App (.App m x) (.Refl A x))) :
    LoopStuck A x y p := by
  rcases testedJ pt j mt c d with t|⟨n,k⟩
  · exact (no t).elim
  · exact ⟨n,fun nv r => no (k nv r)⟩

/-- A nonvariable neutral index can be replaced by any realizer of its
domain. Compare with a fresh stuck J, then release just that variable.
The motive need only respect the domain relation on realizers. -/
private theorem replaceIndex {probe A M p q n D k R}
    (a : Decodes n A D) (np : Neutral p) (nv : NoVar p) (qq : D [] q q)
    (family : ∀ x y, D [] x y → ∃ i S, Decodes i (.App M x) S ∧ Decodes i (.App M y) S)
    (d : Decodes k (.App M p) R) (mark : Observed probe R) :
    ∃ i S, Decodes i (.App M q) S ∧ Observed probe S := by
  let j := max M.looseBvars q.looseBvars + 1
  let z := Expr.J .Nat q (.Var j)
  have hz : Head z := .j .var
  have nz : NoVar z := by
    intro i t
    have h := whnf_unique (.done hz.stop) t
    contradiction
  obtain ⟨_,_,dl,dr⟩ := family p z (neutral a np hz.neutral nv nz)
  cases unique d dl
  let r := Expr.J .Nat q (.Refl .Nat .Zero)
  obtain ⟨i,_,de,dq⟩ := family r q (((stable a).step (x := r) .j).mpr qq)
  let ρ : Env := fun l => if l = j then .Refl .Nat .Zero else .Var l
  have fix : ∀ l, l < j → ρ l = .Var l := fun l h => if_neg (Nat.ne_of_lt h)
  have fm : inst ρ M = M := fixed fix M 0 ((Expr.looseBvars_sound ..).mp (by unfold j; omega))
  have fq : inst ρ q = q := fixed fix q 0 ((Expr.looseBvars_sound ..).mp (by unfold j; omega))
  refine ⟨_,_,dq,mapObserved (k := i) ρ (fix 0 (by unfold j; omega)) dr mark ?_⟩
  change Decodes _ (.App (inst ρ M) (.J .Nat (inst ρ q) (inst ρ (.Var j)))) _
  rw [fm,fq,Raw.inst_var,show ρ j = .Refl .Nat .Zero by simp [ρ]]
  exact de

def LoopNeutral (p : Expr) := Neutral (inst natLoop p)

theorem frozenNeutral {p} (fr : Frozen (erase oneLoop) p) (h : Head p) :
    LoopNeutral p ∧ LoopNonVar p := by
  refine ⟨?_,frozenNoVar (natFrozen fr)⟩
  induction fr with
  | slot =>
    rename_i i _ _ _ _ e
    match i with
    | 0 => exact (Head.j Head.var).neutral
    | 1 | 2 | _+3 => contradiction
  | app _ ih => cases h with | app h => exact (ih h).frame (F := fun t => .App t _) .appFn .app
  | fst _ ih => cases h with | fst h => exact (ih h).frame (F := Expr.Fst) .fstArg .fst
  | snd _ ih => cases h with | snd h => exact (ih h).frame (F := Expr.Snd) .sndArg .snd
  | path _ ih => cases h with | j h => exact (ih h).frame (F := fun t => .J _ _ t) .path .j
  | target _ ih =>
    cases h with | nat h => exact (ih h).frame (F := fun t => .ElimNat _ _ _ t) .target .nat
  | packed | inner => cases h

private theorem sampledAt {ρ A B p n D probe} {F : Expr → Tree}
    (a : Decodes n (inst ρ A) D)
    (i : ∀ x, D [] x x → Decodes n ((inst ρ B 1).subst [x]) (F x))
    (e : ∀ x y, D [] x y → F x = F y)
    (np : Neutral (inst ρ p)) (nv : NoVar (inst ρ p))
    (t : Sees ρ probe (B.subst [p])) : Observed probe (F test) := by
  obtain ⟨_,_,w,m⟩ := t
  rw [Raw.inst_subst, ← Raw.inst_body] at w
  have r := neutral a np Head.empty.neutral nv testNV
  cases unique (i _ ((stable a).leftSelf r)) w
  rwa [e _ _ r] at m

private theorem sampledFiber {A B p n D probe} {F : Expr → Tree}
    (a : Decodes n (inst natLoop A) D)
    (i : ∀ x, D [] x x → Decodes n ((inst natLoop B 1).subst [x]) (F x))
    (e : ∀ x y, D [] x y → F x = F y)
    (np : LoopNeutral p) (nv : LoopNonVar p)
    (t : FocusTest probe (B.subst [p])) : Observed probe (F test) :=
  sampledAt a i e np nv t

private theorem useSampleAt {G k ρ A B q n D probe} {F : Expr → Tree}
    (fit : Fits k G ρ ρ) (a : Decodes n (inst ρ A) D)
    (i : ∀ x, D [] x x → Decodes n ((inst ρ B 1).subst [x]) (F x))
    (e : ∀ x y, D [] x y → F x = F y)
    (qt : HasType bare G q A) (m : Observed probe (F test)) :
    Sees ρ probe (B.subst [q]) := by
  obtain ⟨_,t⟩ := fundamental qt k
  obtain ⟨_,u,_,qq⟩ := t fit
  cases unique a u
  let M := Expr.Lam .Nat (inst ρ B 1)
  have fam : ∀ x y, D [] x y → ∃ l S, Decodes l (.App M x) S ∧ Decodes l (.App M y) S := by
    intro x y xy
    refine ⟨n,_,.step .beta (i _ ((stable a).leftSelf xy)),.step .beta ?_⟩
    rw [e x y xy]
    exact i _ ((stable a).leftSelf ((stable a).symm xy))
  obtain ⟨l,_,b,h⟩ := replaceIndex a Head.empty.neutral testNV qq fam
    (.step .beta (i test (sample a))) m
  refine ⟨l,_,?_,h⟩
  rw [Raw.inst_subst, ← Raw.inst_body]
  exact (Code.after .beta).mp b

private theorem useSample {A B q n D probe} {F : Expr → Tree}
    (a : Decodes n (inst natLoop A) D)
    (i : ∀ x, D [] x x → Decodes n ((inst natLoop B 1).subst [x]) (F x))
    (e : ∀ x y, D [] x y → F x = F y)
    (qt : HasType bare loops.raw q A) (m : Observed probe (F test)) :
    FocusTest probe (B.subst [q]) :=
  useSampleAt natFits a i e qt m

theorem appFocus {f A B p probe} (ft : HasType bare loops.raw f (.Pi A B))
    (np : LoopNeutral p) (nv : LoopNonVar p) (t : FocusTest probe (B.subst [p])) :
    FocusTest (.fiber probe) (.Pi A B) := by
  obtain ⟨_,w⟩ := fundamental ft 1
  obtain ⟨_,d,_⟩ := w natFits
  refine ⟨_,_,d,?_⟩
  change Decodes _ (.Pi (inst natLoop A) (inst natLoop B 1)) _ at d
  cases d with
  | dark l => cases l
  | step l => cases l
  | pi a i e => exact (fiberObs a _ _ _).mpr (sampledFiber a i e np nv t)

theorem sndFocus {p A B probe} (pt : HasType bare loops.raw p (.Sigma A B))
    (np : LoopNeutral p) (t : FocusTest probe (B.subst [.Fst p])) :
    FocusTest (.fiber probe) (.Sigma A B) := by
  obtain ⟨_,w⟩ := fundamental pt 1
  obtain ⟨_,d,_⟩ := w natFits
  refine ⟨_,_,d,?_⟩
  change Decodes _ (.Sigma (inst natLoop A) (inst natLoop B 1)) _ at d
  cases d with
  | dark l => cases l
  | step l => cases l
  | sigma a i e =>
    exact (fiberObs a _ _ _).mpr (sampledFiber (p := .Fst p) a i e
      (np.frame (F := Expr.Fst) .fstArg .fst)
      (np.noVarFrame (F := Expr.Fst) .fstArg .fst (by intros; intro eq; cases eq)) t)

theorem FocusTest.piFiber {S A B q probe} (t : FocusTest (.fiber probe) S)
    (c : TypeMatch bare loops.raw S (.Pi A B)) (qt : HasType bare loops.raw q A) :
    FocusTest probe (B.subst [q]) := by
  obtain ⟨_,_,d,m⟩ := t
  obtain ⟨_,w⟩ := matchCode c d
  change Decodes _ (.Pi (inst natLoop A) (inst natLoop B 1)) _ at w
  cases w with
  | dark l => cases l
  | step l => cases l
  | pi a i e => exact useSample a i e qt ((fiberObs a _ _ _).mp m)

theorem FocusTest.sigmaFiber {S A B q probe} (t : FocusTest (.fiber probe) S)
    (c : TypeMatch bare loops.raw S (.Sigma A B)) (qt : HasType bare loops.raw q A) :
    FocusTest probe (B.subst [q]) := by
  obtain ⟨_,_,d,m⟩ := t
  obtain ⟨_,w⟩ := matchCode c d
  change Decodes _ (.Sigma (inst natLoop A) (inst natLoop B 1)) _ at w
  cases w with
  | dark l => cases l
  | step l => cases l
  | sigma a i e => exact useSample a i e qt ((fiberObs a _ _ _).mp m)

private theorem replaceFiber {A B p q n D} {F : Expr → Tree}
    (a : Decodes n (inst natLoop A) D)
    (i : ∀ x, D [] x x → Decodes n ((inst natLoop B 1).subst [x]) (F x))
    (e : ∀ x y, D [] x y → F x = F y)
    (np : LoopNeutral p) (nv : LoopNonVar p) (qt : HasType bare loops.raw q A)
    (test : LoopTest (B.subst [p])) : LoopTest (B.subst [q]) := by
  exact useSample a i e qt (sampledFiber a i e np nv test)

theorem replaceApp {f A B p q} (ft : HasType bare loops.raw f (.Pi A B))
    (np : LoopNeutral p) (nv : LoopNonVar p) (qt : HasType bare loops.raw q A)
    (test : LoopTest (B.subst [p])) : LoopTest (B.subst [q]) := by
  obtain ⟨_,t⟩ := fundamental ft 1
  obtain ⟨_,u,_⟩ := t natFits
  change Decodes _ (.Pi (inst natLoop A) (inst natLoop B 1)) _ at u
  cases u with
  | dark h => cases h
  | step s => cases s
  | pi a i e => exact replaceFiber a i e np nv qt test

theorem replaceSnd {A B p q} (pt : HasType bare loops.raw p (.Sigma A B))
    (np : LoopNeutral p) (qt : HasType bare loops.raw q (.Sigma A B))
    (test : LoopTest (B.subst [.Fst p])) : LoopTest (B.subst [.Fst q]) := by
  obtain ⟨_,t⟩ := fundamental pt 1
  obtain ⟨_,u,_⟩ := t natFits
  change Decodes _ (.Sigma (inst natLoop A) (inst natLoop B 1)) _ at u
  cases u with
  | dark h => cases h
  | step s => cases s
  | sigma a i e =>
    exact replaceFiber (p := .Fst p) (q := .Fst q) a i e (np.frame (F := Expr.Fst) .fstArg .fst)
      (np.noVarFrame (F := Expr.Fst) .fstArg .fst (by intros; intro eq; cases eq))
      (.direct (.fst qt)) test

theorem replacePath {A x y H m p q v}
    (qt : HasType bare loops.raw q (.Id A x y))
    (j : JScope loops.raw A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v))
    (np : LoopNeutral p) (nv : LoopNonVar p)
    (test : LoopTest (.App (.App m y) p)) : LoopTest (.App (.App m y) q) := by
  obtain ⟨n,t⟩ := fundamental qt 1
  obtain ⟨_,a,_,qq⟩ := t natFits
  obtain ⟨_,_,d,h⟩ := test
  apply replaceIndex (M := .App (inst natLoop m) (inst natLoop y)) a np nv qq _ d h
  intro l r z
  exact ⟨_,universe_iff.mp (motive (n := n) (y := inst natLoop y) (z := inst natLoop y)
    (p := l) (q := r) j (fundamental mt) natFits ⟨_,a,a,z⟩)⟩

/-- Compare the direct body type with the demanded fiber. Both the
lambda annotation and the body type may have been converted. -/
private theorem lamFiber {G C b A B ρ a k n R}
    (ft : HasType bare G (.Lam C b) (.Pi A B)) (env : Fits k G ρ ρ)
    (arg : At n (inst ρ A) (inst ρ A) a a)
    (test : ∃ l, Decodes l (inst (push a ρ) B) R) :
    ∃ E, Direct bare (C :: G) b E ∧ (∃ l, Decodes l (inst (push a ρ) E) R) ∧
      (b = .Var 0 → ∃ l, Decodes l (inst ρ A) R) ∧
      (∃ j, Fits j (C :: G) (push a ρ) (push a ρ)) ∧
      ∀ T, HasType bare (C :: G) (.Var 0) T →
        ∃ l D, Decodes l (inst ρ A) D ∧ (∃ j, Decodes j (inst (push a ρ) T) D) := by
  obtain ⟨_,t,c⟩ := ft.invert
  cases t with
  | @lam _ _ _ _ U ct bt =>
    obtain ⟨_,_,l,r⟩ : ∃ n S, Decodes n (.Pi (inst ρ C) (inst ρ U 1)) S ∧
        Decodes n (.Pi (inst ρ A) (inst ρ B 1)) S := by
      rcases c with e|⟨_,conv⟩
      · cases e
        obtain ⟨_,f⟩ := fundamental ft k
        obtain ⟨_,d,_,_⟩ := f env
        exact ⟨_,_,d,d⟩
      · exact ⟨_,universe_iff.mp ((fundamentalConv conv).agree env)⟩
    cases l with
    | dark h => cases h
    | step s => cases s
    | pi d i _ =>
      generalize eq : fnTree _ _ = S at r
      cases r with
      | dark h => cases h
      | step s => cases s
      | pi e j _ =>
        cases domain eq
        obtain ⟨_,a',_,z⟩ := arg
        cases unique e a'
        have left := i _ z
        have right := j _ z
        rw [Raw.inst_body, fiber eq z] at left
        rw [Raw.inst_body] at right
        obtain ⟨_,w⟩ := test
        have same := unique right w
        rw [same] at left
        obtain ⟨E,u,c'⟩ := bt.invert
        have fit := Fits.cons (env.lift (Nat.le_max_left k _))
          (At.lift (A := inst ρ C) (B := inst ρ C) ⟨_,d,d,z⟩ (Nat.le_max_right k _))
        have out : ∃ l, Decodes l (inst (push a ρ) E) R := by
          rcases c' with rfl|⟨_,conv⟩
          · exact ⟨_,left⟩
          · obtain ⟨_,l',r'⟩ := universe_iff.mp ((fundamentalConv conv).agree fit)
            cases unique left r'
            exact ⟨_,l'⟩
        refine ⟨_,u,out,?_,⟨_,fit⟩,?_⟩
        case refine_2 =>
          intro T vt
          refine ⟨_,_,e,?_⟩
          obtain ⟨_,v,c⟩ := vt.invert
          cases v with
          | var h =>
            cases h
            rcases c with rfl|⟨_,conv⟩
            · rw [Raw.inst_shift]
              exact ⟨_,d⟩
            obtain ⟨_,l,r⟩ := universe_iff.mp ((fundamentalConv conv).agree fit)
            rw [Raw.inst_shift] at l
            cases unique d l
            exact ⟨_,r⟩
        rintro rfl
        cases u with
        | var h =>
          cases h
          obtain ⟨_,w⟩ := out
          rw [Raw.inst_shift] at w
          cases unique d w
          exact ⟨_,e⟩

private theorem lamChain {G C b A B ρ k n R}
    (ft : HasType bare G (.Lam C b) (.Pi A B)) (env : Fits k G ρ ρ)
    (arg : At n (inst ρ A) (inst ρ A) (.Var 0) (.Var 0))
    (da : Decodes n (inst ρ A) numPath)
    (test : ∃ l, Decodes l (inst (push (.Var 0) ρ) B) R)
    (mark : Marked R) (chain : SlotChain b) : False := by
  obtain ⟨_,u,⟨_,l⟩,_,⟨_,fit⟩,get⟩ := lamFiber ft env arg test
  refine testedChainAt fit rfl ?_ chain (.direct u) ⟨_,_,l,mark⟩
  intro T t
  obtain ⟨_,_,e,z⟩ := get T t
  cases unique da e
  exact z

/-- Even when the annotation has changed, the slot argument supplies
the loop code throughout a chain of J eliminations in the body. -/
theorem betaSlotChain {C b A B}
    (ft : HasType bare loops.raw (.Lam C b) (.Pi A B))
    (at' : HasType bare loops.raw (.Var 0) A) (t : LoopTest (B.subst [.Var 0])) :
    ¬ SlotChain b := by
  obtain ⟨_,d⟩ := slotCode at'
  obtain ⟨_,_,e,m⟩ := t
  rw [Raw.inst_subst] at e
  exact lamChain ft natFits ⟨_,d,d,slotZero⟩ d ⟨_,e⟩ m

theorem freshSlotChain {C b A B G} (ctx : loops.raw = A :: G)
    (ft : HasType bare G (.Lam C b) (.Pi A B)) (t : LoopTest B) :
    ¬ SlotChain b := by
  let ρ := push (.Var 1) (push .Nat openLoop)
  change Expr.Id (.Var 1) (.Var 0) (.Var 0) :: points.raw = A :: G at ctx
  injection ctx with ha hg
  subst G
  subst A
  have tail : Fits 1 points.raw ρ ρ := .cons (.cons .nil
    ⟨_,.sort (by decide),.sort (by decide),universe_iff.mpr ⟨_,.nat,.nat⟩⟩)
    ⟨_,.nat,.nat,unknownSelf⟩
  have d : Decodes 1 (inst ρ (.Id (.Var 1) (.Var 0) (.Var 0))) numPath :=
    .id .nat unknownSelf unknownSelf
  obtain ⟨_,_,e,m⟩ := t
  exact lamChain ft tail ⟨_,d,d,slotZero⟩ d ⟨_,e⟩ m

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

/-- Rebuild a spine rooted at the parameter. The argument of an
application may itself use the parameter if substitution there stays
within the local size and depth bounds. -/
inductive Rebuild (A a : Expr) : Expr → Expr → Expr → Prop where
  | param : Rebuild A a (.Var 0) a A
  | change : Rebuild A a b q S → TypeMatch bare loops.raw S T →
      HasType bare loops.raw q T → Rebuild A a b q T
  | fst : Rebuild A a b q (.Sigma U V) → Rebuild A a (.Fst b) (.Fst q) U
  | snd : Rebuild A a b q (.Sigma U V) →
      Rebuild A a (.Snd b) (.Snd q) (V.subst [.Fst q])
  | app : Rebuild A a b q (.Pi U V) → HasType bare loops.raw x U →
      Rebuild A a (.App b (x.shift 1 0)) (.App q x) (V.subst [x])
  | appSub : Rebuild A a b q (.Pi U V) → HasType bare loops.raw (x.subst [a]) U →
      natDepth (x.subst [a]) ≤ max (natDepth x) (natDepth a) →
      sizeOf (x.subst [a]) ≤ sizeOf x →
      Rebuild A a (.App b x) (.App q (x.subst [a])) (V.subst [x.subst [a]])

namespace Rebuild

/-- Keep the parameter at the head but allow arbitrary growth anywhere
in the spine. In particular an inner application can duplicate the
parameter before further projections or applications. -/
inductive Expansion (A a : Expr) : Expr → Expr → Expr → Prop where
  | base : Rebuild A a b q S → Expansion A a b q S
  | change : Expansion A a b q S → TypeMatch bare loops.raw S T →
      HasType bare loops.raw q T → Expansion A a b q T
  | fst : Expansion A a b q (.Sigma U V) → Expansion A a (.Fst b) (.Fst q) U
  | snd : Expansion A a b q (.Sigma U V) →
      Expansion A a (.Snd b) (.Snd q) (V.subst [.Fst q])
  | app : Expansion A a b q (.Pi U V) → HasType bare loops.raw (x.subst [a]) U →
      Expansion A a (.App b x) (.App q (x.subst [a])) (V.subst [x.subst [a]])

variable {A a b q S : Expr}

theorem typed (r : Rebuild A a b q S) (h : HasType bare loops.raw a A) :
    HasType bare loops.raw q S := by
  induction r with
  | param => exact h
  | change _ _ t => exact t
  | fst _ ih => exact .direct (.fst ih)
  | snd _ ih => exact .direct (.snd ih)
  | app _ x ih | appSub _ x _ _ ih => exact .direct (.app ih x)

theorem subst (r : Rebuild A a b q S) : b.subst [a] = q := by
  induction r with
  | param => simp [Expr.subst, Expr.replace, Expr.mapVars, Expr.shift_zero]
  | change _ _ _ ih => exact ih
  | fst _ ih => exact congrArg Expr.Fst ih
  | snd _ ih => exact congrArg Expr.Snd ih
  | @appSub b q _ _ x _ _ _ _ ih =>
    exact congrArg (fun f => Expr.App f (x.subst [a])) ih
  | @app b q _ _ x _ _ ih =>
    change Expr.App (b.subst [a]) ((x.shift 1 0).subst [a]) = .App q x
    rw [ih]
    apply congrArg (Expr.App q)
    rw [← inst_openLoop ((x.shift 1 0).subst [a]), Raw.inst_subst, Raw.inst_shift]
    exact inst_openLoop x

theorem unshiftable (r : Rebuild A a b q S) : ∀ x : Expr, b ≠ x.shift 1 0 := by
  induction r with
  | change _ _ _ ih => exact ih
  | param =>
    intro x e
    cases x <;> try contradiction
    rename_i i
    change Expr.Var 0 = .Var (i+1) at e
    cases e
  | fst _ ih | snd _ ih | app _ _ ih | appSub _ _ _ _ ih =>
    intro x e
    cases x <;> try contradiction
    injection e
    apply ih
    assumption

private def Agree (ρ : Env) (S T : Expr) :=
  ∃ n D, Decodes n (inst natLoop S) D ∧ ∃ j, Decodes j (inst ρ T) D

private theorem Agree.right {ρ k G U V} (h : Agree ρ S U) (fit : Fits k G ρ ρ)
    (c : TypeMatch bare G U V) : Agree ρ S V := by
  rcases c with rfl|⟨_,c⟩
  · exact h
  obtain ⟨_,_,d,_,e⟩ := h
  obtain ⟨_,l,r⟩ := universe_iff.mp ((fundamentalConv c).agree fit)
  cases unique e l
  exact ⟨_,_,d,_,r⟩

private theorem projections {ρ U V W E}
    (h : Agree ρ (.Sigma U V) (.Sigma W E))
    (t : HasType bare loops.raw q (.Sigma U V)) (eqb : inst ρ b = inst natLoop q) :
    Agree ρ U W ∧ Agree ρ (V.subst [.Fst q]) (E.subst [.Fst b]) := by
  obtain ⟨_,_,da,_,db⟩ := h
  change Decodes _ (.Sigma (inst natLoop U) (inst natLoop V 1)) _ at da
  change Decodes _ (.Sigma (inst ρ W) (inst ρ E 1)) _ at db
  cases da with
  | step h => cases h
  | dark h => cases h
  | sigma x i e =>
    generalize eq : pairTree _ _ = R at db
    cases db with
    | step h => cases h
    | dark h => cases h
    | sigma y j =>
      cases domain eq
      refine ⟨⟨_,_,x,_,y⟩,?_⟩
      obtain ⟨_,s⟩ := fundamental t 1
      obtain ⟨_,z,_,r⟩ := s natFits
      cases unique (.sigma x i e) z
      have xx := r.1
      unfold Agree
      rw [Raw.inst_subst, ← Raw.inst_body, Raw.inst_subst, ← Raw.inst_body,
        show inst ρ (.Fst b) = inst natLoop (.Fst q) from congrArg Expr.Fst eqb]
      have jj := j _ xx
      rw [← fiber eq xx] at jj
      exact ⟨_,_,i _ xx,_,jj⟩

private theorem applicationRelated {ρ U V W E x y}
    (h : Agree ρ (.Pi U V) (.Pi W E)) (t : HasType bare loops.raw x U)
    (rel : ∀ n D, Decodes n (inst natLoop U) D → D [] (inst natLoop x) (inst natLoop x) →
      D [] (inst natLoop x) (inst ρ y)) : Agree ρ (V.subst [x]) (E.subst [y]) := by
  obtain ⟨_,_,da,_,db⟩ := h
  change Decodes _ (.Pi (inst natLoop U) (inst natLoop V 1)) _ at da
  change Decodes _ (.Pi (inst ρ W) (inst ρ E 1)) _ at db
  cases da with
  | step h => cases h
  | dark h => cases h
  | pi u i e =>
    generalize eq : fnTree _ _ = R at db
    cases db with
    | step h => cases h
    | dark h => cases h
    | pi v j =>
      cases domain eq
      obtain ⟨_,s⟩ := fundamental t 1
      obtain ⟨_,z,_,xx⟩ := s natFits
      cases unique u z
      unfold Agree
      rw [Raw.inst_subst, ← Raw.inst_body, Raw.inst_subst, ← Raw.inst_body]
      have xy := rel _ _ u xx
      have yy := (stable u).leftSelf ((stable u).symm xy)
      have jj := j _ yy
      rw [← fiber eq yy, ← e _ _ xy] at jj
      exact ⟨_,_,i _ xx,_,jj⟩

private theorem application {ρ U V W E x y}
    (h : Agree ρ (.Pi U V) (.Pi W E)) (t : HasType bare loops.raw x U)
    (eqx : inst ρ y = inst natLoop x) : Agree ρ (V.subst [x]) (E.subst [y]) := by
  apply applicationRelated h t
  intro n D _ xx
  rwa [eqx]

private theorem agree {k C} (r : Rebuild A a b q S) (at' : HasType bare loops.raw a A)
    (fit : Fits k (C :: loops.raw) (push (inst natLoop a) natLoop) (push (inst natLoop a) natLoop))
    (get : ∀ T, HasType bare (C :: loops.raw) (.Var 0) T →
      Agree (push (inst natLoop a) natLoop) A T) :
    ∀ {T}, HasType bare (C :: loops.raw) b T → Agree (push (inst natLoop a) natLoop) S T := by
  induction r with
  | param => exact fun h => get _ h
  | change _ c _ ih =>
    intro T h
    obtain ⟨_,_,d,e⟩ := ih h
    obtain ⟨_,w⟩ := matchCode c d
    exact ⟨_,_,w,e⟩
  | fst r ih | snd r ih =>
    intro T h
    obtain ⟨_,v,c⟩ := h.invert
    have eqb := (Raw.inst_subst natLoop _ a).symm.trans (congrArg (fun x => inst natLoop x) r.subst)
    cases v
    first
    | exact (projections (ih ‹_›) (r.typed at') eqb).1.right fit c
    | exact (projections (ih ‹_›) (r.typed at') eqb).2.right fit c
  | @appSub _ _ _ _ x r xt _ _ ih =>
    intro T h
    obtain ⟨_,v,c⟩ := h.invert
    cases v with
    | freshApp => exact (r.unshiftable _ rfl).elim
    | app t _ =>
      exact (application (ih t) xt (Raw.inst_subst natLoop x a).symm).right fit c
  | @app _ _ _ _ x r xt ih =>
    intro T h
    obtain ⟨_,v,c⟩ := h.invert
    generalize eq : x.shift 1 0 = y at v
    cases v with
    | freshApp => exact (r.unshiftable _ rfl).elim
    | app t _ =>
      subst y
      exact (application (ih t) xt (Raw.inst_shift (push (inst natLoop a) natLoop) x 1 0)).right fit c

namespace Expansion

theorem typed (r : Expansion A a b q S) (h : HasType bare loops.raw a A) :
    HasType bare loops.raw q S := by
  induction r with
  | base r => exact r.typed h
  | change _ _ t => exact t
  | fst _ ih => exact .direct (.fst ih)
  | snd _ ih => exact .direct (.snd ih)
  | app _ x ih => exact .direct (.app ih x)

theorem subst (r : Expansion A a b q S) : b.subst [a] = q := by
  induction r with
  | base r => exact r.subst
  | change _ _ _ ih => exact ih
  | fst _ ih => exact congrArg Expr.Fst ih
  | snd _ ih => exact congrArg Expr.Snd ih
  | @app _ _ _ _ x _ _ ih => exact congrArg (fun f => Expr.App f (x.subst [a])) ih

theorem unshiftable (r : Expansion A a b q S) : ∀ x : Expr, b ≠ x.shift 1 0 := by
  induction r with
  | base r => exact r.unshiftable
  | change _ _ _ ih => exact ih
  | fst _ ih | snd _ ih | app _ _ ih =>
    intro x e
    cases x <;> try contradiction
    injection e
    apply ih
    assumption

theorem both {U V x y} (f : Expansion A a b q (.Pi U V))
    (r : Expansion A a x y U) (at' : HasType bare loops.raw a A) :
    Expansion A a (.App b x) (.App q y) (V.subst [y]) := by
  rw [← r.subst]
  exact .app f (r.subst.symm ▸ r.typed at')

private theorem agree {k C} (r : Expansion A a b q S) (at' : HasType bare loops.raw a A)
    (fit : Fits k (C :: loops.raw) (push (inst natLoop a) natLoop) (push (inst natLoop a) natLoop))
    (get : ∀ T, HasType bare (C :: loops.raw) (.Var 0) T →
      Agree (push (inst natLoop a) natLoop) A T) :
    ∀ {T}, HasType bare (C :: loops.raw) b T → Agree (push (inst natLoop a) natLoop) S T := by
  induction r with
  | base r => exact r.agree at' fit get
  | change _ c _ ih =>
    intro T h
    obtain ⟨_,_,d,e⟩ := ih h
    obtain ⟨_,w⟩ := matchCode c d
    exact ⟨_,_,w,e⟩
  | fst r ih | snd r ih =>
    intro T h
    obtain ⟨_,v,c⟩ := h.invert
    have eqb := (Raw.inst_subst natLoop _ a).symm.trans (congrArg (fun x => inst natLoop x) r.subst)
    cases v
    first
    | exact (projections (ih ‹_›) (r.typed at') eqb).1.right fit c
    | exact (projections (ih ‹_›) (r.typed at') eqb).2.right fit c
  | @app _ _ _ _ x r xt ih =>
    intro T h
    obtain ⟨_,v,c⟩ := h.invert
    cases v with
    | freshApp => exact (r.unshiftable _ rfl).elim
    | app t _ =>
      exact (application (ih t) xt (Raw.inst_subst natLoop x a).symm).right fit c

theorem focus {C B probe} (r : Expansion A a b q S)
    (ft : HasType bare loops.raw (.Lam C b) (.Pi A B))
    (at' : HasType bare loops.raw a A) (t : FocusTest probe (B.subst [a])) :
    FocusTest probe S := by
  obtain ⟨_,s⟩ := fundamental at' 1
  obtain ⟨_,_,d,m⟩ := t
  rw [Raw.inst_subst] at d
  obtain ⟨_,u,⟨_,l⟩,_,⟨_,fit⟩,get⟩ := lamFiber ft natFits (s natFits) ⟨_,d⟩
  obtain ⟨_,_,w,_,z⟩ := r.agree at' fit get (.direct u)
  cases unique z l
  exact ⟨_,_,w,m⟩

/-- The rebuild can start at any type available on both sides of the
binder. The demanded domain need not be the one used by the spine. -/
theorem alternateFocus {C B U probe} (r : Expansion U a b q S)
    (ft : HasType bare loops.raw (.Lam C b) (.Pi A B))
    (at' : HasType bare loops.raw a A) (t : FocusTest probe (B.subst [a]))
    (ut : HasType bare loops.raw a U)
    (vt : HasType bare (C :: loops.raw) (.Var 0) (U.shift 1 0)) :
    FocusTest probe S := by
  obtain ⟨_,s⟩ := fundamental at' 1
  obtain ⟨_,_,d,m⟩ := t
  rw [Raw.inst_subst] at d
  obtain ⟨_,u,⟨_,l⟩,_,⟨_,fit⟩,get⟩ := lamFiber ft natFits (s natFits) ⟨_,d⟩
  obtain ⟨_,_,da,_,du⟩ := get _ vt
  rw [Raw.inst_shift] at du
  have start : ∀ T, HasType bare (C :: loops.raw) (.Var 0) T →
      Agree (push (inst natLoop a) natLoop) U T := by
    intro T ht
    obtain ⟨_,_,e,z⟩ := get _ ht
    cases unique da e
    exact ⟨_,_,du,z⟩
  obtain ⟨_,_,w,_,z⟩ := r.agree ut fit start (.direct u)
  cases unique z l
  exact ⟨_,_,w,m⟩

end Expansion

theorem focus {C B probe} (r : Rebuild A a b q S)
    (ft : HasType bare loops.raw (.Lam C b) (.Pi A B))
    (at' : HasType bare loops.raw a A) (t : FocusTest probe (B.subst [a])) :
    FocusTest probe S :=
  (Expansion.base r).focus ft at' t

/-- The rebuild can start at any type available on both sides of the
binder. The demanded domain need not be the one used by the spine. -/
theorem alternateFocus {C B U probe} (r : Rebuild U a b q S)
    (ft : HasType bare loops.raw (.Lam C b) (.Pi A B))
    (at' : HasType bare loops.raw a A) (t : FocusTest probe (B.subst [a]))
    (ut : HasType bare loops.raw a U)
    (vt : HasType bare (C :: loops.raw) (.Var 0) (U.shift 1 0)) :
    FocusTest probe S :=
  (Expansion.base r).alternateFocus ft at' t ut vt

theorem annotationFocus {C B probe} (r : Rebuild C a b q S)
    (ft : HasType bare loops.raw (.Lam C b) (.Pi A B))
    (at' : HasType bare loops.raw a A) (t : FocusTest probe (B.subst [a]))
    (ct : HasType bare loops.raw a C) : FocusTest probe S :=
  r.alternateFocus ft at' t ct (.direct (.var (i := 0) rfl))

/-- Compare the application even if substitution duplicates a large
argument. No size or depth hypothesis is needed for the comparison. -/
theorem applyFocus {C B probe U V x} (r : Rebuild A a b q (.Pi U V))
    (ft : HasType bare loops.raw (.Lam C (.App b x)) (.Pi A B))
    (at' : HasType bare loops.raw a A) (xt : HasType bare loops.raw (x.subst [a]) U)
    (t : FocusTest probe (B.subst [a])) : FocusTest probe (V.subst [x.subst [a]]) := by
  obtain ⟨_,s⟩ := fundamental at' 1
  obtain ⟨_,_,d,m⟩ := t
  rw [Raw.inst_subst] at d
  obtain ⟨_,u,⟨_,l⟩,_,⟨_,fit⟩,get⟩ := lamFiber ft natFits (s natFits) ⟨_,d⟩
  cases u with
  | freshApp => exact (r.unshiftable _ rfl).elim
  | app v _ =>
    obtain ⟨_,_,w,_,z⟩ := application (r.agree at' fit get v) xt (Raw.inst_subst natLoop x a).symm
    cases unique z l
    exact ⟨_,_,w,m⟩

end Rebuild

/-- Projection bodies can be retyped directly on the argument. The
Sigma used inside the lambda may have different components. -/
theorem betaProjection {probe C b U V B a}
    (ft : HasType bare loops.raw (.Lam C b) (.Pi (.Sigma U V) B))
    (at' : HasType bare loops.raw a (.Sigma U V)) (t : FocusTest probe (B.subst [a])) :
    (b = .Fst (.Var 0) → FocusTest probe U) ∧
    (b = .Snd (.Var 0) → FocusTest probe (V.subst [.Fst a])) := by
  constructor <;> rintro rfl
  · exact (Rebuild.fst .param).focus ft at' t
  · exact (Rebuild.snd .param).focus ft at' t

theorem betaBodyFocus {probe C b A B a}
    (ft : HasType bare loops.raw (.Lam C b) (.Pi A B))
    (at' : HasType bare loops.raw a A) (t : FocusTest probe (B.subst [a])) :
    ∃ E, Direct bare (C :: loops.raw) b E ∧ FocusTest probe (E.subst [a]) ∧
      (b = .Var 0 → FocusTest probe A) := by
  obtain ⟨_,s⟩ := fundamental at' 1
  obtain ⟨_,_,d,m⟩ := t
  rw [Raw.inst_subst] at d
  obtain ⟨_,u,⟨k,l⟩,v,_⟩ := lamFiber ft natFits (s natFits) ⟨_,d⟩
  refine ⟨_,u,⟨k,_,?_,m⟩,?_⟩
  · rwa [Raw.inst_subst]
  · intro e
    obtain ⟨_,a⟩ := v e
    exact ⟨_,_,a,m⟩

theorem betaBodyTest {C b A B a}
    (ft : HasType bare loops.raw (.Lam C b) (.Pi A B))
    (at' : HasType bare loops.raw a A) (t : LoopTest (B.subst [a])) :
    ∃ E, Direct bare (C :: loops.raw) b E ∧ LoopTest (E.subst [a]) ∧
      (b = .Var 0 → LoopTest A) :=
  betaBodyFocus ft at' t

/-- The instantiated direct body type passes the test even when the
annotation differs. Only the typing context still uses the annotation. -/
theorem freshBodyFocus {i A C G b B} (ctx : loops.raw = A :: G)
    (ft : HasType bare G (.Lam C b) (.Pi A B)) (test : FocusTest i B) :
    ∃ E, Direct bare (C :: G) b E ∧ FocusTest i E ∧ (b = .Var 0 → FocusTest i (.Id (.Var 2) (.Var 1) (.Var 1))) := by
  let ρ := push (.Var 1) (push .Nat openLoop)
  change Expr.Id (.Var 1) (.Var 0) (.Var 0) :: points.raw = A :: G at ctx
  injection ctx with ha hg
  subst G
  subst A
  have tail : Fits 1 points.raw ρ ρ := .cons (.cons .nil
    ⟨_,.sort (by decide),.sort (by decide),universe_iff.mpr ⟨_,.nat,.nat⟩⟩)
    ⟨_,.nat,.nat,unknownSelf⟩
  have arg : At 1 (inst ρ (.Id (.Var 1) (.Var 0) (.Var 0)))
      (inst ρ (.Id (.Var 1) (.Var 0) (.Var 0))) (.Var 0) (.Var 0) :=
    ⟨_,.id .nat unknownSelf unknownSelf,.id .nat unknownSelf unknownSelf,slotZero⟩
  obtain ⟨_,_,d,m⟩ := test
  obtain ⟨_,u,⟨_,l⟩,v,_⟩ := lamFiber ft tail arg ⟨_,d⟩
  refine ⟨_,u,⟨_,_,l,m⟩,?_⟩
  intro e
  obtain ⟨_,a⟩ := v e
  exact ⟨_,_,a,m⟩

theorem freshBodyTest {A C G b B} (ctx : loops.raw = A :: G)
    (ft : HasType bare G (.Lam C b) (.Pi A B)) (test : LoopTest B) :
    ∃ E, Direct bare (C :: G) b E ∧ LoopTest E ∧ b ≠ .Var 0 := by
  obtain ⟨_,u,t,v⟩ := freshBodyFocus ctx ft test
  refine ⟨_,u,t,?_⟩
  intro e
  obtain ⟨_,_,a,m⟩ := v e
  change Decodes _ (.Id .Nat (.Var 1) (.Var 1)) _ at a
  obtain ⟨_,_,_,_,_,_,w,r,_⟩ := heads m a
  cases whnf_unique (Whnf.done (x := Expr.Id .Nat (.Var 1) (.Var 1)) (by intro _ s; cases s)) w
  cases whnf_unique (Whnf.done (x := Expr.Nat) (by intro _ s; cases s)) r

theorem freshLamTest {A G b B} (ctx : loops.raw = A :: G)
    (ft : HasType bare G (.Lam A b) (.Pi A B)) (test : LoopTest B) :
    ∃ E, HasType bare loops.raw b E ∧ LoopTest E := by
  obtain ⟨_,u,t,_⟩ := freshBodyTest ctx ft test
  exact ⟨_,ctx.symm ▸ HasType.direct u,t⟩

theorem cancelBinder (x a : Expr) : (x.shift 1 0).subst [a] = x := by
  rw [← inst_openLoop ((x.shift 1 0).subst [a]), Raw.inst_subst, Raw.inst_shift]
  exact inst_openLoop x

theorem dropVarTest {A a : Expr} {i : Nat} (t : LoopTest ((A.shift (i+1+1) 0).subst [a])) :
    LoopTest (A.shift (i+1) 0) := by
  obtain ⟨_,_,d,m⟩ := t
  rw [Raw.inst_subst,Raw.inst_shift] at d
  unfold LoopTest FocusTest
  simp only [Raw.inst_shift]
  exact ⟨_,_,d,m⟩

def prefixNat : Nat → Expr → Expr
  | 0, x => x
  | n+1, x => .Succ (prefixNat n x)

private theorem prefixInst (ρ : Env) (n : Nat) (x : Expr) :
    inst ρ (prefixNat n x) = prefixNat n (inst ρ x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Expr.Succ ih

private theorem prefixNumber (i : Num) :
    ∃ n, Number (prefixNat n .Zero) i ∨ ∀ j, Number (prefixNat n (.Var j)) i := by
  induction i with
  | base => exact ⟨0,.inl .zero⟩
  | unknown => exact ⟨0,.inr fun _ => .dark .var⟩
  | next _ ih =>
    obtain ⟨n,h|h⟩ := ih
    · exact ⟨n+1,.inl (.succ h)⟩
    · exact ⟨n+1,.inr fun j => .succ (h j)⟩

private def PrefixAt (i : Num) (n : Nat) :=
  Number (prefixNat n .Zero) i ∨ ∀ j, Number (prefixNat n (.Var j)) i

private theorem prefixAtTest {G k τ probe m p v i n} (fit : Fits k G τ τ)
    (mt : HasType bare (.Nat :: G) (fresh m) (.Sort v))
    (l : Number (inst τ p) i) (h : PrefixAt i n) (test : Sees τ probe (.App m p)) :
    Sees τ probe (.App m (prefixNat n .Zero)) := by
  obtain ⟨_,_,dc,mark⟩ := test
  let M := inst τ m
  have fam {x y} (r : numbers x y) : universeRel (rank v) (.App M x) (.App M y) := by
    have eq := (fundamental mt).type (Fits.cons (A := .Nat) (a := x) (b := y) fit
      ⟨_,.nat,.nat,r⟩)
    rwa [Raw.inst_fresh,Raw.inst_fresh] at eq
  unfold Sees
  change ∃ k R, Decodes k (.App M (inst τ (prefixNat n .Zero))) R ∧ Observed probe R
  rw [prefixInst]
  rcases h with h|h
  · obtain ⟨_,dl,dr⟩ := universe_iff.mp (fam ⟨_,l,h⟩)
    cases unique dc dl
    exact ⟨_,_,dr,mark⟩
  let j := M.looseBvars + 1
  obtain ⟨_,dl,dr⟩ := universe_iff.mp (fam ⟨_,l,h j⟩)
  cases unique dc dl
  let ρ : Env := fun k => if k = j then .Zero else .Var k
  have fix : ∀ k, k < j → ρ k = .Var k := fun k h => if_neg (Nat.ne_of_lt h)
  have fm : inst ρ M = M := fixed fix M 0 ((Expr.looseBvars_sound ..).mp (by unfold j; omega))
  have num (k) : Number (prefixNat k .Zero) (numeral k) := by
    induction k with
    | zero => exact .zero
    | succ _ ih => exact .succ ih
  obtain ⟨_,db,_⟩ := universe_iff.mp (fam ⟨_,num n,num n⟩)
  refine ⟨_,_,db,mapObserved (k := rank v) ρ (fix 0 (by unfold j; omega)) dr mark ?_⟩
  change Decodes _ (.App (inst ρ M) (inst ρ (prefixNat n (.Var j)))) _
  rw [fm,prefixInst,Raw.inst_var,show ρ j = .Zero by simp [ρ]]
  exact db

private theorem prefixTest {probe m p v}
    (mt : HasType bare (.Nat :: loops.raw) (fresh m) (.Sort v))
    (u : LoopSuccessor p) (test : FocusTest probe (.App m p)) :
    ∃ n, FocusTest probe (.App m (.Succ (prefixNat n .Zero))) := by
  obtain ⟨i,l⟩ := u
  obtain ⟨n,h⟩ := prefixNumber i
  refine ⟨n,prefixAtTest natFits mt l (n := n+1) ?_ test⟩
  rcases h with h|h
  · exact .inl (.succ h)
  · exact .inr fun j => .succ (h j)

theorem applyNatStep {G m s a t}
    (st : HasType bare G s (natStep m)) (at' : HasType bare G a .Nat)
    (ht : HasType bare G t (.App m a)) :
    HasType bare G (.App (.App s a) t) (.App m (.Succ a)) := by
  let Q := Expr.App (m.shift 2 0) (.Succ (.Var 1))
  let P := Expr.Pi (fresh m) Q
  have w : HasType bare G (.App s a) (P.subst [a]) := .direct (.app st at')
  rw [← inst_openLoop P 1, Raw.inst_body] at w
  have e : inst (push a openLoop) P = .Pi (.App m a) (inst (push a openLoop) Q 1) := by
    change Expr.Pi (inst _ (fresh m)) _ = _
    rw [Raw.inst_fresh,inst_openLoop]
    rfl
  rw [e] at w
  have out := HasType.direct (Direct.app w ht)
  rw [Raw.inst_body] at out
  have eq : inst (push t (push a openLoop)) Q = .App m (.Succ a) := by
    change Expr.App (inst _ (m.shift 2 0)) (.Succ (inst _ (.Var 1))) = _
    rw [Raw.inst_shift,Raw.inst_var]
    exact congrArg (fun f => Expr.App f (.Succ a)) (inst_openLoop m)
  rwa [eq] at out

def iterateNat (s b : Expr) : Nat → Expr
  | 0 => b
  | n+1 => .App (.App s (prefixNat n .Zero)) (iterateNat s b n)

private theorem iterateTyped {G m b s} (bt : HasType bare G b (.App m .Zero))
    (st : HasType bare G s (natStep m)) (k : Nat) :
    HasType bare G (iterateNat s b k) (.App m (prefixNat k .Zero)) := by
  have go (k) : HasType bare G (prefixNat k .Zero) .Nat ∧
      HasType bare G (iterateNat s b k) (.App m (prefixNat k .Zero)) := by
    induction k with
    | zero => exact ⟨.direct .zero,bt⟩
    | succ k ih => exact ⟨.direct (.succ ih.1),applyNatStep st ih.1 ih.2⟩
  exact (go k).2

/-- Unroll the observed successor prefix. An unknown tail is replaced
by zero through a fresh variable, without reducing the original target. -/
theorem unrollFocus {probe m b s p T}
    (h : HasType bare loops.raw (.ElimNat m b s p) T) (d : FocusTest probe T)
    (u : LoopSuccessor p) :
    ∃ n, HasType bare loops.raw (iterateNat s b (n+1)) (.App m (.Succ (prefixNat n .Zero))) ∧
      FocusTest probe (.App m (.Succ (prefixNat n .Zero))) := by
  obtain ⟨_,t,c⟩ := h.invert
  cases t with
  | elimNat mt bt st _ =>
    obtain ⟨n,test⟩ := prefixTest mt u (directFocusTest c d)
    exact ⟨n,iterateTyped bt st (n+1),test⟩


theorem unrollSuccessor {m b s p T}
    (h : HasType bare loops.raw (.ElimNat m b s p) T) (d : LoopTest T)
    (u : LoopSuccessor p) :
    ∃ n, HasType bare loops.raw (iterateNat s b (n+1)) (.App m (.Succ (prefixNat n .Zero))) ∧
      LoopTest (.App m (.Succ (prefixNat n .Zero))) :=
  unrollFocus h d u

/-- A syntax-only trace. During beta descent, retain aliases of the loop
and forget other arguments. This keeps constructors visible without
duplicating the argument or treating an arbitrary variable as the loop. -/
def aliasTag : Expr → Expr
  | .Var 0 => .Var 0
  | _ => .Var 1

/-- A neutral spine whose only possible variable head is the loop.
Arguments and motives may contain arbitrary forgotten tags. -/
inductive RouteHead : Expr → Prop where
  | loop : RouteHead (.Var 0)
  | app : RouteHead f → RouteHead (.App f a)
  | fst : RouteHead q → RouteHead (.Fst q)
  | snd : RouteHead q → RouteHead (.Snd q)
  | j : RouteHead q → RouteHead (.J m b q)
  | nat : RouteHead q → RouteHead (.ElimNat m b s q)
  | empty : RouteHead (.ElimEmpty m q)
  | sempty : RouteHead (.ElimSEmpty m q)

def RouteNeutral (q : Expr) := ∃ z, Whnf bare q z ∧ RouteHead z

theorem RouteHead.head {q} (h : RouteHead q) : Head q := by
  induction h <;> constructor <;> assumption

theorem RouteHead.neutral {q} (h : RouteHead q) : RouteNeutral q :=
  ⟨_,.done h.head.stop,h⟩

theorem RouteNeutral.step {q r} (s : Step bare q r) (h : RouteNeutral r) :
    RouteNeutral q := by
  obtain ⟨_,t,u⟩ := h
  exact ⟨_,.more s t,u⟩

/-- Count the visible successors. A stable neutral tail contributes zero. -/
inductive RouteCount : Expr → Nat → Prop where
  | zero : RouteCount .Zero 0
  | lit : RouteCount (.NatLit n) n
  | succ : RouteCount q n → RouteCount (.Succ q) (n+1)
  | stuck : RouteHead q → RouteCount q 0
  | step : Step bare q r → RouteCount r n → RouteCount q n

/-- A route carries the outstanding observation through the term. The domain
and fiber instructions inspect the decoded binder even after a slot
release has changed the direct type of the branch. -/
inductive LoopRoute : Probe → Expr → Prop where
  | finish : RawOpen.path f → LoopRoute .root f
  | loopVar : LoopRoute p (.Var 0)
  | slot : LoopRoute p b → LoopRoute p (.J m b (.Var 0))
  | path : RawOpen.path q → LoopRoute p b → LoopRoute p (.J m b q)
  | beta : LoopRoute p (b.subst [aliasTag a]) → LoopRoute p (.App (.Lam C b) a)
  | fst : LoopRoute (.domain p) q → LoopRoute p (.Fst q)
  | first : LoopRoute p a → LoopRoute (.domain p) (.Pair P a b)
  | nat : RouteCount q n → LoopRoute p (iterateNat s b n) → LoopRoute p (.ElimNat m b s q)
  | sndNeutral : RouteNeutral q → LoopRoute (.fiber p) q → LoopRoute p (.Snd q)
  | appNeutral : RouteNeutral a → NoVar a → LoopRoute (.fiber p) f → LoopRoute p (.App f a)
  | snd : LoopRoute (.fiber p) (.J m b (.Var 0)) → LoopRoute p (.Snd (.J m b (.Var 0)))
  | app : LoopRoute (.fiber p) f → LoopRoute p (.App f (.J m b (.Var 0)))
  | sndPair : LoopRoute p b → LoopRoute p (.Snd (.Pair P a b))
  | second : LoopRoute p b → LoopRoute (.fiber p) (.Pair P a b)
  | lam : LoopRoute p (b.subst [.Var 1]) → LoopRoute (.fiber p) (.Lam C b)

/-- The tag environment σ records only variables. Every tag zero must
denote the actual loop in ρ and its context entry must decode as numPath.
Other tags make no claim about the corresponding semantic value. -/
private structure Tracks (G : Ctx) (ρ σ : Env) : Prop where
  vars : ∀ i, ∃ j, σ i = .Var j
  fix : ∀ i, σ i = .Var 0 → ρ i = .Var 0
  code : ∀ i V, σ i = .Var 0 → G[i]? = some V →
    ∃ n, Decodes n (inst ρ (V.shift (i+1) 0)) numPath

private theorem Tracks.read {G ρ σ k i T} (s : Tracks G ρ σ) (fit : Fits k G ρ ρ)
    (e : σ i = .Var 0) (t : HasType bare G (.Var i) T) :
    ∃ n, Decodes n (inst ρ T) numPath := by
  obtain ⟨_,u,c⟩ := t.invert
  cases u with
  | var v =>
    obtain ⟨_,d⟩ := s.code _ _ e v
    rcases c with rfl|⟨_,c⟩
    · exact ⟨_,d⟩
    obtain ⟨_,l,r⟩ := universe_iff.mp ((fundamentalConv c).agree fit)
    cases unique d l
    exact ⟨_,r⟩

private theorem Tracks.tail {G ρ σ C a} (s : Tracks (C :: G) (push a ρ) σ) :
    Tracks G ρ (fun i => σ (i+1)) where
  vars i := s.vars (i+1)
  fix i e := s.fix (i+1) e
  code i V e v := by
    have d := s.code (i+1) V e v
    rw [Raw.inst_shift] at d ⊢
    exact d

private theorem Tracks.extend {G ρ σ C a x} (s : Tracks G ρ σ)
    (fix : x = .Var 0 → a = .Var 0)
    (code : x = .Var 0 → ∃ n, Decodes n (inst ρ C) numPath) :
    Tracks (C :: G) (push a ρ) (push (aliasTag x) σ) := by
  have tag : aliasTag x = .Var 0 → x = .Var 0 := by
    unfold aliasTag
    split <;> simp_all
  constructor
  · intro i
    cases i with
    | zero => change ∃ j, aliasTag x = .Var j; unfold aliasTag; split <;> exact ⟨_,rfl⟩
    | succ i => exact s.vars i
  · intro i e
    cases i with
    | zero => exact fix (tag e)
    | succ i => exact s.fix i e
  · intro i V e v
    rw [Raw.inst_shift]
    cases i with
    | zero =>
      simp at v
      subst V
      exact code (tag e)
    | succ i =>
      have d := s.code i V e v
      rw [Raw.inst_shift] at d
      exact d

private theorem seeDirect {G ρ k p f T} (fit : Fits k G ρ ρ)
    (h : HasType bare G f T) (d : Sees ρ p T) :
    ∃ S, Direct bare G f S ∧ Sees ρ p S := by
  obtain ⟨_,u,rfl|⟨_,c⟩⟩ := h.invert
  · exact ⟨_,u,d⟩
  obtain ⟨_,_,dc,m⟩ := d
  obtain ⟨_,l,r⟩ := universe_iff.mp ((fundamentalConv c).agree fit)
  cases unique dc r
  exact ⟨_,u,_,_,l,m⟩

/-- Keep a typed source for the tagged term. Beta extends the environment
of that source instead of seeking a derivation for the substituted body. -/
private def Witness (p : Probe) (q : Expr) :=
  ∃ G ρ σ k f T, Fits k G ρ ρ ∧ Tracks G ρ σ ∧ inst σ f = q ∧
    HasType bare G f T ∧ Sees ρ p T

private theorem lamWitness {G ρ σ k p C b A B a x}
    (fit : Fits k G ρ ρ) (s : Tracks G ρ σ)
    (ft : HasType bare G (.Lam C b) (.Pi A B))
    {n} (arg : At n (inst ρ A) (inst ρ A) a a)
    (fix : x = Expr.Var 0 → a = .Var 0)
    (code : x = .Var 0 → ∃ l, Decodes l (inst ρ A) numPath)
    (d : Sees (push a ρ) p B) :
    Witness p ((inst σ b 1).subst [aliasTag x]) := by
  obtain ⟨_,_,dc,m⟩ := d
  obtain ⟨_,u,⟨_,l⟩,_,⟨_,env⟩,get⟩ := lamFiber ft fit arg ⟨_,dc⟩
  rw [Raw.inst_body]
  refine ⟨_,_,_,_,_,_,env,s.extend fix ?_,rfl,.direct u,_,_,l,m⟩
  intro e
  obtain ⟨_,da⟩ := code e
  obtain ⟨_,_,r,db⟩ := get (C.shift 1 0) (.direct (.var (i := 0) rfl))
  cases unique da r
  rw [Raw.inst_shift] at db
  exact db

private theorem asVar {σ : Env} {f : Expr} (e : inst σ f = .Var 0) :
    ∃ i, f = .Var i ∧ σ i = .Var 0 := by
  cases f <;> try cases e
  rw [Raw.inst_var] at e
  exact ⟨_,rfl,e⟩

private theorem asLam {G ρ σ f C b} (s : Tracks G ρ σ) (e : inst σ f = .Lam C b) :
    ∃ U v, f = .Lam U v ∧ inst σ v 1 = b := by
  cases f <;> try contradiction
  case Var i =>
    obtain ⟨_,r⟩ := s.vars i
    rw [Raw.inst_var,r] at e
    contradiction
  case Lam U v =>
    change Expr.Lam (inst σ U) (inst σ v 1) = _ at e
    injection e with _ h
    exact ⟨_,_,rfl,h⟩

private theorem appWitness {G ρ σ k p C b x f a A B}
    (fit : Fits k G ρ ρ) (s : Tracks G ρ σ)
    (ft : HasType bare G f (.Pi A B)) (at' : HasType bare G a A)
    (d : Sees ρ p (B.subst [a]))
    (e : inst σ (.App f a) = .App (.Lam C b) x) :
    Witness p (b.subst [aliasTag x]) := by
  change Expr.App (inst σ f) (inst σ a) = _ at e
  injection e with ef ea
  obtain ⟨_,_,rfl,rfl⟩ := asLam s ef
  subst x
  obtain ⟨_,arg⟩ := fundamental at' k
  unfold Sees at d
  rw [Raw.inst_subst] at d
  refine lamWitness fit s ft (arg fit) ?_ ?_ d
  · intro eq
    obtain ⟨i,rfl,v⟩ := asVar eq
    rw [Raw.inst_var]
    exact s.fix i v
  · intro eq
    obtain ⟨_,rfl,v⟩ := asVar eq
    exact s.read fit v at'

private theorem freshWitness {G ρ σ k p C b x f A B}
    (fit : Fits k (A :: G) ρ ρ) (s : Tracks (A :: G) ρ σ)
    (ft : HasType bare G f (.Pi A B)) (d : Sees ρ p B)
    (e : inst σ (fresh f) = .App (.Lam C b) x) :
    Witness p (b.subst [aliasTag x]) := by
  have splitFit {τ} (h : Fits k (A :: G) ρ τ) :
      ∃ a δ, ρ = push a δ ∧ Fits k G δ δ ∧ At k (inst δ A) (inst δ A) a a := by
    cases h with
    | cons l r => exact ⟨_,_,rfl,l.left,r.left⟩
  obtain ⟨a,δ,rfl,l,r⟩ := splitFit fit
  change Expr.App (inst σ (f.shift 1 0)) (inst σ (.Var 0)) = _ at e
  rw [Raw.inst_shift,Raw.inst_var] at e
  injection e with ef ea
  obtain ⟨_,_,rfl,rfl⟩ := asLam s.tail ef
  subst x
  refine lamWitness l s.tail ft r (s.fix 0) ?_ d
  intro h
  have u := s.code 0 A h rfl
  rw [Raw.inst_shift] at u
  exact u

private theorem Witness.beta {p C b x} (w : Witness p (.App (.Lam C b) x)) :
    Witness p (b.subst [aliasTag x]) := by
  obtain ⟨_,_,_,_,_,_,fit,s,e,h,d⟩ := w
  obtain ⟨_,u,t⟩ := seeDirect fit h d
  cases u with
  | @var _ i _ _ =>
    rw [Raw.inst_var] at e
    obtain ⟨_,r⟩ := s.vars i
    rw [r] at e
    contradiction
  | app ft at' => exact appWitness fit s ft at' t e
  | freshApp ft => exact freshWitness fit s ft t e
  | _ => contradiction

private theorem Witness.slot {p m b} (w : Witness p (.J m b (.Var 0))) : Witness p b := by
  obtain ⟨_,_,σ,_,_,_,fit,s,e,h,d⟩ := w
  obtain ⟨_,u,t⟩ := seeDirect fit h d
  cases u with
  | @var _ i _ _ =>
    rw [Raw.inst_var] at e
    obtain ⟨_,r⟩ := s.vars i
    rw [r] at e
    contradiction
  | j pt j mt bt =>
    change Expr.J (inst σ _) (inst σ _) (inst σ _) = _ at e
    injection e with _ eb ep
    obtain ⟨i,rfl,v⟩ := asVar ep
    have fix := (Raw.inst_var _ i).trans (s.fix i v)
    exact ⟨_,_,_,_,_,_,fit,s,eb,bt,slotTestAt (dom := p) fit fix (s.read fit v pt) j mt t⟩
  | _ => contradiction

private theorem Tracks.reflectPath {G ρ σ f q} (s : Tracks G ρ σ)
    (e : inst σ f = q) (rp : RawOpen.path q) : RawOpen.path (inst ρ f) := by
  obtain ⟨_,_,w⟩ := rp
  obtain ⟨g,u,v⟩ := reflectTrace (fun i => .inr (s.vars i)) w f e
  cases g <;> try contradiction
  · rename_i i
    obtain ⟨_,r⟩ := s.vars i
    rw [Raw.inst_var,r] at v
    contradiction
  · exact ⟨_,_,map_trace u ρ (by intro _ t; cases t)⟩

private theorem Witness.path {p m b q} (w : Witness p (.J m b q)) (rp : RawOpen.path q) :
    Witness p b := by
  obtain ⟨_,ρ,σ,k,_,_,fit,s,e,h,d⟩ := w
  obtain ⟨_,u,t⟩ := seeDirect fit h d
  cases u with
  | @var _ i _ _ =>
    rw [Raw.inst_var] at e
    obtain ⟨_,r⟩ := s.vars i
    rw [r] at e
    contradiction
  | j pt j mt bt =>
    change Expr.J (inst σ _) (inst σ _) (inst σ _) = _ at e
    injection e with _ eb ep
    obtain ⟨_,_,dc,mark⟩ := t
    obtain ⟨_,a⟩ := fundamental pt k
    obtain ⟨_,db,de⟩ := universe_iff.mp (motiveJ j (fundamental mt) fit (a fit) (s.reflectPath ep rp))
    cases unique dc de
    exact ⟨_,_,_,_,_,_,fit,s,eb,bt,_,_,db,mark⟩
  | _ => contradiction

private theorem Witness.fst {p q} (w : Witness p (.Fst q)) :
    Witness (.domain p) q := by
  obtain ⟨_,ρ,σ,k,_,_,fit,s,e,h,d⟩ := w
  obtain ⟨_,u,t⟩ := seeDirect fit h d
  cases u with
  | @var _ i _ _ =>
    rw [Raw.inst_var] at e
    obtain ⟨_,r⟩ := s.vars i
    rw [r] at e
    contradiction
  | fst pt =>
    change Expr.Fst (inst σ _) = _ at e
    injection e with eq
    obtain ⟨_,a⟩ := fundamental pt k
    obtain ⟨_,dc,_,_⟩ := a fit
    obtain ⟨_,_,l,m⟩ := t
    refine ⟨_,_,_,_,_,_,fit,s,eq,pt,_,_,dc,?_⟩
    change Decodes _ (.Sigma (inst ρ _) (inst ρ _ 1)) _ at dc
    cases dc with
    | dark r => cases r
    | step r => cases r
    | sigma r => cases unique r l; exact ⟨sample l,m⟩
  | _ => contradiction

private theorem Witness.first {p P a b} (w : Witness (.domain p) (.Pair P a b)) :
    Witness p a := by
  obtain ⟨_,ρ,σ,_,_,_,fit,s,e,h,d⟩ := w
  obtain ⟨_,u,t⟩ := seeDirect fit h d
  cases u with
  | @var _ i _ _ =>
    rw [Raw.inst_var] at e
    obtain ⟨_,r⟩ := s.vars i
    rw [r] at e
    contradiction
  | pair _ c at' _ =>
    change Expr.Pair (inst σ _) (inst σ _) (inst σ _) = _ at e
    injection e with _ ea _
    obtain ⟨_,_,dc,m⟩ := t
    obtain ⟨_,l,r⟩ := universe_iff.mp ((fundamentalConv c).agree fit)
    cases unique dc l
    change Decodes _ (.Sigma (inst ρ _) (inst ρ _ 1)) _ at r
    cases r with
    | dark z => cases z
    | step z => cases z
    | sigma z => exact ⟨_,_,_,_,_,_,fit,s,ea,at',_,_,z,m.2⟩
  | _ => contradiction

private theorem Tracks.head {G ρ σ f z} (s : Tracks G ρ σ)
    (e : inst σ f = z) (h : RouteHead z) : Head (inst ρ f) := by
  induction h generalizing f with
  | loop =>
    obtain ⟨i,rfl,v⟩ := asVar e
    rw [Raw.inst_var,s.fix i v]
    exact .var
  | _ =>
    cases f <;> try contradiction
    case Var i =>
      obtain ⟨_,r⟩ := s.vars i
      rw [Raw.inst_var,r] at e
      contradiction
    all_goals
      cases e
      constructor
      try apply_assumption; rfl

private theorem Tracks.count {G ρ σ f q n} (s : Tracks G ρ σ)
    (e : inst σ f = q) (c : RouteCount q n) :
    ∃ i, Number (inst ρ f) i ∧ PrefixAt i n := by
  induction c generalizing f with
  | stuck h => exact ⟨_,.dark (s.head e h),.inr fun _ => .dark .var⟩
  | step r _ ih =>
    rcases inert_progress (ρ := σ) (fun i => .inr (.inr (s.vars i))) r e with ⟨g,k⟩|b
    · have p := inst_step (fun _ => rfl) σ k
      rw [e] at p
      obtain ⟨i,u,v⟩ := ih (step_unique p r)
      exact ⟨i,.step (inst_step (fun _ => rfl) ρ k) u,v⟩
    · suffices ∀ a, Frozen σ a → False from (this _ b).elim
      intro a h
      induction h with
      | @slot i _ _ _ _ r => obtain ⟨_,t⟩ := s.vars i; rw [t] at r; contradiction
      | _ => assumption
  | zero =>
    cases f <;> try contradiction
    case Var i =>
      obtain ⟨_,r⟩ := s.vars i
      rw [Raw.inst_var,r] at e
      contradiction
    exact ⟨_,.zero,.inl .zero⟩
  | @lit k =>
    cases f <;> try contradiction
    case Var i =>
      obtain ⟨_,r⟩ := s.vars i
      rw [Raw.inst_var,r] at e
      contradiction
    case NatLit l =>
      change Expr.NatLit l = Expr.NatLit k at e
      cases e
      have num (j) : Number (prefixNat j .Zero) (numeral j) := by
        induction j with
        | zero => exact .zero
        | succ _ ih => exact .succ ih
      exact ⟨_,.lit,.inl (num k)⟩
  | succ _ ih =>
    cases f <;> try contradiction
    case Var i =>
      obtain ⟨_,r⟩ := s.vars i
      rw [Raw.inst_var,r] at e
      contradiction
    case Succ x =>
      change Expr.Succ (inst σ x) = _ at e
      injection e with eq
      obtain ⟨_,u,h|h⟩ := ih eq
      · exact ⟨_,.succ u,.inl (.succ h)⟩
      · exact ⟨_,.succ u,.inr fun j => .succ (h j)⟩

private theorem instIterate (σ : Env) (s b : Expr) (n : Nat) :
    inst σ (iterateNat s b n) = iterateNat (inst σ s) (inst σ b) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Expr.App (.App (inst σ s) (inst σ (prefixNat n .Zero))) (inst σ (iterateNat s b n)) = _
    rw [prefixInst,ih]
    rfl

private theorem Witness.nat {p m b a q n} (w : Witness p (.ElimNat m b a q))
    (c : RouteCount q n) : Witness p (iterateNat a b n) := by
  obtain ⟨_,ρ,σ,k,_,_,fit,s,e,h,d⟩ := w
  obtain ⟨_,u,t⟩ := seeDirect fit h d
  cases u with
  | @var _ i _ _ =>
    rw [Raw.inst_var] at e
    obtain ⟨_,r⟩ := s.vars i
    rw [r] at e
    contradiction
  | elimNat mt bt st _ =>
    change Expr.ElimNat (inst σ _) (inst σ _) (inst σ _) (inst σ _) = _ at e
    injection e with _ eb ea eq
    obtain ⟨_,l,r⟩ := s.count eq c
    refine ⟨_,_,_,_,_,_,fit,s,?_,iterateTyped bt st n,prefixAtTest fit mt l r t⟩
    rw [instIterate,eb,ea]
  | _ => contradiction

private theorem Tracks.neutral {G ρ σ f q} (s : Tracks G ρ σ)
    (e : inst σ f = q) (n : RouteNeutral q) :
    Neutral (inst ρ f) ∧ (NoVar q → NoVar (inst ρ f)) := by
  obtain ⟨z,w,h⟩ := n
  obtain ⟨g,u,v⟩ := reflectTrace (fun i => .inr (s.vars i)) w f e
  have head := s.head v h
  have trace := map_trace u ρ head.stop
  refine ⟨⟨_,trace,head⟩,?_⟩
  intro nv i r
  have eq := whnf_unique trace r
  cases g <;> try contradiction
  rename_i j
  obtain ⟨k,t⟩ := s.vars j
  rw [Raw.inst_var,t] at v
  exact nv k (v.symm ▸ w)

private theorem Witness.snd {p a} (w : Witness p (.Snd a)) (n : RouteNeutral a) :
    Witness (.fiber p) a := by
  obtain ⟨_,ρ,σ,k,_,_,fit,s,e,h,d⟩ := w
  obtain ⟨_,u,t⟩ := seeDirect fit h d
  cases u with
  | @var _ i _ _ =>
    rw [Raw.inst_var] at e
    obtain ⟨_,r⟩ := s.vars i
    rw [r] at e
    contradiction
  | @snd _ q _ _ pt =>
    change Expr.Snd (inst σ _) = _ at e
    injection e with eq
    have np := (s.neutral eq n).1
    obtain ⟨_,a⟩ := fundamental pt k
    obtain ⟨_,dc,_,_⟩ := a fit
    refine ⟨_,_,_,_,_,_,fit,s,eq,pt,_,_,dc,?_⟩
    change Decodes _ (.Sigma (inst ρ _) (inst ρ _ 1)) _ at dc
    cases dc with
    | dark r => cases r
    | step r => cases r
    | sigma r i c =>
      exact (fiberObs r _ _ _).mpr (sampledAt (p := .Fst q) r i c
        (np.frame (F := Expr.Fst) .fstArg .fst)
        (np.noVarFrame (F := Expr.Fst) .fstArg .fst (by intros; intro eq; cases eq)) t)
  | _ => contradiction

private theorem Witness.app {p f a} (w : Witness p (.App f a))
    (n : RouteNeutral a) (nv : NoVar a) :
    Witness (.fiber p) f := by
  obtain ⟨_,ρ,σ,k,_,_,fit,s,e,h,d⟩ := w
  obtain ⟨_,u,t⟩ := seeDirect fit h d
  cases u with
  | @var _ i _ _ =>
    rw [Raw.inst_var] at e
    obtain ⟨_,r⟩ := s.vars i
    rw [r] at e
    contradiction
  | freshApp =>
    change Expr.App _ (inst σ (.Var 0)) = _ at e
    obtain ⟨_,r⟩ := s.vars 0
    rw [Raw.inst_var,r] at e
    injection e with _ ea
    subst a
    exact (nv _ (.done Head.var.stop)).elim
  | app ft _ =>
    change Expr.App (inst σ _) (inst σ _) = _ at e
    injection e with ef eq
    obtain ⟨np,get⟩ := s.neutral eq n
    obtain ⟨_,a⟩ := fundamental ft k
    obtain ⟨_,dc,_,_⟩ := a fit
    refine ⟨_,_,_,_,_,_,fit,s,ef,ft,_,_,dc,?_⟩
    change Decodes _ (.Pi (inst ρ _) (inst ρ _ 1)) _ at dc
    cases dc with
    | dark r => cases r
    | step r => cases r
    | pi r i c => exact (fiberObs r _ _ _).mpr (sampledAt r i c np (get nv) t)
  | _ => contradiction

private theorem Witness.sndPair {p P a b} (w : Witness p (.Snd (.Pair P a b))) :
    Witness p b := by
  obtain ⟨_,_,σ,_,_,_,fit,s,e,h,d⟩ := w
  obtain ⟨_,u,t⟩ := seeDirect fit h d
  cases u with
  | @var _ i _ _ =>
    rw [Raw.inst_var] at e
    obtain ⟨_,r⟩ := s.vars i
    rw [r] at e
    contradiction
  | @snd _ q _ _ pt =>
    change Expr.Snd (inst σ q) = _ at e
    injection e with eq
    cases q <;> try contradiction
    case Var i =>
      obtain ⟨_,r⟩ := s.vars i
      rw [Raw.inst_var,r] at eq
      contradiction
    case Pair =>
      change Expr.Pair (inst σ _) (inst σ _) (inst σ _) = _ at eq
      injection eq with _ _ eb
      obtain ⟨_,bt,seen⟩ := (pairAt fit pt).2 t
      exact ⟨_,_,_,_,_,_,fit,s,eb,bt,seen⟩
  | _ => contradiction

private theorem Witness.second {p P a b} (w : Witness (.fiber p) (.Pair P a b)) :
    Witness p b := by
  obtain ⟨_,ρ,σ,_,_,_,fit,s,e,h,d⟩ := w
  obtain ⟨_,u,t⟩ := seeDirect fit h d
  cases u with
  | @var _ i _ _ =>
    rw [Raw.inst_var] at e
    obtain ⟨_,r⟩ := s.vars i
    rw [r] at e
    contradiction
  | pair _ c at' bt =>
    change Expr.Pair (inst σ _) (inst σ _) (inst σ _) = _ at e
    injection e with _ _ eb
    obtain ⟨_,_,dc,m⟩ := t
    obtain ⟨_,l,r⟩ := universe_iff.mp ((fundamentalConv c).agree fit)
    cases unique dc l
    change Decodes _ (.Sigma (inst ρ _) (inst ρ _ 1)) _ at r
    cases r with
    | dark z => cases z
    | step z => cases z
    | sigma z i v =>
      exact ⟨_,_,_,_,_,_,fit,s,eb,bt,useSampleAt fit z i v at' ((fiberObs z _ _ _).mp m)⟩
  | _ => contradiction

private theorem Witness.lam {p C b} (w : Witness (.fiber p) (.Lam C b)) :
    Witness p (b.subst [.Var 1]) := by
  obtain ⟨_,ρ,σ,_,_,_,fit,s,e,h,d⟩ := w
  obtain ⟨_,u,t⟩ := seeDirect fit h d
  cases u with
  | @var _ i _ _ =>
    rw [Raw.inst_var] at e
    obtain ⟨_,r⟩ := s.vars i
    rw [r] at e
    contradiction
  | lam ct bt =>
    change Expr.Lam (inst σ _) (inst σ _ 1) = _ at e
    injection e with _ eb
    subst b
    obtain ⟨_,_,dc,m⟩ := t
    change Decodes _ (.Pi (inst ρ _) (inst ρ _ 1)) _ at dc
    cases dc with
    | dark z => cases z
    | step z => cases z
    | pi z i _ =>
      have d := i test (sample z)
      rw [Raw.inst_body] at d ⊢
      have ext := Fits.cons (fit.lift (Nat.le_max_left _ _))
        (At.lift ⟨_,z,z,sample z⟩ (Nat.le_max_right _ _))
      exact ⟨_,_,_,_,_,_,ext,s.extend (x := .Var 1) (by intro h; cases h)
        (by intro h; cases h),rfl,bt,_,_,d,(fiberObs z _ _ _).mp m⟩
  | _ => contradiction


private theorem Witness.noVariable {p} (w : Witness p (.Var 0)) : False := by
  obtain ⟨_,_,_,_,_,_,fit,s,e,h,_,_,dc,m⟩ := w
  obtain ⟨_,rfl,v⟩ := asVar e
  obtain ⟨_,l⟩ := s.read fit v h
  cases unique dc l
  cases p with
  | domain | fiber =>
    obtain ⟨_,bad,_⟩ := m.1
    cases bad
  | root =>
    have a : Decodes 1 (.Id .Nat (.Var 1) (.Var 1)) numPath :=
      .id .nat unknownSelf unknownSelf
    obtain ⟨_,_,_,_,_,_,w,r,_⟩ := heads m a
    cases whnf_unique (Whnf.done (x := Expr.Id .Nat (.Var 1) (.Var 1)) (by intro _ z; cases z)) w
    cases whnf_unique (Whnf.done (x := Expr.Nat) (by intro _ z; cases z)) r

private theorem Witness.noPath {q} (w : Witness .root q) (r : RawOpen.path q) : False := by
  obtain ⟨_,_,_,k,_,_,fit,s,e,h,d⟩ := w
  have rp := s.reflectPath e r
  obtain ⟨_,_,dc,mark⟩ := d
  obtain ⟨_,a⟩ := fundamental h k
  obtain ⟨_,l,_,z⟩ := a fit
  cases unique dc l
  obtain ⟨_,_,_,_,_,rfl,t,q,_⟩ := mark
  rcases z with ⟨v,_⟩|v
  · rcases v with ⟨_,r,_⟩|v
    · exact Neutral.noPath ⟨_,t,.var⟩ r
    · exact v.2.1.noPath q
  · exact v.1.noPath rp

private theorem LoopRoute.reject {p f} (r : LoopRoute p f) : Witness p f → False := by
  induction r with
  | finish r => exact fun w => w.noPath r
  | loopVar => exact Witness.noVariable
  | slot _ ih => exact fun w => ih w.slot
  | path r _ ih => exact fun w => ih (w.path r)
  | beta _ ih => exact fun w => ih w.beta
  | fst _ ih => exact fun w => ih w.fst
  | first _ ih => exact fun w => ih w.first
  | nat c _ ih => exact fun w => ih (w.nat c)
  | sndNeutral n _ ih => exact fun w => ih (w.snd n)
  | appNeutral n v _ ih => exact fun w => ih (w.app n v)
  | snd _ ih => exact fun w => ih (w.snd ⟨_,.done (Head.j .var).stop,.j .loop⟩)
  | app _ ih =>
    exact fun w => ih (w.app ⟨_,.done (Head.j .var).stop,.j .loop⟩
      (fun _ h => by cases whnf_unique (.done (Head.j .var).stop) h))
  | sndPair _ ih => exact fun w => ih w.sndPair
  | second _ ih => exact fun w => ih w.second
  | lam _ ih => exact fun w => ih w.lam

theorem noLoopRoute {p f T} (h : HasType bare loops.raw f T) (t : FocusTest p T) :
    ¬ LoopRoute p f := by
  have s : Tracks loops.raw natLoop openLoop := by
    constructor
    · intro i
      exact ⟨i,(Raw.inst_var _ i).symm.trans (inst_openLoop (.Var i))⟩
    · intro i e
      have eq := (Raw.inst_var _ i).symm.trans (inst_openLoop (.Var i))
      rw [e] at eq
      cases eq
      rfl
    · intro i V e v
      have eq := (Raw.inst_var _ i).symm.trans (inst_openLoop (.Var i))
      rw [e] at eq
      cases eq
      exact slotCode (.direct (.var v))
  exact fun r => r.reject ⟨_,_,_,_,_,_,natFits,s,inst_openLoop f,h,t⟩

theorem loop_no_route {f} (h : HasType bare loops.raw f kGoal) :
    ¬ LoopRoute .root f := noLoopRoute h loopTest_goal

/-- The count fixes the exact iterate, even when the successor prefix
ends in a stuck slot. The residual term needs no separate typing proof. -/
theorem natRoute {p m b s q T n} (h : HasType bare loops.raw (.ElimNat m b s q) T)
    (d : FocusTest p T) (c : RouteCount q n) : ¬ LoopRoute p (iterateNat s b n) :=
  fun r => noLoopRoute h d (.nat c r)

/-- At a lambda redex the only substitution needed by this test is
of a variable tag, even when the argument is large or duplicated. -/
theorem betaRoute {p C b a T} (h : HasType bare loops.raw (.App (.Lam C b) a) T)
    (d : FocusTest p T) : ¬ LoopRoute p (b.subst [aliasTag a]) :=
  fun r => noLoopRoute h d (.beta r)

theorem freshCancel (b : Expr) : (b.shift 1 1).subst [.Var 0] = b := by
  rw [← inst_openLoop (b.shift 1 1) 1, Raw.inst_shift, Raw.inst_body]
  have env : Raw.push (.Var 0) (fun i => openLoop (i+1)) = openLoop := by
    funext i
    cases i <;> rfl
  rw [env,inst_openLoop]

theorem freshRoute {p C b T} (h : HasType bare loops.raw (fresh (.Lam C b)) T)
    (d : FocusTest p T) : ¬ LoopRoute p b := by
  change HasType bare loops.raw (.App (.Lam (C.shift 1 0) (b.shift 1 1)) (.Var 0)) T at h
  have no := betaRoute h d
  change ¬ LoopRoute p ((b.shift 1 1).subst [.Var 0]) at no
  rwa [freshCancel] at no

/-- Computations visible to a probe, with no semantic trees or typing
premises. In particular the inner point type and both points may change. -/
def ProbeRead (k : Nat) : Probe → Expr → Prop
  | .root, T => ∃ A x y B a b, Whnf bare T (.Id A x y) ∧ Whnf bare A (.Id B a b) ∧
      Whnf bare x (.Var k) ∧ path y
  | .domain i, T => ∃ A B, (Whnf bare T (.Pi A B) ∨ Whnf bare T (.Sigma A B)) ∧
      ProbeRead k i A
  | .fiber i, T => ∃ A B, (Whnf bare T (.Pi A B) ∨ Whnf bare T (.Sigma A B)) ∧
      ProbeRead k i (B.subst [.ElimEmpty .Nat .Zero])

def ProbeTrace (i : Probe) (T : Expr) := ProbeRead 0 i T

private theorem observedTrace {n T R i} (d : Decodes n T R) (t : Observed i R) :
    ProbeTrace i T := by
  induction i generalizing T R with
  | root => exact heads t d
  | domain i ih =>
    obtain ⟨A,B,w⟩ := binderHead (p := i) d (.inl t)
    refine ⟨A,B,w,?_⟩
    rcases w with w|w
    all_goals
      cases trace_code w d
      case dark l => cases l
      case step l _ => cases l
      rename_i eq a e
      exact ih a ((domainObs a _ _ _).mp t)
  | fiber i ih =>
    obtain ⟨A,B,w⟩ := binderHead (p := i) d (.inr t)
    refine ⟨A,B,w,?_⟩
    rcases w with w|w
    all_goals
      cases trace_code w d
      case dark l => cases l
      case step l _ => cases l
      rename_i eq a h
      exact ih (h test (sample a)) ((fiberObs a _ _ _).mp t)

private theorem traceObserved {n T R i} (d : Decodes n T R) (t : ProbeTrace i T) :
    Observed i R := by
  induction i generalizing T R with
  | root =>
    obtain ⟨_,_,_,_,_,_,w,v,u,p⟩ := t
    cases trace_code w d with
    | dark l => cases l
    | step l => cases l
    | id a _ yy =>
      cases trace_code v a with
      | dark l => cases l
      | step l => cases l
      | id =>
        rcases yy with ⟨ab,_⟩|bad
        · exact ⟨_,_,_,_,_,rfl,u,p,ab⟩
        · exact (bad.1.noPath p).elim
  | domain i ih =>
    obtain ⟨A,B,w|w,h⟩ := t
    all_goals
      cases trace_code w d
      case dark l => cases l
      case step l _ => cases l
      rename_i eq a e
      exact (domainObs a _ _ _).mpr (ih a h)
  | fiber i ih =>
    obtain ⟨A,B,w|w,h⟩ := t
    all_goals
      cases trace_code w d
      case dark l => cases l
      case step l _ => cases l
      rename_i eq a e
      exact (fiberObs a _ _ _).mpr (ih (e test (sample a)) h)

/-- Run the probe in the same environment as the loop test. -/
def LoopTrace (i : Probe) (T : Expr) := ProbeTrace i (inst natLoop T)

theorem FocusTest.trace {i T} (t : FocusTest i T) : LoopTrace i T := by
  obtain ⟨_,_,d,m⟩ := t
  exact observedTrace d m

theorem LoopTrace.focus {i f T} (t : LoopTrace i T) (h : HasType bare loops.raw f T) :
    FocusTest i T := by
  obtain ⟨_,u⟩ := fundamental h 1
  obtain ⟨_,d,_⟩ := u natFits
  exact ⟨_,_,d,traceObserved d t⟩

theorem LoopTrace.sampleFiber {i f A B} (h : HasType bare loops.raw f (.Pi A B))
    (t : LoopTrace i (B.subst [.ElimEmpty .Nat .Zero])) :
    FocusTest (.fiber i) (.Pi A B) := by
  apply LoopTrace.focus _ h
  unfold LoopTrace at t ⊢
  rw [Raw.inst_subst, ← Raw.inst_body] at t
  exact ⟨_,_,.inl (.done (by intro _ s; cases s)),t⟩

theorem LoopTrace.sndFiber {i f A B} (h : HasType bare loops.raw f (.Sigma A B))
    (t : LoopTrace i (B.subst [.ElimEmpty .Nat .Zero])) :
    FocusTest (.fiber i) (.Sigma A B) := by
  apply LoopTrace.focus _ h
  unfold LoopTrace at t ⊢
  rw [Raw.inst_subst, ← Raw.inst_body] at t
  exact ⟨_,_,.inr (.done (by intro _ s; cases s)),t⟩

theorem ProbeTrace.after {i T U} (h : ProbeTrace i T) (s : Step bare T U) :
    ProbeTrace i U := by
  have drop {z} (w : Whnf bare T z) : Whnf bare U z := by
    cases w with
    | done d => exact (d _ s).elim
    | more t w => cases step_unique s t; exact w
  cases i with
  | root =>
    obtain ⟨_,_,_,_,_,_,w,r⟩ := h
    exact ⟨_,_,_,_,_,_,drop w,r⟩
  | domain | fiber =>
    obtain ⟨_,_,w|w,r⟩ := h
    · exact ⟨_,_,.inl (drop w),r⟩
    · exact ⟨_,_,.inr (drop w),r⟩

private theorem mapRead {t k ρ j} (w : Whnf bare t (.Var k))
    (h : Whnf bare ((ρ : Env) k) (.Var j)) : Whnf bare (inst ρ t) (.Var j) := by
  generalize eq : Expr.Var k = z at w
  induction w with
  | done => rw [← eq,Raw.inst_var]; exact h
  | more s _ ih => exact .more (inst_step (fun _ => rfl) ρ s) (ih eq)

theorem ProbeRead.instantiate {i T k j} (t : ProbeRead k i T) (ρ : Env)
    (fix : Whnf bare (ρ k) (.Var j)) : ProbeRead j i (inst ρ T) := by
  induction i generalizing T with
  | root =>
    obtain ⟨_,_,_,_,_,_,w,v,u,_,_,p⟩ := t
    have l := mapRead u fix
    exact ⟨_,_,_,_,_,_,map_trace w ρ (by intro _ s; cases s),
      map_trace v ρ (by intro _ s; cases s),l,_,_,map_trace p ρ (by intro _ s; cases s)⟩
  | domain i ih =>
    obtain ⟨A,B,w|w,h⟩ := t
    · exact ⟨_,_,.inl (map_trace w ρ (by intro _ s; cases s)),ih h⟩
    · exact ⟨_,_,.inr (map_trace w ρ (by intro _ s; cases s)),ih h⟩
  | fiber i ih =>
    obtain ⟨A,B,w|w,h⟩ := t
    all_goals
      have r := ih h
      rw [Raw.inst_subst, ← Raw.inst_body] at r
    · exact ⟨_,_,.inl (map_trace w ρ (by intro _ s; cases s)),r⟩
    · exact ⟨_,_,.inr (map_trace w ρ (by intro _ s; cases s)),r⟩

/-- A successful computation survives any substitution fixing the loop
slot. No decoding of the generic expression is required. -/
theorem ProbeTrace.instantiate {i T} (t : ProbeTrace i T) (ρ : Env)
    (fix : ρ 0 = .Var 0) : ProbeTrace i (inst ρ T) :=
  ProbeRead.instantiate t ρ (by rw [fix]; exact .done Head.var.stop)

/-- Generic arguments are fresh even for motives with loose variables. -/
def GenericFiber (i : Probe) (B : Expr) :=
  let M := Expr.Lam .Nat (inst natLoop B 1)
  ProbeTrace i (.App M (.Var (M.looseBvars + 1)))

def GenericMotive (i : Probe) (m : Expr) :=
  let M := inst natLoop m
  ProbeTrace i (.App (.App M (.Var (M.looseBvars + 1))) (.Var (M.looseBvars + 2)))

theorem GenericFiber.specialize {i B} (h : GenericFiber i B) (a : Expr) :
    LoopTrace i (B.subst [a]) := by
  let M := Expr.Lam .Nat (inst natLoop B 1)
  let j := M.looseBvars + 1
  let ρ : Env := fun k => if k = j then inst natLoop a else .Var k
  have fix : ∀ k, k < j → ρ k = .Var k := fun k l => if_neg (Nat.ne_of_lt l)
  have same : inst ρ M = M := fixed fix M 0 ((Expr.looseBvars_sound ..).mp (by unfold j; omega))
  change ProbeTrace i (.App M (.Var j)) at h
  have t := h.instantiate ρ (fix 0 (by unfold j; omega))
  change ProbeTrace i (.App (inst ρ M) (inst ρ (.Var j))) at t
  rw [same,Raw.inst_var,show ρ j = inst natLoop a by simp [ρ]] at t
  unfold LoopTrace
  rw [Raw.inst_subst, ← Raw.inst_body]
  exact t.after .beta

theorem GenericMotive.specialize {i m} (h : GenericMotive i m) (x p : Expr) :
    LoopTrace i (.App (.App m x) p) := by
  let M := inst natLoop m
  let j := M.looseBvars + 1
  let ρ : Env := fun k => if k = j then inst natLoop x else
    if k = j+1 then inst natLoop p else .Var k
  have fix : ∀ k, k < j → ρ k = .Var k := by
    intro k l
    exact (if_neg (Nat.ne_of_lt l)).trans (if_neg (Nat.ne_of_lt (Nat.lt_succ_of_lt l)))
  have same : inst ρ M = M := fixed fix M 0 ((Expr.looseBvars_sound ..).mp (by unfold j; omega))
  change ProbeTrace i (.App (.App M (.Var j)) (.Var (j+1))) at h
  have t := h.instantiate ρ (fix 0 (by unfold j; omega))
  change ProbeTrace i (.App (.App (inst ρ M) (inst ρ (.Var j))) (inst ρ (.Var (j+1)))) at t
  rw [same,Raw.inst_var,Raw.inst_var,show ρ j = inst natLoop x from if_pos rfl,
    show ρ (j+1) = inst natLoop p from
      (if_neg (Nat.ne_of_gt (Nat.lt_succ_self j))).trans (if_pos rfl)] at t
  exact t

theorem FocusTest.nontrivial {i T n R} (t : FocusTest i T) (d : Decodes n (inst natLoop T) R) :
    R ≠ leaf (fun _ _ => True) := by
  obtain ⟨_,_,e,m⟩ := t
  cases unique e d
  rintro rfl
  exact missLeaf m

theorem noFocusSquash {i A} (t : FocusTest i (.Squash A)) : False := by
  obtain ⟨_,_,d,m⟩ := t
  change Decodes _ (.Squash _) _ at d
  cases d with
  | dark l => cases l
  | step l => cases l
  | squash => exact missLeaf m

theorem noFocusEmpty {i u} (t : FocusTest i (.Empty u)) : False := by
  obtain ⟨_,_,d,m⟩ := t
  change Decodes _ (.Empty _) _ at d
  cases d with
  | dark l => cases l
  | step l => cases l
  | empty => exact missLeaf m

theorem sigmaSampleFocus {f A B p i} (ft : HasType bare loops.raw f (.Sigma A B))
    (np : LoopNeutral p) (nv : LoopNonVar p) (t : FocusTest i (B.subst [p])) :
    FocusTest (.fiber i) (.Sigma A B) := by
  obtain ⟨_,w⟩ := fundamental ft 1
  obtain ⟨_,d,_⟩ := w natFits
  refine ⟨_,_,d,?_⟩
  change Decodes _ (.Sigma (inst natLoop A) (inst natLoop B 1)) _ at d
  cases d with
  | dark l => cases l
  | step l => cases l
  | sigma a h e => exact (fiberObs a _ _ _).mpr (sampledFiber a h e np nv t)

/-- The neutral equivalence class can contain canonical terms as well. -/
def Sampled (A a : Expr) := LoopRelated A a (.ElimEmpty .Nat .Zero)

theorem sampledNeutral {A a f} (h : HasType bare loops.raw f A)
    (n : LoopNeutral a) (v : LoopNonVar a) : Sampled A a := by
  obtain ⟨_,u⟩ := fundamental h 1
  obtain ⟨_,d,_⟩ := u natFits
  exact ⟨_,_,d,neutral d n Head.empty.neutral v testNV⟩

theorem LoopRelated.fiber {i A B a z f} (s : LoopRelated A a z)
    (h : HasType bare loops.raw f (.Pi A B) ∨ HasType bare loops.raw f (.Sigma A B))
    (t : FocusTest i (B.subst [a])) : FocusTest i (B.subst [z]) := by
  obtain ⟨_,_,d,r⟩ := s
  obtain ⟨_,_,w,m⟩ := t
  unfold FocusTest
  rw [Raw.inst_subst, ← Raw.inst_body] at w ⊢
  rcases h with h|h
  all_goals
    obtain ⟨_,u⟩ := fundamental h 1
    rcases u natFits with ⟨_,z,-⟩
    first
    | change Decodes _ (.Pi (inst natLoop A) (inst natLoop B 1)) _ at z
    | change Decodes _ (.Sigma (inst natLoop A) (inst natLoop B 1)) _ at z
    cases z
    case dark l => cases l
    case step l _ => cases l
    rename_i e a' b
    cases unique d a'
    cases unique (b _ ((stable a').leftSelf r)) w
    exact ⟨_,_,b _ ((stable a').leftSelf ((stable a').symm r)), e _ _ r ▸ m⟩

theorem sampledFocus {i A B a f} (h : HasType bare loops.raw f (.Pi A B) ∨
    HasType bare loops.raw f (.Sigma A B)) (s : Sampled A a)
    (t : FocusTest i (B.subst [a])) :
    FocusTest i (B.subst [.ElimEmpty .Nat .Zero]) := by
  exact s.fiber h t

/-- Release the target and the path with the same fresh variable.
The target need not be related to the source before the release. -/
theorem sampledJ {i A x y p H m v}
    (pt : HasType bare loops.raw p (.Id A x y))
    (j : JScope loops.raw A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v))
    (t : FocusTest i (.App (.App m y) p))
    (np : LoopNeutral p) (nv : LoopNonVar p) (s : Sampled A y) :
    FocusTest i (.App (.App m x) (.Refl A x)) := by
  obtain ⟨_,_,dc,mark⟩ := t
  obtain ⟨n,u⟩ := fundamental pt 1
  obtain ⟨_,a,_⟩ := u natFits
  change Decodes _ (.Id (inst natLoop A) (inst natLoop x) (inst natLoop y)) _ at a
  cases a with
  | dark l => cases l
  | step l => cases l
  | id da xx yy =>
    obtain ⟨_,_,e,ys⟩ := s
    cases unique da e
    let M := inst natLoop m
    let X := inst natLoop x
    let k := max M.looseBvars X.looseBvars + 1
    let wait := fun b => Expr.J .Nat b (.Var k)
    let run := fun b => Expr.J .Nat b (.Refl .Nat .Zero)
    have hd (b) : Head (wait b) := .j .var
    have non (b) : NoVar (wait b) := by
      intro l w
      cases whnf_unique (.done (hd b).stop) w
    have st := stable da
    have yz := st.trans ys (neutral da Head.empty.neutral (hd X).neutral testNV (non X))
    let b := Expr.Refl .Nat .Zero
    have eq := motive (n := n) (y := inst natLoop y) (z := wait X)
      (p := inst natLoop p) (q := wait b) j (fundamental mt) natFits
      ⟨_,.id da xx yy,by rw [st.identEq xx yz]; exact .id da xx (st.leftSelf (st.symm yz)),
        .inr ⟨np,(hd b).neutral,fun l => iff_of_false (nv l) (non b l),fun _ h => (nv _ h).elim⟩⟩
    have xr := st.symm ((st.step (x := run X) .j).mpr xx)
    have rp : path (run b) := ⟨.Nat,.Zero,.more .j (.done (by unfold b; intro _ l; cases l))⟩
    have base := motive (n := n) (y := X) (z := run X)
      (p := inst natLoop (.Refl A x)) (q := run b) j (fundamental mt) natFits
      ⟨_,.id da xx xx,by rw [st.identEq xx xr]; exact .id da xx (st.leftSelf (st.symm xr)),
        .inl ⟨xx,⟨_,_,.done (by intro _ l; cases l)⟩,rp⟩⟩
    obtain ⟨_,dl,dr⟩ := universe_iff.mp eq
    obtain ⟨_,db,de⟩ := universe_iff.mp base
    cases unique dc dl
    let ρ : Env := fun l => if l = k then b else .Var l
    have fix : ∀ l, l < k → ρ l = .Var l := fun l h => if_neg (Nat.ne_of_lt h)
    have fm : inst ρ M = M := fixed fix M 0 ((Expr.looseBvars_sound ..).mp
      (by rw [Nat.zero_add]; exact Nat.le_succ_of_le (Nat.le_max_left _ _)))
    have fx : inst ρ X = X := fixed fix X 0 ((Expr.looseBvars_sound ..).mp
      (by rw [Nat.zero_add]; exact Nat.le_succ_of_le (Nat.le_max_right _ _)))
    refine ⟨_,_,db,mapObserved (k := rank v) ρ (fix 0 (Nat.zero_lt_succ _)) dr mark ?_⟩
    change Decodes _ (.App (.App (inst ρ M) (.J .Nat (inst ρ X) (inst ρ (.Var k))))
      (.J .Nat b (inst ρ (.Var k)))) _
    rw [fm,fx,Raw.inst_var,show ρ k = b from if_pos rfl]
    exact de

theorem unshiftStep {p q : Expr} (s : Step bare (p.shift 1 0) q) :
    ∃ r, Step bare p r := by
  have h := inst_step (fun _ => rfl) (push .Zero openLoop) s
  rw [Raw.inst_shift] at h
  change Step bare (inst openLoop p) _ at h
  rw [inst_openLoop] at h
  exact ⟨_,h⟩

theorem dropVarFocus {A a : Expr} {i : Nat} {j}
    (t : FocusTest j ((A.shift (i+1+1) 0).subst [a])) :
    FocusTest j (A.shift (i+1) 0) := by
  obtain ⟨_,_,d,m⟩ := t
  rw [Raw.inst_subst,Raw.inst_shift] at d
  unfold FocusTest
  rw [Raw.inst_shift]
  exact ⟨_,_,d,m⟩

/-- A pending probe exposes a binder in the raw type itself.
The loop environment substitutes only variables and Nat, so it cannot
supply either binder or enable a new contraction. -/
theorem FocusTest.binderTrace {i T} (t : FocusTest i T) (pending : i ≠ .root) :
    ∃ A B, Whnf bare T (.Pi A B) ∨ Whnf bare T (.Sigma A B) := by
  obtain ⟨_,_,d,m⟩ := t
  have bind : ∃ A B, Whnf bare (inst natLoop T) (.Pi A B) ∨
      Whnf bare (inst natLoop T) (.Sigma A B) := by
    cases i with
    | root => contradiction
    | domain j => exact binderHead (p := j) d (.inl m)
    | fiber j => exact binderHead (p := j) d (.inr m)
  obtain ⟨_,_,h|h⟩ := bind
  all_goals
    obtain ⟨g,u,q⟩ := reflectTrace natEnv h T rfl
    cases g <;> try contradiction
    · rw [Raw.inst_var] at q
      rename_i k
      rcases natEnv k with e|⟨_,e⟩ <;> rw [e] at q <;> contradiction
    · first | exact ⟨_,_,.inl u⟩ | exact ⟨_,_,.inr u⟩

/-- Two types reach a common reduct. Intermediate types need no
sort derivation and the common reduct need not be normal. -/
inductive Joins : Expr → Expr → Prop where
  | same : Joins T T
  | left : Step bare S U → Joins U T → Joins S T
  | right : Step bare T U → Joins S U → Joins S T

theorem Joins.focus {S T i} (r : Joins S T) (h : FocusTest i S) : FocusTest i T := by
  induction r with
  | same => exact h
  | left s _ ih =>
    obtain ⟨_,_,d,m⟩ := h
    exact ih ⟨_,_,(Code.after (inst_step (fun _ => rfl) natLoop s)).mp d,m⟩
  | right s _ ih =>
    obtain ⟨_,_,d,m⟩ := ih h
    exact ⟨_,_,.step (inst_step (fun _ => rfl) natLoop s) d,m⟩

theorem Joins.ofWhnf {S T U} (l : Whnf bare S U) (r : Whnf bare T U) : Joins S T := by
  induction l with
  | done h =>
    clear h
    induction r with
    | done => exact .same
    | more s _ ih => exact .right s ih
  | more s _ ih => exact .left s (ih r)

/-- The only domain heads at which a sample can lose information.
Nat also rules out variable neutrals. -/
inductive Distinguishes (a : Expr) : Expr → Prop where
  | sort : Distinguishes a (.Sort u)
  | pi : Distinguishes a (.Pi A B)
  | sigma : Distinguishes a (.Sigma A B)
  | id : Distinguishes a (.Id A x y)
  | nat : (¬ Neutral a) → Distinguishes a .Nat

private theorem distinguishCode {n T D a} (d : Decodes n T D) (no : ¬ D [] a test) :
    ∃ z, Whnf bare T z ∧ Distinguishes a z := by
  induction d with
  | step s _ ih =>
    obtain ⟨_,w,h⟩ := ih no
    exact ⟨_,.more s w,h⟩
  | dark | unit | empty | sempty | seq | squash => exact (no trivial).elim
  | sort => exact ⟨_,.done (by intro _ s; cases s),.sort⟩
  | pi => exact ⟨_,.done (by intro _ s; cases s),.pi⟩
  | sigma => exact ⟨_,.done (by intro _ s; cases s),.sigma⟩
  | id => exact ⟨_,.done (by intro _ s; cases s),.id⟩
  | nat => exact ⟨_,.done (by intro _ s; cases s),
      .nat (fun h => no ⟨_,h.number,.dark .empty⟩)⟩

structure DistinctSample (A a : Expr) : Prop where
  apart : ¬ Sampled A a
  head : ∃ z, Whnf bare A z ∧ Distinguishes (inst natLoop a) (inst natLoop z)
  neutralVar : LoopNeutral a → ¬ LoopNonVar a

private theorem distinctCode {A a n D} (d : Decodes n (inst natLoop A) D)
    (no : ¬ Sampled A a) : DistinctSample A a := by
  obtain ⟨_,w,h⟩ := distinguishCode (a := inst natLoop a) d (fun r => no ⟨_,_,d,r⟩)
  obtain ⟨_,u,rfl⟩ := reflectTrace natEnv w A rfl
  exact ⟨no,⟨_,u,h⟩,fun n v => no ⟨_,_,d,neutral d n Head.empty.neutral v testNV⟩⟩

theorem distinctSample {A a} (h : HasType bare loops.raw a A)
    (no : ¬ Sampled A a) : DistinctSample A a := by
  obtain ⟨_,u⟩ := fundamental h 1
  obtain ⟨_,d,_⟩ := u natFits
  exact distinctCode d no

theorem distinctTarget {A x y p} (h : HasType bare loops.raw p (.Id A x y))
    (no : ¬ Sampled A y) : DistinctSample A y := by
  obtain ⟨_,u⟩ := fundamental h 1
  obtain ⟨_,d,_⟩ := u natFits
  change Decodes _ (.Id (inst natLoop A) (inst natLoop x) (inst natLoop y)) _ at d
  cases d with
  | dark l => cases l
  | step l => cases l
  | id a => exact distinctCode a no

theorem ProbeTrace.before {i T U} (s : Step bare T U) (h : ProbeTrace i U) :
    ProbeTrace i T := by
  cases i with
  | root =>
    obtain ⟨_,_,_,_,_,_,w,r⟩ := h
    exact ⟨_,_,_,_,_,_,.more s w,r⟩
  | domain | fiber =>
    obtain ⟨_,_,w|w,r⟩ := h
    · exact ⟨_,_,.inl (.more s w),r⟩
    · exact ⟨_,_,.inr (.more s w),r⟩

theorem Joins.whnf {S T z} (r : Joins S T) (w : Whnf bare S z) : Whnf bare T z := by
  induction r with
  | same => exact w
  | left s _ ih =>
    cases w with
    | done stop => exact (stop _ s).elim
    | more l t => cases step_unique s l; exact ih t
  | right s _ ih => exact .more s (ih w)

theorem Joins.instantiate {S T} (r : Joins S T) (ρ : Env) : Joins (inst ρ S) (inst ρ T) := by
  induction r with
  | same => exact .same
  | left s _ ih => exact .left (inst_step (fun _ => rfl) ρ s) ih
  | right s _ ih => exact .right (inst_step (fun _ => rfl) ρ s) ih

/-- Compare only the parts read by the probe. The two binders can even
have different constructors. At the root the point types can differ. -/
inductive ProbeMap : Probe → Expr → Expr → Prop where
  | join : Joins S T → ProbeMap i S T
  | specialize : (ρ : Env) → ρ 0 = .Var 0 → ProbeMap i S (inst ρ S)
  | trans : ProbeMap i S T → ProbeMap i T U → ProbeMap i S U
  | root : Joins x z → Joins y w →
      ProbeMap .root (.Id (.Id A a b) x y) (.Id (.Id C c d) z w)
  | domain : (S = Expr.Pi A B ∨ S = Expr.Sigma A B) →
      (T = Expr.Pi C D ∨ T = Expr.Sigma C D) →
      ProbeMap i A C → ProbeMap (.domain i) S T
  | fiber : (S = Expr.Pi A B ∨ S = Expr.Sigma A B) →
      (T = Expr.Pi C D ∨ T = Expr.Sigma C D) →
      ProbeMap i (B.subst [.ElimEmpty .Nat .Zero]) (D.subst [.ElimEmpty .Nat .Zero]) →
      ProbeMap (.fiber i) S T

private theorem binderParts {S A B C D}
    (h : S = Expr.Pi A B ∨ S = Expr.Sigma A B)
    (w : Whnf bare S (.Pi C D) ∨ Whnf bare S (.Sigma C D)) : A = C ∧ B = D := by
  rcases h with rfl|rfl <;> rcases w with w|w <;>
    cases whnf_unique (.done (by intro _ l; cases l)) w <;> exact ⟨rfl,rfl⟩

private theorem binderDone {S A B} (h : S = Expr.Pi A B ∨ S = Expr.Sigma A B) :
    Whnf bare S (.Pi A B) ∨ Whnf bare S (.Sigma A B) := by
  rcases h with rfl|rfl
  · exact .inl (.done (by intro _ l; cases l))
  · exact .inr (.done (by intro _ l; cases l))

theorem ProbeMap.trace {i S T} (p : ProbeMap i S T) (t : ProbeTrace i S) : ProbeTrace i T := by
  induction p with
  | join r =>
    induction r with
    | same => exact t
    | left s _ ih => exact ih (t.after s)
    | right s _ ih => exact ProbeTrace.before s (ih t)
  | specialize ρ fix => exact t.instantiate ρ fix
  | trans _ _ l r => exact r (l t)
  | root l r =>
    obtain ⟨_,_,_,_,_,_,w,_,u,_,_,v⟩ := t
    cases whnf_unique (.done (by intro _ s; cases s)) w
    exact ⟨_,_,_,_,_,_,.done (by intro _ s; cases s),.done (by intro _ s; cases s),
      l.whnf u,_,_,r.whnf v⟩
  | domain a b _ ih | fiber a b _ ih =>
    obtain ⟨_,_,w,h⟩ := t
    obtain ⟨rfl,rfl⟩ := binderParts a w
    exact ⟨_,_,binderDone b,ih h⟩

/-- Compare after installing the loop, before requiring any typing
of the replacement. -/
def LoopMap (i : Probe) (S T : Expr) := ProbeMap i (inst natLoop S) (inst natLoop T)

theorem Joins.loopMap {S T} (r : Joins S T) (i : Probe) : LoopMap i S T :=
  .join (r.instantiate natLoop)

theorem LoopMap.trace {i S T} (p : LoopMap i S T) (t : LoopTrace i S) : LoopTrace i T :=
  ProbeMap.trace p t

theorem LoopMap.focus {i S T f} (p : LoopMap i S T) (t : FocusTest i S)
    (h : HasType bare loops.raw f T) : FocusTest i T :=
  (p.trace t.trace).focus h

theorem ProbeRead.unique {i T k j} (t : ProbeRead k i T) (u : ProbeRead j i T) :
    k = j := by
  induction i generalizing T with
  | root =>
    obtain ⟨_,_,_,_,_,_,w,_,l,_⟩ := t
    obtain ⟨_,_,_,_,_,_,v,_,r,_⟩ := u
    cases whnf_unique w v
    exact Expr.Var.inj (whnf_unique l r)
  | domain i ih | fiber i ih =>
    obtain ⟨_,_,w,h⟩ := t
    obtain ⟨_,_,v,g⟩ := u
    rcases w with w|w <;> rcases v with v|v <;> cases whnf_unique w v <;> exact ih h g

/-- Only variables and Nat may fill the slots. Several slots may
denote the loop, so reflection records which one was read. -/
def ProbeEnv (ρ : Env) := ∀ i, ρ i = .Nat ∨ ∃ j, ρ i = .Var j

theorem ProbeEnv.reflectSlot {ρ x} (e : ProbeEnv ρ)
    (w : Whnf bare (inst ρ x) (.Var 0)) : ∃ k, ρ k = .Var 0 ∧ Whnf bare x (.Var k) := by
  obtain ⟨z,t,q⟩ := reflectTrace e w x rfl
  cases z <;> try contradiction
  rw [Raw.inst_var] at q
  exact ⟨_,q,t⟩

theorem ProbeEnv.reflectPath {ρ y} (e : ProbeEnv ρ) (w : path (inst ρ y)) : path y := by
  obtain ⟨_,_,r⟩ := w
  obtain ⟨z,t,q⟩ := reflectTrace e r y rfl
  cases z <;> try contradiction
  · rw [Raw.inst_var] at q
    rename_i k
    rcases e k with l|⟨_,l⟩ <;> rw [l] at q <;> contradiction
  · exact ⟨_,_,t⟩

theorem ProbeEnv.reflectBinder {ρ T A B} (e : ProbeEnv ρ)
    (w : Whnf bare (inst ρ T) (.Pi A B) ∨ Whnf bare (inst ρ T) (.Sigma A B)) :
    ∃ C E, (Whnf bare T (.Pi C E) ∨ Whnf bare T (.Sigma C E)) ∧
      inst ρ C = A ∧ inst ρ E 1 = B := by
  rcases w with w|w
  all_goals
    obtain ⟨z,t,q⟩ := reflectTrace e w T rfl
    cases z <;> try contradiction
    · rw [Raw.inst_var] at q
      rename_i k
      rcases e k with l|⟨_,l⟩ <;> rw [l] at q <;> contradiction
    · injection q with a b
      first | exact ⟨_,_,.inl t,a,b⟩ | exact ⟨_,_,.inr t,a,b⟩

theorem ProbeEnv.reflect {ρ i T} (e : ProbeEnv ρ) (t : ProbeTrace i (inst ρ T)) :
    ∃ k, ρ k = .Var 0 ∧ ProbeRead k i T := by
  induction i generalizing T with
  | root =>
    obtain ⟨_,_,_,_,_,_,w,v,u,p⟩ := t
    obtain ⟨_,_,_,l,rfl,rfl,rfl⟩ := reflectId e w rfl
    obtain ⟨_,_,_,r,_,_,_⟩ := reflectId e v rfl
    obtain ⟨k,q,s⟩ := e.reflectSlot u
    exact ⟨k,q,_,_,_,_,_,_,l,r,s,e.reflectPath p⟩
  | domain i ih =>
    obtain ⟨_,_,w,h⟩ := t
    obtain ⟨_,_,l,rfl,_⟩ := e.reflectBinder w
    obtain ⟨k,q,s⟩ := ih h
    exact ⟨k,q,_,_,l,s⟩
  | fiber i ih =>
    obtain ⟨_,_,w,h⟩ := t
    obtain ⟨C,E,l,_,rfl⟩ := e.reflectBinder w
    have r : ProbeTrace i (inst ρ (E.subst [.ElimEmpty .Nat .Zero])) := by
      rw [Raw.inst_subst, ← Raw.inst_body]
      exact h
    obtain ⟨k,q,s⟩ := ih r
    exact ⟨k,q,C,E,l,s⟩

/-- A variable or Nat can contribute a slot but no new redex. -/
def InertIndex (a : Expr) := inst natLoop a = .Nat ∨ ∃ k, inst natLoop a = .Var k

def IsLoopSlot (a : Expr) := inst natLoop a = .Var 0

def ReadsArgument (i : Probe) (B : Expr) :=
  let M := Expr.Lam .Nat (inst natLoop B 1)
  let j := M.looseBvars + 1
  ProbeRead j i (.App M (.Var j))

def ReadsMotive (i : Probe) (m : Expr) (pathSlot : Bool) :=
  let M := inst natLoop m
  let j := M.looseBvars + 1
  ProbeRead (if pathSlot then j+1 else j) i (.App (.App M (.Var j)) (.Var (j+1)))

theorem InertIndex.fiber {i B a} (h : InertIndex a)
    (t : LoopTrace i (B.subst [a]))
    (miss : ¬ GenericFiber i B) : IsLoopSlot a ∧ ReadsArgument i B := by
  let M := Expr.Lam .Nat (inst natLoop B 1)
  let j := M.looseBvars + 1
  let ρ : Env := fun k => if k = j then inst natLoop a else .Var k
  have e : ProbeEnv ρ := by
    intro k
    unfold ρ
    split
    · exact h
    · exact .inr ⟨_,rfl⟩
  have fix : ∀ k, k < j → ρ k = .Var k := fun _ l => if_neg (Nat.ne_of_lt l)
  have same : inst ρ M = M := fixed fix M 0 ((Expr.looseBvars_sound ..).mp
    (by rw [Nat.zero_add]; exact Nat.le_succ _))
  suffices t' : ProbeTrace i (inst ρ (.App M (.Var j))) by
    obtain ⟨k,q,r⟩ := e.reflect t'
    unfold ρ at q
    split at q
    · subst k
      exact ⟨q,r⟩
    · have hk := Expr.Var.inj q
      subst k
      exact (miss r).elim
  change ProbeTrace i (.App (inst ρ M) (inst ρ (.Var j)))
  rw [same,Raw.inst_var,show ρ j = inst natLoop a from if_pos rfl]
  unfold LoopTrace at t
  rw [Raw.inst_subst, ← Raw.inst_body] at t
  exact ProbeTrace.before .beta t

theorem InertIndex.motive {i m y p} (hy : InertIndex y) (hp : InertIndex p)
    (t : LoopTrace i (.App (.App m y) p))
    (miss : ¬ GenericMotive i m) :
    (IsLoopSlot y ∧ ReadsMotive i m false) ∨ (IsLoopSlot p ∧ ReadsMotive i m true) := by
  let M := inst natLoop m
  let j := M.looseBvars + 1
  let ρ : Env := fun k => if k = j then inst natLoop y else
    if k = j+1 then inst natLoop p else .Var k
  have e : ProbeEnv ρ := by
    intro k
    unfold ρ
    split
    · exact hy
    split
    · exact hp
    · exact .inr ⟨_,rfl⟩
  have fix : ∀ k, k < j → ρ k = .Var k := fun _ l =>
    (if_neg (Nat.ne_of_lt l)).trans (if_neg (Nat.ne_of_lt (Nat.lt_succ_of_lt l)))
  have same : inst ρ M = M := fixed fix M 0 ((Expr.looseBvars_sound ..).mp
    (by rw [Nat.zero_add]; exact Nat.le_succ _))
  suffices t' : ProbeTrace i (inst ρ (.App (.App M (.Var j)) (.Var (j+1)))) by
    obtain ⟨k,q,r⟩ := e.reflect t'
    unfold ρ at q
    split at q
    · subst k
      exact .inl ⟨q,r⟩
    split at q
    · subst k
      exact .inr ⟨q,r⟩
    · have hk := Expr.Var.inj q
      subst k
      exact (miss r).elim
  change ProbeTrace i (.App (.App (inst ρ M) (inst ρ (.Var j))) (inst ρ (.Var (j+1))))
  rw [same,Raw.inst_var,Raw.inst_var,show ρ j = inst natLoop y from if_pos rfl,
    show ρ (j+1) = inst natLoop p from
      (if_neg (Nat.ne_of_gt (Nat.lt_succ_self j))).trans (if_pos rfl)]
  exact t


/-- Heads which can either fire a forcing frame or supply a constructor
examined by a probe. A variable can supply a slot but none of these. -/
inductive ProbeHead : Expr → Prop where
  | lam : ProbeHead (.Lam A b)
  | pair : ProbeHead (.Pair T a b)
  | refl : ProbeHead (.Refl A x)
  | pack : ProbeHead (.MkSquash A x)
  | zero : ProbeHead .Zero
  | lit : ProbeHead (.NatLit n)
  | succ : ProbeHead (.Succ n)
  | pi : ProbeHead (.Pi A B)
  | sigma : ProbeHead (.Sigma A B)
  | id : ProbeHead (.Id A x y)

def Quiet (t : Expr) := ∀ z, Whnf bare t z → ¬ ProbeHead z

theorem Quiet.neutral {t} (h : Neutral t) : Quiet t := by
  obtain ⟨_,w,k⟩ := h
  intro z u q
  cases whnf_unique w u
  cases q <;> cases k

private inductive QuietFrame : Expr → Expr → Prop where
  | app : QuietFrame t (.App t a)
  | fst : QuietFrame t (.Fst t)
  | snd : QuietFrame t (.Snd t)
  | path : QuietFrame t (.J m b t)
  | packed : QuietFrame t (.ElimSquash m b t)
  | inner : QuietFrame t (.UnsquashEmpty t)
  | target : QuietFrame t (.ElimNat m b s t)

private theorem QuietFrame.next {t u v} (f : QuietFrame t u) (q : Quiet t) (s : Step bare u v) :
    ∃ r, QuietFrame r v ∧ Quiet r := by
  have step {r} (l : Step bare t r) : Quiet r := fun _ w => q _ (.more l w)
  cases f <;> cases s <;>
    first | contradiction
          | exact False.elim (q _ (.done (by intro _ c; cases c)) (by constructor))
          | exact ⟨_,by constructor,step (by assumption)⟩

private theorem QuietFrame.stop {t u z} (f : QuietFrame t u) (q : Quiet t) (w : Whnf bare u z) :
    ¬ ProbeHead z ∧ ∀ k, z ≠ .Var k := by
  induction w generalizing t with
  | done => cases f <;> exact ⟨(by intro h; cases h),by intro k h; contradiction⟩
  | more s _ ih =>
    obtain ⟨_,g,r⟩ := f.next q s
    exact ih g r

private def Back (ρ : Env) (f : Expr) :=
  (∃ g, Step bare f g) ∨ Quiet (inst ρ f) ∧ ((∃ k, f = .Var k) ∨ NoVar (inst ρ f))

private theorem Back.lift {ρ f g} (h : Back ρ f) (fr : QuietFrame (inst ρ f) (inst ρ g))
    (step : ∀ {a}, Step bare f a → ∃ b, Step bare g b) : Back ρ g := by
  rcases h with ⟨_,s⟩|⟨q,_⟩
  · exact .inl (step s)
  exact .inr ⟨fun _ w => (fr.stop q w).1,.inr (fun k w => (fr.stop q w).2 k rfl)⟩

def QuietEnv (ρ : Env) := ∀ i, Quiet (ρ i)

private theorem quietStep {ρ f t g} (e : QuietEnv ρ) (s : Step bare t g)
    (eq : inst ρ f = t) : Back ρ f := by
  have orig := s
  induction s generalizing f <;> cases f <;>
    first | exact .inr ⟨by rw [Raw.inst_var]; apply e,.inl ⟨_,rfl⟩⟩
          | injection eq
  case delta.Const => rename_i h _ _ _ _ _; cases h.1
  case rule.App => contradiction
  case appFn.App =>
    rename_i st ih x a ex ea
    exact (ih (f := x) ex st).lift .app (fun l => ⟨_,.appFn l⟩)
  case fstArg.Fst =>
    rename_i st ih x ex
    exact (ih (f := x) ex st).lift .fst (fun l => ⟨_,.fstArg l⟩)
  case sndArg.Snd =>
    rename_i st ih x ex
    exact (ih (f := x) ex st).lift .snd (fun l => ⟨_,.sndArg l⟩)
  case path.J =>
    rename_i st ih b s x eb es ex
    exact (ih (f := x) ex st).lift .path (fun l => ⟨_,.path l⟩)
  case packed.ElimSquash =>
    rename_i st ih b s x eb es ex
    exact (ih (f := x) ex st).lift .packed (fun l => ⟨_,.packed l⟩)
  case inner.UnsquashEmpty =>
    rename_i st ih x ex
    exact (ih (f := x) ex st).lift .inner (fun l => ⟨_,.inner l⟩)
  case target.ElimNat =>
    rename_i st ih m b s x em eb es ex
    exact (ih (f := x) ex st).lift .target (fun l => ⟨_,.target l⟩)
  case beta.App =>
    rename_i x _ h _
    cases x <;> try solve | contradiction
    case Var i =>
      change inst ρ (.Var i) = _ at h
      rw [Raw.inst_var] at h
      have q := e i
      rw [h] at q
      exact (q _ (.done (by intro _ c; cases c)) (by constructor)).elim
    exact .inl ⟨_,.beta⟩
  case fst.Fst =>
    rename_i x h
    cases x <;> try solve | contradiction
    case Var i =>
      change inst ρ (.Var i) = _ at h
      rw [Raw.inst_var] at h
      have q := e i
      rw [h] at q
      exact (q _ (.done (by intro _ c; cases c)) (by constructor)).elim
    exact .inl ⟨_,.fst⟩
  case snd.Snd =>
    rename_i x h
    cases x <;> try solve | contradiction
    case Var i =>
      change inst ρ (.Var i) = _ at h
      rw [Raw.inst_var] at h
      have q := e i
      rw [h] at q
      exact (q _ (.done (by intro _ c; cases c)) (by constructor)).elim
    exact .inl ⟨_,.snd⟩
  case j.J =>
    rename_i x _ _ h
    cases x <;> try solve | contradiction
    case Var i =>
      change inst ρ (.Var i) = _ at h
      rw [Raw.inst_var] at h
      have q := e i
      rw [h] at q
      exact (q _ (.done (by intro _ c; cases c)) (by constructor)).elim
    exact .inl ⟨_,.j⟩
  case squash.ElimSquash =>
    rename_i x _ _ h
    cases x <;> try solve | contradiction
    case Var i =>
      change inst ρ (.Var i) = _ at h
      rw [Raw.inst_var] at h
      have q := e i
      rw [h] at q
      exact (q _ (.done (by intro _ c; cases c)) (by constructor)).elim
    exact .inl ⟨_,.squash⟩
  case unpack.UnsquashEmpty =>
    rename_i x h
    cases x <;> try solve | contradiction
    case Var i =>
      change inst ρ (.Var i) = _ at h
      rw [Raw.inst_var] at h
      have q := e i
      rw [h] at q
      exact (q _ (.done (by intro _ c; cases c)) (by constructor)).elim
    exact .inl ⟨_,.unpack⟩
  case zero.ElimNat =>
    rename_i x _ _ _ h
    cases x <;> try solve | contradiction
    case Var i =>
      change inst ρ (.Var i) = _ at h
      rw [Raw.inst_var] at h
      have q := e i
      rw [h] at q
      exact (q _ (.done (by intro _ c; cases c)) (by constructor)).elim
    exact .inl ⟨_,.zero⟩
  case litZero.ElimNat =>
    rename_i x _ _ _ h
    cases x <;> try solve | contradiction
    case Var i =>
      change inst ρ (.Var i) = _ at h
      rw [Raw.inst_var] at h
      have q := e i
      rw [h] at q
      exact (q _ (.done (by intro _ c; cases c)) (by constructor)).elim
    injection h with r; cases r
    exact .inl ⟨_,.litZero⟩
  case succ.ElimNat =>
    rename_i x _ _ _ h
    cases x <;> try solve | contradiction
    case Var i =>
      change inst ρ (.Var i) = _ at h
      rw [Raw.inst_var] at h
      have q := e i
      rw [h] at q
      exact (q _ (.done (by intro _ c; cases c)) (by constructor)).elim
    exact .inl ⟨_,.succ⟩
  case litSucc.ElimNat =>
    rename_i x _ _ _ h
    cases x <;> try solve | contradiction
    case Var i =>
      change inst ρ (.Var i) = _ at h
      rw [Raw.inst_var] at h
      have q := e i
      rw [h] at q
      exact (q _ (.done (by intro _ c; cases c)) (by constructor)).elim
    injection h with r; cases r
    exact .inl ⟨_,.litSucc⟩

private theorem QuietEnv.back {ρ t z} (e : QuietEnv ρ) (w : Whnf bare t z)
    (vis : ProbeHead z ∨ z = .Var 0) :
    ∀ f, inst ρ f = t → ∃ g, Whnf bare f g ∧ Whnf bare (inst ρ g) z := by
  induction w with
  | done h =>
    intro f eq
    exact ⟨_,.done (fun _ s => h _ (eq ▸ inst_step (fun _ => rfl) ρ s)),eq.symm ▸ Whnf.done h⟩
  | more s w ih =>
    intro f eq
    rcases quietStep e s eq with ⟨g,k⟩|⟨q,b⟩
    · have p := inst_step (fun _ => rfl) ρ k
      rw [eq] at p
      obtain ⟨_,u,r⟩ := ih vis g (step_unique p s)
      exact ⟨_,.more k u,r⟩
    · rcases b with ⟨_,rfl⟩|nv
      · exact ⟨_,.done Head.var.stop,by rw [eq]; exact .more s w⟩
      rw [eq] at q nv
      rcases vis with h|rfl
      · exact (q _ (.more s w) h).elim
      · exact (nv _ (.more s w)).elim

private theorem traceStop {t z} (w : Whnf bare t z) : ∀ r, ¬ Step bare z r := by
  induction w with
  | done h => exact h
  | more _ _ ih => exact ih

private theorem QuietEnv.head {ρ f z} (e : QuietEnv ρ) (w : Whnf bare (inst ρ f) z)
    (h : ProbeHead z) : ∃ g, Whnf bare f g ∧ inst ρ g = z ∧ (∀ k, g ≠ .Var k) := by
  obtain ⟨g,u,v⟩ := e.back w (.inl h) f rfl
  have nv : ∀ k, g ≠ .Var k := by
    rintro k rfl
    rw [Raw.inst_var] at v
    exact e k _ v h
  refine ⟨_,u,?_,nv⟩
  cases v with
  | done => rfl
  | more s w =>
    rcases quietStep e s rfl with ⟨_,l⟩|⟨q,_⟩
    · exact (traceStop u _ l).elim
    exact (q _ (.more s w) h).elim

theorem QuietEnv.reflectSlot {ρ x} (e : QuietEnv ρ)
    (w : Whnf bare (inst ρ x) (.Var 0)) :
    ∃ k, Whnf bare (ρ k) (.Var 0) ∧ Whnf bare x (.Var k) := by
  obtain ⟨g,u,v⟩ := e.back w (.inr rfl) x rfl
  suffices ∃ k, g = .Var k by
    obtain ⟨k,rfl⟩ := this
    rw [Raw.inst_var] at v
    exact ⟨_,v,u⟩
  generalize eq : inst ρ g = a at v
  cases v with
  | done => cases g <;> first | exact ⟨_,rfl⟩ | contradiction
  | more s w =>
    rcases quietStep e s eq with ⟨_,l⟩|⟨_,b|nv⟩
    · exact (traceStop u _ l).elim
    · exact b
    rw [eq] at nv
    exact (nv _ (.more s w)).elim

private theorem QuietEnv.reflectId {ρ t A x y} (e : QuietEnv ρ)
    (w : Whnf bare (inst ρ t) (.Id A x y)) :
    ∃ B l r, Whnf bare t (.Id B l r) ∧ inst ρ B = A ∧ inst ρ l = x ∧ inst ρ r = y := by
  obtain ⟨g,u,q,nv⟩ := e.head w .id
  cases g <;> try contradiction
  · exact (nv _ rfl).elim
  · injection q with a b c
    exact ⟨_,_,_,u,a,b,c⟩

theorem QuietEnv.reflectPath {ρ y} (e : QuietEnv ρ) (w : path (inst ρ y)) : path y := by
  obtain ⟨_,_,r⟩ := w
  obtain ⟨z,t,q,nv⟩ := e.head r .refl
  cases z <;> try contradiction
  · exact (nv _ rfl).elim
  · exact ⟨_,_,t⟩

theorem QuietEnv.reflectBinder {ρ T A B} (e : QuietEnv ρ)
    (w : Whnf bare (inst ρ T) (.Pi A B) ∨ Whnf bare (inst ρ T) (.Sigma A B)) :
    ∃ C E, (Whnf bare T (.Pi C E) ∨ Whnf bare T (.Sigma C E)) ∧
      inst ρ C = A ∧ inst ρ E 1 = B := by
  rcases w with w|w
  all_goals
    obtain ⟨z,t,q,nv⟩ := e.head w (by constructor)
    cases z <;> try contradiction
    · exact (nv _ rfl).elim
    · injection q with a b
      first | exact ⟨_,_,.inl t,a,b⟩ | exact ⟨_,_,.inr t,a,b⟩

theorem QuietEnv.reflect {ρ i T} (e : QuietEnv ρ) (t : ProbeTrace i (inst ρ T)) :
    ∃ k, Whnf bare (ρ k) (.Var 0) ∧ ProbeRead k i T := by
  induction i generalizing T with
  | root =>
    obtain ⟨_,_,_,_,_,_,w,v,u,p⟩ := t
    obtain ⟨_,_,_,l,rfl,rfl,rfl⟩ := e.reflectId w
    obtain ⟨_,_,_,r,_,_,_⟩ := e.reflectId v
    obtain ⟨k,q,s⟩ := e.reflectSlot u
    exact ⟨k,q,_,_,_,_,_,_,l,r,s,e.reflectPath p⟩
  | domain i ih =>
    obtain ⟨_,_,w,h⟩ := t
    obtain ⟨_,_,l,rfl,_⟩ := e.reflectBinder w
    obtain ⟨k,q,s⟩ := ih h
    exact ⟨k,q,_,_,l,s⟩
  | fiber i ih =>
    obtain ⟨_,_,w,h⟩ := t
    obtain ⟨C,E,l,_,rfl⟩ := e.reflectBinder w
    have r : ProbeTrace i (inst ρ (E.subst [.ElimEmpty .Nat .Zero])) := by
      rw [Raw.inst_subst, ← Raw.inst_body]
      exact h
    obtain ⟨k,q,s⟩ := ih r
    exact ⟨k,q,C,E,l,s⟩

def QuietIndex (a : Expr) := Quiet (inst natLoop a)

def SuppliesLoop (a : Expr) := Whnf bare (inst natLoop a) (.Var 0)

theorem LoopNeutral.quiet {a} (n : LoopNeutral a) : QuietIndex a := Quiet.neutral n

theorem QuietIndex.classify {i B a} (h : QuietIndex a)
    (t : LoopTrace i (B.subst [a])) :
    GenericFiber i B ∨ (SuppliesLoop a ∧ ReadsArgument i B) := by
  let M := Expr.Lam .Nat (inst natLoop B 1)
  let j := M.looseBvars + 1
  let ρ : Env := fun k => if k = j then inst natLoop a else .Var k
  have e : QuietEnv ρ := by
    intro k
    unfold ρ
    split
    · exact h
    · exact Quiet.neutral Head.var.neutral
  have fix : ∀ k, k < j → ρ k = .Var k := fun _ l => if_neg (Nat.ne_of_lt l)
  have same : inst ρ M = M := fixed fix M 0 ((Expr.looseBvars_sound ..).mp
    (by rw [Nat.zero_add]; exact Nat.le_succ _))
  suffices t' : ProbeTrace i (inst ρ (.App M (.Var j))) by
    obtain ⟨k,q,r⟩ := e.reflect t'
    unfold ρ at q
    split at q
    · subst k
      exact .inr ⟨q,r⟩
    · have hk := Expr.Var.inj (whnf_unique (.done Head.var.stop) q)
      subst k
      exact .inl r
  change ProbeTrace i (.App (inst ρ M) (inst ρ (.Var j)))
  rw [same,Raw.inst_var,show ρ j = inst natLoop a from if_pos rfl]
  unfold LoopTrace at t
  rw [Raw.inst_subst, ← Raw.inst_body] at t
  exact ProbeTrace.before .beta t

theorem QuietIndex.fiber {i B a} (h : QuietIndex a)
    (t : LoopTrace i (B.subst [a]))
    (miss : ¬ GenericFiber i B) : SuppliesLoop a ∧ ReadsArgument i B := by
  exact (h.classify t).resolve_left miss

theorem QuietIndex.motive {i m y p} (hy : QuietIndex y) (hp : QuietIndex p)
    (t : LoopTrace i (.App (.App m y) p))
    (miss : ¬ GenericMotive i m) :
    (SuppliesLoop y ∧ ReadsMotive i m false) ∨ (SuppliesLoop p ∧ ReadsMotive i m true) := by
  let M := inst natLoop m
  let j := M.looseBvars + 1
  let ρ : Env := fun k => if k = j then inst natLoop y else
    if k = j+1 then inst natLoop p else .Var k
  have e : QuietEnv ρ := by
    intro k
    unfold ρ
    split
    · exact hy
    split
    · exact hp
    · exact Quiet.neutral Head.var.neutral
  have fix : ∀ k, k < j → ρ k = .Var k := fun _ l =>
    (if_neg (Nat.ne_of_lt l)).trans (if_neg (Nat.ne_of_lt (Nat.lt_succ_of_lt l)))
  have same : inst ρ M = M := fixed fix M 0 ((Expr.looseBvars_sound ..).mp
    (by rw [Nat.zero_add]; exact Nat.le_succ _))
  suffices t' : ProbeTrace i (inst ρ (.App (.App M (.Var j)) (.Var (j+1)))) by
    obtain ⟨k,q,r⟩ := e.reflect t'
    unfold ρ at q
    split at q
    · subst k
      exact .inl ⟨q,r⟩
    split at q
    · subst k
      exact .inr ⟨q,r⟩
    · have hk := Expr.Var.inj (whnf_unique (.done Head.var.stop) q)
      subst k
      exact (miss r).elim
  change ProbeTrace i (.App (.App (inst ρ M) (inst ρ (.Var j))) (inst ρ (.Var (j+1))))
  rw [same,Raw.inst_var,Raw.inst_var,show ρ j = inst natLoop y from if_pos rfl,
    show ρ (j+1) = inst natLoop p from
      (if_neg (Nat.ne_of_gt (Nat.lt_succ_self j))).trans (if_pos rfl)]
  exact t

/-- Apart from slot two, positive variables require unrelated endpoints. The right
endpoint of a probe witnesses their relatedness. -/
theorem ProbeRead.zero {i k T n R} (t : ProbeRead k i T) (d : Decodes n T R) (ne : k ≠ 2) : k = 0 := by
  induction i generalizing T R with
  | root =>
    obtain ⟨_,_,_,_,_,_,w,v,u,p⟩ := t
    cases trace_code w d with
    | dark l => cases l
    | step l => cases l
    | id a xx yy =>
      cases trace_code v a with
      | dark l => cases l
      | step l => cases l
      | id =>
        rcases yy with ⟨ab,_⟩|bad
        · cases k with
          | zero => rfl
          | succ k =>
            rcases xx with ⟨_,l,_⟩|l
            · exact ((show Neutral _ from ⟨_,u,.var⟩).noPath l).elim
            · have no := l.2.2.2 k u
              rw [if_neg (show k ≠ 1 by omega)] at no
              exact (no ab).elim
        · exact (bad.1.noPath p).elim
  | domain i ih =>
    obtain ⟨A,B,w|w,h⟩ := t
    all_goals
      cases trace_code w d
      case dark l => cases l
      case step l _ => cases l
      rename_i eq a e
      exact ih h a
  | fiber i ih =>
    obtain ⟨A,B,w|w,h⟩ := t
    all_goals
      cases trace_code w d
      case dark l => cases l
      case step l _ => cases l
      rename_i eq a e
      exact ih h (e test (sample a))

/-- The only decoded domain that rejects variable one is an
identity type whose endpoints cannot be separated. -/
def LoopIdentity (A : Expr) :=
  ∃ C x y, Whnf bare A (.Id C x y) ∧ ¬ ¬ LoopRelated C x y

private theorem rejectsVar {T n R} (d : Decodes n T R)
    (no : ¬ R [] (.Var 1) (.Var 1)) :
    ∃ C x y D, Whnf bare T (.Id C x y) ∧ Decodes n C D ∧ ¬ ¬ D [] x y := by
  induction d with
  | step s _ ih =>
    obtain ⟨_,_,_,_,w,h,r⟩ := ih no
    exact ⟨_,_,_,_,.more s w,h,r⟩
  | id a => exact ⟨_,_,_,_,.done (by intro _ s; cases s),a,fun u => no
      (.inr ⟨Head.var.neutral,Head.var.neutral,fun _ => Iff.rfl,by
        intro i w
        have hi := Expr.Var.inj (whnf_unique (.done Head.var.stop) w)
        rw [if_neg (show i ≠ 1 by omega)]
        exact u⟩)⟩
  | sort => exact (no (universe_iff.mpr ⟨_,.dark .var,.dark .var⟩)).elim
  | nat => exact (no ⟨_,.dark .var,.dark .var⟩).elim
  | pi a b =>
    apply False.elim (no _)
    intro x y r
    exact neutral (b x ((stable a).leftSelf r)) (Head.app .var).neutral (Head.app .var).neutral
      (by intro _ w; cases whnf_unique (.done (Head.app .var).stop) w)
      (by intro _ w; cases whnf_unique (.done (Head.app .var).stop) w)
  | sigma a b =>
    apply False.elim (no _)
    constructor
    · exact neutral a (Head.fst .var).neutral (Head.fst .var).neutral
        (by intro _ w; cases whnf_unique (.done (Head.fst .var).stop) w)
        (by intro _ w; cases whnf_unique (.done (Head.fst .var).stop) w)
    · exact neutral (b _ (neutral a (Head.fst .var).neutral (Head.fst .var).neutral
        (by intro _ w; cases whnf_unique (.done (Head.fst .var).stop) w)
        (by intro _ w; cases whnf_unique (.done (Head.fst .var).stop) w)))
        (Head.snd .var).neutral (Head.snd .var).neutral
        (by intro _ w; cases whnf_unique (.done (Head.snd .var).stop) w)
        (by intro _ w; cases whnf_unique (.done (Head.snd .var).stop) w)
  | _ => exact (no trivial).elim

private theorem loopIdentity {A n R} (d : Decodes n (inst natLoop A) R)
    (no : ¬ R [] (.Var 1) (.Var 1)) : LoopIdentity A := by
  obtain ⟨_,_,_,_,w,h,r⟩ := rejectsVar d no
  obtain ⟨_,_,_,t,rfl,rfl,rfl⟩ := reflectId natEnv w rfl
  exact ⟨_,_,_,t,fun u => r (fun l => u ⟨_,_,h,l⟩)⟩

theorem ReadsArgument.identity {i B f A} (r : ReadsArgument i B)
    (h : HasType bare loops.raw f (.Pi A B) ∨ HasType bare loops.raw f (.Sigma A B)) :
    LoopIdentity A := by
  let M := Expr.Lam .Nat (inst natLoop B 1)
  let k := M.looseBvars
  change ProbeRead (k+1) i (.App M (.Var (k+1))) at r
  let ρ : Env := fun i => if i = k+1 then .Var 1 else .Var i
  have fix : ∀ i, i < k+1 → ρ i = .Var i := fun i l => if_neg (Nat.ne_of_lt l)
  have same : inst ρ M = M := fixed fix M 0 ((Expr.looseBvars_sound ..).mp
    (by rw [Nat.zero_add]; exact Nat.le_succ _))
  have rp := r.instantiate ρ (j := 1) (by rw [show ρ (k+1) = .Var 1 from if_pos rfl]; exact .done Head.var.stop)
  change ProbeRead 1 i (.App (inst ρ M) (inst ρ (.Var (k+1)))) at rp
  rw [same,Raw.inst_var,show ρ (k+1) = .Var 1 from if_pos rfl] at rp
  rcases h with h|h
  all_goals
    obtain ⟨_,u⟩ := fundamental h 1
    obtain ⟨_,d,-⟩ := u natFits
    first
    | change Decodes _ (.Pi (inst natLoop A) (inst natLoop B 1)) _ at d
    | change Decodes _ (.Sigma (inst natLoop A) (inst natLoop B 1)) _ at d
    cases d
    case dark l => cases l
    case step l _ => cases l
    rename_i eq a b
    exact loopIdentity a (fun l => Nat.succ_ne_zero _ (rp.zero (.step .beta (b _ l)) (by decide)))

theorem ReadsMotive.specialize {i m side y p k} (h : ReadsMotive i m side)
    (eq : Whnf bare (if side then p else y) (.Var k)) :
    ProbeRead k i (.App (.App (inst natLoop m) y) p) := by
  let M := inst natLoop m
  let j := M.looseBvars + 1
  let ρ : Env := fun k => if k = j then y else
    if k = j+1 then p else .Var k
  have fix : ∀ k, k < j → ρ k = .Var k := by
    intro k l
    exact (if_neg (Nat.ne_of_lt l)).trans (if_neg (Nat.ne_of_lt (Nat.lt_succ_of_lt l)))
  have same : inst ρ M = M := fixed fix M 0 ((Expr.looseBvars_sound ..).mp (by unfold j; omega))
  have a : ρ j = y := if_pos rfl
  have b : ρ (j+1) = p :=
    (if_neg (Nat.ne_of_gt (Nat.lt_succ_self j))).trans (if_pos rfl)
  change ProbeRead (if side then j+1 else j) i (.App (.App M (.Var j)) (.Var (j+1))) at h
  have fixRead : Whnf bare (ρ (if side then j+1 else j)) (.Var k) := by
    cases side <;> simp only [Bool.false_eq_true, if_false, if_true, a, b] at eq ⊢ <;> exact eq
  have t := h.instantiate ρ fixRead
  change ProbeRead k i (.App (.App (inst ρ M) (inst ρ (.Var j))) (inst ρ (.Var (j+1)))) at t
  rw [same,Raw.inst_var,Raw.inst_var,a,b] at t
  exact t

private theorem ReadsMotive.reject {i m side y p n R} (h : ReadsMotive i m side)
    (eq : (if side then p else y) = Expr.Var 1)
    (d : Decodes n (.App (.App (inst natLoop m) y) p) R) : False := by
  exact Nat.succ_ne_zero _ ((h.specialize (y := y) (p := p) (k := 1)
    (by rw [eq]; exact .done Head.var.stop)).zero d (by decide))

theorem ReadsMotive.identity {i m p A x y H v} (h : ReadsMotive i m false)
    (pt : HasType bare loops.raw p (.Id A x y)) (j : JScope loops.raw A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v)) : LoopIdentity A := by
  obtain ⟨n,u⟩ := fundamental pt 1
  obtain ⟨_,d,-⟩ := u natFits
  change Decodes _ (.Id (inst natLoop A) (inst natLoop x) (inst natLoop y)) _ at d
  cases d with
  | dark l => cases l
  | step l => cases l
  | id a xx =>
    apply loopIdentity a
    intro r
    obtain ⟨_,l,_⟩ := universe_iff.mp (motive (n := n) (y := .Var 1) (z := .Var 1)
      (p := .Var 0) (q := .Var 0) j (fundamental mt) natFits
      ⟨_,.id a xx r,.id a xx r,slotZero⟩)
    exact h.reject rfl l

/-- No point of the decoded domain can be separated from the source. -/
def IndiscreteAt (A x : Expr) :=
  ∀ n D, Decodes n (inst natLoop A) D → ∀ z, D [] z z → ¬ ¬ D [] (inst natLoop x) z

theorem ReadsMotive.indiscrete {i m p A x y H v} (h : ReadsMotive i m true)
    (pt : HasType bare loops.raw p (.Id A x y)) (j : JScope loops.raw A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v)) : IndiscreteAt A x := by
  obtain ⟨n,u⟩ := fundamental pt 1
  obtain ⟨_,d,-⟩ := u natFits
  change Decodes _ (.Id (inst natLoop A) (inst natLoop x) (inst natLoop y)) _ at d
  cases d with
  | dark l => cases l
  | step l => cases l
  | id a xx =>
    intro k D e z r no
    cases unique a e
    obtain ⟨_,l,_⟩ := universe_iff.mp (motive (n := n) (y := z) (z := z)
      (p := .Var 1) (q := .Var 1) j (fundamental mt) natFits
      ⟨_,.id a xx r,.id a xx r,.inr ⟨Head.var.neutral,Head.var.neutral,
        fun _ => Iff.rfl,by
          intro i w
          have hi := Expr.Var.inj (whnf_unique (.done Head.var.stop) w)
          rw [if_neg (show i ≠ 1 by omega)]
          exact no⟩⟩)
    exact h.reject rfl l

theorem FocusTest.piDomain {probe S A B} (t : FocusTest (.domain probe) S)
    (c : TypeMatch bare loops.raw S (.Pi A B)) : FocusTest probe A := by
  obtain ⟨_,_,d,m⟩ := t
  obtain ⟨_,e⟩ := matchCode c d
  change Decodes _ (.Pi (inst natLoop A) (inst natLoop B 1)) _ at e
  cases e with
  | dark l => cases l
  | step l => cases l
  | pi a => exact ⟨_,_,a,m.2⟩

/-- The replacement need not be typable. The semantic argument alone
suffices to retest both the demanded and direct fibers. -/
theorem LoopRelated.beta {A a z i C b B} (rel : LoopRelated A a z)
    (ft : HasType bare loops.raw (.Lam C b) (.Pi A B))
    (t : FocusTest i (B.subst [a])) :
    FocusTest i (B.subst [z]) ∧
    ∃ E, Direct bare (C :: loops.raw) b E ∧ FocusTest i (E.subst [z]) := by
  obtain ⟨n,D,d,r⟩ := rel
  obtain ⟨_,u⟩ := fundamental ft 1
  obtain ⟨_,g,-⟩ := u natFits
  change Decodes _ (.Pi (inst natLoop A) (inst natLoop B 1)) _ at g
  cases g with
  | step s => cases s
  | dark l => cases l
  | pi e h eq =>
    cases unique e d
    obtain ⟨_,_,v,m⟩ := t
    rw [Raw.inst_subst, ← Raw.inst_body] at v
    cases unique (h _ ((stable d).leftSelf r)) v
    have out := h _ ((stable d).leftSelf ((stable d).symm r))
    rw [Raw.inst_body,← eq _ _ r] at out
    obtain ⟨_,w,⟨_,l⟩,_⟩ := lamFiber ft natFits
      (n := n) ⟨_,d,d,(stable d).leftSelf ((stable d).symm r)⟩ ⟨_,out⟩
    exact ⟨⟨_,_,by rw [Raw.inst_subst]; exact out,m⟩,_,w,_,_,
      by rw [Raw.inst_subst]; exact l,m⟩

/-- A mismatched annotation in the two-slot tail must itself compute
to an identity. Its endpoints denote the same unknown number. -/
def TailIdentity (C : Expr) :=
  let ρ := push (.Var 1) (push .Nat openLoop)
  ∃ U x y, Whnf bare C (.Id U x y) ∧ numbers (inst ρ x) (.Var 1) ∧
    numbers (inst ρ y) (.Var 1)

theorem freshAnnotation {i A C G b B} (ctx : loops.raw = A :: G)
    (ft : HasType bare G (.Lam C b) (.Pi A B)) (test : FocusTest i B) :
    TailIdentity C := by
  let ρ := push (.Var 1) (push .Nat openLoop)
  change Expr.Id (.Var 1) (.Var 0) (.Var 0) :: points.raw = A :: G at ctx
  injection ctx with ha hg
  subst G
  subst A
  have tail : Fits 1 points.raw ρ ρ := .cons (.cons .nil
    ⟨_,.sort (by decide),.sort (by decide),universe_iff.mpr ⟨_,.nat,.nat⟩⟩)
    ⟨_,.nat,.nat,unknownSelf⟩
  have arg : At 1 (inst ρ (.Id (.Var 1) (.Var 0) (.Var 0)))
      (inst ρ (.Id (.Var 1) (.Var 0) (.Var 0))) (.Var 0) (.Var 0) :=
    ⟨_,.id .nat unknownSelf unknownSelf,.id .nat unknownSelf unknownSelf,slotZero⟩
  obtain ⟨_,_,d,_⟩ := test
  obtain ⟨_,_,_,_,_,get⟩ := lamFiber ft tail arg ⟨_,d⟩
  obtain ⟨_,_,da,_,dc⟩ := get _ (.direct (.var (i := 0) rfl))
  rw [Raw.inst_shift] at dc
  have a : Decodes 1 (inst ρ (.Id (.Var 1) (.Var 0) (.Var 0))) numPath :=
    .id .nat unknownSelf unknownSelf
  cases unique a da
  obtain ⟨_,_,_,_,w,eq,_⟩ := idHead dc (by rintro ⟨_,h,_⟩; contradiction)
  obtain ⟨_,_,_,u,_,rfl,rfl⟩ := reflectId (ρ := ρ) (fun i => natEnv (i+1)) w rfl
  exact ⟨_,_,_,u,identEndpoints eq.symm unknownSelf unknownSelf⟩

/-- Vary the target within its interpreted class, keeping the path fixed. -/
theorem LoopRelated.retarget {i m p A x y H v z} (r : LoopRelated A y z)
    (pt : HasType bare loops.raw p (.Id A x y)) (j : JScope loops.raw A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v))
    (t : FocusTest i (.App (.App m y) p)) : FocusTest i (.App (.App m z) p) := by
  obtain ⟨n,u⟩ := fundamental pt 1
  obtain ⟨_,d,_,pp⟩ := u natFits
  change Decodes _ (.Id (inst natLoop A) (inst natLoop x) (inst natLoop y)) _ at d
  cases d with
  | dark l => cases l
  | step l => cases l
  | id a xx yy =>
    obtain ⟨_,_,e,yz⟩ := r
    cases unique a e
    have st := stable a
    obtain ⟨_,l,b⟩ := universe_iff.mp (motive (n := n) (y := inst natLoop y) (z := inst natLoop z)
      (p := inst natLoop p) (q := inst natLoop p) j (fundamental mt) natFits
      ⟨_,.id a xx yy,by rw [st.identEq xx yz]; exact .id a xx (st.leftSelf (st.symm yz)),pp⟩)
    obtain ⟨_,_,dc,g⟩ := t
    cases unique l dc
    exact ⟨_,_,b,g⟩

theorem sampleQuiet : QuietIndex (.ElimEmpty .Nat .Zero) :=
  Quiet.neutral Head.empty.neutral

theorem sampleNoLoop : ¬ SuppliesLoop (.ElimEmpty .Nat .Zero) := testNV 0

theorem ReadsMotive.branch {i m x A} (r : ReadsMotive i m false) (s : SuppliesLoop x) :
    LoopTrace i (.App (.App m x) (.Refl A x)) :=
  r.specialize (y := inst natLoop x) (p := inst natLoop (.Refl A x)) s

/-- A second environment with the same point and universe. Slot two
admits only paths at the unknown number. -/
private def tagged := push (.Var 2) (push (.Var 1) (push .Nat openLoop))

private theorem taggedFits : Fits 1 loops.raw tagged tagged := by
  have p : numPath [] (.Var 2) (.Var 2) := by
    refine .inr ⟨Head.var.neutral,Head.var.neutral,fun _ => Iff.rfl,?_⟩
    intro i w
    have hi := Expr.Var.inj (whnf_unique (.done Head.var.stop) w)
    rw [if_pos (show i = 1 by omega)]
    exact ⟨rfl,unknownSelf,unknownSelf⟩
  exact .cons (.cons (.cons .nil
    ⟨_,.sort (by decide),.sort (by decide),universe_iff.mpr ⟨_,.nat,.nat⟩⟩)
    ⟨_,.nat,.nat,unknownSelf⟩) ⟨_,.id .nat unknownSelf unknownSelf,
      .id .nat unknownSelf unknownSelf,p⟩

private theorem taggedEnv : ProbeEnv tagged := by
  intro i
  cases i with
  | zero => exact .inr ⟨_,rfl⟩
  | succ i => exact natEnv (i+1)

private theorem numHead {T n R} (d : Decodes n T R) (e : R = numTree) :
    Whnf bare T .Nat := by
  have bad : ¬ numbers .Nat .Nat := by
    rintro ⟨_,v,_⟩
    cases v with
    | dark l => cases l
    | step l => cases l
  have zz : numbers .Zero .Zero := ⟨_,.zero,.zero⟩
  induction d with
  | step s _ ih => exact .more s (ih e)
  | nat => exact .done (by intro _ s; cases s)
  | id =>
    have r : numTree [none] .Zero .Zero := zz
    rw [← e] at r
    obtain ⟨_,h,_⟩ := r
    contradiction
  | sort =>
    have r : numTree [] .Zero .Zero := zz
    rw [← e] at r
    obtain ⟨_,w,_⟩ := universe_iff.mp r
    cases w with
    | dark l => cases l
    | step l => cases l
  | pi | sigma =>
    have r : numTree [some .Nat] .Zero .Zero := zz
    rw [← e] at r
    apply False.elim (bad _)
    change numTree [none] .Nat .Nat
    rw [← e]
    exact r.1
  | _ =>
    apply False.elim (bad _)
    change numTree [] .Nat .Nat
    rw [← e]
    trivial

private theorem untagNat {A} (w : Whnf bare (inst tagged A) .Nat) :
    Whnf bare (inst natLoop A) .Nat := by
  obtain ⟨g,u,e⟩ := reflectTrace taggedEnv w A rfl
  have same : inst natLoop g = .Nat := by
    cases g <;> try contradiction
    · rw [Raw.inst_var] at e ⊢
      rename_i i
      cases i with
      | zero => contradiction
      | succ => exact e
    · rfl
  rw [← same]
  exact map_trace u _ (by rw [same]; intro _ l; cases l)

private theorem untagHead {t z} (e : inst tagged t = z) (h : Head z) :
    Head (inst natLoop t) := by
  induction h generalizing t with
  | var =>
    cases t <;> try contradiction
    rw [Raw.inst_var] at e ⊢
    rename_i k
    cases k with
    | zero => exact .var
    | succ k =>
      change Head (tagged (k+1))
      rw [e]
      exact .var
  | _ =>
    cases t <;> try contradiction
    case Var i =>
      rw [Raw.inst_var] at e
      rcases taggedEnv i with r|⟨_,r⟩ <;> rw [r] at e <;> contradiction
    all_goals
      cases e
      constructor
      try apply_assumption; rfl

private theorem untagPoint {x} (r : numbers (inst tagged x) (.Var 1)) :
    numbers (inst natLoop x) (.Var 1) := by
  obtain ⟨_,u,v⟩ := r
  cases v.unique (.dark .var)
  have nv {z} (h : Number z .unknown) : Neutral z := by
    generalize e : Num.unknown = j at h
    induction h with
    | zero | succ => cases e
    | @lit n => cases n <;> cases e
    | dark a => exact a.neutral
    | step s _ ih => exact (Neutral.after s).mpr (ih e)
  obtain ⟨_,w,h⟩ := nv u
  obtain ⟨_,l,e⟩ := reflectTrace taggedEnv w x rfl
  have a := untagHead e h
  exact ⟨_,(show Neutral _ from ⟨_,map_trace l _ a.stop,a⟩).number,.dark .var⟩

private def zeroEnv := push (.Var 0) (push .Zero (push .Nat (fun _ => .Zero)))

private theorem zeroFits : Fits 1 loops.raw zeroEnv zeroEnv := by
  have z : numbers .Zero .Zero := ⟨_,.zero,.zero⟩
  exact .cons (.cons (.cons .nil
    ⟨_,.sort (by decide),.sort (by decide),universe_iff.mpr ⟨_,.nat,.nat⟩⟩)
    ⟨_,.nat,.nat,z⟩) ⟨_,.id .nat z z,.id .nat z z,slotZero⟩

/-- A variable-headed path can only have come from the actual loop.
The point and every loose slot can be sent to zero instead. -/
private theorem pathVariableAt {A x y p k} (pt : Sound loops.raw p (.Id A x y))
    (w : Whnf bare (inst natLoop p) (.Var k)) : Whnf bare p (.Var 0) := by
  obtain ⟨g,u,e⟩ := reflectTrace natEnv w p rfl
  cases g <;> try contradiction
  rename_i i
  cases i with
  | zero => exact u
  | succ i =>
    obtain ⟨_,h⟩ := pt 1
    obtain ⟨_,d,_,v⟩ := h zeroFits
    have bad {z} (r : Whnf bare (inst zeroEnv p) z) (a : ¬ Head z)
        (b : ∀ U t, z ≠ .Refl U t) : False := by
      change Decodes _ (.Id _ _ _) _ at d
      cases d with
      | step s => cases s
      | dark l => cases l
      | id =>
        rcases v with ⟨_,⟨_,_,l⟩,_⟩|⟨⟨_,l,q⟩,_⟩
        · exact b _ _ (whnf_unique r l)
        · exact a ((whnf_unique r l).symm ▸ q)
    exfalso
    match i with
    | 0 | 1 | _+2 =>
      exact bad (map_trace u zeroEnv (by intro _ s; cases s))
        (by intro l; cases l) (by intro _ _ l; cases l)

private theorem taggedCode {n A x y p R} (d : Decodes n (inst tagged (.Id A x y)) R)
    (v : R [] (inst tagged p) (inst tagged p)) (w : Whnf bare p (.Var 0)) :
    Decodes 1 (inst natLoop (.Id A x y)) numPath := by
  change Decodes _ (.Id (inst tagged A) (inst tagged x) (inst tagged y)) _ at d
  have r : Whnf bare (inst tagged p) (.Var 2) := mapRead w (.done Head.var.stop)
  cases d with
  | step s => cases s
  | dark l => cases l
  | id a =>
    rcases v with ⟨_,l,_⟩|v
    · exact ((show Neutral _ from ⟨_,r,.var⟩).noPath l).elim
    have h := v.2.2.2 1 r
    rw [if_pos rfl] at h
    obtain ⟨eq,l,b⟩ := h
    cases eq
    have left := untagPoint l
    have right := untagPoint b
    have t : Decodes 1 (inst natLoop A) numTree := by
      have tr := untagNat (numHead a rfl)
      generalize inst natLoop A = src at tr ⊢
      generalize e : Expr.Nat = z at tr
      induction tr with
      | done => cases e; exact .nat
      | more s _ ih => exact .step s (ih e)
    change Decodes _ (.Id (inst natLoop A) (inst natLoop x) (inst natLoop y)) _
    unfold numPath
    rw [← (stable t).identEq left right]
    exact .id t ((stable t).leftSelf left) ((stable t).leftSelf right)

theorem pathVariable {A x y p k} (pt : HasType bare loops.raw p (.Id A x y))
    (w : Whnf bare (inst natLoop p) (.Var k)) : Whnf bare p (.Var 0) :=
  pathVariableAt (fundamental pt) w

/-- In addition to being an identity, the domain must decode to the
particular path tree of the loop. -/
def LoopCode (A : Expr) := ∃ n, Decodes n (inst natLoop A) numPath

private theorem soundId {A z C x y} (v : Sound loops.raw z A) (l : Whnf bare A (.Id C x y)) :
    Sound loops.raw z (.Id C x y) := by
  intro k
  obtain ⟨n,f⟩ := v k
  refine ⟨n,?_⟩
  intro ρ σ fit
  obtain ⟨_,a,b,r⟩ := f fit
  exact ⟨_,trace_code (map_trace l ρ (by intro _ u; cases u)) a,
    trace_code (map_trace l σ (by intro _ u; cases u)) b,r⟩

theorem LoopIdentity.slot {A z} (h : LoopIdentity A) (v : Sound loops.raw z A)
    (w : SuppliesLoop z) : Whnf bare z (.Var 0) ∧ LoopCode A := by
  obtain ⟨C,x,y,l,_⟩ := h
  have s := soundId v l
  have u := pathVariableAt s w
  obtain ⟨_,f⟩ := s 1
  obtain ⟨_,a,_,r⟩ := f taggedFits
  have code := taggedCode a r u
  obtain ⟨_,g⟩ := v 1
  obtain ⟨_,d,-⟩ := g natFits
  cases unique code (trace_code (map_trace l natLoop (by intro _ c; cases c)) d)
  exact ⟨u,_,d⟩

theorem LoopIdentity.target {A x y p} (h : LoopIdentity A)
    (pt : HasType bare loops.raw p (.Id A x y)) (w : SuppliesLoop y) :
    Whnf bare y (.Var 0) ∧ LoopCode A := by
  apply h.slot _ w
  intro k
  obtain ⟨n,f⟩ := fundamental pt k
  exact ⟨n,fun fit => targetAt (f fit)⟩

/-- Recover the actual code of a computed variable without assuming
that a single step of the path preserves typing. -/
theorem computedSlotFocus {i m p A x y H v k}
    (pt : HasType bare loops.raw p (.Id A x y)) (j : JScope loops.raw A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v))
    (t : FocusTest i (.App (.App m y) p)) (w : Whnf bare (inst natLoop p) (.Var k)) :
    FocusTest i (.App (.App m x) (.Refl A x)) := by
  have u := pathVariable pt w
  obtain ⟨_,h⟩ := fundamental pt 1
  obtain ⟨_,d,_,q⟩ := h taggedFits
  have code := taggedCode d q u
  have l : Whnf bare (inst natLoop p) (.Var 0) := mapRead u (.done Head.var.stop)
  have rel : numPath [] (inst natLoop p) (.Var 0) := by
    refine .inr ⟨⟨_,l,.var⟩,Head.var.neutral,?_,fun _ a => by cases whnf_unique l a⟩
    intro z
    constructor
    · intro a; cases whnf_unique l a; exact .done Head.var.stop
    · intro a; cases whnf_unique (.done Head.var.stop) a; exact l
  obtain ⟨_,dl,dr⟩ := universe_iff.mp (motive (n := 1) (y := inst natLoop y)
    (z := inst natLoop y) (p := inst natLoop p) (q := .Var 0) j (fundamental mt)
    natFits ⟨_,code,code,rel⟩)
  obtain ⟨_,_,dc,g⟩ := t
  cases unique dl dc
  exact slotTestAt (dom := i) (z := .Var 0) natFits rfl ⟨_,code⟩ j mt ⟨_,_,dr,g⟩

/-- A common reduct suffices for semantic argument replacement. -/
theorem Joins.move {x y} (j : Joins x y) :
    ∀ {R : Rel}, Stable R → R x x → R x y := by
  induction j with
  | same => intros; assumption
  | left l _ ih =>
      intro R st v
      exact (st.step l).mpr (ih st ((st.right l).mp ((st.step l).mp v)))
  | right l _ ih =>
      intro R st v
      exact (st.right l).mpr (ih st v)

theorem Joins.related {a z A} (h : Joins a z) (t : HasType bare loops.raw a A) :
    LoopRelated A a z := by
  obtain ⟨_,u⟩ := fundamental t 1
  obtain ⟨_,d,_,r⟩ := u natFits
  have s := stable d
  refine ⟨_,_,d,?_⟩
  exact Joins.move (h.instantiate natLoop) s r

/-- A generic read determines the entire success set of the specialized
probe, even if the substituted expression creates new redexes. -/
theorem ProbeRead.specialization {i T k} (t : ProbeRead k i T) (ρ : Env) :
    ProbeTrace i (inst ρ T) ↔ Whnf bare (ρ k) (.Var 0) := by
  refine ⟨?_,t.instantiate ρ⟩
  induction i generalizing T with
  | root =>
    obtain ⟨_,_,_,_,_,_,w,_,u,_⟩ := t
    rintro ⟨_,_,_,_,_,_,l,_,a,_⟩
    cases whnf_unique (map_trace w ρ (by intro _ s; cases s)) l
    have back {x} (v : Whnf bare x (.Var k)) :
        Whnf bare (inst ρ x) (.Var 0) → Whnf bare (ρ k) (.Var 0) := by
      generalize e : Expr.Var k = z at v
      induction v with
      | done => rw [← e,Raw.inst_var]; exact id
      | more s _ ih =>
        have drop {x y z} (step : Step bare x y) (w : Whnf bare x z) : Whnf bare y z := by
          cases w with
          | done stop => exact (stop _ step).elim
          | more l w => cases step_unique step l; exact w
        exact fun r => ih e (drop (inst_step (fun _ => rfl) ρ s) r)
    exact back u a
  | domain i ih | fiber i ih =>
    obtain ⟨A,B,w,h⟩ := t
    rintro ⟨_,_,l,r⟩
    apply ih h
    have eq : Whnf bare (inst ρ T) (.Pi (inst ρ A) (inst ρ B 1)) ∨
        Whnf bare (inst ρ T) (.Sigma (inst ρ A) (inst ρ B 1)) := by
      rcases w with w|w
      · exact .inl (map_trace w ρ (by intro _ s; cases s))
      · exact .inr (map_trace w ρ (by intro _ s; cases s))
    rcases eq with v|v <;> rcases l with l|l <;> cases whnf_unique v l
    all_goals first | exact r | rw [Raw.inst_subst, ← Raw.inst_body]; exact r

theorem ReadsArgument.exactly {i B} (h : ReadsArgument i B) (z : Expr) :
    LoopTrace i (B.subst [z]) ↔ SuppliesLoop z := by
  let M := Expr.Lam .Nat (inst natLoop B 1)
  let j := M.looseBvars + 1
  let ρ : Env := fun k => if k = j then inst natLoop z else .Var k
  have fix : ∀ k, k < j → ρ k = .Var k := fun _ l => if_neg (Nat.ne_of_lt l)
  have same : inst ρ M = M := fixed fix M 0 ((Expr.looseBvars_sound ..).mp (by unfold j; omega))
  change ProbeRead j i (.App M (.Var j)) at h
  have t := h.specialization ρ
  change ProbeTrace i (.App (inst ρ M) (inst ρ (.Var j))) ↔ _ at t
  rw [same,Raw.inst_var,show ρ j = inst natLoop z from if_pos rfl] at t
  unfold LoopTrace
  rw [Raw.inst_subst, ← Raw.inst_body]
  exact ⟨fun r => t.mp (.before .beta r),fun r => (t.mpr r).after .beta⟩

theorem ReadsMotive.exactly {i m} (h : ReadsMotive i m false) (z q : Expr) :
    LoopTrace i (.App (.App m z) q) ↔ SuppliesLoop z := by
  let M := inst natLoop m
  let j := M.looseBvars + 1
  let ρ : Env := fun k => if k = j then inst natLoop z else
    if k = j+1 then inst natLoop q else .Var k
  have fix : ∀ k, k < j → ρ k = .Var k := fun k l =>
    (if_neg (Nat.ne_of_lt l)).trans (if_neg (Nat.ne_of_lt (Nat.lt_succ_of_lt l)))
  have same : inst ρ M = M := fixed fix M 0 ((Expr.looseBvars_sound ..).mp (by unfold j; omega))
  have a : ρ j = inst natLoop z := if_pos rfl
  have b : ρ (j+1) = inst natLoop q :=
    (if_neg (Nat.ne_of_gt (Nat.lt_succ_self j))).trans (if_pos rfl)
  change ProbeRead j i (.App (.App M (.Var j)) (.Var (j+1))) at h
  have t := h.specialization ρ
  change ProbeTrace i (.App (.App (inst ρ M) (inst ρ (.Var j))) (inst ρ (.Var (j+1)))) ↔ _ at t
  rw [same,Raw.inst_var,Raw.inst_var,a,b] at t
  exact t

/-- Choose the direct body once, before choosing the argument, the
probe, or even a typing of the argument. -/
theorem uniformBeta {C b A B} (ft : HasType bare loops.raw (.Lam C b) (.Pi A B)) :
    ∃ E, Direct bare (C :: loops.raw) b E ∧
      ∀ z i, LoopRelated A z z →
        (LoopTrace i (B.subst [z]) ↔ LoopTrace i (E.subst [z])) ∧
        (LoopTrace i (B.subst [z]) → FocusTest i (E.subst [z])) := by
  obtain ⟨_,t,c⟩ := ft.invert
  cases t with
  | @lam _ _ _ _ U _ bt =>
    obtain ⟨E,u,c'⟩ := bt.invert
    refine ⟨E,u,?_⟩
    intro z i rel
    obtain ⟨n,_,a,zz⟩ := rel
    obtain ⟨_,_,l,r⟩ : ∃ n S, Decodes n (.Pi (inst natLoop C) (inst natLoop U 1)) S ∧
        Decodes n (.Pi (inst natLoop A) (inst natLoop B 1)) S := by
      rcases c with e|⟨_,conv⟩
      · cases e
        obtain ⟨_,f⟩ := fundamental ft 1
        obtain ⟨_,d,-⟩ := f natFits
        exact ⟨_,_,d,d⟩
      · exact ⟨_,universe_iff.mp ((fundamentalConv conv).agree natFits)⟩
    cases l with
    | dark h => cases h
    | step s => cases s
    | pi d g =>
      generalize eq : fnTree _ _ = S at r
      cases r with
      | dark h => cases h
      | step s => cases s
      | pi e j =>
        cases domain eq
        cases unique e a
        have left := g _ zz
        have right := j _ zz
        rw [Raw.inst_body, fiber eq zz] at left
        rw [Raw.inst_body] at right
        have fit := Fits.cons (natFits.lift (Nat.le_max_left 1 _))
          (At.lift (A := inst natLoop C) (B := inst natLoop C) ⟨_,d,d,zz⟩ (Nat.le_max_right 1 _))
        obtain ⟨_,out⟩ : ∃ k, Decodes k (inst (push (inst natLoop z) natLoop) E) _ := by
          rcases c' with rfl|⟨_,conv⟩
          · exact ⟨_,left⟩
          obtain ⟨_,l',r'⟩ := universe_iff.mp ((fundamentalConv conv).agree fit)
          cases unique left r'
          exact ⟨_,l'⟩
        rw [← Raw.inst_subst] at right out
        exact ⟨⟨fun h => observedTrace out (traceObserved right h),
          fun h => observedTrace right (traceObserved out h)⟩,
          fun h => ⟨_,_,out,traceObserved right h⟩⟩

theorem LoopRelated.selfRight {A a z} (h : LoopRelated A a z) : LoopRelated A z z := by
  obtain ⟨_,_,d,r⟩ := h
  exact ⟨_,_,d,(stable d).leftSelf ((stable d).symm r)⟩

/-- Passing the closed sample suffices for every raw argument. -/
theorem LoopTrace.allFibers {i} {B : Expr} (t : LoopTrace i (B.subst [.ElimEmpty .Nat .Zero]))
    (a : Expr) : LoopTrace i (B.subst [a]) := by
  rcases sampleQuiet.classify t with h|⟨w,_⟩
  · exact h.specialize a
  · exact (sampleNoLoop w).elim

private theorem annotationCode {A C G b B ρ R n} (ft : HasType bare G (.Lam C b) (.Pi A B))
    (fit : Fits 1 G ρ ρ) (code : Decodes n (inst ρ A) R) :
    ∃ k, Decodes k (inst ρ C) R := by
  obtain ⟨_,t,c⟩ := ft.invert
  cases t with
  | @lam _ _ _ _ U =>
    rcases c with e|⟨_,conv⟩
    · cases e; exact ⟨_,code⟩
    obtain ⟨_,l,r⟩ := universe_iff.mp ((fundamentalConv conv).agree fit)
    change Decodes _ (.Pi (inst ρ C) (inst ρ U 1)) _ at l
    change Decodes _ (.Pi (inst ρ A) (inst ρ B 1)) _ at r
    cases l with
    | dark h => cases h
    | step s => cases s
    | pi d =>
      generalize eq : fnTree _ _ = S at r
      cases r with
      | dark h => cases h
      | step s => cases s
      | pi e =>
        cases domain eq
        cases unique e code
        exact ⟨_,d⟩

/-- The three components of a fresh annotation compute separately.
This does not posit reduction under the identity constructor. -/
def TailForm (C : Expr) :=
  ∃ U x y, Whnf bare C (.Id U x y) ∧ Whnf bare U (.Var 1) ∧
    Whnf bare x (.Var 0) ∧ Whnf bare y (.Var 0)

theorem freshForm {A C G b B} (ctx : loops.raw = A :: G)
    (ft : HasType bare G (.Lam C b) (.Pi A B)) (h : TailIdentity C) : TailForm C := by
  change Expr.Id (.Var 1) (.Var 0) (.Var 0) :: points.raw = A :: G at ctx
  injection ctx with ha hg
  subst G
  subst A
  obtain ⟨U,x,y,w,-⟩ := h
  let ρ := push (.Var 1) (push .Nat openLoop)
  have fit : Fits 1 points.raw ρ ρ := .cons (.cons .nil
    ⟨_,.sort (by decide),.sort (by decide),universe_iff.mpr ⟨_,.nat,.nat⟩⟩)
    ⟨_,.nat,.nat,unknownSelf⟩
  obtain ⟨_,d⟩ := annotationCode ft fit (n := 1) (R := numPath)
    (.id .nat unknownSelf unknownSelf)
  have num : Whnf bare (inst ρ U) .Nat := by
    have e := trace_code (map_trace w ρ (by intro _ s; cases s)) d
    change Decodes _ (.Id (inst ρ U) (inst ρ x) (inst ρ y)) _ at e
    generalize eq : numPath = R at e
    cases e with
    | dark l => cases l
    | step l => cases l
    | id a => exact numHead a (funext fun t => congrFun eq.symm (some .Nat :: t))
  let P := Expr.Id .Nat (.Var 1) (.Var 1)
  let σ := push (.Var 0) (push P (fun _ => .Var 1))
  have pathCode : Decodes 0 P numPath := .id .nat unknownSelf unknownSelf
  have arg : numPath [] (.Var 0) (.Var 0) := slotZero
  have sf : Fits 1 points.raw σ σ := .cons (.cons .nil
    ⟨_,.sort (by decide),.sort (by decide),universe_iff.mpr ⟨_,pathCode,pathCode⟩⟩)
    ⟨_,.id .nat unknownSelf unknownSelf,.id .nat unknownSelf unknownSelf,arg⟩
  obtain ⟨k,u⟩ := annotationCode ft sf (n := 0) (R := ident numPath (.Var 0) (.Var 0))
    (.id pathCode arg arg)
  have e := trace_code (map_trace w σ (by intro _ s; cases s)) u
  change Decodes _ (.Id (inst σ U) (inst σ x) (inst σ y)) _ at e
  generalize eq : ident numPath (.Var 0) (.Var 0) = R at e
  cases e with
  | dark l => cases l
  | step l => cases l
  | id a =>
    have t : Decodes k (inst σ U) numPath := by
      rename_i D _ _
      have dom : D = numPath := funext fun t => congrFun eq.symm (some .Nat :: t)
      exact dom ▸ a
    obtain ⟨_,_,_,_,idw,_⟩ := idHead t (by rintro ⟨_,l,_⟩; contradiction)
    have ty : Whnf bare U (.Var 1) := by
      obtain ⟨g,l,q⟩ := reflectTrace (ρ := ρ) (fun i => natEnv (i+1)) num U rfl
      cases g <;> try contradiction
      · rw [Raw.inst_var] at q
        rename_i i
        match i with
        | 0 => contradiction
        | 1 => exact l
        | i+2 =>
          change openLoop i = .Nat at q
          have v : openLoop i = .Var i := by match i with | 0 | 1 | 2 | _+3 => rfl
          rw [v] at q
          contradiction
      · cases whnf_unique (map_trace l σ (by intro _ s; cases s)) idw
    have point {z} (r : numPath [] (inst σ z) (.Var 0)) : Whnf bare z (.Var 0) := by
      have v : Whnf bare (inst σ z) (.Var 0) := by
        rcases r with ⟨_,_,l⟩|r
        · exact (Head.var.neutral.noPath l).elim
        · exact (r.2.2.1 0).mpr (.done Head.var.stop)
      obtain ⟨g,l,q⟩ := reflectInert (ρ := σ) (fun i => by
        match i with
        | 0 | _+2 => exact .inr (.inl ⟨_,rfl⟩)
        | 1 => exact .inr (.inr ⟨_,_,_,rfl⟩)) v z rfl
      cases g <;> try contradiction
      rw [Raw.inst_var] at q
      rename_i i
      match i with
      | 0 => exact l
      | 1 | _+2 => cases q
    obtain ⟨l,r⟩ := identEndpoints eq.symm arg arg
    exact ⟨_,_,_,w,ty,point l,point r⟩

private theorem sourceSound {A x y p} (pt : HasType bare loops.raw p (.Id A x y)) :
    Sound loops.raw x A := by
  intro k
  obtain ⟨n,f⟩ := fundamental pt k
  refine ⟨n,?_⟩
  intro ρ σ fit
  obtain ⟨_,l,r,_⟩ := f fit
  change Decodes _ (.Id (inst ρ A) (inst ρ x) (inst ρ y)) _ at l
  change Decodes _ (.Id (inst σ A) (inst σ x) (inst σ y)) _ at r
  cases l with
  | dark h => cases h
  | step s => cases s
  | id a =>
    generalize eq : ident _ _ _ = T at r
    cases r with
    | dark h => cases h
    | step s => cases s
    | id c xx yy =>
      have d := (identEndpoints eq xx yy).1
      have dom : ∀ {D E : Tree} {i j k l}, ident D i j = ident E k l → D = E :=
        fun e => funext fun t => congrFun e (some .Nat :: t)
      cases dom eq
      exact ⟨_,a,c,d⟩

/-- At the computed loop type a source that cannot supply the loop
has just two possible semantic classes. Neither has a variable head. -/
theorem LoopIdentity.source {A x y p} (h : LoopIdentity A)
    (pt : HasType bare loops.raw p (.Id A x y)) (code : LoopCode A) (no : ¬ SuppliesLoop x) :
    LoopNonVar x ∧ (Sampled A x ∨ LoopRelated A x (.Refl .Nat .Zero)) := by
  obtain ⟨_,_,_,w,_⟩ := h
  have s := sourceSound pt
  have nv : LoopNonVar x := fun _ l =>
    no (mapRead (pathVariableAt (soundId s w) l) (.done Head.var.stop))
  refine ⟨nv,?_⟩
  obtain ⟨_,d⟩ := code
  obtain ⟨_,g⟩ := s 1
  obtain ⟨_,e,_,v⟩ := g natFits
  cases unique d e
  rcases v with ⟨r,l,_⟩|⟨n,_⟩
  · exact .inr ⟨_,_,d,.inl ⟨r,l,_,_,.done (by intro _ a; cases a)⟩⟩
  · exact .inl ⟨_,_,d,neutral d n Head.empty.neutral nv testNV⟩

/-- A quiet argument which cannot supply the observed slot can be
replaced freely. The function may itself contain arbitrary loose slots. -/
theorem ProbeTrace.replaceQuiet {i M a} (t : ProbeTrace i (.App M a))
    (q : Quiet a) (no : ¬ Whnf bare a (.Var 0)) (b : Expr) :
    ProbeTrace i (.App M b) := by
  let j := M.looseBvars + 1
  let env := fun (z : Expr) (k : Nat) => if k = j then z else Expr.Var k
  have fixedApp (z) : inst (env z) (.App M (.Var j)) = .App M z := by
    have fix : ∀ k, k < j → env z k = .Var k := fun _ l => if_neg (Nat.ne_of_lt l)
    have same : inst (env z) M = M := fixed fix M 0 ((Expr.looseBvars_sound ..).mp
      (by unfold j; omega))
    change Expr.App (inst (env z) M) (inst (env z) (.Var j)) = _
    rw [same,Raw.inst_var,show env z j = z from if_pos rfl]
  have e : QuietEnv (env a) := by
    intro k
    unfold env
    split
    · exact q
    · exact Quiet.neutral Head.var.neutral
  rw [← fixedApp a] at t
  obtain ⟨k,w,r⟩ := e.reflect t
  unfold env at w
  split at w
  · exact (no w).elim
  · cases Expr.Var.inj (whnf_unique (.done Head.var.stop) w)
    rw [← fixedApp b]
    exact ProbeTrace.instantiate r _ (if_neg (Nat.ne_of_lt (Nat.zero_lt_succ _)))

/-- Once the path is quiet and does not supply the loop, even a
constructor replacement works. No restriction on the target is needed. -/
theorem LoopTrace.replacePath {i m y p} (t : LoopTrace i (.App (.App m y) p))
    (q : QuietIndex p) (no : ¬ SuppliesLoop p) (z : Expr) :
    LoopTrace i (.App (.App m y) z) :=
  ProbeTrace.replaceQuiet (M := inst natLoop (.App m y)) t q no (inst natLoop z)

theorem LoopRelated.allPaths {i m p A x y H v z} (r : LoopRelated A y z)
    (pt : HasType bare loops.raw p (.Id A x y)) (j : JScope loops.raw A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v))
    (t : FocusTest i (.App (.App m y) p)) (n : LoopNeutral p) (nv : LoopNonVar p)
    (q : Expr) : LoopTrace i (.App (.App m z) q) :=
  (r.retarget pt j mt t).trace.replacePath n.quiet (nv 0) q

theorem LoopRelated.branchRefl {i m A x y p H v z q} (r : LoopRelated A x z)
    (pt : HasType bare loops.raw p (.Id A x y)) (j : JScope loops.raw A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v))
    (t : LoopTrace i (.App (.App m z) q)) (refl : path (inst natLoop q)) :
    LoopTrace i (.App (.App m x) (.Refl A x)) := by
  obtain ⟨n,f⟩ := fundamental pt 1
  obtain ⟨_,d,_⟩ := f natFits
  change Decodes _ (.Id (inst natLoop A) (inst natLoop x) (inst natLoop y)) _ at d
  cases d with
  | dark l => cases l
  | step l => cases l
  | id a xx yy =>
    obtain ⟨_,_,e,xz⟩ := r
    cases unique a e
    have st := stable a
    have rp : path (inst natLoop (.Refl A x)) := ⟨_,_,.done (by intro _ s; cases s)⟩
    obtain ⟨_,l,b⟩ := universe_iff.mp (motive (n := n) (y := inst natLoop x) (z := inst natLoop z)
      (p := inst natLoop (.Refl A x)) (q := inst natLoop q) j (fundamental mt) natFits
      ⟨_,.id a xx xx,by rw [st.identEq xx xz]; exact .id a xx (st.leftSelf (st.symm xz)),
        .inl ⟨xx,rp,refl⟩⟩)
    exact observedTrace l (traceObserved b t)

/-- On the source class, success on any quiet non-slot path forces
success on the actual branch. This does not require a typing of z. -/
theorem LoopRelated.branchTrace {i m A x y p H v z q} (r : LoopRelated A x z)
    (pt : HasType bare loops.raw p (.Id A x y)) (j : JScope loops.raw A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v))
    (t : LoopTrace i (.App (.App m z) q)) (quiet : QuietIndex q) (no : ¬ SuppliesLoop q) :
    LoopTrace i (.App (.App m x) (.Refl A x)) := by
  have u := t.replacePath quiet no (.Refl A x)
  exact r.branchRefl pt j mt u ⟨_,_,.done (by intro _ h; cases h)⟩

/-- The two nonsample classes of a sound index at a computed identity.
In the variable case the tagged interpretation recovers the raw slot. -/
def ReflexiveIndex (z : Expr) := path (inst natLoop z)

def SlotIndex (A z : Expr) :=
  Whnf bare z (.Var 0) ∧ SuppliesLoop z ∧ LoopCode A ∧ LoopRelated A z (.Var 0)

theorem identityClasses {A z C l r} (w : Whnf bare A (.Id C l r))
    (s : Sound loops.raw z A) :
    Sampled A z ∨ SlotIndex A z ∨
      (ReflexiveIndex z ∧ LoopRelated A z (.Refl .Nat .Zero)) := by
  obtain ⟨_,u⟩ := s 1
  obtain ⟨_,d,_,v⟩ := u natFits
  have e := trace_code (map_trace w natLoop (by intro _ h; cases h)) d
  change Decodes _ (.Id (inst natLoop C) (inst natLoop l) (inst natLoop r)) _ at e
  cases e with
  | dark h => cases h
  | step h => cases h
  | id a ll rr =>
    rcases v with ⟨rel,p,_⟩|⟨n,_⟩
    · exact .inr (.inr ⟨p,_,_,d,.inl ⟨rel,p,_,_,.done (by intro _ h; cases h)⟩⟩)
    have split : (∃ k, Whnf bare (inst natLoop z) (.Var k)) ∨ LoopNonVar z := by
      obtain ⟨_,h,t⟩ := n
      cases t with
      | var => exact .inl ⟨_,h⟩
      | _ => exact .inr (fun _ g => by cases whnf_unique h g)
    rcases split with ⟨_,h⟩|nv
    · have raw := pathVariableAt (soundId s w) h
      have slot : SuppliesLoop z := mapRead raw (.done Head.var.stop)
      obtain ⟨_,f⟩ := soundId s w 1
      obtain ⟨_,b,_,g⟩ := f taggedFits
      have code := taggedCode b g raw
      have eq := unique (.id a ll rr) code
      refine .inr (.inl ⟨raw,slot,⟨_,eq ▸ d⟩,_,_,d,.inr ⟨n,Head.var.neutral,?_,?_⟩⟩)
      · intro k
        constructor
        · intro t; cases whnf_unique slot t; exact .done Head.var.stop
        · intro t; cases whnf_unique (.done Head.var.stop) t; exact slot
      · intro k t; cases whnf_unique slot t
    · exact .inl ⟨_,_,d,neutral d n Head.empty.neutral nv testNV⟩

theorem DistinctSample.identity {A z C l r} (h : DistinctSample A z)
    (t : HasType bare loops.raw z A) (w : Whnf bare A (.Id C l r)) :
    SlotIndex A z ∨ (ReflexiveIndex z ∧ LoopRelated A z (.Refl .Nat .Zero)) :=
  (identityClasses w (fundamental t)).resolve_left h.apart

theorem LoopRelated.common {A x y z} (l : LoopRelated A x z) (r : LoopRelated A y z) :
    LoopRelated A x y := by
  obtain ⟨_,_,d,u⟩ := l
  obtain ⟨_,_,e,v⟩ := r
  cases unique d e
  exact ⟨_,_,d,(stable d).trans u ((stable d).symm v)⟩

/-- A failed J with an identity point type can only move from the
sample to either other class, or from reflexivity to the slot. -/
def IdentityCrossing (A x y : Expr) :=
  (Sampled A x ∧ (SlotIndex A y ∨ ReflexiveIndex y)) ∨
  (ReflexiveIndex x ∧ SlotIndex A y)

theorem identityCrossing {A x y p C l r} (pt : HasType bare loops.raw p (.Id A x y))
    (w : Whnf bare A (.Id C l r)) (diff : ¬ LoopRelated A x y)
    (apart : DistinctSample A y) (no : ¬ LoopTest (.Id A x y)) :
    IdentityCrossing A x y := by
  have ys : Sound loops.raw y A := by
    intro k
    obtain ⟨n,f⟩ := fundamental pt k
    exact ⟨n,fun fit => targetAt (f fit)⟩
  have tar := (identityClasses w ys).resolve_left apart.apart
  rcases identityClasses w (sourceSound pt) with s|slot|⟨p',rel⟩
  · exact .inl ⟨s,tar.imp_right And.left⟩
  · rcases tar with t|⟨t,_⟩
    · exact (diff (slot.2.2.2.common t.2.2.2)).elim
    apply False.elim
    apply no
    apply LoopTrace.focus _ pt
    exact ⟨_,_,_,_,_,_,.done (by intro _ h; cases h),
      map_trace w natLoop (by intro _ h; cases h),slot.2.1,t⟩
  · rcases tar with t|⟨_,u⟩
    · exact .inr ⟨p',t⟩
    · exact (diff (rel.common u)).elim

/-- A related target admits no successful sound path unless the
branch succeeds. A slot representative uses the tagged code, while a
sample representative permits arbitrary path replacement. -/
theorem LoopRelated.soundBranch {i m A x y p H v z q} (r : LoopRelated A x z)
    (pt : HasType bare loops.raw p (.Id A x y)) (j : JScope loops.raw A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v))
    (t : LoopTrace i (.App (.App m z) q)) (s : Sound loops.raw q (.Id A x z)) :
    LoopTrace i (.App (.App m x) (.Refl A x)) := by
  have transfer {u} (rel : LoopRelated (.Id A x z) q u) :
      FocusTest i (.App (.App m z) u) := by
    obtain ⟨n,_,d,h⟩ := rel
    obtain ⟨_,l,b⟩ := universe_iff.mp (motive (n := n) (y := inst natLoop z) (z := inst natLoop z)
      (p := inst natLoop q) (q := inst natLoop u) j (fundamental mt) natFits ⟨_,d,d,h⟩)
    exact ⟨_,_,b,traceObserved l t⟩
  rcases identityClasses (.done (by intro _ h; cases h)) s with sample|slot|⟨refl,_⟩
  · exact r.branchTrace pt j mt (transfer sample).trace sampleQuiet sampleNoLoop
  · exact FocusTest.trace (slotTestAt (dom := i) (z := .Var 0) natFits rfl slot.2.2.1
      j mt (transfer slot.2.2.2))
  · exact r.branchRefl pt j mt t refl

namespace Rebuild

/-- Compare a replacement with every typing of the original term in a
fitted environment. Only their types have to agree. In particular the
replacement need not compute to the original term. -/
structure Replay (G : Ctx) (ρ : Env) (b q S : Expr) : Prop where
  typed : HasType bare loops.raw q S
  compare : ∀ {k T}, Fits k G ρ ρ → HasType bare G b T → Agree ρ S T

namespace Replay

variable {G : Ctx} {ρ : Env} {U V x y : Expr}

theorem replace (r : Replay G ρ b q S) (h : HasType bare loops.raw x S) :
    Replay G ρ b x S := ⟨h,r.compare⟩

theorem change (r : Replay G ρ b q S) (c : TypeMatch bare loops.raw S U)
    (h : HasType bare loops.raw x U) : Replay G ρ b x U := by
  refine ⟨h,?_⟩
  intro k T fit t
  obtain ⟨_,_,d,e⟩ := r.compare fit t
  obtain ⟨_,w⟩ := matchCode c d
  exact ⟨_,_,w,e⟩

/-- A common reduct of the interpreted types suffices, even when the
original term and replacement have different outer constructors. -/
theorem direct (h : HasType bare loops.raw q S)
    (same : ∀ T, Direct bare G b T → Joins (inst natLoop S) (inst ρ T)) :
    Replay G ρ b q S := by
  refine ⟨h,?_⟩
  intro k T fit t
  obtain ⟨_,u,c⟩ := t.invert
  obtain ⟨_,f⟩ := fundamental h 1
  obtain ⟨_,d,-⟩ := f natFits
  apply Agree.right _ fit c
  refine ⟨_,_,d,?_⟩
  suffices ∀ {X Y}, Joins X Y → ∀ {n R}, Decodes n X R → ∃ j, Decodes j Y R from
    this (same _ u) d
  intro X Y j
  induction j with
  | same => exact fun d => ⟨_,d⟩
  | left s _ ih => exact fun d => ih ((Code.after s).mp d)
  | right s _ ih =>
    intro n R d
    obtain ⟨_,l⟩ := ih d
    exact ⟨_,.step s l⟩

theorem var {i D} (v : G[i]? = some D) (h : HasType bare loops.raw q S)
    (j : Joins (inst natLoop S) (inst ρ (D.shift (i+1) 0))) :
    Replay G ρ (.Var i) q S := by
  apply direct h
  intro T t
  cases t with
  | var l => rw [v] at l; cases l; exact j

theorem pair {D l r} (h : HasType bare loops.raw q S)
    (j : Joins (inst natLoop S) (inst ρ D)) : Replay G ρ (.Pair D l r) q S :=
  direct h (by intro T t; cases t; exact j)

theorem natRec {m l s p} (h : HasType bare loops.raw q S)
    (j : Joins (inst natLoop S) (inst ρ (.App m p))) :
    Replay G ρ (.ElimNat m l s p) q S :=
  direct h (by intro T t; cases t; exact j)

/-- The first projection ignores both the original pair and its fiber. -/
theorem fst (r : Replay G ρ b q (.Sigma U V)) :
    Replay G ρ (.Fst b) (.Fst q) U := by
  refine ⟨.direct (.fst r.typed),?_⟩
  intro k T fit t
  obtain ⟨_,u,c⟩ := t.invert
  cases u with
  | fst p =>
    apply Agree.right _ fit c
    obtain ⟨_,_,da,_,db⟩ := r.compare fit p
    change Decodes _ (.Sigma (inst natLoop U) (inst natLoop V 1)) _ at da
    change Decodes _ (.Sigma (inst ρ _) (inst ρ _ 1)) _ at db
    cases da with
    | step h => cases h
    | dark h => cases h
    | sigma x =>
      generalize eq : pairTree _ _ = R at db
      cases db with
      | step h => cases h
      | dark h => cases h
      | sigma y =>
        cases domain eq
        exact ⟨_,_,x,_,y⟩

theorem snd (r : Replay G ρ b q (.Sigma U V)) (e : inst ρ b = inst natLoop q) :
    Replay G ρ (.Snd b) (.Snd q) (V.subst [.Fst q]) := by
  refine ⟨.direct (.snd r.typed),?_⟩
  intro k T fit t
  obtain ⟨_,u,c⟩ := t.invert
  cases u with
  | snd p => exact (projections (r.compare fit p) r.typed e).2.right fit c

/-- The function can be replaced freely. The argument may be contracted
or expanded, with typing required only at its replacement. -/
theorem app (r : Replay G ρ b q (.Pi U V)) (xt : HasType bare loops.raw x U)
    (j : Joins (inst natLoop x) (inst ρ y)) (ordinary : ∀ p, Expr.App b y ≠ fresh p) :
    Replay G ρ (.App b y) (.App q x) (V.subst [x]) := by
  refine ⟨.direct (.app r.typed xt),?_⟩
  intro k T fit t
  obtain ⟨_,u,c⟩ := t.invert
  cases u with
  | freshApp => exact (ordinary _ rfl).elim
  | app p _ =>
    apply Agree.right _ fit c
    apply applicationRelated (r.compare fit p) xt
    intro n D d xx
    exact j.move (stable d) xx

/-- Replay J through the path typing. Equality of identity codes
relates the targets even if they are different raw terms. The new
branch need only check at the new base case. -/
theorem path {A m m' l c H v} (r : Replay G ρ b q (.Id A x y))
    (j : JScope loops.raw A x H) (mt : HasType bare H (fresh (fresh m')) (.Sort v))
    (ct : HasType bare loops.raw c (.App (.App m' x) (.Refl A x)))
    (em : inst ρ m = inst natLoop m') (pq : Joins (inst natLoop q) (inst ρ b)) :
    Replay G ρ (.J m l b) (.J m' c q) (.App (.App m' y) q) := by
  refine ⟨.direct (.j r.typed j mt ct),?_⟩
  intro k T fit t
  obtain ⟨_,u,conv⟩ := t.invert
  cases u with
  | j p _ _ _ =>
    rename_i D w z _ _ _ _ _
    apply Agree.right _ fit conv
    obtain ⟨n,_,d,_,e⟩ := r.compare fit p
    change Decodes _ (.Id (inst natLoop A) (inst natLoop x) (inst natLoop y)) _ at d
    change Decodes _ (.Id (inst ρ D) (inst ρ w) (inst ρ z)) _ at e
    cases d with
    | dark h => cases h
    | step h => cases h
    | id a xx yy =>
      generalize eq : ident _ _ _ = R at e
      cases e with
      | dark h => cases h
      | step h => cases h
      | id _ _ _ =>
        have st := stable a
        have yz := st.symm (identEndpoints eq.symm xx yy).2
        obtain ⟨_,f⟩ := fundamental r.typed 1
        obtain ⟨_,w,_,qq⟩ := f natFits
        cases unique (.id a xx yy) w
        have qp := pq.move (stable (.id a xx yy)) qq
        obtain ⟨_,left,right⟩ := universe_iff.mp (motive (n := n) (y := inst natLoop y) (z := inst ρ z)
          (p := inst natLoop q) (q := inst ρ b) j (fundamental mt) natFits
          ⟨_,.id a xx yy,by rw [st.identEq xx yz]; exact .id a xx (st.leftSelf (st.symm yz)),qp⟩)
        rw [← em] at right
        exact ⟨_,_,left,_,right⟩

end Replay

abbrev BetaReplay (C a b q S : Expr) :=
  Replay (C :: loops.raw) (push (inst natLoop a) natLoop) b q S

abbrev TailReplay (C : Expr) (G : Ctx) (b q S : Expr) :=
  Replay (C :: G) natLoop b q S

theorem Replay.beta {C B probe} (r : BetaReplay C a b q S)
    (ft : HasType bare loops.raw (.Lam C b) (.Pi A B))
    (at' : HasType bare loops.raw a A) (t : FocusTest probe (B.subst [a])) :
    FocusTest probe S := by
  obtain ⟨_,s⟩ := fundamental at' 1
  obtain ⟨_,_,d,m⟩ := t
  rw [Raw.inst_subst] at d
  obtain ⟨_,u,⟨_,l⟩,_,⟨_,fit⟩,_⟩ := lamFiber ft natFits (s natFits) ⟨_,d⟩
  obtain ⟨_,_,w,_,z⟩ := r.compare fit (.direct u)
  cases unique z l
  exact ⟨_,_,w,m⟩

theorem Replay.tail {C G B probe} (r : TailReplay C G b q S) (ctx : loops.raw = A :: G)
    (ft : HasType bare G (.Lam C b) (.Pi A B)) (t : FocusTest probe B) :
    FocusTest probe S := by
  let ρ := push (.Var 1) (push .Nat openLoop)
  change Expr.Id (.Var 1) (.Var 0) (.Var 0) :: points.raw = A :: G at ctx
  injection ctx with ha hg
  subst G
  subst A
  have env : Fits 1 points.raw ρ ρ := .cons (.cons .nil
    ⟨_,.sort (by decide),.sort (by decide),universe_iff.mpr ⟨_,.nat,.nat⟩⟩)
    ⟨_,.nat,.nat,unknownSelf⟩
  have arg : At 1 (inst ρ (.Id (.Var 1) (.Var 0) (.Var 0)))
      (inst ρ (.Id (.Var 1) (.Var 0) (.Var 0))) (.Var 0) (.Var 0) :=
    ⟨_,.id .nat unknownSelf unknownSelf,.id .nat unknownSelf unknownSelf,slotZero⟩
  obtain ⟨_,_,d,m⟩ := t
  obtain ⟨_,u,⟨_,l⟩,_,⟨_,fit⟩,_⟩ := lamFiber ft env arg ⟨_,d⟩
  obtain ⟨_,_,w,_,z⟩ := r.compare fit (.direct u)
  cases unique z l
  exact ⟨_,_,w,m⟩

end Rebuild

/-- An unknown Nat index supplies a generic test. It can be replaced
by any typed Nat, including a newly released successor. -/
theorem natIndexFocus {i m p q v}
    (mt : HasType bare (.Nat :: loops.raw) (fresh m) (.Sort v))
    (pt : HasType bare loops.raw p .Nat) (qt : HasType bare loops.raw q .Nat)
    (t : FocusTest i (.App m p))
    (h : Step bare p q ∨ Frozen (erase oneLoop) p) : FocusTest i (.App m q) := by
  obtain ⟨_,_,dc,mark⟩ := t
  have useM {x y} (r : numbers x y) :=
    (fundamental mt).type (Fits.cons (A := .Nat) (a := x) (b := y) natFits
      ⟨_,.nat,.nat,r⟩)
  have num {z} (a : HasType bare loops.raw z .Nat) :
      ∃ k, Number (inst natLoop z) k := by
    obtain ⟨_,u⟩ := fundamental a 1
    obtain ⟨_,d,_,l⟩ := u natFits
    cases unique d (show Decodes 0 (inst natLoop .Nat) numTree from .nat)
    obtain ⟨_,w,_⟩ := l
    exact ⟨_,w⟩
  obtain ⟨k,w⟩ := num pt
  rcases h with s|fr
  · have eq := useM (x := inst natLoop p) (y := inst natLoop q)
      ⟨_,w,(Number.after (inst_step (fun _ => rfl) natLoop s)).mp w⟩
    rw [Raw.inst_fresh,Raw.inst_fresh] at eq
    obtain ⟨_,dl,dr⟩ := universe_iff.mp eq
    cases unique dc dl
    exact ⟨_,_,dr,mark⟩
  have u : Number (inst natLoop p) .unknown := by
    have f := natFrozen fr
    generalize inst natLoop p = z at f w ⊢
    cases w with
    | dark a => exact .dark a
    | step s => exact (f.stuck _ s).elim
    | _ => cases f
  obtain ⟨_,z⟩ := num qt
  let M := inst natLoop m
  have eq := useM (x := inst natLoop p) (y := .Var (M.looseBvars + 1)) ⟨_,u,.dark .var⟩
  have dest := useM (x := inst natLoop q) (y := inst natLoop q) ⟨_,z,z⟩
  rw [Raw.inst_fresh,Raw.inst_fresh] at eq
  rw [Raw.inst_fresh] at dest
  obtain ⟨_,dl,dr⟩ := universe_iff.mp eq
  obtain ⟨_,db,_⟩ := universe_iff.mp dest
  cases unique dc dl
  exact ⟨_,_,db,freshMarked dr mark db⟩

/-- Literal contraction and constructor contraction both give a typed
tested return at the actual recursive application. -/
theorem natContractFocus {i m b s p q v}
    (mt : HasType bare (.Nat :: loops.raw) (fresh m) (.Sort v))
    (bt : HasType bare loops.raw b (.App m .Zero))
    (st : HasType bare loops.raw s (natStep m)) (pt : HasType bare loops.raw p .Nat)
    (t : FocusTest i (.App m p)) (step : Step bare (.ElimNat m b s p) q)
    (stop : ∀ z, ¬ Step bare p z) :
    ∃ T, HasType bare loops.raw q T ∧ FocusTest i T := by
  have lit {k y} (u : FocusTest i (.App m (.NatLit k))) (l : Number y (numeral k)) :
      ∃ n R, Decodes n (.App (inst natLoop m) y) R ∧ Observed i R := by
    obtain ⟨_,_,d,a⟩ := u
    have eq := (fundamental mt).type (Fits.cons (A := .Nat) (a := .NatLit k) (b := y) natFits
      ⟨_,.nat,.nat,⟨_,.lit,l⟩⟩)
    rw [Raw.inst_fresh,Raw.inst_fresh] at eq
    obtain ⟨_,dl,dr⟩ := universe_iff.mp eq
    cases unique d dl
    exact ⟨_,_,dr,a⟩
  cases step with
  | zero => exact ⟨_,bt,t⟩
  | litZero => exact ⟨_,bt,lit t .zero⟩
  | succ =>
    obtain ⟨_,u,_⟩ := pt.invert
    cases u with
    | succ a => exact ⟨_,applyNatStep st a (.direct (.elimNat mt bt st a)),t⟩
  | litSucc =>
    rename_i k
    have at' : HasType bare loops.raw (.NatLit k) .Nat := .direct .natLit
    exact ⟨_,applyNatStep st at' (.direct (.elimNat mt bt st at')),
      lit t (y := .Succ (.NatLit k)) (.succ .lit)⟩
  | target s => exact (stop _ s).elim


/-- Normalize the entire numeric spine, preserving the distinction
between literals and constructors. -/
inductive NumEval : Expr → Expr → Prop where
  | zero : NumEval .Zero .Zero
  | lit : NumEval (.NatLit n) (.NatLit n)
  | succ : NumEval p q → NumEval (.Succ p) (.Succ q)
  | step : Step bare p r → NumEval r q → NumEval p q

namespace NumEval

theorem after {p r q} (h : NumEval p q) (s : Step bare p r) : NumEval r q := by
  cases h with
  | step t a => cases step_unique s t; exact a
  | _ => cases s

theorem typed {p q} (h : NumEval p q) : HasType bare loops.raw q .Nat := by
  induction h with
  | zero => exact .direct .zero
  | lit => exact .direct .natLit
  | succ _ ih => exact .direct (.succ ih)
  | step _ _ ih => exact ih

theorem fixedBy {p q} (h : NumEval p q) (ρ : Env) : inst ρ q = q := by
  induction h with
  | succ _ ih => exact congrArg Expr.Succ ih
  | step _ _ ih => exact ih
  | _ => rfl

theorem exists_of_typed {p} (pt : HasType bare loops.raw p .Nat) :
    ∃ q, NumEval (inst (erase oneLoop) p) q := by
  obtain ⟨k,fit⟩ := assignedOne.fits
  obtain ⟨_,t⟩ := Raw.fundamental pt k
  obtain ⟨_,a,_,z⟩ := t fit
  cases Raw.unique a (show Raw.Decodes 0 (inst (erase oneLoop) .Nat) _ from .nat)
  obtain ⟨_,l,right⟩ := z
  clear right
  generalize inst (erase oneLoop) p = x at l ⊢
  induction l with
  | zero => exact ⟨_,.zero⟩
  | lit => exact ⟨_,.lit⟩
  | succ _ ih => obtain ⟨_,u⟩ := ih; exact ⟨_,.succ u⟩
  | step s _ ih => obtain ⟨_,u⟩ := ih; exact ⟨_,.step s u⟩

/-- The open observation agrees up to its first unknown tail. At that
point a single fresh variable can stand for the entire erased suffix. -/
private theorem sample {x i} (l : Number x i) (j : Nat) :
    ∀ {p q}, inst natLoop p = x → NumEval (inst (erase oneLoop) p) q →
      ∃ z a, Number z i ∧ inst (fun k => if k = j then a else .Var k) z = q := by
  induction l with
  | dark =>
    intro p q _ _
    exact ⟨.Var j,q,.dark .var,by rw [Raw.inst_var]; simp⟩
  | step s _ ih =>
    intro p q e h
    rcases inert_progress (ρ := natLoop) (fun k => .inr (natEnv k)) s e with ⟨r,t⟩|fr
    · have u := inst_step (fun _ => rfl) natLoop t
      rw [e] at u
      exact ih (step_unique u s) (h.after (inst_step (fun _ => rfl) (erase oneLoop) t))
    · suffices ∀ y, Frozen natLoop y → False from (this _ fr).elim
      intro y f
      induction f with
      | @slot k _ _ _ _ r => rcases natEnv k with a|⟨_,a⟩ <;> rw [a] at r <;> contradiction
      | _ => assumption
  | zero =>
    intro p q e h
    cases p <;> try contradiction
    case Var k => rw [Raw.inst_var] at e; rcases natEnv k with a|⟨_,a⟩ <;> rw [a] at e <;> contradiction
    change NumEval .Zero q at h
    cases h with
    | zero => exact ⟨.Zero,.Zero,.zero,rfl⟩
    | step t => cases t
  | @lit n =>
    intro p q e h
    cases p <;> try contradiction
    case Var k => rw [Raw.inst_var] at e; rcases natEnv k with a|⟨_,a⟩ <;> rw [a] at e <;> contradiction
    case NatLit k =>
      change Expr.NatLit k = Expr.NatLit n at e
      cases e
      change NumEval (.NatLit n) q at h
      cases h with
      | lit => exact ⟨.NatLit n,.Zero,.lit,rfl⟩
      | step t => cases t
  | succ _ ih =>
    intro p q e h
    cases p <;> try contradiction
    case Var k => rw [Raw.inst_var] at e; rcases natEnv k with a|⟨_,a⟩ <;> rw [a] at e <;> contradiction
    case Succ p =>
      change NumEval (.Succ (inst (erase oneLoop) p)) q at h
      cases h with
      | step t => cases t
      | succ v =>
        obtain ⟨z,a,u,w⟩ := ih (p := p) (Expr.Succ.inj e) v
        exact ⟨.Succ z,a,.succ u,congrArg Expr.Succ w⟩

theorem focus {p q m v i} (h : NumEval (inst (erase oneLoop) p) q)
    (mt : HasType bare (.Nat :: loops.raw) (fresh m) (.Sort v))
    (pt : HasType bare loops.raw p .Nat) (test : FocusTest i (.App m p)) :
    FocusTest i (.App m q) := by
  let M := inst natLoop m
  let j := M.looseBvars + 1
  have num {x} (t : HasType bare loops.raw x .Nat) : ∃ k, Number (inst natLoop x) k := by
    obtain ⟨_,u⟩ := fundamental t 1
    obtain ⟨_,d,_,l⟩ := u natFits
    cases unique d (show Decodes 0 (inst natLoop .Nat) numTree from .nat)
    obtain ⟨_,w,_⟩ := l
    exact ⟨_,w⟩
  have fam {x y} (r : numbers x y) : universeRel (rank v) (.App M x) (.App M y) := by
    have eq := (fundamental mt).type (Fits.cons (A := .Nat) (a := x) (b := y) natFits
      ⟨_,.nat,.nat,r⟩)
    rwa [Raw.inst_fresh,Raw.inst_fresh] at eq
  obtain ⟨_,l⟩ := num pt
  obtain ⟨z,a,u,e⟩ := sample l j rfl h
  obtain ⟨_,w⟩ := num h.typed
  obtain ⟨_,_,dc,mark⟩ := test
  obtain ⟨_,dl,dr⟩ := universe_iff.mp (fam ⟨_,l,u⟩)
  cases unique dc dl
  obtain ⟨_,db,_⟩ := universe_iff.mp (fam ⟨_,w,w⟩)
  let ρ : Env := fun k => if k = j then a else .Var k
  have fix : ∀ k, k < j → ρ k = .Var k := fun k lt => if_neg (Nat.ne_of_lt lt)
  have fm : inst ρ M = M := fixed fix M 0 ((Expr.looseBvars_sound ..).mp (by unfold j; omega))
  refine ⟨_,_,db,mapObserved (k := rank v) ρ (fix 0 (by unfold j; omega)) dr mark ?_⟩
  change Decodes _ (.App (inst ρ M) (inst ρ z)) _
  rw [fm,show inst ρ z = q from e]
  rwa [h.fixedBy] at db

end NumEval
end K1.GpdRaw
