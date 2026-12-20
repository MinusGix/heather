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

private theorem fitsOpen : Fits 1 loops.raw openLoop openLoop := by
  have u : At 1 (.Sort .zero) (.Sort .zero) (.Var 2) (.Var 2) :=
    ⟨_,.sort (by decide),.sort (by decide),universe_iff.mpr ⟨_,(.dark .var),(.dark .var)⟩⟩
  have x : At 1 (.Var 2) (.Var 2) (.Var 1) (.Var 1) :=
    ⟨_,(.dark .var),(.dark .var),trivial⟩
  have p : At 1 (.Id (.Var 2) (.Var 1) (.Var 1))
      (.Id (.Var 2) (.Var 1) (.Var 1)) (.Var 0) (.Var 0) :=
    ⟨_,.id (.dark .var) trivial,.id (.dark .var) trivial,.inr ⟨Head.var.neutral,Head.var.neutral,fun _ => Iff.rfl⟩⟩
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
  | id _ aa =>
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
  .id (.id (.dark .var) trivial) (.inl ⟨trivial,
    ⟨_,_,.done (by intro _ s; cases s)⟩,⟨_,_,.done (by intro _ s; cases s)⟩⟩)

private theorem goal_heads {n T} (l : Decodes n T goalTree) :
    ∃ A x y B a b, Whnf bare T (.Id A x y) ∧ Whnf bare A (.Id B a b) ∧
      Whnf bare x (.Var 0) ∧ path y := by
  obtain ⟨A,x,y,D,w,e,d⟩ := idHead l (by rintro ⟨_,h,_⟩; contradiction)
  have p : path (.Refl (.Var 2) (.Var 1)) := ⟨_,_,.done (by intro _ s; cases s)⟩
  obtain ⟨a,b⟩ := identEndpoints (B := pathTree) (z := .Var 0)
    (w := .Refl (.Var 2) (.Var 1)) e.symm
    (.inr ⟨Head.var.neutral,Head.var.neutral,fun _ => Iff.rfl⟩) (.inl ⟨trivial,p,p⟩)
  have dom : pathTree = D := funext fun t => congrFun e (some .Nat :: t)
  rw [← dom] at d
  obtain ⟨_,_,_,_,inner,_⟩ := idHead d (by rintro ⟨_,h,_⟩; contradiction)
  refine ⟨A,x,y,_,_,_,w,inner,?_,?_⟩
  · rcases a with ⟨_,_,h⟩|⟨_,_,h⟩
    · exact (Head.var.neutral.noPath h).elim
    · exact (h 0).mpr (.done Head.var.stop)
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
  exact goal_heads l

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
theorem no_frozen_trace_iff_exclusion {D : Signature} (ng : ∀ i, D.arity i = none) :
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

private theorem map_trace {t z} (w : Whnf bare t z) (ρ : Env)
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
  obtain ⟨T,l,r,B,a,c,w,v,u,C,y,p⟩ := goal_heads d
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
  | id a xx =>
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
      ⟨_,.id a xx,.id a xx,.inr ⟨np,qh.neutral,fun k => iff_of_false (nv k) (nq k)⟩⟩)
    obtain ⟨_,dc,dg⟩ := universe_iff.mp ((fundamentalConv c).agree fitsOpen)
    rw [inst_openLoop] at dc dg
    cases unique (goalCode 0) dg
    cases unique dc dp
    have rp : path r := ⟨_,_,.more .j (.done (by intro _ s; cases s))⟩
    obtain ⟨_,db,dr⟩ := universe_iff.mp (applyM (l := .Refl A x) (k := r)
      ⟨_,.id a xx,.id a xx,.inl ⟨xx,⟨_,_,.done (by intro _ s; cases s)⟩,rp⟩⟩)
    obtain ⟨_,s⟩ := fundamental bt 1
    obtain ⟨_,e,_,z⟩ := s fitsOpen
    rw [inst_openLoop] at e z
    cases unique db e
    exact fresh_branch (Nat.lt_succ_self _) dq dr z

end K1.GpdRaw
