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

private theorem reflectTrace {ρ : Env} (env : ∀ i, ρ i = .Nat ∨ ∃ j, ρ i = .Var j)
    {t z} (w : Whnf bare t z) :
    ∀ f, inst ρ f = t → ∃ g, Whnf bare f g ∧ inst ρ g = z := by
  induction w with
  | done h =>
    intro f e
    exact ⟨_,.done (fun _ s => h _ (e ▸ inst_step (fun _ => rfl) ρ s)),e⟩
  | more s _ ih =>
    intro f e
    rcases inert_progress (ρ := ρ) (fun i => .inr (env i)) s e with ⟨g,k⟩|b
    · have p := inst_step (fun _ => rfl) ρ k
      rw [e] at p
      obtain ⟨_,u,r⟩ := ih g (step_unique p s)
      exact ⟨_,.more k u,r⟩
    · suffices ∀ a, Frozen ρ a → False from (this _ b).elim
      intro a h
      induction h with
      | @slot i _ _ _ _ r => rcases env i with q|⟨_,q⟩ <;> rw [q] at r <;> contradiction
      | _ => assumption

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

/-- Undo the identification of the two endpoint slots and the two path
slots. Only the path argument (0) and the ambient loop (2) map to 0. -/
private theorem origins {m n R} (xx : Marked R)
    (d : Decodes n (.App (.App m (.Var 1)) (.Var 0)) R) :
    ∃ A x y B a b i, Whnf bare (fresh (fresh m)) (.Id A x y) ∧
      Whnf bare A (.Id B a b) ∧ Whnf bare x (.Var i) ∧ path y ∧ (i = 0 ∨ i = 2) := by
  obtain ⟨_,_,_,_,_,_,w,v,u,_,_,r⟩ := heads xx d
  obtain ⟨_,_,y,h,e,l,q⟩ := reflectId mergeEnv w (applyArgs m _ _)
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
    (h : Whnf bare (fresh (fresh m)) (.Id A x y))
    (k : Whnf bare A (.Id B a b)) (u : Whnf bare x (.Var i)) (r : path y)
    (e : args z p i = .Var j) (d : Decodes n (.App (.App m z) p) R) :
    j = 0 ∧ Marked R := by
  let ρ := args z p
  have w := map_trace h ρ (by intro _ s; cases s)
  rw [show ρ = args z p from rfl,applyArgs] at w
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
          · exact (l.2.2.2 i t ab).elim
      · exact (bad.1.noPath q).elim

private def natLoop := push (.Var 0) (push (.Var 1) (push .Nat openLoop))
private abbrev numTree := leaf numbers
private abbrev numPath := ident numTree (.Var 1) (.Var 1)
private theorem unknownSelf : numbers (.Var 1) (.Var 1) := ⟨_,.dark .var,.dark .var⟩

private theorem natFits : Fits 1 loops.raw natLoop natLoop := by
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

def LoopTest (T : Expr) := ∃ n R, Decodes n (inst natLoop T) R ∧ Marked R

private theorem slotTest {A x y H m v}
    (t : HasType bare loops.raw (.Var 0) (.Id A x y))
    (j : JScope loops.raw A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v))
    (c : LoopTest (.App (.App m y) (.Var 0))) :
    LoopTest (.App (.App m x) (.Refl A x)) := by
  obtain ⟨n,d⟩ := slotCode t
  change Decodes n (.Id (inst natLoop A) (inst natLoop x) (inst natLoop y)) numPath at d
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
    have useM {l r p q} (w : At n (.Id (inst natLoop A) (inst natLoop x) l)
        (.Id (inst natLoop A) (inst natLoop x) r) p q) :=
      motive (y := l) (z := r) j (fundamental mt) natFits w
    obtain ⟨_,_,dc,mark⟩ := c
    obtain ⟨_,dl,dr⟩ := universe_iff.mp (useM (l := inst natLoop y) (r := .Var 1)
      (p := .Var 0) (q := .Var 0)
      ⟨_,.id a xx yy,by rw [st.identEq xx yl]; exact .id a xx unknownSelf,slotZero⟩)
    cases unique dc dl
    obtain ⟨_,_,_,_,_,_,i,h,k,s,r,o⟩ := origins mark dr
    rcases o with rfl|rfl
    · have diff : ¬ numbers (inst natLoop x) .Zero := by
        intro e
        obtain ⟨_,l,z⟩ := st.trans (st.symm xl) e
        cases Number.unique l (.dark .var)
        cases Number.unique z .zero
      have zz : numbers .Zero .Zero := ⟨_,.zero,.zero⟩
      obtain ⟨_,dz,_⟩ := universe_iff.mp (useM (l := .Zero) (r := .Zero)
        (p := .Var 1) (q := .Var 1)
        ⟨_,.id a xx zz,.id a xx zz,.inr ⟨Head.var.neutral,Head.var.neutral,fun _ => Iff.rfl,
          fun _ _ => diff⟩⟩)
      cases (checkOrigin h k s r (j := 1) rfl dz).1
    · obtain ⟨_,db,de⟩ := universe_iff.mp (useM (l := inst natLoop x) (r := .Var 1)
        (p := inst natLoop (.Refl A x)) (q := .Refl .Nat (.Var 1))
        ⟨_,.id a xx xx,by rw [st.identEq xx xl]; exact .id a xx unknownSelf,
          .inl ⟨xx,⟨_,_,.done (by intro _ l; cases l)⟩,⟨_,_,.done (by intro _ l; cases l)⟩⟩⟩)
      exact ⟨_,_,db,(checkOrigin h k s r (j := 0) rfl de).2⟩

theorem slotBranch {T m b} (h : HasType bare loops.raw (.J m b (.Var 0)) T)
    (d : LoopTest T) : ∃ S, HasType bare loops.raw b S ∧ LoopTest S := by
  cases h with
  | direct t =>
    cases t with
    | j p j mt bt => exact ⟨_,bt,slotTest p j mt d⟩
  | change t c =>
    obtain ⟨_,_,dc,mark⟩ := d
    obtain ⟨_,dl,dr⟩ := universe_iff.mp ((fundamentalConv c).agree natFits)
    cases unique dc dr
    cases t with
    | j p j mt bt => exact ⟨_,bt,slotTest p j mt ⟨_,_,dl,mark⟩⟩

/-- Consecutive root releases followed by ordinary computation. -/
inductive SlotChain : Expr → Prop where
  | finish : path b → SlotChain b
  | slot : SlotChain b → SlotChain (.J m b (.Var 0))

theorem testedChain {f} (chain : SlotChain f) :
    ∀ {T}, HasType bare loops.raw f T → LoopTest T → False := by
  induction chain with
  | slot _ ih =>
    intro T h d
    obtain ⟨_,bt,z⟩ := slotBranch h d
    exact ih bt z
  | finish p =>
    intro T h d
    obtain ⟨_,_,dc,mark⟩ := d
    obtain ⟨_,w⟩ := fundamental h 1
    obtain ⟨_,e,_,z⟩ := w natFits
    cases unique dc e
    obtain ⟨_,_,_,_,_,rfl,t,q,_⟩ := mark
    obtain ⟨_,_,v⟩ := p
    rcases z with ⟨l,_⟩|l
    · rcases l with ⟨_,a,_⟩|l
      · exact Neutral.noPath ⟨_,t,.var⟩ a
      · exact l.2.1.noPath q
    · exact l.1.noPath ⟨_,_,map_trace v natLoop (by intro _ s; cases s)⟩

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

theorem directTest {S T} (c : TypeMatch bare loops.raw S T)
    (d : LoopTest T) : LoopTest S := by
  rcases c with rfl|⟨_,c⟩
  · exact d
  obtain ⟨_,_,dc,mark⟩ := d
  obtain ⟨_,dl,dr⟩ := universe_iff.mp ((fundamentalConv c).agree natFits)
  cases unique dc dr
  exact ⟨_,_,dl,mark⟩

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

private theorem freshMarked {M z n R k S}
    (d : Decodes n (.App M (.Var (M.looseBvars + 1))) R) (mark : Marked R)
    (e : Decodes k (.App M z) S) : Marked S := by
  let i := M.looseBvars + 1
  let ρ : Env := fun j => if j = i then z else .Var j
  have fix : ∀ j, j < i → ρ j = .Var j := fun j h => if_neg (Nat.ne_of_lt h)
  have same : inst ρ M = M := fixed fix M 0 ((Expr.looseBvars_sound ..).mp (by unfold i; omega))
  apply mapMarked ρ (fix 0 (by unfold i; omega)) d mark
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

private theorem natBase {m p v T}
    (mt : HasType bare (.Nat :: loops.raw) (fresh m) (.Sort v))
    (c : TypeMatch bare loops.raw (.App m p) T) (d : LoopTest T)
    (u : Number (inst natLoop p) .unknown ∨ Number (inst natLoop p) .base) :
    LoopTest (.App m .Zero) := by
  obtain ⟨_,_,dc,mark⟩ := directTest c d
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

theorem testedNat {T m b s p} (h : HasType bare loops.raw (.ElimNat m b s p) T)
    (d : LoopTest T) : LoopSuccessor p ∨
    (HasType bare loops.raw b (.App m .Zero) ∧ LoopTest (.App m .Zero)) := by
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
private theorem testedJ {A x y H m p v T}
    (pt : HasType bare loops.raw p (.Id A x y))
    (j : JScope loops.raw A x H)
    (mt : HasType bare H (fresh (fresh m)) (.Sort v))
    (c : TypeMatch bare loops.raw (.App (.App m y) p) T)
    (d : LoopTest T) :
    LoopTest (.App (.App m x) (.Refl A x)) ∨
    (Neutral (inst natLoop p) ∧ (LoopNonVar p → LoopRelated A x y →
      LoopTest (.App (.App m x) (.Refl A x)))) := by
  obtain ⟨_,_,dc,mark⟩ := directTest c d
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
    refine ⟨_,_,db,mapMarked (k := rank v) ρ (fix 0 (by unfold i; omega)) dr mark ?_⟩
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
  have env (i) : natLoop i = .Nat ∨ ∃ j, natLoop i = .Var j := by
    match i with
    | 2 => exact .inl rfl
    | 0 | 1 => exact .inr ⟨_,rfl⟩
    | i+3 => exact .inr ⟨i,show openLoop i = .Var i from by match i with | 0 | 1 | 2 | _+3 => rfl⟩
  obtain ⟨_,_,dt,mark⟩ := d
  obtain ⟨_,_,_,_,_,_,w,v,_⟩ := heads mark dt
  obtain ⟨_,_,_,u,e,_⟩ := reflectId env w rfl
  obtain ⟨_,_,_,l,_⟩ := reflectId env v e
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
theorem testedHead {T f} (h : HasType bare loops.raw f T) (d : LoopTest T)
    (w : Frozen (erase oneLoop) f) : Head f := by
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
  obtain ⟨_,r,k⟩ := nf
  rw [← whnf_unique (.done (natFrozen w).stuck) r] at k
  suffices ∀ g, Frozen (erase oneLoop) g → Head (inst natLoop g) → Head g from this f w k
  intro g fr
  induction fr with
  | slot => exact fun _ => .j .var
  | app _ ih => intro a; cases a; exact .app (ih ‹_›)
  | fst _ ih => intro a; cases a; exact .fst (ih ‹_›)
  | snd _ ih => intro a; cases a; exact .snd (ih ‹_›)
  | path _ ih => intro a; cases a; exact .j (ih ‹_›)
  | target _ ih => intro a; cases a; exact .nat (ih ‹_›)
  | packed | inner => intro a; cases a

private theorem matchCode {S T n R} (c : TypeMatch bare loops.raw S T)
    (d : Decodes n (inst natLoop S) R) : ∃ k, Decodes k (inst natLoop T) R := by
  rcases c with rfl|⟨_,c⟩
  · exact ⟨_,d⟩
  obtain ⟨_,a,b⟩ := universe_iff.mp ((fundamentalConv c).agree natFits)
  cases unique d a
  exact ⟨_,b⟩

/-- Both projections survive conversion of the pair annotation. For the
second projection we must also change the index of the dependent fiber. -/
theorem pairTests {P a b A B}
    (h : HasType bare loops.raw (.Pair P a b) (.Sigma A B)) :
    (LoopTest A → ∃ U, HasType bare loops.raw a U ∧ LoopTest U) ∧
    (LoopTest (B.subst [.Fst (.Pair P a b)]) →
      ∃ U, HasType bare loops.raw b U ∧ LoopTest U) := by
  obtain ⟨_,t,c⟩ := h.invert
  cases t with
  | @pair _ _ level C E _ _ _ conv ha hb =>
    obtain ⟨_,dp,ds⟩ := universe_iff.mp ((fundamentalConv conv).agree natFits)
    obtain ⟨k,dt⟩ := matchCode c dp
    change Decodes _ (.Sigma (inst natLoop C) (inst natLoop E 1)) _ at ds
    change Decodes k (.Sigma (inst natLoop A) (inst natLoop B 1)) _ at dt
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
          obtain ⟨_,u⟩ := fundamental ha 1
          obtain ⟨_,v,_,r⟩ := u natFits
          cases unique d v
          let x := Expr.Fst (inst natLoop (.Pair P a b))
          have xa := ((stable d).step (x := x) .fst).mpr r
          have xx := (stable d).leftSelf xa
          rw [Raw.inst_subst, ← Raw.inst_body] at w
          cases unique (i' x xx) w
          refine ⟨_,hb,rank level,_,?_,m⟩
          rw [Raw.inst_subst, ← Raw.inst_body, ← fiber eq xx, e _ _ xa]
          exact i _ r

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
private theorem replaceIndex {A M p q n D k R}
    (a : Decodes n A D) (np : Neutral p) (nv : NoVar p) (qq : D [] q q)
    (family : ∀ x y, D [] x y → ∃ i S, Decodes i (.App M x) S ∧ Decodes i (.App M y) S)
    (d : Decodes k (.App M p) R) (mark : Marked R) :
    ∃ i S, Decodes i (.App M q) S ∧ Marked S := by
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
  refine ⟨_,_,dq,mapMarked (k := i) ρ (fix 0 (by unfold j; omega)) dr mark ?_⟩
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

private theorem replaceFiber {A B p q n D} {F : Expr → Tree}
    (a : Decodes n (inst natLoop A) D)
    (i : ∀ x, D [] x x → Decodes n ((inst natLoop B 1).subst [x]) (F x))
    (e : ∀ x y, D [] x y → F x = F y)
    (np : LoopNeutral p) (nv : LoopNonVar p) (qt : HasType bare loops.raw q A)
    (test : LoopTest (B.subst [p])) : LoopTest (B.subst [q]) := by
  obtain ⟨_,t⟩ := fundamental qt 1
  obtain ⟨_,u,_,qq⟩ := t natFits
  cases unique a u
  obtain ⟨k,R,d,m⟩ := test
  rw [Raw.inst_subst, ← Raw.inst_body] at d
  let M := Expr.Lam .Nat (inst natLoop B 1)
  have fam : ∀ x y, D [] x y → ∃ l S, Decodes l (.App M x) S ∧ Decodes l (.App M y) S := by
    intro x y xy
    refine ⟨n,_,.step .beta (i x ((stable a).leftSelf xy)),.step .beta ?_⟩
    rw [e x y xy]
    exact i y ((stable a).leftSelf ((stable a).symm xy))
  obtain ⟨l,_,b,h⟩ := replaceIndex a np nv qq fam (.step .beta d) m
  refine ⟨l,_,?_,h⟩
  rw [Raw.inst_subst, ← Raw.inst_body]
  exact (Code.after .beta).mp b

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

/-- At a binder application the matching lambda body already lives in
the loop context. Conversion of the function changes its codomain, so
compare both fibers at the distinguished slot. -/
theorem freshLamTest {A G b B} (ctx : loops.raw = A :: G)
    (ft : HasType bare G (.Lam A b) (.Pi A B)) (test : LoopTest B) :
    ∃ E, HasType bare loops.raw b E ∧ LoopTest E := by
  obtain ⟨_,t,c⟩ := ft.invert
  cases t with
  | @lam _ _ _ _ E _ bt =>
    refine ⟨E,ctx.symm ▸ bt,?_⟩
    rcases c with eq|⟨_,conv⟩
    · cases eq; exact test
    let ρ := push (.Var 1) (push .Nat openLoop)
    change Expr.Id (.Var 1) (.Var 0) (.Var 0) :: points.raw = A :: G at ctx
    injection ctx with ha hg
    subst G
    have tail : Fits 1 points.raw ρ ρ := .cons (.cons .nil
      ⟨_,.sort (by decide),.sort (by decide),universe_iff.mpr ⟨_,.nat,.nat⟩⟩)
      ⟨_,.nat,.nat,unknownSelf⟩
    have arg : At 1 (inst ρ A) (inst ρ A) (.Var 0) (.Var 0) := by
      rw [← ha]
      exact ⟨_,.id .nat unknownSelf unknownSelf,.id .nat unknownSelf unknownSelf,slotZero⟩
    obtain ⟨_,l,r⟩ := universe_iff.mp ((fundamentalConv conv).agree tail)
    change Decodes _ (.Pi (inst ρ A) (inst ρ E 1)) _ at l
    change Decodes _ (.Pi (inst ρ A) (inst ρ B 1)) _ at r
    cases l with
    | dark h => cases h
    | step s => cases s
    | pi d i _ =>
      generalize eq : fnTree _ _ = R at r
      cases r with
      | dark h => cases h
      | step s => cases s
      | pi _ j _ =>
        cases domain eq
        obtain ⟨_,a,_,z⟩ := arg
        cases unique d a
        have left := i _ z
        have right := j _ z
        rw [Raw.inst_body, fiber eq z] at left
        rw [Raw.inst_body] at right
        obtain ⟨_,_,w,m⟩ := test
        cases unique right w
        exact ⟨_,_,left,m⟩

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

private theorem prefixTest {m p v}
    (mt : HasType bare (.Nat :: loops.raw) (fresh m) (.Sort v))
    (u : LoopSuccessor p) (test : LoopTest (.App m p)) :
    ∃ n, LoopTest (.App m (.Succ (prefixNat n .Zero))) := by
  obtain ⟨i,l⟩ := u
  obtain ⟨_,_,dc,mark⟩ := test
  let M := inst natLoop m
  have fam {x y} (r : numbers x y) : universeRel (rank v) (.App M x) (.App M y) := by
    have eq := (fundamental mt).type (Fits.cons (A := .Nat) (a := x) (b := y) natFits
      ⟨_,.nat,.nat,r⟩)
    rwa [Raw.inst_fresh,Raw.inst_fresh] at eq
  obtain ⟨n,h⟩ := prefixNumber i
  refine ⟨n,?_⟩
  unfold LoopTest
  change ∃ k R, Decodes k (.App M (.Succ (inst natLoop (prefixNat n .Zero)))) R ∧ Marked R
  rw [prefixInst]
  rcases h with h|h
  · obtain ⟨_,dl,dr⟩ := universe_iff.mp (fam ⟨_,l,.succ h⟩)
    cases unique dc dl
    exact ⟨_,_,dr,mark⟩
  let j := M.looseBvars + 1
  obtain ⟨_,dl,dr⟩ := universe_iff.mp (fam ⟨_,l,.succ (h j)⟩)
  cases unique dc dl
  let ρ : Env := fun k => if k = j then .Zero else .Var k
  have fix : ∀ k, k < j → ρ k = .Var k := fun k h => if_neg (Nat.ne_of_lt h)
  have fm : inst ρ M = M := fixed fix M 0 ((Expr.looseBvars_sound ..).mp (by unfold j; omega))
  have num (k) : Number (prefixNat k .Zero) (numeral k) := by
    induction k with
    | zero => exact .zero
    | succ _ ih => exact .succ ih
  obtain ⟨_,db,_⟩ := universe_iff.mp (fam ⟨_,.succ (num n),.succ (num n)⟩)
  refine ⟨_,_,db,mapMarked (k := rank v) ρ (fix 0 (by unfold j; omega)) dr mark ?_⟩
  change Decodes _ (.App (inst ρ M) (.Succ (inst ρ (prefixNat n (.Var j))))) _
  rw [fm,prefixInst,Raw.inst_var,show ρ j = .Zero by simp [ρ]]
  exact db

private theorem applyNatStep {m s a t}
    (st : HasType bare loops.raw s (natStep m)) (at' : HasType bare loops.raw a .Nat)
    (ht : HasType bare loops.raw t (.App m a)) :
    HasType bare loops.raw (.App (.App s a) t) (.App m (.Succ a)) := by
  let Q := Expr.App (m.shift 2 0) (.Succ (.Var 1))
  let P := Expr.Pi (fresh m) Q
  have w : HasType bare loops.raw (.App s a) (P.subst [a]) := .direct (.app st at')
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

/-- Unroll the observed successor prefix. An unknown tail is replaced
by zero through a fresh variable, without reducing the original target. -/
theorem unrollSuccessor {m b s p T}
    (h : HasType bare loops.raw (.ElimNat m b s p) T) (d : LoopTest T)
    (u : LoopSuccessor p) :
    ∃ n, HasType bare loops.raw (iterateNat s b (n+1)) (.App m (.Succ (prefixNat n .Zero))) ∧
      LoopTest (.App m (.Succ (prefixNat n .Zero))) := by
  obtain ⟨_,t,c⟩ := h.invert
  cases t with
  | elimNat mt bt st _ =>
    obtain ⟨n,test⟩ := prefixTest mt u (directTest c d)
    have go (k) : HasType bare loops.raw (prefixNat k .Zero) .Nat ∧
        HasType bare loops.raw (iterateNat s b k) (.App m (prefixNat k .Zero)) := by
      induction k with
      | zero => exact ⟨.direct .zero,bt⟩
      | succ k ih => exact ⟨.direct (.succ ih.1),applyNatStep st ih.1 ih.2⟩
    exact ⟨n,(go (n+1)).2,test⟩

end K1.GpdRaw
