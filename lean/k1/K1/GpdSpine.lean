import K1.GpdFull

namespace K1.Gpd.Interp.Test

/-! Inspect just the forcing spine. In particular neither the arguments nor
the motives need to belong to the small groupoid interpretation. -/
namespace Spine

inductive Simple : Expr → Prop where
  | sort : Simple (.Sort u)
  | point : Simple (.Var i)
  | loop : Simple (.Id (.Var i) x y)

def Tower (G : Ctx) := ∀ (i : Nat) A, G[i]? = some A → Simple A

inductive Kind where
  | fn | pair | packed | number | path | void | higher

/-- Arbitrary syntactic inequality would include convertible endpoints. -/
inductive Apart : Expr → Expr → Prop where
  | vars : i ≠ j → Apart (.Var i) (.Var j)
  | refl : Apart (.Var i) (.Refl A x)

private theorem irreflexive {x} (h : Apart x x) : False := by
  cases h with | vars n => exact n rfl

/-- The last test asks for a path between separated neutral/canonical paths. -/
inductive Demand : Expr → Kind → Prop where
  | fn : Demand (.Pi A B) .fn
  | pair : Demand (.Sigma A B) .pair
  | packed : Demand (.Squash A) .packed
  | number : Demand .Nat .number
  | path : Demand (.Id A x y) .path
  | empty : Demand (.Empty u) .void
  | strict : Demand (.SEmpty u) .void
  | higher : Apart p q → Demand (.Id (.Id A x y) p q) .higher

inductive Supply where
  | fn | pair | packed | number | path | other

/-- Principal types that can arise at the head of a normal introduction
or a slot. For identity types retain the diagonal or the variable base. -/
inductive Principal : Expr → Supply → Prop where
  | fn : Principal (.Pi A B) .fn
  | pair : Principal (.Sigma A B) .pair
  | packed : Principal (.Squash A) .packed
  | number : Principal .Nat .number
  | diag : Principal (.Id A x x) .path
  | loop : Principal (.Id (.Var i) x y) .path
  | sort : Principal (.Sort u) .other
  | point : Principal (.Var i) .other
  | unit : Principal (.Unit u) .other
  | strict : Principal (.SEq A x y) .other

inductive Fits : Supply → Kind → Prop where
  | fn : Fits .fn .fn
  | pair : Fits .pair .pair
  | packed : Fits .packed .packed
  | number : Fits .number .number
  | path : Fits .path .path

private theorem same {S s k} (a : Principal S s) (b : Demand S k) : Fits s k := by
  cases a <;> cases b <;> first | constructor | rename_i n; exact False.elim (irreflexive n)

/-- The pair rule can compare an arbitrary annotation to a sum at a
different universe from that of the final change. Keep both comparisons. -/
inductive Clash (D : Signature) (G : Ctx) : Prop where
  | single : Principal S s → Demand T k → ¬ Fits s k →
      Conv D G (.Sort u) S T → Clash D G
  | span : Demand T k → ¬ Fits .pair k →
      Conv D G (.Sort u) R (.Sigma A B) → Conv D G (.Sort v) R T → Clash D G

/-- An elimination spine whose innermost frame is J on a variable. -/
inductive Blocked : Expr → Prop where
  | root : Blocked (.J m b (.Var i))
  | app : Blocked f → Blocked (.App f x)
  | fst : Blocked p → Blocked (.Fst p)
  | snd : Blocked p → Blocked (.Snd p)
  | j : Blocked p → Blocked (.J m b p)
  | squash : Blocked p → Blocked (.ElimSquash m b p)
  | unpack : Blocked p → Blocked (.UnsquashEmpty p)
  | nat : Blocked n → Blocked (.ElimNat m b r n)
  | empty : Blocked t → Blocked (.ElimEmpty m t)
  | strict : Blocked t → Blocked (.ElimSEmpty m t)

variable {D : Signature} {G : Ctx} {e T S : Expr} {k : Kind} {s : Supply}

private theorem shifted (b : Blocked e) : Blocked (e.shift 1 0) := by
  induction b <;> simp only [Expr.shift, Expr.mapVars, Nat.not_lt_zero, ↓reduceIte] at * <;>
    constructor <;> assumption

/-- Empty eliminators have no forcing rule in Step. Record the precise
position where reduction of their scrutinee would be necessary. -/
inductive Advance (D : Signature) : Expr → Prop where
  | empty : Advance D t → Advance D (.ElimEmpty m t)
  | strict : Advance D t → Advance D (.ElimSEmpty m t)
  | app : Advance D f → Advance D (.App f x)
  | fst : Advance D p → Advance D (.Fst p)
  | snd : Advance D p → Advance D (.Snd p)
  | j : Advance D p → Advance D (.J m b p)
  | squash : Advance D p → Advance D (.ElimSquash m b p)
  | unpack : Advance D p → Advance D (.UnsquashEmpty p)
  | nat : Advance D n → Advance D (.ElimNat m b r n)
  | step : Step D x y → Advance D x

private theorem stepShift {y} (a : Step D e y) : ∃ z, Step D (e.shift 1 0) z := by
  induction a <;> simp only [Expr.shift, Expr.mapVars] at *
  · rename_i i h; exact ⟨_, .delta i h⟩
  · exact ⟨_, .beta⟩
  · exact ⟨_, .fst⟩
  · exact ⟨_, .snd⟩
  · exact ⟨_, .j⟩
  · exact ⟨_, .squash⟩
  · exact ⟨_, .unpack⟩
  · exact ⟨_, .zero⟩
  · exact ⟨_, .litZero⟩
  · exact ⟨_, .succ⟩
  · exact ⟨_, .litSucc⟩
  all_goals
    rename_i ih
    obtain ⟨_,h⟩ := ih
    first | exact ⟨_, .appFn h⟩ | exact ⟨_, .fstArg h⟩ | exact ⟨_, .sndArg h⟩
          | exact ⟨_, .path h⟩ | exact ⟨_, .packed h⟩ | exact ⟨_, .inner h⟩ | exact ⟨_, .target h⟩

private theorem advanceShift (b : Advance D e) : Advance D (e.shift 1 0) := by
  induction b with
  | step a => obtain ⟨_,h⟩ := stepShift a; exact .step h
  | _ => simp only [Expr.shift, Expr.mapVars] at *; constructor <;> assumption

inductive Value : Kind → Expr → Prop where
  | fn : Value .fn (.Lam A b)
  | pair : Value .pair (.Pair R a b)
  | packed : Value .packed (.MkSquash A x)
  | zero : Value .number .Zero
  | lit : Value .number (.NatLit n)
  | succ : Value .number (.Succ n)
  | var : Value .path (.Var i)
  | refl : Value .path (.Refl A x)

/-- A constant with no delta step, or a concrete conversion obstruction
in the current context or a tail visited by freshApp. -/
def Obstacle (D : Signature) (G : Ctx) :=
  (∃ i ls, InstanceOf D i ls ∧ D.bodyAt i ls = none) ∨ ∃ H, H <:+ G ∧ Clash D H

def Result (D : Signature) (G : Ctx) (e : Expr) (k : Kind) :=
  Obstacle D G ∨ Advance D e ∨ Blocked e ∨ Value k e

private def Check (D : Signature) (G : Ctx) (e T : Expr) :=
  Tower G → ∀ {k}, Demand T k → Result D G e k

private def Before (D : Signature) (G : Ctx) (e S : Expr) :=
  ∀ {T}, TypeMatch D G S T → Check D G e T

private theorem fitsOr (s : Supply) (k : Kind) : Fits s k ∨ ¬ Fits s k := by
  cases s <;> cases k <;> first | exact .inl (by constructor) | exact .inr (by intro h; cases h)

private theorem introHead (a : Principal S s) (v : ∀ {k}, Fits s k → Value k e) :
    Before D G e S := by
  intro T c _ k b
  rcases fitsOr s k with f | n
  · exact .inr (.inr (.inr (v f)))
  rcases c with rfl | ⟨_,h⟩
  · exact False.elim (n (same a b))
  exact .inl (.inr ⟨_, List.suffix_refl _, .single a b n h⟩)

private theorem frame {x : Expr} (h : Check D G e T) (d : Demand T k)
    (a : Advance D e → Advance D x) (b : Blocked e → Blocked x)
    (v : Value k e → Advance D x ∨ Blocked x) :
    Before D G x S := by
  intro _ _ tower _ _
  rcases h tower d with o | r | r | r
  · exact .inl o
  · exact .inr (.inl (a r))
  · exact .inr (.inr (.inl (b r)))
  exact .inr ((v r).imp_right Or.inl)

private theorem tailTower {A} (h : Tower (A :: G)) : Tower G :=
  fun i B t => h (i+1) B t

set_option maxHeartbeats 1200000 in
private theorem inspect (h : HasType D G e T) : Check D G e T := by
  apply HasType.rec
    (motive_1 := fun g x t _ => Check D g x t)
    (motive_2 := fun g x t _ => Before D g x t)
    (motive_3 := fun _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := h)
  all_goals intros
  all_goals try exact True.intro
  · rename_i d ih
    exact ih (.inl rfl)
  · rename_i d c ih _
    exact ih (.inr ⟨_,c⟩)
  · rename_i g i A lookup
    intro U c tower l d
    have a := tower i A lookup
    cases a with
    | sort => exact introHead .sort (by intro _ f; cases f) c tower d
    | point => exact introHead .point (by intro _ f; cases f) c tower d
    | loop => exact introHead .loop (by intro _ f; cases f; exact .var) c tower d
  · rename_i i ls g inst
    intro _ _ _ _ _
    cases eq : D.bodyAt i ls with
    | none => exact .inl (.inl ⟨_,_,inst,eq⟩)
    | some x => exact .inr (.inl (.step (.delta inst eq)))
  · exact introHead .sort (by intro _ f; cases f)
  · exact introHead .sort (by intro _ f; cases f)
  · exact introHead .sort (by intro _ f; cases f)
  · exact introHead .fn (by intro _ f; cases f; exact .fn)
  · rename_i ih
    intro _ _ tower _ _
    rcases ih (tailTower tower) .fn with (o | ⟨H,t,c⟩) | a | b | v
    · exact .inl (.inl o)
    · exact .inl (.inr ⟨H,t.trans (List.suffix_cons _ _),c⟩)
    · exact .inr (.inl (.app (advanceShift a)))
    · exact .inr (.inr (.inl (.app (shifted b))))
    · cases v; exact .inr (.inl (.step .beta))
  · rename_i ih _
    exact frame ih .fn .app .app (by intro v; cases v; exact .inl (.step .beta))
  · rename_i _ conv _ _ _ _ _ _
    intro U c _ l d
    rcases fitsOr .pair l with f | n
    · cases f; exact .inr (.inr (.inr .pair))
    refine .inl (.inr ⟨_,List.suffix_refl _,?_⟩)
    rcases c with rfl | ⟨_,h⟩
    · exact .single .pair d n conv.symm
    · exact .span d n conv h
  · rename_i ih
    exact frame ih .pair .fst .fst (by intro v; cases v; exact .inl (.step .fst))
  · rename_i ih
    exact frame ih .pair .snd .snd (by intro v; cases v; exact .inl (.step .snd))
  · exact introHead .sort (by intro _ f; cases f)
  · exact introHead .unit (by intro _ f; cases f)
  · exact introHead .sort (by intro _ f; cases f)
  · rename_i ih _
    exact frame ih .empty .empty .empty (by intro v; cases v)
  · exact introHead .sort (by intro _ f; cases f)
  · exact introHead .diag (by intro _ f; cases f; exact .refl)
  · rename_i ih _ _
    apply frame ih .path .j .j
    intro v
    cases v with
    | var => exact .inr .root
    | refl => exact .inl (.step .j)
  · exact introHead .sort (by intro _ f; cases f)
  · exact introHead .strict (by intro _ f; cases f)
  · exact introHead .sort (by intro _ f; cases f)
  · rename_i ih _
    exact frame ih .strict .strict .strict (by intro v; cases v)
  · exact introHead .sort (by intro _ f; cases f)
  · exact introHead .packed (by intro _ f; cases f; exact .packed)
  · rename_i ih _ _
    exact frame ih .packed .squash .squash (by intro v; cases v; exact .inl (.step .squash))
  · rename_i ih
    exact frame ih .packed .unpack .unpack (by intro v; cases v; exact .inl (.step .unpack))
  · exact introHead .sort (by intro _ f; cases f)
  · exact introHead .number (by intro _ f; cases f; exact .zero)
  · exact introHead .number (by intro _ f; cases f; exact .succ)
  · exact introHead .number (by intro _ f; cases f; exact .lit)
  · rename_i ih
    apply frame ih .number .nat .nat
    intro v
    cases v with
    | zero => exact .inl (.step .zero)
    | succ => exact .inl (.step .succ)
    | @lit n =>
      cases n with
      | zero => exact .inl (.step .litZero)
      | succ => exact .inl (.step .litSucc)

/-- Unrestricted typing, including the binder application rule. -/
theorem classify (tower : Tower G) (h : HasType D G e T) (d : Demand T k) :
    Result D G e k :=
  inspect h tower d

theorem higher_spine {A x y p q} (tower : Tower G) (a : Apart p q)
    (h : HasType D G e (.Id (.Id A x y) p q)) :
    Obstacle D G ∨ Advance D e ∨ Blocked e := by
  rcases classify tower h (.higher a) with o | r | b | v
  · exact .inl o
  · exact .inr (.inl r)
  · exact .inr (.inr b)
  · cases v

private theorem pushTower {A} (t : Tower G) (a : Simple A) : Tower (A :: G) := by
  intro i B h
  cases i with
  | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; exact h ▸ a
  | succ i => exact t i B h

private theorem loopsTower : Tower loops.raw :=
  pushTower (pushTower (pushTower (by intro i A h; simp [nil] at h) .sort) .point) .loop

theorem k_spine (h : HasType D loops.raw e kGoal) :
    Obstacle D loops.raw ∨ Advance D e ∨ Blocked e :=
  higher_spine loopsTower .refl h

theorem uip_spine (h : HasType D twice.raw e uipGoal) :
    Obstacle D twice.raw ∨ Advance D e ∨ Blocked e :=
  higher_spine (pushTower loopsTower .loop) (.vars (by decide)) h

/-- A variable-headed J is a genuine boundary of the current Ready
grammar, even under the frames that Ready itself supports. -/
theorem blocked_not_ready {Γ : Scope} (b : Blocked e) : ¬ Core.Ready D Γ e := by
  induction b <;> intro r <;> cases r <;> apply_assumption <;> assumption

private theorem root_normal {m b i} : ¬ Advance D (.J m b (.Var i)) := by
  intro adv
  cases adv with
  | j h => cases h with | step s => cases s
  | step s => cases s with | path t => cases t

/-- Positive control in the actual loop context. Even with no globals
the generic loop supports a stuck, fully interpreted Nat computation. -/
theorem typed_blocked (D : Signature) :
    ∃ t, HasType D loops.raw t .Nat ∧ Blocked t ∧ ¬ Advance D t ∧ ¬ Core.Ready D loops t := by
  have a : Core.Full D loops (.Var 2) (.Sort .zero)
      (.ty ((X.reindex X.proj).reindex L.proj)) := .var (.there (.there .code))
  have x : Core.Full D loops (.Var 1) (.Var 2)
      (.tm _ (X.var.reindex L.proj)) := .var (.there .here)
  have p : Core.Full D loops (.Var 0) nextDomain (.tm _ L.var) := .var .here
  have j := Core.Full.pathRec (M := .Nat) a x .nat .zero x p
  refine ⟨_,j.hasType,.root,?_,blocked_not_ready .root⟩
  exact root_normal

/-- No family-alignment assumption is needed to extract a concrete
obstruction from a normal Ready representative. -/
theorem ready_obstacle {Γ : Scope} {A x y p q} (tower : Tower Γ.raw)
    (a : Apart p q) (h : HasType D Γ.raw e (.Id (.Id A x y) p q))
    (normal : ¬ Advance D e) (r : Core.Ready D Γ e) : Obstacle D Γ.raw := by
  rcases higher_spine tower a h with o | step | b
  · exact o
  · exact False.elim (normal step)
  · exact False.elim (blocked_not_ready b r)

/-! Conversion only needs to transport seven tests. At a higher identity
we inspect the base and the two endpoints independently. -/

theorem step_unique {x y} (a : Step D e x) (b : Step D e y) : x = y := by
  induction a generalizing y <;> cases b <;> try rfl
  all_goals first
    | congr 1; apply_assumption; assumption
    | rename_i h; cases h
    | solve | rename_i h _; cases h
    | rename_i _ h _ t; exact Option.some.inj (h.symm.trans t)

theorem whnf_unique {x y} (a : Whnf D e x) (b : Whnf D e y) : x = y := by
  induction a with
  | done n =>
    cases b with
    | done => rfl
    | more s _ => exact False.elim (n _ s)
  | more s _ ih =>
    cases b with
    | done n => exact False.elim (n _ s)
    | more t w => cases step_unique s t; exact ih w

inductive Deep (D : Signature) : Expr → Kind → Prop where
  | id : Whnf D A (.Id B x y) → Whnf D p l → Whnf D q r → Apart l r →
      Deep D (.Id A p q) .higher

def Sees (D : Signature) (T : Expr) (k : Kind) :=
  ∃ U, Whnf D T U ∧ (Demand U k ∨ Deep D U k)

private theorem rigid {U} (n : ∀ y, ¬ Step D T y) (w : Whnf D T U) : T = U :=
  whnf_unique (.done n) w

private theorem seesDemand (d : Demand T k) : Sees D T k :=
  ⟨_, .done (by cases d <;> intro _ h <;> cases h), .inl d⟩

private theorem compatible (p : Principal S s) (v : Sees D S k) : Fits s k := by
  obtain ⟨_,w,r⟩ := v
  cases rigid (by cases p <;> intro _ h <;> cases h) w
  rcases r with d | d
  · exact same p d
  cases d with
  | id a l r n =>
    cases p with
    | diag => cases whnf_unique l r; exact False.elim (irreflexive n)
    | loop => cases rigid (by intro _ h; cases h) a

private theorem seeStep (h : Step D S T) : Sees D S k ↔ Sees D T k := by
  constructor
  · rintro ⟨U,w,v⟩
    cases w with
    | done n => exact False.elim (n _ h)
    | more t b => cases step_unique h t; exact ⟨_,b,v⟩
  · rintro ⟨_,w,v⟩
    exact ⟨_,.more h w,v⟩

/-- The remaining sort-edge cases. For identity congruence only the
higher test needs information about endpoints. -/
inductive Pending (D : Signature) (G : Ctx) : Expr → Expr → Kind → Prop where
  | change : Conv D G (.Sort u) A (.Sort v) → Conv D G A x y → Pending D G x y l
  | app : Conv D G (.Pi A B) f g → Conv D G A x y →
      B.subst [x] = .Sort v → Pending D G (.App f x) (.App g y) l
  | fst : Conv D G (.Sigma (.Sort v) B) p q → Pending D G (.Fst p) (.Fst q) l
  | snd : Conv D G (.Sigma A B) p q → B.subst [.Fst p] = .Sort v →
      Pending D G (.Snd p) (.Snd q) l
  | id : Conv D G (.Sort u) A C → Conv D G A x z → Conv D G A y w →
      Pending D G (.Id A x y) (.Id C z w) .higher

def Local (D : Signature) (G : Ctx) :=
  ∀ {u x y l}, HasType D G x (.Sort u) → HasType D G y (.Sort u) →
    Edge D G (.Sort u) x y → Pending D G x y l → (Sees D x l ↔ Sees D y l)

private theorem seeRigid (n : ∀ y, ¬ Step D T y) :
    Sees D T k ↔ Demand T k ∨ Deep D T k := by
  constructor
  · rintro ⟨_,w,v⟩
    cases rigid n w
    exact v
  · exact fun v => ⟨_,.done n,v⟩

private theorem edgeTests {u} (ok : Local D G) (a : HasType D G S (.Sort u))
    (b : HasType D G T (.Sort u)) (h : Edge D G (.Sort u) S T) :
    Sees D S k ↔ Sees D T k := by
  generalize eq : Expr.Sort u = U at h
  cases h <;> try contradiction
  case compute c => exact seeStep c
  case change c d => cases eq; exact ok a b (.change c d) (.change c d)
  case app c d =>
    refine ok a b ?_ (.app c d eq.symm)
    rw [eq]
    exact .app c d
  case fst c => subst_vars; exact ok a b (.fst c) (.fst c)
  case snd c =>
    refine ok a b ?_ (.snd c eq.symm)
    rw [eq]
    exact .snd c
  case id c d f =>
    cases eq
    cases k
    case higher => exact ok a b (.id c d f) (.id c d f)
    all_goals
      rw [seeRigid (by intro _ h; cases h), seeRigid (by intro _ h; cases h)]
      constructor <;> rintro (d | d) <;> cases d <;> exact .inl .path
  all_goals
    rw [seeRigid (by intro _ h; cases h), seeRigid (by intro _ h; cases h)]
    constructor <;> rintro (d | d) <;> cases d <;> left <;> constructor

/-- Transport along zigzags with no restriction on intermediate types. -/
private theorem transport {R} (h : Conv D G R S T) (k : Kind) :
    ∀ v, Local D G → R = .Sort v → (Sees D S k ↔ Sees D T k) := by
  apply Conv.rec (motive_1 := fun _ _ _ _ => True) (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun H R x y _ => ∀ v, Local D H → R = .Sort v → (Sees D x k ↔ Sees D y k))
    (motive_4 := fun _ _ _ _ _ => True) (t := h)
  all_goals intros
  all_goals try exact True.intro
  all_goals intro v loc e
  · exact Iff.rfl
  · rename_i a b c _ _ ih
    subst_vars
    exact (edgeTests loc c.left a b).symm.trans (ih _ loc rfl)
  · rename_i a b c _ _ ih
    subst_vars
    exact (edgeTests loc a c.left b).trans (ih _ loc rfl)

theorem conv_tests {u} (ok : Local D G) (h : Conv D G (.Sort u) S T) :
    Sees D S k ↔ Sees D T k :=
  transport h k u ok rfl

theorem no_clash (ok : Local D G) : ¬ Clash D G := by
  intro c
  cases c with
  | single p d n h => exact n (compatible p ((conv_tests ok h).mpr (seesDemand d)))
  | span d n a b =>
    exact n (compatible .pair ((conv_tests ok a).mp ((conv_tests ok b).mpr (seesDemand d))))

def Transparent (D : Signature) := ∀ i ls, InstanceOf D i ls → D.bodyAt i ls ≠ none

def StableTails (D : Signature) (G : Ctx) := ∀ H, H <:+ G → Local D H

theorem no_obstacle (ng : Transparent D) (ok : StableTails D G) : ¬ Obstacle D G := by
  rintro (⟨_,_,i,h⟩ | ⟨_,t,c⟩)
  · exact ng _ _ i h
  · exact no_clash (ok _ t) c

theorem normal_higher {A x y p q} (ng : Transparent D) (ok : StableTails D G)
    (tower : Tower G) (a : Apart p q) (h : HasType D G e (.Id (.Id A x y) p q))
    (normal : ¬ Advance D e) : Blocked e := by
  rcases higher_spine tower a h with o | r | b
  · exact False.elim (no_obstacle ng ok o)
  · exact False.elim (normal r)
  · exact b

/-- Only existence of a typed representative with no redex on its
forcing spine is needed. No normalization of arguments or motives. -/
def HasNormalRepresentative (D : Signature) (G : Ctx) (e T : Expr) :=
  HasType D G e T → ∃ t, HasType D G t T ∧ ¬ Advance D t

/-! The representative need not be a reduct. Use the generic loop as
scrutinee and a constant motive. The branch is an identity application
so that its final rule is Direct even if the input ended in change. -/

private abbrev fiber (A x : Expr) :=
  Expr.Id (A.shift 1 0) (x.shift 1 0) (.Var 0)

private theorem suspend {A x : Expr} {i : Nat}
    (a : HasType D G A (.Sort .zero)) (pt : HasType D G x A)
    (p : HasType D G (.Var i) (.Id A x x))
    (ty : HasType D G T (.Sort .zero))
    (one : HasType D (.Id A x x :: G) (T.shift 1 0) (.Sort .zero))
    (two : HasType D (fiber A x :: A :: G) (T.shift 2 0) (.Sort .zero))
    (domain : HasType D (A :: G) (fiber A x) (.Sort .zero))
    (sub : (fiber A x).subst [x] = .Id A x x)
    (lam : (Expr.Lam (fiber A x) (T.shift 2 0)).subst [x] =
      .Lam (.Id A x x) (T.shift 1 0))
    (drop : ∀ z, (T.shift 1 0).subst [z] = T)
    (h : HasType D G e T) :
    ∃ m b, HasType D G (.J m b (.Var i)) T := by
  let m := Expr.Lam A (.Lam (fiber A x) (T.shift 2 0))
  have mt : HasType D G m (.Pi A (.Pi (fiber A x) (.Sort .zero))) :=
    .direct (.lam a (.direct (.lam domain two)))
  have mx := HasType.direct (Direct.app mt pt)
  change HasType D G _ (.Pi ((fiber A x).subst [x]) (.Sort .zero)) at mx
  rw [sub] at mx
  have eval : ∀ {z}, HasType D G z (.Id A x x) →
      Conv D G (.Sort .zero) (.App (.App m x) z) T := by
    intro z hz
    have red : Step D (.App m x) (.Lam (.Id A x x) (T.shift 1 0)) :=
      lam ▸ Step.beta (D := D) (A := A) (b := .Lam (fiber A x) (T.shift 2 0)) (x := x)
    have sc : Step D (.App (.Lam (.Id A x x) (T.shift 1 0)) z) T :=
      by
        have s := Step.beta (D := D) (A := .Id A x x) (b := T.shift 1 0) (x := z)
        rw [drop] at s
        exact s
    have mid := HasType.direct (Direct.lam (.direct (.id a pt pt)) one)
    exact .link (.direct (.app mx hz)) (.compute (.appFn red))
      (.single (.direct (.app mid hz)) ty (.compute sc))
  have ident : HasType D G (.Lam T (.Var 0)) (.Pi T (T.shift 1 0)) :=
    .direct (.lam ty (.direct (.var (A := T) rfl)))
  have branch := Direct.app ident h
  rw [drop] at branch
  exact ⟨m,_,.change (.j p .intro (.direct (.freshApp (.direct (.freshApp mt))))
    (.change branch (eval (.direct (.refl a pt))).symm)) (eval p)⟩

private theorem under {i : Nat} {A : Expr} (H : Ctx) (look : G[i]? = some A) :
    HasType D (H ++ G) (.Var (H.length + i)) (A.shift (H.length + i + 1) 0) := by
  apply HasType.direct
  apply Direct.var
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  exact look

private theorem k_shift (H : Ctx) :
    HasType D (H ++ loops.raw) (kGoal.shift H.length 0) (.Sort .zero) := by
  have a := under (D := D) (G := loops.raw) (i := 2) (A := .Sort .zero) H rfl
  have x := under (D := D) (G := loops.raw) (i := 1) (A := .Var 0) H rfl
  have p := under (D := D) (G := loops.raw) (i := 0) (A := loopDomain) H rfl
  simp [kGoal, loopDomain, Expr.shift, Expr.mapVars,
    Nat.add_comm _ H.length, Nat.add_left_comm _ H.length, Nat.add_assoc] at *
  exact .direct (.id (.direct (.id a x x)) p (.direct (.refl a x)))

private theorem uip_shift (H : Ctx) :
    HasType D (H ++ twice.raw) (uipGoal.shift H.length 0) (.Sort .zero) := by
  have a := under (D := D) (G := twice.raw) (i := 3) (A := .Sort .zero) H rfl
  have x := under (D := D) (G := twice.raw) (i := 2) (A := .Var 0) H rfl
  have p := under (D := D) (G := twice.raw) (i := 1) (A := loopDomain) H rfl
  have q := under (D := D) (G := twice.raw) (i := 0) (A := nextDomain) H rfl
  simp [uipGoal, loopDomain, nextDomain, Expr.shift, Expr.mapVars,
    Nat.add_comm _ H.length, Nat.add_left_comm _ H.length, Nat.add_assoc] at *
  exact .direct (.id (.direct (.id a x x)) p q)

theorem k_root (h : HasType D loops.raw e kGoal) :
    ∃ m b, HasType D loops.raw (.J m b (.Var 0)) kGoal := by
  exact suspend (A := .Var 2) (x := .Var 1) (e := e)
    (.direct (.var (i := 2) (A := .Sort .zero) rfl)) (.direct (.var (A := .Var 0) rfl))
    (.direct (.var (A := loopDomain) rfl)) (typed k_type)
    (k_shift [nextDomain]) (k_shift [fiber (.Var 2) (.Var 1), .Var 2])
    (.direct (.id (.direct (.var (i := 3) (A := .Sort .zero) rfl))
      (.direct (.var (i := 2) (A := .Var 0) rfl)) (.direct (.var (A := .Var 2) rfl))))
    rfl rfl (fun _ => rfl) h

theorem k_normal : HasNormalRepresentative D loops.raw e kGoal := by
  intro h
  obtain ⟨_,_,j⟩ := k_root h
  exact ⟨_,j,root_normal⟩

theorem uip_root (h : HasType D twice.raw e uipGoal) :
    ∃ m b, HasType D twice.raw (.J m b (.Var 0)) uipGoal := by
  apply suspend (A := .Var 3) (x := .Var 2) (e := e)
    (.direct (.var (i := 3) (A := .Sort .zero) rfl)) (.direct (.var (A := .Var 0) rfl))
    (.direct (.var (A := nextDomain) rfl)) (typed uip_type)
    (uip_shift [.Id (.Var 3) (.Var 2) (.Var 2)]) (uip_shift [fiber (.Var 3) (.Var 2), .Var 3])
    (.direct (.id (.direct (.var (i := 4) (A := .Sort .zero) rfl))
      (.direct (.var (i := 3) (A := .Var 0) rfl)) (.direct (.var (A := .Var 3) rfl))))
    rfl rfl (fun _ => rfl) h

theorem uip_normal : HasNormalRepresentative D twice.raw e uipGoal := by
  intro h
  obtain ⟨_,_,j⟩ := uip_root h
  exact ⟨_,j,root_normal⟩

end Spine

open Spine

/-- Apply the second loop argument to reflexivity directly. -/
theorem specialize_uip_k (h : HasType D [] f uipSchema) :
    HasType D loops.raw (.App (atLoops f) (.Refl (.Var 2) (.Var 1))) kGoal := by
  have x : HasType D points.raw (.Var 0) (.Var 1) := .direct (.var (A := .Var 0) rfl)
  have g := HasType.direct (Direct.app (.direct (.freshApp (.direct (.freshApp h)))) x)
  have r : HasType D loops.raw (.Refl (.Var 2) (.Var 1)) nextDomain :=
    .direct (.refl (.direct (.var (A := .Sort .zero) rfl)) (.direct (.var (A := .Var 0) rfl)))
  exact .direct (.app (.direct (.freshApp g)) r)

/-- Abstract the three slots of the loop context in telescope order. -/
theorem abstract_k {e} (h : HasType D loops.raw e kGoal) :
    HasType D [] (.Lam (.Sort .zero) (.Lam (.Var 0) (.Lam loopDomain e))) kSchema := by
  have v : Valid D .zero := by simp [Valid, Level.Canonical, Level.zero, Level.constant]
  have x : HasType D types.raw (.Var 0) (.Sort .zero) := .direct (.var (A := .Sort .zero) rfl)
  exact .direct (.lam (.direct (.sort v)) (.direct (.lam x (.direct (.lam (typed loop_type) h)))))

/-- Only a single J frame is needed to test both closed schemas. -/
def RootCoverage (D : Signature) :=
  ∀ m b, HasType D loops.raw (.J m b (.Var 0)) kGoal →
    Covers D loops (.J m b (.Var 0)) kGoal KFam

theorem root_iff : RootCoverage D ↔ ∀ f, ¬ HasType D [] f kSchema := by
  constructor
  · intro cover f h
    obtain ⟨m,b,j⟩ := k_root (specialize_k h)
    obtain ⟨_,_,_,d,c⟩ := cover m b j
    exact no_k_full (D := D) _ ⟨_,.change c d⟩
  · exact fun noK _ _ j => False.elim (noK _ (abstract_k j))

theorem blocked_k_iff :
    (∀ t, HasType D loops.raw t kGoal → Blocked t → Covers D loops t kGoal KFam) ↔
      RootCoverage D := by
  constructor
  · exact fun cover _ _ j => cover _ j .root
  · exact fun cover _ h _ => False.elim (root_iff.mp cover _ (abstract_k h))

theorem exclude_uip_root (cover : RootCoverage D) : ¬ HasType D [] f uipSchema :=
  fun h => root_iff.mp cover _ (abstract_k (specialize_uip_k h))

theorem exclude_k_spine (ng : Transparent D) (ok : StableTails D loops.raw)
    (norm : HasNormalRepresentative D loops.raw (fresh (fresh (fresh f))) kGoal)
    (stuck : ∀ t, HasType D loops.raw t kGoal → Blocked t → Covers D loops t kGoal KFam) :
    ¬ HasType D [] f kSchema := by
  apply exclude_k
  intro h
  obtain ⟨t,d,n⟩ := norm h
  exact ⟨t,.inr (stuck t d (normal_higher ng ok loopsTower .refl d n))⟩

theorem exclude_uip_spine (ng : Transparent D) (ok : StableTails D twice.raw)
    (norm : HasNormalRepresentative D twice.raw (fresh (atLoops f)) uipGoal)
    (stuck : ∀ t, HasType D twice.raw t uipGoal → Blocked t → Covers D twice t uipGoal UIPFam) :
    ¬ HasType D [] f uipSchema := by
  apply exclude_uip
  intro h
  obtain ⟨t,d,n⟩ := norm h
  exact ⟨t,.inr (stuck t d (normal_higher ng ok (pushTower loopsTower .loop)
    (.vars (by decide)) d n))⟩

end K1.Gpd.Interp.Test

namespace K1.Gpd.Interp.Test
namespace Spine

/-! Backwards search on *types*. A demand for T accepts any HasType
witness. First cross the optional final conversion, then follow a premise
whose witness does not occur in the conclusion type or in sibling premises.
In particular J follows the branch, even when the scrutinee is neutral.
The two phases prevent stacking conversions at unrelated universes. -/

def hasFst : Expr → Bool
  | .Fst _ => true
  | .Pi a b | .Lam a b | .Sigma a b | .App a b | .ElimEmpty a b | .Refl a b
  | .SRefl a b | .ElimSEmpty a b | .MkSquash a b => hasFst a || hasFst b
  | .Pair a b c | .Id a b c | .J a b c | .SEq a b c | .ElimSquash a b c =>
      hasFst a || hasFst b || hasFst c
  | .Snd a | .Squash a | .UnsquashEmpty a | .Succ a => hasFst a
  | .ElimNat a b c d => hasFst a || hasFst b || hasFst c || hasFst d
  | _ => false

/-- A substituted projection survives every binder it crosses. -/
theorem independent (B p q : Expr) (cut : Nat)
    (h : hasFst (B.subst [.Fst p] cut) = false) :
    B.subst [.Fst q] cut = B.subst [.Fst p] cut := by
  unfold Expr.subst Expr.replace at *
  induction B generalizing cut <;>
    simp only [Expr.mapVars, hasFst, Bool.or_eq_false_iff] at * <;> try rfl
  case Var i =>
    simp [Expr.shift, Expr.mapVars] at h ⊢
    split <;> try rfl
    split <;> try rfl
    simp_all [hasFst]
  all_goals try contradiction
  all_goals try rcases h with ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩
  all_goals try rcases h with ⟨⟨ha,hb⟩,hc⟩
  all_goals try rcases h with ⟨ha,hb⟩
  all_goals congr 1 <;> apply_assumption <;> assumption

inductive Need (D : Signature) : Ctx → Expr → Prop where
  | goal : Need D loops.raw kGoal
  | branch : Need D G T → TypeMatch D G (.App (.App m y) p) T →
      HasType D G p (.Id A x y) → JScope G A x H →
      HasType D H (fresh (fresh m)) (.Sort v) →
      Need D G (.App (.App m x) (.Refl A x))
  | fn : Need D G T → TypeMatch D G (B.subst [a]) T → HasType D G a A →
      Need D G (.Pi A B)
  | freshFn : Need D (A :: G) T → TypeMatch D (A :: G) B T → Need D G (.Pi A B)
  | body : Need D G T → TypeMatch D G (.Pi A B) T → HasType D G A (.Sort u) →
      Need D (A :: G) B
  | first : Need D G T → TypeMatch D G A T → Need D G (.Sigma A B)
  | project : Need D G T → TypeMatch D G S T →
      (∀ q, B.subst [.Fst q] = S) → Need D G (.Sigma A B)
  | second : Need D G T → TypeMatch D G R T → HasType D G R (.Sort u) →
      Conv D G (.Sort u) R (.Sigma A B) → HasType D G a A → Need D G (B.subst [a])
  | pack : Need D G T → TypeMatch D G (.Squash A) T → HasType D G A (.Sort u) →
      Need D G A
  | unpack : Need D G T → TypeMatch D G (.Empty u) T → Need D G (.Squash (.Empty u))
  | squashCase : Need D G T → TypeMatch D G (.Squash (.App m p)) T →
      HasType D G p (.Squash A) → HasType D (.Squash A :: G) (fresh m) (.Sort v) →
      Need D G (squashBranch A m)
  | natCase : Need D G T → TypeMatch D G (.App m n) T →
      HasType D (.Nat :: G) (fresh m) (.Sort v) → HasType D G s (natStep m) →
      HasType D G n .Nat → Need D G (.App m .Zero)

variable {D : Signature} {G : Ctx} {T S e : Expr}

private theorem finishDirect (h : Direct D G e S) (c : TypeMatch D G S T) :
    ∃ t, HasType D G t T := by
  rcases c with rfl | ⟨_,v⟩
  · exact ⟨_,.direct h⟩
  · exact ⟨_,.change h v⟩

/-- Plug any inhabitant into the missing premise. No substitution or
subject reduction property of the raw judgment is assumed. -/
theorem fill (d : Need D G T) (h : HasType D G e T) :
    ∃ t, HasType D loops.raw t kGoal := by
  induction d generalizing e with
  | goal => exact ⟨_,h⟩
  | branch _ c p j m ih => obtain ⟨_,t⟩ := finishDirect (.j p j m h) c; exact ih t
  | fn _ c a ih => obtain ⟨_,t⟩ := finishDirect (.app h a) c; exact ih t
  | freshFn _ c ih => obtain ⟨_,t⟩ := finishDirect (.freshApp h) c; exact ih t
  | body _ c a ih => obtain ⟨_,t⟩ := finishDirect (.lam a h) c; exact ih t
  | first _ c ih => obtain ⟨_,t⟩ := finishDirect (.fst h) c; exact ih t
  | project _ c eq ih =>
    have a := Direct.snd h
    rw [eq] at a
    obtain ⟨_,t⟩ := finishDirect a c
    exact ih t
  | second _ c r v a ih => obtain ⟨_,t⟩ := finishDirect (.pair r v a h) c; exact ih t
  | pack _ c a ih => obtain ⟨_,t⟩ := finishDirect (.mkSquash a h) c; exact ih t
  | unpack _ c ih => obtain ⟨_,t⟩ := finishDirect (.unsquashEmpty h) c; exact ih t
  | squashCase _ c p m ih => obtain ⟨_,t⟩ := finishDirect (.elimSquash p m h) c; exact ih t
  | natCase _ c m s n ih => obtain ⟨_,t⟩ := finishDirect (.elimNat m h s n) c; exact ih t

/-- Terminal principal types. The dependent projections and the empty
eliminators retain their operand because it occurs in the result type. -/
inductive Seed (D : Signature) (G : Ctx) : Expr → Prop where
  | slot {A : Expr} : G[i]? = some A → Seed D G (A.shift (i+1) 0)
  | global : InstanceOf D i ls → Seed D G (D.typeAt i ls)
  | formation : Direct D G A (.Sort u) → Seed D G (.Sort u)
  | unit : Valid D u → Seed D G (.Unit u)
  | number : Seed D G .Nat
  | diag : HasType D G A (.Sort u) → HasType D G x A → Seed D G (.Id A x x)
  | strict : HasType D G A (.Sort u) → HasType D G x A → Seed D G (.SEq A x x)
  | snd : HasType D G p (.Sigma A B) → hasFst (B.subst [.Fst p]) = true → Seed D G (B.subst [.Fst p])
  | empty : HasType D G t (.Empty u) → HasType D (.Empty u :: G) (fresh m) (.Sort v) →
      Seed D G (.App m t)
  | sempty : HasType D G t (.SEmpty u) → HasType D (.SEmpty u :: G) (fresh m) (.Sort v) →
      Seed D G (.App m t)

theorem seed_direct (s : Seed D G S) : ∃ t, Direct D G t S := by
  cases s with
  | slot h => exact ⟨_,.var h⟩
  | global h => exact ⟨_,.const h⟩
  | formation h => exact ⟨_,h⟩
  | unit h => exact ⟨_,.triv h⟩
  | number => exact ⟨_,.zero⟩
  | diag a x => exact ⟨_,.refl a x⟩
  | strict a x => exact ⟨_,.srefl a x⟩
  | snd p _ => exact ⟨_,.snd p⟩
  | empty t m => exact ⟨_,.elimEmpty t m⟩
  | sempty t m => exact ⟨_,.elimSEmpty t m⟩

/-- Before any descent or change, even a dependent second projection
cannot supply the target as a terminal type. -/
theorem no_goal_seed (ng : ∀ i, D.arity i = none) : ¬ Seed D loops.raw kGoal := by
  intro h
  generalize eq : kGoal = U at h
  cases h <;> try contradiction
  case slot i A lookup =>
    match i with
    | 0 | 1 | 2 | _ + 3 =>
      simp [loops, points, types, bindSort, extend, nil] at lookup <;>
        subst_vars <;> cases eq
  case diag => simp [kGoal] at eq; obtain ⟨_,rfl,r⟩ := eq; contradiction
  case global i ls inst =>
    have v := inst.1
    rw [ng] at v
    contradiction
  case snd p a b hp f => rw [← eq] at f; contradiction

def Hit (D : Signature) :=
  ∃ G T S, Need D G T ∧ TypeMatch D G S T ∧ Seed D G S

private theorem hit (s : Seed D G S) (c : TypeMatch D G S T) (d : Need D G T) :
    Hit D := ⟨_,_,_,d,c,s⟩

set_option maxHeartbeats 1000000 in
theorem descend (h : HasType D G e T) : Need D G T → Hit D := by
  apply HasType.rec
    (motive_1 := fun g _ t _ => Need D g t → Hit D)
    (motive_2 := fun g _ s _ => ∀ {t}, TypeMatch D g s t → Need D g t → Hit D)
    (motive_3 := fun _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := h)
  all_goals intros
  all_goals try exact True.intro
  · rename_i ih; intro d; exact ih (.inl rfl) d
  · rename_i v ih _; intro d; exact ih (.inr ⟨_,v⟩) d
  all_goals intro target c d
  · rename_i h; exact hit (.slot h) c d
  · rename_i a; exact hit (.global a) c d
  · rename_i a; exact hit (.formation (.sort a)) c d
  · rename_i a b _ _; exact hit (.formation (.pi a b)) c d
  · rename_i a b _ _; exact hit (.formation (.sigma a b)) c d
  · rename_i a _ _ ih; exact ih (.body d c a)
  · rename_i ih; exact ih (.freshFn d c)
  · rename_i a ih _; exact ih (.fn d c a)
  · rename_i r v a _ _ _ _ ih; exact ih (.second d c r v a)
  · rename_i ih; exact ih (.first d c)
  · rename_i g p A B hp ih
    cases eq : hasFst (B.subst [.Fst p]) with
    | true => exact hit (.snd hp eq) c d
    | false => exact ih (.project d c (fun q => independent B p q 0 eq))
  · rename_i a; exact hit (.formation (.unit a)) c d
  · rename_i a; exact hit (.unit a) c d
  · rename_i a; exact hit (.formation (.empty a)) c d
  · rename_i t m _ _; exact hit (.empty t m) c d
  · rename_i a x y _ _ _; exact hit (.formation (.id a x y)) c d
  · rename_i a x _ _; exact hit (.diag a x) c d
  · rename_i p j m _ _ _ ih; exact ih (.branch d c p j m)
  · rename_i a x y _ _ _; exact hit (.formation (.seq a x y)) c d
  · rename_i a x _ _; exact hit (.strict a x) c d
  · rename_i a; exact hit (.formation (.sempty a)) c d
  · rename_i t m _ _; exact hit (.sempty t m) c d
  · rename_i a _; exact hit (.formation (.squash a)) c d
  · rename_i a _ _ ih; exact ih (.pack d c a)
  · rename_i p m _ _ _ ih; exact ih (.squashCase d c p m)
  · rename_i ih; exact ih (.unpack d c)
  · exact hit (.formation .nat) c d
  · exact hit .number c d
  · exact hit .number c d
  · exact hit .number c d
  · rename_i m _ s n _ ih _ _; exact ih (.natCase d c m s n)

end Spine

open Spine

theorem hit_iff : Hit D ↔ ∃ f, HasType D [] f kSchema := by
  constructor
  · rintro ⟨_,_,_,d,c,s⟩
    obtain ⟨_,a⟩ := seed_direct s
    obtain ⟨_,b⟩ := finishDirect a c
    obtain ⟨_,h⟩ := fill d b
    exact ⟨_,abstract_k h⟩
  · rintro ⟨_,h⟩
    exact descend (specialize_k h) .goal

theorem root_iff_no_hit : RootCoverage D ↔ ¬ Hit D := by
  rw [root_iff, hit_iff]
  exact ⟨fun k ⟨_,h⟩ => k _ h, fun n _ h => n ⟨_,h⟩⟩

theorem exclude_k_no_hit (n : ¬ Hit D) : ¬ HasType D [] f kSchema :=
  fun h => n (hit_iff.mpr ⟨_,h⟩)

theorem exclude_uip_no_hit (n : ¬ Hit D) : ¬ HasType D [] f uipSchema :=
  fun h => n (descend (specialize_uip_k h) .goal)

end K1.Gpd.Interp.Test
