import K1.GpdRawCoherence

namespace K1.GpdRaw

open Raw Gpd.Interp.Test Gpd.Interp.Test.Spine

variable {σ : List Cell} {G : Ctx} {A B : Space.{0}} {x : A.Point} {y : B.Point}
  {T a b p q f : Expr}

theorem Value.unique (l : Value σ a A x) (r : Value σ a B y) :
    Cell.term A x = Cell.term B y := by
  refine Value.rec
    (motive_1 := fun t X _ => ∀ {Y}, Domain σ t Y → X = Y)
    (motive_2 := fun t X z _ => ∀ {Y} {w : Y.Point}, Value σ t Y w →
      Cell.term X z = Cell.term Y w) ?_ ?_ ?_ ?_ (t := l) r
  · intros; rename_i h; intro _ k
    cases k with | var w => cases Option.some.inj (h.symm.trans w); rfl
  · intros; rename_i d l r; intro _ k
    cases k with | id e s t => cases d e; cases l s; cases r t; rfl
  · intros; rename_i h; intro _ _ k
    cases k with | var w => exact Option.some.inj (h.symm.trans w)
  · intros; rename_i d l; intro _ _ k
    cases k with | refl e s => cases d e; cases l s; rfl

theorem Domain.unique (d : Domain σ T A) (e : Domain σ T B) : A = B := by
  induction T generalizing A B with
  | Var =>
    cases d with | var h =>
      cases e with | var k => cases Option.some.inj (h.symm.trans k); rfl
  | Id _ _ _ ih _ _ =>
    cases d with | id d l r =>
      cases e with | id e s t =>
        cases ih d e
        cases l.unique s
        cases r.unique t
        rfl
  | _ => cases d

theorem Domain.weaken (d : Domain σ T A) (c : Cell) :
    Domain (c :: σ) (T.shift 1 0) A := by
  apply Domain.rec
    (motive_1 := fun t X _ => Domain (c :: σ) (t.shift 1 0) X)
    (motive_2 := fun t X z _ => Value (c :: σ) (t.shift 1 0) X z) (t := d)
  · intro i n u h
    exact .var (i := i+1) (c := u) (by simpa using h)
  · intros; rename_i d l r; exact .id d l r
  · intro i A x h
    exact .var (i := i+1) (by simpa using h)
  · intro T A a x _ _ d l
    have e : inst (erase (c :: σ)) (T.shift 1 0) = inst (erase σ) T := by
      rw [inst_shift]; rfl
    have h := Value.refl d l
    rw [e] at h
    exact h

private theorem shift_more (T : Expr) (n k : Nat) :
    (T.shift n k).shift 1 k = T.shift (n+1) k := by
  simp only [Expr.shift]
  induction T generalizing k <;> simp only [Expr.mapVars, *] <;> try rfl
  case Var i =>
    by_cases h : i < k
    · simp [h,Expr.shift,Expr.mapVars]
    · simp [h,Expr.shift,Expr.mapVars,show ¬ i+n < k by omega,Nat.add_assoc]

theorem Assigned.lookup (ctx : Assigned G σ) {i : Nat} (w : G[i]? = some T) :
    (∃ u, T = .Sort u) ∨ ∃ B, Domain σ (T.shift (i+1) 0) B ∧ Nonempty B.Point := by
  induction ctx generalizing i with
  | nil => simp at w
  | code c _ _ ih =>
    cases i with
    | zero => cases Option.some.inj w; exact .inl ⟨_,rfl⟩
    | succ i =>
      refine (ih (i := i) (by simpa using w)).imp_right ?_
      rintro ⟨B,d,z⟩
      rw [← shift_more]
      exact ⟨B,d.weaken (.code _ c),z⟩
  | term _ d x ih =>
    cases i with
    | zero => cases Option.some.inj w; exact .inr ⟨_,d.weaken (.term _ x),⟨x⟩⟩
    | succ i =>
      refine (ih (i := i) (by simpa using w)).imp_right ?_
      rintro ⟨B,d,z⟩
      rw [← shift_more]
      exact ⟨B,d.weaken (.term _ x),z⟩

/-- In a nonempty well-formed telescope the binder application rule
tests even a final change, without a weakening theorem for HasType. -/
theorem arrowSound_iff_typed : ArrowSound ↔
    ∀ {G σ T p q f} {A : Space.{0}} {x y : A.Point},
      K1.Context bare G → Assigned G σ → Domain σ T A →
      Value σ p A x → Value σ q A y → HasType bare G f (.Id T p q) →
      Nonempty (A.carrier.Id x.obj y.obj) := by
  constructor
  · intro law G σ T p q f A x y wf ctx d l r h
    cases wf with
    | empty =>
      cases ctx
      cases l with
      | var w => simp at w
      | refl _ v =>
        have bad {t X} (e : Domain [] t X) : False := by
          induction t generalizing X with
          | Var => cases e with | var w => simp at w
          | Id _ _ _ ih _ _ => cases e with | id a _ _ => exact ih a
          | _ => cases e
        exact (bad d).elim
    | extend g t => exact law (.extend g t) ctx d l r (.freshApp (.direct (.lam t h))) .app
  · intro law G σ T p q f A x y wf ctx d l r h _
    exact law wf ctx d l r (.direct h)

variable {z : A.Point}

/-- Direct introductions already give the required arrow, including
a variable whose stored domain lives in a shorter telescope. -/
theorem direct_leaf (ctx : Assigned G σ) (d : Domain σ T A)
    (l : Value σ p A x) (r : Value σ q A z) (h : Direct bare G f (.Id T p q))
    (leaf : (∃ i, f = .Var i) ∨ ∃ C a, f = .Refl C a) :
    Nonempty (A.carrier.Id x.obj z.obj) := by
  rcases leaf with ⟨i,rfl⟩|⟨C,a,rfl⟩
  · generalize eq : Expr.Id T p q = S at h
    cases h with
    | var w =>
      rcases ctx.lookup w with ⟨u,rfl⟩|⟨B,e,b⟩
      · contradiction
      · rw [← eq] at e
        cases (Domain.id d l r).unique e
        obtain ⟨v⟩ := b
        exact ⟨v.obj.val⟩
  · cases h
    cases l.unique r
    exact ⟨A.carrier.refl _⟩

/-- The only exits from typed weak-head evaluation. A computation may
continue at its unique reduct. At a leaf only a change of type needs
attention, and at a neutral the forcing context ends at a variable J. -/
inductive Boundary (G : Ctx) (ρ : Env) (T : Expr) : Expr → Option Expr → Prop where
  | compute {e g} : HasType bare G e T → Step bare e g → Boundary G ρ T e (some g)
  | stuck {e} : HasType bare G e T → Frozen ρ e → Boundary G ρ T e none
  | change {e S u} : Direct bare G e S → Conv bare G (.Sort u) S T →
      ((∃ i, e = .Var i) ∨ ∃ C a, e = .Refl C a) → Boundary G ρ T e none

def Resumes (G : Ctx) (T : Expr) : Option Expr → Prop
  | some g => HasType bare G g T
  | none => False

/-- A local alternative to a subject reduction theorem. No preservation
of typing is needed when the assigned arrows already agree. -/
def BoundarySound : Prop :=
  ∀ {G σ ρ i a b p q f next} {A : Space.{0}} {x y : A.Point}
    {u v : (A.ident x y).Point},
    K1.Context bare G → Assigned G σ → Collapse G σ ρ →
    Domain σ (.Var i) A → Value σ a A x → Value σ b A y →
    Value σ p (A.ident x y) u → Value σ q (A.ident x y) v →
    Boundary G ρ (.Id (.Id (.Var i) a b) p q) f next →
    Resumes G (.Id (.Id (.Var i) a b) p q) next ∨ u.obj.val = v.obj.val

private theorem Boundary.typed {ρ n} (h : Boundary G ρ T f n) : HasType bare G f T := by
  cases h with
  | compute t _ | stuck t _ => exact t
  | change t c _ => exact .change t c

/-- A finite induction principle for all typed paths. The result may
depend on the target, but not on a choice of its inhabitant. -/
theorem Collapse.induct_path {ρ} (e : Collapse G σ ρ) (ctx : Assigned G σ)
    (d : Domain σ T A) (l : Value σ p A x) (r : Value σ q A z)
    (h : HasType bare G f (.Id T p q)) {P : Prop}
    (introPath : Nonempty (A.carrier.Id x.obj z.obj) → P)
    (localStep : ∀ {g n}, Boundary G ρ (.Id T p q) g n → Resumes G (.Id T p q) n ∨ P) :
    P := by
  obtain ⟨w,t,b⟩ := e.open_path h
  induction t with
  | more s _ ih =>
    rcases localStep (.compute h s) with k|k
    · exact ih k b
    · exact k
  | @done g _ =>
    have leaf : ((∃ i, g = Expr.Var i) ∨ ∃ C a, g = Expr.Refl C a) → P := by
      intro j
      cases h with
      | direct t => exact introPath (direct_leaf ctx d l r t j)
      | change t c => exact (localStep (.change t c j)).resolve_left id
    cases b with
    | var => exact leaf (.inl ⟨_,rfl⟩)
    | refl => exact leaf (.inr ⟨_,_,rfl⟩)
    | frozen k => exact (localStep (.stuck h k)).resolve_left id

theorem probe_iff_boundary : ProbeSound ↔ BoundarySound := by
  rw [← transport_iff_probe,← parallel_iff_transport,← arrowSound_iff_parallel]
  constructor
  · intro law G σ ρ i a b p q f next A x y u v wf ctx _ d l r s t h
    obtain ⟨k⟩ := arrowSound_iff_typed.mp law wf ctx (.id d l r) s t h.typed
    exact .inr (congrArg Subtype.val k.down.down)
  · intro law
    apply arrowSound_iff_parallel.mpr
    intro G σ i a b p q f A x y u v wf ctx d l r s t h _
    obtain ⟨ρ,e⟩ := ctx.collapse wf
    exact e.induct_path ctx (.id d l r) s t (.direct h)
      (fun ⟨k⟩ => congrArg Subtype.val k.down.down)
      (fun b => law wf ctx e d l r s t b)

theorem exclude_both_of_boundarySound {D : Signature} [Bare D] (law : BoundarySound)
    (ng : ∀ i, D.arity i = none) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) :=
  exclude_both_of_probeSound (probe_iff_boundary.mpr law) ng

/-- The actual BZ₂ assignment is itself a collapse. Its only path
slot is the nonidentity loop, erased to reflexivity. -/
theorem loop_collapse : Collapse loops.raw oneLoop (erase oneLoop) := by
  refine ⟨assignedOne.fits,?_,?_⟩
  · intro i n c h
    match i with
    | 0 | 1 => cases Option.some.inj h
    | 2 => rfl
    | i+3 => change ([] : List Cell)[i]? = some _ at h; simp at h
  · intro i
    match i with
    | 0 => exact .inl (.path (T := .Unit .zero) (a := .Triv .zero))
    | 1 => exact .inl .point
    | 2 => exact .inl .unit
    | i+3 => exact .inr rfl

theorem double_path (h : HasType bare loops.raw f kGoal) :
    ∃ C a, Whnf bare (inst (erase oneLoop) f) (.Refl C a) ∧ Raw.path a := by
  have d : Domain oneLoop (.Var 2) Space.circle := .var (c := Space.circleCode 0) rfl
  have a : Value oneLoop (.Var 1) Space.circle Space.pt := .var rfl
  obtain ⟨_,g⟩ := assignedOne.fits
  obtain ⟨C,b,w,r⟩ := (raw_path (.var (x := Space.twist) (i := 0) rfl)
    (.refl d a) ((Domain.id d a a).covers assignedOne _) (fundamental h) g).2
  exact ⟨C,b,w,r.2.path⟩

private theorem after_open {g v : Expr} (t : Whnf bare f g)
    (w : Whnf bare (inst (erase oneLoop) f) v) :
    Whnf bare (inst (erase oneLoop) g) v := by
  induction t with
  | done => exact w
  | more s _ ih =>
    have e := inst_step (fun _ => rfl) (erase oneLoop) s
    cases w with
    | done no => exact (no _ e).elim
    | more r w => cases step_unique r e; exact ih w

/-- Even after losing typing, a candidate reduces either to a frozen J
or to reflexivity on an argument that itself normalizes as a path. -/
theorem loop_normal (h : HasType bare loops.raw f kGoal) :
    ∃ g, Whnf bare f g ∧ (Frozen (erase oneLoop) g ∨
      ∃ C a z, g = .Refl C a ∧ Whnf bare a z ∧ Result (erase oneLoop) z) := by
  obtain ⟨C,a,w,p⟩ := double_path h
  obtain ⟨z,t,r⟩ := loop_collapse.open_path h
  refine ⟨z,t,?_⟩
  have k := after_open t w
  cases r with
  | frozen b => exact .inl b
  | @var i T b e =>
    rw [inst_var,e] at k
    cases whnf_unique k (.done (by intro _ s; cases s))
    match i with
    | 0 =>
      change Expr.Refl (.Unit .zero) (.Triv .zero) = .Refl C a at e
      cases e
      obtain ⟨_,_,w⟩ := p
      cases w with | more s => cases s
    | 1 | 2 => contradiction
    | i+3 => contradiction
  | @refl U b =>
    change Whnf bare (.Refl _ (inst _ b)) _ at k
    cases whnf_unique k (.done (by intro _ s; cases s))
    obtain ⟨z,t,r⟩ := loop_collapse.reflect_path p
    exact .inr ⟨_,_,z,rfl,t,r⟩

/-- The fixed operational obstruction. In the computation case this
requires an actual failure of subject reduction at the very next step. -/
inductive LoopBreak : Prop where
  | loss {e g} : HasType bare loops.raw e kGoal → Step bare e g →
      (¬ HasType bare loops.raw g kGoal) → LoopBreak
  | stuck {e} : HasType bare loops.raw e kGoal → Frozen (erase oneLoop) e → LoopBreak
  | change {C a z u} : Direct bare loops.raw (.Refl C a) (.Id C a a) →
      Conv bare loops.raw (.Sort u) (.Id C a a) kGoal →
      Whnf bare a z → Result (erase oneLoop) z → LoopBreak

theorem no_loopBreak_iff : ¬ LoopBreak ↔ ∀ f, ¬ HasType bare loops.raw f kGoal := by
  constructor
  · intro law f h
    obtain ⟨w,t,b⟩ := loop_normal h
    induction t with
    | more s _ ih => exact law (.loss h s (fun k => ih k b))
    | done =>
      rcases b with k | ⟨C,a,z,rfl,t,r⟩
      · exact law (.stuck h k)
      · cases h with
        | direct d => cases d
        | change d c =>
          cases d with
          | refl ty a => exact law (.change (.refl ty a) c t r)
  · intro law b
    cases b with
    | loss h _ _ | stuck h _ => exact law _ h
    | change d c _ _ => exact law _ (.change d c)

/-- The operational test is necessary and sufficient for each signature
without globals. Both directions erase all level parameters to zero. -/
theorem no_loopBreak_iff_exclusion {D : Signature} [Bare D] (ng : ∀ i, D.arity i = none) :
    ¬ LoopBreak ↔
      (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) := by
  rw [no_loopBreak_iff]
  constructor
  · intro law
    have sub := zeroLevels (F := bare) ng
    exact ⟨fun _ h => law _ (specialize_k (h.substLevel sub)),
      fun _ h => law _ (specialize_uip_k (h.substLevel sub))⟩
  · intro law f h
    exact law.1 _ ((abstract_k h).substLevel (zeroLevels (F := D) (fun _ => rfl)))

end K1.GpdRaw
