import K1.GpdRawTest

namespace K1.GpdRaw

open Raw Gpd.Interp.Test Gpd.Interp.Test.Spine

/-! Test free types by Nat. Each new point gets a fresh label. A path
declaration identifies two labels, so we keep substitutions for *every*
renaming of labels. We never decide connectedness in a semantic space. -/

private abbrev Key := (A : Space.{0}) → A.Point → Prop

private inductive Reach {A : Space.{0}} (x : A.Point) : Key where
  | intro {y : A.Point} : Nonempty (A.carrier.Id x.obj y.obj) → Reach x A y

variable {A : Space.{0}} {x y : A.Point} {G : Ctx} {σ : List Cell}
  {p q T f : Expr} {i : Nat}

private theorem connected (h : Nonempty (A.carrier.Id x.obj y.obj)) :
    Reach x = Reach y := by
  obtain ⟨a⟩ := h
  funext B z
  apply propext
  constructor
  · intro h
    cases h with | intro h =>
      obtain ⟨b⟩ := h
      exact .intro ⟨A.carrier.trans (A.carrier.symm a) b⟩
  · intro h
    cases h with | intro h =>
      obtain ⟨b⟩ := h
      exact .intro ⟨A.carrier.trans a b⟩

private theorem recover (h : Reach x = Reach y) : Nonempty (A.carrier.Id x.obj y.obj) := by
  have r : Reach x A y := by rw [h]; exact .intro ⟨A.carrier.refl _⟩
  cases r with | intro a => exact a

private abbrev Paint := Nat → Nat

private structure TestEnv (G : Ctx) (σ : List Cell) where
  run : Paint → Env
  key : Nat → Key
  fits : ∀ c, ∃ k, Fits k G (run c) (run c)
  code : ∀ {i n} {a : (Space.universeAt.{0} n).Point},
    σ[i]? = some (.code n a) → ∀ c, run c i = .Nat
  point : ∀ {i} {B : Space.{0}} {z : B.Point}, σ[i]? = some (.term B z) →
    ∀ c j, Number (run c i) j → ∃ l, key l = Reach z ∧ j = c l ∧ ∀ d, Number (run d i) (d l)

private theorem TestEnv.label (e : TestEnv G σ) (v : Value σ p A x)
    {c : Paint} {j} (h : Number (inst (e.run c) p) j) :
    ∃ l, e.key l = Reach x ∧ j = c l ∧ ∀ d, Number (inst (e.run d) p) (d l) := by
  cases v with
  | var r => simp only [inst_var] at h ⊢; exact e.point r c j h
  | refl =>
    change Number (.Refl _ _) _ at h
    cases h with | step s => cases s

private theorem TestEnv.extend (e : TestEnv G σ) (u : Paint → Paint)
    (k : Nat → Key) (same : ∀ l, ∃ j, k j = e.key l ∧ ∀ c, u c l = c j)
    (a : Paint → Expr) (z : Cell)
    (valid : ∀ c, ∃ n, At n (inst (e.run (u c)) T) (inst (e.run (u c)) T) (a c) (a c))
    (code : ∀ {n} {b : (Space.universeAt.{0} n).Point},
      z = .code n b → ∀ c, a c = .Nat)
    (point : ∀ {B : Space.{0}} {b : B.Point}, z = .term B b →
      ∀ c j, Number (a c) j → ∃ l, k l = Reach b ∧ j = c l ∧ ∀ d, Number (a d) (d l)) :
    Nonempty (TestEnv (T :: G) (z :: σ)) := by
  refine ⟨⟨fun c => push (a c) (e.run (u c)), k, ?_, ?_, ?_⟩⟩
  · intro c
    obtain ⟨m,h⟩ := e.fits (u c)
    obtain ⟨n,t⟩ := valid c
    exact ⟨max m n,.cons (h.lift (Nat.le_max_left _ _)) (t.lift (Nat.le_max_right _ _))⟩
  · intro i n b r c
    cases i with
    | zero => exact code (Option.some.inj r) c
    | succ i => exact e.code (by simpa using r : σ[i]? = some (.code n b)) _
  · intro i B b r c j h
    cases i with
    | zero => exact point (Option.some.inj r) c j h
    | succ i =>
      obtain ⟨l,d,w,W⟩ := e.point (by simpa using r : σ[i]? = some (.term B b)) (u c) j h
      obtain ⟨m,g,t⟩ := same l
      exact ⟨m,g.trans d,w.trans (t c),fun f => by rw [← t f]; exact W _⟩

private theorem selfAt {ρ : Env} {k n R} (h : Fits k G ρ ρ)
    (t : HasType bare G p T) (d : Decodes n (inst ρ T) R) :
    R [] (inst ρ p) (inst ρ p) :=
  ((Related.nil (fundamental t)).2 h).get d

private theorem TestEnv.path (e : TestEnv G σ)
    (t : HasType bare G (.Id T p q) (.Sort v)) (d : Domain σ T A)
    (l : Value σ p A x) (r : Value σ q A y) (a : Nonempty (A.carrier.Id x.obj y.obj)) :
    ∃ u : Paint → Paint, (∀ i, ∃ j, e.key j = e.key i ∧ ∀ c, u c i = c j) ∧
      ∀ c, ∃ n R, Decodes n (inst (e.run (u c)) T) R ∧
        R [] (inst (e.run (u c)) p) (inst (e.run (u c)) q) := by
  obtain ⟨v,ty,s,b,_⟩ := id_inv t
  cases d with
  | @var i _ _ w =>
    have nat (c) : inst (e.run c) (.Var i) = .Nat := (inst_var _ _).trans (e.code w c)
    have num (c) : Decodes 0 (inst (e.run c) (.Var i)) (leaf numbers) := by
      rw [nat c]; exact .nat
    obtain ⟨_,h⟩ := e.fits id
    obtain ⟨i,hi,_⟩ := selfAt h s (num id)
    obtain ⟨j,hj,_⟩ := selfAt h b (num id)
    -- Read labels before merging. The test expressions at base type
    -- are variables, hence their labels vary uniformly with the paint.
    obtain ⟨I,ki,_,L⟩ := e.label l hi
    obtain ⟨J,kj,_,R⟩ := e.label r hj
    have eq := ki.trans ((connected a).trans kj.symm)
    let m := fun z => if z = I then J else z
    refine ⟨fun c z => c (m z),fun z => ⟨m z,?_,fun _ => rfl⟩,?_⟩
    · unfold m; split
      · subst z; exact eq.symm
      · rfl
    · intro c
      refine ⟨0,_,num _,_,L _,?_⟩
      have em : m I = m J := by simp [m]
      change Number _ (c (m I))
      rw [em]
      exact R (fun z => c (m z))
  | id u _ _ =>
    refine ⟨id,fun i => ⟨i,rfl,fun _ => rfl⟩,fun c => ?_⟩
    obtain ⟨_,h⟩ := e.fits c
    obtain ⟨R,d,_⟩ := universe_iff.mp ((fundamental ty).type h)
    have hp := selfAt h s d
    have hq := selfAt h b d
    refine ⟨_,_,d,?_⟩
    change Decodes _ (.Id _ _ _) _ at d
    cases d with
    | step st => cases st
    | id => exact ⟨hp.1,hp.2.1,hq.2.2⟩

private theorem tests (ctx : Assigned G σ) (wf : K1.Context bare G) :
    Nonempty (TestEnv G σ) := by
  induction ctx with
  | nil =>
    exact ⟨⟨fun _ => Expr.Var,fun _ _ _ => False,fun _ => ⟨0,.nil⟩,
      by intros; contradiction,by intros; contradiction⟩⟩
  | @code G σ u c _ _ ih =>
    cases wf with
    | extend wf _ =>
      obtain ⟨e⟩ := ih wf
      refine e.extend id e.key (fun i => ⟨i,rfl,fun _ => rfl⟩)
        (fun _ => .Nat) _ (fun _ => ?_) (by intros; rfl) (by intros; contradiction)
      exact ⟨rank u + 1,_,.sort (Nat.lt_succ_self _),.sort (Nat.lt_succ_self _),
        universe_iff.mpr ⟨_,.nat,.nat⟩⟩
  | @term G σ T A _ d x ih =>
    cases wf with
    | extend wf t =>
      obtain ⟨e⟩ := ih wf
      cases d with
      | var w =>
        refine e.extend (fun c i => c (i+1)) (fun | 0 => Reach x | i+1 => e.key i)
          (fun i => ⟨i+1,rfl,fun _ => rfl⟩) (fun c => .NatLit (c 0)) _
          (fun c => ?_) (by intros; contradiction) ?_
        · rw [inst_var,e.code w]
          exact ⟨0,_,.nat,.nat,_,.lit,.lit⟩
        · intro B b eq c j h
          cases eq
          exact ⟨0,rfl,h.unique .lit,fun _ => .lit⟩
      | @id T A p a q b d l r =>
        obtain ⟨u,s,v⟩ := e.path t d l r ⟨x.obj.val⟩
        refine e.extend u e.key s (fun c => .Refl .Nat (inst (e.run (u c)) p)) _
          (fun c => ?_) (by intros; contradiction) ?_
        · obtain ⟨n,R,h,z⟩ := v c
          have w : Based (R []) (inst (e.run (u c)) p) (.Refl .Nat (inst (e.run (u c)) p)) :=
            ⟨_,_,.done (by intro _ st; cases st),(stable h).leftSelf z⟩
          exact ⟨n,_,.id h,.id h,z,w,w⟩
        · intro B b eq c j h
          cases h with | step st => cases st

/-- A path over a free type connects its assigned objects, even when
the path derivation ends with conversion. -/
theorem arrow_var (wf : K1.Context bare G) (ctx : Assigned G σ)
    (d : Domain σ (.Var i) A) (l : Value σ p A x) (r : Value σ q A y)
    (t : HasType bare G f (.Id (.Var i) p q)) :
    Nonempty (A.carrier.Id x.obj y.obj) := by
  obtain ⟨e⟩ := tests ctx wf
  obtain ⟨_,h⟩ := e.fits id
  cases d with
  | var w =>
    have n : Decodes 0 (inst (e.run id) (.Var i)) (leaf numbers) := by
      rw [inst_var,e.code w]; exact .nat
    obtain ⟨⟨j,a,b⟩,_⟩ := selfAt h t (.id n)
    obtain ⟨m,s,hm,_⟩ := e.label l a
    obtain ⟨k,u,hk,_⟩ := e.label r b
    have eq : m = k := hm.symm.trans hk
    exact recover (s.symm.trans (eq ▸ u))

/-- Only equality of parallel arrows over a free type remains.
The conclusion compares the carrier arrows, ignoring raw witnesses. -/
def ParallelSound : Prop :=
  ∀ {G σ i a b p q f} {A : Space.{0}} {x y : A.Point} {u v : (A.ident x y).Point},
    K1.Context bare G → Assigned G σ →
    Domain σ (.Var i) A → Value σ a A x → Value σ b A y →
    Value σ p (A.ident x y) u → Value σ q (A.ident x y) v →
    Direct bare G f (.Id (.Id (.Var i) a b) p q) → Elimination f →
    u.obj.val = v.obj.val

/-- At depth two or more, the underlying arrows are already proofs. -/
theorem arrow_higher {u v : (A.ident x y).Point}
    (s t : ((A.ident x y).ident u v).Point) :
    Nonempty (((A.ident x y).ident u v).carrier.Id s.obj t.obj) :=
  ⟨⟨⟨Subtype.ext (Subsingleton.elim (α := ULift (PLift (u.obj = v.obj))) _ _)⟩⟩⟩

theorem arrowSound_iff_parallel : ArrowSound ↔ ParallelSound := by
  constructor
  · intro h G σ i a b p q f A x y u v wf ctx d l r s t g e
    obtain ⟨z⟩ := h wf ctx (.id d l r) s t g e
    exact congrArg Subtype.val z.down.down
  · intro h G σ T p q f A x y wf ctx d l r g e
    cases d with
    | var w => exact arrow_var wf ctx (.var w) l r (.direct g)
    | id a b c =>
      cases a with
      | var w => exact ⟨⟨⟨Subtype.ext (h wf ctx (.var w) b c l r g e)⟩⟩⟩
      | id => exact arrow_higher _ _

theorem exclude_both_of_parallelSound {D : Signature} [Bare D] (law : ParallelSound)
    (ng : ∀ i, D.arity i = none) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) :=
  exclude_both_of_arrowSound (arrowSound_iff_parallel.mpr law) ng

end K1.GpdRaw
