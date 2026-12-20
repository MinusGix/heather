import K1.GpdRaw

namespace K1.GpdRaw

open Raw Gpd.Interp Gpd.Interp.Test Gpd.Interp.Test.Spine

/-! Valuations for telescopes of free types, points and iterated
paths. A cell records its semantic value as well as its raw erasure.
Raw.Fits alone forgets the choice of arrow in a path slot. -/

inductive Cell where
  | code (n : Nat) (c : (Space.universeAt.{0} n).Point)
  | term (A : Space.{0}) (x : A.Point)

def Cell.erase : Cell → Expr
  | .code _ c => c.raw
  | .term _ x => x.raw

def erase : List Cell → Env
  | [] => Expr.Var
  | x :: xs => push x.erase (erase xs)

/- Rigid type and endpoint presentations. Only the test telescope
and the final type have this grammar. Derivations are unrestricted. -/
mutual
inductive Domain (σ : List Cell) : Expr → Space.{0} → Prop where
  | var {n} {c : (Space.universeAt.{0} n).Point} :
      σ[i]? = some (.code n c) → Domain σ (.Var i) c.obj.2
  | id : Domain σ T A → Value σ a A x → Value σ b A y →
      Domain σ (.Id T a b) (A.ident x y)

inductive Value (σ : List Cell) : Expr → (A : Space.{0}) → A.Point → Prop where
  | var : σ[i]? = some (.term A x) → Value σ (.Var i) A x
  | refl : Domain σ T A → Value σ a A x →
      Value σ (.Refl T a) (A.ident x x) (A.refl x (inst (erase σ) T))
end

inductive Assigned : Ctx → List Cell → Prop where
  | nil : Assigned [] []
  | code {u : Level} (c : (Space.universeAt.{0} (rank u)).Point) :
      (∀ a, c.obj.1 [] = c.obj.2.rel a) →
      Assigned G σ → Assigned (.Sort u :: G) (.code _ c :: σ)
  | term : Assigned G σ → Domain σ T A → (x : A.Point) →
      Assigned (T :: G) (.term A x :: σ)

variable {σ : List Cell} {G : Ctx} {A : Space.{0}} {x y : A.Point} {T S f p q : Expr}
private theorem erase_lookup {i : Nat} {c : Cell} (h : σ[i]? = some c) :
    erase σ i = c.erase := by
  induction σ generalizing i with
  | nil => simp at h
  | cons a σ ih =>
    cases i with
    | zero => simp at h; cases h; rfl
    | succ i => exact ih (by simpa using h)

theorem Value.raw (h : Value σ p A x) : inst (erase σ) p = x.raw := by
  induction p generalizing A with
  | Var i => cases h with
    | var e => rw [inst_var]; exact erase_lookup e
  | Refl T a _ ih =>
    cases h with
    | refl _ v =>
      change Expr.Refl _ (inst _ a) = _
      rw [ih v]
      rfl
  | _ => cases h

/-- A point in the decorated space lies over a class of the raw
decoding. For an identity this only asks for the source class. -/
def Covers (σ : List Cell) (T : Expr) (A : Space.{0}) (x : A.Point) :=
  ∃ n R, Decodes n (inst (erase σ) T) R ∧ R [] = A.rel x.obj

theorem raw_path {a b : Expr} (l : Value σ a A x) (r : Value σ b A y)
    (d : Covers σ T A x) (t : Sound G f (.Id T a b))
    {k} (h : Fits k G (erase σ) (erase σ)) :
    A.rel x.obj x.raw y.raw ∧ Based (A.rel x.obj) x.raw (inst (erase σ) f) := by
  obtain ⟨_,R,e,z⟩ := d
  obtain ⟨n,s⟩ := t k
  obtain ⟨_,i,_,w⟩ := s h
  change Decodes n (.Id (inst _ T) (inst _ a) (inst _ b)) _ at i
  rw [l.raw,r.raw] at i
  cases i with
  | step s => cases s
  | id u =>
    cases unique u e
    rw [← z]
    exact ⟨w.1,w.2.1⟩

/-- Exactly the extra information required beyond raw soundness to
lift an identity realizer is an arrow in the semantic carrier. -/
theorem lift_iff {a b : Expr} (l : Value σ a A x) (r : Value σ b A y)
    (d : Covers σ T A x) (t : Sound G f (.Id T a b))
    {k} (h : Fits k G (erase σ) (erase σ)) :
    (∃ u : (A.ident x y).Point, u.raw = inst (erase σ) f) ↔
      Nonempty (A.carrier.Id x.obj y.obj) := by
  obtain ⟨e,w⟩ := raw_path l r d t h
  exact ⟨fun ⟨u,_⟩ => ⟨u.obj.val⟩,fun ⟨i⟩ => ⟨⟨⟨i,e⟩,_,w,w⟩,rfl⟩⟩

theorem Covers.ident {a b : Expr} (h : Covers σ T A x)
    (l : Value σ a A x) (r : Value σ b A y) (u : (A.ident x y).Point) :
    Covers σ (.Id T a b) (A.ident x y) u := by
  obtain ⟨n,R,d,e⟩ := h
  refine ⟨n,_,Code.id d,?_⟩
  change (fun p q => R [] (inst _ a) (inst _ b) ∧ Based (R []) (inst _ a) p ∧
    Based (R []) (inst _ a) q) = _
  rw [l.raw,r.raw,e]
  exact funext fun _ => funext fun _ => propext ⟨And.right,fun z => ⟨u.obj.property,z⟩⟩

private theorem code_rel {n i : Nat} {c : (Space.universeAt.{0} n).Point}
    (h : Assigned G σ) (e : σ[i]? = some (.code n c)) :
    ∀ a, c.obj.1 [] = c.obj.2.rel a := by
  induction h generalizing i with
  | nil => simp at e
  | code _ r _ ih =>
    cases i with
    | zero => cases Option.some.inj e; exact r
    | succ i => exact ih (by simpa using e)
  | term _ _ _ ih =>
    cases i with
    | zero => simp at e
    | succ i => exact ih (by simpa using e)

theorem Domain.covers (h : Assigned G σ) (d : Domain σ T A) (u : A.Point) :
    Covers σ T A u := by
  induction T generalizing A with
  | Var i =>
    cases d with
    | @var _ _ c e =>
      unfold Covers
      rw [inst_var,erase_lookup e]
      exact ⟨_,_,c.valid.1,code_rel h e _⟩
  | Id T _ _ ih _ _ =>
    cases d with
    | id a l r => exact (ih a _).ident l r u
  | _ => cases d

theorem Assigned.fits (h : Assigned G σ) : ∃ k, Fits k G (erase σ) (erase σ) := by
  induction h with
  | nil => exact ⟨0,.nil⟩
  | @code G σ u c _ _ ih =>
    obtain ⟨k,g⟩ := ih
    let n := max k (rank u + 1)
    have e : rank u < n := Nat.le_max_right _ _
    have a : At n (.Sort u) (.Sort u) c.raw c.raw :=
      ⟨_,.sort e,.sort e,universe_iff.mpr ⟨_,c.valid.1,c.valid.2⟩⟩
    exact ⟨n,.cons (g.lift (Nat.le_max_left _ _)) a⟩
  | @term G σ T A h d x ih =>
    obtain ⟨k,g⟩ := ih
    obtain ⟨n,R,t,e⟩ := d.covers h x
    have a : At n (inst (erase σ) T) (inst (erase σ) T) x.raw x.raw :=
      ⟨_,t,t,by rw [e]; exact x.valid⟩
    exact ⟨max k n,.cons (g.lift (Nat.le_max_left _ _)) (a.lift (Nat.le_max_right _ _))⟩

/-- The remaining semantic preservation obligation. No raw reduction or
existence of a raw realizer is required in the conclusion. -/
def ArrowSound : Prop :=
  ∀ {G σ T p q f} {A : Space.{0}} {x y : A.Point},
    K1.Context bare G → Assigned G σ →
    Domain σ T A → Value σ p A x → Value σ q A y →
    Direct bare G f (.Id T p q) → Elimination f →
    Nonempty (A.carrier.Id x.obj y.obj)

theorem realize_elim (law : ArrowSound) (wf : K1.Context bare G) (ctx : Assigned G σ)
    (d : Domain σ T A)
    (l : Value σ p A x) (r : Value σ q A y)
    (t : Direct bare G f (.Id T p q)) (e : Elimination f) :
    ∃ u : (A.ident x y).Point, u.raw = inst (erase σ) f := by
  obtain ⟨_,h⟩ := ctx.fits
  exact (lift_iff l r (d.covers ctx x) (fundamental (.direct t)) h).mpr (law wf ctx d l r t e)

private def pointCells : List Cell := [.term Space.circle Space.pt, .code 0 (Space.circleCode 0)]
private def oneLoop := Cell.term Space.loops Space.twist :: pointCells
private def twoLoops := Cell.term Space.loops Space.stay :: oneLoop

private theorem assignedOne : Assigned loops.raw oneLoop :=
  .term (A := Space.loops) (T := .Id (.Var 1) (.Var 0) (.Var 0))
    (.term (A := Space.circle) (T := .Var 0) (.code (u := .zero) (Space.circleCode 0) (fun _ => rfl) .nil)
      (.var (c := Space.circleCode 0) rfl) Space.pt)
    (.id (x := Space.pt) (y := Space.pt) (.var (c := Space.circleCode 0) rfl)
      (.var rfl) (.var rfl)) Space.twist

private theorem assignedTwo : Assigned twice.raw twoLoops :=
  .term (A := Space.loops) (T := .Id (.Var 2) (.Var 1) (.Var 1)) assignedOne
    (.id (x := Space.pt) (y := Space.pt) (.var (c := Space.circleCode 0) rfl)
      (.var rfl) (.var rfl)) Space.stay

private theorem raw_context {Γ : Scope} (h : Gpd.Interp.Context bare Γ) :
    K1.Context bare Γ.raw := by
  induction h with
  | nil => exact .empty
  | sort _ v ih => exact .extend ih (.direct (.sort v))
  | snoc _ d ih => exact .extend ih (typed d)

private theorem zeroValid : Valid bare .zero :=
  ⟨⟨.nil,by simp [Level.zero,Level.constant]⟩,by simp [Level.zero,Level.constant]⟩

private theorem noK (law : ArrowSound) (h : HasType bare [] f kSchema) : False := by
  have d : Direct bare loops.raw (fresh (fresh (fresh f))) kGoal :=
    .freshApp (.direct (.freshApp (.direct (.freshApp h))))
  have c : Domain oneLoop (.Var 2) Space.circle := .var (c := Space.circleCode 0) rfl
  have a : Value oneLoop (.Var 1) Space.circle Space.pt := .var rfl
  obtain ⟨z,_⟩ := realize_elim law (raw_context (loop_context zeroValid)) assignedOne (.id c a a)
    (.var (i := 0) rfl) (.refl c a) d .app
  exact Space.separate z

private theorem noUIP (law : ArrowSound) (h : HasType bare [] f uipSchema) : False := by
  have x : HasType bare points.raw (.Var 0) (.Var 1) := .direct (.var (A := .Var 0) rfl)
  have g := HasType.direct (Direct.app (.direct (.freshApp (.direct (.freshApp h)))) x)
  have d : Direct bare twice.raw (fresh (atLoops f)) uipGoal :=
    .freshApp (.direct (.freshApp g))
  have c : Domain twoLoops (.Var 3) Space.circle := .var (c := Space.circleCode 0) rfl
  have a : Value twoLoops (.Var 2) Space.circle Space.pt := .var rfl
  obtain ⟨z,_⟩ := realize_elim law (raw_context (twice_context zeroValid)) assignedTwo (.id c a a)
    (.var (i := 1) rfl) (.var (i := 0) (x := Space.stay) rfl) d .app
  exact Space.separate z

private theorem eraseLevels {D : Signature} (ng : ∀ i, D.arity i = none) :
    LevelSubst D bare (fun _ => .zero) where
  valid _ := ⟨⟨.nil, by simp [Level.zero, Level.constant]⟩,
    by simp [Level.zero, Level.constant]⟩
  inst i := by have e := i.1; rw [ng] at e; contradiction
  typeAt i := by have e := i.1; rw [ng] at e; contradiction
  bodyAt i := by have e := i.1; rw [ng] at e; contradiction

theorem exclude_both_of_arrowSound {D : Signature} (law : ArrowSound)
    (ng : ∀ i, D.arity i = none) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) :=
  ⟨fun _ h => noK law (h.substLevel (eraseLevels ng)),
   fun _ h => noUIP law (h.substLevel (eraseLevels ng))⟩

end K1.GpdRaw
