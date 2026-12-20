import K1.RawConv

namespace K1.Raw

open Gpd.Interp.Test.Spine

variable {A B S T x y : Expr} {n : Nat} {R : Tree}

private theorem identityInst (e : Expr) (d := 0) : inst Expr.Var e d = e := by
  unfold inst
  induction e generalizing d <;> simp only [Expr.mapVars, *] <;> try rfl
  case Var i =>
    split
    · rfl
    · simp [Expr.shift, Expr.mapVars, Nat.sub_add_cancel (show d ≤ i by omega)]

theorem closedConv (c : Conv bare [] A x y) : Same A x y := by
  simpa only [identityInst] using (fundamentalConv c).2 (k := 0) (ρ := Expr.Var) .nil

private theorem closedTerm (t : HasType bare [] x A) : Same A x x :=
  closedConv (.nil t)

private theorem notNumber : ¬ numbers .Nat .Nat := by
  rintro ⟨_,h,_⟩
  cases h with | step s => cases s

/-- The domain observation would itself be numbers, so the fiber at
the type Nat would have to be both empty and inhabited. -/
private theorem notNode {r D F} (e : node r D F = leaf numbers) : False := by
  have a : D [] = numbers := congrFun e [none]
  have b : node r D F [some .Nat] .Zero .Zero := by
    rw [e]
    exact ⟨0,.zero,.zero⟩
  exact notNumber (a ▸ (show D [] .Nat .Nat from b.1))

private theorem notPath {C a} (w : Whnf bare .Zero (.Refl C a)) : False := by
  cases w with | more s => cases s

private theorem notPacked {D} (w : packed D .Zero) : False := by
  obtain ⟨_,_,h,_⟩ := w
  cases h with | more s => cases s

private theorem rigidNat (h : Decodes n A R) (e : R = leaf numbers) : ToNat bare A := by
  have z : R [] .Zero .Zero := by rw [e]; exact ⟨0,.zero,.zero⟩
  have bad : ¬ R [] .Nat .Nat := by rw [e]; exact notNumber
  induction h with
  | step s _ ih => exact .step s (ih e z bad)
  | nat => exact .done
  | pi | sigma => exact False.elim (notNode e)
  | sort =>
    obtain ⟨_,d,_⟩ := universe_iff.mp z
    cases d with | step s => cases s
  | unit => exact False.elim (bad trivial)
  | empty | sempty => exact False.elim z
  | seq => exact False.elim (bad z)
  | id =>
    obtain ⟨_,_,w,_⟩ := z.2.1
    exact False.elim (notPath w)
  | squash => exact False.elim (notPacked z.1)

private theorem natTree (t : ToNat bare T) (d : Decodes n T R) : R = leaf numbers := by
  induction t with
  | done => exact unique d (n := n) (m := 0) .nat
  | step s _ ih => exact ih ((Code.after s).mp d)

/-- The whole observation tree distinguishes Nat even from dependent
types with extensionally similar sets of realizers. -/
theorem toNat_iff_of_universe (h : universeRel n S T) : ToNat bare S ↔ ToNat bare T := by
  obtain ⟨_,a,b⟩ := universe_iff.mp h
  exact ⟨fun t => rigidNat b (natTree t a), fun t => rigidNat a (natTree t b)⟩

private theorem activeUniverse (e : Active bare S T) : ∃ n, universeRel n S T := by
  cases e with
  | change c d =>
    obtain ⟨_,a,b⟩ := universe_iff.mp (closedConv c).sort
    exact ⟨_,Same.sort ⟨_,_,b,b,(closedConv d).get a⟩⟩
  | app c d h =>
    obtain ⟨_,a⟩ := closedConv c
    obtain ⟨_,b⟩ := closedConv d
    obtain ⟨_,l,_,r⟩ := a.app b
    rw [h] at l
    exact ⟨_,At.sort ⟨_,l,l,r⟩⟩
  | fst c =>
    obtain ⟨_,a⟩ := closedConv c
    exact ⟨_,a.projections.1.sort⟩
  | snd c h =>
    obtain ⟨_,a⟩ := closedConv c
    obtain ⟨_,l,_,r⟩ := a.projections.2
    rw [h] at l
    exact ⟨_,At.sort ⟨_,l,l,r⟩⟩

theorem active_toNat (e : Active bare S T) : ToNat bare S ↔ ToNat bare T := by
  obtain ⟨_,h⟩ := activeUniverse e
  exact toNat_iff_of_universe h

private theorem pathUniverse {p H m v} (w : HasType bare [] p (.Id A x y)) (j : JScope [] A x H)
    (t : HasType bare H (fresh (fresh m)) (.Sort v)) :
    universeRel (rank v) (.App (.App m x) (.Refl A x)) (.App (.App m y) p) := by
  obtain ⟨_,a⟩ := fundamental w 0
  have e := (motiveJ (p := p) (y := y) j (fundamental t)
    (Fits.nil (k := 0) (ρ := Expr.Var)) (a .nil)).2
  simp only [identityInst] at e
  exact e

theorem path_toNat {p H m v} (w : HasType bare [] p (.Id A x y)) (j : JScope [] A x H)
    (t : HasType bare H (fresh (fresh m)) (.Sort v)) :
    ToNat bare (.App (.App m y) p) ↔ ToNat bare (.App (.App m x) (.Refl A x)) :=
  (toNat_iff_of_universe (pathUniverse w j t)).symm

private theorem natUniverse {m v} (t : HasType bare [.Nat] (fresh m) (.Sort v))
    (r : Number x n) (s : Number y n) :
    universeRel (rank v) (.App m x) (.App m y) := by
  have e := (fundamental t).type (k := 0) (ρ := push x Expr.Var) (σ := push y Expr.Var)
    (.cons .nil ⟨_,.nat,.nat,n,r,s⟩)
  rw [inst_fresh, inst_fresh, identityInst] at e
  exact e

theorem nat_toNat {m v} (t : HasType bare [.Nat] (fresh m) (.Sort v))
    (r : Number x n) (s : Number y n) :
    ToNat bare (.App m x) ↔ ToNat bare (.App m y) :=
  toNat_iff_of_universe (natUniverse t r s)

/-- The remaining possible transitions retain the entire source trace.
For Nat induction the index must represent a strictly positive number. -/
inductive Crossing : Prop where
  | pair {A B : Expr} : Trace bare [] (.Sigma A B) → HasType bare [] a A →
      HasType bare [] b (B.subst [a]) → HasType bare [] (.Sigma A B) (.Sort u) →
      ToNat bare (B.subst [a]) → Crossing
  | pack {A : Expr} : Trace bare [] (.Squash A) → HasType bare [] A (.Sort u) →
      HasType bare [] a A → ToNat bare A → Crossing
  | succ : Trace bare [] (.App m t) → HasType bare [.Nat] (fresh m) (.Sort v) →
      HasType bare [] s (natStep m) → HasType bare [] t .Nat → Number t (i+1) →
      ToNat bare (.App m .Zero) → ¬ ToNat bare (.App m t) → Crossing

theorem entry_iff_crossing : NatEntry bare ↔ Crossing := by
  constructor
  · rintro ⟨S,T,r,e,h,bad⟩
    cases e with
    | compare _ _ c =>
      exact False.elim (bad (c.elim (fun a => (active_toNat a).mpr h)
        (fun a => (active_toNat a).mp h)))
    | pair a b c => exact .pair r a b c h
    | pack a t => exact .pack r a t h
    | path p j m => exact False.elim (bad ((path_toNat p j m).mpr h))
    | nat m s t =>
      obtain ⟨i,w,_⟩ := (closedTerm t).number
      cases i with
      | zero => exact False.elim (bad ((nat_toNat m w .zero).mpr h))
      | succ => exact .succ r m s t w h bad
  · intro c
    cases c with
    | pair r a b c h =>
      exact ⟨_,_,r,.pair a b c,h,by intro t; cases t with | step e => cases e⟩
    | pack r a t h =>
      exact ⟨_,_,r,.pack a t,h,by intro u; cases u with | step e => cases e⟩
    | succ r m s t _ h bad => exact ⟨_,_,r,.nat m s t,h,bad⟩

open Gpd.Interp.Test

theorem exclude_both_of_no_crossing {D : Signature} (h : ¬ Crossing)
    (ng : ∀ i, D.arity i = none) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) :=
  exclude_both_of_no_nat_entry (fun e => h (entry_iff_crossing.mp e)) ng

/-! Cut a trace at the loss of a lambda realizer. This tests the root
relation, including when the type itself is not in head normal form. -/

private inductive Stuck : Expr → Prop where
  | left {A : Expr} : Stuck (.Fst (.Lam A b))
  | right {A : Expr} : Stuck (.Snd (.Lam A b))
  | fst : Stuck p → Stuck (.Fst p)
  | snd : Stuck p → Stuck (.Snd p)
  | app : Stuck f → Stuck (.App f a)

private theorem Stuck.stop (h : Stuck x) (s : Step bare x y) : False := by
  induction h generalizing y with
  | left | right => cases s <;> rename_i t <;> cases t
  | fst h ih | snd h ih | app h ih =>
    cases s <;> first | exact ih (by assumption) | cases h

private theorem Stuck.noCode (h : Stuck x) (d : Decodes n x R) : False := by
  cases d with
  | step s => exact h.stop s
  | _ => cases h

/-- A stuck projection can realize a type only if its root relates
every pair of expressions. This includes empty-domain functions. -/
private theorem totalOfStuck (d : Decodes n T R) (h : Stuck x) (r : R [] x x) :
    ∀ a b, R [] a b := by
  induction d generalizing x with
  | step _ _ ih => exact ih h r
  | sort =>
    obtain ⟨_,c,_⟩ := universe_iff.mp r
    exact False.elim (h.noCode c)
  | unit | seq => exact fun _ _ => r
  | empty | sempty => exact False.elim r
  | pi d _ _ _ ih =>
    intro f g a b e
    exact ih a ((stable d).leftSelf e) (.app h) (r a a ((stable d).leftSelf e)) _ _
  | sigma _ _ eq i j =>
    have u := i (.fst h) r.1
    intro a b
    refine ⟨u _ _,?_⟩
    dsimp only
    rw [eq _ _ (u (.Fst a) (.Fst x))]
    exact j _ r.1 (.snd h) r.2 _ _
  | nat =>
    obtain ⟨_,w,_⟩ := r
    cases w with
    | step s => exact False.elim (h.stop s)
    | _ => cases h
  | id =>
    obtain ⟨_,_,w,_⟩ := r.2.1
    cases w with
    | more s => exact False.elim (h.stop s)
    | done => cases h
  | squash =>
    obtain ⟨_,_,w,_⟩ := r.1
    cases w with
    | more s => exact False.elim (h.stop s)
    | done => cases h

/-- Whenever the root of a decoding is inhabited, it has a lambda realizer. -/
def AdmitsLambda (T : Expr) : Prop :=
  ∀ {n R}, Decodes n T R → ∀ x, R [] x x → ∃ A b, R [] (.Lam A b) (.Lam A b)

private theorem etaStep (f a : Expr) :
    Step bare (.App (.Lam .Nat (inst (push f Expr.Var) (fresh (.Var 0)) 1)) a) (.App f a) := by
  have h := inst_body (push f Expr.Var) (fresh (.Var 0)) a
  rw [inst_fresh, inst_var] at h
  exact h ▸ (Step.beta (D := bare) (A := .Nat)
    (b := inst (push f Expr.Var) (fresh (.Var 0)) 1) (x := a))

theorem admitsLambda_pi : AdmitsLambda (.Pi A B) := by
  intro n R d f h
  cases d with
  | step s => cases s
  | pi a b =>
    refine ⟨.Nat,inst (push f Expr.Var) (fresh (.Var 0)) 1,?_⟩
    intro x y e
    have t := stable (b x ((stable a).leftSelf e))
    exact (t.step (etaStep f x)).mpr ((t.right (etaStep f y)).mpr (h x y e))

theorem admitsLambda_pair (a : HasType bare [] x A)
    (s : HasType bare [] (.Sigma A B) (.Sort u)) (l : AdmitsLambda (.Sigma A B))
    (b : HasType bare [] y (B.subst [x])) :
    ∀ z w, Same (B.subst [x]) z w := by
  obtain ⟨_,d,_⟩ := universe_iff.mp (closedTerm s).sort
  have p := closedTerm (.direct (.pair s (.nil s) a b))
  obtain ⟨_,_,r⟩ := l d _ (p.get d)
  cases d with
  | step e => cases e
  | sigma i j eq =>
    have t := totalOfStuck i .left r.1
    have v := j x (t x x)
    intro z w
    refine ⟨_,_,v,v,?_⟩
    rw [eq _ _ (t x _)]
    exact totalOfStuck (j _ r.1) .right r.2 _ _

private theorem lambdaTransfer (d : Decodes n S R) (e : Decodes n T R)
    (h : AdmitsLambda S) : AdmitsLambda T := by
  intro k Q f x a
  cases unique e f
  exact h d x a

theorem admitsLambda_iff_of_universe (h : universeRel n S T) :
    AdmitsLambda S ↔ AdmitsLambda T := by
  obtain ⟨_,d,e⟩ := universe_iff.mp h
  exact ⟨lambdaTransfer d e, lambdaTransfer e d⟩

private theorem residualUniverse (r : Residual bare [] S T) : ∃ n, universeRel n S T := by
  have h : Fits 0 [] Expr.Var Expr.Var := .nil
  cases r with
  | change a b => exact activeUniverse (.change a b)
  | app a b e => exact activeUniverse (.app a b e)
  | fst a => exact activeUniverse (.fst a)
  | snd a e => exact activeUniverse (.snd a e)
  | sigma a b =>
    have q := (Related.binders (fundamentalConv a) (fundamentalConv b) h).2
    simp only [identityInst] at q
    exact ⟨_,q⟩
  | id a b c | seq a b c =>
    have q := Related.identities (fundamentalConv a) (fundamentalConv b) (fundamentalConv c) h
    simp only [identityInst] at q
    first | exact ⟨_,q.1⟩ | exact ⟨_,q.2⟩
  | squash a =>
    obtain ⟨_,d,e⟩ := universe_iff.mp (closedConv a).sort
    exact ⟨_,universe_iff.mpr ⟨_,.squash d,.squash e⟩⟩

private theorem lambdaStep (s : Step bare S T) : AdmitsLambda S ↔ AdmitsLambda T :=
  ⟨fun h _ _ d => h (.step s d), fun h _ _ d => h ((Code.after s).mp d)⟩

private theorem noLambdaPack (a : HasType bare [] A (.Sort u)) (b : HasType bare [] x A) :
    ¬ AdmitsLambda (.Squash A) := by
  intro l
  obtain ⟨_,d,_⟩ := universe_iff.mp (closedTerm a).sort
  have p := closedTerm (.direct (.mkSquash a b))
  obtain ⟨_,_,r⟩ := l (.squash d) _ (p.get (.squash d))
  obtain ⟨_,_,w,_⟩ := r.1
  cases w with | more s => cases s

theorem noLambdaNat : ¬ AdmitsLambda .Nat := by
  intro l
  obtain ⟨_,_,_,w,_⟩ := l (n := 0) .nat .Zero ⟨0,.zero,.zero⟩
  cases w with | step s => cases s

/-- A realizer at zero propagates to every numerical instance, even
when it has no typing derivation. -/
theorem realizeNatMotive {m v s t b} (a : HasType bare [.Nat] (fresh m) (.Sort v))
    (step : HasType bare [] s (natStep m)) (w : Number t n)
    (z : Same (.App m .Zero) b b) : ∃ y, Same (.App m t) y y := by
  obtain ⟨_,d⟩ := fundamental step 0
  have u := d (Fits.nil (ρ := Expr.Var) (σ := Expr.Var))
  have go (i : Nat) : ∃ x y, Number x i ∧ Same (.App m x) y y := by
    induction i with
    | zero => exact ⟨_,_,.zero,z⟩
    | succ i ih =>
      obtain ⟨x,y,r,k,e⟩ := ih
      have f := natBranch (m := m) (s := s) (s' := s) u r r
        (by simpa only [identityInst] using e : At k (.App (inst Expr.Var m) x)
          (.App (inst Expr.Var m) x) y y)
      simp only [identityInst] at f
      exact ⟨_,_,.succ r,_,f⟩
  obtain ⟨_,y,r,_,_,l,_,h⟩ := go n
  obtain ⟨_,p,q⟩ := universe_iff.mp (natUniverse a r w)
  cases unique l p
  exact ⟨y,_,_,q,q,h⟩

def LambdaRealizer (T : Expr) : Prop :=
  ∃ A b, Same T (.Lam A b) (.Lam A b)

/-- A lambda witness forces a Pi head unless the root relation is total. -/
theorem LambdaRealizer.shape (h : LambdaRealizer T) :
    (∃ A B, Whnf bare T (.Pi A B)) ∨ ∀ x y, Same T x y := by
  obtain ⟨a,b,n,R,d,_,r⟩ := h
  suffices (∃ A B, Whnf bare T (.Pi A B)) ∨ ∀ x y, R [] x y from
    this.imp_right fun u x y => ⟨n,R,d,d,u x y⟩
  induction d with
  | step s d ih =>
    exact (ih d r).imp_left fun ⟨A,B,w⟩ => ⟨A,B,.more s w⟩
  | pi => exact .inl ⟨_,_,.done (by intro _ e; cases e)⟩
  | sigma i j eq =>
    have t := totalOfStuck i .left r.1
    right
    intro x y
    refine ⟨t _ _,?_⟩
    dsimp only
    rw [eq _ _ (t (.Fst x) (.Fst (.Lam a b)))]
    exact totalOfStuck (j _ r.1) .right r.2 _ _
  | sort =>
    obtain ⟨_,c,_⟩ := universe_iff.mp r
    cases c with | step s => cases s
  | unit | seq => exact .inr fun _ _ => r
  | empty | sempty => exact False.elim r
  | nat =>
    obtain ⟨_,w,_⟩ := r
    cases w with | step s => cases s
  | id =>
    obtain ⟨_,_,w,_⟩ := r.2.1
    cases w with | more s => cases s
  | squash =>
    obtain ⟨_,_,w,_⟩ := r.1
    cases w with | more s => cases s

private theorem lambdaOfSame (l : AdmitsLambda T) (w : Same T x x) : LambdaRealizer T := by
  obtain ⟨_,_,d,_,r⟩ := w
  obtain ⟨A,b,h⟩ := l d x r
  exact ⟨A,b,_,_,d,d,h⟩

/-- The first loss of lambda realizability in the empty context.
Both projection rules retain the actual typed pair. -/
inductive LambdaExit : Prop where
  | fst {A B : Expr} : Trace bare [] A → HasType bare [] p (.Sigma A B) →
      LambdaRealizer A → ¬ AdmitsLambda (.Sigma A B) → LambdaExit
  | snd {A B : Expr} : Trace bare [] (B.subst [.Fst p]) → HasType bare [] p (.Sigma A B) →
      LambdaRealizer (B.subst [.Fst p]) → ¬ AdmitsLambda (.Sigma A B) → LambdaExit
  | succ : Trace bare [] (.App m t) → HasType bare [.Nat] (fresh m) (.Sort v) →
      HasType bare [] s (natStep m) → HasType bare [] t .Nat → Number t (i+1) →
      LambdaRealizer (.App m t) → ¬ AdmitsLambda (.App m .Zero) → LambdaExit

private def KeepsLambda (G : Ctx) (T : Expr) := G = [] → ¬ ¬ AdmitsLambda T

private theorem keepsResidual {G} (e : Residual bare G S T) :
    KeepsLambda G S ↔ KeepsLambda G T := by
  cases G with
  | cons => exact ⟨fun _ e => (nomatch e), fun _ e => nomatch e⟩
  | nil =>
    obtain ⟨_,q⟩ := residualUniverse e
    unfold KeepsLambda
    rw [admitsLambda_iff_of_universe q]

private theorem traceLambda {G} (no : ¬ LambdaExit) (r : Trace bare G T) : KeepsLambda G T := by
  induction r with
  | loop => exact fun e => nomatch e
  | step e _ ih => exact fun g n => ih g fun l => n ((lambdaStep e).mp l)
  | back e _ ih => exact fun g n => ih g fun l => n ((lambdaStep e).mpr l)
  | pi => exact fun _ n => n admitsLambda_pi
  | conv c _ ih =>
    rintro rfl n
    exact ih rfl fun l => n ((admitsLambda_iff_of_universe (closedConv c).sort).mp l)
  | residual _ _ e _ ih => exact (keepsResidual e).mp ih
  | reverse _ _ e _ ih => exact (keepsResidual e).mpr ih
  | binder | restore | app | body => exact fun e => nomatch e
  | fst p r ih =>
    rintro rfl n
    apply ih rfl
    intro l
    exact no (.fst r p (lambdaOfSame l (closedTerm (.direct (.fst p)))) n)
  | snd p r ih =>
    rintro rfl n
    apply ih rfl
    intro l
    exact no (.snd r p (lambdaOfSame l (closedTerm (.direct (.snd p)))) n)
  | pair a b s _ ih =>
    rintro rfl n
    apply ih rfl
    intro l
    apply n
    intro k R d _ _
    exact ⟨.Nat,.Zero,(admitsLambda_pair a s l b _ _).get d⟩
  | pack a x _ ih =>
    rintro rfl
    exact False.elim (ih rfl (noLambdaPack a x))
  | path p j m _ ih =>
    rintro rfl n
    exact ih rfl fun l => n ((admitsLambda_iff_of_universe (pathUniverse p j m)).mpr l)
  | nat m s t r ih =>
    rintro rfl n
    obtain ⟨i,w,_⟩ := (closedTerm t).number
    cases i with
    | zero => exact ih rfl fun l => n ((admitsLambda_iff_of_universe (natUniverse m w .zero)).mp l)
    | succ =>
      apply ih rfl
      intro l
      apply n
      intro k R d x h
      obtain ⟨_,u⟩ := realizeNatMotive m s w ⟨k,R,d,d,h⟩
      exact False.elim (no (.succ r m s t w (lambdaOfSame l u) n))
  | squashCase _ _ _ _ _ => exact fun _ n => n admitsLambda_pi
  | unpack p =>
    rintro rfl
    exact False.elim (consistent (.direct (.unsquashEmpty p)))
  | empty p =>
    rintro rfl
    exact False.elim (consistent p)
  | sempty p =>
    rintro rfl
    exact False.elim ((closedTerm p).get (n := 0) .sempty)

theorem no_crossing_of_no_lambda_exit (h : ¬ LambdaExit) : ¬ Crossing :=
  fun c => traceLambda h (entry_iff_crossing.mpr c).trace rfl noLambdaNat

theorem exclude_both_of_no_lambda_exit {D : Signature} (h : ¬ LambdaExit)
    (ng : ∀ i, D.arity i = none) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) :=
  exclude_both_of_no_crossing (no_crossing_of_no_lambda_exit h) ng

/-! Each of the three original cases can be appended after reaching Nat.
In particular a proof excluding even one unrestricted case suffices. -/

theorem crossing_iff_pair_trace : Crossing ↔ Trace bare [] (.Sigma .Nat .Nat) :=
  entry_iff_crossing.symm.trans natEntry_iff_pair_trace

theorem crossing_iff_pack_trace : Crossing ↔ Trace bare [] (.Squash .Nat) := by
  constructor
  · intro c
    have r := (entry_iff_crossing.mpr c).trace
    have b : HasType bare [] (.MkSquash .Nat .Zero) (.Squash .Nat) :=
      .direct (.mkSquash (.direct .nat) (.direct .zero))
    have s := HasType.direct (D := bare) (G := [])
      (Direct.sigma (.direct .nat) (.direct (.squash (.direct .nat))))
    exact .pair (B := .Squash .Nat) (.direct .zero) b s
      (.fst (.direct (.pair s (.nil s) (.direct .zero) b)) r)
  · intro r
    exact .pack r (.direct .nat) (.direct .zero) .done

def PositiveCrossing : Prop :=
  ∃ m t s v i, Trace bare [] (.App m t) ∧ HasType bare [.Nat] (fresh m) (.Sort v) ∧
    HasType bare [] s (natStep m) ∧ HasType bare [] t .Nat ∧ Number t (i+1) ∧
    ToNat bare (.App m .Zero) ∧ ¬ ToNat bare (.App m t)

private def universeMotive := Expr.Lam .Nat (.Sort .zero)
private def nextType := Expr.Lam .Nat (.Lam (fresh universeMotive) (.Squash .Nat))
private def familyAt (x : Expr) := Expr.ElimNat universeMotive .Nat nextType x
private def switchType := Expr.Lam .Nat (familyAt (.Var 0))

private theorem universeBeta {G x} (a : HasType bare G x .Nat) :
    Conv bare G (.Sort Level.zero.succ) (.App universeMotive x) (.Sort .zero) := by
  have v : Valid bare .zero := by simp [Valid, Level.Canonical, Level.zero, Level.constant]
  exact Conv.single (.direct (.app (B := .Sort Level.zero.succ)
    (.direct (.lam (.direct .nat) (.direct (.sort v)))) a)) (.direct (.sort v))
    (.compute (.beta (b := .Sort .zero)))

private theorem familyTyping {G x} (a : HasType bare G x .Nat) :
    Direct bare G (familyAt x) (.App universeMotive x) := by
  have e := universeBeta (G := .Nat :: G) (x := .Var 0) (.direct (.var (A := .Nat) rfl))
  have w := universeBeta (G := fresh universeMotive :: .Nat :: G) (x := .Succ (.Var 1))
    (.direct (.succ (.direct (.var (A := .Nat) rfl))))
  exact .elimNat e.left (.change .nat (universeBeta (.direct .zero)).symm)
    (.direct (.lam (.direct .nat) (.direct (.lam e.left
      (.change (.squash (.direct .nat)) w.symm))))) a

private theorem switchBeta {G x} (a : HasType bare G x .Nat) :
    Conv bare G (.Sort .zero) (.App switchType x) (familyAt x) := by
  have v : HasType bare (.Nat :: G) (.Var 0) .Nat := .direct (.var (A := .Nat) rfl)
  have h := HasType.change (familyTyping v) (universeBeta v)
  refine Conv.single (.direct (.app (B := .Sort .zero) (.direct (.lam (.direct .nat) h)) a))
    (.change (familyTyping a) (universeBeta a)) (.compute ?_)
  have e := Step.beta (D := bare) (A := .Nat) (b := familyAt (.Var 0)) (x := x)
  simpa only [familyAt, Expr.subst, Expr.replace, Expr.mapVars, Expr.shift_zero] using e

private theorem switchSucc :
    Conv bare [fresh switchType,.Nat] (.Sort .zero)
      (.App switchType (.Succ (.Var 1))) (.Squash .Nat) := by
  let G := [fresh switchType,Expr.Nat]
  have a : HasType bare G (.Var 1) .Nat := .direct (.var (A := .Nat) rfl)
  have f : HasType bare G nextType (.Pi .Nat (.Pi (fresh universeMotive) (.Sort .zero))) :=
    .direct (.lam (.direct .nat) (.direct (.lam
      (universeBeta (.direct (.var (A := .Nat) rfl))).left (.direct (.squash (.direct .nat))))))
  have g : HasType bare G (.Lam (.App universeMotive (.Var 1)) (.Squash .Nat))
      (.Pi (.App universeMotive (.Var 1)) (.Sort .zero)) :=
    .direct (.lam (universeBeta a).left (.direct (.squash (.direct .nat))))
  have h := HasType.direct (familyTyping a)
  have b := switchBeta (.direct (.succ a))
  have i := HasType.direct (Direct.app (B := .Sort .zero)
    (HasType.direct (Direct.app f a)) h)
  have j := HasType.direct (Direct.app g h)
  exact b.trans ((Conv.single b.right i (.compute .succ)).trans
    ((Conv.single i j (.compute (.appFn (.beta (b := .Lam (fresh universeMotive)
      (.Squash .Nat)))))).trans (Conv.single j (.direct (.squash (.direct .nat)))
        (.compute (.beta (b := .Squash .Nat))))))

theorem crossing_iff_positive : Crossing ↔ PositiveCrossing := by
  constructor
  · intro c
    have r := crossing_iff_pack_trace.mp c
    have m := switchBeta (G := [.Nat]) (x := .Var 0) (.direct (.var (A := .Nat) rfl))
    have s : HasType bare [] (.Lam .Nat (.Lam (fresh switchType) (.MkSquash .Nat .Zero)))
        (natStep switchType) :=
      .direct (.lam (.direct .nat) (.direct (.lam m.left
        (.change (.mkSquash (.direct .nat) (.direct .zero)) switchSucc.symm))))
    have e : Step bare (.App switchType (.Succ .Zero)) (familyAt (.Succ .Zero)) :=
      .beta (b := familyAt (.Var 0))
    have f : Step bare (familyAt (.Succ .Zero))
        (.App (.App nextType .Zero) (familyAt .Zero)) := .succ
    have g : Step bare (.App (.App nextType .Zero) (familyAt .Zero))
        (.App (.Lam (.App universeMotive .Zero) (.Squash .Nat)) (familyAt .Zero)) :=
      .appFn (.beta (b := .Lam (fresh universeMotive) (.Squash .Nat)))
    have h : Step bare (.App (.Lam (.App universeMotive .Zero) (.Squash .Nat))
        (familyAt .Zero)) (.Squash .Nat) := .beta (b := .Squash .Nat)
    refine ⟨switchType,.Succ .Zero,_,_,0,.back e (.back f (.back g (.back h r))),
      m.left,s,.direct (.succ (.direct .zero)),.succ .zero,
      .step (.beta (b := familyAt (.Var 0))) (.step .zero .done),?_⟩
    rw [ToNat.after e, ToNat.after f, ToNat.after g, ToNat.after h]
    intro t
    cases t with | step u => cases u
  · rintro ⟨_,_,_,_,_,r,m,s,t,w,z,h⟩
    exact .succ r m s t w z h

/-! Limits of the raw interpretation. Any two realizers of one
identity type are related, even if they have different syntax. -/

private theorem thin {p q} (a : Decodes n (.Id A x y) R)
    (l : R [] p p) (r : R [] q q) : R [] p q := by
  cases a with
  | step s => cases s
  | id => exact ⟨l.1,l.2.1,r.2.2⟩

theorem Sound.pathIrrel {G p q} (s : Sound G p (.Id A x y)) (t : Sound G q (.Id A x y)) :
    Sound G (.Refl (.Id A x y) p) (.Id (.Id A x y) p q) := by
  intro k
  obtain ⟨n,u⟩ := s k
  obtain ⟨_,v⟩ := t k
  refine ⟨n,fun {ρ σ} h => ?_⟩
  obtain ⟨D,l,r,z⟩ := u h
  obtain ⟨_,i,_,w⟩ := v h
  cases unique l i
  have d := stable l
  have a := thin (A := inst ρ A) (x := inst ρ x) (y := inst ρ y)
    l (d.leftSelf z) (d.leftSelf w)
  have e : D [] (inst ρ p) (inst ρ q) = D [] (inst σ p) (inst σ q) :=
    propext ⟨fun _ => d.trans (d.symm z) (d.trans a w),fun _ => a⟩
  refine ⟨_,.id l,?_,a,⟨_,_,.done ?_,d.leftSelf z⟩,⟨_,_,.done ?_,z⟩⟩
  · have o := d.based z
    unfold inst at e o
    rw [e,o]
    exact .id r
  all_goals intro _ g; cases g

/-- Soundness alone cannot separate either schema from typable terms. -/
theorem schemas_realized : (∃ f, Sound [] f kSchema) ∧ (∃ f, Sound [] f uipSchema) := by
  have a : Sound [] (.Sort .zero) (.Sort Level.zero.succ) := Sound.sort
  have b : Sound [.Sort .zero] (.Var 0) (.Sort .zero) := Sound.var (A := .Sort .zero) rfl
  have c : Sound [.Var 0,.Sort .zero] (.Var 1) (.Sort .zero) :=
    Sound.var (A := .Sort .zero) rfl
  have x : Sound [.Var 0,.Sort .zero] (.Var 0) (.Var 1) := Sound.var (A := .Var 0) rfl
  constructor
  · have y : Sound loops.raw (.Var 1) (.Var 2) := Sound.var (A := .Var 0) rfl
    have p : Sound loops.raw (.Var 0) (.Id (.Var 2) (.Var 1) (.Var 1)) :=
      Sound.var (A := loopDomain) rfl
    exact ⟨_,a.lam (b.lam ((c.identities x x).1.lam (p.pathIrrel y.refl.1)))⟩
  · let G : Ctx := [.Var 1,.Var 0,.Sort .zero]
    let P := Expr.Id (.Var 2) (.Var 1) (.Var 0)
    let Q := Expr.Id (.Var 3) (.Var 2) (.Var 1)
    have d : Sound G P (.Sort .zero) :=
      (Sound.identities (Sound.var (i := 2) (A := .Sort .zero) rfl)
        (Sound.var (i := 1) (A := .Var 0) rfl) (Sound.var (i := 0) (A := .Var 1) rfl)).1
    have e : Sound (P :: G) Q (.Sort .zero) :=
      (Sound.identities (Sound.var (i := 3) (A := .Sort .zero) rfl)
        (Sound.var (i := 2) (A := .Var 0) rfl) (Sound.var (i := 1) (A := .Var 1) rfl)).1
    have p : Sound (Q :: P :: G) (.Var 1) (.Id (.Var 4) (.Var 3) (.Var 2)) :=
      Sound.var (A := P) rfl
    have q : Sound (Q :: P :: G) (.Var 0) (.Id (.Var 4) (.Var 3) (.Var 2)) :=
      Sound.var (A := Q) rfl
    exact ⟨_,a.lam (b.lam (c.lam (d.lam (e.lam (p.pathIrrel q)))))⟩

/-! A positive exit requires no assumption that K is typable. At zero require
a pair of K and Nat. At successors require just K. The step can discard
the number on the first iteration and pass K through thereafter. -/

section
set_option maxHeartbeats 1000000

private abbrev one := Level.zero.succ
private abbrev two := one.succ

private theorem maxOne : one.max .zero = one := by
  have e := congrArg Level.params Level.max_zero_zero
  exact congrArg (Level.mk 1) e

private theorem maxSelf : one.max one = one := by
  have e := congrArg Level.params Level.max_zero_zero
  exact congrArg (Level.mk 1) e

private theorem smallKDirect {G} : Direct bare G kSchema (.Sort one) := by
  have v : Valid bare .zero := by simp [Valid, Level.Canonical, Level.zero, Level.constant]
  have a : HasType bare (.Sort .zero :: G) (.Var 0) (.Sort .zero) :=
    .direct (.var (A := .Sort .zero) rfl)
  have b : HasType bare (.Var 0 :: .Sort .zero :: G) (.Var 1) (.Sort .zero) :=
    .direct (.var (A := .Sort .zero) rfl)
  have x : HasType bare (.Var 0 :: .Sort .zero :: G) (.Var 0) (.Var 1) :=
    .direct (.var (A := .Var 0) rfl)
  let H := loopDomain :: .Var 0 :: .Sort .zero :: G
  have c : HasType bare H (.Var 2) (.Sort .zero) := .direct (.var (A := .Sort .zero) rfl)
  have y : HasType bare H (.Var 1) (.Var 2) := .direct (.var (A := .Var 0) rfl)
  have p : HasType bare H (.Var 0) (.Id (.Var 2) (.Var 1) (.Var 1)) :=
    .direct (.var (A := loopDomain) rfl)
  have h := Direct.pi (.direct (.sort v)) (.direct (.pi a (.direct (.pi
    (.direct (.id b x x)) (.direct (.id (.direct (.id c y y)) p (.direct (.refl c y))))))))
  rw [Level.max_zero_zero, Level.max_zero_zero, maxOne] at h
  exact h

private theorem smallK {G} : HasType bare G kSchema (.Sort one) := .direct smallKDirect

private def baseK := Expr.Sigma kSchema .Nat

private theorem baseTyped {G} : Direct bare G baseK (.Sort one) := by
  have h := Direct.sigma (smallK (G := G)) (.direct .nat)
  rw [maxOne] at h
  exact h

private def codesK := Expr.Lam .Nat (.Sort one)
private def constK := Expr.Lam .Nat (.Lam (fresh codesK) kSchema)
private def recK (x : Expr) := Expr.ElimNat codesK baseK constK x

/-- The motive switches from a pair at zero to the K schema at every successor. -/
def exitMotive := Expr.Lam .Nat (recK (.Var 0))
private def atK (x : Expr) := Expr.App exitMotive x

private theorem codesKBeta {G x} (a : HasType bare G x .Nat) :
    Conv bare G (.Sort two) (.App codesK x) (.Sort one) := by
  have v : Valid bare one := by
    simp [Valid, Level.Canonical, one, Level.succ, Level.add, Level.zero, Level.constant]
  exact Conv.single (.direct (.app (B := .Sort two)
    (.direct (.lam (.direct .nat) (.direct (.sort v)))) a)) (.direct (.sort v))
    (.compute (.beta (b := .Sort one)))

private theorem recKTyped {G x} (a : HasType bare G x .Nat) :
    Direct bare G (recK x) (.App codesK x) := by
  have e := codesKBeta (G := .Nat :: G) (x := .Var 0) (.direct (.var (A := .Nat) rfl))
  have w := codesKBeta (G := fresh codesK :: .Nat :: G) (x := .Succ (.Var 1))
    (.direct (.succ (.direct (.var (A := .Nat) rfl))))
  exact .elimNat e.left (.change baseTyped (codesKBeta (.direct .zero)).symm)
    (.direct (.lam (.direct .nat) (.direct (.lam e.left
      (.change smallKDirect w.symm))))) a

private theorem exitBeta {G x} (a : HasType bare G x .Nat) :
    Conv bare G (.Sort one) (atK x) (recK x) := by
  have v : HasType bare (.Nat :: G) (.Var 0) .Nat := .direct (.var (A := .Nat) rfl)
  have h := HasType.change (recKTyped v) (codesKBeta v)
  have e := Step.beta (D := bare) (A := .Nat) (b := recK (.Var 0)) (x := x)
  change Step bare (atK x) (recK (x.shift 0 0)) at e
  rw [Expr.shift_zero] at e
  exact Conv.single (.direct (.app (B := .Sort one) (.direct (.lam (.direct .nat) h)) a))
    (.change (recKTyped a) (codesKBeta a)) (.compute e)

private theorem atKZero {G} : Conv bare G (.Sort one) (atK .Zero) baseK :=
  (exitBeta (.direct .zero)).trans (Conv.single
    (.change (recKTyped (.direct .zero)) (codesKBeta (.direct .zero)))
    (.direct baseTyped) (.compute .zero))

private theorem atKSucc {G x} (a : HasType bare G x .Nat) :
    Conv bare G (.Sort one) (atK (.Succ x)) kSchema := by
  have f : HasType bare G constK (.Pi .Nat (.Pi (fresh codesK) (.Sort one))) :=
    .direct (.lam (.direct .nat) (.direct (.lam
      (codesKBeta (.direct (.var (A := .Nat) rfl))).left smallK)))
  have g : HasType bare G (.Lam (.App codesK x) kSchema)
      (.Pi (.App codesK x) (.Sort one)) := .direct (.lam (codesKBeta a).left smallK)
  have h := HasType.direct (recKTyped a)
  have b := exitBeta (.direct (.succ a))
  have fx := Direct.app f a
  change Direct bare G (.App constK x) (.Pi (.App codesK (x.shift 0 0)) (.Sort one)) at fx
  rw [Expr.shift_zero] at fx
  have e := Step.beta (D := bare) (A := .Nat) (b := Expr.Lam (fresh codesK) kSchema) (x := x)
  change Step bare (.App constK x) (.Lam (.App codesK (x.shift 0 0)) kSchema) at e
  rw [Expr.shift_zero] at e
  have i := HasType.direct (Direct.app (B := .Sort one)
    (HasType.direct fx) h)
  have j := HasType.direct (Direct.app g h)
  exact b.trans ((Conv.single b.right i (.compute .succ)).trans
    ((Conv.single i j (.compute (.appFn e))).trans
      (Conv.single j smallK (.compute (.beta (b := kSchema))))))

/- A second induction constructs maps from each instance back to K.
The successor branch ignores the previous map and returns identity. -/
private def mapK := Expr.Lam .Nat (.Pi (atK (.Var 0)) kSchema)

private theorem mapKBeta {G x} (a : HasType bare G x .Nat) :
    Conv bare G (.Sort one) (.App mapK x) (.Pi (atK x) kSchema) := by
  have h := Direct.pi (exitBeta (G := .Nat :: G) (x := .Var 0)
    (.direct (.var (A := .Nat) rfl))).left smallK
  have t := Direct.pi (exitBeta a).left smallK
  rw [maxSelf] at h t
  have e := Step.beta (D := bare) (A := .Nat) (b := Expr.Pi (atK (.Var 0)) kSchema) (x := x)
  change Step bare (.App mapK x) (.Pi (atK (x.shift 0 0)) kSchema) at e
  rw [Expr.shift_zero] at e
  exact Conv.single (.direct (.app (B := .Sort one) (.direct (.lam (.direct .nat)
    (.direct h))) a)) (.direct t) (.compute e)

private theorem stepK : ∃ s, HasType bare [] s (natStep exitMotive) := by
  let G := [Expr.Nat]
  have v : HasType bare (.Nat :: G) (.Var 0) .Nat := .direct (.var (A := .Nat) rfl)
  have w : HasType bare (fresh mapK :: .Nat :: G) (.Var 1) .Nat :=
    .direct (.var (A := .Nat) rfl)
  have p : HasType bare (atK .Zero :: G) (.Var 0) baseK :=
    .change (.var (A := atK .Zero) rfl) atKZero
  have z : HasType bare G (.Lam (atK .Zero) (.Fst (.Var 0))) (.App mapK .Zero) :=
    .change (.lam atKZero.left (.direct (.fst (A := kSchema) (B := .Nat) p)))
      (mapKBeta (.direct .zero)).symm
  have q : HasType bare (atK (.Succ (.Var 1)) :: fresh mapK :: .Nat :: G)
      (.Var 0) kSchema := .change (.var (A := atK (.Succ (.Var 1))) rfl)
        (atKSucc (.direct (.var (A := .Nat) rfl)))
  have s : HasType bare G
      (.Lam .Nat (.Lam (fresh mapK) (.Lam (atK (.Succ (.Var 1))) (.Var 0)))) (natStep mapK) :=
    .direct (.lam (.direct .nat) (.direct (.lam (mapKBeta v).left
      (.change (.lam (atKSucc w).left q) (mapKBeta (.direct (.succ w))).symm))))
  have n : HasType bare G (.Var 0) .Nat := .direct (.var (A := .Nat) rfl)
  have f := HasType.change (Direct.elimNat (mapKBeta v).left z s n) (mapKBeta n)
  have i : HasType bare (fresh exitMotive :: G) (.Var 1) .Nat :=
    .direct (.var (A := .Nat) rfl)
  exact ⟨_,.direct (.lam (.direct .nat) (.direct (.lam (exitBeta n).left
    (.change (.freshApp f) (atKSucc i).symm))))⟩

private theorem succTrace : Trace bare [] (atK (.Succ .Zero)) := by
  have r : Trace bare [] kSchema := .pi (.pi (.pi .loop))
  exact .conv (atKSucc (.direct .zero)).symm r

/-- The zero instance is reachable, without assuming a typing of K. -/
theorem trace_sigma_k_nat : Trace bare [] (.Sigma kSchema .Nat) := by
  obtain ⟨_,s⟩ := stepK
  exact .conv atKZero (.nat (exitBeta (.direct (.var (A := .Nat) rfl))).left s
    (.direct (.succ (.direct .zero))) succTrace)

private theorem noBaseLambda : ¬ AdmitsLambda baseK := by
  obtain ⟨f,h⟩ := schemas_realized.1
  have p : Sound [] (.Pair baseK f .Zero) baseK :=
    Sound.pair (B := .Nat) (A := kSchema)
      (fundamentalConv (.nil (.direct baseTyped))).agree h (fundamental (.direct .zero))
  obtain ⟨_,a⟩ := p 0
  have w := a (Fits.nil (ρ := Expr.Var) (σ := Expr.Var))
  simp only [identityInst] at w
  intro l
  obtain ⟨_,_,_,t⟩ := lambdaOfSame l ⟨_,w⟩
  have z := At.projections (A := kSchema) (C := kSchema) (B := .Nat) (E := .Nat) t
  obtain ⟨_,n,_⟩ := Same.number ⟨_,z.2⟩
  cases n with | step s => cases s with | sndArg e => cases e

/-- The positive induction case of LambdaExit holds in the bare signature.
The lambda comes from the raw model, with no typing assumption on it. -/
theorem lambda_exit : LambdaExit := by
  obtain ⟨_,s⟩ := stepK
  obtain ⟨_,h⟩ := schemas_realized.1
  obtain ⟨_,a⟩ := h 0
  have w := a (Fits.nil (ρ := Expr.Var) (σ := Expr.Var))
  simp only [identityInst] at w
  obtain ⟨R,d,_,z⟩ := w
  have e := (closedConv (atKSucc (.direct .zero))).sort
  obtain ⟨_,i,j⟩ := universe_iff.mp e
  cases unique j d
  have l : AdmitsLambda (atK (.Succ .Zero)) :=
    (admitsLambda_iff_of_universe e).mpr admitsLambda_pi
  exact .succ succTrace (exitBeta (.direct (.var (A := .Nat) rfl))).left s
    (.direct (.succ (.direct .zero))) (.succ .zero) (lambdaOfSame l ⟨_,_,i,i,z⟩)
    (fun q => noBaseLambda ((admitsLambda_iff_of_universe (closedConv atKZero).sort).mp q))

/-- For this exit, supplying the zero branch is exactly as strong as
typing K. In the forward direction run the step once. -/
theorem exit_zero_iff_k :
    (∃ b, HasType bare [] b (.App exitMotive .Zero)) ↔ ∃ f, HasType bare [] f kSchema := by
  constructor
  · rintro ⟨_,b⟩
    obtain ⟨_,s⟩ := stepK
    exact ⟨_,.change (.elimNat (exitBeta (.direct (.var (A := .Nat) rfl))).left b s
      (.direct (.succ (.direct .zero)))) (atKSucc (.direct .zero))⟩
  · rintro ⟨_,f⟩
    have a := HasType.direct (baseTyped (G := []))
    exact ⟨_,.change (.pair a (.nil a) f (.direct .zero)) atKZero.symm⟩

theorem exclude_both_of_no_exit_zero {D : Signature}
    (h : ¬ ∃ b, HasType bare [] b (.App exitMotive .Zero))
    (ng : ∀ i, D.arity i = none) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) := by
  have zero : LevelSubst D bare (fun _ => .zero) := {
    valid := fun _ => by simp [Valid, Level.Canonical, Level.zero, Level.constant]
    inst := fun i => by have e := i.1; rw [ng] at e; contradiction
    typeAt := fun i => by have e := i.1; rw [ng] at e; contradiction
    bodyAt := fun i _ => by have e := i.1; rw [ng] at e; contradiction
  }
  have noK : ∀ f, ¬ HasType D [] f kSchema :=
    fun _ t => h (exit_zero_iff_k.mpr ⟨_,t.substLevel zero⟩)
  exact ⟨noK,fun _ t => noK _ (abstract_k (specialize_uip_k t))⟩

/-- Restrict the first projection case to formed domains and a
constant Nat fiber. The pair still has to be syntactically typed. -/
def FirstExit : Prop :=
  ∃ A p u, Trace bare [] A ∧ HasType bare [] A (.Sort u) ∧
    HasType bare [] p (.Sigma A .Nat) ∧ LambdaRealizer A ∧
    ¬ AdmitsLambda (.Sigma A .Nat)

/-- A single fixed function type suffices to test reachability. -/
theorem crossing_iff_identity_trace : Crossing ↔ Trace bare [] (.Pi .Nat .Nat) := by
  have f : HasType bare [] (.Lam .Nat (.Var 0)) (.Pi .Nat .Nat) :=
    .direct (.lam (.direct .nat) (.direct (.var (A := .Nat) rfl)))
  constructor
  · intro c
    have r := (entry_iff_crossing.mpr c).trace
    have d := HasType.direct (Direct.sigma (D := bare) (G := []) (.direct .nat)
      (.direct (.pi (.direct .nat) (.direct .nat))))
    exact .pair (B := .Pi .Nat .Nat) (.direct .zero) f d
      (.fst (.direct (.pair d (.nil d) (.direct .zero) f)) r)
  · intro t
    exact entry_iff_crossing.mp (trace_nat_iff_entry.mp
      (t.closed_nat .empty (.direct (.pi (.direct .nat) (.direct .nat))) f))

theorem crossing_iff_first_exit : Crossing ↔ FirstExit := by
  constructor
  · intro c
    have t := crossing_iff_identity_trace.mp c
    let A := Expr.Pi .Nat .Nat
    have f : HasType bare [] (.Lam .Nat (.Var 0)) A :=
      .direct (.lam (.direct .nat) (.direct (.var (A := .Nat) rfl)))
    have a : HasType bare [] A (.Sort (Level.zero.max .zero)) :=
      .direct (.pi (.direct .nat) (.direct .nat))
    have s := HasType.direct (Direct.sigma a (.direct .nat))
    refine ⟨_,_,_,t,a,.direct (.pair s (.nil s) f (.direct .zero)),
      lambdaOfSame admitsLambda_pi (closedTerm f),?_⟩
    intro l
    exact notNumber (admitsLambda_pair f s l (.direct .zero) .Nat .Nat).number
  · rintro ⟨_,_,_,t,a,p,_,_⟩
    exact entry_iff_crossing.mp (trace_nat_iff_entry.mp
      (t.closed_nat .empty a (.direct (.fst p))))

theorem exclude_both_of_no_first_exit {D : Signature} (h : ¬ FirstExit)
    (ng : ∀ i, D.arity i = none) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema) :=
  exclude_both_of_no_crossing (fun c => h (crossing_iff_first_exit.mp c)) ng

end

end K1.Raw
