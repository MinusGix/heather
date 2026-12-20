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

private theorem sameSort {u} (h : Same (.Sort u) S T) : ToNat bare S ↔ ToNat bare T :=
  toNat_iff_of_universe h.sort

theorem active_toNat (e : Active bare S T) : ToNat bare S ↔ ToNat bare T := by
  cases e with
  | change c d =>
    obtain ⟨_,a,b⟩ := universe_iff.mp (closedConv c).sort
    exact sameSort ⟨_,_,b,b,(closedConv d).get a⟩
  | app c d h =>
    obtain ⟨_,a⟩ := closedConv c
    obtain ⟨_,b⟩ := closedConv d
    obtain ⟨_,l,_,r⟩ := a.app b
    rw [h] at l
    exact sameSort ⟨_,_,l,l,r⟩
  | fst c =>
    obtain ⟨_,a⟩ := closedConv c
    exact sameSort ⟨_,a.projections.1⟩
  | snd c h =>
    obtain ⟨_,a⟩ := closedConv c
    obtain ⟨_,l,_,r⟩ := a.projections.2
    rw [h] at l
    exact sameSort ⟨_,_,l,l,r⟩

theorem path_toNat {p H m v} (w : HasType bare [] p (.Id A x y)) (j : JScope [] A x H)
    (t : HasType bare H (fresh (fresh m)) (.Sort v)) :
    ToNat bare (.App (.App m y) p) ↔ ToNat bare (.App (.App m x) (.Refl A x)) := by
  obtain ⟨_,a⟩ := fundamental w 0
  have e := (motiveJ (p := p) (y := y) j (fundamental t)
    (Fits.nil (k := 0) (ρ := Expr.Var)) (a .nil)).2
  simp only [identityInst] at e
  exact (toNat_iff_of_universe e).symm

theorem nat_toNat {m v} (t : HasType bare [.Nat] (fresh m) (.Sort v))
    (r : Number x n) (s : Number y n) :
    ToNat bare (.App m x) ↔ ToNat bare (.App m y) := by
  have e := (fundamental t).type (k := 0) (ρ := push x Expr.Var) (σ := push y Expr.Var)
    (.cons .nil ⟨_,.nat,.nat,n,r,s⟩)
  rw [inst_fresh, inst_fresh, identityInst] at e
  exact toNat_iff_of_universe e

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

end K1.Raw
