import K1.GpdInterp

namespace K1.Gpd.Interp
open GpdFam
namespace Test

def kSchema := Expr.Pi (.Sort .zero) (.Pi (.Var 0)
  (.Pi (.Id (.Var 1) (.Var 0) (.Var 0)) kGoal))

/-- Quantify over both endpoints before specializing them to the same point. -/
def uipSchema := Expr.Pi (.Sort .zero) (.Pi (.Var 0) (.Pi (.Var 1)
  (.Pi (.Id (.Var 2) (.Var 1) (.Var 0))
    (.Pi (.Id (.Var 3) (.Var 2) (.Var 1))
      (.Id (.Id (.Var 4) (.Var 3) (.Var 2)) (.Var 1) (.Var 0))))))

def atLoops (f : Expr) := fresh (.App (fresh (fresh f)) (.Var 0))

variable {D : Signature} {f : Expr}

theorem specialize_k (h : HasType D [] f kSchema) :
    HasType D loops.raw (fresh (fresh (fresh f))) kGoal :=
  .direct (.freshApp (.direct (.freshApp (.direct (.freshApp h)))))

theorem specialize_uip (h : HasType D [] f uipSchema) :
    HasType D twice.raw (fresh (atLoops f)) uipGoal := by
  have x : HasType D points.raw (.Var 0) (.Var 1) := .direct (.var (A := .Var 0) rfl)
  have g := HasType.direct (Direct.app (.direct (.freshApp (.direct (.freshApp h)))) x)
  exact .direct (.freshApp (.direct (.freshApp g)))

open Core

/-- The family is fixed, but the term and signature are arbitrary. -/
theorem no_k_full (e : Expr) :
    ¬ ∃ a : KFam.Section, Full D loops e kGoal (.tm KFam a) := by
  rintro ⟨a,_⟩
  exact no_k_section ⟨a⟩

theorem no_uip_full (e : Expr) :
    ¬ ∃ a : UIPFam.Section, Full D twice e uipGoal (.tm UIPFam a) := by
  rintro ⟨a,_⟩
  exact no_uip_section ⟨a⟩

abbrev loopDomain := Expr.Id (.Var 1) (.Var 0) (.Var 0)
abbrev nextDomain := Expr.Id (.Var 2) (.Var 1) (.Var 1)

/-- Stop before applying the candidate to the generic loop(s). -/
theorem no_k_function (e : Expr) :
    ¬ ∃ g : (L.PiTy KFam).Section,
      Full D points e (.Pi loopDomain kGoal) (.tm _ g) := by
  rintro ⟨_,h⟩
  exact no_k_full (D := D) (fresh e) ⟨_,h.fresh_app⟩

theorem no_uip_function (e : Expr) :
    ¬ ∃ g : (L.PiTy ((L.reindex L.proj).PiTy UIPFam)).Section,
      Full D points e (.Pi loopDomain (.Pi nextDomain uipGoal)) (.tm _ g) := by
  rintro ⟨_,h⟩
  exact no_uip_full (D := D) (fresh (fresh e)) ⟨_,h.fresh_app.fresh_app⟩

/-- A term may be returned at a different type with a coherent comparison. -/
def Covers (D : Signature) (Γ : Scope) (e T : Expr) (A : Small Γ) :=
  ∃ (S : Expr) (B : Small Γ) (b : B.Section), Full D Γ e S (.tm B b) ∧ Dependent.Change D Γ S B T A

theorem exclude_k
    (cover : HasType D loops.raw (fresh (fresh (fresh f))) kGoal →
      ∃ t, Deriv kNames.raw (Given kNames) t (.atom (.eq false true)) ∨
        Covers D loops t kGoal KFam) :
    ¬ HasType D [] f kSchema := by
  intro h
  obtain ⟨t,d | ⟨_,_,_,ht,c⟩⟩ := cover (specialize_k h)
  · exact no_k_deriv t d
  · exact no_k_full (D := D) t ⟨_,.change c ht⟩

theorem exclude_uip
    (cover : HasType D twice.raw (fresh (atLoops f)) uipGoal →
      ∃ t, Deriv uipNames.raw (Given uipNames) t (.atom (.eq .left .right)) ∨
        Covers D twice t uipGoal UIPFam) :
    ¬ HasType D [] f uipSchema := by
  intro h
  obtain ⟨t,d | ⟨_,_,_,ht,c⟩⟩ := cover (specialize_uip h)
  · exact no_uip_deriv t d
  · exact no_uip_full (D := D) t ⟨_,.change c ht⟩

/-- Coverage can be factored into raw typing of a representative, local
reconstruction obligations and alignment at the goal. -/
theorem exclude_k_ready
    (reduce : HasType D loops.raw (fresh (fresh (fresh f))) kGoal →
      ∃ t, HasType D loops.raw t kGoal ∧ Ready D loops t ∧ InFamily D loops t kGoal KFam) :
    ¬ HasType D [] f kSchema := by
  intro h
  obtain ⟨t,d,r,k⟩ := reduce (specialize_k h)
  exact no_k_full (D := D) t (Full.recoverAt r d k)

theorem exclude_uip_ready
    (reduce : HasType D twice.raw (fresh (atLoops f)) uipGoal →
      ∃ t, HasType D twice.raw t uipGoal ∧ Ready D twice t ∧ InFamily D twice t uipGoal UIPFam) :
    ¬ HasType D [] f uipSchema := by
  intro h
  obtain ⟨t,d,r,k⟩ := reduce (specialize_uip h)
  exact no_uip_full (D := D) t (Full.recoverAt r d k)

-- The substituted variable occurs in the endpoint evidence of a conversion.
-- The replacement is an eliminator, outside Denotes.
example {Γ : Scope} {e : Expr} {a : (emptyTy Γ.ctx).Section} (v : Valid D .zero)
    (d : Full D Γ e (.Empty .zero) (.tm _ a)) :
    ∃ m, Full D Γ (.Refl .Nat (.ElimEmpty (.Lam (.Empty .zero) .Nat) e))
      (.Id .Nat (.ElimEmpty (.Lam (.Empty .zero) .Nat) e)
        (.ElimEmpty (.Lam (.Empty .zero) .Nat) e)) m := by
  have arg := Full.emptyRec v (.nat) d
  have x : Denotes D (extend Γ .Nat (natTy Γ.ctx)) (.Var 0) .Nat
      (.tm _ (natTy Γ.ctx).var) := .var .here
  have body := Full.change (.id .nat (.same x) (.same x)) (.refl .nat (.var .here))
  have result := body.instantiate arg
  simp only [Expr.subst, Expr.replace, Expr.mapVars, Expr.shift_zero] at result
  exact ⟨_,result⟩

-- Check a nested J / Nat computation with a dependent pair as the counter.
example : Deriv kNames.raw (Given kNames)
    (.J (motive kNames.type kNames.pt .Nat)
      (.ElimNat (.Lam .Nat .Nat) .Zero (stepTerm .Nat (.Var 0))
        (.Fst (.Pair ((Ty.bundle .nat).raw kNames.raw) .Zero
          (.App (.Lam .Nat (.Refl .Nat (.Var 0))) .Zero))))
      (.App (.Lam kNames.type (.Refl (kNames.type.shift 1 0) (.Var 0))) kNames.pt)) .nat :=
  .pathRec (a := .atom (Atom.carrier (ι := Bool))) (Given.pt (N := kNames)) (.reflexive _)
    (.iterate .zero (.var .here) (.base (.packLoop .zero (.reflexive _))))

example : Deriv kNames.raw (Given kNames)
    (.Lam (.Empty .zero) (.Succ (.ElimEmpty (.Lam (.Empty .zero) .Nat) (.Var 0))))
    (.arr .empty .nat) :=
  .lam (.succ (.escape .nat (.var .here)))

example {Γ : Scope} :
    ∃ b : (pathTy (natTy Γ.ctx) (lit Γ.ctx 0) (lit Γ.ctx 0)).Section,
      Full D Γ (.Refl .Nat (.NatLit 0)) (.Id .Nat .Zero .Zero) (.tm _ b) ∧
      HEq b ((natTy Γ.ctx).refl (lit Γ.ctx 0)) :=
  Full.convert (.refl .nat .lit) (.id .nat .zero .zero)

end Test
end K1.Gpd.Interp
