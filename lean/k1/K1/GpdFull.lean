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

/-- Coverage can return a different term, for example a normal form. -/
theorem exclude_k
    (cover : ∀ e, HasType D loops.raw e kGoal →
      ∃ t, Deriv kNames.raw (Given kNames) t (.atom (.eq false true))) :
    ¬ HasType D [] f kSchema := by
  intro h
  obtain ⟨t,d⟩ := cover _ (specialize_k h)
  exact no_k_deriv t d

theorem exclude_uip
    (cover : ∀ e, HasType D twice.raw e uipGoal →
      ∃ t, Deriv uipNames.raw (Given uipNames) t (.atom (.eq .left .right))) :
    ¬ HasType D [] f uipSchema := by
  intro h
  obtain ⟨t,d⟩ := cover _ (specialize_uip h)
  exact no_uip_deriv t d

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
