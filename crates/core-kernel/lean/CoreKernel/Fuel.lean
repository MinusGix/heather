import CoreKernel.Expr

/-!
Errors and linear fuel-threading results for total `K0` functions.

Every `FuelM α fuel` returns either an `Error` or a value paired with
remaining fuel `rem ≤ fuel`. The `rem ≤ fuel` proof is a `Prop` and erases
completely at runtime, while letting Lean's kernel verify termination with
zero `partial` declarations.
-/

namespace CoreKernel

inductive Error where
  | outOfFuel
  | unboundVar (i : UInt32)
  | unknownConst (id : UInt32)
  | expectedSort
  | expectedFormer (expected : String)
  | typeMismatch
  | levelMismatch (expected got : Level)
  | axiomDisallowed (name : String)
  | levelOverflow
  deriving Repr, BEq

instance : ToString Error where
  toString
    | .outOfFuel => "out of fuel"
    | .unboundVar i => s!"unbound local variable #{i}"
    | .unknownConst id => s!"unknown or skipped global @{id}"
    | .expectedSort => "expected a Sort"
    | .expectedFormer e => s!"expected {e}"
    | .typeMismatch => "type mismatch"
    | .levelMismatch e g => s!"universe level mismatch: expected {e}, got {g}"
    | .axiomDisallowed n => s!"bodyless axiom `{n}` disallowed"
    | .levelOverflow => "universe level overflow"

/-- Result carrying remaining fuel proved `≤ fuel`. -/
abbrev FuelRes (α : Type) (fuel : Nat) :=
  Except Error (α × { r : Nat // r ≤ fuel })

@[inline] def okFuel {α : Type} {fuel : Nat} (a : α) (r : Nat) (h : r ≤ fuel := by omega) :
    FuelRes α fuel :=
  .ok (a, ⟨r, h⟩)

@[inline] def liftRes {α : Type} {f1 f2 : Nat} (res : FuelRes α f1) (h : f1 ≤ f2 := by omega) :
    FuelRes α f2 :=
  match res with
  | .error e => .error e
  | .ok (a, ⟨r, hr⟩) => .ok (a, ⟨r, Nat.le_trans hr h⟩)

end CoreKernel
