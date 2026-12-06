import CoreKernel.Expr
import CoreKernel.Subst

namespace CoreKernel

/-- Local typing context (innermost binder at the back of the array). -/
abbrev Ctx := Array Expr

def Ctx.lookup (ctx : Ctx) (i : Nat) : Option Expr :=
  if h : i < ctx.size then
    some (lift ctx[ctx.size - 1 - i] (i + 1) 0)
  else
    none

end CoreKernel
