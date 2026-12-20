# K1 reduction and conversion

Both kernels use call by name for weak-head normal form. Follow the
function position of an application. Beta reduction substitutes the
unevaluated argument. Do not normalize under binders or traverse constructor
fields to expose a head. A saturated eliminator demands only its scrutinee.
Keep extra applications on the stack and leave neutral eliminations stuck.

In particular, `ElimNat motive base step 0` returns `base` without evaluating
`step`. At a successor, the recursive result is passed to the step unevaluated.
A projection demands its target and selects just the requested field. An
eta structure has no recursor. Matching it applies the branch to its
projections, so a branch that ignores its fields need never force the target.

## Arithmetic

Any future arena shortcut for NatLit or BitVec must refine this evaluation
order in the reference kernel. First expose the recursive operand. For
multiplication defined by recursion on the right, `mul expensive 0` must
return zero before touching `expensive`. Use the shortcut only when the
required literal is available and the result agrees with ordinary reduction.
Otherwise fall back without probing a discarded operand. Test both paths with
a finite fuel budget that cannot evaluate the discarded expression.

## Conversion

For well-typed operands, inspect the type first. Conversion never calls
`whnf` on terms being compared at Unit, Empty, SEq, SEmpty or Squash.
This does not exempt the inputs from type checking. Comparing two stuck
empty eliminators requires comparing their motives only. That establishes
the same irrelevant domain for both proofs.

At Pi compare applications to a fresh variable. At Sigma and nominal eta
structures compare projections in order, substituting earlier left projections
in later domains. The empty telescope succeeds immediately. This same rule
handles nested irrelevant fields without an extra classifier. Compare the
neutral targets of stuck projections rigidly to avoid circular eta expansion.
