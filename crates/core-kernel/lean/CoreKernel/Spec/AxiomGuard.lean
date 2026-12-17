import CoreKernel.FastParallel
import CoreKernel.Parallel
import CoreKernel.Spec.FastSoundness

/-!
The axioms the headline theorems rest on, held fixed by the build.

Each `#guard_msgs` below fails `lake build` if the theorem under it comes to
depend on anything but Lean's three standard axioms: `propext`, `Quot.sound`
and `Classical.choice`. A `sorry` would show up here as `sorryAx`, and
`native_decide` as `Lean.ofReduceBool` and `Lean.trustCompiler`.

"No axioms of our own" is therefore the accurate claim, not "no axioms": the
proofs are classical.
-/

-- What `checkEnvFast` admits is a well-formed environment.
/-- info: 'CoreKernel.Spec.checkEnvFast_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CoreKernel.Spec.checkEnvFast_sound

/-- info: 'CoreKernel.Spec.checkEnvFast_wellTyped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CoreKernel.Spec.checkEnvFast_wellTyped

-- With `maxLevel = some 3` and no axioms admitted, that environment has a set model.
/-- info: 'CoreKernel.Spec.checkEnvFast_le3_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CoreKernel.Spec.checkEnvFast_le3_consistent

/-- info: 'CoreKernel.Spec.checkEnvFast_le3_no_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CoreKernel.Spec.checkEnvFast_le3_no_empty

/-- info: 'CoreKernel.Spec.checkEnvFast_le3_no_sEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CoreKernel.Spec.checkEnvFast_le3_no_sEmpty

-- The join the `--parallel` worker pool performs.
/-- info: 'CoreKernel.checkEnvFast_of_all_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CoreKernel.checkEnvFast_of_all_verified

/-- info: 'CoreKernel.checkEnvFastParallel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CoreKernel.checkEnvFastParallel_eq

-- The tree-based checker behind `--legacy`.
/-- info: 'CoreKernel.Spec.checkEnv_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CoreKernel.Spec.checkEnv_sound

/-- info: 'CoreKernel.checkEnvParallel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CoreKernel.checkEnvParallel_eq

/-- info: 'CoreKernel.checkEnv_of_all_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CoreKernel.checkEnv_of_all_verified

