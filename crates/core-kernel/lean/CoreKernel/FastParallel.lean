import CoreKernel.FastCheck

/-!
Speculative parallel replay for the arena-backed `FastCheck` checker.

Each worker checks `checkDeclStatusFast base cfg (specPrefixFast ds i) ds[i]` against
the shared read-only `BaseArena` (zero heap cloning of base DAG nodes, zero MT atomic
RC contention on `NodeId` scalars), spawned tail-recursively in descending index order.
On the first non-verified declaration, checking resumes serially via `checkEnvLoopFast`.

Both `checkEnvFastParallel_eq` and `checkEnvFast_of_all_verified` are proved with zero
`sorry` and zero custom axioms.
-/

namespace CoreKernel

open Arena

/-- Speculative prefix `FastEnv` assuming declarations `0..i` all verified. -/
def specPrefixFast (ds : Array FastDecl) (i : Nat) : FastEnv :=
  ⟨(ds.extract 0 i).map some⟩

private theorem specPrefixFast_zero (ds : Array FastDecl) : specPrefixFast ds 0 = {} := by
  simp [specPrefixFast]

private theorem specPrefixFast_all (ds : Array FastDecl) :
    specPrefixFast ds ds.size = ⟨ds.map some⟩ := by
  simp [specPrefixFast]

private theorem extract_map_some_fast (ds : Array FastDecl) (i : Nat) :
    (ds.map some).extract 0 i = (ds.extract 0 i).map some := by
  apply Array.ext
  · simp
  · intro j hj1 hj2
    simp

private theorem specPrefixFast_push (ds : Array FastDecl) (i : Nat) (hi : i < ds.size) :
    (specPrefixFast ds i).push (some ds[i]) = specPrefixFast ds (i + 1) := by
  unfold specPrefixFast FastEnv.push
  congr 1
  apply Array.ext
  · simp; omega
  · intro j hj1 hj2
    simp only [Array.size_push, Array.size_map, Array.size_extract] at hj1
    by_cases hlt : j < i
    · rw [Array.getElem_push_lt (by simp; omega)]
      simp
    · have heq : j = i := by omega
      subst heq
      simp [Array.getElem_push]

theorem checkDeclStatusFast_verified_slot (base : BaseArena) (cfg : CheckConfig)
    (env : FastEnv) (d : FastDecl)
    (h : (checkDeclStatusFast base cfg env d).2 = .verified) :
    (checkDeclStatusFast base cfg env d).1 = some d := by
  revert h
  dsimp only [checkDeclStatusFast]
  repeat' split
  all_goals simp

private def spawnDescFast (base : BaseArena) (ds : Array FastDecl)
    (fullSlots : Array (Option FastDecl)) (cfg : CheckConfig)
    (rem : Nat) (hrem : rem ≤ ds.size)
    (acc : Array (Task (Option FastDecl × DeclStatus))) :
    Array (Task (Option FastDecl × DeclStatus)) :=
  match rem with
  | 0 => acc
  | k + 1 =>
    let d := ds[k]
    let job := Task.spawn fun _ => checkDeclStatusFast base cfg ⟨fullSlots.extract 0 k⟩ d
    spawnDescFast base ds fullSlots cfg k (by omega) (acc.push job)

private theorem spawnDescFast_size (base : BaseArena) (ds : Array FastDecl)
    (fullSlots : Array (Option FastDecl)) (cfg : CheckConfig)
    (rem : Nat) (hrem : rem ≤ ds.size)
    (acc : Array (Task (Option FastDecl × DeclStatus))) :
    (spawnDescFast base ds fullSlots cfg rem hrem acc).size = acc.size + rem := by
  induction rem generalizing acc with
  | zero => simp [spawnDescFast]
  | succ k ih =>
    unfold spawnDescFast
    rw [ih (by omega) _]
    simp; omega

private theorem spawnDescFast_get (base : BaseArena) (ds : Array FastDecl) (cfg : CheckConfig)
    (rem : Nat) (hrem : rem ≤ ds.size)
    (acc : Array (Task (Option FastDecl × DeclStatus)))
    (hsz : acc.size = ds.size - rem)
    (hacc : ∀ (j : Nat) (hj1 : rem ≤ j) (hj2 : j < ds.size),
      (acc[ds.size - 1 - j]'(by omega)).get =
        checkDeclStatusFast base cfg (specPrefixFast ds j) ds[j]) :
    ∀ (i : Nat) (hi : i < ds.size),
      ((spawnDescFast base ds (ds.map some) cfg rem hrem acc)[ds.size - 1 - i]'(by
        rw [spawnDescFast_size]; omega)).get =
      checkDeclStatusFast base cfg (specPrefixFast ds i) ds[i] := by
  induction rem generalizing acc with
  | zero =>
    intro i hi
    simpa [spawnDescFast] using hacc i (Nat.zero_le i) hi
  | succ k ih =>
    unfold spawnDescFast
    apply ih (by omega) _ (by simp [hsz]; omega)
    intro j hj1 hj2
    by_cases hjk : j = k
    · subst hjk
      have hidx : ds.size - 1 - j = acc.size := by omega
      simp only [hidx, Array.getElem_push_eq]
      dsimp only [Task.spawn]
      rw [extract_map_some_fast]
      rfl
    · have hlt : ds.size - 1 - j < acc.size := by omega
      rw [Array.getElem_push_lt hlt]
      exact hacc j (by omega) hj2

private def joinTasksFast (base : BaseArena) (ds : Array FastDecl) (cfg : CheckConfig)
    (tasks : Array (Task (Option FastDecl × DeclStatus))) (ht : tasks.size = ds.size)
    (i : Nat) (env : FastEnv) (ss : Array DeclStatus) : FastCheckReport :=
  if h : i < ds.size then
    let (slot, st) := (tasks[ds.size - 1 - i]'(by omega)).get
    match st with
    | .verified =>
      joinTasksFast base ds cfg tasks ht (i + 1) (env.push slot) (ss.push .verified)
    | _ =>
      checkEnvLoopFast base ds cfg (i + 1) (env.push slot) (ss.push st)
  else
    { env, statuses := ss }
termination_by ds.size - i

private theorem joinTasksFast_eq (base : BaseArena) (ds : Array FastDecl) (cfg : CheckConfig)
    (tasks : Array (Task (Option FastDecl × DeclStatus))) (ht : tasks.size = ds.size)
    (htasks : ∀ (j : Nat) (hj : j < ds.size),
      (tasks[ds.size - 1 - j]'(by omega)).get =
        checkDeclStatusFast base cfg (specPrefixFast ds j) ds[j])
    (i : Nat) (_hi : i ≤ ds.size) (ss : Array DeclStatus) :
    joinTasksFast base ds cfg tasks ht i (specPrefixFast ds i) ss =
      checkEnvLoopFast base ds cfg i (specPrefixFast ds i) ss := by
  rw [joinTasksFast, checkEnvLoopFast]
  split
  · rename_i hlt
    have hget := htasks i hlt
    have hstep : checkEnvStepFast base cfg (specPrefixFast ds i) ss ds[i] =
        ((specPrefixFast ds i).push (checkDeclStatusFast base cfg (specPrefixFast ds i) ds[i]).1,
         ss.push (checkDeclStatusFast base cfg (specPrefixFast ds i) ds[i]).2) := rfl
    rw [hget, hstep]
    cases hres : checkDeclStatusFast base cfg (specPrefixFast ds i) ds[i] with
    | mk slot st =>
      cases st with
      | verified =>
        have hslot : slot = some ds[i] := by
          have := checkDeclStatusFast_verified_slot base cfg (specPrefixFast ds i) ds[i] (by rw [hres])
          rw [hres] at this
          exact this
        subst hslot
        dsimp only
        rw [specPrefixFast_push ds i hlt]
        exact joinTasksFast_eq base ds cfg tasks ht htasks (i + 1) (by omega) (ss.push .verified)
      | axiom_ => rfl
      | skippedFuel => rfl
      | skippedDependsOn deps => rfl
      | rejected err => rfl
  · rfl
termination_by ds.size - i

/-- Check declarations `0..ds.size` speculatively in parallel over read-only `base`,
    returning a report provably equal to `checkEnvFast base ds cfg`. -/
def checkEnvFastParallel (base : BaseArena) (ds : Array FastDecl) (cfg : CheckConfig) :
    FastCheckReport :=
  if !checkBaseWF base then
    { env := { slots := Array.replicate ds.size none },
      statuses := Array.replicate ds.size (.rejected (.unknownConst 0)) }
  else
    let fullSlots := ds.map some
    let tasks := spawnDescFast base ds fullSlots cfg ds.size (Nat.le_refl _) (Array.mkEmpty ds.size)
    have ht : tasks.size = ds.size := by
      simp [tasks, spawnDescFast_size]
    joinTasksFast base ds cfg tasks ht 0 {} (Array.mkEmpty ds.size)

theorem checkEnvFastParallel_eq (base : BaseArena) (ds : Array FastDecl) (cfg : CheckConfig) :
    checkEnvFastParallel base ds cfg = checkEnvFast base ds cfg := by
  unfold checkEnvFastParallel checkEnvFast
  split
  · rfl
  · have htasks := spawnDescFast_get base ds cfg ds.size (Nat.le_refl _) (Array.mkEmpty ds.size)
      (by simp) (by intro j hj1 hj2; omega)
    simpa [specPrefixFast_zero] using
      joinTasksFast_eq base ds cfg _ (by simp [spawnDescFast_size]) htasks 0 (Nat.zero_le _)
        (Array.mkEmpty ds.size)

private theorem checkEnvLoopFast_of_all_verified (base : BaseArena) (ds : Array FastDecl)
    (cfg : CheckConfig)
    (hall : ∀ (i : Nat) (hi : i < ds.size),
      checkDeclStatusFast base cfg (specPrefixFast ds i) ds[i] = (some ds[i], .verified))
    (i : Nat) (hi : i ≤ ds.size) :
    checkEnvLoopFast base ds cfg i (specPrefixFast ds i) (Array.replicate i .verified) =
      { env := ⟨ds.map some⟩, statuses := Array.replicate ds.size .verified } := by
  unfold checkEnvLoopFast
  split
  · rename_i hlt
    have hstep : checkEnvStepFast base cfg (specPrefixFast ds i) (Array.replicate i .verified) ds[i] =
        (specPrefixFast ds (i + 1), Array.replicate (i + 1) .verified) := by
      unfold checkEnvStepFast
      rw [hall i hlt]
      simp [specPrefixFast_push ds i hlt, Array.replicate_succ]
    rw [hstep]
    exact checkEnvLoopFast_of_all_verified base ds cfg hall (i + 1) (by omega)
  · have heq : i = ds.size := by omega
    subst heq
    simp [specPrefixFast_all]
termination_by ds.size - i

/-- If `checkBaseWF base = true` and every declaration `i` verifies under its speculative
    prefix `specPrefixFast ds i`, then `checkEnvFast base ds cfg` accepts every declaration
    as `.verified`. -/
theorem checkEnvFast_of_all_verified (base : BaseArena) (ds : Array FastDecl) (cfg : CheckConfig)
    (hwf : checkBaseWF base = true)
    (hall : ∀ (i : Nat) (hi : i < ds.size),
      checkDeclStatusFast base cfg (specPrefixFast ds i) ds[i] = (some ds[i], .verified)) :
    checkEnvFast base ds cfg =
      { env := ⟨ds.map some⟩, statuses := Array.replicate ds.size .verified } := by
  unfold checkEnvFast
  simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have h0 : (Array.mkEmpty ds.size : Array DeclStatus) = Array.replicate 0 .verified := by
    simp
  rw [h0, ← specPrefixFast_zero ds]
  exact checkEnvLoopFast_of_all_verified base ds cfg hall 0 (Nat.zero_le _)

end CoreKernel
