import CoreKernel.Check

/-!
Speculative parallel replay for large, normally valid certificates.

Each worker evaluates `checkDeclStatus` against the speculative prefix
`specPrefix ds i` (never cloning the status array `ss`), spawned tail-recursively
in descending index order so heavier declarations near the end start at `t = 0`.
On the first non-verified declaration, all later speculative results are
discarded and checking resumes serially from its actual result.

Both `checkEnvParallel_eq` and `checkEnv_of_all_verified` are proved with zero
`sorry` and zero custom axioms.
-/
namespace CoreKernel

/-- Speculative prefix environment assuming declarations `0..i` all verified. -/
def specPrefix (ds : Array Decl) (i : Nat) : Env :=
  ⟨(ds.extract 0 i).map some⟩

private theorem specPrefix_zero (ds : Array Decl) : specPrefix ds 0 = {} := by
  simp [specPrefix]

private theorem specPrefix_all (ds : Array Decl) :
    specPrefix ds ds.size = ⟨ds.map some⟩ := by
  simp [specPrefix]

private theorem extract_map_some (ds : Array Decl) (i : Nat) :
    (ds.map some).extract 0 i = (ds.extract 0 i).map some := by
  apply Array.ext
  · simp
  · intro j hj1 hj2
    simp

private theorem specPrefix_push (ds : Array Decl) (i : Nat) (hi : i < ds.size) :
    (specPrefix ds i).push (some ds[i]) = specPrefix ds (i + 1) := by
  unfold specPrefix Env.push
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

theorem checkDeclStatus_verified_slot (cfg : CheckConfig) (env : Env) (d : Decl)
    (h : (checkDeclStatus cfg env d).2 = .verified) :
    (checkDeclStatus cfg env d).1 = some d := by
  revert h
  dsimp only [checkDeclStatus]
  repeat' split
  all_goals simp

/-- Tail-recursively spawn speculative worker tasks for `ds[0..rem)` in descending
    index order (`rem - 1` down to `0`). In the resulting array, slot
    `ds.size - 1 - i` holds the task for declaration `i`. -/
private def spawnDesc (ds : Array Decl) (fullSlots : Array (Option Decl))
    (cfg : CheckConfig) (rem : Nat) (hrem : rem ≤ ds.size)
    (acc : Array (Task (Option Decl × DeclStatus))) :
    Array (Task (Option Decl × DeclStatus)) :=
  match rem with
  | 0 => acc
  | k + 1 =>
    let d := ds[k]
    let job := Task.spawn fun _ => checkDeclStatus cfg ⟨fullSlots.extract 0 k⟩ d
    spawnDesc ds fullSlots cfg k (by omega) (acc.push job)

private theorem spawnDesc_size (ds : Array Decl) (fullSlots : Array (Option Decl))
    (cfg : CheckConfig) (rem : Nat) (hrem : rem ≤ ds.size)
    (acc : Array (Task (Option Decl × DeclStatus))) :
    (spawnDesc ds fullSlots cfg rem hrem acc).size = acc.size + rem := by
  induction rem generalizing acc with
  | zero => simp [spawnDesc]
  | succ k ih =>
    unfold spawnDesc
    rw [ih (by omega) _]
    simp; omega

private theorem spawnDesc_get (ds : Array Decl) (cfg : CheckConfig)
    (rem : Nat) (hrem : rem ≤ ds.size)
    (acc : Array (Task (Option Decl × DeclStatus)))
    (hsz : acc.size = ds.size - rem)
    (hacc : ∀ (j : Nat) (hj1 : rem ≤ j) (hj2 : j < ds.size),
      (acc[ds.size - 1 - j]'(by omega)).get = checkDeclStatus cfg (specPrefix ds j) ds[j]) :
    ∀ (i : Nat) (hi : i < ds.size),
      ((spawnDesc ds (ds.map some) cfg rem hrem acc)[ds.size - 1 - i]'(by
        rw [spawnDesc_size]; omega)).get =
      checkDeclStatus cfg (specPrefix ds i) ds[i] := by
  induction rem generalizing acc with
  | zero =>
    intro i hi
    simpa [spawnDesc] using hacc i (Nat.zero_le i) hi
  | succ k ih =>
    unfold spawnDesc
    apply ih (by omega) _ (by simp [hsz]; omega)
    intro j hj1 hj2
    by_cases hjk : j = k
    · subst hjk
      have hidx : ds.size - 1 - j = acc.size := by omega
      simp only [hidx, Array.getElem_push_eq]
      dsimp only [Task.spawn]
      rw [extract_map_some]
      rfl
    · have hlt : ds.size - 1 - j < acc.size := by omega
      rw [Array.getElem_push_lt hlt]
      exact hacc j (by omega) hj2

/-- Join spawned tasks in ascending declaration order, falling back to serial
    `checkEnvLoop` at the first non-verified declaration. -/
private def joinTasks (ds : Array Decl) (cfg : CheckConfig)
    (tasks : Array (Task (Option Decl × DeclStatus))) (ht : tasks.size = ds.size)
    (i : Nat) (env : Env) (ss : Array DeclStatus) : CheckReport :=
  if h : i < ds.size then
    let (slot, st) := (tasks[ds.size - 1 - i]'(by omega)).get
    match st with
    | .verified =>
      joinTasks ds cfg tasks ht (i + 1) (env.push slot) (ss.push .verified)
    | _ =>
      checkEnvLoop ds cfg (i + 1) (env.push slot) (ss.push st)
  else
    { env, statuses := ss }
termination_by ds.size - i

private theorem joinTasks_eq (ds : Array Decl) (cfg : CheckConfig)
    (tasks : Array (Task (Option Decl × DeclStatus))) (ht : tasks.size = ds.size)
    (htasks : ∀ (j : Nat) (hj : j < ds.size),
      (tasks[ds.size - 1 - j]'(by omega)).get = checkDeclStatus cfg (specPrefix ds j) ds[j])
    (i : Nat) (_hi : i ≤ ds.size) (ss : Array DeclStatus) :
    joinTasks ds cfg tasks ht i (specPrefix ds i) ss =
      checkEnvLoop ds cfg i (specPrefix ds i) ss := by
  rw [joinTasks, checkEnvLoop]
  split
  · rename_i hlt
    have hget := htasks i hlt
    have hstep : checkEnvStep cfg (specPrefix ds i) ss ds[i] =
        ((specPrefix ds i).push (checkDeclStatus cfg (specPrefix ds i) ds[i]).1,
         ss.push (checkDeclStatus cfg (specPrefix ds i) ds[i]).2) := rfl
    rw [hget, hstep]
    cases hres : checkDeclStatus cfg (specPrefix ds i) ds[i] with
    | mk slot st =>
      cases st with
      | verified =>
        have hslot : slot = some ds[i] := by
          have := checkDeclStatus_verified_slot cfg (specPrefix ds i) ds[i] (by rw [hres])
          rw [hres] at this
          exact this
        subst hslot
        dsimp only
        rw [specPrefix_push ds i hlt]
        exact joinTasks_eq ds cfg tasks ht htasks (i + 1) (by omega) (ss.push .verified)
      | axiom_ => rfl
      | skippedFuel => rfl
      | skippedDependsOn deps => rfl
      | rejected err => rfl
  · rfl
termination_by ds.size - i

/-- Check declarations `0..ds.size` speculatively in parallel, returning a report
    provably equal to `checkEnv ds cfg`. -/
def checkEnvParallel (ds : Array Decl) (cfg : CheckConfig) : CheckReport :=
  let fullSlots := ds.map some
  let tasks := spawnDesc ds fullSlots cfg ds.size (Nat.le_refl _) (Array.mkEmpty ds.size)
  have ht : tasks.size = ds.size := by
    simp [tasks, spawnDesc_size]
  joinTasks ds cfg tasks ht 0 {} (Array.mkEmpty ds.size)

theorem checkEnvParallel_eq (ds : Array Decl) (cfg : CheckConfig) :
    checkEnvParallel ds cfg = checkEnv ds cfg := by
  unfold checkEnvParallel checkEnv
  have htasks := spawnDesc_get ds cfg ds.size (Nat.le_refl _) (Array.mkEmpty ds.size)
    (by simp) (by intro j hj1 hj2; omega)
  simpa [specPrefix_zero] using
    joinTasks_eq ds cfg _ (by simp [spawnDesc_size]) htasks 0 (Nat.zero_le _) (Array.mkEmpty ds.size)

private theorem checkEnvLoop_of_all_verified (ds : Array Decl) (cfg : CheckConfig)
    (hall : ∀ (i : Nat) (hi : i < ds.size),
      checkDeclStatus cfg (specPrefix ds i) ds[i] = (some ds[i], .verified))
    (i : Nat) (hi : i ≤ ds.size) :
    checkEnvLoop ds cfg i (specPrefix ds i) (Array.replicate i .verified) =
      { env := ⟨ds.map some⟩, statuses := Array.replicate ds.size .verified } := by
  unfold checkEnvLoop
  split
  · rename_i hlt
    have hstep : checkEnvStep cfg (specPrefix ds i) (Array.replicate i .verified) ds[i] =
        (specPrefix ds (i + 1), Array.replicate (i + 1) .verified) := by
      unfold checkEnvStep
      rw [hall i hlt]
      simp [specPrefix_push ds i hlt, Array.replicate_succ]
    rw [hstep]
    exact checkEnvLoop_of_all_verified ds cfg hall (i + 1) (by omega)
  · have heq : i = ds.size := by omega
    subst heq
    simp [specPrefix_all]
termination_by ds.size - i

/-- If every declaration `i` verifies under its speculative prefix `specPrefix ds i`,
    then `checkEnv ds cfg` accepts every declaration as `.verified`. -/
theorem checkEnv_of_all_verified (ds : Array Decl) (cfg : CheckConfig)
    (hall : ∀ (i : Nat) (hi : i < ds.size),
      checkDeclStatus cfg (specPrefix ds i) ds[i] = (some ds[i], .verified)) :
    checkEnv ds cfg =
      { env := ⟨ds.map some⟩, statuses := Array.replicate ds.size .verified } := by
  unfold checkEnv
  have h0 : (Array.mkEmpty ds.size : Array DeclStatus) = Array.replicate 0 .verified := by
    simp
  rw [h0, ← specPrefix_zero ds]
  exact checkEnvLoop_of_all_verified ds cfg hall 0 (Nat.zero_le _)

end CoreKernel
