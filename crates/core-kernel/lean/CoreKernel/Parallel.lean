import CoreKernel.Check

/-!
Speculative parallel replay for large, normally valid certificates.
Every job runs the ordinary checkEnvStep. If a declaration fails, discard
all later speculative results and resume serially from its actual result.
The returned report is proved equal to the serial report, even on failure.
-/
namespace CoreKernel

private def verified : Option DeclStatus → Bool
  | some .verified => true
  | _ => false

private theorem verified_step (cfg : CheckConfig) (env : Env)
    (ss : Array DeclStatus) (d : Decl)
    (h : verified (checkEnvStep cfg env ss d).2.back?) :
    checkEnvStep cfg env ss d = (env.push (some d), ss.push .verified) := by
  revert h
  dsimp only [checkEnvStep]
  repeat' split
  all_goals simp [verified]

-- Keep the speculative result strict so that the next job is scheduled
-- before the current job is joined.
@[noinline] private def joinStep (job : Task (Env × Array DeclStatus))
    (later : CheckReport) (retry : Env → Array DeclStatus → CheckReport) : CheckReport :=
  let (env, ss) := job.get
  if verified ss.back? then later else retry env ss

private def parallelLoop (ds : Array Decl) (cfg : CheckConfig) (i : Nat)
    (env : Env) (ss : Array DeclStatus) : CheckReport :=
  if h : i < ds.size then
    let d := ds[i]
    let job := Task.spawn fun _ => checkEnvStep cfg env ss d
    joinStep job (parallelLoop ds cfg (i+1) (env.push (some d)) (ss.push .verified))
      (checkEnvLoop ds cfg (i+1))
  else { env, statuses := ss }
termination_by ds.size - i

private theorem parallelLoop_eq (ds : Array Decl) (cfg : CheckConfig) (i : Nat)
    (env : Env) (ss : Array DeclStatus) :
    parallelLoop ds cfg i env ss = checkEnvLoop ds cfg i env ss := by
  rw [parallelLoop, checkEnvLoop]
  split
  · rename_i h
    dsimp only [joinStep, Task.spawn]
    by_cases hv : verified (checkEnvStep cfg env ss ds[i]).2.back?
    · rw [verified_step cfg env ss ds[i] hv]
      simpa [verified] using
        parallelLoop_eq ds cfg (i+1) (env.push (some ds[i])) (ss.push .verified)
    · simp [hv]
  · rfl
termination_by ds.size - i

def checkEnvParallel (ds : Array Decl) (cfg : CheckConfig) : CheckReport :=
  parallelLoop ds cfg 0 {} (Array.mkEmpty ds.size)

theorem checkEnvParallel_eq (ds : Array Decl) (cfg : CheckConfig) :
    checkEnvParallel ds cfg = checkEnv ds cfg :=
  parallelLoop_eq ds cfg 0 {} _

end CoreKernel
