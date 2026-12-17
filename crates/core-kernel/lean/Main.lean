import CoreKernel
import CoreKernel.Parallel
import CoreKernel.FastParallel
import Std.Sync.Mutex
import Std.Data.HashMap

/-!
Standalone Lean 4 `K0` CLI (`k0_lean`), mirroring Rust's `k0-check`.

Usage:
  k0_lean [--fuel N] [--max-level N] [--allow-axioms] [--lenient] [--parallel] [--jobs N]
          [--progress] [--print-slow N] [--print-verified] [--verdicts] [--legacy] <file.k0>

Exit status 0 means every declaration in the file was verified: none rejected,
none skipped for fuel or for a skipped dependency, and none admitted without a
body unless `--allow-axioms` was given. A file with no declarations is an
error. `--lenient` restores the older rule, under which only a rejection fails
the run; `--strict` is accepted and changes nothing. Exit status 1: a
declaration was not verified. 2: the file or the command line was not
understood. `k0-check` follows the same rules.

`--verdicts` prints one `verdict\t<index>\t<class>\t<name>` line per
declaration, as `k0-check --verdicts` does.

What is proved and what is not. Without `--parallel`, `--progress` or
`--print-slow`, the statuses come from one call of `checkEnvFast`, the function
`checkEnvFast_sound` and `checkEnvFast_le3_consistent` are about (the latter
only with `--max-level 3` and without `--allow-axioms`). `--parallel` runs the
worker pool below instead: it calls the proved per-declaration function
`checkDeclStatusFast` and joins the answers the way `checkEnvFast_of_all_verified`
justifies, but the pool and the join are IO code that no theorem covers. The
decoders (`FastWire.lean`, `Wire.lean`) and this file's argument handling are
unproved as well. `--legacy` selects the tree-based `Check.lean` checker.
-/

open CoreKernel

/-- Budget-capped AST node count (safe on DAG-shared expressions) for legacy scheduling. -/
private def exprSizeBudget (e : Expr) (b : Nat) : Nat :=
  if b == 0 then 0 else
  let b' := b - 1
  match e with
  | .var _ | .const _ | .sort _ | .unit _ | .triv _ | .empty _
  | .nat | .zero | .natLit _ | .sEmpty _ => b'
  | .fst a | .snd a | .succ a | .squash a | .unsquashEmpty a =>
    exprSizeBudget a b'
  | .pi a b0 | .lam a b0 | .app a b0 | .sigma a b0 | .elimEmpty a b0 | .sum a b0
  | .refl a b0 | .sRefl a b0 | .elimSEmpty a b0 | .mkSquash a b0 | .w a b0 | .wf _ a b0 =>
    exprSizeBudget b0 (exprSizeBudget a b')
  | .inl a b0 c | .inr a b0 c | .id a b0 c | .j a b0 c | .sEq a b0 c
  | .elimSquash a b0 c | .elimW a b0 c | .elimWf a b0 c =>
    exprSizeBudget c (exprSizeBudget b0 (exprSizeBudget a b'))
  | .pair a b0 c d | .case a b0 c d | .elimNat a b0 c d | .sup a b0 c d | .supf _ a b0 c d =>
    exprSizeBudget d (exprSizeBudget c (exprSizeBudget b0 (exprSizeBudget a b')))

private def declSizeCapped (cap : Nat) (d : Decl) : Nat :=
  let r1 := exprSizeBudget d.ty cap
  let r2 := match d.body with
    | none => r1
    | some body => exprSizeBudget body r1
  cap - r2

private structure ActiveTask where
  name : String
  startMs : Nat

private structure ProgressState where
  done : Nat := 0
  verified : Nat := 0
  failed : Nat := 0
  slowestMs : Nat := 0
  slowestName : String := ""
  lastReportMs : Nat := 0
  finished : Bool := false
  reportedFinal : Bool := false
  active : Std.HashMap Nat ActiveTask := {}

private def fmtSec (ms : Nat) : String :=
  let tenths := ms / 100
  s!"{tenths / 10}.{tenths % 10}s"

private def formatProgressLine (total startAllMs nowMs : Nat) (st : ProgressState) : String :=
  let elapsed := fmtSec (nowMs - startAllMs)
  let counts :=
    if st.failed == 0 then
      s!"{st.verified}/{total} verified"
    else
      s!"{st.done}/{total} done ({st.verified} verified, {st.failed} non-verified)"
  let slowestStr :=
    if st.slowestName.isEmpty then "none"
    else s!"{st.slowestName} ({fmtSec st.slowestMs})"
  let activeArr := st.active.toArray.qsort (fun a b =>
    if a.2.startMs != b.2.startMs then a.2.startMs < b.2.startMs else a.1 < b.1)
  let activeStr :=
    if activeArr.isEmpty then "none"
    else
      let shown := activeArr.extract 0 4
      let parts := shown.toList.map fun (idx, act) =>
        s!"#{idx} {act.name} ({fmtSec (nowMs - act.startMs)})"
      let base := ", ".intercalate parts
      if activeArr.size > 4 then s!"{base}, ... (+{activeArr.size - 4})" else base
  s!"[k0_lean] {counts} ({elapsed}) | slowest: {slowestStr} | active: {activeStr}"

private def emitStderr (line : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn line
  err.flush

private def spawnHeartbeat (n startAllMs : Nat) (stateMutex : Std.Mutex ProgressState) :
    IO (Task (Except IO.Error Unit)) :=
  IO.asTask (prio := .dedicated) do
    while true do
      IO.sleep 150
      let now ← IO.monoMsNow
      let msgOpt ← stateMutex.atomically do
        let st ← get
        if st.finished then
          return some (none : Option String)
        else if now - st.lastReportMs >= 5000 then
          set { st with lastReportMs := now }
          return some (some (formatProgressLine n startAllMs now st))
        else
          return none
      match msgOpt with
      | some none => break
      | some (some line) => emitStderr line
      | none => pure ()

-- ============================================================================
-- Fast (Arena + DAG + Memo) IO drivers
-- ============================================================================

/-- Budget-capped base-arena node visit count for work-stealing prioritization. -/
private def baseNodeSizeCapped (base : BaseArena) (id : NodeId) (budget : Nat) : Nat := Id.run do
  let mut stack : Array NodeId := #[id]
  let mut rem := budget
  while rem > 0 do
    let some cur := stack.back? | break
    stack := stack.pop
    rem := rem - 1
    let i := cur.toNat
    if h : i < base.nodes.size then
      let n := base.nodes[i]
      let ar := tagArity n.tag
      if ar > 0 then stack := stack.push n.c0
      if ar > 1 then stack := stack.push n.c1
      if ar > 2 then stack := stack.push n.c2
      if ar > 3 then stack := stack.push n.c3
  return rem

private def fastDeclSizeCapped (base : BaseArena) (cap : Nat) (d : FastDecl) : Nat :=
  let r1 := baseNodeSizeCapped base d.ty cap
  let r2 := match d.body with
    | none => r1
    | some body => baseNodeSizeCapped base body r1
  cap - r2

/-- For each base node, one more than the largest declaration index a `const`
    under it names (`0` if it names none). Children precede their parents in a
    decoded arena, so one pass in index order is enough. -/
private def constBounds (base : BaseArena) : Array Nat := Id.run do
  let mut out : Array Nat := Array.mkEmpty base.nodes.size
  for n in base.nodes do
    let mut b : Nat := if n.tag == tagConst then n.aux.toNat + 1 else 0
    let ar := tagArity n.tag
    if ar > 0 then b := max b (out.getD n.c0.toNat 0)
    if ar > 1 then b := max b (out.getD n.c1.toNat 0)
    if ar > 2 then b := max b (out.getD n.c2.toNat 0)
    if ar > 3 then b := max b (out.getD n.c3.toNat 0)
    out := out.push b
  return out

/-- Whether every declaration refers only to declarations before it.

    The worker pool checks declaration `i` against all of `0..i` taken as
    accepted. A declaration that names itself or a later one is never admitted
    by the serial checker, but taken as accepted it unfolds to itself without
    end in the worker of anything that uses it, and the worker dies of stack
    overflow instead of answering. Such a file is checked serially. -/
private def refsPointBackward (base : BaseArena) (decls : Array FastDecl) : Bool := Id.run do
  let bounds := constBounds base
  for h : i in [:decls.size] do
    let d := decls[i]
    let bodyBound := match d.body with
      | some b => bounds.getD b.toNat 0
      | none => 0
    if max (bounds.getD d.ty.toNat 0) bodyBound > i then
      return false
  return true

/-- Build a tail-latency-free work-stealing schedule:
    1. Heavy-DAG declarations (`size ≥ 128`) first, descending by `(size, idx)` so
       expensive proof-term declarations start at `t = 0`.
    2. Remaining light declarations in stride-64 interleaved order so compute-heavy
       `refl` proofs anywhere in the file (e.g. `BitVec` theorems at low indices)
       never cluster at the very end. -/
private def buildFastSchedule (base : BaseArena) (decls : Array FastDecl) : Array Nat := Id.run do
  let n := decls.size
  let mut heavy : Array (Nat × Nat) := #[]
  let mut light : Array Nat := #[]
  for h : i in [:n] do
    let sz := fastDeclSizeCapped base 256 decls[i]
    if sz >= 128 then
      heavy := heavy.push (sz, i)
    else
      light := light.push i
  heavy := heavy.qsort (fun a b => if a.1 != b.1 then a.1 > b.1 else a.2 > b.2)
  let mut order : Array Nat := Array.mkEmpty n
  for (_, idx) in heavy do
    order := order.push idx
  let stride := 64
  let m := light.size
  for r in [:min stride m] do
    let mut pos := r
    while pos < m do
      order := order.push light[pos]!
      pos := pos + stride
  return order

private def runFastParallelIO (base : BaseArena) (decls : Array FastDecl) (cfg : CheckConfig)
    (progress : Bool) (printSlow : Nat) (jobs : Nat) : IO (FastCheckReport × Array (Nat × Nat × String)) := do
  let n := decls.size
  if !Arena.checkBaseWF base then
    return ({ env := FastEnv.ofSlots (Array.replicate n none),
              statuses := Array.replicate n (.rejected (.unknownConst 0)) }, #[])
  let fullSlots : Array (Option FastDecl) := decls.map some
  let order : Array Nat := buildFastSchedule base decls
  let startAllMs ← IO.monoMsNow
  let stateMutex ← Std.Mutex.new ({ lastReportMs := startAllMs } : ProgressState)
  let nextMutex ← Std.Mutex.new (0 : Nat)

  let heartbeatTask ←
    if progress then pure (some (← spawnHeartbeat n startAllMs stateMutex))
    else pure none

  -- Fixed-size worker pool stealing from `order` (heavy DAGs first, light decls strided)
  -- while bounding live arenas and memory to `jobs`.
  let workerCount := max 1 (min jobs n)
  let mut workers : Array (Task (Except IO.Error (Array (Nat × Option FastDecl × DeclStatus × Nat)))) :=
    Array.mkEmpty workerCount
  for _ in [:workerCount] do
    let t ← IO.asTask (prio := .dedicated) do
      let mut localRes : Array (Nat × Option FastDecl × DeclStatus × Nat) := #[]
      while true do
        let idxOpt ← nextMutex.atomically do
          let pos ← get
          if pos >= order.size then
            return none
          else
            set (pos + 1)
            return some order[pos]!
        let some idx := idxOpt | break
        let d := decls[idx]!
        let t0 ← IO.monoMsNow
        if progress then
          stateMutex.atomically do
            modify fun st =>
              { st with active := st.active.insert idx { name := d.name, startMs := t0 } }
        let env : FastEnv := FastEnv.prefixOf fullSlots idx
        let (slot, status) := checkDeclStatusFast base cfg env d
        let t1 ← IO.monoMsNow
        let dur := t1 - t0
        if progress then
          let lineOpt ← stateMutex.atomically do
            let st ← get
            let active' := st.active.erase idx
            let done' := st.done + 1
            let (verified', failed') :=
              match status with
              | .verified => (st.verified + 1, st.failed)
              | _ => (st.verified, st.failed + 1)
            let (slowestMs', slowestName') :=
              if dur > st.slowestMs || st.slowestName.isEmpty then
                (dur, d.name)
              else
                (st.slowestMs, st.slowestName)
            let shouldReport := t1 - st.lastReportMs >= 2000
            let st' : ProgressState := {
              st with
              done := done'
              verified := verified'
              failed := failed'
              slowestMs := slowestMs'
              slowestName := slowestName'
              lastReportMs := if shouldReport then t1 else st.lastReportMs
              reportedFinal := st.reportedFinal || (shouldReport && done' == n)
              active := active'
            }
            set st'
            if shouldReport then
              return some (formatProgressLine n startAllMs t1 st')
            else
              return none
          if let some line := lineOpt then
            emitStderr line
        localRes := localRes.push (idx, slot, status, dur)
      return localRes
    workers := workers.push t

  let mut results : Array (Option (Option FastDecl × DeclStatus × Nat)) :=
    Array.replicate n none
  for w in workers do
    let chunk ← IO.ofExcept (← IO.wait w)
    for (idx, slot, status, dur) in chunk do
      results := results.set! idx (some (slot, status, dur))

  -- Join in ascending order; justified by `checkEnvFast_of_all_verified` when all `.verified`.
  let mut timings : Array (Nat × Nat × String) :=
    if printSlow > 0 then Array.mkEmpty n else #[]
  let mut firstFail : Option (Nat × Option FastDecl × DeclStatus) := none
  for h : i in [:n] do
    let some (slot, status, dur) := results[i]!
      | throw <| IO.userError s!"internal error: missing result for decl {i}"
    if printSlow > 0 then
      timings := timings.push (dur, i, decls[i].name)
    match status with
    | .verified => pure ()
    | _ =>
      if firstFail.isNone then
        firstFail := some (i, slot, status)

  if let some ht := heartbeatTask then
    stateMutex.atomically do
      modify fun st => { st with finished := true }
    let _ ← IO.wait ht

  let report : FastCheckReport ←
    match firstFail with
    | none =>
      if progress then
        let now ← IO.monoMsNow
        let lineOpt ← stateMutex.atomically do
          let st ← get
          if st.reportedFinal then return none
          else return some (formatProgressLine n startAllMs now st)
        if let some line := lineOpt then
          emitStderr line
      pure { env := FastEnv.ofSlots fullSlots, statuses := Array.replicate n .verified }
    | some (k, slot, status) =>
      if progress then
        let now ← IO.monoMsNow
        emitStderr s!"[k0_lean] first non-verified at #{k} {decls[k]!.name} ({fmtSec (now - startAllMs)}); finishing serially from #{k + 1}"
      let envK : FastEnv := (specPrefixFast decls k).push slot
      let ssK : Array DeclStatus := (Array.replicate k .verified).push status
      pure (checkEnvLoopFast base decls cfg (k + 1) envK ssK)

  return (report, timings)

private def runFastSerialIO (base : BaseArena) (decls : Array FastDecl) (cfg : CheckConfig)
    (progress : Bool) (printSlow : Nat) : IO (FastCheckReport × Array (Nat × Nat × String)) := do
  let n := decls.size
  if !Arena.checkBaseWF base then
    return ({ env := FastEnv.ofSlots (Array.replicate n none),
              statuses := Array.replicate n (.rejected (.unknownConst 0)) }, #[])
  let startAllMs ← IO.monoMsNow
  let mut lastReportMs := startAllMs
  let mut env : FastEnv := FastEnv.prefixOf (decls.map some) 0
  let mut ss : Array DeclStatus := Array.mkEmpty n
  let mut verified : Nat := 0
  let mut failed : Nat := 0
  let mut slowestMs : Nat := 0
  let mut slowestName : String := ""
  let mut timings : Array (Nat × Nat × String) :=
    if printSlow > 0 then Array.mkEmpty n else #[]
  for h : i in [:n] do
    let d := decls[i]
    let t0 ← IO.monoMsNow
    let (env', ss') := checkEnvStepFast base cfg env ss d
    let t1 ← IO.monoMsNow
    let dur := t1 - t0
    env := env'
    ss := ss'
    match ss.back? with
    | some .verified => verified := verified + 1
    | _ => failed := failed + 1
    if dur > slowestMs || slowestName.isEmpty then
      slowestMs := dur
      slowestName := d.name
    if printSlow > 0 then
      timings := timings.push (dur, i, d.name)
    if progress && (t1 - lastReportMs >= 2000 || i + 1 == n) then
      lastReportMs := t1
      let st : ProgressState := {
        done := i + 1, verified, failed, slowestMs, slowestName, lastReportMs
      }
      emitStderr (formatProgressLine n startAllMs t1 st)
  return ({ env, statuses := ss }, timings)

-- ============================================================================
-- Legacy (tree-based `Check.lean`) IO drivers
-- ============================================================================

private def runParallelIO (decls : Array Decl) (cfg : CheckConfig)
    (progress : Bool) (printSlow : Nat) : IO (CheckReport × Array (Nat × Nat × String)) := do
  let n := decls.size
  let fullSlots : Array (Option Decl) := decls.map some
  let startAllMs ← IO.monoMsNow
  let stateMutex ← Std.Mutex.new ({ lastReportMs := startAllMs } : ProgressState)

  let mut order : Array (Nat × Nat) := Array.mkEmpty n
  for h : i in [:n] do
    order := order.push (declSizeCapped 4096 decls[i], i)
  order := order.qsort (fun a b => if a.1 != b.1 then a.1 > b.1 else a.2 > b.2)

  let heartbeatTask ←
    if progress then pure (some (← spawnHeartbeat n startAllMs stateMutex))
    else pure none

  let mut tasks : Array (Option (Task (Except IO.Error (Option Decl × DeclStatus × Nat)))) :=
    Array.replicate n none
  for (_, idx) in order do
    let d := decls[idx]!
    let t ← IO.asTask do
      let t0 ← IO.monoMsNow
      if progress then
        stateMutex.atomically do
          modify fun st =>
            { st with active := st.active.insert idx { name := d.name, startMs := t0 } }
      let env : Env := ⟨fullSlots.extract 0 idx⟩
      let (slot, status) := checkDeclStatus cfg env d
      let t1 ← IO.monoMsNow
      let dur := t1 - t0
      if progress then
        let lineOpt ← stateMutex.atomically do
          let st ← get
          let active' := st.active.erase idx
          let done' := st.done + 1
          let (verified', failed') :=
            match status with
            | .verified => (st.verified + 1, st.failed)
            | _ => (st.verified, st.failed + 1)
          let (slowestMs', slowestName') :=
            if dur > st.slowestMs || st.slowestName.isEmpty then
              (dur, d.name)
            else
              (st.slowestMs, st.slowestName)
          let shouldReport := t1 - st.lastReportMs >= 2000
          let st' : ProgressState := {
            st with
            done := done'
            verified := verified'
            failed := failed'
            slowestMs := slowestMs'
            slowestName := slowestName'
            lastReportMs := if shouldReport then t1 else st.lastReportMs
            reportedFinal := st.reportedFinal || (shouldReport && done' == n)
            active := active'
          }
          set st'
          if shouldReport then
            return some (formatProgressLine n startAllMs t1 st')
          else
            return none
        if let some line := lineOpt then
          emitStderr line
      return (slot, status, dur)
    tasks := tasks.set! idx (some t)

  let mut timings : Array (Nat × Nat × String) :=
    if printSlow > 0 then Array.mkEmpty n else #[]
  let mut firstFail : Option (Nat × Option Decl × DeclStatus) := none
  for h : i in [:n] do
    let some task := tasks[i]!
      | throw <| IO.userError s!"internal error: missing task for decl {i}"
    let res ← IO.wait task
    let (slot, status, dur) ← IO.ofExcept res
    if printSlow > 0 then
      timings := timings.push (dur, i, decls[i].name)
    match status with
    | .verified => pure ()
    | _ =>
      firstFail := some (i, slot, status)
      for j in [i + 1 : n] do
        if let some remTask := tasks[j]! then
          IO.cancel remTask
      break

  if let some ht := heartbeatTask then
    stateMutex.atomically do
      modify fun st => { st with finished := true }
    let _ ← IO.wait ht

  let report : CheckReport ←
    match firstFail with
    | none =>
      if progress then
        let now ← IO.monoMsNow
        let lineOpt ← stateMutex.atomically do
          let st ← get
          if st.reportedFinal then return none
          else return some (formatProgressLine n startAllMs now st)
        if let some line := lineOpt then
          emitStderr line
      pure { env := ⟨fullSlots⟩, statuses := Array.replicate n .verified }
    | some (k, slot, status) =>
      if progress then
        let now ← IO.monoMsNow
        emitStderr s!"[k0_lean] first non-verified at #{k} {decls[k]!.name} ({fmtSec (now - startAllMs)}); finishing serially from #{k + 1}"
      let envK : Env := (specPrefix decls k).push slot
      let ssK : Array DeclStatus := (Array.replicate k .verified).push status
      pure (checkEnvLoop decls cfg (k + 1) envK ssK)

  return (report, timings)

private def runSerialIO (decls : Array Decl) (cfg : CheckConfig)
    (progress : Bool) (printSlow : Nat) : IO (CheckReport × Array (Nat × Nat × String)) := do
  let n := decls.size
  let startAllMs ← IO.monoMsNow
  let mut lastReportMs := startAllMs
  let mut env : Env := {}
  let mut ss : Array DeclStatus := Array.mkEmpty n
  let mut verified : Nat := 0
  let mut failed : Nat := 0
  let mut slowestMs : Nat := 0
  let mut slowestName : String := ""
  let mut timings : Array (Nat × Nat × String) :=
    if printSlow > 0 then Array.mkEmpty n else #[]
  for h : i in [:n] do
    let d := decls[i]
    let t0 ← IO.monoMsNow
    let (env', ss') := checkEnvStep cfg env ss d
    let t1 ← IO.monoMsNow
    let dur := t1 - t0
    env := env'
    ss := ss'
    match ss.back? with
    | some .verified => verified := verified + 1
    | _ => failed := failed + 1
    if dur > slowestMs || slowestName.isEmpty then
      slowestMs := dur
      slowestName := d.name
    if printSlow > 0 then
      timings := timings.push (dur, i, d.name)
    if progress && (t1 - lastReportMs >= 2000 || i + 1 == n) then
      lastReportMs := t1
      let st : ProgressState := {
        done := i + 1, verified, failed, slowestMs, slowestName, lastReportMs
      }
      emitStderr (formatProgressLine n startAllMs t1 st)
  return ({ env, statuses := ss }, timings)

def main (args : List String) : IO UInt32 := do
  let mut fuel : Nat := 5_000_000
  let mut maxLevel : Option Level := none
  let mut allowAxioms : Bool := false
  let mut parallel : Bool := false
  let mut jobs : Nat := 4
  let mut progress : Bool := false
  let mut printSlow : Nat := 0
  let mut lenient : Bool := false
  let mut printVerified : Bool := false
  let mut verdicts : Bool := false
  let mut legacy : Bool := false
  let mut path : Option String := none

  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--fuel" :: v :: tl =>
      let some n := v.toNat?
        | IO.eprintln s!"k0_lean: invalid --fuel `{v}`"; return 2
      fuel := n
      rest := tl
    | "--max-level" :: v :: tl =>
      let some n := v.toNat?
        | IO.eprintln s!"k0_lean: invalid --max-level `{v}`"; return 2
      if n >= UInt64.size then
        IO.eprintln s!"k0_lean: --max-level `{v}` out of UInt64 range"; return 2
      maxLevel := some n.toUInt64
      rest := tl
    | "--allow-axioms" :: tl =>
      allowAxioms := true; rest := tl
    | "--parallel" :: tl =>
      parallel := true; rest := tl
    | "--jobs" :: v :: tl =>
      let some n := v.toNat?
        | IO.eprintln s!"k0_lean: invalid --jobs `{v}`"; return 2
      if n == 0 then
        IO.eprintln "k0_lean: --jobs must be >= 1"; return 2
      jobs := n
      rest := tl
    | "--progress" :: tl =>
      progress := true; rest := tl
    | "--print-slow" :: v :: tl =>
      let some n := v.toNat?
        | IO.eprintln s!"k0_lean: invalid --print-slow `{v}`"; return 2
      printSlow := n
      rest := tl
    | "--strict" :: tl =>
      rest := tl
    | "--lenient" :: tl =>
      lenient := true; rest := tl
    | "--verdicts" :: tl =>
      verdicts := true; rest := tl
    | "--print-verified" :: tl =>
      printVerified := true; rest := tl
    | "--legacy" :: tl =>
      legacy := true; rest := tl
    | "--fast" :: tl =>
      legacy := false; rest := tl
    | "-h" :: _ | "--help" :: _ =>
      IO.eprintln "usage: k0_lean [--fuel N] [--max-level N] [--allow-axioms] [--lenient] [--parallel] [--jobs N] [--progress] [--print-slow N] [--print-verified] [--verdicts] [--legacy] <file.k0>\n\nexit 0: every declaration verified (with --allow-axioms, bodyless ones are admitted);\nexit 1: a declaration was rejected or skipped; exit 2: unreadable input.\n--lenient: only a rejection fails the run."
      return 0
    | arg :: tl =>
      if arg.startsWith "-" then
        IO.eprintln s!"k0_lean: unknown flag `{arg}`"; return 2
      if path.isSome then
        IO.eprintln "k0_lean: expected a single .k0 file path"; return 2
      path := some arg
      rest := tl
    | [] => break

  let some filePath := path
    | IO.eprintln "k0_lean: missing <file.k0> argument"; return 2
  let input ← match (← (IO.FS.readFile filePath).toBaseIO) with
    | .ok text => pure text
    | .error err => IO.eprintln s!"k0_lean: read `{filePath}`: {err}"; return 2
  let cfg : CheckConfig := { fuelPerDecl := fuel, allowAxioms, maxLevel }

  let (names, statuses, timings) ←
    if legacy then
      let decls ← match decodeWire input with
        | .ok d => pure d
        | .error err => IO.eprintln s!"k0_lean: decode `{filePath}`: {err}"; return 2
      let (report, timings) ←
        if parallel && (progress || printSlow > 0) then
          runParallelIO decls cfg progress printSlow
        else if parallel then
          pure (checkEnvParallel decls cfg, #[])
        else if progress || printSlow > 0 then
          runSerialIO decls cfg progress printSlow
        else
          pure (checkEnv decls cfg, #[])
      pure (decls.map (·.name), report.statuses, timings)
    else
      let (base, decls) ← match decodeWireFast input with
        | .ok res => pure res
        | .error err => IO.eprintln s!"k0_lean: decode `{filePath}`: {err}"; return 2
      let poolSafe := !parallel || refsPointBackward base decls
      if !poolSafe then
        IO.eprintln "k0_lean: a declaration refers to itself or to a later one; checking serially"
      let (report, timings) ←
        if parallel && poolSafe then
          runFastParallelIO base decls cfg progress printSlow jobs
        else if progress || printSlow > 0 then
          runFastSerialIO base decls cfg progress printSlow
        else
          pure (checkEnvFast base decls cfg, #[])
      pure (decls.map (·.name), report.statuses, timings)

  if statuses.isEmpty then
    IO.eprintln s!"k0_lean: `{filePath}` declares nothing; an empty certificate verifies nothing"
    return 2

  if printSlow > 0 then
    let sorted := timings.qsort (fun a b =>
      if a.1 != b.1 then a.1 > b.1 else a.2.1 < b.2.1)
    let top := sorted.extract 0 (min printSlow sorted.size)
    let err ← IO.getStderr
    for (dur, idx, name) in top do
      err.putStrLn s!"slow\t{dur}ms\t{idx}\t{name}"
    err.flush

  let mut verified : Nat := 0
  let mut axioms : Nat := 0
  let mut skippedFuel : Nat := 0
  let mut skippedDep : Nat := 0
  let mut rejected : Nat := 0

  for h : i in [:statuses.size] do
    if verdicts then
      let cls := match statuses[i] with
        | .verified => "verified"
        | .axiom_ => "axiom"
        | .skippedFuel => "skipped-fuel"
        | .skippedDependsOn _ => "skipped-dep"
        | .rejected _ => "rejected"
      IO.println s!"verdict\t{i}\t{cls}\t{names[i]!}"
    match statuses[i] with
    | .verified =>
      verified := verified + 1
      if printVerified then
        IO.println s!"ok\t{i}\t{names[i]!}"
    | .axiom_ =>
      axioms := axioms + 1
    | .skippedFuel =>
      skippedFuel := skippedFuel + 1
    | .skippedDependsOn _ =>
      skippedDep := skippedDep + 1
    | .rejected err =>
      rejected := rejected + 1
      IO.eprintln s!"rejected\t{i}\t{names[i]!}\t{err}"

  IO.println s!"k0_lean {filePath}: {statuses.size} decls, {verified} verified, {axioms} axioms, {skippedFuel} skipped-fuel, {skippedDep} skipped-dep, {rejected} rejected"

  -- `axiom_` is reported only when `--allow-axioms` admitted it; without the
  -- flag a bodyless declaration is a rejection.
  let ok := if lenient then rejected == 0 else verified + axioms == statuses.size
  return if ok then 0 else 1
