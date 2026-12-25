import K1.Write

/-! `check FILE [STEPS [PART PARTS]]` checks the declarations in a file from `heather check --wire-out`. With `PART PARTS`
it takes only every `PARTS`th one, so that several processes can share the work.

If each declaration is accepted, the file is good (`accept`, `good_all`). If one isn't, the program says so and goes on
as if it had been. -/

open K1 Checker

def say (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def main (args : List String) : IO UInt32 := do
  let path :: rest := args | throw <| .userError "usage: check FILE [STEPS [PART PARTS]]"
  let number (i default : Nat) := (rest[i]?.bind String.toNat?).getD default
  let budget : Budget := { steps := number 0 100000 }
  let (part, parts) := (number 1 0, number 2 1)
  let data ← IO.FS.readBinFile path
  let ds ← IO.ofExcept (Read.file data)
  if (Write.file ds).data != data.data then throw <| .userError "written again, these declarations give another file"
  -- The sorts in data types come first, so that all declarations are fixed for what follows.
  let mut dev : (d : Dev) × Tidy d.signature := ⟨#[], some ⟨closed_empty⟩⟩
  let mut filled : Array Decl := #[]
  let mut unfilled : Array (Option Stop) := #[]
  for d in ds do
    let r := d.fill budget dev.1 dev.2
    let x := match r with | .ok x => x | .error _ => d
    filled := filled.push x
    unfilled := unfilled.push (match r with | .ok _ => none | .error e => some e)
    let tidy := dev.2.add x
    dev := ⟨dev.1.add x, tidy⟩
  let mut run := Run.start filled
  let mut count := 0
  let mut refused := 0
  let mut late := 0
  for _ in filled do
    if count % parts = part then
      let start ← IO.monoMsNow
      let mut result : Except Stop Unit := .ok ()
      if h : run.n < filled.size then
        let (r, next) := run.check budget h
        result := r.map fun _ => ()
        run := next
      if let some (some e) := unfilled[count]? then result := .error e
      match result with
      | .ok _ => pure ()
      | .error (.refused why) => refused := refused + 1; say s!"{count} (global {run.dev.size}) refused: {why}"
      | .error .late => late := late + 1; say s!"{count} (global {run.dev.size}) needs more steps"
      let time := (← IO.monoMsNow) - start
      if time > 5000 then say s!"{count} (global {run.dev.size}) took {time} ms"
    if h : run.n < filled.size then run := run.next h
    count := count + 1
  say s!"{count} declarations, {run.dev.size} globals. Part {part} of {parts}: {refused} refused, {late} not finished, all others accepted"
  return if refused + late = 0 then 0 else 1
