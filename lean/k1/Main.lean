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
  let budget : Budget := ⟨number 0 1000000⟩
  let (part, parts) := (number 1 0, number 2 1)
  let data ← IO.FS.readBinFile path
  let ds ← IO.ofExcept (Read.file data)
  if (Write.file ds).data != data.data then throw <| .userError "written again, these declarations give another file"
  let mut dev : (d : Dev) × Tidy d.signature := ⟨#[], some ⟨closed_empty⟩⟩
  let mut count := 0
  let mut refused := 0
  let mut late := 0
  for d in ds do
    let start ← IO.monoMsNow
    let filled := d.fill budget dev.1 dev.2
    let d := match filled with | .ok d => d | .error _ => d
    if count % parts = part then
      let result := do let _ ← filled; accept budget dev.1 dev.2 d
      match result with
      | .ok ⟨_⟩ => pure ()
      | .error (.refused why) => refused := refused + 1; say s!"{count} (global {dev.1.size}) refused: {why}"
      | .error .late => late := late + 1; say s!"{count} (global {dev.1.size}) needs more steps"
      let time := (← IO.monoMsNow) - start
      if time > 5000 then say s!"{count} (global {dev.1.size}) took {time} ms"
    let tidy := dev.2.add d
    dev := ⟨dev.1.add d, tidy⟩
    count := count + 1
  say s!"{count} declarations, {dev.1.size} globals. Part {part} of {parts}: {refused} refused, {late} not finished, all others accepted"
  return if refused + late = 0 then 0 else 1
