import K1.Read

/-! `check FILE [STEPS]` checks the declarations in a file from `heather check --wire-out`. A declaration that isn't
accepted ends the run: everything after it could use it. -/

open K1 Checker

def main (args : List String) : IO UInt32 := do
  let path :: rest := args | throw <| .userError "usage: check FILE [STEPS]"
  let budget : Budget := ⟨(rest.head?.bind String.toNat?).getD 1000000⟩
  let ds ← IO.ofExcept (Read.file (← IO.FS.readBinFile path))
  let mut dev : { d : Dev // d.Good } := ⟨#[], Dev.good_empty⟩
  let mut count := 0
  for d in ds do
    let start ← IO.monoMsNow
    let result := do
      let d ← d.fill budget dev.1
      let ⟨h⟩ ← accept budget dev.1 dev.2 d
      return (⟨dev.1.add d, h⟩ : { d : Dev // d.Good })
    match result with
    | .ok next => dev := next
    | .error e =>
      let why := match e with
        | .refused why => why
        | .late => "more steps needed"
      IO.println s!"declaration {count}, global {dev.1.size}: {why}. {count} of {ds.length} accepted"
      return 1
    let time := (← IO.monoMsNow) - start
    if time > 1000 then IO.println s!"declaration {count} took {time} ms"
    count := count + 1
  IO.println s!"accepted {count} declarations with {dev.1.size} globals"
  return 0
