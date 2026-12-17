/-
The kernel route's export for other kernels (docs/library/export-fragment-design.md
§7): hand every declaration of a `.hxk` file to Lean's kernel, as
`Import.lean` does, then write what it accepted, with everything those
declarations mention (the `Hx` prelude and the part of Lean's `Init` it
uses), to standard output in the lean4export NDJSON format. That file is a
closed environment, which any checker of the format can recheck with no
Lean and no Heather beside it.

Lean's own exporter writes the file (`LeanExport`, part of Lean from 4.35).
The report goes to standard error. A declaration the kernel rejected is
left out, with whatever depends on it, and the exit status is then 1.

  LEAN_PATH=<dir with Hx.olean and HxKernel.olean> lean --run Ndjson.lean Sweep.hxk > Sweep.ndjson
-/
import HxKernel
import LeanExport.Basic

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: lean --run Ndjson.lean FILE.hxk > FILE.ndjson"; return 2
  let st ← load path
  IO.eprintln st.summary
  LeanExport.dumpEnv st.env (some st.names.toList)
  return if st.failed == 0 then 0 else 1
