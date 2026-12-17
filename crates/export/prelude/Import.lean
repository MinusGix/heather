/-
The kernel route's check (docs/library/export-fragment-design.md §5.6): hand
every declaration of a `.hxk` file to Lean's kernel and report what it
accepted. `HxKernel.lean` is the reader and describes the file.

  LEAN_PATH=<dir with Hx.olean and HxKernel.olean> lean --run Import.lean Sweep.hxk
-/
import HxKernel

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: lean --run Import.lean FILE.hxk"; return 2
  let st ← load path
  IO.println st.summary
  return if st.failed == 0 then 0 else 1
