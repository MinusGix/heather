import CoreKernel
import CoreKernel.Parallel

/-!
Standalone Lean 4 `K0` CLI (`k0_lean`), mirroring Rust's `k0-check`.

Usage:
  k0_lean [--fuel N] [--max-level N] [--allow-axioms] [--strict] [--parallel] [--print-verified] <file.k0>
-/

open CoreKernel

def main (args : List String) : IO UInt32 := do
  let mut fuel : Nat := 5_000_000
  let mut maxLevel : Option Level := none
  let mut allowAxioms : Bool := false
  let mut parallel : Bool := false
  let mut strict : Bool := false
  let mut printVerified : Bool := false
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
    | "--strict" :: tl =>
      strict := true; rest := tl
    | "--print-verified" :: tl =>
      printVerified := true; rest := tl
    | "-h" :: _ | "--help" :: _ =>
      IO.eprintln "usage: k0_lean [--fuel N] [--max-level N] [--allow-axioms] [--strict] [--parallel] [--print-verified] <file.k0>"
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
  let input ← IO.FS.readFile filePath
  let decls ← match decodeWire input with
    | .ok d => pure d
    | .error err => IO.eprintln s!"k0_lean: decode `{filePath}`: {err}"; return 2

  let cfg : CheckConfig := { fuelPerDecl := fuel, allowAxioms, maxLevel }
  let report := if parallel then checkEnvParallel decls cfg else checkEnv decls cfg
  let mut verified : Nat := 0
  let mut axioms : Nat := 0
  let mut skippedFuel : Nat := 0
  let mut skippedDep : Nat := 0
  let mut rejected : Nat := 0

  for h : i in [:report.statuses.size] do
    match report.statuses[i] with
    | .verified =>
      verified := verified + 1
      if printVerified then
        IO.println s!"ok\t{i}\t{decls[i]!.name}"
    | .axiom_ => axioms := axioms + 1
    | .skippedFuel => skippedFuel := skippedFuel + 1
    | .skippedDependsOn _ => skippedDep := skippedDep + 1
    | .rejected err =>
      rejected := rejected + 1
      IO.eprintln s!"rejected\t{i}\t{decls[i]!.name}\t{err}"

  IO.println s!"k0_lean {filePath}: {decls.size} decls, {verified} verified, {axioms} axioms, {skippedFuel} skipped-fuel, {skippedDep} skipped-dep, {rejected} rejected"

  let ok := if strict then verified == decls.size else rejected == 0
  return if ok then 0 else 1
