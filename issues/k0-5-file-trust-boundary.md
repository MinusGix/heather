---
title: K0.5: tie the emitted ELF to the proved program, retire the legacy binary modes, check the level bound
status: closed
labels: [kernel,native,trust]
area: kernel
milestone: [none]
created: 2026-12-17
updated: 2026-12-24
---

`k0_5_start_strict_sound` (`lib/c0/k0_5_start_sound.hthr`) is a theorem about
the term `k0_5_elf_prog()` on the `"k0 1"` text path. Three things stand
between it and "the file `./k0_5` exited 0, so the certificate is well typed",
and none of them is proved. Found on 2026-12-17 while bringing
`docs/how-heather-earns-trust.md` in line with
`docs/kernel/trust-and-bootstrap-status.md`; both documents now name them.

## 1. The emitted bytes are not tied to the proved program

`emit_k0_5_elf` (`crates/cli/src/export_k0.rs`) reads
`k0_5_elf_prog()` out as a list of numbers and encodes it with the Rust
function `assemble_prog_numbers`, whose comment says it matches
`x86_64_asm::assemble` byte for byte. The only check is that the code length
equals `prog_len(k0_5_elf_prog())`. No theorem and no test compares the bytes
with `asm_code` of the proved program, so the Rust encoder is in the TCB of
the file.

Possible closures, cheapest first:

- a test that evaluates the Heather-side bytes (the route `--emit-k0-5` left
  for speed) and compares them with the emitted file;
- a `refl`-style byte certificate per emitted ELF, as `sample_*_bytes_eq`
  does for the small samples;
- emitting through the `owned fn` pipeline once `bytes_level` can compile the
  checker (Gap B1 of the status document).

## 2. Legacy `.k0b` modes are still in `_start`

Input that does not begin with `k0 1` takes the binary path
(`lib/c0/k0_5_elf.hthr`, modes 0 to 3). Mode 1 (validate-only) exits 0 without
type checking, mode 3 allows axioms, and empty stdin exits 0 with an all-zero
summary. Measured on the 198,628-byte ELF emitted at `505db5463`: empty stdin
exits 0; a 40-byte header with mode 1 and zero nodes exits 0; one line of
non-certificate text ends in SIGSEGV.

Either remove the binary modes from the emitted checker, or give them a
distinct exit status, so that exit 0 is a verdict for any input.

## 3. The level bound is a premise

`./k0_5` has no `--max-level` check. `k0_5_start_strict_sound_le3` concludes
`K0DeclsLevelsLe3(decls) → K0StrictEnvWFLe3(…)`. A level check in
`check_env`, proved against `k0_decl_levels_within(3, d)`, would discharge the
premise.

## What it assumes from elsewhere

- **[[k0-5-check-env-cold-cache-and-start-syscall]]** owns discharging `hdom`
  from the parser's postconditions. Assumed here: only that `hdom` stays a
  premise until then.
- **[[k0-5-whnf-conv-cache-and-fuel]]** owns the native self-check reaching
  exit 0.

## Also noted

No `lean-toolchain` file is checked in under `crates/core-kernel/lean`
(`lake-manifest.json` is ignored), so the replay scripts build `k0_lean` with
whatever Lean is installed. Pinning one makes the recorded replays
reproducible.

## Log

- 2026-12-24: Closed: merged into [[core-kernel-bootstrap]]. Its three gaps are listed there, so that a new version closes them
