---
title: Define the flags both vendors define after shifts, rotates, multiplies and bit counts
status: closed
labels: [native,x86,semantics]
area: heather-in-heather
milestone: [hih-program-logic]
created: 2026-12-10
updated: 2026-12-24
---

The x86-64 model leaves flags undefined that both vendors define. That is
sound (an undefined flag admits every value) and it was chosen because
compiled code reads none of them, but it stops `lift-obj` from proving
anything about foreign code that branches on them, and Minus's direction
(2026-12-10, `docs/surveys/sequent-hol-isa-survey.md` §9) is that the model
should match hardware as far as the vendors guarantee.

## The gap, measured

Replaying x86-hol's hardware observations (survey §5): of 2,187 flag bits
the observations define on the forms Heather has, the model's `defined`
mask covers 1,809. The other 378:

| Forms | Model today | Intel SDM and AMD APM |
|---|---|---|
| `SHL`/`SHR`/`SAR` r32 by imm8, one or CL (`Shift32`); r64 by CL (`ShiftCl`) | all six undefined | at a masked count of zero, every flag kept; otherwise CF, ZF, SF and PF defined, OF defined at a count of one, AF undefined |
| `ROL` r32 (`Shift32`) | all six undefined | at a masked count of zero, every flag kept; otherwise CF defined, OF defined at a count of one, the other four kept |
| `IMUL` r64 and r32, `MUL` r64 (`ImulRR`, `Imul32RI`, `MulR`) | all six undefined | CF and OF defined (whether the high half is significant), the other four undefined |
| `TZCNT`, `LZCNT` (`BitCount`) | all six undefined | CF and ZF defined, the other four undefined |
| `POPCNT` (`BitCount`) | all six undefined | ZF from the source, the other five cleared |

`ShiftImm`, `ShiftOne` and `RorRI32` already carry masks that depend on the
count; `ShiftImm` at a count of one still leaves OF undefined.

## Scope

- State each rule at the common guarantee of the two manuals, citing
  both; x86-hol's `tests/x86UndefinedFlagsScript.sml` header is a
  per-mnemonic table audited against the SDM and s2n-bignum and is a
  cross-check, not the authority.
- The count-dependent forms need the `defined` mask to depend on the
  masked count, as `ror32_defines` does. For `ShiftCl` the count is a
  register, so the mask is a function of the state before.
- A flag observed stable on hardware but undefined in both manuals stays
  undefined (`docs/native/x86-64-reference-materials.md` §2, item 6).
- The determinism layer (`SameDefinedState`, the linux determinism files)
  and the lowering's proofs assume the current masks; the change is
  monotone (more defined), so the proofs that erase undefined flags should
  survive, and the ones that pattern on `undefined_flags()` are the work.

## Done when

The observation replay ([[x86-hol-observation-replay]]) compares every
flag bit the manuals define on the forms the model has, and a lifted
function that branches on CF after a shift by a count has a checked
contract.

## What it assumes from elsewhere

- **[[x86-64-machine-model]]** owns the model.
- **[[x86-hol-observation-replay]]** supplies the cases each tightened rule
  is checked against.

## Log

- 2026-12-24: Closed: done. The new model has the flags of shifts, multiplication and bit counts, and the vendors' choices. lib/x86/Insn/General/Shift.hthr, lib/x86/Insn/General/BitOps.hthr, lib/x86/Config/ChipResult.hthr; docs/native/rattle-x86-port.md: 1,063 open bits compared, all right
