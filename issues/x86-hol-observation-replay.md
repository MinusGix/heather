---
title: Replay x86-hol's hardware observations against the x86-64 model
status: closed
labels: [native,x86,testing]
area: heather-in-heather
milestone: [hih-program-logic]
created: 2026-12-10
updated: 2026-12-24
---

Heather's x86-64 model is checked against hardware by runs recorded in test
comments ("neither run is repeated by the suite",
`lib/_tests/std/arch/x86_64/x86_64_narrow_forms_tests.hthr`). Sequent's
[x86-hol](https://github.com/SequentAI/x86-hol) commits 5,143 observations of
real x86-64 hardware (bytes, input state, reached state or fault) and
regenerates them in its CI. `docs/surveys/sequent-hol-isa-survey.md` §5
replayed them through `decode_instruction` and `execute_register` by
evaluation: 422 decode as register instructions, 198 more as step forms, and
all 412 that could be executed agree on every register and every flag
Heather defines. This issue makes that a checked, repeatable part of the
suite.

## Scope

- A generator (a `scripts/` tool; the case format is in the survey's
  Appendix A) that reads x86-hol's `tests/x86ExecCases*Script.sml` at a
  pinned commit and writes a test module under
  `lib/_tests/std/arch/x86_64/`: for each observation the model decodes, a
  closed theorem that the decoded length, the registers and the defined
  flags after `execute_register` are the observed ones, proved by `refl`.
  A `--check` mode regenerates and compares, as `scripts/linked --check`
  does.
- The generated module carries a header naming the source commit and
  Sequent's BSD-3-Clause notice, and the licence text enters the tree with
  it (survey §6). The repository has no third-party notices file today;
  this is the change that adds one.
- Fault cases: `Divide` observations against `div_faults` (the probe
  checked the ten `DIV` cases by hand), then `Load`/`Store`/`Fetch` once
  the memory forms are in.
- The 198 memory, stack and control forms: a concrete memory behind
  `ByteReadAccess`/`FetchAccess` built from the case's data and stack
  windows, so `decode_step_form` cases are executed and their windows
  compared.
- A coverage report by mnemonic (decoded and compared, decoded only, not
  modelled), so a new instruction form shows up as cases moving columns.

## What the probe already found

- No disagreement on any compared register or flag.
- 378 of 2,187 observed-defined flag bits are ones the model leaves
  undefined (shifts by a count, `ROL`, `POPCNT`, `TZCNT`/`LZCNT`,
  `MUL`/`IMUL`). Sound, and a measure of what `lift-obj` cannot prove about
  foreign code that reads those flags. Whether to tighten them is a
  separate decision (survey §8).
- `DIV r64` cannot be replayed: `div_quotient` is `Nat::ldiv` on a 128-bit
  dividend, which does not evaluate ([[nat-wide-evaluation]]).

## Done when

The generated module checks in the `--pr` lane when its inputs change, a
deliberately wrong expected value is refused, and the hardware-evidence
paragraph of `docs/how-heather-earns-trust.md` §3 cites the corpus and its
commit in place of an unrepeatable run.

## What it assumes from elsewhere

- **[[x86-64-machine-model]]** owns the model the cases run against; a
  disagreement is filed there.
- **[[nat-wide-evaluation]]** blocks the `DIV` cases.
- **[[float-conformance-vectors]]** is the same idea for the float
  specification; x86-hol's SSE floating-point cases are vectors for it once
  the model has SSE.

## Log

- 2026-12-10: The generator spike (survey §10, `scripts/hol-import/`) replayed this corpus on a model generated from x86-hol itself: 5,139 of 5,143 observations agree. That is a different check from this issue, which replays the corpus on Heather's own `decode_instruction`/`execute_register`; [[hol-generated-isa-models]] owns the generated model. `scripts/hol-import/parse_cases.py` already reads the case format and can serve as this issue's generator front end.
- 2026-12-11: Which cases deserve kernel-checked theorems, and what the recorded observations cannot show (a model that defines what processors vary, and environments other than the recorded chip), is [[execution-environment-differences]].
- 2026-12-22: Done for the model that replaces the hand-written one, Rattle's in `lib/x86`. `scripts/rattle-import/replay.py` runs all 6,280 observations at commit `4f90811e3f49` (the 5,143 `exec` ones and also `fp`, `avx_fp` and `avx`), with memory, faults and the `DIV` cases. The kernel proves that each agrees. Changing one thing in what was seen, in 430 of them, makes each one provably differ. 80 cases are checked with the library in `lib/x86/Tests/Recorded.hthr`, with Sequent's notice. `scripts/rattle-import/hardware.py` does the same with random instructions on this computer's own processor. Results, and what was not tested: `docs/native/rattle-x86-port.md`, "Checking it against real processors". There is no `--check` mode: the 80 cases are a sample, and `replay.py` repeats the whole comparison. The old model in `lib/std/arch/x86_64` was not replayed again, so the undefined flags above are still [[x86-flags-vendor-defined]]'s.
- 2026-12-24: Moved to x86-hol `261d2f368ed2`: 7,524 cases, now with x87 on five processors, MMX, SHA, GFNI, VAES and VPCLMULQDQ. 7,419 are proved to agree, none differs, and 105 of x87 take more steps than a theorem gets. The numbers by processor: `docs/native/rattle-x86-port.md`, "Checking it against real processors".
