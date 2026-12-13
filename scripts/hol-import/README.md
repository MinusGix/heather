# hol-import: generate Heather ISA models from Sequent's HOL4 theories

A **prototype** (2026-12-10) of the "generate from script" route in
`docs/surveys/sequent-hol-isa-survey.md` §10, tracked by
`issues/hol-generated-isa-models.md`. It reads
[SequentAI/x86-hol](https://github.com/SequentAI/x86-hol) and
[SequentAI/arm64-hol](https://github.com/SequentAI/arm64-hol) at the commits
pinned in `run`, and writes `vendor/sequent-isa/`: the typed dumps and the
Heather modules generated from them, which are checked in and stay BSD
3-Clause (`vendor/sequent-isa/README.md`). The scripts here are Heather's
own.

## What it does

```
HOL4 theory ──export.sml──▶ typed S-expressions ──hol2hthr.py──▶ Heather module
                                                   + hints.json     (checked by `heather check`)
tests/x86*Cases*Script.sml ──parse_cases.py──▶ cases.json ──gen_replay.py──▶ replay files
                                                   (evaluated on the generated model, compare_replay.py)
```

- `export.sml` runs inside HOL4 (`holbuild run --from <Theory>`) and dumps
  each theory's datatypes, definitions and `*_def` theorems with every
  constant and variable fully typed, so the translator never infers a type.
- `hol2hthr.py` turns the dump into one Heather module: datatypes become
  `inductive`/`record` declarations, definitions become `fn`s, word types
  become `BitVec(n)`. A construct it does not know raises, the definition
  and its dependents are left out, and `--report` says why, so the report
  measures how much of a theory the mapping covers.
- `heather/hol_prelude.hthr` holds the hand-written meanings of HOL library
  constants that are not one Heather call (`><`, `@@`, `add_with_carry`,
  `ALOOKUP`, `LOG2`, …). The one-call meanings are the `LIB` table in
  `hol2hthr.py`. **Both are trusted**: a wrong entry is a wrong model.
  One entry is not a plain renaming: `n DIV d` and `n MOD d` at a divisor
  that is syntactically a power of two (`2`, `2 ** k`, or a variable a
  `let` binds to one) become the shifts `h_div_pow2` and `h_mod_pow2`,
  which the prelude proves equal to `Nat::div` and `Nat::mod`
  (`h_div_pow2_eq`, `h_mod_pow2_eq`). Heather's evaluators run a shift on a
  numeral of any width and `Nat::div` only on small ones, and the float
  models divide numbers hundreds of bits wide by powers of two.
- `hints.json` is the rest of the hand-written boundary: `decreases`
  measures and `fuel` counters for the HOL definitions that recurse on a
  well-founded measure, and `override` bodies for the HOL definitions that
  go through real numbers (`float_compare`, `float_is_nan`,
  `float_is_zero`).
- `heather/replay_harness.hthr` runs the generated model on Sequent's
  hardware observations over a functional machine state (it mirrors
  `tests/x86TestHarnessScript.sml`), and `compare_replay.py` compares what
  Heather computed with what the processor did. There are four kinds of
  observation, each with the agreement x86-hol defines for it: `exec`
  (scalar and SSE integer; the de facto CPU profile), `fp` (SSE floating
  point: a starting MXCSR, the MXCSR afterwards, reciprocal tables), `avx_fp`
  (AVX, FMA and F16C floating point: one step) and `avx` (AVX integer and
  gathers: the upper YMM halves and the FS and GS bases).
- `heather/x86_sim.hthr`, `x86_sim_flags.hthr` and `x86_sim_rr.hthr` prove
  Heather's own x86-64 steps against the generated one: a state agreement
  `SqAgree`, a generated step composed from a fetch Heather can make and a
  decode both models agree on (`sq_step_decoded`), any instruction that
  writes at most one register (`register_step_simulated`), and every
  register-register form Heather encodes (`rr_simulated`)
  (`issues/x86-execute-rule-against-generated-step.md`).
  `x86_sim_runs.hthr` is where they lead: every run of Heather's machine
  (`MachineRuns`, `MachineSteps`) is a run of the generated one from any
  agreeing state (`machine_runs_simulated`), given that each step form but
  SYSCALL is simulated (`FormSimulated`). `x86_sim_decode.hthr` is the
  decode census: a table (`StepForm::sq`) of what the generated decoder
  reads each form as, proved for every form at every register, immediate
  and following bytes (`StepForm::sq_decodes`), and the bridge that leaves
  a form's `FormSimulated` as a statement about the generated execution of
  its table entry alone (`StepForm::simulated_of_execute`).
  `x86_sim_effects.hthr` discharges `FormSimulated` family by family: any
  ordinary instruction that writes registers and sets the flags through
  `ordinary_effect_simulated` (`ordinary_register_simulated` for at most
  one write), so far every register-immediate and register-register ALU
  form at 64 and 32 bits, MOV between registers or of an immediate, SETcc,
  CMOV, NOT, 32-bit NEG, the shifts and rotates, the extensions, LEA,
  IMUL, MUL, DIV and the bit counts (their values are in
  `x86_sim_arith.hthr`), the 8-bit CMP and TEST, NOP, ENDBR64 and BSWAP32:
  every ordinary instruction (`ordinary_simulated`).
  `x86_sim_loads.hthr` adds the forms that read memory: the byte, word
  and doubleword loads, the indexed loads, LEA of a RIP-relative address
  and the byte memory operands (`EmitMemory`). Its `emitted_simulated`
  covers every emitted form but the short and near control transfers,
  which it takes as hypotheses. They live here because nothing in `lib/`
  imports the generated models; `run check x86` checks them.

## Running it

`run` has three tiers, split by what each needs, so that day-to-day work
never builds HOL4.

| Tier | Command | Needs | When |
|---|---|---|---|
| Dump | `run dump <workdir> [x86] [arm64]` | HOL4, built under `<workdir>` outside the repository | Only to move to a newer upstream commit |
| Translate | `run translate [--check] [x86] [arm64]` | Python | After changing the translator, the prelude or `hints.json` |
| Check | `run check [x86] [arm64]` | Heather | Any time |
| Check | `run replay <workdir>` | Heather and git | Any time |

```bash
scripts/hol-import/run translate --check
```

```bash
scripts/hol-import/run check
```

```bash
scripts/hol-import/run replay /path/outside/the/repo
```

- `dump` builds Poly/ML, holbuild, HOL4 core and the ISA theories on first
  use (about a quarter of an hour on four cores), exports them (about a
  minute) and compresses the result into `vendor/sequent-isa/dump/`. The
  export is reproducible: the same commits give the same bytes. Each dump
  starts with `(source "repository@commit")` lines, and the generated
  modules repeat them, so a module says where it came from without anyone
  keeping a pin in step.
- `translate` takes a few seconds. `--check` writes nothing and fails if a
  checked-in module is not what its dump translates to.
- `check` is `heather check` of the checked-in modules (under twenty
  seconds for x86-64 with a cold cache).
- `replay` fetches x86-hol at the commit the dump names, for its hardware
  observations, and evaluates every one on the checked-in model. It takes
  tens of minutes; `CORPUS` picks the kinds (`exec,fp,avx_fp,avx`),
  `RANGE="first end"` replays the cases from `first` up to but not including
  `end`, `CHUNK` sets the cases per file (the evaluator's step budget is per
  file; a floating-point case wants a file to itself), `JOBS` the
  parallelism and `LIMITS` the rails of each evaluation.
  A file that has an output is not run again.

## What it is not yet

See the issue. In short: the output is one unformatted module with
`Sq`-prefixed names, the replay is by untrusted evaluation (two cases were
also kernel-checked by `refl` in about a second each), and nothing yet
relates the generated model to `lib/std/arch/x86_64/`.

The replay does not reach everything. Of the floating-point observations,
those whose instruction rounds a binary64 result, and some that round
several binary32 lanes at once, run out of memory or evaluator budget
before they give an answer (`issues/nat-wide-evaluation.md`); the four
`idiv` observations of the scalar corpus do too. x86-hol's decode and
encoding corpora and all of arm64-hol's observations have no harness yet.
