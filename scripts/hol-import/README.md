# hol-import: generate Heather ISA models from Sequent's HOL4 theories

A **prototype** (2026-12-10) of the "generate from script" route in
`docs/surveys/sequent-hol-isa-survey.md` §10, tracked by
`issues/hol-generated-isa-models.md`. It reads
[SequentAI/x86-hol](https://github.com/SequentAI/x86-hol) and
[SequentAI/arm64-hol](https://github.com/SequentAI/arm64-hol) at the commits
pinned in `run`, and writes Heather modules outside the repository. Nothing
of Sequent's and nothing generated is checked in here: both stay BSD 3-Clause
(survey §6).

## What it does

```
HOL4 theory ──export.sml──▶ typed S-expressions ──hol2hthr.py──▶ Heather module
                                                   + hints.json     (checked by `heather check`)
tests/x86ExecCases*Script.sml ──parse_cases.py──▶ cases.json ──gen_replay.py──▶ replay files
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
- `hints.json` is the rest of the hand-written boundary: `decreases`
  measures and `fuel` counters for the HOL definitions that recurse on a
  well-founded measure, and `override` bodies for the HOL definitions that
  go through real numbers (`float_compare`, `float_is_nan`,
  `float_is_zero`).
- `heather/replay_harness.hthr` runs the generated model on Sequent's
  hardware observations over a functional machine state (it mirrors
  `tests/x86TestHarnessScript.sml`), and `compare_replay.py` compares what
  Heather computed with what the processor did.

## Running it

```bash
scripts/hol-import/run /path/outside/the/repo toolchain fetch build-x86 export-x86 translate-x86 check-x86
```

```bash
scripts/hol-import/run /path/outside/the/repo replay-x86
```

```bash
scripts/hol-import/run /path/outside/the/repo build-arm64 export-arm64 translate-arm64 check-arm64
```

`toolchain` builds Poly/ML and holbuild from source; `build-*` builds HOL4
core and the ISA theories (about a quarter of an hour in all on four cores,
once). Exporting takes about a minute, translating a few seconds, and
`heather check` of the generated x86 module under twenty seconds.
`replay-x86` evaluates every observation and takes tens of minutes;
`CHUNK` sets the cases per file (the evaluator's step budget is per file)
and `JOBS` the parallelism.

## What it is not yet

See the issue. In short: the output is one unformatted module with
`Sq`-prefixed names, the replay is by untrusted evaluation (two cases were
also kernel-checked by `refl` in about a second each), the floating-point,
AVX and A64 corpora are not replayed, and nothing yet relates the generated
model to `lib/std/arch/x86_64/`.
