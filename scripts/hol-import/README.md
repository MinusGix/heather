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
HOL4 theory ──export.sml──▶ typed S-expressions ──hol2hthr.py──▶ Heather module ──derive_exec.py──▶ executor equations
                                                   + hints.json     (checked by `heather check`)          (each proved by `refl`)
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
  well-founded measure, `override` bodies for the HOL definitions that
  go through real numbers (`float_compare`, `float_is_nan`,
  `float_is_zero`), and `left_out`, the definitions and datatypes that are
  knowingly not translated, each with its reason. `translate` fails when
  something is left out that is not listed there, or listed there and
  translated: a library constant the table does not know yet takes every
  definition that uses it out of the module, and that must not pass
  quietly (after one upstream bump it was the executor and `step`).
- `derive_exec.py` reads a generated module and writes `<module>_exec.hthr`:
  for each constructor of the instruction type, the theorem that the
  executor on it equals its arm of the executor's `match`, with the storage
  record, the state and every operand a variable. It cuts the arms out of
  the generated text and states each as an equation proved by `refl`, so it
  is not trusted: an arm cut wrongly does not check. It fails on an arm it
  cannot cut and when the equations do not cover the constructors exactly.
  These are what a proof about one instruction rewrites with
  (`isa/README.md`); unfolding the executor itself would bring all of its
  arms into the goal.
- `drift.py` (`run drift`) compares two dumps: per theory, the datatypes,
  constructors and record fields added, removed or retyped, and the
  definitions added, removed or changed. It is how a bump is read; the
  modules have one line per definition and their diff says little.
- `heather/replay_harness.hthr` runs the generated model on Sequent's
  hardware observations over a functional machine state (it mirrors
  `tests/x86TestHarnessScript.sml`), and `compare_replay.py` compares what
  Heather computed with what the processor did. There are seven kinds of
  observation, each with the agreement x86-hol defines for it: `exec`
  (scalar and SSE integer; the de facto CPU profile), `fp` (SSE floating
  point: a starting MXCSR, the MXCSR afterwards, reciprocal tables), `avx_fp`
  (AVX, FMA and F16C floating point: one step), `avx` (AVX integer and
  gathers: the upper YMM halves and the FS and GS bases), and `x87`, `mmx`
  and `x87_slice5` (the x87 registers, control, status and tag words before
  and after; `x87` compares the state after a fault too). Some
  `x87_slice5` cases run under a record of what one processor returned
  (transcendental results, partial remainders, save-image fields);
  `parse_cases.py` does not carry that record over and those cases are
  counted as left out.
- The replay side reads upstream by pattern, not by a typed export:
  `parse_cases.py` is regular expressions over the SML of the case
  theories, and the harness is written by hand after upstream's. Both have
  to be brought along when upstream changes the machine state, the shape
  of a case or an agreement predicate, and nothing but a failing or
  disagreeing replay says so.

## Running it

`run` is split by what each step needs, so that day-to-day work never
builds HOL4.

| Tier | Command | Needs | When |
|---|---|---|---|
| Dump | `run dump <workdir> [x86] [arm64]` | HOL4, built under `<workdir>` outside the repository | Only to move to a newer upstream commit |
| Dump | `run drift [<ref>] [x86] [arm64]` | Python and git | After `dump`, before committing: what changed against the dumps at `<ref>` (default `HEAD`) |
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
- `translate` takes a few seconds and also writes the derived equations
  (`derive_exec.py`). `--check` writes nothing and fails if a checked-in
  module is not what its dump translates to, or a checked-in `_exec` module
  not what its module gives.
- `check` is `heather check` of the checked-in modules (well under a
  minute for x86-64 with a cold cache, most of it elaborating the decoder
  and the executor's one large `match`), then of the derived equations,
  then of every module under `isa/` for that target. Each of those files
  imports the model and elaborates it again
  (`issues/import-over-warm-declaration-store-elaborates-slowly.md`), so
  the tier's time is the model's elaboration once per file; what the files
  themselves prove is seconds in all.
- `replay` fetches x86-hol at the commit the dump names, for its hardware
  observations, and evaluates every one on the checked-in model. The
  integer corpora take tens of minutes; the floating-point and x87 ones,
  many of whose cases end at a rail, take longer than that again. `CORPUS`
  picks the kinds
  (`exec,fp,avx_fp,avx,x87,mmx,x87_slice5`),
  `RANGE="first end"` replays the cases from `first` up to but not including
  `end`, `CHUNK` sets the cases per file (the evaluator's step budget is per
  file; a floating-point case wants a file to itself), `JOBS` the
  parallelism and `LIMITS` the rails of each evaluation.
  A file that has an output is not run again. One case that exhausts the
  evaluator takes the answers of the cases in its file with it, so after
  the first pass every case of a file that gave no result is given a file
  of its own and evaluated again (`gen_replay.py --split`), and
  `compare_replay.py` counts cases, not files. A floating-point case can
  fill the memory rail, so when `JOBS` rails are more than the memory that
  is free, the first pass gives each evaluation an equal share and the
  files that stop at that share run again one at a time under the rail
  asked for. (Before, the kernel's out-of-memory killer took them, and a
  killed case counts as one without an answer.)
  A replay of everything (no `CORPUS`, no `RANGE`) writes its counts to
  `vendor/sequent-isa/replay.tsv`: per kind the cases that agree, differ,
  give no result or are left out, and the instructions without a result
  with the cause. Commit it with the bump; its diff is which instructions
  gained or lost their evidence.

## What it is not yet

See the issue. In short: the output is one unformatted module with
`Sq`-prefixed names, the replay is by untrusted evaluation (two cases were
also kernel-checked by `refl` in about a second each), and nothing yet
relates the generated model to `lib/std/arch/x86_64/`. `isa/` holds the
first theorems stated over the generated x86-64 model directly (one
instruction family, from emitted bytes to a run of a block).

The replay does not reach everything (`vendor/sequent-isa/replay.tsv`
has the list). Of the floating-point and x87 observations, those whose
instruction rounds a binary64 or an extended-precision result, and some
that round several binary32 lanes at once, run out of memory or evaluator
budget before they give an answer (`issues/nat-wide-evaluation.md`), which
is most x87 arithmetic and most binary64 FMA; the four `idiv`
observations of the scalar corpus do too. The x87 cases recorded under a
processor profile are left out. x86-hol's decode and encoding corpora and
all of arm64-hol's observations have no harness yet.
