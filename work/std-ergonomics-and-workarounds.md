---
title: Burn down stdlib elaborator/tactic workarounds, Rule U implicits, and remaining proof ergonomics gaps
reviewed: 2026-12-30
---
## Done when
A user writing proofs with `lib/std` can write `[x]` in first-argument position, `2 ^ k` beside ring classes, `by rw`/`by omega`/`by linarith` without the tagged `// workaround:` detours, call hot core/data/float theorems without `_`-spam, and import stdlib modules without paying for inline example theorems.

## Evidence
- Baseline established after [std-api-cleanup.md](std-api-cleanup.md) landed on `master` at `eacf50f` (`unfinished/std.txt` down from `654 → 459`).
- **Track 1A (8 / 8 complete)** and **non-`facts.rs` Track 1B (3 / 6 complete)** landed on `std-ergonomics-wave1` (`e79f411`, `491e2bc`, `1f664ed`, `44056ef`, `f45efc5`, `be69d3e`):
  - Closed 9 issues (`[[set-literal-as-first-argument]]`, `[[power-on-nat-leaves-a-universe]]`, `[[by-rw-refuses-an-open-universe]]`, `[[instance-chosen-before-its-type]]`, `[[compare-at-a-known-type]]`, `[[match-computes-the-goal-too-far]]`, `[[refl-before-a-default-proof-is-found]]`, `[[equation-of-a-function-with-proof-arguments]]`, `[[linarith-inverse-proofs]]`), added the `calc.rs::crossed` / `half_crossed` fast path, and retired the closed `[[omega-large-literals]]` workarounds in `lib/std/number/words.hthr`.
  - Retired **18 of 21** tagged `// workaround:` sites in `lib/std/`; only the 3 `omega` (`facts.rs`) sites remain.
- **Track 3 (Rule U `no_new_inferable_explicit_params` complete — 534 → 0 hits)** landed across 4 waves (`98d91fd`, `93c349e`, `a33884d`, `88741a1`):
  - Emptied `const LEGACY: &[(&str, usize)] = &[];` in `crates/k1-cli/tests/front_door.rs` (0 hits across all of `lib/std`, down from 534 hits across 131 files).
  - Wave 4 added `Elab::known_call_named` (`condition.rs`, `loops.rs`) so loop unfold theorems keep `{ l }` implicit without unification beta-reducing the unreduced loop placeholder before `export_loops`.
  - Full library verification green on `lib/std` (36,752 decls, 70 tests), `lib/native` (42,499 decls), `lib/x86` (27,131 decls), `heather fmt --check lib`, and `front_door` (15/15 including `working_examples_check`).
- Left `crates/elab-v2-arena/src/tactics/facts.rs`, `crates/k1-arena/`, and `crates/k1-modules/` completely untouched to avoid conflicts with the parallel perf session.
- Full item-by-item checklist lives in [std-ergonomics-checklist.md](../docs/library/std-ergonomics-checklist.md).

## Remaining
- **Track 1B (`omega` / `facts.rs` — deferred for parallel perf session)**: fix the 3 remaining `// workaround:` sites in `lib/std/` (`[[omega-five-subtractions]]` in `lib/std/text/lines.hthr:381`, `[[omega-takes-the-general-rule-first]]` in `lib/std/data/bitvec/natural.hthr:53`, `[[omega-closes-arbitrary-goal-by-contradiction]]` in `lib/std/cost/native/claim.hthr:398`) once the parallel perf session lands.
- **Track 2**: convert unimported example/smoke theorems in `lib/std/` to `test theorem` and tidy `unfinished/std.txt`.
- **Track 4**: tackle remaining small-kernel cliffs (`[[proofs-in-definitions-as-theorems]]`, `[[small-kernel-repeats-shared-terms]]`, `[[small-kernel-evaluates-calls-before-it-compares-them]]`).

## Migration
- [x] Track 1A: elaborator/notation/unification workarounds (`[[set-literal-as-first-argument]]`, `[[power-on-nat-leaves-a-universe]]`, `[[instance-chosen-before-its-type]]`, `[[compare-at-a-known-type]]`, `[[match-computes-the-goal-too-far]]`, `[[refl-before-a-default-proof-is-found]]`, `[[equation-of-a-function-with-proof-arguments]]`, `calc.rs::crossed`)
- [ ] Track 1B: tactic workarounds (`[[by-rw-refuses-an-open-universe]]`, `[[linarith-inverse-proofs]]`, and `[[omega-large-literals]]` done; 3 `omega`/`facts.rs` issues deferred: `[[omega-five-subtractions]]`, `[[omega-takes-the-general-rule-first]]`, `[[omega-closes-arbitrary-goal-by-contradiction]]`)
- [x] Track 3A: Rule U burn-down in `std/core`, `std/data`, and `std/num` (`534 → 0` complete)
- [x] Track 3B: Rule U burn-down in `std/float`, `std/memory`, `std/sys`, and `std/crypto` (`534 → 0` complete)
- [ ] Track 2: `test theorem` sweep across remaining `lib/std/` example/smoke modules
- [ ] Track 4: remaining small-kernel cliffs in `unfinished/std.txt`

## Resume
Next useful step after `std-ergonomics-wave1` merges (and after any parallel perf work touching `tactics/facts.rs` settles): finish the 3 `omega` issues in `Track 1B`, or start `Track 2` (`test theorem` sweep across `lib/std/graph/examples.hthr`, `lib/std/memory/heap/examples.hthr`, and `smoke.hthr` files, which needs zero compiler changes).

## Handoff
See [std-ergonomics-checklist.md](../docs/library/std-ergonomics-checklist.md) for commit SHAs and remaining items. `crates/elab-v2-arena/src/tactics/facts.rs`, `crates/k1-arena/`, and `crates/k1-modules/` were left untouched on `std-ergonomics-wave1`.
