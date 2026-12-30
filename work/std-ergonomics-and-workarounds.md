---
title: Burn down stdlib elaborator/tactic workarounds, Rule U implicits, and remaining proof ergonomics gaps
reviewed: 2026-12-29
---
## Done when
A user writing proofs with `lib/std` can write `[x]` in first-argument position, `2 ^ k` beside ring classes, `by rw`/`by omega`/`by linarith` without the tagged `// workaround:` detours, call hot core/data/float theorems without `_`-spam, and import stdlib modules without paying for inline example theorems.

## Evidence
- Baseline established after [std-api-cleanup.md](std-api-cleanup.md) landed on `master` at `eacf50f` (all 6 CI partitions green; `unfinished/std.txt` down from `654 → 459`).
- Audited `lib/std/` and `crates/k1-cli/tests/front_door.rs`:
  - **21 tagged `// workaround:` sites** across 13 distinct issues (12 open + 1 closed `[[omega-large-literals]]` to verify/retire), plus a flipped-meta `Eq::trans` fast-path gap in `crates/elab-v2-arena/src/tactics/calc.rs::crossed`.
  - **Rule U (`no_new_inferable_explicit_params`) legacy ratchet**: ~350 entries across 132 files, heavily concentrated in `float/*` (123), `num/nat.hthr` (37), `memory/heap/*` (37), `sys/machine/*` (37), `data/bitvec/*` (34), `core/loop.hthr` (16), `data/vec/ring_buffer.hthr` (17), and `data/list/list.hthr` (13).
  - **`test theorem` candidates**: remaining pure inline example suites (`graph/examples`, `memory/heap/examples`, `memory/examples`, `smoke` files, `linear/solve` answers) still sit in module interfaces and `unfinished/std.txt`.
- Full item-by-item checklist lives in [std-ergonomics-checklist.md](../docs/library/std-ergonomics-checklist.md).

## Remaining
- **Track 1 (Priority)**: fix root causes in `crates/elab-v2-arena` for the 12 open `// workaround:` issues (`[[set-literal-as-first-argument]]`, `[[power-on-nat-leaves-a-universe]]`, `[[by-rw-refuses-an-open-universe]]`, `[[instance-chosen-before-its-type]]`, `[[compare-at-a-known-type]]`, `[[match-computes-the-goal-too-far]]`, `[[refl-before-a-default-proof-is-found]]`, `[[equation-of-a-function-with-proof-arguments]]`, `[[omega-five-subtractions]]`, `[[omega-takes-the-general-rule-first]]`, `[[omega-closes-arbitrary-goal-by-contradiction]]`, `[[linarith-inverse-proofs]]`) plus `calc.rs::crossed`, and delete the corresponding stdlib workarounds.
- **Track 3 (Priority)**: burn down the Rule U `LEGACY` caps in `crates/k1-cli/tests/front_door.rs`, starting with the highest-impact user-facing modules (`core/loop.hthr`, `data/bitvec/*`, `data/list/list.hthr`, `num/nat.hthr`, `float/*`).
- **Track 2**: convert unimported example/smoke theorems in `lib/std/` to `test theorem` and tidy `unfinished/std.txt`.
- **Track 4**: tackle remaining small-kernel cliffs (`[[proofs-in-definitions-as-theorems]]`, `[[small-kernel-repeats-shared-terms]]`, `[[small-kernel-evaluates-calls-before-it-compares-them]]`).

## Migration
- [ ] Track 1A: elaborator/notation/unification workarounds (`[[set-literal-as-first-argument]]`, `[[power-on-nat-leaves-a-universe]]`, `[[instance-chosen-before-its-type]]`, `[[compare-at-a-known-type]]`, `[[match-computes-the-goal-too-far]]`, `[[refl-before-a-default-proof-is-found]]`, `[[equation-of-a-function-with-proof-arguments]]`, `calc.rs::crossed`)
- [ ] Track 1B: tactic workarounds (`[[by-rw-refuses-an-open-universe]]`, `[[omega-five-subtractions]]`, `[[omega-takes-the-general-rule-first]]`, `[[omega-closes-arbitrary-goal-by-contradiction]]`, `[[linarith-inverse-proofs]]`, verify/retire `[[omega-large-literals]]`)
- [ ] Track 3A: Rule U top-offenders in `std/core`, `std/data`, and `std/num/nat`
- [ ] Track 3B: Rule U top-offenders in `std/float`, `std/memory`, `std/sys`, and `std/crypto`
- [ ] Track 2: `test theorem` sweep across remaining `lib/std/` example/smoke modules
- [ ] Track 4: remaining small-kernel cliffs in `unfinished/std.txt`

## Resume
Start on Track 1A with `[[set-literal-as-first-argument]]` (7 `lib/std/` sites, direct reproducer crashing `crates/elab-v2-arena/src/solve.rs`) and `[[power-on-nat-leaves-a-universe]]` / `[[by-rw-refuses-an-open-universe]]`, or start Track 3A on `lib/std/core/loop.hthr` + `lib/std/data/bitvec/*` + `lib/std/data/vec/ring_buffer.hthr`.

## Handoff
See [std-ergonomics-checklist.md](../docs/library/std-ergonomics-checklist.md) for exact file paths, line numbers, and Rule U counts. Keep performance work on `omega` caching, `k1-arena` cross-arena import transfer, and `k1-modules` receipts cleanly separated from Track 1/3 edits if running a parallel agent.
