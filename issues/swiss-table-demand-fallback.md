---
title: Isolate the upstream demand restart on unchanged SwissTable checks
status: closed
labels: [perf,caching,elaboration]
area: infrastructure
created: 2026-12-16
updated: 2026-12-16
---

Run `scripts/bench-modules --real swiss --check --timings-dir target/replay`
and compare `swiss-edit2.tsv` with `swiss-exact.tsv`. At a96cd671f the
same-source repeat and the repaired file both gave 926 non-prelude item
rows, two kernel checks, 143 modules replayed, 13,796 decoded records
and 41,185,187 bytes of logical declaration publication. The proof itself
replayed on both. Returning to the first edit also elaborated that proof
again. Even the failed edit published some upstream records.

Every warm trace has a second prelude immediately after the item row for
`owned::plain_parts`. This is consistent with the fresh elaborator created
on upstream demand failure in `crates/cli/src/main.rs` (also check the
daemon path). The last row alone does not identify the failing operation.
Capture the suppressed upstream diagnostic at that branch, reduce the
ordering dependency, and check that the warm verdict still agrees with
a cold run for invalid upstream and target edits.

Aim for the same repeat, repair and undo checks as the other real modules,
then remove the Swiss-specific bounds from `scripts/bench-modules`.
Measure [[demand-replay-retries]] separately on edits once the restart is
gone.

## Log

- 2026-12-16: A temporary diagnostic on the CLI's upstream failure branch reported
  an unknown type `Pair` in `owned::plain_parts`. The first use could reach
  `Pair` through `common`'s re-export in the live scope, but the demand
  index only scanned written imports for bare names. Until another item
  committed the record, no lookup requested it. The CLI and daemon both
  call `run_cyclic_demand_replay` with that index.

  Bare lookup now includes the injected `common` edge alongside unlisted
  imports. Qualified-only paths stay qualified. The four-file regression
  in `unified_demand_cache` previously restarted on every warm check,
  replaying four modules. It now reaches a one-module exact hit with zero
  kernel checks. Both a bad target proof and an upstream change that
  invalidates it give the same conversion failure in warm and cold runs.
  The `order_independence` tests cover local and listed precedence,
  ambiguous imports and qualified-only paths.
- 2026-12-16: After the Pair fix the full trace reached a second missing dependency,
  `swiss_swar::set_ctrl_byte_other_mask0`. Reducing the file to the two
  mask definitions and this theorem exposed the diagnostic that
  `lrat::reaches_refutes` was out of scope during `bv_decide`. The host
  looked for the SAT checker in the live globals without requesting it.

  SAT now demands the checker through the tactic import closure, then
  requests the 23 proof helpers together if the solver returns a
  refutation. The reduced proof now passes on the demand path. The
  tactic-host regression also covers an inaccessible checker, a model
  through a transitive tactic-only import that skips the helpers, and
  a kernel-checked refutation.
- 2026-12-16: A separate comparison using Nat::Lt also restarted during reduction. Its transparent instance head and standalone reproducer are tracked in [[demand-instance-transparent-head]].
- 2026-12-16: Once SAT could run, the check reached `swiss_scan_group_run_spec`.
  Its induction principle was unavailable because equation generation
  could not find `bool::Bool::picked_true` despite `import bool;`.
  Generation runs after commit with demand deliberately paused to avoid
  restarting a committed item. Measured functions now request the Boolean
  helpers before lowering, while the enclosing item can suspend. The
  regression in `feature_implicit_deps` uses `drain::induct` with the real
  logic, bool and nat sources starting from an empty demand context.
- 2026-12-16: Requesting Boolean helpers for every measured function made unused
  branch equations available throughout imported tactic code. On induction
  priming, item queries rose from 12,971,265 to 89,744,129. The demand
  index now records explicit uses of `induct f(…)` and `f::induct` in each
  module. Only named measured functions prefetch the helpers. The set is
  part of the static fingerprint, so adding a use cannot replay a record
  that lacks the principle. The induction query count returned to baseline.
- 2026-12-16: The demand pass then completed but an exact snapshot still missed with
  `OpenedProofChanged` at `swiss_scan_group_spec`. Two anonymous bindings
  had the same hash. The index always chose the first, relocating a proof
  reference from position 5669 to 5665 even in the original world. For
  an anonymous slot, replay now prefers its old position when it is still
  anonymous and matches the required full or opaque hash. A moved binding
  can still use the hash index. This recovered all 3,913 records of the
  failing snapshot with the opened-proof comparison unchanged.
- 2026-12-16: A fresh cache at width one now completes all eight stages. Exact,
  repair and undo replayed one module with zero fresh items, retries,
  kernel checks or declaration writes. Their observed times were 0.88,
  0.95 and 0.95 seconds. The previous repeat had 926 fresh item rows
  and 41,185,187 bytes of declaration writes. The invalid proof reported
  the expected unbound name, checked six declarations and wrote nothing.

  The restart is fixed. Building the initial demand snapshot took 327
  seconds. Edits took 107 and 106 seconds with 35 and 37 fresh item rows,
  6 and 7 kernel checks and about 158 MB and 88 MB of logical publication.
  Those edit costs exceed the former fallback's roughly 40 seconds and
  41 MB. Track remaining generator retries in [[demand-replay-retries]].
  The benchmark now guards all repeats identically and separately bounds
  SwissTable edit and failure work.
