---
title: Capture missing bindings when replaying ordered_field and linarith
status: closed
labels: [perf,caching,elaboration]
area: infrastructure
created: 2026-12-17
updated: 2026-12-24
---

The native CutSat import still falls back to incremental replay in the
`ordered_field` / `linarith` component on an unchanged warm load. It runs
16 or 17 items in `ordered_field` and retries 46 demands. The items took
about 50 ms in a local trace. The larger cost of a failed replay includes
discarding the partial world and rebuilding its binding index.

To isolate the failure, load `lib/native/solver/cutsat_native.hthr` with the
owned, certificate and System V imports through `check_cyclic_modules` in
`crates/cli/src/native.rs`. Use one kernel worker, a warm declaration store
and no cached native answer. Compare consecutive records of the component
containing `linarith`. For a contiguous capture, the first record's
`base_psi_len + extension.len()` equals the next record's `base_psi_len`.

In a 224-record capture, the record for `class OrderedField` ended at 2795
and the next began at 2947. Replay rejected the missing anonymous dependency
at 2795 when checking `lin_one_pos`. Forcing fresh elaboration of just this
component with no previous declaration provider also left a gap of 152
bindings after the same class, at 3258 through 3409. Absolute positions
depend on demand order.

Trace where these bindings are appended and ensure the full replay captures
them in order. Check that the replayed component exposes the same bindings
as the fresh run and that an unchanged second load needs no item retries.
Keep the dependency identity and opened-proof checks intact.

## Log

- 2026-12-24: Closed: this can't come up any more. It needed two modules that import each other, which is refused now. crates/k1-modules/README.md: an import cycle is an error; crates/k1-modules/src/receipt.rs uses a stored module whole or checks it whole
- 2026-12-24: Closed: this can't come up any more. It needed two modules that import each other, which is refused now. crates/k1-modules/src/files.rs reports the import cycle (tried); crates/k1-modules/src/receipt.rs uses a stored module whole or checks it whole
