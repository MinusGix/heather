---
title: VC-gen / symbolic-execution tactic for c0_high_hoare proofs
status: closed
labels: [tactics,native,ergonomics]
area: heather-in-heather
milestone: [hih-program-logic]
created: 2026-12-10
updated: 2026-12-24
---

Follow-up to [[core-kernel-bootstrap]] and [[wp-obligation-tactic]].

## Problem

Proving machine-code soundness for `k0_5_{arena,core,conv,check,check_env}` in `lib/c0/c0_high_hoare.hthr` required extensive manual threading of `hw_set_seq` / `hw_load_seq` / `hw_store_seq` / `hw_if_*` / `hw_call_*` combinators, explicit `HEnv` lookup equalities, and `SpanDisjoint` frame side conditions (plus avoiding higher-order `?cs` eta-expansion in the kernel).

## Goal

Now that `by hgrind()` and `by cutsat()` are on `master`, build a lightweight VC-gen / symbolic-execution tactic for `HCmd` (`c0_high_hoare.hthr`) that:
- Steps through `HSeq` / `HSet` / `HLoad` / `HStore` / `HIfNz` / `HCall*` automatically without generating eta-expanded `?cs` metavariables.
- Auto-discharges `HEnv` variable lookups and `SpanDisjoint` / `InUser` arithmetic side conditions via `cutsat` / `hgrind`.
- Shrinks future `c0_high` proofs (e.g., [[k0-5-whnf-conv-cache-and-fuel]] and `_start` verification) by 5–10x.

## Log

- 2026-12-24: Closed: merged into [[core-kernel-bootstrap]]. The language C0 and its logic are gone; whether they come back is decided there
