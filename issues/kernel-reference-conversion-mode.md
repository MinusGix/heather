---
title: Reference-only conversion gate, registration checks for accelerations, and stated cache-key invariants
status: closed
labels: [kernel,conversion,design,testing]
area: kernel
created: 2026-12-17
updated: 2026-12-24
---

`docs/surveys/rocq4all-survey.md` §3.2 and §3.4. Rocq4All keeps a reference
reducer and conversion that optimisations never change, proves each fast
path a *derived* conversion against it, and publishes two executables with
honest labels: the proved extraction ("safe") and the one with unproved
caches ("fast"). Three things Heather can take, none of them a proof:

1. **Say why each cache key is enough.** With typed conversion and
   irrelevance, an untyped pair of terms is not a sound key:
   [[conv-verdict-memo-crosses-scopes]] was that bug. Rocq4All's
   "almost-untyped" conversion is the same optimisation with its
   precondition as a theorem (both sides have the same type). For pointer
   equality, the closed-pair memo, the shared cross-gate memo and syntactic
   equality on boxes, write the sentence "this key is enough because …"
   beside the code, and name the test that would fail if it were not
   (`tests/conv_memo_scopes.rs` is one). Positive-only caching is already
   the rule in `conv.rs`; Rocq4All adopted the same restriction after a
   review (`docs/argument-comparison-sharing.md` there). Record it as a
   rule of `crates/kernel/DESIGN.md`.
2. **A registration check for accelerated operations.** Rocq4All registers
   a native `Nat` operation only after the reference checker has validated
   the imported implementation against its defining equations
   (`NATLIT_LOG.md`, `docs/nat-whnf-rule.md` there). Heather's native `Nat`
   and `BitVec` paths are checked differentially in tests. The equivalent
   start-up check: evaluate each accelerated operation and its structural
   definition by the reference path on a small fixed table and refuse to
   run on a mismatch.
3. **A reference-only gate mode.** A setting under which the gate decides
   every conversion by `oracle::conv_term` alone, so that "the library
   checks under the reference conversion" is a sentence a release can say,
   and a disagreement with the default is found on real proofs. It will be
   slow; it is a sweep, not a lane. `-Z` is where semantics-selecting
   switches live.

Design first: another thread is changing `crates/kernel`.

Related, from the same survey: [[kernel-conversion-completeness]], [[kernel-statement-review-ledger]].

## Log

- 2026-12-24: Closed: merged into [[kernel-soundness-review]]. The reference check exists as heather replay with the small kernel, and fast operations are checked by their equations
