---
title: Owned native ergonomics and "magick" roadmap (bugs, auto-termination, bounds, surface, behavioral proofs)
status: closed
labels: [ownership,native,ergonomics,meta]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-04
updated: 2026-12-24
---

Umbrella tracker for making `owned fn` → native x86-64 (`heather compile-owned`)
genuinely usable for real systems/compiler programs (lexer, sorting, e-graph,
optimizer passes) while preserving zero-axiom verification.
Design & stress-test record: `docs/native/owned-ergonomics-and-magick-roadmap.md`.

## Sub-issues

### Immediate bugs & diagnostics (from the 2026-12-04 stress test)
- [[owned-nested-loop-mut-buffer]] — mutating `&mut List<T>` in an inner loop leaves it as a read-only view in the outer loop (`sort_u64`). Closed 2026-12-04.
- [[place-structured-diagnostics]] — silent `place_program` refusal on `lex_tokens`; replace/augment the separate `place_why` guesser with structured failure context directly from `place`. Closed 2026-12-04 (`place_diag`).

### Compiler & surface "magick"
- [[loop-auto-decreases-and-monotonicity]] — infer common `decreases` clauses and auto-publish inner-loop monotonicity/bounds (`i_start <= i_end <= n`) so nested scanners don't need fuel counters.
- [[owned-u64-indexing-auto-bounds]] — native `u64` indexing `xs[i]` / `xs[i] := v` and `u64` length, discharging bounds automatically from `i < xs.len()` for unchecked loads/stores.
- [[owned-surface-ergonomics]] — `else if`, compound assign (`+=`, `-=`), byte char literals (`b'a'`), boolean `==`/`<`/`<=` retiring `.eq_bit`/`.unsigned_lt_bit`, `continue`/early `return`.

### Behavioral property proofs
- [[owned-behavioral-proof-ergonomics]] — make proving functional correctness properties (`sort_u64` sorts, `uf_union` maintains equivalence, `lex_tokens` partitions input) trivial with loop invariants + `cs_grind()`, composed with `compile-owned`'s unconditional `EndToEnd` certificate.

### Richer program capabilities (Tier 3)
- [[owned-packed-records-and-enums-in-buffers]] — packed `record`/`enum` elements in buffers + `match`/switch lowering.
- [[owned-div-rem-and-stack-arrays]] — `div`/`rem` in `owned fn` / `bytes_level` + small stack-allocated fixed arrays (`[u64; N]`).
- [[owned-linked-exports]] — one-declaration `crates/linked` export for verified `owned fn`s (done 2026-12-04: `OWNED.tsv`, first client `heather_linked::union_find`).

## Related in-flight / existing issues
- [[compile-owned-end-to-end-certificate]] — unconditional source-to-x86 `EndToEnd` certificate.
- [[bytes-level-plan-nested-join-in-pass]] and [[bytes-level-planner-limits]] — join closing moves and >8-slot `disp32` frames.
- [[owned-if-write-after-word-join]], [[owned-nested-loop-pass-words]], [[owned-mut-word-loop-state]] — reflector `if`-write bug, nested-loop outer words, `&mut u64` (all closed 2026-12-04).
- [[owned-io-fresh-buffers]] and [[arena-handles-push-and-new-vec]] — dynamic `Fresh` allocation and growable `Vec`/arena handles.
- [[ownership-variable-shift-amount]], [[x86-idiv-signed-division]], [[rt-several-written-spans]] — div/mod, variable shifts, disjoint sub-borrows.

## Log
- 2026-12-04: Created from the 3-program stress test (`uf_union` compiled/certified/ran in 437 B; `sort_u64` and `lex_tokens` uncovered the nested-loop `&mut` view bug, inner-loop termination opacity, and silent `place_program` refusal).
- 2026-12-04: Behavioral proof stress test 1 (union-find) recorded in [[owned-behavioral-proof-ergonomics]]: no-axiom proofs in lib/_tests/lang/ownership/owned_union_find_tests.hthr; new sub-issues [[owned-loop-invariant-facts]], [[induct-grind-functional-induction]], [[word-guard-proof-gaps]].
- 2026-12-24: Closed: merged into [[owned-behavioral-proof-ergonomics]]. An umbrella over closed or separately filed issues; its aim is in the target
