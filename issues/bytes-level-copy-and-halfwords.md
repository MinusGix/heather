---
title: The bytes level's typed copy and two-byte accesses lowered
status: open
labels: [native,x86,memory]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-11-25
updated: 2026-12-16
---

The bytes level now lowers two-byte loads and stores. The remaining node is `Instr::Copy`. A typed copy must preserve reference metadata as well as bytes. See [[contract-put-of-a-piece-injected]] for the injection lemma. `Heap::copy` takes the whole source piece before writing, so overlapping regions require memmove semantics. A forward-only loop or `REP MOVSB` needs proof that earlier writes cannot clobber later reads.

A piece may also contain undefined bytes. `Injected.bytes` promises a successful read only for defined, non-reference bytes. The lowering proof needs evidence that every byte it loads is physically readable, even if its value need not agree with the logical heap.

## Done when

`Instr::emit` lowers both, `Instr::emit_emits` covers them, and a probe copies a record holding a reference.

## Log

- 2026-12-15: A scratch array filled from a u16 input reproduces the missing access independently of System V. List::on_stack(h, 65) followed by t.nth(64) reaches load2 (view 64) and t[0] := 1 reaches store2 (view 64). The IR accepts both widths. emit_load and emit_store only cover 1, 4 and 8 bytes. The mixed-width stack frame regression keeps a u16 argument and uses byte and dword arrays until halfword memory operations are available.
- 2026-12-16: Added checked halfword accesses to `bytes_level_lower`. Loads use `MOVZX r64, word [base]` and stores use `MOV word [base], r16` with the same base restrictions as dword stores. `x86_64_halfword_tests` checks exact encodings, truncated accesses, zero extension and neighboring bytes. `bytes_level_lower_tests` covers both 32- and 64-bit views. `owned_halfword_tests.half_table` exercises the 65-element stack array above.
- 2026-12-16: The generic `pin_replace` and `pin_scratch_fill` proofs connect `half_replace` and `half_table` to their public System V entries. The latter ranges over every incoming 65-element array. Both use `SpecTotal`. The proof tests also check byte elements and reject a wrong fallback, a wrong write and a wrong scratch extent.
- 2026-12-16: Added `SpanCopy::injected` in `lib/std/arch/x86_64/x86_64_copy_contract.hthr` for any successful `Heap::copy`, including overlap, conditional on matching the old source at the destination and framing other spans. See [[contract-put-of-a-piece-injected]]. `x86_64_copy_word.hthr` proves the concrete eight-byte load then store when the source snapshot is readable. The tests cover a one-byte shift, a pointer transfer, damaged forward overlap, and a missing machine read. The emitter still refuses `Instr::Copy`.
- 2026-12-16: The checked one- and two-word transfers allow overlap. checked_copy_leaf_emits derives the 16-byte transfer from the scoped compute and copy run, checking the actual source window. The regression moves two pointer words from offset 0 to 8. Stale scope, missing source, unreadable input and read-only destinations have separate refusals. General Instr::emit still rejects Copy.
