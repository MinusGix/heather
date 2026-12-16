---
title: The bytes level's typed copy and two-byte accesses lowered
status: open
labels: [native,x86,memory]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-11-25
updated: 2026-12-16
---

The bytes level now lowers two-byte loads and stores. The remaining node is `Instr::Copy`. A typed copy must preserve reference metadata as well as bytes. See [[contract-put-of-a-piece-injected]] for the injection lemma. A byte loop or `REP MOVSB` may work for disjoint regions. Check the overlap semantics before choosing the instruction sequence.

## Done when

`Instr::emit` lowers both, `Instr::emit_emits` covers them, and a probe copies a record holding a reference.

## Log

- 2026-12-15: A scratch array filled from a u16 input reproduces the missing access independently of System V. List::on_stack(h, 65) followed by t.nth(64) reaches load2 (view 64) and t[0] := 1 reaches store2 (view 64). The IR accepts both widths. emit_load and emit_store only cover 1, 4 and 8 bytes. The mixed-width stack frame regression keeps a u16 argument and uses byte and dword arrays until halfword memory operations are available.
- 2026-12-16: Added checked halfword accesses to `bytes_level_lower`. Loads use `MOVZX r64, word [base]` and stores use `MOV word [base], r16` with the same base restrictions as dword stores. `x86_64_halfword_tests` checks exact encodings, truncated accesses, zero extension and neighboring bytes. `bytes_level_lower_tests` covers both 32- and 64-bit views. `owned_halfword_tests.half_table` exercises the 65-element stack array above.
