---
title: owned fn: packed struct/enum elements in buffers and match/switch lowering
status: open
labels: [ownership,native,bytes-level,ergonomics]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-04
updated: 2026-12-05
---

Today an `owned fn` that stores structured records or tagged values in a buffer
(such as a lexer's tokens `(kind, start, end)` or an e-graph's e-nodes) must
manually split them into parallel `List<u64>` arrays (`kinds`, `starts`,
`ends`) and encode enum variants as magic integers (`1`, `2`, `3`).

## What is wanted

1. **Packed flat `record` / `enum` elements in `List<T>` / `Vec<T>`:** lower
   sequences of fixed-layout records and flat enums (e.g. `record Tok { kind: TokKind, start: u64, end: u64 }`)
   through stride-indexed loads/stores in `bytes_level` (or automatic SoA
   layout), carrying full zero-axiom placement soundness.
2. **`match` / switch lowering on enums and word tags:** compile multi-arm
   `match` over flat enums and integer tags inside `owned fn` cleanly (with
   jump/dispatch tables where appropriate) so lexers, interpreters, and AST
   walkers don't become deep `if/else` chains.

## Related
- [[owned-ergonomics-and-magick]]
- [[holds-bytes-enum-payload]]
- [[bytes-level-copy-and-halfwords]]

## Log

- 2026-12-05: Scoped (not started) in the div/rem round: owned's TypeDesc has only DList/DRecord/DOpaque (no enum shape), and match reflection takes only Bool/Decidable arms, so both halves need a new TypeDesc case plus checker, placement and stage-lemma arms in owned.hthr/placement_seam.hthr; the smallest slice is multi-arm match on a word tag lowered as an if-chain of equal64 tests (no new type), then flat records as strided List<u64> windows.
