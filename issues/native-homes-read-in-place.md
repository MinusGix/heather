---
title: Read a word from its home register without the trip through RBX
status: closed
labels: [native,x86,perf]
area: heather-in-heather
created: 2026-10-28
updated: 2026-12-24
---

`Prog::word_to` (`lib/native/native_compile.hthr`) copies a home register
into its target through RBX: two moves, kept so RBX is written on every path
and the leaf lemmas stay as they were. A direct move saves one; an S4 leaf
whose inputs are already in home registers could read them where they are
and save both, if S4's placement accepts a register it must not write.

## Scope

- `word_to` as one move for a register home, with `Held` and the leaf
  lemmas updated for RBX not being written.
- S4 leaf inputs placed in their home registers when the leaf does not
  write them.
- Sizes for cat, tr, yes and echo after.

## Log

- 2026-11-05: gardener: cites a file it shares with [[native-compile-stat]] (`lib/native/native_compile.hthr`); [[native-compiled-code-shape]] (`lib/native/native_compile.hthr`).
- 2026-12-24: Closed: merged into [[function-ir-values-in-kept-registers]]. Reading an operand where it lies is how the new way down works; the rest is the plan
