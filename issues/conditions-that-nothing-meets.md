---
title: Find conditions that nothing meets
status: open
labels: [tooling, soundness, testing]
area: infrastructure
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Minus, 2026-12-24: "We should strongly avoid conditions that are disconnected from what can actually be proven, because that's how we avoid building wrong things."

`program_answers` in `lib/native/owning` asked that a routine which isn't in the program does nothing. System calls do something, so no program that prints met it. The theorem was proved, checked, and said nothing about any of them for days. A person found it while writing the first real example.

A script can find much of this. It has all declarations and what they use:

- For each proposition that a library declares (a `struct`, `fn … → Sort` or `inductive` of proofs) and that some theorem *asks for*: is there a closed declaration that *gives* one, without asking for another one of the same kind? If not, it is on the list.
- The list is short enough to read, or it says which of them only hold for the empty program, `Nil` or `False`.
- A theorem that is meant for whole programs names its witness, so that it can't go missing: for example `passes_so_runs::witness`.

What it can't find: conditions that are met one by one, and never all together. For that a witness has to be written.

## Done when

The script runs over `lib/native`, `lib/x86` and `lib/std/memory`, would have found `program_answers`, and what it finds is repaired or has a reason beside it.
