---
title: "register: one way to teach every tactic a new type"
status: open
labels: [tactics, design, ergonomics, lost-in-cutover]
area: tactics
milestone: [tac-general]
created: 2026-10-31
updated: 2026-12-24
---

A new type should get automation by registering its theorems, without a change to a tactic. K1 has this for some:

| Line | Read by | State on 2026-12-24 |
|---|---|---|
| `register omega name;` | `omega` | works, 26 uses |
| `register rw name;` | `rw` along `≈` | works |
| `register grind name;` | `grind` | works, 11 uses |
| `register tactic A::step;` | `by A::step(…)` | works for a proved equation, no use in `lib` |
| `register simp name;` | nothing | silently ignored, 7 uses ([[simp-tactic]]) |
| `register anything name;` | nothing | silently accepted |

Missing, and there in the old library: tables for `mono`, `norm_num` and casts, read from the import closure. There, a new ordered type got
`mono` by adding one table beside its lemmas, and a misspelled lemma was an error at that table.

`register positivity name;` is decided (`docs/language/division-design.md`). It should share one mechanism with `register rw`, as
`docs/language/working-on-goals-design.md` says, and take laws of a class.

## Done when

- An unknown word after `register` is an error that lists the known ones.
- A theorem that the tactic could never use is refused, as `register rw` does today.
- `mono` and `norm_num` read tables when they come back.

The text before the move to K1: `git show legacy-final-2026-12:issues/automation-lemma-registries.md`.

## From the audit of 2026-12-24

- The audit counts `register def` 288 times, `registered(T)` 221 times and `name_of` 1,888 times, nearly all inside tactics written in Heather. So the tables come back with [[host-elaboration-interface]].
