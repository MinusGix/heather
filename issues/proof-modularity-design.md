---
title: Prove things against interfaces, not against code
status: open
labels: [design,proofs,elaboration,tactics]
area: language
milestone: [lang-proof-modularity]
created: 2026-10-31
updated: 2026-12-24
---

Proving one property of a program shouldn't need thinking about all of its code. Minus asked for this on 2026-10-31, for people and for the automation: its cost should depend on the goal, not on how much there is below it.

What there is today:

- `interface fn` hides a function's body from other modules. They use the theorems that its module proves about it.
- Theorems are opaque everywhere.
- Automation reads the facts in scope, not a list of all lemmas.

What is missing, each with its own issue:

- A place where a library says which lemmas a tactic may use: [[automation-lemma-registries]].
- Rules for loops and calls that take an invariant or a contract and leave the rest alone: [[loop-invariant-rules]] and the work on verified programs.
- A step for each branch of a function, without repeating its text: [[definition-branch-equations]].
- Invariants whose untouched fields are copied: [[record-update-indexed-records]].
- No function of `lib` is declared with `interface` yet. Which functions should have it? A candidate is one whose clients prove things at unknown arguments, such as the machine's step or the layout of a record.

## Done when

One part of the compiler (`lib/native`) is proved against interfaces only, and a change to a body there rechecks its own module and nothing else. What that took is written down in `docs/proof-guide.md`.

The text before the move to K1: `git show legacy-final-2026-12:issues/proof-modularity-design.md`.
