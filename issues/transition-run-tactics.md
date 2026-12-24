---
title: Build runs of a transition system without writing each state
status: open
labels: [tactics,relation,native]
area: tactics
milestone: [tac-general]
created: 2026-11-09
updated: 2026-12-24
---

A run of a machine from one state to another is built step by step: `StarN::cons(…, first, StarN::cons(…, second, …))`, with each state in between
written out. The relations and their laws are in `lib/std/core/relation/transition.hthr` (`StarN`, `Star`, `Plus`, `TransitionInvariant`, `StarDiagram`).

Wanted, when proofs by hand about runs come back in number:

- **By computing.** If the step is a function, a closed run of `n` steps is one `Refl()` on its last state.
- **By rules.** A tactic that joins the step rules in scope until the end state is reached, and leaves their conditions as goals.
- **Invariants.** If a step is one of several kinds, one goal for each kind.

Measured in November 2026 before starting: such chains were rare (about 30 in the whole library), since the compiler proves its programs in
another way. In K1 it proves a routine once for each rule. So this can wait. The first place to look is the processor model in `lib/x86`.

The text before the move to K1: `git show legacy-final-2026-12:issues/transition-run-tactics.md`.
