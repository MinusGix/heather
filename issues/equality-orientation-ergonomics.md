---
title: Make equality orientation matter only at explicit elimination boundaries
status: open
labels: [frontend,proofs,elaboration,ergonomics,research,design]
area: language
created: 2026-08-19
updated: 2026-12-24
---

Equality is symmetric as a proposition, but proof APIs often make the writer
care whether the available term has type `a = b` or `b = a`. This is sometimes
essential at `j`/transport, yet it can become incidental friction in rewriting,
constructor equations, and goal-directed proof steps. Lean exhibits this bite
occasionally even though choosing the direction is rarely the mathematical
point.

Research how Heather can keep orientation explicit at genuine elimination
boundaries while making routine consumers symmetric. This is not a proposal to
change the kernel's oriented `Id`: `j` still transports from a fixed endpoint.
Candidate surface/elaboration approaches include:

- a goal-directed rewrite that selects the direction from occurrences in the
  goal and reports ambiguity rather than guessing through both;
- theorem/application elaboration that may insert `sym` when exactly one
  orientation satisfies an expected equality argument;
- symmetric interfaces for common equality combinators, while retaining
  explicitly directed variants for predictable proof terms;
- a uniform convention for generated constructor equations, with cheap
  adapters at their consumers.

The design must study ambiguity, rewrite loops/term growth, inference stability,
diagnostics, and whether automatic symmetry obscures a genuinely intended
direction. Positional `if let` keeps the established `scrutinee = pattern`
convention in the meantime ([[let-else-sugar]]).

## Acceptance

- Collect several real sites where a bare `sym` is merely orientation tax and
  several where direction carries information.
- Prototype at least goal-directed rewriting and expected-argument symmetry;
  compare predictability and generated terms.
- State exactly which operations may try the reverse direction and how
  ambiguity is diagnosed.
- Preserve an explicit, stable route to oriented `j`/transport.

## Log

- 2026-12-24: Closed: merged into [[special-forms-as-declarations]]. It gives `sym(h)` its short form, which is most of this
- 2026-12-24: Open again. Minus: "I have considered making so `a = b` and `b = a` are just automatically converted between, but its more complexity." The proposal is the second candidate above: where a whole
  equation is expected, both types are known and the straight way fails, the elaborator tries `h.symm` and writes it into the proof. `rw(h)` keeps its direction, and the kernel stays as it is. First count how many of the
  1,610 lines in `lib/std` with `flip`, `sym` or `symm` get shorter. Question 408 in `docs/questions.md`.
- 2026-12-24: Decided. Minus said yes to the narrow rule (question 408): only where both sides are known, only after the straight way fails, written into the proof by the elaborator, and nothing in the kernel. `rw(h)` keeps its direction.
