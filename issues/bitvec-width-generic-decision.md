---
title: Prove laws about words of any width
status: open
labels: [proofs,solver,bitvec,tactics,research,design]
area: tactics
created: 2026-10-25
updated: 2026-12-24
milestone: [tac-arith]
---

`bv_decide` needs a width that is a number:

```heather
theorem t(n: Nat, x, y: BitVec(n)): x & y = y & x { by bv_decide }
```

    error: bv_decide: the width `n` isn't a known number

`ring` proves claims about `+`, `*` and `-` at any width. Laws with `&`, `|`, `^`, extensions, truncation and comparisons at an open width
are proved by hand in `lib/std/data/bitvec`. The rewrite rules of the optimizer are such laws too.

There is a procedure for them (Bhat et al., OOPSLA 2026, `docs/papers/3839511.pdf`, section 5, and
`docs/surveys/multi-width-bitvector-survey.md`, section 4). A width is a stream of ones, a word is its stream of bits, lowest first. Each
operation is a small machine that reads these streams: `+` needs one bit of memory, the carry. A law holds at
every width if no state that the machines can reach outputs false. It covers `+`, `-`, a number times a word, bitwise
operations, truncation, both extensions, comparisons and hypotheses that relate widths. It doesn't cover products
of two unknowns or shifts by an unknown amount.

## First step

A program in Heather that builds the machine, one theorem that says a safe machine gives the law, and a search
for the reachable states that nobody has to trust. The kernel checks the set by evaluation. No SAT solver is needed for that.

Try it on `x & y = y & x`, `x ^ x = 0`, `x + y - y = x`, truncating a zero extension, and one false law, which has
to be refused with the width where it fails. Then see how the number of states grows.

The text before the move to K1: `git show legacy-final-2026-12:issues/bitvec-width-generic-decision.md`.
