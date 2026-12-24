---
title: "bv_decide: products, Nat times and records of words"
status: open
labels: [bitvec,solver,tactics,feature]
area: tactics
created: 2026-11-17
updated: 2026-12-24
milestone: [tac-arith]
---

`bv_decide` proves claims about words of a known width by a SAT solver. Three kinds of goal that people write are still refused:

| Goal | Today |
|---|---|
| `(x * (y + 1)) & 255 = (x * y + x) & 255` for `u64` | "the goal can be false": the product of two unknown words is one word that could be anything. `ring` proves the part without the mask |
| `x.toNat() * 3 < 300` from `x < 100` | "can't read … as a claim about words". `mul(x.toNat(), 3)` is read, `*` isn't |
| equality of two records of words, such as the processor's `Flags` | not read as one claim for each field |

These work: `<`, `<=`, `≠`, `toNat`, `∧ ∨ ¬ ↔`, `if`, tests that return a `Bool`, calls it can't read as arbitrary words,
shifts, `x * y = y * x`, and `(j + 1) & 3` as `(j + 1) % 4`.

## Wanted

- **Algebra first, bits after.** Put each product into the normal form of `ring` over words, then give what is left to
  the solver. The sums and constant factors already go this way (`lib/std/tactic/bv/sum.hthr`). Since December
  2026 `ring` works on words of any width, so the missing piece can use it.
- `*` on `Nat` is read like `mul`.
- One field after the other for a record of words.

The text before the move to K1: `git show legacy-final-2026-12:issues/bv-decide-goal-shapes.md`.

## From merged issues

- [[bv-decide-multiplication-split]]: Products of two different unknown words are out of reach for the solver itself: `x * y = y * x` on 8 bits was over a million hints. It passes today because the factors are put in order first.
