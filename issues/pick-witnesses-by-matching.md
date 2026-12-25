---
title: "No tactic proves `∃ x, P(x) ∧ Q(x)` from facts that say which `x`"
status: closed
labels: [tactics,ground]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

Both sides say the same, and `by ground` proves neither direction:

```heather
theorem t<A, B, T>(w: List<T>, a: A, R: List<T> → A → Type, S: List<T> → B → Type):
    (∃ x: A, ∃ y, z: List<T>, w = y ++ z ∧ R(y, x) ∧ ∃ u: B, a = x ∧ S(z, u)) ↔ ∃ u, v: List<T>, w = u ++ v ∧ R(u, a) ∧ ∃ b: B, S(v, b)
```

It does prove `(∃ x: A, a = x ∧ R(x)) ↔ R(a)`. In the first one it takes `[]` for the list, which is a guess, though `R(y, x)` in scope says which one it is.

In [parse_numbers.hthr](../examples/compiler-sketch/parse_numbers.hthr) all proofs between "# The grammar reads these and nothing else" and "# What is written" are of this kind, about 40 lines. They take
`∃` and `∧` apart and put them together in another order. The search for instances finds the words that a parser reads in one form, and a person writes them in another.

Two ways, of which the first may be enough:

- Take the variables of the goal as unknown, and match its parts with the facts, those with the fewest unknowns first.
- Bring both sides to one form: an equation with a variable replaces it everywhere, and each `∃` moves out as far as it goes.

## Done when

The theorem above checks with one tactic, and the proofs in that file are one line each.

## Log

- 2026-12-24: Closed. `ground` finds the witnesses by matching, the first of the two ways (`crates/elab-v2-arena/src/tactics/ground/witness.rs`, [how it does it](../docs/tactics/ground-design.md)). The theorem above is `witnesses_in_another_order` in its tests. The five proofs in parse_numbers.hthr are one call each, and so are the cases of `starts_with_iff` and `contains_iff`. `rw` isn't needed there: a listed `P(x) ↔ Q(x)` is now a rule for claims in `ground`.
