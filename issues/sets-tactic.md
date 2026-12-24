---
title: "sets: prove which elements a list or set has"
status: open
labels: [proofs, stdlib, lost-in-cutover]
area: tactics
milestone: [tac-general]
created: 2026-12-24
updated: 2026-12-24
---

Which elements a list or a set has is a question about `and`, `or` and `not`. The old `by sets()` answered it: it asked what
`i ∈ goal` means through `append`, `filter`, union, difference and literals, and gave the rest to a solver for true and false. The old library
used it 116 times in 17 files. It is gone, and `ground` does the easy part only (2026-12-24):

| Goal | `by ground()` |
|---|---|
| `Mem(3, [1, 2, 3])` | proves it |
| `Mem(i, a) ⊢ Mem(i, Cons(j, a))` | proves it |
| `Mem(i, append(a, b)) ⊢ Mem(i, append(b, a))` | can't prove `i == ?11`, also with the two theorems about `append` |
| `Mem(i, b) ⊢ Mem(i, append(append(a, b), c))` | the same |
| `Mem(i, filter(a, p)) ⊢ Mem(i, a)` | the same |
| `∀ j, Mem(j, append(a, b)) → Mem(j, append(append(b, c), a))` | the same |

`ground` opens the lists entry by entry instead of using what membership in `append` means.

## Wanted

- The laws "`x ∈ a ++ b` is `x ∈ a ∨ x ∈ b`" and so on, registered by the module that has the operation: lists, `DecSet`, maps, spans of memory, own types.
- A premise such as `∀ j, j ∈ a → j ∈ b` is used at the element of the goal.
- Equality of two sets, by asking about one element.
- What isn't about membership (`p(i)`, `i < n`) goes to `omega` or to the facts in scope.

It can be a tactic of its own or a part of `ground`. The proved part is there and unused: `lib/std/tactic/cc/set_tactic.hthr`, on top of
`lib/std/data/set/solve.hthr`, with `bool_taut` as its solver. It would be a good first tactic in Heather ([[host-elaboration-interface]]).
`examples/tactics-sketch/sets.hthr` is a prototype (2026-12-24) that proves the three goals above about `append` and `filter` without a `∀`, and `Mem(x, filter(append(a, b), p)) → Mem(x, append(b, filter(a, p)))`. The user still lists the unknowns by hand.
[A count of 30 long proofs](../docs/metaprogramming/tactics-in-heather-design.md#11-the-count) found one that such a solver would make shorter, and two that need the same for `&&`. The prototype was too slow there: it searches, where it should compute.
See also [[old-proofs-without-todays-steps]].
Notation: [[list-membership-notation]]. The old one with its tests: `git show legacy-final-2026-12:lib/std/tactic/set_tactic.hthr`.
