---
title: "simp: laws it knows, conditions, and a goal it hands on"
status: open
labels: [tactics, proofs, ergonomics, lost-in-cutover]
area: tactics
milestone: [tac-general]
created: 2026-11-08
updated: 2026-12-24
---

`simp` should bring a goal into a simpler form with laws that it finds itself, and hand on what is left. Today it does
very little of that: it proves an equation whose two sides meet, with laws that are named in the call and have no conditions.
`lib` uses it once. The old one had 215 uses, on 18 files.

Tried on 2026-12-24:

| Situation | Today |
|---|---|
| `g(id2(id2(a))) = g(a)` with `by simp(idl)`, where `idl(x: Nat): id2(x) = x` | works |
| a law with a condition, `sub_add(a, b: Nat, h: b <= a): a - b + b = a`, and `b <= a` in scope | "constant pattern binding every parameter". `by ground(sub_add)` works |
| a law about lists of any type: `by simp(append_nil)` | "tactic needs a fully resolved goal and rules" |
| the goal `P(append(xs, Nil))`, which isn't an equation | "simp expected a Id" |
| `append(xs, Nil) = xs` with `by simp` | fails: no law is known by itself |
| `register simp append_nil;` | accepted, and **nothing reads it**. Seven lines in `lib` do this |

What people reach for instead is `by ground(law, …)` when it closes the goal, and `rw(h, g); p` for a new goal.

## Wanted

- **Registered laws work.** `register simp name;` checks that the theorem is a law, and `by simp` uses it. Until then it
  should be refused, and so should `register` with an unknown word: `register smp idl;` passes silently.
- **It hands on the rest.** `simp; omega` in a block, like `rw(h); p`. A tactic that only closes goals already exists.
- Laws with conditions. A condition is proved from what is in scope, or by `omega`. If one fails, the other places are
  still tried, and the message names the condition.
- `=`, `≈` and `↔`, in goals and in hypotheses (`simp in h;`), under `λ`, `∀` and `∃`.
- Definitions to unfold: `simp(f)`.
- Named sets, such as the laws of `Stored`, besides the default one. Minus wants `simp` to be easy to adjust and to build on.
- A law that could run forever is refused (`x + y = y + x`), and one that undoes another is found by a check.

Decided on 2026-11-14: `by simp` is always written. No theorem is proved by an empty body.

The parts exist in Heather, proved and unused: `lib/std/tactic/cc/simp.hthr`, and sets with their checks in `simp_laws.hthr`.
The design is `docs/tactics/simp-design.md`.

The text before the move to K1: `git show legacy-final-2026-12:issues/simp-tactic.md`.

## From merged issues

- [[simp-adoption-native-gaps]]: Gaps that the old `simp` met on real proofs: a law whose left side is a call that the goal has already computed (it should be computed the same way), a field of a record that is a function, a condition that comes from membership in a list, and the order in which two laws are tried. Looking for conditions with `omega` at every place is expensive, so it needs a budget.
- [[simp-blocked-instance-hides-later-ones]]: Example: three writes to a list at `i`, `x`, `i`. The law that swaps two writes needs `x < i`. It doesn't hold for the outer pair, does for the inner one, and only then the two writes at `i` meet.

## From the audit of 2026-12-24

- The audit counts `simp_only` 215 times in 18 files and `simp_check` 16 times. Today `by simp` is used once in `lib`. Seven lines in `lib` say `register simp …;` and nothing reads them ([[automation-lemma-registries]]).
