---
title: Arithmetic tactics see through casts
status: open
labels: [tactics, casts, reals, lost-in-cutover]
area: tactics
created: 2026-10-30
updated: 2026-12-24
milestone: [tac-arith]
---

The arithmetic tactics should see through the maps between number types. `(↑(a + b): Rat)` and `↑a + ↑b` are the same number, and
`↑a <= ↑b` says no more than `a <= b`. The old tactics knew that, and there were commands to state it:

- `cast_from(h)` proved the goal from `h` when the two agree after all maps are pushed to the unknowns, also in the
  other direction, from `Rat` back to `Int`;
- `cast_to(S)` replaced the goal by `S` and checked that they agree;
- `ring`, `linarith` and `mono` read sums and products through the maps, from `Nat → Int` up to `Rat → CReal`.

If two statements didn't agree, the message named the first place where they differ. All of it went with the move to K1,
and `↑` itself is missing too ([[casting-standard]] has the spelling and what Minus decided).

## Wanted, once `↑` is back

```
theorem t(a, b, c: Nat, h: a + b <= c): (↑a: Rat) + ↑b <= ↑c { by linarith(h) }
```

1. One function pushes the maps to the unknowns, and every arithmetic tactic calls it. The laws come from the map
   (`map_add`, `map_mul`, `map_le`, …, `lib/std/algebra/morphism.hthr`), so that a new map needs no new code.
2. It works for a map between two classes that is a parameter, not only for named types. The old `cast_from` found its
   laws by fixed names and couldn't do that.

Old design and code: `docs/language/casting-design.md`, sections 10 to 16, and
`git show legacy-final-2026-12:lib/std/tactic/cast.hthr`.

The text before the move to K1: `git show legacy-final-2026-12:issues/cast-carrier-reader.md`.

## From merged issues

- [[cast-from-at-class-carrier]]: No proof needed `cast_from` in a class by December 2026. The case came from generic proofs that pass a map as a parameter.

## From the audit of 2026-12-24

- `reflect(h)`, which turned a computed answer into the claim it stands for, was used 14 times in 3 files. It is a small part of the same need.

## Log

- 2026-12-24: `ring` and `linarith` read `K.of_nat(m + n)` and `K.of_nat(Succ(m))` by now. `K.of_nat(m * n)` is missing, which is a small bug of its own: [[ring-of-nat-of-a-product]].
