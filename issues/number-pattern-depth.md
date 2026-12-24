---
title: A number pattern takes as many matches as the number
status: open
labels: [elaborator,performance]
area: language
created: 2026-12-23
updated: 2026-12-24
---

`match x { 1000 => a, other => b }` becomes a thousand matches on `Zero` and `Succ` inside each other, and the last
arm is elaborated again at each level. 1000 works since December 24, 2026. 2000 is refused:

    elaboration exceeded its limit (depth). Split the declaration into smaller steps

A table over consecutive small numbers, `0 => a, 1 => b, …`, is fine: each level uses one arm.

For a sparse table, or a large number, the match could test `x == 1000` instead and give the arm the equation where
the goal mentions `x`. That is another term than today's: `code(Succ(x))` no longer reduces for an unknown `x`. So
either only numbers above some size do this, or a match where the last arm would be copied more than a few times.

## Done when

`match x { 1000000 => a, _ => b }` works, for a goal that mentions `x` too, and costs about as much as an `if`.
