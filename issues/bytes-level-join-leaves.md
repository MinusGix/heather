---
title: The bytes level's join: a leaf that leaves from inside an arm (no tail copy)
status: closed
labels: [native,x86,ownership]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-06
updated: 2026-12-24
---

A source join one of whose arms leaves (a `Ret`, or a `Jump` inside a loop's
pass) still has the shape [[bytes-level-loop-exits]] described: the bytes
level's branch wants both arms to yield its outputs, so placement copies what
follows the join into the arm that goes on. The loop half of that issue landed
(a pass's leaves are `Again(next)` / `Leave(done)`); a routine body's branch has
no leaf that leaves the routine or the pass from inside an arm.

## What is wanted

One notion of leaf for a routine's body: yield to the join, go on to the next
pass, leave with the outputs. Then an early `return` (and a `break` nested under
a join inside a pass) places its tail once, and
[[owned-return-inside-loops]] can lower a `return` from inside a loop as a
`Leave` of the pass followed by the routine's leave.

## Done when

A join with one leaving arm places what follows it once (measured on a guard
clause `owned fn` and on a loop with a `break` under a nested `if`), and the
lowering's theorem covers the leaf, zero axioms.

## Log

- 2026-12-24: Closed: done. Code can jump to any label around it, so what follows a branch is there once. return and break in the source are in pure-imperative-statements. lib/native/code.hthr, block and jump; docs/native/compiler-design.md §6, Labels settle several questions at once
- 2026-12-24: Closed: done. Code can jump to any label around it, so what follows a branch is there once. lib/native/code.hthr, block and jump; docs/native/compiler-design.md §6. return and break in the source are in pure-imperative-statements
