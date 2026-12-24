---
title: "bv_decide: shifts by an unknown amount at 64 bits"
status: open
labels: [bitvec,solver,tactics,perf]
area: tactics
created: 2026-11-17
updated: 2026-12-24
milestone: [tac-arith]
---

A proof by `bv_decide` is a long list of steps, and the kernel follows each hint in it. One hint costs a few hundred
kernel steps for a small claim and about a thousand at 1,700 variables, because a clause is one long word with two bits
for each variable, combined 64 bits at a time.

The limit that people meet is shifts by an unknown amount. `(x >> y) <= x` with `y < 32` passes for 32 bits
(27 million steps). For 64 bits it needs more than 100 million.

Ideas, none measured in K1: number the variables so that those used together are close, number them again for each
step, or store short clauses as lists. For the old kernel a list was faster than one long number, and in K1 it is the other way round.

The text before the move to K1: `git show legacy-final-2026-12:issues/bv-decide-literal-cost.md`.
