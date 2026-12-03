---
title: owned fn: shifts and rotations by a variable amount
status: open
labels: [ownership,native]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-03
---

An `owned fn` shift or rotation takes a constant amount (`x >> 3`,
`x.rotr(7)`): the `Prim` carries it (`PShl(k)`, `PShr(k)`, `PRotr(k)`) as
FunctionIR's `ShiftLeft(width, out, value, amount)` carries an immediate,
and the reflector refuses `x >> k` for a variable `k` by name
([[ownership-bitwise-shift-prims]]).

A variable amount wants a node that reads its count from an id. FunctionIR
has none (`amount: Nat`); x86 has `SHL r/m, CL`. The design questions: a
`Prim` that reads its second operand as the count (and its meaning at a
count past the width: zero, as `BitVec::shift_left` gives, or the count
masked, as x86 does); the FunctionIR node and its lowering through `CL`;
and whether a byte scanner needs it at all (a class table index is
`b >> 4`, a constant). No customer needs it yet.
