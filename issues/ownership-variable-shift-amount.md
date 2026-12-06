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
`b >> 4`, a constant).

## Customer (2026-12-06)

`lib/std/data/swiss_table.hthr` (`owned_set_ctrl_byte`) now needs variable
shifts to update lane `0..7` in a 64-bit SWAR control word (`(0xff: u64) << (lane << 3)`
and `(tag & 0xff) << (lane << 3)`). Without variable shifts, it has to lower a
3-stage constant-shift mux (`8`/`16`/`32`) that compiles to **260 bytes** of
x86-64 instead of a single `SHL`/`SHR r, CL` sequence.
