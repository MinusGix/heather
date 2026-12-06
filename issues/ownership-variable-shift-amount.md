---
title: owned fn: shifts and rotations by a variable amount
status: closed
labels: [ownership,native]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-06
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

## Log

- 2026-12-06: Done. `x << k.toNat()` and `x >> k.toNat()`, `k` a word of `x`'s width, reflect to two new `Prim`s, `PShlBy` and `PShrBy` (appended: codes 14, 15), whose second operand is the count. The meaning chosen is Heather's own: `BitVec::shift_left` / `shift_right` by the count's value, zero from the width up, at every width. That is also FunctionIR's `Operation::ShlBy` / `ShrBy`, which already existed with an x86 row (`SHL`/`SHR r, CL`, then the fix-up that zeroes the answer where the count reaches 64, proved in `Operation::row_computes`), so placement emits `Apply(ShlBy|ShrBy, 64, …)` and the bytes level and the lowering needed nothing new. A narrow word shifts in its zero-extended 64-bit view: the count's value is the narrow one's (`BitVec::resize_toNat`), so `op_settles` is `resize_shift_left` / `resize_shift_right` at it. Masked count semantics were not chosen: they would make the reflected statement differ from the source's `shift_left` and need an `& 63` the source never wrote.

  Refused, by reason: a count at another width than the word's (a cast would not be the source's term), a natural that is not a word's `toNat`, and a rotation by a variable amount.

  The customer: `owned_set_ctrl_byte` (lib/std/data/swiss_table.hthr) is now `(w & (0xff << sh).complement()) | ((tag & 0xff) << sh)` with `sh = (lane & 7) << 3`, proved equal to the mux spec `set_ctrl_byte` (`owned_set_ctrl_byte_eq`, by `set_ctrl_byte_eq_at` at the lane's low three bits and `set_ctrl_byte_low3` in swiss_swar.hthr; `bv_decide` does not take a variable count). Certified sizes: **260 → 100 bytes**; `swiss_commit_insert`, which inlines it, 780 → 620. Tests: `lib/_tests/lang/ownership/owned_shift_by_tests.hthr` (IR, placement, bytes-level runs inside/at/past the width at 8, 16 and 64 bits, lowering, two refusals) and `examples/owned-native/shifts.hthr` certified and run by `owned_variable_shifts_compile_certify_and_run` (crates/cli/tests/native_owned.rs).
