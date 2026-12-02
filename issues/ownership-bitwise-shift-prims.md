---
title: owned fn / body: bitwise and shift operations (&, |, ^, <<, >>, rotate) for SHA-256 and byte scanners
status: open
labels: [ownership,placement,native]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-02
updated: 2026-12-02
---

`body.hthr`'s `Prim` has `PAdd`, `PSub` and `PMul` only, so an `owned fn`
cannot say `x & m`, `x | y`, `x ^ y`, `x >> k`, `x << k` or a rotate. SHA-256's
message schedule and compression (`σ0`, `σ1`, `Σ0`, `Σ1`, `Ch`, `Maj`) are
all of these on `u32`, and byte scanners mask and shift (`b & 0x20`, a
class table index). Comparisons on narrow words are already placed (a test
compares the 64-bit views, zero-extended), and so are narrow `+ - *` since
[[placement-narrow-word-arithmetic]].

## What it takes

- **The meaning** (`body.hthr`): new `Prim`s and their `Width::op` at
  `WBits(_)` (`band`, `bor`, `bxor`, `shift_left`, `shift_right`, `rotr`) and
  at `WNat` (`Nat`'s bitwise operations, or refuse `WNat` in the checker's
  code rule for them). A shift or rotate amount is an immediate in FunctionIR
  (`ShiftLeft(width, out, value, amount: Nat)`), so the `Prim` carries a
  literal amount (`PShr(k)`) rather than reading a second operand; a
  variable amount is a separate question.
- **The reflector** (`owned.hthr`'s method-name table, beside `add`/`sub`/
  `mul`) and `checker_diag.hthr`'s `prim_str`.
- **Placement** (`placement.hthr`, `Prim::node64`): `BitAnd`/`BitOr`/
  `BitXor`/`LogicalShiftRight` at 64 bits keep a zero-extended word
  zero-extended (`BitVec::resize_band`, `_bor`, `_bxor`,
  `resize_shift_right`); `ShiftLeft` is right in its low bits and is settled
  like an add (`resize_shift_left`); a narrow rotate is not a 64-bit rotate of
  the view and wants either a FunctionIR `RotateRight` at the width (the
  lowering's narrow kinds) or the two-shifts-and-or spelling, settled.
- **Proofs**: `placement_leaves.hthr`'s `op_settles` gains a case per `Prim`
  (each is one `bitvec_resize` lemma, or `resize_round_trip` where the
  settle is redundant); `PEnv::op`'s shape and the fragment's `Op` arm do not
  look at the operation, so `OpBinds` (placement_body.hthr) and
  `place_complete`'s `pc_op_core` need no change beyond `node64`'s cases.

## What it assumes from elsewhere
- **[[placement-narrow-word-arithmetic]]** owns the settling of a narrow
  operation (`settle`, `op_settles`). Assumed here: only that a new `Prim`
  enters as one more case of `Prim::node64` and `op_settles`.
