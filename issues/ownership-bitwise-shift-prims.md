---
title: owned fn / body: bitwise and shift operations (&, |, ^, <<, >>, rotate) for SHA-256 and byte scanners
status: closed
labels: [ownership,placement,native]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-02
updated: 2026-12-03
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

## Log

- 2026-12-03: Done. `Prim` has `PAnd`, `POr`, `PXor`, `PShl(k)`, `PShr(k)`, `PRotr(k)`; a shift or rotation reads its first operand alone (the reflector passes the word twice) and its amount is an immediate. Meaning (`body.hthr`): `BitVec::prim` at `WBits(_)`; at `WNat`, which no surface spelling reaches and placement refuses, `Nat::prim` (a fuelled bitwise fold, `x * 2^k`, `x / 2^k`). Reflector (`owned.hthr`): `&`, `|`, `bxor`, `<<`, `>>`, `rotr`, `rotl` (as `rotr(n − k)`, refused past the width), and `complement` (the xor with an all-ones literal); a variable amount is refused by name ([[ownership-variable-shift-amount]]). `checker_diag`'s `op_str` spells them. Placement: one 64-bit node settled like an add for and/or/xor/shifts; a rotation is FIPS 180-4's shift pair at the word's width and an or, at 64 bits (`Prim::nodes`, `Prim::top`), then settled: the lowering has no rotate and a narrow rotation is not one of its 64-bit view. Proofs: `op_settles` is stated over `Prim::wide` (the 64-bit word the nodes leave) and gains a case per prim, the rotation through the new `BitVec::low_bits_bor` / `resize_bor_narrow`; `op_runs` is `nodes_run` (one node, or `rotr_nodes_run`, which needs the operand below `next`: `slot_below`) then `settle_runs`; `OpBinds` and `place_complete` take `op_id`. `placement_sound`, `ownership_end_to_end` and `place_complete` report no axioms. Found on the way: a literal's word was `n % 2^bits`, which the kernel runs linearly in `n` ([[nat-divmod-literal-unary]]); placement now spells it `lit_word` (`BitVec::ofNat(n).toNat()`). Dogfood (`lib/_tests/lang/ownership/owned_bits_tests.hthr`): Ch, Maj, Σ0, Σ1, σ0, σ1 as `owned fn`s, each equal to `sha2.hthr`'s by `refl`, checked, placed, run on the bytes level against the specification's words for round one, and lowered; `compile-owned` certifies them and their ELFs answer the same. The message schedule over `&mut List<u32>` is checked, placed and equal to `Sha2::extend` on "abc"; natively it gives W(16)..W(63) of "abc" exactly; its bytes-level `refl` run and its certificate are out of kernel fuel ([[bytes-level-run-valuation-sharing]], [[compile-owned-loop-certificate-fuel]]). Byte scanners: a UTF-8 code point counter (`b & 0xC0`) and an in-place ASCII case folder (`b >> 4`, `b | 0x20`), placed, run and lowered. Raw-IR tests in `placement_tests.hthr` (every width, the rotation's nodes, a u8 rotation that is not the 64-bit one's low byte).
