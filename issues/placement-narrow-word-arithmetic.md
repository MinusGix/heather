---
title: Placement: settle narrow (u8/u16/u32) arithmetic instead of refusing it
status: closed
labels: [ownership,placement,native]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-01
updated: 2026-12-02
---

`placement.hthr` refuses arithmetic on words narrower than 64 bits ("Narrow
arithmetic, which would leave bits above the width, is refused", its header):
`Prim::node` emits a 64-bit `Add`/`Sub` and has no settle step, so a `u32`
or `u8` add is declined and `place` answers `None`.

Found dogfooding `owned fn` on customer kernels
(`lib/_tests/lang/ownership/owned_customers_tests.hthr`): `add_into(dst:
&mut List<u32>, src: List<u32>, n: u64)` (`dst[i] := dst[i] + src[i]`) and
`sum_words(xs: List<u32>, n)` reflect and pass `checker.hthr`, but are not
placed (`add_into_not_placed`, `sum_words_not_placed`). The same kernel over
`List<u64>` is placed, run on `bytes_level::run` and lowered to x86. Every
SHA-256 / word-map customer (M3) needs `u32` arithmetic.

Wanted: after a narrow `Op`, mask the 64-bit result to the width (an `And`
with `2^w - 1`, or a `Resize` node) so the value stays zero-extended, which
is the invariant the loads and tests already keep; and a stage lemma for
it in `placement_leaves` (`stage_op`). `function-ir-narrow-arithmetic` and
`function-ir-narrow-settle-lazily` are the FunctionIR side of the same
question (settle eagerly vs where the high bits are read).

## Log

- 2026-12-02: Landed. `PEnv::op` (placement.hthr) places an operation on words of any size: the 64-bit node (`Prim::node64`) on the operands' 64-bit views, then, below 64 bits, `settle`: `Resize(64, w)` and `Resize(w, 64)`, so the result is zero above its width as a load leaves it (two nodes, which the FunctionIR lowering holds in place as `Narrow(w)`; a 64-bit op is still one node). The stage (`placement_leaves.hthr`: `op_goal`, `op_runs`, `op_lowers` at any width with a size) rests on `op_settles`, i.e. `BitVec::resize_add`/`_sub`/`_mul`. The fragment's `Op` arm (`Stmt::fragment`, placement_seam.hthr) takes any word with a size instead of `is_wide`, and `place_complete`'s `pc_op_core`/`pc_st_op` follow; `placement_body.hthr` reads the `Op` arm through one `OpBinds` lemma. `placement_sound`, `ownership_end_to_end` and `place_complete` report no axioms (`heather axioms` on `placement_sound_tests.hthr`). Customers: `add_into` and `sum_words` (`List<u32>`) placed, run on `bytes_level::run` with 32-bit wraparound, and lowered (`owned_customers_tests.hthr`); `placement_tests.hthr` has u8/u16/u32 add/sub/mul wraparound on both levels, the settle's exact nodes, a carry test (`x + y < x` after a u8 overflow) and lowering for each. Residue: bitwise and shift operations are [[ownership-bitwise-shift-prims]]; settling eagerly at every narrow op (rather than where the high bits are read) is the placement-side instance of [[function-ir-narrow-settle-lazily]].
