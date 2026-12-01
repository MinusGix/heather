---
title: Placement: settle narrow (u8/u16/u32) arithmetic instead of refusing it
status: open
labels: [ownership,placement,native]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-01
updated: 2026-12-01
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
