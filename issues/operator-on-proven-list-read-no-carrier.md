---
title: An operator over a proven list read (`xs.at(i) + …`, `xs[i] + …` at a word) finds no carrier
status: closed
labels: [elaboration,operators,ergonomics]
area: language
created: 2026-12-04
updated: 2026-12-05
---

An operator whose left operand is a proven list read finds no carrier:

```heather
fn p1(dst: List<u64>, i: Nat) → u64 {
    if i < dst.len() { dst.at(i) + dst.at(i) } else { 0 }
}
// error: `+` has no meaning here: … `+` designates something at `BitVec`, …
```

The same at a word index, `dst[i] + src[i]` (`xs[i]` at `i: u64` is
`xs.at(i.toNat())`, issues/owned-u64-indexing-auto-bounds.md). Binding the
read first works (`let a = dst.at(i); a + …`), which is what
examples/owned-native/kernels.hthr's `add_into64` does today.

`List::at`'s bound is `h: i < xs.len() := infer`. The operator's carrier
probe (`Operators::op_carrier_head`) infers the leaf `dst.at(i)` inside a
probe, and that inference fails there; the fix for a `:= bv_omega` default
([[operator-on-call-with-defaulted-argument]]) re-requests the goal slot
outside the probe, but an `infer` default apparently takes another route.
Find where it fails, and either make the probe succeed or let a
`deferral_can_fall_back`-style rung read the call's result type
(`A` off the receiver) without solving the bound.

## Resolution (2026-12-05)

Under a plain `if`, `at`'s bound is found by `omega` only once the match
binds its test: the search records that it wanted the match's equation
(`match_eq_wanted`), and the match is elaborated again as its convoy when
its arms fail. The carrier probe's rollback forgot that request, so the
operator reported "no meaning" and the match never re-ran.
`Operators::op_carrier_head` now carries the wanted equations past the
probe, as it already carried a goal-slot request, and the operand infers on
the convoy's pass.

Tests: `at_sum`, `word_add` in lib/_tests/lang/ownership/indexing_tests.hthr;
examples/owned-native/kernels.hthr's `add_into64` is now
`dst[i] := dst[i] + src[i]`.
