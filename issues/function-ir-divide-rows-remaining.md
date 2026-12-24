---
title: Divide by a constant without a division instruction
status: open
labels: [native, x86, runtime-fn, lost-in-cutover]
area: heather-in-heather
created: 2026-11-19
updated: 2026-12-24
milestone: [nc-optimizer]
---

Division by a number that is known while compiling should not use the processor's `div`:

```
fn half(x: u64) → u64 { x / 2 }          // a shift
fn low(x: u64) → u64 { x % 16 }          // an and
fn tens(x: u64) → u64 { x / 10 }         // multiply, then shift
fn seventh(x: u64) → u64 { x / 7 }       // multiply, then a longer fix-up
```

All four are read today and become a real `div`, which takes 17 to 102 cycles. The others take 1 to 4. `lower_bound` in
`lib/native/examples` halves its range with `/ 2` in each round, and that is one reason why it takes 800 ticks for a call against gcc's 144.
The old compiler multiplied when the number fits 64 bits, as for 3, 10, 100 and 1000, and
divided for 7 and 25.

## What should happen

- **Powers of two**: `/` is a shift, `%` an `and`.
- **Other constants**: the high half of a product with a fixed number, then a shift. For about a fifth of the
  divisors below 2000, among them 7, that number needs 65 bits. Then, with `t` the high half of `x * m`, the quotient is
  `(((x - t) >> 1) + t) >> (s - 1)`.
- **`x / d` and `x % d` together** divide once. The remainder is `x - q * d`.
- **A divisor that isn't known** stays a `div`, with its test for zero where the source has it.
- The same at `u8`, `u16` and `u32`, where a wider product is enough.

It needs an operation that gives the high half of a product, which `lib/native/op.hthr` doesn't have
([[verified-lowering-instruction-coverage]]). The number `m` can be found by a search that nobody has to trust, since a theorem checks it.

## Done when

None of the four has a `div`, and the theorem behind the rule covers every constant divisor and not a table of them.

## Worth reusing

`Nat::div_by_reciprocal` in `git show legacy-final-2026-12:lib/std/bitvec/bitvec_reciprocal.hthr` says when `m` and `s` are right for `d`.
`git show legacy-final-2026-12:lib/native/function_ir/function_ir_operation_x86.hthr` (`ReciprocalFits`) has the search and its test.

The text before the move to K1: `git show legacy-final-2026-12:issues/function-ir-divide-rows-remaining.md`.
