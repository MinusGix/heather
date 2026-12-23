---
title: Arithmetic on machine words can't be written like arithmetic
status: closed
labels: [elaborator,bitvec,native]
area: language
created: 2026-12-22
updated: 2026-12-22
---

Arithmetic on words can't be written the ordinary way in K1. With `std::data::bitvec::core` and
`std::data::list::words` imported, none of these check (2026-12-22):

| Source | Message |
| --- | --- |
| `fn f(x: BitVec(8)) → BitVec(8) { BitVec::add(x, 1) }` | type mismatch |
| `fn f(x, y: BitVec(8)) → BitVec(8) { x + y }` | type mismatch |
| `fn f(x, y: BitVec(8)) → Bool { x < y }` | type mismatch |
| `fn f(x: u64) → u64 { x }` | unknown name `u64` |
| `fn f(xs: List<BitVec(8)>, i: Nat, h: i < len(xs)) → BitVec(8) { xs[i] }` | unknown name `Index` |

So the [functions that the native compiler reads](../lib/native/examples/buffers.hthr) say
`BitVec::add(i, BitVec::one())` for `i + 1`, and
`at(xs, BitVec::toNat(i), in_buffer(i, n, _, h, fits))` for `xs[i]`.

The design wants `u64` and the like to be what most code uses
([section 5](../docs/native/compiler-design.md)). The reader only needs these to unfold to
the functions of `BitVec`, or a `register native` theorem that says they equal one.

## Done when

The five functions check, `by read` reads the ones on words, and the loops in `lib/native/examples` are
written with them.

## Log

- 2026-12-22: Done. `import std::word;` brings `u8` to `u64`, the operators, numbers and `xs[i]`. Each operator is a class in
  [operators.hthr](../lib/std/num/operators.hthr), and the elaborated term is what the instance says, so `x + y` is
  `BitVec::add(x, y)`. All five functions of the table check, except that `x < y` is a proposition and gives a `Bool` where one is
  expected. `NatArith` didn't become the class: its operations need a proof that the result fits, and `+` on words wraps
  ([section 5](../docs/native/compiler-design.md#5-the-source-and-numbers)). The examples are written with these forms, and
  [words.hthr](../crates/k1-cli/tests/words.hthr) says what they compute. What is left: [[loop-invariant-in-source-k1]] and
  [[element-of-element-bound-k1]].
