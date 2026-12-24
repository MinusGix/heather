---
title: Laws of machine words for any width, products of double width, and carries
status: open
labels: [bitvec, stdlib, mathematics, performance, lost-in-cutover]
area: heather-in-heather
milestone: [none]
created: 2026-11-10
updated: 2026-12-24
---

`lib/std/data/bitvec` has rotates, byte swap, `popcount`, `clz` and `ctz`, and
`bv_decide` and `omega` prove much about words. These check today:

```heather
theorem a(x: u32): (x.rotr(3)).rotr(5) = x.rotr(8) { by bv_decide }
theorem b(n: Nat, x, y: BitVec(n), h: x.toNat() + y.toNat() < pow(2, n)):
    (x + y).toNat() = x.toNat() + y.toNat() { by omega }
```

So most of the old lemmas about sums, products and masks that don't overflow
need not come back. Four things are missing.

**Changing the width, for any width.** The old library had about forty such
laws. No tactic proves them, and no lemma does:

```heather
theorem c(n, k: Nat, x: BitVec(n)):
    BitVec::truncate(n, k, BitVec::zero_extend(k, x)) = x { by simp }
// simp could not prove the equality
theorem d(x, y: u32):
    (x.resize(64) * y.resize(64)).toNat() = x.toNat() * y.toNat() { by omega }
// omega: counterexample
```

Bring back the laws of `truncate`, `zero_extend`, `sign_extend` and `resize` with
each other, with `toNat` and with shifts, and teach them to `simp` and `omega`.

**Products of double width, and carries.** `mul_wide(x, y)` with both halves and
the theorem that its `toNat` is the product. Addition and subtraction that
also give the carry (`carry_out` in `bits.hthr` computes it alone). Long
numbers, hashes and division by a constant use these.

**Rotates at any width.** `(x.rotr(a)).rotr(b) = x.rotr(a + b)`, and rotates over
`&`, `|` and `^`, are proved only at a fixed width.

**Reading words from bytes.** The old `be_join_32`, `be_join_64`, `swap_bytes_32` and
`swap_bytes_64` said that reading big-endian and swapping agree.

## Done when

The two refused theorems above check, `mul_wide` is there with its theorem, and
a proof in `lib/std/crypto` or `lib/native` gets shorter by using them.

Old statements: `git show legacy-final-2026-12:lib/std/bitvec/bitvec.hthr`, and
`bitvec_nat.hthr`, `bitvec_resize.hthr`, `bitvec_bytes.hthr` beside it.

The text before the move to K1: `git show legacy-final-2026-12:issues/bitvec-rotates-and-wide-ops.md`.
