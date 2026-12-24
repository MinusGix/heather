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

**Bounds of `&` and `|` at any width, and a difference without a borrow.** `omega` gives false counterexamples to all
of these (tried 2026-12-24):

```heather
theorem e(n: Nat, x, y: BitVec(n)): (x & y).toNat() <= x.toNat() { by omega }
theorem f(n: Nat, x, y: BitVec(n)): (x | y).toNat() <= x.toNat() + y.toNat() { by omega }
theorem g(n: Nat, x, y: BitVec(n), h: y.toNat() <= x.toNat()): (x - y).toNat() + y.toNat() = x.toNat() { by omega }
theorem i(x: u32): (x & 255).toNat() < 256 { by omega }
```

`bv_decide` proves `g` and `i` at a fixed width, so the need is a width `n` and goals that mix in other numbers. The old
lemmas were `toNat_band_le_left`, `toNat_band_le_right`, `toNat_bor_le_add`, `toNat_band_ofNat_le` and `BitVec::toNat_sub`, which
29 old files used. As `register omega` facts nobody would have to name them. `toNat_sub_mod` in
`lib/std/data/bitvec/signed.hthr` has the general difference.

Not needed again: `bxor_solve_*` at a fixed width (`bv_decide` proves them), and the `low_mask` laws, most of which are in
`lib/std/data/bitvec/bits.hthr`. `(f ⊕ b) ⊕ b = f` at any width is not found by `simp`.

## Done when

The refused theorems above check, `mul_wide` is there with its theorem, and
a proof in `lib/std/crypto` or `lib/native` gets shorter by using them.

Old statements: `git show legacy-final-2026-12:lib/std/bitvec/bitvec.hthr`, and
`bitvec_nat.hthr`, `bitvec_resize.hthr`, `bitvec_bytes.hthr` beside it.

The text before the move to K1: `git show legacy-final-2026-12:issues/bitvec-rotates-and-wide-ops.md`.
