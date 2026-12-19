---
title: BitVec rotates, byte swap, widening multiply and add with carry, with cheap evaluation
status: open
labels: [bitvec,stdlib,mathematics,performance]
area: heather-in-heather
milestone: [crypto-hash]
created: 2026-11-10
updated: 2026-12-19
---

`lib/std/bitvec` has shifts, extensions, `concat`, `split` and the ring
ℤ/2ⁿ, but no rotate, no byte swap, no widening multiply, no add with
carry, no population count and no leading-zero count. Hashes and ciphers
are written in exactly these, and so are bit sets and the decimal printer.

Measured for `docs/native/native-lexer-crypto-roadmap.md` (probes in the project
folder's `native-roadmap/`, release binary, cloud box, width one):

| probe | kernel steps |
|---|---|
| a 32-bit rotate by 13 as `shift_right(13) | shift_left(19)` | 2,981 |
| the same rotate as `drop_low(13, 19).concat(take_low(13, 19))` | 684 |
| one 32-bit `add` | 1,388 |
| SHA-256's Σ0 (three rotates from shifts) | 7,618 |
| one SHA-256 round | about 21,000 |
| sixteen rounds | 338,559 |
| one block by a single `refl` | `OutOfFuel` at 2^20 |

A shift by `k` is `k` one-bit shifts, each linear in the width, so a rotate
built from shifts pays for the count twice.

## Scope

- `BitVec::rotl`/`rotr` defined by `split` and `concat` (linear in the
  width, independent of the count), with: the shift-pair spelling as a
  theorem, inverses, composition (`rotr(a).rotr(b) = rotr((a + b) mod n)`),
  distribution over the bitwise operations, and the `toNat` reading.
- `bswap` over `bytes_le`/`bytes_be`; `mul_wide` (`BitVec(n) → BitVec(n) →
  BitVec(n + n)`, with `toNat` the product); `adc`/`sbb` returning the
  carry, tied to `carry_add`; `popcount`, `clz`, `ctz`.
- Each with a definition cheap under kernel evaluation, since
  specifications are checked by evaluating them.
- Surface symbols are a separate question (`integer-operator-symbols`
  already took `<<` and `>>`); method names suffice here.

## Done when

SHA-256's "abc" block is one `refl` (or two stage theorems), and `ring`
and the bit-vector automation still read goals that mention the new
operations through their unfolding lemmas.

## What it assumes from elsewhere

- **[[sha2-specification]]** is the first client.
- **[[lrat-certified-bitvector-decision]]** owns deciding bit-vector
  identities. Assumed here: nothing; the laws above are proved by hand or
  by induction on the width.

## Log

- 2026-11-10: Rotates are in, as `lib/std/bitvec/bitvec_rotate.hthr`: `BitVec::rotr` and `rotl` defined as FIPS 180-4's shift pair, with `rotr_shifts`/`rotl_shifts` (the unfolding a compiled word function's proof uses) and each in terms of the other. Beside it, `lib/std/bitvec/bitvec_resize.hthr`: `BitVec::resize(w)` (`ofNat ∘ toNat`, FunctionIR's `Resize`) with its laws against `zero_extend`, `truncate`, every bitwise and arithmetic operation, both shifts and both comparisons, and `shift_pair_resize` (left and back by `m - n` is the low `n` bits, widened). Also `BitVec::bxor_all_ones` in `bitvec.hthr`. Still owed here: a rotation linear in the width alone (`drop_low` and `concat`, and its equation with the shift pair), so that evaluating a specification does not pay the count twice; and the wide operations (64×64→128, add with carry), which [[numeral-linked]] and the field arithmetic both need.
- 2026-12-19: 2026-12-19: The x86 copy holds 246 Lean-computed results on this issue (`lib/x86/evidence/blocked/`): 66 from its second batch (shifts by hundreds of places in a 16384-bit word, or by 16 thousand in a 16-bit one) and 180 from its third. The third batch's are the AES S-box and its inverse, the AES rounds and key schedule, carry-less multiplication, squaring and reduction modulo a polynomial, the GF(2⁸) inverse and the affine transforms over it, CRC32C, and page frames retyped at the PAT's last lane. They were measured on `Polynomial::inverse` (`lib/x86/arith/crypto/polynomial.hthr`), which is seven rounds of `square(mulReduce(r, a))` folded over 8-bit words. The kernel decides the fold cut to four rounds (about 167 thousand steps) and to five (about 193 thousand). From six rounds on it gives up whatever value is claimed, after 127,534 steps in about 30 ms, against a budget of 2²⁰. So it is not the step budget that stops it. Likely it is the native depth bound (`NATIVE_DEPTH_LIMIT`, `crates/kernel/src/reduce.rs`, reported as out of fuel), met because the fold's accumulator is a chain of unevaluated rounds; this is not yet confirmed. The kernel calls each of these claims "likely false", which it is not ([[fuel-note-calls-true-claim-likely-false]]).
