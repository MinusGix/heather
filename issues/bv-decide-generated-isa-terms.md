---
title: bv_decide over generated ISA terms: read resize/sresize/widen_bits, drop a full mask
status: open
labels: [bitvec,solver,tactics,feature,x86]
area: tactics
created: 2026-12-17
updated: 2026-12-17
---

Two things `bv_decide` cannot do yet that every lemma about the generated
ISA models ([[isa-model-platform-assumption]], "The lemma chain, measured")
runs into. Both were hit proving that an encoder's bytes decode back and
that a 64-bit rule of the generated executor says what the instruction
does.

Parent: [[lrat-certified-bitvector-decision]].

## 1. Read `resize`, `sresize` and `widen_bits` at literal widths

The translator renders HOL's `w2w` and `sw2sw` as
`BitVec::widen_bits(w, n, x, False)` and `x.sresize(w)`: 321 and 27 uses in
`vendor/sequent-isa/x86isa.hthr`, 172 and 15 in `arm64isa.hthr`. The reader
knows `zero_extend`, `truncate`, `take_low`, `drop_low`, `sign_extend` and
`concat`, and refuses these ("a term it cannot read"), although at literal
widths each is one of the ones it knows, and the library already has the
equations: `BitVec::resize_zero_extend`, `BitVec::resize_truncate`,
`BitVec::resize_self`, `BitVec::sresize_sign_extend`,
`BitVec::widen_bits_take_low`, `BitVec::widen_bits_concat`
(`lib/std/bitvec/bitvec.hthr`, `bitvec_resize.hthr`).

```
import bv_decide; import hol_prelude; import x86isa;   // -L scripts/hol-import/heather -L vendor/sequent-isa
// refused: a term it cannot read
theorem imm8_value(imm: BitVec(8)): sq_imm_value(1, sq_le_word([imm])) = imm.sign_extend(56) { by bv_decide() }
// the same claim in the reader's words: checks
theorem imm8_readable(imm: u8):
    (imm.zero_extend(56) | ((0: u64) << 8)).truncate(8, 56).sign_extend(56) = imm.sign_extend(56) { by bv_decide() }
```

Wanted: the reader maps `widen_bits(w, n, x, s)` with literal `w` and `n`
(and `resize`, `sresize` through it) to `truncate`, the identity, or
`zero_extend`/`sign_extend`, by those lemmas. A width narrowed with a sign
bit set (`widen_bits(w, n, x, True)` with `w < n`) is still a truncation.

## 2. Drop a mask of all ones before blasting

The generated executor computes on 64-bit words under `sq_size_mask(sz)`,
so a 64-bit rule reads `((a & m) + (b & m)) & m` with `m = 2^64 - 1`.

```
theorem unmask(a, b: u64): ((a & 18446744073709551615) + (b & 18446744073709551615)) & 18446744073709551615 = a + b { by bv_decide() }
```

checks, but takes about sixteen seconds and 35 million kernel steps, where
`add_comm` at the same width is closed by the normalizer without the
solver. `x & ones = x` (and `x | 0`, `x & 0`, `x ^ 0`) as cases of
`BVExpr::norm` would leave `a + b = a + b`. [[bv-decide-normalize]]'s log
lists masks under "Not yet".

A mask narrower than the word (`& 0xFFFFFFFF` at 64 bits) is the 32-bit
case of the same rules and wants to become `truncate` then `zero_extend`,
so that a 32-bit rule states what the instruction does to the low half
and that it clears the high half.
