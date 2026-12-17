---
title: bv_decide over generated ISA terms: read resize/sresize/widen_bits, drop a full mask
status: closed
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

## Log

- 2026-12-17: Both parts implemented, in `lib/std/tactic/bv_decide.hthr` and `lib/std/tactic/bv_normalize.hthr`.

  1. The reader reads `widen_bits(w, n, x, s)`, `x.resize(w)` and `x.sresize(w)` at numeral widths as nodes it already had: no wider than `n`, the slice `BFrom(x, n, 0)` whatever `s` is (a truncation, or the identity); wider, the same slice when `s` is `False` (zero extension) or `BSext(x, n)` when `s` is `x`'s sign bit (`sresize`). No new reflected node and no rewriting step: like `truncate` and `zero_extend`, each meets the call under conversion at the read-back. `resize`/`sresize` are read directly, not unfolded, so the opaque first reading does not take them as atoms. Refused with a reason: a widening filled with any other Boolean (`a widening whose new bits are neither False nor the word's sign bit`), and a width that is not a numeral.
  2. `BVExpr::norm` takes the width it is read at (a slice's operand at its own), so `AC::is_unit` can see that `2^n - 1` is all ones at width `n`: `x & ones` is dropped (`AC::is_unit_ok`), and `x & 0` takes the chain to `0` (`AC::and_merge`, `AC::and_zero_absorbs`); `x | 0` and `x bxor 0` were already units. The all-ones test reads written-out numerals at 8/16/32/64 bits (`AC::ones_at`, proved equal to `2^n - 1`): computing the power at every test cost up to ~12% more kernel steps on mask-heavy claims, since the clauses are recomputed for each refutation piece.

  Verified with the main checkout's binary (no Rust built, `scripts/test` not run): `lib/_tests/std/tactic/bv_decide_tests.hthr` (new claims for every shape, the imm8 decode in the reader's words, two refusals, `unmask`), `bv_normalize_tests.hthr` (mask rules by `refl`, at 4, 8, 16 and 64 bits). The acceptance probes over `x86isa` all check: `imm8_value` and `imm32_value` (were refused), `unmask` (was ~35M kernel steps on its own, now ~30k, closed by the normalizer), `x.band(sq_size_mask(SqS64)) = x`, and `x.band(sq_size_mask(SqS32)) = x.truncate(32, 32).zero_extend(32)` (through the solver). Every library and example file that uses `bv_decide` checks with the same verdict as before; per-declaration kernel steps of the existing `bv_decide_tests` claims moved by under 3% except one refutation test (+6%).

  Not done: the stretch, a mask narrower than the word (`x & 0xFFFFFFFF` at 64 bits) normalized to truncate-then-zero-extend; such a mask still goes to the solver (cheaply; the SqS32 probe checks). A general Boolean fill bit for a widening is not read either.
- 2026-12-17: Verification of the change, which this log said had not been through `scripts/test`. `scripts/test --pr` on the branch: 4842 passed, 20 failed, every failure also present with the library at its pre-change contents or in modules that cannot import the two tactics ([[master-pr-lane-red-1b52f37]]). Since that lane replays stale images of unchanged modules, the 58 library modules whose import closure reaches `bv_decide` or `bv_normalize` were also checked from source with an empty cache: 56 ok; the two refused are refused for reasons the change cannot reach (one identically on the pre-change tactic files, one inside imports that do not see them; same issue's log). Of the eight `examples/` modules in that closure, seven check; `examples/owned-native/refinement.hthr` is refused at line 60 (a type mismatch at `choose(p, cost).correct.left`), from source with no cache, and identically with the two tactic files at their pre-change contents.
