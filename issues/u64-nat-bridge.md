---
title: u64 ↔ Nat arithmetic needs manual toNat bridges (shifts, packed fields, len_u64, U64_MOD)
status: closed
labels: [proofs,bitvec,tactics]
area: tactics
created: 2026-12-07
updated: 2026-12-07
---

Found writing `lib/std/data/swiss_table.hthr`: its group/lane arithmetic
carries ~470 manual `.toNat()` calls and a block of glue theorems
(`group_slot_toNat`, `slot_div8_mod8`, `u64_pos_of_ne_zero`,
`u64_ne_zero_of_pos`, `u64_sub_one_toNat`, …), each a few lines of
`BitVec::toNat_shift_left` / `toNat_add_of_lt` / `U64_MOD_pow()` plumbing,
because neither `bv_omega` nor `cs_grind` read the word operations a packed
table index is written in.

## What was missing

- `bv_omega` had no reading of `x << k`, of `(g << k) | lane`, or of a
  goal `x ≠ y` at a word; `U64_MOD` (and the other `bitvec_bounds`
  constants) and `n.fits(w)` were atoms to `omega`, so a bound written
  against them bounded nothing; `xs.len_u64()` with no fit on the length was
  refused (its `ofNat` fit failed and the retry kept no atom).
- `cs_grind`'s `bv_mod` only added ranges and lemma names; it could not call
  `bv_omega`.

## What landed

- `bitvec_shift_nat`: `toNat_bor_add_band` (`x | y` plus `x & y` is `x + y`),
  `band_low_mask_of_lt`, `toNat_shift_left_band_low_mask`, and
  `toNat_shift_left_bor` / `_or` (`(a << k) | b` adds when `b < 2^k`).
- `bv_omega` (`crates/elab/src/bv_omega.rs`):
  - `x << k` at a literal width: a leaf with `toNat = (toNat(x) * 2^k) % 2^w`
    (`shift_left_value`), so no side condition; a bound rules the wrap out.
  - `(a << k) | b`: the disjunction `2^k <= toNat(b) ∨ toNat = toNat(a << k) + toNat(b)`
    (`packed_value`), split by `omega` only where needed.
  - A value word kept as an atom (`len_u64(xs)`) is read through its wrap
    `c % 2^w` (`value_wrap`), and the retry now keeps such words.
  - Facts `n.fits(w)` / `x.fits(w)` restated as `n < 2^w`; `U8..U64_MOD`/`_MAX`
    equated to their values where the goal or a fact mentions them
    (`width_bridges`); a goal `n.fits(w)` proved as `n < 2^w`.
  - A goal `a ≠ b` at a word proved from `toNat(a) ≠ toNat(b)` (`bitvec_omega::word_ne`).
- Tactic request `BvArith(goal, facts)` (`bv_arith_at`), the `bv_omega`
  twin of `Arith`; `solver_bv`'s `bv_mod` tries it once per goal over words
  (or a `False` goal with words in scope), so `by cs_grind()` closes these
  goals.
- Probes: `lib/_tests/std/tactic/u64_nat_bridge_tests.hthr`.

## Left

- `lane | (g << k)` (shift on the right) and a general `x | y` with no
  shift are still leaves (range only).
- The SwissTable helpers themselves are left for the round that refactors
  `swiss_table.hthr` (Tactic Upgrade 1): each is now a `{ bv_omega }`
  one-liner (measured in this issue's log).
