---
title: "std: canonical `Monoid`/`Default` instances for `BitVec`/`SInt` and `NatArith` loop-step helpers in `bounded.hthr`"
status: closed
labels: [library,classes,bitvec,ergonomics]
area: heather-in-heather
created: 2026-12-14
updated: 2026-12-14
---

Writing polymorphic `owned fn`s over `Monoid<T>(op)`, `Cmp<T> + Default<T>`, and
`NatArith<N>` currently requires repeating ~40 lines of local boilerplate per
file (duplicated across `lib/_tests/lang/ownership/owned_poly_tests.hthr` and
`lib/native/data/poly_data_native.hthr`):

1. **Missing canonical stdlib instances:**
   - `instance(n: Nat) Default<BitVec(n)> { default := BitVec::zero() }`
   - `instance(n: Nat) Default<SInt(n)> { default := SInt::zero() }`
   - `instance(n: Nat) Monoid<BitVec(n)>(BitVec::add)` (and `CommMonoid` /
     `BitVec::bxor` where appropriate) in `lib/std/bitvec/bitvec_ring.hthr`
   - `instance(n: Nat) Monoid<SInt(n)>(SInt::add)` (plus `Equivalence`/`Respects2`)
     in `lib/std/bitvec/sint.hthr`
   - `u64_min` / `BitVec::umin` + `Monoid<BitVec(n)>(BitVec::umin)` (unit
     `BitVec::all_ones()`), and signed `SInt::min` / `SInt::max`
2. **Verbose `NatArith<N>` `while`-loop boilerplate:**
   In `owned_poly_tests.hthr` (`poly_count_le`), incrementing a generic index
   `i: N` inside `while i.to_nat() < n.to_nat() decreases n.to_nat() - i.to_nat()`
   required local `inc_below`, `inc_below_to_nat`, `inc_if_lt`,
   `inc_if_lt_to_nat`, and `inc_if_lt_dec_or_done` helpers. Putting these
   directly in `lib/std/num/bounded.hthr` (and signed equivalents in
   `bounded_int.hthr`) makes generic bounded-index loops one-liners.

## Done when

- [x] The canonical `Default` and `Monoid` (`CommMonoid`) instances live in
  `lib/std/bitvec/` (`Default<BitVec(n)>` and `BitVec::umin` in `bitvec.hthr`;
  `CommMonoid<BitVec(n)>(BitVec::add)` and `CommMonoid<BitVec(n)>(BitVec::umin)`
  in `bitvec_ring.hthr`; `Default<SInt(n)>` and
  `CommMonoid<SInt(n)>(SInt::add)` in `sint.hthr`; checked zero-axiom with no
  instance ambiguity against existing stdlib tests).
- [x] `NatArith` exposes `inc_below` / `inc_below_to_nat` / `inc_if_lt` /
  `inc_if_lt_to_nat` / `inc_if_lt_dec_or_done` in `lib/std/num/bounded.hthr`.
- [x] `owned_poly_tests.hthr` and `poly_data_native.hthr` delete their local
  copies and import the stdlib instances directly.
- [x] `docs/proof-guide.md` §7 quick index updated to mention them.

## Related

- `lib/std/num/bounded.hthr`, `lib/std/num/bounded_int.hthr`
- `lib/std/bitvec/bitvec_ring.hthr`, `lib/std/bitvec/sint.hthr`
- `lib/_tests/lang/ownership/owned_poly_tests.hthr`
- `lib/native/data/poly_data_native.hthr`
- [[bounded-nat-and-int-classes]]
