---
title: std: `Fits` / `BoundedNat` / `BoundedInt` class hierarchy and `DecEq`/`Cmp` bit-reflection cleanup
status: closed
labels: [library,classes,bitvec,ergonomics,feature]
area: heather-in-heather
created: 2026-12-07
updated: 2026-12-07
---

Data structures like `SwissTable`, `RingBuffer`, `SlotMap`, and `SparseSet`
currently hardcode `u64` indices/counters and scatter manual overflow bounds
(`16 * 2^m < U64_MOD`) through every helper. Parameterizing containers over a
unified index/counter carrier that covers `Nat` (unbounded) and `BitVec(w)`
(`u8`..`u128`) — and a signed counterpart for `Int` and `SInt(w)` — gives an
abstract `Nat` model for free without scattering bit-width assumptions (`w >= 5`)
across helper functions.

## Layered class design

1. **Avoid duplicating `DecEq`/`Cmp` with separate `EqBit`/`OrdBit` classes:**
   `Decide<P>` (`lib/std/core/bool.hthr:94`) already solves proof-relevant
   decidability cleanly by carrying `bit: Bool` + `reflects: Reflects(P, bit)`
   (so `if h: P` branches on `bit` directly in native code while still supplying
   evidence `h` via `reflects`, and `dec: P ∨ ¬P` derives directly from
   `bit` + `reflects`).
   `DecEq<A>` (`lib/std/core/logic.hthr:271`) and `Cmp<A>`
   (`lib/std/algebra/algebra.hthr:127`) predate that pattern and currently
   expose only `P ∨ ¬P` sum decisions. Unifying `DecEq<A>` and `Cmp<A>` onto
   `Decide`'s `bit` + `reflects` model (deriving `eq_dec`/`le_dec` rather than
   creating parallel `EqBit`/`OrdBit` classes) eliminates the duplication and
   gives every generic structure zero-overhead Boolean comparisons.
2. **Value embeddings (`ToNat` / `ToInt`, aligned with `Cast`):**
   - `ToNat<A>` (`to_nat(self x: A) → Nat`), registering `Cast<A, Nat>` for
     explicit lossless `↑x : Nat`.
   - `ToInt<A>` (`to_int(self x: A) → Int`), registering `Cast<A, Int>` for
     explicit lossless `↑x : Int`.
3. **Representability (`FitsNat` / `FitsInt`):**
   - `FitsNat<N> extends ToNat<N>`: `fits(n: Nat) → Type`, `fits_self`,
     downward-closed `fits_mono(a <= b → fits(b) → fits(a))`,
     `of_nat(n, ok: ∥fits(n)∥ := infer)`, `to_nat_of_nat`, `to_nat_inj`.
     At `N = Nat`, `fits := λ _ => True`, so every `∥fits(...)∥` collapses
     silently via `:= infer`. At `N = BitVec(w)`, `fits := λ n => n.fits(w)`,
     discharged from a container's single boundary invariant `Fits(max_needed)`.
   - `FitsInt<Z> extends ToInt<Z>`: signed counterpart where `fits` is convex
     (`fits_between: a <= x <= b → fits(a) → fits(b) → fits(x)`), covering
     `Int` and `SInt(8..64)` (handling two's-complement asymmetry cleanly).
4. **Checked arithmetic (`BoundedNat` / `BoundedInt`) + optional bit-indexing:**
   - `BoundedNat<N> extends FitsNat<N>, DecEq<N>, Cmp<N>`: `add_fit`,
     `sub_fit`, `mul_fit` with `to_nat` homomorphism laws.
   - `BoundedInt<Z> extends FitsInt<Z>, DecEq<Z>, Cmp<Z>`: `add_fit`,
     `sub_fit`, `neg_fit`, `mul_fit` with `to_int` homomorphism laws.
   - `Pow2Index<N> extends BoundedNat<N>`: `rem_pow2`, `mul_pow2`, `div_pow2`
     (compiling to `& mask` / `<< k` / `>> k` on `BitVec(w)`, and `%`/`*`/`/`
     on `Nat`). Separate from SIMD group/lane width `G` so index width (`u32`,
     `u64`, `Nat`) composes independently with 64-bit SWAR or 128-bit SIMD
     groups.

## Done when

- `DecEq<A>` and `Cmp<A>` unify cleanly onto `Decide`'s `bit` + `reflects`
  pattern with no parallel `EqBit`/`OrdBit` class duplication.
- `ToNat`/`FitsNat`/`BoundedNat`/`Pow2Index` (with `Nat` and `BitVec(w)`
  instances) and `ToInt`/`FitsInt`/`BoundedInt` (with `Int` and `SInt(w)`
  instances) check zero-axiom and are exercised on a generic container index
  example (instantiated at both `Nat` and `u64`).

## Resolution

Landed with the refined naming and unsigned/signed-middle split:

- `SubRepr<C, M>(to_model)` (`lib/std/num/sub_repr.hthr`): standalone exact
  subobject / partial-retraction class (inverse companion to `View<C, out V>`),
  indexed by `to_model` so one carrier can embed into multiple models.
- `ToNat` / `SubNat` / `NatArith` / `Pow2Index` (`lib/std/num/bounded.hthr`):
  instantiated at `Nat`, `BitVec(w)`, and `Fin(n + 1)` (`Pow2Index` at `Nat`
  and `BitVec(w)`), with `Cast<BitVec(w), Nat>` and `Cast<Fin(n), Nat>`.
- `ToInt` / `SubInt` / `IntArith` / `SignedArith` (`lib/std/num/bounded_int.hthr`):
  `SubInt` and `IntArith` (the unsigned/signed middle: `add_int`, `sub_int`,
  `mul_int`, `clamp`, `<=`) instantiated at all five carriers (`Int`,
  `SInt(k + 1)`, `Nat`, `BitVec(w)`, `Fin(n + 1)`); `SignedArith` (`neg_int`)
  instantiated at `Int` and `SInt(k + 1)`.
- Verified zero-axiom in `lib/_tests/std/num/bounded_tests.hthr`.
