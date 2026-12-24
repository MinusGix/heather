---
title: "`Fits<u64>(n)`, one name for \"this number fits in a word\""
status: open
labels: [library, naming, ergonomics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

Minus, 2026-12-24, about `fits: len(xs) < 2 ^ 64` in [checksum](../bench/programs/checksum/checksum.hthr): "we should consider have that be a standard proposition for fitting in a 64 bit uint, etc."

The limit is written out 175 times in 54 files of `lib/`, `bench/` and `examples/`, as `< pow(2, 64)` or `< 2 ^ 64`.

```heather
theorem checksum_adds(xs: List<u32>, fits: len(xs) < 2 ^ 64): …      // today
theorem checksum_adds(xs: List<u32>, fits: Fits<u64>(xs.len())): …   // proposed
```

- `Fits<W>(n)` is `n < 2 ^ W.bits`, so `omega` sees through it, and it works for `u8` to `u64` and for lanes.
- **A number becomes a word only with it.** `let n: u64 := ↑(xs.len())` finds the proof in scope. Today `BitVec::ofNat(len(xs))` cuts off what is too large, and says nothing.
- **For what lies in memory it is always true:** a list that a compiled program gets has an address and a length in a word. So a type for such lists could bring the proof along, and no program would ask for it.

## What came over from the old library

Half of it. There, `n.fits(w)` was used 257 times, and a class `SubNat<N>` had `fits` for `Nat`, words and `Fin(n)`, with `NatArith<N>` for sums and products that fit (`git show legacy-final-2026-12:lib/std/num/bounded.hthr`, [[bounded-nat-and-int-classes]]). So one algorithm could be written for `N`: on `Nat` nothing is ever too large.

Today:

- `fits(x, w)` is in `lib/std/data/bitvec/bounds.hthr` and hardly used. `omega` sees through it to `i < 2 ^ 64`, but not in `(BitVec::ofNat(n): u64).toNat() = n`, which it proves from `n < 2 ^ 64`.
- `lib/std/num/bounded.hthr` has another `fits`, so the bare name is ambiguous. Its `SubNat` and `NatArith` are plain structures without instances, and nothing imports them.

Minus thinks of algorithms over any kind of number for the costs as well (question 195): "then they at least get `Nat` as the idealized consideration".

## Done when

The name exists, `omega` and `ground` know it, and the 175 places use it. It goes with the spelling pass.
