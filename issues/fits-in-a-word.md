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

## What there is since 2026-12-24

`Fits<N>(n)` comes with `import std::word;`. `N` is any kind of number: `u8` to `u64`, where it is `n < 2 ^ 64` and the like, and ℕ, where it always holds. The kinds are instances of a class,
`Natural<N>` ([natural.hthr](../lib/std/num/natural.hthr)), which took the place of `SubNat` and `NatArith` from the old library.

- `omega` and `ground` see through it on words, in hypotheses and goals, as fast as with the limit written out. On words the two are the same by computing, so a proof of one is a proof of the other.
- `omega` also knows what `+`, `-`, `*`, `/` and `%` are for any `N`, as long as the result fits.
- **For an open `N`** `omega` doesn't take `Fits<N>(n)` apart, since that made proofs on words slower ([[omega-takes-the-general-rule-first]]). Three theorems do it: `N.whole(h)` says `(N.of(n)).toNat() = n`, `N.fits_itself(x)` and `N.fits_less(h, le)`.
- As a precondition of a compiled program it is like the limit written out: `Fits<u8>(x.toNat())` is tested at each call, and `Fits<u64>(len(xs))` costs nothing, since a list in memory is never longer.
- [words.hthr](../crates/k1-cli/tests/words.hthr) has an example of each.

These say it: both versions of `checksum`, `sum`, `count_bits`, `merge` and `levenshtein` in `bench/`, `std::text::edit_row`, and an example. The compiled programs are the same, byte for byte.

**The gap in `(BitVec::ofNat(n): u64).toNat() = n`** had another cause: [[omega-and-a-word-with-its-type]].

## What is left

- **The other places**, with the spelling pass. In `lib/std/data/lanes` the new name changes which parameters a loop takes, and proofs write those out ([[loop-takes-every-parameter]]). `lib/native` belongs to others.
- **A number becomes a word only with a proof.** `let n: u64 := ↑(xs.len())` isn't there. `BitVec::ofNat(len(xs))` still cuts off without a word.
- **Lists in memory** could bring the proof along. For the test at the border of a program that is so already.
- **The old structures can go**: `lib/std/num/bounded.hthr` and `bounded_int.hthr`, with their `fits`. Nothing builds on them, but the examples in `lib/std/num.hthr` and tests in `crates/k1-corpus` name them.
- `omega` and [equality of two `N`](omega-equality-in-any-kind-of-number.md).

## Done when

The places use the name, and the two `fits` from before are gone.
