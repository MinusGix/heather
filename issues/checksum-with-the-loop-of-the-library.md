---
title: "`checksum` with the loop of the library: one line, and one line of proof"
status: open
labels: [native-codegen, library, ergonomics]
area: heather-in-heather
milestone: nc-reader
created: 2026-12-24
updated: 2026-12-24
---

Minus, 2026-12-24, about [checksum](../bench/programs/checksum/checksum.hthr): "The proof feels overly complex and indirect, should take some lessons from the cat code. the `let laws: CommMonoid` ... why does that have to be defined at all, etc. Wonky. The actual checksum function is fine, might be good to make it more idiomatic but unsure on best way while keeping lanes benefit."

The library has this loop, for every operation and every number of lanes, with its proof. This checks today, without axioms:

```heather
fn checksum(xs: List<u32>, fits: len(xs) < pow(2, 64)) → u32 { Lanes::each_by(16, by omega, λ a b => a + b, 0, λ x => x, xs, 0, fits) }

theorem checksum_is_the_loop(xs: List<u32>, fits: len(xs) < pow(2, 64)): checksum(xs, fits) = one_by_one(xs) {
    flip(Loop::each_in_lanes(16, by omega, xs, 0, fits))
}
```

`Lanes::fold_list` with `Lanes::fold_list_same` is the same without `fits`.

## What the compiler lacks

- `Lanes::each_by`: "`read` can't make code for `|x: u32| x`: no instruction does this with all lanes at once". It needs none: the lanes stay as they are.
- `Lanes::fold_list`: it counts rounds with `len(xs) / 16` in ℕ. The reader can take `each_by` for it, since a list in memory has a length that fits.

## Where it should end

One writes the plain loop, or `xs.sum()`, and the library says once that lanes give the same (a rule on whole functions, which Minus agreed to). Then `checksum` as a program of its own isn't needed. The race keeps the loop written by hand, to compare.

## The laws

`let laws: CommMonoid<u32>(λ a b => a + b) := BitVec::add_monoid` is there only because `CommMonoid::left`, `take_one` and `take_lanes` in [left.hthr](../lib/std/data/lanes/left.hthr) take the laws as an ordinary argument. With `inst laws` in the head of that namespace Heather finds them, also for `λ a b => a + b` (tried).

## Done when

`checksum` is written with the library's loop and is as fast as now, no proof in `lib/std/data/lanes` or `bench/` names an instance that Heather can find, and the proofs of loops written by hand go in the order of the program.
