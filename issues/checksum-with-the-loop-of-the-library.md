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

`checksum` in the race is this now, and the loop written by hand is next to it as [`checksum_by_hand`](../bench/programs/checksum_by_hand/checksum_by_hand.hthr).

## What the compiler lacks

- *Done:* `Lanes::each_by` with a map that changes nothing. The lanes stay as they are.
- `Lanes::fold_list`: it counts rounds with `len(xs) / 16` in ℕ, and isn't read. The reader can take `each_by` for it, since a list in memory has a length that fits.

## Where it should end

One writes the plain loop, or `xs.sum()`, and the library says once that lanes give the same (a rule on whole functions, which Minus agreed to). Then `checksum` as a program of its own isn't needed. The race keeps the loop written by hand, to compare.

## The proof of the loop written by hand

Done. It goes in the order of the program, with `Loop::keeps` for each loop, and the statement is `checksum(xs) = ∑ x ∈ xs, x`. No laws are named: [`Lanes::sum_next`](../lib/std/data/lanes/sum.hthr) and [`List::sum_next`](../lib/std/data/list/sum_loop.hthr) are about `+`, and the type says which laws that needs. They take the place of `CommMonoid::left`, `take_one`, `take_lanes` and `none_left`, which nothing else used.

`inst laws` alone wouldn't have done it. The three theorems would have to find out from the goal which operation is meant, and `+`, `&` and `|` on words all have such laws ("two instances fit here, `BitVec::add_monoid` and `BitVec::and_monoid`"). [total.hthr](../lib/std/data/list/total.hthr) keeps its `laws` as an argument for the same reason: in `total(laws, xs)` nothing else says what the operation is.

What still stands between this proof and one line for each round:

- `<u32>`: [[inferred-word-type-is-a-type-mismatch]].
- `have step: (now.snd + 16).toNat() = …`, although `omega` could find it: [[goal-is-a-field-of-a-known-instance]].
- `Q = …` for the first loop, which says its claim twice: [[lambda-is-checked-before-the-instance-that-gives-its-type]].
- `now.fst` for `now.totals`: [[tuples-with-names]].

## Done when

`checksum` is written with the library's loop and is as fast as now, and no proof in `lib/std/data/lanes` or `bench/` names an instance that Heather can find.

## Log

- 2026-12-24: checksum in the race is the one line with Lanes::each_by, and its proof is one line. It takes 0.99 instructions for a word, and the loop by hand 0.91. With nothing else running that is 0.17 and 0.16 cycles in the first cache, and 0.24 and 0.25 in the second. Left: Lanes::fold_list, and the four small things in the proof by hand.
