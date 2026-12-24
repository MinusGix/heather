---
title: The small kernel evaluates a term in order to compare it with itself
status: closed
labels: [kernel,performance]
area: kernel
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

This is behind most of the proofs of `lib/std` that the small kernel doesn't finish. When it runs out of steps, it is usually comparing a term with itself, spelled the same on both sides. It evaluates both, and one of
the things inside is a number in a word, a `*`, or a loop. Of 1093 such proofs whose last comparisons I printed, 664 are of this kind, and 234 of the 363 in the heap and its hash table.

The kernel already looks for equal spellings (`same_argument` in `crates/k1/src/check.rs`). But the look has three gaps:

1. It happens for the arguments of a call, and not for types or for terms that are compared as a whole.
2. It gives up at `Succ`, pairs, projections, equations and recursors. `a < b` is `Succ(a) <= b`, so it gives up at each `<`.
3. It gives up after 32 nodes.

## The change

It fills the three gaps, and adds no rule: a term is equal to itself, and the kernel uses that today. It has 20 lines more and 24 less, since the look is in one place then.

Measured on master 888c01e0d with `claude/next` of 24 December, all of `the_rest_of_std` (22,243 declarations with what they import), 5 million steps for each. "Rests on one" are those that need an unfinished one.

| Small kernel | Unfinished | Of them, heap and its hash table | Rests on one | Time |
| --- | --- | --- | --- | --- |
| today | 1109 | 377 | 720 | 298 s |
| **with this change** | **579** | **191** | **652** | **114 s** |
| with the exception of [question 101](../docs/questions.md) alone | 722 | 249 | 700 | 209 s |
| with both, and the next section | 439 | 120 | 674 | 100 s |

Three proofs finish without the change and not with it: `Nat::hash_eq`, `Utf8::decode_chars_eq` and `Utf8::decode_chars#agrees`. They aren't harder than before. When a *definition* doesn't
finish, `heather replay` goes on with it as an axiom, so nothing after it can open it. That is so for `Nat::hash#step` and `Utf8::decode_char` without the change, and the three proofs compared them unopened. With
the change the two definitions finish and are opened. With every definition opened, the three don't finish in 100 million steps, neither with the change nor without it.

## Is it right?

Yes, as far as I could find out. What I read and tried is in the log, and the tests are in `crates/k1/src/tests.rs`. [Trust in Heather](../docs/trust-base.md#the-shortcut-in-the-small-kernel) says what one has to trust.

## Three examples

None of them finishes in 5 million steps today. With the change each needs less than 200 thousand.

```heather
// 1. The types are the same, and `64 * r` in them is opened, bit after bit.
theorem rows_small(count, r: u64, some: 1 <= count.toNat(), fits: (512 * count).toNat() = 512 * count.toNat(), low: r.toNat() <= count.toNat()): (64 * r).toNat() = 64 * r.toNat() { by omega }

// 2. `b >> 9 < count` on words is `Succ((b >> 9).toNat()) <= count.toNat()`. The `Succ(…)` is compared with itself.
theorem in_memory(b, count: u64, low: b >> 9 < count): b.toNat() < 512 * count.toNat() { by omega }

// 3. The same with a number.
theorem in_page(b: u64, page: Nat, low: (b >> 9).toNat() < page): b.toNat() < 512 * page { by omega }
```

A larger one is `State::take` in [state.hthr](../lib/std/memory/heap/state.hthr): a loop over 512 places is compared with itself, round after round.

## What is left then

[[small-kernel-evaluates-calls-before-it-compares-them]], and numbers in words: [[small-kernel-doubles-its-work-with-each-bit]]. [[small-kernel-opens-structures-first]] is the same for structures.

## Log

- 2026-12-24: First written about `Succ` alone. One line for it takes the unfinished ones in `std/memory` and what it imports from 471 to 372. Looking at types too: 356. All kinds of terms: 342. 4096 nodes in place of 32: 208.
- 2026-12-24: Review by the kernel session.
  - Read: `equal`, `term` and `rigid` only get two terms that were typed before, in the one context that the checker has at that moment, with the same universes. So the same text is the same term with the same type.
  - 600,000 damaged declarations of `std`, each with one part changed, by both kernels: no contradiction. The change accepts 27 that the kernel without it doesn't finish in 200 thousand steps. It accepts 26 of them with more steps, and the fast kernel and the checker in Lean accept the last one.
  - Every single mistake that I made on purpose in `same` (21 of them, such as leaving out the third part of an equation) fails one of the new tests. The tests that `crates/k1` had before notice 3 of the 21.
  - Two numbers with the same hash take 5 seconds to find. So the hash doesn't protect from a mistake in the comparison.
  - On `claude/next` e05823856, the list in [unfinished](../crates/k1-cli/tests/unfinished/README.md) goes from 1158 names to 611 for `std`, and from 31 to 14 for `cost`. The three from above are the only new ones.
  - The growth test: `omega` no longer grows too fast. `signs of quotients` had reached the limit of 10 million steps, which hid that twice the size takes 6 times the steps. It takes 2.4 million now.
  - Of the 84 declarations of `std` that neither this kernel nor the checker in Lean finishes, 83 are left at 20 million steps, with the change and without it, if every definition is opened. They compute.
- 2026-12-24: More tests, since Minus asked for it to be tested well.
  - `scripts/kernel-damage` compares the kernel with and without the change on damage at the places that are easy to forget: universes, variables under binders, the type of a `λ`, motives, parts of equations, proofs in bars, pairs and arguments. 263,935 damaged declarations of `std`, no contradiction. 2,110 are accepted now and were too slow before. With 100 times the steps the kernel without the change accepts 1,713 of them, and the fast kernel accepts the other 397.
  - To see that the script can fail, I gave it a kernel that skips the third part of an equation and ignores the hash. It found 100 contradictions in 8,000 cases.
  - `scripts/kernel-mutants --kind chosen` has the 21 mistakes, for the function as it is now. The tests notice all of them.
  - Terms of 4,095 to 4,098 parts: from 4,097 on the kernel goes the ordinary way, and gives the same answers.
