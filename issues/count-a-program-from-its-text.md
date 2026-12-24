---
title: Heather writes the function that counts, from the text of a program
status: open
labels: [elaborator,library,feature]
area: language
created: 2026-12-24
updated: 2026-12-24
---

How often does `merge_sort` compare? Today a person writes the program a second time, with a number in place of the list (`merge::comparisons` in [merge_sort.hthr](../lib/std/cost/merge_sort.hthr)), and proves a bound for it.

**What goes wrong:** with a `merge` that compares each pair twice and uses both answers, all 255 lines of the file still check, also "at most `n * ⌈log₂ n⌉` comparisons". No theorem can connect a function and its work ([why](../docs/library/counting-design.md#2-first-way-a-compare-that-counts-from-outside)).

**So Heather should write it,** from the program, each time the file is checked:

```heather
count K.le in merge_sort as comparisons;       // makes merge_sort::comparisons and merge::comparisons
count % in gcd as divisions;                   // fn gcd::divisions(a, b: ℕ) → ℕ { if b = 0 { 0 } else { 1 + gcd::divisions(b, a % b) } }
```

[The design](../docs/library/counting-design.md) compares this with three other ways, and has [the rules](../docs/library/counting-design.md#the-rules): what each form of the language counts. The words are open ([question 204](../docs/questions.md)).

## How

`decreases` leaves the body of each such function as `gcd#step`, with the call of itself as a variable, also for other files. `by read` starts from it (`crates/elab-v2-arena/src/tactics/read/native.rs`, `unfolding`). The count goes the same way through the same body and makes an ordinary function. It makes the same calls as the program, so it ends for the
same reason.

1. `if`, `match`, `let`, calls, and the function itself: `merge_sort` and `gcd`.
2. Loops: `Loop::work`, with what a round counts as the price. So "each round of `lower_bound` compares once" is no comment any more.
3. Functions that are handed on, as in `xs.map(f)`. Before that they are refused, if `f` can get to what is counted. Isabelle's [`time_fun`](https://isabelle.in.tum.de/library/HOL/HOL-Library/Time_Manual.html) has this.

To watch out for: `len(xs) < 2` compares numbers and not keys. And `x < y` on a `Compare` opens to a test of `y <= x`, but in the program it is one `<`.

## Done when

- `merge_sort` in `lib/std/cost` has its count from this, and the proofs in the file stay as they are. With a `merge` that compares twice, `merge_comparisons` fails.
- `gcd` from `lib/std/number` gets one from another file.
- For ten programs the count is the number that a lent counter gives (`Callable`), for lists of ten elements.
