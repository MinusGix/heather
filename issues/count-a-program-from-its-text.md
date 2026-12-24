---
title: Heather writes the function that counts, from the text of a program
status: open
labels: [elaborator,library,feature]
area: language
created: 2026-12-24
updated: 2026-12-24
---

How often does `merge_sort` compare? One writes a second function with the same branches, which gives the number in place of the list, and proves a bound for it:

```heather
fn merge<A, K: Compare>(key: A → K, xs, ys: List<A>) → List<A> decreases len(xs) + len(ys) {
    match (xs, ys) {
        (Nil, _) => ys,
        (_, Nil) => xs,
        (Cons(x, more), Cons(y, rest)) => if key(x) <= key(y) { [x, ..merge(key, more, ys)] } else { [y, ..merge(key, xs, rest)] },
    }
}

fn merge::comparisons<A, K: Compare>(key: A → K, xs, ys: List<A>) → ℕ decreases len(xs) + len(ys) {
    match (xs, ys) {
        (Nil, _) => 0,
        (_, Nil) => 0,
        (Cons(x, more), Cons(y, rest)) => 1 + if key(x) <= key(y) { merge::comparisons(key, more, ys) } else { merge::comparisons(key, xs, rest) },
    }
}
```

The second one is copied by hand, and a forgotten `1 +` goes unnoticed: no theorem connects a function and its work ([why](../docs/library/cost-design.md#1-the-problem)). Heather should write it. The syntax is open, for example:

```heather
count merge_sort { K.le } as comparisons;
```

## What it makes

1. `merge_sort::comparisons` and, since `merge_sort` calls `merge`, `merge::comparisons`.
2. `merge_sort::counted`: the text of the program once more, with a number that goes along and grows by 1 at each comparison.
3. The theorem `merge_sort::counted(key, xs) = (merge_sort(key, xs), merge_sort::comparisons(key, xs))`.

So the version that counts gives the same list. What is left to believe is that the `1 +` stands at each comparison, and one can read that.

**All three exist, written by hand:** [merge_sort.hthr](../lib/std/cost/merge_sort.hthr) has the first, and [counted.hthr](../examples/loops-sketch/counted.hthr) the others. The proofs are mechanical: open the functions, take the step of each `if`, use the theorem for each call, and `Refl()`.

## To decide

- **What can be counted.** The operation of a class at a type (`<=` of `K`), calls of a function by name, or each call of the function itself.
- **An `if` with `&&`** compares the second only if the first says yes.
- **Loops.** `f::loop` is counted with `Loop::work` and a price for a round. The price is what the body counts.
- **`let`** computes its value once, however often it is used. So the number has to be added where the `let` stands.

Isabelle's `time_fun` does the first of the three, for calls of functions.

## Done when

`merge_sort` in `lib/std/cost` has its count from its text, and `merge_sort_comparisons` stays as it is.
