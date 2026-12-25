---
title: The compiler doesn't see what a loop keeps
status: open
labels: [native,performance]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-25
updated: 2026-12-25
---

Heather finds by itself what a loop keeps, where a proof needs it. The claim is a part of the loop's state, and `by read` leaves it out of the program. So the optimizer doesn't know it. Before, the same claim stood in the test of the loop, and [holding.hthr](../lib/native/optimize/holding.hthr) guessed from the tests what holds in each round.

```heather
let mut j = i * i;
while i < n - j {          // Heather keeps `1 < i` and `j < n`, so `a[j]` is in range
    a[j] := 1;
    j := j + i;
}
```

With `while j < n && i < n - j` the inner loop is one comparison, `j < n - i`, and `n - i` is computed once. Without `j < n` the compiler can't know that `n - j` doesn't wrap around, and computes it in each round: two instructions more, `mov` and `sub`. (`heather build bench/programs/sieve/sieve.hthr --export sieve --obj sieve.o`, compared with `objdump` on 2026-12-25.)

Of the eight programs in `bench/programs` that had such tests, this is the only one that gets worse. `lower_bound`, `heapsort` and `kruskal_lists` have the same code as before, and `quicksort`, `insertion_sort`, `levenshtein` and `add_big_to` are shorter. So the sieve keeps the test `j < n`, and the examples `both_ends` and `mark_every` in `lib/native/examples/loops.hthr` keep theirs, since they are there to show what the optimizer does with one.

## What could be done

The type of the state says what is kept: `Loop::KeptState(λ now => 1 < i ∧ now.j < n)`. The guesses of `holding.hthr` can't be wrong, only useless. So the reader could hand over these claims as more tests to guess, without a proof about them. It has to find the class of `j < n` in the graph, or put it there.

## Done when

`bench/programs/sieve` has no `j < n` in its test, and its inner loop is as short as now.
