---
title: C can't receive a number together with a list that has changed
status: open
labels: [native,ergonomics]
area: heather-in-heather
milestone: [nc-way-down]
created: 2026-12-24
updated: 2026-12-24
---

A program that changes a list and also has a number to say can't be exported:

```heather
import std::word;
import native::native;
import native::forms;

fn cleared(xs: List<u64>, some: 0 < len(xs)) → Pair<u64, List<u64>> { (xs[0], put_at(xs, 0, 0, some)) }
```

`by read` takes it. `heather build` says "cannot compile cleared: its result takes 3 words, and C can receive two": the number, and the place and the length of the list.

Two programs in [bench](../bench/README.md) need this, `add_big` (the sum and its last carry) and `kruskal` (the chosen roads and how many they are). Both have a second form that
puts the number behind the list, which makes the list one longer and the program harder to read.

## What should happen

- **A list that is an argument's own memory isn't returned.** C passed the place and the length, so it has them. Then `cleared` returns one word, and a function that changes three lists and
  counts something does too. This covers both programs.
- For what is still larger than two words, C has a rule: the caller passes the address for the result (System V, class MEMORY). Between our own routines up to eight words are fine already.

## Done when

`cleared` has a header with `uint64_t cleared(uint64_t *xs, uint64_t xs_length);`, and the first form of `add_big` compiles.
