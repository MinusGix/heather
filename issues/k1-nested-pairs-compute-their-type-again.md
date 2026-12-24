---
title: The kernel computes the type of the rest again for every pair in a nest
status: open
labels: [kernel,performance]
area: kernel
created: 2026-12-24
updated: 2026-12-24
---

A proof that is a long nest of pairs, `(a, (b, (c, …)))`, against a type that a function computes takes a number of kernel steps that is quadratic in its length, if each part of the type takes work.

Each pair in the kernel has its type with it. For the second part of `(a, rest)` the kernel has the type from the outer pair, and `rest` brings its own. They are the same type at two stages of its computation, so both are computed to the end to compare them, and that happens again at the next pair.

It looks as if two things add up, from reading `judge.rs` and from what `scripts/perf why` counts (I haven't tried a change):

- A pair's second type is a function of the first part, and `close` makes a new environment for it. Nothing that was computed under the old one is kept, even if the function ignores its argument, as for every `Pair<A, B>` written as `Sigma(|_: A| B)`.
- One side is a call (`Needing(own, ns, P)`), and the other the recursor in its body applied to `ns`. Only two calls are compared by name, see [[k1-projection-against-a-slice]].

## Where it came up

The proof of a path through machine code is such a nest, with a part for each access to memory. With one load in every four instructions, 32, 64 and 128 instructions took 0.4, 1.4 and 5.3 million kernel steps. All of the rest of the path was run again at each load.

`Path::Asks` (`lib/x86/Thread/Asks.hthr`) avoids it now: it collects what the path needs in a list first, and asks for all of it at the end. So the types that are compared are lists that are written out. The same paths take 0.09, 0.18 and 0.35 million steps.

## Done when

A nest of `n` pairs against a computed type takes a number of steps linear in `n`, with a program for it in `crates/k1-bench/src/lib.rs`.
