---
title: Prove how many cache lines a routine touches
status: open
labels: [native, perf, proofs, lost-in-cutover]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Someone picks a data structure because it touches little memory. They want that as a theorem about the code: "a search
in this tree reads at most one cache line for each level", or "a lookup that is found in the first group reads two lines".

The previous library had about 3,300 lines on this, and nothing like it is on master:

- how many different 64-byte lines a list of accesses touches, and how often a cache of `k` lines that drops the one
  used longest ago misses. A larger cache of this kind never misses more. If the lines fit, each misses once (`perf_trace.hthr`)
- bounds for the search in a B-tree (one line a level), Fenwick's sums (`log2 n + 1` lines), a sorted array in Eytzinger's
  order (`d - 2` lines for `d` steps), Swiss and Robin Hood tables, sparse sets and trees of bits

**What it didn't have.** Each bound was about a list of addresses that somebody wrote down next to the function
(`sparse_has_trace`, `eytzinger_indices`). No theorem said that the compiled function touches these addresses. Only code
without loops and calls had that (`bytes_level_trace.hthr`). `speculative_mlp_proofs.hthr` compares two formulas for time
with numbers measured on one processor. That one needn't come back.

## What should happen

1. **The accesses of a run, from the machine.** Each step in `lib/x86/Thread/Act.hthr` already lists the bytes that it reads and writes
   as things it needs. Collected over a run, this gives the addresses in order. [[native-constant-time]] needs
   the same list, to say that it is the same for every secret. So build it once, for both.
2. **The arithmetic** of lines and of the cache, back from the old library. It is about lists of numbers and stands alone.
3. **One example all the way:** the compiled `sum` reads at most `n / 64 + 2` lines for `n` bytes. Then a search.

## Done when

`sum` in `lib/native/examples` has this theorem about its bytes, and a search in a sorted array has a bound on its lines.

## Worth reusing

`git show legacy-final-2026-12:lib/native/perf/perf_trace.hthr` first, then `ds_cache_proofs.hthr`,
`eytzinger_cache_proofs.hthr` and `sparse_cache_proofs.hthr` beside it.
[The design](../docs/native/performance-models-design.md) has the layers (§2, §7). [[cost-aware-semantics]] asks the same of counting steps,
and [[machine-code-speed-tools]] measures.
