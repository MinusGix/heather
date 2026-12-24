---
title: Two equal calls are taken apart down to their bits while an argument of one waits for a hole
status: open
labels: [performance, unification]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`Sha256Blocks::known_there` (`lib/x86/Thread/Programs/Sha256Blocks.hthr`) takes 10.2 million elaborator steps and only 0.07 million of the kernel. A step of its `calc` compares

```
Bytewise::word(m, 32, 4, ?f(?x)) = Quad::word(m, base, i)
```

The right side unfolds to `Bytewise::word(m, 32, 4, base + bv(4 * i, 64))`, so all that is left to say is `?f(?x) = base + …`. That can't be solved before `?x` is known. The comparison by arguments therefore doesn't count as a success (`agree_by_arguments` in `crates/elab-v2-arena/src/calls.rs`), and both words are unfolded: to the list of their bytes, to a `foldr`, and to single bits, with the same open argument in each.

## What was tried

- Taking the arguments as the answer in more cases, although holes stay open: lib/x86 took 110 million steps more and 10 million fewer.
- A hole that must wait no longer computes the other side, and takes a call as it is written (`compare_heads` in `solve.rs`). That is in, and removed the same cost where the hole is a whole side.

## What could work

Let `?f(?x) = base + …` wait on its own, and take the call apart only if it is still open at the end. The difference from the first trial is that nothing is assumed: if the equation turns out wrong, the words are compared as today.

See also [[block-values-under-binders]], the other shape whose cost has one cause.

## Done when

`known_there` takes less than a million steps, and lib/std, lib/x86 and lib/native don't take more in total.
