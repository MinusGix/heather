---
title: What a program doesn't touch stays as it is, down to its system calls
status: open
labels: [effects,proofs,facts]
area: interaction-trees
milestone: [none]
created: 2026-11-08
updated: 2026-12-24
---

"This function only writes to its output, so what another one reads isn't affected." A theorem should say this about a whole program that runs on Linux.

Inside a program the signature says it already. `docs/language/outside-world-design.md` §4 makes each thing a separate value, and a function can only touch what it takes as `&mut`:

```heather
fn greet<O: Write>(out: &mut O) { … }   // can't read anything
```

The reason why separate values are honest is proved in a sketch: `apart_is_enough` and `sent_apart` in `examples/compiler-sketch/world.hthr`. For every program and every outside, also one where each answer depends on everything that happened before, there are separate lists of answers that give the same run. So a terminal that echoes is covered: an echo is one more way to come by an input.

## What is missing

1. These two theorems in the library, beside `Read` and `Write`.
2. The step to real system calls. `main` gets separate values, and the bytes make system calls with descriptors. Which value a call belongs to follows from its descriptor, and one that `open` returned belongs to a path only through the history. The theorem about `main` (§7 there) has to say this.
3. What relates two things: that `cat` has sent on 1 what it received on 0, together with a function that writes only to 2. That is a statement about one value that holds both, or about the order.
4. A fact about the compiled code: which calls with which descriptors it can make. An optimizer needs it to swap two calls ([[effect-independence]]).

## A check against overclaiming

Two things that are one to the outside (a file and its copy under another name, or a terminal's two directions) must not become independent by being two values. The theorem that a write doesn't change what a later read gives must fail for them.

## Done when

`cat` followed by a message on descriptor 2 has a theorem about all three descriptors, down to its system calls.

The text before the move to K1: `git show legacy-final-2026-12:issues/io-footprint-facts.md`.

## From merged issues

- [[world-separable-frame]]: The old plan named one protocol for each resource, such as "0 gives these chunks" and "1 takes everything", and joined them for resources that are apart. `docs/language/effects-locality-design.md` §5.3 has it.
