---
title: Several views of one thing, linked by proofs
status: open
labels: [design,research]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

A direction from Minus, 2026-12-23, to work on over time. The question was how a loop with a reference should look in a proof:

> we'll need some elegant work connecting things and making proofs neat at different Views that are all proven to link together

A proof should use the simplest view in which its claim can be said, and still hold for the machine. Such pairs exist already, and each
has a proof of its own kind:

| Simple view | Detailed view | The link |
| --- | --- | --- |
| a recursive function, `append` | a loop that moves a reference to the end of the list | `same_meaning` in `examples/compiler-sketch/meaning.hthr` |
| owners and places | addresses, loads and stores | `references_right` in `examples/compiler-sketch/references/check_right.hthr` |
| a list that grows | blocks of a heap that may refuse | `run_right` in `examples/compiler-sketch/memory.hthr` |
| one thread that runs alone | all threads, with what they see of each other | `lib/x86/Thread` |
| a routine with its own stack | the whole program | `lib/native/machine/program.hthr` |

Some claims can't be said in the simple view. How much memory a program needs is a claim about its code, since two equal functions can differ there.

## This was several jobs

Minus, 2026-12-24: "there's a weakness here possibly. It has multiple jobs and isn't yet ready." The table above mixes four jobs. Three of them don't need a common theory, and nothing should wait for one:

| Job | Example | Where it is done |
| --- | --- | --- |
| **A loop with a reference reads as a function.** The compiler makes the second reading and the theorem | `append` with `r := rest` is the recursive `append` (`same_meaning`) | step 5 of [the ownership design](../docs/language/ownership-k1-design.md#12-the-order-of-work-and-the-questions) |
| **A type hides how it is kept** | `Vec` is the list `items`, and nobody sees its room. `Spot` is a number, and in the compiled code an address | [[datarepr-separation]]. For `Spot` also [[positions-as-values]] |
| **The machine does what the source says** | `references_right`, `run_right` | the compiler's own theorems. Whoever writes a program never opens them |
| **A claim about the code itself** | how much memory it takes, that it moves nothing | a proposition about `native(f)`. The simple view can't say it, and shouldn't try |

What is left for this issue is the question whether the first three have one shape. It is research, and nothing depends on it. A guess, not tried: each has a function `simple` from the detailed state to the simple one, and for each step the square

```text
simple(detailed_step(x)) = simple_step(simple(x))
```

## Questions

- What do these links have in common? If one kind of theorem covers several, a tactic can carry a claim from one view to the other.
- How do two links combine, for example several threads that each own a part of memory?
- How does one see which view a goal is in, and move to another without a long proof?

## Done when

Two of the links above are carried by the same theorem or tactic, and a proof uses both without naming addresses.
