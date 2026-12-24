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

## Questions

- What do these links have in common? If one kind of theorem covers several, a tactic can carry a claim from one view to the other.
- How do two links combine, for example several threads that each own a part of memory?
- How does one see which view a goal is in, and move to another without a long proof?

## Done when

Two of the links above are carried by the same theorem or tactic, and a proof uses both without naming addresses.
