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

## The least that a proof needs

Minus, 2026-12-24:

> lots of functions and theorems about compilation really only care about a much more restricted notion of the underlying system or IR or function to be correct. Like only needing to reason without memory, within one thread, ignoring specific x86-64 details by just thinking about numbers and rough abstract addresses, limited message
> passing, and so on all the way around the stack. With various amounts of neat compositionality. This also more neatly lets us iterate towards a better more encompassing design

So a view is also a *demand*: what a theorem asks of the machine below it. From little to much:

| Asks for | Enough for | Has it today |
| --- | --- | --- |
| words and their arithmetic | `x / 10` as a multiplication, all rules of the optimizer without loads | `Op::Means` in `lib/native`, for any processor |
| and memory that one thread owns, with places that are apart | loops over buffers, `copy`, moving a load out of a loop | the compiler's language before registers. The addresses are still words of 64 bits |
| and registers, flags and a stack | a compiled function | `View` in `lib/x86/Thread`, for x86 only |
| and messages to others: a lock, a flag that says "ready" | a queue between two threads | nothing |
| the whole machine, with what each processor sees of the others | the link from below | `lib/x86` |

A theorem that asks for less holds for more: the second row would do for x86, for ARM, and for a processor that nobody has described yet. A machine is then described by proving that it gives what a row asks for. If a row turns out to ask for too much, it can be changed without touching what stands on the rows above it.
ARM is the first test: its view promises only what one thread needs ([the design](../docs/native/arm-design.md#order-of-work)).

A small first step: take ten theorems of the optimizer and of `lib/x86/Thread/Programs`, and write next to each what it really uses of its machine.

**What ten theorems of the optimizer use.** All of them speak about *code that computes values*. A buffer is a list there, and a place in it is a number of 64 bits. None mentions an address, a register, a flag, or a second thread:

| Theorem, in `lib/native/optimize` | Uses |
| --- | --- |
| `sub_known`, `div_power`, `rem_known`, and all other rules in `standard` | words |
| `divided_adding`, for `x / 10` | words, of any width up to 32 |
| `shifted_sum` | words of any width |
| `read_replaced`, for a load after a store | a list of words |
| `derived_right`, what an operation says about its result | the meaning of one operation |
| `known_bit_right`, a test that is known | a table of values. What a value is doesn't matter, and it holds for every property |
| `less_room`, no more stack than before | which routine calls which, and a number for each. No code at all |
| `delayed_goes`, a value computed in the arm that needs it | code, for any meaning of the calls |
| `chosen_goes`, a choice in place of a jump | the same, and that an operation is *allowed* where it stands |
| `optimized_ends`, the whole optimizer | the same, and that the old code ends |

So the second row of the table above can be split. The optimizer asks for memory as a value, which is less than memory with addresses and places that are apart. That a buffer is overwritten in place, and that two don't overlap, is asked for the first time when code gets its registers. Three of the ten don't even use code.

## Questions

- What do these links have in common? If one kind of theorem covers several, a tactic can carry a claim from one view to the other.
- How do two links combine, for example several threads that each own a part of memory?
- How does one see which view a goal is in, and move to another without a long proof?

## Done when

Two of the links above are carried by the same theorem or tactic, and a proof uses both without naming addresses.
