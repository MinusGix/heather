---
title: Test one word against many constants as a tree, not one after the other
status: closed
labels: [native,perf,optimizer]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-24
---

A small machine looks at the first byte of each instruction and does one of ten things ([interpreter](../bench/programs/interpreter/interpreter.hthr)):

```heather
if what == 0 { … } else if what == 1 { … } else if what == 2 { … } … else if what == 8 { … } else { … }
```

The compiler tests one after the other, up to nine times. gcc makes a table of addresses and one jump. By hand, I wrote the same as a tree:

```heather
if what < 4 { if what < 2 { if what == 0 { … } else { … } } else if what == 2 { … } else { … } } else if what < 7 { … } else { … }
```

Cycles for one instruction of the machine, the middle of eight places for the code (Intel Xeon, family 6, model 207):

| | 4,096 instructions | 65,536 | 1,048,576 |
| --- | --: | --: | --: |
| one after the other | 10.3 | 10.7 | 11.3 |
| a tree, by hand | 7.8 | 8.0 | 8.3 |
| `gcc -O2`, with a table | 7.2 | 7.5 | 7.7 |

So a tree brings nearly all of it, and needs nothing new from machine code: no table of addresses, and no jump to an address in a register, whose theorem would be harder.

The same with `||`. [json_scan](../bench/programs/json_scan/json_scan.hthr) asks for each byte of a number or word whether it ends there:

```heather
fn is_space(b: u8) → Bool { b == 32 || b == 10 || b == 13 || b == 9 }
fn is_end(b: u8) → Bool { is_space(b) || b == 44 || b == 58 || b == 93 || b == 125 }
```

The compiler makes all eight comparisons without a jump, 32 instructions for a byte. That avoids wrong guesses, but nearly all bytes are above 32 and are none of the eight. gcc tests `b <= 32` first. If I write that by hand, in
`is_end` and in the test for spaces and commas, a byte takes 5.0 cycles and not 6.5 in the first cache, and 9.0 and not 10.2 in the second. gcc's takes 3.5 and 8.1.

## What should happen

The optimizer turns tests of one word against four or more constants into a tree: `<` in the middle, and `==` at the leaves. It holds if nothing between the tests has an effect and each arm is
reached under the same condition, which the walk knows already, since it writes down what each test says.

A `match` on a byte or on an inductive type with many constructors should end in the same place. A `match` on a byte with numbers as patterns is refused today: [[decimals-suffixes-and-word-patterns]].

A chain of `||` over constants is the same thing with two arms. There the model of the processor can say whether a jump or a choice is better ([[optimizer-infers-from-a-processor-model]]): its rule for `a || b` looks at two
tests, and here there are eight.

## Done when

`interpreter` and `json_scan` in the race are as fast as with the tests by hand.

## Log

- 2026-12-24: Built: a plan puts questions such as x < 5 before a test or a jump, and all that follows is written for each answer (split_on_ends, the theorem that splits loops). interpreter takes 7.5 cycles, before 10.3, and by hand 7.8. json_scan takes 4.6, before 6.5, and by hand 5.0. What is left is in [[optimizer-tree-with-a-large-else]].
