---
title: Choosing registers and writing bytes takes more than half of the steps of a proof
status: open
labels: [native, perf]
area: heather-in-heather
milestone: [nc-programs]
created: 2026-12-25
updated: 2026-12-25
---

`json_scan` of the race as one routine takes 67 million steps: 29 in the optimizer, and 37 from the plan of the registers to the bytes. `lz4` has 15 and 34, `interpreter` 13 and 24. ([How it is spread in the optimizer](../docs/native/compiler-design.md#where-the-steps-go).)

These are the definitions with the most steps of the 37 million, each without what it calls:

| | Million steps | Calls |
| --- | --: | --: |
| `same`, two numbers compared | 7.0 | 116,000 |
| `leb`, about 190 steps each time, where 33 would do for two small numbers | 5.5 | 30,000 |
| `Native::way`, the choice between two values | 2.8 | 156,000 |
| `Option::or`, `beq` and `Option::getD`, together | 5.9 | 80,000 |
| `BitVec::toNat` | 1.6 | 13,000 |

## What could be behind it

Read from the code, and not measured:

- **Sets of places are lists without an order.** `within` in `lib/native/machine/names.hthr` goes through all of a list with `same` and `way`, and `lib/native/machine/plan.hthr` asks it for each value that is alive, for each place that could be free, and again at each instruction. The optimizer had the same, and keeps such sets sorted now, so that two become one in one go (`Places::merge` in `lib/native/optimize/places.hthr`).
- **`Option::or`, `beq` and the `Form::…` functions** belong to the choice of an encoding, which tries one form after the other.
- **`leb`** may get numbers that are worked out for it each time, such as a power of two.

In the optimizer two such places were a third of its steps, and the machine code didn't change by them.

*How it was measured:* `TALLY=900` with `crates/k1-bench/examples/print.rs`, for `Native::outcome` of the function and for `Native::Optimize::improved_part` alone, and the difference of the two.

## Done when

It is known who asks, and `json_scan` takes less than 25 million steps after the optimizer.
