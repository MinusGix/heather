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

## Log

- 2026-12-25: **Who asks,** for `json_scan` with 65.0 million steps (`HELPERS`: I had the count note the last definition that isn't one of `same`, `leb`, `sub`, `way`, `beq`, `Option::or` and their like). The numbers are for the optimizer and the machine code together:

  | | Million steps | What it is |
  | --- | --: | --- |
  | `Tree::find` | 5.0 | a place in a `Table`, the most in the optimizer's graph |
  | `within` | 3.0 | sets of places, as said above |
  | `by_distance` | 2.9 | the same tables, when something is put in |
  | `Nat::pred`, `BitVec::bit_at` | 5.0 | the bytes of an instruction |
  | `Items::find` | 1.6 | tables |
  | `owns`, `either`, `move_for`, `sooner`, `free` | 4.9 | the plan |

  **Stage by stage,** each with all before it: optimizer 29.5, plan and registers 40.8, bytes 58.7, and 65.0 with the test that each line is well encoded.

  - The last test is gone: 6.3 million steps when the code is made, and as many in the proof. `build_good` had proved it for all lines that the compiler writes, and `made` only compares the bytes now. A file tests once that nothing in it is further away than 2 GiB (`file_near`).
  - **The bytes are the next thing, with 18 million.** The encoder makes the bytes of every form that an instruction has, keeps those that all processors read alike, and takes the shortest. The compiler needs about 40 kinds of instructions. For each it could write the bytes itself, as it does for jumps (`hand_lines`), with a theorem that the encoder gives them too.
  - For a build this is less than it seems: `json_scan` takes 7.9 s, of which the kernel computes for 3.3. Loading and parsing the library is the rest.
- 2026-12-25: **The encoder asks each form once.** `Portable::portableBytes` tests every form on the base, and again for each vendor and each treatment of segments. `Encode/Quick` does it once if the form asks for neither, which a glance tells (`calm`). `encodes_the_same` proves that the bytes are always those of `encodePortably`, and `Above::valid` of the round-trip proofs was the main step. `json_scan` takes 54.3 million steps to its bytes, where it was 58.7, and 65.0 before the last test went. The bytes are the same.

  What an instruction still costs: `ret` 23,000 steps, `mov rax, rbx` 43,000, `cmp rcx, 100` 104,000.

  - **A number in an instruction is a third of that.** `BitVec::sresize` goes bit by bit, 64 rounds with a comparison each, and the encoder extends each number to see whether a byte is enough. The kernel has a quick way for `resize`, and none for this.
  - `Form::reg`, `rm`, `vvvv` and `length` are worked out again at each use, with an `Option::or` for each.

  For a build this is 0.1 s of 6. The kernel computes for 2.8 s of it. So I'd look at the optimizer's half next, or at what is loaded.
