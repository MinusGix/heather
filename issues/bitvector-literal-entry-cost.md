---
title: by ground crashes the checker on a large word literal
status: open
labels: [kernel, elaboration, representation, performance, bitvec, bug, tactics]
area: kernel
created: 2026-09-13
updated: 2026-12-24
milestone: [tac-general]
---

A tactic that computes the number of a word literal counts up to it. The kernel doesn't.

```heather
import std::word;
import std::tactic::ground;
theorem a(): leb((9223372036854775803: BitVec(64)).toNat, 9223372036854775809) = true { Refl() }   // checks at once
theorem b(): (9223372036854775803: BitVec(64)).toNat <= 9223372036854775809 { by ground }          // the checker aborts
```

| Literal in the second theorem | `by ground` |
| --- | --- |
| 1,000 | under 1 s |
| 200,000 | about 4 s |
| 1,000,000 | `thread '<unknown>' has overflowed its stack`, and the whole check ends |

The abort is the worse half: it names no file and no line, and nothing after it is checked. `omega` proves such goals at once. (The files also import `std::core`, `std::num`, `std::data`, `std::algebra` and `std::tactic`.)

`ground` also computes slowly on words that aren't literals: 200 steps of a shift, an xor and an addition on 64 bits take about 4 s, and 10,000 steps take no visible time by `Refl()`.

The likely cause is that `ground` evaluates `toNat` of a literal through its definition. The kernel stores a literal word as a word and reads it off (`crates/k1-arena/src/words.rs`). A tactic should ask the kernel, or use the same rule.

## Done when

The table is flat up to 2^64 - 1, and a tactic that goes too deep gives an error with a place instead of ending the program.

The text before the move to K1: `git show legacy-final-2026-12:issues/bitvector-literal-entry-cost.md`.

## From merged issues

- [[type-level-reduction-over-computed-operands]]: The operands can be computed too: with `A = 5 + (2^63 - 5)` on 64 bits, `A.toNat <= B.toNat` by `ground` crashes in the same way, `omega` proves `<`, and `decide` refuses it as "false or unsupported". In the old kernel the proposition took 6.5 GB where its `Bool` took 130 MB.
