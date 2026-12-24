---
title: What the race against C asks of the optimizer
status: open
labels: [k1,native,optimizer,performance]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

For the optimizer. Section 10 of the [design](../docs/native/compiler-design.md) says what machine code would like to get. The programs in
[bench](../bench/README.md) confirm that list and add four things. Each was tried by hand on the code that we make now, and the numbers are from there
([what would help most](../bench/what-would-help.md) has all of them, in order).

- **A choice between two words without a jump**, when the jump can't be predicted. `if s < x { 1 } else { 0 }` with a carry is 14 cycles for a word in
  `add_big`, and 3.6 with `setb`. The language has `select`, and nothing makes one.
- **A value where it is needed, and not before.** `utf8_valid` loads three more bytes, each behind a test, before it asks whether the first is a letter
  by itself. In a pure language they can move into the arms that use them: 15 instructions for a byte and not 30, and 1.3 to 1.7 times as fast.
- **Places that are stepped.** `a[i * 32 + k] * b[k * 32 + j]` multiplies twice in every round. With one place for each, that is added to, `matmul_32` takes 1.6
  cycles for a product and not 3.2.
- **An address without an index where a word is stored and loaded again in the next round.** The processor of the race then hands it over without
  delay. `bubble_pass` takes 1.4 cycles for a word with `[p]` and `[p + 4]`, and 4.9 with `[start + i * 4]`, with otherwise the same instructions. gcc gets the same
  from pointers, and Rust, with an index, is as slow as we are.

A branch in a branch for `a && b`, which that list has, brings `parse_decimal` 1.7 to 2.0 times and `find_byte` 1.2 to 1.9. It brings nothing in `lower_bound` and `hash_probe`, where both parts are
cheap and nobody can predict them, so there is no hurry for those.

Loops that copy ([[optimizer-loop-that-copies]], `rep movsb` is 7 to 55 times as fast as a byte at a time) and vectors come after these, since the model of the processor doesn't have them yet ([[x86-view-more-instructions]]).

**Done when** `scripts/race` shows them in the compiler's own code. Then the file in `bench/what-if` can go.

**A failure that isn't the compiler's is remembered.** `scripts/race` keeps each result in `target/race/forms`, also when `scripts/capped` could not set its limit. *Example:* with `MEMORY_GIB=14` in the shell,
all 24 forms "compiled in the last run, and doesn't now", and so did every run after that without the variable. Until it only keeps what `heather build` itself said, delete the files there that mention `ulimit`.
