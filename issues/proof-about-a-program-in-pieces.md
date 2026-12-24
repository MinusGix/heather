---
title: The proof about a whole program is one proof, and three routines of the heap are too much for it
status: open
labels: [native,performance,cli]
area: heather-in-heather
milestone: [nc-programs]
created: 2026-12-24
updated: 2026-12-24
---

`heather build` proves for a program that `whole.passes(file) = true`, and the kernel runs the compiler over all of its routines
for that ([`Standalone`](../docs/native/compiler-design.md#a-whole-program)). One proof may take 100 million steps. A program with a
[growing list on the heap](../docs/native/program-memory.md) has 13 routines and needs 218 million. (It was 242 million when the parts below were measured. The compiler has got better since then.)

| Compiled alone | Million steps |
| --- | --- |
| `Pages::take` | 65 |
| `Pages::give` | 41 |
| `Pages::new` | 34 |
| one digit to the output | 13 |
| a loop over the list | 7 |

With the limit at 2 billion, everything passes in 10 s. So the time isn't the problem yet.

**Where the steps are.** The same program takes 192 million without rules for the optimizer, and 176 million if `compile` gets the
parts as they are. So three quarters is choosing registers and making bytes, which happens for each routine by itself.

**What didn't help.** `take` and `give` have a large piece in common (`mark`, 50 million). As a routine of its own it is
compiled once. The four together still take 149 million, since they take the number of pages as an argument then.

**With `VecAt::push` for any memory** and blocks of more than a page, it has 20 routines, 6,630 bytes and 303 million steps. Then the
fast kernel can't even *compute* the file: it stops at 2^26 cells for one evaluation (`MAX_CELLS` in `crates/k1-arena/src/value.rs`),
with "Overflow". Each routine alone is fine. With 2^28 it took 12.6 s, and the program ran. So the bytes have to be computed in
pieces, too, and not only proved.

## How it could be cut

`compile_with` is `map(parts, build(conv, sums, constants, plans))`, and then the lines one after another. Of a routine that is
built, the test of the program only asks for five things: its tests passed, its size, its slots, whether its lines have an
encoding, and its bytes for given starts. So:

1. One theorem for the summaries, `summaries(conv, parts) = [ … ]`, and one for the constants, with the answers written out.
2. One theorem for each routine: with these summaries and these starts, the five things are `(true, 312, 5, true, b"…")`.
3. One theorem, proved once and for all: if these are the five things of each routine, then `passes(file)` is a comparison of
   lists of bytes.

`heather build` finds the numbers as it does now, by asking the kernel. It would also make a second build faster, since the
theorem for a routine that didn't change stays.

*The short way* is a higher limit for this one proof. It is the same constant that `heather check` uses when it reads a saved
module (`CERTIFICATE_GAS`), so both have to know.

## Done when

The program with the growing list builds with the limits as they are.
