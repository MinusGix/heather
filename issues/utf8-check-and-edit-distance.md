---
title: Edit distance with whole words (Myers' method), and proofs for the machine code of it and of the UTF-8 check
status: open
labels: [native, library, examples, lost-in-cutover]
area: heather-in-heather
milestone: [nc-programs]
created: 2026-12-24
updated: 2026-12-24
---

Two programs showed best what Heather is for: a person can read what they promise, and the code is fast
C-like code. Neither has a place in the plan for the new compiler, and no other issue owns them.

- **Is this text UTF-8?** One loop over the bytes, compiled, with the theorem that it accepts exactly what the
  strict decoder accepts. It was a tool with a small C part, and a whole program without C.
- **How many edits apart are two words?** The definition was the usual table. A second theorem said that this is
  the *smallest* number of edits. The compiled function used Myers' method (the whole column in two words), and the
  theorem said that it gives the same number for a pattern of up to 64 bytes.

## Today

**UTF-8 is done** ([utf8_check.hthr](../lib/std/text/utf8_check.hthr), 2026-12-24), as part 1 below asks. `Utf8::valid_iff` says that the loop says yes exactly if the first `n` bytes are a text, and
`Utf8::valid_up_to_is` that the other loop finds the place up to which they are. The race's program ([utf8_valid](../bench/programs/utf8_valid/utf8_valid.hthr)) is the same loop, and has a theorem that says so. What is
missing there is the link from the machine code to the function: the program is compiled, and no theorem mentions both.

**Edit distance is done** as part 2 asks, and more than before ([edit_distance.hthr](../lib/std/text/edit_distance.hthr), 2026-12-24). `Edits(n, xs, ys)` says that `n` single edits lead from one list to the other, at any places, and
`xs.distance(ys)` is the least such `n`. The old theorem spoke only of ways to line the two lists up. The distance is symmetric and obeys the triangle inequality, which was open.
The race's program with one row is in [edit_row.hthr](../lib/std/text/edit_row.hthr), and `EditRow::distance_is` proves it. That was open too. It isn't compiled yet.

Before that, I tried a UTF-8 check as a table of nine states on 2026-12-24. The function is right on examples by `Refl()`, and `by read`
makes code for the step and for the loop within 3 seconds:

```heather
fn step(s: u64, b: u8) → u64 { if s == 0 { if b < 0x80 { 0 } else if b < 0xC2 { 8 } else … } else … }
fn valid(xs: List<u8>) → Bool { let mut s: u64 := 0; for x in xs { s := step(s, x); } s == 0 }
fn valid::native → Native(valid) { by read }
```

Then `(compile_native(step::native)).ok = true { Refl() }` says `the kernel ran out of steps before it could decide this
declaration`. The step alone, about 25 comparisons, is too large ([[self-hosted-compiler]]).

## What should happen

1. ~~The theorem about UTF-8. This needs no compiler: `valid(xs) = true` exactly when the decoder gives a text.~~ Done.
2. ~~Edit distance in `lib/std/text`: the definition, and that it is the smallest number of edits.~~ Done.
3. Myers' method with its theorem. Compiled, it needs a count of bits ([[verified-lowering-instruction-coverage]]) and a
   table of 256 words that it fills.
4. Both as functions that C can call, next to the usual C versions in speed ([[machine-code-speed-tools]]).

What the old UTF-8 proof read like, and why, is in [[utf8-example-elegance]].

## Worth reusing

`git show legacy-final-2026-12:examples/utf8/utf8_check.hthr`, and in `legacy-final-2026-12:examples/owned-native/` the files
`levenshtein_spec.hthr`, `levenshtein_optimal.hthr`, `levenshtein_bits.hthr` and `levenshtein_proof.hthr`.
`docs/library/levenshtein-design.md` lists what was still open: patterns longer than 64 bytes, and that the distance is symmetric.

## From merged issues

- [[utf8-example-elegance]]: What Minus found hard to read in the old example (2026-11-18), for the new one: reading bytes by index with a default of 0, tests that return 0 or 1, statements as equations between Bools where a reader wants `↔`, and thirteen cases that pass facts by position. The plan was: the program is Unicode's table of well-formed bytes (Table 3-7), a lead byte is classified once for the program and the decoder, there is one lemma for each length, and the result is like Rust's: valid, or an error with the position up to which the text is fine.
