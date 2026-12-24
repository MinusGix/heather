---
title: Run compiled functions next to a Rust version in the test suite
status: open
labels: [native, testing, tooling, lost-in-cutover]
area: heather-in-heather
milestone: [nc-way-down]
created: 2026-11-10
updated: 2026-12-24
---

A compiled function has a theorem, and the theorem is about a model of the processor and the calling convention. A test that runs the bytes finds
mistakes in what the theorem doesn't cover: the convention, the file, the model itself.

Today there is one such run, done once by hand. `lib/native/examples` was compiled, the bytes were loaded by a C program, and `sum`, `memchr`, `memcmp` and `memcpy` were called
200,000 times next to a plain version. No test repeats it. In the previous toolchain, `crates/linked/tests` did that for about a hundred functions.

## What should happen

One test in the ordinary suite compiles the routines of `lib/native/examples`, loads the bytes into a page that can be run, and calls each one next to a
Rust version. For each function:

- every argument at each of its corners (0, 1, the largest, the sign bit) while the others hold different values, so that a wrong register shows
- rubbish in the upper bits of narrow arguments, which the convention allows
- the registers that a function must keep are compared before and after, and so is the stack pointer
- buffers end right before a page that can't be read, and start right after one
- random inputs from a seed that is printed when it fails
- the first input that differs is printed, with both answers

Real inputs, such as every file in `lib` for a lexer or the published vectors for a hash, come with those programs
([[heather-lexer-evaluated]], [[sha2-compress-native]]). Measuring speed is [[machine-code-speed-tools]].

## Done when

The 57 routines that compile are run this way, and a routine with one changed byte is reported with an input that shows it.

## Worth reusing

`git show legacy-final-2026-12:crates/linked/tests/sha256.rs` and `abi_linkage.rs` beside it. `crates/k1-bench/examples/print.rs` gets a value out of the
kernel, which is how the bytes were obtained by hand.

The text before the move to K1: `git show legacy-final-2026-12:issues/native-differential-harness.md`.
