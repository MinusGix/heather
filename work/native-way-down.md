---
title: Heather functions as proved machine code
reviewed: 2026-12-24
---
## Done when
Every function that `by read` accepts compiles to x86-64 bytes, with a theorem that calling the bytes gives what the function gives. A C program can link the result.

## Evidence
- `sum` over a list of words is 42 bytes of machine code, the same loop as gcc's, and `sum_right` says that calling them returns `sum(xs)`, wherever the code, the stack and the buffer are.
- `twice_right` says the same for a routine that calls another, and `fibonacci_room` how much stack a recursive one needs: two words for each level.
- `needs_no_plan`: the choice of registers is never a reason to refuse a routine. If a plan doesn't pass, there is code that keeps each word in a slot of its own.
- 67 of the 69 routines in `lib/native/examples` compile, among them all five with calls.
- Tables of constants lie in front of the code, once in each file. `crc32` with its table of 1024 bytes gave the same as a plain C version for 3,000 buffers. `constants_there`: every table that a program uses is found.
- Arguments beyond the sixth word are on the stack, as in C. Functions of 8 to 11 words that call each other gave the same as C for 20,000 random inputs each.
- Preconditions and overlapping buffers are tested at a call from C also for functions with more than six words of arguments. The test finds the others on the stack, and gives them back. It may use a table of constants.
- A buffer may be one of several, depending on a test, in a loop that swaps two, or after a recursive call. The compiler knows which ones it can be, and a C program has chosen between buffers and tables.
- Words that only wait for the end of a loop are saved before it. `matmul_32` has no saves in its loops, and runs in 3.3 cycles for a product and not 4.1.
- Counting ones and zeros needs no newer processor. The three operations were compared with C at each width, for 2 million inputs.
- `sum`, `memchr`, `memcmp`, `memcpy`, binary search, division at every width and `twice` were each called 200,000 times from C, with the same answers and with all registers that C wants back unchanged. `fibonacci`, `side` and `add_up` ran for all small arguments.
- 16 of the 23 programs of [the race](../bench/results/README.md) compile, and 11 of them take at most 1.1 times as long as with gcc `-O2`. No program there is refused by this stage, except for `sha256_block`, which gets too long, and `add_big`, whose three words C can't receive.
- The pieces of a routine may stand in any order (`order_right`), so a loop has one jump in each round. A word that is clear above isn't cleared again. `x / 10` on `u64` can be a product: `both_halves` and `tenth` gave the same as C for 2 million inputs.
- On a5ec12041, which has the optimizer: `scripts/test` gives 1164 passed, 0 failed, 17 ignored.
- `always_fits`: the look ahead at buffers and the translation never disagree, for programs with any loops and calls. `has_code` lists what can keep a routine from having code.

## Remaining
- Changing a table of constants.
- The reader also makes a call for each result, so a callee that changes a buffer and gives back a word can't be called.
- More than eight words of results.
- Three tests on a program are still ours and should be theorems: that a store goes to a buffer that the callers know of, that the encoder has bytes for each line, and at most 8 words of results. Section 10 of the design lists every test that can refuse a program.
- Outside loops, words that live across a call go to the stack. A last call isn't a jump.
- Nothing follows the processor model yet, and nobody chooses where a loop starts ([[native-loop-placement]]).
- Object files are in a [note of their own](native-object-files.md).

## Decision
None is open. Questions 8 to 13 at the end of the [design](../docs/native/compiler-design.md) have their answers there.

## Resume
Last calls as jumps, short jumps (a list of guesses, and long ones if a guess is wrong, as with plans), and `lea` for the sum of two words. Then the operation for a system call, as in section 14 of [the outside world](../docs/language/outside-world-design.md), with `Goes` for what a program does that talks to it.

The other threads are in [parallel work](../docs/infrastructure/parallel-work.md).

## Handoff
- `lib/native/machine/`: `select` and `selected` (words), `sequence` and `counted` (counting bits), `plan` (guess), `assign` (test and proof), `slots` (code that needs no plan), `order` (which piece comes next, a guess), `place` and `laid` (jumps, for any order), `high` (which bits are clear), `divide` (division and long products), `encoded` (bytes), `called` (the frame and the return), `finished` (one routine), `no_plan` (`needs_no_plan`).
- Buffers: `names` (which ones a number may mean), `renamed` (what that says about stores), `landed` (at labels).
- Calls: `convention` (what a routine changes and keeps), `across` (what a call means to the caller), `callee` and `called_back` (that the call instruction does this), `parts` (a program and its stack), `program` (`compile`) `agrees` and `settled` (the look ahead is right), and `compiled` (the theorem).
- [[native-reader-one-loop-for-all-values]], [[x86-import-changes-number-operators]] and [[constructor-pattern-depends-on-loaded-modules]] came up on the way.
- To see bytes or listings, write a definition and print it: `scripts/capped target/release/examples/print lib target/k1-cache FILE NAME,NAME` (`crates/k1-bench/examples/print.rs`).
