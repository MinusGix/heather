---
title: Use vector instructions in compiled code
status: open
labels: [native,compiler,x86,arm64,simd]
area: heather-in-heather
created: 2026-12-10
updated: 2026-12-24
milestone: [none]
---

`memchr` from `lib/native` looks at one byte at a time. C's looks at 16 or 32. The same holds for the
lexer, for the lookup in a hash table with groups of control bytes, and for AES.

`lib/x86` has all the instructions, up to AVX-512, with AES and SHA, and most were compared with real
processors. Two things are missing:

- **Proofs about one thread.** The view (`lib/x86/Thread`) treats the vector registers as one value
  that never changes ([[x86-view-more-instructions]]).
- **The compiler.** It has no vector values. `docs/native/compiler-design.md` §10 plans them as one
  more type of value with its own row of 16 registers.

## What it takes

- A meaning in the library for each operation used: sixteen bytes compared with one, giving sixteen
  bits, and not a statement about a 128-bit word.
- **Features.** Code with AVX2 is wrong on a processor without it. Either the theorem assumes the
  feature by name, or the program asks the processor and picks a version. SSE2 is always there.
- No register for vectors is kept across a call.

Order: `memchr` with SSE2, then hash tables, then SHA and AES. How fast it is is measured and not
proved.

The text before the move to K1: `git show legacy-final-2026-12:issues/native-vector-instructions.md`.

## Log

- 2026-12-24: The instructions are in the view of one thread since x86-view-more-instructions, so what is left is the compiler. docs/native/vectors-in-the-source.md proposes how a program gets them: a type Lanes<A, n>, one equation in the reader that turns a plain loop into one over 32 lanes, and a line in the output for each loop. examples/compiler-sketch/lanes.hthr proves the equation for every width. Question 290 is for Minus.
- 2026-12-24: The library part is there: lib/std/data/lanes.hthr has sums, searches and loops that write with n values side by side, each with a theorem that it is the plain loop, for every n, and lib/std/crypto/sha2_lanes.hthr has SHA-2 with its state in two vectors of four words, equal to Sha2::digest. Sha256::two_rounds_in_lanes in lib/x86/Thread/ShaRounds.hthr says that its two rounds are sha256rnds2. ByteTotals::totals in lib/x86/Thread says that PSADBW with zero is Lanes::neighbours(n, 8, …). The schedule of the message is still one word at a time. Next is the second row of registers in lib/native/machine.
- 2026-12-24: AES and GCM are in the library as FIPS 197 and SP 800-38D write them (lib/std/crypto/aes.hthr, gcm.hthr), with the theorem that decrypting gives the message back for every key. lib/x86/Thread/AesRounds.hthr says which part of the standard each AES instruction is, and Programs/AesBlock.hthr and Programs/GhashBlocks.hthr are proved from their bytes to the full machine. lib/std/data/lanes/word.hthr has the equations for the reader: Loop::each_in_lanes and Loop::count_in_lanes, with a loop that counts with a u64. The operation and what is added are left out, and Heather finds both in the loop.
- 2026-12-24: The compiler's side is designed in docs/native/vectors-in-the-source.md, under 'The second row of registers': a register of 128 bits is two places of the compiler's state, above the slots, two new types and six operations, and the files that change, in five steps. examples/compiler-sketch/second_row.hthr proves the parts that were in doubt against the compiler's own Holds and Does, and lib/x86/Thread/Programs/SumLanes.hthr is sum over u32 from the plain loop to 91 bytes and the full machine. The page was wrong in one thing: the theorem about the bytes needs a condition, that the kernel has switched the registers on.
- 2026-12-24: SHA-2 in the library makes its message schedule four words at a time as well (lib/std/crypto/sha2_schedule.hthr), so a block needs six vectors and no list of 64 words. lib/x86/Thread/Programs/Sha256Blocks.hthr is SHA-256 of any number of blocks in 229 bytes, a loop in a loop, proved from the bytes of the message to the state in memory and to the full machine. The numbers of the second row of registers start at 2^32 and not above the slots, and the first step of it was tried: all of lib/native checks.
- 2026-12-24: Loops with several things in them, and loops that write until a test, need no equation of their own: lib/std/data/lanes/rounds.hthr has one theorem for all, that a round does what the plain body does n times. Widened::add, ::write and ::both are the parts, and Heather finds them in the loop. The equations from before keep their names and their statements and follow from it, and the function under them is Lanes::rounds in place of Lanes::count_gathered.
- 2026-12-24: The first step of the second row of registers is in lib/native/machine: row.hthr has the 32 places, and Holds, Called, Home, Entry and Arrived have a field `row` that ties them to the vector registers. stays_put has an upper end, so that no call keeps the row. No instruction uses it yet. Next: a second list of free registers in the plan, pairs of slots, and instructions on pairs, whose proofs are in examples/compiler-sketch/second_row.hthr.
- 2026-12-24: The second step of the second row is in lib/native/machine: instructions on the vector registers (wide.hthr), values of 128 bits in the word code (WordIns::vector), and a plan that keeps them in the 16 registers or in pairs of slots. One theorem, two_does, is behind lane-by-lane operations, comparisons, PUNPCK, PACK, PSADBW, PSHUFD and shifts by a constant. lib/native/examples/vectors.hthr has a sum over u32 whose round is five instructions, a search for a byte, and a value that lives through a call. Nothing makes such word code from a function yet: that is the third step, the type and its operations.
- 2026-12-24: The word code of each operation on lanes is in lib/native/machine/lanes, moved there from examples/compiler-sketch/second_row.hthr: each, all, load, together, and for the next steps comparisons, the test for no lane, and shifts by a constant. Each has a theorem about the value and one that the code can run, reads only words that are there, and changes nothing from before.
- 2026-12-24: The third step is done: a function with Lanes<A, n> compiles. The reader finds Lanes::all, load, both and together by the theorems in lib/native/lanes_forms.hthr. bench/programs/checksum is the first program, a sum of 16 words in a round with the theorem that it is the plain loop: 0.99 instructions for a word, where rustc has 0.95 and gcc -O2 4.02. lib/native/examples/lanes.hthr has lanes in a loop, in a choice, in an Option and over a call, compared with C in crates/k1-cli/tests/objects.rs. Next is the fourth step: comparisons, none and store, for memchr and for loops that write.
- 2026-12-24: The fourth step is done: comparisons, Lanes::any and Lanes::bits, answers put together, Lanes::store, and longer lanes (x.resize(64)). The loops of the library compile as they are, so checksum and sum_in_lanes in bench/programs are one line each, with one line of proof. find_in_lanes is memchr with 64 bytes in a round, 0.07 cycles for a byte, and xor_into writes. Any number of registers adds up now, and not only 1, 2, 4 or 8. What is still refused is in lanes-that-are-refused, which is the fifth step.
- 2026-12-24: The fifth step is done: every function on one word compiles for lanes. Shifts, if for each lane, shorter lanes, comparisons of 64 bits and products of every width have operations, most of them as recipes (lib/native/machine/lanes/recipe.hthr), and what is left goes one lane at a time. x.resize(64) * y.resize(64) is one PMULUDQ, and dot_in_lanes in the race is twice as fast as gcc -O2. lanes-that-are-refused has the two things that are still refused. Next are the equations in the reader, so that a plain loop gets lanes by itself.
