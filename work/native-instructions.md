---
title: Fast code in proofs about the processor
reviewed: 2026-12-25
---
## Done when
The compiler can use any instruction that makes ordinary code fast, and a proof about it is as easy as one about ADD.

## Evidence
- `memchr` with AVX2 looks at 32 bytes at a time, and is proved from its bytes to the full machine. So are SHA-256 of any number of blocks with the SHA instructions, a block of AES in both directions, the hash of GCM with PCLMULQDQ, two carry chains at once with ADCX and ADOX, a population count, `a * b + c` on doubles, and `memcpy` with one `rep movsb`, which may be interrupted at any byte.
- Adding ANDN took ten lines and no proof: a recipe says what it reads, computes and writes, and the rest follows.
- Checking is linear in the length of the code. 128 instructions with a load in every four took 5.3 million kernel steps before, and take 0.35 million now.
- 13,396 cases from real processors agree with the model, and none differs.
- AES and GCM are in `lib/std/crypto` as the standards write them, with their examples, and decrypting gives the message back for every key. They say what the result is, and take a time that depends on the key, so they aren't for real use.
- A plain loop with `for` equals one that takes `n` places in a round and counts with a `u64`. Heather finds the operation and what is added in the loop, for sums, products, counts of bits, `⊕`, `|` and the largest one, and says for a hash that there is no such law. Loops that write have the same, without a law, and so has a search with `while i < n && xs[i] != c`. All of them follow from one theorem (`lib/std/data/lanes/rounds.hthr`), which also covers two totals in one loop, a copy that adds up, and a copy that stops at a byte.
- **Every function on one word compiles for lanes.** What SSE2 has no instruction for is a short list of steps, a recipe, or goes one lane at a time. `lib/native/examples/lanes.hthr` has 33 functions that a test compares with C.
- **Six programs from source use the vector registers,** and each has its proof. `checksum`, `sum_in_lanes` and `dot_in_lanes` are one line with the library's loop, and so is each proof. `find_in_lanes` looks for a byte, 64 in a round, and `xor_into` writes. In the first cache they take 0.17, 0.42, 0.76, 0.06 and 0.07 cycles for an item, where the plain loop from gcc `-O2` takes 1.40, 1.44, 1.54, 0.99 and 1.60. They are about as fast as rustc's, and take 0.9 to 1.5 times as long as gcc's `-O3` with AVX2.
- `find_word` gives the first place of a word in a text, with proof. It takes 0.16 cycles a byte where `memmem` of the C library takes 0.41.
- **A pattern is searched by two of its letters, and the table runs only around the places where both stand.** `Pattern::of("\\btheorem\\b").utf8().search(…)` is a search like the one for a word, with the theorem that it copies the lines with a match and no others. Whole programs from Heather, proved from the system calls to the bytes, on 78 MB of source text, one thread, output to a file in memory, medians of 25 runs in turns on 8253a9e96, with the lines of `rg` 16.0.0 (`-j1 -a --no-unicode`):

  | Pattern | ours | `rg` |
  |---|---|---|
  | `\btheorem\b` | 42 ms | 35 ms |
  | `[0-9]+\.[0-9]+` | 31 ms | 59 ms |
  | `[A-Z][0-9][A-Z]` | 29 ms | 160 ms |

  `rg` builds its tables when it starts, and ours are built by the compiler. [The page about searching](../docs/library/text-search-design.md) says how it works.
- **Ready to merge: 81d830af7,** with `claude/style-d71c8c` 7506415b3 in it. `std_reads_back`, which `master` waited for, passes since 961e7238e: `by omega` in three statements of `row_up.hthr` had made helper lemmas without a name. At 81d830af7 all of `lib/std`, `lib/native` and `lib/heather` checks without axioms (1,828 files), the format is right, and the six tests of `read_back` pass. The tests of programs with memory, the reader, the object files and the front door passed at e9ffbda02, before these two commits.
- With `claude/style-d71c8c` 4710abf4 merged in (fefd7de9): all of `lib/` checks without axioms (1,669 files), and so do the three sketch folders in `examples/`.
- With `claude/next` c350ae33 merged in: `lib/std`, `lib/x86` and `lib/native` check without axioms (1,558 files), and the static checks and the tests of the reader, the object files, the race, the documents and the elaborator pass. In the race 28 of 28 programs compile and give C's answers. Of its 38 forms, 35 have the same bytes as with that `claude/next`, each side built by its own compiler. `sum_in_lanes` is new, and `kruskal` on lists and `add_big` are refused by both with the same text. The elaborator changed in `crates/elab-v2-arena/src/lib.rs`, `solve.rs`, `tactics/read.rs` and `tactics/read/`.
- The full test passed on 24 December at 65ce59ed, with `master` 6d0eed69 merged in: 1,204 passed, 0 failed, 17 ignored, 120 of 120 test programs. That commit has the second row of registers with ten instructions, values of 128 bits in the word code, plans that put them in the vector registers, and `Lanes<A, n>` under its new name. Of the 30 forms in the race, 29 have the same bytes as with that `master`, and `add_big` is refused by both with the same text.

## Remaining
- No locked forms, AVX-512, x87, FS or GS. [[x86-view-more-instructions]] has the list.
- Lanes that don't fill whole registers are refused, and a lane whose place isn't known ([[lanes-that-are-refused]]). [The five steps](../docs/native/vectors-in-the-source.md#which-files-change) are done. After them come [the equations in the reader](../docs/native/vectors-in-the-source.md#recommendation), so that a plain loop gets vectors. The library has them (`lib/std/data/lanes/word.hthr`).
- Patterns that run ([the design](../docs/library/text-search-design.md), [[grep-in-heather]] has the steps). A pattern that is an argument of the program: the program makes the table in the memory from Linux and searches with it, with its theorem (`table_at` in `lib/native/pattern_table.hthr`). The parser on bytes is begun: `piece_takes` in `row_write.hthr` is about one range of characters. Next in it are the loop over a class and the loop over the text (§8 of the design). Then come `hgrep PATTERN FILE`, and the two letters to look for chosen when the program runs, without which a large file takes three times as long as `rg`. After that the table alone for patterns whose letters are common, several words at once, and Unicode for `\w`.
- A proof can't change how floating point rounds, or say which floating-point flags were raised.
- If a proof compares two long vector values in the wrong form, the kernel computes them bit by bit and runs out of steps ([[k1-projection-against-a-slice]]). Stating the fact for any function avoids it.

## Decision
Questions 160 to 163 in [questions.md](../docs/questions.md): floating-point flags, rounding, and what we assume about `rep movsb`.

## Resume
Add what the compiler asks for next, as a recipe. POP to memory, LEAVE and RCL are the small ones that are left. Then let a program change MXCSR.

## Handoff
- [The instructions](../docs/native/x86-instructions.md): what is covered, how to add one, what checking costs. [Vectors](../docs/native/x86-vectors.md): how registers look and how to prove facts about lanes.
- **For code that uses the new instructions:** list the features (`features = [Feature::avx, Feature::avx2]`), show the bytes with `Code::RightWith(features, code)` by `Code::encoded(features, code, Refl())`, and run with the rights `Rights::using(own, features)`. `Programs/Popcount.hthr` is the shortest example. Code without them stays as it was: `Code::Right`, `Rights` and `Program::run` keep their names and arguments.
- `Need::uses(feature)` is a new need, and `View.vec` a new field.
- A value from a vector instruction is `Made::by(f, inputs)`. `Made::one` and `Operands::applied_is` open it. Lanes are in `LaneBits`, four words in `Quads`, SHA in `ShaRounds`, `ShaWords`, `ShaState` and `ShaBlocks`, bytes with the highest one first in `BigEndian`, AES in `AesRounds`, products without carries in `Polynomials` and `Ghash`, eight bytes added up in `ByteTotals`, floating point in `FloatValues`.
- `Path::Asks` collects the needs of a path. Its shape for a user is as before: nested pairs in program order.
- The elaborator changed in three places for this (`crates/elab-v2-arena/src/solve.rs` and `lib.rs`): arguments go past a big term once and not at every use, `?op(t, ?f(x))` names the operation before an instance is looked for, and one side of an equation may say which instance the other side needs (`instances_of_sides`).
