---
title: Fast code in proofs about the processor
reviewed: 2026-12-24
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
- The full test passed on 24 December at 2458885d, with `master` d41c11e8 merged in: 1,186 passed, 0 failed, 17 ignored, 118 of 118 test programs. That commit has the second row of registers with ten instructions, values of 128 bits in the word code, and plans that put them in the vector registers. No source program uses them yet. The 29 programs of `scripts/race` that compile have the same code as with that `master`, byte for byte. The row alone passed at 005ddb67, with the same count. At c5d300e4 `Lanes(n, A)` is `Lanes<A, n>` everywhere, and the full test passed again with that count.

## Remaining
- No locked forms, AVX-512, x87, FS or GS. [[x86-view-more-instructions]] has the list.
- The compiler doesn't choose any of the new instructions yet. [How a program gets vectors](../docs/native/vectors-in-the-source.md) has the plan. Its library part is done (`lib/std/data/lanes.hthr`, `lib/std/crypto/sha2_lanes.hthr`), with the equations for the reader (`lib/std/data/lanes/word.hthr`). Next is [a second row of registers](../docs/native/vectors-in-the-source.md#the-second-row-of-registers) in `lib/native/machine`. The design has five steps, and two are done: the compiler's proofs know what the vector registers hold (`row.hthr`), and it has instructions for them, values of 128 bits in its word code and a plan that puts them in registers (`wide.hthr`, `lib/native/examples/vectors.hthr`). Nothing makes such word code from a function yet, so every program compiles to the same bytes as before. The third step is the type and its operations. Beside the compiler, `examples/compiler-sketch/second_row.hthr` proves the way from the source's meaning to word code for `each`, `all`, `load` and `together`, and for the comparisons and `none` of the fourth step. What is left of the third is the type in `value` and `op`, its description in `Desc`, and the arms of `select` and `landed`. One program is proved by hand (`Programs/SumLanes.hthr`).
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
- The elaborator changed in two places for this (`crates/elab-v2-arena/src/solve.rs`): arguments go past a big term once and not at every use, and `?op(t, ?f(x))` names the operation before an instance is looked for.
