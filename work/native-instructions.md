---
title: Fast code in proofs about the processor
reviewed: 2026-12-24
---
## Done when
The compiler can use any instruction that makes ordinary code fast, and a proof about it is as easy as one about ADD.

## Evidence
- `memchr` with AVX2 looks at 32 bytes at a time, and is proved from its bytes to the full machine. So are four rounds of SHA-256 with the SHA instructions, two carry chains at once with ADCX and ADOX, a population count, `a * b + c` on doubles, and `memcpy` with one `rep movsb`, which may be interrupted at any byte.
- Adding ANDN took ten lines and no proof: a recipe says what it reads, computes and writes, and the rest follows.
- Checking is linear in the length of the code. 128 instructions with a load in every four took 5.3 million kernel steps before, and take 0.35 million now.
- 13,396 cases from real processors agree with the model, and none differs.
- The full test passed on 24 December at c15312af, with `master` 88202183 merged in: 1,164 passed, 0 failed. Vectors in the library and SHA-256 by four are in that commit, and it can be merged as it is. `lib/native` of the machine-code branch, as it was that day, checks over the new `lib/x86` without a change.

## Remaining
- No locked forms, AVX-512, x87, FS or GS. [[x86-view-more-instructions]] has the list.
- The compiler doesn't choose any of the new instructions yet. [How a program gets vectors](../docs/native/vectors-in-the-source.md) has the plan. Its library part is done (`lib/std/data/lanes.hthr`, `lib/std/crypto/sha2_lanes.hthr`). Next is a second row of registers in `lib/native/machine`, after the merges of machine code, reader and optimizer.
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
- A value from a vector instruction is `Made::by(f, inputs)`. `Made::one` and `Operands::applied_is` open it. Lanes are in `LaneBits`, four words in `Quads`, SHA in `ShaRounds`, eight bytes added up in `ByteTotals`, floating point in `FloatValues`.
- `Path::Asks` collects the needs of a path. Its shape for a user is as before: nested pairs in program order.
- The elaborator changed in one place for this: arguments go past a big term once and not at every use (`crates/elab-v2-arena/src/solve.rs`).
