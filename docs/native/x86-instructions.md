# Instructions in the one-thread view

Which instructions a proof about machine code can use, and how to add one. The view is in
[section 11 of the compiler design](compiler-design.md#11-the-machine-underneath), and vectors have
[a document of their own](x86-vectors.md).

## What is covered

| Group | Instructions |
| --- | --- |
| Moves | MOV, MOVZX, MOVSX, CBW and CWD and their relatives, LEA, CMOV, BSWAP, MOVBE, XCHG and XADD between registers, PUSH, POP to a register |
| Arithmetic | ADD, ADC, SUB, SBB, AND, OR, XOR, CMP, TEST, INC, DEC, NEG, NOT, MUL, IMUL, DIV, IDIV, MULX, ADCX, ADOX, and CLC, STC, CMC, CLD, STD, SAHF |
| Bits | SHL, SHR, SAR, ROL, ROR, SHLX, SHRX, SARX, RORX, SHLD, SHRD, BSF, BSR, TZCNT, LZCNT, POPCNT, BT, BTS, BTR, BTC, ANDN, BEXTR, BZHI, BLSR, BLSI, BLSMSK, PDEP, PEXT, CRC32, SETcc |
| Jumps | JMP, Jcc, CALL, RET, and jumps through a register or memory |
| Strings | MOVS and STOS in all four sizes, alone and with REP |
| Vectors | with SSE and VEX, 128 and 256 bits: loads and stores, moves, integer arithmetic and logic, comparisons, PTEST, PMOVMSKB, shuffles, shifts, blends, inserts and extracts |
| Cryptography | SHA-1 and SHA-256, AES, PCLMULQDQ, GFNI, VZEROUPPER |
| Floating point | single and double precision: arithmetic, FMA, comparisons, rounding, conversions |

An instruction that isn't covered asks for `Need::never`, which can't be shown. So nothing can be proved about code that has
it, and nothing wrong either.

**Not covered**

- Locked forms, and XCHG and XADD with memory. Other threads can see these, so they belong to the work on several threads.
- RCL and RCR, LEAVE, POP to memory, JRCXZ and LOOP, LAHF.
- FS and GS, 32-bit addresses, and the APX forms.
- LODS, CMPS and SCAS. MOVS and STOS downwards (DF set), and MOVS between ranges that overlap.
- 16-bit BSWAP, and SHLD and SHRD by more than the width: the result is undefined.
- AVX-512, MMX, x87, gathers, masked moves, non-temporal stores, PCMPESTRI and its relatives.
- Some SSE forms with an operand in memory (PUNPCKL and PUNPCKH, shifts by a count, MOVDDUP), VPBROADCAST from memory and
  VZEROALL. The processor may read only half of the operand of the first two. The VEX forms are covered.
- Some floating-point forms, listed [in the vector document](x86-vectors.md#floating-point-and-mxcsr).

## Adding one

**An instruction is a recipe:** what it reads, what it computes, and what it writes, in the order of the model's own code.
ANDN, in [`Recipe`](../../lib/x86/Thread/Recipe.hthr):

```
andn(size, dst, left, right, e) => {
    let sz = Size32Up::size(size);
    Recipe::told(Recipe::low(sz, left, |a| Recipe::regMem(right, |b| {
        let x = (BitVec::complement(a)) & b;
        Recipe::set(sz, dst, x, Recipe::change(bitFieldFlags(ChipResult::andn, x, false, Nil), e))
    })))
}
```

Everything else follows from the steps of a recipe, once for all instructions: what it does to a view (`Act`, `Eager`), what
it can't change (`Touches`), that it can be stopped by an interrupt and tried again (`Again`, `Mends`), and that the full
model does the same (`Insn/Run`). It used to take four places by hand for each instruction.

1. **The recipe**, in `Recipe`, `VecRecipe`, `CryptoRecipe` or `FloatRecipe`. Take the arithmetic from the model.
2. **One line that says that the model does this**, in `recipe_runs` in [`Insn/Recipes`](../../lib/x86/Thread/Insn/Recipes.hthr)
   or its neighbours. It's `Refl()` if the recipe has the same shape as the model's code.
3. **A feature**, if the instruction has a CPUID flag of its own. The model checks it, so there's nothing to write. A program
   lists it in its `features`.

A family that has no recipe yet also needs a line in each of [`InstrRecipe`](../../lib/x86/Thread/InstrRecipe.hthr) and
[`Insn/InstrRecipes`](../../lib/x86/Thread/Insn/InstrRecipes.hthr).

Most vector instructions are one function on two operands. For these the recipe is a call of `Operands::recipe` with that
function, and the proof is one of the general theorems in
[`Insn/VecRecipes`](../../lib/x86/Thread/Insn/VecRecipes.hthr).

**When a recipe isn't enough.** The steps are lists: `Ask` for what is read, and `Tell` for what is written. A new kind of step
(a new kind of operand, for example) needs a case in the files above, once. A step may stop halfway only if it is the last one
or nothing before it has changed anything, and `recipe_fits` computes whether that holds.

## String instructions

A processor may stop a `rep movsb` between any two bytes for an interrupt, with RCX, RSI, RDI and memory partly advanced, and go on
later. It may work in batches and store the bytes of a batch in any order that the model allows. A program proof sees none
of that. The instruction is one step, like any other:

| | Asks for | Afterwards |
| --- | --- | --- |
| MOVS | DF is clear, the target is writable, the source readable, and they don't overlap | RSI and RDI are past the ranges, RCX is 0 with REP, the bytes are copied |
| STOS | DF is clear, the target is writable | RDI is past the range, RCX is 0 with REP, the bytes are those of AL to RAX |

So the proof of [`memcpy` with `rep movsb`](../../lib/x86/Thread/Programs/RepMovs.hthr) has no loop and no induction, and its cost doesn't
depend on the length.

`Strings::gets_there` ([`StringSteps`](../../lib/x86/Thread/Insn/StringSteps.hthr)) shows that every run gets to the end, by
induction on what is left. A processor may also stop before it has done anything new, but then it sets RF, and not twice in a row.
The assumption that instructions aren't interrupted forever counts an instruction as done only when it has finished, not when it stopped
halfway.

### Who makes sure that the direction flag is clear

`rep movsb` copies upwards if the flag DF is clear and downwards if it's set. The calling rules on Linux promise that it's clear at each call. Compiled code doesn't believe that. Two ways not to are built and proved today:

- **Where it's needed:** `cld` stands right in front of the string instruction. Then nothing else in the program needs the flag, and a function without string instructions has no `cld`. This one stays (question 163, Minus, 2026-12-24).
- **At each border:** `cld` is the first instruction of a program, and of each function that others may call from C ([more](compiler-design.md#who-makes-sure-of-a-precondition)). It will be taken out.

A second `cld` is never wrong, only one too many. The rest is the same for both:

- **What a compiled function promises is a theorem:** if DF was clear at the call, it's clear at the return, as the calling rules ask. In the proofs it's the field `up` of `Holds`, `Home` and `Arrived` ([frame](../../lib/native/machine/frame.hthr), [direction](../../lib/native/machine/direction.hthr)). No instruction that the compiler writes sets the flag.
- **After a system call it's cleared again**, since our machine says nothing of the flags there. That is one byte.
- **The programs written by hand** in [`lib/x86/Thread/Programs`](../../lib/x86/Thread/Programs) are called as the calling rules say. So a clear flag is part of `Called`, and it's part of `HasReturned` that they give it back ([Calls.hthr](../../lib/x86/Thread/Calls.hthr)).

The library's `copy` can then be `rep movsb` without a test (question 170). [A loop that copies by hand](../../issues/optimizer-loop-that-copies.md) comes after it.

## What checking costs

For code without jumps, in thousands of steps:

| Instructions | Moves | Additions | Vector additions | Every 4th a load |
| ---: | ---: | ---: | ---: | ---: |
| 32 | 141 + 67 | 199 + 95 | 190 + 145 | 202 + 94 |
| 64 | 263 + 126 | 378 + 182 | 351 + 278 | 388 + 179 |
| 128 | 506 + 244 | 735 + 355 | 675 + 544 | 778 + 349 |

The first number is the elaborator's and the second the kernel's. Each instruction uses the result of the one before. It's linear,
with 4 to 6 thousand steps of the elaborator and 2 to 4 thousand of the kernel for each instruction. That the bytes
decode takes the kernel about 130 more.

Two causes made this quadratic, and both are gone:

- The elaborator renumbered the variables of a value again each time that value was handed on. For vectors, which are kept as
  long terms, that was most of the work.
- A proof has a part for each need, and the kernel ran the rest of the path again for each of them
  ([issue](../../issues/k1-nested-pairs-compute-their-type-again.md)). Now a path collects its needs and asks for them at its end.

A declaration may take 10 million steps, so about 1,500 instructions fit in one path. The code after an `if` is followed once for
each way, so several `if`s in a row need stops where they meet.

**What is slow today is comparing two long values** in the wrong form. If the kernel sees two calls of the same function, it compares
their arguments. If one side is a field of a record or a function written out in place, it computes both
([issue](../../issues/k1-projection-against-a-slice.md)), and for 256 bits that's millions of steps. `Made::one`,
`Operands::applied_is` and the theorems in `LaneBits` and `Quads` are stated so that this doesn't happen. If a proof about
vectors runs out of steps, look there first.

## Programs

Each is proved from its bytes to the full machine, in [`Programs`](../../lib/x86/Thread/Programs):

| Program | Shows |
| --- | --- |
| [`Popcount`](../../lib/x86/Thread/Programs/Popcount.hthr) | a bit trick: the number of set bits without POPCNT |
| [`MulRow`](../../lib/x86/Thread/Programs/MulRow.hthr) | two carry chains at once, with MULX, ADCX and ADOX |
| [`MemchrAvx`](../../lib/x86/Thread/Programs/MemchrAvx.hthr) | 32 bytes at a time, with two loops |
| [`SumLanes`](../../lib/x86/Thread/Programs/SumLanes.hthr) | a plain `for` loop over 32-bit words, eight at a time with SSE2, by the library's theorem about lanes |
| [`Sha256Rounds`](../../lib/x86/Thread/Programs/Sha256Rounds.hthr) | four rounds of SHA-256, against the library's specification |
| [`Sha256Blocks`](../../lib/x86/Thread/Programs/Sha256Blocks.hthr) | SHA-256 of any number of blocks, from the bytes of the message, with a loop in a loop |
| [`AesBlock`](../../lib/x86/Thread/Programs/AesBlock.hthr) | one block of AES in either direction, for keys of every size |
| [`GhashBlocks`](../../lib/x86/Thread/Programs/GhashBlocks.hthr) | the hash of GCM over any number of blocks, with PCLMULQDQ |
| [`RepMovs`](../../lib/x86/Thread/Programs/RepMovs.hthr), [`RepStos`](../../lib/x86/Thread/Programs/RepStos.hthr) | `memcpy` and `memset` in one repeated instruction |
| [`MulAdd`](../../lib/x86/Thread/Programs/MulAdd.hthr) | `a * b + c` on doubles, for every rounding mode |
