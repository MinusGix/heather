# Vectors in the one-thread view

How `View` shows the vector registers, and what a proof about vector code looks like. The view itself is in
[section 11 of the compiler design](compiler-design.md#11-the-machine-underneath). The code is
[`Vecs`](../../lib/x86/Thread/Vecs.hthr) for the registers, [`VecSteps`](../../lib/x86/Thread/VecSteps.hthr) for what an
instruction reads and writes, and `VecRecipe` and `CryptoRecipe` for the instructions.

## The registers

`View.vec` has YMM0 to YMM15. Each is one of two things:

```
inductive Ymm {
    whole(x: Bits(256)),
    halves(low, high: Bits(128))
}
```

| Written by | The register is then |
| --- | --- |
| a 256-bit instruction (VEX) | `whole(x)` |
| a 128-bit instruction with VEX | `halves(x, 0)` |
| an SSE instruction | `halves(x, high(old))`: the upper half stays |

Reading a register as it was written gives back that value and not a piece of a sum of pieces. This matters because
a proof compares values: with one `Bits(256)` for each register, an XMM instruction would read
`slice(append(high, x), 0, 128)`, and every later value would carry that around.

**Lanes aren't part of the view.** A register is bits, and an instruction on bytes and one on quadwords can use the same
one. What a proof needs about lanes are theorems about bits, in [`LaneBits`](../../lib/x86/Thread/LaneBits.hthr), for
lanes of any width: lane `i` of a lane-by-lane result is the function of the lanes `i` (`Lanes::zip`, `Lanes::map`), a
lane of a word in memory is what lies at its place (`Bytewise::lane_there`), and so on.

**What the view says nothing about:** XMM16 to XMM31, the bits from 256 on, and the mask registers. Only AVX-512 can name
them. A VEX instruction clears the bits from 256 on, and the view doesn't say that either. Adding AVX-512 later means
one more way to write a register (`wide`), 16 more registers and 8 masks. Nothing that's proved today would change.

**Features.** Vector instructions fault if the operating system hasn't turned on the registers. So the first thing that
an instruction asks for is `Need::uses(sse2)` or `Need::uses(avx)`, and the thread's rights say which it has. An instruction with
a CPUID flag of its own asks for that too: `Code::RightWith(features, code)` lists what the code uses, and
`Rights::using(own, features)` are the rights with them.

**Alignment.** An SSE instruction with an operand in memory needs an address that's a multiple of 16, and the view asks for
that (`Need::holds`). With VEX, and for `MOVDQU` and its relatives, it doesn't. The view asks for it for SHA instructions
too: the model lets AMD's processors take any address there and Intel's not, and a program should run on both.

## Long values stay folded

A vector result written out is thousands of steps of computation. The kernel must never do them just because two views are
compared. So an instruction's result is `Made::by(f, x)`: the instruction's function and its operands, which nothing
unfolds. `Made::is` says that it is `f(x)`, for the place in a proof where that matters.

So checking a path takes the kernel the same number of steps for each instruction, whatever it computes. For code where each
vector instruction depends on the one before, that's [about 4,000](x86-instructions.md#what-checking-costs).

## `memchr`, 32 bytes at a time

[The program](../../lib/x86/Thread/Programs/MemchrAvx.hthr) has the same specification as the loop over bytes. Its main loop, with
32 copies of the byte in YMM0:

```
loop:  mov rcx, rdx ; sub rcx, rax ; cmp rcx, 32 ; jb tail
       vpcmpeqb ymm1, ymm0, [rdi+rax]
       vpmovmskb r8d, ymm1
       test r8d, r8d ; jne found
       add rax, 32 ; jmp loop
found: tzcnt r8d, r8d ; add rax, r8 ; add rax, rdi ; vzeroupper ; ret
```

1. **The values.** `mask(v, i, old)` is the term that `Program::run` finds in R8 after `VPMOVMSKB`, written down as a
   definition. One theorem says what it means, `mask_is`: bit `q` is whether byte `i + q` of the buffer is the one that's
   sought. It takes `Packed::equal_lanes`, which holds for lanes of any size.
2. **The path.** `Program::run` goes through the loop once. It asks for the right to read 32 bytes, and gives two cases for each jump.
3. **Not found:** all 32 bits are zero (`Bits::test_none`), so none of the 32 bytes is the one, and the invariant moves on by 32.
4. **Found:** `Bits::test_some` says that TZCNT gives the lowest bit that's set. So that byte is the one, and none before it is.

The invariant is the one of the loop over bytes: `i` bytes are done, `k` are left, and none of the first `i` is the one. A
second loop does the last bytes one by one.

## SHA-256

[Four rounds](../../lib/x86/Thread/Programs/Sha256Rounds.hthr) are proved against `std::crypto::sha2`, the specification that the
library already had. The state is eight words in memory in their usual order, so the code has to shuffle them into the order
that `SHA256RNDS2` wants and back. [`Quads`](../../lib/x86/Thread/Quads.hthr) keeps track of that: `Quad(x, a, b, c, d)` says
that `x` has these four words, and there's a theorem for each instruction that moves them.

[A whole message](../../lib/x86/Thread/Programs/Sha256Blocks.hthr) takes 229 bytes of code: a loop over the blocks, and in it a loop with
four rounds in each turn. The proof has three layers, and each knows only the one below:

1. [`ShaWords`](../../lib/x86/Thread/ShaWords.hthr) says what each instruction leaves in its four lanes. SHA256MSG1, PALIGNR, PADDD and
   SHA256MSG2 together are `Sha2::next_four`, the function in [the library](../../lib/std/crypto/sha2_schedule.hthr) that makes four words of the
   message schedule from the sixteen before.
2. [`ShaState`](../../lib/x86/Thread/ShaState.hthr) says that one turn of the loop is `Sha2::turn` of the library, for all six registers at
   once, and [`ShaBlocks`](../../lib/x86/Thread/ShaBlocks.hthr) that PSHUFB gives the words of a block as the standard reads them.
3. The program is left with addresses and counting. Its invariant is the library's own, `Sha2::Turned`.

So nothing about bits is in the proof of the program, and the kernel never computes a lane there.

## AES and GCM

`std::crypto::aes` is the cipher as FIPS 197 writes it, and [`AesRounds`](../../lib/x86/Thread/AesRounds.hthr) says of each
instruction which part of it that is. AESENC is one round. AESDEC is a round of the standard's *equivalent inverse cipher*, where
the keys in the middle go through AESIMC first. AESKEYGENASSIST has the two words that the key schedule needs.
[The program](../../lib/x86/Thread/Programs/AesBlock.hthr) is one loop for both directions and all sizes of keys.

GCM reads the bits of a block in the opposite order from PCLMULQDQ. Most code turns the bits around, or shifts every product by one.
[`std::crypto::ghash`](../../lib/std/crypto/ghash.hthr) needs neither: multiplying as the processor does gives the product of the standard, except
that it's off by one fixed factor. So one stores the key times `x`, once. The theorem is `Gcm::reduced_times`, and
[the program](../../lib/x86/Thread/Programs/GhashBlocks.hthr) takes six products for a block.

## Floating point and MXCSR

Single and double precision are covered, with SSE and VEX, for scalars and packed lanes: arithmetic, square root, FMA,
minimum and maximum, comparisons, rounding, and conversions between floats, integers and general registers.

MXCSR has settings (rounding mode, exception masks, and two that treat tiny numbers as zero) and six flags that say which
exceptions were raised. **The view has the settings, in `kept.mxcsr`, and not the flags.** They always read as clear there. No
instruction that's covered can see them, and [`FloatSteady`](../../lib/x86/Thread/FloatSteady.hthr) proves for each kind of
operation that they make no difference to a result. So a program can't learn from the view which exceptions were raised, and
STMXCSR and LDMXCSR aren't covered.

**All six exceptions have to be masked:** `Mxcsr::masksAll(v.kept.mxcsr) == true`. Then no instruction can fault. Each asks for
all six and not only for those that it can raise, so that they all ask for the same thing. A program starts with
MXCSR = 0x1F80, and there the need is `Refl()` (`Mxcsr::usual_masks`). No covered instruction changes the settings, so a function takes
this once, as an assumption about its caller.

**The result is the model's own function** of the settings and the operands, folded like every vector result. So a theorem about
a program holds for every rounding mode, and says which one through `v.kept.mxcsr`. What an instruction does with a lane
has a name, such as `Lanewise::arith(op)`, and the instruction and the theorems about results use the same name. With the
function written out twice, comparing two results would compute with floats.

[`FloatValues`](../../lib/x86/Thread/FloatValues.hthr) says what a program needs to know: `lowest_value` for scalars, `packed_value`
for lane `j`, and `Double::after_is` for one operation after another. [`MulAdd`](../../lib/x86/Thread/Programs/MulAdd.hthr) proves
`a * b + c` for doubles with them.

**Not covered:**

| What | Why |
| --- | --- |
| HADDPS, HADDPD, HSUBPS, HSUBPD, DPPS and DPPD without VEX | the model lets the processor start them again if they raised a new flag, and the view doesn't have the flags |
| The same with VEX, except VDPPS | they need one more step. They were left out so that the family stays together |
| VDPPS | its result for NaNs is undefined in the model |
| The estimates (RCPPS, RSQRTPS), half precision, AVX-NE-CONVERT | no program has asked for them |
| LDMXCSR | it changes `kept`, which the theorems about whole functions treat as fixed |
