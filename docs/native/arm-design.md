# ARM: where the model of the processor comes from

Status: **proposed, 2026-12-24, please object.** Nothing is built. This is the first step of thread 145. The second, the view of one thread, waits for a yes to it.
"ARM" here means A64, the 64-bit instructions, as an ordinary program sees them. Every source below was read at the commit that its link names.

## In short

- **Rattle has no ARM model.** Its [notes](https://github.com/anthropics/rattle/blob/3237c1496bb7/rattle/logic/semantics/README.md) only mention what ARM would need. So the way that gave us `lib/x86` isn't open here.
- **Recommended source: [arm64-hol](https://github.com/SequentAI/arm64-hol/tree/b6f5a05)**, rewritten in Heather by hand, integers first. It is small, it has every integer instruction that a compiler needs, it has recorded answers of real
  processors, and its authors relate it to Arm's own specification by proof. Its licence allows this if the notice stays (question 271).
- **The model is the view.** What an instruction does to one thread's registers and bytes is written down once, as `Act` is for x86, and that function is what we test and what the compiler's proofs use.
- **What we give up at first:** on x86, the view of one thread is *proved* from a machine with several processors. On ARM there is no such machine to translate yet. Minus wants it proved here too (2026-12-24), so we have to write one before ARM becomes a target.
- **Of the 12,157 lines of the compiler's last step, 6,701 name nothing of x86, or next to nothing.** Most of the others are behind two records that exist already.

## The models that exist

| Model | User-mode instructions | Tested against real processors? | Licence | In Heather |
| --- | --- | --- | --- | --- |
| [sail-arm](https://github.com/rems-project/sail-arm/tree/329d500) 9.4, made by a program from Arm's own specification | all, and the whole system | An older version, 8.3, ran 15,400 programs of Arm's test suite. 24 came out differently than in Arm's own model. SIMD wasn't among them ([paper, §7](https://www.cl.cam.ac.uk/~pes20/sail/sail-popl2019.pdf)). For 9.4 we found no numbers | BSD 3-Clause *Clear*, which says outright that it grants no patent rights | 464,000 lines, of which 110,000 for the base. Too large to read, or for a proof about each instruction. **Best as the judge** |
| **[arm64-hol](https://github.com/SequentAI/arm64-hol/tree/b6f5a05)**, HOL4 | all integer instructions and branches but pointer authentication, loads and stores but the atomic and ordered ones, integer SIMD, AES and SHA | **13,336 recorded steps** of real processors (it isn't said which), 2,064 of them integers, branches, loads and stores. [Proofs](https://github.com/SequentAI/arm64-hol/blob/b6f5a05/asl-equiv/README.md) that relate it to sail-arm 9.4, for the integer part in both directions with listed gaps | BSD 3-Clause | 1,644 lines with encoder and decoder. An earlier version was [translated once](../../vendor/sequent-isa/README.md), for the previous toolchain |
| [L3 model](https://github.com/HOL-Theorem-Prover/hol/tree/f663364/examples/l3-machine-code/arm8) in HOL4, which CakeML's compiler uses | integers, branches, loads and stores, also ordered and exclusive ones. Little floating point, no SIMD | We found no record. Proofs relate it to Arm's 8.6 specification | BSD 3-Clause | about 3,100 lines of source in its own language |
| [s2n-bignum](https://github.com/awslabs/s2n-bignum/tree/59d970d), HOL Light | what its cryptography needs. **No division**, no call through a register | random cases on a processor, or on QEMU. Compared with Sail by proof, which found one error | Apache-2.0, ISC or MIT-0 | about 6,800 lines |
| [LNSym](https://github.com/leanprover/lnsym/tree/9dbef10), Lean 4 | integers **without division**, some loads and stores, SIMD, AES and SHA | random cases on an Apple processor, in its GitHub runs | Apache-2.0 | closest to Heather's language |
| [ArchSem](https://github.com/rems-project/archsem/tree/5905223), Rocq | takes the instructions from Sail | not looked at | BSD 2-Clause | **What several processors see of each other's memory.** Later, for threads |

Arm also publishes its instructions as data, [under BSD 3-Clause](https://kernel.googlesource.com/pub/scm/linux/kernel/git/maz/AARCHMRS/+/HEAD/docs/notice.html). We couldn't confirm that the free package says what the
instructions *do*. It has all encodings, so it can check our decoder.

**Licences.** Heather already keeps BSD 3-Clause files, with their notice, in [`vendor/sequent-isa`](../../vendor/sequent-isa/README.md) and in `lib/x86/Tests/Recorded.hthr`. No code of any of these models has been copied for this page.

## One instruction

`adcs x4, x1, x2` adds two registers and the carry, and sets the flags. Arm's specification has a function for this, `AddWithCarry`. In Heather it could be:

```heather
fn add_with_carry<n: Nat>(x, y: BitVec(n), carry: Bool) → Pair<BitVec(n), Nzcv> {
    let r := BitVec::add_bits(x, y, carry);
    let sx := BitVec::sign_bit(x);
    let sy := BitVec::sign_bit(y);
    let sr := BitVec::sign_bit(r);
    (r, Nzcv::mk(sr, BitVec::eq_bit(r, 0), BitVec::carry_out(x, y, carry), Bool::and(Bool::same(sx, sy), Bool::xor(sx, sr))))
}

theorem overflows: add_with_carry::<64>(0x7fffffffffffffff, 1, false) = (0x8000000000000000, Nzcv::mk(true, false, false, true)) { Refl() }
```

This was tried. We ran the instruction in QEMU on four inputs, and Heather proves the same four results. With one digit wrong in a result, Heather refuses it. That is the whole method of testing, in small.

Two things are simpler than on x86. The integer instructions leave no flag undefined, so `Undefined` isn't needed for them. And every instruction is four bytes long.

## What is the same for both processors

Measured on `master` at `68787615b`. "Names nothing" means that no line but the imports has a register, flag, size or instruction of x86. It is a count of words, not a proof that the file works for ARM.

| Part | Lines | For ARM |
| --- | ---: | --- |
| `lib/native`: the language and the reader | 2,875 | the same |
| `lib/native/object` | 1,251 | the same, but for one number (the processor, 62) and how a call is patched |
| `machine/`, 13 files that name nothing (`flow`, `landed`, `assign`, `callee`, `shows`, …) | 2,855 | the same |
| `machine/`, 11 files with at most 7 such lines (`plan`, `slots`, `know`, `compiled`, …) | 3,846 | the same, once the number of registers, 15, is a parameter |
| `machine/`, 15 other files (`ins`, `facts`, `select`, `words`, `x86`, `frame`, …) | 5,456 | seven files with 2,389 lines are written anew: `ins`, `facts`, `does`, `frame`, `called`, `x86`, `encoded`. The others need the compiler's own names for sizes and conditions |
| `lib/x86/Thread`: `Ranges`, `Arith`, `Bytes`, `Words`, `Count`, `Pieces` | 773 | the same. They are about bytes at addresses |
| `lib/x86/Thread`: the rest | 13,615 | new. It should be much less, since at first there is no larger machine to prove it from |

**The seam is there already.** [`laid.hthr`](../../lib/native/machine/laid.hthr) has two records. `Shown` says what a view has to do with a state of the compiler, and `Written` which lines an instruction becomes, with
the proof that they do it. Layout and loops only use these. What they still take from x86 is `View`, `Eventually`, `Code` and `Cond`. So the view for ARM should have the same names and the same shape, and then these four
become parameters. [The issue](../../issues/backend-target-interface.md) for that belongs to the thread of the machine code. Step 2 changes nothing in `lib/native`.

**Do the compiler's own 15 instructions fit ARM?** On paper, yes, each in one to about five lines:

| What x86 does | On ARM |
| --- | --- |
| `add a, b` writes over `a` | `add a, a, b`. Right, but it wastes ARM's third operand. An optimization for later |
| a constant of 64 bits in one instruction | up to four instructions, or a table |
| 8 and 16 bits: the upper bits stay | the result goes to a spare register, then `bfi` puts it in place |
| `div` with fixed registers | `udiv`, then `msub` for the remainder, with any registers. Dividing by zero gives 0 and doesn't stop the program |
| `[base + index * 4 + 20]` | one more addition. Index and constant don't go together |
| `call` puts the return address on the stack | `bl` puts it in `x30`, so a routine that calls has to save it. **The largest change**: `frame` and `called` count on the stack |
| 15 usable registers | about 28. The compiler can start with 15, which leaves spare ones for the lines above |
| the condition "parity" | doesn't exist. The compiler never asks for it, so its own type of conditions shouldn't have it |

## What the view assumes

As on x86: nobody else writes the thread's memory, addresses are in the lower half, code doesn't change, and the kernel brings the thread back as it was. ARM adds three things:

- **The stack pointer is a multiple of 16** wherever it is used as an address. This becomes a `Need`, like the right to read a byte.
- **ARM may reorder loads and stores.** Only *other* processors can see that. A thread alone sees its own stores in order, by the rules of the architecture. On x86 we have this as a theorem, `one_thread`. On ARM it is an assumption until there is a model
  with several processors. ArchSem shows how to state one.
- **Options of newer processors are off**: tags on memory, signed pointers, checks of jump targets.

## Testing without an ARM machine

| Way | What it shows | Cost |
| --- | --- | --- |
| **Replay the 2,064 recorded steps** | our model agrees with real processors, on 31 of arm64-hol's 34 kinds of such instructions. The three without a record are new ones, such as `abs` and `min`. This worked for x86 with [6,280 cases](rattle-x86-port.md#checking-it-against-real-processors) | small: a script like `replay.py` |
| **QEMU**, on any computer | many random cases, whole programs that the compiler wrote. QEMU can be wrong too, so a difference is a question, not a verdict | the random cases are ready: `scripts/arm64/cases.py`, below |
| **A real ARM processor at GitHub** | the same random cases, on hardware. GitHub gives [ARM machines](https://docs.github.com/en/actions/reference/runners/github-hosted-runners) to public repositories without charge, and this one is public | a workflow that is started by hand (question 272) |
| Arm's list of encodings | our decoder knows each word, or says that it doesn't | later |

A recorded step has the stack pointer, the flags, four registers, four SIMD registers and 64 bytes of memory. It can't show that some other register changed. The random cases compare all of them.

### The random cases

[`scripts/arm64/cases.py`](../../scripts/arm64/cases.py) takes an instruction from a [list](../../scripts/arm64/forms.py), fills registers, flags and memory at random, runs the one instruction, and compares every register, the flags, the vector registers and 128 KiB of memory with what was there before. The list has 118 ways to write an instruction: integers, branches, loads and stores. It is written from Arm's manual, and the assembler makes the bytes, so no model decides what is tried. There is no Heather in it yet: a model is tested by writing its answers into the same kind of file, and `compare` shows the differences.

What was done with it on 2026-12-24, all in QEMU 8.2.2:

| Check | Result |
| --- | --- |
| 54 answers worked out by hand from the manual | all equal |
| 1,000,000 random cases: only what the instruction names has changed | true for all 998,877 that QEMU can answer |
| Errors that were put into the answers of 3,000 cases | all found |

This shows that the tester works, not that QEMU calculates correctly: only the 54 cases check the results themselves. No ARM processor has run it yet. The script is made for that too, but this part is untested (question 272).

It already found two things that a model has to decide:

- **Linux lets a program put anything into the top byte of an address.** `ldr x0, [x1]` reads the same with `x1 = 0xab00002a5c36fe00` as without the `ab`. A model with plain 64-bit addresses says that there is no such memory. That is safe, but then it is a rule of ours and not of the processor.
- **QEMU doesn't check that the stack pointer is a multiple of 16** when it is used for memory. A processor under Linux stops the program. The script gives no answer in these cases, so only a real processor can test this rule.

## Order of work

1. This page, and a yes to it.
2. `lib/arm64`: registers, `View`, `Act`, `Need`, encoder and decoder, for integers, loads, stores and branches, with the notice of arm64-hol. The recorded steps are replayed as each family is added.
3. `Eventually`, `Program::run` and the rule for loops, with the names that `lib/x86/Thread` has. `sum` and `memchr` proved from their bytes, as the first users.
4. A machine with several ARM processors, and the theorem that one undisturbed thread sees what the view says, like `one_thread` on x86. See below.
5. Then the back end, with whoever has the machine code.

**Why step 4 is work.** On x86 this machine came with Rattle's model, and we translated it. For ARM we would write it from ARM's published rules. ARM lets a processor do loads and stores in nearly any order, as long as the thread itself
can't tell, so there is more to describe than on x86. The theorem for one thread is the easy part: "a load gets what the same thread stored last" is close to a rule of the architecture. The hard part is to be sure that the machine as a
whole allows everything that real processors do. [ArchSem](https://github.com/rems-project/archsem/tree/5905223) shows how such a machine is stated, and the published small tests with two threads can be run against it. Threads need the same machine later, so none of this is extra.

Nothing waits for ARM, so no program is offered with an assumed view in the meantime.

**The view asks for as little as it can.** Minus, 2026-12-24: "do the minimal proven model, with less assumptions than we can make for x86-64. So that things are proven against a restricted model." So the view of step 2 only promises what programs of one thread need: a load gets the last store of the same thread to these bytes, and
nothing is said about when others see it. Programs and the back end are proved against that. Step 4 then has little to prove, and whatever ARM allows beyond it can't make a proof wrong. The same small view may serve x86 (see [linked views](../../issues/linked-views.md)).

## Questions

- **270. Is an assumed view enough at first?** No, it is proved, as on x86 (Minus, 2026-12-24). That is step 4 above.
- **271. May `lib/arm64` be under BSD 3-Clause?** It would be a rewriting of arm64-hol, so its notice stays. Unlike Apache-2.0, the licence says nothing about patents. (a) Yes. *Recommended.* (b) LNSym or s2n-bignum instead, which are Apache-2.0. Both lack
  division, and neither has recorded answers to replay.
- **272. May a test run on GitHub's ARM machines?** Started by hand, never on each push. *Recommended: yes.* Without it, the recorded steps and QEMU remain.
