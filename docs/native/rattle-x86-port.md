# The x86 model in `lib/x86`

`lib/x86` is Rattle's x86-64 model, translated into Heather by a script. It is
the statement of what the processor does that Heather's compiler will be proved
against. [Why we chose it, and what comes next](rattle-x86-model-design.md).

Upstream is [anthropics/rattle](https://github.com/anthropics/rattle) at
`3237c1496bb7566637d2bacf51c67d8c984d4e56`. File layout, names and comments are
upstream's.

## What is there

| Part | State |
| --- | --- |
| Decoding bytes to instructions, and encoding them again | translated |
| What every instruction does: integer, vector, x87, cryptography, tiles, system, virtual machines | translated |
| The multiprocessor machine: store buffers, page walks, caches of translations, interrupts, guests | translated |
| The interpreter that runs that machine | translated |
| The approximations that particular chips compute, and which chips the model claims | translated |
| What upstream's 12 published theorems say | translated, as statements |
| That the encoder and the decoder agree: 6 of the 12 theorems | [proved](#the-encoder-and-the-decoder-agree) |
| The other 6: memory ordering, the interpreter, larger instruction sets and profiles | not yet |

That is 6,745 definitions in 353 of upstream's files, one of its two examples, and 47 of
its 84 files of proofs. Everything checks with `--deny-axioms`. Nothing was replaced by a
stub. Two small proofs are left out, listed below.

[Examples/Add.hthr](../../lib/x86/Examples/Add.hthr) follows one instruction the
whole way: the bytes `48 01 C8` decode to `add rax, rcx`, and running that on any
processor, from any registers, leaves the sum in `rax`.
[Examples/StoreBuffering.hthr](../../lib/x86/Examples/StoreBuffering.hthr) is
upstream's own: two processors each store to one address and load the other. The
kernel runs the whole machine for that and shows both classic outcomes.

## Translating

```
scripts/rattle-import/translate.py RATTLE_CHECKOUT OUTPUT_FOLDER all
```

It writes the files that hold those definitions and everything they need. Copy
them over `lib/x86` and format those files. To translate less, name definitions
instead of `all`. For the proofs, name the theorems:

```
scripts/rattle-import/translate.py RATTLE_CHECKOUT OUTPUT_FOLDER \
    X86.Proofs.Encode.RoundTrip.{encodeDecodes,encodingsDecode,encodeComplete} \
    X86.Proofs.Encode.RoundTrip.{encodePortablyDecodes,portableEncodingsDecode,encodePortablyComplete}
```

From that output, copy only the `Proofs` folder. The other files in it have just what the
proofs need. `Proofs/{Native,Laws,Members,Published,Encode/Digits}.hthr` are ours and aren't written by
the script, so keep them. Format twice, because
[one pass isn't always enough](../../issues/fmt-type-starting-with-a-block.md). On 2026-12-23
both commands gave the files that are here. The definitions differ in line breaks, since the
formatter now splits long records and they were last formatted before that. **Don't edit a file marked "Translated from"**: change the script. When
the script meets something it can't express, it stops and says where.

## The encoder and the decoder agree

[`Proofs/Published.hthr`](../../lib/x86/Proofs/Published.hthr) proves these, exactly as
`Theory/Theorems` states them:

| Theorem | What it says |
| --- | --- |
| `EncodeDecodes` | If the encoder gives bytes for an instruction, they decode to it. |
| `EncodingsDecode` | So does every other encoding that the encoder knows of. |
| `EncodeComplete` | If some bytes decode to an instruction, the encoder gives bytes for it. |
| `EncodePortablyDecodes` | Bytes from the portable encoder decode to the instruction on either vendor, and on chips with more features. |
| `PortableEncodingsDecode` | So does every other portable encoding. |
| `EncodePortablyComplete` | If every dialect that extends the base has an encoding of the instruction, the portable encoder gives bytes for it. |

The proof is upstream's: the same files, lemmas and names, about 3,000 theorems. The
script `proofs.py` translates each lemma's statement like any other type. In its proof,
`match`, function calls and constructors stay as they are. A chain of rewriting steps, or
a call of a solver such as `grind_qf`, becomes one call of
[`ground`](../tactics/ground-design.md), a tactic made for this. It gets the lemmas that
the step names and the functions that upstream unfolds there.

**Proofs by hand.** Where that didn't work, the proof is in
[`scripts/rattle-import/by-hand`](../../scripts/rattle-import/by-hand), and the translated
file says "By hand." above it. That is so for 291 of upstream's theorems. Many of them
unfold large terms, where `ground` or the kernel would take too long, or recurse on a
proof that something is in a list. The statements are still upstream's: on 2026-12-23 they
were compared with what the script translates, and only the names of variables differ. The
small lemmas above such a proof are ours. The script reports an entry there that no longer
names anything.

**What else is different in the proofs:**

- Upstream's `DecidableEq` carries a proof that the test is right. Here
  [`Proofs/Equality.hthr`](../../lib/x86/Proofs/Equality.hthr), written by the script, and
  `Proofs/Laws.hthr` have those proofs for every type that is compared.
- `Proofs/Encode/Digits.hthr` says that fields packed into a byte can be read back, for any
  list of fields. The five theorems about prefix bytes in `Proofs/Encode/Head.hthr` use it.
- Upstream proves `decodes_arithmetic_alu` once for each operand size, `alu_b8` to `alu_b64`.
  Here one proof does for all four, and those theorems don't exist.
- `Proofs/Members.hthr` takes a list apart where upstream takes apart the proof that
  something is in it.
- A row of the opcode maps that is too much work for one theorem gets a theorem for each
  line, such as `encodes_row0F0x_3` (`SPLIT` in `proofs.py`).
- `Proofs/Unfold.antt`, 5,872 lines of names to unfold, isn't needed. Heather's kernel
  computes without such a list.

## Every difference from upstream

A difference that isn't in this list is a mistake.

**Written by hand.** Eight upstream files are replaced by six of ours, over Heather's
own types: `Init`, `Init/Basic`, `Std/Nat`, `Std/Int`, `Std/Fin`, `Std/BitVec`,
`Std/Empty` and `Base/Prelude`.

| Upstream | Here | Why |
| --- | --- | --- |
| a word is a number below 2^n | `BitVec(n)`, n bits | Heather has one word type |
| `DecidableEq` carries a proof that its answer is right | only the answer, `beq` | the definitions never use the proof |
| `⊥`, `A ⊎ B` | `Bottom`, `Sum<A, B>` | Heather has no such notation |
| `==`, `<ᵇ`, `≤ᵇ`, `x # n`, `x +++ y` | `beq`, `blt`, `ble`, `bv(x, n)`, `BitVec::append` | the same |
| `>>=`, `>>` | `bind` | the same |
| `≤`, `<` and `∈` as statements | `Le`, `Lt`, `Member` | the same |
| `Fin n` is a number with a proof | `Fin(n)` in `Std/Fin`, built the same way | the same |
| a shift by more than the width | the count is capped at the width first | the same result, and a count of 2^63 costs nothing |

**In every translated file.**

| Upstream | Here | Why |
| --- | --- | --- |
| a function's `where` helpers | functions beside it, such as `promotedMove_match` | Heather has no `where` |
| constructors that leave the size out, `low r` | the size is an argument, `low(_, r)` | Heather's constructors take it openly |
| several equations for one function | one `match` | the same meaning |
| `deriving DecidableEq` | a written-out comparison | see `DecidableEq` above |
| `-` and `?` in names | `_` and `_opt` | Heather's names don't allow them |
| names that are Heather keywords | `_` added | the same |
| a table joined as `(a ++ b) ++ c` | `append(a, append(b, c))` | the same list, without taking each element through every `append` |
| `Σ` types, `Set₁` | `Sigma(\|x: A\| …)`, `Sort(1)` | Heather's spelling |
| `&&` and `\|\|` without brackets | brackets as upstream's Lean groups them | to be sure of the grouping |
| arguments that upstream infers from a hidden type | `_` | the same |
| two files declare the same name, such as `Tlb::setDirty` | `import … ::{ Tlb::setDirty }`, or the full path | a Heather import covers what its module imports too |
| a file has one namespace | namespaces close and open again | this keeps upstream's order |

**Left out.** `Table.ext` says that two tables with equal entries are equal, which Heather
can't prove for functions. `StoreBuffering.bothZero` needs upstream's proofs about the
interpreter. So does upstream's example `Add`. Ours is a different one.
`GetsField.evident` only serves upstream's checks by evaluation, which are `Refl()` here.

**One place only.** `toReg` in `Decode/GeneralField.hthr` states its type, which
upstream leaves to be worked out.

## Checking it against upstream's Lean model

Upstream keeps the model twice, in Lean and in AnTT. Their testing covers the Lean
one, and we translate the AnTT one. So we compare with Lean, which covers both steps:

```
scripts/rattle-import/compare.py RATTLE_CHECKOUT decode|run|step|base
```

It samples random instructions, asks Lean for each answer, and has Heather's kernel
prove the same answer by computing it. Results on 2026-12-22, on Lean 4.36.0
(upstream asks for 4.33.1):

| Compared | Samples | Different |
| --- | --- | --- |
| Decoding, across all opcode maps and prefixes | 5,476 | 0 |
| Any instruction, from all 63 families: every register and every request to memory or the platform | 5,498 | 0 |
| Integer instructions, with more flags and edge values | 1,800 | 0 |
| The hand-written word, integer and number operations | 4,300 | 0 |

`step`, the second row, starts each instruction from a random but complete state: ring
0 or 3, an Intel or AMD chip, vectors with awkward floating-point numbers, tiles, x87.
Both sides answer what the instruction asks with the same made-up numbers. Each then
turns all requests and all registers into one number, and those must be equal. About
two in three instructions finish. The rest raise an exception, which has to be the same
one. One more sample, 64 inversions in a finite field at once, was too much work for the
kernel and stayed undecided.

With every expected answer changed (`--spoil`), all of them are refused. A smaller
sample of each kind is in [`lib/x86/Tests`](../../lib/x86/Tests) and is checked with
the library.

The first comparison found a real mistake: the script had dropped the brackets in
`(~a | b) & x`, so subtraction set the carry flag wrongly. It type-checked.

**What this doesn't cover:**

- The machine around the instruction: page walks, store buffers, interrupts, guests.
  Only `StoreBuffering` runs those so far.
- Where the manuals leave a result open, the model asks a question. The comparison
  answers it the same way on both sides, with one answer per sample.
- Some state isn't in the number, such as the tile data and the state of guests.
- A mistake that Rattle's Lean model makes too. The next section looks for those.

## Checking it against real processors

Two scripts give the model the same bytes and the same starting state as a processor,
and compare everything that was seen after it. Both use
[`Observe.hthr`](../../lib/x86/Tests/Observe.hthr): the model fetches and decodes the
bytes, runs them, gets its memory requests answered from a few pages, and lists what
differs. Heather's kernel then proves that the list is empty, or that it isn't.

```
cargo build --release -p heather-k1-cli
cargo build --release -p heather-k1-arena --example evaluate
scripts/rattle-import/replay.py WORKDIR
scripts/rattle-import/hardware.py run --count 6000
```

**`replay.py`** replays what Sequent recorded in the tests of
[x86-hol](https://github.com/SequentAI/x86-hol) (commit `4f90811e3f49`) on an AMD EPYC
9V74, a Zen 4. The model runs as `zen4`.

**`hardware.py`** runs random instructions on the processor of the computer it is on,
in user mode, in a process of its own with limits on time and memory. Only
instructions that CPUID reports are run, from a list. The run below was on a cloud
machine: GenuineIntel, "Intel(R) Xeon(R) Processor @ 2.30GHz", family 6, model 167,
stepping 1, under KVM. That model number is the hypervisor's. CPUID also reports
AMX-FP16, which of the chips in the model only Granite Rapids has, so the model runs
as `graniteRapids` with the features that CPUID reported.

On a processor without AVX-512 it reports differences that aren't real
([issue](../../issues/x86-hardware-check-without-avx512.md)).

**No difference was found.** Results on 2026-12-22:

| | x86-hol's recording | This run |
| --- | ---: | ---: |
| Cases | 6,280 | 6,006 |
| Proved to agree | 6,280 | 5,977 |
| Proved to differ | 0 | 0 |
| Undecided: the proof needs more than the 10 million steps a theorem gets | 0 | 29 |
| Not covered: the model makes no claim | 0 | 0 |
| Compared bits that the manual leaves open | 16, in 1 case | 1,063, in 767 cases |
| CPU time, without counting the open bits | 1,318 s | 2,078 s |

By kind, x86-hol has 5,143 `exec`, 516 `fp`, 441 `avx_fp` and 180 `avx` cases. This run
(seed 1) has 4,278 with the old encodings, 961 with VEX and 767 with EVEX, over 918
instruction names. In 372 of its cases the instruction faulted.

| | x86-hol, agree | This run, agree | This run, undecided |
| --- | ---: | ---: | ---: |
| add, compare and logic | 504 | 313 | – |
| AES, SHA, GFNI and carryless multiply | 221 | 307 | 6 |
| atomic exchange | 60 | 191 | – |
| bit manipulation | 290 | 235 | – |
| conversion | 129 | 283 | – |
| CRC32 | 21 | 313 | – |
| flags and conditions | 201 | 313 | – |
| floating-point arithmetic | 562 | 313 | – |
| fused multiply-add | 260 | 313 | – |
| gather, scatter and masked moves | 40 | 313 | – |
| invalid encodings | 4 | – | – |
| jumps and calls | 145 | 289 | – |
| mask registers | – | 313 | – |
| MMX | – | 313 | – |
| moves and stack | 395 | 313 | – |
| multiply and divide | 131 | 313 | – |
| shifts and rotates | 370 | 313 | – |
| string instructions | 92 | 313 | – |
| text comparison | 341 | 313 | – |
| vector integer, logic and moves | 2,514 | 313 | – |
| x87 | – | 290 | 23 |
| **All** | **6,280** | **5,977** | **29** |

**Undecided** is not agreement. In all 29 cases the kernel, given more steps, computed
that nothing differs, but there is no theorem. They are x87 arithmetic, and AES rounds or
inversions in a finite field on 512-bit registers.

**Bits left open.** Where the manual leaves a result open, the model has a rule for the
chip. Those bits were compared too, and the rules were right each time. If the model
leaves a choice even for one chip, the answer here is "no" or 0, and no case needed
another.

**Bits left out.** x86-hol didn't record 1,709 flags in 693 cases, because they are
undefined. It has MXCSR in 950 cases only. Its `avx_fp` cases that fault list the MXCSR
from before the instruction, so that isn't compared. In our own run only RF is left
out, which the return from a signal handler changes.

**One correction.** For a page fault at an address in the kernel's half, Linux always tells
user code that the page was there (`sanitize_error_code` in its `arch/x86/mm/fault.c`).
That is the operating system and not the processor, so `hardware.py` clears that bit of
the error code. That happened in 11 cases, and the script prints the number.

**Checking the check.** `--spoil` changes one thing in what was seen, such as one bit of
a register or of memory, or the fault. Of 859 spoiled cases (430 recorded ones and 429
of our own), none was accepted: 854 are proved to differ, and 5 are x87 cases too heavy
for a proof, where the kernel computes the planted difference.

[`Tests/Recorded.hthr`](../../lib/x86/Tests/Recorded.hthr) and
[`Tests/Hardware.hthr`](../../lib/x86/Tests/Hardware.hthr) hold a sample of each and are
checked with the library.

**What was not tested:**

- System instructions, anything in ring 0 to 2, 16- and 32-bit code, page walks, other
  processors, interrupts and guests.
- Instructions whose result doesn't follow from the state: RDTSC, RDRAND, CPUID and the
  like. Also XSAVE, FXSAVE, transactions, AMX tiles and Key Locker.
- The x87 functions whose results the manual only bounds: FSIN, FCOS, FPTAN, FPATAN,
  F2XM1, FYL2X and FYL2XP1.
- AMD's own instructions, and AVX-512 on AMD: x86-hol's cases have neither.
- Our own run was on one cloud processor under a hypervisor, so other chips and bare
  metal were not tried.
- A few thousand random states are few. Rare inputs of an instruction can still be wrong.

## Cost

Decoding needs the whole opcode table. The first decode in a file takes about 0.14 s
and later ones a few milliseconds. Checking the definitions from nothing takes about
80 s, and a few seconds when nothing changed. Most of those few seconds go into
[sorting out names](../../issues/many-imports-rescope-names.md).

With the proofs it takes about two and a half minutes from nothing on 16 cores, or eight
minutes of work for one core. More cores wouldn't help: the longest chain of imports takes
as long as the whole. The slowest file is `Encode/GetsBase`, with 45 s. `entry.hthr`
imports the proofs. To check the definitions alone, name the files that you need, such as
`Theory/Theorems.hthr`.

Repeated string instructions may prepare as many elements as RCX says, so running one
with a large RCX is slow, in Lean too.

Two terms on 64-bit words that look different but might be equal are slow to compare,
because the kernel unfolds them. State lemmas for words of any size `n`, as
`Examples/Add.hthr` does, and use them at 64.

## Licence

The translated files stay under Apache-2.0 and keep upstream's copyright lines. See
[`lib/x86/NOTICE`](../../lib/x86/NOTICE). `Tests/Recorded.hthr` has x86-hol's
observations, under Sequent's BSD 3-Clause licence, which is in the same file.
Upstream's notice says that some facts about particular chips and hypervisors come from
GPL sources such as Linux and Xen. One translated comment names such a source:
`Config/Choice.hthr` cites a Linux function for how INVLPGA behaves. It states the fact
and copies no code. That is still the only one, now that the chip and virtual machine
files are here. Checked on 2026-12-23: all 401 translated files, 47 of them proofs, keep
their copyright lines and Apache notice.
