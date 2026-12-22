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
| Decoding bytes to instructions, all opcode maps | translated |
| What integer arithmetic instructions do (`Arithmetic::run`) | translated |
| Registers, flags, memory requests, faults, and the other state these mention | translated |
| What other instructions do (moves, jumps, vectors, system) | not yet |
| The multiprocessor machine, paging walks, interrupts, Linux processes | not yet |
| Upstream's proofs, and its encoder | not yet |

That is 1,284 definitions in 79 of upstream's files: everything that
`Decoder::decode`, `Encodable::decodeBytes`, `Portable::baseline` and
`Arithmetic::run` need. No definition was left out or replaced by a stub.
Everything checks with `--deny-axioms`.

[Examples/Add.hthr](../../lib/x86/Examples/Add.hthr) follows one instruction the
whole way: the bytes `48 01 C8` decode to `add rax, rcx`, and running that on any
processor, from any registers, leaves the sum in `rax`.

## Translating

```
scripts/rattle-import/translate.py RATTLE_CHECKOUT OUTPUT_FOLDER \
    X86.Decode.Decoder.decode X86.Decode.Encodable.decodeBytes \
    X86.Encode.Portable.baseline X86.Insn.General.Arithmetic.run
```

It writes the files that hold those definitions and everything they need. Copy
them over `lib/x86` and format those files. To add instructions, name more
definitions. **Don't edit a file marked "Translated from"**: change the script. When
the script meets something it can't express, it stops and says where.

## Every difference from upstream

A difference that isn't in this list is a mistake.

**Written by hand.** These seven upstream files are replaced by five of ours, over
Heather's own types: `Init`, `Init/Basic`, `Std/Nat`, `Std/Int`, `Std/Fin` (not
needed so far), `Std/BitVec` and `Base/Prelude`.

| Upstream | Here | Why |
| --- | --- | --- |
| a word is a number below 2^n | `BitVec(n)`, n bits | Heather has one word type |
| `DecidableEq` carries a proof that its answer is right | only the answer, `beq` | the definitions never use the proof |
| `⊥`, `A ⊎ B` | `Bottom`, `Sum<A, B>` | Heather has no such notation |
| `==`, `<ᵇ`, `≤ᵇ`, `x # n`, `x +++ y` | `beq`, `blt`, `ble`, `bv(x, n)`, `BitVec::append` | the same |
| `>>=`, `>>` | `bind` | the same |

**In every translated file.**

| Upstream | Here | Why |
| --- | --- | --- |
| a function's `where` helpers | functions beside it, such as `promotedMove_match` | Heather has no `where` |
| constructors that leave the size out, `low r` | the size is an argument, `low(_, r)` | Heather's constructors take it openly |
| several equations for one function | one `match` | the same meaning |
| `deriving DecidableEq` | a written-out comparison | see `DecidableEq` above |
| `-` and `?` in names | `_` and `_opt` | Heather's names don't allow them |
| names that are Heather keywords | `_` added | the same |
| a file has one namespace | namespaces close and open again | this keeps upstream's order |

**One place only.** `toReg` in `Decode/GeneralField.hthr` states its type, which
upstream leaves to be worked out.

## Checking it against upstream's Lean model

Upstream keeps the model twice, in Lean and in AnTT. Their testing covers the Lean
one, and we translate the AnTT one. So we compare with Lean, which covers both steps:

```
scripts/rattle-import/compare.py RATTLE_CHECKOUT decode|run|base
```

It samples random instructions, asks Lean for each answer, and has Heather's kernel
prove the same answer by computing it. Results on 2026-12-21, on Lean 4.36.0
(upstream asks for 4.33.1):

| Compared | Samples | Different |
| --- | --- | --- |
| Decoding, across all opcode maps and prefixes | 2,485 | 0 |
| Results of integer instructions: 16 registers and all flags | 1,500 | 0 |
| The hand-written word, integer and number operations | 4,000 | 0 |

With every expected answer changed (`--spoil`), all of them are refused. A smaller
sample of each kind is in [`lib/x86/Tests`](../../lib/x86/Tests) and is checked with
the library.

The first comparison found a real mistake: the script had dropped the brackets in
`(~a | b) & x`, so subtraction set the carry flag wrongly. It type-checked.

**What this doesn't cover:**

- Instructions with memory operands are compared for decoding, but not run.
- Shifts, moves, jumps, vectors and system instructions aren't translated as
  running code yet.
- Where the manuals leave a result open, the model asks a question. The comparison
  answers it the same way on both sides, with one answer per sample.
- A mistake that Rattle's Lean model makes too. Only a comparison with real
  processors finds those, and we haven't built that yet.

## Cost

Decoding needs the whole opcode table. The first decode in a file takes about 0.14 s
and later ones a few milliseconds. Checking all of `lib/x86` from nothing takes about
19 s, and half a second when nothing changed.

Two terms on 64-bit words that look different but might be equal are slow to compare,
because the kernel unfolds them. State lemmas for words of any size `n`, as
`Examples/Add.hthr` does, and use them at 64.

## Licence

The translated files stay under Apache-2.0 and keep upstream's copyright lines. See
[`lib/x86/NOTICE`](../../lib/x86/NOTICE). Upstream's notice says that some facts about
particular chips and hypervisors come from GPL sources such as Linux and Xen. One
translated comment names such a source: `Config/Choice.hthr` cites a Linux function for
how INVLPGA behaves. It states the fact and copies no code. Look at this again before
publishing, and when more files are added.
