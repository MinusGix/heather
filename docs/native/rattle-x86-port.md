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
| Upstream's proofs (84 files) | not yet |

That is 6,745 definitions in 353 of upstream's files, and one of its two examples.
Everything checks with `--deny-axioms`. Nothing was replaced by a stub. Two small
proofs are left out, listed below.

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
instead of `all`. **Don't edit a file marked "Translated from"**: change the script. When
the script meets something it can't express, it stops and says where.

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
| `Σ` types, `Set₁` | `Sigma(\|x: A\| …)`, `Sort(1)` | Heather's spelling |
| `&&` and `\|\|` without brackets | brackets as upstream's Lean groups them | to be sure of the grouping |
| arguments that upstream infers from a hidden type | `_` | the same |
| two files declare the same name, such as `Tlb::setDirty` | `import … ::{ Tlb::setDirty }`, or the full path | a Heather import covers what its module imports too |
| a file has one namespace | namespaces close and open again | this keeps upstream's order |

**Left out.** `Table.ext` says that two tables with equal entries are equal, which
Heather can't prove for functions. `StoreBuffering.bothZero` needs upstream's proofs
about the interpreter. So does upstream's example `Add`. Ours is a different one.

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
- A mistake that Rattle's Lean model makes too. Only a comparison with real
  processors finds those, and we haven't built that yet.

## Cost

Decoding needs the whole opcode table. The first decode in a file takes about 0.14 s
and later ones a few milliseconds. Checking all of `lib/x86` from nothing takes about
80 s, and a few seconds when nothing changed. Most of those few seconds go into
[sorting out names](../../issues/many-imports-rescope-names.md).

Repeated string instructions may prepare as many elements as RCX says, so running one
with a large RCX is slow, in Lean too.

Two terms on 64-bit words that look different but might be equal are slow to compare,
because the kernel unfolds them. State lemmas for words of any size `n`, as
`Examples/Add.hthr` does, and use them at 64.

## Licence

The translated files stay under Apache-2.0 and keep upstream's copyright lines. See
[`lib/x86/NOTICE`](../../lib/x86/NOTICE). Upstream's notice says that some facts about
particular chips and hypervisors come from GPL sources such as Linux and Xen. One
translated comment names such a source: `Config/Choice.hthr` cites a Linux function for
how INVLPGA behaves. It states the fact and copies no code. That is still the
only one, now that the chip and virtual machine files are here. Checked on 2026-12-22,
before the first push: all 354 translated files keep their copyright lines and Apache
notice.
