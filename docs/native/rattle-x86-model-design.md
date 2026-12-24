# Adopting Rattle's x86 model, and what K1 needs first

Status: **in progress, 2026-12-21**. §1 and §9 record what is settled. The fast
kernel is built (§3), and the decoder and integer arithmetic are translated and agree
with Rattle's Lean model on every sample
([the port](rattle-x86-port.md)). §7 says what is left.

Rattle is [anthropics/rattle](https://github.com/anthropics/rattle), read at
`3237c149` (2026-12-17). Heather was measured at `d8e1bcc00`.

## 1. Direction

- **Replace Heather's x86-64 model with Rattle's, whole.** Do not carve out a
  simple subset. Restricting the model and widening it later is where mistakes
  enter, and the value of their model is the testing behind it as it stands.
- **Limits belong to our compiler, not to the model.** The compiler may support
  only single-threaded programs at first. The machine it is proved against is
  still the full one.
- **Get back the old kernel's fast natural numbers**, either as kernel methods or
  as an extended, fast kernel.
- **Heather stays one language.** Rattle writes programs in a Rust dialect and
  contracts and proofs in AnTT, a separate proof assistant. In Heather, a program,
  its specification, its proof and the compiler's own proofs are all the same
  language ([principle 1](../../PRINCIPLES.md)). The aim is to be an order of
  magnitude better than that split, not to fill a gap beside it. We take the
  model as a description of the hardware, not Rattle's language design.
- **Steady the new kernel first.** K1 is faster, smaller and assumes less, but
  the cutover left many problems. §7 orders the work so that each step also
  repairs K1.

### What this replaces

On 2026-12-10 the plan was to prove the compiler against a model generated from
Sequent's HOL4 theories
([issue](../../issues/isa-model-platform-assumption.md)). This proposal puts
Rattle's model in that place, because it also covers memory ordering, paging,
interrupts and Linux processes. The rest of that plan carries over:

- **One named assumption** about the processor, which every compiler theorem
  visibly depends on.
- **Translation by script.** That translator turned 445 of 446 definitions into
  Heather, and the old kernel accepted them.
- **The Sequent model stays as an independent check**, along with its 5,143
  recorded hardware results. The generated model agreed with 5,139 of them. The
  other four ran out of evaluation budget. Both the model and the replay were
  written for the old library and do not load in K1 today.

## 2. What the model gives us

| | Heather today | Rattle |
| --- | --- | --- |
| Instructions | about 125 forms, no SSE or AVX | user instructions through AVX10.2, APX and AMX, plus x87 |
| Memory | one thread | x86-TSO, store buffers, paging, TLBs |
| System | some Linux calls | interrupts, VMX and SVM guests, Linux 6.18 processes |
| Decoding | our own forms | tables derived from Intel XED, with an encoder proved against the decoder |
| Exercised by | our own compiled programs | GCC, CPython, OpenJDK, nginx, Doom and a Linux boot, by their account |

An instruction is a tree of requests (`Prog` over `Req`: load, store, fence,
choice and so on). A machine answers them one at a time. That is what lets one
instruction definition serve a simple single-threaded proof and the full
multiprocessor. A toy version of this tree, with a load-and-add proof, checks in
K1.

There are two copies. **Lean** is the one their runner executes and the one the
testing covers. **AnTT** mirrors it file by file in a predicative theory with no
axioms, which is much closer to Heather. Nothing checks that the two agree.

Size of the AnTT copy, in lines:

| | Definitions | Executable interpreter | Proofs |
| --- | --- | --- | --- |
| `x86` (the machine) | 66,250 | 1,356 | 39,006 |
| `x86-user` (Linux processes) | 22,344 | 957 | 7,103 |

### Limits to keep in view

- Agreement with real chips is **tested, not proved**, on server parts only, and
  the newest extensions were left out. The chip tests are not published. Their
  own `CLAIM.md` says the published checks "miss most wrong results of
  instructions".
- It is a research preview that is not taking contributions. We should expect to
  own our copy, and to be able to take a new upstream version if one appears (§6).
- It says nothing about timing, caches or other side channels.
- Code that changes itself, device memory and a few extensions are "stuck": the
  model makes no claim past that point.

## 3. Numbers in the kernel

**Done.** Every row below checks now. The rest of this section is the state and the
reasoning before that work.

This is the main blocker. The model computes with numbers everywhere, and K1
cannot do the arithmetic for even one byte.

| Closed fact, by `Refl()` | K1 today |
| --- | --- |
| `100000 + 100000`, `leb(100000, 100000)`, `mul(300, 300)` | checks |
| `mod(15, 256) == 15` | checks |
| `mod(31, 256) == 31` | **out of fuel** |
| `div(1000, 2) == 500` | **out of fuel** |
| `pow(2, 16)` / `pow(2, 20)` | checks / **out of fuel** |
| 8-bit `toNat(ofNat(7))` / `toNat(ofNat(15))` | checks / **out of fuel** |
| the literal `2^64` | **refused**, since a literal is a `u64` |

The model uses `2 ^ 64` and `2 ^ 68`, 512-bit vectors and 16,384-bit control
blocks.

### 3.1 Three separate problems

A scratch build with a higher fuel limit separated them:

1. **Literals stop at 64 bits.**
2. **Arithmetic is unary.** With 300 times the fuel, `div(1000, 2)` passes but
   takes about 3 seconds.
3. **Fuel counts shared work again each time.** The fast kernel remembers a
   result within one reduction, but charges its full original cost on every reuse
   (`reduce.rs`, which [value.rs](../../crates/k1-arena/src/value.rs) has replaced). `mod(63, 256)` exhausts a
   limit of 10^18 while adding no visible time to the run. Reuse is
   also incomplete: a 24-step doubling whose answer is 0 takes about 14 seconds.

Fast numbers fix 1 and 2. Problem 3 needs its own fix, or evaluating the model
will hit it as soon as the arithmetic is fast.

### 3.2 What the old kernel did, and why not to copy it

The archived kernel held a number as a compact run of successors, and a machine
word as packed bits. It then **classified functions by evaluating their step on
unknowns**: if a fold behaved like an addition or a bit-by-bit machine, the kernel
ran the fast version. Any definition of the right behaviour got the speed.

That generality was expensive. The run, probe and bit-machine code is about 5,600
lines, more than the whole of `k1-arena` outside its tests (about 3,100). In
November it also accepted a proof of `False`, when one probe ran inside another
([issue](../../issues/fold-probe-nested-probe-variable-collision.md)).

The fast representations were right. The guessing was the problem, and §3.3
replaces only that.

### 3.3 Proposal: named operations, each one checked

Give the fast kernel arbitrary-size literals and native versions of a fixed list:

> `+` `-` `*` `/` `%` `^`, `min`, `max`, compare, and, or, xor, shift left, shift
> right, `log2`

This is AnTT's list, and AnTT's port of the model runs on it. AnTT **trusts**
that each native operation matches its definition, and its documentation says a
wrong one admits a proof of falsehood. We can do better, because the kernel can
check the match when an operation is registered:

- **The kernel checks each operation's defining equations on *variables***, such as
  `mul(0, n) ≡ 0` and `mul(Succ(m), n) ≡ n + mul(m, n)`. Those equations fix the
  answer at every literal, using only rules K1 already has. Agda checks its built-in
  naturals this way.
- **Division, halving and the word operations work the same way.** An earlier draft
  of this section needed a theorem for them, plus an unproved claim that closed
  numbers compute to literals. Neither is needed.

What remains trusted is the Rust code for the evaluator and the arithmetic. The
[fast kernel design](../kernel/k1-fast-kernel-design.md) has the full list, the
evaluator, measurements and the order of work. It replaces the details in §3.5.

An operation fires only on literals and otherwise falls back to ordinary
reduction. It must keep the existing rule that an argument the definition
ignores is never evaluated, as in `mul(0, expensive)` ([contract](../kernel/k1-reduction-contract.md)).

### 3.4 Where it lives

| Option | For | Against |
| --- | --- | --- |
| **A. Extend `k1-arena`, leave `k1` plain** | the small kernel stays easy to audit; no switches | plain `k1` cannot check proofs that rest on big arithmetic |
| B. Add the operations to both | two implementations check everything | the small kernel grows by a big-integer library |
| C. A mode switch in one kernel | least code | you can't tell which kernel you ran; already rejected |
| D. No kernel change, prove arithmetic in the library | no new trust | every closed step of the model becomes a proof term |

**Recommendation: A now, then B as a separate third checker** once the list has
settled. `k1` stays the plain reference and the fast kernel is compared with it
wherever `k1` can finish. This matches the
[redesign](../kernel/minimal-core-redesign.md), which already planned compact
numbers for the fast kernel only. Until the third checker exists, proofs that need
big arithmetic rest on one kernel, and the check output should say so.

### 3.5 Also needed in the fast kernel

- **Evaluate a shared argument once.** The redesign already plans an environment
  machine. The model binds a result once and reads it many times, for example
  when computing flags.
- **Charge fuel for work actually done.** Keep the full charge only where parity
  with `k1` is being tested.
- **Report running out of fuel as that**, naming the declaration. Today it prints
  "K1 rejected declaration", which reads as a wrong proof.

## 4. Machine words

**`BitVec(n)` stays the one word type, with its definition and proofs as they
are.** How the kernel stores a word is a separate matter from what the word means.
There is no second `Word` type.

The kernel holds a closed `BitVec` as packed bits and opens it one bit at a time
wherever a proof matches on `BCons`. Native operations are registered as in §3.3.
Bits suit that check well, because the operations already recurse on them:

```
add_bits(BCons(n, True, x), BCons(n, True, y), False)
    == BCons(n, False, add_bits(x, y, True))
```

With `x` and `y` left as variables, a handful of such equations, one per
combination of leading bits, fixes the operation at every width. Sample equations
for `add_bits`, `sub_bits`, `bxor`, `band`, `toNat` and `ofNat` check by `Refl()`
in K1 today, and a wrong one for `add_bits` is refused. Multiplication, comparison
and equality are defined through `toNat`, so they get their speed from the number
operations. Shifts recurse on the count, and their equations check too.

Rattle's model stores a word as a number below `2^n`. The port maps its word
operations to `BitVec`'s and proves each of them has the same meaning.

**`bv_decide` works in K1** ([design](../tactics/bv-decide-design.md)). It has a new
bit-blaster and checker, proved in Heather, over an untrusted solver. It proves the
model's carry, borrow, signed overflow and zero flags at 64 bits, reading `addFlags`
and `subFlags` as they are.

## 5. Language and library

| The model uses | K1 today | To do |
| --- | --- | --- |
| request trees with dependent answers | works | |
| about 385 data types, 295 records | plain enums, records and `deriving (DecEq)` accepted | test at this scale |
| record update, including nested | works | |
| registers and memory as functions in a record | works | |
| step relations as indexed types | works | |
| `do` blocks throughout | `let x <- e` works with a user-defined `bind` | a clear convention for which `bind` applies |
| arithmetic laws (`omega` on about 600 proof lines) | `omega`, `ring`, `grind` pass simple goals | word-level automation |
| two tables equal when all entries are equal | **not available**: K1 has no function extensionality | see below |
| types that recurse through `List` | **refused** | a text scan found none in the definitions |
| importing number, word and system modules together | **name clashes** | in the repair session |

**Function equality.** The model's definitions don't need it. A few proofs do:
`Table.ext` appears on 7 lines. State those results entry by entry, instead of
adding a rule to K1.

**Path reasoning.** AnTT is a cubical theory, but the definitions make almost no
use of that. The proofs do, so they need rewriting and not just translating.

## 6. Porting it

1. **Translate the definitions from AnTT, completely.** A translator script
   handles the bulk, since the AnTT files are regular and already spell out their
   instances. The output is checked in as ordinary, readable Heather. Keep
   upstream's file layout and names.
2. **No quiet edits.** Where Heather must differ, record it in one list with the
   reason. An unsupported construct stops the translator. It never becomes a stub.
3. **Test against the Lean version.** Run the same bytes and starting state
   through both and compare registers, flags, memory and stuck states, for every
   encoding the tables list. This covers both hops, Lean to AnTT and AnTT to
   Heather. Heather's side can run through the existing C backend, which is
   untrusted but fine for testing.
4. **Test against hardware as well.** Rattle's chip tests are unpublished, but
   Sequent's 5,143 hardware observations are public, and
   `scripts/hol-import` (in the tag `legacy-final-2026-12`) replayed them
   on the old stack. Bring that replay to K1 and point it at the ported model. The
   generated Sequent model is a second, independently written opinion on the
   instructions both cover.
   Then build our own test rig that runs random instructions on real chips and
   compares, since Rattle's is not published.
5. **Port the 12 published theorems after the definitions.** The most useful are
   that the interpreter matches the machine and that the encoder and decoder
   agree. They don't affect what the model means, so they need not hold up the
   compiler. [The six about the encoder](rattle-x86-port.md#the-encoder-and-the-decoder-agree)
   are proved.
6. **Write our own program logic.** Their theorems don't say what any particular
   instruction does. Rattle's Lean demo has a small one (183 lines) to learn from.
   Prove once that a single thread sees its own stores in order on the full
   machine, so compiler proofs can use a simple memory.
7. **Record the upstream commit**, so a new upstream release becomes a re-run of
   the translator and a review of the difference.

**Licences.** Rattle is Apache-2.0 and Heather is MIT or Apache-2.0. The ported
files stay Apache-2.0, are listed as Sequent's are, and carry Rattle's notices for
Intel XED, Lean and Cephes in `THIRD-PARTY-NOTICES.md`. Their notice also says some facts about chips came from
GPL sources such as Linux and Xen. Read that part before publishing.
[The reference note](x86-64-reference-materials.md) allows a translated model once
it has had a licence review, and needs an entry for this one.

## 7. Order of work

Each step has a check that says it is finished.

| | Step | Done when |
| --- | --- | --- |
| 1 | Repair the cutover: **done**, except nine tests that need GCC 14.2 | the README and Getting Started work, and the full test suite is green on master |
| 2 | Fast numbers, sharing and honest fuel (§3): **done** | every row in §3's table checks, and a wrong native operation is refused at registration |
| 3 | Packed `BitVec` in the kernel (**done**), and `bv_decide` ported (§4, **done**) | 64- and 512-bit arithmetic checks at once, and `bv_decide` proves `(x ^ y) ^ y == x` at 64 bits |
| 4 | Translate the whole model (§6): **done**, 6,745 definitions. Of upstream's 12 theorems, the 6 about the encoder are proved | all definitions check, with an empty or explained list of differences |
| 5 | Compare with Lean and with real processors: **done** for single instructions in user mode, [no difference](rattle-x86-port.md#checking-it-against-real-processors) | no unexplained difference |
| 6 | Program logic and single-thread theorem: **done** ([what was built](compiler-design.md#11-the-machine-underneath)) | a hand-written `memchr` proved against the full model |
| 7 | The compiler, retargeted | `sum`, `memchr` and CRC-32 compile from a user's file to an object whose proof names its exact bytes |
| 8 | Retire `lib/std/sys`'s x86 model and the 16 GCC-matched kernels | nothing imports them |

Steps 2 and 3 are useful whatever happens with the model. The translator for step
4 can start while they are under way, since it only reads their source. **Try one
instruction end to end early**, such as decoding and running an `add` in the
kernel. That tests cost, not scope: it shows whether evaluating the real
definitions is affordable before all 88,594 lines are in.

**That test passed.** The kernel decodes the bytes of `add rax, rcx` with the real
opcode tables in about 0.14 s the first time and a few milliseconds after that. It
runs the instruction on any registers. The whole model now checks in about 80 s from
nothing, without the proofs. [What is there and how it was tested](rattle-x86-port.md).

[The native compiler](compiler-design.md) has the design and order of the compiler work.

## 8. Main risks

- **Evaluation cost.** Fast numbers are necessary and may not be enough. By
  Rattle's account, about 1 KB of stores reaches AnTT's own limit. Plan to prove
  a lemma per instruction and compose those, not to run whole programs in the
  kernel.
- **Checking time.** 88,594 lines of definitions is far larger than anything K1
  has loaded in one piece. Measure at the first few thousand.
- **A faithful copy of a mistake.** Comparing with Lean cannot find an error the
  two share. Only the hardware comparison can.
- **More kernel change while K1 is unsettled.** Step 2 changes the fast kernel
  only, behind the comparison with `k1`.

## 9. Settled with Minus (2026-12-21)

- **The targets.** (1) A fast kernel above the small one. (2) A strong tactic for
  each kind of machine-code problem: words, memory overlap, stepping through an
  instruction, and a layer that combines them. (3) All of Rattle's model, including
  its theorems, plus our own hardware tests. (4) A compiler whose optimizations are
  ordinary Heather theorems.
- **The fast kernel has the same rules as the small one, only faster** (§3.4,
  option A). No solvers go in the kernel. It needs to be fast enough to formalize
  the model and the compiler. After that comes a kernel written and proved in
  Heather, and made as fast as possible.
- **Each native operation is checked against its definition** (§3.3).
- **`BitVec` stays the one word type, and `bv_decide` is ported** (§4).
- **Every shortcut is listed in [the trust base](../trust-base.md)**, in the change
  that adds it.

Still open: the exact interfaces, meaning the evaluation rules, the `BitVec`
operations and the program logic. They should be agreed before work fans out.

## 10. What this rests on

Measured on 2026-12-21: the results in §3, §4 and §5, from small files checked
one at a time. Line counts leave out `Proofs` and `Exec` where the table says so.
The feature counts come from text searches, so treat them as approximate.
Statements about what Rattle's model runs or was tested on come from its
documentation. When this was first written we had not run its model. Since then we
have run its Lean decoder and integer arithmetic, and nothing else of it.
