# Rattle's x86 and Linux model: what Heather can adopt

Status: **survey and recommendation**, 2026-12-18, with Minus's direction of
the same day in §9, which makes Rattle's model the intended Primary x86-64
model, as readable Heather source, with Sequent's generated model kept as a
cross-check and for A64. §10 is the thread's proposal for the shape of that
adoption and is **not decided**. No issue owns the adoption yet;
`issues/isa-model-platform-assumption.md` carries a log entry pointing here.

Minus's question (2026-12-18): Anthropic published Rattle. It "seems to have
more of a split than I'd like", but "their x86-model looks very high quality,
so I'm thinking of adopting it".

Sources: [anthropics/rattle](https://github.com/anthropics/rattle) at
`3237c1496bb7566637d2bacf51c67d8c984d4e56` ("Initial release", 2026-12-17,
its only commit), read on 2026-12-18; Heather at `fc19428`. The Lean was
**built once**, on 2026-12-18 with Lean 4.33.1: `lake build` of `x86` and
of `x86-user` both finish clean, in a few minutes on three cores. The
twelve machine theorems of §2.5 depend on `propext`, `Classical.choice`
and `Quot.sound` and on nothing else (`#print axioms`; `profileMonotone`
does not use choice). `antt check` was not run, and the axioms under
`x86-user`'s theorems were not printed. What the theorems mean is still
the repository's account. Line counts are `wc -l` over the named trees. Paths that start
`x86-model/`, `rattle/` or `antt/` are in that repository. The licence
section is an engineering reading, not legal advice.

---

## 0. The answer in brief

- **The split is real and does not touch the model.** Rattle is three
  languages deep: programs in Rattle, contracts and proofs in AnTT (its own
  cubical proof assistant), and the machine model in Lean with a second
  copy in AnTT. Contracts cannot call program functions, the front end is
  trusted, and the two copies of the model are assumed equal. The Lean copy
  of the model has no dependency on any of that.
- **The model is the best statement of x86-64 that Heather could adopt.** It
  is a small-step semantics of whole machines (every mode, user
  instructions through AVX10.2, APX and AMX, x87, paging, interrupts, both
  vendors' virtual machines) and of Linux processes on top, written to be
  proved against, with what chips are free to vary named choice by choice.
  It is also executable: it runs GCC, CPython and OpenJDK and boots Linux.
- **It is the right shape for the slot Heather already has.** The platform
  assumption of `issues/isa-model-platform-assumption.md` wants "only what
  hardware guarantees". `issues/execution-environment-differences.md` names
  over-definition as the error a replay cannot see. This model is organised
  around exactly that question; Sequent's has two oracle parameters and was
  fitted to one processor.
- **It has to be transcribed, and the evidence has to be rebuilt.** There is
  no generator and no interchange format; the AnTT copy is a file-for-file
  transliteration kept in step by convention. The hardware tests behind the
  model are not in the repository. A Heather copy is a third copy, and what
  shows it is right must be evidence about the Heather text.
- **Sequent's model and corpus become more useful, not less.** Its
  observations are model-independent data and replay against any model.
  Two models in one logic can be compared by theorem, and each difference
  is a finding about one of them or about the processors.
- **The licence is not an obstacle.** Apache-2.0, which is one of Heather's
  two licences. A translation stays Apache-2.0 only and carries Intel's
  notices on the opcode maps (§7).

---

## 1. What Rattle is, and its split

Rattle is a Rust-like language whose functions carry `requires` and
`ensures` contracts. The contracts are lifted to proof obligations over the
function's MIR, and a verified backend carries them to the bytes of an
x86-64 Linux executable running on the model.

| Layer | Language | Size |
|---|---|---|
| Programs, standard library, the compiler | Rattle (`.rt`) | about 1.3M lines |
| Contracts' vocabulary, proofs, program logic, MIR semantics, bootstrap compiler | AnTT (`.antt`) | about 3.2M lines under `rattle/` |
| The x86 and Linux model, the copy that is run and tested | Lean 4.33.1 | about 79k lines |
| The same model, the copy that Rattle's proofs use | AnTT | about 137k lines |
| AnTT itself: two kernels, elaborator, tactics | Rust | about 500k lines |
| Build | Bazel for Rattle, Cargo for AnTT, Lake for the Lean model | |

What the split costs, in the repository's own words:

- **No shared term language.** "Clauses can't call Rattle functions"
  (`rattle/docs/GUIDE.md`), so each function a contract needs has a
  hand-written *twin* in the crate's `specs/`. The verified expression
  compiler's README calls the duplication "a little ugly". The logic sees a
  program only as deep-embedded MIR; a proof about unsafe code steps MIR
  statements and names locals by number.
- **The front end is trusted.** Only MIR to bytes is proved, and it is
  proved of the backend's source. An audit they report found about forty
  front-end bugs. `rattle/bootstrap.sh` ends with "The compiler is
  build/rattle, and no theorem covers it."
- **The model exists twice.** "We test its Lean version and assume that the
  AnTT version is equivalent" (`rattle/docs/THREAT_MODEL.md`). Rattle's
  build takes the AnTT copy through a lock of 576 file hashes and never
  runs Lean.
- **Proof volume.** A `Vec` with unsafe code is 125 lines of Rattle, 82 of
  specification and 1,939 of proof. The backend is about 0.47M lines of
  Rattle with about 1.4M of proofs and lemmas.
- **AnTT is new.** Its overview describes it as three months old with both
  kernels "only days old" and no outside audit.

What the split buys them: a surface language with no dependent types in it,
a model that compiles to a fast interpreter, and a small logic kernel.
Heather's single language avoids the twins and the front-end gap, and
nothing in this section is a reason against the model. Adopting the model
does not import any trust in AnTT.

---

## 2. The model

### 2.1 Layout and size

| Folder | Contents | Lean lines |
|---|---|---|
| `x86-model/x86/lean` | The machine: decoder, encoder, instructions, memory order, paging, interrupts, virtual machines | 60,947 |
| `x86-model/x86-user/lean` | Processes under Linux 6.18, on the machine's instructions and memory | 18,489 |
| `x86-model/x86-run` | Runs binaries and boots Linux on the model (Lean and a C shim) | 6,132 + 1,804 C |
| `x86-model/x86-demo` | A verified compiler for an expression language, with a program logic for one thread | 4,425 |

The definition proper, the import closure of `X86.Model`, is 283 modules
and 39,674 lines. The closure of the process-level statement
`X86User.Correct` is 383 modules and 56,466 lines.

| Directory of `X86/` | Lines | What |
|---|---|---|
| `Base`, `Config`, `State` | 518, 1,976, 3,098 | Words and tables; features, choices, profiles; the registers |
| `Machine` | 3,691 | Requests, trees, memory, paging and its caches, interrupts, every step rule |
| `Sem` | 2,141 | The monad instructions are written in |
| `Syntax`, `Arith` | 1,775, 2,029 | The instruction type; pure arithmetic, including IEEE |
| `Insn` | 8,580 | Meaning of each family: general 1,567, SIMD 2,262, system 2,411, x87 797, XSAVE 796 |
| `Decode`, `Encode` | 5,666, 4,875 | Byte reading and writing; the opcode maps derive from Intel XED |
| `Delivery`, `Msr`, `Virt` | 1,514, 2,148, 6,478 | Kernel entry and tasks; system registers; VMX and SVM |
| `Chip` | 1,740 | The processor families covered and measured, their exact results, the claim |
| `Theory`, `Exec`, `Proofs` | 443, 869, 13,112 | Reference memory models and statements; the interpreter; the proofs |

The semantics are compact for what they cover because one constructor is a
family: all general-purpose instructions are 1,567 lines, since operands
are indexed by size and read and written through shared helpers. The
closure of one family (`Insn/General/Arithmetic`) is 60 modules and 8,618
lines, most of it the registers, configuration and monad that every family
shares.

### 2.2 Shape

An instruction denotes a tree of requests (`Machine/Prog`):

```lean
inductive Prog (α : Type)
  | ret (a : α)
  | exit (x : Exit)
  | ask (q : Req) (k : q.Ans → Prog α)
```

A request (`Machine/Request`) is one question to the rest of the machine:
`translate`, `fetch`, `load`, `store`, `rmw` (an atomic update), `fence`,
`persist` (change the registers a fault restores), `any` (a number up to a
bound), `choice` (whether this processor behaves a named way), and requests
to the TLB, the interrupt controller, the platform (MSRs, ports, clock,
random numbers) and a hypervisor. A leaf is the new registers, an
exception, a stop such as HLT, or *stuck*, where the model stops describing
the processor. `Sem` is reader and state over `Prog`, with a working copy
of the registers that is dropped on a fault.

The machine (`Machine/Step`) answers one request per step, so processors
interleave between any two requests of an instruction. Memory
(`Machine/Memory`) is contents plus, for each processor and device, a store
buffer and code fetched early. `x86 cfg` is the labelled transition system;
`x86Within subset cfg` is the same machine stuck on encodings outside a
chosen set.

Two properties of this shape matter to Heather:

- An instruction's meaning does not mention how memory is represented. It
  asks. Heather's own model already reaches memory only through access
  records (`FetchAccess`, `ByteReadAccess`, `ByteWrites`), which is the
  same separation.
- Everything a processor may vary arrives as an answer to `choice` or
  `any`, so "for every processor" is "for every admitted answer".

### 2.3 What processors may vary

- **Choice** (`Config/Choice`): a named behaviour some chips show and
  others need not. Intel's profile has 341 of them and AMD's 382.
- **Profile**: whether a machine never, sometimes or always shows each
  choice.
- **Chip result** (`Config/ChipResult`, `Chip/Results`): a result each
  processor computes by a fixed function of its own, such as undefined
  flags, reciprocal estimates and x87 functions.
- **Quirk**: a rule for one vendor only.
- **Level of evidence**: `manual` allows what the vendor's manual allows,
  plus behaviour chips showed beyond it; `measured` also fixes what tests
  settled for a named family. The families are six Xeon generations
  (Skylake-SP to Granite Rapids) and EPYC Zen 1 to Zen 5.

`x86-model/x86/docs/CLAIM.md` reports that, in a sample of 104 million
instructions from Ubuntu packages, more than one result was possible for 9%
under `manual` and for at most 0.011% on a named family.
`docs/MEMORY.md` lists, entry by entry, where Intel and AMD depart from
x86-TSO and which choice, rule, assumption or stuck state covers each.

### 2.4 Processes

`x86-user` is not a kernel running on the machine. A process is a set of
threads that run the same instruction trees on the same memory system, with
two things replaced: an address space answers translations, and a
specification of the kernel takes over at a system call, fault, interrupt
or signal. "No theorem here relates the two."

- A thread is `absent`, `ready` with its user registers, `running` inside an
  instruction with the rest of its tree, or `inKernel`. Each thread has its
  own store buffer.
- The kernel is a parameter. `Linux.kernel A scope` is the supplied one, for
  an allocator `A` (where memory goes and when it is refused) and a scope
  (which children of `fork` and `execve` stay in the model).
- The world closes the process: it hears requests, replies, answers RDTSC
  and RDRAND, and may act (signals, timers, faults, futex wakes, stack
  growth).
- `Correct x86Isa h allocator scope world file launch post` says: the file
  can start, and however Linux loads it, whatever allocator and world do,
  the processes stay within the model, every fair run ends, and the world,
  trace and status satisfy `post`. Its parts are `Defined`, `Partial` and
  `Total`.
- It covers threads, signals and their frames, futexes, `fork` and
  `execve`, the ELF loader, `mmap` and its relatives, seccomp, the vDSO and
  descriptors.

Heather's Linux layer has five calls, a restricted static ELF profile and
no signals (`lib/std/os/linux/`).

### 2.5 What is proved

Each of these is proved in Lean and again in AnTT
(`x86-model/x86/README.md`):

| Statement | Says |
|---|---|
| `EncodeDecodes`, `EncodingsDecode`, `EncodeComplete` | The encoder's bytes decode to the instruction, and it fails only if no bytes do |
| `EncodePortablyDecodes`, `EncodePortablyComplete` | Portable bytes decode alike on either vendor and with more features |
| `InterpreterExact` | The interpreter takes exactly the steps of the machine |
| `MemoryIsEx86`, `RunsAreEx86`, `Ex86IsTso` | The memory system against the reference models, down to published x86-TSO on whole cells |
| `ProfileMonotone` | A larger profile only adds steps |
| `SubsetMonotone`, and `SubsetSuffices` for processes | A machine with fewer instructions that is never stuck follows the runs of the larger one |

`docs/THEOREMS.md` is a list of what they do not say. None says what a
particular instruction does. The encoder takes its tables from the
decoder's, "so a mistake made in both would pass the proofs".

The subset theorems make a partial copy principled: a program proved
defined on a subset of encodings is defined on the full instruction set.

### 2.6 What is claimed, and on what evidence

The claim (`x86/docs/CLAIM.md`) is one-sided: whatever a real system does,
some run of `x86 cfg` does too, up to the first stuck state or failed
assumption. The model also allows runs no chip has. The assumptions are
numbered (A1 to A49 for the machine, with more for guests; L and U rows for
Linux and the world), each marked with whether software can break it.

The evidence is testing, described but not shipped:

- "The tests on chips ran on server parts only and left out the newest
  extensions. They are not part of this repository, whose checks miss most
  wrong results of instructions."
- They ran on one to three parts of each family, in KVM guests and, for
  nine families, on bare metal. APX, AVX10.2 and several other recent
  extensions ran on no chip.
- Rattle's threat model describes the Lean version as "tested (often on an
  emulated processor)".
- The example programs are weak tests by their own account: run on copies
  of the model with rules broken on purpose, "None noticed when arithmetic
  never set the parity flag."
- "Like any model of this size it has bugs and lacks cases, and the claim
  is false where one shows."

The candour is a strength, and it sets the task: the evidence that reaches
Heather is the text and its documents, not the tests.

### 2.7 It runs

`x86-run` executes a Linux binary as a process of the model at about a
quarter of a million instructions a second, with every state it holds
proved reachable. The examples include nginx, GCC, OpenJDK with its JITs,
CPython with NumPy, Doom, and Linux booting to a shell and hosting a second
Linux in a virtual machine.

---

## 3. How the second copy was made

The AnTT copy is the precedent for a Heather copy, and its README
(`x86-model/x86/antt/README.md`) is the best account of what a port into a
predicative theory without `Prop` involves.

- **Transliteration.** "Each file mirrors the Lean file of the same name."
  Declaration order, names and doc comments are kept. "To change one, change
  the Lean file and make the same change here. No check here shows that a
  definition means the same as its Lean twin, and the runner uses the
  Lean." No tool is named and none is published. (The repository's one
  Lean-to-AnTT translator, under `antt/mathlib/tools`, translates compiled
  proof terms through a classical encoding and is not used for the model.)
- **Logic.** "A Lean `Prop` is a type, `∃` is `×` with a named first part,
  `∨` is `⊎` … and nothing is truncated. So a step is data." Everything is
  in `Type 0`. The README notes one cost: `Fair` is harder to establish for
  a given run, since a proof must name each time and choose each side.
- **Lean's library.** The part of Lean core the model uses is restated in
  831 lines (`X86/Init`, `X86/Std`: `BitVec`, `List`, `Nat`, `Int`, `Fin`,
  `Option`, `Sum`, `Bool`). `BitVec n` is a natural with a bound that
  computes away at numerals.
- **Instances.** `deriving DecidableEq` becomes a named instance per type.
  Each monad has its own `pure` and bind brought into scope by name.
- **Proofs are re-proved, not translated.** They take about three times the
  Lean lines (13,112 against 39,006). The encoder round trip, which Lean
  proves with a 412-line metaprogram, is 7,147 lines of explicit terms.
- **Only in Lean:** what speeds up compiled code (`Trie`, `Hashable`, a
  second field of `Table`).

Two other pieces show what proving against the model costs:

- **Rattle's own lemma layer**
  (`rattle/compiler/backend/refinement/model`, 18,473 lines of AnTT).
  "The backends reason about numbers, a flat memory and whole instructions.
  The model of x86-64 and Linux has bit vectors, page tables and
  instructions that can stop halfway. These libraries connect the two."
  Its libraries are `words`, `arithmetic`, `floats`, `decoding`,
  `execution` (a weakest precondition for one instruction), `instructions`
  (operands, jumps, atomic accesses, a whole cycle) and `process` (what a
  thread sees through its store buffer). It covers 64-bit user code up to
  AVX2.
- **The Lean demo compiler** (`x86-model/x86-demo`). Its program logic for
  one thread is about 3,300 lines: a weakest precondition over request
  trees against a `Footprint` of bytes that are stable, writable or code,
  and an adequacy proof to runs of the process machine. The compiler's own
  proof is about 800 lines for a dozen instruction forms.

Both are the same design: a sequential, one-thread reading of a request
tree, with the relation to the concurrent machine proved once.

---

## 4. What a Heather copy needs

The definitions use a deliberately narrow Lean.

| In the Lean definitions | Count or fact | In Heather today |
|---|---|---|
| Dependencies | Lean core only | n/a |
| Universe polymorphism | none | not needed (`Type<n>` numerals suffice) |
| Recursion | structural or by fuel; no `termination_by` | fine |
| `axiom`, `sorry`, `partial`, `unsafe`, `opaque`, macros | none in definitions (text search) | fine |
| Inductive types and structures | about 400 and 290 | fine; structures have η |
| Inductives that branch over a function | three: `Prog`, `Parser`, `KernelProg` | lowered through `W`; constructor cost is `issues/tier2-constructor-value-cost.md` |
| Nested inductives | none found | Heather refuses them, so this matters |
| `do` blocks, with nested `(← e)` | 4,304 lines open one in `x86`'s definitions and 3,523 lines hold a nested bind; 514 and 249 in `x86-user` | `let x <- e;` and the nested `(<- e)` over any type with a `bind` (`docs/language/sequencing-surface-design.md` §3) |
| `let mut`, `try`/`catch`, coercions, tactic blocks inside definitions | none, none, none, one `by simp`; three `for` loops and two casts | n/a |
| Monad instances | five: `Parser`, `DecodeM`, `Prog`, `Sem`, `KernelProg` | classes and instances |
| Record update `{ s with … }` | about 1,600 | `s with { f = v }` |
| Word literals `n#w`, `Bits n` up to 512 | about 1,600 literals | wide numerals; `BitVec(n)` with native closed values |
| `deriving DecidableEq` | about 120 types | `generate decidable_eq(T)` |
| `Prop`-valued step relations and structures | about 50 and 60 | relations in `Type`, as Heather's `Execute` already is; squash where irrelevance is wanted |
| Quotients, classical axioms | not in the definitions' text; every headline theorem but one rests on `Classical.choice`, as proofs by Lean's automation commonly do | not needed for definitions; the proofs are written again here without it, as the AnTT copy's were in a theory with no `Prop` |

Where Heather is likely to be pushed:

- **Scale.** One instruction cycle is fetch, a table-driven decoder in a
  monad, the family's meaning, and traps, over a register record with a few
  hundred fields. The AnTT README notes that "About 1 KB of stores reaches
  AnTT's step limit". Per §9 this is a requirement on Heather and not a
  reason to hold back.
- **Wide arithmetic.** IEEE operations compute an exact rational in units
  of the smallest subnormal and round once (`Arith/Ieee`), which is the
  wall of `issues/nat-wide-evaluation.md` that Sequent's binary64 kernels
  already hit.
- **Readability and cost at volume.** The nested bind `(<- e)` exists, and
  this is its first use several thousand times over, in one monad stacked
  on another.
- **Check time.** Lean elaborates and checks both libraries, proofs
  included, in a few minutes on three cores. That is the mark for a
  Heather copy.
- **Proofs.** The encoder round trip needs a metaprogram or generated
  terms in every system so far.

---

## 5. Beside Sequent's model and Heather's own

| | Heather's rules (`lib/std/arch/x86_64/`) | Sequent's, generated (`vendor/sequent-isa/`) | Rattle's |
|---|---|---|---|
| Scope | 53 register forms, plus loads, stores, branches and stack as separate step relations | 64-bit user mode: integer through BMI2 and ADX, SSE to SSE4.2, AES, AVX, AVX2, FMA3, F16C | Every mode; through AVX10.2, APX, AMX; x87; system; VMX and SVM |
| Shape | Relation `Execute` with a mask of defined flags, over abstract memory | Function `step_with` over a storage record | Tree of requests; machine as a labelled transition system |
| What processors vary | The defined-flags mask | A flag oracle and a four-entry processor record | Several hundred named choices, per-family results, two levels of evidence |
| Threads, `LOCK` | none | sequential; `LOCK` means the unlocked instruction | store buffers, atomic updates, fences, departures from TSO listed |
| System calls, faults, signals | terminal `SYSCALL` handed to a five-call Linux layer | decoder rejects `SYSCALL` | Linux 6.18 process model |
| Encoder | canonical encoder, round trip proved | none | proved against the decoder, with portable encodings |
| Evidence in Heather's hands | over 120 forms tested against GNU `as` and a live processor | 6,280 hardware observations in the upstream repository; 5,902 replayed, none disagree | the text and its documents |
| How it arrives | written here | script (`scripts/hol-import`), 445 of 446 definitions | transcription |
| Upstream | n/a | active, changes daily, takes issues | one commit, "Not maintained and not accepting contributions" |
| A64 | none | yes | none |
| Licence | MIT OR Apache-2.0 | BSD 3-Clause | Apache-2.0 |
| Size | about 26k lines with its proofs | 446 definitions | about 40k lines of definitions, 15k more for processes |

What each is good for:

- **Rattle's is the best assumption.** A theorem proved for every run a more
  permissive model allows is a stronger theorem. Its permissiveness is
  catalogued against the manuals and against chips of both vendors, and it
  reaches the operating system and other threads.
- **Sequent's is the best evidence and a second opinion.** Its corpus is
  silicon, in a trivial format, and already replays here. Its model was
  written independently, by different people from different sources.
- **Heather's rules are the interface.** 458 files outside `lib/std` import
  the current model. Under the plan of record they stay as they are and
  each rule becomes a lemma about the bottom model.

---

## 6. Comparing models

With both models as Heather text, a comparison is a Heather statement. The
useful ones, and what a failure of each means:

| Statement | A failure means |
|---|---|
| A hardware observation is a run the Primary model allows | The Primary model is too narrow or mistranscribed. Serious: it must cover what chips do. |
| For every oracle, Sequent's step is a run the Primary allows | Sequent has an error, or the Primary is too narrow, or Sequent records one chip's behaviour that the Primary allows only under some profile. |
| Every run the Primary allows is Sequent's step for some oracle | The Primary is looser than Sequent. Either Sequent over-defines, which is the finding `issues/execution-environment-differences.md` wants, or the Primary is needlessly loose. |
| Every run the Primary allows on a form's bytes is one `Execute` allows | A Heather rule defines more than processors guarantee. This is the lemma that moves trust (`issues/x86-execute-rule-against-generated-step.md` has the direction). |
| The decoders agree on a window of bytes | One accepts or reads bytes the other does not. Matters for lifting foreign code. |

Each has two tiers: evaluation on sampled states, which is cheap and finds
differences, and a theorem per form, which is wanted where the compiler
depends on the form.

A fourth source checks the transcription itself, which Rattle does not do
for its AnTT copy: the Lean model is executable, so the trees and decodings
it computes can be compared with the Heather copy's on the same inputs,
decode line by decode line.

Other models could join by the same means. HOL4's L3-generated x86-64 model
is reachable through the existing exporter
(`issues/hol-import-further-models.md`); ACL2 X86ISA, K and the executable
oracles are listed in `docs/native/x86-64-reference-materials.md`.

---

## 7. Licence

- Everything in the repository is Apache-2.0, copyright Anthropic PBC,
  "except where a folder's `NOTICE` or license file says otherwise". Heather
  is MIT OR Apache-2.0, so the model's licence is one Heather already
  ships. It carries a patent grant, which the BSD 3-Clause of
  `vendor/sequent-isa/` does not.
- **A translation stays Apache-2.0 only.** It cannot be offered under MIT.
  Someone who takes Heather under MIT alone does not get these files, as
  with the Sequent directory today.
- **Notices to carry** (`x86-model/x86/NOTICE`, `x86-model/x86-user/NOTICE`):
  - The opcode maps (`Decode/Map`, 9 files, and `Encode/Map`, 34 files)
    were adapted from the data files of Intel XED v2024.05.20, Apache-2.0.
    Each carries Intel's copyright header and "Modified by Anthropic". A
    translation keeps both and adds its own modification notice.
  - The AnTT-only `X86/Init` and `X86/Std` restate Lean 4 core. A Heather
    copy uses Heather's own library, so this notice applies only if those
    files are translated.
  - Some formula shapes in `Chip/AmdFunctions` follow the Cephes library.
  - `x86-user` uses the names and numbers of Linux's system-call interface;
    "No file of Linux is included."
- **Apache-2.0 §4** asks a redistributed derivative to keep the licence
  text and the `NOTICE` contents, and to mark changed files as changed.
  Every translated file is a changed file.
- **In the binary.** `heather` embeds library modules that a
  `// lib-closure:` names. If the model becomes the Primary one it will be
  embedded, and a binary release then ships the Apache-2.0 text, which it
  already does, and the notices. `THIRD-PARTY-NOTICES.md` gains a row
  marked "Yes".

---

## 8. Risks

- **Transcription.** About 40k lines of definitions, and 15k more for
  processes, with no mechanical tie to the source. The kernel's type
  checking catches a great deal, since widths and answer types are
  dependent, and catches nothing about a wrong constant in a table.
- **The source is frozen and unmaintained.** There is no one to ask and no
  fixes to pull. Every error found is Heather's to fix, and from then on
  the copy is a fork with its own list of departures.
- **The evidence does not come with it.** §2.6. What can be rebuilt here:
  Sequent's corpus, Heather's own conformance vectors
  (`scripts/float-conformance`), comparison with Sequent's model, and
  comparison with the Lean interpreter.
- **A large trusted statement.** "The processor and Linux behave as this
  text says" becomes tens of thousands of lines. Much of it cannot affect a
  user-mode program, and the subset theorems say so formally, but the
  statement is what it is.
- **New and written with a model.** The repository reports "heavy
  red-teaming by Claude" and server-chip fuzzing; Rattle's own backend
  README says the model "has a few known or suspected bugs and misses some
  rare executions".
- **Lean in the loop.** Comparing against the source needs Lean 4.33.1 as
  an on-demand tool, as `scripts/hol-import/run dump` needs HOL4.
- **The policy of `docs/native/x86-64-reference-materials.md` §2.** Heather's
  rules were to be original statements. That was amended on 2026-12-10 for
  a generated model beside them. A transcribed Primary model is a further
  step and needs its own amendment when it lands.

---

## 9. Minus's direction (2026-12-18)

Given after reading §0–§8 in summary. The readings in brackets are the
thread's, not Minus's words.

1. **Readable source.** "We want readable source." [Reading: the Heather
   copy is ordinary library text that people read and edit, in the manner
   of the AnTT copy, and not kernel terms exported from compiled Lean.]
2. **Adopt more dramatically.** "We should aim to adopt more dramatically
   … This isn't a small iterative step."
3. **Both models, compared.** "What would be ideal is *both* Sequent and
   Rattle, where we compare the formal models to the extent we can and thus
   find distinctions to improve our Primary model. So perhaps that's what we
   should do, adopt Rattle as Primary model effectively, have Sequent (and
   possibly other implementations) as sanity checks." [Reading: this
   changes the role `issues/isa-model-platform-assumption.md` gives
   Sequent's model on x86-64, from the assumption to a cross-check. The
   Primary model is Heather's own text from then on and is improved where
   comparison finds it wrong.]
4. **Sequent's A64 stays**, "etc, anyway".
5. **Better floats** are wanted.
6. **The standard.** "We want our language to be *fundamentally accurate
   and high quality deeply*."
7. **No trial run as a gate.** "Does a spike tell us anything real? If
   kernel check time or cost is bad that's just something Heather *has to
   improve as we should be able to handle such things*."
8. **The simulation should be easy to restate.** "We should also consider
   aiming for how we make the simulation easy to restate etc."

Later the same day, after §10 was put to Minus:

9. **The Lean is not needed as such.** "We don't need the lean precisely.
   It might be good to vendor it, but it's a lot of extra code to bring
   along, and we're mostly translating it anyway. Though having a proved
   equivalence would also be neat, but that's kind of extra work that's
   not important right now." On pinning: "I'm not sure." The build may be
   run: "you can run the lean build."
10. **What matters now.** "Right now what's important is getting Heather
    stronger and able to make a first release. We should fix the various
    gaps as we go. And if there's like issues of proofs being far too long,
    then we can also consider those as issues to file and consider whether
    to fix or make tools for."
11. **The Linux model: yes.** "x86 user, yes."
12. **Location:** "sure, I guess, not sure."
13. **Before starting:** "step back before we start and ask what each of
    this gives us for making Heather a perfect language, aiming high, while
    being verified and using this to its fullest degree."
14. **What the model is for.** Said after the thread had ranked the model's
    use as a test of the language first: "I agree it provides value on
    testing what heather can represent and so on, but fundamentally the
    biggest value is that it gives us a very accurate model of x86-64."
    [Reading: accuracy is the measure. The copy must lose none of it,
    evidence that the copy is accurate ranks with the text, and Heather's
    theorems about native code should come to rest on it. What the work
    teaches about the language follows from doing it and is not its aim.]

Not yet decided: where the copy lives and under what notice, whether the
upstream Lean is checked in beside it or only named by commit, how much of
the machine beyond user mode is copied first, and what becomes of
Heather's own `Instruction` type. §10 proposes answers; points 9 to 13
were given after it and override it where they differ.

---

## 10. Shape of an adoption (proposal, open)

The thread's proposal after §9. Nothing here is decided.

### 10.1 Three things, built together

1. **The text.** All of `x86`'s definitions and then `x86-user`'s, file for
   file, names and comments kept, with the pinned Lean beside it. The first
   files fix the conventions (the counterpart of the AnTT README's Logic
   and Names sections) before the rest are written against them. A language
   gap met on the way is fixed in Heather and not worked around.
2. **The evidence.** A harness that does not care which model it runs:
   observations replayed, Sequent's step compared, the Lean interpreter's
   trees compared. It can start today on the two models already here.
3. **The waist.** The one-thread reading of a request tree, the statement
   that Heather's rules are allowed by it, and one top-level theorem
   restated on the process machine.

### 10.2 The waist

Heather's run statements are existential. `Site::Runs` says every state at
an offset *has* a run to the next offset
(`lib/std/arch/x86_64/x86_64_asm_runs.hthr`), and soundness rests on
determinism up to undefined flags (`SameDefinedState`). On a model that is
nondeterministic by design, three facts carry such a statement down:

- **Simulation.** Every run of the Primary model on a form's bytes projects
  to a step Heather's rule allows.
- **Definedness.** Where Heather's rule has a step, the Primary model is
  not stuck and does not fault.
- **Determinism, as now**, at Heather's level, so that the run that exists
  is the run that happens up to what the rule leaves open.

Heather already has most of the vocabulary. `lib/std/itree/` has trees over
a container of events (`Events { Cmd, Resp: Cmd → Type }`; `ITree` with
`Ret`, `Tau`, `Vis(c, k)`, `Cut`), handlers (`ITree::interp`), and
simulation along a map of calls under a contract (`TraceMap`,
`Contract { valid, owes }`, `ITree::Sim`, `Program::Simulates`), where
`valid` says which answers the environment may give. `Prog α` is such a
tree over `(Req, Req.Ans)` that returns either an exit or a value, with no
`Tau` and no `Cut`; a profile, and one thread's view of memory, are
contracts. `Tac` (`lib/std/tactic/tactic.hthr`) is the same inductive
again.

Checked on 2026-12-18 with a scratch file, against a debug build at
`fc19428`: `Prog` with its dependent answer type declares as written;
`bind`, a reading that asks for every admitted answer (`wp`), one that
asks for some (`Reaches`), and the embedding into `ITree` all elaborate
and pass the kernel; a `wp` statement about a two-request program is one
line, and its false variant is refused. The refusal is unreadable, which
is `issues/tier2-fold-goal-prints-w-encoding.md`.

The proposal is to put one small definition in the middle and state
everything against it:

- **A flat reading of a tree.** An interpreter that answers `load`,
  `store` and `fetch` from one thread's view of memory, `translate` from an
  address space, and `choice` and `any` from an oracle. It is the same
  object as the demo compiler's weakest precondition and Rattle's
  `execution` library (§3), and the same object a replay harness needs.
- **Proved once:** one thread's view of the process machine is the flat
  reading (store buffers forward a thread's own stores; code that is stable
  and not writable is fetched as it stands).
- **Stated per form, from a table:** a map from Heather's `Instruction` and
  step forms to the Primary model's `Instr`, and one generic statement over
  it: the bytes agree with the Primary encoder's, and the flat reading of
  `Instr.run` is within `Execute`. A tactic walks the tree. Adding a form is
  adding a row.
- **The same statement serves the other comparisons.** Sequent's step and a
  hardware observation are both compared with the flat reading (§6), so
  pointing the comparison at another model is another map, not another
  proof architecture.
- **Two readings, one recursion.** "Every admitted answer ends in `Q`, and
  no leaf is an exit" is what a rule and a compiled program need, and it
  carries simulation and definedness in one formula. "Some admitted answers
  end in `Q`" is what an observation or another model's step needs. A trace
  from the Lean interpreter is checked by following the tree.

The universal reading is also the shape a top-level theorem should take on
a model that is nondeterministic by design (Rattle's `Correct` has it:
every run stays defined, ends, and satisfies the postcondition; the
omnisemantics of Charguéraud, Chlipala, Erbsen and Gruetter is the general
account). Heather's `Runs` proofs need not change: an existential run at
Heather's level, with the determinism Heather already proves, gives the
universal statement there, and the per-form lemmas carry it down. That
bridge is one theorem, stated over any bottom model that supplies the
per-form lemmas, so it is instantiated at the Primary model and, as a
check, at Sequent's.

### 10.3 Floats

Three definitions of IEEE arithmetic would then be Heather text: the
Primary model's (exact rational, rounded once), Sequent's executable
kernels, and Heather's own float library. The proposal is that Heather's
library is the meaning, and the other two are proved equal to it per
operation and format, as `issues/float-ops-agree-with-sse-model.md` already
asks of Sequent's. Evaluation then goes through whichever is fast.

### 10.4 Order

User mode first: `Base`, `Config`, `State`, `Machine/{Request,Prog,Memory}`,
`Sem`, `Syntax`, `Arith`, `Insn/General` and `Insn/Simd`, `Decode`,
`Encode`. Then the process machine and Linux. Then `Delivery`, `Msr`,
`Insn/System`, `Virt` and the full machine's step rules, which complete the
copy and are what the subset theorems are stated over. The register record
and the instruction type name system state from the start, so `State` and
`Syntax` are copied whole.

### 10.5 For Minus to decide

1. Where the Primary model lives, and that its directory is Apache-2.0 only
   and embedded in the binary (§7).
2. Whether the pinned Lean sources are checked in beside it, as Sequent's
   dumps are.
3. Whether `x86-user` is adopted with it, so that Heather's Linux layer
   becomes a view proved against it as `Execute` does.
4. Whether Lean 4.33.1 becomes an on-demand tool for the comparison lane.
5. Whether Heather's `Instruction` and `Asm` stay as the compiler's
   interface indefinitely, or new families (SSE, AVX) are emitted as the
   Primary model's `Instr` from the start.
