---
title: Prove the compiler against the generated ISA models as the platform assumption
status: open
labels: [native,x86,arm64,semantics,design]
area: heather-in-heather
milestone: [hih-program-logic]
created: 2026-12-10
updated: 2026-12-16
---

Minus's direction (2026-12-10): the models generated from Sequent's HOL4
theories (`vendor/sequent-isa/`) are what Heather's compiler should be
proved against, and what tables should be generated from, "because we have
to assume sanity of platform somehow". So the trusted statement about the
processor becomes "it behaves as this generated Heather text says", once,
and hand-written rules stop being trusted.

[[hol-generated-isa-models]] owns producing the models and the evidence
that they match hardware. This issue owns using them.

## Shape

1. **One named assumption per ISA.** A single definition says what a
   processor step is, in terms of the generated `sq_step_with` (decode,
   then execute, over an abstract storage record). Every compiler theorem
   is then visibly relative to that name, and nothing else about the
   processor is assumed.
2. **Only what hardware guarantees.** The generated x86-64 step takes two
   parameters that carry everything vendor-defined: the values of the flags
   an instruction leaves undefined (`u: SqEflags`), and a record of
   processor choices (`SqX86Cpu`: bit scans of zero, 16-bit double
   shifts by more than 16, 16-bit `BSWAP`, the `RCPPS`/`RSQRTPS`
   tables). Compiler theorems hold for every value of
   both. The hardware replay fixes them to the observed chip
   (`SqCpuDeFacto`), which is evidence about the model and not something a
   proof may use. A64's step takes a record of which extensions are
   present (`SqArm64Feat`).
3. **Heather's own rules become lemmas.** [[x86-64-machine-model]] owns
   Heather's x86-64 step relation and says it is the one bottom model.
   Assumed here: only that the relation keeps undefined outputs local to
   the affected locations. To settle with that issue: the relation stays
   as the interface the compiler and program logic use, and each rule is
   proved to be a step the generated model allows, so the trust moves down
   and the proofs above do not move. [[x86-flags-vendor-defined]] then reads
   the flags both vendors define off the generated model.
4. **A step-lemma layer.** The generated definitions evaluate well and are
   not proof-friendly: ten whole-case theorems through Sequent's own
   harness ran the kernel out of fuel
   (`docs/surveys/sequent-hol-isa-survey.md` §10.3). The usable form is one
   lemma per instruction form, "these bytes decode to this instruction, and
   executing it has this effect on registers, flags and memory", proved
   once and used from then on. CakeML's backend is proved against
   generated ISA models this way, through per-target encoder proofs.
5. **Generate tables from the model.** The encoder side comes from the
   decoder: for each encoding form the compiler emits, a `refl` theorem
   that decoding the emitted bytes gives the instruction back. New
   instruction families (SSE/AVX on x86-64, all of A64) start from the
   generated model directly, since Heather has no rules there to keep.
6. **Where the operating system takes over.** The generated decoder
   rejects `SYSCALL` (and `SYSENTER`, `INT n`, `HLT`), and Heather's Linux
   layer already treats a terminal `SYSCALL` as the boundary to a separate
   model (`lib/std/os/linux/`). State the combined machine: the generated
   step everywhere, the Linux model's transition at the bytes `0F 05`. The
   two assumptions stay separately named, and they cannot overlap because
   the generated model has no step there.
   [[generated-isa-model-coverage-gaps]] tracks what else the model
   rejects.

## Open

- Which machine state the assumption is stated over. The generated model
  is polymorphic in five storage types (x87 registers, registers, memory,
  permissions, vectors; four before the 2026-12-16 bump) behind a record of
  accessors; proofs need one instance that
  agrees with the byte-addressed memory model the program logic uses.
- What the first slice is. Candidate: the integer forms the compiler emits
  today, so item 3 can be measured against existing proofs before any new
  family is added. Measured 2026-12-16 (log): those are 17 of the model's
  191 instruction constructors, and its decoder accepts every encoding the
  compilers' checked-in output contains.
- Cost. Whether a step lemma is a `refl` over a concrete byte pattern or
  needs symbolic operands, and what each costs in the kernel, is not
  measured.

## What having the models opens up

Filed separately (2026-12-10), each owning its own plan:

- [[isa-checked-peephole-rules]]: rewrite rules found by search and
  checked against the model, up to what the rest of the function observes.
- [[native-vector-instructions]]: SSE/AVX and AES in compiled Heather.
- [[lift-obj-generated-decoder]]: lifting foreign code beyond the forms
  the hand-written model has.
- [[backend-target-interface]]: the backend contract over a target record,
  before A64.
- [[float-ops-agree-with-sse-model]]: the float library against the
  model's IEEE kernels.
- [[isa-model-compiled-emulator]]: the model itself as a compiled program.
- [[jit-against-isa-model]]: a JIT proved against the model.
- [[hol-import-further-models]]: other HOL4 models through the same
  script.

## Out of scope

The operating system and loader side of the platform (system calls, ELF
loading) is not in Sequent's models.

## Log

- 2026-12-11: Item 3 starts in [[x86-execute-rule-against-generated-step]] (`ADD r64, r64`), which states the simulation: a relation between the two states that compares flags only where Heather's mask says defined, and for every oracle and processor record the generated step is one `Execute` allows. Float code adds one more named assumption, MXCSR's control bits at entry ([[x86-mxcsr-entry-assumption]]). What "only what hardware guarantees" has to exclude is being collected by comparing environments directly in [[execution-environment-differences]]; its first run (QEMU against an Intel Xeon, scalar float) found the NaN choice, the denormal-operand flag, and DAZ/FTZ behaviour differing and nothing else.
- 2026-12-16: What one upstream bump did to this plan (x86-hol `4f90811` to `3bbead5`, six days and 64 commits, [[hol-generated-isa-models]]). Upstream spent them on x87 and MMX: the machine state gained a fifth storage type (the x87 registers) and an `x87` field, the processor record went from 5 fields to 19, the instruction type from 137 constructors to 191. Everything of ours that spelled `SqX86Machine<…>` stopped checking (the replay harness did). So item 1's "one named assumption" needs to be a small hand-written module and not a use of the generated names in place: one alias for the state instance, the projections the simulation relation reads, and the statement, quantified over the processor record and the flag oracle. Then a bump edits one file, and the Open point above reads "five storage types" today and whatever upstream makes it tomorrow. What did not move is the reassuring part. `run drift` separates a changed definition from one that only changed type: of the definitions the old model had, 9 changed (the three decoder entry points, the executor, `default_cpu`, `functional_storage`, `lockable` and two packed-integer helpers, all by gaining cases or fields) and 46 were retyped. Nothing an integer step lemma would be stated over changed: `binop_result`, the flag functions, `read_operand` and `write_operand` up to the new type parameter. That is the case for item 4's lemma layer as the insulation: statements over the leaves survive a bump, and only the proofs that unfold `decode_one` and `execute_with` run again. The growth of the processor record costs a theorem nothing as long as no lemma constrains a field, which is what "for every value of both" already says. Two costs to measure before the first slice is chosen: the executor is now a single `match` of 191 arms on one 110 KB line and the module takes about twice as long to check cold as before the bump; and a file that imports the model and uses its step, checked after the model itself, runs into [[import-over-warm-declaration-store-elaborates-slowly]] under the default rail. Last, the A64 model now carries its own copy of the binary64 kernel (arm64-hol took it from x86-hol): 92 declaration names occur in both generated modules, so [[float-ops-agree-with-sse-model]] would be proved twice unless the output is one module per HOL theory ([[hol-generated-isa-models]] item 3).
- 2026-12-16: What the first slice has to cover, measured. The 100 functions under `crates/linked/generated/*.s` (everything `compile-x86` and `compile-owned` emit into the linked binary) were assembled with GNU `as` and every instruction `objdump` finds was given to the generated `sq_decode` by untrusted evaluation: 29,317 instructions, 4,054 distinct encodings, 35 mnemonics. Every one decodes as one instruction of the same length, none is rejected, and together they use 17 of the model's 191 instruction constructors: `SqMov`, `SqBinopImm`, `SqMovImm`, `SqBinopC`, `SqJmp`, `SqJcc`, `SqCall`, `SqShiftC`, `SqLea`, `SqImul`, `SqMovx`, `SqSetcc`, `SqCmov`, `SqNot`, `SqBitCount`, `SqRet`, and `SqNop` for the one `prefetcht0`. So item 4's step-lemma layer for today's compilers is 17 executor arms, all in the integer core the 2026-12-16 bump left alone apart from retyping, and item 5's decode theorems have no encoding to wait for. This says the decoder accepts the bytes and agrees on their length; it does not say the decoded instruction is the one the compiler meant, which is what the lemmas are for. (Seen on the way: 350 of the distinct encodings are `mov r32, imm32` behind an empty REX prefix, `40 b8 …`, a byte the encoder need not emit.) The measurement was a scratch script: a 191-arm `tag` function generated from the `SqX86Instr` line of the module, a linear sweep with `sq_decode`, and `heather eval` over files of 200 encodings, under a minute in all; [[generated-isa-unreached-definitions]] has the same sweep over Sequent's observations.
