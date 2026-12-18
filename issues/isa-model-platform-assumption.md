---
title: Prove the compiler against the generated ISA models as the platform assumption
status: open
labels: [native,x86,arm64,semantics,design]
area: heather-in-heather
milestone: [hih-program-logic]
created: 2026-12-10
updated: 2026-12-18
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
  is polymorphic in four storage types (registers, memory, permissions,
  vectors) behind a record of accessors; proofs need one instance that
  agrees with the byte-addressed memory model the program logic uses.
- What the first slice is. Candidate: the integer forms the compiler emits
  today, so item 3 can be measured against existing proofs before any new
  family is added.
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
- 2026-12-18: Rattle's x86 and Linux model (anthropics/rattle, Apache-2.0, published 2026-12-17) surveyed in `docs/surveys/rattle-x86-model-survey.md`. Minus's direction the same day: adopt it "as Primary model effectively", as readable Heather source, with Sequent's generated model (and possibly others) kept as "sanity checks" and compared against it to find where the Primary model should improve; Sequent's A64 stays. This changes the role this issue gives Sequent's model on x86-64, from the assumption to a cross-check, once an adoption lands. The out-of-scope note above also changes: Rattle's `x86-user` models Linux processes, loading and signals. Nothing is transcribed yet and no issue owns the adoption; the survey's §10 is a proposal for its shape (the text, a model-agnostic evidence harness, and one flat reading of an instruction's request tree that Heather's rules, Sequent's step and hardware observations are all stated against) and its §10.5 lists what is Minus's to decide. Until then items 1 to 4 here stand as written.
- 2026-12-18: [[rattle-x86-model-adoption]] filed: the copy of Rattle's model into `lib/x86/` has started, and it owns which text the x86-64 assumption names from here on.
