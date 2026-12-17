---
title: Prove the compiler against the generated ISA models as the platform assumption
status: open
labels: [native,x86,arm64,semantics,design]
area: heather-in-heather
milestone: [hih-program-logic]
created: 2026-12-10
updated: 2026-12-17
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
  agrees with the byte-addressed memory model the program logic uses. The
  add slice (below) chooses none: its theorems hold for every storage
  record, and take read-after-write of the registers as a hypothesis
  (`X86RegLaws`). The memory laws, and the instance the program logic's
  memory gives, are still to state.
- What the first slice is. Candidate: the integer forms the compiler emits
  today, so item 3 can be measured against existing proofs before any new
  family is added. Measured 2026-12-16 (log): those are 17 of the model's
  191 instruction constructors, and its decoder accepts every encoding the
  compilers' checked-in output contains.
- Cost. Measured 2026-12-17 (next section): every link of the chain from
  emitted bytes to the executor's equation is a `refl` or a two-line
  congruence proof over variables, and costs milliseconds. What is not
  free is the normal form of a post-state, which carries the model's
  operand-size masks. The two gaps in `bv_decide` that section ran into
  are closed ([[bv-decide-generated-isa-terms]]).
- Direction. Minus (2026-12-17) asked what going further than item 3 would
  take: state the compiler directly over the generated instruction type and
  step, and delete the hand-written model, instead of keeping it as the
  interface with each rule proved against the generated step. The log entry
  of that date has what was measured for it; Minus then said to start with
  the add slice, which is the next section. Which compiler statement moves
  first, and when the hand-written model's files go, is not decided.

## The lemma chain, measured (2026-12-17)

Scratch proofs against the generated module as it stands (x86-hol
`3bbead5`), each kernel-checked. Item 4's "ran the kernel out of fuel" was
about whole test cases through upstream's harness, which build a machine
state from association lists; none of what follows does.

1. **The executor: one equation per instruction constructor.** For each of
   the 191 arms of `sq_execute_with`, a theorem with the arm's body as its
   right side, and storage, processor record, oracle, state and operands all
   variables:

   ```
   theorem exec_SqMovImm<A, B, C, D, E>(ops: SqX86Storage<A, B, C, D, E>, cpu: SqX86Cpu, u: SqEflags, len: Nat, s: SqX86Machine<A, B, C, D, E>, sz: SqSize, d: SqRm, imm: BitVec(64)):
       sq_execute_with<A, B, C, D, E>(ops, cpu, u, SqMovImm(sz, d, imm), len, s)
       = sq_next_rip<A, B, C, D, E>(len, sq_write_operand<A, B, C, D, E>(ops, sz, s, len, d, (imm).band(sq_size_mask(sz)))) { refl }
   ```

   A script cut them out of the generated text (split the `match` at its
   depth-0 arms). All 191 check by `refl`; the whole set costs less than
   two seconds beside the half minute the imported model takes to
   elaborate, and the dearest (`SqCmpxchg2`) tens of milliseconds. So the
   generator can emit this layer itself, and it adds no trust: a wrong
   equation does not check.
2. **Decoding emitted bytes.** `sq_decode` on a concrete instruction is a
   `refl` of about nine thousand kernel steps. A register-parametric
   encoder checks by cases: all 256 register pairs of `add r64, r64` as
   sixteen `refl` theorems (one `refl` over all 256 exceeds the kernel's
   budget, and the refusal says to stage it). Immediates stay variables at
   no cost, and so does the rest of the code stream:

   ```
   theorem add_ri8_in_stream(imm: BitVec(8), rest: List<BitVec(8)>):
       sq_decode(Cons((0x48: BitVec(8)), Cons((0x83: BitVec(8)), Cons((0xC0: BitVec(8)), Cons(imm, rest)))))
       = SqDecodedC(SqBinopImm(SqADD, SqS64, rax, sq_imm_value(1, sq_le_word([imm]))), 4) { refl }
   ```

   So "the decoder does not look past the instruction" needs no theorem
   about the decoder; each form's `refl` says it. `add r/m64, imm32` with
   four byte variables checks the same way.
3. **The decoded immediate against the encoder's.** What comes back is
   `sq_imm_value(k, sq_le_word(bytes))`, to be shown equal to the sign
   extension of the immediate the encoder split into bytes. With the width
   changes spelled `zero_extend`/`truncate`/`sign_extend` that is a
   `bv_decide` goal (the 32-bit one checks in under a second); as generated
   they are `widen_bits` and `sresize`, which the reader refuses
   ([[bv-decide-generated-isa-terms]]).
4. **Fetch: x86's `step_decoded`.** arm64-hol proves this theorem upstream
   (`arm64StepTheory`); x86-hol has no step-lemma theory. Here it is two
   lemmas, for any storage, processor record, oracle and state. `step_body`
   and `step_tail` are `sq_step_with`'s body with the fetch count, then the
   decode result, as a parameter, so that each hypothesis is used by one
   `cong_fn` and the rest is conversion:

   ```
   theorem step_decoded<A, B, C, D, E>(ops: SqX86Storage<A, B, C, D, E>, cpu: SqX86Cpu, u: SqEflags, s: SqX86Machine<A, B, C, D, E>, i: SqX86Instr, len: Nat, n: Nat,
       hn: sq_fetchable<A, B, C, D, E, A, B, C, E>(ops, (15: Nat), s, (s).rip) = Succ(n),
       hd: sq_decode(sq_read_bytes<A, B, C, D, E, A, B, D, E>(ops, Succ(n), s, (s).rip)) = SqDecodedC(i, len)):
       sq_step_with<A, B, C, D, E>(ops, cpu, u, s) = sq_execute_with<A, B, C, D, E>(ops, cpu, u, i, len, s)
   {
       trans(cong_fn(λ (k: Nat) => step_body<A, B, C, D, E>(ops, cpu, u, s, k), hn),
           cong_fn(λ (d: SqDecoded<SqX86Instr>) => step_tail<A, B, C, D, E>(ops, cpu, u, s, Succ(n), d), hd))
   }

   theorem fetch_one<A, B, C, D, E>(ops: SqX86Storage<A, B, C, D, E>, k: Nat, s: SqX86Machine<A, B, C, D, E>, a: BitVec(64),
       h: sq_allowed((SqExecute: SqAccess), (((ops).get_perm)((s).perms))(a)) = True):
       sq_fetchable<A, B, C, D, E, A, B, C, E>(ops, Succ(k), s, a) = Succ(sq_fetchable<A, B, C, D, E, A, B, C, E>(ops, k, s, (a).add((1: BitVec(64)))))
   {
       cong_fn(λ (b: Bool) => (if b { Succ(sq_fetchable<A, B, C, D, E, A, B, C, E>(ops, k, s, (a).add((1: BitVec(64))))) } else { (0: Nat) }: Nat), h)
   }
   ```

   With them, "`48 01 D8` is executable and resident at `rip`" (three
   permission facts, three byte facts) gives `sq_step_with(ops, cpu, u, s)
   = sq_execute_with(ops, cpu, u, SqBinopC(SqADD, SqS64, rax, SqRmReg(3)),
   3, s)`: three `fetch_one`, three `cong_fn` on the bytes, and the
   decoder's `refl` over the unknown tail. Tens of milliseconds, and the
   same proof for any instruction of that length. Still to write: the
   length-generic form (`k` resident bytes, by induction, with the address
   arithmetic `fetch_one` leaves as `a.add(1).add(1)…`).
5. **The post-state a compiler proof reads.** On the functional storage
   instance with a variable state, after `add rax, rbx`: `rip` is `s.rip +
   3` by `refl`, an untouched register is itself by `refl` (the update is
   `if e.eq_bit(r) { v } else { f(e) }` and the comparison computes), and
   the destination by `refl` is `((s.regs(0) & m) + (s.regs(3) & m)) & m`
   with `m` the 64-bit mask. The model is written once for all four operand
   sizes, on 64-bit words under `sq_size_mask(sz)`, so every rule at 64
   bits carries masks that mean nothing, and at 32 bits masks that mean
   zero extension. A size-specialised layer (per family: the 64-bit form
   without masks, the 32-bit form as `zero_extend`) is the derived artifact
   to generate next; `x & ones = x` is a bitwise fact, while asking
   `bv_decide` for the whole `((a & m) + (b & m)) & m = a + b` sends a
   64-bit adder to the solver ([[bv-decide-generated-isa-terms]]).

## The add slice (2026-12-17)

The chain above, written down once for one family and kept: `isa/x86_64/`
(`isa/README.md` has the module map and how to add a form), checked by
`scripts/hol-import/run check`.

- **The executor's equations are generated.** `scripts/hol-import/derive_exec.py`
  writes `vendor/sequent-isa/x86isa_exec.hthr` (191 theorems) and
  `arm64isa_exec.hthr` (62) beside the modules; `translate --check` holds
  them to the modules.
- **Encoder against the decoder.** `x86_encode_binop_rr64(op, d, r)` for the
  nine two-operand ALU operations, and `x86_binop_rr64_decodes`: its bytes
  followed by anything decode to `SqBinopC(op, SqS64, SqRmReg(d),
  SqRmReg(r))` and length 3. The ModRM register fields stay Boolean
  variables under `refl` (the decoder slices them structurally); the two
  REX extension bits are split by cases, because the decoder compares whole
  prefix bytes. So a register-register form is four `refl`s per opcode for
  all 256 pairs, not the sixteen of item 2, and a few hundred milliseconds
  for the whole family.
- **Code at RIP to a step, for any length.** `X86CodeAt(ops, perms, mem,
  bytes, a)` is residency as the model's fetch sees it. `x86_code_step`: a
  resident encoding of at most fifteen bytes that decodes to `i` whatever
  follows makes `sq_step_with` equal `sq_execute_with` on `i`. This is
  item 4's length-generic form. `x86_step_decoded` under it is one
  `simp_only(sq_step_with, count, decoded)`, a few seconds, with nothing of
  the generated step restated by hand.
- **The 64-bit rule.** `x86_add_rr64_step`: `add d, r` resident at RIP
  steps to `SqNext(x86_add_rr64_after(ops, 3, d, r, s))`, whose destination
  is `a + b` with no masks. Removing them took `band_all_ones_r` three
  times and no `bv_decide`.
- **A block runs.** `X86Item` (instruction, bytes, state after) and
  `X86Straight` (it decodes, steps without a fault, keeps memory and
  permissions, advances RIP by its length); `x86_block_steps` is
  `block_steps` of `x86_64_asm_runs` over `sq_step_with`, and
  `x86_run_functional` identifies the generic run with the model's `sq_run`.
- **The compilers' own bytes.** `x86_native_binop_bytes`
  (`x86isa_native`): `canonical_bytes` of the hand-written model, which
  every compiler emits through, gives for `AddRR`, `SubRR`, `AndRR`, `OrRR`,
  `XorRR`, `AdcRR`, `SbbRR`, `CmpRR` and `TestRR` exactly this layer's
  encoder's bytes, for all 256 register pairs. So the generated decoder
  reads what the compilers already emit, and `x86_native_add_rr_step`
  takes `canonical_bytes(AddRR(d, r))` resident at RIP to the generated
  model's step. The emitting side of a compiler can stay as it is while
  its statement moves; only the encoder of the hand-written model is used.
- **What a client sees** (`x86isa_tests`). The encoder's bytes for four
  instructions are GNU as's. `two_adds_run`: `add rax, rbx; add rax, rcx`
  resident at RIP runs two steps to RAX = rax + rbx + rcx, RIP + 6, code
  still resident, for every lawful storage, processor record and oracle
  stream; `two_adds_sq_run` is the same as the model's own `sq_run` on its
  functional storage over the six literal bytes.

What it measured. Every proof in the layer is milliseconds except the
family's decode (hundreds) and the one `simp_only` (seconds); the cost of
working here is the model's elaboration, paid once per file that imports
it, cache or no cache ([[import-over-warm-declaration-store-elaborates-slowly]]),
so the check tier's time is that once per file. That, and the generated
modules not being on the library search path, is why the layer is staged
in `isa/` and not under `lib/`.

Not in the slice, in the order they come up:

1. Immediate forms beyond ADD. `add r64, imm8` and `add r64, imm32` are
   in (`x86_add_ri8_step`, `x86_add_ri32_step`): the immediate's round trip
   is a `bv_decide` goal on the generated terms as they are, which
   [[bv-decide-generated-isa-terms]] made readable. The other seven
   group-1 operations share the bytes but for the ModRM reg field.
2. Memory operands and the stack: laws for `get_byte`/`put_byte` beside
   `X86RegLaws`, residency surviving a write elsewhere, and the instance
   the program logic's memory gives.
3. Flags as a later instruction reads them (`cmp`/`test` then `jcc`), and
   the undefined ones under the oracle.
4. Control flow: `X86Item` is straight-line only; `jmp`, `jcc`, `call`
   and `ret` need the run lemma's other half (`Site::runs_block`'s
   branches).
5. The 32-bit forms, whose masks mean zero extension.
6. The boundary at `0F 05` (item 6 of the shape).
7. One existing compiler theorem restated over this layer, which is where
   deleting the hand-written model starts. Its bytes carry over
   (`x86_native_binop_bytes` is the pattern, one such equation per form
   the compilers emit); its machine state and step relation do not.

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
- 2026-12-17: Measured for the direction question in Open (rewrite over the generated vocabulary and delete the hand-written model, against item 3's "keep Heather's relation as the interface"). (a) What the compilers use of the hand-written model, by counting names in `lib/native/bytes_level`, `lib/native/function_ir`, ownership and `lib/std/os`: none of `decode_instruction`, `decode_step_form`, `DecodesInstruction`, `DecodedAt`, `canonical_bytes`, `ExecuteAt`, `execute_register` is used there at all; what is used is `execute_block_normal` and `execute_normal` over instruction lists (about two hundred uses), `MachineSteps` and `CodeResident` over bytes in memory, and `read_gpr`/`write_gpr` (over a thousand). `Region::lower_correct` is a statement about `execute_block_normal(code, s).gprs`, and `lower_program_meets` about `Site::Meets`. (b) `FetchedStep` (`lib/std/arch/x86_64/x86_64_fetched_code.hthr`) is "there is an emitted form whose canonical bytes are at `rip`, and it executes"; it does not call a decoder, so the hand-written decoders and their completeness theorems (about 3,600 lines counting declarations by name, the largest named part of the roughly 12.5k lines of instruction, encoder and decoder text) are not on the path of any compiler theorem. (c) The hand-written `Instruction` has 53 constructors, register and immediate forms only; the 17 generated constructors the compilers' output decodes to (previous entry) cover them with memory operands on every family. (d) The lemma chain a rewrite would hang from is measured in the section above: executor equations, decode of emitted bytes with variables for immediates and the stream's tail, the fetch lemma. (e) Upstream has the encoder side for A64 only: `arm64StepTheory` exports `decode_of_encode_*` (`encode i = SOME w ⇒ decode feat w = SOME i`, per form), `step_decoded`, and generated `execute_*`/`step_*` equations for the forms CakeML uses, and `asl-equiv/` relates the A64 model to Arm's own specification (read, not built here). For x86-64 there is no encoder and no step-lemma theory upstream, so those are ours to state against `sq_decode`; their statements for A64 are the template, and can be re-proved here over the translated text as a check on the translation. Unmeasured: what the `Site::runs_*` and stack and store bridging lemmas cost over the generated step, and the post-state normal forms (masks) at the scale of a whole block.
- 2026-12-17: The add slice, after Minus's "start with the add slice". New: `scripts/hol-import/derive_exec.py` (the executor's equations, generated beside both models and held to them by `translate --check`), and `isa/x86_64/` with six modules, about 550 lines: code at RIP to a step for any length (`x86_code_step`), the encoder for the nine register-register ALU operations at 64 bits against the generated decoder (`x86_binop_rr64_decodes`), the maskless ADD rule (`x86_add_rr64_step`), the block run (`x86_block_steps`, the hand-written model's `block_steps` over `sq_step_with`) and a client's two-instruction theorem down to `sq_run`. All for any storage record, processor record and oracle; registers are read through two assumed laws (`X86RegLaws`), which the functional storage has by computation. `scripts/hol-import/run check` now checks the models, the equations and this layer (exit 0; ten files, each paying the model's elaboration).

  Two things differ from the scratch chain of the section above. A register-register form needs four `refl`s per opcode, not sixteen: only the REX extension bits must be literal, the ModRM fields can stay Boolean variables. And `x86_step_decoded` no longer restates the step's body: `simp_only(sq_step_with, count, decoded)` rewrites the model's own definition, at seconds where the restated form cost milliseconds, in exchange for nothing to re-copy when upstream rewords the step.

  Open after it: the list at the end of the slice's section. Nothing in `lib/` uses the layer, and no `scripts/test` lane checks it. `--timings` gave no rows for the two `Exists`-stating client theorems ([[timings-rows-missing-for-exists-theorems]]), so their cost is not among the figures.
- 2026-12-17: The two `bv_decide` gaps named in "The lemma chain, measured" (items 3 and the masks) are fixed ([[bv-decide-generated-isa-terms]]): `sq_imm_value(1, sq_le_word([imm])) = imm.sign_extend(56)` and the imm32 form over four bytes now check by `bv_decide()` against the generated terms as they are (`widen_bits`, `sresize`), and `((a & m) + (b & m)) & m = a + b` at 64 bits closes in the normalizer without the solver. A 32-bit mask (`x.band(sq_size_mask(SqS32))`) still goes to the solver; it checks, but is not yet normalized to a truncation and zero extension.
