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
  (`X86RegLaws`); the memory slice takes the same of the byte store
  (`X86MemLaws`). The instance the program logic's memory gives, and what
  the boundary says of the permission map (the model checks no canonical
  address), are still to state.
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
  permissions, advances RIP by its length; the memory slice below
  generalized the middle two); `x86_block_steps` is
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
2. Memory beyond a frame slot. The laws, residency across a store and the
   slot forms are in ("The memory slice" below); what it leaves is listed
   there.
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

## The memory slice (2026-12-17)

A word stored to and loaded from a frame slot, taken the same way:
`x86isa_mem`, `x86isa_mov` and the slot encoders in `x86isa_encode`.

- **A store cannot touch code, and that is the model's doing.**
  `sq_allowed(SqWrite, p)` is `p.read && p.write && !p.execute` and
  `sq_allowed(SqExecute, p)` is `p.read && p.execute && !p.write`: no byte
  is both writable and fetchable. So `x86_code_kept_by_write` needs the
  access check the store already passed and the two laws of a byte store
  (`X86MemLaws`, beside `X86RegLaws`), and nothing about where code and
  data lie. In the hand-written model this is a law each `Stack` profile
  supplies ("into which a store leaves code where it was",
  x86_64_stack); here it is a theorem about every state.
- **What may be written may be read** (`x86_writable_readable`), again
  from `sq_allowed`: a slot a function may spill to it may reload from, so
  a spill and its reload ask one permission.
- **A stored word reads back** (`x86_word_at_written`). Bytes written to
  distinct addresses read back (`x86_read_written`, by induction, for any
  length); eight addresses in a row are distinct wherever they are, wrap
  included (`x86_word_distinct`: seven `bv_decide` facts `y ≠ y + k`); and
  `sq_le_word(sq_le_bytes(8, v)) = v` is a `bv_decide` goal on the
  generated functions as they are.
- **Two words apart** (`x86_word_at_other`): a word stored at `a` leaves
  the word at `b` as it was when `8 <= b - a` and `b - a <= -8` as
  unsigned words (`X86WordsApart`), which is "they share no byte" with the
  wrap of the address space counted. The condition is on the difference
  alone, so `x86_slots_apart` moves it from two displacements to two
  slots of a frame wherever RSP points, and for two literal displacements
  it is a closed `bv_decide` fact. Underneath, for any two lengths:
  whether an address is in a range is a question about its offset from
  the range's start (`X86OffOut`, `x86_apart_of_off`,
  `x86_range_apart_of_offs`, each an induction with one `ring` identity
  that moves the offset as the address moves); only "an offset of eight
  or more is none of the first eight" and its seven shifts are
  `bv_decide`'s, each about one word and constants.
- **The rules.** `x86_exec_load64` and `x86_exec_store64`: `mov d, [base +
  off]` and `mov [base + off], r` ask the model's `sq_access_ok` on the
  eight bytes and give the state after by name. The executor's arm is an
  `if` on the check; the rule rewrites the check's answer to `True`.
- **Blocks whose instructions can fault.** `X86Item` gained `needs`, a
  Boolean of the state (the model's own check, `True` between registers),
  `X86Straight` asks for it where it used "never faults", and its
  "keeps memory" became "code anywhere is still code after". A block
  needs each instruction's need of the state that instruction runs in
  (`X86BlockNeeds`); `x86_block_steps` no longer says memory is unchanged,
  and `x86_block_keeps_code` carries residency past the block.
- **Frame slots as the compilers write them.** `[rsp + disp8]` and
  `[rsp + disp32]`, load and store: ModRM with a SIB byte and a
  displacement, the register fields variables as before, the displacement
  a variable (its sign extension is the immediate's `bv_decide` fact).
  `x86_native_spill_bytes` and its three siblings: the bytes of
  `StackStore`, `StackLoad`, `StackStoreFar` and `StackLoadFar`
  (x86_64_stack) are these encoders', for all sixteen registers and every
  displacement.
- **What a client sees.** `spill_add_reload_run`: `mov [rsp + 8], rax;
  add rax, rbx; mov rcx, [rsp + 8]` resident at RIP, the slot writable,
  on any storage with the register and byte laws: three steps, no fault,
  RCX holds what RAX held, RAX the sum, RIP + 13, the code still resident
  in the changed memory. Its proof names the two intermediate states and
  says once that RSP is where it was. `swap_through_frame_run`: `mov
  [rsp + 8], rax; mov [rsp + 16], rbx; mov rax, [rsp + 16]; mov rbx,
  [rsp + 8]`, both slots writable: four steps, the two registers
  exchanged. The second store leaving the first slot alone is one call
  of `x86_store64_other` at `x86_slots_apart(rsp, 16, 8, …)`.

Costs: every proof milliseconds, except the `bv_decide` facts: about a
million kernel steps each for the seven "an address is none of the seven
after it" facts, three million for the word's bytes, and four to five
million for each of the fifteen offset facts, which are now most of the
module after the model's import.

What it found about the tactics. The first statement of apartness asked
`bv_decide` about two addresses at once (`8 <= x - a` gives `x ≠ a + k`;
`8 <= b - a` and `b - a <= -8` give `8 <= (b + 1) - a`): tens of seconds
to four minutes a fact, twenty-odd minutes for the module, against two
seconds a fact once each is about one offset. The identity that moves an
offset (`x - (a + 1) = (x - a) - 1`) it does not finish at all: the
solver answers and the kernel refuses the proof for fuel; `ring` proves
it in milliseconds ([[bv-decide-shared-subcircuits]]). And `ring` on a
word difference is refused when its imports are replayed from the cache,
which the inner loop does and this tier does not
([[ring-word-difference-refused-over-replayed-imports]]).

What it found about the model. It has no canonical-address check: an
address is 64 bits, arithmetic wraps, and whether an access faults is the
permission map's word alone. The hand-written model asks
`WordCanonical(address)` of every load and store. So "the permission map
allows nothing at a non-canonical address" is a fact about the state a
process starts in, to be stated at the boundary (item 6 of the shape),
not a side condition of each access.

Not in it:

1. Slots by index. `X86WordsApart` is proved here for two literal
   displacements; a compiler proof wants it of slots `8 * i` and `8 * j`
   with `i ≠ j` under the frame's size, one arithmetic lemma that is not
   written. Nor is a word against a range of another length (a byte in a
   word's slot), though the two inductions take any lengths.
2. Other bases and an index (`[base + index*8 + disp]`), and RIP-relative
   data. A base register in ModRM r/m needs the cases 100 (SIB) and 101
   (RIP-relative under mod 00) excluded, so its encoder takes a restricted
   base as `PlainBase` does.
3. Narrow loads and stores (a byte, 32 bits with zero extension, MOVZX,
   MOVSX): `sq_load` at another size and `sq_merge_reg`.
4. `push`, `pop`, `call` and `ret`: a store or load with RSP moving, and
   for the last two RIP from memory (item 4 above).
5. The instance of `X86MemLaws` for the program logic's memory, and the
   boundary's facts about the permission map.

## The control-flow slice (2026-12-17)

Jumps, branches and runs between offsets of a program: `x86isa_jump`,
`x86isa_flow`, the jump encoders in `x86isa_encode`, TEST in `x86isa_alu`,
and two whole programs in `x86isa_flow_tests`. It follows Minus's decision
on the direction question in Open (2026-12-17): the compilers keep their
own instruction syntax (`Instruction`, and the label assembler `Prog` /
`Asm`), its meaning is the generated model's, and the hand-written
semantics is what gets deleted; control flow comes first, with C0's
(`lib/c0/c0_asm.hthr`) as the first whole client.

- **A jump and a branch are one line each in the model.** Neither can
  fault, touches memory or reads the oracle, so the rules only name the
  state after (`x86_jump_after`, `x86_branch_after`). A branch is a jump
  where its condition holds and a fall-through where it does not
  (`x86_branch_taken`, `x86_branch_not_taken`).
- **All sixteen conditions decode from one theorem a form.** The condition
  is four bits of the opcode byte. The decoder compares opcode bytes whole,
  so those bits are split by cases; the displacement stays a variable, and
  the decoder hands on its sign extension as it does an immediate's.
- **One notion of a run** (`X86Runs`): from offset `from` to offset `to` of
  a program resident at any address, `pre` to `post`, both predicates on the
  whole state, for every oracle. The hand-written model has two: runs whose
  predicates read the registers and that leave memory alone
  (x86_64_asm_runs), and a second layer for the stack (x86_64_stack_runs).
  Here a block with a store is a block like any other, because "a store
  leaves code where it was" is a theorem (the memory slice). Whether a call
  and a return fit the same notion is not known yet.
- **No flag is tracked as defined.** The hand-written layer records which
  flags a block leaves defined (`block_flags`) so that a branch may read
  them. Here the oracle is quantified in the run, and a flag an instruction
  leaves undefined is whatever the oracle says: a proof that branches on it
  cannot be written, with nothing to track. (Negative control: TEST's
  auxiliary carry is not provably clear.)
- **A loop needs no rule.** `count_runs` is an induction on the turns left
  that composes the block, branch and sequence rules: the backward branch's
  taken run is the induction hypothesis, and the outcome a turn rules out
  is a run from no states (`x86_runs_never`).
- **Where a jump lands** is an equation between offsets,
  `ofNat(from + len) + disp = ofNat(to)`, and where a piece sits is
  `code.drop(from).take(len) = bytes` (`X86Placed`). Both are `refl` for a
  given program.

The two programs, bytes as GNU `as` gives them: `test rbx, rbx; je; add
rax, rcx; jmp; add rax, rdx` (`pick_runs`: RAX gains RDX where RBX is zero
and RCX where it is not), and `add rax, rcx; add rbx, -1; test rbx, rbx;
jne` back to the start (`count_runs`: RCX added once a count, RBX zero at
the end; `count_three_runs` for a count of three).

Costs, one kernel worker: each rule of `x86isa_flow` is a few thousand
kernel steps, `x86_runs_trans` about twenty thousand; `pick_runs` 26
thousand, the loop's body 20 thousand and its induction 10 thousand; the
sixteen-way split of the condition bits is the dearest thing here, one to
two hundred thousand steps a form. A file's check is still mostly the
import of the model.

Negative controls (scratch, six of six refused for the stated reason): a
branch placed one byte off, a jump whose displacement lands one byte off,
`jne` read as `je`, a count of four given as three turns, the loop said to
add one time fewer, and TEST's auxiliary carry said to be clear.

Not in it:

1. ~~The label assembler.~~ In `x86isa_asm` (2026-12-17): an item of an
   assembled `Prog` is a piece of the code at the layout's offset
   (`x86_asm_placed`, a fact about lists, so it reads neither machine
   model), the four jump items' bytes are the new encoders', and the
   layout check's landing facts (`ShortForward`, `ShortBack`,
   `JumpsForward`, `JumpsBack`) give the landing equation
   (`x86_short_lands`, `x86_near_lands`), so the checks a compiler runs
   today are used as they are. `pick_prog_runs` proves the branch program
   written as a `Prog` with `TestRR`, `JccShort`, `AddRR`, `JmpShort`.
   Not linked: `CallTo`, `Ret`, the spill items, `Load`/`Store`, `Hole`
   and `Proved`.
2. ~~C0's straight-line half.~~ Proved (next section, 2026-12-17). C0's
   two control-flow theorems (`x86isa_c0`: `x86_runs_c0_if_nz`,
   `x86_runs_c0_while_nz`, for the programs `emit_if_nz` and
   `emit_while_nz` emit and with the layout hypotheses the originals take)
   are each a composition of the item rules: 55 and 82 lines where
   `site_runs_c0_if_nz` is 81 and the loop with its two helpers 172, which
   unfold the run and step through states.
3. `call` and `ret`, and with them the hand-written stack layer's clients
   (`c0_call`, `function_ir_lower_calls`).
4. A frame rule. A fact about state that a piece does not touch is carried
   through that piece's `gives`; for registers the proof term is unchanged
   because the state after computes, but nothing says it once for a run.
5. Nothing in `lib/` uses the layer yet.

## C0 as a whole client (2026-12-17)

What C0 (`lib/c0`) proves of the code it emits for a statement, an if-else
and a while now holds of the generated model, with nothing assumed about
the straight-line half: `x86isa_c0`, over new rules in `x86isa_alu` and
`x86isa_mov`, new encoders in `x86isa_encode`, and a map from the
compilers' instruction type in `x86isa_native`. The two sample programs of
`c0_asm` are proved from entry to the value in RAX (`x86isa_c0_tests`). Of
the machine the proofs ask the two register laws; storage, processor
record and oracle are arbitrary.

- **The compilers' instruction type gets its meaning in one place.**
  `x86_native_item` takes an `Instruction` to this layer's item for it: the
  model's instruction, the bytes, what it needs so as not to fault, and the
  state after. The bytes are `canonical_bytes(i)` for every instruction, so
  what a compiler assembles does not change. `x86_native_covered` says
  which instructions have a rule: 13 of the 53 constructors (`MovRR`,
  `MovRI`, the nine register-register ALU instructions, `ImulRR`, `Cmov`).
  An instruction outside it has an item with the right bytes and no step
  theorem, so nothing is provable about running it. A block's coverage is
  `refl` for a given list and a short recursion for a compiler's output
  (`x86_c0_stmt_covered`).
- **One rule runs any covered block inside a `Prog`**
  (`x86_asm_runs_native`), and gives the state after as a function that
  computes for a given list and splits over `++`
  (`x86_native_block_after_append`). So a proof about what a compiler
  emits for a syntax tree is a recursion on the tree.
- **One rule for the eight ALU operations that write their result.** The
  executor's arm is the same term for all of them, so the rule keeps the
  operation a variable (`x86_exec_binop_rr64`); the word written is a
  `match` on the operation (`x86_binop64_word`). The flags stay the model's
  own term. C0 reads flags only after TEST and CMP, and those have their
  own facts: zero flag `a = b` and carry `a < b` unsigned after CMP
  (`x86_cmp64_zero`, `x86_cmp64_below`).
- **One fact shape for a register write** (`X86RegWrote`): the destination
  reads the new value and every other register reads what it did. C0's
  invariant crosses an instruction by that fact and a disjointness lemma
  C0 already has (`slot_ne_rax` and its siblings), which carry over
  because two registers have the same model number exactly when they are
  the same register (`x86_gpr_same`).
- **Nothing tracks flags.** The original statement proof carries which
  flags each prefix leaves defined (`compile_load_defines`,
  `compile_stmt_reads`, `block_reads_append_from_none`) so that the CMOV
  after a CMP is admitted. Here that bookkeeping has no counterpart: the
  CMOV's condition is a term in the oracle and the state, and the two CMP
  lemmas say what it is.

Sizes. The statement half is about 260 lines in `x86isa_c0`; the original
(`c0.hthr`: the relation, its write lemmas, the flag bookkeeping and
`compile_stmt_gprs_sound`) is about 520. The two are not the same work,
since the rules the new proof stands on are in the layer and shared.

Costs, one kernel worker: C0's proofs are 8 to 30 thousand kernel steps
each (the select, with its five-instruction block, the dearest). The
encoders are where the steps go: a 64-bit immediate read back from its
eight bytes is a `bv_decide` goal of about three million steps
(`x86_imm64_word`), and CMOV's decode splits the REX bits and the four
condition bits, 64 cases and 1.6 million steps. The map itself
(`x86_native_item`, a 13-arm `match` with a fallback) elaborates in about
200 thousand.

One proof did not go through as first written: that CMP's zero flag,
`a.sub(b).eq_bit(0)` in the model, is `a.eq_bit(b)`. `bv_decide` ran out
of kernel budget on it at 64 bits; it is proved from the ring lemmas
(`x86_sub_is_zero`).

Encodings confirmed with GNU `as` (`x86isa_tests`): `mov` between
registers with and without the REX extension bits, `mov r64, imm64`,
`imul`, and `cmove`, `cmovb`, `cmovne`.

Negative controls (scratch, ten of ten refused for the stated reason): a
CMOV with its operands the other way round, IMUL decoded with them
swapped, a 64-bit immediate read high byte first, CMP's carry clear for 1
against 2, condition 2 read off the zero flag, SUB said to add, an
instruction with no rule claimed covered, each arm of the sample branch
given the other arm's sum, and CMP's zero-flag lemma used where the carry
is asked for. The true counterparts of three of them check beside them.

Not in it:

1. The originals are still there. `c0_func`, `c0_ir`, `c0_call` and the
   K0.5 chain import `c0_asm` and are stated over the hand-written
   `Site::Runs`, and the restated theorems sit in `isa/x86_64/` because
   nothing under `lib/` can import the generated model yet
   (`isa/README.md`, "Why not under `lib/`"). Until that changes no
   hand-written semantics can be deleted.
2. `call` and `ret`, and with them `c0_call` and the stack layer's
   clients.
3. Forty of the compilers' 53 instruction constructors have no rule: the
   immediate forms of the ALU family, shifts, `lea`, the 32-bit and byte
   forms, `setcc`, `not`, `mul` and `div`, the extensions, `bswap`.
4. A frame rule (item 4 of the control-flow slice's list).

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
- 2026-12-17: The memory slice, taken next after the add slice (section above): `x86isa_mem` and `x86isa_mov`, the frame-slot encoders in `x86isa_encode` with their link to `StackStore`/`StackLoad` and the far forms in `x86isa_native`, and `X86Item`/`X86Straight` generalised so an instruction may need something of the state it runs in. Checked by `scripts/hol-import/run check x86` before the two-words-apart lemmas were added and file by file after (`x86isa_mem`, `x86isa_mov`, `x86isa_tests`); seven false claims refused (a load opcode as a store, a wrong base register, a store without its access check, a word read one byte off; overlapping slots, an offset of seven, a wrap at the top of the address space); the six slot encodings confirmed with GNU `as`.

    What it changed in the plan: "a store leaves code where it was" is a theorem of the generated model's permission rule and no longer a law a profile supplies, and the model has no canonical-address check, so that fact moves to the boundary (item 6). Open after it: the list at the end of the section; still nothing in `lib/` uses the layer and no `scripts/test` lane checks it.
- 2026-12-17: The control-flow slice (section above), after Minus chose the direction: build jumps and branches on the generated model and move C0's control flow over first; keep the compilers' `Instruction` and `Prog`/`Asm` syntax, give it the generated model's meaning, delete only the hand-written semantics. New: `x86isa_jump` and `x86isa_flow`, jump and branch encoders for both displacement widths and all sixteen conditions, TEST, and `x86isa_flow_tests` with a branch program and a loop. Checked file by file from source and by `scripts/hol-import/run check x86`; bytes confirmed with GNU `as`; six negative controls refused.

    What it changed in the plan: one run notion with whole-state predicates stands where the hand-written model has a register layer and a stack layer, and the defined-flags bookkeeping has no counterpart, because every run is for every oracle. Two elaboration warts met on the way, neither filed: a record update inside a λ (`λ b => (s with { rip = … })`) needs its type written, and `λ t => False` with no expected type is the Boolean. Open after it: the list at the end of the section, of which item 1 (the label assembler) is next.
- 2026-12-17: The label assembler is linked (`x86isa_asm`, item 1 of the control-flow slice's list): the compilers' `Prog` with its labels and `Instruction` blocks runs on the generated model through one rule an item, and the branch program of `x86isa_flow_tests` is proved again in that syntax (`pick_prog_runs`), its landings taken from `short_lands_forward`. One name clash to know: `A`, `B` and `E` are `ConditionCode` constructors, so a theorem that mentions a condition cannot use them for the storage types. Next for C0: rules for the rest of what `compile_stmt` emits (`mov r, r`, `mov r, imm64`, `sub`/`and`/`or`/`xor`, `imul`, `cmp` with `cmov`), then `compile_stmt` on the generated state, then `site_runs_c0_if_nz` and the loop restated over `X86Runs`. C0's modules downstream of `c0_asm` (`c0_func`, `c0_ir`, the K0.5 soundness chain) are stated over the hand-written `Site::Runs`, so the restated theorems sit beside the old ones until those move.
- 2026-12-17: C0's control flow is restated on the generated model (`x86isa_c0`): `x86_runs_c0_if_nz` and `x86_runs_c0_while_nz`, the theorems of `lib/c0/c0_asm.hthr` over `X86Runs` in place of `Site::Runs`, same emitted programs, same layout hypotheses. They are not yet a replacement for the originals, for two reasons. The straight-line half is a hypothesis (`X86C0Stmts`), to be discharged by rules for `mov`, `mov imm64`, `sub`/`and`/`or`/`xor`, `imul` and `cmp` with `cmov`. And they live in `isa/x86_64/`, beside the originals: `c0_func`, `c0_ir` and the K0.5 chain import `c0_asm` and are stated over `Site::Runs`, and nothing under `lib/` can import the generated model yet (see `isa/README.md`, "Why not under `lib/`"). A new rule the port needed: `x86_runs_given`, to use a state-independent fact known where a run starts (the test's answer) when building the run from there.
- 2026-12-17: C0 is the first whole client (section "C0 as a whole client"). The straight-line hypothesis of the previous entry is gone: `x86_c0_stmt_after` is `compile_stmt_gprs_sound` over the generated model, so C0's statement, if-else and while theorems and its return rule hold there given the two register laws, and both sample programs of `c0_asm` are proved from entry to RAX. What it took: rules for `mov r, r`, `mov r, imm64`, the eight writing ALU operations as one rule, `cmp`, `imul` and `cmov`; a map from the compilers' `Instruction` to model items (`x86_native_item`, 13 of 53 constructors covered) with one rule that runs a covered block inside a `Prog` (`x86_asm_runs_native`). Checked file by file from source and by `scripts/hol-import/run check x86` (16 files); nine encodings confirmed with GNU `as`; ten negative controls refused.

    What is between this and deleting hand-written semantics: the restated theorems cannot replace the originals while nothing under `lib/` can import the generated model, and C0's own clients (`c0_func`, `c0_ir`, `c0_call`, the K0.5 chain) are stated over `Site::Runs`. So the next decision is how the model gets onto the library path (search path, the library sweep, and the cost of importing it per file), not another instruction family. After that: `call`/`ret`, and the forty instruction constructors without a rule.

    The tier check met the memory rail on the way: `x86isa_asm` now imports most of the layer, and at the default eight kernel workers its check maps 8 GiB while holding 1.5 ([[kernel-workers-map-a-gib-each]]). `run check` passes `--kernel-workers 4` for the files under `isa/`.
