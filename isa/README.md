# isa: what a compiler proof reads of the generated ISA models

Hand-written Heather theorems stated directly over the instruction-set
models generated from Sequent's HOL4 theories (`vendor/sequent-isa/`). The
generated text says what the processor does and is the only thing assumed;
everything here is proved from it, so nothing in this directory is trusted.
`issues/isa-model-platform-assumption.md` owns the direction: the compilers
are to be stated over the generated instruction type and step, and the
hand-written model in `lib/std/arch/x86_64/` deleted as its users move.

Three slices so far, each taken from emitted bytes to a run, to find what
the layer has to contain and what it costs: one arithmetic family
(`add r64, r64` and `add r64, imm`, with the encoder for all nine
two-operand ALU instructions on registers), memory (a word stored to and
loaded from a frame slot, `[rsp + disp]`), and control flow (jumps,
branches on a tested register, and runs between offsets of a program, with
a branch and a loop proved whole). The compilers' own syntax is read by
the layer: their instruction type through a map to the model's
instructions, their label assembler through one rule an item. The first
whole client is C0: what it proves of the code it emits for a statement,
an if-else and a while holds here of the generated model, beside the
originals until C0's own clients move.

## x86_64

| Module | What it gives a proof |
|---|---|
| `x86isa_step` | From "these bytes are executable and resident at RIP" to the executor. `X86CodeAt` is the residency fact; `x86_code_step` says a resident encoding that decodes to `i` whatever follows it makes `sq_step_with` equal `sq_execute_with` on `i`. `x86_code_split` and `x86_code_moved` carry residency along a block. |
| `x86isa_encode` | Encoders, each with its theorem against the generated decoder: `x86_encode_binop_rr64` and `x86_binop_rr64_decodes` (all nine operations, all 256 register pairs, any bytes behind), and `add r64, imm8` and `add r64, imm32` with the immediate a variable (`x86_add_ri8_decodes`, `x86_add_ri32_decodes`: the decoder hands on its sign extension). `mov [rsp + disp], r64` and `mov r64, [rsp + disp]` with a byte or a 32-bit displacement (`x86_store_rsp8_decodes`, `x86_load_rsp8_decodes`, `x86_store_rsp32_decodes`, `x86_load_rsp32_decodes`): a ModRM with a SIB byte and a displacement. `jmp` and `jcc` with an 8-bit or a 32-bit displacement, for all sixteen conditions (`x86_jmp8_decodes`, `x86_jmp32_decodes`, `x86_jcc8_decodes`, `x86_jcc32_decodes`). And three register forms: `mov r64, r64` and `mov r64, imm64` with the immediate a variable (`x86_mov_rr64_decodes`, `x86_mov_ri64_decodes`; `x86_le64` is a word as eight bytes), `imul r64, r64` (`x86_imul_rr64_decodes`) and `cmovcc r64, r64` for all sixteen conditions (`x86_cmov_rr64_decodes`). |
| `x86isa_regs` | `X86RegLaws`: read-after-write for the register store, the one thing a proof about register contents needs of a storage record. `x86_functional_reg_laws` has it for the model's functional store. `x86_mask64`: a 64-bit operand's size mask does nothing. `X86RegWrote(ops, d, v, s, t)`: `t` reads `v` in register `d` and what `s` reads in every other; each rule that writes one register states its effect as this one fact (`x86_reg_wrote`). |
| `x86isa_mem` | `X86MemLaws`: read-after-write for the byte store (`x86_functional_mem_laws` for the model's own). From those and the model's permission rule, with no assumption about where code and data lie: a store the model allows leaves code where it was (`x86_code_kept_by_write`: the rule makes "may be written" and "may be executed" exclude each other), what may be written may be read (`x86_writable_readable`), bytes written to distinct addresses read back, and a stored word reads back (`x86_word_at_written`). `x86_word_at_mem`: a read sees the memory and nothing else of the state. Two words whose addresses differ by eight or more either way round (`X86WordsApart`) share no byte, so a store to one leaves the other as it was (`x86_word_at_other`); `x86_slots_apart` moves that from two displacements to two slots of a frame. |
| `x86isa_run` | `X86Item` (an instruction, its bytes, what it needs of the state so as not to fault, and the state after) and `X86Straight` (its decode and step facts, and that code anywhere is still code after it), `X86BlockNeeds` (each instruction's need, of the state it runs in), and `x86_block_steps`: a straight block resident at RIP, in a state with what it needs, runs to its end. `x86_block_keeps_code` carries residency past the block. `x86_run_functional` says the generic run is the model's `sq_run`. |
| `x86isa_alu` | The 64-bit rule for ADD with the model's operand-size masks gone, for a register or an immediate as the second operand: `x86_add_rr64_step`, `x86_add_ri8_step`, `x86_add_ri32_step`, the state after as `x86_add64_after`, and what it leaves in the destination and in every other register. And TEST of two registers (`x86_test_rr64`): no register written, the zero flag saying whether `a & b` is zero (`x86_test_self_zero` for one register twice), and the auxiliary carry left to the oracle. One rule for the eight operations that write their result (`x86_exec_binop_rr64`: the word is `x86_binop64_word`, the flags stay the model's own term), CMP (`x86_exec_cmp_rr64`: no register written, zero flag `a = b` by `x86_cmp64_zero`, carry `a < b` unsigned by `x86_cmp64_below`), and the two-operand IMUL (`x86_exec_imul_rr64`: the low word of the product). `x86_binop64_wrote`, `x86_imul64_wrote` give what each leaves in the registers. |
| `x86isa_mov` | The 64-bit load and store: `x86_exec_load64` and `x86_exec_store64` ask only the model's access check on the eight bytes and give the state after (`x86_load64_after`, `x86_store64_after`); the frame-slot forms as block instructions (`x86_load_rsp8`, `x86_store_rsp8`, and `x86_load_rsp32`, `x86_store_rsp32`), whose `needs` is that check; and what a load leaves in the registers and a store in memory (`x86_store64_word`; `x86_store64_other` for a word that shares no byte with the one stored). Between registers: `mov r64, r64`, `mov r64, imm64` and `cmovcc r64, r64` (`x86_mov_rr64`, `x86_mov_ri64`, `x86_cmov_rr64`), all with the state after as `x86_mov64_after` and its registers by `x86_mov64_wrote`; a conditional move writes `x86_cmov64_word`, the source where the condition holds and the destination's own value where it does not. |
| `x86isa_jump` | Jumps and branches: the state after (`x86_jump_after`, `x86_branch_after`, and `x86_fall_after` for a branch not taken), one step at RIP (`x86_jump_step`, `x86_branch_step`), and a branch as a jump or a fall-through by its condition's value (`x86_branch_taken`, `x86_branch_not_taken`). `X86JumpForm` and `X86BranchForm` hold an encoding with its decode proof, so a rule covers the short and the near form at once (`x86_jmp8`, `x86_jmp32`, `x86_jcc8`, `x86_jcc32`). `x86_condition_e`, `x86_condition_ne`: those two conditions read the zero flag; `x86_condition_b` reads the carry. |
| `x86isa_flow` | Runs between offsets of a program. `X86Runs(ops, cpu, code, origin, from, to, pre, post)`: every state with `code` resident at `origin`, RIP at offset `from` and `pre` reaches, without a fault and for every oracle, a state with `code` still resident, RIP at `to` and `post`. Built from a straight block (`x86_runs_block`), a jump (`x86_runs_jump`), a branch with a run for each outcome (`x86_runs_branch`), two runs end to end (`x86_runs_trans`), and `x86_runs_weaken`, `x86_runs_given` (a fact that does not depend on the state, known where the run starts), `x86_runs_stay`, `x86_runs_never`. `X86Placed` says a piece's bytes are the program's at an offset, by `refl` for a given program. |
| `x86isa_asm` | The compilers' label assembler (`Prog`, `Asm`, `assemble` of `lib/std/arch/x86_64/x86_64_asm`) read by this layer. `x86_asm_placed`: the item under a label is a piece of the assembled code at the offset the layout says. The bytes of its four jump items are this layer's encoders' (`x86_short_jcc_bytes` and its siblings). `x86_short_lands`, `x86_near_lands`: what the layout check proves of a displacement (`ShortForward`, `JumpsBack`, ...) is the landing equation of `x86isa_flow`. And one rule an item: `x86_asm_runs_block`, `x86_asm_runs_jump_short`, `x86_asm_runs_jump_near`, `x86_asm_runs_branch_short`, `x86_asm_runs_branch_near`. `x86_asm_runs_native` is the block rule for a compiler's own `Block(instructions)`: it asks that every instruction is covered (`x86_native_all_covered`, `refl` for a given block) and gives the state `x86_native_block` leaves. |
| `x86isa_c0` | C0 (`lib/c0`) on the generated model. `X86C0Holds` is C0's two invariants read off the generated machine: each slot's register holds the slot's value, and the registers C0 never writes hold what they held. `x86_c0_stmt_after` is `compile_stmt_gprs_sound` for the model: the block `compile_stmt` emits takes the invariants at an environment to the invariants at `eval_stmt` of it. `x86_c0_stmt_runs`, `x86_c0_ret_runs`, `x86_runs_c0_if_nz` and `x86_runs_c0_while_nz` are `site_runs_c0_stmt`, `site_runs_c0_ret`, `site_runs_c0_if_nz` and `site_runs_c0_while_nz` restated over `X86Runs`, for the same emitted programs and with the same layout hypotheses. Of the machine they ask the two register laws. |
| `x86isa_native` | The compilers' instruction type read as the generated model's. `x86_native_item` maps an `Instruction` of `lib/std/arch/x86_64` to this layer's item for it, with the same bytes for every instruction (`x86_native_item_bytes`: `canonical_bytes`), and `x86_native_covered` says which instructions have a rule so far: `MovRR`, `MovRI`, the nine register-register ALU instructions, `ImulRR` and `Cmov`. A covered instruction's item is straight (`x86_native_item_straight`), so a list of them is a block (`x86_native_block`, with `x86_native_block_bytes`, `x86_native_block_straight`, `x86_native_block_needs`), and the state after two lists appended is the second's after the first's (`x86_native_block_after_append`). `x86_cc` is a `ConditionCode` as the model's four bits. Also the spill and reload of `x86_64_stack` (`StackStore`, `StackLoad` and the far forms: `x86_native_spill_bytes` and its siblings). It uses the hand-written model's instruction type and encoders and nothing else of it. |
| `x86isa_tests` | The encoders against bytes an assembler gives, a client's two-instruction block down to the model's own `sq_run`, a spill, an overwrite and a reload through a frame slot, asking only that the model lets the slot be written, and two registers exchanged through two slots. |
| `x86isa_flow_tests` | Two whole programs: `test; je; add; jmp; add` (`pick_runs`: one sum where a register is zero, another where it is not), and a counting loop with a backward `jne`, by induction on the turns left (`count_runs`). |
| `x86isa_c0_tests` | C0's two sample programs (`sample_branch_prog`, `sample_sum_prog` of `lib/c0/c0_asm`) from entry to the value in RAX: an if-else that picks one of two sums, and a loop that adds a slot once a count. The layout facts are the ones the originals use. |
| `x86isa_asm_tests` | The branch program again, written as a compiler writes it: a `Prog` of `TestRR`, `JccShort`, `AddRR` and `JmpShort` under labels. It assembles to the same thirteen bytes, and `pick_prog_runs` proves it with the item rules, landings from the layout check. |

Everything is stated for any storage record, processor record
(`SqX86Cpu`), flag oracle and machine state. No theorem fixes a memory
model, and none can use what one processor does where the vendors differ.

Names here start `x86_` or `X86`; `sq_` and `Sq` are the generated model's.

## Checking

```bash
scripts/hol-import/run check
```

checks the generated modules, the equations derived from them
(`vendor/sequent-isa/*_exec.hthr`) and every module here. No `scripts/test`
lane reaches this directory.

One file alone:

```bash
heather check -L lib -L scripts/hol-import/heather -L vendor/sequent-isa -L isa/x86_64 isa/x86_64/x86isa_alu.hthr
```

Each file that imports the model elaborates it again, which is most of a
check's time; the theorems themselves are milliseconds to a few hundred.

## Adding an instruction form

1. **Encoder and decode theorem** (`x86isa_encode`). Write the bytes with
   the ModRM and REX register bits as the register number's bits
   (`r.bit_at(k)`). The decoder slices fields structurally, so the fields
   may stay Boolean variables under `refl`; it compares whole prefix bytes,
   so the REX bits are split by cases first. Immediates and the bytes
   behind stay variables; what the decoder makes of an immediate
   (`sq_imm_value` of a little-endian word) is a `bv_decide` goal. State a
   multi-byte immediate as the decoder spells it, `take(k)` of the stream,
   and rewrite the list afterwards (`x86_le32_taken`): `take(0)` of an
   unknown list is `Nil` by a lemma, not by computation, and the kernel
   otherwise normalizes the word bit by bit.
2. **The executor's equation** is already there: `x86isa_exec` has one
   theorem per instruction constructor, generated beside the model.
3. **The rule** (`x86isa_alu` is the pattern). The model computes every
   operand size on 64-bit words under `sq_size_mask(sz)`; state the rule at
   one size with the masks resolved, and give the state after a name.
4. **An `X86Item` and its `X86Straight`**, so `x86_block_steps` takes it.
   `needs` is the model's own Boolean check where the instruction can fault
   (`sq_access_ok` on a slot) and `True` otherwise. `keeps_code` is the
   identity for an instruction that leaves memory alone, and
   `x86_code_kept_by_word` for a store.
5. **What it leaves in the registers**, as one `X86RegWrote` fact where it
   writes one register (`x86_mov64_wrote`), so that a client's invariant
   moves across it without unfolding the state.
6. **An arm in `x86_native_item` and `x86_native_covered`**
   (`x86isa_native`) if the compilers emit the form, with the lemma that
   their encoder's bytes are this layer's. From then on a `Block` holding
   the instruction runs by `x86_asm_runs_native`.

A memory operand adds one step to the rule: the executor's arm is an `if`
on the access check, so name the arm as a function of the check's answer
(`x86_mov_load_if`) and rewrite the answer to `True` with the hypothesis;
`x86_base_address` removes the zero the model adds for an absent index.
State a rule's address the way the block will have it
(`sq_read_reg(ops, s, base).add(off)`), not as `sq_address_of`.

A fact about two addresses goes through their difference. `ring` proves
the identity that moves an offset as an address moves
(`x86_off_next`), and `bv_decide` is asked about one word and constants
(`x86_off8_3`). Asked about both addresses at once it takes minutes a
fact, and it does not finish the identity at all.

## Proving a program with control flow

State each piece as a run between two offsets and compose (`x86isa_flow`;
`pick_runs` in `x86isa_flow_tests` is the pattern).

- `pre` and `post` are predicates on the whole machine state. A fact that
  has to survive a piece is carried through that piece's `gives`; for a
  register an instruction does not write it is the same proof term, since
  the state after computes.
- A branch takes a run for each outcome, and each starts knowing the
  condition's value. Put what the flags mean in the predicate before the
  branch (`s.flags.zf = b.eq_bit(0)` after a TEST), so that the outcome
  turns into a fact about the program's own values.
- Where a jump lands is an equation between offsets,
  `ofNat(from + len) + disp = ofNat(to)`, by `refl` for a given program.
- A loop has no rule. Prove the run from the loop's head by induction on
  whatever counts the turns; the backward branch's taken run is the
  induction hypothesis, and the outcome a turn rules out is
  `x86_runs_never` (`count_runs`).
- For a program written as a `Prog`, use the item rules of `x86isa_asm`
  in place of `x86_runs_block`, `x86_runs_jump` and `x86_runs_branch`:
  each finds its piece by `asm_back(p, k) = At(before, name, item)` (`refl`
  for a given program) and takes its landing from the layout check
  (`short_lands_forward(..., refl)`). A theorem that names a condition
  code cannot call its storage types `A`, `B` or `E`: those are
  conditions (`pick_prog_runs`).
- A compiler's `Block(instructions)` runs by `x86_asm_runs_native`: the
  state after is `x86_block_after` of `x86_native_block(ops,
  instructions)`, which computes for a given list, and for two lists
  appended splits by `x86_native_block_after_append`. A proof about what
  a compiler emits for a syntax tree is then a recursion on the tree
  (`x86_c0_stmt_after`).
- No flag is tracked as defined or undefined. Every run is for every
  oracle, so a proof cannot use a flag the instruction before left
  undefined: nothing says what it is.

## Why not under `lib/`

Two things have to change first. The generated models are not on the
library search path, and every module under `lib/` is checked by the
library sweep. And a module that imports the model costs its whole
elaboration again, cache or no cache
(`issues/import-over-warm-declaration-store-elaborates-slowly.md`), which
the suites would pay per file.

## Licence

These files are Heather's own, under Heather's licence. They import the
generated models, which are BSD 3-Clause (`vendor/sequent-isa/LICENSE`),
and restate none of their text.
