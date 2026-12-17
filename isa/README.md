# isa: what a compiler proof reads of the generated ISA models

Hand-written Heather theorems stated directly over the instruction-set
models generated from Sequent's HOL4 theories (`vendor/sequent-isa/`). The
generated text says what the processor does and is the only thing assumed;
everything here is proved from it, so nothing in this directory is trusted.
`issues/isa-model-platform-assumption.md` owns the direction: the compilers
are to be stated over the generated instruction type and step, and the
hand-written model in `lib/std/arch/x86_64/` deleted as its users move.

This is the first slice: one family (`add r64, r64` and `add r64, imm`,
with the encoder for all nine two-operand ALU instructions on registers)
taken from emitted bytes to a run of a block, to find what the layer has to
contain and what it costs.

## x86_64

| Module | What it gives a proof |
|---|---|
| `x86isa_step` | From "these bytes are executable and resident at RIP" to the executor. `X86CodeAt` is the residency fact; `x86_code_step` says a resident encoding that decodes to `i` whatever follows it makes `sq_step_with` equal `sq_execute_with` on `i`. `x86_code_split` and `x86_code_moved` carry residency along a block. |
| `x86isa_encode` | Encoders, each with its theorem against the generated decoder: `x86_encode_binop_rr64` and `x86_binop_rr64_decodes` (all nine operations, all 256 register pairs, any bytes behind), and `add r64, imm8` and `add r64, imm32` with the immediate a variable (`x86_add_ri8_decodes`, `x86_add_ri32_decodes`: the decoder hands on its sign extension). |
| `x86isa_regs` | `X86RegLaws`: read-after-write for the register store, the one thing a proof about register contents needs of a storage record. `x86_functional_reg_laws` has it for the model's functional store. |
| `x86isa_run` | `X86Item` and `X86Straight` (an instruction that neither faults nor writes memory, with its decode and step facts), and `x86_block_steps`: a straight block resident at RIP runs to its end. `x86_run_functional` says the generic run is the model's `sq_run`. |
| `x86isa_alu` | The 64-bit rule for ADD with the model's operand-size masks gone, for a register or an immediate as the second operand: `x86_add_rr64_step`, `x86_add_ri8_step`, `x86_add_ri32_step`, the state after as `x86_add64_after`, and what it leaves in the destination and in every other register. |
| `x86isa_native` | The bytes the compilers emit today (`canonical_bytes` of `lib/std/arch/x86_64`) are this layer's encoder's for the nine register-register ALU instructions (`x86_native_binop_bytes`), so the generated decoder reads them as that operation, and `x86_native_add_rr_step` runs the existing `AddRR` on the generated model. It uses the hand-written model's encoder and nothing else of it. |
| `x86isa_tests` | The encoder against bytes an assembler gives, and a client's two-instruction block down to the model's own `sq_run`. |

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
4. **An `X86Item` and its `X86Straight`**, if the instruction neither
   faults nor writes memory, so `x86_block_steps` takes it.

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
