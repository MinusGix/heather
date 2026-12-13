---
title: Prove one Execute rule against the generated x86-64 step: ADD r64, r64
status: open
labels: [native,x86,semantics]
area: heather-in-heather
milestone: [hih-program-logic]
created: 2026-12-11
updated: 2026-12-13
---

[[isa-model-platform-assumption]] item 3 and [[hol-generated-isa-models]]
item 4 both say Heather's own x86-64 rules should become lemmas about the
generated model. This issue is the first one: `ADD r64, r64`, chosen because
nothing about it is undefined, so everything hard that shows up is about the
two models' shapes and not about the instruction.

## The two sides

Heather (`lib/std/arch/x86_64/x86_64.hthr`):

- `MachineState<M> { gprs, flags, rip, memory: M }`; `Flags` are six
  booleans and a `DefinedFlags` mask.
- `Execute(decoded, before, outcome)` holds when the instruction reads only
  defined flags and `outcome` is a fault or `execute_normal(decoded, before)`
  with its undefined flags filled by any values.
- `AddRR(destination, source)` runs `execute_add`: write the sum, set all six
  flags, all defined.

Generated (`vendor/sequent-isa/x86isa.hthr`):

- `SqX86Machine<A, B, C, D>` over a storage record `SqX86Storage`; it also
  has the vector registers, MXCSR, the direction flag and the FS and GS
  bases, which Heather's state lacks.
- `sq_step_with(ops, cpu, u, s) → SqX86Result<…>`: fetch up to fifteen
  bytes at `rip`, `sq_decode`, execute. A function, made total by two
  parameters: `u: SqEflags` supplies every flag an instruction leaves
  undefined, `cpu: SqX86Cpu` every vendor-specific result.

## The statement

A relation `Agree(h, s)`: the general registers and `rip` are equal, memory
agrees through the storage record, and each of the six flags agrees *where
Heather's mask says it is defined*. Then, for the bytes Heather's encoder
emits for `AddRR(d, r)`:

```
theorem add_rr_simulated(…, agree: Agree(before, s), fetched: <the bytes are at before.rip>):
    (cpu: SqX86Cpu) → (u: SqEflags) →
    Exists(λ after => Exists(λ next =>
        Execute(decoded(AddRR(d, r)), before, Returned(after))
        ∧ sq_step_with(ops, cpu, u, s) = SqNext(next)
        ∧ Agree(after, next)))
```

The direction matters. Compiler theorems quantify over everything `Execute`
allows, so they transfer to the generated model when every generated step
(for every `u` and `cpu`) is one `Execute` allows. That is the direction
above, and it is the one that moves trust. The converse (everything
`Execute` allows is reached by some `u`) says Heather's relation is not
looser than it need be; it is worth having and nothing rests on it. The
wording in the two parent issues ("a step the generated model allows") is
the converse and should be read as this.

The hypothesis that the instruction reads only defined flags stays on
Heather's side: where a flag is undefined the two states may differ in it,
the generated step would read the generated state's value, and Heather's
relation has no step at all. The simulation is of programs that do not get
stuck, which is what the compiler proves of its output.

## What it will show

- **Decode.** `sq_decode` on `REX.W 01 /r` and `REX.W 03 /r` followed by
  arbitrary bytes gives the generated `ADD` with length 3, for all 256
  register pairs. Whether the kernel can run the generated decoder on a
  list with an abstract tail, or needs a lemma per prefix shape, decides the
  form of every later decode lemma.
- **Storage.** An instance of `SqX86Storage` from Heather's memory
  interface, and `sq_fetchable` against Heather's fetch
  (`x86_64_fetch.hthr`).
- **State.** `Agree` has to say what happens to the parts Heather lacks:
  unchanged by this instruction, unconstrained in general.
- **Flags.** `add_flags` against the generated flag computation: six
  bit-vector identities, `bv_decide` material.
- **Cost.** Ten whole-case theorems through Sequent's own harness ran the
  kernel out of fuel (`docs/surveys/sequent-hol-isa-survey.md` §10.3). This
  measures one instruction proved the intended way.

## Then

- A shift by an immediate greater than one: the first instruction where `u`
  matters, proving that Heather's mask clears exactly the flags the
  generated step takes from `u`. Any flag the generated model defines and
  Heather's mask clears is a candidate for [[x86-flags-vendor-defined]]; any
  the other way round is a bug in one of them.
- A faulting instruction (`IDIV`): `SqFault` against Heather's `Exception`.
- A memory operand.

After those four the per-instruction lemma has a fixed shape and the rest of
the table is volume, which is where the step-lemma layer of
[[isa-model-platform-assumption]] item 4 starts.

## Done when

`add_rr_simulated` is proved in the library with the kernel cost of the
proof recorded here, and the shape of `Agree` is settled with
[[x86-64-machine-model]].

## Log

- 2026-12-11: Proved, for every register-register form Heather encodes and not just ADD: `rr_simulated` in `scripts/hol-import/heather/x86_sim_rr.hthr` covers ADD, SUB, AND, OR, XOR, CMP, TEST and MOV, both directions where `RrOpcode` has both, at all 256 register pairs, for every `cpu` and `u`. `add_rr_simulated` is its `AddRmReg` instance. The modules sit beside `replay_harness.hthr`, not in `lib/`, because nothing in `lib/` imports the generated models; `run check x86` checks them. Moving them into the library is open, and so is settling `Agree` with [[x86-64-machine-model]].

  What the issue asked to find out:
  - **Decode.** The kernel runs `sq_decode` by `refl` on three concrete bytes followed by an abstract tail, so no lemma per prefix shape is needed. A `match` over both registers costs 2.2M steps per form, about 1 s alone and 1.5–3.5 s under 8 workers. The 12 forms are the bulk of the module's roughly 6 s wall time. The opcode is checked against Heather's own `DecodedAt`, which cross-checks the two decoders.
  - **Storage.** The proof is generic in `SqX86Storage`. It needs only `SqRegisterLaws` (a read after a write, same register and different register), proved for `sq_functional_storage`. Memory agrees only on the bytes Heather can read (`sq_code_agrees`). The fetch is `sq_fetch_prefix`: whatever Heather's `ReadableBytes` allows, the generated fetch reads as a prefix, for any byte list.
  - **State.** `SqAgree` covers the general registers through `Gpr::sq`, rip, `FlagsMatch` (`Flags::fill` with the generated flags equals them: equal where Heather's mask defines a flag, free elsewhere), and the code bytes. What Heather's state lacks is unconstrained. `sq_of_heather` builds an agreeing generated state from any Heather state (`sq_of_heather_agrees`), so the hypothesis is satisfiable. `rr_step_functional` states the result on `sq_step_` itself.
  - **Flags.** `bv_decide` proved none of the six. ZF hit the memory limit at 8 GiB, and the others stopped at "a term it cannot read" (the `carry_majority` match). The hand proofs in `x86_sim_flags.hthr` go through the ripple instead: `ripple_into` is the carry into a column, and both the XOR of the sum's bits and the low nibble's carry equal it. Each identity costs under 60 ms. CF for ADD had to work around omega at the 2^64 modulus ([[omega-mod-by-two-pow-64]]).
  - **Cost.** Apart from decode, everything is small: each item is under 50 ms, and the whole ALU family's value, flag and execute agreement takes about 150 ms.

  The proofs are shaped for reuse. `sq_step_decoded` composes a generated step for any instruction of at most 15 bytes from a fetch and a decode equation. `register_step_simulated` covers any instruction that writes at most one register and sets the flags, given the value and `FlagsMatch` facts. That is the step-lemma layer of [[isa-model-platform-assumption]] item 4 for register effects: immediates, shifts, SETcc and CMOV need only their decode and value lemmas. The undefined-flag direction is the one this issue fixes: `after` takes its undefined flags from the generated step, so every generated step is one `Execute` allows.
- 2026-12-13: The endpoint is stated and proved (`scripts/hol-import/heather/x86_sim_runs.hthr`, checked by `run check x86`). `machine_runs_simulated` says that every `MachineRuns` of `n` steps from `first` to `last` is a run of the generated model (`sq_run`, `n` calls of `sq_step_with`). The run starts from any generated state that agrees with `first`, uses any oracle for the undefined flags, and ends in a state that agrees with `last`. `machine_steps_simulated` is the same statement for `MachineSteps`. Both hold given `FormSimulated` for every step form except SYSCALL, which the Linux model handles. `machine_simulated_of_forms` reduces the whole machine to that per-form obligation through `machine_step_form`.

  Agreement (`SqAgree`) ignores undefined flags (`SqAgree::respects`, via `step_respects_defined`), so a form's proof may build its own Heather step (`step_matched_of_own`).

  Two findings changed the agreement:

  - Heather reads memory through two independent views, the fetch view (`FetchAccess`) and the data view (`ByteReadAccess`). The generated model has a single memory. `SqAgree` therefore now carries `reads: sq_data_agrees`, and building a generated state from a Heather one (`sq_of_heather_agrees`) needs `ViewsCoherent`: where both views read a byte, they read the same one.
  - The generated permissions enforce W^X: SqExecute is read and execute but not write, and SqWrite is read and write but not execute. So `sq_perm_of` marks bytes Heather can execute as non-writable, and Heather's stores will need `ByteWrites.writable` to exclude code.
- 2026-12-13: The decode census is proved (`scripts/hol-import/heather/x86_sim_decode.hthr`, checked by `run check x86`). `StepForm::sq` is the table of what the generated decoder reads each step form as. `StepForm::sq_decodes` proves that reading for every form the table covers, at every register, every immediate or displacement, and whatever bytes follow: `sq_decode(step_form_bytes(form) ++ tail) = SqDecodedC(entry, len)`. `StepForm::simulated_of_execute` composes this with `sq_step_decoded` and a fifteen-byte bound (`StepForm::fits`). A form's `FormSimulated` is then only a statement about `sq_execute_with` on its table entry (`ExecuteMatched`). What remains of the endpoint is effects and values, one family at a time.

  Findings:
  - **Agreement.** Every form the generated model decodes, it decodes as the instruction Heather executes. Before the proofs, an evaluated census over 73 representative forms showed this, and the table is that census made total. Heather's AH–BH byte registers (`R32LowPair` with codes 4–7 and no REX) are the generated `SqRmHigh`.
  - **What the table leaves out (`None`).** SYSCALL: the generated decoder rejects it, which is expected, since the Linux model owns it. Also stores whose base is RSP, RBP, R12 or R13. Those are exactly the bases `store_base_plain` (and so `MemoryStore::encodable`) excludes: their ModRM r/m means a SIB or a displacement to every decoder. Loads take every base, through the SIB and zero-disp8 spellings `byte_load_bytes` writes.
  - **Cost technique.**
    - A register's three low bits never steer the generated decoder once its REX bits are concrete. So the decode lemmas are stated over Bool register bits and only the REX bits are enumerated (`RrShape`, `LoadShape`, `lea_bits`, …). `Gpr::sq_of_bits` carries them back to `Gpr`. The flat product over `Gpr` pairs would be 256 cases per form, or about 16k for LEA; over bits it is 4, or 512.
    - SIB base and index bits are compared by the decoder (101, 100), so those are enumerated.
    - An abstract 4- or 8-byte immediate runs the kernel out of fuel when stated tail-free, because `take(k, imm ++ tail)` is stuck on the tail until `take` is unfolded under a match. Each lemma therefore states the immediate as the decoder reads it, `take(4, imm ++ tail)`. `sq_imm32_take` and its siblings, proved by `match tail { _ => refl }`, then drop the tail.
    - Keeping the tail also matters for speed: a 512-case LEA lemma stated without it ran past ten minutes, and with it takes about 5 s.
    - The memory-operand lemmas are the heavy items, with `byte_read_bits` the largest. The heaviest sit in separate declarations so the gate checks them side by side.
  - A `rewrite` by `sym(Gpr::sq_of_bits(r))` only finds `r.sq()` once the goal shows it, not under a folded `form.sq()`. Each form family therefore has a leaf theorem with its right-hand side written out, and the aggregates only dispatch to them.
- 2026-12-13: The decode census now follows the generated decoder's own structure instead of running it end to end per enumerated case. Each opcode is proved once against any ModRM operand that follows it, with the tail abstract (`ModrmOp::rex_rest`, `ModrmOp::plain_rest`, `lea_opcode`). Each address shape is proved once for what `sq_decode_modrm` reads from it, with only the base and index enumerated (`MemAddress::modrm_reads`). Each memory form then rewrites with one lemma from each half. On an uncached gate run, the module's cost fell from 287 s to 52 s of item time, almost all of it kernel. `byte_read_bits` went from 58 s to tens of milliseconds. The address lemmas cost about 2.5 s per SIB shape.
  - Because a continuation is proved by `refl` against the generated code, a regenerated decoder that changes an arm fails there, at its lemma.
  - Writing the continuations is cheaper than it looks. A continuation need only be definitionally equal to the generated arm, not a copy of it, so `modrm_then` is one small function for every arm that reads through `sq_modrm_imm`.
  - What is left is register forms at 4–5 s each (`shift32`, `imul32_ri`, `RrShape`, the 256-pair `alu32_rex_mov`), which the same split over a register-direct ModRM would shrink.
- 2026-12-13: The immediate values are proved (`x86_sim_decode.hthr`, the section after the `*_take` lemmas). Each spelling the census uses equals the spelling Heather's semantics use:
  - `sq_imm8 = sign_extend(56)`, `sq_imm32 = sign_extend(32)`, `sq_imm64 = id`, `sq_count8 = id`;
  - the disp8 `sresize(64) = sign_extend(56)`;
  - `sq_disp32`, `sq_rel32` and `sq_rel_disp32` all equal `sign_extend(32)`.

  They also state what the generated execution's size mask (`imm.band(sq_size_mask(sz))`) leaves at 8, 32 and 64 bits. At 32 bits that is `v.sign_extend(24).zero_extend(32)` for imm8 and `v.zero_extend(32)` for imm32. Each proof is a `refl` restatement into words `bv_decide` reads, then `bv_decide`. The whole set costs about 2.5 s, most of it `sq_imm64_value` (1.2 s) and `sq_imm32_value` (0.6 s). The bridge is needed because `bv_decide` reads neither `widen_bits`/`sresize` nor a byte list folded by recursion ([[bv-decide-widen-bits]]).

  The 32-bit displacements and branch offsets turned out to be the 32-bit immediate under other names (`rel32_bytes` and `imm32_list` are the same list by `refl`). So a per-family effect proof needs one `rewrite` for its immediate, not a value lemma of its own.
- 2026-12-13: The register-immediate effects are proved (`scripts/hol-import/heather/x86_sim_effects.hthr`, checked by `run check x86`). `FormSimulated` now holds for every register-immediate ALU form:
  - ADD, AND, OR, XOR and CMP with 8- and 32-bit immediates, and TEST with a 32-bit immediate, at 64 bits;
  - `Alu32RI8`, `Alu32RI32` and `Test32RI` at 32 bits;
  - MOV r64, imm64, and MOV r32, imm32 with and without REX.

  The register-register family (`RrAlu`, `MovRR`) is carried to the endpoint as well. The whole module costs well under a second of item time; most items take tens of milliseconds.

  How it is built:
  - **One bridge for every ordinary register instruction.** `ordinary_register_simulated` takes a form's `RegisterMatched` parts at each agreeing state: Heather's effect, the generated execution, the value equation and `FlagsMatch`. It rebuilds Heather's step from the fetched bytes (`canonical_encoding_decodes`) and moves the agreement onto whichever step Heather took (`step_respects_defined`), so no form proof inspects Heather's step.
  - **The 64-bit immediate forms reuse the register-register proofs.** They are `RrAlu`'s operations with the masked immediate as the right operand. Their value and flag proofs are `RrAlu::sq_value`/`sq_flags` unchanged, plus one masked-immediate lemma each.
  - **At 32 bits the generated model computes on zero-extended operands and masks the result.** Each generated value is therefore the 32-bit operation zero-extended. The library's zero-extension lemmas (`add_zero_extend_mask`, `unsigned_lt_zero_extend`, `eq_bit_zero_extend`, …) prove this in milliseconds. `bv_decide` proves the same masked add or sub too, but its certificate costs 6 to 11 s of kernel time each. The 32-bit flags then follow from width-32 copies of the ripple, parity and overflow lemmas (`sq_flag_*32` in `x86_sim_flags.hthr`).

  What remains for the register forms: shifts and rotates (`ShiftOne`, `ShiftImm`, `Shift32`, `RorRI32`), SETcc, CMOV, NOT/NEG, the 32-bit register-register ALU (`Alu32Rex`, `Alu32Low`, which `Alu32` should cover directly), extensions, LEA, IMUL/MUL/DIV and bit counts. Loads, stores, the stack and control flow need more than this bridge, since they touch memory or RIP.
- 2026-12-13: The 32-bit register-register ALU forms are proved: `Alu32Rex` and `Alu32Low` for every `Op32`, and `MovSelf32`. They reuse `Alu32` with the source's low half as the right operand. The 32-bit matched lemma is now one core (`alu32_matched`) that takes the generated right operand and its equation. The immediate and register forms differ only in that operand: the masked immediate, or the masked register read (`sq_read32`). MOV of either form, and `MovSelf32`, go through `mov32_rr_simulated`: the generated write masks the masked read again. Every item costs under 20 ms.
- 2026-12-13: SETcc, CMOV, NOT and NEG are proved: `SetBelow`, `SetLess` and `SetEqual` at every low-byte register, `Cmov` at every condition and register pair, `Not64`, and `Unary32` (`Not32`, `Neg32`). The bridge now reads two facts off Heather's own step instead of taking them per form: the instruction did not fault (`ordinary_step_safe`) and the flags it reads were defined (`ordinary_step_execute`). It hands the second to the form's `RegisterMatched` proof. That is what a condition needs.
  - **Conditions.** `sq_condition_holds` proves `sq_condition(cc.sq(), s.flags) = condition_holds(cc, h.flags)` for all sixteen codes, given `FlagsMatch` and `cc_reads(cc, h.flags.defined)`. It uses one field lemma per flag (`FlagsMatch::cf`, …): a defined flag in Heather is the generated one. Since the reads come from Heather's step, CMOV and SETcc need no hypothesis on the state.
  - **SETcc.** The generated model merges `if cond {1} else {0}` into the low byte with a mask; Heather concatenates `condition_byte` above the old upper bytes. They agree per Boolean (`sq_set_low_byte`). `bv_decide` proves each case, but only from a literal-spelled statement (`sq_set_low_set`/`sq_set_low_clear`): inside a `match` arm the literal has reduced to `BitVec((True, trivial))`, which it cannot read (the same gap as [[bv-decide-widen-bits]]).
  - **CMOV.** The generated model always writes the destination: the source if the condition holds, else its own value. That is `cmov_value`, by cases (`sq_pick_cmov`).
  - **NEG32.** It is `Alu32`'s SUB with a zero left operand and carry `False`, so its value and flags are `A32Sub.sq_result`/`sq_flags_raw` unchanged.

  The three `bv_decide` byte lemmas (SETcc's two cases, NOT32's write) cost 0.2 to 0.4 s each. Every form theorem costs about 10 ms. What remains for the register forms: shifts and rotates (`ShiftOne`, `ShiftImm`, `Shift32`, `RorRI32`), extensions, LEA, IMUL/MUL/DIV and bit counts. DIV's fault case is now the bridge's, since a faulting step is not a `Returned` one.
- 2026-12-13: The shifts and rotates are proved: `ShiftOne`, `ShiftImm` and `ShiftCl` for SHL, SHR and SAR at 64 bits, `Shift32` for ROL, SHL, SHR and SAR at 32 bits by an immediate, one or CL, and `RorRI32`.
  - **Counts.** The generated result is restated with its count as a number: `sq_shift_at`, `sq_rol32_at` and `sq_ror32_at`, each equal to `sq_shift_result`/`sq_rotate_result` by `refl`. The masked count byte is then rewritten to Heather's count (`shift_count`, `cl_count`, `Count32::of`, `ror32_count`) through `toNat_band_low_mask`, and for CL through `toNat_zero_extend`. Below a count's bound, casing on it reduces the generated flags: kept at zero, set otherwise.
  - **The 64-bit carry.** The generated CF is one bit of the operand (`a.bit_at(c - 1)`, or `a.bit_at(64 - c)` for SHL); Heather's is the carry of the last one-bit step. They meet through new width-generic lemmas in `x86_sim_flags.hthr`: `bit_at` through `snoc` and `init`, then through `shift_right`, `arithmetic_shift_right` and `shift_left` by any count (`bit_at_shift_*`). The library had none of these.
  - **The 32-bit values.** Each is proved by induction on the count from a one-bit step: `bv_decide` for SHL and SHR, `refl` for SAR, whose `arithmetic_shift_right` `bv_decide` does not read. A rotate is the shift pair (`rotl`/`rotr` unfold to it), so ROL and ROR follow from SHL and SHR.
  - **Undefined flags.** `ShiftCl` and `Shift32` leave all six flags undefined, so `FlagsMatch(undefined_flags(), _)` holds by `refl`.

  Only `ShiftOp::by_succ`/`by_zero` needed care: `op.apply(op.by(x, j))` is `op.by(x, j + 1)` only after casing on `op`, not by conversion. The one-bit `bv_decide` steps cost 0.1 to 0.2 s each and the rest milliseconds. What remains for the register forms: extensions, LEA, IMUL/MUL/DIV and bit counts.
- 2026-12-13: The extensions and LEA are proved: `ExtendRex` (MOVZX and MOVSX of a byte or word, at 32 or 64 bits), `ExtendLow` (the same with no REX, AH to BH included), `Movsxd`, and `Lea` at every address shape.
  - **Extensions.** All three reach the generated MOVX, so one core covers them (`movx_simulated`). It takes Heather's source value, the fact that the generated read of the operand is that source masked to its width, and a value lemma. The eight kind and width values are `bv_decide` lemmas spelled with literal masks and `truncate`; the generated `sq_sign_extend` at 8, 16 and 32 bits is the truncation sign-extended by conversion. A legacy high byte is the register shifted right by 8 and masked (`sq_high_byte`), so `ExtendLow` cases on its source only to say which read it is.
  - **LEA.** The generated address is base, plus the index shifted by the scale, plus the displacement, with zero where an operand is absent. `sq_lea_index` matches it to Heather's `lea_index` (RSP is no index in both), and `sq_lea_address` covers the five address shapes with `add_zero` and the displacement lemmas from the census.

  The extension value lemmas cost 0.1 to 0.3 s each; every form theorem costs under 20 ms. What remains for the register forms: IMUL/MUL/DIV and bit counts.
- 2026-12-13: IMUL, MUL, DIV and the bit counts are proved: `ImulRR`, `Imul32RI` at both operand shapes, `MulR` and `DivR` at every source, and `BitCount` (TZCNT, LZCNT, POPCNT) at every register pair. Their flags are undefined in Heather, so any generated flags match.
  - **A general bridge.** MUL and DIV write two registers, which `RegisterMatched` cannot say. `ordinary_effect_simulated` now takes `EffectMatched`: Heather's register file and the generated one after the step, agreeing register by register (`sq_regs_written2` builds that for two writes). It also hands the form both facts read off Heather's step, reads-defined and did-not-fault. `ordinary_register_simulated` is now its corollary, and every earlier form goes through unchanged.
  - **DIV's fault.** Heather's step did not fault, so `div_faults` is false and RDX is below the divisor. Then the divisor is not zero and the dividend is below the divisor times 2^64, so the generated divide neither faults nor overflows. Its `div`/`mod` are `ldiv`'s quotient and remainder (`sq_div_fits`).
  - **MUL.** The generated product of the zero-extended operands fits 128 bits, so it is the number's `ofNat`. Its low half is the 64-bit product (`resize_mul`), and its high half is `mul_high` by `toNat` (`sq_mul_high`). `bv_decide` cannot help: it does not read `widen_bits`, and it runs out of its conversion budget on the 128-bit shift alone.
  - **The bit counts.** The generated recursions read a word's bits from the top down (the trailing zeros by shifting right), while the library peels bit zero off a shrinking word. Both are restated as counts over a bit function (`bits_ones`, `bits_low_zeros`, `bits_high_zeros`, `bits_length`): the generated ones by their own recursion, the library's by peeling bit zero off the function.
  - **`Imul32RI`.** The low half of the 64-bit product of two zero-extended 32-bit words is their 32-bit product (`sq_imul32_low`, through `resize_mul`).

  The values are in the new `x86_sim_arith.hthr`, all by `toNat`/`resize` or induction; nothing there costs more than 75 ms. The form theorems cost under 35 ms each. Earlier entries listed IMUL/MUL/DIV and the bit counts as the last register forms; checking the census against the effects module shows five more: NOP and ENDBR64 (no write), BSWAP32, and the 8-bit compare/test forms `TestRI8`, `Byte8RR` and `CmpR8I`, whose flags need 8-bit copies of the flag lemmas. Loads, stores, the stack and control flow remain beyond the register bridge.
- 2026-12-13: The register forms are finished. `ordinary_simulated` proves `FormSimulated` for `FormEmitted(EmitOrdinary(instruction))` at every `Instruction`, by cases over all 50 constructors, so the coverage is now checked by the kernel. The five forms the last entry found are the new ones:
  - **8-bit CMP and TEST** (`TestRI8`, `CmpR8I`, `Byte8RR`). These are width-8 copies of the 32-bit flag lemmas (`sq_flag_*8`, `sq_masked_*8` in `x86_sim_flags.hthr`), and `Byte8Op::sq_flags` collects them.
    - The generated byte read is Heather's byte zero-extended, AH to BH included (`Reg32::sq_reads_byte`).
    - One core per generated shape, immediate or two operands (`byte8_imm_matched`, `byte8_rr_matched`), rewrites the reads, then the mask, then `sq_writes_result` (false for CMP and TEST) into the flags-only continuation (`sq_byte8_after`).
  - **NOP and ENDBR64** are the generated `SqNop`, which moves RIP only.
  - **BSWAP32** is the generated four-byte swap, merged at 32 bits. It is proved by `bv_decide` once both sides are spelled in words it reads (`sq_bswap32_spelled`, about 0.7 s). `bv_decide` cannot read a `BitVec::zero(n := 8)` that has reduced to its tuple, so the zero tail is spelled as one `(0: BitVec(32))`.

  Everything else costs milliseconds. What remains of the endpoint's obligation is everything outside `EmitOrdinary`: the loads and `LeaRip`, the short and near control transfers, the memory forms, stores, the stack and SYSCALL. Those touch memory or RIP, so they need more than the register bridge.
- 2026-12-13: The forms that read memory are proved, in the new `x86_sim_loads.hthr`: the byte, word and doubleword loads at a register, the indexed word and byte loads, `LeaRip`, and the three `EmitMemory` forms (MOVZX and MOVSX r32 of a memory byte, and CMP of one with a low byte register or an immediate). `emitted_simulated` now covers every `FormEmitted` form, taking the short and near control transfers as hypotheses.
  - **One bridge.** `load_simulated` is `ordinary_effect_simulated`'s counterpart outside `EmitOrdinary`. The step Heather took is the fetched form's (`emitted_step_executes`, which `ordinary_step_execute` now specializes), so its `EmittedExecutes` witness fixes the bytes and the state after. The form then gives `LoadMatched`: at most one register write, flags matching, and the generated step to the corresponding state.
  - **Bytes.** Heather reads byte `k` at `next_rip(a, k)`. The generated `sq_load` checks each byte's permission and reads it at `a + 1 + ... + 1`. `next_rip_chain` equates the two addresses. From there, `sq_load_of` shows by induction on the bytes that every byte Heather reads is the generated one and readable there, which is the agreement's `reads` field byte by byte.
  - **Words.** `read_word` and `read_dword` had only the forward lemma. `sq_word_read` and `sq_dword_read` invert them, giving each byte present and the value built from those bytes.
  - **Values.** `sq_le_word` of the bytes is restated with `zero_extend` in place of `widen_bits` (`sq_le_word_zext`, by induction). The little-endian value against `immediate_from_bytes`/`imm32_from_bytes` is then `bv_decide` on the spelled-out terms.
  - **Addresses.** A register base needs `add_zero` twice. The indexed and `EmitMemory` addresses reuse `sq_lea_address`, through `sq_address_offset` once the LEA shape is cased.
  - **Canonical addresses.** Heather's canonical-address conditions are not used: the generated model does not ask for them.
  - **CMP.** The 8-bit CMP cores from the register forms now take any length (`byte8_imm_executes`, `byte8_rr_executes`), so the memory compares reuse them with the memory byte as the first operand.

  The 8-byte value lemma costs about 0.7 s and the 4-byte one 0.25 s; everything else costs milliseconds. What remains of the endpoint: the short and near control transfers (`emitted_simulated`'s hypotheses), then the stores and the stack. SYSCALL lies outside the endpoint (`machine_simulated_of_forms` excludes it).
