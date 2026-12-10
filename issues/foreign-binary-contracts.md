---
title: Prove contracts of foreign machine code (linking and modelling binaries Heather did not compile)
status: open
labels: [native, x86, linking, analysis]
area: heather-in-heather
created: 2026-11-11
updated: 2026-12-10
milestone: [none]
---

Minus (2026-11-11): a speculative idea, not to be done soon. To link an
external program or shared library, or only to model another program,
Heather reads its machine code and uses the tactics, proofs and analyses it
already has for its own compiler to predict what the code does and prove
properties of it, such as that a callee respects the caller's memory and
does not write over its stack.

Survey and design sketch: `docs/surveys/foreign-binaries-survey.md`. In short:

- `MachineStep` is a semantics of bytes in memory and never mentions the
  compiler, so a contract for foreign bytes is an ordinary theorem today.
  The note's probe proves `Site::Returns` for a function assembled by GNU
  `as`.
- Reading a binary is untrusted: a disassembler proposes a `Prog` and
  `assemble(prog) = bytes` is checked by evaluation. The check goes through
  the encoder, because `decode_step_form` is complete only on emitted forms
  (it reads an LEA as a store).
- Properties form a ladder: closed and decodable, footprint (`Wrote`,
  `Kept`, `Lends`), total, system calls, function, leakage. "Does not write
  over my stack" is the footprint rung.
- A foreign function with a proved contract is a `Compile(f)` instance,
  entering programs through `Asm::Proved` or `Callee`.
- The gap is the instruction set: the modelled forms are about a third of
  the instructions of `libc`, `libz` and `cat`, and no whole function.

## Scope when picked up

The rounds F0 to F6 of the note's §9. F0 (a foreign import as an assumed
contract with axiom provenance, no machine-code reading) is the only part
with near-term use.

## What it assumes from elsewhere

- **[[named-abi-contracts]]** owns contract names. Assumed here: only that a
  name selects a clause list that can be required of a callee as well as
  promised by one.
- **[[runtime-extern-c-abi]]** owns the spelling of imports. Assumed here:
  only that an import can carry a contract and a required level.
- **[[native-library-exports-design]]** owns `Wrote` and `Lends`. Assumed
  here: only that they stay relational (a `Star` of stores; stability under
  it), so widening what one store may be changes one definition.
- **[[x86-64-machine-model]]** owns the model and its coverage ledger.
  Assumed here: only that an unmodelled instruction has no step.
- **[[dataflow-checked-fixpoints]]**, **[[word-abstract-domains]]**,
  **[[wp-obligation-tactic]]** and **[[wp-view-separating-product]]** own
  the analysis and automation the proofs would be found with.

## Open questions

The note's §12: whether the assumed foreign contract is the first-class
notion to build first, whether this is a horizon area of its own beside
`rust-in-heather`, and the policy for growing the model at this scale.

## Log

- 2026-11-11: Minus read the note. Two modes are wanted: an assumed
  contract (an axiom, as expected, wherever verification is out of reach)
  and active verification at link time, up to the abstraction the caller
  cares about (a sort is verified to return something sorted, not to be a
  particular sort), limited to what the automation can prove. The probe's
  proof is too verbose to be read by a person or comfortably by an AI: the
  statement needs an embedding (a named contract predicate, a declaration
  with `ensures`) and the proof a tactic. Missing integer instructions are
  not hard to add; SSE is troublesome and important. Code that calls back
  out needs whole-program analysis and is a separate, harder matter. Not
  for now, but calling and being called by outside functions will be
  wanted. Recorded in the note's §13.
- 2026-11-11 (later): Minus corrected two readings of the dictated message
  (SSE is wanted as a high-quality model regardless of this; the idea is
  wanted but not essential) and rejected a per-declaration `ensures`: a
  foreign library should be a namespace, since many proofs are wanted and
  a large library (SDL2, OpenSSL) needs a model relating many pieces of
  state and what its functions do to them. The note's §13.2 restates the
  unit as a component with a model (calls as a command container, an
  abstract world, theorems over it) and a per-function `refines` line
  that is assumed or checked, which is the shape the Linux model already
  has with its bridge assumed.
- 2026-12-04: Added `docs/native/verified-drop-in-equivalence-design.md`
  extending the survey in the replacement direction (two-anchor clean MIT/Apache
  Heather core + thin C-ABI `.o` swap-in, Mode 1 spec-in-the-middle and Mode 2
  DDEC/CEGAR refinement against GCC `.o` bytes, stages D0–D5).
- 2026-12-05: Stages D0 and D1 of the drop-in design landed
  (`docs/native/verified-drop-in-equivalence-design.md` §6.1). D0:
  `memchr8` (`examples/owned-native/dropin.hthr`) proved against a
  `first_index` spec with no axioms, compiled with its `EndToEnd`
  certificate, assembled by GNU `as` to a `.o` and linked behind a C
  adapter with libc's `memchr` signature (`crates/cli/tests/native_dropin.rs`).
  D1: `heather lift-obj <file.o> <symbol>` reads an ELF symbol's bytes
  (SHA-256 pinned, relocations refused), proposes a `Prog` with an untrusted
  decoder checked against a mirror of the encoder, and writes a module
  proving `assemble(no_fills(), prog, Nil) = bytes` by `refl`, plus
  `Site::Returns` with the register effect for one-block leaves; unmodelled
  or non-canonical bytes are refused by offset (`crates/cli/tests/native_lift_obj.rs`:
  GCC `-O2` `mix` lifts and checks with `--deny-axioms`; GCC's `add2` LEA is
  refused; every modelled form round-trips through GNU `as`). This is the
  survey's round of reading a binary (§3.1 b); the contract it proves is
  rung 1 of §4 for straight-line code.
- 2026-12-05: Stages D2 and D3 of the drop-in design (`docs/native/verified-drop-in-equivalence-design.md` §6.1). D2: eleven `Instruction` forms GCC -O2 leaves use (`endbr64`, `lea` with base/index/scale/displacement, `cmovcc`, `test` r/imm, the zero-extending 32-bit ALU and `mov r32, imm32`, register `movzx`/`movsx`/`movsxd`), each in GNU `as`'s encoding, with exact-decoder and step-form completeness kept; `lift-obj` mirrors them, so 17 of 18 surveyed default-flags GCC leaves lift with their `Site::Returns` contract under `--deny-axioms` (a memory `movzx` is still refused by offset). D3: `examples/owned-native/mode1.hthr` and `native_lift_obj.rs` prove GCC's `max_u64` returns `owned fn max_u64`'s answer through a shared `max_spec` (`c_max_refines`, zero axioms), and a mutated C object is refused at the specification with a kernel-checked witness. Remaining for this issue: the composition with `compile-owned`'s `EndToEnd` is still stated at the spec world, the witness is supplied rather than found ([[bv-decide-borrow-bit-false-witness]] blocks the decision-procedure route), and loops need `Wp` invariants.
- 2026-12-05: D3 upgraded: the C object's register effect meets `max_spec` by `by bv_decide()` on the effect itself (`c_max_meets_spec` over any `g: Gprs`, no hand split, `--deny-axioms`), as does `mode1.hthr`'s `max_spec_by_borrow`, now that `bv_decide` reads the bare `borrow_sub_bit` ([[bv-decide-borrow-bit-false-witness]], closed), a record field a call builds (`sub_flags(…).cf`, a register file's `….rax`), and a CMOV's select on its flags. The negative control's witness is found, not supplied: `bv_decide` declines the CMOVBE claim (ZF read bit by bit, past its blasting budget, [[bv-decide-shared-subcircuits]]), the refusal names `counterexample.rs`'s evaluated counterexample (`a = 1, b = 0`: object 0, spec 1), and the test builds the refutation of `∀ g, c_max_meets_spec` at it (each side by `refl`, the numerals apart by `bv_decide`) and checks it; with the answers swapped it is refused. The earlier hand-written refutation at `(2, 1)` had been failing to elaborate ("out of fuel reducing a term") while the test's assertion, which looked only for `rejected `c_max_refuted``, passed.
- 2026-12-05: Stages D2b and D3-loops of the drop-in design (`docs/native/verified-drop-in-equivalence-design.md` §6.1). D2b: byte memory operands (`MemoryForm`: MOVZX/MOVSX r32 and CMP r8/imm8 of a byte at `[base]` or any LEA address, `x86_64_memory_operand.hthr`) as emitted fetched-step forms, `Alu32Rex` (32-bit ALU on R8D–R15D) and GNU `as`'s NOPs, with exact-decoder and step-form completeness kept; `lift-obj` mirrors them, so `byte_of` and GCC 13 `-O2` checksum/search/count/skip/signed-sum loops lift and check under `--deny-axioms`. D3-loops: `x86_64_loop_runs.hthr` (`Site::Finishes`, backward short JCC, RET, `returns_by_finishing`) and `crates/cli/tests/fixtures/lift_obj/c_sum_mode1.hthr` prove GCC's looping `sum_bytes` returns `owned fn sum_bytes`'s answer (`examples/owned-native/mode1_loop.hthr`) for every readable byte span, zero axioms; GCC's `p[i + 1]` variant is refused. Remaining: per-layout loop proofs (no invariant inference yet: D4), a concrete-run witness for the negative control, ADC/SBB and word/RIP-relative memory operands.
- 2026-12-06: D3-loops' second loop and D5's explorer (`docs/native/verified-drop-in-equivalence-design.md` §6.1). `x86_64_loop_runs.hthr` gains a leaf layer (`callee_kept`, `LeafFrame`, `Site::LeafGoal`/`leaf_returns`, `finishes_leaf_ret`, `finishes_block`/`finishes_memory`, `finishes_jcc_taken`/`_falls`, and the index/count/zeroing arithmetic), and with it `crates/cli/tests/fixtures/lift_obj/c_find_mode1.hthr` proves GCC 13's rotated, two-exit `first_index` (memchr's scan, an indexed byte CMP) returns D0's `owned fn memchr8` over the span, zero axioms; the inverted-compare object lifts and its proof is refused at the JNE it steps. `heather audit-obj <file.o | dir>` classifies every function as proved (a declared proof module checked with `--deny-axioms` over these bytes), lifted (bytes only, said on every row) or gray (relocations, the first decoder refusal), with a census by kind and form (unmodelled opcodes, non-canonical encodings, relocations, external/indirect jumps, stack-frame/SSE/string/LOCK ABI features) and a model & trust-boundary footer; table, `--json`, `--tsv`. lift-obj now refuses a CALL/JMP leaving the symbol backwards as a jump out of it (it was called non-canonical) and names section-symbol relocation targets. Remaining: invariants by hand per layout (D4), loop counterexamples by concrete run, and the gray census's top forms on real corpora (IMUL, `sub rsp`/PUSH frames, RIP-relative operands, ADC/SBB).
- 2026-12-06: D2c and a third loop (`docs/native/verified-drop-in-equivalence-design.md` §6.1). A census of 39 Linux-`lib/`- and zlib-shaped leaf routines compiled by GCC 13 `-O2 -mno-red-zone -mno-sse` (`crates/cli/tests/fixtures/lift_obj/census.c`, with `census_gcc13.s`) measured the first refusals (32-bit immediate/shift forms, byte CMP/TEST between registers, IMUL by an immediate); D2c adds `Alu32RI8`/`Alu32RI32`, `Shift32` (ROL/SHL/SHR/SAR by imm8, one, CL), `Unary32` (NOT/NEG), `Byte8RR`, `CmpR8I` and `Imul32RI` over `Reg32` (no REX: EAX–EDI and AH–BH; REX without W: any register), with `canonical_bytes_unique`, decoder and step-form completeness kept and no axiom. `audit-obj` lifts 18 of the 39 (9 before); the 21 still gray are memory operands (32/64-bit ALU, `3a`, stores without REX), the 66 prefix, word MOVZX, LEA32, REX.W `83` SUB, TZCNT (no longer miscounted as SSE) and a `memset` call. Two decoder fixes came with it: `decode_instruction` sends D2c bytes straight to the leaf-code decoder (the native decoders stalled reading their immediates as ModRM), and the fetched-step decoder no longer reads every REX'd `c1 /r ib` as ROR. `lib/std/arch/x86_64/x86_64_walk.hthr`, a `Tac` that reads the item at a `Site::Finishes` goal's offset off the lifted program and applies its lemma (block, decided JCC, RET), proves GCC's `k_strlen` meets D0's `memchr8(xs, 0, len)` with no position or offset named (`c_strlen_mode1.hthr`, zero axioms); `audit-obj --proofs` shows it **Proved drop-in** in the census, and a newline-stopping variant lifts with its proof refused. Remaining: ADC/SBB, memory ALU operands, the 66 prefix and word MOVZX (the census's next ranks), invariant inference (D4), concrete-run loop witnesses.
- 2026-12-10: 2026-12-10: [[lift-obj-generated-decoder]] proposes lifting through the generated x86-64 model (`vendor/sequent-isa/`) for forms the hand-written model lacks.
