---
title: Define the canonical scoped x86-64 machine model
status: closed
labels: [compiler,semantics,x86,design]
area: heather-in-heather
milestone: [hih-program-logic]
created: 2026-08-25
updated: 2026-12-24
---

Define Heather's one canonical x86-64 architectural step relation for the
compiler's emitted subset.  It is a specification object first: simpler ALU,
location, memory, and stack models prove into it, and typed assembly lowering
proves against it.  A fast simulator and byte encoder are executable views or
refinements, not alternate authorities.

The source/provenance and licence boundary are recorded in
`docs/native/x86-64-reference-materials.md`.  Intel and AMD manuals are normative;
ACL2 X86ISA and K are independent formal cross-checks; XED owns encoding and
resource metadata checks; Remill and Ghidra are pragmatic additional oracles.
Heather's rules are original statements of architectural facts, not copied or
translated third-party semantics.

Indicative bottom interface:

```text
step : FeatureSet -> Instruction -> MachineState -> Outcome -> Type
Outcome = Normal MachineState | Fault Exception
coverage : Instruction -> Supported | Unsupported CoverageReason
```

Architectural choice/undefined outputs live relationally inside `step` and
only at the affected locations.  A specified exception is an `Outcome`.  A
rule Heather has not implemented is `Unsupported`.  These are three different
facts and must remain different constructors/judgments.

## Initial scope

Long-mode, sequential, scalar user-level integer code: moves and extensions,
LEA, add/sub/neg/inc/dec/imul, boolean operations, shifts, compare/test,
conditional selection and branches, and basic stack/call forms.  Postpone
`DIV`/`IDIV`, strings, atomics, floating point, SIMD, privileged instructions,
interrupt delivery, page-table execution, and the concurrent memory model.

Omission is not erasure.  Every unsupported fault or environmental behavior
must appear in the coverage ledger together with the precondition used by the
normal-path rule.  For example, a simple load theorem assumes a permitted
access; it does not claim x86 memory is total.

## Acceptance for the first design/spike

- Fix the mode/feature scope and define the initial register, flag, RIP, and
  byte-memory state boundary, with architecture/environment data separated.
- Define typed instruction and operand forms independently of byte encoding.
- Define the step/outcome/coverage distinction and a per-instruction-form
  ledger schema covering operands, implicit resources, defined/preserved/
  undefined flags, faults, omissions, sources, and cross-check status.
- Carry one vertical scalar spike—preferably `MOV r64,r64` and
  `ADD r64,r64`—from generic arithmetic/location facts to the canonical state
  relation.  Include a deliberately undefined-flag control showing that only
  that flag is unconstrained.
- State the normal memory-access premise even if the first spike is
  register-only, so the later load/store rules cannot acquire a silent total
  memory assumption.
- Sketch the abstract-stack-to-memory/RSP representation theorem before adding
  `PUSH`/`POP`; do not add a separate stack field to canonical machine state.
- Define the typed-instruction/encoding seam and validate emitted forms against
  XED without making XED part of the trusted semantic base.
- Cross-check each spike rule against Intel, AMD when locally available, ACL2,
  and K; discrepancies are resolved conservatively and recorded rather than
  averaged.
- Record every missing generic API as an issue at its natural library owner.

## What it assumes from elsewhere

- **[[fixed-width-bitvectors]]** owns arithmetic, comparison, slicing,
  extension, carry/borrow, and overflow facts.  This issue owns only their
  placement into architectural state.
- **[[relational-semantics-refinement-kit]]** owns relational choice and finite
  refinement algebra.
- **[[state-location-and-frame-kit]]** owns state update and unchanged-location
  reasoning; this issue supplies x86 register aliases and partial-write rules.
- **[[byte-memory-access-model]]** owns sequential byte accesses and explicit
  access outcomes.
- **[[finite-trapping-stack]]** owns the abstract LIFO/capacity laws; this issue
  owns their representation by memory and RSP.
- **[[ir-simulate-design]]** owns the machine-independent structured IR and its
  deterministic `simulate`; this model is a downstream lowering target.
- **[[compile-typeclass-design]]** owns how a generated artifact and its
  correctness proof are packaged.
- **[[effects-direction]]** owns eventual external interaction and concurrency;
  neither is silently decided by the sequential first slice.

## Log

- 2026-08-28: Extended the register-register vertical slice with `SUB` and
  `CMP`, including 29/2B and 39/3B direction encodings, direct and reference
  decoding, canonical/alternate `DecodedAt` and execution composition, all six
  subtraction flags, destination update for `SUB`, and the no-register/no-
  memory frame for `CMP`. `CF` and `AF` use a new linear structural ripple-
  borrow Boolean; [[bitvec-executable-borrow-correspondence]] owns its generic
  open-width equivalence to the existing arithmetic borrow proposition.
  [[x86-opcode-dispatch-scaling]] records the module-check cost exposed when
  nine opcode branches and their completeness specializations were combined.

- 2026-08-25: Filed after assembling the gitignored reference cache and
  identifying the five reusable library foundations above.  The first spike is
  intentionally allowed to begin before all five land: discovering a missing
  theorem/API is part of their requirements, but any provisional local helper
  must be re-homed rather than becoming an x86-owned generic library.
- 2026-08-26: The first implementation round fixes the byte/typed boundary in
  `docs/native/x86-64-execution-boundary.md`. The eventual canonical `step` composes
  fetch/decode from bytes at RIP with one typed `execute` relation. Compiler
  encoding and raw-binary analysis prove into the same decoded object; neither
  owns a second instruction meaning. `lib/std/arch/x86_64/x86_64.hthr` begins the vertical
  slice with all GPR names, arithmetic flags, opaque memory, decoded 1--15 byte
  length, RIP fallthrough, and register forms of `MOV` and `ADD`. The generic
  total-location vocabulary begins separately in `lib/std/machine/location.hthr`.
- 2026-08-26: The slice kernel-checks with deterministic register execution,
  all six `ADD` arithmetic flags, a 1--15-byte decoded-length invariant,
  distinct coverage status, and generic `MOV` memory/flag frame statements.
  Two dogfooding residues received owners rather than workarounds:
  [[bitvec-executable-carry-correspondence]] relates the new linear ripple bit
  to the arithmetic carry proposition; [[x86-open-state-projection-cost]] owns
  the conversion-fuel/stack cost of stronger open state-projection laws. Raw
  byte evidence and decoding remain the next machine-model round.
- 2026-08-26: [[bitvec-executable-carry-correspondence]] closed. `ADD`'s
  executable CF/AF calculation now has a kernel-checked open-width bridge to
  the generic unsigned inequality, including the width-64 specialization,
  without evaluating a `2^64` comparison.
- 2026-08-26: The new explicit evaluator counters establish a baseline for
  the raw-assembly-shaped slice itself (the `x86_64` module only; dependencies
  loaded before instrumentation): 24,517 conversion arenas, 267,988
  environment nodes, 280,515 term closures and 250,956 type closures. Term
  caching is small (7,780 lookups, 613 hits, peak 2,350, no eviction); type
  conversion is the larger working set (195,245 lookups, 19,450 hits, 175,795
  inserts, 97 evictions, peak 16,384). This points away from increasing the
  shared cache constants: unlike closed carry, the slice brushes the type cap
  in only a small number of queries, and its dominant question is why a
  compact typed instruction model opens so many short conversion regions.
  Re-measure after raw decoding or a second instruction family changes that
  shape; do not turn these dated counts into acceptance thresholds.
- 2026-08-27: Added the first raw-byte boundary. `InstructionBytes` retains an
  exact byte list and start address; `DecodedAt` relates canonical three-byte
  REX.W register-register encodings of `MOV`, `ADD`, and `TEST` to the existing
  typed decoded object. Compiler-produced and externally supplied bytes compose
  with the one `Execute` relation through `ExecuteAt`, and the certified length
  transports into RIP fallthrough. Negative controls reject truncation, an
  alternate unsupported opcode, and length disagreement. Architectural-memory
  fetch, alternate legal encodings, and an executable decoder remain future
  rounds rather than being conflated with execution faults.
- 2026-08-27: Generalized `DecodedAt` beyond the canonical encoder graph.
  `RrEncoding` structurally separates exact three-byte consumption, REX.W,
  opcode, and register-mode ModRM evidence. The 89/8B `MOV` forms and 01/03
  `ADD` forms reverse their ModRM operand roles and normalize to the same typed
  instructions; both byte choices then reuse the existing `Execute` relation.
  Controls reject truncation, direction-opcode/ModRM disagreement, missing
  REX.W, memory-mode ModRM, and decoded-length disagreement. Executable decode
  and architectural fetch remain separate future layers.
- 2026-08-27: Byte fixtures exposed two independent frontend readability gaps:
  [[list-literal-syntax]] owns replacing nested `Cons` spines, and
  [[radix-numeric-literals]] owns hexadecimal/binary spellings for byte values.
- 2026-08-28: Replaced the active bounded register-pair search with direct
  REX.R/REX.B and ModRM.reg/ModRM.r/m extraction. Fixed REX.W/class and
  ModRM.mod bits are rejected first; reconstructed bytes are then certified by
  decidable bitvector equality, preserving the proof-producing `ByteDecode`
  boundary. The search implementation remains as a reference oracle, with
  opcode/extension/malformed boundary agreement checks. The focused consumer
  fell from about 41s to about 19s. [[x86-direct-bitfield-decoder]] retains the
  general completeness and exhaustive 256-pair agreement proof.
- 2026-08-28: The subtraction borrow API now has its open-width constructive
  correspondence to arithmetic borrow, closing
  [[bitvec-executable-borrow-correspondence]].  Profiling the enlarged opcode
  decoder also corrected [[x86-opcode-dispatch-scaling]]'s diagnosis: ordinary
  and proof-carrying equality chains scale linearly and cheaply; the real
  `ByteDecode` payload costs about a second per supported arm because each arm
  checks concrete `DecodesInstruction`/`RrEncoding` evidence.  A finite opcode
  descriptor is the next model-level boundary; no kernel or fuel change is
  justified by these measurements.
- 2026-08-28: [[x86-opcode-dispatch-scaling]] closed with a generic certified
  lookup and a nine-form descriptor/interpreter split; all direct-decoder
  soundness, completeness, and malformed/unsupported boundaries are preserved.
- 2026-09-11: From [[x86-direct-bitfield-decoder]] (closed 2026-09-11 as perf-done): the residual obligation is exhaustive agreement between the direct bitfield decoder and the reference decoder on reference *failures* and malformed byte classes (all 256 REX/ModRM pairs). Owned here now.

- 2026-10-21: The verified lowering's instruction list, ordered by first consumer, is [[verified-lowering-instruction-coverage]]; each form it needs starts as a step rule here.
- 2026-11-05: gardener: cites a file it shares with [[setoid-surface-kernel-cost]] (`lib/std/arch/x86_64/x86_64.hthr`).
- 2026-12-10: Policy change (Minus, 2026-12-10): a model generated by script from Sequent's HOL4 theories is welcome beside the hand-written rules (`docs/surveys/sequent-hol-isa-survey.md` §9–§10, [[hol-generated-isa-models]]). The rules in `lib/std/arch/x86_64/` stay original statements; the generated model is a translation of BSD 3-Clause sources and keeps their notice. `docs/native/x86-64-reference-materials.md` §2 carries the amended wording.
- 2026-12-10: 2026-12-10: Minus's stated purpose for the generated ISA models is to be what the compiler is proved against. [[isa-model-platform-assumption]] proposes that this issue's relation stays the interface and each rule is proved against the generated model; that changes which model is the bottom one and is to be settled here.
- 2026-12-24: Closed: done. The one x86 model exists, as a port of Rattle's, with its decoder proved. lib/x86/Machine/Step.hthr, lib/x86/Proofs/Published.hthr (encode_decodes, encodings_decode), docs/native/rattle-x86-port.md
