---
title: Peephole and selection rules found by search and checked against the ISA model
status: open
labels: [native,compiler,x86,tactics]
area: heather-in-heather
milestone: [hih-passes]
created: 2026-12-10
updated: 2026-12-10
---

The generated ISA models are executable functions over bit vectors, and
Heather has `bv_decide` with certified SAT. So a rule "this instruction
sequence may replace that one" does not need a hand proof: an untrusted
search proposes it and the kernel checks it against the model for every
input. Peephole rules and instruction-selection tables become data that
carries its proof. [[rotate-idiom-pass]] is the same idea one level up, in
FunctionIR.

## Scope

1. **The statement of a rule.** Two instruction sequences, and the set of
   locations the rest of the function observes afterwards. The rule holds
   when both sequences, run by the generated step from any state, agree on
   that set, for every value of the undefined-flag parameter and every
   processor-choice record ([[isa-model-platform-assumption]] item 2).
2. **Ignoring what is not used** (Minus, 2026-12-10). Most useful rules
   are false as full-state equalities: `LEA` for `ADD` differs in flags,
   `XOR r, r` for `MOV r, 0` writes flags, a 32-bit form clears the upper
   half. The observed set is how a rule says "flags are dead here" or
   "only the low 32 bits are read", and the pass discharges it from
   liveness it already computes. A rule can also carry a precondition on
   the incoming state ("the upper half is already zero").
3. **Checking.** `bv_decide` over the unfolded step for the two sequences.
   What needs measuring first: whether the generated definitions unfold to
   a goal it accepts, or a per-instruction effect lemma is needed in
   between (the step-lemma layer of [[isa-model-platform-assumption]]).
4. **Where rules come from.** Any untrusted source: enumeration over short
   sequences, an existing compiler's patterns, a person. Nothing about the
   source is trusted.

## Out of scope

Rules that change memory access patterns or timing; those need the memory
model and the leakage contract ([[native-constant-time]]).
