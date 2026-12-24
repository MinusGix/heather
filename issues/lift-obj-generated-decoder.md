---
title: Lift foreign code through the generated ISA model
status: closed
labels: [native,x86,linking,analysis]
area: heather-in-heather
created: 2026-12-10
updated: 2026-12-24
---

[[foreign-binary-contracts]] owns proving contracts of machine code Heather
did not compile. What it can lift is bounded by the instruction forms the
hand-written model has; anything else is reported as an unmodeled opcode.
The generated x86-64 model (`vendor/sequent-isa/x86isa.hthr`) decodes and
gives meaning to 132 instruction families, including what `gcc -O2` emits
routinely and the model lacks: SSE moves and logic, `CMOVcc`, `SETcc`, bit
scans, vectorised loops.

## Scope

1. **Decode with the generated decoder.** `lift-obj` classifies bytes by
   `sq_decode` as well, so "unmodeled opcode" splits into "decoded, no
   lifting rule yet" and "not in either model".
2. **Lift through the generated step** for forms Heather has no rule for,
   under the step-lemma layer of [[isa-model-platform-assumption]].
3. **Flags foreign code reads.** Code that branches on a flag Heather's
   model leaves undefined can be lifted when the generated model defines
   it ([[x86-flags-vendor-defined]] owns the list).

## Open

- What a lifted vector instruction looks like in the lifted program: the
  target language of lifting has no vector values today.
- Cost of decoding through the generated decoder in the kernel, per
  function.

## Log

- 2026-12-24: Closed: merged into [[foreign-binary-contracts]]. Lifting with the full decoder is the starting point of the new text
