---
title: Find the parts of the x86 model that no comparison with a processor has reached
status: open
labels: [native,x86,generator,testing]
area: heather-in-heather
milestone: [none]
created: 2026-12-11
updated: 2026-12-24
---

`lib/x86` was compared with real processors on about 12,000 cases. That doesn't say which parts of
the model those cases use. A definition that none of them reaches has only been compared with the
Lean original.

`docs/native/rattle-x86-port.md` lists what was left out on purpose (system instructions, page
walks, `CPUID`, AMX tiles, some x87 functions). It doesn't list what was missed by accident, such as
an instruction with an operand shape that the generator never makes.

## What should happen

- **By instruction.** For each instruction and operand shape of the decoder: how many cases, and how
  many of them fault.
- **By definition.** Which definitions of `lib/x86` the evaluation of the cases enters.
- **A short list** of what the compiler or a proof relies on and no case reaches. For each, add cases
  or note why none is possible.

`scripts/rattle-import/hardware.py` makes the cases, so it is the place for the first count.

The text before the move to K1: `git show legacy-final-2026-12:issues/generated-isa-unreached-definitions.md`.
