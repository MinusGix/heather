---
title: A constructor cannot take a field implicitly
status: open
labels: [frontend,inductives,elaboration]
area: language
created: 2026-12-19
updated: 2026-12-19
---

A constructor cannot take a field implicitly. A function can (`fn f({n: Nat},
x: Bits(n))`), but in a constructor the same binder is a parse error:

```heather
inductive Reg: (size: Size) → Type {
    Low({sz: Size}, r: Gpr): Reg(sz),
    // error[parse/syntax]: expected `->` after a function-type binder, found Comma
    High(r: Gpr): Reg(B8),
}
```

The x86-64 model has such fields in 88 constructors. In two of them the
fields are data: `Insn.Reg.low {sz : Size} (r : Gpr) : Reg sz` (the
register operand at every width but the high byte's) and
`Insn.FlagChange.leaving`. The other 86 are in its relations, the memory
system's and the processor's steps, where Lean takes the states and events
a step joins implicitly.

What the copy does now (`lib/x86/README.md` §2): an implicit field is a field
like the others. Where the source leaves it out, the importer writes the
value Lean found, and a pattern has `_` for it. So the source's
`.low .rax` at width 32 is `Low(B32, Rax)` here. The meaning is the same, but
the copy is noisier than the source at every use of a register operand, and
the instruction layer uses them throughout.

Wanted: `{x: A}` among a constructor's fields, inferred at a use from the
expected type or the other arguments as for a function's, bound by `_` or
left out in a pattern. At an indexed family this is where the index comes
from (`Low(Rax): Reg(B32)` fixes `sz` from the expected type).

## Log
