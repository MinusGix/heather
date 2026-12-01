---
title: Record composition (`extends`) and wildcard-tail / punning record patterns (`R { f, .. }`)
status: open
labels: [frontend,syntax,records,patterns,ergonomics]
area: language
milestone: [lang-proof-modularity]
created: 2026-11-30
updated: 2026-11-30
---

Functional record update (`s with { f = v }`, [[record-update-syntax]]) and
named field patterns (`Cons(head := h, tail := t)`, [[named-patterns-by-field]])
are already implemented, but two friction points remain for large state and
invariant records (10–25 fields, e.g. `CSt`, `VEnt`, `InvAt`, `MachineState`):

1. **Partial / punning record and constructor patterns (`..`):** matching 1–2
   fields of a 7-field record currently requires naming or wildcarding every
   field positionally (`VEnt(_, o, _, Writing, _, _, _)`). Supporting
   `VEnt { obj, mode := Writing, .. }` (and field punning in record literals /
   `with` updates) makes matches readable and resilient to adding fields.
2. **Record composition (`extends`):** large invariants like `InvAt` naturally
   factor into sub-invariants (`EnvShape`, `HeapFrame`, `ObjMap`, `ViewInv`),
   but nesting records forces `inv.heap.h_frame` chains everywhere. A light
   `record InvAt extends EnvShape, HeapFrame { … }` (field forwarding or
   flattened fields + automatic sub-record projection) keeps invariants modular
   without losing flat field ergonomics.

## What it assumes from elsewhere

- **[[record-update-syntax]]** and **[[named-patterns-by-field]]** own the
  existing record update and named-pattern syntax.

## Done when

Partial patterns with `..` and field punning work on records and named-field
constructors (with tests in `lib/_tests/lang/`), and a design decision on
`extends` (flattened vs. forwarded sub-record projection) is settled and
implemented or split into its own tracked follow-up.
