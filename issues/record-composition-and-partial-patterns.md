---
title: Record composition (`extends`) and wildcard-tail / punning record patterns (`R { f, .. }`)
status: closed
labels: [frontend,syntax,records,patterns,ergonomics]
area: language
milestone: [lang-proof-modularity]
created: 2026-11-30
updated: 2026-12-01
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

## Log

- 2026-12-01: Partial and punning patterns landed (docs/language/matching/named-patterns-by-field-design.md §5): `..` is one entry of a constructor field list (`Pat::Rest`); positional it stands for the `_`s the arity leaves at its place (`Rect(w, ..)`, `Tri(a, .., c)`), named or in a record `let` it is the explicit spelling of omission. `C { f, g := p, .. }` is the braced named list, accepted wherever `C(…)` is (arms, nested, `if let`, `on`); a bare `f` puns `f := f`. Omission stays `_` with or without `..`, so braced and record-`let` agree. Literals and `with` updates pun too (surface-records.md §6.3). Adjacent fix: a deep `if let` pattern on a parameter was refused in every guarded declaration because the self-call scan treated any block as a mention; it now uses the self-call walk. `extends` decided (surface-records.md §6.4): flatten as classes do, with a generated `R::P(r)` sub-record projection and `as tag` for a forwarded parent; implementation split to [[record-extends]]. Tests: lib/_tests/lang/record_pattern_tests.hthr (7 expected refusals) and crates/elab/tests/named_patterns.rs.
