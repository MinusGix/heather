---
title: language: `spec fn` marker to warn/refuse when specification-only functions are compiled
status: closed
labels: [language,native,ergonomics,feature]
area: language
created: 2026-12-07
updated: 2026-12-07
---

Pure specification helpers and concrete-to-idealized views (such as `View::view`,
`FinMap` projections, `List::sum_map` invariants, and `Nat`-only ghost helpers)
exist solely for types, `theorem`s, proof arguments (`∥...∥`), and other specs.
They should never accidentally end up compiled into runtime/native code (which
would either fail lowering on `Nat`/closures or silently duplicate expensive
ghost work at runtime).

## What is wanted

A lightweight `spec fn` declaration modifier (analogous to Verus's `spec fn` or
Dafny's `ghost function`):

- **Allowed freely** in types, `theorem` bodies, squashed/erased proof arguments
  (`∥...∥`), `When` predicates, `spec fn` bodies, and tactic/meta inspection.
- **Warns (or refuses in `owned fn` / `runtime fn` / compiled `main`)** if a
  `spec fn` is reachable in a runtime/computational position during native
  compilation.
- Does **not** alter kernel typing or introduce a second sort; it is purely a
  phase/compilation lint/gate so specification functions stay cleanly separated
  from executable code.

## Done when

- Surface syntax accepts `spec fn` (and `spec` methods in `class`/`instance`
  blocks, e.g. `View::view`).
- Computational/compiled entry points (`owned fn`, `runtime fn`, compiled
  `main`) emit a clear diagnostic if a `spec fn` is called outside an erased
  proof/type position.
- Zero-cost erasure: calling a `spec fn` in theorem statements, `∥...∥`
  arguments, or invariants compiles with zero warnings and zero runtime output.
