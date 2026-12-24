---
title: Recover inline record projections in diagnostics
status: closed
labels: [frontend,diagnostics,records]
area: language
created: 2026-09-05
updated: 2026-12-24
---

A hole at x.value = y.value for record Plain { value: Nat } still prints inline fst/snd kernel terms. [[positive-subtype-manual-round]] adds nominal recognition for registered RecProj definitions, which covers unparameterized dependent records such as PositiveNat. Nondependent records and parameterized records keep inline projections and need a separate bounded inverse. Recover field and receiver names from trusted record metadata and the actual projection shape; cover nested fields, dependent contexts, and generic records. Decline when identity or scope is uncertain, preserve the printers node/depth budget, and do not unfold arbitrary terms or confuse a structural pair projection with a record accessor.

## Log

- 2026-12-24: Closed: done. A field of a record is printed as it is written. Tried on 2026-12-24 with the current checker: the goal says `x.value == y.value`, for a record with a type parameter too. crates/elab-v2-arena/src/print.rs
