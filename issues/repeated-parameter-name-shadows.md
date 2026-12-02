---
title: A repeated parameter name in a signature silently shadows the earlier one
status: closed
labels: [frontend,elaboration,bug]
area: language
created: 2026-10-29
updated: 2026-12-02
---

A declaration may name the same value parameter twice, and the later one
silently shadows the earlier:

```
fn dup(x: Nat, x: Nat) → Nat { x }   // accepted
```

Probe on master 4f0ac27 ([[proof-patterns-audit-2026-10]]). The sections
round found it and refused it only inside a section splice
([[section-spliced-heads]], 2026-10-26); the ordinary signature still
accepts it. A caller sees a two-argument function whose first argument is
dead, and an `x := …` named argument is ambiguous.

## Acceptance

- A repeated parameter name in one signature (value, implicit, or `self`)
  is refused at the second binder, naming the first.
- `heather check lib` stays green (nothing in the library repeats one
  today, which the change will confirm).

## Log

- 2026-12-02: Fixed in the parser. `param_list` (fn/theorem/section heads) refuses a name already bound earlier in the same list, at the second binder, naming what the first was ("`x` is already an earlier implicit parameter of this signature …", or "the `self` parameter", "an earlier solver parameter"). Covers runs (`x, x: Nat`), `requires` binders that lead the list, and the `x_pos` a `Pos<A>` binder adds; generated `#constraintN` names and `_` are exempt. The section splice's own cross-list check (`check_section_names`) is unchanged; `record`/`inductive`/`instance` value parameters were already refused by the elaborator ("duplicate value parameter" / "duplicate value binder"). Tests: crates/syntax/tests/repeated_parameters.rs (each binder kind, error span at the second binder, negative controls). `heather check lib` green: nothing in the library repeated a name.
