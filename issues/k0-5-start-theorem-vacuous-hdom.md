---
title: K0.5 start theorems are vacuous: hdom ranges over a non-deterministic parse relation
status: open
labels: [kernel,k0,soundness,claims]
area: kernel
milestone: [none]
created: 2026-12-16
updated: 2026-12-16
---

Found by the 2026-12-16 trust audit (`docs/kernel/trust-audit-2026-12.md`, finding 1).

## Problem

`k0_5_start_strict_sound` and `k0_5_start_strict_sound_le3`
(`lib/c0/k0_5_start_sound.hthr`) take a hypothesis

```
hdom: (nodes) → (decls_raw) → K0TextParsesTo(stdin, len, nodes, decls_raw) →
    nodes.len() <= bss_visited_cap() ∧
    K0ArenaDeclsInBounds(nodes.len(), decls_raw) ∧ K0ArenaVarBounded(nodes, bss_vb0())
```

over every parse of the input, and `K0TextParsesTo`
(`lib/c0/k0_5_parse_helpers_sound.hthr`) is not a function of the input:

- `LineSkip(pn)` asks only `p_start < pn <= len`. It may pass over any bytes.
- `DeclLineOk` and `NodeLineOk` ask for no `d` or `n` keyword and put no
  constraint on the bytes before the first token.

So an input with one decl-shaped line has a parse with no nodes and one
declaration, for which `hdom` asks `ty_id < 0`. `hdom` is refutable for every
certificate that declares anything and the theorems say nothing about them.

The conclusion has the same defect from the other side. It asserts that some
parse decodes to a well-formed environment; the parse that skips everything
after the header does, for any input. `n_ver` is existential and tied to
nothing, and the `_le3` conclusion is an implication from `K0DeclsLevelsLe3`
of an existential `decls`.

Both `k0_check` and `k0_lean` accepted these theorems.

## Done when

- `K0TextParsesTo` is deterministic: a skip covers one blank or `#` line, a
  node line begins with `n`, a declaration line with `d`, and there is a
  theorem that two parses of the same input are equal.
- The start theorems' conclusion holds of every parse of the input (or of the
  value of a parse function), and says how many declarations were verified.
- `hdom` is either gone or is a satisfiable statement about that one parse.
- A regression in `lib/_tests/` keeps the old shape refuted.

## What it assumes from elsewhere

- [[k0-5-input-validation]] owns turning the remaining input-domain bounds
  into checks the binary makes. Assumed here: only that until it lands they
  stay explicit hypotheses.
