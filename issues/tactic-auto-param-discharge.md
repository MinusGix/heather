---
title: Auto-discharged proof parameters beyond evidence rules (`autoParam` / tactic defaults)
status: closed
labels: [frontend,elaboration,tactics,ergonomics]
area: language
milestone: [lang-proof-modularity]
created: 2026-11-30
updated: 2026-12-01
---

`h: P := infer` ([[infer-proposition-evidence]]) discharges proposition
parameters from locals, computation, and registered `evidence theorem` rules,
which handles positivity (`0 < n`) cleanly. However, dependent data structures
and checker proofs constantly thread routine bounds, disequalities, and
membership proofs (`lt: l < s.na + s.nd`, `ne: ¬(i = j)`, `m: Mem(x, xs ++ ys)`)
that `omega` or `by sets()` closes immediately, yet `infer` cannot discharge.

As a result, callers must either pass proof terms manually at every call site
or duplicate APIs into checked/unchecked variants.

## Wanted

Allow parameter defaults to invoke a bounded discharging tactic (Lean-style
`autoParam`, e.g. `lt: l < n := omega` or `lt: l < n := by sets()`), or extend
`infer` with opt-in lightweight dischargers:

- When a caller omits the argument, the elaborator runs the default tactic in
  checking position at the instantiated parameter type.
- When the caller passes an explicit proof, the tactic is skipped.
- Failure reports the instantiated unsolved goal cleanly at the call site.
- Must respect elaboration cost budgets (avoid silently running heavy solvers
  on unrelated hypotheses; pairs well with [[omega-listed-facts-only]]).

## What it assumes from elsewhere

- **[[infer-proposition-evidence]]** owns `:= infer` resolution.
- **[[omega-listed-facts-only]]** helps keep automatic `omega` discharge cheap
  in large contexts.

## Done when

A function taking `lt: i < xs.len() := omega` can be called without passing `lt`
when bounds in scope imply `i < xs.len()`, accepts an explicit override, and
prints the instantiated obligation when discharge fails, pinned in `lib/_tests/`.

## Log

- 2026-12-01: Already implemented when filed: a proof parameter's default may be a goal-reading form (`lt: i < xs.len() := omega`, `:= positivity`, `:= by t`, …), run at each call in the caller's locals, skipped when the argument is given by name (`lt := h`; a defaulted parameter has no positional slot), and reported at the call when it fails (docs/language/named-arguments-design.md §9, `defaults::is_discharge`; the library uses it, e.g. memory.hthr's `fits: … := omega`). The one gap against "done when" was the failure's readability: the obligation was the qualified source spelling (`nat::Nat::Lt(i, list::List::len(xs))`) and the default's diagnostic named the caller's locals `__caller_xs`. Both now read as the caller wrote them (`i < len(xs)`, `xs`). Pinned in lib/_tests/std/core/discharge_default_tests.hthr: discharge from an implied bound and through a computed argument, an override by name, and two refusals asserting the obligation's and the locals' spelling. Cost: `omega` reads every caller hypothesis; a default cannot name the caller's hypotheses, so `omega_only` is not available to it — a caller with a large context passes the proof by name.
