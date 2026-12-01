---
title: omega reading only its listed facts
status: closed
labels: [omega,performance,tactics]
area: tactics
created: 2026-10-19
updated: 2026-12-01
---

`omega(h…)` ([[omega-fact-arguments]]) adds the listed proofs to the facts
`omega` already reads from the context. It does not narrow that context, so
its cost still grows with every fact in scope. The 2026-10-16 data point from
the regular Cauchy reals stands: one `omega` over `j <= n` cost about three
times more with three unrelated `Rat` inequalities in scope, because each is
unfolded and inspected before relevance filtering drops it
(docs/library/creal.md, "Cost").

A mode that reads only the listed facts would bound the cost by what the
proof names, and would make every load-bearing fact visible at the call. The
question is its spelling and its relation to binders:

- Does a narrowed call still read the declaration's parameters (`h: x <= y`),
  or must those be listed too? Listing them is the most explicit; reading
  them keeps short proofs short.
- Is narrowing a separate spelling (`omega only(h…)`), or does any argument
  list narrow and a bare `omega` keep reading everything?

## Acceptance

- A decision on the two questions above, recorded here.
- `CReal::lt_respects` (or a probe shaped like it) closes with a narrowed
  call at about the cost of the call without the unrelated `Rat` facts in
  scope.

## Decision (2026-12-01, asked for by Minus in the proof-performance round)

- **A separate spelling: `omega_only(h, …)`**, as `simp_only` is to
  `simp`. `omega(h…)` keeps adding to the context: the library's 1,400-odd
  calls lean on parameters and guards they do not list. Bare `omega_only`
  reads the goal alone.
- **Parameters are listed, not read.** A narrowed call reads the locals it
  names and whatever its own certificate binds (negated goal, split
  branches, a listed guard's parts), nothing else in scope.

Design and measurements: docs/tactics/omega-measure-reduction-design.md §28.

## Log

- 2026-11-05: gardener: cites a file it shares with [[theorem-witness-unfolding]] (`docs/library/creal.md`).
- 2026-11-24: Not decided here (it is Minus's). Related finding from the proof-tooling round on `word_map_laws` (docs/tactics/omega-measure-reduction-design.md §27): a written `omega`'s proof is now lifted into a lemma of its own at the gate, which removed the cost of the certificate being substituted with the body; what an inline call still pays over a lemma is the width of its leaves (every atom of every reflected fact) and the truncated-subtraction split taking facts newest first, which in a context full of distances spent its six splits on unrelated facts and got stuck. A narrowed call would remove both for the facts it does not name; a split ordered by connection to the goal would remove the second without a new spelling.
- 2026-12-01: Implemented as `omega_only(h, …)` (decision above). The narrowing is one filter in `omega_cert::local_fact_entries`, which every reading of the context goes through; `DynamicScope::omega_only` holds the call's context mark for its extent, so its certificate's inner calls read the same narrowed context. Acceptance: on `CReal::lt_respects` with the index facts listed (`omega(at_s, at_far)` against `omega_only(at_s, at_far)` after the `Rat` facts), same certificate, same kernel counters, cost equal within noise — the relevance layers already made the `Rat` facts cheap there; six inline calls under forty `Rat` inequalities cost about a sixteenth of `omega(h)`'s, which grows with the facts while the narrowed call's does not. Rail: `crates/elab/tests/omega_only_scaling.rs` (`OmegaPhases::locals_read`, a count). Probes and negative controls: `lib/_tests/std/tactic/omega_only_tests.hthr`. Docs: proof-patterns §3, design §28.
