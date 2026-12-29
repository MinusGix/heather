---
title: Matching a computed natural against small numerals slows reference replay
status: open
labels: [performance,elaboration]
area: language
created: 2026-12-29
updated: 2026-12-29
---

In [AssignmentProbe::call](../examples/javascript/assignment_observations.hthr)
the id of an exotic conversion method comes from executing several property
and conversion algorithms. Compare the existing pair of tests (`id == 6`,
then `id == 2`) with the same bodies in `match id { 6 => …, 2 => …, _ => … }`.
Leave the callable predicate and all proofs unchanged.

Both versions pass. An optimized sequential `Env::add` replay of the wire
for this file with the normal 100 million fuel per declaration took 12.9
user CPU seconds with equality tests and 27.2 with literal patterns. Most of
the difference was in `saved_key` and `late_key`. The arena checker is much
faster on both. Reproduce with a release build, checking the file with
`--wire-out` and replaying in the reference kernel.

The pattern matrix in `crates/elab-v2-arena/src/nominal/index.rs` selects a
successor then tests the predecessor for the next literal. Measure how often
that forces the original computation. Can the reference evaluator share the
work, or can a column containing only literal tests and a fallback use the
same comparison as equality? Preserve dependent branch refinement, overlapping
arms and the existing trust boundary. A smaller benchmark should vary the
cost of the scrutinee separately from the size of the literals.
