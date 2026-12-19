---
title: Let Grind handle proofs with lots of cases
reviewed: 2026-12-17
milestone: tac-general
---
## Done when
You can give Grind a proof with several interacting choices and let it work through the cases. Small proofs stay quick too.

## Evidence
Grind can already replay a proof about peeling an XOR filter. That example has just one choice to split on. On small proofs, looking through a list can still be faster than keeping an index up to date.

## Remaining
Try a library proof with several genuine choices. Check that the faster way of finding the next step never loses one, and measure whether it saves time on that proof.

## Resume
Profile a multi-disjunction caller in `lib/std/tactic/cdcl_grind.hthr`. Prove dynamic update and tie-breaking invariants against the list scheduler in `lib/std/tactic/cdcl_replay_sound.hthr`. Compare wall time and evaluator steps.

## Handoff
See §§15–16 of `docs/library/annotated-union-find-design.md` and `perf/bench/cdcl-replay.md`. Keep the XOR case and small list baseline for comparison.
