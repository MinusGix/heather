---
title: Let Grind handle proofs with lots of cases
reviewed: 2026-12-23
milestone: tac-general
---
## Done when
You can give Grind a proof with several interacting choices and let it work through the cases. Small proofs stay quick too.

## Evidence
Today's `grind` proves equations by congruence, splits on cases it finds and instantiates lemmas that you name. The solver for many interacting choices is in the library as `lib/std/tactic/sat`, with watched clauses and learning. `bv_decide` uses a checked trace of the same kind. `grind` itself doesn't call it.

## Remaining
Try a library proof with several genuine choices. Find out whether `grind` gets lost, and whether handing the choices to the clause solver helps. Keep small proofs as quick as they are.

## Resume
Port the old proof about peeling an XOR filter to `lib/std/data/hash/xor_filter.hthr` as the case with one choice, and find a second one with three or more. `scripts/perf why NAME` shows where the time goes. Then compare with the same goal stated for `lib/std/tactic/sat/cdcl_watch.hthr`.

## Handoff
See [[grind-port]], `crates/k1-tactics/src/grind.rs` and `docs/tactics/grind-design.md`. §§15 and 16 of `docs/library/annotated-union-find-design.md` describe the old replay, whose files were `lib/std/tactic/cdcl_grind.hthr` and `cdcl_replay_sound.hthr` in the tag `legacy-final-2026-12`.
