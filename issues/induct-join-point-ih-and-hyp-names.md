---
title: induct: preserve ih across join-point lets and stabilize loop hypothesis names
status: closed
labels: [elab,loops,function-induction]
area: tactics
created: 2026-12-06
updated: 2026-12-06
---

Proving the `owned fn` loops in `lib/std/data/swiss_table.hthr`
(`swiss_scan_group`, `swiss_find_slot`, `swiss_probe_insert`) surfaced two
ergonomic/correctness cliffs in `induct`:

1. **`inline_expr` drops `ih` after join-point `let`s (`crates/elab/src/function_induction.rs:427`).**
   When an `owned fn` loop uses a flag variable (`while done == 0 && 0 < rem`)
   without `break;`, the lowered `::run` tail-call sits after a join-point
   `let` that merges the `if` arms. `inline_expr` loses track of the recursive
   call through that join-point `let` and silently drops the induction
   hypothesis `ih` from the branch. Working around this required rewriting the
   loops to use `break;` — which in turn triggered state-word doubling in
   `bytes_level` ([[bytes-level-loop-exits]]).
2. **Hypothesis numbering skips unpredictably across `let`s in `owned fn` loops.**
   Inside `induct f::run(...)`, the condition hypotheses are named `h`, `h3`,
   `h4`, `h5`, `h6`, ... with gaps for intervening `let` bindings in the loop
   body. Adding or removing a single `let` inside an `owned fn` loop shifts
   every hypothesis name in its proof (and there is no built-in `assumption`
   tactic to avoid hard-coding `h3`/`h4`), forcing users to probe with `?`
   after every edit.

## Done when

- `induct` over a flag-loop `owned fn::run` whose tail call follows a
  join-point `let` keeps `ih` in scope (tested on a regression mirroring
  `while done == 0 && step < n { if cond { done := 1; } else { step := step + 1; } }`).
- Condition hypotheses introduced by `induct` either number consecutively
  without skipping for pure `let`s, or can be named explicitly in arm
  patterns / solved cleanly without fragile `hN` indices.

## Log

- 2026-12-06: 2026-12-06: Resolved. (1) The join-point `ih` loss did not reproduce on master with the flag-loop shapes from swiss_table (`while done == 0 && step < n`, `if` joining one or both arms, three conjuncts). The case builder was hardened anyway: a recursive call's argument is read as mentioning a bound name through `measure::mentions_context` (which sees through the `let`s a join point inlines) rather than a syntactic `expr_mentions`. (2) Names: an arm's hypotheses are `h`, `h2`, `h3`, … in the order the arm binds them. The old count skipped a name whenever *any* parameter's type mentioned it after substitution, and a body `let` read twice (inlined as a shared `let` that binds its own names) made every `hN` look taken, so the arm fell back to the equations' numbering past every test of the body. Now a name is taken only by a binder, a declaration parameter, a written name, or a parameter that is actually read or bound under that name (`reads_or_binds`), and the loop's private `__while_hN` condition names count as generated, so they renumber too. Renames go through a placeholder so `h2 → h` and `h → h2` in one arm do not capture each other. `lib/std/data/swiss_table.hthr`'s two `induct` proofs moved from `h3`/`h4`/`h5`/`h6` to `h2`/`h3`. Regressions: `lib/_tests/std/tactic/induct_owned_loop_tests.hthr` (flag loops keeping `ih`, `let`s between tests, a loop whose parameter is itself called `h2`, a three-conjunct `while`), each hypothesis read at its written type.
