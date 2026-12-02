---
title: A named case split hands its arms the goal unfolded past its relation
status: closed
labels: [elaboration,proofs,relations]
area: language
created: 2026-11-11
updated: 2026-12-02
---

In `Regex::deriv_simp_same` (`lib/std/text/regex/regex_dfa.hthr`) the goal
of the `Seq(a, b)` arm is `Seq(a, b).deriv_simp(c) ≈ Seq(a, b).deriv(c)`,
and `deriv_simp` at `Seq` is a match on `a.nullable()`. The proof splits on
it, `match ha: a.nullable() { True => …, False => … }`, and each arm's goal
arrives as

    (x: List<Nat>) -> Iff<…>

that is, `≈` (`Regex::Same`) unfolded to its definition, with the stuck
match somewhere inside. The split found its scrutinee by reducing the goal
and kept the reduct. A tactic that reads the goal as `R(l, r)` (`simp_only`,
`rewrite` along `≈`, `rel_cong`) sees no relation there, so each arm
restates the goal in a one-step `calc`:

    True => calc {
        Regex::alt(Regex::seq(a.deriv_simp(c), b), b.deriv_simp(c))
            ≈ Alt(Seq(a.deriv(c), b), b.deriv(c)) := simp_only(…),
    },

Wanted: the split's arms get the goal as written with only the scrutinee's
match computed, `Regex::alt(Regex::seq(a.deriv_simp(c), b), b.deriv_simp(c))
≈ Seq(a, b).deriv(c)`: reduce inside the arguments of the goal's head
(`goal_combinators::simplify_goal` does this for a `split_all`) before
reducing the head itself. An inference change: the whole library
re-elaborates before it merges (CLAUDE.md).

Done when the two arms of `deriv_simp_same` are bare `simp_only(…)` calls.

## Log

- 2026-12-02: The arms of `Regex::deriv_simp_same`'s `Seq` split are bare `simp_only(…)` calls. Motive synthesis gained a rung (`abstract_in_arguments`, crates/elab/src/matching.rs; design doc §4.3): where the head-reducing rungs specialise a goal that is a definition applied to arguments, the arguments are reduced instead (a recursive call at a constructor with its recursive calls spelled as calls) and the head kept, declined when the motive is still stuck on the scrutinee below its binders. `rel_cong` retries with the goal's constructor cases computed when the goal as written does not explain the step. `Nat::divmod_step_spec`'s explicit motive became redundant and went. Verified by plain `scripts/test` (whole-library re-elaboration): 4158 passed, 1 failed, the failure `native_linked`'s export gate killed under load (passes alone; [[native-linked-gate-fails-under-load]]).
