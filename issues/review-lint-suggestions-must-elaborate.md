---
title: Review lints j-rewrite and redundant-cong-fn suggest replacements that fail to elaborate
status: open
labels: [lint,tooling]
area: infrastructure
created: 2026-12-13
updated: 2026-12-13
---

The review lints `j-rewrite` and `redundant-cong-fn` fire on proofs whose suggested replacement does not elaborate, so following them breaks a working proof.

Seen in `scripts/hol-import/heather/x86_sim_runs.hthr` (`SqAgree::respects`):

- `cong_fn(λ (state: MachineState<Mh>) => state.flags, same)` is flagged as redundant, but `cong(same)` fails: "cannot generalize: the goal's two sides agree down through …". The goal is a `Flags::erase` equation on two record projections, so anti-unification finds no single hole.
- `j(memory, λ m _ => sq_code_agrees(ops, access, m, s), agree.code)` (and the matching `reads` field) is flagged as a non-dependent `j` that could be `rewrite(memory, agree.code)`. But `rewrite` fails: it searches the goal after the `fn … → Type` alias `sq_code_agrees` has unfolded to a Π-type, where the memory term no longer appears as written.

## Done when

`j-rewrite` and `redundant-cong-fn` fire only where the suggested replacement elaborates. Either the lint checks the replacement before reporting it, or it skips the shapes above: a motive that is a predicate alias, or a goal whose two sides differ in more than one place. A regression probe holds both shapes.
