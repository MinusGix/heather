---
title: "`invert h`: recursively invert Option/Result/Bool pipelines and reflection predicates"
status: closed
labels: [tactics,elaborator,proofs,ergonomics]
area: tactics
milestone: [lang-proof-modularity,tac-general]
created: 2026-11-30
updated: 2026-12-01
---

`cases h;` ([[cases-on-hypothesis-tactic]]) already inverts a single function's
`match` tree, which is great for direct pattern-matching code. However, real
checkers and compilers (`lib/lang/ownership/checker.hthr`, `lib/native/`) rely
heavily on combinator pipelines: `Option::and_then`, `Option::map`, `Bool::then`,
`&&`, `||`, `!`, `all_bit`, `any_bit`, `member`, `same`, and helper Boolean
predicates.

Today, inverting a single hypothesis like `stmt.verdict(s) = Some(nx)` or
`s.check(x) = True` consumes 30–40% of every soundness lemma in mechanical
chains of `opt_and_then_some`, `Bool::then_some`, `Bool::and_true_parts`,
`Nat::same_sound`, `list_all_bit_mem`, `list_any_bit_false_mem`, and
`Option::some_inj`.

## Wanted

A block statement `invert h;` (or an extension of `cases h;`) that recursively
unpacks an equation hypothesis (`e = Some(x)`, `e = Ok(x)`, `e = True`,
`e = False`) into its constituent facts in context:

1. **Combinators:** `Option::and_then`, `Option::map`, `Bool::then`,
   `Result::and_then`, introducing intermediate witnesses and equations.
2. **Boolean connectives:** `(a && b) = True` splits into `a = True` and
   `b = True`; `(a || b) = False` splits both; `(!a) = True/False` flips;
   `(a || b) = True` splits into two cases (or stays as `∨` when requested).
3. **Constructors:** injects matching constructors (`Some(a) = Some(b)` → `a = b`)
   and closes clashes (`None = Some(_)`).
4. **Registered reflection/inversion lemmas:** applies registered rules for
   `same`, `all_bit`, `any_bit`, `member`, etc. (see [[bool-prop-reflection-kit]]
   and [[automation-lemma-registries]]).

## What it assumes from elsewhere

- **[[cases-on-hypothesis-tactic]]** owns stuck-call `match` splitting; `invert`
  should compose with or extend it rather than duplicating its blocker search.
- **[[bool-prop-reflection-kit]]** owns the standard `Bool`↔`Prop` reflection
  laws (`same`, `all_bit`, `any_bit`, `member`) that `invert` can read.

## Done when

Soundness lemmas over `Option::and_then` / `Bool::then` / `&&` / `all_bit`
verdicts unpack their hypotheses in one `invert hv;` line, with tests in
`lib/_tests/std/tactic/` covering nested pipelines, `Bool` connectives, clashes,
and negative controls.

## Log

- 2026-12-01: Built (2026-12-01): `invert h;` / `invert h as x, hx, …;`, a block statement (crates/elab/src/hypothesis_invert.rs, docs/tactics/goal-combinators.md `invert h`). Each step is absurd/subst at constructor equations (as `cases h`), else the first split lemma that applies to `h` (`Bool::and_true_split`, `Option::and_then_split`, `Bool::then_split`, `List::all_bit_true_split`, … in bool/option/list, each taking `h` with the rest implicit, tried by inference and a kernel check), else a guard leaf read through `f_reflects` by name. Witnesses are bound by `exists_elim`'s continuation so a later `subst` replaces them (a record `match` binds a projection). The hypothesis and Option parts are read through definitions; Boolean guard parts only by their written connective. Rewritten: function_ir_replay's `same3_sound`, `same4_sound`, `Range::inside_holds`, `Order::gives_holds`, `Facts::reads_one`/`reads_two`/`reads_apart`. Probes: lib/_tests/std/tactic/invert_tests.hthr (nested pipeline with subst, connectives, `||` cases, clash, list tests, derived equality, refusal). Left for round 2: [[invert-reads-reflection-registry]].
