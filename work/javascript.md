---
title: Prove JavaScript rewrites from the language specification
reviewed: 2026-12-29
---
## Done when
A reader can take a real ECMA-262 rule through regeneration, correct a bad step without editing generated code, and prove a law that accounts for both results and side effects.

## Evidence
The example imports 28 algorithms, generates an expression interpreter and proves exactly when `x || y` can be replaced by `x ?? y` once the left side succeeds. A zero on the left and a throwing getter on the right distinguish them. The importer derives the congruence proofs and traversal for all nine read-only operators. A simplifier applies five local rewrites throughout the tree and returns a proof for every value context. A deliberately broken rule checked together with its traversal, failed a client proof, and passed the same proof with a local correction. No correction is active for the published edition.

The importer translates `&&=`, `||=` and `??=` with the branch for named evaluation. The write consumes the location returned by the read. `ShortCircuit::write_back_iff` characterizes an unconditional store of the selected value. `ValueRewrite::in_assignment` applies a certified simplification to the ordinary right operand.

The four generated object rules handle own properties, delegation to a prototype and accessor calls. `scripts/ecma-import/review.py` compared the release with draft `db75a09a` and the 2025 edition at `84b38ad8`. Eleven and twelve selected clauses changed respectively. Heather proved agreement of all 28 translated functions in each comparison. The 2025 `??` proof compares runs because the branches changed order. Changing the argument to a setter failed the comparison.

`ObjectHeap::get_find` and `set_find` relate the generated rules to first-descriptor search on arbitrary finite ordinary prototype chains. A successful data write is readable on the receiver. All other property cells are unchanged. `DataChange::frozen` explains the different outcomes of redefining and assigning a frozen NaN.

## Remaining
The reader covers selected forms. A concrete store for ordinary objects now exists. Connecting it to logical assignment still needs the Reference Record. There is no JavaScript parser, coercive equality or model of divergence. A source parser still has to account for the prose it leaves unresolved.

## Resume
Use `--plan GetValue` to explore concrete reference reads. Start with ordinary properties, prove the projection to the current read action, then make `base().p ??= rhs()` keep the original reference, including when the getter or setter throws. For automatic import, give the tests and calls in `Step` their own types and carry the source span with each one.

## Handoff
[The design and feature list](../docs/library/javascript-design.md) include the pins and checks. Run `scripts/ecma-import/translate.py --show '??'` and check `examples/javascript/observations.hthr`. The optional Node comparison checks 2,432 equations. Test262 adds 172 value-level checks of `Object.is` across both modes. Node runs the harness. Both Rust kernels and the checker in Lean accepted the model and these equations.

ESMeta 0.7.3 matched all 28 bodies and all twelve grammar targets. The sixteen operation signatures and step trees agree after interpreting four sentences of prose. Heather proved agreement with a second translation from the JSON trees of all twelve Evaluation algorithms. The call audit checks 99 sites. See [[generated-equality-with-a-proof-field]] and [[rw-misses-a-nested-call-in-a-projection]] for the two proof-writing limitations.

Both Rust kernels and the checker in Lean accepted the combined model, 2,604 equations, nine ESMeta proofs and 21 draft comparisons on the `318cda327` base and again with the library at `48f9dc492` after the bit vector changes.
