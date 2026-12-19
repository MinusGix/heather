---
title: Conversion completeness: transitivity self-check on real queries, and a statement for K0
status: open
labels: [kernel,conversion,metatheory,testing]
area: kernel
created: 2026-12-17
updated: 2026-12-17
---

`docs/surveys/rocq4all-survey.md` §3.1. Rocq4All's argument for a
completeness theorem is a history: Lean's definitional equality was not
transitive, so its kernel and con-leche rejected valid proofs, and a
machine-checked consistency proof of con-leche could not see it. A
soundness or consistency result constrains what a checker accepts and says
nothing about what it rejects.

Heather has no completeness statement for either kernel. `checkEnv_sound`
(K0) is one-directional. For Ψ, `tests/conv_properties.rs`,
`conv_pair_properties.rs` and `conv_differential.rs` test reflexivity,
conversion with a weak head normal form, perturbed positives, "fuel never
flips a verdict" and agreement with `oracle::conv_term`, over *generated*
terms.

Where conversion could be incomplete by construction: fuel turned into a
refusal at the gate; cheap-route-first heuristics (`eta_before_unfolding`,
the lazy-δ meet, head comparison before unfolding) if one ever answers "not
convertible" instead of falling through; irrelevance arms that fire on a
type computed differently at two call sites
([[conversion-proof-compared-at-computed-type]]); restricted β such as `Wf`
at an open tag.

## Proposed

1. **A transitivity and symmetry self-check over the library's own
   queries.** During a sweep, sample accepted root queries `(a, b)` at
   `(type, scope)`; when `(a, b)` and `(b, c)` were both accepted at the
   same type and scope, ask `(a, c)`, and ask `(b, a)` for every sample.
   Anything but "convertible" (or `OutOfFuel`, counted apart) is a
   counterexample in terms somebody wrote. A slow self-check in the style
   of `crates/kernel/src/checks.rs`, on in `--long`.
2. **Heuristics never refuse.** Audit each early route in `conv.rs` for
   the property "a failed attempt falls through to the reference path", and
   state it beside the code. A differential test that disables each
   heuristic and compares verdicts would hold it.
3. **State completeness for K0.** Relative to `Declarative.lean`:
   declaratively convertible, and enough fuel, implies `conv` accepts.
   Rocq4All's split says what it needs: normalisation, which K0's soundness
   does not use. Either prove it in Lean for the bounded hierarchy or carry
   it as one named hypothesis; even the conditional theorem rules out a
   non-transitive `conv`.
4. **Mark "decided" in the ledger.** `docs/kernel/type-theory-ledger.md`
   says which rules are proved and where. Add whether the algorithm is
   known to decide each conversion rule, so "sound" and "complete" are not
   read as one word.

Not for the thread that is changing the kernel now to absorb: item 1 is a
test addition, items 3 and 4 touch `k0_lean` and docs only.

Related, from the same survey: [[kernel-reference-conversion-mode]] (the reference path a refusal has to come from), [[kernel-statement-review-ledger]].

## Log
