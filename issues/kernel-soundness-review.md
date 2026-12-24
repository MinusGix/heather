---
title: Review both K1 kernels for ways to accept something false
status: open
labels: [kernel, soundness, lost-in-cutover]
area: kernel
created: 2026-12-07
updated: 2026-12-24
---

Look for a way to make a kernel accept something false: a closed proof of `Empty`, or a judgment that isn't what it says. Asked for by Minus on 2026-12-07 for the old kernel. K1 has two kernels, `crates/k1` (small) and `crates/k1-arena` (fast), and both need the same review.

A review is under way on the branch `claude/nice-einstein-bw01bs`, not on master on 2026-12-24. It runs random terms and declarations through both kernels, tries each rule and its misuses, and has scripts that measure which rules the tests reach and which mutations they catch. It has already fixed defects in both kernels, for example a slot in the fast one that was overwritten while later ones referred to it.

## The method that found things

Take one shortcut at a time: a table of remembered results, a skipped premise, a fast operation. Write down what must be true for it to be sound. Then build by hand the term where that is false. Every defect in the old kernel was a shortcut whose reason was true in the usual case and unstated about the rest:

- Remembered comparisons had a key without the scope. Two function bodies that shared a node gave a closed element of `Empty`.
- A λ took its domain from the expected type without checking it, and that proved `0 = 1`.
- The fast path for words numbered the values of a dependent state in the wrong order, and `Refl` proved a false equation between bits.
- One rule inferred a type under one binder too many. No verdict depended on it.

None of these came with a program that a user could write. Terms built by hand matter, because the claim is about everything that the kernel accepts.

## For K1

- **Say why each key is enough.** For every table and every comparison by address in `crates/k1-arena`: one sentence beside the code, "this key is enough because …", and the test that fails without it. Any two proofs of `Unit` or `Squash(A)` are equal, so a table of equal terms is only sound if its key also settles the type.
  One to start with: `decided` in `crates/k1-arena/src/judge.rs` (`same_term`) keeps a verdict under the
  spelling of the two terms, without their type. It seems to be enough because every variable has a number of its own
  and so one type. The comment doesn't say so and no test tries it: compare a pair at `Unit` or `Squash(A)` first, then the same
  pair at `Nat` in one declaration, and want `0 = 1` and `Empty` refused. Neither master nor the branch has it.
- **Only a "yes" may be remembered** beyond the place where it was found.
- **The table that looks like the old bug is sound.** `same_term` in `crates/k1-arena/src/judge.rs` remembers equal terms by how they are written, without their type. That is enough in K1: a variable has a number that is used once, and a λ, a pair and `Squash::mk` name their type, so one way of writing has one type. Checked on 2026-12-24 with the old counterexample (`x 0` against `x 1`, at `Unit` in one branch and at `Nat` in the other), 15 more terms made by hand and 2,300 at random, through both kernels. All verdicts agreed, and nothing false was accepted. The branch has a test for it, `equal_at_one_type_and_not_at_another` in `crates/k1-arena/tests/rules.rs`. It has to reach master, because the argument breaks as soon as a term is stored without its type.
- **Fast operations** are checked against their equations when a function is declared. Try functions that satisfy the equations only on some values.
- **Checks of the shortcuts while testing.** In a debug build the old kernel could do the work again that a shortcut had saved, always or once in 16 times, and compare (`git show legacy-final-2026-12:crates/kernel/src/checks.rs`). Today only separate tests compare the fast kernel with the small one.
- The old suite had a fuzzer over whole programs and a comparison of the evaluator with one-step computation. See what of it still has no counterpart (`git show legacy-final-2026-12:crates/kernel/tests/conv_differential.rs`).

What the old tests in `crates/kernel/tests` had, against the branch:

| Old test | The branch |
| --- | --- |
| A verdict never flips when there are fewer steps (`fuel_never_flips_a_verdict`) | `limits.rs` sweeps the steps for calls. Not for the fast paths in `fast.rs` and `words.rs`. |
| Deep terms on a small stack (`deep_terms.rs`) | Done for every form (`depth.rs`). |
| Terms changed at random stay equal, and damaged ones differ (`conv_pair_properties.rs`) | Done (`agree.rs`). |
| Laws of substitution (`subst_laws.rs`), and evaluation keeps the type (`conv_properties.rs`) | Missing. |
| The four tests of `conv_memo_scopes.rs` | The scopes are done for types (`rules.rs`), not for comparisons. |

## Done when

The branch is on master, each table and fast path of `crates/k1-arena` has its sentence and its test, and `docs/trust-base.md` says what was reviewed and when.

The text before the move to K1: `git show legacy-final-2026-12:issues/kernel-soundness-review.md`.

## From merged issues

- [[kernel-reference-conversion-mode]]: What is left of it is the sentence for each key. Rocq4All proves its fast paths against a reference comparison and publishes both programs, the proved one and the fast one, with labels that say which is which (`docs/surveys/rocq4all-survey.md` §3.2 and §3.4).
