---
title: Let kernels written by other people check our proofs
status: open
labels: [translation, tooling, design, lost-in-cutover]
area: heather-in-lean-coq
milestone: [export-fragment]
created: 2026-12-17
updated: 2026-12-24
---

Once proofs export to Lean ([[heather-proof-export]]), kernels written by other people can check them too. Lean writes any closed environment in one line-based format (lean4export, Lean 4.35 or later), and Rocq4All, nanoda, con-leche and Lean4Lean read it.

This worked in the old toolchain, for what the exporter covered. On 2026-12-17 Rocq4All's checker, which is proved correct in Rocq, accepted two of our three files: the Nat fragment and the library sweep. It gave no verdict on the third, the model of the old kernel, within an hour. Its fast version and nanoda accepted all three. The setup is in `docs/surveys/rocq4all-survey.md` §4, and the Lean side is `git show legacy-final-2026-12:crates/export/prelude/Ndjson.lean`.

What such an acceptance says: the translated statements are theorems of Lean's theory. Our kernels don't have to be trusted for it, but the translation of the statements does.

## Wanted

1. Export from named theorems with what they need, not from test programs.
2. A table of file, checker with version, and verdict. A disagreement between two of them is worth reporting to their authors.
3. For each theorem that we advertise, the exported Lean statement printed beside ours, for a person to compare. It is the one thing that every checker takes on trust.
4. Rocq4All's theorem assumes that a file is "admissible" (`LeanAdmissible.v` there). Its checker said so for the two files.
5. A build of the proved checker that also checks its proofs. Ours skipped most of them.

## Done when

One command sends a named theorem to two independent kernels and prints both verdicts and the statement.

The text before the move to K1: `git show legacy-final-2026-12:issues/export-ndjson-third-party-kernels.md`.
