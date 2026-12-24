---
title: Export proofs to Lean and Rocq, so that others can check them
status: open
labels: [translation, metatheory, design, lost-in-cutover]
area: heather-in-lean-coq
milestone: [export-fragment]
created: 2026-10-20
updated: 2026-12-24
---

Proofs written in Heather should be checkable by Lean or Rocq, so that somebody who doesn't trust our kernels can still trust a theorem. The previous toolchain could do this for nearly the whole library. Today there is no export of any kind.

What it reached: Lean's kernel accepted 3,833 of 3,921 bindings of the library, sent as kernel terms with their sharing. Rocq accepted the Nat and List part. The exporter was `crates/export` with preludes for both targets (`git show legacy-final-2026-12:crates/export/src/lib.rs`, and `prelude/Import.lean`, `prelude/Hx.v` beside it). `scripts/export-recheck` is still here and drives code that is gone.

## Why it should be easier now

- K1 declares data types by name, as Lean and Rocq do. The old exporter spent much of its work on turning encoded trees back into inductive types.
- There are no code layers. `heather replay` already reads a library as a list of closed declarations for the small kernel, and an exporter can start from the same list.

## What to reuse

About 3,300 lines in `crates/export/src`: `share.rs` for the table of nodes, `wf.rs` for recursion. Five preludes, among them `HxKernel.lean`, which hands terms straight to Lean's kernel. `tests/library_sweep.rs` and `library_wide.rs` say what was exported and what was refused.

## Decided

Lean first, then Rocq. Exported names carry their module. An export needn't match Heather feature for feature (Minus, 2026-10-21).

## What needs an answer

- **Coinductive types.** Lean's kernel has none, and Rocq's come with a guard check. Either build them in the prelude as limits of finite approximations, as mathlib does, where the computation rule may hold only as an equation, or export only a bounded depth. First find out which proofs in `lib/std/codata` need the rule by computation.
- **Irrelevant types** (`SEq`, `SEmpty`, `Squash`). Both targets needed every term at such a type written out in full. The old exporter printed one fixed element at a closed type of this kind. Open types that become one later were left over.
- **Rocq** has no η for the unit type, and unary numbers there are too large for literals.
- **Sharing.** Print a table of nodes and load it through the target's kernel. As text, terms grow exponentially.
- **Words and large numbers.** Our kernels add and multiply them fast. In the target the same proof may be out of reach.

Design: `docs/library/export-fragment-design.md`, written for the old kernel. The next step after this is [[export-ndjson-third-party-kernels]], and the theorem about it is [[export-checks-theorem]].

## Done when

A command writes the declarations that a named theorem needs, and Lean's kernel accepts the Nat and List library, with a list of what is refused in the rest and why.

The text before the move to K1: `git show legacy-final-2026-12:issues/heather-proof-export.md`.

## From merged issues

- [[export-typed-translation]]: Lean was picky about form: printing with few parentheses mattered for its speed, names carried their module, and replacing an irrelevant type itself by `Unit` broke terms whose type reached it only by unfolding. So keep the types as written and replace only the terms.
