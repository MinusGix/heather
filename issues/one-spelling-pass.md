---
title: The formatter writes the agreed spelling
status: open
labels: [tooling,syntax, lost-in-cutover]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-24
---

`docs/library/surface-plan.md` has the decisions. The formatter should make
these changes:

- [ ] `|x| e` and `fun x => e` to `λ x => e`.
- [ ] `theorem t: P = proof;` to `theorem t: P { proof }`.
- [ ] `a == b` to `a = b` in a statement, and never where it is a `Bool` test.
- [ ] `let x = e` and `have h = e` to `:=`. Assignment in a loop too.
- [ ] `And<P, Q>`, `Or<P, Q>`, `Iff<P, Q>` and `Exists<A>(λ x => P)` to
  `P ∧ Q`, `P ∨ Q`, `P ↔ Q` and `∃ x: A, P`.
- [ ] `Pi(λ x: A => B)` to `(x: A) → B`.

Then goals print the same way, and the old spellings stop parsing. Of 399
`.hthr` files outside `lib/`, 367 need formatting and 18 don't parse, so
`fmt --check` should cover them, and the code in the docs, afterwards.

The pass over `lib/` happens at a moment agreed with Minus.
[The plan](../docs/library/spelling-pass.md) says which rewrites are in it, which tool does
each, and how `scripts/same-terms` shows that no file says something else. A trial on a copy
of `lib/` worked.

- 2026-12-24: `scripts/respell` is ready. On a copy of all of `lib/` it changed 1360 files, and everything checks and says the same afterwards ([numbers](../docs/library/spelling-pass.md)). It hasn't been run on `lib/` itself.
- 2026-12-24: It also writes `[x, ..xs]`, `&&`, `ℕ` and `h.symm` for `↔` now, and compares the terms of each declaration by itself. On a copy it changed 1512 files, and none of them says something else.
- 2026-12-25: It also gives calls their `()` and takes away that of proofs, fields and values: 471 files of a copy, and none of them says something else. The full test suite ran on a converted copy, and found five more files that the parser in `lib/k1` reads. The script leaves them out now.

## From the audit of 2026-12-24

- The printer (`crates/elab-v2-arena/src/print.rs`) writes `Unit`, `Empty`, `==`, `->` and `|x| x`. A goal says `(p -> Empty) ∨ f == f` for `(p → ⊥) ∨ f = f`.
