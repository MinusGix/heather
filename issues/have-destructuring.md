---
title: "`have` without a type, and with every pattern that `let` takes"
status: open
labels: [language, proofs, ergonomics, lost-in-cutover]
area: language
milestone: [lang-proof-modularity]
created: 2026-12-08
updated: 2026-12-24
---

Results come in parts: a witness and three facts, a pair, a record. Taking them apart should work the same everywhere.

| Written | Today |
|---|---|
| `have ⟨x, p, q⟩ := lemma(…);` | works, and checks the call once |
| `let ⟨a, b⟩ := e;`, `let (a, b) := e;` | works |
| `have h := lemma(…);` | "expected typed `have` requires `: T`, found `:=`" |
| `have (a, b) := e;` | refused |
| `have { fst, snd } := e;`, `let { x, y } := e;` | refused ([[named-and-partial-patterns]] has the same for `match`) |

**`have h := e` without a type** is the one that costs most. The type is known from `e`, and the old library left it out nearly always. `let h := e;` works today, but then `h` is unfolded wherever it is used, so a big proof is copied.

Names for the parts of a result, `→ (lo: Nat, hi: Nat)`, are in [[return-tuple-follow-ups]].

`have ⟨a, b, c⟩ := e;` came on 2026-12-23. `Bracket::cut` in `lib/std/analysis/closed_interval.hthr` is the first use: the small kernel went from 358 to 84 million steps for it.

## Done when

Every line of the table checks, and the part of a value that is taken apart is checked once however many parts are used.

The text before the move to K1: `git show legacy-final-2026-12:issues/have-destructuring.md`.
