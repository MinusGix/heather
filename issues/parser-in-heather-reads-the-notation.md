---
title: The parser written in Heather reads the notation that the library is written in
status: open
labels: [syntax]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`lib/k1` has a parser and an elaborator written in Heather, and `core_in_order` (`crates/k1-corpus/tests/k1_in_k1.rs`) gives it `lib/std/core/logic`, `bool`, `option`, `pair` and `result`.
It reads the older spelling. So these files, the first that a reader opens, can't get the new one, and neither can `std/data/list/core`, `list`, `std/data/store/support` and `k1/kernel/level` and `expr`, which `real_modules_elaborate_alike` reads. `scripts/respell` leaves the ten out.

One rule of `scripts/respell` at a time, on 2026-12-24:

| It reads | It refuses |
|---|---|
| `a = b` in a statement | `λ(x: A) => e`, `P ∧ Q`, `P ∨ Q`, `P ↔ Q`, `A × B`, `∃ x: A, P`, `∀ x: A, P`, `f(x)` for `f(x) = true`, `a && b`, `ℕ` |

`λ(x: A) => e` has the most uses there, then `∧`. Both are other spellings of what it reads already.

## Done when

It reads these forms, and `SECOND_READER` in `scripts/respell` is empty, or, after the pass, the ten files are in the new spelling.
