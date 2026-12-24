---
title: The shapes that come back in the ownership proofs, and what tactics still miss
status: open
labels: [tactics,proofs,ergonomics]
area: tactics
milestone: [tac-general]
created: 2026-12-24
updated: 2026-12-24
---

The ownership sketch (`examples/compiler-sketch/references`) has about 16,700 lines of proofs in 1,490 theorems, nearly all written as plain terms. Minus asked whether the proofs have common patterns that a tactic could solve. I counted the shapes that come back most often, and then wrote real theorems from the sketch again with the tactics of today.

**Most of it needs no new tactic.** The sketch should use the ones that exist. Four small things are missing.

## The shapes

| Shape | How often | With today's tactics |
| --- | ---: | --- |
| Carry a fact over an equation: `along(P, flip(e), h)`, `chain(mapped(f, e), …)` | `along` 1,359, `mapped` 1,063, `chain` 1,609 | `rw(e)`, `rw(-e) in h` |
| Split on a test, then say which way `on_side` goes, then refute the other way | `told_bool` 85, lemmas on `on_side` 328, `impossible_tf` and `_ft` 244 | `match h: b { … }`, and `by ground(h)` for what can't be |
| Take `&&` and `\|\|` on `Bool` apart, or build them | about 650 | `by ground(h, Bool::and)`, if the goal is one of the parts |
| A lemma of one line for one fact about numbers | 142 | `by omega` where it is needed, also as an argument |
| Build a struct of facts again, where most fields stay | 11 times `World::mk` with 12 fields, and about 50 others | nothing yet, see below |

Three theorems, written again and checked (size of the proof in characters):

| Theorem | Before | After |
| --- | ---: | ---: |
| `same_inner`: two searches through a list agree | 1,052 | 383 |
| `elsewhere_right`: what a test on all names says of one | 688 | 450 |
| `le_kind_more`: a table with 27 cases | 245 | 56 |

`same_inner` had a helper function `go` that takes the scrutinee as an argument. There are 111 of those. With `rw`, the goal is a `match` on the thing itself, and `match strip(…) { … }` goes on from there.

## What is missing

1. **`by rw(h)` doesn't compute at the end.** What was left was `(match Some(rest) { None => …, Some(v) => … })` on both sides, equal by computing. `rw(h); Refl()` proves it, `by rw(h)` says "left residual". It could try `Refl()` before it gives up.
2. **`rw` doesn't look through definitions to a field.** `u: what(k, p).use_(x) == true` is by computing a fact about `number(k, name_there(…))`. To rewrite there I had to name each function on the way: `rw(what) in u; rw(facts) in u; rw(renamed) in u;`. Wanted: one step that computes a field of a struct that a function builds, or a message that says which name to unfold next.
3. **A struct of facts at another state.** [[record-update-indexed-records]] is the issue. `world_weaker` changes 6 of the 12 fields of `World`, and must write all 12, by position.
4. **Naming the parts of a `Bool` conjunction.** `by ground` proves a goal that is one of the parts. To use a part in the middle of a proof, one still writes `and_parts_(_, _, (and_parts_(_, _, h)).fst).snd`. Wanted: `let ⟨a, b, c⟩ := h;` for `h: (x && (y && z)) == true`.

## What to do with the sketch

Its proofs don't have to be written again for their own sake. When they move to `lib/native/owning`, they should be written with these tactics. I haven't measured what that does to the time to check them.
