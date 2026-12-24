---
title: One short name each for sym, trans, cong and absurd
status: open
labels: [frontend,elaboration,design]
area: language
created: 2026-07-27
updated: 2026-12-24
milestone: [none]
---

Four small steps with equations come up in every proof: turn one round, join two, apply a function to both sides, and use a
contradiction. They used to be built into the elaborator. Now they are ordinary theorems, which is what this
issue asked for. But they are spread over several files, some twice, with different arguments:

| Step | With the points written | Points found |
|---|---|---|
| `a = b` to `b = a` | `sym(a, b, h)` in `std::num::sub_repr` | `flip(h)` in `std::core::loop` |
| `a = b`, `b = c` to `a = c` | `trans(a, b, c, h, g)`, same file | `chain(h, g)`, same file |
| `a = b` to `f(a) = f(b)` | `cong(f, a, b, h)` in `std::data::store::support` | `cong_fn(f, h)` in `std::data::list::list` |
| `P` and `¬P` to anything | | `absurd_of(p, np)` in `std::core::logic` |

Everybody who knows another prover tries `sym(h)`, `trans(h, g)` and `cong(f, h)`, and gets "type mismatch".

- Give the short forms these names, in one file of `std::core`: `sym(h)`, `trans(h, g)`, `cong(f, h)`, `absurd(h, k)`.
- Remove the forms with the points written, and `flip`, `chain` and `cong_fn`.
- `h.sym`, `h.trans(g)` as methods of an equation, when method calls look at the statement as it is written
  ([[method-calls-on-propositions]]).
- A constructor as the function: `cong_fn(Succ, h)` says "`Succ` takes 1 argument, got 0"
  ([[messages-that-dont-say-what-is-wrong]]).

Most proofs need none of these: `rw(h); g` changes the goal, and `ground` finds contradictions. That a constructor is
injective is proved by `by ground` or `by omega`.

## Done when

The three calls check with only `import std::core;`, and the library has one name for each step.

The text before the move to K1: `git show legacy-final-2026-12:issues/special-forms-as-declarations.md`.

## From merged issues

- [[equality-orientation-ergonomics]]: A step further: where `b = a` is expected and `h: a = b` is given, the checker could turn it round by itself. Today that is a type mismatch, and `by grind` proves it. Only if the given direction does not fit and the other one does, and never silently inside `J`, where the direction means something.
