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

**Decided on 2026-12-24:** `h.symm` and `h.trans(g)`, for `=` and for `≈`. Without `()`, since a proof has none.

```heather
trans(_, _, _, sym(_, _, h), g)      K.trans(K.symm(h), g)      // today, for `=` and for `≈`
h.symm.trans(g)                      h.symm.trans(g)            // then
```

What it takes, from reading the code (nothing is built):

- For `=`: an equation has no name that a method could belong to. The table in `crates/elab-v2-arena/src/surface.rs` that sends `ℕ` to `Nat` and a proposition in
  bars to `Squash` gets a line that sends an equation to `Eq`. `before_dot` in `methods.rs` has to accept an equation too: now what is before the dot needs a type with a name. The library
  gets `Eq::symm` and `Eq::trans`.
- For `h: a ≈ b`: `no_method` in `crates/elab-v2-arena/src/methods.rs` finds the law already, and only says so: "It is a law of the class: `K.symm(h)`". It has to use it.
- `sym`, `flip`, `data_sym`, `trans`, `chain` and `data_trans` go, with `rename`. About 4,270 uses in `lib/std`.

Still to be named: `cong` and `absurd`.

- `cong(f, h)` and `absurd(h, k)` in one file of `std::core`, and the forms with the points written go, with `cong_fn`.
- A constructor as the function: `cong_fn(Succ, h)` says "`Succ` takes 1 argument, got 0"
  ([[messages-that-dont-say-what-is-wrong]]).

Most proofs need none of these: `rw(h); g` changes the goal, and `ground` finds contradictions. That a constructor is
injective is proved by `by ground` or `by omega`.

## Done when

`h.symm`, `h.trans(g)` and `cong(f, h)` check with only `import std::core;`, for `=` and, but for `cong`, for `≈`. The library has one name for each step.

The text before the move to K1: `git show legacy-final-2026-12:issues/special-forms-as-declarations.md`.

## From merged issues

- [[equality-orientation-ergonomics]]: Question 408 in `docs/questions.md`. A step further: where `b = a` is expected and `h: a = b` is given, the checker could turn it round by itself. Today that is a type mismatch, and `by grind` proves it. Only if the given direction does not fit and the other one does, and never silently inside `J`, where the direction means something.

## Log

- 2026-12-24: Minus agreed again on 2026-12-24 that only `h.symm` and `h.trans(g)` stay. How the eleven names of today get there is in [the spelling pass](../docs/library/spelling-pass.md#one-name-for-turning-and-joining-equations).
