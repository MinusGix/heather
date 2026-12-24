---
title: "`rw` misses an occurrence under `<` if the term has a list in brackets"
status: open
labels: [tactics,rw]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

import std::data::list::list;
    theorem t(f: ℕ → ℕ → ℕ, x: ℕ, xs: List<ℕ>, a, c: ℕ, s: foldl([x, ..xs], f, a) = foldl(xs, f, a), h: foldl(xs, f, a) = c ∨ foldl(xs, f, a) < c):
        foldl([x, ..xs], f, a) = c ∨ foldl([x, ..xs], f, a) < c
    { rw(s); h }

    error: type mismatch
    expected: foldl(xs, f, a) == c ∨ foldl(Cons(x, xs), f, a) < c
       found: foldl(xs, f, a) == c ∨ foldl(xs, f, a) < c

`rw(s)` changes the first occurrence and leaves the second one, without a word. With `f(a)` in place of `foldl([x, ..xs], f, a)` both are changed. The message prints the
second one as `Cons(x, xs)` and not as `[x, ..xs]`, so the two are probably different terms inside, for example in how they name the type of the elements.

Found in `lib/std/graph/dominator_tree.hthr`, theorem `steps`.

## Done when

`t` checks, and `rw` says so if it leaves an occurrence that is equal by computation.
