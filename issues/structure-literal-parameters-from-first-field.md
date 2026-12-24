---
title: A structure literal takes its parameters from the first field and not from the expected type
status: open
labels: [elaborator,structures,inference]
area: language
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::core;

struct State { a: ℕ, b: List<ℕ> }

struct Good(s: State) {
    small: s.a <= 3,
    every: ∀ x: ℕ, Mem(x, s.b) → x <= 3,
}

theorem without_b(s: State, h: Good(s)): Good(s with { b = Nil }) {
    Good { small: h.small, every: λ x m => match m {} }
}
```

This is refused at `match m {}`: `m` is said to be `Mem(x, s.b)` and not `Mem(x, Nil)`. The type of `h.small` is `s.a <= 3`, so the parameter of `Good` becomes `s`,
although the theorem says that it is `s with { b = Nil }`. Then every other field has the wrong type, and the message is about one of those. A `have` with the type written out changes nothing.

It checks with `small: (h.small: s.a <= 3)`, with `small: by omega`, with a block, or with the other field first. With more fields these don't always help. What always does is to write the constructor and
name the parameter: `Good::mk(s := s with { b = Nil }, small := h.small, …)`. [regalloc.hthr](../lib/std/sys/regalloc.hthr) (`right_evict`) has that.

This is the usual form of a proof that a step keeps an invariant: most fields are those of the old state.

## Done when

`without_b` checks as written: if the expected type of a structure literal is known, its parameters come from there.
