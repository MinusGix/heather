---
title: A fact about `ℕ` given to a lemma about `Rat` passes the elaborator, and the kernel says "type mismatch"
status: open
labels: [elaborator,diagnostics,bug]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::word;
import std::num;

theorem t(a, b: ℕ, h: a <= b): ¬(b < a) { not_lt_of_le(_, _, h) }
```

    error: type mismatch
    theorem t(a, b: ℕ, h: a <= b): ¬(b < a) { not_lt_of_le(_, _, h) }
    ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

`not_lt_of_le` is the lemma for `Rat` (`lib/std/num/rat.hthr`), since `ℕ` has none of that name. Its two numbers are left open, and `rLe(?x, ?y)` unfolds to a `<=` on `ℕ`. So the elaborator accepts `h` for it, with a wrong term. The kernel refuses the whole theorem without saying where.

In a long proof this takes many tries to find: the message names neither the lemma nor the argument.

1. The elaborator must not accept it. It should say "`not_lt_of_le` is about `Rat`, and `h` is `a <= b` on `ℕ`".
2. When the kernel refuses a term that the elaborator made, the message should say so and name the smallest part of the source that has the wrong type.
3. `ℕ` could have lemmas of these names too. `by omega` proves this one.
