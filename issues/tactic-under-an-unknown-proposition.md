---
title: A tactic with its type beside it runs out of steps where the proposition is still open
status: open
labels: [elaborator,tactics,diagnostics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A tactic with its type written beside it runs out of steps if it is an argument for a proposition that is still open:

```heather
import std::core; import std::num;

fn choose<P>(inst d: Decide<P>, h: P) → ℕ { 1 }
theorem a(x, y: ℕ, h: y < x): choose(h) = 1 { Refl() }                      // checks
theorem b(x, y: ℕ, h: y < x): choose((by omega: y < x)) = 1 { Refl() }
```

    error: elaboration exceeded its limit (fuel). Split the declaration into smaller steps

The type `y < x` is there, so `P` could be solved from it before `omega` starts. The case that one meets is choosing the branch of an `if`:

```heather
theorem c(x, y: ℕ, h: y < x): (if y < x { 1 } else { 2 }) = 1 { Condition::taken((by omega: y < x)) }
```

It works with `let less: y < x := by omega;` first, or with `P := y < x`.

The message also sends one the wrong way: the declaration has one step. If a tactic starts while its goal or a fact in scope has an unsolved hole, it should say so
at once and name the hole.

Seen while writing `lib/std/cost/union_find.hthr`.

## Done when

`b` and `c` check.
