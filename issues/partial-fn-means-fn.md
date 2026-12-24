---
title: partial fn is accepted and means fn, and six other words do nothing
status: closed
labels: [bug, syntax, elaborator, lost-in-cutover]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`partial fn` is accepted and means `fn`. The word promises a function that may run forever, and today it does nothing:

```heather
import std::core;
import std::num;
partial fn f(n: Nat) → Nat { n }         // checks, as if `partial` weren't there
partial fn g(n: Nat) → Nat { g(n + 1) }  // error: unknown name `g`
```

The second message doesn't say that `partial` has no meaning yet. `partial(E) fn` and `runtime(E) fn` are accepted in the same way, while `runtime fn` and `owned fn` are refused with a good message since 2026-12-24.

Other words in front of a declaration that the parser accepts and nothing else reads: `meta fn`, `pkg fn`, `pkg theorem`, `evidence theorem`, `rule theorem`, `csimp theorem`. In the previous toolchain each of them did something. For example, `evidence theorem` registered a lemma for rewriting. `interface` and `priv` do work.

## Wanted

A word with no effect is an error that says so, as for `runtime fn`. The list is `is_modifier` in `crates/syntax-v2/src/parser.rs`. What `partial` should mean is [[partial-functions-coinductive]].

## Done when

Each word above either does something or is refused by name, with a test for each.

## Log

- 2026-12-24: Closed. The notation session made each of these words an error that names it, except `rule theorem`, which the optimizer reads now. `crates/k1-cli/tests/unread_syntax.rs` has a line for each. What `partial` could mean is [[partial-functions-coinductive]].
