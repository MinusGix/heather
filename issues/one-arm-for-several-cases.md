---
title: "One arm of a `match` for several cases, and an arm with a test"
status: open
labels: [patterns, syntax]
area: language
created: 2026-12-24
updated: 2026-12-24
---

Two forms of `match` that a decoder, a lexer or a state machine wants, and that neither the old checker nor today's has:

```heather
match c { Red | Green => 1, Blue => 2 }          // expected =>, found `|`
match n { k if k < 3 => 1, _ => 2 }              // expected =>, found `if`
```

- **One arm for several cases.** The arm is checked for each case, and names must be bound in all of them, with the same type. In a proof the goal differs from case to case, so there one arm is written once and checked several times.
- **An arm with a test.** The test is an `if` inside the arm, and when it fails, the arms below are tried. `if` already gives the arm what the test says.

Today one writes the arm twice, or an `if` in the arm with the rest of the match repeated in its `else`.

Numbers at word types are in [[decimals-suffixes-and-word-patterns]], names of fields in [[named-and-partial-patterns]], lists in [[collection-literal-spread]].

## Done when

Both lines check, or Minus has decided against one of them and it says so here.
