---
title: A comparison inside a call's arguments is refused on the right of an equation
status: closed
labels: [frontend,parser]
area: language
created: 2026-12-18
updated: 2026-12-18
---

A comparison inside a call's arguments was refused when the call stood on
the right of an `=`:

```
theorem t(): x = f(a && b == c) { refl }
```

```
error[parse/syntax]: comparisons do not chain
```

The parser forbids a second comparison on the right of `=` (`a = b == c`
is not a chain), and lifted that only inside parentheses. An argument
list, an index, a list or record literal, a record update and a `${…}`
splice are brackets too: what is inside one is a new expression.

Met in the copy of the x86-64 model ([[rattle-x86-model-adoption]]),
whose relations state equations between calls with Boolean arguments.

## Fix

`crates/syntax/src/parser.rs`: every bracket opens the comparison rung
again (`Parser::in_bracket`), at the nine places a bracket's contents are
parsed. `every_bracket_reopens_the_comparison_rung` holds each form, and
that `x = a && b == c` outside a bracket is still refused.
