---
title: A block that begins with `(a = b ∧ c = d)` is misread
status: closed
labels: [parser,diagnostics,bug]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::word;
import std::num;

fn first(a, b, c, d: ℕ) → Sort { (a = b ∧ c = d) ∨ a = b }
```

    error: `∧` joins propositions, and this is a `Nat`. For `Bool` write `&&`
    fn first(a, b, c, d: ℕ) → Sort { (a = b ∧ c = d) ∨ a = b }
                                              ^

The same proposition is fine in all of these places:

```heather
fn second(a, b, c, d: ℕ) → Sort { a = b ∨ (a = b ∧ c = d) }     // not at the beginning
fn third(a, b, c, d: ℕ) → Sort { (a = b) ∨ a = b }              // without the `∧`
theorem fourth(a, b, c, d: ℕ, h: (a = b ∧ c = d) ∨ a = b): a = b { … }
```

So it happens where a block begins with a parenthesis and an `=` comes in it before a `∧`. It
looks as if `(a = b ∧ c = d)` is read there as `a = (b ∧ c) = d` or as the start of an assignment.

`Store::SetRight` in `lib/std/memory/store/growing.hthr` has parentheses around one more equation because of this.

## Log

- 2026-12-24: Done. After an operator, an `=` in parentheses is an equation, also in the body of a function. It was read as an assignment.
