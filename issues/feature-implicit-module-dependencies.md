---
title: A missing import is named
status: open
labels: [frontend,modules,elaboration,ergonomics,design]
area: language
created: 2026-09-16
updated: 2026-12-24
milestone: [none]
---

A form of the language needs a module of the library, and the file didn't import it. Then the message should
name the module. Some do:

```
`∧` needs `And` from `std::core::logic`
this literal needs the library's `Char`: import std::text::string
```

These don't, with the checker of 2026-12-24:

| Written | Printed | Import that is missing |
|---|---|---|
| `x: u8` | ``unknown name `u8` `` | `std::word` |
| `Option<Nat>` | `unexpected primitive arguments` | `std::core` |
| `s: String` | ``unknown name `String` `` | `std::text` |
| `i - j` on `Int` with only `std::num` | make an instance of `Operator::Sub` | `std::algebra` |
| `let x <- o;` | `type mismatch` | none: see [[question-mark-leaves-early]] |

The rule that Minus decided on 2026-09-16 is that common things are there without an import. That is
[[std-prelude-facade]], and most rows go away with it. For the rest:

- An unknown name that exists in the library says which module has it, and prints the line to add. If several modules
  have it, it lists them.
- An operator without an instance looks for one in the library before it asks the reader to write one.
- No message names a function that the elaborator made up and the reader never wrote.

`scripts/doc-index` or the module cache already know all names.

## Done when

Each row prints an import line that repairs the file, with a test in `crates/k1-cli/tests/diagnostics.rs`.

The text before the move to K1: `git show legacy-final-2026-12:issues/feature-implicit-module-dependencies.md`.
