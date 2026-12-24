---
title: Character patterns, long strings, and literals at other types
status: open
labels: [stdlib,frontend,syntax,elaboration,design, lost-in-cutover]
area: heather-in-heather
created: 2026-09-18
updated: 2026-12-24
---

`Char` and `String` exist with literals: `"…"` is a `String`, `'é'` a `Char`,
`b"…"` a list of bytes and `b'a'` a byte. `lib/std/text` has their operations,
and `utf8.hthr` proves that encoding and decoding undo each other. Design:
`docs/library/string-char-design.md`.

Three things are missing.

**A character as a pattern.** A lexer wants this:

```heather
import std::data; import std::text;
fn low(c: Char) → Bool { match c { 'a' => true, _ => false } }
```

```
error: expected pattern, found `'a'`
```

The same for `"…"` and `b'a'`.

**Long strings.** A string of 3,000 characters checks. One of 6,000 doesn't:
"elaboration exceeded its limit (depth). Split the declaration into smaller
steps". The limit should not depend on the length of a literal.

**Literals at other types.** The classes `CharLiteral` and `StringLiteral` let a
library say what `"…"` means at its own type, as `Numeral` does for numbers.
The checker reads literals only at the types above.

## From the audit of 2026-12-24

- The old checker had both classes and used them for literals. It had no patterns such as `'a'`.

The text before the move to K1: `git show legacy-final-2026-12:issues/string-char-spec-types.md`.
