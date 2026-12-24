---
title: Colour in the errors of heather check
status: open
labels: [tooling, cli, diagnostics, syntax, ergonomics, lost-in-cutover]
area: language
created: 2026-08-22
updated: 2026-12-24
milestone: [none]
---

Errors are plain text. The old command coloured the word `error`, the place, the caret and the
result, and the plain form stayed the same byte for byte. In a long list of errors that is what lets you
find the next one.

```text
main.hthr:1:20: error: `Refl()` proves an equality only when both sides compute to the same value
theorem a: 1 = 2 { Refl() }
                   ^^^^^^
```

Wanted, in this order:
1. Colour for `error`, the place and the caret, only when standard error is a terminal, `NO_COLOR` is not set and
   `TERM` isn't `dumb`. Otherwise not one byte changes. A terminal changes only colour, never the words
   (Minus, 2026-12-11).
2. Colour in the quoted line itself, for words, numbers, operators and comments. Use the tokens of
   `crates/syntax-v2`, not a second list of words, and no new dependency. Put the colour in after the columns
   are computed, so that the caret stays in place with tabs and `→`. A line that can't be read stays plain.

`crates/k1-modules/src/files.rs` writes the message (`diagnostic`).
Reusable: `git show legacy-final-2026-12:crates/cli/src/color.rs`.

The text before the move to K1: `git show legacy-final-2026-12:issues/diagnostic-source-syntax-highlighting.md`.
