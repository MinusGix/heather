---
title: Patterns know the letters of all languages
status: open
labels: [library, text]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`.` and `[^a]` match whole characters, so `b.r` finds `bär`. But `\w`, `\d`, `\b` and `-i` know only ASCII, so `\w+` stops before the `ä`. `rg` knows all of Unicode there.

Minus, 2026-12-24, on question 165: "Sure. We should definitely aim to get unicode for all in due time though! Important. But would be a distraction for the immediate implementation."

It needs Unicode's tables (which characters are letters, digits, and which are the same in capitals), made from its files by a script, and automata that stay small with classes of that size. The way from characters to bytes is there with its proof (`Regex::utf8`).

## Done when

`hgrep '\w+'` finds what `rg '\w+'` finds in a text in German, Greek and Japanese, with the version of Unicode named, and [text-search-design](../docs/library/text-search-design.md) has no exception for ASCII.
