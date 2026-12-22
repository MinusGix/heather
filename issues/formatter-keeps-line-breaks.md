---
title: The formatter keeps the author's line breaks
status: open
labels: [tooling,syntax]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-22
---

`heather fmt` joins every declaration's header and every expression onto one
line, whatever the author wrote. 18,000 lines in `lib/` without `lib/x86` are
longer than 100 columns.

- [ ] Keep a break the author made inside parentheses, a signature or a chain of
  operators, and indent it by depth ([[formatter-indentation]]).
- [ ] When a signature is broken, put `{` on its own line.
- [ ] Keep one blank line where the author left one or more.
- [ ] A trailing comma when there is one item per line, and none otherwise.
- [ ] `} out` after a loop, and the blank line between a header comment and the
  imports, are placed badly.

There is no width limit. `crates/syntax-v2/examples/wrap.rs` tries one, and can
break a file that has no line breaks yet.

Tracked in `docs/library/surface-plan.md`.
