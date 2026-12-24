---
title: The formatter keeps the author's line breaks
status: open
labels: [tooling,syntax]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-24
---

`heather fmt` used to join every declaration's header and every expression onto
one line, whatever the author wrote. It now keeps the author's breaks, but
nearly all of `lib/` was written by the old one. 18,000 lines in `lib/` without `lib/x86` are
longer than 100 columns.

- [x] Keep a break the author made inside parentheses, a signature or a chain of
  operators, and indent it by depth ([[formatter-indentation]]).
- [x] When a signature is broken, put `{` on its own line.
- [x] Keep one blank line where the author left one or more.
- [ ] A trailing comma when there is one item per line, and none otherwise.
- [ ] `} out` after a loop stays on one line unless the author broke it.

There is no width limit. `crates/syntax-v2/examples/wrap.rs` tries one, and can
break a file that has no line breaks yet.

Tracked in `docs/library/surface-plan.md`.

## Log

- 2026-12-24: Some breaks are kept with the wrong indentation: [[fmt-moves-lines-to-the-left]].
