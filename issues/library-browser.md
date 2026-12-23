---
title: A page for browsing the library and marking what is wrong
status: closed
labels: [tooling,docs]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-22
---

There is no way to look through the library except by opening files. A page
that shows every declaration by module, and lets a reader mark one with a short
note, makes a review quick. The notes can be copied out and handed to whoever
does the work.

Tracked in `docs/library/surface-plan.md`.

## Log

**2026-12-22** — `scripts/library serve` shows the library by module, with a
link from each name to its declaration, search by name and by code, and hints
such as `no namespace` and `MkThing`. A mark has a kind and a note, and
`scripts/library marks` prints them as a list. Marks are kept in
`$XDG_STATE_HOME/heather`, so every worktree shows the same ones.
