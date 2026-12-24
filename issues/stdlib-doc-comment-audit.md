---
title: Say at the top of each library file what it is for
status: open
labels: [stdlib, docs, cleanup, lost-in-cutover]
area: language
created: 2026-08-20
updated: 2026-12-24
---

Someone who opens a file of the standard library should learn from its first
lines what the file is for, and from a line above a definition what it means
and what may surprise.

The old library had too many comments, many of them history. This issue asked
to cut them down to what a reader needs. The move to the new checker cut much
deeper: `lib/std` now has about 4,000 comment lines in 89,000. The old one had
24,000 in 260,000. Of 408 files, half start without a word about what they
are for, among them `num/nat.hthr`, `data/list/list.hthr` and `text/utf8.hthr`.
Explanations that a user needs went with the history: argument order, what an
operation does at the edge (`sub` stops at zero, `take` past the end), which
of two similar lemmas to use.

## What is needed

- Each file in `lib/std` starts with one to five lines: what it provides, and
  where to look for the rest.
- Each definition that a user calls has a line on its meaning and on its
  surprises. Take these from the old files where they are still true.
- No history, no issue names, no explanation of code that explains itself.

The rules are written down in `docs/library/stdlib-style.md`. Begin with the
files a beginner opens: `core`, `num`, `data/list`, `text`. `docs/library/surface-plan.md`
lists this for discussion, so agree with Minus on two or three files before
doing the rest.

## Done when

Every file of `lib/std` has its first lines, and a check refuses a new file
without them.

The text before the move to K1: `git show legacy-final-2026-12:issues/stdlib-doc-comment-audit.md`.
