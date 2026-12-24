---
title: "A theorem about a whole program: its input, its output and its exit status"
status: open
labels: [native, effects, runtime, proof, lost-in-cutover]
area: heather-in-heather
milestone: [nc-programs]
created: 2026-11-16
updated: 2026-12-24
---

A user of a compiled `wc` wants to know: *what it prints is the number of lines in the file*. That is a
statement about the whole run, from the start of the process to its exit. The old programs had a
theorem about the function in the middle, and the README of the UTF-8 checker listed what was
missing: that the buffer holds exactly the bytes of standard input in order, and that the exit status is the verdict.

Today there is no theorem about a `main` at all. [The design](../docs/language/outside-world-design.md) says
that it should follow from the program's own theorem, with what we believe about Linux as named
assumptions, and that nobody has tried it yet.

## What should happen

- **A loop that reads until the end** is proved once: the pieces that were read, joined, are the
  input. A read may give fewer bytes than asked for, and may fail.
- **A write** may be short too, and what came out is then a beginning of the text.
- **The exit status** is what `main` returns.
- One statement for a program, with these parts filled in:

```text
for every input s that Linux gives:  the process ends, its output is  count(s),  and its status is 0,
or a read or write failed, its status is 1, and its output is a beginning of that
```

- The compiled bytes do exactly these system calls, in this order.
- A program that doesn't end, such as a server, has a theorem about what one sees at each moment.

## Done when

`wc -l` on standard input has this theorem, about the bytes of its file, and its proof for the
program itself (without the library's part) fits on a page.

## What it assumes from elsewhere

- **[[effects-uniqueness-surface]]** owns the source of such programs.
- **[[static-linux-programs]]** and **[[linux-syscall-trace-model]]** own the file and Linux.

The old attempt: `git show legacy-final-2026-12:examples/utf8/README.md`.

The text before the move to K1: `git show legacy-final-2026-12:issues/io-program-whole-theorem.md`.
