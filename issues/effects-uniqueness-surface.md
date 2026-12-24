---
title: "Programs that read and print: things that are lent, a main, files and arguments"
status: open
labels: [language, effects, native, frontend, lost-in-cutover]
area: language
created: 2026-10-28
updated: 2026-12-24
milestone: [nc-programs]
---

Someone writes `cat`, `wc` or a small server. The program should be an ordinary function that is lent
what it may use, so that its type says what it can do:

```heather
fn main<F: Files, O: Write>(files: &mut F, out: &mut O, args: List<Text>) → Status
```

[Programs and the outside world](../docs/language/outside-world-design.md) is agreed in outline (Minus,
2026-12-22), and `cat`, `greet`, `buffered` and a server that logs are written and proved in
[`world.hthr`](../examples/compiler-sketch/world.hthr). But it is a sketch that nothing imports. The
library has no `Write`, no files, no arguments and no `main`, and nothing compiles such a program.
The old toolchain compiled `cat`, `tr`, `wc -c`, `untab` and a UTF-8 checker from their source.

## What to build

1. **In the library:** the classes to read, to write and to open files, each with a version in memory for
   tests and proofs. Beside them a buffer in front of a writer, two things in one order (`Both`), a writer
   that may fail, and a logger. A restricted version that a user writes (only standard output, only
   one directory) is an ordinary instance. Minus wants such narrow interfaces to be the usual way.
2. **For Linux:** instances whose operations are system calls. `args` comes from the start of the process, and
   `untab -t 4 file` is the test for flags and names of files.
3. **In the compiler:** a function that calls others which use the same file, a file inside a record (a
   buffer in front of it), and a call that gives the bytes just read to a function on buffers.
4. **A refusal** for a program that copies a file or forgets to close it, with both places in the message.
   Closing can fail, so it is never done silently.

A write that fails, as to `/dev/full`, gives an exit status that isn't 0.

## Done when

`cat FILE…`, `wc` and `sort` are in the library or the examples, each a page of source, with a proof
about its function that doesn't mention Linux, and `by read` takes each of them.

## What it assumes from elsewhere

- **[[static-linux-programs]]** makes the file that runs, and **[[linux-syscall-trace-model]]** says what Linux does.
- **[[io-program-whole-theorem]]** owns the theorem about the whole run.
- **[[ownership-checker]]** owns the check that a value is used once.

The old programs: `git show legacy-final-2026-12:examples/owned-native/filters.hthr`.

The text before the move to K1: `git show legacy-final-2026-12:issues/effects-uniqueness-surface.md`.

## From merged issues

- [[effect-interfaces-over-carriers]]: Another useful one is a source of random numbers that starts from a seed, with a version in memory.
- [[io-program-demo-mains]]: Two more demos: a UTF-8 checker, and a binary search whose numbers come from the input.
- [[io-program-prints-output]]: A checker should print the place of the first bad byte, and not only give an exit status.
