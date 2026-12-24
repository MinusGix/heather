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
fn main<R: Fetch, D: Files<R>, O: Write, E: Write>(args: List<Text>, out: &mut O, errors: &mut E, disk: &mut D) → u8
```

[Programs and the outside world](../docs/language/outside-world-design.md) is agreed in outline (Minus, 2026-12-22). The library is built (2026-12-24, `lib/std/world`), with `cat`, `wc`, `grep`, a safe copy and three more programs in
[`examples/world`](../examples/world). These four are proved down to the calls of Linux. Nothing compiles such a program yet.
The old toolchain compiled `cat`, `tr`, `wc -c`, `untab` and a UTF-8 checker from their source.

## What is left

1. **In the compiler:** [what machine code has to give](../docs/language/outside-world-design.md#14-what-machine-code-has-to-give), a file inside a record (a buffer in front of it), and a call that gives the bytes just read to a
   function on buffers.
2. **A refusal** for a program that copies a file or forgets to close it, with both places in the message.
3. **In the library:** flags such as `untab -t 4 file`, and narrow interfaces that a user writes (only standard output, only one directory) as ordinary instances. Minus wants those to be the usual way.

What the language made harder than it should be: [[let-pair-in-a-proof-forgets-its-values]], [[class-operations-of-a-named-type]], [[goals-show-class-operations-as-numbers]], [[omega-tests-of-an-if-from-hypotheses]],
[[function-of-a-type-calls-itself-by-its-name]], [[struct-literal-field-with-its-own-name]], [[question-mark-leaves-early]], [[loop-state-is-a-kernel-pair]] and [[match-arm-equation-k1]].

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
