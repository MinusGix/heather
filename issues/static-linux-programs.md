---
title: Build a Heather program with a main into a file that runs on Linux
status: open
labels: [native, linux, lost-in-cutover]
area: heather-in-heather
milestone: [nc-programs]
created: 2026-12-24
updated: 2026-12-24
---

Someone writes a program with a `main`, and wants a file that runs on Linux and a theorem about what
it prints. The previous toolchain did that. `heather write-elf` built small tools that behave
like GNU's: `cat`, `head`, `tail`, `tac`, `wc`, `tr`, `echo`, `yes`, `sort` and `grep -F`. They needed no C and no libc.
The theorem started at the loaded file and covered failed and short reads and writes, and a test
compared the tools with GNU's.

None of them can be built today. `lib/native` compiles single functions that take words and lists.

## What should happen

`docs/language/outside-world-design.md` describes how a program gets files and output as things that
are lent to it. In `docs/native/compiler-design.md` this is part G. It needs, in this order:

1. functions that call others ([[x86-calls-stack-frames]])
2. a model of a Linux process ([[linux-syscall-trace-model]])
3. a file that Linux can load ([[elf64-structured-image]])
4. a loop that reads until the input ends, with a buffer that is used again

## Done when

`wc` and `grep -F` are such files, each has a theorem about `main`, and a test compares them with
GNU's on ordinary and random input. The others should then be short.

## Worth reusing

`git show legacy-final-2026-12:lib/native/native_tools.hthr` has the tools as short programs, and
`git show legacy-final-2026-12:crates/cli/tests/native_tools.rs` the comparison with GNU's.
`docs/archive/native-wc-command-design.md` says what `wc` does in the odd cases.

## From merged issues

- [[wc-words-no-break-space]]: GNU wc 9.11 ends a word at byte 0xA0 (no-break space) also in the C locale: printf 'a\240a' | LC_ALL=C wc -w prints 2. The old wc used only the POSIX spaces, 9 to 13 and 32. Either count 0xA0 too, or say that it is POSIX's rule.
- [[call-contract-whole-program]]: - [[call-contract-whole-program]]: The theorem starts at the loaded file. Everything that the running program does to the outside, also if it never ends, is something that the source does, in the same order. It follows from the claim about the entry routine and no function is looked at again.

## Log

- 2026-12-24: `cat`, `wc` and `grep` are written with their theorems in [`examples/world`](../examples/world), and `lib/std/world/main.hthr` has what stands around a `main`. Point 4, a loop that reads until the input ends, is `Input` there. What is missing is below them:
  points 2 and 3.
