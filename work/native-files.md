---
title: Pass a filename to a native Heather command
reviewed: 2026-12-23
milestone: nc-programs
---
## Done when
You can run a Heather version of wc -c on a named file, pipe the same bytes into it and get the same count. A missing file gives a useful error and a failing exit status.

## Evidence
The old compiler built a byte counter for standard input. No native program can be built today. `examples/compiler-sketch/world.hthr` has `cat` as a function that is lent a reader and a writer, with a theorem about its output.

## Remaining
Get the filename into the program, open and close the file, and handle bad arguments and read errors. Keep the counting code shared with the pipe version. Compiling it is part G of the native compiler.

## Resume
Write `wc -c` in the style of `world.hthr`: `count<R: Read>(r: &mut R)`, once over memory and once over a file that can fail. Prove that both count the same bytes. That settles what opening a file returns before any machine code exists.

## Handoff
See [the design for programs](../docs/language/outside-world-design.md), §14 and part G in the [compiler's design](../docs/native/compiler-design.md), and [[owned-io-argv]]. The model of Linux's calls is in `lib/std/sys/os/linux`. Record who owns the bytes of an argument, and who closes the file on each exit.
