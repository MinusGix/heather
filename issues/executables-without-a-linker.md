---
title: Write programs without an outside linker
status: open
labels: [k1,native]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

`heather build` writes an object file, and a program needs an outside linker, usually `cc main.c hello.o`. Minus, 2026-12-24: "we also want to move from requiring any outside linker too but that's separate things."

**What is there.** `heather run` starts a static Linux program without one, and it has a theorem: [`Elf::Runs`](../lib/native/executable/runs.hthr). [Section 12 of the design](../docs/native/compiler-design.md) explains the parts:
the format for a file with segments, a writer that is proved against it, what is assumed about Linux when it starts a program (`Elf::Started`), and the start code. The claim covers the program from its first instruction to its first system call.

**What is missing for a program of one's own.** *Example:* `fn main → u8 { 42 }` should become a file that ends with the status 42.

1. A command that keeps such a file. Today only `heather run` makes one, for one call with its arguments in it.
2. The end of a program. The claim stops at the first system call, since nothing says yet what a system call does. [Programs and the outside world](../docs/language/outside-world-design.md) has a model for that. Its theorem about
   all calls of a run needs `Rights::Sound` and what the thread has at its first instruction, which `Started` gives, and that the thread's features allow system calls.
3. The arguments of the command line, which Linux puts above the stack pointer. `Started` says nothing about them.
4. Tables of constants are in the segment that may be run. They could have one that may only be read. The format already describes it.

**Done when** a function such as `fn main → u8` becomes a program that runs without `cc` or `ld`, with a theorem about the whole file up to its end.

## Log

- 2026-12-24: Points 2 and 3 have an answer in `lib/x86/Thread`: `Process::follows_plan` is about all calls of a run up to its end, and `Linux::Begins` says where the arguments are and gives the thread its rights. `Cat` uses both. Left are the command that keeps a file and point 4.
