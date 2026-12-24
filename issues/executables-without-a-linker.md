---
title: Write programs without an outside linker
status: open
labels: [k1,native]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

`heather build` writes an object file, and a program needs an outside linker, usually `cc main.c hello.o`. Minus, 2026-12-24: "we also want to move from requiring any outside linker too but that's separate things."

**What is there.** `heather run` already writes a static Linux program without one ([`run/start.rs`](../crates/k1-cli/src/run/start.rs)): a header, one segment, the code, and a few instructions that put
the arguments in the registers. Nothing is proved about that file. The kernel only checks the function's code in it.

**What object files teach.** Their theorem assumes `Elf::Linked`: a linker and a loader put the code section in memory unchanged, in the lower half of the addresses, where it may run, and a symbol's address is its section's start plus its value.
For a program without a linker, half of that is a fact about bytes that we write, which can be proved. What remains is about Linux: that it maps the segments as the program header says, and what the
stack and the registers hold at the entry. So the claim is shorter: *when Linux starts this file, it does what `main` says*.

**Steps**

1. The format: `Elf::read` for a file with segments in place of sections. It shares the header and the numbers with [`format.hthr`](../lib/native/object/format.hthr).
2. The start: a routine that Linux jumps to. There is no return address on the stack, so it isn't a call, and it ends with the system call `exit`.
3. What such a program may do besides `exit` belongs to [programs and the outside world](../docs/language/outside-world-design.md).

**Done when** a function such as `fn main → u8` becomes a program that runs without `cc` or `ld`, with a theorem about the whole file, and `heather run` uses the same start in place of its own.
