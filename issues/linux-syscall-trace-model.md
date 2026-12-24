---
title: A model of a Linux process on the new x86 model
status: open
labels: [x86, semantics, runtime, design, lost-in-cutover]
area: heather-in-heather
milestone: [nc-programs]
created: 2026-09-24
updated: 2026-12-24
---

A theorem about a whole program has to say what Linux does: how the process starts, what is on its
stack, what each system call returns and which registers it destroys, and how the process ends. The
new x86 model (`lib/x86`) has the `SYSCALL` instruction and nothing about Linux.

There is such a model in `lib/std/sys/os/linux`, and it still checks. But it stands on the old
hand-written x86 model in `lib/std/sys/arch/x86_64`, which nothing else uses and which
`docs/native/rattle-x86-model-design.md` §7 wants removed. Before that, its content has to move onto
the views of `lib/x86/Thread`.

## What the model has to say

- **Start.** The file is loaded as its headers say. The stack pointer, the arguments and the
  environment are where the ABI puts them. Every other register can be anything.
- **System calls.** `SYSCALL` leaves any value in RCX, R11 and the flags. A failed read may have
  written to the buffer. A read or write can be short, and can fail with `EINTR`.
- **The stack.** Linux extends it page by page. A program that needs more than a page either touches
  its pages at the start, or brings its own stack in its data segment.
- **The end.** `exit` ends the run, and so can a signal such as SIGPIPE. A claim should cover runs
  that haven't ended: which calls they made so far.

One description of a call (its number, where its arguments and its result go, what it may change)
should give one theorem for all calls. The old code proved it separately for read, write, open and
close.

## Decided before (Minus)

- `EINTR` on read or write means: try again. Any other error ends the program with status 1. A short
  write continues with the rest. (2026-09-27, for `wc -l`)
- A program that carries its own stack is an option and not the default, because the size is fixed
  when the file is written and there is no guard page. (2026-11-17)
- Wanted, and not urgent: a target that assumes almost nothing but that the file is loaded and that
  the calls it makes are answered. (2026-11-16)

`docs/native/system-contract-design.md` has the reasons and a list of what can go wrong with the
stack.

## Done when

A program that reads its input to the end and writes it back has a theorem on the new x86 model that
starts at the loaded file and covers failed and short calls. `lib/std/sys/arch/x86_64` can then go.

[[io-program-whole-theorem]] is about what the theorem says in terms of the program's source.

The text before the move to K1: `git show legacy-final-2026-12:issues/linux-syscall-trace-model.md`.
