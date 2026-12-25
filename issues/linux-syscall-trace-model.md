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

The move to K1 also thinned the old model: nine files of it had 220 theorems and have 111 now. What didn't
come along was mostly the link to a real process: the run of the code that touches the stack at the start (`stack_touches_run`), that two
runs with the same answers ask for the same next call (now a premise, `meets`), and that a loaded file has its code at the entry
(now a premise, `ImageWindow`). All of it was about the old x86 model, so prove it once, on the new one, and don't
port it twice. Until then, `import std::sys::os::linux` leaves out `elf64::load`, which works with its own path.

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

## From merged issues

- [[elf-touched-runs-exact]]: The theorem has two directions. One says that the process does what the program says. The other says that every run of the process, with answers that Linux may give, is one that the program allows. The second was only proved for a process whose stack was assumed to be there, and not for one that touches its stack at the start.
- [[stack-touch-entry-loop]]: The code that touches the stack at the start should be a loop. The old one was written out, 16 bytes for each page, so one megabyte of stack took four kilobytes of code.
- [[native-target-minimal-system-assumptions]]: With few assumptions, a theorem asks only for these: the file is loaded at its addresses, it starts at its entry, and the calls that this program makes are answered as Linux documents. The command line is an assumption only for programs that read it. Signals are either assumed not to come, or their default action is modelled. A program with its own stack needs no limit from outside the file, but has no guard page.
- [[native-syscall-model]]: The old code had a first version of such a description: a record with the places for the number, the first three arguments and the result, and one record for each call with arguments named as in its manual page (git show legacy-final-2026-12:lib/native/native_compile.hthr, Abi).
- [[native-compile-stat]]: The calls should include stat and fstat. GNU's cat needs them to refuse an input that is also its output, and wc for the width of its columns. Whether Linux may have written part of the record when the call fails has to be settled.

## Log

- 2026-12-24: What the library needs from it is written down in [§14 of the outside world](../docs/language/outside-world-design.md#14-what-machine-code-has-to-give): the registers of a call, a meaning for calls whose answers aren't
  known, a theorem for runs that aren't over, and which call each operation becomes. `lib/std/world/linux.hthr` has the assumptions (`Takes`, `Gives`, `Renames`). §13 there says which files of the old model are worth keeping.
- 2026-12-24: The processor's side is built: SYSCALL is proved against the full model, calls_of_a_run (lib/x86/Thread/Conversation.hthr) says of any run, also one without an end, that each call so far was allowed by the answers before it, and Thread/Linux has one table with a line for each call and one theorem for all. Hello is the first whole program: 33 bytes written by hand, with the calls of out.send(b"Hello!\n"). WriteAll is File::send_all, with a loop for short writes and signals. Left: the start (what is on the stack), the operation in the compiler, and the program that copies its input.
- 2026-12-24: What to prove about code is now `Proceeds` (lib/x86/Thread/Proceeds.hthr): a list of answers for each thing, as the machine code side asked. `calls_of_a_program` (WholeRun.hthr) gives the calls of a whole run from it. Hello, WriteAll and Yes go this way, and the direct way is gone. Pass is new, a small cat with a buffer that Linux fills. Left: the start, and the operation in the compiler.
- 2026-12-24: The start is built (lib/x86/Thread/Start.hthr): a `Process` is a program that Linux started with a command, and `Linux::Begins` has one line for each thing that Linux gives it. The theorems of Hello, Pass, WriteAll and Yes begin there and don't mention registers or memory. Left: the operation in the compiler, and a `cat` with names of files.
- 2026-12-24: Each opened file is a thing of its own (lib/x86/Thread/Proceeds.hthr, About and Numbers): Linux gives a number again after close, so a World knows which file has which number now. open and close are requests with a rule of their own, and a call says which bytes of memory it shows to Linux (Look), so a name is read up to its zero. Left: a cat with names of files, and the operation in the compiler.
- 2026-12-24: What "Done when" asks for is there, twice: [`Pass`](../lib/x86/Thread/Programs/Pass.hthr) copies its input to its output, and `Cat` (gone since the compiler makes `cat` from its source) is `cat a b c` with names of files, a line for each one that can't be read, and the status. Both theorems start where Linux started the file (`Process`) and cover short writes, signals and failures. Of the list above: the start, the calls and the claim about a run that hasn't ended are built. For the stack, up to 8 MiB below RSP are assumed to be there. One description of a call gives one theorem (`Proceeds::call`). Left: SIGPIPE, which is a run that isn't over for now, and the move away from `lib/std/sys/os/linux` and `lib/std/sys/arch/x86_64`, which can go then. [Section 13 of the design](../docs/language/outside-world-design.md#13-what-is-built) says what is worth keeping of them.
