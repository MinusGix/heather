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

**What a theorem about the program of `heather run` has to say.** *Example:* `heather run main::sum 10,20,12` starts a file whose code sets `rdi` and `rsi`, calls `sum`, stores nine registers after the address `0x1_0000_0000`,
and asks Linux to write those bytes and to end the program. The claim: *when Linux starts this file, the thread comes to the first `syscall` with "write to 1" in its registers, and the bytes to write hold `sum([10, 20, 12])` where `system_v` puts a result, or it stops at a `ud2`.*
It ends before the system call, so it says nothing about what Linux does with the bytes. How the command turns them into the text `42` stays Rust code.

**What is missing for it** (looked at on 2026-12-24, more than a day's work):

| Part | There already | Missing |
| --- | --- | --- |
| Format | the header and the numbers, `Elf::read` for sections | a reader for segments, a writer, and the proof that they fit. For sections these are 750 lines |
| What Linux does | `Elf::Linked`, for a linker | a new assumption: the segments are in memory with their rights, the first instruction is at the entry, `rsp` points into a stack of some size, and nothing is known of the other registers |
| The function's code | `file_there` for the whole code at any address, `Exported` for a call | nothing. The call needs a `HandedOver`: the arguments are literal bytes in the file, and their areas are apart from the stack because the addresses are |
| The start | rules for `mov`, `call` and stores in `lib/x86/Thread` | the proof of about 20 instructions, and that the stores after the call keep the function's buffers |
| The end | `syscall` in the model of the processor | `lib/x86/Thread` has no rule for it. The claim above needs none, since it stops there |
| Stack | the words that the function needs, as a number | Linux gives 8 MiB by default, and a function that calls itself can need more. Then a claim has to name the size |

The kernel would check one more literal file for each call, since the arguments are in it. For a small file this is about a million steps.

**Steps**

1. The format: `Elf::read` for a file with segments in place of sections. It shares the header and the numbers with [`format.hthr`](../lib/native/object/format.hthr).
2. The start: a routine that Linux jumps to. There is no return address on the stack, so it isn't a call, and it ends with the system call `exit`. First only up to the first system call, as above.
3. What such a program may do besides `exit` belongs to [programs and the outside world](../docs/language/outside-world-design.md).

**Done when** a function such as `fn main → u8` becomes a program that runs without `cc` or `ld`, with a theorem about the whole file, and `heather run` uses the same start in place of its own.
