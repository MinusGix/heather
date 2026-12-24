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

**What there is since then.** `fn main(out: &mut Output) → u8` becomes a program: `heather build main.hthr` writes it and `heather run main.hthr` starts it, without `cc` or `ld`. The proof is about the whole file, from its first instruction to its exit status
([`Standalone`](../lib/native/whole.hthr)). It begins with `Process` and `Linux::Begins` (`lib/x86/Thread/Start.hthr`), the one list of what Linux gives a new program, and `Elf::Started`, which calling a function with `heather run` uses, follows from that list.

**What is missing.**

Input is there: `for piece in &mut input { … }`, with a page of the program for it. The goal is [`examples/world/cat.hthr`](../examples/world/cat.hthr) as it is. For that, in this order:

1. A buffer in front of the output, `Buffered`. It joins texts (`waiting ++ t`), and code can't make one. A page and a count can stand for it: `t` is copied behind what is there, and the page is sent when it is full. *Example:* `complain` writes five short texts, which is one call instead of five.
2. *Begun on 2026-12-24 by "files, terminal and clock", on `claude/outside-world`. The three calls are there, with their code and its proof (`LinuxCall::open`, `fetch` and `close`). What is missing is a `Disk` in `std::world` that uses them, as `StandardInput` uses `receive`: it has one page for the name and one for what comes, so one file can be open at a time.* Files by name: calls of Linux for opening, for reading with a file number that is only known when the program runs, and for closing. `LinuxCall` has a fixed number for its input. A name ends with a zero byte for Linux, and one with a zero inside has to be refused.
3. The arguments of the command line, `args: List<Text>`. `Linux::Begins` says where they are, and `cat` reads them with code written by hand (`lib/x86/Thread/Programs/Cat`). A list of texts is no buffer of words, so the reader needs a form for it: the place of the first pointer, and how many there are.
4. `main` for any types that it asks for (`O: Write`, `D: Files<R>`), started by `run` of `std::world::main`. `run` also makes the status 1 if reading failed or if the end of the output couldn't be written. Fields that only proofs look at, such as `Careful.text`, take no place then.
5. Texts that are computed, such as `why.text` for an error without a name (`error 21`), and constants that are joined.

Three other pieces of work touch this. `write` is going to return a `Result` (Minus, 2026-12-24), so the place where a failed write is remembered changes, and 1 and 4 should wait for that design or keep that place small. The session for files makes what the compiler calls for 2, and they agree through [the design](../docs/language/outside-world-design.md). And `return`, `break` and `e?` (`claude/early-return`) are new forms that the reader has to learn before a `main` can use them.

And apart from `cat`:

6. Tables of constants are in the segment that may be run. They could have one that may only be read. The format already describes it.
7. A program that calls itself is refused, as nobody knows how much stack it needs. A bound that follows from the arguments would do, or a test of the stack.

**Done when** `cat` with arguments, written as an ordinary function, becomes a program this way.

## How arguments could work
*Proposed.* Linux puts the count, the address of each text and the texts themselves on the stack, and each text ends with a zero byte. `Linux::Begins` says no more than that: not that the texts lie next to each other.

- **A new type of value, a list of texts.** It takes two words: where the addresses begin, and how many there are. Nothing is copied. *Example:* for `cat a bc` it is the address of the second address, since `args` leaves out the name of the program, and 2.
- **One new operation: text number `i`.** It loads the address, looks for the zero byte, and gives an ordinary buffer. So `for name in args` is a loop that counts, as one over a buffer is.
- **All of it may only be read.** Then all texts can share one area, as the tables of constants do, and nobody has to prove that two of them are separate.

Two other ways: copying the arguments into a buffer of the program needs a limit, and an answer for what happens above it. Taking all texts as one buffer with zeros in between needs what `Begins` doesn't say.

The type goes into `lib/native/value.hthr`, and the start of the program into `lib/native/machine/main.hthr`. The session for memory of a program (`docs/native/program-memory.md`) changes the start too, so this comes after its merge.
