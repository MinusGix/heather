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

Input is there: `for piece in &mut input { … }`, with a page of the program for it. So are the arguments, `args: List<Text>`. The goal is [`examples/world/cat.hthr`](../examples/world/cat.hthr) as it is. For that, in this order:

1. A buffer in front of the output, `Buffered`. It joins texts (`waiting ++ t`), and code can't make one. A page and a count can stand for it: `t` is copied behind what is there, and the page is sent when it is full. *Example:* `complain` writes five short texts, which is one call instead of five.
2. *Begun on 2026-12-24 by "files, terminal and clock", on `claude/outside-world`. The three calls are there, with their code and its proof (`LinuxCall::open`, `fetch` and `close`). What is missing is a `Disk` in `std::world` that uses them, as `StandardInput` uses `receive`: it has one page for the name and one for what comes, so one file can be open at a time.* Files by name: calls of Linux for opening, for reading with a file number that is only known when the program runs, and for closing. `LinuxCall` has a fixed number for its input. A name ends with a zero byte for Linux, and one with a zero inside has to be refused.
3. `main` for any types that it asks for (`O: Write`, `D: Files<R>`), started by `run` of `std::world::main`. `run` also makes the status 1 if reading failed or if the end of the output couldn't be written. Fields that only proofs look at, such as `Careful.text`, take no place then.
4. Texts that are computed, such as `why.text` for an error without a name (`error 21`), and constants that are joined.

Three other pieces of work touch this. `write` is going to return a `Result` (Minus, 2026-12-24), so the place where a failed write is remembered changes, and 1 and 3 should wait for that design or keep that place small. The session for files makes what the compiler calls for 2, and they agree through [the design](../docs/language/outside-world-design.md). And `return`, `break` and `e?` (`claude/early-return`) are new forms that the reader has to learn before a `main` can use them.

And apart from `cat`:

5. Tables of constants are in the segment that may be run. They could have one that may only be read. The format already describes it.
6. A program that calls itself is refused, as nobody knows how much stack it needs. A bound that follows from the arguments would do, or a test of the stack.

**Done when** `cat` with arguments, written as an ordinary function, becomes a program this way.

## How the arguments work
[The design](../docs/native/compiler-design.md#a-whole-program) has it, in "The arguments of a program": they are read from the stack as one buffer, by a function in Heather. That is simpler than what stood here before, a new type of value in the compiler and an operation for text number `i`. The type would have had to be told to some 120 places in 35 files.

**What the theorem says about the texts.** It is about the list that the program was started with, `command.args`, and `main` is a function of any list. That none of these texts has a zero byte in it, and that they end below 2 ^ 47, stands in `Linux::Begins`. `main` isn't told.

**What is missing for lists of texts:** `match args { Nil => …, Cons(first, rest) => … }` isn't read yet, and neither is `drop(args, 1)`. `args[0]` with a test of `len(args)` works.
