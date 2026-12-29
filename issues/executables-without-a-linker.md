---
title: Write programs without an outside linker
status: open
labels: [k1,native]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

`heather build` writes an object file, and a program needs an outside linker, usually `cc main.c hello.o`. Minus, 2026-12-24: "we also want to move from requiring any outside linker too but that's separate things."

**What is there.** `heather run` starts a static Linux program without one, and it has a theorem: [`Elf::Runs`](../lib/native/executable/runs.hthr). [ELF object files and executables](../docs/native/elf-design.md) and [Section 12 of the design](../docs/native/compiler-design.md) explain the parts:
the format for a file with segments, a writer that is proved against it, what is assumed about Linux when it starts a program (`Elf::Started`), and the start code. The claim covers the program from its first instruction to its first system call.

**What there is since then.** `fn main(out: &mut Output) → u8` becomes a program: `heather build main.hthr` writes it and `heather run main.hthr` starts it, without `cc` or `ld`. The proof is about the whole file, from its first instruction to its exit status
([`Standalone`](../lib/native/whole.hthr)). It begins with `Process` and `Linux::Begins` (`lib/x86/Thread/Start.hthr`), the one list of what Linux gives a new program, and `Elf::Started`, which calling a function with `heather run` uses, follows from that list.

**What is missing.**

Input is there: `for piece in &mut input { … }`, with a page of the program for it. So are the arguments, `args: List<Text>`. The goal is [`examples/world/cat.hthr`](../examples/world/cat.hthr) as it is. For that, in this order:

1. *The design is in [output-with-a-page](output-with-a-page.md).* A buffer in front of the output, `Buffered`. It joins texts (`waiting ++ t`), and code can't make one. A page and a count can stand for it: `t` is copied behind what is there, and the page is sent when it is full. *Example:* `complain` writes five short texts, which is one call instead of five.
2. **Done on 2026-12-24:** files by name. `main` is lent a [`StandardDisk`](../lib/std/world/disk.hthr), and `print_file` of `cat.hthr` compiles as it stands. The disk has one page, for the name and then for what comes, so one file can be open at a time. *Left:* more than one page for a program (`Native::Room`), so that it can have its input and a disk.
3. **Done on 2026-12-24:** the arguments, a `main` with a `Result`, and any outputs, `O: Write` and `E: Write`. So `cat a b c` is a program of 4621 bytes ([the test](../crates/k1-cli/tests/executables_with_files.rs) has its source). `main` of `examples/world/cat.hthr` is read up to its message, which is 4.
4. Texts that are computed and joined. `errors.write(f"cat: {name}: {why}\n")` makes one text of five pieces, and there is no memory for it. Today one writes the pieces one by one, with `write_error(&mut errors, why)` for the last. With a page in front of `errors`, which 1 is about, `write(s ++ t)` is the same as two writes (`Paged::write_append`).
5. **Done on 2026-12-25:** a generic function can be a routine, for the types that it is called with ([[routines-for-generic-functions]]). So `cat.hthr` compiles as it stands, with its message in five pieces instead of joined, which is 4.

`write` returns a `Result`, and `out.write(piece?)?` in a loop compiles, as do `return`, `break` and `e?` in a function that is lent things ([out of two loops at once](native-return-out-of-two-loops.md) not yet). [The design](../docs/language/outside-world-design.md) says what each promises.

And apart from `cat`:

6. Tables of constants are in the segment that may be run. They could have one that may only be read. The format already describes it.
7. A program that calls itself is refused, as nobody knows how much stack it needs. A bound that follows from the arguments would do, or a test of the stack.

**Done when** `cat` with arguments, written as an ordinary function, becomes a program this way.

## How the arguments work
[The design](../docs/native/compiler-design.md#a-whole-program) has it, in "The arguments of a program": they are read from the stack as one buffer, by a function in Heather. That is simpler than what stood here before, a new type of value in the compiler and an operation for text number `i`. The type would have had to be told to some 120 places in 35 files.

**What the theorem says about the texts.** It is about the list that the program was started with, `command.args`, and `main` is a function of any list. That none of these texts has a zero byte in it, and that they end below 2 ^ 47, stands in `Linux::Begins`. `main` isn't told.

**Taking the list apart** works too: `match args { [word, ..names] => … }`, then a loop over `names`, and `for name in args.drop(1)`. [arguments.hthr](../lib/native/arguments.hthr) has the equations.
