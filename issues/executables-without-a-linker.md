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

**What there is on `claude/machine-code`** (994099ecc, not on master yet). `Native::Standalone` in `lib/native/whole.hthr` is a whole program that is lent its output: `elf` has the bytes of the file, `is_file` says that they are the program,
and `on_machine` that the machine makes the calls of `main` and then ends, whatever Linux answers. It begins with `Process` and `Linux::Begins` (`lib/x86/Thread/Start.hthr`), the one list of what Linux gives a new program. `Elf::Started`, which `heather run` uses, is
proved from that list (`Started::of`). So there is one assumption for both.

**What is missing for a program of one's own.** *Example:* `fn main<O: Send>(out: &mut O) { let _ := out.send(b"Hello!\n"); }` should become a file that prints that.

1. `read` has to make a call of the routine `write` out of `out.send(t)`. In `lib/native/examples/hello.hthr` that code is written by hand.
2. The command. `heather build` knows how to ask the compiler and to check the proof (`crates/k1-cli/src/build/native.rs`). For a program the question ends with `Standalone::ok` and `elf`, and the proof with `on_machine`. `heather build main.hthr` could write it whenever the file has a `main`
   and nothing is exported.
3. The exit status. `Standalone` always ends with 0, and `fn main → u8 { 42 }` should end with 42. The routine then returns a word beside what it was lent (`main_routine`), and `end_code` takes it.
4. The arguments of the command line, `args: List<Text>`. `Linux::Begins` says where they are, and `cat` reads them with code written by hand (`lib/x86/Thread/Programs/Cat` on `claude/outside-world`).
5. Tables of constants are in the segment that may be run. They could have one that may only be read. The format already describes it.

The first and the second make a program that one can use, and the second can begin as soon as `Standalone` is on master.

**Done when** a function such as `main` above, and `fn main → u8`, becomes a program that runs without `cc` or `ld`, with a theorem about the whole file up to its end.
