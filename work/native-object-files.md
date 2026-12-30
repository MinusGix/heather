---
title: Object files with proved code that C can link
reviewed: 2026-12-25
---
## Done when
`heather build` gives a C program every function that the new compiler can compile, with a proof about the exact file, and nothing goes through C.

## Evidence
- `heather build buffers.hthr --export sum --export memchr --obj found.o --header found.h` works for functions on machine words, `Bool` and buffers, also for those that call others or themselves. The kernel checks the file before it is written, and `--proof` keeps the proof.
- The C path is gone, with its crates, commands and tests. `heather run` uses the same code and checks the same proof before it starts anything.
- The program that `heather run` starts has a theorem of its own, from its first instruction to the system call that writes the result (`Elf::Runs`), for all arguments. The kernel checks that the bytes which are started are the ones that it is about. What is assumed about Linux is one statement, `Elf::Started`, and it is proved that it can hold.
- Which test a precondition gets doesn't depend on imports, and if it gets none, the output names the function without code: [[build-finds-other-instances]].
- Preconditions that code can decide are tested at each call. So are the proofs inside of arguments, such as the size of a `Rows<32, 32, u32>`, and that a buffer that changes has no byte in common with another one. If a test fails, the program stops before anything changed. The theorem covers this for all calls. The rest is listed as assumed.
- A test links `sum`, `memchr`, `memcmp` and `lower_bound` into C programs in three ways and compares them with plain C, also for empty buffers and for buffers that end at a page which can't be read. Others call one function of each shape, and make each kind of test fail.
- A file names every routine and the tables for people, too: `gdb` stops at `helper::mix`, and `objdump` shows the tables as data. Nothing rests on these names.
- A file has each routine once: the exported functions, what they call, and the tests. Each has a theorem of its own, and `file_there` joins them for the whole file.
- A function that can't be compiled is refused by name and with the reason. So is a `spec fn`, and a file with an axiom.
- There is one way to load imports, on demand, and a module is elaborated once. So an error is the error of the file: [[loading-on-demand-misses-facts]]. A file with one mistake that imports all 502 modules of `lib/std`, in three orders, gives that mistake each time. Wrong arguments of `heather run` are refused before anything is compiled.
- Small wrong files are refused, and a file with a symbol at the wrong place is proved to break the claim (`lib/native/examples/object.hthr`).
- `fn main(out: &mut Output) → u8` becomes a program without a linker: `heather build main.hthr` writes it, `heather run main.hthr` starts it, and its proof goes from the first instruction to the exit status. A test starts one with an output that is full, and it ends with the status that `main` gives for that.
- `fn main<R: Read>(input: &mut R, out: &mut Output)` with `for piece in &mut input { … }` becomes a program too, a small `cat`. Tests give it an empty input, a page, several pages, a slow pipe and a directory.
- `fn main(args: List<Text>, out: &mut Output)` gets the arguments of the command line, and nothing is copied. Tests give it none, empty ones, one of 100,000 bytes, and 3000 of them.

- A `main` that returns `Result<Unit, Error>` or `Result<u8, Error>` writes its error as one line and ends with status 1. That the line is `why.text` is a theorem (`lib/std/world/tells.hthr`).
- `heather build` finds the functions that have to be routines, generic ones too: one for each list of types that the program calls them with. So `cat` for any disk and any outputs compiles as it is written.

## Remaining
- Full capability and ELF64 status lives in [docs/native/status.md](../docs/native/status.md) and [docs/native/elf-design.md](../docs/native/elf-design.md) (Waves 6–7 landed separate `.rodata`/`.data`/`.bss`, `SHT_RELA` `PC32` + multi-`.o` `PLT32` `--extern`, `--pie`, `--stack segment`, `--rust`, `--archive`, `--contract`, `--note`, and `ExtraSection` format passthrough).
- A debugger shows the names of all routines, but compiler-generated DWARF `.debug_line` and `.eh_frame` CFI payloads are not emitted yet.
- `heather run` and `heather build` startup latency (opening modules and loading x86/native): [[proof-loads-what-it-mentions]].
- Unifying single-function `heather run f args` onto `Standalone` (closes the last Rust CLI I/O trust gap; waits on recursion in `Standalone`).
- Heather can't call foreign C functions yet: [[c-functions-are-axioms]].

## Decision
Numbers in ℕ kept in words [wait](../docs/native/numbers-in-words.md) until a real program asks for them. Questions 25, 26 and 29 to 31 at the end of [section 12 of the design](../docs/native/compiler-design.md#questions-about-object-files), and 27 and 28 in [representations](../docs/native/representations-design.md#questions-for-minus), each with a recommendation. The answers to 20 to 24 are there too.

## Resume
The generic `cat a b c` compiles, with arguments, a disk and a `Result`. [What a compiled program has](../docs/language/outside-world-design.md#what-a-compiled-program-has).
`examples/world/cat.hthr` as it stands: [[executables-without-a-linker]] lists what is missing. The first is a page in front of the outputs, so that texts can be joined.
After that, tables of constants in a section that nobody may run: describe it in `Elf::read` first, then add it to `Linked`.

## Handoff
- Overview and roadmap for the ELF64 formalization (objects, executables, gaps, unification, loader portability, Rust trust gaps, external test suites, `k1` replay): [docs/native/elf-design.md](../docs/native/elf-design.md).
- `lib/native/object/`: `format` (what a file means), `write`, `linked` (what is assumed about the linker), `placed` (the routines of a file, each once, and that they are a program in memory), `exported` (the claim), `guarded` (the tests in front of the code, and the theorem), `outcome` (what the command asks the kernel). [What it rests on](../docs/trust-base.md#object-files).
- The tests: `lib/native/guard.hthr` finds those of the preconditions, `lib/native/clear.hthr` and `lib/native/machine/separate.hthr` are about buffers. `machine/guarded.hthr` proves what code with a guard does, and `machine/handed.hthr` says it for any buffers of a caller.
- `lib/native/executable/`: `format` (what a program's file means, and writing one), `started` (what is assumed about Linux), `starts` (that it can hold), `arguments` (the values of a call as words and bytes), `start` and `program` (the start code, and the file for a call), `called`, `answer` and `begins` (from the first instruction to the call, and from there to the output), `runs` (the claim), `outcome` (what the command asks the kernel).
- Where the line to machine code is: `lib/native/machine/compiled.hthr` says what a program in memory does (`InMemory`, `answers_there`), for any layout. `object/placed.hthr` shows that a file is one. `compile_native` lays a program out by itself for `examples/machine.hthr`.
- `crates/k1-cli/src/build/native.rs` is the command, and `crates/k1-cli/tests/objects.rs` the tests. `Client::elaborate` in `crates/k1-modules/src/lazy.rs` elaborates one source and evaluates it, starting from what the ones before it have loaded. `heather run --timings` says where the time goes.
- [[many-imports-rescope-names]] is the time, [[native-reader-long-functions]] the limit on one function. [[recursion-with-a-proof-parameter-runs-out-of-steps]], [[certificates-bundled-with-a-binary]] and [[foreign-code-checked-properties]] came up on the way.
