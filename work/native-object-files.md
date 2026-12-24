---
title: Object files with proved code that C can link
reviewed: 2026-12-24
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
- 50fad5656 is ready. It has claude/next 59fe881b4. The full `scripts/test` ran on 903fb618d, the merge before it: 1204 passed, 2 failed, 17 ignored, and the lints pass. The two were the counts of the formatter in `k1_in_k1`, which claude/next has repaired since. On 50fad5656 `k1_in_k1`, `growth`, `diagnostics`, `front_door`, `library` and `editor_incremental` pass. All of `lib/` checks with `--deny-axioms` (43,469 declarations in 1,397 files on the merge, and from an empty cache on 903fb618d, with 1,938 in 25 files of `lib/c0`), and no module is elaborated twice.

## Remaining
- A file has one section, the code, with the tables of constants in front of it. There are no relocations.
- A debugger shows the names of all routines, but no lines of the source. There are no tables for unwinding (`.eh_frame`), so it guesses who called one.
- A called function needs `register native` in Heather first, as the reader says.
- `heather run` takes 1.5 seconds and a build of five functions 4. Most of it is opening all modules and loading the model of x86: [[proof-loads-what-it-mentions]]. The first one of a user takes about a minute.
- The theorem about the program of `heather run` ends at its first system call. [[executables-without-a-linker]] says what is missing for programs of one's own.
- Heather can't call C yet: [[c-functions-are-axioms]].

## Decision
Questions 25, 26 and 29 to 31 at the end of [section 12 of the design](../docs/native/compiler-design.md#questions-about-object-files), and 27 and 28 in [representations](../docs/native/representations-design.md#questions-for-minus), each with a recommendation. The answers to 20 to 24 are there too.

## Resume
Tables of constants in a section that nobody may run: describe it in `Elf::read` first, then add it to `Linked`.

## Handoff
- `lib/native/object/`: `format` (what a file means), `write`, `linked` (what is assumed about the linker), `placed` (the routines of a file, each once, and that they are a program in memory), `exported` (the claim), `guarded` (the tests in front of the code, and the theorem), `outcome` (what the command asks the kernel). [What it rests on](../docs/trust-base.md#object-files).
- The tests: `lib/native/guard.hthr` finds those of the preconditions, `lib/native/clear.hthr` and `lib/native/machine/separate.hthr` are about buffers. `machine/guarded.hthr` proves what code with a guard does, and `machine/handed.hthr` says it for any buffers of a caller.
- `lib/native/executable/`: `format` (what a program's file means, and writing one), `started` (what is assumed about Linux), `starts` (that it can hold), `arguments` (the values of a call as words and bytes), `start` and `program` (the start code, and the file for a call), `called`, `answer` and `begins` (from the first instruction to the call, and from there to the output), `runs` (the claim), `outcome` (what the command asks the kernel).
- Where the line to machine code is: `lib/native/machine/compiled.hthr` says what a program in memory does (`InMemory`, `answers_there`), for any layout. `object/placed.hthr` shows that a file is one. `compile_native` lays a program out by itself for `examples/machine.hthr`.
- `crates/k1-cli/src/build/native.rs` is the command, and `crates/k1-cli/tests/objects.rs` the tests. `Client::elaborate` in `crates/k1-modules/src/lazy.rs` elaborates one source and evaluates it, starting from what the ones before it have loaded. `heather run --timings` says where the time goes.
- [[many-imports-rescope-names]] is the time, [[native-reader-long-functions]] the limit on one function. [[recursion-with-a-proof-parameter-runs-out-of-steps]], [[certificates-bundled-with-a-binary]] and [[foreign-code-checked-properties]] came up on the way.
