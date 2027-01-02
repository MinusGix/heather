# The `heather` command

`heather --help` lists the commands, and `heather <command> --help` the options
of one. The binaries `heather` and `heather-k1` are the same.

## Projects

```sh
heather new hello
cd hello
heather check
heather watch
heather run main::sum 10,20,12
heather build
heather fmt --write
```

A project is a folder with a `heather.toml` and Heather files under `src`.
Without files, these commands are about the project around the current folder.
A file that you name belongs to the project it is in. `heather init` makes a
project of a folder that exists. [The design](../../docs/infrastructure/projects-and-packaging-design.md)
has the keys of `heather.toml`, a transcript, and the reasons.

`std` and the other library folders are found from the program:
`HEATHER_LIB_DIR`, then `../share/heather/lib` beside its `bin`, then `lib` in
a folder above it, which is how a checkout works. `heather --version` prints the
one in use. A project keeps its own checked modules in `target/cache`. Those of
the library are in `$XDG_CACHE_HOME/heather` or `~/.cache/heather`, for all
projects of a user. Deleting either folder is safe.

`run` starts [the program](#building-a-program) that a file with `fn main` is, or prints the answer of one function. An argument is a number, `true` or
`false`, or a list such as `10,20,12`. The function is compiled as
by `heather build`, and the kernel checks the same proof before anything starts. The
compiler also writes the small Linux program that calls the function, with a theorem about
it, and `src/run/start.rs` starts it. So neither a C compiler nor
a linker is needed. `watch` takes what `check` takes, looks
for changed files five times a second, and checks again after a change to a
file under `src` or to `heather.toml`.

In the code, `src/project.rs` reads `heather.toml` and decides which files belong
together, and `src/library.rs` finds the library. `tests/projects.rs` runs
everything with a copy of the program and its library outside the checkout.

## This processor

```sh
heather processor
```

measures what this processor takes for each thing and writes it into `processor.toml`. [How, and what it is for](../../profiles/README.md).
`src/processor/driver.s` is the program that it starts, and `driver.hex` the same in bytes. After a change of either, or of
`profiles/loops.txt`, run `scripts/clock --encode`.

## Without a project

The options below say by hand where imports start and where checked modules go.
Scripts in this repository use them.

```sh
heather-k1 check src --root src --cache .k1-cache --json
heather-k1 check src/main.hthr --root src --wire-out main.k1
heather-k1 replay --arena main.k1 --json
heather-k1 fmt --check src tests
heather-k1 fmt src tests --write
heather-k1 gc .k1-cache --dry-run
```

`check` and `fmt` accept files and directories together. Directories select
`.hthr` files recursively in sorted order, skipping nested symlinks. The files
of one project are checked together, with imports from its `src`. A file in no
project resolves imports from its own directory. Imports of `std` and the other
library folders work in both. With `--root`, no project is looked for, and
imports start in that directory before the library is tried. All inputs are
then one graph, and each module is checked once, as soon as its imports are.
`--timings` prints the slowest modules and the
longest chain of imports, which no number of cores can shorten.
`--profile FILE` writes what each phase and each declaration took as JSON,
and `--watch NAME` adds what was done for one declaration of the input
(see [perf/README.md](../../perf/README.md)). `heather run` takes the first two
as well, before the name of the function.
A wire output requires one entry and includes its imports. Axioms anywhere in
the import graph are refused by default (preventing publication); pass
`--allow-axioms` to allow them while still listing them. Without `--cache`,
the modules of a file in no project are kept in a temporary directory.

Errors print as `path:line:column: error: message` with the source line. `heather
check` goes on after an error:

```
$ heather check main.hthr
main.hthr:1:18: error: unknown name `nothing`
fn f(n: ℕ) → ℕ { nothing(n) }
                 ^^^^^^^
main.hthr:3:13: error: unknown name `missing`
theorem h : missing = 3 { Refl() }
            ^^^^^^^
main.hthr:1:1: note: `g` was not checked, since it uses `f`
2 errors in 1 file. 1 other file was not checked, since it imports one with errors
```

- A theorem whose proof fails can still be used, since it says the same.
- Every `?hole` is an error with its goal, also several in one proof.
- A file that can't be read to its end, or with an import that leads nowhere, shows only
  those errors. The rest would be about what is missing.
- Files come in the order of their imports, and at most 100 errors are printed.

Check JSON reports numeric `checked_decls` (source declarations), `files`,
`cache_hits`, `cache_misses`, `axioms` and `elapsed_ms`. Shared files count
once. Both cache counts are zero when caching is disabled. Replay JSON
reports `entries`, `axioms`, `elapsed_ms` and `mode` (`ref` or `arena`).
Replay accepts `--fuel N` in either mode. The reference kernel checks
statements and definitions in order, then all proofs at once.

For large libraries, `replay --max-nodes N` sets the limit on the number
of nodes in the wire file for either kernel. The default is 8,000,000.
The diagnostic quotes the count declared by the file. Check the source
of the file and the available memory before increasing the limit.
The reduction fuel, vector element, offset and declaration budgets stay
independent. `--partial` does not admit an oversized file.

Formatting prints by default and keeps comments. `--check` exits 1
if any file needs changes. `--quiet` suppresses formatted text and
formatting differences while retaining errors. Commands exit 0 on
success and 1 on failure.

Use a trusted local cache. Stop all readers and builders before running
`gc`. A dry run copies segment files to temporary storage. Omit
`--dry-run` to delete orphaned registry sidecars.

## Building a program

`fn main` becomes a program, without a C compiler or a linker:

```heather
import std::world;

fn main(out: &mut impl Write) → Result<Unit, Error> { out.write(b"Hello!\n") }
```

```sh
heather run hello.hthr
heather build hello.hthr && ./hello
```

In a project, `heather run` starts `main` of `src/main.hthr`, and `heather build` writes `target/<name>`.

- `main` is lent what it takes, each once at most: `args: List<Text>`, `input: &mut impl Read`, `out: &mut impl Write`, `errors: &mut impl Write` and `disk: &mut D` with `D: Files<R>`. The names say which one it is.
- **`out` normally has a page.** What is written waits there until it is 4,096 bytes, and the rest goes out at the end. So a loop that writes a million short lines is fine. If the last of it can't be written, the program says so and has the status for an error, whatever `main` has returned.
- **A type in place of `impl` is Linux itself:** `out: &mut Output`, `errors: &mut Errors`, `input: &mut Input<File<StandardInput>>` from `std::world::input` and `disk: &mut StandardDisk` from `std::world::disk`. An `Output` has no page, so each `write` is seen at once. That is for a program that shows something and then waits.
  A program with a vector, a `RoomVec`, gets its memory from Linux without asking for it, as much as it needs. If there is no more, it writes `out of memory` and ends with status 71. [An example](../../lib/native/examples/last_first.hthr), and [how it works](../../docs/native/program-memory.md#a-program-that-says-nothing-about-memory).
  To have the memory in its own hands, `main` takes `memory: &mut Growing` from `std::memory::memory::growing`: the memory that asks Linux when it has no room left. [An example](../../lib/native/examples/primes/on_linux.hthr).
- `StandardDisk` lends its page to one file at a time. Use `disk.open(name)` to read it and `disk.close(file)` to return it. The same code works for any disk with `fn main<R: Read, D: Files<R>>(disk: &mut D, …)`. A program that forgets to close a file is refused. A program still can't take both standard input and a disk.
- **Several open files or a file to write to.** Import [`std::world::split_disk`](../../lib/std/world/split_disk.hthr) and take `disk: &mut SplitDisk`. Each file is linear. Open it with the disk, read or write through the handle alone, then close it on the same disk.
  - `open_buffered(name)?` lends the 64 KiB input page to one `BufferedReadFile` until `close_buffered`. Use it with `Read` or [`copy(&mut src, &mut dst)`](../../examples/world/file_copy.hthr).
  - `open_write(name)?` creates the destination or **truncates** it. `WriteFile` implements `Write` and `close_write` returns a `Result` because a delayed write can fail. Use different files for source and destination, even when their path names differ.
  - `open_read(name)?` gives a `ReadFile`. Supply a scratch page to `read_into`, `read_line` or `copy_to`, then use `close_read`.
  - To [open all the arguments](../../examples/world/reverse_files.hthr) or [paste lines side by side](../../examples/world/paste_files.hthr), import [`std::world::read_files`](../../lib/std/world/read_files.hthr). It includes `SplitDisk` and `RoomVec`. Start with `let mut files := RoomVec::new<ReadFile>()` and register `defer disk.close_reads(files)` before the first open. The cleanup closes every file still in the vector on success and on error. Each file taken out by `files.pop()` must be closed separately or put back.
  - The disk uses `disk.page` for names and scratch space. It holds 4,112 bytes. For `read_line` the newline or the read that finds the end must fit too. With `SplitDisk`, even an `out: &mut impl Write` sends its writes at once.
- **Whole lines:** with `R: WholeLines` in place of `R: Read`, the files come in pieces that end where a line does. A line can have 16 MiB. A longer one is an error, `line too long`. The same as a type: `disk: &mut LineDisk` from `std::world::line_disk`.
- `for piece in &mut input { … }` gets what comes, in pieces of up to 64 KiB, until there is no more. A piece is a `Result<Text, Error>`, so `out.write(piece?)?` copies it, or leaves the function with what went wrong. The loop has to stand in a function that returns a `Result`, such as `main`.
- If it returns a `u8`, that is the exit status. Otherwise the status is 0.
- It can return a `Result<Unit, Error>`, or a `Result<u8, Error>` with a status. An `Err` is written to the errors as one line with the name of the program, such as `cat: no space left`, and the status is 1, or what `fn main::failed() → u8` gives.
- `out.write(text)` writes all of the text or says why it couldn't. The program above ends with 1 if its disk is full.
- `out.write(f"{name}: {n} lines\n")` writes a text with values in it: texts, errors and numbers of the type `u64`. It needs no memory for that, since the parts go out one after the other. The same for `errors`.
- The proof (`--proof <file>` keeps it) covers the whole file: when Linux starts it, the program asks for exactly what `main` asks for and then for its end, whatever Linux answers.
  `--pie` emits a position-independent static PIE executable (`ET_DYN` + `PT_DYNAMIC` `DF_1_PIE`), `--stack segment` puts the call stack in its own BSS segment so the binary does not depend on `RLIMIT_STACK`, `--contract <file>` writes the proved System Contract (`[checked]`/`[standard]`/`[presumed]`), and `--note` embeds the contract and a cycle-free source receipt inside page 0 (`PT_NOTE`, zero extra pages).
  [What it rests on](../../docs/trust-base.md#programs-that-heather-run-and-heather-build-start) is what is written down about Linux and the processor; [ELF object files and executables](../../docs/native/elf-design.md) covers the ELF64 format and roadmap.
- `args: List<Text>` has the arguments of the command line, without the name of the program. `match args { [word, name] => …, _ => … }` takes them apart. *Example:* `fn main(args: List<Text>, out: &mut impl Write) → Result<Unit, Error> { for a in args { out.write(f"{a}\n")?; } Ok(()) }`.
- Numbers in ℕ still need a machine representation. A long loop with [a number in the source](../../issues/constant-in-main-is-computed-by-the-kernel.md) can be refused. Recursive functions work under the default `--stack system` (and are refused under `--stack segment`, since no fixed number bounds their stack).

## Building a C-callable object

`heather build` compiles functions on machine words, `Bool` and lists of words, such as `u64` and `List<u8>`. The
compiler is written in Heather and proved correct, and the kernel checks the file before it is written.

```sh
heather build lib/native/examples/buffers.hthr --root lib --export sum --export memchr --obj found.o --header found.h
cc -fno-builtin caller.c found.o -o caller
```

```c
#include <stdio.h>
#include "found.h"
int main(void) {
    const uint8_t xs[] = {10, 20, 12};
    struct memchr_result at = memchr(xs, 3, 3, 20);
    printf("%d, and 20 is at %d\n", sum(xs, 3), (int)at.value);
    return at.way != memchr_Some;
}
```

In a project, `heather build` without a file compiles the functions in `exports` of `heather.toml`, and writes the object and the
header to `target`. The first build or run checks `lib/native`, which takes about a minute, once for all projects.

- The output names the processors that the code is for: every 64-bit x86 processor, on Linux.
- An exported function can call others, and itself. The others are written into it, but for those that call themselves. If all in one would be too much for a proof, `heather build` keeps some
  functions apart, and `--report` says which and why. `register native` keeps a function apart in any case, for example because others call it, too.
- The header gives a stack bound in bytes when the build can prove one. Recursion and calls to other objects can leave the bound unknown.
- A list is passed as a pointer and a number of items. `NULL` is fine for an empty one. A `Bool` argument is a `uint64_t` that is 0 or 1.
- A result with several constructors is a struct. Its `way` says which one it is, with names such as `memchr_None` and `memchr_Some` from the header.
- C can't pass proofs. So before anything else the code tests the preconditions that it can, the proofs inside of a struct such as `struct Digit { value: u64, small: value < 10 }`, and that a buffer that changes has no byte in common with another one. If a test fails, the program stops there with an illegal instruction (`SIGILL`).
  What can't be tested, such as whether a buffer is as long as the caller says, is assumed. The output and the header list both, and if a proof can't be tested, the output says which field or function is the reason.
- **Calling external C functions (`extern C fn`):** declare `extern C fn name [as "c_sym"](...) → R;` for external C symbols taking C ABI scalars (`u8`/`u16`/`u32`/`u64`/`Bool`), read-only or `&mut List<uN>` buffers, `Unit`, or plain structs of those (and returning up to 2 scalar words, structs, or enums; `&mut List<uN>` also synthesizes `<name>_len` proving length preservation). External C functions are kernel axioms — `heather check` / `wire` / `replay` refuse them unless `--allow-axioms` is passed, and standalone executables / `heather run` refuse them. In `heather build`, calls emit `SHN_UNDEF` / `R_X86_64_PLT32` references, with local `.text` wrapper stubs automatically checking `Bool` returns, enum discriminants, and decidable return refinements (`SIGILL` on violation) and preserving `&mut List<uN>` buffers (with caller `separate` anti-aliasing guards). Every imported C symbol, post-call check, and assumption is surfaced in CLI stdout, `.h` comments, `.rs` (forcing `pub unsafe fn` + `/// # Safety`), `--contract`, `--note`, and `--proof` (`heather check --allow-axioms` checks the generated `ExportedWithExternsOn[W]` proof).
- `--rust <file>` emits proved Edition 2024 Rust bindings (`pub mod raw` + safe/unsafe wrappers), `--archive <file>` packages the object into a proved GNU/SysV `.a` static archive, `--extern <name>[=<sym>]` leaves Heather callees as `SHN_UNDEF` / `R_X86_64_PLT32` references for zero-axiom multi-`.o` compositional linking, `--contract <file>` writes the proved System Contract, and `--note` embeds `.note.heather` metadata.
  The `--extern` option uses Heather’s internal calling contract. A C declaration alone cannot establish it.
  See the [zlib example](../../docs/surveys/c-zlib-migration.md#a-separate-check-through-the-heather-compiler).
  In an object with `--extern` imports and no C axioms, the note records
  `rela_pc32` for constants and `rela_plt32` for calls, with `imports=heather-internal`.
  The `abi=sysv-amd64` line describes calls to the exports. A stack
  bound can be a byte count or `unknown`. Older notes said `recursive`
  even when there was no known bound for a linked routine.
- `--proof <file>` keeps the proof. It is a Heather module, and `heather check --root lib <file>` checks it again (add `--allow-axioms` when the build imports `extern C fn` symbols).
- `--report` also says how well the optimizer did: a line for each function with the operations in a round of its loop before and after, what saved most and what is left, and three facts that would help most.
  `--report=sum` says all about one function: each step with the theorem behind it and its place in your file, each test that is gone since it always holds, and each fact that would make the code better, such as `(x + y) <= 255` for `(x + y) & 255`. After an `if` that tests a fact, it is known.
  With `import native::vectors;` in the file, plain loops can get the vector registers. The part "stays one by one" says which loop didn't, and why.
  `--report --json` prints that for every function, for a script. A name such as `v5` stands for a value of a loop. Gains are guesses, by a price for each operation. `--without RULE` compiles without a rule, so that one can measure it.
  The kernel runs the compiler for the proof, with at most 100 million steps for each function. `--report` names the functions that need more than 75 million, and `steps` in the JSON has the number for each. The report itself may take ten times as long. [More about it](../../docs/native/compiler-design.md#what-the-optimizer-says)
- [What the proof rests on](../../docs/trust-base.md#object-files) is short, and worth reading; [ELF object files and executables](../../docs/native/elf-design.md) covers the ELF64 formalization and roadmap.
- An export with the name of a C library function, such as `memchr`, replaces it in the whole program. Compile the callers with
  `-fno-builtin`, or choose another name. In a static program the C library calls the new one too, with its own arguments, and `memcmp` can then crash. So choose
  another name there.
- If one function can't be compiled, nothing is written, and the message names it and says why. A function on `Nat` is refused, since a `Nat` can be larger than any register: use `u64`. Not yet: changing a
  table of constants, a buffer as it was before it changed, results that C can't receive in two registers, and very long functions.

## Inspecting binaries and auditing foreign code

`heather inspect <file>` validates ELF64 executables, static PIEs, relocatable `.o` objects, and GNU/SysV `.a` archives against Heather's proved Layer-2 specification (error codes `0..=25`), reports W^X / NX-stack / RELRO / static-PIE security posture and symbols, and displays embedded `HEATHER` / `GNU` ELF notes (explicitly marked `UNVERIFIED CLAIM` unless backed by `--proof`).

```sh
heather inspect hello --notes --strict
heather inspect hello --proof hello.proof.hthr --replay
heather inspect foreign.o --audit --emit-proof foreign_audit.hthr
heather inspect foreign.o --proof foreign_audit.hthr --replay
```

- `--json` outputs a machine-readable report; `--notes` prints full decoded note payloads; `--strict` additionally requires W^X-clean segments/sections, NX stack, sound archive symbol tables, and zero refused functions under `--audit`.
- `--proof <file.hthr>` checks a certificate in Heather's kernel (refusing axioms unless `--allow-axioms` is passed; `--replay` runs standalone kernel wire replay) and proves byte-for-byte identity against `<file>` on disk.
- `--audit` (or `--audit-fn <sym>`) decodes relocation-free x86-64 `STT_FUNC` symbols in a foreign `.o` file inside Heather's kernel and automatically proves dual Intel+AMD decoding, memory safety, System V ABI / callee-saved / `DF=0` preservation, stack/buffer write-frame containment, termination (or unbounded partial safety `∀ k`), and multicore `X86Machine` soundness with zero axioms. `--emit-proof <file.hthr>` writes a standalone certificate whose symbol slices are kernel-bound to `ForeignAudit::object_bytes` via `Elf::Raw::func_bytes` and verifiable with `heather inspect <obj.o> --proof <file.hthr> [--replay]`.

