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
one in use. A project keeps its checked modules in `target/cache`.

`run` prints the answer of one function. An argument is a number, `true` or
`false`, or a list such as `10,20,12`. `watch` takes what `check` takes, looks
for changed files five times a second, and checks again after a change to a
file under `src` or to `heather.toml`.

In the code, `src/project.rs` reads `heather.toml` and decides which files belong
together, and `src/library.rs` finds the library. `tests/projects.rs` runs
everything with a copy of the program and its library outside the checkout.

## Without a project

The options below say by hand where imports start and where checked modules go.
Scripts in this repository use them.

```sh
heather-k1 check src --root src --cache .k1-cache --deny-axioms --json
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
(see [perf/README.md](../../perf/README.md)).
A wire output requires one entry and includes its imports. A denied
axiom anywhere in the import graph prevents publication. Without `--cache`,
each module is still checked in its own scope, in a temporary directory.

Errors print as `path:line:column: error: message` with the source line.

Check JSON reports numeric `checked_decls` (source declarations), `files`,
`cache_hits`, `cache_misses`, `axioms` and `elapsed_ms`. Shared files count
once. Both cache counts are zero when caching is disabled. Replay JSON
reports `entries`, `axioms`, `elapsed_ms` and `mode` (`ref` or `arena`).
Replay accepts `--fuel N` in either mode. The reference kernel checks
statements and definitions in order, then all proofs at once.

Formatting prints by default and keeps comments. `--check` exits 1
if any file needs changes. `--quiet` suppresses formatted text and
formatting differences while retaining errors. Commands exit 0 on
success and 1 on failure.

Use a trusted local cache. Stop all readers and builders before running
`gc`. A dry run copies segment files to temporary storage. Omit
`--dry-run` to delete orphaned registry sidecars.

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
    return at.way != 1;
}
```

In a project, `heather build` without a file compiles the functions in `exports` of `heather.toml`, and writes the object and the
header to `target`. The first build in a new cache checks `lib/native`, which takes about a minute.

- The output names the processors that the code is for: every 64-bit x86 processor, on Linux.
- An exported function can call others, and itself. A function that is called needs `register native` for its code in Heather. The header says how many bytes of stack a function
  uses, unless it calls itself, since then that depends on the arguments.
- A list is passed as a pointer and a number of items. `NULL` is fine for an empty one. A `Bool` argument is a `uint64_t` that is 0 or 1.
- A result with several constructors is a struct: `way` is the constructor's number. The comments in the header say what each one is.
- C can't pass proofs, so the caller has to meet the preconditions that the header lists. The proof says nothing about other calls.
- `--proof <file>` keeps the proof. It is a Heather module, and `heather check --root lib --deny-axioms <file>` checks it again.
- `--missing-facts` also says which facts would have made the code better, for example that `(x + y) & 255` is `x + y`, if `(x + y) <= 255` is known. It names the rules that fit but for a
  condition that the compiler doesn't know, and work that stays in a loop since it may not be allowed before it. After an `if` that tests a condition, it is known.
  A name such as `v5` stands for a value of a loop.
- [What the proof rests on](../../docs/trust-base.md#object-files) is short, and worth reading.
- An export with the name of a C library function, such as `memchr`, replaces it in the whole program. Compile the callers with
  `-fno-builtin`, or choose another name.
- If one function can't be compiled, nothing is written, and the message names it and says why. Not yet: tables of
  constants, more than six words of arguments, results that C can't receive in two registers, and very long functions.

### Functions on `Nat`

These still go through a C compiler, and nothing is proved about the result. The output says so. This way
[will be removed](../../issues/no-c-in-the-build.md). `--emit-c`, `--opt` and `--target` ask for it.

Save the following module as `sum.hthr`.

```text
inductive List<A> { Nil, Cons(head: A, tail: List<A>) }
fn add(a, b: Nat) -> Nat { match a { Zero => b, Succ(_, ih) => Succ(ih) } }
fn sum_u64(xs: List<Nat>) -> Nat {
    match xs { Nil => 0, Cons(x, tail) => add(x, sum_u64(tail)) }
}
```

```sh
heather-k1 build sum.hthr --export sum_u64 --obj sum.o --header sum.h --emit-c sum.c
cc caller.c sum.o -o caller
```

The header and C source outputs are optional. The object uses the host
`cc` or `gcc` calling convention. Use `--root <dir>` to set the import root.
The compiler stages all files before replacing each destination atomically.

```c
#include "sum.h"
int main(void) {
    const uint64_t xs[] = {10, 20, 12};
    return sum_u64(xs, 3) != 42;
}
```

Repeat `--export` for multiple closed functions with distinct valid C names.
`--opt` accepts `0`, `1`, `2` (default), `3` or `s`. Use `--target <triple>`
when the compiler supports `--target=<triple>`.

The CLI maps Nat to
`uint64_t`, two-constructor nullary enums to `bool` (first constructor false),
and the list layout above specialized to Nat to a pointer and element count.
Supply valid, aligned storage for the entire count. A null pointer requires
a zero count. List results append `uint64_t *out, size_t capacity` and return
the number of elements written as `size_t`.

CLI exports trap on invalid spans, insufficient capacity, arithmetic overflow,
or resource exhaustion. Simple scalar operations and recognized list length
and sum folds run directly. Other programs use a private 4096-slot arena,
including two slots per input list element plus call and fold storage. `*` and
most uses of `decreases` can't be compiled yet
([both limits](../../issues/c-backend-multiplication-and-memory.md)).
For recoverable faults and custom storage, use the Rust codegen API with
`ExportSpec::arena` set to true.

## Built-in owned kernels

On Linux x86-64, use GCC, `nm` and `sha256sum` to build a freestanding System V
object. Only `--obj` is required for the build.

```sh
heather-k1 build --owned sum --obj sum.o --header sum.h --emit-c sum.c --cert sum.cert
heather-k1 verify-cert --cert sum.cert --obj sum.o --emit-c sum.c --json
gcc caller.c sum.o -o caller
```

In `caller.c`, include `"sum.h"` and call `owned_sum(xs, count, seed)`.
See the [owned kernel contracts](../k1-owned/README.md) for span, aliasing
and arithmetic requirements. Use distinct output paths. The CLI accepts new,
empty or byte-identical regular files and refuses symlinks and hardlinks.
All outputs are staged before each file is atomically replaced.

The versioned text certificate records the kernel, symbol, declaration root,
SHA-256 digests of the replayed declaration, C and object, and zero undefined
symbols. Verification rebuilds the named kernel, checks `nm -u`, and requires
an exact match for the certificate and both files. Use the same compiler
toolchain because different GCC versions may produce different bytes.
This checks reproducibility and does not authenticate the publisher.
