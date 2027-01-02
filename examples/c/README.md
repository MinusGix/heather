# Proving something about C that already exists

See [what Heather can check](../../docs/surveys/c-features.md) for the
feature tables, compiler comparisons, current coverage and open problems.
For short proof examples, a [guide to the C tactics](tactic/README.md)
shows how to follow a pointer through a copy, discharge common memory
goals, and recheck a whole proof buffer against fixed imports.
To prove a setter without writing a Heather module, [infer a contract
from one C file](record/README.md#infer-a-contract-from-one-file).
To try a source edit, [compare two complete files](record/README.md#compare-two-files).
Heather reads the declarations, checks Clang's layout measurements and
proves what happens to the heap under both Linux and Windows data models.
Add [`--compile all`](record/README.md#check-the-compiled-files) to prove
the effect of each compiled function through its x86-64 return. Use
`--object` to try an object you already have.

Try this from the root of the checkout. You need Python 3.11 or later, Clang,
GNU binutils and a Linux x86-64 development environment. Set `CLANG` to the
executable name if it has a version suffix.

```sh
cargo build --release -p heather-k1-cli
python3 examples/c/check.py
```

This re-reads eleven read-only C functions in [the benchmarks](../../bench/programs),
checks their graphs against [loaded.hthr](loaded.hthr) and checks the proofs.
Four functions have the same bodies under different names. It also reads a
byte copy and a caller that searches the copy. A change to a source file or its
interpretation needs review. `--write` deliberately replaces the generated files.
Use `--out target/c-results` with a fresh directory to keep the objects,
generated claims and replay files. The default uses a temporary directory.
For the proofs alone, with no Clang, run
`target/release/heather check --root . examples/c`.

The shortest path through the example is [find_byte.c](../../bench/programs/find_byte/find_byte.c),
[its graph](loaded.hthr) and [the proof](search.hthr).
At instruction 1 the right side of `&&` reads a byte **only if** the left side was true.
The proof follows this instruction for every index. A separate proof connects the
answer to an existing implementation that examines blocks of 64 bytes.

For actual library builds, see [zlib](#compare-a-real-library),
[proving a return expression directly from C and machine code](#compare-32-bit-expressions),
[changing a C contract without changing the executable](../../docs/surveys/c-identical-objects.md),
[checking the same text in CompCert and Cerberus](../../docs/surveys/c-libuv-clight.md),
[decoding your own object](#decode-an-existing-function),
[replacing the wrapper first](#replace-the-wrapper-first),
[two inlined SQLite calls](#check-two-inlined-calls-in-sqlite),
[the libuv inventory](#repeat-the-libuv-experiment),
[the combined report](#compare-body-proofs-and-frame-proofs),
[the exact rule for replacing a string copy](#check-an-overlapping-string-copy),
[a replacement inside a public API](#check-the-public-error-name-caller),
[Windows jump tables and the Linux result](#check-the-windows-error-switches),
[one store across compilers](#follow-a-store-through-a-linked-caller),
[one changed comparison](#change-the-timer-comparison),
[allocator callbacks](#follow-allocator-callbacks) and [the two
Clang targets that disagree](#compare-enum-clients).

## Load a function

From the repository root, choose a new output directory.

```sh
python3 examples/c/read.py bench/programs/find_byte/find_byte.c find_byte --load target/my-search
```

This checks the definition against the expanded C, then replays the proof
in the arena kernel. Open `loaded.hthr` to see `C::Imported::find_byte`
and `C::Parsed::find_byte`. The latter reads the function with the types
in `C::Header::find_byte`. Beside it `expanded.i` contains the input
to Clang's parser, `loaded.k1` is the replay file and `receipt.json` records
the build and the result. A failed check leaves the receipt marked
`unchecked`. Success establishes the import. Use the graph in a separate
proof to establish what the function does.

`--load` tries readers for read-only functions, byte procedures,
forwarders and 32-bit return expressions. To select one explicitly,
add `--source-proof`, `--procedure`, `--driver` or `--scalar`.
The record experiment uses the dedicated zlib command below. To emit
just a graph and choose your own file names, use the following form.

```sh
python3 examples/c/read.py bench/programs/find_byte/find_byte.c find_byte \
  --save-input target/find.i --receipt target/find.json > target/search_graph.hthr
target/release/heather check --root . target/search_graph.hthr
```

Select a **definition** by name. One translation unit may contain other functions.
Supply `-I dir`, `-D NAME=value`, `--sysroot dir`, `--std gnu11` or `--target mingw` as
needed. The defaults are C17 and `x86_64-pc-linux-gnu`. The other targets are
`x86_64-w64-windows-gnu` and, with `--target windows`, `x86_64-pc-windows-msvc`
in Clang's freestanding mode. You have to provide any required platform headers.
The receipt records the command lines, Clang version and SHA-256 digests of the
source file, expanded input and generated module. The declaration intervals
are byte offsets in the expanded input, including the start and excluding the
end. Use the slot table to match arguments and locals to declarations, even
when names repeat. The expanded file can contain private headers.

To explore a translation unit, pass `--list` in place of the function name.
Each row gives a candidate and its dependencies or the first obstacle.
It labels procedure, driver and scalar candidates. Check them with `--load` before
relying on them.

For a rejected definition, [the diagnostic](obstacles.py) quotes
a short excerpt of the expanded line. Try

```sh
python3 examples/c/read.py bench/programs/parse_decimal/parse_decimal.c parse_decimal --source-proof
```

Here the general reader stops at the `_Bool` result. In the expanded
input the offset starts at zero, and the line and byte column start
at one. A nearby GNU line marker can point back to the original file
and line. This is only a hint, especially with macros. If a helper
prevented the import, follow the printed call path. For an unresolved
external function, the excerpt shows the reference that required it.
Nothing was checked if selection failed before Heather ran.

The Clang route can follow a local helper into a header. For example,
the following translation unit contains a macro, a `static inline`
definition and an early return. Look at `Parsed::clip` and
`Parsed::job` in the generated `loaded.hthr` and at `dependencies`
in the receipt.

```sh
demo=$(mktemp -d)
cat >"$demo/clip.h" <<'EOF'
#define LIMIT 3
static inline unsigned clip(unsigned x) {
    if (x > LIMIT) return LIMIT;
    return x;
}
EOF
cat >"$demo/job.c" <<'EOF'
#include "clip.h"
unsigned job(unsigned x) { unsigned y = clip(x); return y; }
EOF
python3 examples/c/read.py "$demo/job.c" job --load "$demo/proof"
```

`Source::read_internal` checks the storage class and whether the
definition explicitly says `inline`. The helper belongs to this
translation unit. Its successful import makes no promise about a
callable external symbol, or whether a compiler inlined the call.
The GCC catalogue route can also select a local definition in its
main source file. It does not search included headers for helpers.

For an existing build, add `--database build/compile_commands.json`. If the
source was compiled more than once, pass `--entry N` for the chosen zero-based
index in that file. Use a trusted database. [The selector](compile_commands.py)
works with a subset of POSIX compilation commands. It invokes the compiler
as an argument vector in the recorded directory and refuses unknown flags.
It keeps the preprocessor of the selected build. By default Clang parses the result.
By default the reader makes a conservative warning check. For a database
entry whose real build allows warnings, `--build-warnings` follows the
build flags and records the diagnostics. Use it with `--load` or `--receipt`.
It still rejects parse errors.

For a large translation unit, `read.py` [indexes](clang_index.py)
the top-level declarations in one seekable Clang JSON dump. It decodes
each declaration once, then seeks back for the requested definition,
earlier declarations and callees. This keeps the declaration IDs from
one Clang process. The dump is temporary and may contain private headers.
Choose a `TMPDIR` with room for it. The receipts give its size in
`dump_bytes`, the top-level count in `selection.declarations` and the
number of extra reads in `selection.reads`. [SQLite](../../docs/surveys/c-sqlite-frames.md#selecting-one-helper)
is a worked example. `--list` and plain `audit.py` inventories visit all
definitions. Project-specific callbacks that inspect the whole tree
still request it in memory.

If another compiler drives the build, preserve its flags, include order, definitions,
working directory and generated headers. For example, use GCC's preprocessor directly.

```sh
gcc -std=c17 -E bench/programs/find_byte/find_byte.c -o target/gcc.i
python3 examples/c/read.py target/gcc.i find_byte > target/gcc_graph.hthr
diff -u target/search_graph.hthr target/gcc_graph.hthr
```

An input ending in `.i` goes straight to Clang's parser. Keep the original
preprocessing command alongside the receipt in this case. Even after preprocessing,
GCC or Microsoft extensions can have different meanings or fail to parse.

For the smaller grammar a second reader can check the bytes of the caller and
all its local callees too.

```sh
python3 examples/c/read.py bench/programs/find_byte/find_byte.c find_byte \
  --source-proof > target/search_checked.hthr
target/release/heather check --root . target/search_checked.hthr
```

This adds each expanded definition and a proof by computation. Heather's
[small parser](source/read.hthr) must produce the same typed graph. Compare
the [seven benchmark definitions](source/bench.hthr), [zlib leaf](source/zlib.hthr)
and [caller](source/caller.hthr) with the [results](source/results.hthr).
The [typedef reader](source/typedef.hthr) starts with an empty scope.
For example, glibc spells `uint8_t` using `__uint8_t`. Both declarations
have to be present in the proof. For each function, `type_source` in
the receipt gives the data model, declaration text, byte ranges,
digests, underlying C types and widths. The declared types must also
meet this dialect's width rules for `uintN_t`, `size_t` and `z_size_t`.

This works for a single named unsigned integer per typedef, with
ordinary specifiers or a previous alias. Multiple declarators, implicit
types without a source declaration and ambiguous definitions can stop
the import. Use `--list` to see potential graphs. The declaration check
happens on `--load` and when emitting a source proof, procedure or driver.
Preprocessing, selecting those ranges, the target data model and
completeness of the surrounding scope still require review.

### Load with clang-cl

On a Linux host, set `CLANG_CL` to the exact `clang-cl` program
in a trusted compilation database. Keep `CL` and `_CL_` unset.
Each entry must use an `arguments` array. The reader supports
`.c`, `/TC`, `/std:c11` or `/std:c17`, `/I`, `/D`, `/U` and
[a selection of build options](compile_commands.py). Give the
output as `/Foname.obj` in one argument. It refuses Windows shell
quoting, response files, C++ inputs and unknown switches. It also
refuses a second object output. The two passes run in the recorded
directory, first `/E` and then `/Zs` with the expanded input in
`cpp-output` mode. The same driver supplies both passes and the
target macros. Set `--build-warnings` to retain the build's warning
policy and save diagnostics.

The [DLL example](#compare-function-addresses-in-a-windows-dll)
makes a small database you can try without a Windows SDK. After the
build, pick one of the two definitions and its object.

```sh
d=target/c-identity
python3 examples/c/read.py "$d/pair.c" find_in_lanes \
  --database "$d/compile_commands.json" --load target/cl-loop --prove-as find_byte
python3 examples/c/validate.py target/cl-loop "$d/pair.obj" --out target/cl-object
```

`clang-cl` uses Clang's implementation of the MSVC driver interface.
Microsoft's `cl.exe`, SDK headers and runtime would need separate tests.

### Load with GCC alone

When the selected build uses GCC, add `--gcc-info` to a database load.
For example, in a zlib build with a compilation database you can run

```sh
python3 examples/c/read.py "$ZLIB/compress.c" compressBound \
  --database "$BUILD/compile_commands.json" --entry "$INDEX" \
  --gcc-info --load target/gcc-size --prove-as compressBound
```

Set `GCC` or `MINGW_CC` to the driver used to build that entry. Choose
the index of the compile job for `compress.c`. GCC checks the expanded
file with the build's warnings and emits its `-aux-info` catalogue.
[The selector](gcc_load.py) uses the function's name and source line,
GNU line markers and file-scope declaration boundaries. Heather
[reads the typedefs](source/typedef.hthr) and constructs the program
from the quoted C. No Clang installation or JSON tree is needed.

Inspect `C::Candidate::Reading`, `Imported` and `Parsed` in `loaded.hthr`.
`receipt.json` records the compiler's prototype, definition spans,
typedef bytes and catalogue digest. The widths on this route are
computed in Heather. Only `--prove-as` adds a behavioral claim.

This route takes a main-file definition with a simple declarator,
no quoted literals in the body and one unsigned name per typedef line.
It can read `__extension__ typedef` from the MinGW headers. It checks
local calls for the `compressBound` proof by also selecting
`compressBound_z`. It does not collect a general call graph or a
driver's external declarations. Check the surrounding declarations,
linkage and target before applying a result to a real program.

## Replay the imported function in both kernels

The complete first-match proof can start at the file on disk. Run this
from the repository root with Clang on the path.

```sh
cargo build --release -p heather-k1-cli --bin heather
cargo build --release -p heather-k1-modules --example proof_slice --example proof_edit
python3 examples/c/read.py bench/programs/find_byte/find_byte.c find_byte \
  --both --load target/read-first --prove-as find_byte
python3 examples/c/read.py examples/c/select/inclusive.c smaller \
  --both --load target/read-minimum --prove-as minimum
```

The first contract includes the short-circuit condition. At `i == n`
the [branch proof](search.hthr) uses only the failed bound test. At an
earlier index it must prove that the byte exists and that comparing the
promoted operands agrees with the byte comparison. The second example
proves a [two-argument result](select/extremum.hthr) with no loop.
To check the result in RAX as well, follow the
[source and object proof](select/README.md) for GCC and Clang on ELF
and COFF, including a saved object from a different compiler.
For an edit that changes the comparison, see
[two definitions with the same result](tactic/README.md#prove-the-same-result-with-a-different-test).

`--both` adds two requirements to `--load`.

1. The [function proof](function_proof.py) for the unsigned reader
   checks the selected [typedef declarations](tactic/headers.hthr) in
   order, tokenizes each definition and
   [infers the typed statement](tactic/translate.hthr). On the Clang
   path the emitted graph must agree with the one read from the AST.
   With `--database … --gcc-info` Heather constructs the graph directly.
   The statement proof also works on the actual definition of a local
   callee when the loader selects it. Other readers use their usual
   import equations.
2. After replaying the full file in the arena, `proof_slice` follows
   every selected `Parsed` theorem, the contract when requested and
   their dependencies. Both kernels must replay `loaded/proof.k1` with
   zero axioms, unfinished entries or blocked dependents. The reference
   budget is 40 million steps per declaration. A failure to finish
   leaves the status `unchecked`. See `checked.proof` in `receipt.json`
   for the roots, proof hash and separate replay times on success.

Try `python3 examples/c/loader_checks.py --mingw` with Clang, GCC and
MinGW GCC installed. Omit `--mingw` to skip the cross GCC. The same
macro and two typedefs yield a 64-bit minimum on Linux and a 32-bit
minimum on Windows. The same four configurations check the first matching
byte, a sorted partition point, two sums, a dot product, population count,
FNV-1a and a [user-supplied recurrence](#prove-a-fold-over-an-array). The test deliberately
disables Clang on both GCC paths. It also tries to change the nominal type
while keeping its width on Linux, and to pass a reversed selection as a
minimum.

In [binary search](binary.hthr) the proof that `xs[m]` is in range
depends on the two changing bounds. The elaborator now shares this
proof across uses of the loop step. With the original C and Heather
programs, `agrees` took 16,407,426 reference steps and `divides`
17,948,331 in a local replay. Previously both exceeded the 40 million
step budget. Agreement requires a valid prefix. The partition theorem
also assumes that prefix is sorted.

The compiler commands, the choice of intervals in `expanded.i`,
the target model and the correspondence between those intervals and
the build are external inputs. The proofs start at the quoted bytes.
They concern the accepted fragment and its execution model. They do
not validate the preprocessor or the generated machine code.

## Prove a fold over an array

For [`score.c`](syntax/score.c), say how each byte should affect the running
score. You can change the names of the C variables. In the claim `acc` always
means the previous score and `x` means the next element.

To discover the recurrence, give the reader the file and function.

```sh
python3 examples/c/read.py examples/c/syntax/score.c score \
  --load target/auto-score --infer-fold
python3 examples/c/fold_ask.py target/auto-score --out target/auto-answers \
  --ask '7, 32 * acc + (x + acc)'
```

The [proposal](fold_proof.py) uses the integer initializer and one scalar
assignment to the accumulator. It recognizes `array[index]` and `+=`.
Heather checks the proposed formula against the typed instruction and
checks the **whole loop**. For example, changing `j++` to `j += 2` leaves
the proposal alone, but the proof fails. The [tests](fold_checks.py)
compare the generated module, its complete export and the selected proof
byte for byte with the explicit request below, for Clang targeting Linux
and Windows and for GCC and MinGW without Clang.

To check your own intended behavior, supply the recurrence explicitly.

```sh
python3 examples/c/read.py examples/c/syntax/score.c score \
  --load target/read-score --fold 7 'acc * 33 + x'
python3 examples/c/read.py bench/programs/sum/sum.c sum \
  --load target/read-sum --fold 0 'acc + x'
python3 examples/c/read.py bench/programs/fnv1a/fnv1a.c fnv1a \
  --load target/read-mix --fold 0xcbf29ce484222325 '(acc ^ x) * 0x100000001b3'
```

Both fold options request both kernels automatically. For every list `xs` whose length
equals the 64-bit count, [`Contract::Folds`](contract/folding.hthr) proves the
only result of the selected C function is `xs.foldl(combine, initial)`.
That includes zero iterations. The first example uses 32-bit arithmetic,
the other two use 64 bits. Each `x` is zero-extended to the return width.
Constants must fit that width. Parentheses and binary `* + - ^ |` use C
precedence. The claim language has no implicit signed arithmetic, casts or
calls. The C expression still undergoes the reader's promotions and conversions.

The proof checks two initializations, the unsigned `i < n` guard, one
[accumulator update](tactic/README.md#prove-an-accumulator-update), the
increment by one and the final return. A [common loop proof](reduce.hthr)
accounts for every read and for the index fitting even on the last increment.
Try `--fold 7 '32 * acc + (x + acc)'` in a fresh directory. The
[assignment rule](tactic/calculate.hthr) finds the expression in the
actual instruction and the ring tactic proves the new formula gives
the same 32-bit result even on overflow. Change it to `--fold 7 '(acc + x) * 33'`
and the update fails. The difference is `-32 * x`. [Other controls](fold_checks.py)
change the seed, guard, stride and return. A different loop shape or a
bitwise identity can require a separate proof.

To [try many updates and get checked counterexamples](contract/ask.md),
reuse the import. On `[1]` the first proposal below gives 264 while C
returns 232. The second proposal agrees on every input.

```sh
python3 examples/c/fold_ask.py target/read-score --out target/score-answers \
  --ask '7, (acc + x) * 33' --ask '7, 32 * acc + (x + acc)'
```

This command exits 1 because one proposal is false. Omit `--ask` to ask
interactively, then press Ctrl-D to export and replay the proofs.
You can also [replace the C definition](contract/ask.md#replace-the-c-function)
in the same session with `replace examples/c/syntax/rearranged.c`.

For `--both --prove-as fnv1a` the selected result in both kernels is the
same byte recurrence as above. There is also a separate theorem relating it
to the existing [Heather implementation](../../bench/programs/fnv1a/fnv1a.hthr).
That theorem uses the benchmark's large natural literals and is checked in
the full arena replay only. The receipt identifies it as `arena_only`.
The two-kernel recurrence uses [symbolic digits](expr/hex.hthr) throughout.

## Reuse a proof on the definition you just loaded

If you expect this function to behave like one of the proved examples,
use `--prove-as`. Here the C function has another name.

```sh
python3 examples/c/read.py bench/programs/find_in_lanes/find_in_lanes.c find_in_lanes \
  --load target/first-match --prove-as find_byte
```

Open `target/first-match/loaded.hthr`. Inside `C::Candidate` the
declaration `Parsed::find_in_lanes` checks the import. The final theorem
`verified` says [`Contract::First(Subject::find_in_lanes)`](contract/search.hthr).
For any readable prefix of `n` bytes the only result is the index of
the first requested byte, or `n` if absent. It agrees with Heather's
64-lane search. The proof covers every input satisfying the contract without
unrolling the loop to a fixed bound.

| Value for `--prove-as` | Proof required of the loaded source |
| --- | --- |
| [`minimum`, `maximum`](select/extremum.hthr) | Exact unsigned extremum of two arguments of the same width, including ties. |
| [`find_byte`, `lower_bound`](contract/search.hthr) | First match or the partition point in a sorted prefix. |
| [`checksum`, `sum`, `dot`, `fnv1a`, `count_bits`](contract/folds.hthr) | Agreement with the existing Heather function at the indicated widths. |
| [`compressBound_z`, `compressBound`, `gz_intmax`](contract/zlib.hthr) | Saturating size, the wrapper with either callee on LP64 or LLP64, or the constant 2147483647. The wrapper needs `compressBound_z` in the same translation unit. |
| [`write_be32`](contract/network.hthr) | Write a 32-bit word most significant byte first to an unaligned four-byte destination. Used on SQLite's four assignments. |
| [`copy_bytes`, `copy_find`](contract/memory.hthr) | Copy a disjoint range preserving its neighbors, or search that copy with either implementation of the search. With initialized destination bytes the caller also allows replacing the copy. |

The `find_byte` contract also applies to the [early return](early.c).
In that case [the proof](contract/early.hthr) checks the new statement
tree and transfers the result through the [change to the loop](#compare-two-versions).
It checks both returns. In particular, changing just the inner return
to `return n;` fails even though the definition still imports.

For a value-returning function the [general rule](contract/result.hthr)
requires a matching typed graph. It then proves that the **statements
parsed from your bytes** run to the stated answer and cannot return
anything else, including a fault, under the contract. The proof checks
variable slots, so parameter and local spellings can change. For a
procedure it checks the typed action and qualifiers. The forwarding
caller must also match the parameter names and ordered external
prototypes in the example.

A different computation can have the same behavior and still need a
new proof. Failure to apply a rule gives no verdict. For example the
[controls](check.py) accept a renamed search using a macro and custom
typedefs. Changing `!=` to `==` keeps a valid import but loses the
proof. Only a completed check and arena replay get the status
`contract checked` in `receipt.json`. These are source results. Use
the separate object checks below for compiled code.

For example, to prove the 32-bit `uLong` wrapper in a 64-bit Windows
build, set `ZLIB` to a zlib 1.3.2 checkout and `MINGW_ROOT` to the
directory containing the target's `include/sys/types.h`. This worked
with Clang 22 and the MinGW-w64 headers on Linux.

```sh
python3 examples/c/read.py "$ZLIB/compress.c" compressBound \
  --target mingw --sysroot "$MINGW_ROOT" \
  --load target/size-win64 --prove-as compressBound
```

The receipt should say `Contract::LLP64` and give `uLong` width 32.
In `Header::compressBound` look for the upstream declaration of `size_t`
followed by `typedef size_t z_size_t;`. On both targets `z_size_t` has
64 bits. The separate `uLong` declaration gives it the target's `long` width.
Omit `--target` and `--sysroot` on x86-64 Linux with a fresh directory
to check `Contract::LP64` instead. For actual MinGW preprocessing
use `x86_64-w64-mingw32-gcc -std=c17 -E "$ZLIB/compress.c" -o target/size.i`
and pass that `.i` to the same command with `--target mingw` alone as
the target setting.

## Compare two versions

The [original search](../../bench/programs/find_byte/find_byte.c) and
[edited search](early.c) have different graphs. The edited one moves
half of the loop condition into the body. It returns early on a match.
From the repository root, use fresh output directories.

```sh
python3 examples/c/read.py bench/programs/find_byte/find_byte.c find_byte \
  --load target/before --prove-as find_byte
python3 examples/c/read.py examples/c/early.c find_byte --load target/after
python3 examples/c/compare.py target/before target/after \
  --rule split-guard --prove-as find_byte --out target/compare
```

Open `C::Change::same` in `target/compare/comparison.hthr`.
The [comparison](contract/compare.hthr) proves that for all arguments
the two statement trees have the same finite answers and modeled faults.
[The loop rule](flow/guard.hthr) checks short-circuit evaluation and the
early return. The proof works for any number of iterations. The two
runs can take different numbers of steps.

Open `C::Change::kept` to see the [first-match theorem](contract/transfer_search.hthr)
applied to the edited program. [The transfer](contract/transfer.hthr)
checks that the original loop emitted the instructions in the original
proof. It then uses the relation between the two executions to prove
the result on the new statements. Omit `--prove-as` to use the general
rule on another pair of loops.

[`compare.py`](compare.py) checks the input hashes and byte intervals in
each `receipt.json`. It quotes both inputs in one proof. It re-reads the
unsigned types and statements without executing `loaded.hthr` or trusting
either earlier proof. It uses the saved `expanded.i`, even if the checkout
has changed. Check the selection, build and scope assumptions in **both**
receipts. This compares computations in the fragment. ABI compatibility,
binary dispatch and interactions with other translation units need
separate checks.

| Option | What the proof needs |
| --- | --- |
| `--rule same-graph` (default) | The same typed instructions after parsing both inputs. Try the two searches in `find_byte.c` and `find_in_lanes.c`. |
| `--rule split-guard` | The loop patterns above, with identical initialization, tests in the same order, body and result expression. |
| `--rule write-be32` | [One four-byte writer and one byte swap followed by a copy](#check-two-inlined-calls-in-sqlite), in that order, with the same name and storage class. This compares the affected region and all other live bytes. |

The first two options and the concrete example below accept value
functions without local calls. A rejected comparison is inconclusive.
To check a **difference**, supply the exact arguments as a JSON array
and both expected answers. This time the edited search returns the
length when it finds a match.

```sh
sed '0,/return i;/s//return n;/' examples/c/early.c > target/changed.c
python3 examples/c/read.py target/changed.c find_byte --load target/changed
python3 examples/c/compare.py target/before target/changed \
  --witness '[[65],1,65]' 0 1 --out target/difference
```

[`Different`](contract/witness.hthr) proves both programs can finish,
each answer is unique and the answers differ. Each argument is an
unsigned number or an array of them. The proof recovers the exact
numbers from their machine widths. Changing the requested byte to
`321` cannot stand in for `65`. Use `--steps N` for longer examples.
This budget of graph steps (default 16) only applies to `--witness`.
It bounds the search for two executions. Their uniqueness follows from
the statement semantics independently of that budget.

### Check the machine code for each version

With GCC, Clang and a fresh output directory, run

```sh
python3 examples/c/edits.py --out target/search-edits --controls
```

Add `--windows` to include MinGW GCC and Clang targeting Windows
x64. Use `--wine` to include those files **and** run the clients under
Wine. Set `GCC`, `CLANG`, `MINGW_CC` or `WINE` for versioned tools.
This experiment recognizes particular instruction sequences from
GCC 14 and Clang 22. Other output needs a new proof.

The driver prepares three versions of `find_byte` at `-Os` and
`-O2`. For each it saves the expanded C used for compilation, import
receipt and object. Open `cases.json` for the text bytes, digests
and counts. Each build's `receipt.json` includes the actual commands.
The caller is built once per ABI. Its counts compare the return to
`memchr` and to the length. See the [results and conditions](../../docs/surveys/c-source-survey.md#did-the-compiler-preserve-the-edit).

In `edits.hthr`, follow one `new_checked` proof from the selected
C to the entire object file. [`Case::implements`](edits/file.hthr)
connects a return in the x86 model to the unique result of those
parsed statements on a readable prefix. [`Case::on_machine`](edits/machine.hthr)
states the loading and execution requirements. The `for_…` theorems
pair an edited definition with **the other compiler's original object**
on the same ABI. On every input where the search can legally finish
the wrong edit returns the length. [`differs`](edits/difference.hthr)
says precisely when this loses the original guarantee.

Look at the [read requirement](object/prefix.hthr). The caller
can supply all `n` bytes, or just enough to reach a match. The
harness tests `NULL` with zero length and `{65, 0, 255}` with needle
255 and length `SIZE_MAX`. Neither case reads beyond the available
bytes in the source. The second one distinguishes the two answers
with only three bytes. The proof also covers source inputs which
would attempt a missing read. No behavior of the compiled code is
required on those inputs.

To see the [typed proof of all outcomes](first/domain.hthr)
without a C compiler, replay it in both kernels. The import below
includes [the graph for the changed return](first/wrong.hthr) and
the proofs about both original and edited statements.

```sh
printf 'import examples::c::first::wrong;\n' > target/search-outcomes.hthr
target/release/heather check --root . --cache target/k1-cache \
  --wire-out target/search-outcomes.k1 target/search-outcomes.hthr
target/release/heather replay --arena --json target/search-outcomes.k1
target/release/heather replay --json target/search-outcomes.k1
```

Each replay checked 4,459 entries with zero axioms, unfinished
or dependent entries. This starts at the typed programs. The
larger `edits.py` experiment checks the connection to the expanded
C and executable instructions with the arena kernel.

`--controls` also tries a different source, object, predicted layout
and ABI, one at a time. Each has to fail in the intended declaration.
An additional control puts two searches with identical instructions
in one object. The certificate has to reject the other symbol's
address and a relocation that overlaps the requested bytes.

### Decode an existing function

When you have only an object, or the source reader stops, try
[`lift.py`](lift.py). It accepts a list of names or `--all`. For example,
with GNU binutils, a release build of Heather and a new output directory,
run

```sh
gcc -std=c17 -Os -c bench/programs/find_in_lanes/find_in_lanes.c -o target/lanes.o
python3 examples/c/lift.py target/lanes.o find_in_lanes --out target/decoded --controls
```

Open `receipt.json` and look for `decoded`. Follow `entry` to the
namespace in `lifted.hthr`. For each success you get

* `checked`, a [proof](object/lift.hthr) of the symbol, file offset,
  bytes, relocation check and instruction list. GNU `objdump` suggests
  the partition. Heather decodes the actual bytes for the modeled
  Intel and AMD processors with the listed features.
* `program`, a `Program` ready to use in an execution proof, given
  sound rights, the CPU features and the bytes at a load address.
* `destinations` and `branches`, the [direct targets](object/targets.hthr)
  and whether **all** are instruction starts in this interval. Offsets
  are relative to its beginning, modulo 2⁶⁴. A jump to a different
  function can make this false in valid code. This checks `Instr::flow`'s
  64-bit relative jumps, conditional jumps and calls. It says nothing
  about fallthrough, indirect transfers, returns or reachability.

For ELF64 the default is the exact symbol. For ordinary AMD64 COFF
the next primary symbol in the section or the section end bounds the
interval, which may include alignment bytes. For clang-cl `/Gy` the
reader also handles a [whole NODUPLICATES contribution](object/packaged.hthr).
For an ordinary object you can give one name with `--offset` and
`--length` in bytes. Use this to check part of a larger function.
For example, after [the Linux libuv build](#repeat-the-libuv-experiment)
and [shift experiment](#replace-an-overlapping-byte-shift), the GCC
14 build here accepted the following interval.

```sh
python3 examples/c/lift.py target/uv-linux/gcc/CMakeFiles/uv_a.dir/src/inet.c.o \
  inet_pton6 --offset 0x190 --length 23 --linked target/ipv6-linux/gcc_gcc_loop \
  --out target/ipv6-code
```

You can add `--linked PATH` for an unstripped ELF or PE executable.
`same` checks equality to the measured bytes and `loaded` uses those
bytes. This relies on the executable's symbol and section map from
binutils. A relocation that can affect the selected instructions, a
different linked byte or an unsupported relocation kind stops this
route. Add `--link-map` as described below to check relative relocations.
Use `--feature NAME` to propose additional CPU requirements from
[`Feature`](../../lib/x86/Config/Feature.hthr). The features recorded
need not be minimal.

`--all` tries the distinct `T` and `t` names from `nm` other than
those starting with `.` or `$`. If a batch fails to elaborate, it
splits the batch. Success requires a checked proof and a full arena
replay. A partial inventory exits successfully only with `--all`.
Check `status` and the individual reasons in `symbols`. An interrupted
run stays `unchecked`. `--controls` tests changes to one decoded
function, preferring one with relocations. No command
here executes the object. These theorems leave the behavior open.
For a proof of what the loop returns, continue below.

To use the same checker on **all translation units in one source
directory** of an existing [audit](#audit-an-existing-build-with-gcc-and-clang),
run `python3 examples/c/lift_build.py target/my-audit/inventory.json /path/to/src --out target/decoded-build`.
The [libuv results](../../docs/surveys/c-libuv-decoded.md) show how to
pair the rows with proofs of behavior. Keep the inputs unchanged
and use a trusted inventory with one build per file.

### Decode a linked function with relative relocations

Keep the linker's map and local symbols. This Linux example has an
ordinary call followed by a tail call on GCC 14. Neither function
needs annotations.

```sh
p=target/two-calls
mkdir -p "$p"
printf '%s\n' 'extern int next(int);' \
  'int twice(int n) { return next(next(n)); }' \
  'int nonzero(int n) { return n != 0; }' > "$p"/unit.c
printf '%s\n' 'extern int twice(int);' \
  'int next(int n) { return n + 1; }' \
  'int main(void) { return twice(1) != 3; }' > "$p"/main.c
gcc -std=c17 -O2 -c "$p"/unit.c -o "$p"/unit.o
gcc "$PWD/$p"/unit.o "$p"/main.c -Wl,--discard-none,-Map,"$p"/unit.map -o "$p"/client
python3 examples/c/lift.py "$p"/unit.o --all --linked "$p"/client \
  --link-map "$p"/unit.map --controls --out "$p"/mapped
```

Look for `twice` in `mapped/receipt.json`. Compare `relocation.before`,
`relocation.fields`, `relocation.values` and `linked.bytes`. The
[reader](relocate.py) derives proposed addresses independently of
the displacements under test. The object label must match the map.
Use `--map-object 'path/from/the.map'` for a relative path or an
archive member. Keep the actual input object as the first argument.

In a mapped proof, `matched` [checks](object/relocated.hthr) the
original bytes, symbol, every applicable relocation field, the address
calculation and the entire reconstructed interval. `matched.changes`
gives the signed displacement equation at any common bias. `matched.same`
proves equality outside the fields and any checked opcode changes.
`checked` adds the decode. `program` uses the bytes at that bias.
`installed` derives them from loading the reconstructed object.
Section placement, symbol resolution and reading the
executable are external inputs. This does not check a linker, a
dynamic loader or the behavior of `next`.

For a mapped function larger than 2,400 bytes or 460 instructions
starting at the symbol, [the generator](lift_parts.py) proposes cuts
between instructions. `Part0::matched` and its siblings check the
relocations. [`Parts::join`](object/partition.hthr) requires adjacent
intervals in the same object and section, with one address book,
feature set and load bias. `checked` ties the combined width to the
symbol and supplies one `program` and `installed` theorem for the
whole routine. `destinations` still uses byte offsets from the original
entry, including edges across cuts. For a routine with all direct
targets inside, [`Index::join`](object/starts.hthr) checks that they
land on instruction starts. This says nothing about indirect targets.
The receipt binds the imported modules too. With `--controls` and
a single such routine, expect five refusals for repeating, reordering
or omitting a part, changing the length and changing a target list.

For `lift_build.py` use the same two options and name all selected
objects by absolute path at link time. The new columns in `symbols.csv`
include field and changed-byte counts. Pass the same two options to
`--reuse`. It checks the saved proof inputs and hashes against the
object, image and map. A fresh run also replays the proof. Large
sets of functions are checked in separate files, each with a full
replay. Follow the `proof` column for each one.

### Decode every object in one libuv build

After [building libuv](#repeat-the-libuv-experiment), select one
`audit/inventory.json`. This uses every translation unit, including
platform files. The linker receives each object explicitly so even
functions unused by the client have addresses. This is a **new link**
of the audited objects. It does not run the resulting application.

```sh
inventory=target/uv-linux/gcc/audit/inventory.json
out=target/linked-linux-gcc
python3 examples/c/lift_libuv.py "$LIBUV" "$inventory" --out "$out" --link-only
python3 examples/c/lift_libuv.py "$LIBUV" "$inventory" --out "$out" --resume
```

The first command alone makes `whole` (`whole.exe` on Windows) and
`whole.map` for use with `lift.py`. Windows Clang needs the same
`--sysroot` as the build. Omit `--link-only` for a single command
with a fresh output path. Checking all the symbols can take hours.

Inspect `objects.json` for empty and partial units, `symbols.csv`
for each verdict and `objects/` for proof sources, logs and receipts.
A fresh run checks saved inputs and replays each accepted proof before
discarding the large `.k1` files. Use `--keep-wires` to retain them.
`--resume` trusts earlier local receipts, checks the saved file hashes
and reuses completed units, including partial ones. Add
`--retry-incomplete` to check every symbol again in units with at least
one missing verdict. The previous receipts move to `retry-*/previous/`
after each new attempt. Use a new directory for a fresh check of all
units. A decode establishes no C behavior by itself.

For [the four-build comparison](../../docs/surveys/c-libuv-linked.md),
use destinations `$runs/linux-gcc`, `$runs/linux-clang`,
`$runs/windows-gcc` and `$runs/windows-clang`. Give the inventory
command the two parent directories containing `gcc/audit/inventory.json`
and `clang/audit/inventory.json`. The command verifies hashes and
indexes existing local proof receipts. It requires completed runs.

```sh
python3 examples/c/linked_inventory.py "$LIBUV" "$linux" "$windows" "$runs" \
  --compare docs/surveys >target/linked.csv
```

Omit `--compare docs/surveys` to use your own source inventory.
The comparison checks the original 571 symbol identities and the
source keys and text symbol availability in the earlier body study.

An [actual linker rewrite](../../docs/surveys/c-libuv-relaxation.md)
in `uv_loop_init` changes how the callback pointer reaches RDX. To
compare both instruction forms, repeat the Linux link with `--no-relax`
and give `relax_link.py` both images and maps.

### Replace the enclosing-loop calculation in a callback

In [libuv](#repeat-the-libuv-experiment), `uv_loop_init` passes
`&loop->wq_async` to `uv_async_init`. On notification, `uv__work_done`
subtracts the field offset to recover the loop. Would reading
`handle->loop` instead reach the same mutex?

```sh
python3 examples/c/owner_clients.py "$LIBUV" --linux target/uv-linux \
  --windows target/uv-win --sysroot /usr/x86_64-w64-mingw32 \
  --out target/uv-owner
```

Omit `--windows` and `--sysroot` for Linux alone. This runs trusted
build commands and executables. [The input reader](owner_inputs.py)
checks three expansions against each build, compiles layout probes,
rebuilds all three units and compares `.text` with the audited objects.
It changes just the expanded assignment in `threadpool.c`. The original
links use the audited object itself. The driver keeps the link maps,
instructions, relocations, expanded C and both sets of executables.

Look in `receipt.json` for two observations per link.

- [The ordinary client](owner/client.c) queues 256 requests on each
  of two live loops and checks all 512 completions. It checks the
  installed callback and back pointer before and after the run and
  on every completion. Concurrent notifications can coalesce.
- A separate executable intercepts `uv_mutex_lock` and calls the
  real lock. It starts no workers. With empty queues it directly
  invokes the installed callback for the four combinations of
  enclosing loop and stored pointer, `00 01 10 11`, restoring the
  pointer after each call. The two off-diagonal inputs deliberately
  violate libuv's invariant. The original chooses `0011` and the
  replacement `0101`. No wrapped code enters the ordinary link.

`check.py --cerberus` interprets [a smaller control](owner/subobject.c)
at both placements, including uninitialized, detached and expired
cases. These inputs belong in the interpreter. The client tests and
layout probes alone establish no source or instruction theorem.

Use the retained inputs for a separate source proof.

```sh
python3 examples/c/owner.py target/uv-owner --controls --out target/uv-owner-proof
```

The driver rereads the selected C, probes, object and link digests.
In `source.hthr` look for e.g. `LinuxGccClang::entry` for a GCC
registration and Clang callback. [The reader](owner/read.hthr) consumes
the selected declarations, registration, initializer stores and both
callback prefixes through the first call. The [entry theorem](owner/entry.hthr)
assumes a [successful registration](owner/install.hthr), including
permission to write through the common handle type and preservation of
both fields up to notification. A matching offset does not grant that
permission. The [replacement criterion](pointer/owner.hthr) concerns
the argument passed to the lock. It requires the stored pointer to the
same live owner. `limited` rules out the original subtraction when the
available character range begins at the handle itself.

The controls change 18 inputs on the first pair, including a mismatched
member, a different callback, a changed cast, the wrong load, overlapping
slots and an out-of-range member. They must fail the indicated claims.

For a direct comparison with the instructions, add `--linked` and
choose a fresh output directory.

```sh
python3 examples/c/owner.py target/uv-owner --linked --controls --out target/uv-owner-linked
```

Open `linked_linux.hthr` or `linked_windows.hthr`. Each
`C::Object::Work::Observed::<pair>::versions` binds both inputs to the
measured source edit and the two linked functions. Apply
[`Versions::both`](owner/versions.hthr) with the registration and
[entry conditions](owner/linked.hthr). The executions can have different
stacks, object addresses and load biases. Each reaches the named lock
with the address of the same C field, the recorded spills and return
address, and the same low four bits of RSP as at callback entry. For
the replacement, the pointer must be represented in memory and the
entry pushes must miss that slot. Section placement, symbol resolution
and loading are external inputs.

The extra controls ask for twelve false claims on **each** callback.
They change the lock name, return offset, displacement, relocation
index, symbol, destination, saved register, frame size, mutex offset,
either the member or load offset, and each of the two register values
needed after the call. They leave the measured code alone.

### Start at the call that registers the callback

Use the same uninstrumented links as above. This checks both callback
versions and also follows the caller and initializer. The two proofs
share one source edit and one measured layout per pair.

```sh
python3 examples/c/owner.py target/uv-owner --handoff --controls --out target/uv-registration
```

Open `registration_LinuxGccClang.hthr` and find `study`. In this pair
GCC built the caller and initializer. Clang built the old and new
callbacks. The two arguments to `study` are specifications for the two
links' external calls. [The call rule](object/perform.hthr) requires
an implementation proof when the call is reached. See
[the service obligations](owner/services.hthr) and
[the platform proof](owner/platform.hthr).

1. Apply [`Comparison::install`](owner/handoff.hthr) at the four
   instructions ending with the call in `uv_loop_init`. Given the
   permissions, addresses and successful service results, both links
   reach the instruction after the callback store. The proof derives
   the contents of the owner and callback slots from the writes.
2. For arbitrary service results, use [`Assembly::initialize`](owner/setup.hthr).
   An existing Linux watcher skips both calls. A new watcher needs
   `eventfd` and `uv__io_init_start`. A negative result takes the
   corresponding error path. The proof stops on entry to that handler.
   On Windows the writes start at the entry of `uv_async_init`.
3. Apply [`Comparison::lock`](owner/handoff.hthr) at a later invocation
   through the stored callback. Supply preservation of the typed
   fragments and the two byte ranges, the live objects and the new
   stack conditions. Other memory can change. This proves which mutex
   the two executions pass to `uv_mutex_lock`. The schedule, the
   intermediate code and continuous lifetime remain obligations.

The additional rejection tests cover each compiler's registration code.
In separate Linux executables, the following observer checks the first
and second handles and forces a real `eventfd` failure with a process-local
file limit. These are observations about the service calls.

```sh
python3 examples/c/owner_watch.py "$LIBUV" target/uv-linux target/uv-owner --out target/uv-watch
```

### Prove the wrapper called by the callback

Start from the same [libuv builds](#repeat-the-libuv-experiment). Use
trusted sources and commands. Omit the Windows arguments for Linux alone.

```sh
python3 examples/c/relay_inputs.py "$LIBUV" --linux target/uv-linux \
  --windows target/uv-win --sysroot /usr/x86_64-w64-mingw32 --out target/uv-locks
python3 examples/c/relay_proof.py target/uv-locks --controls --out target/uv-wrappers
```

[The first driver](relay_inputs.py) reads the respective `thread.c`,
asks the build compiler to check pointer and function types, compares
rebuilt text sections and links [a mutex client](owner/mutex.c). For
Linux it links another version dropping just the check of the return
value from `pthread_mutex_lock`. A child with an error-checking mutex
really takes the error path. Core dumps are disabled in the driver.

[The second driver](relay_proof.py) checks the inputs again and proposes
a Heather module per profile. In `linux_gcc.hthr` look for
`uv_mutex_lock`, then the proof called `transfer`.

```hthr
by c_guard(program, Cold::program, by c_call(definition.call), by c_call(b"abort"))
```

The [reader](relay/read.hthr) consumes the whole selected definition,
including which parameter goes to which function. The [rules](tactic/routes.hthr)
check the imported names, original bytes, relocation records and the
destinations of the decoded instructions in a particular link. The
[guard rule](tactic/guard.hthr) checks the stack operations, EAX test,
sense of the branch, both call sites and rejoin with the caller. Clang
uses the same proof with `program` for both calls. GCC's second call is
in another symbol in the same object.

- [Guard::enter](relay/guard.hthr) reaches the provider, including for
  a lock that may block indefinitely. [Guard::observe](relay/status.hthr)
  takes a particular provider return preserving the outer return slot.
  [Guard::run](relay/status.hthr) accepts a returning provider contract.
  A zero result returns to the caller. Any nonzero result reaches the
  linked entry for `abort`. The proof stops there.
- [Tail::jump](relay/transfer.hthr) proves that the Windows jump through
  an import slot and the edited Linux direct jump transfer the entire
  register and memory state except RIP. The Windows target is read
  from memory. Its association with a running DLL is a loader obligation.
  [Tail::run](relay/forward.hthr) carries an explicit provider contract
  back to the original caller.
- [The replacement theorem](relay/equivalent.hthr) for an integer
  provider equates the sets of source outcomes exactly when every
  returned status is zero. In the ordinary client the edit appeared
  harmless. With `PTHREAD_MUTEX_ERRORCHECK`, relocking reported
  `EDEADLK` and the original process died of `SIGABRT`. The edited
  procedure returned. The test uses real pthreads in both cases.

The four profiles gave twenty guarded wrappers, six Windows tails and
two edited Linux tails. The 28 deliberately altered claims include
inverted branches, different callees, bad field indices and wrong C
arguments. The driver checks the rejection locations. A large symbol
lookup can fail with a generic kernel rejection instead of the
short diagnostic. The OS implementations, blocking behavior, thread
interleavings and loader bindings remain external.

### Continue from registration to the lock provider

Use the [ordinary queue links](#replace-the-enclosing-loop-calculation-in-a-callback)
and the [wrapper run](#prove-the-wrapper-called-by-the-callback) built
from the same inventories.

```sh
python3 examples/c/owner_provider.py target/uv-owner target/uv-locks \
  --out target/uv-providers --controls
```

[The driver](owner_provider.py) takes the host's audited `thread.c`
object and locates the lock in **each queue executable**. It checks
the hashes of the actual image and map against the callback's. The
standalone mutex experiment supplies source and object evidence. Its
link addresses would be wrong here.

In `WindowsGccClang/providers.hthr` the [binding tactic](tactic/mutex.hthr)
applies twice, once to each linked version of the callback. The main
claim is `C::Object::Work::Observed::WindowsGccClang::providers`.
It imports `registration.hthr` and `locks.hthr` from the same directory.
The C edit moved `uv_mutex_lock` by 64 bytes in this pair. Substituting
the previous version's proof still gives a valid wrapper with the right
name and calling convention. It fails at the call destination.

Apply `providers.registration.install` to derive the two registrations.
Supply the [handoff](owner/handoff.hthr) and [access conditions](owner/provider.hthr)
at the actual notification, then apply `providers.reaches`. In both
executions the provider receives the address of the **same live C field**,
mapped separately in each link. The proof records a readable return
word with an ordinary continuation, stack alignment relative to callback
entry, and a clear direction flag. On Linux the endpoint is the resolved
call target for `pthread_mutex_lock`, typically a PLT entry. On Windows
it is the current contents of the `EnterCriticalSection` import slot.
Success, scheduling and mutual exclusion require additional contracts.

To time edits, build [proof_edit](tactic/README.md#edit-a-proof) and
add `--rounds 15`. The driver times the small module with the other two
fixed, then compares its full export byte for byte against the fresh
proof replayed above. The receipt separates setup, first check and
repeat samples. Changing the imports requires a fresh session.

To follow the successful path through the inline queue code, the
unlock wrapper and the first loop test, use the
[queue experiment](queue/README.md#check-the-instructions-between-lock-and-unlock).
To continue through all the removals, the request completion, the
optional counter updates and the return to the caller, see
[the combined checks](notify/README.md).

For the other end of this path, [start at `uv_queue_work`](submit/README.md).
Follow the parameters into the embedded job and [resolve both handlers in
the same executable](job/README.md). Use the actual stores to prove
registration at the compiled completion call. The [field assignment
guide](writes/README.md) shows the underlying proof in isolation.

Inside the pool, [check the worker's lock protocol](threadpool/README.md)
on the complete nested loops. Follow a counterexample up to the
first bad call and compare the linked function across compiler pairs.

### Continue from a lock reply

Import `examples::c::owner::finished` alongside the checked pair.
The result depends on what the provider promises.

| What you have | What you can prove |
| --- | --- |
| An entry reached by `providers.reaches` and a particular service reply | [`Provider::observe`](owner/complete.hthr) follows that reply through the wrapper. The postcondition names the same service state, register value and source outcome. |
| A returning implementation for each reached provider | [`Extension::run`](owner/finished.hthr) starts both machine paths at their respective callback entries. The service specification receives the same C field address in both executions. Each contract maps it through its own live layout. |
| A provider that gives only successful replies | `Completion::resumed` proves each path resumes at the byte after its callback's lock call, with the pre-call stack pointer and the memory left by the provider. |
| A provider that determines its reply and final state at the given input | `Completion::compare` proves the two replies, resulting service states and source exits agree. This also allows a deterministic error. |

On Linux the provider must preserve the outer return word. The
error code is taken before Clang's `pop rax`. The failure path ends
at the named handler. On Windows there is no integer status from
`EnterCriticalSection` and no second return to simulate. The common
`HasReturned` contract covers RBX, RBP and R12–R15. The Windows
[reply contract](owner/reply.hthr) also requires RDI and RSI to
survive. The [callback proof](owner/linked.hthr) checks that its
saved base plus the mutex displacement and a second register both
give the lock argument. [A successful return](owner/complete.hthr)
preserves these two expressions. A Linux continuation cannot rely on
RDI or RSI surviving the call.
The [source comparison rules](relay/answers.hthr) can be used
independently of the two executables or any termination claim.

### Prove the queue operations inside the callback

After a successful lock, `uv__work_done` moves the shared queue to a
fresh local head. [Import ten real inline helpers](queue/README.md)
and compare the move with a shorter sequence of pointer updates.
The [ring proof and measurements](../../docs/surveys/c-libuv-queue.md)
cover arbitrary lengths, a singleton counterexample, all 120 statement
orders and the cost of checking one edit against a saved library.
The traversal rule allows client callbacks to change object lifetimes
provided they preserve the remaining queue and the client invariant.

### Check an object you already have

Use the output of `--load` with an existing x86-64 ELF or COFF object.
Here Clang reads the definition under its original name and GCC provides
the code. Run from the root with a fresh output directory.

```sh
src=bench/programs/find_in_lanes/find_in_lanes.c
python3 examples/c/read.py "$src" find_in_lanes --load target/loaded-loop
gcc -std=c17 -Os -c "$src" -o target/loop.o
python3 examples/c/validate.py target/loaded-loop target/loop.o --out target/loop-check
```

[The validator](validate.py) needs GNU binutils. It never invokes
the object. It checks a source interval and the unsigned typedefs
from the saved `expanded.i`. It ignores the proposed graph in
`loaded.hthr`. Both the original and the early return are eligible.
For another spelling or name, try loading that definition and
compiling an object that exports its name.

A symbol can be in the middle of `.text`. [The lookup](object/leaf.hthr)
checks the file tables, symbol, length, applicable relocations and bytes.
On COFF the proof supplies the instruction length. On ELF it also has
to agree with the symbol size. The check can fail even if the two
functions agree, for example when the compiler generates an instruction
sequence without a proof. This is a check of the supplied pair.
It does not prove which source was used to compile the file or which
address a later client calls.

By default the validator [generates two path proofs](search_paths.py)
from disassembly hints. Inspect `point` in `validated.hthr`. It
proposes which registers hold the index, bound and needle at the
byte comparison. `decoded` has to prove the instruction list
decodes from the quoted bytes. `entry` and `step` must then account
for all branches. [`Checked::on_machine`](validation/machine.hthr)
takes the resulting `accepted` certificate back to the x86 model.
It assumes the checked bytes at the entry address and the stated
execution, memory and call conditions.

The rule covers scalar loops with one byte comparison against
memory, unit increments and no calls. For the unoptimized builds
[the stack reader](spill_paths.py) proposes where the compiler
saved the arguments, index and sometimes the old frame pointer.
The [stack proof](spill/certificate.hthr) checks the actual
addresses and widths. It keeps the return word out of the writable
area and preserves memory outside it. See
[the machine theorem](spill/machine.hthr) for the hypotheses.
The optional
`--known-layout` mode uses [a smaller collection](edits/select.hthr)
of hand-proved instruction sequences. Both methods still check
the source and the symbol. A refusal by one says nothing about
the other's ability to prove the same pair.

### Replace a search without changing its caller

Try a GCC loop with stack locals and a Clang early return with
register locals. Use a fresh directory for the two imports.

```sh
mkdir -p target/c-examples
before=bench/programs/find_byte/find_byte.c
after=examples/c/early.c
python3 examples/c/read.py "$before" find_byte --load target/c-examples/before
python3 examples/c/read.py "$after" find_byte --load target/c-examples/after
gcc -std=c17 -O0 -c "$before" -o target/c-examples/before.o
clang -std=c17 -O3 -c "$after" -o target/c-examples/after.o
python3 examples/c/exchange.py target/c-examples/before target/c-examples/before.o \
    target/c-examples/after target/c-examples/after.o --out target/c-examples/pair
```

Open `pair/exchange.hthr`. If `use_second` proves
[`Meets`](validation/exchange.hthr), the second provider satisfies
the first definition under the caller's old allowance. `use_first`
checks the reverse direction. A failed size comparison proves only
that the proposed allowance is too small for this certificate.
Try the common allowance in `old_build` and `new_build`. Both
prove the first definition, even when the two sources differ.

The allowances in `receipt.json` are bytes below the incoming
stack pointer and bytes after the return address. They are
conservative. The caller must lend those bytes and install the
selected code. A successful comparison alone does not say which
address the linked caller reaches.

### Check returns and memory access

You can also start without a source file. [This checker](frame.py)
tries every global text symbol in each supplied object. It uses GNU
`nm` and `objdump`, the release Heather binary and a fresh output
directory. For example, start with a checkout of libuv 1.52.1
at `$CTOP/libuv` and run from the Heather root.

```sh
for compiler in gcc clang-22
do
  build="target/libuv-$compiler"
  cmake -S "$CTOP/libuv" -B "$build" -DCMAKE_C_COMPILER="$compiler" \
    -DLIBUV_BUILD_TESTS=OFF -DLIBUV_BUILD_BENCH=OFF -DCMAKE_BUILD_TYPE=Release \
    -DCMAKE_EXPORT_COMPILE_COMMANDS=ON "-DCMAKE_C_FLAGS_RELEASE=-O2 -DNDEBUG"
  cmake --build "$build" --target uv_a
done
python3 examples/c/frame.py target/libuv-{gcc,clang-22}/CMakeFiles/uv_a.dir \
  --out target/frames --controls
report=target/frames/frames.json
python3 examples/c/frame_diff.py "$report" "$report" \
  --left-root target/libuv-gcc --right-root target/libuv-clang-22 \
  --out target/frames.csv
```

The example uses Bash brace expansion. Add `--symbol uv_stop` to
`frame.py` for a single setter. If each report contains one build,
omit both root options. A duplicate name on one side is ambiguous.
Missing symbols and any pair with fewer than two proofs are marked
incomplete. [The results](../../docs/surveys/c-frames.md) include
the first obstacle for each refusal and the exact memory requirements
for each success. The comparison does not check the value returned
in RAX. Both `frames.json` and the CSV are indexes. Use the proof
files to check the individual claims.

### Compare two source expressions

You can load signed arithmetic without building an object or describing
the result. Start with `x + 1 > x` in [edge.c](scalar/edge.c).

```sh
src=examples/c/scalar/edge.c
python3 examples/c/read.py "$src" has_successor --scalar --load target/c-ordinary
python3 examples/c/read.py "$src" has_successor --wrap --prove-as defined --load target/c-wrap
python3 examples/c/compare.py target/c-ordinary target/c-wrap --rule scalar --out target/c-forward
python3 examples/c/compare.py target/c-wrap target/c-ordinary --rule scalar --out target/c-reverse
```

**The last command should fail.** Look in `target/c-reverse/receipt.json`
for `status` equal to `refuted` and `reason` equal to `undefined`.
At `2147483647` the addition in ordinary C overflows. In the other
direction the [rule](scalar/inclusion.hthr) proves every defined
result survives. It permits a revision to define more inputs. The two
snapshots must give the same symbol and integer signature.

`--scalar` uses the build's preprocessor, or takes a `.i` directly.
It can read a GCC expansion without passing the whole file through
Clang. Try `--scalar --list` for lexical candidates. Inspect
`C::Parsed` and `C::Value` in `loaded.hthr` for a checked import.
Without a compilation database, `--wrap` chooses the wrapping model.
With a database the command line determines the overflow policy.
`--prove-as defined` selects this reader and requires a proof of
totality. This and the comparison use Clang to propose a compact tree
for each selected expression, then check it against the expanded
text in Heather.

The comparison requires a defined old result at `0 0`. Supply
`--defined-at X Y` to choose a different example. Put zero in an
unused slot. Add `--prove-as defined` to require both sides to be
total. The result can be `checked`, `refuted` or `unchecked`. A
refutation has a separately checked `counterexample.k1` proving loss
of definedness or a different return value. An unmet extra requirement
or a checker limit alone leaves the comparison unresolved.

### Use a caller precondition

Can a caller safely use a shorter comparison? In
[the original](scalar/index.c), `index` is signed and `length` unsigned.
[The revision](scalar/shorter.c) drops `index >= 0`. Put a condition
on the arguments in [a third C function](scalar/limits.c) and load
it like any other. From the repository root, use a fresh `target` subdirectory.

```sh
c=examples/c/scalar
d=target/c-range
python3 examples/c/read.py "$c/index.c" in_range --scalar --load "$d/old"
python3 examples/c/read.py "$c/shorter.c" in_range --scalar --load "$d/new"
for f in small one_more agreement
do
  python3 examples/c/read.py "$c/limits.c" "$f" --scalar --load "$d/$f"
done
python3 examples/c/compare.py "$d/old" "$d/new" --rule scalar --when "$d/small" --out "$d/sufficient"
python3 examples/c/compare.py "$d/old" "$d/new" --rule scalar --when "$d/agreement" --exact --out "$d/domain"
python3 examples/c/compare.py "$d/old" "$d/new" --rule scalar --when "$d/one_more" --out "$d/too-far"
```

The last comparison should report a **checked counterexample**. The
first two succeed. `--when DIR` requires both expressions to give the
same defined value whenever the predicate returns nonzero. It checks
the parameter types, totality of the predicate and at least one
admitted input. Use `--defined-at X Y` if the condition excludes
`0 0`. With `--exact`, Heather must also prove that the predicate
admits every input giving the same defined value on both sides.
Try `--exact` with `small` to see a proof that it excludes a valid call.

To check the actual objects, then compile two callers and follow them
from their own first instruction through return, continue with

```sh
python3 examples/c/scalar.py "$c/index.c" --select in_range --replace "$c/shorter.c" \
  --when "$d/agreement" --exact --out "$d/objects"
python3 examples/c/range_clients.py "$d/objects" --controls --out "$d/clients"
```

For the Windows links as well, add `--windows` to the first command
and `--sysroot "$SYSROOT"` to the second. See the [tool requirements](#compare-32-bit-expressions)
below. The checks in `clients/calls.hthr` start at each tail jump
with the stated argument condition. In `clients/complete/forward.hthr`
the caller has to establish when that condition holds. See [the exact
result and evidence](../../docs/surveys/c-caller-range.md).

`--when` also works for a selected replacement using `--database`
and `--image`. It leaves a premise on the arguments at the measured
transfer. The extra check of the preceding instructions here uses
the [two-argument forwarders](scalar/bounded.c) and requires the
straight-line caller and direct tail jump from these builds.

### Compare 32-bit expressions

To check a function on your own, try an ordinary C file with a named
external definition. This example compares two implementations of a
signed minimum. It needs GCC and Clang, GNU binutils and the release CLI.

```sh
python3 examples/c/scalar.py examples/c/scalar/edge.c --select lesser --out target/c-min
```

The [driver](scalar.py) saves both expansions, compiles them, and
proves what the source says and what the identified object code does.
It also checks that either object implements the other source contract.
Open `proof.hthr` for the theorems and `receipt.json` for the compiler
commands, hashes, proof names, replay and skipped symbols. `--list` stops
before proof checking. `--std gnu11`, `-D`, `-I` and `--opt O3` select a
different compilation. `--wrap` selects wrapping signed arithmetic and
passes `-fwrapv`. Use a fresh output directory for each command.

Start the definition on its own line in the main source. The reader
accepts a single return statement with `int` or `unsigned int` types,
including chains of file-scope typedefs, and zero to two parameters.
For `int32_t` and `uint32_t` it takes the selected declarations from
the actual header expansion. The [reader](scalar/types.hthr) must
resolve them to `int` and `unsigned int` on the chosen target. Write `(void)`
for no parameters. The [operators](scalar/word.hthr) include comparisons,
bitwise operators, addition, subtraction, `&&`, `||` and `?:`. The machine
code must be a supported straight-line x64 sequence using registers.
The [examples](scalar/examples.hthr) exercise overflow, typing, parsing
and short-circuiting.

For a specific substitution, `--replace FILE` asks whether every
originally defined result is preserved by the second build. The
following uses the same file twice, changing the flags. By default the
checker requires every input to be defined. To allow a partial function
give its name, one pair of arguments where it is defined and one where
it is undefined. Use zero for an unused argument. Both witnesses are
checked. Use `--replacement-partial` with the same arguments for a
partial revision. With no caller restriction the result on **all**
originally defined arguments is still required. See [caller preconditions](#use-a-caller-precondition)
for checking a narrower contract.

```sh
src=examples/c/scalar/edge.c
python3 examples/c/scalar.py "$src" --windows --replace "$src" --replacement-wrap \
  --partial has_successor 0 0 2147483647 0 --out target/c-boundaries
python3 examples/c/scalar_clients.py target/c-boundaries --sysroot "$SYSROOT" --out target/c-calls
python3 examples/c/scalar_checks.py target/c-boundaries --calls target/c-calls --out target/c-controls
```

For Linux alone, omit `--windows` and `--sysroot "$SYSROOT"`. The
Windows runs need a MinGW sysroot, Clang with Windows support and
Wine. The [analysis](../../docs/surveys/c-scalar.md) explains why the
reverse substitution fails at `INT_MAX`.

For an existing libuv build, [create the Linux inventories](#repeat-the-libuv-experiment)
and keep the build directory and sources in place. This version
checks five definitions without requiring a list of names.

```sh
python3 examples/c/scalar.py --inventory target/uv-linux/gcc/extended/inventory.json \
  --inventory target/uv-linux/clang/extended/inventory.json --out target/uv-ints
python3 examples/c/scalar_clients.py target/uv-ints --libuv "$LIBUV" --out target/uv-int-calls
```

To go straight from **existing objects** to **linked replacements**,
select one definition and supply a trusted compilation database and
an unstripped image per build. This example uses the two Linux
clients just built. Check `target/uv-ints/receipt.json` for the
actual entry numbers if the order of your build commands differs.

```sh
python3 examples/c/scalar.py "$LIBUV/src/unix/core.c" --select uv_translate_sys_error \
  --database target/uv-linux/gcc/compile_commands.json \
  --database target/uv-linux/clang/compile_commands.json \
  --image target/uv-int-calls/gcc_Build0_13 --image target/uv-int-calls/clang_Build1_13 \
  --caller main --out target/uv-compare
```

Use `--entry N` if a single database has several commands for the
file. Omit the images to check just source and object. To compare
with a different file, add `--replace FILE --replacement-database DB`,
with `--replacement-entry N` if needed. List all original images
before the revised ones. These commands use the database flags,
read the indicated existing object and re-run preprocessing. They
do not rebuild your software. A proof relates the observed inputs
even if the object is stale. It cannot attest to the build history.
See the [one-line edit](../../docs/surveys/c-identical-objects.md)
for the difference between substituting a source and reusing bytes.

For your own linked program, use the entry identifier from the first
command and a caller symbol with direct calls to the selected functions.

```sh
python3 examples/c/scalar_link.py target/c-min --image Build0_0 /path/to/executable \
  --caller main --out target/c-min-call
```

By default `scalar_link.py` checks direct near calls. Add `--compare`
and supply images for every unit to include direct tail jumps and
check substitutions across sites. This is also the mode of
`scalar.py --image`. Inspect `calls.json` and `calls.hthr` under
`linked/` for the latter. Calls write the continuation. A tail jump
uses the existing return address. In either case the theorem follows
the machine through the return. It starts with the arguments in their
ABI registers and leaves unused high bits arbitrary.

The caller and measured text must be available in an unstripped ELF
or PE file. The proof assumes
the supplied memory and code permissions. It relies on the measured
section and symbol locations. Use these tools with trusted local files
only. The client harness builds and executes the selected programs.

To reproduce the source edit, the comparison with Clight and the
assembly observation, keep the Linux build available and run

```sh
python3 examples/c/error_edit.py "$LIBUV" target/uv-linux --controls --out target/uv-edit
python3 examples/c/rocq/translate.py "$COMPCERT" target/uv-edit \
  --cerberus --coqchk --out target/uv-models
python3 examples/c/observe_slot.py "$COMPCERT" target/uv-edit target/uv-models \
  --controls --out target/uv-stack
```

The first command is independent of CompCert. The other two need
[the source build and proof tools](../../docs/surveys/c-libuv-clight.md#reproduce-the-comparison).
The final check proves both the number and the [stack word](scalar/probe/compare.hthr)
for each pair of clients. Those observations have different status
under the calling convention.

### Compare flag tests

[Five of those functions](../../docs/surveys/c-libuv-flags.md) have a
source rule for tests of bits in an ordinary `unsigned int`.
From the frame report, recover the original compilation command, check
the expanded C, measure the member and prove the result on the object.
Use trusted build trees. This step runs the preprocessors and compilers
in the compilation database.

```sh
python3 examples/c/flags.py target/frames/frames.json target/libuv-gcc \
  --out target/linux-gcc --controls
python3 examples/c/flags.py target/frames/frames.json target/libuv-clang-22 \
  --out target/linux-clang --controls
```

Add `--symbol uv_is_active` to require just that function.
`receipt.json` records all chosen intervals and declarations, the
proposed measurements, code and proof results, and the first obstacle
for other symbols. Read `flags.hthr` to see precisely what passed.

For a cross-target comparison use both full Linux reports above and
[build the Windows archives](#repeat-the-libuv-experiment) in
`target/uv-win`. Set `GCC` and `CLANG` to the same GCC and Clang
used for those builds, and set `MINGW_CC`, `WINE` and the DLL search
path as for the Windows build.

```sh
export GCC=gcc CLANG=clang-22
python3 examples/c/frame.py target/uv-win/{gcc,clang}/CMakeFiles/uv_a.dir \
  --out target/win-frames
for cc in gcc clang
do
  python3 examples/c/flags.py target/win-frames/frames.json "target/uv-win/$cc" \
    --out "target/win-$cc" --controls
done
python3 examples/c/flag_clients.py "$LIBUV" --sysroot /usr/x86_64-w64-mingw32 \
  --linux target/linux-{gcc,clang} --windows target/win-{gcc,clang} \
  --out target/flag-clients --prove --controls
```

The [client](flags/observe.c) initializes real handles, and runs
with each combination of compiler and archive on its target. The driver
records archive membership, direct calls, the bytes in each executable
and the observed words and answers in `comparison.json`. With `--prove`
it checks all four sets of declarations again and proves where results
can differ for a common word. The last two `--controls` try to equate
results when they differ.

### Compare function addresses in a Windows DLL

Use a Linux host with `clang-cl`, `lld-link` and GNU objdump with
x64 COFF support. I tested LLVM 22.1.8. Set `CLANG_CL` and `LLD_LINK`
if necessary. The DLLs have no runtime dependencies.

```sh
python3 examples/c/identity.py --out target/c-identity --controls
```

Add `--wine` to the same command to exercise all the exports with
a MinGW client under Wine. The optional drivers use `MINGW_CC`
and `WINE`. The [report](../../docs/surveys/c-windows-identity.md)
explains the difference between `/opt:icf`, `/opt:noicf` and
`/opt:safeicf`. The first merges both functions here. The search
answers survive but passing the two functions to [a separate
comparison](identity/equal.c) changes its result.

Open `identity.hthr` and look at `icf::comparisons` and
`noicf::comparisons` in `C::Dll::Windows`. The last argument to
[`Trial`](identity/linked.hthr) is the answer returned by the
linked `separate`. The C result and the inlined comparison stay
false. Each namespace also has proofs for the two searches.
The [object reader](object/packaged.hthr) follows the external
key to the correct COMDAT section. Both sections are called
`.text` and both function offsets within them are zero. The
[image reader](identity/exports.hthr) resolves the exports
again in the final DLL. [`Exported::agrees`](identity/search.hthr)
takes a checked image slice to the search result. The loader still
has to put those bytes in executable memory at the given bias.
`report.json` records commands, source intervals, digests and
replay counts.

### Try the same source at different optimization levels

From the root of the checkout, with GCC and Clang, try

```sh
python3 examples/c/search_builds.py --out target/search-builds --controls
```

Use `--windows` to add MinGW and Clang with the Microsoft target.
Add `--extra-gcc gcc-15 --extra-gcc gcc-16 --extra-clang clang-19`
to include those executables. This experiment compiles each of the
seven options from `-O0` to `-Oz` separately. It needs toolchains
that accept those options. The default driver names can be set with
`GCC`, `CLANG` and `MINGW_CC`.

Read `results.json`. A function's `proof` names `builds.hthr`,
`spills.hthr` or a numbered file of the same form. The files
contain up to fourteen register-only objects or two objects with
stack locals so that the comparison fits the checker’s memory limit.
A `refusal` records where the generator stopped on that function.
A `theorem` is only a proposal until every file replays and the
report changes to `checked`. Find the function's namespace and open its `accepted`
theorem. It mentions both the source and the instructions in this
object. Follow the referenced `shape` for a proof that can be
shared by multiple compilers or builds.

`--controls` changes one byte in a Linux GCC 14 `-Os` object.
The original disassembly must fail. Correcting the disassembly
must expose the wrong register in the proof of an iteration.
Three `-O0` controls move the comparison operand, the final load
or all uses of the index. The last puts the index on the return word.
See [the results and limits](../../docs/surveys/c-source-survey.md#can-the-checker-handle-other-compiler-versions).

## Load a procedure and its caller

```sh
python3 examples/c/read.py --procedure bench/programs/copy_bytes/copy_bytes.c copy_bytes \
  --receipt target/copy.json > target/import_copy.hthr
python3 examples/c/read.py --driver examples/c/copy_find.c copy_find \
  --receipt target/caller.json > target/import_caller.hthr
target/release/heather check --root . target/import_copy.hthr target/import_caller.hthr
```

Both modes include the byte check. The second also checks the two external
prototypes. See the [imported copy](store/loaded.hthr), [imported caller](store/caller.hthr)
and [how the definitions are connected](store/source.hthr). The current
procedure reader handles void functions with indexed byte stores. The caller
reader handles forwarding arguments to void calls and returning the result
of a read-only call. `--list` reports candidates for both modes.

The [copy proof](store/copy.hthr) permits disjoint regions of one allocation.
Every copied byte must be initialized at the source. Only the destination
needs write permission. The [frame proof](store/frame.hthr) keeps the other
bytes unchanged. [Controls](store/controls.hthr) distinguish a null
dereference, expired storage, uninitialized data, reading one past the end
and writing read-only storage. An unrestricted forward loop illustrates
what overlap does. The proof of the `restrict` copy requires disjointness.

[The caller](copy_find.c) searches the **post-copy destination**. Follow
[the two calls](store/readback.hthr) and [change one at a time](store/replace.hthr).
The replacement for the search works on the same inputs. The existing
Heather buffer implementation of the copy requires an initialized
destination. Both calls allow no access at length zero in the original
program, including with null pointers. These are theorems in the byte
model. It has fixed live allocations for this call, without general
allocation, provenance or `restrict` rules.

## Check two inlined calls in SQLite

The [SQLite experiment](../../docs/surveys/c-sqlite-frames.md) uses the
unchanged amalgamation from `libsqlite3-sys 0.41.0`. Set `DB_SOURCE` to
the directory containing `sqlite3.c` and `sqlite3.h`. The first command
checks the real instruction prefixes and two C expansions. The next
two load the Clang and GCC definitions independently. The last one
checks them together, using only the saved imports.

```sh
python3 examples/c/sqlite.py "$DB_SOURCE" --out target/c-frames-linux --prove
python3 examples/c/read.py "$DB_SOURCE/sqlite3.c" sqlite3Put4byte \
  --database target/c-frames-linux/default/clang/compile_commands.json \
  --build-warnings --load target/c-frames-read-linux --prove-as write_be32
python3 examples/c/read.py "$DB_SOURCE/sqlite3.c" sqlite3Put4byte \
  --database target/c-frames-linux/default/gcc/compile_commands.json \
  --gcc-info --load target/c-frames-gcc-linux --prove-as write_be32
python3 examples/c/compare.py target/c-frames-read-linux target/c-frames-gcc-linux \
  --rule write-be32 --out target/c-frames-pair-linux
```

The Clang expansion uses four byte assignments. For the GCC expansion
`--gcc-info` selects the [reader for a local word and a copy](store/word_copy.hthr).
The [copy theorem](contract/network.hthr) exhibits one permitted run and
proves the final bytes for every copy with the stated effects.
Inspect `frames.hthr` for the [proof from entry](sqlite/exercise.hthr)
and `receipt.json` for the source and linked byte ranges. The survey
gives Windows commands, four negative tests and the offline comparison.

## Compare a real library

To see coverage across a trusted project, build it first with a POSIX
compilation database. Set `GCC`, `CLANG` or `MINGW_CC` to the compiler
paths used in that build. Choose a **new** output directory.

```sh
python3 examples/c/audit.py build/compile_commands.json --out target/c-inventory
```

This records definitions, their first unsupported construct, and whether
`nm` found a corresponding text symbol. It doesn't try to prove arbitrary
functions. Inspect `functions.csv` and `inventory.json`, including entries
whose commands, units or objects couldn't be read. A matching name doesn't
establish that a function survived unchanged. A missing name alone can't
tell us whether it was inlined.

For zlib 1.3.2 the following command also **checks machine proofs**.
It needs GCC, Clang, GNU binutils and CMake with Unix Makefiles.
Like any build, only use this on a trusted source tree. CMake runs on a
private copy. The output includes that copy, the builds and proof files.

```sh
python3 examples/c/zlib_audit.py /path/to/zlib-1.3.2 \
  --interposition --out target/zlib-check
```

Add `--extra-gcc gcc-15 --extra-gcc gcc-16` to repeat with two other
installed GCC releases. The run in the survey uses GCC 14 as `GCC`,
Clang 22 as `CLANG` and both extra compilers. Add `--mingw` for the
MinGW-w64 DLL and static archive. Use a matching
resource compiler and cross preprocessor. If `windres` picks the host
compiler, set `RCFLAGS` as in the [survey](../../docs/surveys/c-source-survey.md).
Inspect `functions.md` for a side-by-side comparison and `library.hthr`
for the claims. Each successful [certificate](zobject/contract.hthr)
binds a whole object to expanded C, an ABI and a proof of return. The
three unsigned functions use both the [graph and the statements](zobject/interface.hthr).
For `gzeof` the [record certificate](record/file.hthr) checks the
function and all members of three structs. It compares Heather's layout
with a [compiled probe](record/probe.c). A separate [caller](record/caller.c)
uses actual gzip streams as well as boundary values. The
[`gztell64` proof](position/file.hthr) uses the same declarations,
the nested position field and a conditional signed addition. Its
[caller](position/caller.c) checks a pending seek and a rewind.
For [`gzbuffer`](buffer/file.hthr) the [caller](buffer/caller.c)
checks the return value and all bytes of the state, with additional
calls on actual streams. For `zlibVersion`, [the string proof](literal/file.hthr)
checks the actual relocation and the observed linked instructions
and data. See `versions.hthr` in the output directory.
The [jump proofs](zobject/dispatch.hthr) also need a resolved table
entry. An extra [negative control](zobject/control.hthr) proves a
disagreement with a deliberately changed build. A new instruction
sequence needs a new proof. Only completed checks and arena replays
get proof labels.

Use `--replacement` on glibc Linux for the
[proof through the original wrapper](direct/redirect.hthr). This
also generates `bound.o`, `bound.h` and `redirected.hthr`. The caller
links twice for each Linux shared build, with and without that object.
The test checks which builds really bind the wrapper to the replacement.
Add `--wine` to include both MinGW builds and run their PE callers under
Wine. See the [full table](../../docs/surveys/c-zlib-functions.md)
for compiler versions and coverage.

## Replace the wrapper first

The [other direction](../../docs/surveys/c-zlib-migration.md) keeps
the old size routine under a new wrapper, then replaces the size routine
too. The experiment requires a trusted zlib 1.3.2 directory, Linux
x86-64 with LP64, GCC, Clang, GNU ld and binutils, CMake and Make.
Use a fresh output directory. The command builds on a private copy.

```sh
cargo build --release -p heather-k1-cli
python3 examples/c/migrate.py /path/to/zlib-1.3.2 --out target/c-migration
```

Set `CLANG`, `GCC` and `CMAKE` to select local tools. To repeat the
four-compiler experiment, use GCC 14 and Clang 22 and add
`--extra-gcc gcc-15 --extra-gcc gcc-16`. A different machine-code shape
needs a proof. The command will stop if the proposed proof does not fit.

1. Inspect `links.json` and the saved `.i` in each compiler's `client`
   directory. The same two declarations in [the C client](zlib_caller.c)
   call both functions. The C object for `main` is the same across
   all four links per compiler.
2. Look at `gcc_link.hthr` or `clang_link.hthr` in the output. Search for
   `theorem migration` and `theorem bypassed`. The first checks the
   [C interfaces](external/headers.hthr) and [both calls through three links](external/migrate.hthr),
   starting with C and ending
   with two Heather objects. The [second](external/control.hthr)
   shows what happens when the alias is present but the reference
   has not been redirected. Even this fourth program passes every test.
   Search for `conflicting_types` for the other control. Changing one
   typedef to another type of the same width breaks a declaration
   in the generated header. The [driver](migration_types.py) also requires
   the original compiler to diagnose the conflict.
3. For a proof without the rest of the C toolchain, keep the selected
   `*_link.hthr` and the three files `caller.hthr`, `provider.hthr`
   and `second.hthr` beside each other in this checkout. The generated
   code includes literal ELF files. Replay one compiler at a time.

```sh
target/release/heather check --root . --cache target/k1-cache \
  --wire-out target/rechecked.k1 target/c-migration/gcc_link.hthr
target/release/heather replay --arena --fuel 3000000000 target/rechecked.k1
```

The [external import proof](external/implementation.hthr) is specific
to these verified leaf bodies. `--extern` requires Heather's internal
calling contract. The [nested call](external/exercise.hthr) preserves
the System V entry alignment. The other requirements on the callee
still need checking.

### Use a typed C import

The [typed version](external/typed.hthr.in) uses the language's
`extern C fn` with the original zlib symbol. The argument and result
are each a single word in this LP64 build. With the complete migration
above, use the same compilers, including any `--extra-gcc` options.

```sh
python3 examples/c/typed.py target/c-migration --out target/c-typed --controls
```

There are two ways to inspect this run.

- `typed.hthr` and `conditional.hthr` contain or import **one C axiom**.
  Read `typed.contract` and `typed.h` for its requirements. A plain
  check of the declaration must refuse it. To inspect the compiler
  proof run `target/release/heather check --root target/c-typed --allow-axioms target/c-typed/conditional.hthr`.
- `concrete.hthr` imports the two **axiom-free** proofs from the
  migration. It embeds the actual new object and header as byte lists.
  It checks file equality, the generated declaration in each client's
  scope and both ways of providing the callee. The driver relinks all
  three programs that contained the wrapper on each compiler. It
  requires each executable to match the corresponding checked file
  byte for byte, including the control. The [comparison](../../docs/surveys/c-zlib-migration.md#what-can-the-typed-import-prove)
  explains why this works for this object.

To repeat the independent proof, keep `caller.hthr`, `provider.hthr`
and `second.hthr` beside `concrete.hthr`. Run the two replay commands
above with `target/c-typed/concrete.hthr` as the input instead of
`target/c-migration/gcc_link.hthr`. No axiom option is needed. The
controls change the symbol in the object and the location of the
prototype in the header. Neither edited input should pass.

### Check the alignment of a nested C call

`--extern` is a contract for calls to separately proved Heather
routines. [A particular C leaf can meet it](../../docs/surveys/c-zlib-migration.md#a-separate-check-through-the-heather-compiler).
The next experiment puts a C function with an aligned array in between.
This tests a part of the calling convention the original leaf did
not exercise.

From the same checkout, using the completed `migrate.py` output and
the same trusted tools, run

```sh
python3 examples/c/align.py target/c-migration --out target/c-align --controls --require-aligned
```

If the migration used extra GCC versions, pass the same `--extra-gcc`
options to include them here. All three calls in [the client](alignment/client.c)
compute the same zlib bound. Compare what the client observed for the
local array in [the callee](alignment/trace.c). Each output row gives
the input count and three pairs of counts at residues zero and eight.
The pairs cover the direct call, [the C forwarder](alignment/via.c) and
the Heather wrapper, in that order. Look at [the results](../../docs/surveys/c-zlib-migration.md#what-if-the-callee-needs-stack-alignment)
and the [call and store theorem](alignment/requirement.hthr).

Inspect `alignment.json` for the command lines, the exact source interval,
addresses, object hashes, linked bytes and observations. `alignment.hthr`
includes each expected word and a Boolean telling whether the pointer
met the parsed C requirement. `--controls` checks changes to the
declaration, call target, store target and final verdict. It also
replays a comparison against a hypothetical eight-byte requirement.
With `--require-aligned` every path must also meet the original
requirement. To inspect both outcomes on an earlier, unpadded wrapper,
omit this option. The proof still checks the observed residue.

## Audit an existing build with GCC and Clang

Start with [`audit.py`](audit.py). A Clang inventory also records
[which constructs occur in each body](shapes.py) even when the reader
stops at the type of the result. GCC expansions can contain declarations
Clang refuses. In that case choose `--gcc-info` to get names and source
locations from the original driver with `-aux-info`. Add `--check-clang`
to test Clang on the exact same expansion. A declaration doesn't supply
a proof. Unparsed units have unknown coverage.

Request any combination of the four checks below. Each applies both to
Clang and to GCC with `--gcc-info`. Build the release CLI first. For
the string rule supply an unstripped executable with symbols and sections.

| Option | Source accepted by the rule | Additional evidence |
| --- | --- | --- |
| [`--prove-constants`](object/constant.hthr) | One closed `unsigned f(void)` return, including signed left shifts and bitwise OR under the [checked rules](shift.hthr) | The identified ELF or COFF code returns the same low 32 bits. |
| [`--prove-strings IMAGE`](literal/file.hthr) | One `const char *f(void)` returning plain narrow literals | The relocation selects the string. The observed linked instructions return its address. The caller must provide a readable, live, statically initialized array. |
| [`--prove-pointers`](pointer/file.hthr) | A getter and setter for an initial `void *` member in the same file | Two function bodies, a typedef, the struct prefix, [compiler measurements](accessors.py) and the machine code of both symbols. Only the pointer field changes. |
| [`--prove-fields`](field/file.hthr) | A named struct type and one direct `return p->field` or `return &p->field` | [Seven measurements](fields.py) for each field, a complete definition, a typedef and a decoded load or address calculation in the named object. Supports unsigned byte, 32- and 64-bit scalars, 64-bit pointers and addresses. The caller supplies the live record and any initialized value needed by a load. |

For example, to try an existing Linux Clang build with no executable,
choose a new output directory and run

```sh
python3 examples/c/audit.py /path/to/compile_commands.json --out target/my-audit \
  --prove-constants --prove-pointers --prove-fields
```

Open `target/my-audit/README.md` for the counts and `functions.csv`
for individual decisions. `inventory.json` has the build, source ranges,
probe commands, diagnostics, verification reports and hashes. The proof
folders contain the expanded inputs, object files and generated Heather
modules. A certificate requires both a successful check and a complete
arena replay. Each relies on the selection of the input files, the
surrounding declarations and the reported compiler layouts.

For the first field, the [getter after a store](pointer/readback.hthr)
can come from another object if the interfaces, layout and memory agree.
The [controls](pointer/controls.hthr) include a pair of pointers with
identical bits but different lifetimes. For other members, [field
controls](field/controls.hthr) distinguish signed and unsigned values,
initialized and uninitialized memory and a pointer one past an object.

### Repeat the libuv experiment

Use a trusted checkout of [libuv 1.52.1](https://github.com/libuv/libuv/tree/1cfa32ff59c076ffb6ed735bbc8c18361558661f).
[The driver](libuv.py) needs Python, CMake, Make, GNU binutils, GCC
and Clang. For Windows it uses MinGW-w64 and Wine. Set `CMAKE`, `GCC`,
`CLANG`, `MINGW_CC`, `MINGW_AR`, `MINGW_RANLIB` and `WINE` as needed.
For Wine include any required DLLs on its search path. These Windows
executables needed the matching 64-bit `zlib1.dll`.

```sh
export LIBUV=/path/to/libuv-1.52.1
python3 examples/c/libuv.py "$LIBUV" --out target/uv-linux --prove
python3 examples/c/libuv.py "$LIBUV" --out target/uv-win --prove \
  --windows --sysroot /usr/x86_64-w64-mingw32
```

Omit `--prove` to build, test and compare both compilers without
checking the proof files. With `--prove` the driver also checks all four
audit rules, adds an integer conversion, and compares the two conversions.
It then checks [the caller](relay/handle.c) linked with each combination
of the two compilers' getters and proves their agreement. Proof checking
can take substantially longer than the build. Use a fresh output directory
for each run.

MinGW GCC 14 rejected a pointer conversion in `src/win/util.c` in
the original build. The driver adds `-Wno-error=incompatible-pointer-types`
on Windows and records the diagnostics. For Windows Clang only, the
inventory follows the build's warning flags with `--build-warnings`.
The default importer still promotes warnings to errors.
See [the measurements](../../docs/surveys/c-source-survey.md#where-a-complete-translation-unit-gets-in-the-way)
for the results and limitations.

Open `comparison.csv` for a function-by-function comparison. The initial
inventories are in `gcc/audit` and `clang/audit`. With `--prove` the final
comparison uses `gcc/extended` and `clang/extended`. The
[comparison command](matrix.py) rechecks the source and object hashes
and needs the original files in place. On Windows it uses an
[unwind range](coff_ranges.py) or the known length of a checked leaf.
Missing ranges remain unknown. A match on unrelocated bytes has no
semantic force on either target.

```sh
python3 examples/c/matrix.py target/uv-linux/gcc/audit/inventory.json \
  target/uv-linux/clang/audit/inventory.json --out target/comparison.csv
```

Use `--left-group` and `--right-group` to select a build from each of
two multi-build inventories.

For a [searchable report](report.py), give one pair of final inventories
per target, GCC first. The report needs the original files and verifies
the recorded hashes of the objects, main sources, replay files and linked
string images. It uses the recorded proof results. You can give just one
`--pair`. To use inventories made without `--prove`, replace `extended`
with `audit`.

```sh
python3 examples/c/report.py --source-root "$LIBUV" --out target/uv-report \
  --title 'libuv 1.52.1 · Function comparison' \
  --pair target/uv-linux/gcc/extended/inventory.json target/uv-linux/clang/extended/inventory.json \
  --pair target/uv-win/gcc/extended/inventory.json target/uv-win/clang/extended/inventory.json
```

Open `target/uv-report/index.html` offline or read `functions.csv`.
[The sample CSV](../../docs/surveys/c-libuv-functions.csv) covers all
1,397 file, name and target combinations, 47 checked on both sides.
Sizes describe unlinked code ranges in bytes. `No symbol` means no text
symbol of the same name. `No range` means the symbol exists and its
extent is unknown. The proof columns are independent of the raw bytes
comparison. `same` counts identical bytes, `different_size` differing
lengths and `different_bytes` differences at equal lengths.
`left` and `right` mean only GCC or only Clang had a symbol. For
`no_left_range` and `no_right_range` both had the symbol.

### Replace an overlapping byte shift

Use the matching `--prove` builds above. Keep both build trees and
libuv's source in place. This driver checks the original archive members
against the recorded translation units and recompiles scratch edits of
the expanded `src/inet.c`. It leaves the checkout and archives alone.

```sh
python3 examples/c/move.py "$LIBUV" target/uv-linux --controls \
  --out target/ipv6-linux
python3 examples/c/move.py "$LIBUV" target/uv-win --controls \
  --windows --sysroot /usr/x86_64-w64-mingw32 --out target/ipv6-win
```

Open `receipt.json` in each new directory. [The reader](move/source.hthr)
checks three intervals of expanded C for all four versions. Each provider
has three levels of machine evidence in `shift.hthr`.

- `window.theorem` starts at the [scalar loop](move/file.hthr).
- `window.guarded` starts at the full-array check in the original
  archive member. It proves which path [GCC](move/gcc.hthr) or
  [Clang](move/clang.hthr) takes, including zero and the eight-byte
  transfer. It gives termination and compares the resulting memory
  with all four source runs, allowing overlap.
- `links` gives the two clients' executable addresses, bytes, edits
  relative to the archive member and theorem names. [The link proof](object/linked.hthr)
  checks each edited byte against the object's relocation table. The
  executable symbol and section map come from GNU `objdump`.

The [public client](move/client.c) checks the surrounding function
and the edited builds by execution. The original loop works. The edit
that clears the number of bytes moved changes 17,352 answers per link,
exactly as [the source proof predicts](../../docs/surveys/c-libuv-shift.md).
The other two edits preserve every tested answer. `--controls` also
requires rejection of eight source changes, 16 changes to objects or
symbol claims and four changes to linked code per platform. For a source-only example, check
[the nonzero witness](move/witness.hthr) or [the general comparison](move/compare.hthr).

### Check an overlapping string copy

Use either or both of the `--prove` builds above. Supply the sysroot
only with `--windows`. The driver checks libuv's `uv__strscpy` against
its actual ELF and COFF code and tries a source edit in a fresh folder.

```sh
python3 examples/c/strings.py "$LIBUV" --linux target/uv-linux \
  --windows target/uv-win --sysroot /usr/x86_64-w64-mingw32 \
  --out target/uv-strings --controls
```

In `receipt.json`, follow a provider's `returns`, `replacement`,
`equivalent`, `member` and `routes` to the proofs in `strings.hthr`. The first
two start with the [reader](strings/read.hthr) and the expanded
source. [The exact rule](strings/replacement.hthr) says when a scan
followed by `memmove` has the same effect. Use `keep = false` for
a caller that discards the signed return. [The small examples](strings/witnesses.hthr)
exhibit a changed return and a new failed read.
For a read-only source or disjoint buffers, `equivalent` also gives
the converse on successful calls. With a known first zero,
[the size proof](strings/extent.hthr) gives the exact destination extent.

The [object proof](strings/member.hthr) covers the complete original
function. [The linked proof](strings/machine.hthr) starts before each
measured near call and returns to its successor. Each platform has four
original and four edited executables. The [results and assumptions](../../docs/surveys/c-libuv-strscpy.md)
separate proofs about the original machine code, source-level replacement
and tests of the edited executable.

### Check the public error-name caller

Keep the build directories from `strings.py`. Pass `--sysroot` only
when they include Windows. The caller driver reads their checked
outputs, loads the matching `uv-common.c` definitions and links both
versions of the copy into real clients.

```sh
python3 examples/c/errname.py target/uv-strings \
  --sysroot /usr/x86_64-w64-mingw32 --out target/uv-names --mapped --controls
```

Follow `source_theorem` in `receipt.json` to `names.hthr` for the
[replacement proof](errname/effects.hthr). [The case proof](errname/answer.hthr)
gives the writable extent and exact answer. Look under `comparison`
for the input numbers by target. Each original link's `dispatch` names
the certificate in `printer.hthr`. Its imports work back through
`miss`, `entry`, `tables`, `arms` and `routes` to the parsed source.
[The machine theorem](errname/caller.hthr) starts at the public entry.
It follows the selected copy through both returns, or reaches the
formatting target with the source arguments. Returning from that target
requires the explicit [formatter contract](errname/reply.hthr). See
[the results and limits](../../docs/surveys/c-libuv-errname.md).

`--mapped` keeps GNU ld maps and local symbols. Open `installed.hthr`
and follow the `installed` declaration in the same namespace as each
`dispatch`. [The object theorem](errname/relocated.hthr) uses the
bytes rebuilt from the original `uv-common.c` object, with the
observed section and symbol addresses. It checks the whole interval,
including the parts between the pieces used in execution proofs.
`intervals` in the receipt lists these in original link order, skipping
the edited links. Omit `--mapped` for the fragment proofs alone.

### Compare body proofs and frame proofs

The [combined report](libuv_report.py) uses the same two pairs of
`libuv.py --prove` outputs. It checks frames, flags, field stores,
aggregate returns and timer delays. It also checks integer expressions
on Linux, the two Windows error translators and cross-target comparisons
when both targets are present. The driver compiles, links and runs
additional clients, then checks their certificates. Use a trusted build
and a fresh output directory. For just one platform give just its flag,
and include `--sysroot` only for Windows.

```sh
python3 examples/c/libuv_report.py "$LIBUV" \
  --linux target/uv-linux --windows target/uv-win \
  --sysroot /usr/x86_64-w64-mingw32 --controls --show-code \
  --out target/uv-all
```

Open `target/uv-all/report/index.html`. Select a function for the
theorem, memory accesses and bytes on each side. With `--show-code`
the report also includes selected expanded definitions and disassembly.
Treat it as source code when sharing it. The report hides line markers
in the displayed switch cases. Proofs keep them. To rebuild just the
report from local evidence, keep all inputs in place and run

```sh
python3 examples/c/libuv_report.py "$LIBUV" \
  --linux target/uv-linux --windows target/uv-win \
  --reuse target/uv-all --show-code --out target/uv-review
```

This checks hashes and joins the recorded results. It does not rerun
the proofs. Our [combined CSV](../../docs/surveys/c-libuv-coverage.csv)
has **72 rows with two body proofs**. There are 144 checked definitions
and 44 additional definitions with a frame proof only. There is no
verdict for the other 2,606 definitions. Two formerly missing Clang
ranges are now known from the checked correspondence between object
and linked text. The [initial CSV](../../docs/surveys/c-libuv-functions.csv)
keeps the original measurements.

### Check the Windows error switches

For just the [switch experiment](../../docs/surveys/c-libuv-dispatch.md)
start with the Windows build above.

```sh
python3 examples/c/dispatch.py "$LIBUV" target/uv-win \
  --sysroot /usr/x86_64-w64-mingw32 --out target/uv-errors/dispatch --controls
```

In `dispatch.json` each client has two links. In the `gcc` and `clang`
directories, open `comparison.hthr` for the paired calls at the same
offset in the same object. Follow its imports to the expanded C,
branch proofs and rechecked relocations. Each directory holds one
`comparison.k1` for the full comparison. Keep the neighboring modules
with the file if you want to repeat the source check.

With both targets the combined driver also runs
[error_profiles.py](error_profiles.py). To repeat that comparison
using just the saved proofs and their original local inputs, run

```sh
python3 examples/c/error_profiles.py target/uv-all/linux target/uv-all/windows \
  --out target/uv-cross
```

See `gcc/difference.hthr` and `clang/difference.hthr` in that output
for 36 pairs of Linux and Windows general calls. Every pair agrees on
exactly the nonpositive inputs and 4094. The two Windows functions
differ on exactly 109 and 232. In the combined report select **Try
the same error number on Linux and Windows**. Input 1101 takes
different paths through the two Windows binaries.

### Follow a store through a linked caller

Use the same build outputs. The two inventories of one target go in
GCC, Clang order. [The reader](updates.py) proposes assignments from
actual object code, reprocesses the selected C and checks the setter
against its measured record layout. It also finds getters of that field
and checks every pairing. The three `void *` stores use their earlier
pointer certificates.

```sh
python3 examples/c/updates.py target/uv-linux/gcc/extended/inventory.json \
  target/uv-linux/clang/extended/inventory.json --out target/uv-stores --controls
python3 examples/c/update_clients.py "$LIBUV" target/uv-stores \
  --out target/uv-timers --prove --controls
```

For Windows give `updates.py` the two `target/uv-win` inventories and
write into two new directories. Add
`--windows --sysroot /usr/x86_64-w64-mingw32` to `update_clients.py`.

The [driver](update_clients.py) requires GNU `nm`, `ar`, `objcopy` and
`objdump`. The two functions are in the same archive member. It gives
other symbols new names to let the linker take the setter and getter
from different compilers. It verifies the original section bytes and
the two linked instruction streams. The [caller](update/roundtrip.c)
uses the same public names throughout. Each executable runs a
[client](update/client.c) on 65,543 values. With `--prove` Heather also
reads the caller's preprocessed definition and checks both branches,
the return registers, the heap update and the memory frame for arbitrary
inputs. See [the worked example](../../docs/surveys/c-libuv-updates.md)
for the assumptions and the disassembly.

`receipt.json` lists the stores, prior pointer proofs, skipped candidates,
source intervals and comparisons. `clients.json` records the link commands,
the three code ranges per call, test results and theorem names. The
`service` theorems in `calls.hthr` import `updates.hthr`. Each run with
`--controls` must reject the edited claims at the intended declarations.

### Change the timer comparison

Use `uv_timer_get_due_in` in the original timer objects. The reader
follows the pointer to the loop and checks the loads of its clock
and the timer's deadline. The optional edit changes `>=` to `>` in a
private copy of the expanded translation unit. Each compiler also
rebuilds the unchanged expansion as a control.

```sh
python3 examples/c/due.py --gcc target/uv-linux/gcc/extended/inventory.json \
  --clang target/uv-linux/clang/extended/inventory.json --out target/uv-due \
  --edit --clients --controls
python3 examples/c/due.py --gcc target/uv-win/gcc/extended/inventory.json \
  --clang target/uv-win/clang/extended/inventory.json --out target/uv-win-due \
  --sysroot /usr/x86_64-w64-mingw32 --edit --clients --controls
```

`due.json` gives the object offsets, proposed instructions, source
intervals, layout and replay results. `due.hthr` includes the four
`accepted` proofs and two `equivalent` proofs per target. The machine
theorem applies to all valid calls. `clients.json` records separate
link and execution tests on synthetic records and live timers. See
[the comparison](../../docs/surveys/c-libuv-due.md) for the assumptions
and the exact difference in the code.

### Compare a struct return

With the same source, drivers and `libuv.py` outputs, check the
definition, type declarations, [two calling conventions](../../docs/surveys/c-libuv-buffer.md)
and all four archive members for `uv_buf_init`.

```sh
python3 examples/c/aggregate.py "$LIBUV" \
  --linux target/uv-linux --windows target/uv-win \
  --sysroot /usr/x86_64-w64-mingw32 --out target/uv-buffer \
  --prove --controls
```

To run only the Linux cases remove `--windows` and `--sysroot`.
Each pair of clients calls both archives. The driver stores a receipt
with source and object digests, measured layouts, entry bytes, proof
inputs and results. The controls exchange the members and change the
two field assignments separately. All six changed claims must fail.

### Follow allocator callbacks

Keep the builds and their original source in place. These commands use
the initial `audit` inventories, link a [client](resize/client.c) and
exercise real libuv calls. The script trusts the supplied inventory
and invokes its preprocessor, so use a build you control.

```sh
python3 examples/c/resize.py "$LIBUV" --build target/uv-linux --out target/hooks-linux --prove
python3 examples/c/resize.py "$LIBUV" --build target/uv-win --out target/hooks-win --prove \
  --windows --sysroot /usr/x86_64-w64-mingw32
python3 examples/c/resize_checks.py target/hooks-linux --out target/hooks-edits
python3 examples/c/resize_checks.py target/hooks-win --out target/hooks-win-edits
python3 examples/c/resize_report.py target/hooks-linux target/hooks-win --out target/allocator-report
```

See [the allocation experiment](../../docs/surveys/c-libuv-resize.md).
`observed.hthr` checks the [four definitions](resize/verified.hthr).
`dispatch.hthr` compares `uv__malloc` with the linked code through the
return or indirect jump. The [proof of a complete call](resize/compose.hthr)
requires a proof about the callback.

`registration.hthr` adds [the setter](install/agree.hthr) and [two calls](install/exercise.hthr)
through the same memory. On successful installation a positive request
runs through the new callback and the `calloc` import stub. Failure
keeps the old table. No runtime allocator implementation is assumed to
have returned. The controls include [a one-byte shuffle change](install/mismatch.hthr)
and edits to the actual expanded definitions. All proofs run with
`--prove` on the main command or automatically in the edits command.

`restore.hthr` also connects [the expanded `uv__free`](errno/certificate.hthr)
to its linked code. On the original Linux builds the code calls
`__errno_location` once. On MinGW it calls `_errno` twice. Follow this
[comparison](../../docs/surveys/c-libuv-errno.md) further with the
optional commands below. The first command recompiles full copies of
each expansion, replacing its own member in a copy of the static archive.
It reuses the recorded compiler, linker and runner commands. Use only
your own trusted builds. The alternative Windows declaration is an
experiment and might promise too much for a real provider.

```sh
python3 examples/c/errno_attributes.py target/hooks-linux target/hooks-win \
  --out target/attributes --prove
python3 examples/c/errno_linux.py target/hooks-linux --attributes target/attributes \
  --out target/glibc
python3 examples/c/resize_report.py target/hooks-linux target/hooks-win \
  --attributes target/attributes --tls target/glibc --out target/allocator-detail
```

The second command expects native x86-64 glibc, `readelf`, `objdump`,
pthreads and a resolved getter with the measured instruction sequence.
It [checks the binding and TLS references](errno_linux.py), runs
[a probe](tls/probe.c) built with both drivers and proves the
[whole Linux path into the handler](tls/exercise.hthr). To use the
original declarations alone, omit the first command and both
`--attributes` arguments. The header comparison also works without
the second command or `--tls`. Keep the paths and files in place
while generating the report. Another toolchain or libc can produce
a different instruction sequence and will need another proof.

Open `index.html` in the report directory to choose a target, toggle
null arguments, inspect the linked code, compare ownership after
a resize and follow the restoration of the thread error. `calls.csv`
and `errno.csv` give the exact byte ranges. The report checks the
saved inputs and digests against the trusted run. Rebuild to check
the proofs again.

### Run a bounded allocator

To supply the callback proof above, link libuv with a C allocator
with one live request and two backing regions. Keep the same trusted
libuv build outputs and use fresh output directories.

```sh
python3 examples/c/pool.py "$LIBUV" target/uv-linux --out target/pool-linux --controls
python3 examples/c/pool.py "$LIBUV" target/uv-win --out target/pool-win --controls \
  --windows --sysroot /usr/x86_64-w64-mingw32
```

Each invocation runs four linked clients. `allocator.json` records
the source intervals, build commands, executable slices and results.
`allocator.hthr` has both compilers' definitions and one `client`
theorem per pair. The [machine proof](pool/machine.hthr) covers
`uv__malloc` through its return and the `bank_free` callback.
The [source proof](pool/verified.hthr) includes resizing and the
two failure policies. See [the allocator study](../../docs/surveys/c-libuv-pool.md)
for the entry conditions and scope of the execution tests.

To check the returned bytes of a live, positive resize, reuse the
two Linux clients linked to the GCC allocator. This verifies the
original inputs and replay file hashes before reading the linked
`uv__realloc` and `bank_realloc` instructions.

```sh
python3 examples/c/grow.py target/pool-linux --out target/grow --controls
```

The new `grow.hthr` contains a `checked` theorem and a constructive
`client` per wrapper. [The result](grow/exercise.hthr) covers
every positive request, including failure above capacity.

To include Clang's separate copy call and compare all six Linux
implementations, run the following from a trusted build. This repeats
the original link commands with one changed symbol reference, uses
GNU `objcopy` and runs the new executables.

```sh
python3 examples/c/nested.py target/pool-linux --out target/nested --controls
```

`nested.json` contains the bindings, relative addresses, old and
new callback bytes, test results and replay counts. The end of
`nested.hthr` lists the six contracts and 15 pairwise results. See
[what the caller can observe](../../docs/surveys/c-libuv-pool.md#what-a-caller-can-replace).

### Compare enum clients

For the smallest experiment run the first command without `--build`
or `--compcert`. It compiles the actual libuv getter translation unit,
the [two clients](enums/compare.c) and a [test driver](enums/caller.c).
Keep `--prove` for the checked calls. The full comparison below reuses
the two CMake builds from [above](#repeat-the-libuv-experiment).
It needs an x86-64 Linux [CompCert 3.18](../../docs/surveys/c-source-survey.md#external-semantics)
build with `ccomp` to add a third Linux compiler for both sides of the call. Use new output directories.

```sh
export COMPCERT=/path/to/CompCert
python3 examples/c/enums.py "$LIBUV" --out target/enum-linux --prove \
  --build target/uv-linux --compcert "$COMPCERT"
python3 examples/c/enums.py "$LIBUV" --out target/enum-win --prove \
  --build target/uv-win --windows --target-pair --sysroot /usr/x86_64-w64-mingw32
python3 examples/c/enum_report.py --linux target/enum-linux --windows target/enum-win \
  --out target/enum-report
python3 examples/c/enum_checks.py target/enum-win --out target/enum-tests
```

Open `target/enum-report/index.html` offline. Select `UV_TIMER` and −1,
then turn on the cast. Or see the [sample CSV](../../docs/surveys/c-enum-clients.csv)
for the source types, linked bytes and proof names. The column `bytes`
is the **field width**. `compatible` records the integer type of the
enum in the caller. `profile` is the signedness of the comparison
after promotion. `different` counts inputs on which the uncast and
cast clients disagreed. The proof names are local to each platform.

Under `--target-pair`, Clang compiles [five exact selections](enum_interface.py)
of one expanded file, using the Windows GNU and MSVC targets and also
the CL driver. We link each client with real getters of the same width.
We needed no stand-in headers or callee. This does not exercise Microsoft's
compiler or the full SDK. See [how a target changes one byte](../../docs/surveys/c-source-survey.md#can-a-correct-getter-give-a-different-answer)
and why the effect can occur even though the getter returns the same bits.

[The driver](enums.py) keeps the sources, type probes, invocation lists,
objects, linked executables and `comparisons.csv`. With `--prove`, read
`proofs/clients.hthr`, `proofs/receipt.json` and `proofs/clients.k1`.
[The checker](enum_proofs.py) builds the following proofs.

- `linked` checks the [enum declarations](enums/declaration.hthr),
  [comparison](enums/source.hthr), getter object and [direct link](enums/link.hthr).
  The [general proof](enums/run.hthr) applies under explicit call and
  loading assumptions. [Compare two results](enums/compare.hthr) for
  the same getter and inputs, including all 32-bit limits.
- `runs` [sets up a call](enums/begin.hthr) with a real entry address,
  stack, arguments and [one initialized field](field/local.hthr).
  It [proves the answer](enums/exercise.hthr) from both the source model
  and the instructions, with no outstanding call preconditions for that
  layout. `timer` specializes this to 13 and −1.
- For each Windows getter in the selected pair, `change` verifies the
  [single differing byte](enums/contrast.hthr) and `same_cast` the
  identical linked cast clients. [Negative controls](enum_checks.py)
  keep the original files untouched and check that changing the condition
  code, claimed type, cast, call destination or tag order breaks the
  appropriate proof.

The report rechecks the recorded inputs and linked slices for consistency.
To rerun the proofs alone, keep the original files in place and run
`python3 examples/c/enum_proofs.py target/enum-win --out target/enum-recheck`.

### Run the enum clients with a native toolchain

For the question about Microsoft's compiler there is a smaller, independent
[CMake project](enums/CMakeLists.txt). It builds libuv's own static
library, the two comparisons and the test driver. A second
[program](enums/profile.c) uses the same public header to print record
layout, the integer types compatible with the enumerator, field and getter
result, and all three comparisons with −1. This needs no Heather, Python,
stand-in headers or compilation database.

Use a trusted checkout of [libuv 1.52.1](https://github.com/libuv/libuv/tree/1cfa32ff59c076ffb6ed735bbc8c18361558661f),
CMake 3.21 or later and a fresh build directory per compiler. On Windows,
with the x64 C toolchain, SDK and C17 support installed, try the following
from the Heather root in a Developer Command Prompt.

```bat
cmake -S examples/c/enums -B target/enum-msvc -G "Visual Studio 17 2022" -A x64 -DLIBUV_SOURCE=C:/src/libuv
cmake --build target/enum-msvc --config Release --verbose
ctest --test-dir target/enum-msvc -C Release -V
```

For the LLVM toolset in Visual Studio, add `-T ClangCL` on the first
line and change `enum-msvc` to `enum-clangcl` throughout. Save the
configure output, toolset and SDK versions, commands and both test rows.
The Windows SDK builds are proposed runs. We tried the project on
x86-64 Linux with GCC 14 and Clang 22, and by cross-compiling with
MinGW-w64 GCC 14 and running under Wine. An example native run uses

```sh
cmake -S examples/c/enums -B target/enum-host -DCMAKE_BUILD_TYPE=Release -DLIBUV_SOURCE="$LIBUV"
cmake --build target/enum-host
ctest --test-dir target/enum-host -V
```

The `caller` row gives the tag, direct and cast answers at −1, field
width and offset, trial count, matches for signed and unsigned comparison,
and disagreements with the cast. These are the two supported rows.

| Comparison | Expected row |
| --- | --- |
| Signed | `13 1 1 4 16 73854 73854 36953 0` |
| Unsigned | `13 0 1 4 16 73854 36953 73854 36901` |

All three runs gave the unsigned row and `int, unsigned int, unsigned int`.
The MinGW build used `-Wno-error=incompatible-pointer-types` as above.
Rebuilding the **entire** GCC project with `-fshort-enums` gave a
one-byte field, `unsigned char` for the getter and signed comparison
after promotion. Both tests flagged the change from the four-byte
profile as intended. Investigate a new row or type before drawing any
conclusions. These are observations. This project does not construct
proofs for a new compiler's output.

### Add a return conversion to an existing inventory

Both Linux builds compile [the Unix definition](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/unix/fs.c#L2303)
with an eight-byte signed member. GCC loads eight bytes, Clang four.
The Windows definition converts a four-byte unsigned member instead.
[The proof](convert/file.hthr) relates each instruction sequence to the
converted result. A portable claim covers representable results.
A second profile chooses signed conversion by the low bits. In both
profiles signed negation must be defined in the original type.

```sh
python3 examples/c/conversions.py target/uv-linux/gcc/audit/inventory.json \
  uv_fs_get_system_error --out target/another-conversion
python3 examples/c/conversions.py target/uv-linux/gcc/audit/inventory.json \
  uv_fs_get_system_error --against target/uv-linux/clang/audit/inventory.json \
  --out target/compare-results
```

The first command rechecks the selected expansion and object. It
writes a new inventory and keeps the other rows from the original.
The second rechecks both definitions and generates a proof that the
typed source and measured selection coincide. [`Pair::compare`](convert/compare.hthr)
then gives both executions and equality of their return registers for
the same well-defined input. It cannot pair different ABIs. See
[the boundary cases](convert/controls.hthr) and the separate
[native test](convert/caller.c).

### Follow a result into the next function

The first getter below is from GCC, the second from Clang. Both must
have passed `--prove-fields` on the same ABI. Give [the checker](follow.py)
a fresh output directory. It re-reads the saved evidence and rebuilds
one proof over both complete object files.

```sh
python3 examples/c/follow.py target/uv-linux/gcc/audit/inventory.json \
  uv_handle_get_loop uv_now --second-from target/uv-linux/clang/audit/inventory.json \
  --out target/handle-pair
```

This proves [what follows](field/follow.hthr) **if** a caller passes
the result through, preserves live memory and sets up the next call.
A pointer that can be returned need not point to a second live object.
Matching type names are checked. The translation units must agree on
the types behind those names.

For the actual caller, include its expanded C definition, name and
linked executable. The following repeats one case from `libuv.py`.

```sh
python3 examples/c/follow.py target/uv-linux/gcc/audit/inventory.json \
  uv_handle_get_loop uv_now --second-from target/uv-linux/clang/audit/inventory.json \
  --caller target/uv-linux/clang/handle.i --function handle_time \
  --image target/uv-linux/clang/read-gcc --out target/handle-call
```

[The caller theorem](relay/run.hthr) checks the source expression
`return g(f(p))`, the branch displacements, the actual stack operations
and the register that passes the pointer. It assumes [memory and call
conditions](relay/input.hthr) only at the entry to the caller. It uses
[three observed ranges](linked_image.py) in the linked image with a
common load bias. Symbol locations, section mapping, preprocessing,
type environments, measurements and installation remain external.

In both cases `pair.hthr` is the generated proof, `pair.k1` its replay
file and `receipt.json` records the exact inputs and checked theorem.

For a joint proof, use two or more linked receipts on the same target.
The driver does this for all four in `joint`. To repeat just the two
mixed calls, use a fresh directory.

```sh
python3 examples/c/compare_calls.py target/uv-linux/gcc/path-clang/receipt.json \
  target/uv-linux/clang/path-gcc/receipt.json --out target/compare-calls
```

[The comparison](relay/compare.hthr) reconstructs the certificates from
their inputs and requires the same C caller, getters and selections.
The theorem assumes the same logical input heap, allocations and handle.
It proves equal source results and, for the `uint64_t` return, equal RAX.
The proofs allow different stack frames and load addresses. A pointer
result could have different register bits in different placements.

## What the proofs say

[The machine](machine.hthr) has typed arguments and local slots, expressions with
widths, numbered instructions and a transition relation. `f.Ends(args, Ok(v))`
means a finite sequence of actual steps from entry returns `v`. The proof of
`Function::unique` rules out any other terminal result, including a fault.
The tests also use `run` for finite prefixes. Running out of steps leaves a
running state. No proof about all inputs depends on choosing a step limit.

| C definition | Where to look | What the graph does |
| --- | --- | --- |
| `find_byte` | [Search](search.hthr) | Returns the first match in the first `n` bytes or `n`. Agrees with the scalar and 64-byte implementations. |
| `checksum` | [Reductions](reductions.hthr) | Returns the sum modulo 2³², including when the sum wraps. Agrees with a 16-lane replacement. |
| `sum`, `fnv1a` | [Reductions](reductions.hthr) | Respectively widens before adding and mixes the bytes from left to right. |
| `count_bits` | [Fourth fold](reductions.hthr) and [bit count](count/source.hthr) | The builtin returns a nonnegative `int` at most 64. The loop counts the set bits modulo 2⁶⁴. |
| `dot` | [Dot product](dot.hthr) | Widens both operands before multiplication. Agrees with the eight-lane implementation over the requested prefix of both arrays. |
| `lower_bound` | [Binary search](binary.hthr) | Agrees with the Heather loop for any valid prefix. On sorted data the result separates values below the key from values at least as large. |
| `compressBound_z` | [Size bound](bound.hthr) | Computes zlib's size formula capped at the largest 64-bit unsigned value. This says nothing about the size of the compressed stream. |
| `compressBound` | [Calls](wrapper.hthr) and [replacement](replacement.hthr) | Calls the imported `compressBound_z` and caps at `ULONG_MAX`. The same caller proof works with a different implementation, both for LP64 and for LLP64. |
| `gz_intmax` | [Imported body](zobject/limit.hthr) | Returns `INT_MAX` from the chosen headers. The fallback loop in the source isn't active here. |

[The statement semantics](flow/structured.hthr) has no instruction
addresses. [Both directions](flow/agreement.hthr) of the correspondence
hold for every closed statement, including loops, faults and calls.
[The parsed wrapper](source/relink.hthr) has the same result with the
original service and its replacement under both type environments.

For the folds supply exactly the `n` elements to be read. For the searches and
dot product the arrays can be longer. Each view represents a live, aligned,
readable range of initialized elements of the indicated type, starting at
the supplied pointer. It must fit in the underlying object and address space.
A null pointer is allowed for an empty view when there is no access. Aliasing
views must agree. The memory must stay unchanged for the call. C's `const` on
one pointer does not force that condition on other threads or aliases.

The separate [record reader](record/observer.hthr) checks guarded
returns over a nullable handle whose non-null value points at the
initial member of a live enclosing struct. [`gzeof`](record/source.hthr)
reads the signed `mode` field. Only read mode requires an initialized
`past`. The [byte-level theorem](record/heap.hthr) uses the same
allocations as the copy example. The caller establishes the type and
lifetime of the enclosing object. Having an unrelated object with
the same prefix would be insufficient.

[`gztell64`](position/source.hthr) checks for read or write mode before
using the position and `past`. When `past` is zero the skip must be
initialized and the sum must fit in a signed 64-bit integer. Only that
path needs these two hypotheses. The [result](position/machine.hthr)
relates the returned register to the mathematical sum. The
[controls](position/controls.hthr) include signed overflow, a missing
field, a wrong type and an addition that would be performed at 32 bits.

[`gzbuffer`](buffer/source.hthr) requires `size` initialized for an
open handle. Only a successful call needs four writable bytes at
`want`, away from the return address. The previous value may be
uninitialized. The [result](buffer/heap.hthr) allows one write of
`max(request, 8)` on success or no write on failure. The [other two
readers](buffer/observers.hthr) still see the same fields on the
returned heap. Clang can skip checking `size` for an oversized request.
The C contract still requires the read to be valid.

## Where the argument starts

**The general proof starts at the graph.** The preprocessor, Clang's target
choices and JSON dump, [the reader](read.py) and the view of caller memory
are outside that proof. Compare the expanded source, graph, signature and assumptions before using
a result. A source hash detects drift. It cannot establish semantic equivalence.

- The fragment covers unsigned integer variables, read-only subscripts, explicit
  width conversions, a few pure arithmetic operations, comparisons, short-circuit
  tests, assignments to locals, `if` with or without `else`, `while`, simple
  `for` loops and returns. The six comparisons include `<=`, `>` and `>=`.
  A conditional return evaluates only the chosen arm. A promoted byte or short
  fits in nonnegative `int`. So does the result of the one supported
  builtin, `__builtin_popcountll`. A signed left shift must have a
  valid count, nonnegative left operand and representable result, even
  when converting to unsigned immediately afterwards. Signed OR here
  combines nonnegative operands. General signed arithmetic is refused.
- A load outside a view, division by zero, an invalid shift or an uninitialized
  slot produces a fault. A bad label is a malformed model. A view can be
  shorter than the actual object. A fault diagnoses what failed in this model.
  It need not imply undefined behavior in C. Pure operands use a fixed
  order. Where both would fault, which fault appears first has no C guarantee.
- [Linked calls](calls.hthr) use a typed list of implementations. A step
  past a call needs a proof of a callee result. The reader follows direct,
  acyclic calls in a local assignment or initializer within the same
  translation unit.
  This read-only mode refuses unmodeled calls, mutable memory, volatile and atomic
  accesses, pointer expressions beyond these subscripts, unsupported attributes,
  array declarators on parameters, bit-fields and many other constructs.
  Treat even a successful import as a candidate. JSON can omit information.
  Unknown callees never get an arbitrary return value.

## Repeat the other experiments

Use `python3 examples/c/check.py --contracts` to exercise the proof
choices above. Add `--zlib /path/to/zlib-1.3.2` for the zlib proofs
and `--drivers` for a second reading of the wrapper using MinGW.

- `python3 examples/c/check.py --drivers --objects --native --out target/c-objects`
  combines the following experiments. Set `GCC` and `MINGW_CC` if necessary.
  - `--drivers` compares GCC and MinGW preprocessor output. With `--objects`
    it adds MinGW and Clang COFF files to the two Linux builds.
  - `--objects` compiles [search](object/link.hthr), [copy](transfer/machine.hthr)
    and [population count](count/file.hthr) at `-Os`. The last adds
    `-mpopcnt`. Its proof requires that CPU feature. The C test skips
    execution if it is absent. For Clang the copy loop uses `-ffreestanding`.
    Heather extracts the text, checks the instruction decoding and proves
    what happens on a call. A different instruction sequence may need a
    new proof. Keep the object that was actually checked.
  - On Linux `--objects` also checks the [two `-O3` links to a proved
    `memcpy`](transfer/linked.hthr) and the [linked `-O2` callers](caller/linked.hthr)
    against the original object files. These tests use the GNU linker.
  - `--wine` implies `--drivers --objects`. MinGW callers invoke the
    checked Windows objects under Wine on Linux. Set `WINE` if necessary.
  - `--native` builds the replacements on Linux x86-64 and rechecks the
    emitted proofs. [One C caller](caller.c) links with all four combinations
    of originals and replacements. [The new search](direct/search.hthr)
    uses the list length as `n`, so the caller needs no adapter. With
    `--objects`, Heather [relates both original Linux objects to the new
    one](direct/paired.hthr) via the parsed search. It checks the generated
    object and header bytes. The contract assumes the right loaded code,
    readable input and a suitable stack, including five words below the
    return address for this replacement. It allows private stack writes.
    It also [relinks the caller that reads the copy](caller/replace.hthr)
    with the new search. The [comparison](caller/compare.hthr) covers both
    return and final memory. The linked proof needs non-null buffer
    addresses even at length zero. Running [the search and checksum
    caller](caller.c) and [the readback tests](readback.c) is separate
    evidence. See `objects.hthr`, `copies.hthr`, `counts.hthr`, `hosted.hthr`,
    `callers.hthr`, `direct.hthr` and `replaced.hthr` in the output directory.
- Add `--cerberus` to interpret the search and a mutation with Cerberus. Reversing
  the operands of `&&` makes the empty input attempt a load. The faulty C
  variant is never executed natively. Set `CERBERUS` to select the executable.
  With `--zlib` this also compares three inputs to `gztell64`. One
  constructs an out-of-range addition and checks Cerberus's exact diagnosis.
- Pass `--zlib /path/to/zlib-1.3.2` to [check.py](check.py) to re-import
  [compress.c](https://github.com/madler/zlib/blob/da607da739fa6047df13e66a2af6b8bec7c2a498/compress.c#L91-L95).
  Add `--drivers` to regenerate the [MinGW wrapper](zlib_llp64.hthr).
  Without the tree the script checks the committed [derived graphs](zlib_graph.hthr).
  They are altered representations of code by Jean-loup Gailly and Mark Adler.
  See the [zlib notice](ZLIB-LICENSE).
- `python3 examples/c/zlib_build.py /path/to/zlib-1.3.2 --mingw` builds
  actual CMake targets in temporary directories. It checks imports and
  compares the original and replacement in Linux shared library calls.
  This test needs Linux with glibc, GCC, Clang and CMake. The optional
  `--mingw` adds a cross build. `--wine` includes that build and runs the
  Windows caller under Wine. See [the script](zlib_build.py) for details.
- `python3 examples/c/rocq/check.py /path/to/CompCert --zlib /path/to/zlib-1.3.2 --libuv /path/to/libuv-1.52.1 --coqchk`
  regenerates Clight and checks [the search](rocq/Search.v), [a byte copy](rocq/Copy.v),
  [linking the two with a caller](rocq/Linked.v), [reading back the copy](rocq/ReadBack.v),
  [the size bound](rocq/Bound.v), [the wrapper](rocq/Wrapper.v),
  [the field loads in `gzeof`](rocq/EndOfFile.v),
  [the offset in `gztell64`](rocq/Position.v),
  [a concrete overflow example](rocq/Boundary.v),
  [`gzbuffer` with both subsequent reads](rocq/Buffer.v), [`zlibVersion`](rocq/ZVersion.v),
  [libuv's version functions](rocq/UVVersion.v), [three pairs of pointer
  accessors](rocq/Accessors.v), [other field accesses](rocq/Members.v)
  and [selected function definitions with three clients](rocq/Isolated.v)
  against CompCert's own semantics.
  Leave off `--zlib` and `--libuv` for just the benchmarks and caller.
  This needs a configured x86_64-linux source build of CompCert with
  `clightgen`, the compiled semantics, bundled Flocq and MenhirLib and a
  matching `coqc`. Add `--cn` with CN and Z3 installed to check the copy
  contract and [compare both Clight exports](rocq/Unchanged.v). Read the
  [licensing and build notes](../../docs/surveys/c-source-survey.md)
  before using it.
- `python3 examples/c/profiles.py gcc clang mingw reader -o target/profiles.json`
  measures compiler acceptance, feature probes, layout and reader refusals.
  Add `clightgen`, `cerberus` or the zlib option when available.
  `clightgen --compcert /path/to/CompCert` also runs `coqc` on every
  exported benchmark and library unit in both representations. The layout
  test needs `objcopy` or `OBJCOPY`. Use `cl` in a Windows developer shell
  to measure Microsoft's compiler. A Clang run also measures its own CL mode.

`check.py` requires zero axioms and completed arena replay for each wire
file it writes. The independent small kernel finishes the imported
graphs and the general proof about statements. It runs out of steps on
individual proofs and on computations in the second reader. See the
[measurements](../../issues/small-kernel-c-loops.md) and the
[survey](../../docs/surveys/c-source-survey.md) for limitations, related
work and what to build next.

## Replay every C example together

For the checked-in Heather modules, start in the repository root with
a release build. This includes the imported libraries. It needs no C
compiler and runs separately from proofs generated for particular builds.

```sh
python3 - <<'PY'
from pathlib import Path
paths = sorted(Path("examples/c").rglob("*.hthr"))
imports = ("import " + "::".join(p.with_suffix("").parts) + ";\n" for p in paths)
Path("target/c_combined_examples.hthr").write_text("".join(imports))
PY
target/release/heather check --root . --cache target/k1-cache \
  --wire-out target/c_combined_examples.k1 --json target/c_combined_examples.hthr
target/release/heather replay --arena --max-nodes 9000000 --fuel 3000000000 \
  --json target/c_combined_examples.k1
```

The [node count](../../docs/surveys/c-source-survey.md#replay-measurements)
is above the default input budget. Raising that limit for this file
does not relax the kernel's proof requirements. Check that `axioms`
is zero and both `unfinished` and `dependent` are empty.

### Replay one named theorem

To check just the theorem characterizing the first match or an invalid
read, use the full file from the preceding step. For the source
replacement rule alone, start at the second example.

```sh
cargo build --release -p heather-k1-modules --example proof_slice
slice=target/release/examples/proof_slice
h=target/release/heather
f=target/c_combined_examples
"$slice" "$f.hthr" "$f.k1" target/search-only C::First::exact
"$h" replay --json target/search-only/proof.k1
"$h" replay --arena --json target/search-only/proof.k1
```

```sh
cargo build --release -p heather-k1-modules --example proof_slice
h=target/release/heather
s=examples/c/scalar/within.hthr
"$h" check --root . --cache target/k1-cache --wire-out target/within.k1 "$s"
target/release/examples/proof_slice "$s" target/within.k1 target/within-only \
  C::Object::Scalar::Within::fails C::Object::Scalar::Exact::allows
"$h" replay --json target/within-only/proof.k1
"$h" replay --arena --json target/within-only/proof.k1
```

Omit the output directory and names to list the original slot numbers,
modules and declarations. The [extractor](../../crates/k1-modules/examples/proof_slice.rs)
relinks the source and checks its serialization against the supplied
wire. It follows references in types and proofs, keeps entire inductive
blocks, rejects dependencies on axioms and renumbers the selection.
Decoding and restoring the original numbers must reproduce the selected
declarations byte for byte. Inspect `slots.tsv` next to `proof.k1`.
Use a new directory for each selection.

Both kernels checked 689 entries for `C::First::exact` and 784 for
the two replacement lemmas. This verifies the generic rules. A claim
about an individual build also needs its concrete import and execution
proofs. [Some still exceed the reference kernel's resources](../../issues/small-kernel-c-loops.md).
