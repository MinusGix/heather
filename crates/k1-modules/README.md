# Checking a file graph

```sh
heather-k1 check [--root <dir>] <entry.hthr> [--wire-out <out.k1>]
```

The entry is a filesystem path relative to the working directory or absolute.
The import root defaults to its containing directory. With `--root lib`,
`import std::core::bool;` selects `lib/std/core/bool.hthr`. Use `self::foo`
for a sibling or `super::foo` for a file one directory up. Imports must
stay under the root after symlink resolution.

Discovery visits reachable files in source-order depth-first postorder.
Each module is checked once in its own scope and published as a segment. The
CLI always builds segments, in `--cache` or in a temporary directory, and
links them for wire and object output.

## Names

A declaration belongs to the module that declares it, so two modules can use
the same name. In its own definition a declaration's name is the declaration
itself, and nothing else. There `half` can't be the library's, which is still
`std::num::nat::half`. Otherwise a name in a source file means, in order:

1. a declaration of the module itself,
2. a name chosen with `import a::b::{name};`,
3. the only declaration of that name among the plain imports.

If several plain imports supply the name, using it is an error that lists
them. The full module path always selects one, as in `std::num::bounded::fits`.
A module's own declaration also hides the imported one from its importers.
Importing two modules that share a name is not an error by itself.
Conflicting operator designations still are.

Constructors may share a name too. If two types in one namespace declare the
same constructor, each is published only as `Type::name`. A bare name still
works where the expected type picks the constructor, as it does in patterns.
A constructor whose name nothing else declares stays available on its own.

A module uses the instances that it declares and those in the modules that it
imports, directly or through others, unless they are `priv`. What else is loaded
beside it changes nothing.

**If instances of several modules fit, they have to be the same.** An import can
make a line an error, but it never changes what the line means, and the order of
the imports doesn't matter:

- What the file itself declares comes first. So to choose one of two, declare it
  again: `inst fn mine → C<Nat> { nine }`.
- Of the others, all that fit have to be equal by computing. Otherwise it is an
  error at the use, which names two of them and their modules. An instance for
  every type isn't weaker than one for `Nat` in another module. Two that only
  prove their laws in different ways are fine.
- If they are equal, the one of the oldest module is taken. A module is older
  than all that import it.
- If the type isn't known yet and instances of two modules fit, that is an error
  too. Taking one would choose the type.

Two instances are not compared if whoever has the one has the other too: both
are in one module, or come with the type that they are for. Then the more special
one is taken, and after that the last. So a type's own `Decide` comes before one
that fits every type like it.

**An instance about `x < y` in every order is also for `List::Lt(a, b)`,** which is what
`<` is on lists. That is seen from the type of `a`: its order says so. The same goes for
`<=`, `≈`, `∣`, `∈` and `⊆`. So `if a < b` works for every type with a `Compare`. Such
an instance is tried only if none is about `List::Lt` itself. An import with one of
those changes which test runs, but both answer the same question.

Operators, `0` and `1`, `-x`, `x⁻¹`, `xs[i]`, `x ^ n`, `for` and `U.get(u)` follow
the same rule, also when two classes give them, or a class and a function such as
`fn Matrix::mul as *`. `xs ++ ys` is for the type of what it joins, so lists and texts both
have it, and a type of your own gets it with `fn append as ++(a, b: T) → T`. Only a `designation` doesn't: it
goes before all instances, [wherever it is from](../../issues/x86-import-changes-number-operators.md).
The rule is in `crates/elab-v2-arena/src/instance.rs`, and for operators in `declared.rs`.

`priv` keeps a declaration in its module. Importers can't use its name, and an
instance, a symbol such as `fn pow as ^`, a `designation`, a class with operators
or a `register` line that is `priv` does nothing for them, also through a second
module. A rule that is registered for a private theorem is private too. Public
functions can still use all of these inside. So does the default of an argument:
importers elaborate it again, with the instances and operators that its own
module knows and no others.

No two declarations of a module have one full name, and the parts of a type
count: with a field `x` in `P`, nothing else can be called `P::x`. Importers
find a declaration by that name, so with two of them a theorem about one would
be about the other.

Elaborated declarations refer to global slots. Names never reach the wire
format or the kernels. `crates/elab-v2-arena/src/names.rs` holds the rules.
Declare `namespace Foo { ... }` to use `Foo::name`. Paths do not introduce
namespaces.

A qualified header such as `fn A::B::f` opens the same scope for its
signature and body as two nested namespaces. Both spellings publish the same
slots, including any generated constructors and projections.

## Imported tactics

Use `register tactic A::step;` for a checked equality lemma or a closed
`Tac<Expr>` or `Tac<Bool>` program. An importer can call `by step(...)`.
The standard four-argument `bool_taut` entry is recognized by its signature.
`by bool_taut()` uses local Boolean variables as atoms. Explicit arguments
select the atoms to reify.

`register GrindRule A::step;` adds a constant-headed equality to the default
rewrite group. Use `register grind_arith A::step;` to select a named group.
`by grind(arith)` uses that group and `by grind()` uses all groups.
Ordinary `register grind` entries retain their table and eligible equalities
also participate in rewriting. The left-hand constant supplies the trigger.
The sidecar stores the target slot and typed metadata. Each importer uses
its own relocated registry view and records the tables it reads.

## An importer has what was checked

Importers take a theorem without its proof. They find it by name, give it another
number, and sometimes elaborate a text again. If any of that went wrong, a theorem
would say one thing where it is proved and another where it is used, and no kernel
would notice, since each of them checks only what it is given.

So each declaration has a hash of its *content* (`src/content.rs`): all that the
kernel goes by, which is its universes, its type, its body if that unfolds, and its
part in a data type, with its module and name. In place of each constant
stands the content of that one. The hash is taken from the kernel that checked the
declaration, and `Contents::check` compares:

- **Every kernel that has imports**, once a module is done and before anything is
  taken from it. That is each thread on its own, and the editor.
  It doesn't matter how an import got there.
- **Every module from the cache.** Its segment names the imports that it loaded, with one
  hash for what they were. If that isn't what they are now, the module is checked again,
  whatever its key says.

The keys below use the same hashes. The library takes as long to check as without all this.

## What was worked out before

`heather build` has the kernel run the compiler, and most of what it asks after an edit it has asked before.
`Elaborated::number` keeps each answer in `answers/`, under the content hash of the definition that was asked about. That hash covers
all that the kernel goes by, through every constant behind it (see above), so it doesn't matter where the
definition was or what changed elsewhere. All projects share these answers, as they share the library. No proof rests on them.

The same folder has the files that a whole build has made (`kept`), by a hash of all texts, of what was asked for, and of the
program `heather` itself. The older half goes once there are 4,096.

`Client::begin` is for sources that all begin with the same declarations. They are elaborated once.

## Incremental builds

`check_files`, which `heather check` uses, opens nothing that did not change.
Each checked module leaves a receipt in `receipts/`: a hash of its text, a
hash of what its imports offered, what it offers itself, and how many
declarations and axioms it has. If both hashes are the same as before, the
module is still correct and offers the same, so it is neither parsed nor
opened. An edit of a proof or a comment therefore stops at the edited module.
If only what the imports offer has changed, the module is opened, and its segment says whether
it has to be checked again ([below](#what-a-module-saw)).
A module that has to be checked again needs the declarations of its imports,
so those are opened from their segments. What a module offers includes its
proofs only if there is an axiom among them or their imports.
`src/receipt.rs` says what goes into each hash.

`build_file` and `build_files` open every module, for callers that link them.

For flat functions, theorems, axioms, inductives (including mutual blocks),
structs and coinductive records, call
`heather_k1_modules::build_file(cache, entry, root)`. It uses the same
discovery and resolves relative names before the K1DB batch build.
`Build::checked` lists segment misses. For a cached dependency, the builder
indexes its symbols and registry entries, and loads the ones that the client
uses. Every import has its slot in the complete project numbering from the
start, and the slots of the others stay vacant. So the result doesn't depend
on what was loaded, or when. `Segment::hydrated` counts the loaded slots on a
miss. A cache hit reports zero. Nominal families include their generated
slots.

The initial selection comes from the client's symbols and operators, without
those of its import lines, which name modules. The
loader follows the constants in signatures, whole nominal blocks and the
bodies that can unfold. While a declaration is elaborated, the module asks
`Imports` about each name and each instance search. If a slot that could
answer is vacant, the declaration isn't published. The driver fills the slot
and elaborates that one declaration again, after everything that it finished
already. This is also how an ambiguous name is found when just one of its
meanings was loaded. The attempt that asked is lost, so it ends soon after, and
what is likely to be asked for is loaded early: the lemmas that `ground` uses, and
each instance once its class and its types are loaded.

A theorem from `register omega` counts as asked for when `omega` needs facts
and every name in the term that it is about is loaded.

Some imports can't come late: the generated arithmetic helpers, and `grind`
rules, whose order matters. Then the driver begins the module again with
everything that it had asked for. `Segment::restarts` counts these, and a
second check because two threads found different statements. No module of the
library needs one, and `scripts/test` fails if one does.

There is no other way to load imports, so an error is what the module is refused
for. An error about a type first comes without the terms, because most of
them only mean that an import is missing. If that isn't so, the declaration is
elaborated once more to print them.
Imported tactics audit original proofs for assumptions. Other checks keep
proofs and module-local unfoldings opaque. The arena checks all published
rows. Full project verification still replays the closed graph.

### Several threads on one module

Modules are checked side by side, and one starts as soon as its imports are done. A
long chain of slow modules would still leave most threads without work. So a thread
with nothing to do helps with a module that takes longer than loading its imports
([`together.rs`](src/together.rs)). It gets a copy of the module as it is between two
declarations, and goes on from there. Each one claims every theorem that no other has
claimed and proves it. The others are taken as they are stated, which is enough, since
nothing can depend on a proof:

```heather
fn double(n: Nat) -> Nat { n + n }                      // everyone
theorem small: double(2) == 4 { Refl() }                // the first thread
theorem large: double(500) == 1000 { Refl() }           // the second
theorem both<α>(x: α): x == x { Refl() }                // one, and the others wait
```

The proof of `both` could say that `α` has to be a small type, so the statement isn't
known before.

In the end all have to agree on every definition and statement, and each proof comes
from the thread that found it. If something differs, one thread checks the module
again. After an error, the others go on as far as that declaration, so the module
fails with its first error. The cache has the same bytes either way. A module that uses `grind` or its own
tactics stays on one thread, because those look at whether something is proved.

The loader takes what a checked declaration doesn't say, such as labels and
parameter modes, from the syntax of its module. The syntax doesn't say
everything:

```heather
fn plus(n: Nat, by: Nat := start) -> Nat { n + by }   // which `start`?
fn sum<A>(xs: List<A>, one: Nat) -> Nat { … for x in xs { … } … }
```

The value of a default means what its own module says, and the parameters of
`sum::loop` are those that the loop turned out to use. The segment keeps both
(`Learned` in `crates/elab-v2-arena/src/hydration.rs`), and they count for the
interface of the declaration. So no import is ever elaborated again.

### What a module saw

A new theorem in a basic module concerns nobody yet, so its importers stay as they are:

```heather
// list.hthr
theorem new_one(xs: List<A>): xs ++ [] = xs { … }     // new
// user.hthr, which imports list.hthr
theorem t(xs: List<A>): len(xs) = len(xs) { … }       // not checked again
```

The elaborator asks its imports for every name, also for one that it knows, and gets nothing
that it didn't ask for. So the segment of a module says what it asked and what it saw
([`seen.rs`](src/seen.rs)), and it is used again while all of that is the same:

- the declarations that it loaded, their order, and whether they are private or unselected,
- what each name meant, also a name that meant nothing: `Inner::f` before `f` in
  `namespace Inner`. So a new name that hides another one or makes it ambiguous counts,
- the instances of each class that it searched, and each table of rules that it read.

The key has only what a module depends on without asking: its own text, the names of its
imports and what they rest on, operators, installed arithmetic, and the rules for laws. A
module that uses `grind` or a tactic written in Heather has all that its imports offer in its key,
since nobody knows what those look at.

Inside a segment, declarations are numbered by what it loaded. So no number changes when an
import has one more. A new check could still give other numbers, if it guesses from the text
that a new name might be needed and loads it early. They stand for the same. If the imports did change something, the new result takes the place of the
old one, and that one stays as `*.old.k1s`. An edit that is undone costs nothing, and neither does
going back and forth between two branches.

A module that imports another one that it didn't before still changes the keys of all that come after it.
A live tactic client with imported axioms also pins opaque proof hashes to prevent stale
assumption audits.

Every key in the cache starts with `KEY` (`src/lib.rs`), a hash of the checker's own sources.
`build.rs` computes it, so nobody has to change it by hand, and two branches can't
choose the same one. Any change to these empties the cache, comments included:

- `src`, `build.rs` and `Cargo.toml` of this crate and of each crate that it is built
  from. The build script follows the `path` dependencies, so a new crate counts by itself.
- `vendor/cadical/src`, which `heather-sat` compiles.
- `Cargo.toml` and `Cargo.lock` of the workspace.
- The version of Rust, and the target it builds for.

The build stops if one of these crates gets a Cargo feature, or a dependency that the script
can't follow. It would have to learn about that first. No source is generated by a build today.
Left out are what should never decide a result: debug or release, compiler flags, the C++
compiler, and what only tests or documentation use.

A change to `src/editor.rs` or to the elaborator's `info.rs` empties the cache too, although it
should change no result. A list of exceptions would be a promise that nobody checks, and one that is
wrong keeps old results. The other way costs one more check. What is in a crate of its own,
such as `heather-k1-lsp`, doesn't count.

To see whether a change to the checker changes any result, build both versions with
`HEATHER_CACHE_KEY=same cargo build ...` and compare their caches, each filled from empty.
Without it every file differs. Such a build is for comparing only: it reuses
results of any other build with the same value.

Each version of the checker has a folder of its own in the cache, `checker-<hash>`. The
project's cache and the one that all projects share for the library (`Caches`) each have one. A check
deletes those of other versions, except the two used last, for people who go back and forth
between branches (`src/folder.rs`). A full folder for std, x86 and native has 94 MB. A
process holds a lock on the folder that it uses, and a folder in use is left alone. Only
files with names that the cache itself gives are deleted, and links are never followed.
On systems other than Unix nothing is deleted. `segments` and `receipts` directly in the cache come from
versions before 2026-12-24. Nothing reads them any more, so delete them by hand.

The rest of a key covers the linked slot order and spacing that affects
generic arguments or bind arrows. For the names that a module can see, it has one hash
for each module they come from, and which generated helpers another import already had. Nominal interfaces include
the declaration tokens without trivia, the canonical K1 block and generated
signatures. Each constant has a slot. Families precede constructors and
`Family::rec` slots. Coinductive families precede `Family::field` slots and
`Family::corec`. The first family owns the block returned by `Segment::body`.
Both segment verifiers check whole blocks and skip imported opaque proofs.

Row zero records where tactics installed helper blocks and the kind of each
helper. Each declaration's flags record which local blocks have been installed
so far. This lets warm loads detect a missing block even if its layout was
also removed, without decoding opaque proofs. The current format expects 60
built-in `Nat` prelude slots and seven `Acc` support slots. The `Acc` family,
constructor and recursor share a nominal block. Each measured function owns
its step, definition and opaque equation. The reserved module `#tactics`
gives siblings stable names such as `#nat/0` and `#acc/0` for linking.
On demand, the builder regenerates checked arithmetic support, which is compared
like all imports. It stages sibling prefixes so structural addition and the
built-in `Nat` prelude retain their original meanings. Both verifiers share one copy of
each block and check duplicate rows against it.

Nonempty registry deltas live in digest-named `.k1r` files published before
the segment. Old deltas remain available to readers of previous slot layouts.
Clear the cache when no builds or readers are active to reclaim them.

Use a trusted local cache.

Run `cargo run --release -p heather-k1-modules --example multi_file` on Linux.
Each diamond has a base, N−2 independent arms and one entry, with two
declarations per file. Each fresh process measures discovery and segment
build followed by full K1 replay. Throughput uses all replayed declarations
and total time. Peak RSS comes from VmHWM. Cold starts with an empty segment
cache, warm retains it, and edit changes only the base theorem proof.

Set `K1_NOMINAL=1` on the same release command to add a parameterized list
and stream to every arm and use full arena replay. In this mode throughput
counts published constant slots, including generated ones.

## Reading statements back

`build.statements()?.read_back(name)` prints each theorem and axiom of a module the way an error there would show it, and elaborates the text in the same place. It returns the text and,
if that isn't the same term, where the two differ. `tests/read_back.rs` does this for the whole library:

```sh
scripts/test -p heather-k1-modules --test read_back -- --nocapture
```

`READ_BACK_ONLY=std::num` limits it to some modules. `READ_BACK_REPORT=/tmp/statements` writes every text to `/tmp/statements.std` and so on, which is a quick way to see what a change to the printer does.

## Repeated client edits

`open` and `open_files` build, and keep the parsed texts to ask questions with.
For a non-exporting client, `opened.with_client(name, |client| ...)` prepares
one index over the build's pinned dependencies. `client.check(source)` checks
an edit and returns its imported slot count. It does not write a segment.
The next edit starts from the imports that this one has loaded, and gets the
same answer as alone. Only one that uses `grind` begins anew, since that tactic
tries every rule in scope.
Use a fresh build for import changes, dependency edits or publication.
Ordinary `build` and `build_file` calls include source discovery, parsing,
signature validation and complete slot planning on each invocation.

For a separate kernel check of every edit, use
`opened.with_edits(name, limits, |session| ...)`. This loads **all** proof
bodies in the transitive imports, checks their joint K1 wire in a fresh
arena once and pins the result. Each `session.check(text)` elaborates a
complete replacement for the client and checks its declarations against
that prefix. The arena rewinds after success or failure. No earlier edit or
old client declaration can be a premise. The imports and their visibility
must stay fixed. Reopen after changing a dependency on disk. Imported and
local axioms are rejected. The wire limits apply to the initial prefix and
the same fuel allowance applies per declaration in each edit.

`CheckedEdit::symbols` includes the generated slots. `CheckedEdit::wire`
writes out the entire proof, including its imports, for standalone replay.
As with `Build::link`, `interface fn` bodies unfold for local proofs in
the flat wire. The source checker enforces visibility across modules.
Tests run during elaboration and have no slots in that wire.

The [proof_edit example](examples/proof_edit.rs) accepts a checked
template and a sequence of files with the same imports. From the root,

```sh
cargo build --release -p heather-k1-modules --example proof_edit
target/release/examples/proof_edit examples/c/tactic/objects.hthr \
    --out target/edits examples/c/tactic/objects.hthr
target/release/heather replay --arena --fuel 3000000000 target/edits/1.k1
```

Omit the buffer paths to feed one path per line on standard input. The
template supplies module identity, so relative imports use its directory.
Replies are tab-separated. `ready` gives import slots and setup time in
microseconds. `checked` gives the one-based request number, new slots and
microseconds for elaboration, linking the extension and checking it. The
timer excludes file I/O and optional export. `rejected` gives the request
number, writes the diagnostic on stderr and allows the next edit. Any
rejection makes the final exit status nonzero. `--out` requires a new
directory. The example refuses empty extensions.

### Measuring the indexed loader

Run the release benchmark from the workspace root.

```sh
for n in 1000 10000 50000 std; do
    cargo run --release -p heather-k1-modules --example hydration -- "$n"
done
```

Each case starts with a fresh temporary cache. The benchmark measures
31 checks against one pinned index and three distinct edits that each
reopen the warm cache and publish a client segment. Linux RSS is sampled
from `/proc/self/status` after the operations and includes the snapshot
and retained allocator memory. The samples measure current process RSS.

### Release measurements

Paired runs on the same four-CPU cloud workspace compared `9580a3c5c`
with the indexed loader. Other test processes were active. Times and RSS
for publishing are medians of three client edits. The indexed column is
the median of 31 non-publishing checks after preparing the index. Each
synthetic client returns one imported Nat. The std client returns True.

| Imports | Arena slots before → after | Publish before → after (ms) | RSS before → after (KiB) | Indexed check (µs) |
| --- | ---: | ---: | ---: | ---: |
| 1,000 | 1,000 → 1 | 11.02 → 5.97 | 5,216 → 5,060 | 9.04 |
| 10,000 | 10,000 → 1 | 74.10 → 57.85 | 31,780 → 17,336 | 9.53 |
| 50,000 | 50,000 → 1 | 365.17 → 289.05 | 117,652 → 100,808 | 9.20 |
| std::std | 6,424 → 4 | 2,856.42 → 296.53 | 109,984 → 106,424 | 27.59 |

The CLI counts 5,123 declarations in 65 std files. The client import
prefix has 6,424 slots after nominal expansion and helper deduplication.
The baseline used the complete prefix. The four selected slots are the
Bool family, its two constructors and its recursor. Index construction
and storage remain linear in the import namespace.
