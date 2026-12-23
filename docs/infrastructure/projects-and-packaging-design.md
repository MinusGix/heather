# Projects outside the checkout

Status, 2026-12-23: `heather new`, `init`, `check`, `watch`, `run`, `build` and
`fmt` work in a project of your own, with an installed copy of Heather. §1 to §4
describe what is there, and everything in them was run. §5 compares it with the
previous toolchain. **§6 lists decisions for Minus**. The first three, which differ from
what was decided on 2026-12-18, are settled. §8 and §9 are plans.

The first version of this document (2026-12-18) described the previous toolchain,
where its phases 1 and 2 were built. The move to K1 dropped that code. Both are at
the tag `legacy-final-2026-12`: this file, and `crates/cli` with `src/project.rs`,
`src/new_cmd.rs`, `src/toolchain.rs` and `tests/projects.rs`.

## 1. A project

```text
hello/
  heather.toml      name, version of Heather, functions for C
  .gitignore        ignores target
  src/main.hthr     a function and two theorems about it
  target/           everything Heather writes. Delete it whenever you like
```

```toml
[package]
name = "hello"
heather = "0.0.1"    # the version of Heather this is written for

# The functions that `heather build` compiles, so that C can call them.
[build]
exports = ["main::sum"]
```

These are all the keys there are. Every `.hthr` file under `src` is a module, and
its path is its name: `src/shapes/circle.hthr` is `shapes::circle`. A file that
proves things and one that is compiled are the same kind of file, so a project of
proofs is a project without `exports`.

| Command | In a project |
|---|---|
| `heather new hello` | Makes the folder above |
| `heather init` | Makes the current folder a project. Files that are there stay as they are |
| `heather check` | Checks every file under `src` |
| `heather watch` | The same, again after each saved change |
| `heather run main::sum 10,20,12` | Compiles the function, calls it and prints `42` |
| `heather build` | Writes `target/hello.o` and `target/hello.h` with the functions in `exports` |
| `heather fmt --write` | Formats every file under `src` |

They work from any folder of the project. `heather check src/main.hthr` checks one
file, and finds the project by where the file is, not by where you are.

A single file still needs no project: `heather check notes.hthr` and
`heather run notes.hthr::double 4` work anywhere and can import `std`. Without a
project there is no place for a cache, so each run checks the part of the library
that the file imports, which is slower.

## 2. How things are found

**The project** is the nearest folder with a `heather.toml`, from the file or the
current folder upwards.

**The library** belongs to the program, not to the project and never to the
current folder. `heather` looks in this order:

1. `HEATHER_LIB_DIR`, if it is set. If that folder has no library, it is an error.
   Using another one silently would hide the mistake.
2. `share/heather/lib` beside the `bin` that the program is in. This is how an
   installed copy finds it.
3. `lib` in a folder above the program. This is how `target/release/heather` finds
   the library of its checkout.

`heather --version` prints which one it uses. To install Heather by hand, copy two
things:

```text
/opt/heather/bin/heather                 target/release/heather
/opt/heather/share/heather/lib/          lib/
```

**An import** starts in the library if its first name is a folder there (`std`,
`native`, `x86`, `k1`, `c0`), and in `src` otherwise. So a project can't have
`src/std` or `src/native.hthr`, and Heather asks you to rename such a file. The
alternative is that `std::list` means one of two files. A file named
`src/list.hthr` is fine, which it wasn't with the flat names of the old library.
`c0` can't be imported from a project yet, because its files import each other
without the `c0::`.

**Checked modules** are kept in the project's `target/cache`. A module is checked
again only if it or something it imports changed.

**Another version.** `heather = "0.1.2"` accepts that release only, and
`heather = "0.1"` every 0.1 release. With any other Heather, every command in the
project stops at that line and says which version to install. If you want to try
the one you have, change the line. Heather never downloads anything. The version is
read first, so a key that only a newer Heather knows is not reported as a mistake.

The options `--root` and `--cache` still say all this by hand. With `--root`, no
project is looked for. The checkout's scripts use them.

## 3. A trial

Run on 2026-12-23 with a copy of the program in `/opt/heather/bin` and of `lib` in
`/opt/heather/share/heather/lib`, away from the checkout. Only the paths are
shortened, and `…` marks lines left out. `crates/k1-cli/tests/projects.rs` repeats
it.

```text
$ heather --version
heather 0.0.1
library: /opt/heather/share/heather/lib
$ heather new hello
Created hello. Next:

  cd hello
  heather check
  heather run main::sum 10,20,12

The program and its proof are in src/main.hthr.
$ cd hello
$ cat src/main.hthr
import std::core;
import std::num;

// Adds up a list. Try it: heather run main::sum 10,20,12
fn sum(xs: List<Nat>) → Nat {
    match xs {
        Nil => 0,
        Cons(x, rest) => x + sum(rest),
    }
}

// Both sides compute to 42.
theorem sums_to_42(): sum([10, 20, 12]) = 42 { Refl() }

// For all lists: adding up two lists, one after the other, gives the sum of
// their sums. In the second case, `omega` uses the theorem on the shorter list.
theorem sum_append(xs, ys: List<Nat>): sum(append(xs, ys)) = sum(xs) + sum(ys) {
    match xs {
        Nil => by omega,
        Cons(x, rest) => by omega,
    }
}
$ heather check
hello: checked 3 declarations in 1 file, and 2886 in 43 files of the library (903.73 ms)
cache: 0 hits, 44 misses
$ heather check
hello: checked 3 declarations in 1 file, and 2886 in 43 files of the library (11.08 ms)
cache: 44 hits, 0 misses
$ heather run main::sum 10,20,12
42
```

Now a mistake in the function (`x + 1 + sum(rest)`), and after putting that right,
one in the theorem (`= sum(xs)` instead of `= sum(xs) + sum(ys)`):

```text
$ heather check
src/main.hthr:13:48: error: `Refl()` proves an equality only when both sides compute to the same value
theorem sums_to_42(): sum([10, 20, 12]) = 42 { Refl() }
                                               ^^^^^^
 goal: sum([10, 20, 12]) == 42
 left: 45
right: 42
$ heather check
src/main.hthr:19:16: error: omega: counterexample to sum(append(Nil, ys)) == sum(Nil) [sum(append(Nil, ys)) = 1]
        Nil => by omega,
               ^^^^^^^^
```

With both repaired, from another folder of the project, and called from C:

```text
$ cd src
$ heather check
hello: checked 3 declarations in 1 file, and 2886 in 43 files of the library (11.44 ms)
cache: 44 hits, 0 misses
$ heather build
wrote ~/hello/target/hello.o, ~/hello/target/hello.h (export sum)
$ cd ..
$ cat main.c
#include <stdio.h>
#include "target/hello.h"

int main(void) {
    const uint64_t xs[] = {10, 20, 12};
    printf("sum = %llu\n", (unsigned long long)sum(xs, 3));
}
$ cc main.c target/hello.o -o target/hello
$ target/hello
sum = 42
```

Things that go wrong:

```text
$ heather check
src/main.hthr:2:1: error: cannot import std::nmu (/opt/heather/share/heather/lib/std/nmu.hthr): there is no such file
import std::nmu;
^^^^^^^^^^^^^^^^
Did you mean `std::num`?
$ heather check
heather.toml:2:1: error: unknown key `nmae`
nmae = "hello"
^^^^
Did you mean `name`?
$ heather check
heather.toml:3:11: error: this project is for Heather 0.9, and this is Heather 0.0.1
heather = "0.9"    # the version of Heather this is written for
          ^^^^^
Install Heather 0.9, or change this line to "0.0.1" and see what `heather check` finds.
$ cd ..
$ heather check
there is no heather.toml in this folder or above it, so this is not a Heather project.
Start one with `heather new <name>`, or with `heather init` in this folder.
To check a file that is in no project, name it: `heather check file.hthr`.
$ mv /opt/heather/share/heather /opt/heather/share/away
$ cd hello
$ heather check
src/main.hthr:1:1: error: cannot import std::core: Heather's library was not found
import std::core;
^^^^^^^^^^^^^^^^^
It belongs in /opt/heather/share/heather/lib, next to /opt/heather/bin.
If it is somewhere else, set HEATHER_LIB_DIR to the folder that contains `std`.
```

## 4. What it can't do yet

- **Few functions can be compiled.** `run` and `build` go through C. A function can
  take and give `Nat`, `Bool` and `List<Nat>`. One that uses `*`, or most uses of
  `decreases`, is refused with a message that says so
  ([issue](../../issues/c-backend-multiplication-and-memory.md)). Checking has no
  such limit.
- **A function in `target/hello.o` has little memory.** If it recurses on a large
  number it stops the program, where `heather run` gives it more memory and prints
  a reason (same issue). A loop over a list, such as `sum`, isn't affected.
- **The version means little until there are releases.** It is `0.0.1` in every
  build today, and nothing compares the program with the library beside it.
- **No release is made.** `scripts/package-release` and `scripts/warm-release-cache`
  still build the removed crate. The two copies in §2 are all that is needed.

## 5. What the previous toolchain had

| It had | Now |
|---|---|
| `new`, `init`, plain `check` and `build` in a project, library lookup, a version pin | **Back**, described above |
| `run` for a compiled program | **Back** for functions: arguments on the command line, answer printed. A program with its own `main` waits for the native compiler |
| `watch` | **Back**, without the daemon |
| `new --bin`, `--math`, `--lib`, `--dropin` | **Not wanted.** See decision 3 |
| `[targets.main]` with `entry`, `kind`, `optional`, `stack`, `arena` | **Not now.** One list of functions covers what can be compiled today. When Heather builds programs, they will need names and this table is the likely shape |
| `[paths]` to rename `src` and `tests` | **Not wanted.** One layout |
| `[policy] deny-axioms` | **Not wanted** for now. `heather check --deny-axioms` says it where it is enforced, in CI |
| `[package] version` | **Later**, with dependencies. Nothing reads it before that |
| `heather-toolchain`, a second file with the version | **Not wanted.** Two places can disagree, and the old code had an error for that |
| `^0.1`, `>=0.1, <0.2`, `--ignore-toolchain` | **Not wanted.** `0.1` says the first two, and editing the line replaces the option |
| A shared cache for all projects, a warmed cache in the release, `cache status`, `cache prune` | **Not needed now.** They existed because a first check took minutes. It takes about a second. See decision 1 |
| `ok (cache)` and `ok (stdlib cache)` | The `cache:` line gives hits and misses |
| `verify`, a check without a cache | **Wanted, in a stronger form.** See decision 4 |
| `test`, for a `tests` folder | **Not wanted.** `theorem sums_to_42` is a test, and `check` runs it |
| `env` | One line of `heather --version` |
| `goals`, `eval` | `?goal` in a proof prints the goal. `run` covers part of `eval` |
| `fix`, `explain`, `x`, `daemon`, `show` | **Not part of this.** See [cli-design.md](cli-design.md) |

## 6. Decisions for Minus

**1 to 3 are decided: Minus agreed to them as built on 2026-12-23.** They replace
the decisions of 2026-12-18, because the reasons for those have changed. The others
are open. Each one is built as recommended unless it says otherwise.

1. **Where checked modules are kept.** You decided on one cache for all projects in
   `~/.cache/heather`. I put them in each project's `target/cache`. That decision
   was made when a first check took minutes. Now a new project's first check takes
   about a second, and the cache takes a few megabytes. The current cache also
   remembers one version of each module *name*, so two projects that both have
   `src/main.hthr` would push each other out, and nothing removes old entries.
   Everything in `target` means you can delete a project and nothing is left behind.
   *Recommendation: keep it this way until many projects or a much larger library
   make the first check slow again.*
2. **How a version is written.** You decided on exact versions and ranges, in
   `heather.toml` or `heather-toolchain`. I kept `"0.1.2"` and `"0.1"`, in
   `heather.toml` only. *Recommendation: keep it. `heather-toolchain` can return if
   a version manager needs it.*
3. **One starter.** You decided on four template options. I left them out.
   *Recommendation: keep it. If a second kind of project becomes common, a folder in
   `examples` to copy shows more than an option.*
4. **`heather verify`.** *Not built.* You decided on a command that checks without a
   cache. K1 can do better: write out the declarations and let the small reference
   kernel check them again, independent of the elaborator, the fast kernel and the
   cache. Today that is `heather wire src/main.hthr -o main.k1` and then
   `heather replay main.k1`, which took about 4 seconds for the starter and the
   library it uses. *Recommendation: make `heather verify` do both for the whole
   project.*
5. **Which library folders a project can import.** You decided on all of them, and
   that is how it is. The price is that their names are taken: `std`, `native`,
   `x86`, `k1` and `c0`. A new folder in a later release could take a name that a
   project uses, and that project would get an error with the rename to make.
   *Recommendation: keep it, and put new libraries under `std` or another existing
   name.*
6. **Several versions side by side.** *Not built.* A project can say which version it
   wants, but nothing switches to it. *Recommendation: wait for a second release. Then
   installing each version in its own folder and letting `heather` start the one the
   project names is less work than a separate version manager.*
7. **A library from another version.** *Not built.* If someone replaces the program
   and not the library, errors will appear inside `std`. *Recommendation: when
   releases start, put a file with the version in `lib` and compare it at start.*

## 7. Commands I'd leave out

`heather add` and `heather update` wait for dependencies. `heather clean` is
`rm -r target`. `heather doc` and a language server for projects are worth having
and are larger than this change. The old language server read `heather.toml`, and
nothing replaces it yet.

## 8. Dependencies, Cycles, and Foreign Code (C / C++ / Rust)

> Written for the previous toolchain, and still the plan. `DeclRecordCache`,
> `crates/linked`, `heather obj`, `owned fn` and `[targets]` below are its names for
> things that K1 doesn't have or does differently.
> K1 also refuses files that import each other in a circle, so the first point about
> cycles would have to be built.

### 8.1 Less crate-centric Heather dependencies (Phase 3)

When external dependencies arrive (post-v0.1, offline/local first):

- **Start with `path` deps** (monorepos / local siblings), then `git` deps
  locked to exact commits in `heather.lock` via an explicit fetch command.
  `check` and `build` never touch the network.
- **A dependency is a module root, not a Rust crate:**
  - Adding a dependency exposes its root (`<dep>.hthr` + `<dep>/` or its
    configured `src/`).
  - `DeclRecordCache` still caches per declaration across the whole resolved
    graph.
  - `loader::Walk::done` deduplicates diamonds by canonical path.
- **Cycle story vs. Lean and Rust:**
  - **Within a project** (and across lockstep workspace members sharing one
    commit/checkout): full cross-file order independence via existing Tarjan
    SCC elaboration. Only true *declaration* cycles (cyclic `sig`,
    `inst_head`, `expand_gen`) are errors.
  - **Across pinned external dependencies:** naturally acyclic by version
    pinning (a committed external release cannot import your unreleased repo),
    without baking a crate-DAG wall into the elaborator.

### 8.2 Workspaces (Phase 3)

A workspace groups multiple `heather.toml` projects (e.g., a math core, a
verified C drop-in, and a CLI tool) sharing one `heather.lock`, one cache, and
one target directory — without forcing crate-boundary boilerplate between them.

### 8.3 Leaving a clean seam for first-class C / C++ / Rust

Heather already has three real bridges to native ecosystems:

- **Emitting drop-ins:** `owned fn` → System V `.s`/`.o` with C declarations
  and checked certificates (`heather build --emit asm`).
- **Linking Heather into Rust:** `crates/linked/` consumes verified Heather
  `.s` exports directly from Rust.
- **Ingesting foreign objects:** `heather obj lift` lifts x86-64 `.o` bytes
  (proved by `refl`) and `heather obj audit` reports what is proved vs. gray.

So the project model must **not** assume "a dependency is always `.hthr` files"
or "a target is always a pure standalone ELF." Keep the manifest seam open:

- `[targets.<name>]` already distinguishes `kind = "elf"` vs `kind = "asm"`
  (later extendable to `kind = "obj"`, `kind = "staticlib"`, or a Rust crate
  glue artifact).
- Future `[dependencies.<name>]` or `[foreign.<name>]` entries can declare a
  C/C++/Rust object, archive, or crate — either to **link** alongside Heather
  outputs or to **lift & audit** against Heather specifications under
  `heather obj audit`.
- No need to design C/Cargo build invocations yet; just avoid baking
  Heather-only assumptions into path resolution, target names, or lockfile
  structure.

---

## 9. Deep Dive: Ambient Registries, Orphan Rules, and Agents

> Also from 2026-12-18. The recommendation stands. Which of the forms named here K1
> has was not checked again.

This is the single most subtle language/packaging trade-off when leaving Rust's
crate model behind.

### 9.1 Why Rust needed orphan rules (and what changes in Heather)

Rust forbids `impl ForeignTrait for ForeignType` to protect three things:

1. **Coherence for unverified invariants.** In Rust, `BTreeMap<K, V>` and
   `HashMap<K, V>` do not mention which `Ord<K>` or `Hash<K>` instance built
   them. If two crates define different `Ord<K>` impls and both touch the same
   map, memory safety holds but the data structure's logical invariant silently
   corrupts.
2. **Preventing silent upgrade breakage.** Two competing impls cannot both
   exist in one link graph, so adding a trait impl in a dependency can't
   silently change program behavior.
3. **Avoiding a global link-time check.** Separate crate compilation can reject
   overlaps locally without seeing downstream dependents.

**Heather changes the calculus fundamentally:**

- **Soundness does not rely on orphan rules.** In a dependent proof assistant,
  a specification or invariant *carries the instance dictionary*. Two distinct
  `Cmp<K>` instances cannot silently make a false proof pass: either the terms
  fail to convert (caught by the kernel!) or the type is explicitly
  parameterized by the instance.
- **Heather already forbids silent reinterpretation.** Under
  [`modules-design.md`](../language/modules-design.md) §8, `Names` and `Traits`
  are **monotone and never shadow**. Adding a second visible instance for
  `(C, T)` produces a loud, structured ambiguity error at the use site naming
  both origins — never a silent switch to a different instance.
- **Scoped overrides already exist** (Wave C2 & E3):
  - `import M hiding instances;` / `hiding instances::<Class>;`
  - `import M hiding designations;` / `hiding evidence;`
  - `use instance <path>;` (module-scoped, non-transitive)
  - `let instance …;` (block-scoped)
  - `priv` / `pkg` visibility on `instance` and `designation` declarations
- **Agents change the migration cost of rare collisions.** Rust's orphan rules
  impose a *permanent* tax (newtype wrappers leaking through every API) to
  prevent a *rare* upgrade event (two deps defining the same instance). When
  collisions are loud, structured, and kernel-checked, an agent (or
  `heather fix`) can mechanically repair a collision in seconds and prove the
  result still checks.

### 9.2 Comparison of Alternative Designs

| Strategy | Allows `impl Trait for ForeignType`? | Preserves ambient ergonomics? | Silent breakage risk? | Upgrade / conflict cost | Verdict |
| --- | --- | --- | --- | --- | --- |
| **Rust orphan rules** | No (forces newtypes) | Yes | None | High permanent boilerplate tax | **Reject** — fights Heather's model and math ergonomics |
| **Lean-style global priority numbers** | Yes | Yes | **High** (priority tweaks silently change resolution) | Subtle bugs | **Reject** — violates Heather's never-reinterpret invariant |
| **Heather status quo** (monotone ambiguity + `hiding` / `use instance` / `let instance`) | **Yes** | **Yes** | **None** | Local, loud, agent-fixable | **Keep as the foundation** |
| **Dependent dictionary-indexed specs** (e.g., `SortedBy(cmp, map)`) | Yes | Yes | None (even semantically for `BTreeMap`/`HashMap`!) | Zero for non-order-sensitive APIs; explicit where it matters | **Adopt as stdlib idiom** for invariant-bearing containers |
| **Opt-in `use` policy layer** (already reserved in `modules-design.md` §8) | Yes | Yes (explicit) | None | Lets noisy third-party bundles opt into policy separation without breaking intra-project ambient use | **Keep as escape hatch** if large dep graphs get noisy |
| **Opt-in orphan lint** (`lint/orphan-instance`) | Yes (still legal!) | Yes | None | Zero tax for apps/proofs; polite-citizen check for published libs | **Good additive tool** (social convention, not a compiler wall) |
| **Canonical instance pinning in `heather.toml` / lockfile** | Yes | Yes | None | Project-wide default choice for a disputed `(Class, Type)` pair (audited in assurance/env) | **Interesting future option** if multi-dep collisions become frequent |
| **Agent-assisted migration (`heather fix` + structured JSON)** | Yes | Yes | None (kernel re-checks!) | Turns rare collisions into one cheap, verifiable patch | **Major force multiplier** |

### 9.3 Recommendation

**Do not add Rust-style orphan rules.** Instead, combine four pieces that play
to Heather's strengths:

1. **Keep ambient registries and unrestricted `impl Trait for ForeignType`** as
   first-class language features, backed by monotone ambiguity-at-use.
2. **Use visibility (`priv`/`pkg`) and `export`** so packages curate which
   instances are part of their public API instead of leaking internal helpers.
3. **Offer an opt-in `lint/orphan-instance`** (off by default) for published
   libraries that want to warn authors before introducing an unrequested
   global orphan instance.
4. **Make ambiguity diagnostics maximally agent-repairable.** Every
   ambiguous-instance diagnostic should emit structured JSON carrying:
   - the `(Class, Type)` head,
   - both competing instance canonical paths and declaration spans,
   - the exact candidate fixes (`use instance <A>;`, `import <M> hiding instances::<Class>;`, or block-local `let instance`),
   so agents and `heather fix` can resolve upgrades cleanly and let the kernel
   verify the migration.

And where a data structure's correctness genuinely depends on *which* instance
was used (like `Ord` on a sorted map or `Hash` on a table), Heather's dependent
types let the API/proof **name the instance dictionary directly** rather than
pretending global coherence exists.

---

