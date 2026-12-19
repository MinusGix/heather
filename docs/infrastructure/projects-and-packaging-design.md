# Standalone Projects, Packaging, and Project-Aware CLI

Status: **proposal / accepted direction (2026-12-18).** Synthesizes Heather's
existing module, cache, and CLI architecture with the decisions needed to make
standalone projects outside the Heather checkout work like Lean and Rust —
without inheriting Cargo's crate-centrism or Lean's file-cycle pain.

Extends [cli-design.md](cli-design.md) (§5.1, §13),
[module-paths-design.md](../language/module-paths-design.md),
[package-order-independence-design.md](../language/package-order-independence-design.md),
and [release-first-run](../../work/release-first-run.md).

---

## 1. Goals and Non-Goals

### Goals

1. **Simple, obvious project creation** from anywhere on disk: create a
   standalone directory with a pinned Heather version, standard library access
   out of the box, and instant usability for both executable code and proofs.
2. **One project shape for math, binaries, drop-in libraries, and hybrids.**
   Many Heather projects prove theorems about code they compile — and many
   expose multiple executables or System V `.s`/`.o` objects alongside specs.
3. **Less crate-centric than Rust.** Avoid splitting one coherent idea into
   `foo-core`, `foo-types`, and `foo-derive` solely to satisfy acyclicity,
   compilation granularity, or orphan-rule boundaries.
4. **Fewer cycle issues than Lean.** Preserve Heather's cross-file order
   independence and SCC-based elaboration inside a project (and lockstep
   workspaces) so authors do not have to split `Defs.hthr` / `Lemmas.hthr`.
5. **Fast, honest first runs.** Use cached/pre-warmed libraries by default,
   always say so in the assurance line, and keep a clean zero-cache exact path.
6. **Clean future seam for C / C++ / Rust.** Heather already lifts, audits,
   and links with native object code; the project model must not overindex on
   pure-Heather source trees.

### Non-Goals (for v0.1)

- **No network fetching or central package registry.** `check` and `build` stay
  offline (consistent with [cli-design.md](cli-design.md) §12).
- **No scripted build DSL** (no `build.rs`, no `lakefile.lean`). Keep
  `heather.toml` declarative and statically inspectable.
- **No bulk `lib/` directory reorganization.** Defer
  [migrate-lib-to-module-paths](../../issues/migrate-lib-to-module-paths.md)
  until after standalone projects work.
- **No over-designing foreign C/C++/Rust builds yet** — only ensure the
  manifest and target model leave room for them.
- **No breaking single-file workflows.** `heather check foo.hthr` and
  `heather run foo.hthr::main` must continue working without any `heather.toml`.

---

## 2. Core Model: Project ≠ Crate ≠ Module Graph

Most friction in Rust/Cargo and Lean/Lake comes from fusing orthogonal concepts
into a single boundary:

| Concern | Rust / Cargo | Lean / Lake | Heather (existing architecture) |
| --- | --- | --- | --- |
| **Incremental / caching unit** | Crate | Module (`.olean`) | Declaration (`DeclRecordCache`, Wave B1) |
| **Order-independence unit** | Crate (must be DAG) | File (must be DAG) | Reachable file graph with Tarjan SCCs |
| **Namespace / visibility unit** | Crate | Directory root | Package root (`<pkg>.hthr` + `<pkg>/`) |
| **Build artifact unit** | Crate type (`lib` vs `bin`) | `lean_lib` / `lean_exe` | Entry point (`owned fn` → ELF or SysV `.s`/`.o`) |
| **Coherence / orphan control** | Rigid crate orphan rules | Global env + priority numbers | Ambiguity-at-use + scoped registries (Wave C2/E3) |
| **Trust boundary** | Crate / `unsafe` | Kernel + axioms | Proof certificate + `--deny-axioms` + assurance record |

Because Heather already separates these concerns, **`heather.toml` is a project
manifest, not a crate definition and not a build script.** It owns only four
things:

1. **Identity & toolchain pin** (project name, project version, Heather version).
2. **Source roots & dependencies** (where `.hthr` — and later foreign — inputs live).
3. **Named outputs (`[targets.<name>]`)** (zero, one, or many ELFs or SysV `.s`/`.o` exports).
4. **Stricter-only policy** (e.g., `deny-axioms = true`; nothing that weakens a verdict).

---

## 3. Ground Truth in the Repository Today

Four concrete gaps currently prevent standalone projects from working outside
the Heather checkout:

1. **Split library discovery.**
   [`crates/cli/src/native/support.rs`](../../crates/cli/src/native/support.rs)
   checks `HEATHER_LIB_DIR` → `<exe>/../share/heather/lib` → `./lib` (gated by
   sentinel files `native/function_ir/function_ir_compile.hthr` and
   `std/core/logic.hthr` so an unrelated project's `lib/` is not mistaken for
   Heather's).
   [`crates/cli/src/config.rs`](../../crates/cli/src/config.rs)
   (`default_search`), [`crates/cli/src/env_cmd.rs`](../../crates/cli/src/env_cmd.rs),
   and [`crates/lsp/src/main.rs`](../../crates/lsp/src/main.rs) do **not** check
   `HEATHER_LIB_DIR` or `<exe>/../share/heather/lib` — they only check
   `lib/std` and `lib` under `cwd`.
2. **cwd-relative `STDLIB_DIR` and `LintProfile`.**
   [`crates/cli/src/loader.rs`](../../crates/cli/src/loader.rs) hardcodes
   `STDLIB_DIR = "lib/std"` and canonicalizes it relative to `cwd` to assign
   `LintProfile::Stdlib`. Outside the Heather checkout, stdlib modules lose
   their `Stdlib` lint profile, which is part of their module image key.
3. **Flat-stem stdlib layout.**
   [`lib/std/std.hthr`](../../lib/std/std.hthr) sits inside `lib/std/` so that
   `lib/std/` stays a flat search root rather than becoming a `std::…` package
   subtree that hides flat stems (`nat`, `list`, `omega`, …). Because flat stems
   share a global namespace, a user file named `src/list.hthr`, `src/parser.hthr`,
   `src/string.hthr`, or `src/tree.hthr` can collide with a shipped stdlib stem.
4. **Cold cache & cwd-relative cache directory.**
   [`crates/cache/src/lib.rs`](../../crates/cache/src/lib.rs) defaults to
   `.heather/cache` relative to `cwd`. Every new project starts cold and pays
   minutes checking its stdlib imports
   ([`work/release-first-run.md`](../../work/release-first-run.md)). Also
   `Cargo.toml` currently reports `workspace.package.version = "0.0.1"`; a
   real release tag will give version pins concrete meaning.

---

## 4. Configuration Split: `heather.toml` vs `.heather/config.toml`

[cli-design.md](cli-design.md) §5.1 and §13 already reserved `heather.toml`
for projects and placed workspace tool config in `.heather/config.toml`. Keep
that boundary sharp:

| File | Committed? | Purpose | May weaken a verdict? |
| --- | --- | --- | --- |
| **`heather.toml`** | Yes | Project identity, Heather version pin, source roots, deps, targets, strict policy (`deny-axioms`) | **No** (no `-Z`, no `accept-stale-images`, no `only`) |
| **`heather-toolchain`** | Yes (optional) | Single-line Heather version pin for shims/editors/version managers (Lean-style) | **No** |
| **`heather.lock`** | Yes (when external deps exist) | Exact resolved dependency revisions/hashes (Phase 3) | **No** |
| **`.heather/config.toml`** | Repo-dependent | Local/workspace tool settings: resource rails (`limits`), presentation profiles, `[x]` tasks, local search overrides | **No** |
| **`~/.heather/config.toml`** | User-local | Presentation defaults (`format`) only | **No** |

### Discovery rule

Walk up from `cwd` looking for the nearest `heather.toml` (project root) and
independently for the nearest `.heather/config.toml` (workspace tool config).
Both may live in the same directory or in a parent monorepo directory.

### Zero-dependency TOML parser

[`crates/cli/src/config.rs`](../../crates/cli/src/config.rs) already ships a
strict zero-dependency TOML subset parser (tables `[a.b]`, strings, integers,
booleans, arrays, inline tables, comments; refuses unknown keys with line
numbers and "did you mean"). Reusing it for `heather.toml`:

- Preserves the repository dependency policy
  ([dependency-policy.md](../../issues/dependency-policy.md)).
- Naturally favors **named tables** (`[targets.server]`) over `[[arrays]]`,
  which guarantees every target has a unique CLI identifier and gives clean
  `heather build server` / `heather run server` ergonomics.

---

## 5. `heather.toml` Schema (Sketch)

```toml
[package]
name = "hello"
version = "0.1.0"
heather = "0.1.0"          # pinned toolchain version (see §8)

[paths]
src = "src"                # default; optional
tests = "tests"            # default if present; optional

[policy]
deny-axioms = false        # stricter-only project policy; CI may pass --deny-axioms

# Optional build outputs. A pure math/proof project may omit [targets] entirely.
# Each target names an entry point (`module::fn`) and artifact kind.
[targets.main]
entry = "app::main"
kind = "elf"               # "elf" (default) or "asm" (System V .s + certificate)
optional = true            # if user deletes `app::main` / `src/app.hthr`, check still passes (see §6.2)
# args = ["zeros:4096"]    # optional compile-time owned-fn ABI args
# stack = "1MiB"           # optional stack budget
# arena = "16MiB"          # optional arena budget
# certify = true           # default true; false maps to --no-certify (always shown in verdict)

[targets.crc32_obj]
entry = "crc::crc32"
kind = "asm"

# Reserved for Phase 3 (offline/local path first; git/registry later):
# [dependencies]
# helper = { path = "../helper" }
#
# Reserved for future first-class foreign code (see §9.3):
# [foreign.fast_hash]
# ...
```

Design notes:

- **Stricter-only `[policy]`.** Setting `deny-axioms = true` makes `check` and
  `build` stricter. Any attempt to put `accept-stale-images`, `only`, `z`, or
  `review = false` in `heather.toml` is refused with `cli/bad-config`, matching
  `config.rs`'s existing `COMMAND_LINE_ONLY` rule.
- **No `kind = "lib"` needed.** Every `.hthr` file in `src/` is already
  importable and checkable as a module. Only emitted native artifacts need a
  `[targets.<name>]` entry.
- **Explicit `owned fn` sizing.** Today's real `owned fn` programs (e.g.,
  [`examples/owned-native/filters.hthr`](../../examples/owned-native/filters.hthr))
  require compile-time buffer specs (`--arg zeros:4096`), `--stack`, and
  `--arena`. Putting them on `[targets.<name>]` solves a real current pain
  point rather than inventing speculative knobs.
- **Target `entry` names a module path and function**, resolved through the
  same loader rules as `heather build <module>::<fn>`.
- **Multiple outputs in one project** are just multiple `[targets.<name>]`
  tables: multiple ELFs, a mix of ELFs and drop-in `.s` files, or zero targets
  for a pure proof library.

---

## 6. Project Layout and `heather new` Default Shape

### 6.1 Default directory layout

```text
hello/
  heather.toml
  .gitignore               # ignores target/ and .heather/
  src/
    app.hthr               # small `owned fn main` + proved theorem about it
```

Why `src/` instead of putting `.hthr` files at the repo root:

- Keeps `README.md`, `heather.toml`, `docs/`, C harnesses, Rust crates, and
  `target/` cleanly separate from Heather module discovery.
- Matches Rust's mental model with zero surprise.
- Supports **seamless growth** with Heather's existing package-root rule
  ([module-paths-design.md](../language/module-paths-design.md)):
  - Start with one flat file: `src/app.hthr` (`owned fn main` cannot live in a
    module named `main`, because its generated `main::schema` companion would
    read as a member of module `main`).
  - Add helper modules under `src/` directly (`src/util.hthr`), or group the
    project under a package root (`src/hello.hthr` + `src/hello/...`) with zero
    manifest rewrite and zero change to `heather check`.
  - Add tests under `tests/` when needed.

### 6.2 Default starter file: hybrid code + proof

Per Minus's direction, `heather new <name>` creates a **single hybrid starter**
that immediately exercises both compiled `owned fn` code and a theorem — no
choice paralysis required up front:

- A tiny `owned fn main(...) -> u64` (compilable and runnable out of the box
  via `heather build` / `heather run`).
- A small `theorem` proving a property about it (or a pure helper it calls), so
  the project is immediately a live proof workspace too.
- Default `[targets.main]` configured to compile `app::main`.

**Deleting `main` must be painless.** Many users will immediately run
`heather new my-proofs`, delete `owned fn main` (or replace `src/app.hthr`
with math modules), and run `heather check` / `heather build`. Three ways to
handle that cleanly:

1. **`optional = true` on the generated `[targets.main]`** (shown in §5):
   - If `app::main` exists, `heather build` compiles it and `heather run` runs it.
   - If `app::main` (or `src/app.hthr`) was deleted, `heather check` simply
     checks the remaining modules under `src/`, and `heather build` notes that
     no active targets exist instead of failing with a confusing missing-entry
     error (while an explicit `heather build main` still reports that
     `app::main` was not found).
2. **Or convention-based implicit target** (if no `[targets]` section is
   written at all, auto-detect `app::main` when present, like Cargo's
   `src/main.rs` auto-discovery).
3. **Recommendation:** auto-discover `app::main` when `[targets]` is absent
   *or* generate explicit `[targets.main]` with `optional = true`. Wait —
   explicit `optional = true` is more visible and self-documenting (users see
   immediately how to add a second binary or switch `kind = "asm"`), while
   deleting `main` stays a zero-friction no-op on `heather check`.

**Template flags:** keep the hybrid starter as the zero-flag default, and
offer lightweight template flags (`--bin`, `--math`, `--lib`, `--dropin`) for
users who already know the shape they want:

- default (no flag): hybrid `src/app.hthr` (`owned fn main` + theorem) with
  `optional = true` on `[targets.main]`.
- `--bin`: executable-oriented `src/app.hthr` + `[targets.main]`.
- `--math`: pure proof workspace (`src/<name>.hthr`, no `[targets]`).
- `--lib`: package-root library (`src/<name>.hthr` + `src/<name>/`, no
  `[targets]`).
- `--dropin`: System V `.s` export template (`kind = "asm"`) with a behavioral
  specification theorem.

---

## 7. Standard Library, Search Path, and Caching

### 7.1 Unified toolchain library discovery

Move the discovery logic from
[`crates/cli/src/native/support.rs`](../../crates/cli/src/native/support.rs)
into a shared helper (e.g., in `heather_cli::config` or `heather_cli::toolchain`)
used by `check`, `goals`, `eval`, `build`, `run`, `watch`, `env`, `native`,
`loader::lint_profile`, and `crates/lsp`:

1. Explicit `-L` flags (user/command override).
2. `HEATHER_LIB_DIR` environment variable.
3. Installed sibling layout: `<exe>/../share/heather/lib`.
4. Workspace `.heather/config.toml` `[paths] search` (when inside a workspace
   such as the Heather checkout itself).
5. Fallback `./lib` **only** when sentinel files exist (so a user's own `lib/`
   directory is never mistaken for Heather's).

And resolve `STDLIB_DIR` for `LintProfile::Stdlib` from that **discovered
toolchain lib root** (`<lib_root>/std`), not cwd-relative `"lib/std"`.

### 7.2 Which shipped libraries are on the default search path?

Per Minus's decision: **expose all shipped library trees** (`<lib_root>/std`
and `<lib_root>`, matching `.heather/config.toml`'s current `["lib/std", "lib"]`).
Users can import from `std`, `lang/ownership` (`owned`, `io`, `linux_world`),
`native`, `c0`, or `kernel_model` without special flags.

When a user's own module under `src/` happens to share a flat stem with a
shipped library file (e.g., `src/list.hthr`), the diagnostic should clearly
explain both paths and suggest either renaming the file or wrapping project
modules under a package root (`src/<project>.hthr` + `src/<project>/list.hthr`).
Moving `lib/` files into hierarchical package roots remains deferred
([migrate-lib-to-module-paths](../../issues/migrate-lib-to-module-paths.md)).

### 7.3 Cache-by-default with visible assurance (and fast-enough as the real goal)

Per Minus's decision:

- **`heather check` reads the cache by default** (both the shipped read-only
  toolchain stdlib cache and the project/user writable cache).
- **The assurance line always says what was cached** — never hiding trust
  state (preserving the Coq `vos` lesson):
  - `ok (stdlib cache)` when only shipped toolchain modules replayed.
  - `ok (cache)` when project declarations also hit cache.
  - `ok` (bare) **only** when every declaration in the run faced this build's
    kernel directly.
- **Zero-cache exact verification (`heather verify`):**
  Provide a dedicated `heather verify` verb that checks everything directly
  against this build's kernel with no cache (equivalent to
  `heather check --no-cache`). `verify` **does not forbid axioms** — both
  `heather check` and `heather verify` must always make it unmistakable in
  their assurance output whenever a checked target reaches user axioms
  (keeping `--deny-axioms` as the explicit opt-in policy to refuse them).
  `heather check --no-cache` remains available as well.
- **Unified cache across projects and versions:**
  Use a single shared content-addressed writable cache root (e.g.,
  `$XDG_CACHE_HOME/heather/`, overridable by `HEATHER_CACHE_DIR`), layered
  above any read-only shipped toolchain cache (`<exe>/../share/heather/cache/`).
  Because `crates/cache` already keys entries by content hash plus
  `KERNEL_SEMANTICS` and `ELABORATOR_SEMANTICS`, sharing one store across
  projects and Heather versions avoids duplicate stdlib warming and keeps
  cross-version reuse honest (a mismatch is a miss, never a wrong verdict).
  Adding cache pruning/GC later keeps disk usage bounded over time.
- **Long-term North Star:** caching is a bridge, not the end state. Keep
  driving elaboration, conversion, and kernel checking fast enough that cold
  checks on ordinary projects feel effortless even without a cache.

> **Note on existing repo behavior:** Inside the Heather repo itself (where
> `CLAUDE.md` and `scripts/test` distinguish the unflagged merge gate from
> `-P cached`), decide during Phase 1 whether a bare `heather check` switches
> globally or respects an explicit `--no-cache` in `scripts/` / CI gates. Any
> transition must keep every merge-gate script and test asserting exact
> checking loud and unambiguous.

---

## 8. Pinning the Heather Version (Both Mechanisms)

In a proof assistant, the compiler, kernel, tactics, and stdlib move together,
so pinning the exact Heather version matters far more than in typical systems
languages. Heather supports **both**:

1. **`heather.toml`** — `[package] heather = "0.1.0"` (single-file default for
   every new project; keeps everything declarative in one manifest).
2. **`heather-toolchain`** — optional Lean-style single-line file (e.g.,
   `0.1.0` or `nightly-2026-12-18`) for version managers (`heatherup`), Nix
   wrappers, editors, and directories without a `heather.toml`.

### Precedence and mismatch rules

- **Both present and equal:** silent.
- **Both present and disagree:** **hard error** (`cli/toolchain-mismatch`),
  naming both files and both values — never silently pick one.
- **Running binary mismatches the pin:** report clearly (never silently ignore,
  never auto-download). Support both **exact pins** (`"0.1.0"`) and **version
  ranges** (e.g., `"0.1"`, `"^0.1.0"`, `">=0.1, <0.2"`):
  - An exact pin or range that does not match the running binary is a loud
    error naming both the pin (with its source file) and the running version,
    with a `note:` naming the override flag (e.g., `--ignore-toolchain`).
  - Exact version string comes from `env!("CARGO_PKG_VERSION")` (and `heather
    env` prints `toolchain-pin`, its source file, and match status).

`heather new` writes `heather = "<current-version>"` into `heather.toml` and
does not need to clutter minimal projects with a second file — users who want
`heather-toolchain` (or tools that generate it) get first-class support for it
automatically.

---

## 9. Dependencies, Cycles, and Foreign Code (C / C++ / Rust)

### 9.1 Less crate-centric Heather dependencies (Phase 3)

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

### 9.2 Workspaces (Phase 3)

A workspace groups multiple `heather.toml` projects (e.g., a math core, a
verified C drop-in, and a CLI tool) sharing one `heather.lock`, one cache, and
one target directory — without forcing crate-boundary boilerplate between them.

### 9.3 Leaving a clean seam for first-class C / C++ / Rust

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

## 10. Deep Dive: Ambient Registries, Orphan Rules, and Agents

This is the single most subtle language/packaging trade-off when leaving Rust's
crate model behind.

### 10.1 Why Rust needed orphan rules (and what changes in Heather)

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

### 10.2 Comparison of Alternative Designs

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

### 10.3 Recommendation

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

## 11. CLI Surface (Project-Aware Verbs)

Building on [`crates/cli/src/args/spec.rs`](../../crates/cli/src/args/spec.rs)
and [cli-design.md](cli-design.md):

| Command | Behavior inside a project (`heather.toml`) | Behavior outside a project |
| --- | --- | --- |
| `heather new <dir> [--bin\|--math\|--lib\|--dropin]` | Refuses if inside `<dir>` / target exists; creates `<dir>` | Creates `heather.toml`, `.gitignore`, starter files (default: hybrid `owned fn main` + theorem), prints next steps; no prompts |
| `heather init [dir]` | Refuses if `heather.toml` already exists | Writes `heather.toml` (and `.gitignore` if missing) without clobbering existing `.hthr` files |
| `heather check` (no targets) | Checks all modules under `src/` (reading cache by default, printing cache status and any axioms used) | Usage error (or checks targets given) |
| `heather check <target>...` | Same as today, using project search roots + toolchain lib root + version-pin check; clearly reports cache and axiom usage | Same as today, using toolchain lib root |
| `heather verify [target...]` | Checks directly against this build's kernel with no cache (equivalent to `check --no-cache`); allows axioms unless `--deny-axioms` is set, and clearly prints any axioms reached | Same as today, uncached |
| `heather build` (no target) | Builds all active `[targets.*]` (skipping `optional` targets whose entry was deleted; if none, checks `src/`) | Usage error |
| `heather build <name>` | Builds `[targets.<name>]` using its `entry`, `kind`, `args`, `stack`, `arena`, `certify` | Falls back to existing `file.hthr::fn` / `module::fn` |
| `heather run [name] [-- args]` | Builds and runs `[targets.<name>]` (defaulting to `main` or the sole ELF target) | Falls back to existing `file.hthr::fn` / `module::fn` |
| `heather env` | Also displays `project`, `toolchain-pin` (and source + match status), `lib-root` (and source), `cache-layers` | Displays `toolchain-pin` from `heather-toolchain` if present, plus `lib-root` |
| `heather x <task>` | Unchanged (reads `.heather/config.toml` `[x]`) | Unchanged |

All new commands register in `crates/cli/src/args/spec.rs` (so `--help`,
`heather help --json`, completions, and error codes `cli/*` stay single-source-of-truth).

---

## 12. Phased Implementation Plan

### Phase 1 — Standalone Projects (implemented)

1. **Shared toolchain lib resolver** (`HEATHER_LIB_DIR` → `<exe>/../share/heather/lib` → workspace config → sentinel-gated `./lib`), wired into `config.rs`, `env_cmd.rs`, `loader.rs` (`lint_profile`), `native/support.rs`, and `crates/lsp`.
2. **`crates/cli/src/project.rs`:** parse `heather.toml` and optional `heather-toolchain` (reusing `config.rs`'s TOML parser), implement discovery + precedence + mismatch diagnostics.
3. **`heather new` template flags (`--bin`, `--math`, `--lib`, `--dropin`)** alongside the zero-flag hybrid starter (`src/app.hthr` with `owned fn main` + theorem, `optional = true` on `[targets.main]`).
4. **Project-aware `check`, `verify`, `build`, `run`, `env`:** resolve default targets from `heather.toml`, keep ad-hoc single-file commands intact, clearly report cache and axiom usage in `check`/`verify`, and add clear flat-stem collision diagnostics.
5. **End-to-end test outside the repo:** create a project in a fresh temp dir with `HEATHER_LIB_DIR` (and simulated `<prefix>/bin/heather` + `<prefix>/share/heather/lib`), run `heather new`, `heather check`, `heather build`, `heather run`, delete `main`, confirm `heather check` still succeeds.

### Phase 2 — Fast First Run and Release Bundle (implemented except v0.1 version bump)

1. Release packaging layout: `scripts/package-release` + `scripts/warm-release-cache` stage `<prefix>/bin/heather`, `<prefix>/share/heather/lib/` (copied, no symlinks), and `<prefix>/share/heather/cache/` (pre-warmed read-only `DeclRecordCache` + `modules-v1/` + `entries-v1.tsv`). `scripts/warm-release-cache` also checks a tiny `owned fn` stub so `owned`'s `mod-*.hscc` records carry the `elab_modules_on_demand` `static_fingerprint` format (cutting first-run `heather check` on `heather new hello` from ~66s / 328 decls to **~3.1s / 3 decls**). `owned_probe.hthr` (the verified native compiler pipeline used on first `heather run`) is not warmed by default to keep the bundle compact (~383 MiB unpacked, ~63 MiB `.tar.gz`).
2. Unified cross-version writable cache (`$XDG_CACHE_HOME/heather/`) layered above read-only toolchain stdlib cache (`<exe>/../share/heather/cache/`), with default cache-on `heather check` printing always-visible assurance headlines (`ok (stdlib cache)` / `ok (cache)` / `ok`) and any axioms reached.
3. Cache inspection and pruning (`heather cache status [--json]`, `heather cache prune [--max-age-days <n>] [--max-size <size>] [--dry-run]`).
4. `heather test` (checking `tests/` with `--expectations` and optional native target checks).
5. Align `workspace.package.version` with the v0.1 release tag (deferred until v0.1 cut).

### Phase 3 — Multi-Package, Foreign Code, and Ecosystem Polish

1. `path` dependencies, then `git` dependencies + `heather.lock` + explicit offline-friendly fetch command.
2. Multi-member workspaces sharing one lockfile/cache/target dir (preserving SCC order independence inside the workspace).
3. First-class C / C++ / Rust dependency & target entries (linking + `obj lift`/`obj audit` integration).
4. Optional `lint/orphan-instance` and richer structured JSON for ambiguous-instance agent auto-fixes.
5. Optional `heatherup` / toolchain switcher reading `heather.toml` and `heather-toolchain`.
6. Deferred bulk migration of `lib/` to hierarchical package roots (`std.hthr` + `std/`).

---

## 13. Decisions Recorded (2026-12-18) and Remaining Details

**Decided:**
1. **`heather verify` is a dedicated uncached verb** (equivalent to
   `check --no-cache`). It does **not** imply `--deny-axioms`; both `check`
   and `verify` must clearly report whenever a checked target reaches axioms.
2. **Cache is unified across projects and versions** under a single shared
   content-addressed root (`$XDG_CACHE_HOME/heather/`, overridable via
   `HEATHER_CACHE_DIR`), layered above any shipped read-only toolchain cache.
3. **Version pinning supports both exact versions and ranges** (in both
   `heather.toml` and optional `heather-toolchain`).
4. **`heather new` supports template flags** (`--bin`, `--math`, `--lib`,
   `--dropin`) in addition to the zero-flag hybrid default.
5. **Default search path exposes all shipped libraries**; moving `lib/` files
   into package roots is deferred.
6. **Offline-first for v0.1** (no networking or central registry); keep a clean
   seam for future C/C++/Rust foreign dependencies.
7. **No Rust-style orphan rules** — keep ambient registries, monotone
   ambiguity-at-use, scoped overrides, optional `lint/orphan-instance`, and
   agent-repairable diagnostics.

**Still to settle during implementation:**
1. **Existing Heather-repo merge gate:** keep `scripts/test` and CI merge
   gates explicitly running uncached (`heather verify` / `--no-cache`) when
   bare `heather check` switches to reading cache by default.
2. **Exact version-range grammar:** start with exact (`"0.1.0"`), minor prefix
   (`"0.1"`), caret (`"^0.1.0"`), and comparator lists (`">=0.1, <0.2"`), or
   a tighter subset for Phase 1.
3. **Shared-cache GC policy:** LRU / age / max-size thresholds once the
   unified cross-version store grows.
