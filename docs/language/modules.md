# Modules: Architecture and Implementation Reference

Last updated: **2026-12-12**.

A living reference for how Heather's module system works end to end — from
surface syntax and file discovery through name resolution, reexports,
module-scoped transparency (`interface fn`), canonical closure worlds,
relocatable semantic images, and downstream tooling.

For the chronological design record and the rationale behind each wave, see the
individual design docs indexed in [§11](#11-source-and-design-doc-index)
(`modules-design.md`, `module-paths-design.md`, `module-dag-design.md`,
`semantic-module-images-design.md`, `module-interface-cutoff-design.md`,
`declaration-slice-replay-design.md`, `interface-definitions-design.md`,
`lib-layout-design.md`).

---

## 1. Core Architectural Principle

**The kernel is completely nameless.** A kernel global reference (`GlobalVar`)
is a de Bruijn index into one flat telescope `Ψ` (`GlobalCtx` in
`crates/kernel/src/term.rs`); no kernel term, type, or binding carries a module
or surface name. Consequently:

- The entire module system (file resolution, scopes, reexports, namespaces,
  registries, semantic images, and relocation) lives **outside the kernel** in
  `heather-syntax`, `heather-elab`, `heather-cache`, and `heather-cli`.
- The kernel's sole module-aware hook is `GlobalCtx::withheld` (for
  `interface fn` elaboration boundaries, [§7.3](#73-interface-fn-transparency-boundary)),
  which is **never** active during trusted kernel type-checking.
- Every cached or relocated module image is untrusted acceleration data: before
  any metadata becomes visible, its kernel bindings are re-checked by the
  kernel (or vouched for by the content-addressed verdict store).

### Layer Map

| Layer | Crate / Primary Files | Responsibility |
| --- | --- | --- |
| **Syntax & Fast Scan** | `crates/syntax/src/ast.rs`, `parser.rs` | `ImportItem` AST, contextual `import`/`export` parsing, fast body-free `leading_imports()` and zero-alloc `written_paths()` |
| **Discovery & DAG Load** | `crates/cli/src/loader.rs`, `main.rs` | 3-tier file lookup, implicit `common` prelude discovery, written-path auto-loading, cycle/duplicate detection, `ResidentScanCache` |
| **Scopes & Name Tables** | `crates/elab/src/names.rs`, `name_lookup.rs`, `module_pass.rs`, `layered.rs` | Per-module `Scope`, `NameIndex` with origin tracking, bare/qualified/member/closure resolution, reexports, tactic-only scopes, `Layered<L>` copy-on-write tables |
| **Module Boundaries** | `crates/elab/src/interfaces.rs`, `types.rs`, `session.rs`, `lib.rs` | `interface fn` withholding (`GlobalCtx::withheld`), nominal tags from `module::name` hash, `CommittedWorld` / `SemanticImage` snapshots |
| **Deltas & Relocation** | `crates/elab/src/module_delta.rs`, `module_image.rs`, `module_relocate.rs` | Logical `ModuleDelta` / `DeltaEvent` journal, bounded manual wire codec (`HTHMOD`/`HTHIFC`), `ModuleDelta::relocate`, declaration-slice replay |
| **Cache & Session DAG** | `crates/cache/src/module_image.rs`, `merkle.rs`, `crates/cli/src/semantic.rs` | `.hmi` store, `ModuleCacheKey` / `SemanticsIdentity` / `WorldRecord`, canonical closure order (`canon_over`), early cutoff, whole-replay vouching, `--build-jobs` planner & workers |
| **Consumers & Tooling** | `crates/cli/src/daemon.rs`, `crates/lsp/src/main.rs`, `crates/web/src/images.rs`, `scripts/lib-closures` | Resident daemon (`HotCache`), LSP `load_overlay`, WASM image replay, generated `// lib-closure:` manifests |

---

## 2. The Module Unit, Package Roots, and Filesystem Layout

- **One `.hthr` file = one module.** Every module segment must be a non-empty
  ASCII identifier (`[A-Za-z_][A-Za-z0-9_]*`, enforced in `loader::module_name`).
  Module names come strictly from the file path — there is no inline `mod { … }`
  nesting, and the only optional top-of-file header is `pkg module;` to mark a
  submodule package-private ([§7.4](#74-visibility-priv-pkg-and-pkg-module)).
- **Package roots (`<pkg>.hthr` beside `<pkg>/`) and hierarchical paths**
  (`docs/language/module-paths-design.md`):
  - A file `<pkg>.hthr` sitting beside a sibling directory `<pkg>/` defines a
    **package root** (e.g. `lib/std/text/regex.hthr` beside
    `lib/std/text/regex/{language,dfa,table}.hthr`).
  - Any `.hthr` file inside `<pkg>/` gets the canonical module name
    `<pkg>/<sub…>/<stem>` (surface spelling `<pkg>::<sub…>::<stem>`, e.g.
    `regex::dfa`), determined by walking up to the **outermost** ancestor
    directory with a sibling `.hthr` file.
  - Submodules inside `<pkg>/` are **excluded** from Tier-3 flat-stem indexing
    (`loader::files_below`), so internal files like `regex/dfa.hthr` never
    squat global flat stems.
- **Organizational grouping folders stay invisible** (`docs/library/lib-layout-design.md`):
  directories without a sibling `.hthr` (`lib/std/core/`, `lib/std/num/`,
  `lib/std/text/`, `lib/std/data/`, `lib/std/tactic/`) organize files on disk
  without entering module paths (`nat` stays `nat`; `regex` stays `regex`, not
  `text::regex`).
- **Global canonical-name uniqueness per closure.** `Walk::by_name` refuses two
  distinct canonical files claiming the same canonical module name anywhere in
  a loaded closure.
- **What depends on the file's path:** only the **lint profile**
  (`Module::lint_profile` in `crates/cli/src/loader.rs`). Files whose canonical
  path lies under `lib/std` get `LintProfile::Stdlib` (enforcing Unicode house
  style `→ ↔ ⊢ λ`); all other files get `LintProfile::Default`. The lint
  profile is hashed into `ModuleCacheKey` so a module has one canonical key
  regardless of which root pulled it in.

---

## 3. Surface Syntax and Body-Free Scanning (`crates/syntax`)

### 3.1 Import and Export Forms

All module directives parse into `Item::Import(ImportItem)` (`crates/syntax/src/ast.rs`)
via `Parser::import` (`crates/syntax/src/parser.rs`). Both `import` and
`export` are contextual keywords.

| Surface Form | `ImportItem` Flags | Meaning |
| --- | --- | --- |
| `import m;` / `import a::b;` | `reexport: false, whole: false, alias: None, listed: [], tactic: false` | Brings the module's public names into scope bare (ambiguity-at-use), binds its leaf segment (`b`) as a short qualifier, and puts its closure in scope qualified. |
| `import a::b as c;` | `reexport: false, whole: false, alias: Some(c), listed: [], tactic: false` | Same as `import a::b;`, binding `c` instead of the leaf `b` as the short qualifier in scope. |
| `import m::{a, b};` (with optional `as c`) | `reexport: false, whole: false, listed: [a, b], tactic: false` | Same as `import m;`, **plus** `a` and `b` are standing disambiguations that win over unlisted collisions (bare identifiers only — no `T::x` in import lists). |
| `export m::{a, T::x};` | `reexport: true, whole: false, listed: [a, T::x], tactic: false` | Imports `m` and publicly reexports the listed names (nonempty list mandatory; qualified member names `T::x` are allowed). Selecting a type also reexports its constructors. |
| `export import m;` | `reexport: true, whole: true, listed: [], tactic: false` | Imports `m` and glob-reexports every non-generated name `m` exposes bare. No list or `as` alias allowed. |
| `import m for tactics;` | `reexport: false, whole: false, listed: [], tactic: true` | Loads `m` before the importer, but exposes `m` (and its closure) **only** while elaborating and running `by` tactics. Never exported; no list or `as` alias allowed. |

**Syntactic rules and explicit refusals:**

- **Imports must come first:** `parse_tokens` allows an optional leading
  `pkg module;` header before any imports, then tracks `seen_decl` and refuses
  any `import` or `export` appearing after the first non-import item. (`leading_imports`
  also skips an optional leading `pkg module;` before scanning imports.)
- **Not allowed in blocks/groups:** `import`/`export` are rejected inside
  `assuming { … }` and `section { … }` groups.
- **No glob imports:** `import m::*;` is explicitly refused because `import m;`
  already exposes `m`'s names unqualified under ambiguity-at-use.
- **Lowercase path segments and relative prefixes:** a multi-segment path
  containing an uppercase segment (`import option::Option;`) is refused at parse
  time with a hint to write `import option::{Option};`. Inside package trees
  (`<pkg>.hthr` + `<pkg>/`), module paths may open with `self::` (child
  submodules of the current module, e.g. `export import self::dfa;`) or one or
  more leading `super` segments (`import super;` for the parent module,
  `import super::helpers;` for a sibling, `import super::super::asm;`), staying
  within the package root (`issues/package-relative-imports.md`). Relative
  prefixes also resolve in qualified written paths (`super::helpers::foo`,
  `self::local_fn`). Bare `import self;`, misplaced `self`/`super` segments,
  and climbing past the package root are refused.

### 3.2 Body-Free Import and Path Scanning

Because the loader and image keyer need the import graph without paying for a
full parse (and even when a module's body has syntax errors), `crates/syntax/src/parser.rs`
provides two fast entry points:

1. **`leading_imports(src) -> Vec<ImportItem>`:** uses `lex_while` to lex only
   from the start of the file while each item-opening token (first token or
   token immediately following `;`) is `import` or `export`, then parses just
   those items with `Parser::import`. Stops cleanly at the first non-import
   item or malformed import; `crates/cli/tests/lib_closures.rs` verifies
   agreement with `parse_file` across the entire repo.
2. **`written_paths(src) -> Vec<String>`:** a zero-allocation single-pass byte
   state machine that skips line comments (`//`), string/char/byte literals,
   and named holes (`?x`), and collects (deduplicated, in order of first
   appearance) the longest **lower-case** `::`-separated prefix strictly before
   the final segment of every qualified identifier not immediately preceded by
   `.` or `::` (`nat::add` → `"nat"`, `regex::dfa::Dfa::run` → `"regex::dfa"`).
   Upper-case heads (`List::map`, `Option::None`) are never scanned as module
   paths. Both loader and elaborator probe each path's prefixes longest-first.

---

## 4. File Resolution, Search Tiers, and the Loader (`crates/cli/src/loader.rs`)

The loader does pure filesystem discovery and topological sorting; it holds no
`Elaborator`.

### 4.1 Three-Tier File Resolution (`Walk::resolve`)

Resolving `module` (`<module>.hthr`) from importing file `from`:

1. **Tier 1 — Adjacent file:** `from.parent()/<module>.hthr`. First hit wins
   immediately.
2. **Tier 2 — Explicit `-L` search directories:** checks `<dir>/<module>.hthr`
   for each configured search directory.
   - When no `-L` flag is given on the CLI, `crates/cli/src/main.rs` defaults
     to `["lib/std", "lib"]` (keeping whichever exist).
   - When checking a directory path (`heather check <dir>`), `<dir>` is also
     appended to the search list (`search_for_path`).
3. **Tier 3 — Lower tier (descendant directories below `-L`):** consulted
   **only on a miss in Tiers 1 and 2**. On the first miss, `files_below`
   recursively indexes every `.hthr` file under all `-L` directories (depth-first,
   sorted by name), skipping:
   - directories that are themselves `-L` search roots (already checked in Tier 2), and
   - dot-directories (`.git`, `.heather`, `.claude` worktrees, etc.).

**Ambiguity rule:** within Tier 2 or within Tier 3, finding `<module>.hthr` in
**two or more** directories is a hard `LoadError`, never a precedence. A lower-tier
module can never shadow or conflict with an upper-tier module of the same name.

### 4.2 Directory Roots (`roots_for_path` in `crates/cli/src/main.rs`)

Passing a directory to `heather check <dir>` expands it into a deterministic
flat root set:

- all immediate `.hthr` files in `<dir>`, plus
- every nested `.hthr` file below `<dir>` (dot-directories excluded) whose stem
  is **not** answered directly by any search directory's top level.

This means `heather check lib/std` checks every library module across all
subfolders as one deduplicated closure, while a private nested file shadowed by
a top-level stem (`shadow/base.hthr` under `base.hthr`) is not treated as a root.

### 4.3 Graph Walk, Written Paths, and Implicit `common` Injection (`Walk::visit`)

For each visited file (canonicalized via `Path::canonicalize`):

1. **Deduplication & cycle check:** already-visited canonical paths return
   immediately (`done`); a path already on the DFS `stack` fails with
   `import cycle: a -> b -> … -> a`. Duplicate stems pointing to different
   canonical files fail immediately via `by_name`.
2. **Source reading:** reads from in-memory `overlays` (if present, e.g. LSP)
   or disk, and runs `leading_imports` + `written_paths` (reusing `scan_cache`
   or `ResidentScanCache` when unchanged).
3. **Explicit imports:** every `leading_imports` target (except the built-in
   `prelude`, which has no file) is resolved via `Walk::resolve`. A missing
   module is skipped only if listed in `provided` (used by native builders with
   bundled proof modules); an ambiguous match is always refused.
4. **Common prelude discovery (`Walk::common_prelude`):** done once per walk by
   resolving `common` against `-L` **only** (`from = ""`, never beside a file).
   If found, an isolated sub-walk computes `common`'s transitive closure with
   `common = Some(None)` so nothing inside `common`'s closure imports `common`.
   If `-L` does not contain `common.hthr`, no common prelude is injected.
5. **Written-path auto-loading:** for each lower-case `m` in `written_paths(src)`
   (skipping self, `prelude`, and already-imported modules):
   - if `Walk::resolve` finds a file `p`, **and**
   - `!self.reaches(&p, &canon)` (a BFS over `p`'s imports, written paths, and
     `common` confirms loading `p` would not close a cycle with `canon` or
     anything on `self.stack`),
   - then `m` is appended to the module's load dependencies. Otherwise it is
     silently ignored so function/type paths like `f::rec` or `nat::rec` inside
     a module `nat` imports do not cause false errors or cycles.
6. **Implicit `common` insertion:** if `common` exists, `name` is not in
   `common`'s closure, and `common` is not already imported, `common` is
   inserted at index `0` of `imports`.
7. **Post-order emission:** dependencies are visited recursively, then the
   module is appended to `out` (topological order: dependencies first, root
   last) alongside `Graph::imports` and `Graph::raw_imports`.

### 4.4 Loader Entry Points

| Function | Purpose |
| --- | --- |
| `load` / `load_many` / `load_graph` | Standard CLI single-file, multi-root, and explicit-DAG loading |
| `load_graph_cached` | Backed by `ResidentScanCache` (used by `heather daemon`): validates watched directory mtimes and file bytes, updating changed bodies in place when `leading_imports` and `written_paths` are unchanged |
| `load_overlay` | Reads the root from an unsaved editor buffer while loading imports from disk (used by `crates/lsp`) |
| `load_providing` / `load_providing_cached` | Allows caller-supplied virtual modules (native compiler bundled closures) |
| `load_with` / `load_after_with` / `load_extra_then_cached` | Appends or prepends tool-required extra closures (e.g. `write-elf`'s `WRITE_ELF_IMPORTS`) while keeping prefix sharing |

---

## 5. The Two Preludes and Library Umbrellas

Heather has two distinct implicit layers plus explicit user-imported umbrellas:

### 5.1 Built-in Prelude (`prelude`, `crates/elab/src/prelude.hthr`)

- `PRELUDE_MODULE = "prelude"`. Elaborated from embedded source by
  `Elaborator::with_prelude()` (and `with_prelude_for_export()`) as the very
  first module in every session.
- Implicitly visible (both bare and qualified as `prelude::…`) in every module
  without being listed in `Scope::imports`.
- Kept intentionally tiny — only declarations whose identity the parser or
  elaborator hard-codes:
  - `class CollectionLiteral<C>(n: Nat)` (reserved nominal tag `COLLECTION_LITERAL_TAG`)
  - `sym`, `trans`, `Nat::cong_succ`, `cong`
  - `class Bind`, `class Pointed`, `fn Bind::seq`, `fn Pointed::ret` (sequencing / `<-` desugaring)
  - `record Mutated<S, R>` (`mut self` method return carrier)

### 5.2 Common Prelude (`common`, `lib/std/core/common.hthr`)

- `COMMON_MODULE = "common"`. An ordinary library facade on `-L` that every
  module outside `common`'s own closure imports implicitly (added as the first
  import by the loader, `semantic::module_imports`, and `ModulePassMut::enter_module`
  when `self.names.has_module(COMMON_MODULE)` is true).
- **Bare exports** (curated types, constructors, and core classes — deliberately
  omitting lemma kits like `le_trans` so bare namespaces stay clean):
  - `logic::{Not, And, Or, Iff, Exists}`
  - `bool::{Bool, Decide, DecEq, decide, decide_bit}`
  - `option::{Option}`, `list::{List}`, `pair::{Pair}`, `char::{Char}`, `string::{String}`
  - `algebra::{Numeral, Default, Cmp, Semigroup, Monoid, CommMonoid, Group}`
  - Plus each exported type's origin-module members via the facade member rule ([§6.3](#63-qualified-name-resolution-resolve_kinds)).
- **Qualified-only closure:** `common.hthr` opens with a plain `import ordered_field;`,
  which exports nothing bare but places `ordered_field`, `semiring`, `order`,
  `int`, `omega`, `morphism`, and `mono_laws` into every outside module's
  closure (qualified-only) so tactics like `linarith` and `ring` can spell
  carrier classes (`ordered_field::OrderedField`, `semiring::CommRingOfInt`)
  without clients importing them explicitly.
- **Subtle literal-class interaction (`traits.rs::literal_class_record`):** a
  1-parameter class visible **only** via `common` (`Names::seen_only_through(..., "common")`)
  still permits fallback during speculative numeral/literal readings (e.g.,
  `Grammar(0)` where `0` is a record index rather than a `Numeral` carrier).

### 5.3 Library Facades and Umbrellas

- **Curated facades (`export m::{…}`):** `lib/std/parser/parser.hthr` reexports
  selected items from `parser_core`, `parser_combinators`, `parser_contracts`,
  `parser_diagnostics`, `parser_primitives`, `parser_recursion`, `parser_repetition`.
- **Whole-module umbrellas (`export import m;`):**
  - `lib/std/num/numbers.hthr` (`nat`, `int`, `rat`)
  - `lib/std/bitvec/words.hthr` (the full `bitvec*` / `byte` / `sint` family)
  - `lib/std/tactic/tactics.hthr` (all tactic modules in `lib/std/tactic/`)
  - `lib/native/runtime/runtime.hthr` (`bitvec`, `bytes`, plus closure imports of `bitvec_omega`, `bitvec_shift_nat`, `bitvec_div`, `rt`)
  - `lib/native/runtime/program.hthr` (one-import umbrella combining `runtime`, `stored_words`, `words`, `numbers`, `tactics`, text, and core data structures)

---

## 6. Name Resolution, Reexports, and Scopes (`crates/elab`)

### 6.1 Data Model (`crates/elab/src/names.rs`)

`Names` stores the current `Scope` and a `Layered<NameLayer>` containing six
indexed tables:

- `module_scopes: NameMap<String, Scope>` — every checked module's saved `Scope`
- `index: NameIndex` — `name -> Vec<NameEntry { module, origin, kind, vis }>` where
  `NameKind` is `Global | Inductive | Ctor | Meta` and `vis: Visibility` is
  `Public | Package | Private`
- `globals: NameMap<String, GlobalInfo>` — keyed by `qkey(origin, name)` (`"module::name"`), holding Ψ position `abs: u32` and `params: Rc<Vec<ParamMeta>>`
- `by_abs: NameMap<u32, String>` — reverse map from Ψ position to `"module::name"`
- `member_bases: NameSet<String>` — fast-path set of member base names (including `<base>#searched` markers and records declared in a type namespace)
- `surface_decls: NameMap<String, Rc<LazyDecl>>` — restatable surface signatures (and `is_spec` / `is_value_def` flags)

`Scope` holds five fields:

```rust
struct Scope {
    module: String,
    imports: Vec<ImportSpec>, // { module, alias, listed, exported }
    paths: Vec<String>,       // written-path modules (§3.8), qualified-only, not passed to importers
    tactics: Vec<String>,     // `import m for tactics;`, visible only inside `by`, not walked by importers
    pkg_private: bool,        // `pkg module;`: only modules in the same top-level package may import or address it
}
```

Every `Names` lookup also calls `note(name)` which, when thread-local
`record_name_lookups()` is active (during early-cutoff recording, [§8.5](#85-early-cutoff-across-upstream-edits)),
records the last `::` segment of the queried name or module.

### 6.2 Bare-Name Resolution (`resolve_bare_kinds`)

Heather's governing invariant is **unambiguous-or-qualified, never silently
shadowed across modules**: library growth may turn a bare reference into an
ambiguity error, never silently reinterpret it.

In a single pass over `names.entries(name)` (optionally filtered by `kinds`,
which is `[Inductive]` in type position and `ANY_KIND` elsewhere), candidates
are ranked into three tiers, deduplicated by `entry.origin`:

1. **Listed import (`import m::{name};`):** wins over locals and unlisted
   imports. Two listed imports with different origins are an error at the
   `import` item itself (`enter_module`); declaring a local with the same name
   as a listed import is refused at the declaration (`check_declarable`).
2. **Local declaration (`entry.module == scope.module`):** beats unlisted
   imports ("the file you are reading beats the file you aren't").
3. **Unlisted direct imports (`scope.imports_module(&entry.module)`) and `prelude`:**
   - 0 hits → `NameRes::NotFound`
   - 1 distinct `origin` → `NameRes::Found(origin)` (so diamonds through two
     facades pointing to the same origin are **not** ambiguous)
   - 2+ distinct origins → `NameRes::Ambiguous(modules)` at the use site,
     listing the conflicting modules and suggesting `m::name` or `import m::{name};`.

**Type-directed and syntactic shrinking (two licensed exceptions):**

- **Syntactic type position (`lookup_inductive`):** passes `kinds = [Inductive]`,
  so `logic::False` (an inductive) and `bool::False` (a constructor) do not
  collide in type position because a constructor could never elaborate as a type.
- **Checking-position constructors (`ctor_here_expected`):** if ordinary
  resolution fails (or is ambiguous among constructors only) in checking
  position against a known inductive expected type, the expected inductive's
  own constructor table settles the name — unless a local binder shadows it or
  a visible non-constructor (`fn`) shares the name.

### 6.3 Qualified-Name Resolution (`resolve_kinds`)

A written qualified name is split at its **first** `::` (`split_qual("a::b::c") = ("a", "b::c")`).
Because module names are single-segment, three-segment paths like
`int::Le::Decide` naturally split into module `int` and member name `Le::Decide`.

`resolve_kinds(names, scope, "qual::base", kinds, is_ctor_of)` checks five
routes in exact order:

1. **Module path (`m::x` or `m::T::x`):**
   `qual` is a `visible_module` if `qual == scope.module`, `scope.imports_module(qual)`,
   `qual == "prelude"`, `common_reaches(names, scope, qual)`, or
   `closure_reaches(names, scope, qual)`.
   - Both `common_reaches` and `closure_reaches` cache their BFS/DFS closure
     walks in `CommonClosure` (so querying `List::map` exits in O(1) after
     checking `module_scopes` has no module named `List`) and replay exact
     `note_walk` observations for the early cutoff.
   - Note that `closure_reaches` includes `scope.paths` for the **current**
     module only (a module's written paths do not leak to its importers) and
     **never** walks `scope.tactics`.
   - If `visible_module` and `names.origin(qual, base)` exists:
     - **Function-member collision guard:** if `resolve_bare_kinds` *also*
       resolves the full string `qual::base` (e.g. a function `f` with member
       `f::pos` when a visible module `f` also declares `pos`), returns
       `NameRes::Ambiguous([member_mod, qual])` so module growth cannot silently
       capture a function-owned member. (Declaring `f::pos` when a directly
       visible module is already named `f` is also refused at declaration time
       in `declarations.rs`.)
     - Otherwise returns `NameRes::Found(origin)`.
2. **Type-qualified constructor (`Option::None`):**
   Resolves `qual` bare (`qual_origin`); if found and `is_ctor_of(m, qual, base)`,
   returns `NameRes::Found(m)`.
3. **Directly visible type/function member (`List::nth`, `ten_pow::pos`, `Target::Held`):**
   Members declare the full qualified string `"Owner::member"` in `NameIndex`.
   Calls `resolve_bare_kinds(names, scope, "qual::base", kinds)` — applying the
   exact bare-name regime (locals win, two direct imports are ambiguous).
4. **Facade-exported type's origin-module members (`List::map` via `common`):**
   If `qual` resolved to `origin` through a directly imported facade (`e.module != origin`),
   and `origin` itself declares the member `"qual::base"` matching `kinds`,
   returns `NameRes::Found(origin)`. Evaluated at lookup time rather than
   materialized into the facade, so adding a member to `list` does not require
   re-elaborating `common`.
5. **Closure-wide type members (`List::byte_within` via `runtime` → `rt`):**
   When `CLOSURE_MEMBERS` (a thread-local toggle disabled only inside
   `without_closure_members`) is true and `qual_origin.is_some()`, scans
   `names.entries("qual::base")` for origin declarations in any module reached
   by `closure_reaches`. Unique origin returns `Found(origin)`; 2+ distinct
   origins return `Ambiguous`.
6. Otherwise returns `NotFound` (if `visible_module`) or `NoSuchQualifier(qual)`.

### 6.4 Elaborator-Level Resolution Hooks (`crates/elab/src/name_lookup.rs`, `lib.rs`)

Layered around `Names::resolve_kinds`:

- **Access restrictions & aliases (`access.rs`, `lib.rs::resolve_name`, `key_of_kinds`):**
  Generated/minted names (`Repr_N::abs`, `#`-names) are refused as `Restricted`
  in user source (unless inside `generated_mode`). Designed access paths
  (`BinNat::abs`, `f::unfold` → `f_unfold`, `m::f::rec`) act strictly as
  fallbacks after declared resolution fails. Registered instance globals
  containing `#` resolve directly by qualified key anywhere in the closure.
- **Sibling member shorthand (`owner_rewrite` / `owner_member`):** inside a
  member `fn T::f`, a bare `g` naming another member `T::g` is rewritten to
  `T::g` — unless `g` also resolves bare on its own, in which case it is an
  ambiguity error (never a precedence).
- **Instance block aliases (`instance_alias`):** inside an `instance` block,
  bare names of earlier members of the same block rewrite to their canonical
  expanded names.
- **Identical generated theorem deduplication (`same_generated`):** if two
  imported modules each generated the same `#`-named induction/branch theorem
  (e.g. `f#induct`) with byte-identical encoded interface signatures, the
  ambiguity collapses to the first copy.
- **Internal tactic/search overlays (`resolve_declared_kinds`):**
  - Inside `omega_depth > 0` or `ring_depth > 0`, qualified references into
    `omega | nat | int | logic | list | ring | linarith` resolve directly.
  - Evidence rules (`rule_citation`) and `register def` entries (`traits.is_registered`)
    resolve qualified anywhere `names.reaches(module)` holds.
- **Saved dynamic scopes (`resolution_scopes` stack in `lib.rs`):**
  - `Inductive.scope` + `use_inductive_scope`: stored surface syntax on an
    inductive (field types, value-parameter types, forded result indices) is
    re-lowered in the **declaring** module's scope, never the client's.
  - `Elaborator::with_module_scope(module, f)`: runs reflection or host
    generators inside a specified checked module's saved `Scope` (RAII-restored
    even on error or panic).

### 6.5 Reexports (`ModulePassMut::enter_module` & `Names::enter_scope`)

Reexports are **pure visibility aliases** — zero `Ψ` bindings are added, and
global coordinates, nominal tags, instance keys, and axiom provenance all stay
at the declaring `origin` module.

1. **`export m::{a, T::x};`:** checks every listed name exists in `m` and is
   not refused by the access regime. If a listed name is an inductive type, all
   of its constructors visible in `m` are automatically appended to `exported`.
   Conflicts with another explicit export (different origin) or with a local
   declaration of the facade (different origin) are refused at the `export` item.
2. **`export import m;` (glob semantics):** collects `names.visible_from(m)`
   (excluding `#`-names and access-refused names). Unlike explicit lists:
   - it yields silently to the facade's own declarations and to any explicitly
     listed export (`export a::{f};`), regardless of order;
   - if two `export import` globs provide different origins for the same name,
     the name is omitted from the facade's bare exports (staying reachable
     qualified, e.g. `grind::node_of`) and recorded in `clashed` so a third
     glob cannot silently re-add it.
3. **Publishing aliases (`Names::enter_scope`):** for each `name` in
   `import.exported`, copies the matching `NameEntry` from `import.module` into
   the facade's `NameIndex` with `entry.module = facade` and `entry.origin`
   unchanged (so transitive chains `A -> B -> C` still carry `origin = A`).
4. **Replay validation (`Names::valid_exports`):** when replaying a module
   image, every recorded `import.exported` alias is re-verified against the
   already-accepted dependency world before the module is committed.

### 6.6 Tactic-Only Imports (`import m for tactics;`)

Implemented across four layers so tactic libraries do not bloat downstream
closures or pollute user scopes:

1. **Elaboration scope (`ModulePassMut::enter_module`):** validates `m` is not
   `prelude`, `common`, duplicated, or also imported ordinarily, and stores `m`
   in `Scope::tactics` (never in `Scope::imports`). Written paths matching
   `scope.tactics` are also excluded from `Scope::paths`.
2. **Scoped `by` execution (`crates/elab/src/host.rs::run_by_at`):** pushes
   `Elaborator::tactic_scope()` (`Scope::for_tactics()`, which promotes
   `scope.tactics` into `imports` temporarily) for the duration of elaborating
   and running the tactic, then drops the guard and runs
   `refuse_tactic_only_citations` over the returned term (and inferred type for
   forward tactics), rejecting any global whose declaring module satisfies
   `Names::tactic_only(module)`.
3. **Dual-world checking (`crates/cli/src/semantic.rs::check_over_tactic_world`):**
   - Cache key covers `canon` (ordinary imports) **plus** a domain marker
     `sha256(b"heather/tactic-world/1")` followed by the extra identities in
     `wide` (ordinary + tactic imports), via `key_dependencies_over`.
   - On a cache hit, the image is replayed over `canon` alone.
   - On a cache miss, the module is elaborated over `wide`, then its
     `ModuleDelta` is **relocated onto `canon`** and replayed there. Any leaked
     reference to a binding present only in `wide` (e.g. a tactic-module
     instance) fails relocation as a safety net behind `run_by_at`.
   - The resulting image is published over `canon`, so downstream importers
     never see `m` in their worlds or interfaces.
4. **Lazy tactic-only header deferral (`SemanticSession::try_defer_tactic_module`,
   `materialize_deferred`, `tactic_only_mask`):**
   - Modules reachable **solely** through `import … for tactics;` edges from the
     target roots are deferred via a 192-byte exact-build `.hmi` header peek
     (`ModuleImageCache::peek_header`) rather than full-file read/SHA-256,
     verdict-gate check, warning decode, `HotCache` entry, or `process_world`
     loading (including under `--deny-axioms` and in the daemon's
     zero-elaborator resident sweep).
   - On a warm cache hit of the importer (or any downstream client, even when
     the client itself is edited), deferred tactic-only modules are never
     decoded or replayed (reported as `(<k> tactic-only skipped)` in the cache
     summary line).
   - On a cache miss of the importer, `materialize_deferred` checks and replays
     only the required deferred modules in topological order before building
     `wide` (recovering automatically if a tactic `.hmi` was corrupted on disk,
     and keeping tactic-only modules out of `process_world`).
5. **Declaration-slice replay and `--only`:** on a cache miss (or `--only`)
   with unchanged tactic dependencies, `check_over_tactic_world` (and
   `PreparedModule::execute`) looks up the module's previous `canon` image keyed
   by its combined `canon + wide` dependency identity (`publish_latest`),
   relocates that previous delta onto `wide`, and replays unchanged declarations
   without re-running their `by` tactics. Any edit to a tactic-only dependency
   changes the combined key and invalidates slice replay so all declarations
   re-elaborate over the new tactic world.
6. **Parallel worker checking and stale early-cutoff relocation:**
   - `SemanticSession::prepare_parallel_resident` checks tactic-world modules on
     worker threads via `PreparedTacticWorld` (keeping warm hits deferred via
     `try_hot_hit` / `try_vouched_hit`, and materializing deferred tactic
     modules only on a miss before spawning).
   - Under `ImageFreshness::AcceptStale`, tactic-world modules record a
     `WorldRecord` over `canon` under `SourceKey::for_source_with_tactics`
     (binding the exact interface hashes of `wide \ canon`), so an unrelated
     upstream edit in an ordinary import relocates cleanly onto the new `canon`
     world without even materializing deferred tactic-only modules, while any
     edit to a tactic-only module invalidates relocation.
7. **Remaining limitation:** source files of tactic-only closures are still
   scanned by the loader on `--no-daemon` runs to hash source changes.

---

## 7. Module Boundaries and Closure-Wide Semantics

### 7.1 `CommittedWorld` and `Layered<L>` (`crates/elab/src/lib.rs`, `layered.rs`)

An `Elaborator` separates durable committed state (`Rc<CommittedWorld>`, shared
copy-on-write across clones and `SemanticImage` forks) from transient per-pass
state (`ModulePass`, `DeclAttempt`, `DynamicScope`, `Policy`, `Memos`):

| `CommittedWorld` Field | Scope Visible to a Module | Storage |
| --- | --- | --- |
| `psi: GlobalCtx` | Flat nameless telescope of closure | Persistent chunked `GlobalBindings` (O(1) clone) |
| `delta_psi: GlobalCtx` | Same + `withheld` policy for other modules' `interface fn`s | Rebuilt per module via `refresh_delta_psi` |
| `names: Names` | Per-module `Scope` rules ([§6](#6-name-resolution-reexports-and-scopes-crateselab)) | `Layered<NameLayer>` |
| `types: Types` | Inductives, constructors, nominal `by_tag`, `GenDefs` (closure-wide) | `Layered<TypeLayer>` |
| `traits: Traits` | Classes, instances, designations, evidence rules, derived instances, `register def`, `csimp` (closure-wide) | Persistent / cloned registries |
| `representations: Representations` | `datarepr`, `impl`, obligations, access aliases, monomorphs (closure-wide) | Persistent / cloned registries |
| `provenance: Provenance` | Axiom/assumption provenance by module/global | `Layered<ProvenanceLayer>` |
| `meta_programs: MetaPrograms` | `meta fn` definitions and global slot claims (conflict across closure is an error) | Persistent / cloned |
| `interfaces: Interfaces` | `interface fn` registry keyed by qualified name | `BTreeMap<String, InterfaceInfo>` |

**How `Layered<L>` scales:** `Names`, `Types`, `Provenance`, and `GenDefs`
seal one immutable layer per module (at module change or `semantic_snapshot()`).
To avoid linear scans over hundreds of layers, `Layered<L>` maintains a derived
hash index (`WordHasher` + `fmix64`) organized into **binary-counter runs**:
each sealed layer starts a run of size 1, and equal-sized runs merge, keeping
at most `⌊log₂ n⌋ + 1` immutable shared runs. A lookup hashes the key once and
probes only matching layers plus the mutable current suffix.

### 7.2 Nominal Tags from Declaration Identity (`crates/elab/src/types.rs`)

Inductive nominal tags used to be sequential counters, which made a module's
kernel terms depend on how many unrelated inductives happened to be loaded
before it. Now:

- `types::declaration_tag(module, name)` hashes `module::name` with 64-bit
  FNV-1a folded to 32 bits (`(h ^ (h >> 32)) as u32`), flipping bit 0 if it hits
  the reserved `COLLECTION_LITERAL_TAG`.
- Indexed families' `IWf` shape declarations hash `module::D#shape`.
- A 32-bit hash collision is **refused** (never probed onward, which would
  reintroduce load-order sensitivity), both at elaboration (`elab_inductive`)
  and at image replay (`preflight_module_event`).

### 7.3 `interface fn` Transparency Boundary (`crates/elab/src/interfaces.rs`)

Heather's one built-in module-level abstraction boundary is `interface fn`:

- **Inside its declaring module:** transparent like any ordinary `fn`.
- **Outside its declaring module:** `InterfaceDefs::withheld_policy` constructs
  a `GlobalCtx::withheld` (`BTreeMap<usize, u32>` mapping absolute Ψ index to
  total parameter arity including type parameters) for every registered
  `interface fn` whose `info.module != current` (unless opted into via
  `unfolding f`).
  - Calls at **open** arguments remain opaque neutrals in `delta_psi` and
    `gate_oracle()`.
  - Saturated calls at **closed** arguments still compute normally.
  - The trusted kernel gate **never** withholds — `interface fn` constrains
    what the elaborator relies on across module boundaries, never kernel
    soundness.
- **Generated equations:** right after elaborating an `interface fn`,
  `interface_equations` automatically generates `f_unfold` (for non-recursive
  bodies) and/or `f_unfold_<Ctor>` (for top-level `match` on a parameter) so
  clients can rewrite cleanly without unfolding the body.
- **Opt-out & diagnostics:** a client declaration may write `unfolding f` to
  expose `f` locally (`scope.unfolded`), and mismatches touching a withheld
  definition append `withheld_note` pointing at its equations and `unfolding`.

### 7.4 Visibility (`priv`, `pkg`, and `pkg module;`)

Heather provides three visibility tiers as a surface namespace-hygiene layer
(never a kernel soundness boundary — proofs remain kernel-checked and nominal
identities remain at the declaring `origin`):

- **Public (default, unmarked):** visible everywhere that imports or reaches the
  module.
- **`pkg <item>` (package-private):** visible only within the same top-level
  package, where `package_of("regex") == package_of("regex/dfa") == "regex"`
  (and a flat module `"foo"` is its own singleton package `"foo"`). Refused
  across package boundaries (bare, qualified, listed `import`, `export`, and
  member calls); never reexported by `export import` or `export m::{…}`.
- **`priv <item>` (module-private):** visible only inside its declaring module.
  Refused from any other module (including siblings in the same package); never
  reexported.
- **`pkg module;` (package-private submodule):** optional top-of-file header
  (before any `import`/`export` or declaration). Prevents external packages from
  importing (`import`, `export import`, `import … for tactics;`), auto-loading
  via written paths, or directly addressing (`pkg::internal::…`) the module via
  an enclosing package's closure. Siblings under `<pkg>/` and the package root
  `<pkg>.hthr` can still import it and reexport its **public** declarations
  (`export pkg::internal::{PublicType};` or `export import pkg::internal;`),
  and external clients can still call public methods/members on those reexported
  types.

**Key properties:**

- **Supported items:** `priv` and `pkg` are contextual modifiers accepted on
  `fn`, `theorem`, `axiom`, `def`, `partial fn`, `meta fn`, `spec fn`,
  `interface fn`, `evidence`, `csimp`, `inductive`, `codata`, `record`, `class`,
  `section` (propagated to every item in the section), and prefixed
  decls/records (propagated to generated `result_fact` / `record_facts`). They
  are refused on `import`, `export`, `instance`, `designation`, `datarepr`,
  `impl`, and `generate`.
- **Zero false ambiguities:** inaccessible `priv`/`pkg` items are filtered out
  before ambiguity checks, so an internal helper in an imported module can never
  collide with a caller's own declaration or another visible import. A
  visibility diagnostic is emitted only when no visible candidate matches (and
  on member calls `x.hidden()` when no local binder or ambient function shares
  the name).
- **Early cutoff and slice replay:** `NameEntry.vis` is serialized in `HTHMOD`,
  folded into `Names::observe` (for `WorldRecord` early cutoff), and prefixed
  into `slice_source` so changing an item's visibility cleanly invalidates
  downstream cutoffs and declaration-slice replay.

---

## 8. Canonical Closure Worlds, Semantic Images, and Incremental Builds

### 8.1 Canonical Closure Order (`canon_over` in `crates/cli/src/semantic.rs`)

**A module is elaborated over its import closure and nothing else, in a
deterministic canonical order** (`docs/infrastructure/module-dag-design.md`):

- Let `B` be the direct import of `M` with the **largest closure** (breaking
  ties by lexicographically smallest module name).
- `canon(M)` starts with `canon(B)` followed by `B` (the **spine**), then
  visits `M`'s remaining imports in sorted order in DFS post-order (skipping
  already-placed modules).

Because `canon(B)` is an exact prefix of `canon(M)`, `SemanticSession` clones
`B`'s saved `SemanticImage` snapshot via `Elaborator::fork_over` (sharing Ψ and
layered registries with zero copying of sealed tables) and moves in only the
off-spine remainder modules.

### 8.2 `ModuleDelta` and Replay Trust Boundary (`crates/elab/src/module_delta.rs`)

While elaborating a module, `ModuleJournal` records every infallible commit as
a `ModuleDelta`:

- `extension: Vec<GlobalBinding>` — the Ψ bindings appended by the module
- `sealed: Vec<(usize, Rc<SealedProof>)>` — sealed proofs kept beside Ψ
  (for witness unfolding; excluded from the module's interface hash)
- `export_proofs` — proposition-only proofs (empty unless `keep_proofs_for_export`)
- `opened_dependencies: Vec<(usize, Rc<SealedProof>)>` — upstream sealed proofs
  this module unsealed during checking
- `scope: Scope` & `scope_at_entry: Option<Scope>`
- `events: Vec<DeltaEvent>` — logical registry additions across 22 variants:
  `Name`, `Global`, `GenDef`, `GenTyCode`, `GenTyCodeFn`, `GenWfSlots`,
  `GenSpineCodes`, `GenFamLevels`, `Inductive`, `Class`, `Instance`,
  `Designation`, `Derived`, `Evidence`, `Registered`, `Csimp`, `Interface`,
  `Repr`, `Impl`, `Access`, `InternalAccess`, `Meta`
- `items: Vec<ItemSlice>` and `warnings: Vec<Warning>` (per-item ranges for
  declaration-slice replay)

**Replay (`replay_module_delta`):**

1. Decodes bytes through the bounded manual codec (`crates/elab/src/module_image.rs`:
   magic `HTHMOD\0\x31`, interface magic `HTHIFC\0\x29`, hard `ModuleImageLimits`
   enforcing byte, node, sequence, string, and recursion-depth caps before
   allocation; images over budget are refused on publish).
2. Verifies dependency prefix and `opened_dependencies` match the current world.
3. Re-checks every binding in `extension` through the kernel — or skips the
   kernel check if the installed verdict store vouches for the binding (by
   content-addressed Merkle hash) or vouches for the whole replay ([§8.6](#86-whole-replay-vouching-and-parallel-dag-builds)).
4. Preflights all `DeltaEvent`s (including nominal tag collisions, registry
   duplicates across independently built branches, and `Names::valid_exports`)
   with metadata quarantined until every check succeeds, then commits atomically.

### 8.3 Persistent `.hmi` Cache Format and Identities (`crates/cache/src/module_image.rs`)

Disk images (magic `HTHCACH\x07`, fixed header + semantic bytes + warnings +
optional `WorldRecord` + trailing SHA-256 checksum) keep **three identities
distinct**:

1. **`ModuleCacheKey`** (filename / lookup key):
   `SHA256("heather/module-cache-key/4\0", image_format(), module_name, source_hash, lint_profile, [dep_interface_hashes...])`.
   Covers the `HTHMOD` + `HTHIFC` format versions so format bumps are always
   clean misses for both the build planner and loaders. Deliberately omits the
   producing compiler build.
2. **`interface_hash`** (downstream invalidation key, stored in header and
   recomputed on stale loads): hashes the interface projection of the module's
   bindings and events with spans zeroed and theorem proofs / proof-only
   dependency edges omitted — so editing a theorem's proof keeps downstream
   module keys unchanged (unless a consumer unsealed that proof).
3. **`SemanticsIdentity`** (stored in header, not key): hashes
   `(ELABORATOR_SEMANTICS, KERNEL_SEMANTICS)`.
   - `ImageFreshness::Exact` (default, final verification): accepts only images
     matching `SemanticsIdentity::current()`.
   - `ImageFreshness::AcceptStale` (`--accept-stale-images`, `scripts/test --fast`/`--pr`):
     replays decodable images from older builds or relocated images
     (`SemanticsIdentity::relocated()`), always kernel-rechecking or
     verdict-vouching every binding.

### 8.4 Composing Images Across Worlds (`ModuleDelta::relocate`)

Because module `D` was built over `canon(D)` and is now being loaded into
`canon(M)`, its Ψ positions may differ:

- On the **largest-import spine** (`over_prefix`), positions are identical and
  the decoded delta replays without moving.
- Off the spine, every dependency module occupies one contiguous binding range
  in `canon(D)` and one in `canon(M)` with identical internal layout.
  `SemanticSession` builds the exact position map from the two canonical orders
  and binding counts, and `ModuleDelta::relocate` (`crates/elab/src/module_relocate.rs`)
  rewrites every Ψ index in bindings, sealed proofs, and every `DeltaEvent`
  variant (via an exhaustive `Mover::event` match and `GlobalReindexer`).
  Guard copies (`GenTyCode`, `GenTyCodeFn`, `GenWfSlots`, `GenSpineCodes`) and
  derived instance goals contain constants only and move through `closed_ty`.
- Registry conflicts between two independently built sibling branches are
  refused cleanly at preflight.

### 8.5 Early Cutoff Across Upstream Edits (`WorldRecord`)

Under `ImageFreshness::AcceptStale`, when `ModuleCacheKey` misses (e.g. a
theorem was appended to `nat`, shifting `nat`'s Ψ length and interface hash),
`SemanticSession` looks up the `<SourceKey>.src` pointer for the same exact
source text and compares its `WorldRecord` against the current world
(`docs/infrastructure/module-interface-cutoff-design.md`):

- **Registry digest:** position-independent Merkle projection of all non-`Name`/non-`Global`
  events and scopes across the dependency world.
- **Name digest:** observations of all declared names whose last `::` segment
  appears in either `source_identifiers(src)` or the module's recorded
  `lookups` (captured during elaboration via `record_name_lookups()`).
- **Content-addressed references (`WorldReference`):** every upstream Ψ binding
  cited by the delta is matched by `(defining_module, merkle_interface_hash, rank, count)`.

If all three match, `ModuleDelta::relocate` moves the old image onto the new
world, replays it through the kernel/verdict store, and publishes it under
`SemanticsIdentity::relocated()` (never accepted by `Exact`). Faithfulness is
continuously audited by `HEATHER_RELOCATION_AUDIT` and `scripts/sentinel`.

### 8.6 Whole-Replay Vouching, Slice Replay, Refusal Images, and Parallel DAG Builds

- **Whole-replay vouching:** a clean replay (no unsealed proofs, no deferred
  pool bodies) records a single verdict in `Cache` keyed by
  `(SemanticsIdentity::current(), target_world_identities, image_content_hash)`
  (plus source `canon` world identities for moved replays). Subsequent replays
  skip the per-binding Merkle walk entirely. Even cacheless runs install an
  in-process verdict gate (`Cache::in_process`) so off-spine remainders aren't
  re-checked in the kernel per world.
- **Declaration-slice replay (`docs/infrastructure/declaration-slice-replay-design.md`):**
  when a module's own source is edited, `check_module_delta_from` replays
  unchanged items from the previous image (`ItemSlice`), relocating byte spans
  by offset and re-elaborating only edited items, items after a changed
  interface prefix, items that unsealed a changed proof, or items named by
  `--only <mod::item>`.
- **Expected-refusal images (`--expectations`):** `lib/_tests` files with
  `// expect-error` directives publish images recording their accepted
  declarations and matched refusal count (`check_module_delta_refusing`). They
  replay whole only under `--expectations` on the same compiler build; on stale
  lanes accepted items replay as slices while refused items re-elaborate.
- **Parallel DAG builds (`--build-jobs N`, `--build-only`, `--build-first`):**
  `semantic::BuildPlan` computes keys from image headers alone
  (`recorded_interface`) without decoding bodies, schedules ready modules
  (longest remaining source-byte chain first, prioritizing `--build-first`
  dirs) across persistent `heather check --build-worker` processes (routing
  each module to the idle worker already holding the most of its closure, and
  retiring workers at 1/3 CPU rail or 1/4 address-space rail).
- **Memory management (`SemanticSession::expect_load`):** tracks reference
  counts over upcoming modules and drops finished `SemanticImage` worlds once
  no remaining module imports them directly, and drops cached deltas/hashes
  once no remaining module holds them in its closure.

---

## 9. Tooling and Downstream Consumers

- **CLI (`crates/cli/src/main.rs`):** defaults `-L` to `lib/std` and `lib`,
  expands directory arguments via `roots_for_path`, drives `SemanticSession`,
  and schedules parallel `--build-jobs` builds.
- **Resident Daemon (`crates/cli/src/daemon.rs`):** `heather daemon` /
  `heather check --daemon` / `heather watch` keeps the elaborated `prelude`,
  `ResidentScanCache`, verdict stores, and an in-RAM `HotCache` (canonical
  worlds, deltas, hashes, and previous-version deltas) alive across edits.
- **Interactive Prober (`crates/elab/src/module_pass.rs::ProbeModule`):**
  `begin_probe_module` enters a module's scope (plus optional extra tactic-only
  imports), supports slice-replaying unchanged prefix items, and forks
  speculative single-declaration probes over `Rc<CommittedWorld>`.
- **LSP (`crates/lsp/src/main.rs`):** uses `loader::load_overlay` so unsaved
  editor buffers check against on-disk imports. Searches `<root>/lib/std`,
  `<root>/lib`, and the file's parent directory — deliberately **not** `<root>`
  itself so build artifacts and `.claude` worktrees under the workspace root
  cannot cause duplicate-module errors.
- **WASM Web Editor (`crates/web/src/images.rs`, `world.rs`):** replays
  pre-built `.hmi` images (bundled by `heather web-bundle`) by relocating each
  image onto the web session's placed module map and validating its dependency
  identities and `ModuleCacheKey`. Uses a fast UI worker (`set_trust_images`)
  paired with a full kernel-rechecking verification worker (`Session::verify`).
  Tutorial worlds (`crates/web/src/world.rs`) are ordinary `.hthr` files whose
  leading `import` lines define the world prerequisite graph.
- **Generated Closure Lists (`scripts/lib-closures`):** keeps Rust
  `// lib-closure: <roots> [minus <prefix>] [as-loaded]` module manifests (used
  by tests and bundled native libraries) synchronized with `lib/`'s imports and
  written paths, and runs the orphan-module lint before builds. Verified
  against `crates/cli/src/loader.rs` by `crates/cli/tests/lib_closures.rs`.

---

## 10. Deliberate Non-Goals, Caveats, and Open Directions

| Area | Current Status | Reference |
| --- | --- | --- |
| **Visibility (`priv` / `pkg` / `pkg module;`)** | Implemented: default-public, `priv` (module-private), `pkg` (package-private across `<pkg>` and `<pkg>/*`), and top-of-file `pkg module;` for internal submodules. | [§7.4](#74-visibility-priv-pkg-and-pkg-module), `issues/package-internal-visibility.md` |
| **Hierarchical module paths** | Implemented (`<pkg>.hthr` + `<pkg>/`, `import a::b as c;`, relative `self::` / `super::` imports), piloted on `lib/std/text/regex`; bulk `lib/` migration tracked separately. | `docs/language/module-paths-design.md`, `issues/migrate-lib-to-module-paths.md`, `issues/package-relative-imports.md` |
| **Scoped policy keyword (`use`)** | Reserved, not parsed. Intended for scoped instances, notation packs, or meta-template selection (distinct from `import` for names). | `docs/language/modules-design.md` §8 |
| **Parameterized modules / functors** | No dedicated functor syntax; intended to be layer-m generators producing code/declarations. | `docs/language/modules-design.md` §8 |
| **Cross-file order independence** | Cyclic imports use demand-driven elaboration and declaration-level caching. Stage 3 covers parallel leaf theorem elaboration. | `docs/language/package-order-independence-design.md` |
| **Lazy closure / tactic-only loading** | Tactic-only closures are deferred on warm cache hits via 192-byte `.hmi` header peeks and materialized on demand (`SemanticSession::try_defer_tactic_module`). On an ordinary [umbrella client miss](package-order-independence-design.md#acyclic-umbrella-misses-2026-12-16), exact cached imports can replay only the required bindings and registries. | `docs/language/modules-design.md` §3.8, §3.10, `issues/lazy-closure-module-loading.md` |
| **Deep-pattern constructor classification** | Bare names in deep pattern columns lack expected-type evidence and can bind as variables on ambiguity. | `issues/deep-pattern-ctor-needs-column-type.md` |

---

## 11. Source and Design-Doc Index

### Primary Implementation Files

- **Syntax & scanning:** `crates/syntax/src/ast.rs` (`ImportItem`), `crates/syntax/src/parser.rs` (`leading_imports`, `written_paths`, `Parser::import`)
- **Loader:** `crates/cli/src/loader.rs` (`Walk`, `Graph`, `ResidentScanCache`, `files_below`)
- **Name resolution & scopes:** `crates/elab/src/names.rs` (`Names`, `Scope`, `NameIndex`, `resolve_kinds`, `resolve_bare_kinds`, `CommonClosure`), `crates/elab/src/name_lookup.rs`, `crates/elab/src/module_pass.rs` (`enter_module`, `elab_module_pass`, `check_module_pass`, `ProbeModule`)
- **Layered tables & snapshots:** `crates/elab/src/layered.rs` (`Layered`), `crates/elab/src/session.rs` (`SemanticImage`, `SessionCheckpoint`), `crates/elab/src/lib.rs` (`CommittedWorld`, `with_prelude`, `with_module_scope`, `tactic_scope`)
- **Boundaries & tags:** `crates/elab/src/interfaces.rs` (`Interfaces`, `withheld_policy`, `interface_equations`), `crates/kernel/src/term.rs` (`GlobalCtx`, `Withheld`), `crates/elab/src/types.rs` (`declaration_tag`), `crates/elab/src/host.rs` (`run_by_at`, `refuse_tactic_only_citations`)
- **Deltas, wire codec & relocation:** `crates/elab/src/module_delta.rs` (`ModuleDelta`, `DeltaEvent`, `ItemSlice`, `replay_module_delta`), `crates/elab/src/module_image.rs`, `crates/elab/src/module_relocate.rs` (`ModuleDelta::relocate`, `Mover`)
- **Persistent store & DAG session:** `crates/cache/src/module_image.rs` (`ModuleCacheKey`, `SemanticsIdentity`, `ImageFreshness`, `WorldRecord`), `crates/cli/src/semantic.rs` (`SemanticSession`, `canon_over`, `BuildPlan`, `check_over_tactic_world`)
- **Preludes:** `crates/elab/src/prelude.hthr`, `lib/std/core/common.hthr`

### Detailed Design Documents

- `docs/language/modules-design.md` — chronological design of imports, namespaces, reexports, `common`, closure visibility, written paths, umbrellas, and tactic-only imports
- `docs/language/module-paths-design.md` — package roots (`<pkg>.hthr` + `<pkg>/`), multi-segment module paths, `as` aliases, and library organization guide
- `docs/language/interface-definitions-design.md` — `interface fn` per-module withholding and unfolding equations
- `docs/language/package-order-independence-design.md` — decided design for demand-driven cross-file order independence, `DeclRecord` caching, and parallel leaf theorem checking
- `docs/library/lib-layout-design.md` — folder organization of `lib/` under flat module stems
- `docs/infrastructure/module-dag-design.md` — canonical closure worlds, hashed nominal tags, refusal images, `--build-jobs` workers, and whole-replay vouching
- `docs/infrastructure/semantic-module-images-design.md` — committed-vs-transient split, `.hmi` identities, and replay trust boundary
- `docs/infrastructure/module-interface-cutoff-design.md` — `WorldRecord`, early cutoff relocation, and `scripts/sentinel` audit
- `docs/infrastructure/declaration-slice-replay-design.md` — per-item slice replay on single-file edits
- `docs/infrastructure/check-only-design.md` — `--only <mod::item>` forced elaboration over a replayed prefix
