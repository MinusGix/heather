# Hierarchical Module Paths, Package Roots, and Library Organization

Status: **implemented** (2026-12-12); pilot migration landed on `lib/std/text/regex`
(`issues/module-paths-and-packages.md`, follow-ups `issues/migrate-lib-to-module-paths.md`,
`issues/lazy-closure-module-loading.md`).
Extends `docs/language/modules-design.md` and `docs/library/lib-layout-design.md`.

---

## 1. Problem: Why Flat Stems Hit a Wall at 600 Modules

When Heather introduced modules (`docs/language/modules-design.md` §2), the
library had two files. Single-segment flat stems had two real virtues: moving
files into organizational folders broke zero imports (`docs/library/lib-layout-design.md`),
and every module qualifier stayed short (`nat::add`, `fs::read`).

At 601 non-test modules in `lib/`, flat stems produce three compounding costs:

1. **Prefix stutter:** subdirectories repeat their folder name on every file —
   `bytes_level/bytes_level_from_function_ir_sound.hthr`,
   `function_ir/function_ir_accepted.hthr`, `c0/k0_5_conv_neut_hi_sound.hthr`,
   `parser/parser_core.hthr`, `regex/regex_dfa.hthr`,
   `ownership/placement_store_shape.hthr`.
2. **Global stem squatting:** internal files inside large subsystems claim
   short global names across the entire library (`ownership/` claims `sound`,
   `io`, `body`, `atom`, `shape`, `steps`, `verdict`, `checker`, `oracle`;
   `float/` claims `round`, `error`, `arith`, `literal`), preventing any other
   subsystem or package from using them.
3. **Recursive directory indexing:** `loader::files_below` walks every
   subdirectory under every `-L` search root to discover flat stems, forcing
   LSP and tooling to guard against stray trees below a workspace root.

At the same time, Heather's consumer experience should stay **packaged** —
not turn into Lean/Mathlib or `.NET` import hunting where users must memorize
deep internal paths (`import Foo.Bar.Internal.Lemmas`) just to use a library.

---

## 2. Core Design: Package Roots (`<pkg>.hthr` + `<pkg>/`)

### 2.1 Filesystem Rule and Unique Canonical Identity

A **package root** is a module file `<pkg>.hthr` sitting directly beside a
sibling directory `<pkg>/` (Rust 2018's submodule-tree layout):

```text
lib/std/text/
  regex.hthr            → canonical module "regex"          (surface: regex)
  regex/
    language.hthr       → canonical module "regex/language" (surface: regex::language)
    dfa.hthr            → canonical module "regex/dfa"      (surface: regex::dfa)
    table.hthr          → canonical module "regex/table"    (surface: regex::table)
```

Deep nesting works identically under one package root:

```text
lib/
  c0.hthr               → "c0"                              (surface: c0)
  c0/
    asm.hthr            → "c0/asm"                          (surface: c0::asm)
    k0_5.hthr           → "c0/k0_5"                         (surface: c0::k0_5)
    k0_5/
      conv.hthr         → "c0/k0_5/conv"                    (surface: c0::k0_5::conv)
      conv/
        sound.hthr      → "c0/k0_5/conv/sound"              (surface: c0::k0_5::conv::sound)
```

**Canonical module name (`loader::module_name`):** given any canonical `.hthr`
path `canon`, walk up its ancestor directories (stopping at filesystem root or
any dot-directory) and find the **outermost** ancestor directory `D` whose
parent contains a file `<D>.hthr` (with every segment from `D` through the file
stem a valid ASCII identifier):

- If such a `D` exists, the canonical module name is `D/<sub1>/…/<stem>`.
- Otherwise, the canonical module name is `<stem>` (preserving 100% of existing
  flat-stem modules and organizational grouping folders).

**Why this rule works:**

1. **Deterministic single identity:** checking `heather check lib/std/text/regex/dfa.hthr`
   directly and loading it via `import regex::dfa;` from another file both
   yield the exact same canonical name `"regex/dfa"`, the same `ModuleCacheKey`,
   and the same `declaration_tag`.
2. **Zero conflict with organizational folders:** grouping directories without
   a sibling `.hthr` (`lib/std/core/`, `lib/std/num/`, `lib/std/text/`,
   `lib/std/data/`, `lib/std/tactic/`) remain pure filesystem folders and do
   not enter module paths (`nat` stays `nat`; `regex` stays `regex`, not
   `text::regex`). Moving `regex.hthr` + `regex/` together between folders
   breaks zero imports.
3. **Zero global squatting for submodules:** `loader::files_below` does **not**
   descend into any directory `D/` that has a sibling `D.hthr`. Submodules
   like `regex/dfa.hthr` or `ownership/sound.hthr` never enter the flat-stem
   namespace.
4. **Incremental migration:** flat stems and package trees coexist in the same
   build with zero flag-day rewrite.

### 2.2 File Resolution (`Walk::resolve` in `crates/cli/src/loader.rs`)

- **Multi-segment path (`import a::b::c;`):**
  1. Resolve the root segment `a` (`a.hthr`):
     - First, if the importing file `from` itself sits inside (or is) a package
       root named `a`, use that `a.hthr` directly — so intra-package imports
       work even in standalone directories with no `-L` flags.
     - Otherwise resolve `a.hthr` through the standard 3-tier search
       (adjacent directory, `-L`, `files_below`).
  2. From `a.hthr`'s directory `base`, look up `base/a/b/c.hthr` directly
     (O(1), no recursive directory walk).
- **Single-segment path (`import m;`):**
  - If `from` sits inside a package root named `m`, resolve to that enclosing
    `m.hthr` immediately (e.g. `import regex;` inside `regex/dfa.hthr`).
  - If `from` sits inside a package subtree `<pkg>/` and `from.parent()/m.hthr`
    exists (a sibling submodule), do **not** treat it as a top-level flat
    module `"m"`: if no top-level `m.hthr` exists on `-L`, report an explicit
    error naming the full path (`write import regex::dfa;`).
  - Otherwise resolve via the existing 3-tier lookup.
- **Directory root expansion (`roots_for_path` in `crates/cli/src/main.rs`):**
  files inside a `<pkg>/` subtree are always included as roots of
  `heather check <dir>`, even if a top-level file elsewhere shares the leaf
  stem (because their canonical names differ).

---

## 3. Surface Syntax (`crates/syntax`)

All existing import and export forms accept multi-segment `::`-separated module
paths, plus an optional `as <alias>` qualifier binding on imports:

```heather
import regex::dfa;
import regex::dfa::{Dfa, accepts};
import regex::dfa as rdfa;
import regex::dfa::{Dfa} as rdfa;
export regex::dfa::{Dfa, Dfa::run};
export import regex::dfa;
import tactic::grind for tactics;
// Relative paths inside package subtrees (`issues/package-relative-imports.md`):
export import self::dfa;
import super;
import super::helpers;
import super::super::asm;
```

Rules enforced by `Parser::import`:

- Each segment of a module path is an identifier. If a multi-segment path has
  an **uppercase** segment (e.g. `import option::Option;`), the parser refuses
  it with the existing guidance (`to import one declaration, write import option::{Option};`).
- `as <ident>` takes a single-segment identifier and is allowed on ordinary
  `import` items (with or without a `::{…}` list), not on `export` items or
  `import … for tactics;`.
- `leading_imports(src)` reads all of these without parsing bodies.
- `written_paths(src)` emits the longest lowercase `::`-separated prefix before
  the final segment (stopping before any uppercase segment):
  - `nat::add` → `"nat"`
  - `int::Le::Decide` → `"int"`
  - `regex::dfa::Dfa::run` → `"regex::dfa"`
  - `regex::dfa::accepts` → `"regex::dfa"`
  Both the loader (`Walk::visit`, `Walk::reaches`) and the elaborator
  (`enter_module`, `semantic::scan_module_imports`) probe prefixes of each
  written path from **longest to shortest** and take the first match, so
  `regex::dfa::accepts` loads only `regex::dfa` (not an umbrella `regex.hthr`),
  while `m::f::pos` (a function-owned member in module `m`) cleanly falls back
  to module `m`.

---

## 4. Internal Representation and Name Resolution (`crates/elab`)

### 4.1 Disjoint Separators: `/` Internally, `::` on the Surface

Inside `Names`, `Module`, `ModuleCacheKey`, `declaration_tag`, `by_abs`, and
`qkey(module, decl)`:

- Canonical module names use **`/`** (`"regex/dfa"`).
- Qualified table keys use **`::`** between module and declaration (`"regex/dfa::Dfa::run"`).

Because `/` is never part of a Heather identifier, `split_qual(key)` and
`key.split_once("::")` remain **O(1) and completely unambiguous** everywhere in
the elaborator, kernel-facing registries, provenance, tactic citation checks,
and caches — without needing to consult `Names`.

Shared helpers live in `heather_elab` (`crates/elab/src/names.rs`):

- `canonical_module_name("regex::dfa") -> "regex/dfa"`
- `surface_module_name("regex/dfa") -> "regex::dfa"`
- `module_leaf("regex/dfa") -> "dfa"`
- `display_key("regex/dfa::Dfa::run") -> "regex::dfa::Dfa::run"`

### 4.2 Direct-Import Leaf Qualifiers and `as` Aliases

`ImportSpec` carries `alias: Option<String>` (serialized in `HTHMOD` so stored
`Inductive.scope` preserves aliases across image replay).

In a module's scope:

- **Full path (`regex::dfa::accepts`):** resolves whenever `"regex/dfa"` is the
  current module, directly imported, `prelude`, or reached through
  `common_reaches` / `closure_reaches` (including `scope.paths`).
  `resolve_kinds` tests module prefixes from **longest to shortest**, so
  `regex::dfa::Dfa::run` splits cleanly into module `"regex/dfa"` + member
  `"Dfa::run"`.
- **Short qualifier (`dfa::accepts` or `rdfa::accepts`):**
  - Every direct import `import regex::dfa;` binds its **leaf segment** (`dfa`)
    as a short qualifier in that file's scope.
  - An explicit `import regex::dfa as rdfa;` binds **`rdfa`** *instead of* `dfa`,
    so leaf collisions resolve cleanly (`import a::sound as a_sound; import b::sound;`).
  - Two direct imports binding the same explicit `as` alias are refused at
    `enter_module`.
  - Two direct imports sharing an unaliased leaf (`import a::sound; import b::sound;`)
    are allowed at `import` (their full paths `a::sound::x` and `b::sound::x`
    work unambiguously), while the ambiguous short qualifier `sound::x` is an
    **ambiguity error at use** naming both modules and suggesting either the
    full path or an `as` alias.
  - **No transitive leaf leakage:** modules reached only through the transitive
    import closure (not directly imported) are addressable by their **full
    path** (`regex::dfa::accepts`), never by a bare leaf segment. That keeps
    large closures (`runtime`, `program`) from polluting local short qualifiers.
- **Function-member collision guard:** still holds — if a visible module (or
  short qualifier) `f` declares `pos` and a visible function-owned member
  `f::pos` also exists, `f::pos` is ambiguous rather than silently captured.

### 4.3 Export, Caching, CLI, and Tooling Integration

- **Wire format (`crates/elab/src/module_image.rs`):** bumps `HTHMOD` (and
  `HTHIFC`) for `ImportSpec::alias`, invalidating stale pre-path `.hmi` files
  cleanly.
- **Nominal tags (`crates/elab/src/types.rs`):** `declaration_tag("regex/dfa", "Dfa")`
  hashes `"regex/dfa::Dfa"` with zero change.
- **Lean/Rocq export (`crates/export/src/lib.rs`):** `target_name` splits on
  both `::` and `/` (`Heather.regex.dfa.Dfa`, `H__regex__dfa__Dfa`), and
  per-module Lean filenames replace `/` with `_`.
- **CLI `--only` (`crates/cli/src/main.rs`, `daemon.rs`):** matches the longest
  module prefix in the loaded closure (accepting both `regex::dfa::item` and
  `regex/dfa::item`).
- **LSP (`crates/lsp/src/main.rs`):** uses `loader::module_name` instead of
  bare `file_stem()`.
- **`scripts/lib-closures`:** recognizes `<pkg>.hthr` + `<pkg>/` package roots,
  tracks multi-segment `import`/`export` and `written_paths`, and checks
  canonical module names identically to `crates/cli/src/loader.rs` (pinned by
  `crates/cli/tests/lib_closures.rs`).

---

## 5. Ways of Organizing Heather Libraries Well

Path-based modules are a tool for clarity, not a license to recreate 6-level
`.NET`/Java namespaces or Lean-style `Foo/Defs` + `Foo/Lemmas` fragmentation.
Follow four rules of thumb:

### 5.1 Packaged for Consumers, Hierarchical for Authors

- Every multi-file subsystem should expose **one packaged root `<pkg>.hthr`**
  (either its core definitions or a facade of `export import` / `export pkg::sub::{…};`)
  beside `<pkg>/`.
- Clients import the package (`import regex;`, `import parser;`, `import words;`,
  `import numbers;`, `import program;`) and reach facts on its types via
  closure-wide member resolution (`v.lemma`, `T::lemma`, `modules-design.md` §3.7)
  rather than hunting internal submodules.
- Internal submodules live under `<pkg>/` with short, prefix-free filenames
  (`regex/dfa.hthr`, `c0/k0_5/conv/sound.hthr`, `ownership/placement/store_shape.hthr`),
  and may open with `pkg module;` (or mark individual items `pkg` / `priv`) so
  external packages cannot bypass `<pkg>.hthr` to depend on internal helpers
  (`docs/language/modules.md` §7.4).

### 5.2 Grouping Folders Stay Invisible

Keep subject-grouping folders (`lib/std/core/`, `lib/std/num/`, `lib/std/text/`,
`lib/std/data/`, `lib/std/tactic/`) **without** sibling `.hthr` files. They
organize the tree for humans without forcing `text::` or `num::` into every
import line.

### 5.3 Keep Definitions and Proofs Together Until Scale or Cycles Demand a Split

- Do **not** preemptively split a 400-line module into `foo/defs.hthr` and
  `foo/lemmas.hthr` just to mirror Lean. Heather's `.hmi` interface hashes
  already hide theorem proofs from downstream consumers, and `import m for tactics;`
  keeps proof tactics out of downstream worlds.
- **Do** split into `<pkg>/...` submodules when:
  1. a subsystem grows past ~1,500–2,000 LOC and benefits from file navigability
     and parallel `--build-jobs` builds (`ownership`, `c0`, `function_ir`, `bytes_level`), or
  2. dependency layering requires it to avoid import cycles (e.g. base `bitvec`
     needed before `ring`/`omega`, while `bitvec::ring` builds on `ring`).

### 5.4 Incremental Migration Playbook (`issues/migrate-lib-to-module-paths.md`)

To migrate an existing folder `<parent>/<pkg>/` without a flag-day churn:

1. Move `<parent>/<pkg>/<pkg>.hthr` up to `<parent>/<pkg>.hthr` (or create a
   facade `<parent>/<pkg>.hthr` if the folder had no root file yet).
2. Rename `<parent>/<pkg>/<pkg>_<part>.hthr` → `<parent>/<pkg>/<part>.hthr`
   (and introduce sub-folders like `k0_5/conv/` where natural).
3. Update internal imports (`import <pkg>_<part>;` → `import <pkg>::<part>;`)
   and any callers/tests; notice that short leaf qualifiers (`dfa::…`) keep
   in-file code readable without repeating `<pkg>::`.
4. Run `scripts/lib-closures --fix` to refresh Rust `// lib-closure:` manifests.
5. Verify with `heather check --limits dev --cache <parent>/<pkg>` and
   `scripts/test --pr`.
