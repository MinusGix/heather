# K1 Language Cut-List & Redesign Dossier

**Baseline:** `origin/master` @ `b498428e9` (2026-12-20).  
**Status:** **Decisions settled with Minus (2026-12-20).** See the three companion design specs:
- [k1-registry-snapshot-design.md](k1-registry-snapshot-design.md) — shared immutable import-scoped `instance` + `designation` + `register` snapshots
- [k1-expr-tactics-design.md](k1-expr-tactics-design.md) — expression-position tactics (no separate `by` mode)
- [k1-decreases-acc-design.md](k1-decreases-acc-design.md) — `decreases` → standard `Acc` lowering + auto `f_eq` equation

**Purpose:** Record exact `lib/` frequencies, costs, and Minus's settled language shape across all **1,816 `lib/` files (930,219 lines)** before Wave 7+ elaboration. Guiding principle: **beauty and developer experience matter** (both for humans and for models), and we avoid "just spell it worse" cuts when a clean architecture gives us both ergonomics and 1M-decl speed.

> **Important caveat (parse ≠ elaborate):** `syntax-v2` parses **1,816/1,816 (100.0%)** converted `lib/` files largely by recording legacy forms in a sparse side table (`pub enum Surface`, **69 variants**, **74** sites in `parser.rs`). `elab-v2-arena` currently elaborates **73 migrated modules (4,089 lines / 728 decls)** plus `selfcheck/` and standalone corpus tests. Parsing 100% is cheap; elaborating all 69 `Surface` variants faithfully would balloon `elab-v2-arena` back toward legacy Heather.

---

## 1. Where the Complexity Actually Lives Today

Exact `src/**/*.rs` line counts on `5e13f850b`:

| Crate | `src/` LOC | Biggest file(s) | What drives size |
|---|---:|---|---|
| `k1` (ref kernel) | 3,200 | `tests.rs` (1,103), `nominal.rs` (444), `wire.rs` (367), `check.rs` (358) | **Clean floor (~2.1k prod LOC).** |
| `k1-arena` (fast kernel) | 4,503 | `nominal_tests.rs` (908), `nominal.rs` (728), `arena.rs` (490), `check.rs` (443) | **Clean floor (~3.1k prod LOC)** — **8.14M decls/s** @ 100k locally! |
| `syntax-v2` (LL(1)+Pratt) | 3,642 | `parser.rs` (2,401), `fmt.rs` (676), `lib.rs` (282) | **~700–900 LOC of `parser.rs`** is the 69 `Surface` legacy compat hooks. Core syntax (`Item`/`Expr`/`Stmt`/`Pattern`) is tiny. |
| `elab-v2-arena` (sole elab) | 6,296 | `nominal.rs` (1,546), `solve.rs` (1,014), `lib.rs` (819), `tactics.rs` (736), `levels.rs` (436), `surface.rs` (425) | **2.46M decls/s** @ 100k locally; `solve.rs` already cut `−41.5%` vs `elab-v2`. Growth risk is adding legacy surface semantics. |
| `k1-tactics` + `k1-omega` | 4,695 | `laws.rs` (645), `producers.rs` (504), `rw.rs` (372), `order.rs` (364) | Zero-trust kernel-checked proof producers (no host axioms). |
| `k1-modules` + `k1-store` + `k1-cli` | 2,207 | `storage.rs` (540), `lib.rs` (473), `main.rs` (308) | Nominal caching, `K1DB`, CLI + `build --obj`. |
| `k1-codegen` | 1,705 | `lib.rs` (721), `c99/exports.rs` (288), `eval.rs` (286), `c99.rs` (199) | Strict C99 + opt-in call-by-need/GC backend (`lazy/`). |
| **10-crate core total** | **26,248** | — | Compare legacy: `crates/kernel` 58.9k + `crates/elab` ~51k+ alone. |

**Data source for `lib/` frequencies:**
- **(R)** = exact comment/string/char-masked counts from [k1-migration-report.md](k1-migration-report.md) (`1,816` files, `930,219` lines).
- **(L)** = quick comment-stripped lexical census across `lib/` (exact line-start keyword match unless marked `~` upper bound).

---

## 2. Feature-by-Feature Cut-List

Cost scale: **Low** = tens of LOC, local/O(1) · **Med** = ~100–400 LOC or extra pass/index · **High** = >400 LOC, global search, cross-decl state, or soundness/termination subtlety.

### A. Declarations, Namespaces & Modularity

| Feature | `lib/` usage | Parser cost | Elab / soundness cost | Scale (1M decls) & self-host cost | Verdict | Sketch |
|---|---|---|---|---|---|---|
| `fn` / `theorem` / `axiom` / `inductive` / `mutual` | `theorem` 1,658f · `fn` 1,566f · `inductive` 273f (L); `mutual` 0f (R) | **Low** — core `Item` variants | **Low** — direct K1 mapping; `theorem` opaque, `fn` transparent | **Low** — cacheable, linear, zero ambiguity | **KEEP** | Core K1 language. Retain Lean-style `:=` / block bodies and `=` for equality. |
| `def` (legacy value/alias def) | 168f / 941L (R); 87f line-start (L) | **Low** (same header) | **Low** — sugar for a 0-param transparent `fn` | **Low** — explicit type keeps decl-local caching | **KEEP (alias)** | Keep `def x: T = v;` as clean sugar for a 0-param transparent `fn`. Keep any type inference strictly local to the declaration. |
| `struct` vs `record` (plain) | `record` 681f / 2,477L · `struct` 0f (L) | **Low** — identical grammar | **Low** — 1-ctor `IndBlock` with projections | **Low** — already supported in `elab-v2-arena` | **KEEP (`struct`)** | Standardize on `struct`; mechanically rename `record` → `struct` in migration. |
| `record` w/ defaults & `extends` | `complex record` 45f / 118L (R); defaults 14f, `extends` 2f (L) | **Low–Med** (`Extends`, `RestUpdate`, `RecordPattern`) | **Low–Med** — `defaults.rs` (73 LOC) already handles **dependent** defaults as closed prefix functions | **Low–Med** — defaults live inside `K1DB` per decl | **KEEP defaults / SIMPLIFY `extends`** | Keep explicit **dependent field defaults**. Desugar `extends` into explicit embedded field + dot-path projection (avoid implicit coercion surprises). |
| `class` / `instance` / `[inst]` | `instance` 113f / 708L · `class` 46f / 155L (R); `class extends` 13f (L) | **Low** (`Class`, `Instance`, `Extends`) | **Med** — `instance.rs` (244 LOC) already has 7-arg head trie + structural decrease + O(1) rollback | **Low–Med** with content-hashed snapshots | **KEEP (competent)** | Make instances genuinely powerful & pleasant: recursive derivation, diamond priority, memoized failure, and **immutable import-scoped snapshots** ([design](k1-registry-snapshot-design.md)). |
| `section<A: ...>` | 47f / 126L (R) | **Low** (`Section`) | **Med** — lowers cleanly to explicit leading implicit/instance params | **Low** when materialized visibly per decl | **SIMPLIFY (named/visible)** | Drop invisible auto-generalization; optionally allow **named `section` / `context` records** expanded into explicit leading params on each decl (so theorems stay readable *and* `K1DB` sees full arity). |
| `namespace Foo` | Core `Item::Namespace` | **Low** | **Low** — lexical prefix only | **Low** — O(1) prefix lookup | **KEEP** | Clean, local, preserves human readability (`Foo::bar`) without file-as-module surprises. |
| `export` / `priv` / `pkg` / `interface` | `export` 31f / 194L (R); `priv` 15f, `pkg` 1f, `interface` 1f (L) | **Low** (`Modifier`, `ImportAlias`) | **Low–Med** — `export import` re-export graphs inflate import cones; `interface fn` opacity is **huge** for early cutoff | **Low** (opacity *helps* 1M-decl scale!) | **SIMPLIFY** | Keep `pub` / private-by-default (drop redundant `priv`). Keep **opaque `interface`/abstract `fn` boundary** (enormous incremental win). Limit `export` to explicit re-export of named items, never blanket ambient registries. |
| `spec fn` / `spec theorem` | 15f first-err in `std` (R); 36f / 130L total (L) | **Low** (`SpecField`) | **Med** — legacy `spec` splits erased/proof-only worlds vs executable code (duplicates decls & complicates trust/codegen) | **Med** — K1 already has `k1-codegen` erasure + `theorem` opacity + `Squash` | **DROP** | In K1, proofs are `theorem` (erased automatically) and computational functions are `fn` (erased when unused). Let codegen erase types/proofs by dataflow, not a parallel `spec` keyword. |
| `evidence` | 31f / 167L (R); 34f (L) | **Low** (`Modifier`) | **High** — ambient proof-lemma registry injected silently into rewrite/proof search; hidden nonlocal coupling | **High** — breaks local reproducibility and cache invalidation at 1M decls | **DROP** | Replace ambient `evidence` with explicit tactic arguments or explicit `register` tables scoped per-import (never ambient global). |
| `designation` (operator overloading `+ at Nat := Nat::add`) | 30f / 117L (R); 30f (L) | **Low** (`Designation`) | **Low** once linked to a class method | **Low** — same snapshot as `instance` | **REDESIGN (link to class)** | Keep operator syntax ergonomic, but **link `designation` directly to a typeclass method** (e.g. `Add::add`) — one resolution mechanism, not two ([design](k1-registry-snapshot-design.md)). |
| `register` (tactic/rule/reflection registry) | 80f / 288L (R); 90f (L) | **Low** (`Modifier`) | **Low–Med** once immutable & import-scoped | **Low** — key-hashed invalidation, no dragged lists! | **KEEP (immutable snapshot)** | Keep `register` ergonomics **without** dragging lists around: export declarative metadata rows in `K1DB`, merge deterministically along imports, hash per registry key so unrelated proofs stay cached ([design](k1-registry-snapshot-design.md)). |
| `codata` (legacy) vs `CoIndDecl` | **6f / 9L** (R/L) | **Low** (`Codata`) | **Low** for K1 `CoIndDecl` (negative record, `Corec`+`Out`, no guardedness, no η) vs **High** for legacy positive/mixed codata | **Low** for `CoIndDecl` | **REDESIGN** | Replace legacy `codata` completely with K1's native `coinductive` (`CoIndDecl`). Only 6 files / 9 lines in the entire repo! |
| `owned fn` / `runtime fn` / `datarepr` | `owned` 92f / 746L · `runtime` 74f / 571L (R); `datarepr` 1f (L) | **Low** (`Modifier`, `DataRepr`) | **High** if inside core elab; **Clean** as a sibling crate | **Low** for core elab | **SEPARATE CRATE (`heather-owned`)** | **Flagship native-code feature — kept first-class, outside `elab-v2-arena`.** Conceptually generates a `Compile` instance + K1-checked equivalence proof linking pure K1 `fn` to System V `.o` (see §4). Drop `datarepr` (1 file). |
| `generate` / `varies` / `csimp` | `generate` 61f / 309L (R); `varies` 2f, `csimp` 1f (L) | **Low** (`Generate`, `Varies`, `GeneratorCall`) | **Low** once built as typed K1-term producers | **Low** — cached by target type hash, zero re-parse | **REDESIGN (typed derivers)** | Keep `generate`/`derive` DX (`decidable`, `decidable_eq`, `ext`, ...), **replacing text `format! → parse → re-elab` with typed `k1-arena` term builders** cached under the target type hash. Keep `csimp` as an opt-in verified `k1-codegen` table only. |
| `import M for tactics;` / `hiding` | `for tactics` 53f / 68L (L); `hiding` 0f (L) | **Low** (`Tactics`, `ImportAlias`) | **Med** — legacy `for tactics` separates runtime tactic loading from value namespace; `hiding` exists mainly because of ambient registries | **Low** once registries aren't ambient | **SIMPLIFY** | Plain `import path [as alias];`. Drop `hiding` (0 uses) and treat tactic modules as ordinary imports (loaded only when invoked by `by { ... }`). |

### B. Binders, Applications & Core Expressions

| Feature | `lib/` usage | Parser cost | Elab / soundness cost | Scale & self-host cost | Verdict | Sketch |
|---|---|---|---|---|---|---|
| Option C generics `List<Nat>`, `fn f<A>` | Universal (100% of std) | **Med** — bounded 128-token angle lookahead (`syntax-v2`: **28.6–53.5 MB/s**) | **Low** — same `Expr::Generic` AST | **Low** — bounded linear scan, no backtracking blowup | **KEEP** | Minus likes `List<Nat>` / `fn f<A>` and Option C is already fast & bounded (with `::<` fallback for >128-token lists). |
| Implicit braces `{x: T} ->` | 293f / 4,402L (L) | **Low** — `Mode::Implicit` | **Med** — feeds unification metas & `solve.rs` (1,014 LOC) | **Low** — local per-decl meta solving (no global state) | **KEEP** | Essential ergonomic win for proofs & polymorphism. `solve.rs` already handles Miller patterns linearly with O(1) rollback (`~1–8.5 µs`!). |
| `generalizing` | **0f / 0L** (L) | **Zero** | **High** if added to auto-induction/elab | **High** | **DROP** | Zero uses in `lib/`! Write an explicit `fn`/lambda when generalizing induction hypotheses. |
| Named / reordered / default call args | `~461f` `(x = ...)` upper bound (L) | **Low** — `Arg { name: Option<Name> }` | **Low** — `defaults.rs` (**73 LOC**) already supports **dependent** defaults as closed prefix functions! | **Low** — stored per decl in `K1DB` | **KEEP** | Keep named, reordered, and **full dependent default** parameters. |
| Shared binder type `fn f(a, b: Nat)` | Common across `lib/` | **Low** — trivial desugar in parser | **Zero** — identical `Param` list | **Zero** | **KEEP** | Pure parser sugar, zero elab cost, nicer to read/write. |
| `let x := v` / `=` equality / block theorem bodies | Universal | **Low** | **Zero** | **Zero** | **KEEP** | Already settled with Minus (`=` for equality, Lean-style `:=` / `{ ... }` for definitions & theorem bodies). |
| Dollar quotation / splices `$x`, `${...}` | 11f / 75L (L) | **Med** (`Splice`, `CodeBlock`, `CodeMatch`, `CodeBind`) | **High** — quoted-code hygiene, staging, and re-elaboration loop | **High** — hard to typecheck, cache, or self-host | **DROP** | Replace string/AST quotation splices with **ordinary typed K1 term constructors** (just like `selfcheck/` and `k1-tactics` already do!). Zero parser/elab staging needed. |
| Big operators `∑`, `∏` | 15f / 316L (L) | **Low–Med** (thin binder+range sugar) | **Zero** (desugars to ordinary `sum`/`prod` fn) | **Low** | **KEEP (sugar)** | Keep `∑ i ∈ lo..hi, body` / `∏` for math readability as pure parser sugar over library `sum`/`prod` combinators. |
| `∃` / `exists` quantifier | 135f / 592L (L) | **Low** (1-line sugar to `Sigma` or `Exists`) | **Low** | **Low** | **SIMPLIFY** | Desugar `∃ x: A, P` straight to `Sigma(A, |x| P)` (or `Exists` nominal struct) in parser/elab. Zero extra kernel or solver logic. |
| Shifts `<<` / bitwise / indexing `a[i]` / char `'a'` / `..` | `<<` 68f · `a[i]` 98f · `..` 55f · char 14f (L) | **Low–Med** (`Index`, `Range`, `OpenRange`, `Character`) | **Low** (if desugared to ordinary trait/fn calls) | **Low** | **SIMPLIFY** | Keep `a[i]` → `index(a, i)` and char `'a'` → `u8`/`Nat` literal. **Rename/drop `>>` shift** (e.g. `shl`/`shr` methods or `<<<`/`>>>`) so nested `List<Option<Nat>>` stays unambiguous. |
| `&mut` borrows | 63f / 629L (L) | **Low** (`BorrowMut`) | **Very High** — borrow checker / alias analysis / lifetime soundness | **High** | **SEPARATE CRATE (`heather-owned`)** | Lives cleanly in `heather-owned` alongside `owned fn` (not in K1 core proof kernel/elab). |
| `if (cond)` vs `if cond` / `if let` | `if (...)` 48f · `if let` 7f / 21L (L) | **Low** | **Zero** (`if let` desugars to 1-arm `match`) | **Zero** | **KEEP (`if let`)** | Keep `if cond { a } else { b }` and **`if let Some(x) = e { a } else { b }`** as readable parser sugar over `match`. |
| Dotted holes `.foo` / `?` holes | `DotHole`, `QuestionHole` | **Low** | **Med** — `.` expected-type member rewrite needs bidirectional context before head lookup | **Low–Med** | **SIMPLIFY** | Keep `_` holes (core inference). Keep `.Ctor` expected-type shorthand **only** when the expected type's head is already a rigid nominal `Global` (no speculative search!). Drop `?` holes (use `_`). |

### C. Control Flow, Imperative Sugar & Termination

| Feature | `lib/` usage | Parser cost | Elab / soundness cost | Scale & self-host cost | Verdict | Sketch |
|---|---|---|---|---|---|---|
| `let x <- e` / `<-` monadic bind | **103f / 5,338L** (R) | **Low** (`BindingMatch`, `RecordPattern`) | **Med** — CPS/bind desugaring + typeclass `Bind` resolution + `<-` vs `< -` lexer care (`FS`) | **Low–Med** — deeply nested binds blow up term size unless kept flat | **REDESIGN** (or **SIMPLIFY**) | High usage (103 files!), mainly in `std/tactic/` and `lang/`. Desugar **strictly in the parser/front-end** to `bind(e, |x| rest)` (no special elab state!). Avoid combining with mutable `var` in the same block. |
| `match <- e { ... }` | **33f / 354L** (L); 14f first-err in `std` (R) | **Low** (`BindingMatch`) | **Low** (sugar for `let __m <- e; match __m`) | **Low** | **SIMPLIFY (sugar)** | Pure parser sugar `let __m <- e; match __m { ... }` with no separate elab path. |
| `mut` params / `let mut` / `var` / `for` | `mut` 145f / 1,630L · `for` 53f / 209L (R); `let mut` 102f (L) | **Low** (`Binding::Var`, `Stmt::For`, `CompoundAssign`) | **Low–Med** — `block.rs` is already **229 LOC** (SSA-via-`let` chains, branch-slot merging) | **Low–Med** | **KEEP (`block.rs` core)** | Keep readable `mut` / `var` / `for` over `Nat`/`List`/`Option` via `block.rs`. Drop `CompoundAssign` quirks / `var` shadowing puzzles; keep `mut` out of `theorem`s. |
| `while` loops | 60f / 220L (R) | **Low** (`Stmt::While`) | **Low–Med** with explicit `decreasing` measure or bound | **Low** | **KEEP (total)** | Keep `while cond decreasing m { ... }` (lowered via `Acc` — see [design](k1-decreases-acc-design.md)). Reject only *unbounded* bare `while`. |
| `decreases` / `decreasing` / `obligation` | `decreases` 129f / 450L (L); 8f first-err in `std` (R) | **Low** (`Decreases`, `Decreasing`, `Obligations`) | **Med** — lowers locally to standard K1 `Acc` (zero new kernel rules!) | **Low** — emits compact `f_eq` lemma | **KEEP (`Acc` lowering)** | Keep structural `iota` as zero-overhead default, and lower `decreases measure` onto standard K1 `Acc.rec` + auto `f_eq` unfolding equation — no `fuel` leaking into specs ([design](k1-decreases-acc-design.md)). |

### D. Proof Syntax & Tactics

| Feature | `lib/` usage | Parser cost | Elab / soundness cost | Scale & self-host cost | Verdict | Sketch |
|---|---|---|---|---|---|---|
| Tactics (`omega`, `rw`, `simp`, `calc`, `apply`, `defer`) — expr-position vs `by` | Core proof ergonomics | **Low** — removes separate `by` mode island! | **Low** — zero-trust K1 term producers checked by `k1-arena` | **Low** | **REDESIGN (expr-position)** | **No separate Lean-style tactic mode:** allow `omega()`, `calc { ... }`, `simp()`, `rw(...)`, `apply(...)`, `defer()` directly in expression position where an expected type is known! Keep `by` only as optional sugar/disambiguator ([design](k1-expr-tactics-design.md)). |
| `omega` / `linarith` | `omega` **464f / 9,297L** · `linarith` 45f / 898L (R) | **Zero** (ordinary expr call) | **Low** in elab (`omega.rs` 230 LOC) — **all checked by K1!** | **Med** — watch helper bloat (`57` installed `omega` helpers; already relocated/deduped in `k1-modules`) | **KEEP** | #1 blocker in `lib/` by a mile (464 files!). Keep `k1-omega` zero-trust and kernel-checked; push long-term arithmetic solver toward Heather-in-Heather with compact `NatLit` certs. |
| `calc { ... }` / `by calc` | `calc` 65f / 558L (R) | **Low** (`Calculation`) | **Low** — `k1-tactics/src/calc.rs` (333 LOC, all 9 `=`/`<=`/`<` combos) | **Low** | **KEEP (`by calc` / expr `calc`)** | Support clean **`by calc { ... }`** and expression-position **`calc { ... }`** directly (no ugly `by { calc ... }` wrapper!). |
| `rw` / `rewrite` / `simp` / `nat_ring` | `by simp` 2f (R); core proof workhorses | **Zero** | **Low** — `k1-tactics` (`rw.rs` 372, `ring.rs` 347), zero-trust | **Low** | **KEEP** | Essential everyday proof ergonomics; all produce checked K1 terms. |
| `by cs_grind` / `by grind` / `by bv_decide` | `cs_grind` 51f · `grind` 12f · `bv_decide` 9f (R) | **Zero** | **High** to port into Rust — **should live in Heather**, not `elab-v2-arena`! | **Low** once external/Heather proof producer emits K1 terms | **REDESIGN** | Do **not** reimplement `hgrind`/`cutsat`/`bv_decide` inside Rust `elab-v2-arena`. Keep the tactic host protocol thin so external/Heather-compiled proof producers emit plain K1 wire terms checked by `k1-arena`. |
| `induct` / `invert` / `cases` / `suffices` / `require` stmts | `induct` 28f · `invert` 14f · `require` 2f · `suffices` 1f (L) | **Low–Med** (`Induction`, `Invert`, `Cases`, `Suffices`, `Require`) | **Med** — duplicates `match` / `let` / `by { ... }` with tactic-specific scoping rules | **Med** | **DROP** (or move into `by { ... }`) | `cases`/`induct`/`invert` belong inside `by { ... }` (if at all) — not as top-level expression/statement syntax! `suffices` (1 file!) and `require` (2 files!) are trivial `let h: P = by { ... };` rewrites. |

### E. Summary Scorecard (Settled 2026-12-20)

- **KEEP (core + high-value ergonomics):** `fn`/`theorem`/`axiom`/`inductive`/`coinductive`/`mutual`, `def` (0-param `fn` alias), `struct` (with **full dependent defaults** via `defaults.rs`), `namespace`, `pub` + opaque `interface` boundary, Option C `List<Nat>`/`fn f<A>`, `{x: T}` implicits, `fn f(a, b: Nat)`, named/reordered args, `=`/`:=`, `∑`/`∏` sugar, `if let` sugar, `mut`/`var`/`for` (`block.rs` 229 LOC), total `while ... decreasing m`, `by calc` / expr `calc`, zero-trust `omega`/`linarith`/`rw`/`simp`/`nat_ring`.
- **SIMPLIFY (cut special cases, preserve beauty):** `record` → `struct`, `extends` → explicit embedded field + dot projection, `section` → optional visible named `section`/`context` expanded onto decls, `import` without `hiding`/`for tactics`, `∃` → `Sigma`/`Exists`, `a[i]` & `'c'` sugar, `>>` renamed/dropped for generic clarity, `match <-` as parser sugar for `let <-; match`.
- **REDESIGN (same or greater power, cleaner architecture):**
  - **Shared immutable registries** ([k1-registry-snapshot-design.md](k1-registry-snapshot-design.md)): competent `class`/`instance`, `designation` linked to class methods, and declarative import-scoped `register` (no dragged lists, key-hashed invalidation).
  - **Expression-position tactics** ([k1-expr-tactics-design.md](k1-expr-tactics-design.md)): no separate Lean-style tactic mode; `by` optional.
  - **`decreases` → `Acc` lowering** ([k1-decreases-acc-design.md](k1-decreases-acc-design.md)): zero new kernel rules, auto `f_eq` lemma, no `fuel` pollution.
  - **`generate`/`derive`:** typed `k1-arena` term builders cached under target type hash (replaces `format! → parse → re-elab`).
  - **`owned fn` / `&mut` / `runtime fn`:** separate sibling **`heather-owned` crate** generating a `Compile` instance + K1-checked equivalence proof.
  - **`cs_grind`/`grind`/`bv_decide`:** external/Heather proof producers emitting checked K1 wire terms.
- **DROP from K1 core/elab:** `spec`, `evidence`, `generalizing`, `$` quotation splices, `datarepr` (1f), unbounded bare `while`, text-re-parsing `generate`, `?` holes, `induct`/`invert`/`suffices`/`require` as standalone statement syntax.

---

## 3. Companion Design Specs

1. **[k1-registry-snapshot-design.md](k1-registry-snapshot-design.md)** — Shared immutable, content-hashed `instance` + `designation` + `register` snapshots in `K1DB` and `elab-v2-arena`.
2. **[k1-expr-tactics-design.md](k1-expr-tactics-design.md)** — Tactics as ordinary expression-position term producers (removing Lean's mode split).
3. **[k1-decreases-acc-design.md](k1-decreases-acc-design.md)** — Local `decreases` → standard K1 `Acc` lowering + automatic `f_eq` unfolding lemma (plus `while cond decreasing m`).

---

## 4. Separate Crates: `heather-owned`, Typed `generate`, and C99 Codegen

### `heather-owned` (flagship native-code frontend)
Conceptually, `owned fn f(...)` defines a pure K1 function `f` **plus** synthesizes a `Compile(f, obj)` instance with a K1-checked equivalence proof linking the System V machine code back to `f`. Keeping it in a sibling crate beside `k1-codegen` keeps `elab-v2-arena` small and fast for math/proofs while giving native code first-class ergonomics:
- Consumes checked pure K1 decls + `∥P∥` (`Squash`) erased proof preconditions + `&mut`/slice/layout annotations.
- Performs borrow/alias checking, SoA flattening, stack-array sizing, and ABI lowering.
- Emits System V `.o` (or C99) and a K1-checked `EndToEnd` certificate verified by `k1-arena`.

### Typed `generate` / `derive`
Keeps the concise `generate decidable(Rat::Lt);` / `generate decidable_eq(BVExpr);` / `generate ext(Utf8);` surface, implemented as direct typed `k1-arena` declaration builders (no text formatting, no re-parsing, deterministic `K1DB` caching keyed by target type hash).

### `k1-codegen`: Strict Freestanding C99 vs Opt-In Call-by-Need GC

`k1-codegen` currently has two distinct C99 backends (both zero-external-dep, freestanding):

- **Strict, no-GC C99 (`c99.rs`, `c99/exports.rs`, `c99/fast.rs`)** — what `heather-k1 build --obj` emits for **drop-in `.o` replacement**. Uses `AbiType::U64Slice` + zero-box scalar fast paths (`~2.15 ns` vs `43.2 µs` boxed, `~20,000×`), self-tail-call → C99 loop, and `CoIndDecl` thunks/vtables. No heap collector, predictable latency, System V C ABI.
- **Opt-in call-by-need + copying GC (`lazy/`)** — built specifically to run heavy recursive/lazy K1 programs like the **full `208`-decl K1-in-K1 self-checker (`selfcheck/`)** inside a standalone static x86-64 ELF (`nm -u` empty, no libc, caller-supplied 128 MiB semispace buffer, `3.45 s` / `112.5 MiB` RSS locally — faster than Rust lazy eval!).

They serve different goals and should stay cleanly separated: **strict unboxed C99** for drop-in `.o` / verified systems code (paired with `heather-owned`), and **opt-in `lazy/`** for bootstrapping / running pure proof checkers and compilers in freestanding binaries without rewriting them into manual CPS/arena style first.
