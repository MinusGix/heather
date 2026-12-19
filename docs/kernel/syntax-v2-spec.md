# `syntax-v2` Zig-Like Parser & Typed AST Spec (v0, revisable)

Status: **working draft (2026-12-19)**. Companion to [minimal-core-redesign.md](minimal-core-redesign.md).
Crate target: `crates/syntax-v2`.

> **Design rule:** Every top-level declaration and most statements should parse **independently, linearly, with zero backtracking and zero semantic state**. Keep the `parse_file` / `parse_decl` boundary clean and flat-AST-friendly so a future **Heather-in-Heather** rewrite can drop in any verified parsing methodology (incremental, table-driven, combinator, Earley/GLR, etc.) without touching the elaborator.

---

## 1. Hard Simplifications vs. Old `crates/syntax`

These are deliberate cuts that kill `parser.rs`'s 12.7k LOC, `spec_failed` packrat backtracking, `tight()`, and `roles.rs`:

1. **Zero backtracking on generics:**
   - **Types and terms use ordinary parenthesized/named arguments (no `<...>` generic brackets):** type formers are `Vec(T)`, polymorphic calls pass implicit args either inferred or explicitly via named args / `@f(T, x)`, and explicit universe instantiation uses `f.[u, v]`. Zero `<`/`>` vs comparison ambiguity anywhere in the language.
   - Immediately kills: `spec_failed` packrat memo, 5-flag memo key, `SITE_TY_NAMED`, `SITE_EXPR_TYARGS`, `SITE_TY_VEC`, `tight()` whitespace checks, lexer's context-sensitive `>>` hack, and `roles.rs` (684 LOC)!
2. **Whitespace-insensitive tokenization:**
   - No `span.end == span.start` rules for `<`, `?(`, or compound assigns.
   - `>>` is always two `>` tokens (or shift is spelled explicitly / handled by Pratt parser consuming two `>`s).
   - `?name` is just `?` followed by `Ident` (or keep single-token only if unambiguous; never depend on preceding char).
3. **One unified `Expr` grammar for both types and terms (Pratt parser):**
   - Deletes `expr_as_ty` (`parser.rs:943`), `expression_as_type` (`surface.rs:141`), `condition_connective`/`rebuild_connective` (`surface.rs:252`), and the 6 stacked expression/type rungs.
   - Single precedence table covering `→` / `->`, `↔`, `∨`, `∧`, `= / != / < / <= / > / >=`, `+ / -`, `* / / / %`, unary, application, `.field` projection.
4. **No unbounded forward scans:**
   - Drop `on_names_ahead` / `names_in_enclosing_ons`! Binding syntax is always **locally decidable** at the opening token (e.g., `if let h = cond { ... }` or `if (cond) |h| { ... }` Zig-style!).
5. **Real keywords & uniform tactic/statement heads:**
   - Small, explicit keyword set (`fn`, `theorem`, `axiom`, `inductive`, `coinductive`, `let`, `const`, `var`, `match`, `if`, `else`, `return`, `for`, `while`, `by`, `import`, `pub`, `mut`, `where`, `mutual`, `struct`, `corec`).
   - Tactic invocations are uniform expressions/statements (`by { ... }` or `tactic arg1 arg2;` — no 12-way `at_induct`/`at_invert`/`at_cases`/`at_suffices` lookahead zoo).
6. **ZERO `\0`-prefixed sentinel strings and ZERO embedded lowering:**
   - Every construct is a real typed AST node (`Expr`, `Stmt`, `Decl`).
   - No `imperative.rs` lowering inside `parser.rs`, no `try_lower.rs` CPS inside `parser.rs`, no `loop_measure.rs` abstract interpretation in `crates/syntax-v2`, no `section`/`assuming` source splicing inside the parser.
   - Any surface sugar (loops, `?` propagation, `calc`, `section`) lives in a **separate optional desugar pass** *after* parsing (or directly in `elab-v2` / tactics).

---

## 2. Draft Top-Level & Expression Grammar (LL(1) + Pratt)

Each declaration starts with a keyword and ends with a balanced `{ ... }` or `;` — making **line/decl-independent parsing** and **error recovery** (sync to next top-level keyword) trivial, and making parallel parsing over millions of lines trivial (mathlib × 100!).

```text
File     := Import* Decl*
Import   := 'import' Path ';'

Decl     := 'pub'? (FnDecl | ThmDecl | AxiomDecl | IndDecl | CoIndDecl | MutualDecl)
FnDecl   := 'fn' Ident Univs? Params '->' Expr Block
ThmDecl  := 'theorem' Ident Univs? Params ':' Expr ('=' Expr ';' | Block)
AxiomDecl:= 'axiom' Ident Univs? Params ':' Expr ';'
IndDecl  := 'inductive' Ident Univs? Params (':' Expr)? '{' Ctor* '}'
CoIndDecl:= 'coinductive' Ident Univs? Params (':' Expr)? '{' Field* '}'
MutualDecl := 'mutual' '{' IndDecl+ '}'

Univs    := '.[' Ident (',' Ident)* ']'      // optional decl-level universe params
Params   := '(' (Param (',' Param)* ','?)? ')'
Param    := ('implicit' | 'inst' | 'mut')? Ident ':' Expr
Ctor     := Ident Params? (':' Expr)? (',' | ';')?
Field    := Ident ':' Expr (',' | ';')?
```
*(Exact surface tokens like `.{...}` vs `.[...]`, `{x: A}` vs `implicit x: A`, `[x: C]` vs `inst x: C` are **revisable** — keep them unambiguous at the very first token!)*

**Expressions (single Pratt parser):**
- Atoms: `Ident`, `Path` (`a::b::c`), `NatLit`, `StrLit`, `Hole` (`_`), `NamedHole` (`?name`), `Sort(l?)`, `Parenthesized` (`(e)` or tuple `(a, b)`), `Fn` / `Lam` (`|x: T| body` or `fn (x: T) => body`), `Match` (`match scrut { pat => body, ... }`), `If` (`if cond { a } else { b }`, optional Zig-style capture `|h|`), `Corec` (`corec S init { field => body, ... }`), `Block` (`{ stmt* expr? }`), `By` (`by { ... }`).
- Postfix (left-to-right, no whitespace rules):
  - Call: `e(arg, ...)` (supports named args `name = e`, explicit universe instantiation `e.[u, v]`)
  - Projection: `e.field` or `e.0` / `e.1`
  - Try/propagate (AST node only — desugared later): `e?`
- Infix: one small table (`->`, `↔`, `||`/`∨`, `&&`/`∧`, `==`/`!=`/`<`/`<=`/`>`/`>=`, `+`/`-`, `*`/`/`/`%`).

---

## 3. Arena-Ready Representation & Verification Targets

- Store tokens and AST nodes in **flat `Vec`s indexed by `u32` IDs** (`TokId`, `ExprId`, `DeclId`) with byte-range `Span { start: u32, end: u32 }`. (Tiny memory footprint, cache-friendly at mathlib × 100 scale, trivial to serialize and trivial to mirror in Heather-in-Heather.)
- No `HashSet`, no packrat table, no heap-allocated `String` clones per ident (intern strings into a `StringInterner` / `SymId(u32)` or slice directly into `&str` source!).
- **Hard budget for v0:** **≤ 2,500 LOC** total (lexer + parser + AST + interner + tests).
- **Mandatory tests:**
  - Deeply nested type/expr combinations (`List(List(List(...)))`, `f(a < b, c > d)`, `g(x) == h(y)`) parse in **linear time**.
  - Error recovery: one broken decl doesn't poison subsequent decls.
  - Round-trip property: every node has valid non-inverted spans; zero `\0` characters in AST identifiers.
  - Benchmark note: measure parse throughput (MB/s or lines/ms) on synthetic large files.
