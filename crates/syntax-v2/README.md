# Heather syntax v2

`parse_file(&str) -> Ast` retains complete roots and reports diagnostics in
source order. `parse_decl(&str) -> Result<Ast, Error>` accepts exactly one
import or declaration. Its offsets start at zero, so add the slice's base
offset for file diagnostics. Each parse owns independent IDs and borrows
source spellings except for generated names described below. Use `roots` for source order since `decls` also
contains mutual and namespace members.

Use `format_source(&str)` for source files. It returns the first syntax error
or a formatted string with `//` comments preserved and arrows written as `→`.
It reads comments from gaps between tokens only during formatting.

`examples/rename.rs` renames declarations across a source tree and every use
of them, by resolving names as the elaborator does. Its header has the rules.

`format_ast(&ast)` prints the surviving roots with four-space indentation,
omitting comments and empty parameter lists. It retains literal spellings,
explicit groups, singleton tuple commas and empty argument lists. Reparse
the output for fresh spans.

```rust
use heather_syntax_v2::{parse_decl, Item, Expr};
let src = "axiom id.[u](implicit T: Sort(u)): T -> T;";
let ast = parse_decl(src).unwrap();
let Item::Axiom(header, ty) = &ast[ast.roots[0]].kind.item else { panic!() };
assert_eq!(ast[header.name.kind], "id");
assert!(matches!(ast[*ty].kind, Expr::Binary(..)));
assert_eq!(&src[ast[*ty].span], "T -> T");
```

## Qualified headers and library checks

In `fn A::B::f(self x: T) -> T { x }`, `Header.name` is still the final
name `f`. The matching `Surface::Qualifier` stores the prefix `[A, B]` in
source order. Match by name span to distinguish declarations with the
same final spelling. `Surface::Receiver` marks `x`. Formatting restores
both the prefix and `self`. Name resolution belongs to the elaborator.

`cargo test -p heather-syntax-v2` parses, formats and round-trips every
promoted `.hthr` file under `lib/`. Run the optional CLI sweep from
the repository root. It uses temporary copies for parse, format, reparse
and `fmt --check` and reports the file and source line counts.

```sh
cargo build --bin heather-k1
python3 crates/syntax-v2/tests/sweep.py --help
python3 crates/syntax-v2/tests/sweep.py
```

## Converted standard-library syntax

The grammar below describes the core forms. The parser also accepts the
following contextual forms in converted files. The existing item and
expression variants carry their children. The sparse `Ast::syntax` table
records distinctions needed by the formatter. Failed declarations roll
back their annotations together with their arena nodes.

| Source | Arena representation |
|---|---|
| `record R { x: T := v }` | `Struct` with a `Record` annotation. Field defaults share the parameter default table, keyed by type expression ID. |
| `codata C { Step(next: C) }` | `Inductive` with a `Codata` annotation and ordinary constructor parameters. |
| `generate decidable(P);` and `datarepr` | An annotated `Axiom` carries the generator and target path. An annotated `Fn` carries a representation target and a call containing the representation, abstraction and constructor mappings. |
| `$x`, `${e}`, `xs[i]`, `&mut T` | Annotated calls to `Splice`, `Index` and `RefMut`. Splices retain their brace choice. |
| `∑ i < n, e`, `∏ i <= n, e` | A call of the path `∑` or `∏` on the bound and a lambda over a natural index. The annotation says whether the bound itself counts. The body includes arithmetic through the next comparison. |
| `\|x\| <= e` | The comparison `<=`, with a call of the path `\|x\|` on its left. |
| `fn pow as ^(x: K, n: Nat)`, `add as +: A → A → A` | The declaration or field, with an `Alias` annotation that ties its name to the symbol. |
| `m + 2` as a pattern | The pattern `Succ(Succ(m))`, whose names have the span of the `+`. |
| `induct`, `if let`, destructuring `let ⟨x, y⟩ <- action;` | `Match` nodes. Induction and monadic binding retain their respective annotations. |
| `C { a, b := x, .. }` as a pattern | The pattern `C(a := a, b := x, ..)`, where the two `a` have the same span. `{ a, .. }` is a tuple with named fields. `Surface::BracedPattern` marks both. |
| `require`, `invert` | Annotated evaluation statements carry the operand. The annotation retains the local names. |
| `class C<A> extends P<A> { op: A → A }` | `Struct` with method types as fields. `Surface::Class` retains parents and optional tags. |
| `instance(n: Nat) C<Fin(n)> { op := f(n) }` | Instance-marked `Fn` named by the `instance` token, with the target as its result and an `AnonCtor` call with named arguments as its body. `requires` adds instance parameters. |
| `section<A>(x: A) { ... }` | `Namespace` with the section token as its name. `Surface::Section` owns the parameters, and `Ast::splice_sections` puts them in front of each member. |
| `namespace N<A>(x: A) { ... }` | The same, under the name `N`. |
| `export import m;`, `export m::{A, B};`, `import m for tactics;` | `Import` with the public flag for exports, the usual selections and a separate tactics annotation. |
| `def n: Nat = 1;` and `designation + at Nat := Nat::add` | `Fn` with expression body. For a designation the name is the operator, the result is the carrier and the body is the target path. |
| `spec fn`, `priv fn`, `evidence theorem`, `register def` | The underlying declaration with modifier and any name qualifier recorded separately. A `decreases` clause retains its expression ID. |
| `match <- action { ... }` | `Match` with a binding annotation. Nested pulls in arguments use a unary call headed by the arrow. |
| `calc { x = y := p, <= z := q }` | A call headed by `:calc` with each step's statement and proof in turn. A step that starts with its relation has the path `:end` as its left end, and so does `_` there. `Surface::Calculation` marks the call. |

The converted test, language and native directories also use generator
calls with positional and named arguments, generator prefixes, record
extensions and patterns, named tuple results, ownership views, ranges,
loop invariants, proof statements and quoted code. Their annotations live
in the non-exhaustive `Surface` table. For example, a generator with
multiple arguments retains a full call in the axiom's expression slot.
A single positional target keeps the original `Generate` representation.

These are syntax and formatting conventions. Typeclass search, section
generalization, tactic registration and termination checking remain the
responsibility of later stages. A consumer that requires core input can
inspect `Ast::syntax` before elaboration.

## Grammar

`list(X)` is a possibly empty comma list. `some(X)` requires at least one
entry. Both allow a trailing comma. Names begin with a Unicode alphabetic
character or underscore and continue with alphanumerics, underscores or
apostrophes. A lone underscore is a hole. Keywords include the literal
words below plus contextual `where`. `have`, `with` and `generalizing` are contextual. Numbers are unsigned decimal, hexadecimal (`0x`), binary (`0b`) or octal
(`0o`), with optional underscores between digits. Width suffixes such as
`u8`, decimal and hexadecimal exponents, and byte literals retain their
spelling. Strings retain their quotes and escapes, with backslash quoting
the next character. Raw line breaks end a malformed string. Whitespace
and `//` line comments separate tokens. Newlines otherwise have no role.

```text
file      = ("import" path ";")* ("pub"? item)*
path      = name ("::" name)*
item      = "inst"? "fn" header "->" expr block
          | "inst"? "theorem" header ":" expr (("=" | ":=") expr ";" | block)
          | "inst"? "axiom" header ":" expr ";"
          | inductive
          | ("struct" | "coinductive") header annotation? "{" (name ":" expr sep?)* "}"
          | "namespace" name "{" ("pub"? item)* "}"
          | "mutual" "{" inductive+ "}"
inductive = "inductive" header annotation? "{" (ctor sep?)* "}"
ctor      = name params? annotation?
header    = path ("." "[" some(name) "]")? ("<" some(name annotation?) ">")? params?
params    = "(" list(param) ")"
param     = ("implicit" | "inst" | "mut")? some(name) ":" expr | "{" some(name) ":" expr "}"
annotation = ":" expr
sep       = "," | ";"

atom      = path | "@" path | number | string | "_" | "?" name
          | "Sort" ("(" expr ")")? | "(" list(expr) ")"
          | "|" (param ",")* (param | some(name)) "|" expr
          | "λ" (name | "_" | params)+ "=>" expr
          | params ("->" | "→") expr
          | params (params | name | "_")* "⊢" expr
          | "[" expr ";" expr "]" | "⟨" list(expr) "⟩"
          | "[" list(expr) "]" | "∥" expr "∥"
          | "if" expr capture? block "else" block
          | "match" expr ("generalizing" "(" some(name) ")")? (annotation | "as" expr)? "{" list(arm) "}"
          | "corec" path expr "{" (name "=>" expr sep?)* "}"
          | block | "by" (block | name ("(" list(expr) ")")?)
capture   = "|" name "|"
arm       = pattern ("with" "(" list(pattern) ")")? "=>" expr
pattern   = "_" | number | path ("(" list(pattern) ")")? | "(" list(pattern) ")"
postfix   = "(" list(arg) ")" | "::"? "<" some(expr) ">"
          | "[" expr "]" | "." (name | number | "[" some(expr) "]") | "?"
arg       = (name ("=" | ":="))? expr

block     = "{" stmt* expr? "}"
stmt      = ("let" | "const" | "var") name annotation? ("=" | ":=") expr ";"
          | "have" name ":" expr ("=" | ":=") expr ";"
          | "return" expr? ";" | expr ("=" expr)? ";"
          | "while" expr ("decreases" expr)? block
          | "for" (expr capture | name "in" expr) block
          | "rw" "(" some(rule) ")" ("in" name)? ";"
          | "apply" expr ";"
          | fill
rule      = "-"? expr
fill      = "?" name annotation? ":=" expr ";"
```

A parenthesized prefix of names and commas with a colon in the first
64 tokens inside the parentheses introduces binders. The parser lowers
`(x, y: T) → U` to `Pi(|x, y: T| U)` and `(x: T) ⊢ e` to `|x: T| e`.
Each omitted lambda type gets its own `_`. Declaration parameters still
require types. A single explicit header parameter can have a `:= expr`
default. `Ast::defaults` pairs its type ID with the default value ID.
The formatter preserves these values. Default insertion at call sites
and interpretation of nondecimal literals are left to downstream tools.

`rw(h); p` is a call of `:rw` on the rules and the rest of the block, and `rw(h) in p;` a `let` of `p` with
a call of `:rw_in`. `apply f(a); rest` is a call of `:apply` on `f(a)` and `rest`, or on named arguments, one
for each fill after it. `f(?h); ?h := p;` puts `p` where `?h` was, as a `Group` whose own span is the
name and whose inside is `p`. `Surface::Goal` and `Surface::Fills` keep how it was written.
A path or generic followed by `{ name: value, ... }` becomes a named
call, except where a declaration expects its member list. The generated
calls for `[T; n]`, `⟨a, b⟩`, `x ++ y` and `x ≈ y` use the heads
`Vec`, `AnonCtor`, `Concat` and `Same` respectively. These names preserve
the syntax for downstream resolution.

`[a, b]` becomes `Cons(a, Cons(b, Nil))`, `[]` becomes `Nil`, and
`∥A∥` becomes `Squash(A)`. Prefix `¬` includes comparisons in its
operand, so `¬a = b ∧ P` means `Not(a == b) && P` in a type.
Generated names refer to the corresponding syntax by span. Their symbol
text gives the canonical spelling used by the formatter.

Expression precedence increases down the table. Binary operators associate
left except for arrows, `^` and `++`. As in the legacy parser, `a + b ++ c + d`
reads as `a + Concat(b, c + d)`. A lambda body consumes a full expression. Use
`(x,)` for a singleton tuple and `(x)` for grouping.

```text
-> →                 right associative
↔
|| ∨
&& ∧
== != ≠ < <= ≤ > >= ≥ ≈
|
⊕
&
<< >>
+ - ++ ⊓ ⊔
* / % ∙
- !                  prefix
^                    right associative
postfix              left to right on an atom
```

In types and goals, `=` has the same precedence as `==`. Use a block
for the theorem body or `:=` for the binding to disambiguate the equality.
The formatter canonicalizes equality to `==`, bindings to `:=` and typed
`have` to `let`. Named call arguments still take precedence inside calls.

Option C recognizes an adjacent `<` after a path (including `@f`), universe application or
projection. It scans up to 128 tokens including the opener for a matching
`>`, balancing nested generics, parentheses, brackets and `⟨…⟩` constructors.
Arguments can include `≈` and `++`. A following name, literal, `Sort`, `_`, `@`,
`-`, `!`, `¬`, `⟨`, `match`, `if`, `corec` or `by` favors comparison.
Thus `a<b>-c` means `(a < b) > (-c)`. The lexer splits `>>`
so `List<Option<Nat>>` nests two applications. Outside a generic close,
the Pratt loop joins adjacent angle tokens for shifts. Shift, bitwise and
power operations use two-argument calls headed by their source symbols.

A following `(` starts a call, as in `a<b>(c)` and `f(a<b, c>(d))` (matching
real multi-parameter nested generic calls like `squash_map<B, C>(squash_map<A, B>(q, f), g)`).
Explicit `::<` bypasses the scan and its limit. Space before `<` forces
comparison, as in `a < b > (c)` and `f(a < b, c > (d))`.

Run `cargo test --release -p heather-syntax-v2 --lib angle_cost -- --ignored --nocapture`
to compare parenthesized types and `::<` (B) against adjacent angles (C).
The same parser is compiled twice with lookahead disabled for B. Each
row reports median lexing and parsing time across ten alternating runs
after two warmups per variant. Source generation and AST destruction are
excluded. Throughput uses decimal MB and each input's actual byte length.

## Elaboration boundary

- A zero-parameter header may omit `()`. Both `fn f -> Nat` and
  `fn f() -> Nat` produce an empty parameter list.
- `match x as |y: Nat| y == y { ... }` stores the optional motive as an
  expression ID between the scrutinee and arms.
- `@f.[u](T, x)` applies universes to the explicit path, then calls it.
  Universe arguments and sort levels are ordinary expression IDs.
- `by { exact(p); }` holds an ordinary block. Captures, patterns, assignments,
  loops, propagation and corecursion retain their source structure.
- The parser leaves binding, level validation, assignment targets, pattern
  names and type checking to the caller. An identifier in a pattern can
  denote a constructor or a binder.
- Spans are half-open UTF-8 byte ranges. Sources must fit in a u32.
  Calls, operators, levels and parentheses use an explicit stack. Other
  recursive forms share a budget of 112 active frames including namespaces,
  expressions, blocks and patterns. Recursive prefix parsing costs an extra
  frame. Compact binds reserve space for the typed continuation they print.
  Crossing the limit produces a recoverable diagnostic.
- A bad declaration loses its nodes. Its tokens and any interned spellings
  remain. File-level recovery resumes at the next declaration keyword.
  Namespace recovery skips braces belonging to a failed item. If no closing
  brace remains, the next declaration stays inside the open namespace.
