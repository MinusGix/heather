# Area 1: Language

- **Before:** `legacy-final-2026-12` (`c2f4c5bd9c2843968b07a53b431d6c911b559959`)
- **After:** `origin/master` (`39bdada8724676dc062f6c8f508e2fd1701de959`; note `origin/claude/build-notation` merged later at `29607b3c5`, noted on `L-02`)
- **Ledger coverage:** 112 / 112 files (`147,306` lines, 0 unread)
- **Opponent pass:** 29 Class A/C/E findings challenged (`L-01..L-15, L-17..L-26, L-28, L-30..L-32`); **0 removed**, **6 reclassified** (`L-01`: A → C; `L-09`: A → D; `L-10`: E/A → E; `L-12`: A → B; `L-17`: A → C; `L-25`: A → E+A), **23 confirmed** with exact line corrections and exact 73-variant `Surface` census (`13` consumed, `11` formatter-only hints whose AST works, `49` truly dead).

---

## Findings

### L-01 — Width-suffixed numerals (`42u64`), float/scaled literals (`0.5`, `0x1.8p3`), and `CharLiteral`/`StringLiteral` classes missing
- **Class:** C (opponent pass reclassified A → C: carrier-directed word numerals `42 : u64` via `Operator::Literal` and hardcoded char/string/byte literals in `text.rs:1-123` DO work; width suffixes, float literals, and custom literal classes fail)
- **Area:** 1 (Language)
- **What you could do before:** `crates/syntax/src/ast.rs:1170-1197`, `crates/elab/src/literals.rs:48-55` accepted `0u8`, `42u64` (`lib/_tests/lang/ownership/owned_fresh_tests.hthr:127`), `0.5`/`0x1.8p3` (`lib/_tests/std/num/float/literal_tests.hthr:16`), and `CharLiteral`/`StringLiteral` classes.
- **What happens today:** `crates/syntax-v2/src/lex.rs:133-171` lexes suffixed and scaled numbers as `Kind::Nat`; `crates/elab-v2-arena/src/lib.rs:152-162` (`literal()`) rejects them with `"bad natural"`. `text.rs:43-52` hardcodes `Char`/`String`/`BitVec(8)`/`List<BitVec(8)>`.
  - Searches: (1) `SuffixedNum` → 0 hits; (2) `ScaledLit|DecimalLiteral|HexLiteral` → 0 hits; (3) `CharLiteral|StringLiteral` → 0 hits.
- **Who used it:** `25` legacy `lib/` files (`SuffixedNum`), `2` files (`ScaledLit`).
- **Why it matters:** Blocks ergonomic float literal syntax for `std/float`/P3109 and explicit-width word literals.
- **How to get it back:** Rebuild suffix/float literal elaboration in `elab-v2-arena/src/{lib,operators,text}.rs` (size: small–medium).
- **How sure:** Certain.

### L-02 — Math & bitwise notation: `^` flipped to XOR on `39bdada87`; `⊕`, `⁻¹`, `∑`/`∏`, numerals `≥ 2` on Class F branches; `~`, `∙`/`⊓`/`⊔` uncovered
- **Class:** F (`origin/claude/build-notation` merged post-baseline at `29607b3c5` restores `^` power, `⊕` XOR, `∑`/`∏`, `|x| <= e`, `m + 1` pattern, numerals `≥ 2`; `origin/claude/design-division` prototypes `x⁻¹`, `x / y`) + A (`~` complement, `∙`, `⊓`, `⊔`, negative `^` exponents have no branch or drop decision)
- **Area:** 1 (Language)
- **What you could do before:** `crates/syntax/src/lexer.rs:84-169`, `crates/elab/src/dispatch/operator.rs` supported `^` power (`x ^ (-1) ≈ x⁻¹` in `creal_tests.hthr:108`), `⊕` XOR, `~x` complement (`runtime_tests.hthr:180,197`), `∑`/`∏` (`big_operator_tests.hthr:13`), `∙`, `⊓`, `⊔` (`lattice_tests.hthr:107`).
- **What happens today (at `39bdada87`):** `crates/elab-v2-arena/src/operators.rs:16` + `linked.rs:15` wire `^` to `Operator::Bits::differ` (**XOR**, flipping its legacy meaning); `⊕`, `~`, `⁻¹`, `∙`, `⊓`, `⊔` parse as bare paths and fail; `∑`/`∏` push dead `Surface::Range`; `declared.rs:288-296` only allows `0`/`1`.
  - Searches: (1) `OPlus|⊕` → `syntax-v2` only; (2) `SupInverse|⁻¹` → `syntax-v2` only; (3) `Surface::Range|BigSum|BigProd` → `syntax-v2` only.
- **Who used it:** `13` (`∑`/`∏`), `12` (`^`), `11` (`⁻¹`), `8` (`∙`), `6` (`⊕`), `5` (`~`), `5` (`⊓`/`⊔`).
- **Why it matters:** `^` flipping meaning between XOR and power breaks reader expectations; `~`, `∙`, `⊓`, `⊔` remain missing even after `build-notation` and `design-division`.
- **How to get it back:** Land `design-division` (`build-notation` already landed post-`39bdada87`); wire `~` and `∙`/`⊓`/`⊔` in `operators.rs`/`declared.rs` (size: small).
- **How sure:** Certain.

### L-03 — Postfix `?` Result/Option propagation (`e?`) and checked calls (`f?(args)`) missing
- **Class:** A
- **Area:** 1 (Language)
- **What you could do before:** `crates/syntax/src/try_lower.rs:1-85` lowered `let x = small(a)?;` (`branch_equations_tests.hthr:127`) and `xs.at?(i)` (`checked_call_tests.hthr:21`).
- **What happens today:** `crates/syntax-v2/src/parser.rs:1900-1904` parses `e?` into `Expr::Try(lhs)` (and `f?(args)` into `Call(Try(f), args)`), and `crates/elab-v2-arena/src/lib.rs:1910` hits `_ => Err("unsupported expression")`.
  - Searches: (1) `Expr::Try|X::Try` → `syntax-v2` + `condition.rs:77` visitor only; (2) `Option::checked` → 0 hits; (3) `elab_checked|checked-call` → 0 hits.
- **Who used it:** `8` files (`e?`), `1` file (`f?(args)`).
- **Why it matters:** Error propagation is essential for compilers, parsers, and tooling written in Heather.
- **How to get it back:** Lower `Expr::Try` in `syntax-v2` / `elab-v2-arena` reusing `lifts` (size: small).
- **How sure:** Certain.

### L-04 — Shortest-path casts (`↑e` and `cast<B>(e)`) missing
- **Class:** A
- **Area:** 1 (Language)
- **What you could do before:** `crates/elab/src/dispatch/cast.rs:1-120` ran BFS over `morphism::Cast<A, B>` instances for `↑e` (`program_tests.hthr:7`) and `cast<B>(e)` (`morphism_tests.hthr:21`).
- **What happens today:** `crates/syntax-v2/src/parser.rs:1471-1474` lowers `↑e` to `Call(Path("↑"), [e])` → `unknown name \`↑\``; `cast<B>(e)` absent.
  - Searches: (1) `UpArrow|↑` → `syntax-v2` only; (2) `morphism::Cast|cast_edges|cast_path` → 0 hits; (3) `Frame::Pull` → `syntax-v2` only.
- **Who used it:** `8` files (`↑`), `3` files (`cast<B>`).
- **Why it matters:** Needed for ergonomic numeric-tower coercions (`Nat → Int → Rat → CReal`, `u8 → u64`).
- **How to get it back:** Port BFS cast search over `Module.instances` (size: medium).
- **How sure:** Certain.

### L-05 — Anonymous argument slots (`·`, `·₀`) and binary sum injections (`⟨a |⟩`, `⟨| b⟩`) missing
- **Class:** A
- **Area:** 1 (Language)
- **What you could do before:** `crates/syntax/src/ast.rs:23-26,1200-1206` lowered `operation(·, ...)` (`function_ir.hthr:1722`) to lambdas and `⟨a |⟩`/`⟨| b⟩` (`function_ir.hthr:276`) to 2-constructor sum injections.
- **What happens today:** `parser.rs:2061-2065` pushes dead `Surface::DotHole` leaving `·` as plain `Hole(None)`; `parser.rs:1692-1704` pushes dead `Surface::Injection` over `AnonCtor` and `elab-v2-arena/src/nominal.rs:2635-2639` rejects any type with `ctors.len() != 1`.
  - Searches: (1) `ArgSlot|DotHole` → `syntax-v2` only; (2) `Surface::Injection|ANON_CTOR_LEFT` → `syntax-v2` only; (3) `RightInjection` → `syntax-v2` only.
- **Who used it:** `4` files (`·`), `1` file (`⟨a |⟩`).
- **Why it matters:** Sum injection `⟨a |⟩`/`⟨| b⟩` is a ~30-line fix in `nominal.rs::anonymous`.
- **How to get it back:** Port `Surface::Injection` (small); rebuild or leave `·` (small–medium).
- **How sure:** Certain.

### L-06 — Slice/window expressions (`xs[lo..hi]`, `xs[lo..]`, `xs[..hi]`, `xs[..]`) missing
- **Class:** A
- **Area:** 1 (Language)
- **What you could do before:** `crates/syntax/src/ast.rs:1726-1731`, `imperative.rs:171-180` elaborated `a[0..2]` (`owned_customers_tests.hthr:163`) and slice assignment.
- **What happens today:** `parser.rs:1375-1381,1940-1963` emits `Call("..", ...)` + dead `Surface::OpenRange` → `unknown name \`..\``.
  - Searches: (1) `OpenRange|Frame::Slice` → `syntax-v2` only; (2) `put_window` → 0 hits; (3) `window` in `elab-v2-arena` → 2 unrelated hits.
- **Who used it:** `9` legacy `lib/` files.
- **Why it matters:** Needed for zero-copy buffer slicing in systems/native code.
- **How to get it back:** Wire `..` slice indexing in `operators.rs` + `block.rs` (size: small).
- **How sure:** Certain.

### L-07 — Empty proof block `{}` auto-refl (`AutoRefl`) missing
- **Class:** A
- **Area:** 1 (Language)
- **What you could do before:** `crates/elab/src/inference.rs:1998-2003` elaborated `{}` as `Refl()` when checking an equality (`lib/std/core/logic.hthr:288`).
- **What happens today:** `crates/elab-v2-arena/src/block.rs:97-101` always elaborates empty blocks as `Triv(0) : Unit(0)`.
  - Searches: (1) `AutoRefl` → 0 hits; (2) `empty.*block.*refl` → 0 hits; (3) direct read of `block.rs:97-101`.
- **Who used it:** `9` legacy `lib/` files (`4` non-test).
- **Why it matters:** Minor proof convenience; trivial to restore or formally drop.
- **How to get it back:** Port (~10 LOC in `block.rs:97`) or leave.
- **How sure:** Certain.

### L-08 — Collection literals `[a, b]` hardcoded to `List` (no `CollectionLiteral` protocol, `[a] ++ xs` open)
- **Class:** C (partly there: works for `List`, lost generic collection literals)
- **Area:** 1 (Language)
- **What you could do before:** `crates/elab/src/prelude.hthr:20-26` resolved `[a, b]` by expected type for `List`, `[T; n]`, or `CollectionLiteral<C>(n)`.
- **What happens today:** `crates/syntax-v2/src/parser.rs:2003-2031` unconditionally desugars `[a, b]` to `Cons`/`Nil`; `[a] ++ xs` is open in `docs/library/surface-plan.md:62`.
  - Searches: (1) `CollectionLit` → 0 hits; (2) `CollectionLiteral` → 0 hits; (3) direct read of `parser.rs:2003-2031`.
- **Who used it:** Universal for `List`; `69` files used `[T; n]`.
- **Why it matters:** Prevents using `[a, b]` for vectors/arrays or custom collections.
- **How to get it back:** Dispatch collection literals via expected type in `operators.rs` (size: small).
- **How sure:** Certain.

### L-09 — Primitive `[T; n]` vectors and `Fin(n)` retired from kernel on purpose
- **Class:** D (opponent pass reclassified A → D: `docs/kernel/minimal-core-redesign.md:69-70` — *"`Vec`/`Fin`/`DVec`/`Wf`/`IWf` can retire as kernel formers"* — and `:156-157` — *"Keep `Vec`/`Fin`/`Wf`/`IWf`/`W` **out** of `K1`"*)
- **Area:** 1 (Language)
- **What you could do before:** Kernel-primitive `[T; n]` (`69` files) and `Fin(n)` (`56` files) plus `elab/src/vec.rs` (1,438L).
- **What happens today:** `crates/elab-v2-arena/src/primitive.rs:118` requires a library `Vec` in scope (`"define Vec in scope to use [T; n]"`).
- **Why it matters:** Intentional kernel simplification; library `Vec`/`Fin` as nominal indexed inductives replaces them cleanly.
- **How to get it back:** Leave out of kernel; define library `Vec`/`Fin` in `lib/std/data/`.
- **How sure:** Certain.

### L-10 — Named (`C(f := p)`), rest (`C(a, ..)`), and list (`[a, b, ..rest]`) patterns silently miselaborate
- **Class:** E (opponent pass tightened to strict E: silent misbinding bug verified line by line)
- **Area:** 1 (Language)
- **What you could do before:** `crates/syntax/src/ast.rs:1066-1137`, `crates/elab/src/patterns.rs` matched `Rect(h := x, w := y)` by field name (`record_pattern_tests.hthr:38`), `Region { cap, .. }` (`record_extends_tests.hthr:51`), and `[a, b, ..rest]` (`list_pattern_tests.hthr:10`).
- **What happens today:**
  1. `crates/syntax-v2/src/parser.rs:2260-2266` records `Surface::NamedPattern(pat, name)` (0 consumers in `elab-v2-arena`) and emits raw `pat` positionally; `elab-v2-arena/src/nominal.rs:2389,2407-2430` iterates `ps.iter().enumerate()` — **silently compiling `Rect(h := x, w := y)` and swapping `x` and `y`!**
  2. `parser.rs:2267-2273` lowers `..` to a single `Pattern::Wild` + dead `Surface::RestPattern` (silently matching 1 field or failing arity for 2+).
  3. `parser.rs:2295-2312` lowers `[a, b, ..rest]` to `Pattern::Tuple(items)` + dead `Surface::ListPattern`, dropping `tail`.
  - Searches: (1) `NamedPattern|RestPattern|ListPattern` → `syntax-v2` only; (2) `pattern_field` → `syntax-v2` only; (3) `expand_rest|has_named` → 0 hits.
- **Who used it:** `30` legacy `lib/` files (`28` non-test) named patterns; `2` braced/rest; `1` list pattern.
- **Why it matters:** Silent positional misbinding of named struct/constructor patterns is a high-severity correctness trap.
- **How to get it back:** Reorder/expand `Surface::NamedPattern` and `Surface::RestPattern` in `nominal.rs::specialized_branch` and desugar `ListPattern` in `parser.rs` (size: small–medium).
- **How sure:** Certain.

### L-11 — Record destructuring `let { a, b } := e;` and `let { a, b } <- e;` silently drop all bindings
- **Class:** E (silent wrong behavior verified line by line)
- **Area:** 1 (Language)
- **What you could do before:** `crates/syntax/src/ast.rs:761-775`, `crates/elab/src/statements.rs` destructured records (`lib/std/data/bounded_list.hthr:75`).
- **What happens today:** `crates/syntax-v2/src/parser.rs:2538-2567` pushes dead `Surface::{RecordBind, RecordPattern}` (0 consumers) and lowers both `let { a, b } := e;` and `let { a, b } <- e;` to `Stmt::Eval(value)`, which `block.rs:167` evaluates and discards — bound names silently vanish. (Positional `let (a, b) := e;` and `let ⟨a, b⟩ := e;` work.)
  - Searches: (1) `LetRecord|RecordBind|RecordPattern` → `syntax-v2` only; (2) `destructure` → `parser.rs` `(` and `⟨` only; (3) direct read of `parser.rs:2538-2567` and `block.rs:167`.
- **Who used it:** `6` legacy `lib/` files (`1` non-test).
- **Why it matters:** Silently dropping bindings is a dangerous frontend bug; desugaring to `let #r := e; let a := #r.a;` is tiny.
- **How to get it back:** Desugar in `parser.rs` or `block.rs` (size: small, ~40 LOC).
- **How sure:** Certain.

### L-12 — Match equation convoy `match h: e { ... }` missing
- **Class:** B (opponent pass reclassified A → B: tracked as open K1 issue `issues/match-arm-equation-k1.md` and listed in `docs/native/compiler-design.md:166`)
- **Area:** 1 (Language)
- **What you could do before:** `crates/syntax/src/ast.rs:1668-1673`, `crates/elab/src/matching.rs` bound `h : e = C(x)` in every arm of `match h: e { ... }` (`lib/c0/c0_asm.hthr:159`).
- **What happens today:** `crates/syntax-v2/src/parser.rs:2143-2158` misparses `match h: e { ... }` without `as motive` (treating `h` as scrutinee and `: e` as motive → `unknown name h`), and with `as motive` pushes dead `Surface::EquationMatch` (0 consumers).
  - Searches: (1) `EquationMatch|eqbind` → `syntax-v2` only; (2) `MatchForm::Split` → 0 hits; (3) direct read of `parser.rs:2143-2158`.
- **Who used it:** **`386` legacy `lib/` files (`323` non-test)** — the #1 most-used lost non-tactic language feature.
- **Why it matters:** Every case split on a non-variable expression needs `h : e = C(x)` in its arms; without it, authors write verbose manual convoy lambdas.
- **How to get it back:** Port `match h: e` parsing and convoy lowering in `syntax-v2/src/parser.rs:2143` + `elab-v2-arena/src/nominal.rs::split` (size: small–medium, ~150 LOC).
- **How sure:** Certain.

### L-13 — Dual hypothesis readings in match arms (`readings.rs`) partial
- **Class:** C (partly there)
- **Area:** 1 (Language)
- **What you could do before:** `crates/elab/src/readings.rs` (476L) preserved both refined `w: P(C(x̄))` and unrefined `w: P(e)` readings for dependent outer hypotheses in match arms.
- **What happens today:** `crates/elab-v2-arena/src/nominal.rs:1282-1290` auto-generalizes only `self.facts` (conditions from `if`/loops/`decreases`), not arbitrary outer `h: P(x)` hypotheses unless explicitly listed in `generalizing (h)`. `standing()` (`nominal.rs:2195-2217`) only tracks refined constructor shapes of previously split scrutinees.
  - Searches: (1) `arm_readings|dual_reading` → 0 hits; (2) direct read of `nominal.rs:1282-1290,2195-2217`.
- **Who used it:** Implicitly used across dependent-match proofs in `lib/std/` and `lib/c0/`.
- **Why it matters:** Dependent match proofs require more manual `generalizing (h)` annotations.
- **How to get it back:** Port outer-hypothesis auto-generalization in `nominal.rs::cases` (size: small) or keep explicit `generalizing`.
- **How sure:** Likely (reproducer logged in `to-run.md`).

### L-14 — Named goal holes (`?name`), `on ?name := expr;`, `on _: P := expr;`, and `all_goals { ... }` missing
- **Class:** F (`origin/claude/design-goals` addresses `issues/k1-open-goals.md`, though `docs/language/working-on-goals-design.md:19-22` explicitly proposes NOT restoring `on ?name := e;`, `give`, `all_goals`, or `split_all`, pending Minus's sign-off)
- **Area:** 1 (Language)
- **What you could do before:** `crates/syntax/src/ast.rs:744-797,1636-1639` supported `on ?dec1 := ...` (`decreases_nontail_tests.hthr:20`) and `all_goals { ... }` (`stream_filter.hthr:198`).
- **What happens today:** `elab-v2-arena/src/lib.rs:1463` errors immediately on `X::Hole(name)`; `Surface::{Obligations, ObligationType, QuestionHole, AllGoals}` are dead. Tracked open in `docs/library/surface-plan.md:77`.
  - Searches: (1) `Obligations|ObligationType|QuestionHole` → `syntax-v2` only; (2) `OnStmt|OnTarget` → 0 hits; (3) `all_goals` → `syntax-v2` only.
- **Who used it:** `36` files (`on ?name`/`on _: P`/`on decreasing`), `14` files (`all_goals`).
- **Why it matters:** Cross-ref T-01/T-02; settles how multi-goal proofs are written in K1.
- **How to get it back:** Finalize `origin/claude/design-goals` with Minus.
- **How sure:** Certain.

### L-15 — Scoped proof worlds (`within W { ... }`, `within W for x { ... }`) missing
- **Class:** A
- **Area:** 1 (Language)
- **What you could do before:** `crates/syntax/src/within.rs` (723L) lowered `within Squash { ... }`, `within Dne { ... }`, and `within Eventually for n { ... }` (`dependent_record_match_tests.hthr:114`).
- **What happens today:** `parser.rs:1304-1311` pushes dead `Surface::Within*` and emits `Call("Within", ...)` → `unknown name`. No drop decision.
  - Searches: (1) `Surface::Within|WithinFor|WithinUntyped` → `syntax-v2` only; (2) `__within` → 0 hits; (3) `proof world` → 0 hits in `crates/`.
- **Who used it:** **`51` legacy `lib/` files**.
- **Why it matters:** `within Squash` eliminates nested `ElimSquash` CPS lambdas across proof libraries.
- **How to get it back:** Port monadic `within` desugaring (size: small–medium, ~100 LOC).
- **How sure:** Certain.

### L-16 — Standalone proof statements (`induct`, `cases`, `invert`, `suffices`, `require`) dropped on purpose
- **Class:** D (`docs/kernel/k1-language-cut-list.md:80`: `` `induct` / `invert` / `cases` / `suffices` / `require` stmts ... | DROP (or move into by { ... }) ``)
- **Area:** 1 (Language)
- **What you could do before:** `crates/syntax/src/ast.rs:1289-1350` (`induct` 26f, `cases` 15f, `invert` 8f, `require` 2f, `suffices` 1f).
- **What happens today:** Parsed into dead `Surface::{Induction, Cases, Invert, Suffices, Require}` (producing bogus `Stmt::Eval`/`Call` stubs instead of clean refusals — see `L-32`).
- **Why it matters:** Intentionally dropped; should be refused loudly rather than silently misparsed.
- **How to get it back:** Leave dropped per decision; add refusal in `L-32`.
- **How sure:** Certain.

### L-17 — `subst(h, e)` missing; `known` largely replaced by `scope.rs` proofs-from-scope
- **Class:** C (opponent pass reclassified A → C: `crates/elab-v2-arena/src/scope.rs:1-621` + `docs/language/proofs-from-scope-design.md` replaces much of `known` for omitted call arguments, while standalone `known` and `subst(h, e)` are missing; `origin/claude/design-goals` adds `rw(h) in p;`)
- **Area:** 1 (Language)
- **What you could do before:** `crates/elab/src/subst_local.rs` (792L) and `known_guards.rs` (261L) provided `subst(h, refl)` (`pattern_variable_tests.hthr:15`) and `{ known }` (`known_guard_tests.hthr:20`).
- **What happens today:** Neither `"subst"` nor `"known"` exists in `elab-v2-arena`.
  - Searches: (1) `subst_local|known_guards` → 0 hits; (2) `"subst"|"known"` → 0 hits in `elab-v2-arena`; (3) `scope.rs` handles omitted call proof args only.
- **Who used it:** `19` files (`subst(`), `4` files (`known` in Area 1 tests; `140` files total in `lib/`).
- **Why it matters:** `subst(h, e)` eliminates a local variable across context and goal in one step.
- **How to get it back:** Port `subst` into `elab-v2-arena/src/tactics.rs` (size: small–medium) and land `rw(h) in p;` from `design-goals`.
- **How sure:** Certain.

### L-18 — Class & instance gaps (`instance(n: Nat)`, `out` params, HKT, `fn` methods in `class`/`instance`, `varies`, `:= infer`, `use`/`let instance`)
- **Class:** C (core `class`/`extends`/`<K: Class>`/trie search works well, with specific regressions)
- **Area:** 1 (Language)
- **What you could do before:** `crates/elab/src/traits.rs` (5,299L), `resolve.rs` (3,143L): value-generic `instance(n: Nat)` (`receiver_coincidence_tests.hthr:14`, 28f), `class Store<C, out H, out V>` (4f), `class Monad<M: Type → Type>` (2f), `varies A` (1f), `fn` methods inside `class`/`instance` (1f), `:= infer` (60f).
- **What happens today:**
  1. `instance(n: Nat)` value params parse as `Mode::Explicit` and are rejected at `crates/elab-v2-arena/src/lib.rs:756-760` (`"explicit instance argument"`).
  2. `crates/syntax-v2/src/parser.rs:958-968` stores `fn` method `params` only in dead `Surface::Method`, silently turning a method into a 0-arg field if its return type doesn't mention `params`!
  3. `Surface::Output` (`out`), `Surface::Varies`, HKT, `:= infer`, and `use`/`let instance` have 0 consumers.
  - Searches: (1) `Surface::Output|Surface::Method|Surface::Varies` → `syntax-v2` only; (2) `use_instance|UseInstance|let_instance` → 0 hits; (3) direct read of `lib.rs:756-760` and `parser.rs:958-968`.
- **Who used it:** `60` (`:= infer`), `28` (`instance(n: Nat)`), `4` (`out`), `2` (HKT), `1` (`varies`), `1` (`fn` methods).
- **Why it matters:** `instance(n: Nat)` is a ~10-line fix in `parser.rs` (marking instance value params `Implicit`); `fn` methods silently dropping params is a bug.
- **How to get it back:** Fix `instance(...)` param mode (small, ~10 LOC), desugar `fn` methods (small, ~30 LOC), rebuild `out` params (medium).
- **How sure:** Certain.

### L-19 — Non-first `self` receiver (`self x: T`, Class A) and method calls on propositions (`hf.add(hg)`, Class F)
- **Class:** A (non-first `self x: T`) + F (method calls on propositions prototyped on `origin/claude/design-calls` `d163c90e6`, which does NOT restore non-first `self`)
- **Area:** 1 (Language)
- **What you could do before:** `crates/syntax/src/ast.rs:815-822`, `crates/elab/src/dispatch/member.rs` let any parameter carry `self`, e.g. `theorem Tm::step_value(ev: ..., self w: Tm, ...)` (`lib/kernel_model/reduction.hthr:386`).
- **What happens today:** `parser.rs:374-377` pushes dead `Surface::Receiver` (0 consumers); `crates/elab-v2-arena/src/surface.rs:756` always binds the receiver into the first explicit parameter slot.
  - Searches: (1) `Surface::Receiver|is_self` → `parser.rs:377` only; (2) `receiver_pos|method receiver` → 0 hits; (3) direct read of `surface.rs:756`.
- **Who used it:** **`134` legacy `lib/` files (`112` non-test)** used non-first `self x: T` (`666` files used `self` in any position).
- **Why it matters:** Any method taking an environment/context argument before its receiver loses dot-call syntax.
- **How to get it back:** Store receiver index in `Module.modes` and honor it in `surface.rs::arrange` (size: small, ~60 LOC); land `origin/claude/design-calls`.
- **How sure:** Certain.

### L-20 — Record update rest closer `.. := t` missing
- **Class:** A (no drop decision; `k1-language-cut-list.md:36` simplifies `extends` to embedded fields — which works in `nominal.rs:308` + `surface.rs:171-200` — without dropping `.. := t`)
- **Area:** 1 (Language)
- **What you could do before:** `crates/syntax/src/ast.rs:1013-1025` supported `st with { .. := omega(nb, up) }` (`record_update_rest_tests.hthr:23`).
- **What happens today:** `parser.rs:1365` pushes dead `Surface::RestUpdate` with `Arg { name: None }`, failing at `crates/elab-v2-arena/src/surface.rs:174` (`"expected update field"`).
  - Searches: (1) `RestUpdate|RECORD_REST` → `syntax-v2` only; (2) `\.\. :=` → `fmt.rs:636` only; (3) direct read of `surface.rs:174`.
- **Who used it:** `3` legacy `lib/` files.
- **Why it matters:** Updating data fields in dependent records carrying proof fields requires re-proving invariants concisely.
- **How to get it back:** Handle `Surface::RestUpdate` fallback in `surface.rs::update_fields` (size: small, ~40 LOC).
- **How sure:** Certain.

### L-21 — Local parameter operator aliases `fn f(op as ∙: ...)` missing
- **Class:** A (no drop decision; top-level `designation op at Carrier` was intentionally redesigned into class-linked designations in `k1-language-cut-list.md:40`, but parameter aliases were never dropped)
- **Area:** 1 (Language)
- **What you could do before:** `crates/syntax/src/ast.rs:841-854` allowed `fn f(same as ≈: ..., op as ∙: ...)` (`big_operator_tests.hthr:57`).
- **What happens today:** `parser.rs:380-383` pushes `Surface::Alias`, which `crates/elab-v2-arena/src/declared.rs:34-38,93-96` reads ONLY on `Item::Struct` (`class`) fields, never on `fn`/`theorem` parameters.
  - Searches: (1) `Surface::Alias` → `declared.rs:37,95` and `hydration.rs:128` (structs only); (2) `Surface::Designation` → `syntax-v2` only.
- **Who used it:** `18` legacy `lib/` files (binder `as` symbol); `30` files (`designation at`, redesigned).
- **Why it matters:** Generic theorems taking a raw operation/relation parameter cannot use local operator notation.
- **How to get it back:** Read `Surface::Alias` on `fn`/`theorem` params in `declared.rs` (size: small, ~40 LOC).
- **How sure:** Certain.

### L-22 — `decreases` gaps: `theorem`/`mut`/lex/inference/`decreasing label`/`depth ν` and call inside fn arg
- **Class:** C overall (single-`Nat` `fn ... decreases m` → `Acc` + `f_eq` works well; mutual `decreases` and lex `(Nat, Nat)` are Class B per `docs/kernel/k1-decreases-acc-design.md:62,150`; `theorem decreases`, `mut` with `decreases`, measure inference, `decreasing label`, and `depth ν` are Class A)
- **Area:** 1 (Language)
- **What you could do before:** `crates/elab/src/measure.rs` (6,974L), `measure_lex.rs` (1,085L), `measure_inference.rs` (174L) supported `theorem ... decreases m` (`eytzinger.hthr:415`), `decreases (m, n)` (`lexicographic_measures_tests.hthr:9`), `decreasing escaped` (`lexer_literal.hthr:73`), `depth 3` (`runtime_recursion_refusals_tests.hthr:47`), and measure inference.
- **What happens today:** `crates/elab-v2-arena/src/lib.rs:689` refuses `decreases` on `theorem`, `decreases.rs:339` refuses `mut` with `decreases`, `lib.rs:671` refuses `mutual decreases`; `Surface::{Depth, Decreasing}` are dead; `issues/decreases-call-inside-function-argument.md` tracks the `f_eq` gap inside function arguments.
  - Searches: (1) `Surface::Depth|Surface::Decreasing` → `syntax-v2` only; (2) `measure_lex|measure_inference` → 0 hits; (3) direct read of `lib.rs:671,687-691` and `decreases.rs:338-341`.
- **Who used it:** `125` files (`39` non-test) total `decreases`; `4` lex, `3` `theorem decreases`, `3` `decreasing label`, `4` `depth`.
- **Why it matters:** Strong-induction theorems (`theorem ... decreases m`) and lexicographic recursion are standard tools in math and verified algorithms.
- **How to get it back:** Enable `decreases` on `theorem` (small, ~60 LOC) and implement `lex_wf` per `k1-decreases-acc-design.md:62` (medium).
- **How sure:** Certain.

### L-23 — Mutually recursive `fn` / `theorem` (`mutual_rec.rs`) missing
- **Class:** A (structural mutual `fn`/`theorem`; mutual `decreases` is Class B per `k1-decreases-acc-design.md:150`)
- **Area:** 1 (Language)
- **What you could do before:** `crates/elab/src/mutual_rec.rs` (1,695L) supported mutual structural recursion over mutual inductive families.
- **What happens today:** `crates/syntax-v2/src/parser.rs:705-714` (`mutual { ... }`) only parses `Inductive`, and `elab-v2-arena/src/nominal.rs:352-355` rejects non-inductives.
  - Searches: (1) `Item::Mutual` → inductives only; (2) `mutual_rec` → 0 hits; (3) direct read of `parser.rs:705-714` and `nominal.rs:352-355`.
- **Who used it:** `0` legacy `lib/` files via `mutual` keyword (tested in legacy `elab` suite).
- **Why it matters:** Needed for evaluators/typecheckers over mutual AST families without hand-packing tuple motives.
- **How to get it back:** Rebuild over K1's existing mutual inductive recursors (size: medium).
- **How sure:** Certain.

### L-24 — Loop & imperative gaps: `break`/`continue`/`return`, silent `while invariant` drop, bitwise compound assigns
- **Class:** A (`break`/`continue`, `return`) + E/B (`while invariant` silently dropped without typecheck; `keeps` tracked in `issues/loop-invariant-in-source-k1.md`) + C/D (bitwise compound assigns; unbounded bare `while` dropped on purpose at `k1-language-cut-list.md:72`)
- **Area:** 1 (Language)
- **What you could do before:** `crates/syntax/src/imperative.rs` (1,380L), `crates/elab/src/loops.rs` (3,469L) supported `break;` (`lexer_numeral.hthr:93`), `continue;`, `return e;`, `while i < n invariant i <= n decreases ...` (`owned_nested_loops_tests.hthr:106`), and bitwise compound assigns.
- **What happens today:** `while`/`for` + `f::loop`/`f::loop_eq` work, but `break`/`continue` are not lexed (`lex.rs:19-31`), `return` is refused (`block.rs:151`: `"use a block tail expression instead of return"`), `while invariant` pushes dead `Surface::LoopInvariant` (`parser.rs:2642`) and is **silently ignored**, and `block.rs:185-186` accepts only `+ - * /` compound assignments.
  - Searches: (1) `LoopInvariant` → `syntax-v2` only; (2) `Stmt::Return` → `block.rs:151` refusal; (3) `"break"|"continue"` in `lex.rs` → 0 hits.
- **Who used it:** `37` files (`19` non-test) `break`/`continue`/`return`; `4` files `while invariant`.
- **Why it matters:** Early loop exits are heavily used in real parsers/search loops, and silently discarding a written `invariant` is a trap.
- **How to get it back:** Rebuild `break`/`continue`/`return` over `Loop` (medium); refuse or check `Surface::LoopInvariant` (small).
- **How sure:** Certain.

### L-25 — `partial fn` / `partial(E) fn` silently elaborates as total `fn`
- **Class:** E + A (opponent pass reclassified A → E+A: silently elaborating `partial fn` as total `fn` without error is E, plus A for missing `CoTree` partial-function lowering)
- **Area:** 1 (Language)
- **What you could do before:** `crates/elab/src/partial.rs` (609L) lowered `partial fn` / `partial(E) fn` into `CoTree` (`partial_fn_tests.hthr:52`).
- **What happens today:** `parser.rs:611,670,675` pushes `Surface::Modifier("partial")` and `elab-v2-arena/src/lib.rs:369-380` returns `Ok(())` at line 377 — silently treating it as an ordinary total `fn`.
  - Searches: (1) `PartialSpec|partial fn` → 0 hits; (2) `"partial"` → `syntax-v2/src/parser.rs` only; (3) direct read of `lib.rs:369-380`.
- **Who used it:** `2` legacy `lib/` files.
- **Why it matters:** Needed for `std/codata`/`itree` partial functions; silent acceptance as total `fn` is misleading.
- **How to get it back:** Refuse `"partial"` until ported over K1 `CoIndDecl` (small to refuse, medium to port).
- **How sure:** Certain.

### L-26 — Auto-generated per-branch equations (`f::True`, `f::False`) missing
- **Class:** A
- **Area:** 1 (Language)
- **What you could do before:** `crates/elab/src/branch_equations.rs` (1,082L) auto-generated `f::True`, `f::False`, `f::False::True` (`lib/native/runtime/arena_laws.hthr:109`).
- **What happens today:** Absent (`f_eq` and `f::loop_eq` exist, no per-branch theorems).
  - Searches: (1) `branch_equations|BranchEquation` → 0 hits; (2) `convoy_true|picked_true` → 0 hits; (3) `f::True|f#True` → 0 hits.
- **Who used it:** `14` legacy `lib/` files (`6` non-test).
- **Why it matters:** Saves hand-proving branch unfolding lemmas for branching `fn`s.
- **How to get it back:** Rebuild (medium) or leave to `by ground`.
- **How sure:** Certain.

### L-27 — Legacy constructor-style `codata` and corecursion up to friends dropped on purpose
- **Class:** D (`docs/kernel/k1-language-cut-list.md:42`: *"Replace legacy `codata` completely with K1's native `coinductive` (`CoIndDecl`). Only 6 files / 9 lines in the entire repo!"*)
- **Area:** 1 (Language)
- **What you could do before:** `crates/elab/src/codata.rs` (3,107L) + `codata/upto.rs` (2,183L) (`6` files, `9` lines).
- **What happens today:** Replaced by K1 native `coinductive` + `corec` (`nominal.rs:416-430,2580-2633`). (Note: writing `codata` today silently elaborates as `inductive` via `parser.rs:771` — see `L-32`.)
- **How to get it back:** Leave dropped; add refusal on `Surface::Codata` (small).
- **How sure:** Certain.

### L-28 — Pure return tuples `-> (lo: u64, hi: u64)` missing (Class A); `owned fn`/`runtime fn`/`move`/`copy`/`-> &{p} T` deferred (Class B/F)
- **Class:** A (pure return tuples) + B/F (`owned fn`/`runtime fn` refused at `lib.rs:375-376`, planned in `compiler-design.md:164` & `k1-language-cut-list.md:42`, ownership proof sketch on `origin/claude/ownership-design` `81f86c219`)
- **Area:** 1 (Language)
- **What you could do before:** `crates/elab/src/return_tuples.rs` (330L) supported named `-> (index: u64, error_end: u64)` (`lexer_slot.hthr:24`, 15f) and unnamed `-> (Nat, Bool)` (`return_tuples_tests.hthr:72`, 6f) return tuples on pure `fn`s too; `owned fn` (92f), `runtime fn` (72f), `move` (6f), `&{p}` (2f), `copy` (1f).
- **What happens today:** Pure `&mut` lending WORKS cleanly (`lend.rs`, 967L). Return tuples parse into `Expr::Tuple` + dead `Surface::NamedResult` (`parser.rs:1510-1512`) and fail `ty_inner` (`lib.rs:1063,1837,1910`). `move`/`copy`/`-> &{p} T` push dead `Surface::{Move, ArgumentMode, View}`.
  - Searches: (1) `NamedResult|Surface::View` → `syntax-v2` only; (2) `Surface::Move|Surface::ArgumentMode` → `syntax-v2` only; (3) `return_tuples|ReturnView` → 0 hits.
- **Who used it:** `21` files (return tuples), `92` (`owned fn`), `72` (`runtime fn`).
- **Why it matters:** Multi-return tuples are ergonomic for pure functions immediately, independent of native ownership.
- **How to get it back:** Port `return_tuples` (small–medium, ~180 LOC); keep `owned fn` on the native track.
- **How sure:** Certain.

### L-29 — Dropped modifiers & staging (`spec`, `evidence`, `datarepr`/`impl`, `meta`/`code`/`$`, Class D) + unhooked `csimp` (Class C)
- **Class:** D (`k1-language-cut-list.md:38,39,43,57`) + C (`csimp`: `k1-language-cut-list.md:44`: *"Keep `csimp` as an opt-in verified `k1-codegen` table only"*, currently unhooked dead modifier)
- **Area:** 1 (Language)
- **What you could do before:** `evidence` (31f), `spec` (26f), `$` splices (11f), `meta fn` (3f), `datarepr` (1f), `csimp` (1f).
- **What happens today:** Unelaborated; `Surface::Modifier` silently accepts `spec`/`evidence`/`csimp`/`meta` (`lib.rs:377`, see `L-32`).
- **How to get it back:** Leave Class D items dropped (refuse cleanly in `L-32`); wire `csimp` if needed.
- **How sure:** Certain.

### L-30 — `generate` limited to `decidable_eq`/`ext`; `decidable(P)` and `laid`/`regex` prefix generators missing/silent
- **Class:** C (`derive_wire.rs:20-24` implements only 2 of the derivers listed in `k1-language-cut-list.md:44,121-123`) + E (`laid`/`regex`/`native_regex`/`native_matcher` silently elaborate as plain `struct`/`fn` via dead `Surface::GeneratorPrefix`/`Modifier`)
- **Area:** 1 (Language)
- **What you could do before:** `generate` (61f) including `decidable(P)`, custom generators, and prefix generators `laid`/`regex` (46f).
- **What happens today:** `crates/elab-v2-arena/src/derive_wire.rs:20-24` supports only `"decidable_eq"` and `"ext"` on simple non-mutual, non-indexed, non-dependent, non-function-field inductives (`k1-derive/src/lib.rs:146-215`).
  - Searches: (1) `GeneratorPrefix|PrefixedItem` → `syntax-v2` only; (2) `derive_decidable\b` → 0 hits; (3) direct read of `derive_wire.rs:20-24`.
- **Who used it:** `61` files (`generate`), `46` files (`laid`/`regex`).
- **Why it matters:** Cross-ref T-19; `generate decidable(P)` was explicitly promised in the cut-list, and silently ignoring `laid`/`regex` hides errors.
- **How to get it back:** Add `derive_decidable_arena` in `k1-derive` (medium) and refuse unhandled `GeneratorPrefix` (small).
- **How sure:** Certain.

### L-31 — Module/declaration gaps: `unfolding`, `import as`, `def x = e;`, `pkg`, and `section` item restrictions
- **Class:** E/A (`unfolding`, `import as`, `pkg` silently ignored!) + C (`def x = e;` fails despite cut-list KEEP; `section.rs:77` restricts items to `fn`/`theorem`/`instance`)
- **Area:** 1 (Language)
- **What you could do before:** `unfolding f` (`interval_tests.hthr:88`, 1f), `import m as alias;` (`owned_poly_records_tests.hthr:21`, 1f), `def x = e;` inferred type (4f), `pkg fn` (`regex.hthr:234`, 1f), declarations inside `section<...>`.
- **What happens today:**
  1. `unfolding f`: `parser.rs:897-900` pushes dead `Surface::Unfolding` → silently ignored.
  2. `import m as alias;`: `parser.rs:546-549` pushes dead `Surface::ImportAlias` → **silently imports unaliased**, violating `k1-language-cut-list.md:45` (*"Plain `import path [as alias];`"*).
  3. `def x = e;`: `parser.rs:778-779` emits `ty = Expr::Hole(None)` + dead `Surface::InferredDef` → fails with `"unsolved hole"` at `lib.rs:714,1059,1819` despite `k1-language-cut-list.md:31`.
  4. `pkg`: `parser.rs:611,675` pushes `Surface::Modifier("pkg")`; `k1-modules/src/lib.rs:275` only checks `"priv"` → **silently public**!
  5. `crates/syntax-v2/src/section.rs:9,77` rejects `struct`/`inductive`/`class`/`axiom`/`coinductive`/`mutual`/`register` inside parameterized sections.
  - Searches: (1) `Surface::Unfolding|ImportAlias|InferredDef` → `syntax-v2` only; (2) `Visibility::Package|pkg_private` → 0 hits; (3) direct read of `section.rs:9,77`, `k1-modules/src/lib.rs:275`, `lib.rs:714`.
- **Who used it:** `4` (`def x = e;`), `1` each (`unfolding`, `import as`, `pkg`).
- **Why it matters:** `def x = e;` and `import as` were explicitly marked KEEP; silent `pkg` → public and silent `import as` → unaliased are sneaky bugs.
- **How to get it back:** Fix `def x = e;` (~20 LOC), `ImportAlias` (~60 LOC), `Unfolding` (~40 LOC), `section.rs` (~30 LOC), refuse `pkg` until implemented (size: small).
- **How sure:** Certain.

### L-32 — 49 of 73 `Surface` variants in `syntax-v2` are dead; ~20+ silently miselaborate instead of failing loudly
- **Class:** E (verified exact census: `crates/syntax-v2/src/lib.rs:92-176` defines **73** `Surface` variants — **13** consumed in elaboration/modules/derive/section, **11** formatter-only hints whose lowered core AST works, and **49** truly unconsumed)
- **Area:** 1 (Language)
- **What you could do before:** Every parsed AST node in `crates/syntax` had an elaborator handler or explicit refusal.
- **What happens today:** `elab-v2-arena/src/lib.rs:369-380` returns `Ok(())` for unhandled `Surface::Modifier` strings (`partial`, `pkg`, `spec`, `evidence`, `csimp`, `meta`, `rule`, `regex`, `native_regex`, `native_matcher`), and never rejects unconsumed `Surface` entries. Consequently ~20+ forms **silently elaborate with wrong/dropped semantics**: `NamedPattern` (positional swap), `RecordBind`/`RecordPattern` (dropped bindings), `Codata` (becomes `Inductive` at `parser.rs:771`), `Designation` (becomes `Fn` at `parser.rs:606`), `LoopInvariant` (dropped), `Receiver` (slot 0), `Unfolding` (dropped), `ImportAlias` (unaliased), `GeneratorPrefix` (dropped), `Method` (params dropped), `partial`/`pkg`/`spec`/`evidence`/`csimp`/`meta` (all silently ignored).
  - Searches: exhaustive inspection of `crates/syntax-v2/src/lib.rs:92-176` vs all `.syntax` accesses across `crates/{elab-v2-arena,k1-modules,k1-derive}/src/`.
- **Who used it:** Any user writing legacy syntax or syntax accepted by `syntax-v2`.
- **Why it matters:** Silent semantic corruption breaks the basic trust rule that unsupported syntax must fail loudly.
- **How to get it back:** Add an exhaustive allowlist check over `ast.syntax` in `Module::extend_tree` that rejects every unimplemented `Surface` variant and unknown `Modifier` (size: small, ~60 LOC — huge safety win).
- **How sure:** Certain.

---

## Verified Present / Improved on `origin/master`

- Core items (`fn`, `theorem`, `axiom`, `inductive`, `struct`/`record`, `namespace`, `coinductive`/`corec`, `mutual` inductives) with real universe polymorphism (`.[u]` / inferred).
- Qualified headers (`fn Nat::add` ≡ `namespace Nat { fn add }`), `priv`, selective `export m::{x}`, `export import m;`, module-opaque `interface fn`.
- Option C generics (`List<Nat>`, `::<`), `{x: T}` implicits, `@f`, shared binder types, named/reordered args, dependent defaults + `:= by tactic`, and **new** proofs-from-scope (`scope.rs`).
- Core `class`, `class extends`, `<K: OrderedField>`, literal `instance`, `inst`, `requires`, `add as +` on classes, immutable `.k1r` snapshots.
- `let`, opaque `have`, `let (a, b) := e;`, `let ⟨a, b⟩ := e;`, monadic `let x <- e;` / `match <- e` / `(<- e)`.
- Pure `&mut` lending (`lend.rs`, works in `fn` and theorems!), `mut`/`var`/`while`/`for` + `f::loop`/`f::loop_eq`, single-`Nat` `fn ... decreases m` → `Acc` + `f_eq`.
- Structural recursion (direct + deep `with_below` + accumulator generalization), deep/multi-scrutinee `match`, `if`/`if h: P`/`if let`, `⟨a, b⟩`, `Record { f: v }`, `s with { f = v }`, `section<K: Ring>`, `namespace Bound<K: Ring>`, `calc { ... }`, `heather fmt`.
