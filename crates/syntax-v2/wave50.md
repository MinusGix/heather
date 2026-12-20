# Wave 1 parse sweep

The [migration report](../../docs/kernel/k1-migration-report.md) lists 50
candidates. The same migrated inputs went from 33/50 at `ea7e1003d` to
50/50 here, including all 20 in the original diagnostics table. The CLI
also reparsed all 50 formatted outputs. This measures syntax acceptance.
Name resolution, selective import enforcement and type checking remain
downstream work.

For each path relative to `lib/std`, build `cargo build --bin heather-k1`
and run the following with a scratch output path.

```sh
python3 scripts/k1-migrate.py --input "lib/std/$path" --out "$out"
target/debug/heather-k1 parse "$out"
```

## Parser decisions

- A bound closes at a top-level `>`. The 128-token angle scan admits
  comparisons and logical operators, plus nested typed binders and
  lambdas. Theorem lookahead skips recognized applications, including
  explicit `::<…>`, before classifying a second `=`.
- An arrow or weaker logical connective can start a new equation in a
  theorem goal. A block tail can be an equality (`Binary::Eq`), while
  `x = y;` remains `Stmt::Assign`. Named arguments retain priority.
- `fn inductive`, `M::inductive` and `op.by` use ordinary names in their
  respective declaration, path and projection positions.
- Bare `x y ⊢ e` builds a lambda with inferred types. Typed wildcard
  parameters use the existing parameter representation. `∃ x: T, P`
  becomes `Exists<T>(|x: T| P)`.
- `import M::{a, b};` keeps `Item::Import` for the module and records
  the selected names by declaration ID in `Ast::selections`. Formatting
  retains the selection. Consumers reading only the path see the module.
- `r with { x = v }` becomes the ordinary call `RecordUpdate(r, x = v)`.
  The head is a generated name like `AnonCtor`. The parser supplies no
  implementation of that operation.
- Positional `let (a, b) = e;` and `let ⟨a, b⟩ := e;` use one match on
  `e`, with a tuple pattern of names or wildcards and the rest of the
  block as the arm. Both forms require at least two fields.
- `let x <- e;` and `let x ← e;` become `Bind::seq(e, |x: _| { … })`
  with the remaining block as continuation. An annotation replaces the
  inferred type. This covers statement binds with a name or wildcard.
  Nested expression binds and combined pattern binds are outside this
  rule. Both suffix transformations use the existing nesting guard.
  Neither binds nor standalone `calc` appeared in these 50 inputs.
  The existing standalone `calc` diagnostic remains in place.

## Baseline diagnostics

The CLI reports the first error. The remaining locations come from the
same baseline parser's `parse_file` error vector. The 100 diagnostics
include recovery cascades. Locations refer to migrated files, with
one-based lines and character columns. Each row starts with the CLI
diagnostic, followed by later diagnostics grouped by message.

| File under `lib/std/` | Blockers | First diagnostic | Secondary diagnostics |
|---|---|---|---|
| `itree/itree_trace.hthr` | Conjunction in generic argument | `479:25 expected {, found Comma` | — |
| `locale/formal_topology.hthr` | Keyword as function and qualified name | `174:31 expected identifier, found Inductive` | `expected identifier, found Lt` at 174:40<br>`expected identifier, found Inductive` at 191:43 |
| `itree/itree_sim.hthr` | Lambda in a generic argument | `416:80 expected ; or }, found Comma` | — |
| `machine/path.hthr` | Repeated goal equations and block tails | `80:132 expected ;, found LBrace` | `expected ;, found Assign` at 205:101, 220:86, 253:83, 496:43, 624:154, 642:93, 728:63<br>`expected ;, found LBrace` at 233:1, 343:1, 357:1, 486:1, 552:1, 561:1, 633:1, 682:1, 691:1, 702:1, 717:1, 770:1, 779:1<br>`expected ; or }, found Assign` at 392:123<br>`expected ; or }, found RBrace` at 605:114 |
| `itree/call_system.hthr` | Block tail equality | `123:82 expected ; or }, found RBrace` | — |
| `data/set/set_solve.hthr` | Repeated goal equations, tail and grouped equality | `489:64 expected ;, found LBrace` | `expected ;, found LBrace` at 493:65<br>`expected ;, found Assign` at 497:130<br>`expected ; or }, found RBrace` at 661:43<br>`expected ), found Assign` at 662:41 |
| `arch/x86_64/x86_64_kept.hthr` | Projection named by | `180:16 expected field, found By` | — |
| `relation/labelled_transition.hthr` | Existential binders | `61:44 expected expression, found Invalid` | `expected expression, found Invalid` at 197:62, 274:9, 280:9, 326:9, 374:70, 402:9, 431:9 |
| `data/egraph.hthr` | Tail and goal equations, generic dependent domains, positional lets | `697:67 expected ; or }, found Assign` | `expected ; or }, found RBrace` at 702:1, 953:1<br>`expected ;, found LBrace` at 708:69, 712:70, 726:145, 741:190, 763:200, 778:1, 878:94<br>`expected ; or }, found Assign` at 1175:113<br>`expected ; or }, found Comma` at 1184:97, 1262:22<br>`expected identifier, found LAngle` at 1200:21, 1280:29, 1360:9<br>`expected ;, found Comma` at 1214:38<br>`expected {, found Comma` at 1248:22 |
| `data/incremental_cc.hthr` | Record updates | `26:7 expected ; or }, found Ident` | `expected ), found Ident` at 30:19, 93:12, 186:42<br>`expected ; or }, found Ident` at 67:7, 71:7, 99:7, 123:7<br>`expected ;, found Ident` at 103:19<br>`expected comma or closing delimiter, found Ident` at 165:27 |
| `arch/x86_64/x86_64_fetch.hthr` | Bare proof binders | `64:23 expected comma or closing delimiter, found Turnstile` | `expected comma or closing delimiter, found Turnstile` at 84:22<br>`expected comma or closing delimiter, found Ident` at 203:27, 217:22 |
| `machine/word_repr.hthr` | Tail equality and typed wildcard lambda | `56:109 expected ; or }, found RBrace` | `expected ; or }, found RBrace` at 61:119, 101:1<br>`expected ), found Colon` at 107:20 |
| `parser/combinators.hthr` | Selective imports | `8:21 expected identifier, found LBrace` | `expected identifier, found LBrace` at 9:26, 10:28 |
| `data/store_path.hthr` | Repeated goal equations and generic disequality | `46:137 expected ;, found LBrace` | `expected ;, found LBrace` at 54:117, 61:134, 69:114, 157:165, 354:1, 370:151<br>`expected ;, found Assign` at 135:138, 161:153, 172:150, 362:48<br>`expected {, found Comma` at 206:83 |
| `locale/real_point.hthr` | Existential binder | `50:48 expected expression, found Invalid` | — |
| `parser/primitives.hthr` | Selective imports and tail equality | `10:21 expected identifier, found LBrace` | `expected identifier, found LBrace` at 11:26, 12:28<br>`expected ; or }, found RBrace` at 97:1 |
| `data/egraph_session.hthr` | Tail equality | `119:1 expected ; or }, found RBrace` | — |
