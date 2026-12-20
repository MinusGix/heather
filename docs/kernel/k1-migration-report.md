# Legacy Heather to K1 migration yield

## Whole-library syntax and formatting

All **1,816 of 1,816** converted files passed the four CLI stages, up from
**1,518 of 1,816** at `8b2f1bfb7` (83.59% → 100%). All 298 baseline
failures occurred on the first parse. Every file that parsed also passed
formatting, reparsing and `fmt --check` in both runs. No failing files remain.
A second conversion was byte-identical for all 1,816 files in each run.

| Converted input | Files | Parse | Format | Reparse | `fmt --check` |
|---|---:|---:|---:|---:|---:|
| `lib/_tests` | 766 | 584 → 766 | 584 → 766 | 584 → 766 | 584 → 766 |
| `lib/native` | 367 | 285 → 367 | 285 → 367 | 285 → 367 | 285 → 367 |
| `lib/lang` | 182 | 149 → 182 | 149 → 182 | 149 → 182 | 149 → 182 |
| `lib/kernel_model/` | 3 | 2 → 3 | 2 → 3 | 2 → 3 | 2 → 3 |
| `lib/kernel_model.hthr` | 1 | 1 → 1 | 1 → 1 | 1 → 1 | 1 → 1 |
| `lib/std` | 423 | 423 → 423 | 423 → 423 | 423 → 423 | 423 → 423 |
| `lib/c0` | 74 | 74 → 74 | 74 → 74 | 74 → 74 | 74 → 74 |
| **Total** | **1,816** | **1,518 → 1,816** | **1,518 → 1,816** | **1,518 → 1,816** | **1,518 → 1,816** |

The sweep includes negative fixtures. It measures syntax acceptance and
formatter stability only. It makes no claims about elaboration, kernel
checking or semantic equivalence. There was no `lib/examples` input in
this checkout.

Of the 90 `expected declaration, found Ident` failures, 57 began with
`runtime` and 19 with `laid`. Other large groups included generators with
string and named arguments, `..` ranges, and contextual proof statements.
Later errors in those files exposed ownership views, named results,
record patterns, proof statements and quoted code. The parser keeps
these distinctions in the existing arenas and sparse `Ast::syntax`
annotations. The converter now masks quoted byte characters so that a
double quote inside one cannot hide a later binding on the same line.

The Pratt parser separates operand parsing and frame reduction to reduce
native stack use. A bounded nesting budget of 112 covers the longest
converted continuations and nested matches. Deep malformed inputs still
produce a recoverable error.

### Verification

All 81 regular tests passed, including the doctest and two new regressions
for lambda parameter types containing infix pipes and defaults on equal-typed
parameters. The ignored release benchmark passed separately. Clippy
reported no warnings across all syntax targets. The arena elaborator, module
loader and CLI passed `cargo check --tests`. The converter self-test passed.

The table shows median throughput across three isolated runs of the
release `angle_cost` benchmark on the same machine, in decimal MB/s.
Adjacent-angle throughput was slightly below the 30 MB/s target.

| 50,000 declarations | `8b2f1bfb7` | Updated | Change |
|---|---:|---:|---:|
| Parentheses and explicit `::<…>` | 31.313 | 31.121 | −0.192 |
| Adjacent `<…>` | 29.765 | 28.599 | −1.166 |

### Baseline first errors

Each file contributes once, by its first diagnostic and top-level directory.
The 54 distinct messages below omit the path, line, column and source excerpt.

| First parse error | `_tests` | `native` | `lang` | `kernel_model` | Total |
|---|---:|---:|---:|---:|---:|
| `` expected declaration, found Ident `` | 65 | 19 | 5 | 1 | 90 |
| `` expected identifier, found Str `` | 17 | 16 | 1 | 0 | 34 |
| `` expected field, found Dot `` | 17 | 2 | 2 | 0 | 21 |
| `` expected ; or }, found Ident `` | 4 | 14 | 2 | 0 | 20 |
| `` expected ;, found LBrace `` | 2 | 2 | 13 | 0 | 17 |
| `` expected ), found Ident `` | 8 | 3 | 5 | 0 | 16 |
| `` expected expression, found Invalid `` | 12 | 0 | 0 | 0 | 12 |
| `` expected ), found Assign `` | 2 | 4 | 0 | 0 | 6 |
| `` expected -> after dependent binder, found LBrace `` | 5 | 0 | 1 | 0 | 6 |
| `` expected ; or }, found LBrace `` | 4 | 1 | 0 | 0 | 5 |
| `` expected { after induction target, found Semi `` | 5 | 0 | 0 | 0 | 5 |
| `` expected {, found Ident `` | 5 | 0 | 0 | 0 | 5 |
| `` expected :, found Assign `` | 4 | 0 | 0 | 0 | 4 |
| `` expected ;, found Assign `` | 1 | 1 | 1 | 0 | 3 |
| `` expected => after lambda parameters, found By `` | 0 | 2 | 1 | 0 | 3 |
| `` expected shared parameter type after `:`, found Ident `` | 3 | 0 | 0 | 0 | 3 |
| `` expected ), found LParen `` | 2 | 0 | 0 | 0 | 2 |
| `` expected expression, found Assign `` | 2 | 0 | 0 | 0 | 2 |
| `` expected identifier, found Dot `` | 2 | 0 | 0 | 0 | 2 |
| `` expected identifier, found Theorem `` | 0 | 2 | 0 | 0 | 2 |
| `` expected pattern, found By `` | 0 | 2 | 0 | 0 | 2 |
| `` expected pattern, found Var `` | 0 | 2 | 0 | 0 | 2 |
| `` expected shallower nesting, found Ident `` | 0 | 1 | 1 | 0 | 2 |
| `` expected shared parameter type after `:`, found RParen `` | 2 | 0 | 0 | 0 | 2 |
| `` expected {, found Comma `` | 2 | 0 | 0 | 0 | 2 |
| `` expected \|, found Ident `` | 2 | 0 | 0 | 0 | 2 |
| `` expected ), found By `` | 0 | 1 | 0 | 0 | 1 |
| `` expected ), found Colon `` | 1 | 0 | 0 | 0 | 1 |
| `` expected ->, found Ident `` | 1 | 0 | 0 | 0 | 1 |
| `` expected :=, found Comma `` | 1 | 0 | 0 | 0 | 1 |
| `` expected ; or }, found Invalid `` | 1 | 0 | 0 | 0 | 1 |
| `` expected ;, found Ident `` | 1 | 0 | 0 | 0 | 1 |
| `` expected ;, found RBrace `` | 0 | 1 | 0 | 0 | 1 |
| `` expected =>, found Gt `` | 0 | 1 | 0 | 0 | 1 |
| `` expected =>, found LBrace `` | 1 | 0 | 0 | 0 | 1 |
| `` expected ], found Assign `` | 1 | 0 | 0 | 0 | 1 |
| `` expected ], found Ident `` | 1 | 0 | 0 | 0 | 1 |
| `` expected comma or closing delimiter, found Str `` | 0 | 1 | 0 | 0 | 1 |
| `` expected declaration after modifier, found Ident `` | 1 | 0 | 0 | 0 | 1 |
| `` expected expression, found Dot `` | 0 | 1 | 0 | 0 | 1 |
| `` expected expression, found Le `` | 1 | 0 | 0 | 0 | 1 |
| `` expected expression, found Lt `` | 1 | 0 | 0 | 0 | 1 |
| `` expected expression, found RAngle `` | 0 | 1 | 0 | 0 | 1 |
| `` expected identifier, found Fn `` | 0 | 0 | 1 | 0 | 1 |
| `` expected identifier, found Inductive `` | 0 | 1 | 0 | 0 | 1 |
| `` expected identifier, found LAngle `` | 1 | 0 | 0 | 0 | 1 |
| `` expected identifier, found Nat `` | 1 | 0 | 0 | 0 | 1 |
| `` expected identifier, found Pipe `` | 1 | 0 | 0 | 0 | 1 |
| `` expected identifier, found Plus `` | 0 | 1 | 0 | 0 | 1 |
| `` expected identifier, found Pub `` | 0 | 1 | 0 | 0 | 1 |
| `` expected identifier, found RAngle `` | 0 | 1 | 0 | 0 | 1 |
| `` expected identifier, found Where `` | 0 | 1 | 0 | 0 | 1 |
| `` expected pattern, found LBracket `` | 1 | 0 | 0 | 0 | 1 |
| `` expected {, found Str `` | 1 | 0 | 0 | 0 | 1 |
| **Total** | **182** | **82** | **33** | **1** | **298** |

### Reproduce the four stages

Run from the repository root at each revision. Only the temporary
directory receives converted and formatted inputs.

```bash
cargo build --release -p heather-k1-cli
python3 scripts/k1-migrate.py --self-test
python3 - <<'SWEEP'
from collections import Counter
from pathlib import Path
from runpy import run_path
from subprocess import run
from tempfile import TemporaryDirectory

convert = run_path("scripts/k1-migrate.py")["convert"]
files = sorted(Path("lib").rglob("*.hthr"))
assert len(files) == 1816
passed, failures = Counter(), Counter()
with TemporaryDirectory() as tmp:
    src, fmt = (Path(tmp) / name for name in ("input.hthr", "formatted.hthr"))
    for file in files:
        first = convert(file.read_bytes().decode())[0].encode()
        assert convert(first.decode())[0].encode() == first, file
        src.write_bytes(first)
        stages = [("parse", src), ("fmt", src), ("parse", fmt), ("fmt", fmt, "--check")]
        for i, args in enumerate(stages):
            r = run(["target/release/heather-k1", *args], capture_output=True)
            if r.returncode:
                error = r.stderr.decode().partition("error: ")[2].splitlines()
                failures[i, file.parts[1], error[0] if error else r.returncode] += 1
                print(file, r.stderr.decode())
                break
            if i == 1:
                fmt.write_bytes(r.stdout)
            passed[i] += 1
print(passed, failures)
SWEEP
```

## FQ Part A round trips

On the changes based on `0409cc03da20` (including FP `f6c22e28f`), all
497 converted files passed every stage of the CLI sweep in a temporary
directory. These results measure syntax and formatting only. Elaboration
and kernel checking remain separate.

| Library | Parse | Format | Reparse | `fmt --check` |
|---|---:|---:|---:|---:|
| `lib/std` | 423/423 | 423/423 | 423/423 | **423/423 (100.0%)** |
| `lib/c0` | 74/74 | 74/74 | 74/74 | **74/74 (100.0%)** |

The converter now keeps a qualified theorem's namespace open across
`match` expressions in its goal. This fixed `x86_64_memory_contract`,
`bitvec_signed`, `skew_list`, `round` and `cc_apart_sound`. In `tactic/cast`,
it preserves both the `λ refl` binder and its use in the body. The converter
self-test passed and **1,816/1,816** library files were byte-identical
after a second conversion.

The formatter keeps `:=` before calculation proofs and prints
`generalizing` before the colon in equation matches. Instance parameters
accept the contextual names allowed by `requires`, including `var` and
`const`. The same four CLI stages passed on these regression examples.

```bash
set -eu
cargo build -p heather-k1-cli
k=target/debug/heather-k1
d=$(mktemp -d)
cat > "$d/fq.hthr" <<'EOF'
theorem t: P := calc { a = b := p };
instance C requires var: D { op := f }
instance C requires const: D { op := f }
fn f -> T { match h generalizing (x): y as P { _ => p } }
EOF
shopt -s globstar
for f in "$d/fq.hthr" lib/{std,c0}/**/*.hthr; do
    python3 scripts/k1-migrate.py --input "$f" --out "$d/input.hthr"
    "$k" parse "$d/input.hthr"
    "$k" fmt "$d/input.hthr" > "$d/formatted.hthr"
    "$k" parse "$d/formatted.hthr"
    "$k" fmt "$d/formatted.hthr" --check
done
```

## Historical scanner results

With the EQ omega guard on `39217443b`, **782 of 1,816 files (43.1%)** have no detected surface blocker. See [Wave 5](#wave-5-rewrite-continuations) for parse, format and check results from before this guard.

## Reproduce

```sh
python3 scripts/k1-migrate.py --self-test
python3 scripts/k1-migrate.py --scan lib --report
python3 scripts/k1-migrate.py --scan lib/std
python3 scripts/k1-migrate.py --input lib/std/core/pair.hthr
```

The scan converts UTF-8 files in memory. Without `--report` it prints file, one-based line and blocker to stderr. Single-file mode writes the converted source to stdout or a separate `--out` path. Running conversion again on the converted library produced no further edits.

## Wave 1 real-check results

At base `c2b4a473b`, seven of 20 candidates passed after porting. Only Erased
passed directly from the updated converter. The sample covers the four
import-free files, the 15 shortest remaining rows of the candidate table
and Tree as an extra List/Nat probe. Each file starts in a fresh module.

```sh
cargo build -p heather-k1-cli
python3 scripts/k1-migrate.py --input lib/std/core/erased.hthr --check --k1 target/debug/heather-k1
cargo test -p heather-k1-corpus --test wave1
```

`--check` passes the converted source to `heather-k1 check` before emitting
it. Diagnostics use converted line and column numbers under the input name.
A failed check exits nonzero and leaves `--out` untouched. The CLI runs
`syntax-v2::parse_file` and `elab-v2::Module::extend`, which commits each
declaration to K1. The corpus tests additionally count accepted declarations
inside namespaces, reject axioms, count opaque proofs and replay the wire
encoding through K1. All seven fixtures contain zero axioms and zero `sorry`.

| Passing fixture under `crates/k1-corpus/wave1/` | Physical LOC | Declarations | Theorems | Port notes |
|---|---:|---:|---:|---|
| `pair.hthr` | 18 | 3 | 1 | Put field equalities in the match result so each arm can introduce specialized hypotheses. Use explicit J motives. |
| `erased.hthr` | 27 | 2 | 1 | Exact script output, including MkErased in the pattern. |
| `location.hthr` | 77 | 9 | 3 | Dependent Pi fields, MkLocation and named arguments with =. |
| `logic.hthr` | 361 | 65 | 50 | Use Empty for False, explicit connective applications, typed motives and K1 squash eliminators. Add a proved squash_unique helper. |
| `option_result.hthr` | 15 | 5 | 2 | Inline Option and Result, call Option::ok_or explicitly. |
| `relation_function.hthr` | 14 | 3 | 1 | Inline Bool. The relation is already a parameter. |
| `certified_lookup.hthr` | 80 | 12 | 4 | Inline List, Option and Or. Factor the match on the equality decision into lookup_step and step_sound. |
| **Total** | **592** | **99** | **62** | Includes local dependencies and helper declarations. |

### First diagnostics on mechanical output

The table records the first failure **before** hand edits. The last column
reports the final outcome. A parse error prevents elaboration of the file.
An elaboration error stops further commits. No run reported a K1 rejection,
so there is no separate kernel error to report for a blocked declaration.
A dash means that stage was unreachable. Paths are relative to `lib/std/`.

| File | Parse | Elaboration | Final K1 result |
|---|---|---|---|
| `core/pair.hthr` | 14:29 expected ), found Ident | — | pass after port |
| `core/erased.hthr` | pass | pass | pass |
| `machine/location.hthr` | 14:20 expected `Pi(\|x: Nat\| ...)` for a dependent function type, found Colon | — | pass after port |
| `core/logic.hthr` | 44:43 expected expression, found Invalid | — | pass after port |
| `core/option_result.hthr` | pass | 4:1 load imported prefixes before elaboration | pass after port |
| `relation/relation_function.hthr` | 14:15 expected ), found Ident | — | pass after port |
| `data/set/set_ops.hthr` | pass | 9:1 load imported prefixes before elaboration | fail upstream |
| `bitvec/bitvec_rotate.hthr` | 42:19 expected ), found Ident | — | fail upstream |
| `data/certified_lookup.hthr` | 16:24 expected ), found Colon | — | pass after port |
| `locale/nucleus.hthr` | 19:16 expected ), found Colon | — | fail upstream |
| `os/linux/linux_x86_64_entry.hthr` | 10:5 expected expression, found LBracket | — | fail upstream |
| `data/set/tree_list_set_transfer.hthr` | 12:20 expected expression, found LBracket | — | fail upstream |
| `machine/footprint_frame.hthr` | 32:14 expected `Pi(\|x: Nat\| ...)` for a dependent function type, found Colon | — | fail upstream |
| `os/linux/elf64.hthr` | 21:5 expected expression, found LBracket | — | fail upstream |
| `os/linux/linux_trees_sim.hthr` | 18:16 expected ), found Ident | — | fail upstream |
| `algebra/galois.hthr` | 24:7 expected `Pi(\|x: Nat\| ...)` for a dependent function type, found Colon | — | fail upstream |
| `arch/x86_64/x86_64_shorten.hthr` | pass | 3:1 load imported prefixes before elaboration | fail upstream |
| `itree/itree_deep.hthr` | 21:24 expected `Pi(\|x: Nat\| ...)` for a dependent function type, found Colon | — | fail upstream |
| `data/store_graph.hthr` | 36:69 expected comma or closing delimiter, found Define | — | fail upstream |
| `data/tree.hthr` | 23:17 expected `Pi(\|x: Nat\| ...)` for a dependent function type, found Colon | — | fail upstream |

### What to address next

* Of 16 first parse failures, seven are dependent arrows (including the two
  grouped binder errors), four are inferred lambda binders, three are list
  literals, one is negation (`¬`) and one is a parameter default (`:= known`).
  Before the namespace transform, Pair at 6:8 and Erased at 25:15 both gave
  `expected a plain declaration name (qualify references and modules with ::), found Scope`.
* Three files reached the import diagnostic. Replacing imports in place with
  local declarations exposed `unknown observation` at 14:58 in Option/Result
  with Option and Result defined, ``unknown name `String` `` at 17:26 in Set Ops
  with Bool defined, and ``unknown name `Asm` `` at 9:34 in Shorten with Bool
  and List defined. Nat is built in. The last two need real dependencies.
* During porting, matching directly on pairs with existing equality hypotheses
  gave a type mismatch. Matching an equality decision inside lookup_sound
  had the same issue. Generalizing hypotheses or naming the decision in a
  helper gave the elaborator an explicit motive. Logic hit `variable escapes hole scope`
  in iff_or_congr until MkIff received explicit types. Direct reflexivity
  on squash_map_comp and squash_bind_assoc gave
  `type mismatch: expected Var(5), found Var(4)`. Applying squash_unique,
  itself proved by reflexivity, checked both. These are elaboration diagnostics.

## Wave 2 real-check results

At base `e9fb11acd`, **13 new modules or slices** bring the two waves to
**20 represented modules, 1,439 physical LOC, 263 source declarations and
130 theorems**. Both waves have zero axioms and zero `sorry`. These counts
measure the checked fixtures, including local dependencies and proved helpers.
Partial ports cover the operations and laws named below. The original files
in `lib/std/` are unchanged.

### Recheck of the original 20

Run `cargo build --bin heather-k1`, then use the Wave 1 `--input ... --check
--k1 target/debug/heather-k1` command for each path in the first-diagnostics
table. Before hand edits, **13/20 parse**, up from 4/20. Erased still checks
directly. No candidate reaches a legacy tactic call before its first failure.

* Nine reach `load imported prefixes before elaboration` (previously three).
  These are Option/Result, Relation Function, Set Ops, BitVec Rotate,
  Certified Lookup, Linux x86-64 Entry, Galois, x86-64 Shorten and ITree Deep.
* Three reach other elaboration errors. Pair needs `j` at 14:17, Location
  has an unreachable named argument at 37:5 and Logic needs `Type` at 42:11.
* Seven still stop in parsing. Nucleus reaches a record literal (34:11),
  Tree List Set Transfer reaches `++` (13:52), Footprint Frame reaches
  `[C; k]` (42:65), ELF64 reaches a hexadecimal literal (23:19), Linux
  Trees Sim reaches `⟨…⟩` (42:36), Store Graph reaches a parameter default
  (36:69) and Tree reaches `apply trans` (106:19).

### Checked ports

The 50-candidate table has 31 direct consumers of `nat`, 28 of `list`,
20 of `bool` and 19 of `option`. The test loads Bool before Nat for
`of_bit`, then reuses the checked prefixes. Run
`cargo test -p heather-k1-corpus --test wave2` to parse each fixture,
elaborate and commit its declarations through K1, and wire-replay the
combined stream in a fresh environment.

| Source under `lib/std/` | Fixture under `crates/k1-corpus/wave2/` | LOC | Decls | Theorems | Checked scope |
|---|---|---:|---:|---:|---|
| `core/bool.hthr` | `bool.hthr` | 51 | 15 | 9 | Boolean operations, select, conjunction and disjunction laws |
| `num/nat.hthr` | `nat.hthr` | 51 | 21 | 17 | Congruence, linear arithmetic, order and recursive order decision |
| `core/option.hthr` | `option.hthr` | 53 | 14 | 5 | Map, bind, fallback, tests, negation and bind extensionality |
| `data/list.hthr` | `list.hthr` | 79 | 16 | 9 | Dependent eliminator, append laws, length, drop and range |
| `core/result.hthr` | `result.hthr` | 27 | 8 | 2 | Operations and fold equations, omitting carrier instances |
| `data/set/set_ops.hthr` | `set_ops.hthr` | 27 | 5 | 0 | All three entries plus String and Char with propositional Unicode bounds |
| `data/tree.hthr` | `tree.hthr` | 83 | 13 | 5 | Fold, elimination, certified pass soundness and computation up to fusion |
| `algebra/galois.hthr` | `galois.hthr` | 121 | 15 | 11 | All ten laws including analysis soundness, plus iteration lemma and explicit order fields |
| `locale/nucleus.hthr` | `nucleus.hthr` | 89 | 9 | 1 | Frame construction, inclusion and closure equivalence with explicit frame records |
| `parser/core.hthr` | `parser_core.hthr` | 103 | 19 | 2 | Cursors, replies, parser, observation and cached suffix through cached_rest |
| `parser/combinators.hthr` | `parser_combinators.hthr` | 96 | 16 | 2 | Through before, including dependent bind, both map laws and commitment helpers |
| `parser/primitives.hthr` | `parser_primitives.hthr` | 48 | 8 | 0 | Failure, recognition, token, EOF and complete |
| `data/bit_tree.hthr` | `bit_tree.hthr` | 19 | 5 | 5 | Five arithmetic lemmas for 64-way indexing and packing |
| **Wave 2** | | **847** | **164** | **68** | **0 axioms, 0 sorry** |

The first `by omega` in Nat installs 57 additional declarations, including
50 opaque proofs. Thus Nat emits 78 declarations and 67 opaque proofs.
Three more test-only theorems run the parser on a singleton, empty input
and trailing input, checking success, retryable failure and committed
failure respectively. The full replay covers **224 declarations and 121
opaque proofs**. The test rejects axioms throughout, including the
arithmetic prefix. Each fixture contributes only once.

The fixtures contain 21 `by omega` proofs and five `by rw(...)` proofs.
All five Bit Tree statements retain their original arithmetic bounds and
replace explicit `omega(...)` calls. Nat congruence and the three List
congruences replace `rewrite(p, refl)`. The converter now recognizes this
single-name closing form, strips grouped receivers such as `self a, b: Bool`
and accepts the two supported tactic spellings in the scan. It leaves
general rewrites and explicit omega argument lists for review. The
self-test passed and converting twice was byte-stable on all 1,816
`.hthr` files under `lib/`. The lexical tables below are Wave 1 snapshots.

### Highest-impact elab-v2 gaps

1. **Import loading and dependency order.** Nine standalone probes stop
   here. A loader that checks each dependency once and exposes its names
   would replace the manual ordering in `tests/wave2.rs`. Even `¬` needs
   `Not` in scope. Option supplies the definition over `Empty`.
2. **Expected types and universe inference.** List append associativity
   and Option bind extensionality failed in the base arm at `Refl()`
   with variable mismatches. Explicit `Sort` bounds resolved both.
   Galois likewise needed small carriers to return a small proposition.
   Parser `bindD` reported `variable escapes hole scope` at `MkDep`
   until the enclosing bind and map received explicit type arguments.
   Nat's negative decision branch needed explicit `Inr` arguments to
   check its lambda. These are useful small regression cases for inference.
3. **Arithmetic setup and reduction.** A standalone List check reported
   `Nat Add requires omega arithmetic`. After installation, `len(xs) + 1`
   still failed by reflexivity against `Succ(len(xs))`. The port uses
   `Succ` for length and cursor advance. Successor order decisions also
   needed explicit lifting and cancellation proofs. Installing operations
   independently of the first tactic and exposing computation lemmas would
   help clients that only need arithmetic in types.
4. **Record and method elaboration.** Location's named constructor arguments,
   the qualified calls in Option and List, and the explicit dictionaries in
   Nucleus and Galois show where constructor, receiver and inherited field
   resolution would remove hand edits. Record literal syntax is a separate
   parser dependency.

## Wave 3 multi-file results

At base `955bf1120`, one entry reaches **16 files, 828 physical lines,
164 source declarations and 62 theorems**, with **0 axioms and 0 sorry**.
Fifteen files port standard-library code or slices. The sixteenth supplies
four integration theorems and one example graph. These counts overlap
earlier waves. Imports, namespaces and generated proofs are excluded from
the source declaration count.

### Checked project

The table gives the loader's postorder and every direct import. Names omit
`.hthr` under `crates/k1-corpus/wave3/`. Both `store_graph` and
`certified_lookup` import `list` directly from the entry's two branches.
The loader emits that dependency once.

| Module | Imports | LOC | Decls | Theorems |
|---|---|---:|---:|---:|
| bool | — | 51 | 15 | 9 |
| logic | — | 3 | 2 | 0 |
| nat | bool, logic | 61 | 21 | 17 |
| option | bool, logic | 53 | 13 | 5 |
| list | nat, option | 91 | 17 | 9 |
| store | bool, nat, list, option | 32 | 8 | 0 |
| store_graph | store, list, option | 20 | 4 | 0 |
| certified_lookup | logic, list, option | 80 | 9 | 4 |
| result | — | 27 | 8 | 2 |
| option_result | option, result | 15 | 3 | 2 |
| tree | nat | 89 | 14 | 5 |
| pair | — | 18 | 3 | 1 |
| parser_core | list, nat, result, pair | 106 | 18 | 2 |
| parser_combinators | parser_core, list, nat, option, result | 102 | 16 | 2 |
| parser_primitives | parser_combinators, list, nat, option, result | 54 | 8 | 0 |
| entry | store_graph, certified_lookup, option_result, tree, parser_primitives | 26 | 5 | 4 |

The Wave 1 Pair, Option/Result and Certified Lookup ports now share types
with the Wave 2 foundations and parser slices. Logic supplies Or and Not.
Certified Lookup retains `lookup_sound`. Tree adds `tree_size` to the
previous fold and certified pass slice. Store and Store Graph cover slot
generation checks, partial reads, node increment, edge and follow. They
use the new `Nat::same` and `List::nth` ports. `GraphNode` avoids a collision
with Tree's `Node`. Store mutation and its sharing laws remain outside this
slice. The entry checks parsing a leaf, missing lookup as an error, and
live versus stale edges into one slot. It exercises an omitted default
(`0x2a`), binary and octal literals, and inferred lambda parameters in
the imported operations.

```sh
cargo build --bin heather-k1
w=crates/k1-corpus/wave3
k=target/debug/heather-k1
"$k" check --root "$w" "$w/entry.hthr" --wire-out /tmp/wave3.k1w
"$k" replay /tmp/wave3.k1w
cargo test -p heather-k1-corpus --test wave3 -- --nocapture
```

One debug CLI run took **4,630.18 ms** for fresh discovery, elaboration,
checking and writing 277,372 bytes, then **4,227.22 ms** for replay in
another process. Both used fresh environments with no module cache.
The OS file cache was warm. The first omega invocation adds 57 declarations
including 50 opaque proofs, yielding **221 wire declarations, 112 opaque
proofs** and **279 replayed environment entries** including generated
entries. The test shares `k1-modules/src/files.rs` with the CLI, checks
per-file counts and rejects axioms in both the stream and replay environment.

### Mechanical checks before hand edits

Run the following for each path in the original 20-file diagnostics table
and the 50-candidate table below. The original 20 are a subset of the 50.
Only the entry is mechanically converted. The new `--root` flag supplies
already ported dependencies for bare imports. The temporary entry stays
outside the project, so this does not reproduce sibling-relative imports.

```sh
f=lib/std/data/certified_lookup.hthr
python3 scripts/k1-migrate.py --input "$f" --check --k1 "$k" >/dev/null
python3 scripts/k1-migrate.py --input "$f" --check --k1 "$k" --root "$w" >/dev/null
```

| Entries | Parsed | Missing import | Elaboration failed | Passed K1 |
|---|---:|---:|---:|---:|
| Original 20, standalone | 20/20 | 16 | 3 | 1/20 |
| Original 20, Wave 3 root | 20/20 | 13 | 6 | 1/20 |
| All 50, standalone | 33/50 | 29 | 3 | 1/50 |
| All 50, Wave 3 root | 33/50 | 25 | 7 | 1/50 |

Only `core/erased.hthr` passed mechanically. With the root, four more
entries reached elaboration. The seven first elaboration diagnostics were:

* Unknown `Type` in Logic 42:11, Certified Lookup 9:44 and Tree 22:33.
  The ports use `Sort` where appropriate.
* Unknown observation in Option/Result 14:58 (`Some(v).ok_or(e)`) and
  Parser Core 15:23 (`source.len()`). The ports use namespace calls.
* Unknown `j` in Pair 14:17. The port supplies an explicit motive to `J`.
* Unknown or unreachable named argument in Location 37:5. The earlier
  port uses `MkLocation` with named fields.

Of the other 42 failures, 17 stopped in parsing (including grouped imports
in Parser Combinators and Primitives) and 25 stopped at missing modules.
For example, ELF64 and Rotate need BitVec, Linux Entry needs x86_64,
Linux Trees Sim needs linux_calls, Footprint Frame needs omega and Store
Graph first needs when. These results do not establish whether those
entries elaborate. Receiver resolution and legacy universe spelling are
the most frequent observed elaboration gaps.

## Wave 4 (`lib/c0` + `lib/std`) results

At base `ea7e1003d`, **21 new library slices** passed together, with
**1,705 physical LOC, 247 source declarations, 25 theorems, 0 axioms and
0 sorry**. Twelve come from C0 (1,224 LOC) and nine from std (481 LOC).
The entry also checks the three independent binder calculations against
each other, lowers assignments and variables, exercises both rotations,
and tests watch registration and requeueing. The compiler slices construct
IR. They do not establish native execution or compiler soundness.

### Cumulative checked coverage through Wave 5

Count each library source once, at its first passing fixture. This keeps
the larger Wave 1 Logic port and excludes later repeats, including Galois
which already passed in Wave 2. Only Store and Store Graph were new in
Wave 3. LOC includes comments, blanks and local helpers in each port.

| First checked | New sources | LOC | Decls | Theorems | Axioms |
|---|---:|---:|---:|---:|---:|
| Wave 1 | 7 | 592 | 99 | 62 | 0 |
| Wave 2 | 13 | 847 | 164 | 68 | 0 |
| Wave 3 | 2 | 52 | 12 | 0 | 0 |
| Wave 4 | 21 | 1,705 | 247 | 25 | 0 |
| Wave 5 | 13 | 412 | 99 | 65 | 0 |
| **Distinct library sources** | **56** | **3,608** | **621** | **220** | **0** |

Counting every fixture, including repeated ports, support and entry files,
gives 74 files, 4,572 LOC, 812 declarations and 301 theorems. Both counts
exclude Rust-only examples and generated declarations.

### Wave 4 project

Fixture names under `crates/k1-corpus/wave4/` match the last path component
of the source, with the same `.hthr` extension. Rows follow loader postorder.
Imports and namespaces do not count as declarations.

| Source under `lib/` or fixture | LOC | Decls | Theorems | Axioms | Checked slice |
|---|---:|---:|---:|---:|---|
| `support` | 70 | 15 | 3 | 0 | Bool, Option, List and Nat prerequisites |
| `std/bitvec/bitvec` | 79 | 14 | 1 | 0 | Indexed bits, conversions, OR and shifts |
| `std/data/nat_map` | 56 | 10 | 0 | 0 | Binary trie lookup and insertion |
| `std/data/incremental_cc` | 35 | 9 | 0 | 0 | Incidence rows, watch and move |
| `std/data/set/tree_finite_set` | 14 | 3 | 0 | 0 | Set trees, union and image |
| `std/data/set/tree_list_set_transfer` | 25 | 4 | 2 | 0 | Both conversions and list round trip |
| `std/bitvec/bitvec_rotate` | 18 | 4 | 2 | 0 | Both rotations and shift equations |
| `std/os/linux/elf64` | 119 | 14 | 3 | 0 | Static image, header length and entry bytes |
| `c0/k0_5_elf` | 57 | 5 | 2 | 0 | BSS header, 232-byte length and code suffix |
| `std/arch/x86_64/x86_64` | 98 | 15 | 2 | 0 | Register reads and writes, shift ops and SIB bases |
| `c0/c0` | 63 | 10 | 0 | 0 | Slots, statement IR, environments and atom evaluation |
| `c0/k0_5_dag` | 22 | 3 | 0 | 0 | Initialization, pointer step and node check |
| `std/arch/x86_64/x86_64_data_read` | 37 | 9 | 1 | 0 | Byte loads and SIB index round trip |
| `c0/c0_ir` | 51 | 7 | 1 | 0 | Slot addressing, load builders and Cmd |
| `c0/c0_func` | 32 | 3 | 0 | 0 | Slot length, FCmd and SysV initial environment |
| `c0/c0_high` | 210 | 19 | 11 | 0 | Environment laws, expression and command lowering, fuel bound |
| `c0/k0_5_arena` | 161 | 17 | 0 | 0 | Binder counts and full validator command body |
| `c0/k0_5_whnf` | 231 | 17 | 0 | 0 | Context, arena, substitution frames and rebuilding |
| `c0/k0_5_core` | 138 | 48 | 0 | 0 | Labels, allocation, substitution and binder helpers |
| `c0/k0_5_conv` | 117 | 17 | 0 | 0 | Fuel, depth, context and conversion helpers |
| `c0/k0_5_check` | 117 | 12 | 0 | 0 | Sort inference, checking and leaf cases |
| `c0/k0_5_parse` | 25 | 7 | 0 | 0 | Whitespace and ASCII digit predicates |
| `entry` | 40 | 13 | 13 | 0 | Cross-module computation and equality checks |
| **Whole project** | **1,815** | **275** | **41** | **0** | **23 files** |

`support` installs the omega prefix of 57 declarations, 50 opaque.
The CLI wrote **332 declarations** in 214,087 bytes and replayed **493
environment entries** including generated entries. The test pins each
file's source and emitted counts, checks the shared import order and
rejects axioms in the syntax, stream and replayed environment.

```sh
cargo build --bin heather-k1
w=crates/k1-corpus/wave4
k=target/debug/heather-k1
"$k" check --root "$w" "$w/entry.hthr" --wire-out /tmp/wave4.k1w
"$k" replay /tmp/wave4.k1w
cargo test -p heather-k1-corpus --test wave4 -- --nocapture
```

BitVec uses an indexed Boolean spine with low bits first. Parity and
halving use `var` and counted `for` loops. Shifts update a local `mut`
parameter, and rotation uses saturating subtraction implemented by
predecessor iteration. These implementations are intended for small
fixtures. Halving now costs a loop over the input. The trie similarly
uses structural fuel initialized to the key in place of `decreases`.
C0 uses `Type` for Env, receiver calls for slot comparisons, named
constructor arguments for loads and `j` for environment update laws.
Fuel bounds use `by omega`. List congruence uses `by rw`.

### C0 whole-file syntax sweep

On the same 74 unedited `lib/c0/*.hthr` inputs (174,428 lines), scanner yield
rose from **48/74 to 63/74**. The record fix alone reached 51/74 because
one of the four affected files also uses `rewrite`. Bare proof positions
now become `by omega`. Eleven files still flag general rewrites, including
one with argument-bearing omega calls. Conversion was byte-idempotent
on all 1,816 library files.

Running the CLI on every converted file, including flagged ones, raised
both **parse and format/reparse from 57/74 to 74/74**. All 74 formatted
outputs also passed `fmt --check`. These counts measure syntax only.
See the [diagnostics and reproduction steps](../../crates/syntax-v2/c0_74.md).
Import resolution and proof checking remain separate work.

### Historical Wave 4 whole-file probes and remaining gaps

At the Wave 4 base, 48/74 C0 files (64.9%) had no lexical blocker. For each
clean file, convert the complete entry from `lib/c0` with the following
command, keeping the root fixed. Only the first diagnostic is counted.
The root contains the Wave 4 slices, so a missing import measures the
available dependencies and file layout.

```sh
python3 scripts/k1-migrate.py --input lib/c0/k0_5_check.hthr --check --root "$w" --k1 "$k" >/dev/null
```

Before the inferred binding edit, **30** stopped at the typed `have`
requirement and only **4** reached missing imports. The converter now
uses `let` for a single inferred `have` name, preserving annotated proofs.
It also lowers simple tail choices such as `if l.same(r) { one } else
{ one.add(r, id) }` to Boolean matches. Assignments and statement branches
are left alone. The self-test passed and applying conversion twice was
byte-stable on all 1,816 library files.

* **27 missing imports** after conversion. List, Nat and Bool account for
  7, 5 and 4 respectively. Their definitions live together in support.
  Three need x86_64_fetch and three need c0_high_state. The other five
  need c0_asm, linux_x86_64_entry, k0_spec, k0_batch or k0_domain_proj.
  First expose the foundations by their original paths, then bring up
  machine semantics and the K0 specification before retrying proof files.
* **21 syntax-v2 failures**. Nine expected a closing parenthesis at an
  equality token, four expected a semicolon at an opening brace, two
  stopped at a closing brace, two rejected the field name `by` in
  `op.by(...)`, two expected a dependent arrow before a dot, one stopped
  at a colon and one exceeded parser nesting. No whole clean entry passed.
  The other 26 C0 files still have lexical blockers such as explicit
  omega calls, general rewrites and complex records.
* **elab-v2 and checking limits observed during slicing**. The value
  conditional in CCApart reported unsupported expression. The recursive
  expression compiler needs `generalizing (dst)` because children use
  different destinations. Direct `by rw(ih)` on the tree round trip missed
  the occurrence under enumeration, so the port factors out congruence.
  Omega needed explicit arithmetic goals for the leaf cases of
  `hexpr_fuel_ge1`. The original 176-byte ELF list hit K1 depth and
  local chunk bindings hit fuel. Six top-level block functions let both
  header lengths and both entry-offset proofs check.

Among the ten standard candidates probed with this root, eight stopped
at imports. Rotate needs nat, ELF64 needs list, Linux Entry needs
x86_64_block, Linux Trees Sim needs linux_calls, Deep needs itree, and
Transfer, Galois and Footprint Frame need logic. Formal Topology hit
the reserved name `inductive`. Incremental CC stopped at record update
syntax, replaced with explicit construction in its port.

## Wave 5 rewrite continuations

The base is `a5b00558b`, including DZ `99382f35c` and EA `f60e37c38`.
The unmodified scanner still reported 63/74 clean C0 and 87/423 clean std.
Twelve of the thirteen sources below had rewrite diagnostics on that base.
String is an additional consumer of Char. Its single closing rewrite already
converted. These are checked slices, with helpers included in the counts.
Whole-file measurements follow separately.

| Source under lib (omit .hthr) | LOC | Decls | Thms | rewrite | rw_then | omega | Checked portion |
|---|---:|---:|---:|---:|---:|---:|---|
| c0/k0_domain_tok | 35 | 5 | 4 | 2 | 1 | 6 | Chain monotonicity by induction, generalized over the domain, reflexivity and transitivity |
| std/algo/regalloc | 48 | 10 | 4 | 1 | 1 | 0 | Live ranges, maximum endpoint extraction and both cons equations |
| std/data/robin_hood | 39 | 8 | 4 | 2 | 0 | 0 | Nested option lookup and key projection for occupied and empty slots |
| std/relation/relation | 20 | 6 | 4 | 2 | 0 | 0 | Composition via EA’s `∃`, both directions of both identity laws |
| std/tactic/bitblast | 13 | 4 | 4 | 3 | 1 | 0 | Layout congruence, equality reflection and Boolean conjunction |
| std/tactic/bitvec_omega | 28 | 8 | 8 | 4 | 1 | 7 | Cancellation, extension, bounds and sign addition |
| std/tactic/cdcl_replay_complete | 8 | 2 | 2 | 0 | 1 | 3 | Case and head fuel inequalities |
| std/tactic/hgrind_core | 16 | 5 | 5 | 3 | 1 | 0 | Reflexivity, function and argument congruence and Nat comparison |
| std/tactic/omega | 29 | 6 | 4 | 3 | 1 | 0 | Truncating dot product and certificate transport generalized over arithmetic operations and order |
| std/tactic/solver_auto_path | 19 | 6 | 6 | 4 | 2 | 0 | Six short-circuit and negation rules |
| std/text/char | 33 | 9 | 2 | 1 | 0 | 0 | Scalar bounds and surrogate exclusion as inequalities, code projection and tests |
| std/text/regex/longest | 65 | 17 | 11 | 1 | 1 | 2 | DFA longest scan, initialization, step equations and best-length bounds |
| std/text/string | 59 | 13 | 7 | 0 | 1 | 2 | Projection, injectivity, append and length |
| **New sources** | **412** | **99** | **65** | **26** | **11** | **20** | |
| support | 63 | 10 | 2 | 0 | 0 | 1 | Boolean operations, lists, options, pairs, Nat comparison and arithmetic |
| entry | 15 | 1 | 1 | 0 | 0 | 0 | Use HGrind reflection to prove a solver path equation |
| **Project** | **490** | **110** | **68** | **26** | **11** | **21** | **0 axioms, 0 sorry** |

Counts are tactic invocations, including multi-rule calls once. The Rust
test pins the loader order, canonical formatting and counts. It rejects
source and emitted axioms and checks every replayed environment entry.
The shared project emitted 167 declarations including 57 arithmetic
declarations. Replay produced 199 environment entries including generated
names. All 15 files passed individual check, replay and format checks.
With test binaries prebuilt, 27 corpus tests passed under the limits below.
Clippy passed with warnings denied.

```sh
cargo build -p heather-k1-cli
w=crates/k1-corpus/wave5
k=target/debug/heather-k1
for f in "$w"/*.hthr; do
    "$k" fmt "$f" --check || exit 1
    "$k" check --root "$w" "$f" --wire-out /tmp/wave5.k1w || exit 1
    "$k" replay /tmp/wave5.k1w || exit 1
done
cargo test -p heather-k1-corpus --no-run
(ulimit -v 8388608 -t 120 -c 0 && cargo test -p heather-k1-corpus -- --test-threads=4)
cargo clippy -p heather-k1-corpus --all-targets -- -D warnings
python3 - <<'PY'
from pathlib import Path
import runpy
convert = runpy.run_path('scripts/k1-migrate.py')['convert']
files = list(Path('lib').rglob('*.hthr'))
for path in files:
    out = convert(path.read_bytes().decode())[0]
    assert convert(out)[0] == out, path
print(len(files))
PY
```

### What still needs work

* **Tactic dispatch and inference.** A bare `rewrite(h, k)` parsed but
  reported unknown name. Statement syntax lowers to the same ordinary
  call. Use `by rewrite(h, k)` or `by rw_then(h, k)`. Tactic arguments
  reject the legacy `in :=` label at `Define`. The continuation is inferred
  before the residual goal is known. `Refl()` reported missing equality
  type, so use `Refl(endpoint)` or close with `by rw`. A legacy `sym(h)`
  without imports reported unknown name. Reverse rules accept `-h`.
* **Matching under definitions.** Rewriting the acceptance test inside
  `next_best` and the lookup inside `slot_key` left the original goal
  unchanged. Factor the match into a function with the discriminant as
  an explicit argument. The same approach works for `extract_max_hi`.
  Rewriting under `MkString` in nested matches also missed, so use J.
  In the chain base case the rule needed `i + Zero` to match the branch
  exactly. Literal `i + 0` left a residual. In `below_arith`, a proof of
  `p < top + 0` gave an endpoint mismatch for `p < top`. Normalize the
  bound with omega before transport.
* **Arithmetic.** The standalone DFA initially reported “Nat Add requires
  omega arithmetic”. Support now proves an addition law first. Subtraction
  in `i + (j - i)` reported unsupported expression. The C0 port constructs
  the distance and its equality by induction on the lower index. Omega
  rejected the projected distance in a constructor goal and the Boolean
  match inside the DFA bounds. Pass Nat arguments to separate arithmetic
  lemmas. The C0 proof takes the two order laws as parameters. Instantiating
  them with the full token closure remains open.
* **Types and syntax.** Parenthesize inequalities inside generic arguments
  such as `Outside<(code < 55296), (57344 <= code)>` to avoid “expected
  identifier, found Nat”. A Sort-valued relation field in the generic
  arithmetic record produced `K1 Level`. Passing the order separately
  checks. The certificate slice leaves signed arithmetic abstract.

### Whole-file sweep

The scanner now balances delimiters in rewrite arguments and proof
suffixes, retains comments, removes the final argument label, and turns
simple reversed names or projections into negative rules. Closing
reflexivity and an empty statement suffix use `by rw`. For block-final
`omega(h1, h2)` K1 reads the local context, so the converter drops a
selection of plain names. Expressions and commented selections still need
review. No conversion establishes that the resulting proof checks.

For `in := hyp`, the original elaborator transports the hypothesis
forward. To prove the resulting goal, reverse the order and direction of
the rules. For example, `rewrite(p, q, in := h)` becomes
`by rewrite(-q, -p, h)`. Multi-rule transports with complex arguments
remain flagged. This translation requires an expected goal and may miss
when several occurrences coincide. A trailing `at := 2` on one rule
becomes a zero-based `(rule, 1)`. Lists and ambiguous selections need
review. This moved the first error in `bitvec_shift_nat` from the named
argument at line 107 to standalone calc at line 185.

The second conversion was byte-identical for all 1,816 inputs. C0 went
from 11 files with rewrite findings (271 lines) and one with omega
findings (8 lines) to zero findings. In std, rewrite went from 166 files
to 2 and omega from 128 to 101 (1,904 lines). Instance declarations
still affect 86 files (625 lines) and monadic binds 55 (2,021 lines).
The scanner conservatively flags binds even when the parser accepts them.

Run `parse` on every converted input, including those with findings.
For each parse success run `check --root crates/k1-corpus/wave5` on the
unformatted conversion, then `fmt FILE --write`, parse again and run
`fmt FILE --check`. Count only the first failure per file.

| Directory | Inputs | Parsed and format-stable | Missing imports | Other check errors | Checked whole |
|---|---:|---:|---:|---:|---:|
| c0 | 74 | 74 | 74 | 0 | 0 |
| std | 423 | 185 | 181 | 2 | 2 |

Of 238 std parse failures, 146 expected a declaration at an identifier
(including class and section), 15 expected an expression at `<` (shifts
and `match <-`), 13 expected a semicolon at `for`, 10 expected a brace
at an identifier and 6 rejected standalone calc. Logic stopped at the
conjunction in `and_swap` and Pair at a dependent type mismatch. Erased
and Location checked directly. The import counts depend on this root.
Shared declarations in support do not supply standalone modules named
`logic`, `list` or `nat`. Providing these modules is the next step for
whole-file checking.

## EC A2 bare omega guard

The converter tracks balanced delimiters in masked source. It accepts a
standalone `omega;` after the proof separator in a theorem, lemma or
`have`, or a final `omega` directly after the opening brace or a semicolon
in their proof blocks or a `by` block. Nested value blocks do not inherit
proof status. A declaration named `omega` in the file or a possible local
binding earlier in the declaration suppresses conversion. This syntactic
check cannot resolve imported names or infer expected types.

Compared with the converter at `43f4bfe5c`, 267 of 1,816 migrated outputs
changed. All 1,816 were byte-identical on a second pass. Unclassified uses
such as `let k = omega;` and `f({ omega })` remain scanner findings, even
when a human could identify a proof. Clean counts fell from 74 to 62 in
C0, 157 to 144 in std and 881 to 798 overall. The Changed column below
compares each conversion with its input.

## EQ omega calls and shadowing

The converter now checks proof position and shadowing before replacing a
final call such as `omega(h1, h2)` with `by omega`. A selective import of
`omega` or a possible constructor named `omega` suppresses both bare and
call rewrites throughout the file. The scan is syntactic and cannot
resolve wildcard imports.

Compared with `39217443b`, 116 converted files differ. All 1,816 outputs
were byte-identical on a second pass. Clean files fell from 798 to 782.
The scanner reports `omega` in 464 files on 9,297 lines, up from 445 files
on 7,528 lines.

## Wave 6 collections and syntax

At `d1ef18479`, the 17 new slices all come from `lib/std/data/<name>.hthr`.
The ports use the same basenames in `crates/k1-corpus/wave6/`. Count a
library source once, excluding shared support and both integration files.

| Coverage | Sources or files | LOC | Decls | Theorems | Axioms | `sorry` |
|---|---:|---:|---:|---:|---:|---:|
| Wave 6 library slices | 17 | 481 | 107 | 58 | 0 | 0 |
| Wave 6 with support, collections and entry | 20 | 578 | 123 | 66 | 0 | 0 |
| Distinct sources through Wave 6 | 73 | 4,089 | 728 | 278 | 0 | 0 |
| All fixtures through Wave 6 | 94 | 5,150 | 935 | 367 | 0 | 0 |

| Source | Checked slice |
|---|---|
| `assoc` | Prepend, keys and shadowing lookup specialized to Nat keys |
| `bounded_list` | Empty state, peek and underflow preserving the input |
| `deque` | Cached lengths, emptiness and front plus reversed back |
| `fenwick` | Zero-default lookup, update, list sum, prefix and range sums |
| `indexed_heap` | Child indices, adjacency and order |
| `interval_tree` | Point intervals and closed overlap including touching endpoints |
| `list_annotate` | Option traversal constructing key/value rows, including failure |
| `list_window` | Drop, take, half-open windows and joining with an optional prefix |
| `min_heap` | Leftist tree rank and recursive size |
| `ring_buffer` | One-wrap addition and the bound that makes one wrap sufficient |
| `seg_tree` | Cached length, aggregate fallback and list slices via windows |
| `skew_list` | Tree root and preorder flattening |
| `slot_map` | Generation, clear, occupancy and occupied count |
| `sorted_vec` | Ordered insertion with duplicate suppression |
| `static_btree` | Nine-way child indexing and row separation |
| `triangular_probe` | Triangular offsets by iteration and the successor equation |
| `union_find` | Root indicator and counting below a bound using Fenwick lookup |

These ports check the operations above. Bounded list, deque and interval
omit the legacy erased validity fields. The checks do not establish those
representation invariants or correctness of the complete data structures.

Across 20 formatted files the harness counts 3 `rw`, 4 `rewrite`, 2
`rw_then`, 8 `omega`, 6 `nat_sub` calls (excluding its definition), 1
`calc`, 1 `linarith_chain`, 6 `for`, 5 `var` and 1 `mut`. Deque length
and first-child proofs require transparent unfolding. The deque projection
rule matches a pair containing `Zero` against literal `0`. Reverse reorders
named recursive arguments. Joined omits the recursive prefix so it resets
to Nil. Fenwick update applies a parenthesized match to the index.

### Verification and cache boundary

Built `heather-k1` from the base. All 20 files passed each command below
using a separate temporary wire file per input. The combined entry emitted
192 declarations (123 source plus 69 tactic declarations) and replayed
226 environment entries, including generated nominal slots.

```sh
out=$(mktemp -d)
for f in crates/k1-corpus/wave6/*.hthr; do
    wire="$out/${f##*/}.k1"
    target/debug/heather-k1 check "$f" &&
    target/debug/heather-k1 check "$f" --wire-out "$wire" &&
    target/debug/heather-k1 replay --arena "$wire" &&
    target/debug/heather-k1 fmt "$f" --check || exit 1
done
```

The Wave 6 integration test uses the production discovery order, arena
elaboration and reference wire replay. It checks tactic counts, formatting,
declarations, opacity, the subtraction recursor and absence of axioms.
The capped test and corpus Clippy with warnings denied passed.

The CLI checks from source. A separate temporary Rust driver called
`heather_k1_modules::build_file(cache, collections_path, None)` twice with
the same initially empty `K1DB/modules6/elab2` cache. The 13 library ports,
support and collections produced 15 misses cold and zero warm. Both runs
passed `verify_project_arena` and `verify_project_k1` with 100,000,000 fuel.
The full `entry.hthr` cache build stops at `indexed_heap` with
`declaration count`. The segment writer expects one declaration per source
row. The first omega and chain tactics install 57 and 12 extra declarations.
Keeping this arithmetic outside the shared support file preserves the
cacheable subgraph.

### Five migration friction points

1. **Nat subtraction.** Arena reports `unsupported expression` for infix
   `a - b`. Omega rejects `nat_sub(a,b) <= a` through a named definition.
   The port recurses on the subtrahend. A separate Rust probe checked
   definitional equality with `heather_k1_omega::nat_sub` under both lambdas
   and proved the bound with `NatArithLemmas::prove_and_add` on the direct
   core expression. The committed replay test checks the same recursor shape.
2. **Arithmetic installation order.** Defining heap children before the
   first omega call gave `K1 rejected declaration` for the adjacency proof.
   Structural addition recurses on the right and installed addition on the
   left. Put the first index inequality before both definitions.
3. **Rewrite search.** Rewriting the lookup in `root_bit` exposed an
   eliminator instead of a second visible `same(i,i)` call. Factoring out
   the indicator and supplying a proved continuation avoided the residual.
4. **Weighted endpoints.** A coefficient of two on `i <= j` yields
   `2*i <= 2*j`. Adding one to both endpoints still caused a
   `linarith_chain` endpoint mismatch. Prove the scaled comparison directly.
5. **Branch expressions.** A value-returning `if` in insertion, wrap and
   root lookup gave `unsupported expression`. Explicit Bool matches check
   inside the folds and preserve both outcomes.

### Converted standard library census

Of **423** inputs, **185 parsed and 238 failed**. Reproduce from the
repository root after building the CLI. Keep directory paths distinct
and include inputs even when the converter reports lexical blockers.

```sh
out=$(mktemp -d)
find lib/std -name '*.hthr' -type f | sort | while read -r f; do
    mkdir -p "$out/$(dirname "$f")"
    python3 scripts/k1-migrate.py --input "$f" --out "$out/$f" 2>>"$out/converter.log" || exit 1
    target/debug/heather-k1 parse "$out/$f" 2>>"$out/errors" || echo "$f"
done
```

Count each file once at its first error. For `expected declaration, found Ident`
split on the leading identifier, ignoring attached parameters. These 146
files account for **61.3%** of failures. The first five declaration forms
alone cover 92 files. Prioritize those headers, then binding matches and
tactic imports. These are first errors removed, with later errors unknown.

| Rank | Syntax form | Files | Example from converted input | Source under lib/std |
|---:|---|---:|---|---|
| 1 | Class | 23 | `class Clone<A> {` | core/clone |
| 2 | Instance | 20 | `instance(n: Nat) DecEq<Fin(n)> {` | data/fin |
| 3 | Section | 18 | `section<A: CommRing(≈, +, *)> {` | algebra/hurwitz |
| 4 | Export | 16 | `export import nat;` | num/numbers |
| 5 | Specification | 15 | `spec fn tri(k: Nat) → Nat {` | data/triangular_probe |
| 6 | Binding match | 14 | `match <- view(ty) {` | tactic/solver_auto_path |
| 7 | Tactic import | 13 | `import grind for tactics;` | os/linux/linux_world_co |
| 8 | Designation | 12 | `designation + at Nat := Nat::add` | num/nat |
| 9 | Legacy calculation | 10 | `calc {` | tactic/omega |
| 10 | Termination clause | 8 | `decreases n` | data/fenwick |
| 10 | Definition | 8 | `def U8_MOD: Nat = 256;` | bitvec/bitvec_bounds |
| 10 | Evidence | 8 | `evidence theorem List::map_pointwise<A, B>({xs: List<A>}):` | data/list_pointwise |
| 13 | Registration | 7 | `register def reflect_bitvec_lt: Reflection =` | tactic/reflect_bitvec |
| 14 | Private declaration | 6 | `priv fn Shrinks(a, b, x, y: Nat) → Type {` | arch/x86_64/x86_64_shorten_lands |
| 14 | Reserved field name | 6 | `struct CTerm { coeff: Int, var: Nat }` | tactic/cutsat_cert |

The 15 forms account for 184 files. The remaining declaration identifiers
are `codata` (5), `owned` (5), `generate` (2) and `interface` (1).
Of 15 expression errors at `Lt`, 14 are binding matches and one is a shift.
All 13 semicolon errors at `For` are imports. Eight of ten brace errors at
`Ident` are termination clauses, one is `varies` and one is a match motive.
The calculation total combines six standalone errors, three let bindings
and one argument at `LBrace`. Field name `var` splits evenly between
declarations and projections.

#### Exact first diagnostics

| Files | Parser message |
|---:|---|
| 146 | ``expected declaration, found Ident`` |
| 15 | ``expected expression, found Lt`` |
| 13 | ``expected ;, found For`` |
| 10 | ``expected {, found Ident`` |
| 6 | ``expected a delimited tactic block `by { ... }` instead of standalone `calc`, found Ident`` |
| 5 | ``expected a single-constructor `struct` declaration, found Ident`` |
| 4 | ``expected ;, found Ident`` |
| 3 | ``expected ;, found LBrace`` |
| 3 | ``expected field, found Var`` |
| 3 | ``expected identifier, found Var`` |
| 3 | ``expected pattern, found LAngle`` |
| 3 | ``expected {, found RBrace`` |
| 2 | ``expected ), found Invalid`` |
| 2 | ``expected ;, found RBrace`` |
| 2 | ``expected expression, found Invalid`` |
| 2 | ``expected {, found Comma`` |
| 1 | ``expected ), found Assign`` |
| 1 | ``expected ), found LBrace`` |
| 1 | ``expected ), found Pipe`` |
| 1 | ``expected ; or }, found Define`` |
| 1 | ``expected ; or }, found Ident`` |
| 1 | ``expected expression, found Gt`` |
| 1 | ``expected expression, found Le`` |
| 1 | ``expected expression, found Plus`` |
| 1 | ``expected field, found Const`` |
| 1 | ``expected identifier, found By`` |
| 1 | ``expected identifier, found Fn`` |
| 1 | ``expected identifier, found Implicit`` |
| 1 | ``expected identifier, found LBrace`` |
| 1 | ``expected lambda parameter, found RParen`` |
| 1 | ``expected {, found Assign`` |
| 1 | ``expected {, found Colon`` |

## Yield by directory

Lines count physical source lines including comments and blanks. Changed counts all files with edits, including blocked files. Clean means zero diagnostics. The root module `lib/kernel_model.hthr` is separate from the three files under `lib/kernel_model/`. All paths below are relative to `lib/`.

| Scope | Files | Lines | Changed | Clean | Yield | Leading blockers (files) |
|---|---:|---:|---:|---:|---:|---|
| _tests | 766 | 116621 | 712 | 339 | 44.3% | omega (122), mut (99), def (84) |
| c0 | 74 | 174428 | 74 | 62 | 83.8% | omega (12) |
| kernel_model | 3 | 1933 | 3 | 1 | 33.3% | monadic bind (1), generate (1), partial (1) |
| kernel_model.hthr | 1 | 4 | 0 | 0 | 0.0% | export (1) |
| lang | 182 | 125214 | 178 | 85 | 46.7% | omega (75), def (10), by auto_path (6) |
| native | 367 | 251894 | 357 | 152 | 41.4% | omega (121), mut (33), complex record (25) |
| std | 423 | 260125 | 403 | 143 | 33.8% | omega (134), instance (86), monadic bind (55) |
| Total | 1816 | 930219 | 1727 | 782 | 43.1% | omega (464), def (168), mut (145) |

## Twenty most widespread blockers

Ranked by distinct files, then by distinct (file, line) pairs. A construct counts once per line even when repeated. A line can contain several constructs. The scanner masks comments, quoted strings and character literals before matching. Multiline constructs count at their leading token, nested recursion at the field occurrence. Direct `omega` and `linarith` references exclude imports, declarations and `by` calls. Omega proofs lowered by the converter are also excluded. The monadic bind row covers `<-` and `←`.

| Construct | Files | Lines |
|---|---:|---:|
| `omega` | 464 | 9297 |
| `def` | 168 | 941 |
| `mut` | 145 | 1630 |
| `instance` | 113 | 708 |
| `monadic bind` | 103 | 5338 |
| `owned` | 92 | 746 |
| `register` | 80 | 288 |
| `runtime` | 74 | 571 |
| `calc` | 65 | 558 |
| `generate` | 61 | 309 |
| `while` | 60 | 220 |
| `for` | 53 | 209 |
| `by cs_grind` | 51 | 414 |
| `section` | 47 | 126 |
| `class` | 46 | 155 |
| `linarith` | 45 | 898 |
| `complex record` | 45 | 118 |
| `export` | 31 | 194 |
| `evidence` | 31 | 167 |
| `designation` | 30 | 117 |

### Additional probes

| Construct | Files | Lines |
|---|---:|---:|
| `by omega` | 1 | 4 |
| `by linarith` | 0 | 0 |
| `by rw` | 0 | 0 |
| `by simp` | 2 | 21 |
| `by bv_decide` | 9 | 209 |
| `by grind` | 12 | 127 |
| `mutual` | 0 | 0 |
| `nested inductive` | 1 | 1 |

## Wave 1 — 50 standard-library candidates

These 14,007 lines had zero scanner findings at Wave 1 selection. 49 files change automatically. Start with rows 1–4, then proceed in order as prerequisites become available. Prioritize non-tactic directories. Among modules whose clean non-tactic imports are scheduled, pick fewer direct imports first, then shorter files, then path. Import matching uses the last module name before a selective import, including for `super::` paths. This approximates explicit dependencies and does not resolve re-exports or implicit names.

The last column lists direct imports outside the wave. Provide or port these before the corresponding row. The most shared are `nat` (31), `list` (28), `bool` (20), `option` (19), `bitvec` (12), `itree` (9). Counts in parentheses are direct consumers. The 50 are candidates for minimal local edits. A standalone build of all 50 requires those dependencies.

| Order | Path under `lib/std/` | Lines | Outside imports |
|---:|---|---:|---|
| 1 | `core/pair.hthr` | 18 | — |
| 2 | `core/erased.hthr` | 27 | — |
| 3 | `machine/location.hthr` | 77 | — |
| 4 | `core/logic.hthr` | 381 | — |
| 5 | `core/option_result.hthr` | 15 | option, result |
| 6 | `data/set/set_ops.hthr` | 30 | bool, string |
| 7 | `bitvec/bitvec_rotate.hthr` | 53 | bitvec, nat |
| 8 | `locale/nucleus.hthr` | 73 | frame |
| 9 | `data/tree.hthr` | 195 | list, nat |
| 10 | `relation/relation_function.hthr` | 16 | bool, relation, relation_props |
| 11 | `data/certified_lookup.hthr` | 66 | list, option |
| 12 | `itree/itree_trace.hthr` | 942 | itree, nat |
| 13 | `os/linux/linux_x86_64_entry.hthr` | 78 | bitvec, list, x86_64, x86_64_block |
| 14 | `os/linux/elf64.hthr` | 97 | bitvec, list, nat |
| 15 | `itree/itree_deep.hthr` | 114 | itree, nat |
| 16 | `os/linux/linux_calls.hthr` | 160 | bitvec, list, nat |
| 17 | `locale/formal_topology.hthr` | 241 | frame, order, relation_props |
| 18 | `itree/itree_sim.hthr` | 551 | itree, nat |
| 19 | `machine/path.hthr` | 788 | list, option |
| 20 | `arch/x86_64/x86_64_shorten.hthr` | 112 | bool, list, nat, x86_64_asm, x86_64_asm_runs |
| 21 | `parser/core.hthr` | 150 | list, nat, result |
| 22 | `locale/presentation.hthr` | 157 | frame, order, relation_props |
| 23 | `itree/call_system.hthr` | 382 | itree, list, transition |
| 24 | `data/set/tree_list_set_transfer.hthr` | 87 | finite_set, list, list_finite_set, list_setoid, tree_finite_set |
| 25 | `algebra/galois.hthr` | 109 | algebra_rel, fixpoint, lattice, order, relation_props |
| 26 | `itree/itree_state.hthr` | 122 | itree, nat, option |
| 27 | `bitvec/bitvec_zero_mask.hthr` | 186 | bitvec, bitvec_nat, bitvec_shift_nat, bool, nat |
| 28 | `bitvec/bitvec_resize.hthr` | 558 | bitvec, bitvec_nat, bool, list, nat |
| 29 | `data/set/set_solve.hthr` | 694 | bool, dec_set, list, nat, option |
| 30 | `itree/coitree_bridge.hthr` | 730 | coitree, coitree_eutt, itree, nat |
| 31 | `arch/x86_64/x86_64_walk.hthr` | 309 | bool, list, nat, option, string, tactic |
| 32 | `os/linux/linux_trees.hthr` | 318 | bitvec, itree, list, nat |
| 33 | `os/linux/linux_trees_sim.hthr` | 97 | itree |
| 34 | `arch/x86_64/x86_64_kept.hthr` | 336 | bitvec, bool, list, option, x86_64, x86_64_block |
| 35 | `crypto/sha2.hthr` | 418 | bitvec, bool, list, nat, option |
| 36 | `relation/labelled_transition.hthr` | 467 | list, nat, option, relation, transition |
| 37 | `data/egraph.hthr` | 1363 | bool, list, nat, nat_map, option |
| 38 | `data/store_graph.hthr` | 118 | bool, list, nat, omega, option, store, when |
| 39 | `data/egraph_incremental_extract.hthr` | 180 | bool, egraph_extract, list, nat, nat_map, option |
| 40 | `data/incremental_cc.hthr` | 201 | backtrack_union_find, bool, list, nat, nat_map, option |
| 41 | `os/linux/linux_world_while.hthr` | 231 | bool, coitree, coitree_eutt, itree, linux_world, linux_world_co |
| 42 | `arch/x86_64/x86_64_fetch.hthr` | 276 | bitvec, bool, list, nat, option, relation, x86_64 |
| 43 | `machine/word_repr.hthr` | 307 | bitvec, bool, list, nat, option, stored, string |
| 44 | `machine/footprint_frame.hthr` | 89 | bool, footprint, memory, nat, omega, pcm, span_set, vector |
| 45 | `parser/combinators.hthr` | 404 | contracts, diagnostics, list, nat, option, result |
| 46 | `data/store_path.hthr` | 467 | bool, list, list_pointwise, list_window, nat, option, store |
| 47 | `locale/real_point.hthr` | 163 | creal, frame, int, nat, order, rat, real_locale, relation_props |
| 48 | `parser/primitives.hthr` | 190 | contracts, int, list, nat, omega, option, result |
| 49 | `arch/x86_64/x86_64_asm_table.hthr` | 616 | bitvec, bool, list, nat, x86_64, x86_64_asm, x86_64_asm_runs, x86_64_block, x86_64_layout, x86_64_stack |
| 50 | `data/egraph_session.hthr` | 248 | backtrack_union_find, bool, egraph_extract, egraph_rewrite, egraph_search, list, nat, nat_map, option |

## Subsequent waves

1. Extend the checked foundation slices as consumers need them. Prioritize import loading, then BitVec and ITree. Recheck consumers after each dependency lands.
2. Take the remaining clean standard modules, including tactic infrastructure once its APIs are available. Address instances, definitions and monadic binds, then rescan the blocked standard modules.
3. Migrate `kernel_model` and the clean portions of `lang` and `c0` as imports resolve. Defer native ownership, mutation and loops to a dedicated pass. Use matching tests throughout and review negative fixtures separately.

## Interpretation and limits

The converter preserves function headers and generic applications such as
`List<Nat>`. It normalizes simple theorem expression bodies to blocks and
simple equality goals to `=`. Both spellings already parse. A global change
from `==` would risk turning equality into a named argument inside calls.
It also converts binding delimiters, simple records and their local
constructors without value parameters, one-level qualified declarations,
receiver markers, single typed lambdas and bare reflexivity. These are
lexical conventions and cannot resolve shadowing. Review the output before
porting callers. A legacy `def` stays flagged because choosing a function
signature and reduction behavior needs review.

The directory tables are lexical estimates. The individual wave reports
record parser, elaborator and kernel runs separately. Contextual names can resemble keywords,
and the nesting heuristic can miss aliases or complex headers. Import
availability, implicit arguments, proof terms and intentionally invalid
tests all affect actual migration effort.
