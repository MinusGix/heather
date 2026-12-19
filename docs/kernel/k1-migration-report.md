# Legacy Heather to K1 migration yield

At `c2b4a473b`, **591 of 1,816 files (32.5%)** have no detected surface blocker. Of these, 567 need automatic edits and 24 pass through unchanged. Start with the four import-free modules in wave 1. Only those four can be scheduled without first arranging dependencies.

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

## Yield by directory

Lines count physical source lines including comments and blanks. Changed counts all files with edits, including blocked files. Clean means zero diagnostics. The root module `lib/kernel_model.hthr` is separate from the three files under `lib/kernel_model/`. All paths below are relative to `lib/`.

| Scope | Files | Lines | Changed | Clean | Yield | Leading blockers (files) |
|---|---:|---:|---:|---:|---:|---|
| _tests | 766 | 116621 | 709 | 306 | 39.9% | omega (139), mut (99), def (84) |
| c0 | 74 | 174428 | 74 | 48 | 64.9% | omega (14), rewrite (11), complex record (4) |
| kernel_model | 3 | 1933 | 3 | 1 | 33.3% | monadic bind (1), rewrite (1), generate (1) |
| kernel_model.hthr | 1 | 4 | 0 | 0 | 0.0% | export (1) |
| lang | 182 | 125214 | 178 | 47 | 25.8% | omega (81), rewrite (77), def (10) |
| native | 367 | 251894 | 357 | 105 | 28.6% | rewrite (130), omega (126), mut (33) |
| std | 423 | 260125 | 403 | 84 | 19.9% | rewrite (167), omega (138), instance (86) |
| Total | 1816 | 930219 | 1724 | 591 | 32.5% | omega (498), rewrite (466), def (168) |

## Twenty most widespread blockers

Ranked by distinct files, then by distinct (file, line) pairs. A construct counts once per line even when repeated. A line can contain several constructs. The scanner masks comments, quoted strings and character literals before matching. Multiline constructs count at their leading token, nested recursion at the field occurrence. Direct `omega` and `linarith` references exclude imports, declarations and `by` calls. The monadic bind row covers `<-` and `←`.

| Construct | Files | Lines |
|---|---:|---:|
| `omega` | 498 | 10344 |
| `rewrite` | 466 | 4566 |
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
| `complex record` | 50 | 129 |
| `section` | 47 | 126 |
| `class` | 46 | 155 |
| `linarith` | 45 | 898 |
| `export` | 31 | 194 |
| `evidence` | 31 | 167 |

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

These 14,007 lines have zero scanner findings. 49 files change automatically. Start with rows 1–4, then proceed in order as prerequisites become available. Prioritize non-tactic directories. Among modules whose clean non-tactic imports are scheduled, pick fewer direct imports first, then shorter files, then path. Import matching uses the last module name before a selective import, including for `super::` paths. This approximates explicit dependencies and does not resolve re-exports or implicit names.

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

1. Port shared foundations such as `bool`, `nat`, `option`, `list` and `bitvec` in dependency order wherever the first wave needs them. Prioritize proof support for direct `omega` and `rewrite`. Recheck consumers after each dependency lands.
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

The directory tables are lexical estimates. The clean count is unchanged
even though more files receive edits. Only the real-check table records
parser, elaborator and kernel runs. Contextual names can resemble keywords,
and the nesting heuristic can miss aliases or complex headers. Import
availability, implicit arguments, proof terms and intentionally invalid
tests all affect actual migration effort.
