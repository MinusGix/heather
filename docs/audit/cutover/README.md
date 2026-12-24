# Cutover Loss Audit: `legacy-final-2026-12` vs K1 (`origin/master`)

- **Before (`legacy-final-2026-12`):** `c2f4c5bd9c2843968b07a53b431d6c911b559959` (tag `e00bd8b01`)
- **After (`origin/master` audit baseline):** `39bdada8724676dc062f6c8f508e2fd1701de959`
- **Cutover commit:** `749bda19a0fc87d941f8ab99521d950ebf3d0b01`
- **Ledger coverage:** **3,014 / 3,014** legacy files (`1,827,653` lines) compared; **0 `unread`** rows ([ledger.tsv](ledger.tsv)).
- **Findings:** **216** surviving findings across 12 areas after adversarial opponent passes on every area (`2` whole findings removed: `S-07`, `LIB-A11`; `2` major sub-claims disproved in Area 5: `X-17` eval-vs-kernel oracle, `X-15` parallel-worker determinism; `79` findings reclassified).

---

## Executive Summary

### Counts by Area and Class (216 Findings; 3,014 Ledger Files)

Classes: **A** lost by accident · **B** decided to rebuild, not done · **C** partly there / weaker · **D** dropped on purpose · **E** replaced by something different · **F** actively rebuilding on `origin/claude/*`.

| # | Area | Ledger Files | Legacy Lines | Findings | A | B | C | D | E | F | Report |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | Language | 112 | 147,306 | 32 | 13 | 1 | 7 | 4 | 5 | 2 | [01-language.md](01-language.md) |
| 2 | Tactics & automation | 30 | 47,492 | 22 | 5 | 1 | 13 | 3 | 0 | 0 | [02-tactics.md](02-tactics.md) |
| 3 | Messages | 12 | 11,105 | 12 | 4 | 1 | 6 | 0 | 0 | 1 | [03-messages.md](03-messages.md) |
| 4 | Library (`lib/`) | 1,053 | 813,718 | 47 | 5 | 5 | 26 | 8 | 1 | 2 | [04-library.md](04-library.md) |
| 5 | Tests | 1,191 | 266,788 | 18 | 2 | 1 | 11 | 0 | 0 | 4 | [05-tests.md](05-tests.md) |
| 6 | Kernel & trust | 55 | 64,309 | 10 | 2 | 0 | 5 | 2 | 0 | 1 | [06-kernel-trust.md](06-kernel-trust.md) |
| 7 | Commands | 52 | 58,652 | 19 | 8 | 4 | 3 | 1 | 3 | 0 | [07-commands.md](07-commands.md) |
| 8 | Editors & web | 56 | 11,785 | 12 | 8 | 0 | 4 | 0 | 0 | 0 | [08-editors-web.md](08-editors-web.md) |
| 9 | Performance | 132 | 342,093 | 12 | 3 | 0 | 7 | 2 | 0 | 0 | [09-performance.md](09-performance.md) |
| 10 | Native programs | 228 | 41,100 | 10 | 3 | 3 | 1 | 1 | 2 | 0 | [10-native-programs.md](10-native-programs.md) |
| 11 | Docs, examples, scripts & CI | 93 | 23,305 | 13 | 8 | 1 | 3 | 0 | 1 | 0 | [11-docs-examples-scripts-ci.md](11-docs-examples-scripts-ci.md) |
| 12 | Since the cutover | (git log) | — | 9 | 1 | 0 | 2 | 4 | 0 | 2 | [12-since-cutover.md](12-since-cutover.md) |
| **Total** | | **3,014** | **1,827,653** | **216** | **62** | **17** | **88** | **25** | **12** | **12** | |

Ledger file counts by primary class (`ledger.tsv`, 3,014 rows): **D** `1,819` (includes 1,191 retired test files and retired legacy IR/kernel files), **A** `459`, **C** `310`, **(intact)** `250`, **F** `92`, **B** `53`, **E** `31`.

### The 25 Losses That Hurt Most (Ordered by Impact on Heather Authors)

1. **Silent miselaboration of dead `Surface` syntax and silent no-op `register simp`** ([L-10](01-language.md), [L-11](01-language.md), [L-25](01-language.md), [L-32](01-language.md), [T-07](02-tactics.md), **A/C**): 49 of 73 `Surface` variants in `syntax-v2` have zero consumers in `elab-v2-arena` and ~20+ compile with wrong semantics. Example: `Rect(h := x, w := y)` swaps fields positionally, `let { a, b } := e;` drops all bindings, `codata` becomes `inductive`, and `register simp` is accepted without typecheck and never read (affecting 7 live lines in `lib/`).
2. **No LSP / editor support and stale syntax highlighters** ([E-01](08-editors-web.md)–[E-11](08-editors-web.md), **A/C**): `heather lsp` was deleted with no K1 replacement (`origin/claude/editor` is design-only), breaking Zed and VS Code integrations. Example: zero hover, goal display, diagnostics, completion, or go-to-definition, and 16 K1 keywords (`theorem`, `inst`, `coinductive`, `corec`, `by`, etc.) are unhighlighted in Tree-sitter/Zed/VS Code.
3. **Live post-cutover kernel soundness bug (`slots.rs`) and unpinned conversion-irrelevance memo (`vm.decided`)** ([K-09](06-kernel-trust.md), [X-04](05-tests.md), **F/C**): `crates/k1-arena/src/slots.rs:58-70` accepts a proof of `1 = 0` on `39bdada87` (fix in flight on `origin/claude/nice-einstein-bw01bs`), and `crates/k1-arena/src/judge.rs:310-321` memoizes conversion verdicts by `(spell(x), spell(y))` without `ty` with no test checking that `Unit`/`Squash` irrelevance cannot leak to `Nat`.
4. **No `match h: e { ... }` equation convoy** ([L-12](01-language.md), **B**, **386** legacy files): Case-splitting on any non-variable expression forces manual convoy lambdas because K1 drops the `h : e = C(x)` equality witness. Example: `match h: lookup(m, k) { Some(v) => ... }` fails to elaborate.
5. **No `omega(h...)` explicit fact arguments and weaker `Int` linear arithmetic** ([T-09](02-tactics.md), **C**, **301** legacy files / 5,921 occurrences): `by omega(h1, h2)` rejects explicit fact arguments, and `k1-omega` drops general `Int` linear combinations/negation that legacy `omega` closed. Example: `by omega(Nat::add_comm(a, b))` fails.
6. **`rw` / `rewrite` missing `in := hyp`, chained `rewrite h1, h2;`, `at := [...]`, and setoid `≈` rewriting** ([T-06](02-tactics.md), **C**, **177** + **116** legacy files): Rewriting works only on the whole goal equality, not inside hypotheses or at selected occurrences (`origin/claude/design-goals` addresses part of this). Example: `rewrite h in := hgoal;` fails.
7. **Missing `absurd`, `cong(p)` anti-unification, `known`, and `Decide<G>` in `by decide`** ([T-08](02-tactics.md), [T-16](02-tactics.md), [L-17](01-language.md), **A/C**, **449** + **159** + **140** legacy files): Everyday proof glue disappeared and `by decide` ignores `Decide<G>` instances. Example: `absurd(h, hnot)` and `cong(f(x) == f(y))` must be hand-assembled.
8. **Single-error stop-on-first-failure, bare `"no instance"` diagnostics, and no error codes / lints / warnings** ([M-01](03-messages.md)–[M-03](03-messages.md), [M-07](03-messages.md), [M-09](03-messages.md), [C-06](07-commands.md), [C-07](07-commands.md), **A/C**): Checking halts on the first error, typeclass search prints `"no instance"` with no goal or candidate list, and all 20 lints, unused-import warnings, and `heather explain` are gone. Example: an unused `import` produces zero warnings and a broken file reports 1 error instead of all errors.
9. **53 `lib/std/data/` structures hollowed out to 3%–45% of legacy theorems, plus degraded `std/algo/`** ([LIB-B01](04-library.md)–[LIB-B08](04-library.md), **C/A**): Pure functional proofs (not just `owned fn`) vanished across trees, maps, tries, heaps, union-find, e-graphs, and `list_window` (115 importers). Example: `eytzinger` (67T→4T), `interval_tree` (153T→5T), `backtrack_union_find` (108T→4T, 42 imp), `xor_filter` downgraded to 1-bit `Bool`, `collection_api` has 0 instances, `dijkstra` uses linear scan, and `regalloc` replaced its proof with quadratic `check_alloc` while dropping `regalloc_zero_spills_of_pressure_le_k`.
10. **28 ported `lib/std/tactic/` engines disconnected from live `by`, `Tac<A>` gutted, and `solver_*`/`hgrind` gone** ([LIB-B13](04-library.md)–[LIB-B15](04-library.md), [T-13](02-tactics.md), [T-17](02-tactics.md), **C/A/B**): Only `bool_taut`, `bv_decide`, `ground`, and `arith/ring` connect `lib/std/tactic/` to live `by`, while `TacHost` shrank from 53 requests / 10,000 budget to 19 requests / 64 budget. Example: `by norm_num`, `by sets`, `by mono`, `by wlog`, `by cs_grind`, and `solver_push_inv` (31 importers) do not work.
11. **`CReal` disconnected from algebra/analysis classes and all `CReal` transcendentals (`exp`, `sin`, `cos`, `log`) gone** ([LIB-A01](04-library.md), [LIB-A02](04-library.md), [LIB-A07](04-library.md), [LIB-A10](04-library.md), **C/B/A**): `CReal` lacks `OrderedField`/`CauchyComplete`/`OrderComplete` instances so none of master's generic calculus applies to reals, `UnifContOn::sup` was weakened to `Image::sup` with 2 extra hypotheses, and `real_atanh.hthr` is gone. Example: `CReal::exp`, `CReal::exp_deriv`, `CReal::log`, and `CReal::located_sup` do not exist.
12. **IEEE-754 floating-point verification truncated across 12 files** ([LIB-A03](04-library.md)–[LIB-A06](04-library.md), [LIB-A12](04-library.md), **C**): `lib/std/float/arith.hthr` keeps only 17 NaN/Inf theorems and zero `RoundsTo` correctness proofs; Higham `error_bound`/`gamma_prod`, `rec_sum_error`, `kahan_step`, Padé `exp_off_grid`, `Float::exp_total`, `window_rounds`, `next_up_spec`, and `RealExpr::enclose_has` are all missing. Example: `Finite::add_correct` and `Format::error_bound` have 0 hits on master.
13. **`by ring` on `=` (`Nat`/`Int`/`BitVec`) rejects hypothesis arguments and non-variable `Nat` atoms** ([T-12](02-tactics.md), **C**): While `by ring` over `CommRing` `≈` is stronger, the `=` path rejects hypotheses and compound `Nat` atoms. Example: `examples/first-steps/sums.hthr` had to replace clean `by ring` steps with manual lemmas.
14. **No non-first `self x: T` method receiver** ([L-19](01-language.md), **A**, **134** legacy files): Methods whose receiver is not parameter 0 cannot use dot syntax. Example: `fn insert(k: K, v: V, self m: Map<K, V>)` cannot be called as `m.insert(k, v)`.
15. **No `within W { ... }` scoped proof worlds** ([L-15](01-language.md), [T-21](02-tactics.md), **A**, **51** legacy files): `within Squash { ... }` and `within Dne { ... }` fail with `unknown name` (`Within`), forcing nested `ElimSquash` lambdas.
16. **Missing everyday syntax: `break`/`continue`/`return` in loops, pure return tuples, `def x = e;`, `instance(n: Nat)`** ([L-18](01-language.md), [L-24](01-language.md), [L-28](01-language.md), [L-31](01-language.md), **A/C**): Common imperative and declaration forms fail. Example: `instance(n: Nat) Eq<BitVec(n)>` (28 files), `while ... { if done { break; } }` (37 files), `def x = 1;` and `(a, b)` pure return tuples (21 files) are rejected.
17. **No `decreases` on `theorem`, no lexicographic `decreases (m, n)`, and no mutual `decreases`** ([L-22](01-language.md), [X-09](05-tests.md), **C/B**): Only single-`Nat` measures on non-mutual `fn` work. Example: `theorem ack_pos(m, n: Nat) decreases (m, n)` is refused.
18. **`CoTree` bumped from `Sort(0)` to `Sort(1)` and `Eutt` weakened to trace equivalence** ([K-08](06-kernel-trust.md), [LIB-A13](04-library.md), [LIB-A08](04-library.md), **C**, **34** legacy files): Existential `State: Sort` forces `CoTree<R>(E) : Sort(1)`, so `List<CoTree<...>>` and `Option<CoTree<...>>` no longer typecheck, and `Eutt::{mrec,rec}_cong` is gone.
19. **No verified native executable / `.o` compiler pipeline for real programs** ([N-01](10-native-programs.md)–[N-07](10-native-programs.md), [LIB-C08](04-library.md), [LIB-C11](04-library.md)–[LIB-C14](04-library.md), **A/B/C/F**): `heather build` emits unverified C99 (refuses `*` and most `decreases`; 4096-slot arena traps), `heather build --owned` is hardcoded to 16 kernels broken on GCC 15/16, and K1 `lib/native/` cannot yet emit `.o`/ELF or compile calls, constant tables, `popcnt`, SHA-256, or `sort` (`optimizer`, `ownership-design`, and `machine-code` branches are actively closing this).
20. **10,952 lines of formal constant-time taint/leakage and L1/L2 cache/MLP proofs vanished with no K1 plan** ([LIB-C15](04-library.md), **A**): `bytes_level_ct.hthr`, `x86_64_ct.hthr`, `perf_trace.hthr`, and `{ds,sparse,eytzinger}_cache_proofs.hthr` were deleted with zero mentions in `docs/native/compiler-design.md`.
21. **No Lean 4 / Rocq proof export and flat-only axiom reporting** ([K-01](06-kernel-trust.md), [K-02](06-kernel-trust.md), [M-05](03-messages.md), [X-16](05-tests.md), **A/C**): `heather export` is gone, `k1-k0-check` tests only 39 non-nominal cases, and `--axioms` lists every `Item::Axiom` in every loaded module without transitive dependency chains or unused-axiom exclusion.
22. **No `.hthr` refusal test harness (`--expectations` / `// expect-error`)** ([X-10](05-tests.md), **A**, **375** legacy files / 1,428 directives): Library authors have no lightweight way to pin type-checker, tactic, visibility, or soundness refusals inside `.hthr` files.
23. **No declaration-level incremental cache, manual `KEY` fingerprint, broken `heather gc`, and no `--jobs` cap** ([P-01](09-performance.md), [P-03](09-performance.md), [P-05](09-performance.md), [P-07](09-performance.md), **A/C**): Editing one theorem re-checks the entire module, changing `elab-v2-arena` without manually bumping `KEY` silently serves stale cache entries, and `heather gc` never deletes `.k1s`/`.k1t` files.
24. **No in-process `--limits` memory rails, no `heather eval`, and brittle CLI parsing** ([C-01](07-commands.md), [C-03](07-commands.md), [C-09](07-commands.md), [X-15](05-tests.md), **A/C**): Direct `heather` invocations can OOM without `scripts/capped`, `heather eval` is gone, `--flag=value` is rejected, and flag typos give no suggestions.
25. **Broken `scripts/sentinel` verification gate, 60/78 broken scripts, and 943 broken doc links** ([D-01](11-docs-examples-scripts-ci.md), [D-04](11-docs-examples-scripts-ci.md), [D-12](11-docs-examples-scripts-ci.md), [S-04](12-since-cutover.md), **A/C**): `scripts/sentinel` still calls legacy CLI flags (causing 0 verified green master records since 2026-12-19), 60 surviving scripts fail on K1, and `SCALE_REPORT.md`/`SCALE_RESULTS.md` were deleted after cutover despite `k1-cutover-plan.md:5`.

---

## Quick Wins (Small Effort, High Value)

- **Refuse all 49 dead `Surface` variants and bogus `register simp` loudly** ([L-10](01-language.md), [L-11](01-language.md), [L-32](01-language.md), [T-07](02-tactics.md)): Stops silent field-swapping (`Rect(h := x, w := y)`), dropped bindings (`let { a, b }`), and no-op `register simp` in ~50 LOC.
- **Fix `scripts/sentinel` for K1** ([D-01](11-docs-examples-scripts-ci.md)): Restores verified green-master records across sessions.
- **Add `build.rs` source-hash fingerprint to `k1-modules` `KEY` and make `heather gc` prune `.k1s`/`.k1t`** ([P-03](09-performance.md), [P-05](09-performance.md)): Eliminates silent stale-cache hazards and unbounded cache growth.
- **Format goal + candidate list in `"no instance"` errors** ([M-07](03-messages.md)): Immediately unblocks debugging every typeclass failure.
- **Bound `Debug` printing on `k1::Expr` and add a `self.vm.decided` conversion-irrelevance regression test** ([K-05](06-kernel-trust.md), [X-04](05-tests.md)): Prevents OOM on DAG debug prints and pins a live memoization soundness boundary.
- **Small high-usage syntax fixes**: `instance(n: Nat)` (~10 LOC, [L-18](01-language.md)), `def x = e;` (~20 LOC, [L-31](01-language.md)), `import m as alias;` (~60 LOC, [L-06](01-language.md)), non-first `self` (~60 LOC, [L-19](01-language.md)), `match h: e` (~150 LOC, [L-12](01-language.md)).
- **CLI polish**: accept `--flag=value`, add typo hints, emit JSON on failure, add `--jobs` cap ([C-01](07-commands.md), [C-04](07-commands.md), [P-07](09-performance.md)).
- **Add the 16 missing K1 keywords to Tree-sitter / Zed / VS Code highlighters and fix `.github/workflows/web.yml` triggers** ([E-10](08-editors-web.md), [E-11](08-editors-web.md), [D-09](11-docs-examples-scripts-ci.md)).
- **Small library fixes**: re-export `elf64::load` in `lib/std/sys/os/linux.hthr` ([LIB-C03](04-library.md)), prove `CommSemiring` binomial theorem so `Nat` can use it ([LIB-A14](04-library.md)), port `BitVec::toNat_sub` (29 legacy files, [LIB-B09](04-library.md)), and add a `.hthr` `// expect-error` refusal runner ([X-10](05-tests.md)).

---

## Dropped on Purpose, But Worth Another Look

1. **`lib/_tests` refusal directives (`--expectations`)** ([X-10](05-tests.md), `k1-cutover-plan.md:27`): Retiring the 766 old test files was right, but dropping `--expectations` / `// expect-error` left `lib/` with no way to pin negative controls in `.hthr` (`¬` theorems cannot check type-checker, tactic, visibility, or borrow refusals).
2. **In-process `--limits` memory/CPU rails** ([C-03](07-commands.md), [X-15](05-tests.md)): Relying on external `scripts/capped` means any direct `heather` run (from editors, agents, or users) can still OOM the machine (`CLAUDE.md:50`).
3. **Standalone `heather eval` and interactive `heather export` to Lean/K0** ([C-09](07-commands.md), [K-01](06-kernel-trust.md), [X-02](05-tests.md)): `eval` is invaluable for quick sanity checks while developing proofs, and exporting real `lib/` modules to K0 (`core-kernel`) or Lean closes the gap between `k1`/`k1-arena` and an independent checker.
4. **Native runtime benchmarks (`scripts/bench-native`) and cross-version scale reports (`SCALE_REPORT.md`)** ([P-11](09-performance.md), [S-04](12-since-cutover.md)): `scripts/perf` measures check time, not compiled binary speed; deleting `SCALE_REPORT.md` broke `k1-cutover-plan.md:5`'s permanent perf record.
5. **Dependent/apomorphic `CoIndDecl` (`Type::M`)** ([K-08](06-kernel-trust.md), [LIB-A13](04-library.md)): The current existential encoding bumps `CoTree` and `Partial` to `Sort(1)`, which leaks into every container (`List`, `Option`) that tries to hold coinductive computations.
6. **Declaration-level cache granularity when `lib/std` grows back** ([P-01](09-performance.md)): Whole-module caching feels fast at 219k lines, but editing a 2,000-line proof file re-runs every theorem in the module (especially noticeable once hollowed `std/data/` and `std/float/` proofs return).

---

## Area Reports & Supporting Files

1. [01-language.md](01-language.md) — Language syntax, declarations, expressions, patterns, modifiers, notation (`L-01`–`L-32`)
2. [02-tactics.md](02-tactics.md) — Tactics, registries, counterexamples, failure messages (`T-01`–`T-22`)
3. [03-messages.md](03-messages.md) — Diagnostics, error codes, lints, suggestions, unsolved goals (`M-01`–`M-12`)
4. [04-library.md](04-library.md) — Full `lib/` audit across all 1,053 non-test files (`LIB-A01`–`LIB-C17`)
5. [05-tests.md](05-tests.md) — Unpinned behaviors, refusals, and soundness invariants (`X-01`–`X-18`)
6. [06-kernel-trust.md](06-kernel-trust.md) — Kernel checks, axiom reports, Lean/Coq/K0 export, resource limits (`K-01`–`K-10`)
7. [07-commands.md](07-commands.md) — CLI subcommands, flags, output formats, config, env vars (`C-01`–`C-19`)
8. [08-editors-web.md](08-editors-web.md) — LSP, Zed/VS Code highlighters, web playground & worlds (`E-01`–`E-12`)
9. [09-performance.md](09-performance.md) — Caching, incremental/parallel checking, profiling, benchmarks (`P-01`–`P-12`)
10. [10-native-programs.md](10-native-programs.md) — Native tools, compiled examples, ABI, memory, I/O (`N-01`–`N-10`)
11. [11-docs-examples-scripts-ci.md](11-docs-examples-scripts-ci.md) — Docs, examples, helper scripts, CI workflows (`D-01`–`D-13`)
12. [12-since-cutover.md](12-since-cutover.md) — Post-cutover removals in `749bda19a..39bdada87` (`S-01`–`S-10`, `S-07` removed)
- Supporting files: [ledger.tsv](ledger.tsv) (all 3,014 legacy files, 0 unread) · [progress.md](progress.md) · [to-run.md](to-run.md)

---

## Honest Notes: Coverage, Sampling, Drift & Uncertainty

- **Read line-by-line vs extracted/sampled programmatically:**
  - All removed compiler/tool crates (`syntax`, `elab`, `kernel`, `cli`, `cache`, `export`, `lsp`, `web`, `run`, `numeral`) and all K1 replacement crates were read directly at the source level, with 3-way searches on every claimed loss.
  - **Library (`1,053` files, `813,718` lines):** All `53,352` legacy declarations and `33,436` master declarations were extracted and matched programmatically (exact name → known rename → statement match); every folder and every high-usage/unmatched module was then inspected directly, and three opponent passes spot-checked surviving master files line-by-line. Individual low-usage private helper lemmas inside already-classified hollowed modules (`LIB-B01`–`LIB-B07`, `LIB-C01`) were not enumerated one by one.
  - **Tests (`1,191` files: `766` `lib/_tests` + `425` crate test files):** Scanned programmatically across all 1,191 files and all 18 K1 crates (`981` `#[test]` functions), with direct reading of soundness, refusal, tactic, cache, and CLI suites; individual positive-only library test files in `lib/_tests` were grouped by behavior rather than read line-by-line.
  - **Generated assembly (`crates/linked/generated/*.s`, 100 files):** Read the generator, manifests, and a representative sample rather than all 100 generated `.s` files line-by-line.
- **Baseline drift (`39bdada87` vs live `origin/master`):** All findings and line citations are anchored to `39bdada8724676dc062f6c8f508e2fd1701de959`. During the audit, `origin/master` advanced past `39bdada87` (merging Step 1 of `claude/build-notation` at `29607b3c5` and the `claude/ownership-design` prototype at `15af37c6c`), and active `origin/claude/*` branches (`build-notation`, `machine-code`, `optimizer`, `ownership-design`, `editor`, `check-speed`, `nice-einstein-bw01bs`, `design-division`, `design-goals`) continued adding commits; those are noted in the relevant Class F findings and [progress.md](progress.md).
- **Where we are least sure:**
  - **`L-13` (dual hypothesis readings in `match` arms):** Marked `Likely`; needs a 1-second `heather check` run in [to-run.md](to-run.md) to confirm whether outer hypotheses outside `self.facts` are refined without `generalizing`.
  - **`X-04` (`k1-arena/src/judge.rs:310-321` `self.vm.decided`):** We proved statically that the memo key omits `ty` and that no test covers conversion irrelevance across `Unit`/`Squash` vs `Nat`, but did not run K1 to determine whether it is currently exploitable as a live soundness bug ([to-run.md](to-run.md)).
  - **Exact `k1-owned` GCC 15/16 failure details (`N-03`):** Documented from repository sources/docs without compiling against local GCC.
  - **No code was compiled or executed:** Any runtime interaction between dead `Surface` variants and `elab-v2-arena` is inferred from reading the Rust source; smoke reproducers are in [to-run.md](to-run.md).
