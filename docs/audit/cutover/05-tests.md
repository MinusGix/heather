# Area 5: Tests

- **Before (`legacy-final-2026-12`):** `c2f4c5bd9c2843968b07a53b431d6c911b559959`
- **After (`origin/master` audit baseline):** `39bdada8724676dc062f6c8f508e2fd1701de959`
- **Ledger scope:** `1,191` files (`266,788` lines): `766` files in `lib/_tests/**` (`1,428` `// expect-error` refusal directives across `375` files) + `425` crate test files (`4,041` `#[test]` functions across 10 retired crates: `elab` 259/2,778, `cli` 90/422, `kernel` 36/469, `syntax` 14/102, `linked` 11/155, `web` 5/30, `cache` 4/67, `export` 4/5, `lsp` 1/10, `run` 1/3).
- **After inventory (`origin/master`):** `134` files in `crates/*/tests/` + inline `#[cfg(test)]` modules = `981` `#[test]` attributes across 18 crates, plus `39` macro-generated `cases!` tests in `crates/k1-k0-check/src/tests.rs` and `24` `reject!` assertions in `crates/k1-omega/src/tests.rs`. Promoted `lib/` has `1,013` `.hthr` files, `43` theorems whose conclusion starts directly with `¬`/`Not(` (`166` theorem signatures mentioning `¬`/`Not` across `45` files), and `0` `// expect-error` directives.
- **Decision baseline:** Retiring the `766` `lib/_tests` files as files is **Class D** (`docs/kernel/k1-cutover-plan.md:27`: `lib/_tests (766 files, 117k LOC) | Retire with legacy crates/elab; replace with focused K1-native integration suites.`). Retiring the 10 legacy crates' test files is **Class D** (`k1-cutover-plan.md:66`). What this area audits is **which pinned behaviors, refusals, and soundness regressions lost test coverage** and are not checked today.

## Summary by Class (Post-Opponent Pass)

| Class | Findings | Summary |
|---|---:|---|
| **A** (Lost by accident) | 1 + 1 split | `X-10` (no `.hthr` refusal harness / `--expectations`), `X-15` (`--limits` rlimit tests only) |
| **B** (Decided to rebuild, not done) | 1 | `X-17` (`csimp` / `rule theorem` soundness & cycle refusals) |
| **C** (Partly there / weaker) | 11 | `X-02`, `X-04`, `X-06`, `X-07`, `X-08`, `X-09`, `X-11`, `X-12`, `X-13`, `X-14`, `X-16` (plus `X-15` multi-module first-error ordering) |
| **D** (Dropped on purpose) | 1 + 1 split | `X-18` (web/export/run suites), `X-15` (web interrupt cancellation) |
| **F** (Actively rebuilding on `origin/claude/*`) | 4 | `X-01`, `X-03`, `X-05` (`origin/claude/nice-einstein-bw01bs`), `X-18` (LSP/editor on `origin/claude/editor`) |
| **Removed / Disproved** | 2 sub-claims | `X-17` eval-vs-kernel differential agreement (65 `oracle()`/`kernel()` calls in 9 files!), `X-15` parallel-worker determinism (`k1-modules/src/lazy.rs:612-651` tests 1-vs-8 workers) |

---

## Findings (Unpinned & Weakened Behaviors: `X-01`–`X-18`)

### Kernel Soundness & Metatheory

#### X-01 — Fuel-sweep verdict invariance & low-fuel thunk non-poisoning
- **Class:** **F** *(reclassified `A -> F` in opponent pass; partial coverage on master, full sweep in flight on `origin/claude/nice-einstein-bw01bs`)*
- **Area:** 5 (Tests)
- **What you could do before:** Sweeping fuel across small budgets (`0, 1, 2, ...`) pinned that conversion and typing verdicts never flip (`Ok(true) ↔ Ok(false)` or `Ok ↔ Err(Mismatch)`), and a thunk hitting `Error::Fuel` mid-evaluation is never left poisoned:
  - `crates/kernel/tests/conv_differential.rs:527` (`fuel_never_flips_a_verdict`)
  - `crates/kernel/tests/typing_differential.rs:710` (`fuel_never_flips_a_verdict`)
  - `crates/kernel/tests/eval_differential.rs:1460,1626` (`low_fuel_never_produces_a_wrong_answer`, `a_failed_thunk_is_not_poisoned`)
- **What happens today:**
  - On `origin/master` (`39bdada87`): `crates/k1/src/tests.rs:481-498` (`fuel_failure_is_atomic_even_during_signature_generation`) and `crates/k1-arena/src/nominal_tests.rs:703-760` (`exhaustion_leaves_no_partial_signatures`, `elim_nat_releases_scratch_on_success_and_failure`) already sweep `gas` on `add()` and retry cleanly on the same `Arena`. `k1-arena/src/value.rs:138-146,535-546` clears `Values` between transactions and writes `Thunk.val` only on `Return(v)`. However, no test on master sweeps fuel over `same_term` / `fast.rs` / `words.rs` shortcuts (`crates/k1-corpus/tests/damage.rs:78` fixes `FUEL = 200_000` and skips `Err(Fuel)`).
  - On `origin/claude/nice-einstein-bw01bs` (`2277dd39b`): `crates/k1-arena/tests/limits.rs:165-190` (`an_attempt_that_runs_out_decides_nothing`) adds a fuel sweep `(1..60).map(|k| k * 5_000)` across `calls.rs:86` (`try_arguments`) asserting verdicts never flip.
  - Remaining gap even on branch: fuel sweeps directly over `fast.rs`/`words.rs` shortcuts and `whnf`.
  - Searches on master: (1) `fuel_never_flips|low_fuel|flip.*verdict` → 0 hits; (2) `Error::Fuel.*Ok|sweep.*fuel` → 5 hits (only signature/add boundaries); (3) `poisoned.*thunk|failed_thunk` → 0 hits.
- **Who used it:** `crates/kernel/tests/` (3 files).
- **Why it matters:** A fuel-exhaustion bug that swallows `Err(Fuel)` as `false` in `same_term` or leaves a shortcut half-evaluated causes silent soundness or completeness corruption under tight fuel.
- **How to get it back:** Merge `origin/claude/nice-einstein-bw01bs` and extend its fuel sweep to `fast.rs`/`words.rs` shortcuts (small).
- **How sure:** Certain.

#### X-02 — K1-to-K0 differential anchor parity covers only 39 hand-coded non-nominal cases
- **Class:** **C** *(confirmed in opponent pass)*
- **Area:** 5 (Tests)
- **What you could do before:** `crates/export/tests/{library_wide,library_sweep}.rs` and `crates/cli/tests/export_k0.rs:287` exported real library modules and randomized streams to K0 (`core-kernel`) and checked them end-to-end. `docs/kernel/k1-cutover-plan.md:67` commits to keeping `core-kernel` + `k1-k0-check` as "the `5.7k`-LOC zero-dep verified anchor & differential parity suite".
- **What happens today:** `crates/k1-k0-check/src/tests.rs:248-348` has `39` hand-crafted non-nominal `cases!` plus `4` small unit tests (`empty_conversion_delta`, `polymorphic_identity`, `theorem_opacity`, `out_of_fuel`) and zero randomized differential fuzzing. (Note: K0 has no nominal `IndBlock`/`CoInd`/`StructProj` formers, `k1-k0-check/src/lib.rs:25-66`, and `crates/export` was retired per `k1-cutover-plan.md:66`.)
  - Searches on master: (1) `export_k0|export-k0` → 0 hits; (2) `k1_k0_check|k1-k0-check` → 0 hits outside `crates/k1-k0-check`; (3) `core_kernel::check|check_env\(` → 24 hits, exclusively in `core-kernel` and `k1-k0-check`.
- **Who used it:** `crates/export/tests/` (4 files), `crates/cli/tests/export_k0.rs`.
- **Why it matters:** `k1-corpus/tests/damage.rs` compares `k1` against `k1-arena`, which share author assumptions; randomized K0 differential fuzzing checks both against an independently proved anchor.
- **How to get it back:** Add a randomized non-nominal differential generator in `crates/k1-k0-check` sweeping K0, `k1`, and `k1-arena` (small).
- **How sure:** Certain.

#### X-03 — K1 kernel metatheory property suites (substitution algebra, subject reduction, PER)
- **Class:** **F** *(reclassified `A -> F` in opponent pass; active on `origin/claude/nice-einstein-bw01bs`)*
- **Area:** 5 (Tests)
- **What you could do before:** Randomized property suites pinned kernel metatheory directly in Rust:
  - `crates/kernel/tests/subst_laws.rs:67` (18 substitution/shift/level-subst algebra tests)
  - `crates/kernel/tests/conv_properties.rs:125` (8 tests: PER reflexivity, `t ≈ whnf(t)`, subject reduction for terms and types, level preservation)
  - `crates/kernel/tests/conv_pair_properties.rs:76` (9 tests: perturbed twins convertible, transitivity across independent perturbations, mutated negatives rejected)
  - `crates/kernel/tests/ch05_06_lemmas.rs:327` (12 substitution-preserves-typing & level-uniqueness lemmas)
- **What happens today:**
  - On `origin/master` (`39bdada87`): `k1` and `k1-arena` have targeted unit/parity tests (`k1/src/tests.rs:720,828,859`, `k1-arena/src/tests.rs:4-62,64,433`) and Lean 4 spec metatheory (`lean/k1/K1/{CheckSound,Conv}.lean`), but no randomized Rust property tests for `subst_laws`, `subject_reduction`, or `conv_pair_properties` (only K0 has `core-kernel/tests/core_tests.rs:120` `subst_simultaneous_laws`).
  - On `origin/claude/nice-einstein-bw01bs` (`3a7e6987f`): `crates/k1-arena/tests/agree.rs:325-360` (`random_terms`, `random_blocks`, `random_bytes`, `respell`) adds a randomized well-typed generator pinning PER reflexivity, `whnf` agreement, 1–3 perturbed-twin `respell` edits, and mutated negatives.
  - Remaining gap even on branch: randomized Rust property tests for `subst_laws` algebra and `subject_reduction` (`infer(whnf(a)) ≈ infer(a)`).
  - Searches on master: (1) `subst_laws|subst_simultaneous_laws` → 1 hit (K0 only); (2) `subject_reduction|preserves_typing|preserves_level` → 0 hits; (3) `perturbed_twin|conv_properties|conv_pair_properties` → 0 hits.
- **Who used it:** `crates/kernel/tests/` (4 files, 47 tests).
- **Why it matters:** Subtle de Bruijn shift/level-substitution bugs and subject-reduction regressions escape small hand-written unit tests.
- **How to get it back:** Merge `origin/claude/nice-einstein-bw01bs` and add randomized `subst_laws` and `subject_reduction` properties over `k1`/`k1-arena` (small).
- **How sure:** Certain.

#### X-04 — Scope-crossing conversion irrelevance / shared-closure soundness (`0 = 1`, `Empty`)
- **Class:** **C** *(confirmed in opponent pass with sharper code proof)*
- **Area:** 5 (Tests)
- **What you could do before:** `crates/kernel/tests/conv_memo_scopes.rs:262,273` (`no_closed_proof_of_zero_equals_one`, `no_closed_inhabitant_of_empty`, `case_branch_verdict_stays_in_its_branch`, `sigma_code_body_verdict_stays_at_its_binder_type`), pinning the historical soundness bug `issues/conv-verdict-memo-crosses-scopes.md`.
- **What happens today:**
  - `crates/k1-arena/src/judge.rs:310-321` **actually has a conversion-verdict memo** `self.vm.decided: HashMap<(u32, u32), bool>` keyed only on `(spell(x), spell(y))` (without `ty`).
  - On `origin/master`, `crates/k1-arena/tests/differential.rs:267` (`shared_open_term_depends_on_context`) checks *typing* of a shared open term, and `k1-arena/src/nominal_tests.rs:1104` (`only_irrelevant_types_equate_different_variables`) checks two axioms at one type at a time. Nothing tests *conversion* of an identical shared closure compared first under an irrelevant type (`Unit`/`Squash`/`SEq`/`SEmpty`) and then under a relevant type (`Nat`) in one transaction.
  - Note: `origin/claude/nice-einstein-bw01bs` (`6c72b24f2`) adds `crates/k1-arena/tests/rules.rs:373-404` (`the_same_spelling_in_two_contexts`, 11 cases) for scope-crossing *typing* (`self.vm.inferred`), but still does not test conversion irrelevance (`self.vm.decided`).
  - Searches on master: (1) `conv_memo|verdict.*memo|crosses_scopes` → 0 hits; (2) `zero_equals_one|closed_inhabitant_of_empty` → 0 hits; (3) `shared_open_term_depends_on_context|only_irrelevant_types_equate` → 2 hits (partial).
- **Who used it:** `crates/kernel/tests/conv_memo_scopes.rs`.
- **Why it matters:** Because `k1-arena/src/judge.rs:310-321` memoizes conversion verdicts by `(spell(x), spell(y))` without the type, an unpinned irrelevance-leak bug can let `Unit`/`Squash` equality prove `0 = 1` or inhabit `Empty`.
- **How to get it back:** Add a regression test in `crates/k1-arena/tests/differential.rs` comparing a shared closure pair first at `Unit`/`Squash` and then at `Nat` in one transaction, asserting `0 == 1` and `Empty` are rejected (small).
- **How sure:** Certain.

#### X-05 — Deep-term stack safety across all kernel forms on default thread stacks
- **Class:** **F** *(reclassified `C -> F` in opponent pass; master already covers deep `Succ` drop/shift/subst on default stack, branch covers all ~20 forms)*
- **Area:** 5 (Tests)
- **What you could do before:** `crates/kernel/tests/deep_terms.rs:118,132` (9 tests), `eval_differential.rs`, and `crates/elab/tests/slice_replay.rs` pinned deep right-nested drop, shift, subst, typecheck, bottom-only mismatch refusal, and encoding on small caller stacks.
- **What happens today:**
  - On `origin/master`: `crates/k1-arena/src/tests.rs:64-78` (`fn deep()`) already runs a 100,000-deep `Succ` chain through `shift`, `subst`, `equal`, `import`/`export`, and `drop` on the default test stack; `crates/k1/src/tests.rs:795-825` drops a 30,000-deep `Succ` chain on the default stack; `crates/k1/tests/depth.rs:8` and `crates/k1-arena/tests/depth.rs:7,20` pin `Error::Depth` at `USUAL = 160`. (The 64–128 MiB thread spawns in `k1-corpus` correspond to `k1/src/nesting.rs:10-25` setting `DEEP = 4000` with `STACK = 128 << 20`.) What master lacked was testing all ~20 kernel forms at depth with bottom-only mismatches on a default stack.
  - On `origin/claude/nice-einstein-bw01bs`: `crates/k1-arena/tests/depth.rs:65-166` (`every_form_fits_the_stack_at_the_limit`) tests ~20+ forms at depths `20..400` with a bottom beta-step on the default stack, and `limits.rs` adds `files_nested_too_deep` and `recursion_too_deep`.
  - Searches on master: (1) `half_a_main_threads_stack|small_callers_stack|differ_at_the_bottom` → 0 hits; (2) `deep_terms|deep_chain` → 0 hits; (3) `stack_size` → 30 hits (64–128 MiB spawns).
- **Who used it:** `crates/kernel/tests/deep_terms.rs`, `crates/elab/tests/slice_replay.rs`.
- **Why it matters:** Recursive walks on non-`Succ` forms (lambdas, apps, lets, matches, wire decode) can SIGSEGV instead of returning `Error::Depth` if not tested across all forms on ordinary stacks.
- **How to get it back:** Merge `origin/claude/nice-einstein-bw01bs` and add a bottom-mismatch deep-equality case on a 2 MiB thread (small).
- **How sure:** Certain.

---

### Elaborator Soundness, Coherence & Refusals

#### X-06 — Typeclass/instance Paterson cycles, duplicating subgoals, and cross-module diamond priority determinism
- **Class:** **C** *(reclassified `A -> C` in opponent pass; conflicting diamond parent inheritance & ambiguous operators ARE pinned on master, and declaration-time overlap rejection is Class D)*
- **Area:** 5 (Tests)
- **What you could do before:** `crates/elab/tests/traits_resolution.rs:216,252`, `algebraic_theory_composition.rs:53,423` (18 tests), `value_generic_instances.rs:370`, and `operation_indexed_classes.rs` pinned overlapping-instance rejection, self-feeding and duplicating subgoals, Paterson variable-condition checks, and diamond parent conflicts.
- **What happens today:**
  - **Pinned on master:** Conflicting diamond parent inheritance IS pinned at `crates/elab-v2-arena/tests/data_programs.rs:565-566` (`parts_of_a_class_share_what_they_need`: refuses ``"`Semi` and `Order` each bring their own `Setoid`"``), and ambiguous overlapping operator instances ARE pinned at `data_programs.rs:459` (``"`+` has two meanings here"``).
  - **Intentionally redesigned (Class D):** Declaration-time overlap rejection was explicitly replaced by canonical `(priority, specificity)` ordering in `docs/kernel/k1-registry-snapshot-design.md:31,62` and `docs/kernel/k1-language-cut-list.md:37`, unit-tested in `crates/elab-v2-arena/src/instance.rs:344-390`.
  - **Unpinned Class C gap:** `crates/elab-v2-arena/src/instance.rs:277` implements `Err("non-decreasing instance search")`, yet the ONLY cycle test is 1 bare `is_err()` line at `crates/elab-v2-arena/tests/check.rs:166`. Zero tests pin indirect 2-step cycles, Paterson weight-growing instances (`C<List<A>>`), duplicating subgoals asserting `"non-decreasing instance search"`, or cross-module diamond instance priority determinism.
  - Searches on master: (1) `non-decreasing instance search|self_feeding|duplicating_subgoal|paterson` → 1 hit (source string at `instance.rs:277`, 0 test assertions); (2) `overlapping_instance|duplicate.*instance` → 0 hits; (3) `diamond.*instance` → 0 hits.
- **Who used it:** `crates/elab/tests/` (4 files, 40+ tests).
- **Why it matters:** Untested instance-search termination guards can regress into hangs or non-deterministic diamond resolution across module boundaries.
- **How to get it back:** Add tests in `crates/elab-v2-arena/tests/` asserting `"non-decreasing instance search"` on 2-step cycles, `C<List<A>>`, and duplicating subgoals, plus a multi-module diamond priority test in `k1-modules` (small).
- **How sure:** Certain.

#### X-07 — Privacy isolation for `priv` instances, structs, inductives, classes, and designations
- **Class:** **C** *(confirmed in opponent pass)*
- **Area:** 5 (Tests)
- **What you could do before:** `crates/elab/tests/scoped_registries.rs:377,467` (`priv_and_pkg_instances_and_designations`, `derived_instance_cache_respects_hiding_and_privacy`), `crates/cli/tests/check.rs:1520`, and `lib/_tests/std/tactic/blackboard_solvers_tests.hthr:28` (`// expect-error: is priv`) pinned that `priv` instances, types, and designations cannot leak to importers or through derived instance caches.
- **What happens today:** `crates/k1-modules/tests/project.rs:1224-1330` (`private_and_interface_diamond`, `selective_facade_and_direct_path`, `interface_decreases_keeps_equation_local`), `receipts.rs:79,96`, and `elab-v2-arena/tests/check.rs:1061` test `priv fn`, `priv theorem`, and `interface fn` only. Zero tests cover `priv instance`, `priv struct`, `priv inductive`, `priv class`, or `priv` designations. (Note: `pkg` visibility was intentionally dropped in `k1-language-cut-list.md:39` → Class D.)
  - Searches on master: (1) `priv\s+(inst|instance|struct|record|inductive|class|designation)` → 1 hit (parser-only `syntax-v2/tests/std400.rs:34`, 0 elab/module tests); (2) `private.*instance|hidden.*instance` → 0 hits; (3) `private_and_interface_diamond|selective_facade` → 2 hits (`fn`/`theorem`/`interface fn` only).
- **Who used it:** `crates/elab/tests/scoped_registries.rs`, `crates/cli/tests/check.rs`.
- **Why it matters:** `k1-modules` merges `.k1r` registry sidecars across imports; if `priv instance` or `priv` constructors leak, importers silently resolve private dictionaries or build private types.
- **How to get it back:** Add multi-module tests in `crates/k1-modules/tests/project.rs` for `priv inst fn`, `priv struct`/`inductive`, and `priv` operator designations (small).
- **How sure:** Certain.

#### X-08 — Surface elaborator refusals for `Squash`/`SEq`/`SEmpty`/`UIP`, non-strict/nested/mutual positivity, and `coinductive` misuse
- **Class:** **C** *(confirmed in opponent pass)*
- **Area:** 5 (Tests)
- **What you could do before:** `crates/elab/tests/squash.rs:41`, `inductive_tier1.rs`, `codata.rs:352,620`, `codata_indexed.rs`, and `universe.rs` pinned surface-elaborator refusals (and exact diagnostics + rollback) for `Squash` extraction into data, `UIP`/`K`, non-strict/nested/mutual positivity, and `match`/eta on `codata`.
- **What happens today:** The kernels (`k1`, `k1-arena`, `k1-k0-check`) pin these formers well, but `crates/elab-v2-arena/tests/` and `crates/k1-cli/tests/` have:
  - `0` surface refusal tests for `Squash`/`SEq`/`SEmpty`/`UIP` (`elab-v2-arena/src/lib.rs:1467` `"expected strict equality"` has 0 tests);
  - only `1` bare `is_err()` for positivity (`check.rs:160` `"inductive Bad { Mk(f: Bad -> Nat) }"`) — 0 surface tests for non-strict `((Bad -> Nat) -> Nat)`, nested `List<Bad>`, `Squash(Bad)`, or mutual negative cycles;
  - only `2` bare `is_err()` for `coinductive` (`check.rs:246,283`) — 0 surface tests rejecting `match` on `coinductive`, negative fields in `coinductive`, or `corec` eta equality.
  - Searches on master: (1) `squash_elimination|unsquash_empty|strict equality` → 1 hit (source string at `elab-v2-arena/src/lib.rs:1467`, 0 tests); (2) `negative_and_nested|strict.*positiv|non-strict` → 3 hits (`k1`/`k1-arena`/`k1-derive` only, 0 in `elab-v2-arena`); (3) `recursion_out_of_codata|match.*coind|no_eta` → 0 surface tests.
- **Who used it:** `crates/elab/tests/` (5 files).
- **Why it matters:** Surface desugaring, coercion, or pattern compilation can mis-handle or mis-diagnose invalid surface forms, or leave partial state uncommitted on rejection.
- **How to get it back:** Add surface refusal tests in `crates/elab-v2-arena/tests/` asserting exact refusal reasons and atomic rollback for `Squash`/`SEq`/`UIP`, positivity variants, and `coinductive` misuse (small).
- **How sure:** Certain.

#### X-09 — Termination / `decreases` advanced bypasses (mutual error, lexicographic, scrutinee self-calls, circular local evidence, `recursion_meaning_check`)
- **Class:** **C** *(confirmed in opponent pass; 2 sub-claims disproved, mutual `decreases` itself is Class B)*
- **Area:** 5 (Tests)
- **What you could do before:** `crates/elab/tests/termination_measures.rs:469,533`, `termination_local_evidence.rs:86`, `typed_termination_contexts.rs`, `recursion_meaning_check.rs:170`, `decreases_unfolding.rs`, and `lib/_tests/std/core/{lexicographic_measures,decreases_unfolding,loop_auto_decreases,recursion_at_top}_tests.hthr`.
- **What happens today:**
  - **Pinned on master:** `elab-v2-arena/tests/decreases_acc.rs` and `k1-cli/tests/diagnostics.rs:398,434,468` pin single-`Nat` non-decreasing calls, non-`Nat` measures, `decreases` on `theorem`, uncalled `let g = f`, `while` counterexamples, recursive calls under a nested lambda (`decreases_acc.rs:306-326`), and loop-varied recursive calls (`diagnostics.rs:468`). (Mutual `decreases` itself is deferred as **Class B** in `docs/kernel/k1-decreases-acc-design.md:11,148`.)
  - **Unpinned Class C gap:** `"mutual decreases groups are not supported yet"` (`elab-v2-arena/src/lib.rs:671`) has `0` tests; zero tests cover lexicographic `decreases (m, n)` refusal, recursive calls inside `match` scrutinees, circular/reversed local termination evidence, or stale-`let` / varied-parameter unfolding checks (`recursion_meaning_check`).
  - Searches on master: (1) `lexicograph|decreases\s*\(` → 0 elab/CLI tests; (2) `mutual.*decreas|circular.*evidence` → 1 hit (untested source error at `elab-v2-arena/src/lib.rs:671`); (3) `recursion_meaning|stale_let|call_in_a_scrutinee` → 0 hits.
- **Who used it:** `crates/elab/tests/` (5 files) + `lib/_tests/std/core/` (4 files).
- **Why it matters:** Termination bypasses or broken `f_eq` unfolding equations directly compromise soundness (non-terminating `fn` inhabits `Empty`).
- **How to get it back:** Add negative tests in `crates/elab-v2-arena/tests/decreases_acc.rs` for mutual `decreases` refusal, scrutinee self-calls, circular local hypotheses, and stale-`let` recursion (small).
- **How sure:** Certain.

#### X-10 — No `.hthr` refusal test harness (`--expectations` / `// expect-error`) — 1,428 library negative controls lost
- **Class:** **A** *(confirmed in opponent pass; `lib/` `¬` theorem count corrected from 2 to 43)*
- **Area:** 5 (Tests)
- **What you could do before:** `heather check --expectations` checked **1,428 `// expect-error` directives across 375 `.hthr` files** in `lib/_tests/` (557 in `std/tactic`, 165 in `lang/ownership`, 144 in `native/runtime`, 142 in `std/core`, 87 in `lang`, 71 in `std/algebra`, 60 in `std/num`, 44 in `std/data`, 36 in `std/bitvec`, etc.), pinned by `crates/cli/tests/check.rs:919` (`expectations_turn_named_refusals_into_a_green_check`, `without_expectations_a_refusal_file_fails_and_says_why`, `every_unmet_expectation_is_an_error_where_it_is`) and `unified_demand_cache.rs`.
- **What happens today:** `docs/kernel/k1-cutover-plan.md:27` retired the `lib/_tests` *files* (Class D), and `docs/test-value-audit.md` §4.3 built `--expectations`, yet no cutover doc explicitly dropped `--expectations` / `// expect-error`. Today `k1-cli` has zero refusal-expectation support. While `lib/` does have `43` direct-`¬` theorems (and `166` signatures mentioning `¬`/`Not` across `45` files), `¬` theorems cannot test type-checker, tactic, visibility, borrow, or kernel-refusal negative controls.
  - Searches on master: (1) `expect-error` → 0 hits; (2) `--expectations|expectations` → 0 hits; (3) `unmet_expectation|refusal_file` → 0 hits.
- **Who used it:** **375** `.hthr` files (`1,428` directives) + `crates/cli/tests/check.rs`.
- **Why it matters:** Library authors cannot pin negative controls (rejected tactics, missing side-conditions, visibility/borrow refusals) in `.hthr` files without writing Rust test harnesses.
- **How to get it back:** Restore `heather check --expectations` (`// expect-error`) in `k1-cli` or add a `.hthr` refusal fixture runner in `k1-corpus` (small).
- **How sure:** Certain.

#### X-11 — Surface tactic negative controls (ill-typed unused args to `omega`/`linarith`, shadowed/defined-prop/record-field false claims, conditional `simp`/`grind` side-condition refusals)
- **Class:** **C** *(confirmed in opponent pass; `nat_ring` unused ill-typed arg IS tested at `tactics.rs:248`)*
- **Area:** 5 (Tests)
- **What you could do before:** `crates/elab/tests/omega_fact_arguments.rs` (`an_uncited_argument_still_faces_the_kernel`), `omega_measure_reduction.rs:431` (`a_shadowed_fact_does_not_confuse_or_close_an_impossible_goal`), `omega_defined_propositions.rs:165`, `omega_record_fields.rs:146`, `tactic_generate.rs` (`forged_parameters_are_refused`), and `lib/_tests/std/tactic/` (`557` `expect-error` directives).
- **What happens today:** Master pins `k1-omega` kernel `reject!` cases (24), `rw` unused proofs (`tactics.rs:933`), `nat_ring` unused ill-typed arg (`tactics.rs:248`: `rejected_argument(..., "fake(Refl())")`), `ground` refusals (`k1-cli/tests/ground.rs:34-48`), `rw`/`simp` wrong-type rules (`diagnostics.rs:697-711`), `words` `omega` counterexamples (`words.rs:64-67`), `bv_decide` counterexamples (`bv_decide.rs`), and damaged BV certificates (`bv_certificates.rs`). Still unpinned: ill-typed unused arguments to surface `omega(...)`/`linarith(...)`, shadowed-binder / defined-prop / record-field false claims in surface `omega`, and conditional `simp`/`grind` rules whose side condition is unsatisfied.
  - Searches on master: (1) `uncited_argument|unused_hypothesis` → 0 hits; (2) `shadowed_fact|false_claim_through_a_defined_fact|false_claim_over_fields` → 0 hits; (3) `side condition.*not a hypothesis|forged_parameters` → 0 hits.
- **Who used it:** `crates/elab/tests/` (5 files) + `lib/_tests/std/tactic/`.
- **Why it matters:** Silently ignoring ill-typed tactic arguments masks broken proof scripts; shadowed-binder atom confusion in `omega` causes wrong-goal attribution or soundness bugs.
- **How to get it back:** Add surface negative tests in `crates/elab-v2-arena/tests/tactics.rs` and `num.rs` (small).
- **How sure:** Certain.

---

### Cache, Modules, Security, Parser, Native & CLI

#### X-12 — Warm-cache invalidation edge cases (parameter rename for named-arg callers, `KEY` version bump)
- **Class:** **C** *(confirmed in opponent pass; stale key rejection, opaque/sealed isolation, and module homonym isolation ARE tested on master; multi-`-L` squatting is Class E/D)*
- **Area:** 5 (Tests)
- **What you could do before:** `crates/cli/tests/unified_demand_cache.rs:1179` (`replay_rechecks_named_arguments_after_a_parameter_rename`), `crates/cache/tests/end_to_end.rs:358,812`, `crates/cache/tests/module_images.rs`.
- **What happens today:**
  - **Pinned on master:** Corrupt/stale cache key recovery (`k1-modules/tests/project.rs:506-567`), sealed/opaque import isolation (`project.rs:1224-1267,1565-1598`), module homonym isolation (`project.rs:1601-1673`), and positional parameter rename across 400 rounds (`receipts.rs:76-80,112-142`). (Multi-`-L` search-root squatting is Class E/D because `k1-cli/src/args.rs:38` rejects duplicate `--root`.)
  - **Unpinned Class C gap:** Renaming a parameter in a dependency while keeping its kernel type identical and re-checking a warm-cached caller that passes **named arguments** `f(x := 1)` (`receipts.rs` only calls `f` positionally), and an explicit test for bumping `const KEY: &[u8] = b"K1DB/modules10/elab57"` at `crates/k1-modules/src/lib.rs:869`.
  - Searches on master: (1) `parameter_rename|named_arguments_after` → 0 hits; (2) `stale_kernel_fingerprint|format.*version` → 0 hits; (3) `K1DB/modules` → 1 hit (`k1-modules/src/lib.rs:869`, 0 tests).
- **Who used it:** `crates/cli/tests/unified_demand_cache.rs`, `crates/cache/tests/`.
- **Why it matters:** Parameter renames keep the kernel type unchanged; if the interface hash omits parameter names, stale named-argument callers pass warm checks while failing cold checks.
- **How to get it back:** Add a named-argument caller parameter-rename test and a mismatched `KEY` prefix test in `crates/k1-modules/tests/project.rs` (small).
- **How sure:** Certain.

#### X-13 — Native memory-safety & ABI boundary verification (`mmap` guard pages, dual 8/16-byte SysV `rsp` alignment, stack-budget overflow)
- **Class:** **C** *(reclassified `A -> C` in opponent pass; empty-slice `NULL, 0`/`NULL, 1`, sentinel canaries, and optional `K1_SANITIZE` ARE tested on master)*
- **Area:** 5 (Tests)
- **What you could do before:** `crates/linked/tests/spans.rs:179,658` (22 tests placing buffers directly adjacent to `mmap`/`mprotect(PROT_NONE)` unmapped guard pages and calling every native entry at both 8-byte and 16-byte SysV `rsp` alignments), `crates/linked/tests/union_find.rs`, `crates/cli/tests/{native_cat,native_recursion}.rs` (stack-budget overflow refusal).
- **What happens today:**
  - **Pinned on master:** Empty-slice `NULL, 0` zero-touch and `NULL, 1` rejection (`crates/k1-codegen/tests/slices.rs:42-58,124-129`, `crates/k1-owned/tests/{end_to_end,owned,phase3}.rs`), adjacent sentinel canaries (`end_to_end.rs:58-70`, `phase3.rs:66-76`), and optional `K1_SANITIZE` (`-fsanitize=address,undefined`).
  - **Unpinned Class C gap:** Zero `mmap`/`mprotect(PROT_NONE)` guard-page tests abutting buffers, zero dual 8/16-byte SysV `rsp` stack-alignment tests, and zero native stack-budget overflow tests.
  - Searches on master: (1) `unmapped_page|guard_page|mprotect|mmap|SIGSEGV` → 0 hits; (2) `stack_alignment|both_stack_alignments|16-byte` → 0 hits; (3) `stack_budget|short_stack|stack_overflow` → 0 hits.
- **Who used it:** `crates/linked/tests/` (11 files), `crates/cli/tests/native_*.rs`.
- **Why it matters:** Drop-in `.o` C-ABI outputs (`heather build --obj`, `k1-owned`) run inside real C processes where off-by-one reads across page boundaries or misaligned `rsp` (crashing SSE ops) are real deployment hazards.
- **How to get it back:** Add a Linux C/Rust test harness in `k1-codegen`/`k1-owned` using `mmap`/`mprotect(PROT_NONE)` guard pages and a misaligned-`rsp` C trampoline (small–medium).
- **How sure:** Certain.

#### X-14 — Parser/formatter invariants (non-UTF-8 input, repeated header parameters, fuzzed formatter token preservation)
- **Class:** **C** *(confirmed in opponent pass; major sub-claim disproved — `format_source.rs:66-82,148-200` DOES pin exact token-stream, comment, and author line-break preservation across all 1,013 `lib/` files)*
- **Area:** 5 (Tests)
- **What you could do before:** `crates/syntax/tests/fmt.rs:135,159` (29 formatter property tests), `crates/syntax/tests/repeated_parameters.rs:42` (`a_repeated_name_is_refused_at_the_second_binder`), `crates/linked/tests/scanner.rs` (34 single-char mutation scanner tests).
- **What happens today:**
  - **Pinned on master:** `crates/syntax-v2/tests/format_source.rs:66-82,148-200` pins exact token-by-token `kind`/`spelling` (modulo intentional `->` → `→` and `Not`/`Exists` → `¬`/`∃`), comment equality, idempotency, and author line-break preservation across all `1,013` files in `lib/`. `syntax-v2/tests/fuzz.rs` pins 20,000-deep grammar, determinism, adversarial angles, and NUL bytes.
  - **Unpinned Class C gap:** Zero tests feed raw invalid UTF-8 bytes to `heather check` / `heather fmt`, zero tests pin refusal of repeated `fn`/`theorem` header parameters `fn f(x: Nat, x: Nat)` (only `match` binders `check.rs:937` and `struct` fields `check.rs:158` are tested), and `fuzz.rs` does not assert formatter token-preservation on fuzzed ASTs.
  - Searches on master: (1) `invalid_utf|non-utf8|0xff|0xfe` in `syntax-v2`/`k1-cli` → 0 negative UTF-8 tests; (2) `fn\s+\w+\(\s*x\s*:\s*Nat\s*,\s*x\s*:|repeated_param` → 0 hits; (3) `format_source` in `syntax-v2/tests/fuzz.rs` → 0 hits.
- **Who used it:** `crates/syntax/tests/` (14 files), `crates/linked/tests/scanner.rs`.
- **Why it matters:** Invalid UTF-8 handling and duplicate header parameters (which silently shadow named-argument and default-argument lookups) are easy regressions to catch with tiny tests.
- **How to get it back:** Add an invalid-UTF-8 test in `k1-cli/tests/`, a `fn f(x: Nat, x: Nat)` test in `elab-v2-arena/tests/check.rs`, and a `format_source` token-preservation check in `syntax-v2/tests/fuzz.rs` (small).
- **How sure:** Certain.

#### X-15 — Process resource limits (`--limits`) and multi-module parallel first-error ordering
- **Class:** **A** (`--limits` / rlimits) + **C** (multi-module scheduler first-error ordering) + **D** (web interrupt cancellation) *(reclassified in opponent pass — single-module parallel-worker determinism DISPROVED!)*
- **Area:** 5 (Tests)
- **What you could do before:**
  - `crates/cli/tests/limits.rs:106` and `config.rs` pinned `--limits`, `HEATHER_LIMITS`, and `.heather/config.toml` process rlimits.
  - `crates/elab/tests/parallel_theorems.rs:182`, `kernel_pool.rs:203`, and `crates/cli/tests/kernel_workers.rs` pinned 1-vs-N worker determinism and circular-theorem refusal.
  - `crates/web/tests/interrupt.rs` pinned mid-check cancellation cleanup.
- **What happens today:**
  - **Parallel-worker determinism IS pinned on master (sub-claim disproved):** `crates/k1-modules/src/lazy.rs:612-651` (`walkers_find_what_one_finds`) runs `Crew::new(1)` vs `Crew::new(8)` (`eager = true`) across 20 runs and asserts identical `(output, layout, delta, reads, touched)` and identical error rejection. Source-order waiting in `k1-modules/src/together.rs` structurally prevents circular theorems.
  - **Web cancellation (`crates/web/tests/interrupt.rs`):** Retired with `crates/web` (`k1-cutover-plan.md:66`) → **Class D**.
  - **Remaining losses:** Zero `--limits` / rlimit tests (`CLAUDE.md:53-56` confirms K1 CLI has no `--limits` and relies on external `scripts/capped` → **Class A**); multi-module parallel scheduler (`k1-modules/src/schedule.rs:14`) has no test pinning deterministic first-error ordering under varied worker timing (**Class C**).
  - Searches on master: (1) `--limits|HEATHER_LIMITS|RLIMIT` → 0 hits; (2) `interrupted_check` → 0 hits; (3) `walkers_find_what_one_finds` → `k1-modules/src/lazy.rs:612`.
- **Who used it:** `crates/cli/tests/{limits,config,kernel_workers}.rs`, `crates/elab/tests/{parallel_theorems,kernel_pool}.rs`, `crates/web/tests/interrupt.rs`.
- **Why it matters:** Without in-process memory/CPU rails, any direct `heather` invocation outside `scripts/capped` can OOM the machine (`CLAUDE.md:50`).
- **How to get it back:** Port `limits.rs` when in-process rails return to `k1-cli`, and add a multi-module error-ordering determinism test in `k1-modules/tests/project.rs` (small).
- **How sure:** Certain.

#### X-16 — Transitive axiom provenance chains & unused-axiom exclusion
- **Class:** **C** *(confirmed in opponent pass)*
- **Area:** 5 (Tests)
- **What you could do before:** `crates/elab/tests/axiom_provenance.rs:113` (8 tests: transitive paths, shortest deterministic path, synthesized-instance provenance, unused-axiom exclusion) and `crates/cli/tests/check.rs:634` (`axioms_lists_a_deterministic_path`, `axioms_json_exposes_direct_edges_and_paths`, `deny_axioms_sees_an_axiom_a_tactic_names`).
- **What happens today:** `crates/k1-cli/src/check.rs:43,89,131-138` and `k1-modules/src/lib.rs:44-54` collect only a flat list of every `Item::Axiom` in every module of the build. Master tests (`k1-cli/tests/cli.rs:141`, `cli/daily.rs:43-90`, `elab-v2-arena/tests/live.rs:652`, `k1-codegen/tests/wave2_codegen.rs:235`) pin flat axiom lists and tactic axiom-smuggling, with zero tests for transitive dependency chains, synthesized-instance attribution, or unused-axiom exclusion.
  - Searches on master: (1) `axiom_provenance|shortest_path.*axiom|transitive.*axiom` → 0 hits; (2) `synthesized_instance_globals|unused_axiom` → 0 hits; (3) `reports_axioms|imported_axioms|scoped_axioms` → 3 hits (flat lists & live tactic rejection only).
- **Who used it:** `crates/elab/tests/axiom_provenance.rs`, `crates/cli/tests/check.rs`.
- **Why it matters:** Auditing why a specific theorem depends on an axiom in a large project requires transitive dependency paths and exclusion of unrelated imported axioms.
- **How to get it back:** Add transitive-chain and unused-axiom-exclusion tests in `crates/k1-cli/tests/cli.rs` alongside `K-02` (small).
- **How sure:** Certain.

#### X-17 — `csimp` / `rule theorem` soundness & cycle refusals *(evaluator-vs-kernel differential half DISPROVED)*
- **Class:** **B** *(reclassified `A -> REMOVED [eval-vs-kernel] + B [csimp]` in opponent pass)*
- **Area:** 5 (Tests)
- **What you could do before:**
  - `crates/cli/tests/eval.rs:162` (`the_untrusted_evaluator_and_the_kernels_agree`)
  - `crates/elab/tests/csimp.rs:144` (`csimp_replaces_execution_while_kernel_keeps_original_unfolding`, `csimp_invalid_shapes_and_cycles_are_refused`, `csimp_transitive_chain_resolves_and_rejects_cycles`)
- **What happens today:**
  - **Evaluator-vs-kernel differential agreement — DISPROVED (already pinned on master):** `crates/k1-codegen/tests/support/mod.rs:12-43,193-198` (`pub fn oracle(env: &Env, e: Expr, expected: &str)`) asserts 3-way agreement (`k1::Env::whnf` == `k1-codegen/src/eval.rs` == compiled C99) across **65** `oracle(`/`kernel(` calls in **9** files (`oracle.rs`, `wave{1,2,3}_codegen.rs`, `real_corpus.rs`, `big_port_codegen.rs`, `corpus/mod.rs`, `support/{mod,timing}.rs`).
  - **`csimp` / `rule theorem` refusals — Class B:** `docs/kernel/k1-language-cut-list.md:47` defers `csimp` as an opt-in verified `k1-codegen` table, and `docs/native/compiler-design.md:455` designs `rule theorem` as its replacement (*"The word `rule` doesn't exist in K1 yet"*). Zero tests exist today because the feature is not yet implemented.
  - Searches on master: (1) `\bcsimp\b` → 0 hits; (2) `csimp_invalid|csimp_transitive` → 0 hits; (3) `pub fn oracle` → `crates/k1-codegen/tests/support/mod.rs:193` (65 callers).
- **Who used it:** `crates/elab/tests/csimp.rs`.
- **Why it matters:** When `csimp` / `rule theorem` lands in `k1-codegen`, cycle and invalid-shape refusals prevent non-terminating or unsound codegen rewrites.
- **How to get it back:** Port `csimp.rs` cycle/shape refusals when `rule theorem` / `csimp` lands (small).
- **How sure:** Certain.

#### X-18 — LSP protocol, Web interactive session/worlds, and standalone `heather export` / `run` suites
- **Class:** **F** (LSP/editor on `origin/claude/editor`) + **D** (Web, Export, Run retired) *(confirmed in opponent pass)*
- **Area:** 5 (Tests)
- **What you could do before:** `crates/lsp/tests/protocol.rs` (10 tests: unsaved imported buffers overriding cache, hover/goals/completions/code actions), `crates/web/tests/{info,info_cost,interrupt,session,worlds}.rs` (30 tests: UTF-16 positions, world restrictions, starter-fails vs solution-passes), `crates/export/tests/` (4 files, 5 tests), `crates/run/tests/sealed.rs` (3 tests).
- **What happens today:** `origin/claude/editor` (`431efaa7c`) adds `docs/infrastructure/editor-design.md` (design phase → **Class F**); `crates/{web,export,run}` were explicitly retired in `docs/kernel/k1-cutover-plan.md:66` → **Class D** (note `web/worlds/propositions.hthr` is still positive-checked in `crates/k1-cli/tests/front_door.rs:116`).
- **Who used it:** `crates/{lsp,web,export,run}/tests/` (11 files, 48 tests).
- **Why it matters:** When K1 LSP lands, protocol tests (especially unsaved-buffer cache override and UTF-16 spans) prevent editor desync bugs.
- **How to get it back:** Port `protocol.rs` invariants alongside K1 LSP implementation on `origin/claude/editor` (medium).
- **How sure:** Certain.

---

## Well-Pinned on K1 (Verified Present on `origin/master`)

| Soundness / Refusal Domain | Where K1 Pins It on `origin/master` |
|---|---|
| **Kernel positivity, predicativity, large indices, mutual atomicity** | `k1/src/tests.rs` & `k1-arena/src/nominal_tests.rs`: `negative_and_nested_occurrences_are_rejected`, `predicativity_includes_recursive_domains_and_mutual_members`, `recursive_child_cannot_be_inspected_by_a_later_field_or_index`, `empty_inductive_rejects_large_index`, `coinductive_rejects_large_index`, `out_of_scope_indices_and_future_ids_do_not_publish_a_partial_block`, `exhaustion_leaves_no_partial_signatures` |
| **Kernel `No-K`/`No-UIP`, `Squash`, `SEq`, `SEmpty`, opacity, `CoInd` no-eta** | `k1/src/tests.rs`, `k1-arena/tests/differential.rs`, `k1-k0-check/src/tests.rs`: `j_abstracts_the_endpoint_no_k_or_uip`, `nominal_equality_also_requires_a_variable_endpoint`, `strict_proofs_are_irrelevant_without_transport`, `strict_empty_elimination_and_unsquashing`, `opaque_theorems_still_check_and_do_not_unfold`, `stream_observations_only_no_eta_or_open_unfolding`, `only_irrelevant_types_equate_different_variables` |
| **Kernel `k1` vs `k1-arena` randomized damage & shortcut near-misses** | `k1-corpus/tests/damage.rs` (18 tests: `shortcuts_survive_damage`, `near_misses_get_no_shortcut`, `word_shortcuts_survive_damage`, `stuck_divisions_agree`, `output_is_repeatable`) |
| **Kernel wire / store / registry corruption & truncation fuzzing** | `k1/src/tests.rs` (`wire_bad_headers_tags_counts_and_offsets`, `wire_limits_and_replay`, `wire_shared_dag_depth`), `k1-store/tests/fuzz.rs`, `k1-arena/src/tests.rs` (`malformed`, `foreign_roots_are_rejected_before_fast_paths`), `elab-v2-arena/src/registry.rs` |
| **Unifier occurs-check, escape, rollback, level cycles, diamond class conflicts** | `elab-v2-arena/src/solve.rs`, `levels.rs`, `tests/check.rs` (`mutual_failure_is_atomic`, `block_failure_preserves_checked_prefix`), `tests/data_programs.rs:459,565` (operator ambiguity & conflicting diamond `Setoid`) |
| **Match exhaustiveness, unreachable/duplicate arms, dependent refinement** | `elab-v2-arena/tests/check.rs`, `tests/data_programs.rs`, `k1-corpus/tests/corpus.rs` (`rejects_missing_reachable_arm`) |
| **Tactic axiom-smuggling, hostile protocol, rollback, certificate tampering** | `elab-v2-arena/tests/live.rs` (`hostile_producers`, `hostile_protocol`, `scoped_axioms`, `corrupt_cdcl_log`), `tests/tac_host.rs`, `k1-corpus/tests/bv_certificates.rs`, `k1-cli/tests/cli.rs` (`replay_rechecks_tampered_proof`), `k1-cli/src/build/owned.rs` |
| **Core `omega` / `cutsat` / `bv_decide` / `calc` / `rw` / `ring` / `ground` refusals** | `k1-omega/src/tests.rs` (24 `reject!`), `k1-cli/tests/{bv_decide,ground,words,diagnostics}.rs`, `k1-tactics/tests/calc.rs`, `elab-v2-arena/tests/tactics.rs:248,933` (`nat_ring` & `rw` unused ill-typed args) |
| **3-way `k1::Env::whnf` == `eval.rs` == C99 differential oracle** | `k1-codegen/tests/support/mod.rs:193-198` (65 `oracle()`/`kernel()` calls across 9 test files) |
| **Surface `&mut` lending & `OwnedIr` loans/moves/bounds + `NULL, 0`/`NULL, 1` & canaries** | `k1-cli/tests/diagnostics.rs:511-585` (35+ lending cases), `k1-owned/tests/{owned,end_to_end,phase3}.rs`, `k1-codegen/tests/slices.rs` |
| **Single-`Nat` `decreases` & `while` refusals + lambda/loop unfolding refusals** | `elab-v2-arena/tests/decreases_acc.rs:306-326`, `k1-cli/tests/diagnostics.rs:398,434,468`, `elab-v2-arena/tests/surface.rs` (default-arg prefix scoping) |
| **1-vs-8 parallel theorem checking, imports, symlinks, hardlinks, cache recovery** | `k1-modules/src/lazy.rs:612-651` (`walkers_find_what_one_finds`), `k1-cli/tests/cli.rs`, `k1-modules/tests/{project,receipts}.rs` |
| **Parser fuzzing & full-library formatter token/comment/break preservation** | `syntax-v2/tests/fuzz.rs` (20,000-deep parens, adversarial angles, NUL bytes), `syntax-v2/tests/format_source.rs:66-82,148-200` (all 1,013 `lib/` files) |

---

## Ledger Mapping Summary (All 1,191 Area 5 Files)

All 1,191 files are retired on purpose as files (`k1-cutover-plan.md:27,66`), and each row in `ledger.tsv` records its primary surviving behavioral gap class and finding IDs:

| Legacy Directory | Files | Ledger Class | Findings | Summary |
|---|---:|---|---|---|
| `crates/kernel/tests` | 36 | `D,C,F` | `X-01,X-03,X-04,X-05` | Retired with legacy kernel; core formers pinned, `X-01`/`X-03`/`X-05` rebuilding on `nice-einstein-bw01bs`, `X-04` (`self.vm.decided`) open |
| `crates/elab/tests` | 259 | `D,C` | `X-06..X-09,X-11,X-16,X-17` | Retired with legacy `elab`; remaining gaps in Paterson/cycles, `priv` registries, surface `Squash`/positivity, advanced `decreases`, tactic negatives, axiom provenance, `csimp` |
| `crates/cli/tests` | 90 | `D,A,C` | `X-02,X-10,X-12,X-13,X-15,X-16` | Retired with legacy `cli`; unpinned `--expectations`, `--limits`, named-arg cache rename, stack-budget overflow, axiom provenance |
| `crates/cache/tests` | 4 | `D,C` | `X-12` | Retired with legacy `cache`; segment corruption & sealed isolation pinned, `KEY` bump & named-arg rename open |
| `crates/syntax/tests` | 14 | `D,C` | `X-14` | Retired with legacy `syntax`; `lib/` token/comment/break preservation pinned, non-UTF-8 / repeated header params / fuzzed fmt open |
| `crates/linked/tests` | 11 | `D,C` | `X-13,X-14` | Retired with legacy `linked`; `NULL,0`/canaries pinned, `mmap` guard pages & dual 8/16-byte SysV `rsp` alignment open |
| `crates/export/tests` | 4 | `D,C` | `X-02,X-18` | Retired with `crates/export`; K0 differential parity narrowed to 39 hand-coded cases |
| `crates/lsp/tests` | 1 | `F` | `X-18` | Retired with `crates/lsp`; editor/LSP in design on `origin/claude/editor` |
| `crates/run/tests` | 1 | `D` | `X-18` | Retired with `crates/run` (`k1-cutover-plan.md:66`) |
| `crates/web/tests` | 5 | `D` | `X-15,X-18` | Retired with `crates/web` (`k1-cutover-plan.md:66`) |
| `lib/_tests/std` | 367 | `D,A` | `X-10,X-09,X-11` | Files retired (`k1-cutover-plan.md:27`); 1,428 `// expect-error` directives lost with no K1 refusal harness |
| `lib/_tests/lang` | 171 | `D,A` | `X-10,X-13` | Files retired (`k1-cutover-plan.md:27`); `owned fn` & lexer/lang refusal directives lost |
| `lib/_tests/native` | 225 | `D,A` | `X-10,X-13` | Files retired (`k1-cutover-plan.md:27`); legacy native/runtime refusal directives lost |
| `lib/_tests/kernel_model` | 3 | `D` | `X-10` | Retired with `lib/kernel_model` (`k1-cutover-plan.md:27,65`) |
| **Total** | **1,191** | | | **0 unread** |

---

## Opponent Pass Record

An adversarial second pass challenged all 18 findings (`X-01`–`X-18`) against `origin/master` (`39bdada87`) and `origin/claude/*` branches:
- **Removed (sub-claims completely disproved):** **2** major sub-claims — `X-17` evaluator-vs-kernel differential agreement (65 `oracle()`/`kernel()` calls in `crates/k1-codegen/tests/support/mod.rs:193` already test 3-way `k1::Env::whnf == eval.rs == C99` agreement) and `X-15` parallel-worker determinism (`crates/k1-modules/src/lazy.rs:612-651` already tests 1-vs-8 workers across 20 runs).
- **Reclassified:** **7** findings — `X-01` (`A -> F`), `X-03` (`A -> F`), `X-05` (`C -> F`), `X-06` (`A -> C`), `X-13` (`A -> C`), `X-15` (`A -> A/C/D` split), `X-17` (`A -> B` after removing eval-vs-kernel).
- **Confirmed:** **11** findings (`X-02, X-04, X-07, X-08, X-09, X-10, X-11, X-12, X-14, X-16, X-18`), with **7** factual/sub-claim corrections (including `X-10` `lib/` direct-`¬` theorem count `2 -> 43`, `X-14` `format_source.rs:66-82` token/comment/break checks, `X-11` `nat_ring` unused arg test at `tactics.rs:248`, `X-04` sharper `self.vm.decided` proof at `k1-arena/src/judge.rs:310-321`).
