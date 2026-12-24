# Notes the readers gave when they paused (2026-12-23), for their final reports

## B (75 of 75 left; read most, decided none)
- `by read` accepts select, rotate, `/ 7`, `% 16`; `x % 16` compiles to 24 bytes. Probe in try-B unfinished.

## I (103 of 118 left)
Not yet filed:
- Limits: a check that reaches its CPU limit is killed with no message; `--timings` and `--profile` write nothing. With 1 GiB it panics in crates/k1/src/nesting.rs. Goes into `limits-flag`.
- Showcase: none of the 33 programs in docs/showcase check; nothing tests them.
- `// expect-error` and `heather test` are gone.
- `--pr` and `--fast` run the same full lane.
- No `cache status` or `cache prune`; each edit leaves another segment; `heather gc` removes only registry files.
Findings:
- scripts/sentinel still builds heather-cli and passes --limits, so the nightly can't finish. Last published record is red (stopped in the bisect); last green it records is 2026-12-19.
- The cache key `K1DB/modules10/elab57` is bumped by hand.
- Branch `claude/editor` has an editor design in progress.
- Run the `halves` example in `heather-eval` first.
Questions: is the furnace box still used; where do old examples and showcase programs live; milestones for kernel and infrastructure?

## G (50 of 67 left)
Found, not filed:
- omega and division (belongs to F, F files it): `n < 256` ⊢ `n / 16 < 16` gives "counterexample … n / 16 = 16"; `20 / 9 == 2` runs out of steps; `18446744073709551616 + 1 == 18446744073709551617` fails. Old closed issues: omega-div-mod-expansion, omega-constants-beyond-u64.
- Decimal and hex literals: `1.5` gives "bad natural". No open owner (`float-literal-entry` is closed). Goes to E.
- `x / y`, `x⁻¹`, `x ^ n` at any number type: `k1-math-notation` (E) owns it, needs the label.
Plan: done: float-ops-evaluate-at-binary64, riemann-integration (rest to step-families-and-order), probably restate-generic-analysis-with-numerals and nat-wide-evaluation. Merge: log-grid-gap → exp-box-narrowing; carrier-respects-as-rewrite-evidence → rewrite-on-any-goal (F); inverse-power-notation, carrier-division-through-class → k1-math-notation (E). Rewrite: interval-evaluation-budget. Almost all others keep.
Losses in order: CReal has no class instances (real-completeness-interfaces); exp/log/sin/cos of a real (real-functions-and-derivatives); correct rounding proofs (floating-point-formalization); error model (float-error-sharper-model); by intervals (interval-log-and-reduction); exp ends (exp-box-narrowing); float-conformance-vectors; float-kahan-bound; float-double-rounding, float-stochastic-rounding, float-veltkamp-subnormal; apartness-structures.
Least sure closing: float-model-rounding-rounds-to. Question: should CReal get its instances before more analysis? Recommend yes.

## H (99 of 99 left; read all, tried half of the cost cases; more in H-NOTES.txt)
- codata-run-refused-by-kernel passes: close as done. Flat cost: shared matches, struct updates, wide numbers, word recursion by Refl.
- Bad: `by ground` on `(N: BitVec(64)).toNat <= …` 12 s at 200,000, stack overflow and abort at 1,000,000. False claim `leb(n,c) = leb(n+1,c)` only says "nesting limit" from 3,000. `x * x % x = 0` by Refl refused for pow(2,20).
Losses → owner: export to Lean/Rocq → heather-proof-export; K0.5 proofs → core-kernel-bootstrap; K0 metatheory (k0_domain_*, k0_lr_*, k0_fund_*) → definitional-inversion-domain-model; corecursive functions, and `codata` treated as an inductive type so `Stream<A> → Empty` is provable → codata-up-to-friends-round-2; `partial fn` silently ignored → partial-functions-coinductive; `within` → proof-worlds; lib/kernel_model → kernel-model; Eutt::rec_cong, Bisim::mrec_iter → none yet.

## F (112 of 112 left; read all; ~100 goals tried, files F-*.t)
- `ground` does much of old grind, cases h, split_all: injectivity, clashes, ∨ hypotheses, ∧/↔ goals, conditional rewriting, Bool guards, IH rewriting. Fails on `a < b ∨ b <= a`, a recursive Option pipeline, a word mask.
- `omega` prints "counterexample" for true statements (`n / 10 % 10 = n % 100 / 10`; `a % 6 = 0` ⊢ `a % 3 = 0`); ignores →, ∃, Bool guards in hypotheses; refuses goals with ∨ ∧ ↔, `omega(h)`, Int goals `a <= b + 1`, `a - b + b = a`. max/min work.
- `ring` refuses `f(k)` as unknown on Nat; works on Int and words of any width. `linarith` can't use plain Order, products, denominators. `grind`: congruence, clashes, named lemmas. `rw` closes only equations. `simp`: no local laws, no unfolding, equations only.
Losses to file: omega on ∨ ∧ ↔ and Int; simp_only and law sets; induct f(x), cases h, invert; rewrite along ≈; norm_num, intervals, nlinarith, positivity, mono, sets, wlog; push_inv, frame_from, verify_loop; a documented way to write tactics in Heather (`register tactic` accepts a Tac program, only used in Rust tests, untested from the command line).
Next: rerun the end of sq.t from bv_shift, then one strong issue per tactic.

## A (112 of 112 left; read all; details in A-notes.md)
Refused: break, continue, early return; `a..b`; `&mut xs[0]`; `by read` on List<Point> and enum parameters. while-decreases-branch-assigned-measure looks done. runtime-loop-read-twice-runs-twice belongs to B's native-reader-one-loop-for-all-values.
Planned targets: ownership-checker, ownership-soundness-oracle, unique-fact; lending-in-k1, rt-several-written-spans, return-tuple-follow-ups; owned-packed-records-followups, layout-first-order-description, datarepr-separation, arena-handles-push-and-new-vec, owned-div-rem-and-stack-arrays, owned-table-after-routine, runtime-nat-checked-arithmetic, memory-bound-certificates; pure-imperative-statements, loop-invariant-in-source-k1, loop-invariant-rules; effects-uniqueness-surface, io-program-whole-theorem, effect-interfaces-over-carriers, runtime-extern-c-abi, runtime-fn-recursion.

## D (112 of 112 left; read ~105; details in D-NOTES.md)
For F: omega doesn't read a hypothesis of 6 joined ∧ facts to the end (false counterexample), 5 work.
Nobody's: a record with 65 fields is refused as "duplicate or excessive fields".
Cost: 12 statement `if`s in a row that assign a variable run out of fuel (8 work); nested, 7 fail.

## J (37 of 72 left)
Draft not applied: b-J/finite-maps-and-multisets (saved as J-finite-maps-and-multisets.md); file `search-trees-and-maps-laws` first.
Losses not filed: laws of search trees and maps, heaps/sequences/range trees; methods `xs.len()`; shared collection classes (view-class-and-syntax); union-find/store/e-graph laws; general-width word laws; sums; SWAR matching; `++` on strings, `'a'` patterns, `==` on lists.
Questions: 1 thin collections get their laws back (yes, maps and heaps first); 2 one class for finite maps (yes, after); 3 one class for decidable equality (yes); 4 frames use the ordinary order classes (yes).
Least sure merges: class-carrier-division-gaps, subtype-transfer-and-evidence, finite-trapping-stack, positive-refinement-type, transition-run-predicates-migration.

## E (100 of 101 left; drafts in E-*.md)
File first: check-reports-only-the-first-error — but group I already filed `check-reports-every-error`, so use that one. Then messages-that-dont-say-what-is-wrong, error-codes-and-explain-k1. arm.md is for inner-column-diagnostic-span.
Likely closings (accepted or good message today): annotated-let-eq-inside-lambda-parens, chained-dot-ambiguity-reported-as-unbound, class-carrier-as-term, display-targs-under-binder-ellipsis, empty-inductive-displays-as-false, diagnostic-numeral-parameterized-carriers, section-display-other-carrier-symbols, quantifier-notation-in-type-arguments, retire-angle-bracket-type-arguments, omega-sums-through-instances, formatter-indentation.
Still true: numeral-arm-fixes-nat-before-the-other-arm, fmt-type-starting-with-a-block, named-arrow-captured-by-pi-constructor, constructors-shadow-functions, "no instance" half of x86-import-changes-number-operators.
Losses: only the first bad declaration reported; `++`/`⊓` on lists and strings; `o?`, `f?(x)`, no Option::bind; warnings, --review, --fix; missing arm not named; error codes and explain; ranges and slices; literal suffixes, decimals, word patterns; xs.len(); `↑n`; sym(h)/cong(h) without endpoints; `[x, y]` patterns, `[T; n]`, literals for own types; `Foo::blorp` by expected type; two instances for one type accepted silently.
Question: `|>`, inline `enum A|B`, `type X = …`, `instance C<T> ⟨…⟩`: close unless still wanted.
For others: ranges, slices, return → A's pure-imperative-statements. `if i < n { need(i, n) }` doesn't give omega the test, `if h: i < n` does; `Some(need(n))` doesn't search for the proof → D or F. The brief is wrong on inferred measures: `half(n - 2)` checks without decreases. D's notes say measures aren't found: settle that.

## C (70 of 70 left; read all, every decision planned; ~30 drafts exist only in the reader's context: save them first on resume)
Checked: Sha2::digest of "abc" by Refl() is right, no test on master. vendor/sequent-isa/arm64isa.hthr doesn't load. lib/std/sys/os/linux checks but stands on the old x86 model. lib/native has no rotate, byte swap, wide multiply, add-with-carry. lib/native/examples/machine.hthr hit 120 CPU-s at 2.9 GiB (cold).
Losses → owner: nine small programs → new static-linux-programs; proved code linked into Rust/C → elf64-structured-image; calls → x86-calls-stack-frames; Linux process model → linux-syscall-trace-model; compiled SHA-256 → sha2-compress-native; native_matcher def → regex-dfa-compiler; Heather lexer → heather-lexer-evaluated, self-lexer-linked; lift-obj, audit-obj → foreign-binary-contracts (hih-foreign-code); perf-obj, sim-obj, perf-fit → new machine-code-speed-tools; superopt-obj, mine-rules-obj → isa-checked-peephole-rules; ARM model → arm64-hol-observation-replay.
Overlaps, C's stay the owners: x86-calls-stack-frames / native-procedure-contracts (B); elf64-structured-image / native-library-exports-design (B); static-linux-programs / io-program-* (A).

## To do first at 00:55 (message from the coordinating session; check each against master after merging)
- Merge origin/master: docs/agent-policy.md is new and short, the old section numbers are gone.
- bookkeeping-auto-merge: close (the coordinating session merges tested branches). tracker-gardener: a scheduled pass is dropped, `scripts/issue garden` stays; close, or keep only what the script lacks. dependency-requests: `degraded-by:` and `slowed-by:` dropped, `blocked-by:` stays. workaround-markers, review-by-trust-boundary, enabling-area-directions, area-notes-and-roadmap-map: decide as usual, correct references to the policy's old sections. (Tell the readers who have them.)
- docs/roadmap.md refers to the policy's old sections in three places (§1–§4, §1, "what they ask").
- docs/research-tree-map.md is deleted: remove links in roadmap, issues, work.
- Compilation through C goes away: issues/no-c-in-the-build.md. My texts that recommend that route need a change: roadmap (`hih-self` milestones text, "through C first"; "heather build compiles through C"), work/compiler-self-host, work/kernel-self-check. Tell the readers (c-backend issues, codegen issues).
- The proof guide is written anew: issues/proof-guide-rewrite.md. Its first step tries every form of the old guide in K1: put the readers' results (A, D, E, F, G notes) there.

## G final (67 of 67)
Order of losses: real-completeness-interfaces, real-functions-and-derivatives, floating-point-formalization, float-error-sharper-model, carrier-respects-as-rewrite-evidence (rw along ≈ at Rat), interval-log-and-reduction, interval-evaluation-budget, exp-box-narrowing, float-conformance-vectors, float-kahan-bound, float-double-rounding/stochastic/veltkamp, apartness-structures, formal-power-series, k1-math-notation (E).
Questions: CReal instances first (yes); which float theorems first (correct rounding, then error model); a class for a field without order (yes, with division: integers-mod-n).
Least sure: nat-wide-evaluation, float-ops-evaluate-at-binary64, restate-generic-analysis-with-numerals, localic-real-numbers (done); real-number-foundation (merged).
Check: F has an issue for omega with division; k1-math-notation gets the two deferred texts; link one-algebra-hierarchy ↔ real-completeness-interfaces.

## C final (70 of 70, 3 new)
Order of losses: static-linux-programs (new), elf64-structured-image, x86-calls-stack-frames, x86-idiv-signed-division (operators on SInt), linux-syscall-trace-model, sha2-compress-native, sha2-specification (test vectors), compiled-data-structures (new), regex-dfa-compiler, heather-lexer-evaluated/self-lexer-linked, foreign-binary-contracts, native-proven-formatting-api, machine-code-speed-tools (new), isa-checked-peephole-rules, x86-narrow-and-rotate-forms, lexical-grammar-as-data, native-constant-time, arm64-hol-observation-replay.
Questions: calls before the rest of D and the optimizer (yes); Linux model to lib/x86 after the first object file; ARM: look for a better source first, do nothing until scheduled; cache uses proved SHA-256 only when fast; no simulator, measure against GCC and Clang.
Least sure: x86-64-machine-model, isa-model-platform-assumption, x86-flags-vendor-defined, linked-owned-leaf-shim (done); compile-x86-address-space-margin (obsolete).

## J final (72 of 72, 4 new)
Losses: search-trees-and-maps-laws, heaps-sequences-and-range-trees-laws, positivity-evidence, std-prelude-facade, bitvec-rotates-and-wide-ops, view-class-and-syntax, well-founded-order-combinators, showcases-check-again, sequence-parser-source, finite-maps-and-multisets, undo-and-explanation-laws, stdlib-doc-comment-audit, held-endpoint-decider.
Questions: laws of thin collections (yes, maps and heaps first); one class for finite maps; one for decidable equality; frames on the ordinary order classes; samples for top-of-file comments.
To do: fix compiled-data-structures (sort_native compiles and checks; the missing part is that it sorts: sort-sorted-out-correct). uncurried sweep was wrongly "done".

## I final (125 rows with mine, 7 new)
Losses: check-reports-every-error, lsp-from-the-meta-layer/vscode-lsp-client, heather-eval, axioms-behind-a-theorem, declaration-slice-replay, early-cutoff-registry-and-order-granularity, check-one-declaration/check-a-snippet, module-interface-schema-hardening, sentinel-seed-follows-master/testing-architecture, failing-blocks-in-language, limits-flag, json-diagnostics, wasm-build/web-tutorial-worlds, k1-legacy-examples-and-web/k1-book-revision, releases-to-download, small ones.
Questions: scripts/test --changed (yes); old examples: delete, keep a list; furnace; `failing "…" { }` blocks (yes); C++ for the solver ok for now.
Least sure: shard-long-unit-test-binaries, parallel-kernel-gate, elaboration-cost-overview-2026-11-18 (done); native-process-fixed-cost, native-sort-gate-rail (obsolete).
To do: linked-assembly-bootstrap text into self-hosted-compiler; docs link in projects-and-packaging-design §4; scripts/export-recheck → export-ndjson-third-party-kernels.

## H final (99 of 99, 3 new)
Losses: codata-means-inductive (new), partial-fn-means-fn (new), heather-proof-export / export-ndjson-third-party-kernels, core-kernel-bootstrap, definitional-inversion-domain-model, partial-functions-coinductive, codata-up-to-friends-round-2, proof-worlds, kernel-model, mrec-laws-up-to-taus (new), kernel-soundness-review. Bugs: bitvector-literal-entry-cost (ground overflows the stack), eval-proof-returning-decisions-stall, kernel-unit-against-computed-type-cost.
Questions: Run for while, CoTree::rec for partial fn; K0.5 not as it was, a checker for K1's small kernel instead; port K0 metatheory back (yes); words without effect are errors now (yes, codata first); export soon, Lean first (yes).
Least sure: kernel-failed-conversion-cost (merged), conversion-callee-unfolded-before-the-meet, conversion-respelled-world-compares-reflection, succinct-inductive-values, real-log-* (done), conversion-closed-pairs-across-gates (obsolete).
To do: code-variable-analysis-api text → generators-in-the-language (B); 3,200 lets message → limits-flag (I); export-recheck, k0-5-verify, k0-crosscheck → k1-legacy-scripts (I); Squash(b = true) refused → E.

## A final (112 of 112)
Losses: ownership-checker, pure-imperative-statements, effects-uniqueness-surface/io-program-whole-theorem, arena-handles-push-and-new-vec, owned-packed-records-followups, rt-several-written-spans, loop-invariant-in-source-k1, owned-table-after-routine, runtime-fn-recursion, owned-div-rem-and-stack-arrays, layout-first-order-description/datarepr-separation, runtime-erased-field-answers, return-tuple-follow-ups, owned-behavioral-proof-ergonomics/ownership-soundness-oracle.
Questions: loop invariant spelling `keeps`; no returned views for now; push may stop the run, try_push beside it; Erased means never at run time (yes); datarepr after records, choices, Vec.
Least sure: paths-as-steps-retire-workarounds, loop-invariant-rules, loops-on-one-combinator, runtime-generator-link-cost, holds-bytes-enum-payload.

## B final (75 of 75, 1 new)
Losses: bytes-level-passes, bytes-level-out-of-room (+runtime-fn-recursion), generators-in-the-language, decidable-equality-for-own-types (new), optimizer-rules-as-theorems, function-ir-divide-rows-remaining, bytes-level-copy-and-halfwords, bytes-level-branchless-select, verified-lowering-instruction-coverage, native-differential-harness, facts-on-demand, compile-typeclass-design, bytes-level-language, function-ir-values-in-kept-registers, rotate-idiom-pass.
Questions: generators as Heather functions that return Tac of declarations; Compiled(f) holds bytes and code; order of optimizations; "every program gets a plan" before calls.
Least sure: intrinsic-certification-style, wp-callee-from-lowered-function, function-ir-store-marks-per-function (done); proof-carrying-function-analysis (merged into facts-on-demand; ownership may be the better home), native-assembler-builder.
For the report: compiler-design.md §9 says the word `rule` doesn't exist in K1; the parser takes it and nothing reads it.

## I, audit 07 08 09 11 (56 findings): 34 has, 9 part, 6 new, 6 meant, 1 untrue
Wrong in the audit: E-12, E-08, C-09 (run doesn't replace eval), D-04 (54 of 78 scripts, some named ones work), D-03, C-13, C-14; 720 broken doc links, not 943.
Candidates: check-reports-every-error (M; k1-modules/src/lib.rs, elab-v2-arena); module-interface-schema-hardening (S; build.rs for k1-modules; correctness); function-calls-itself-by-full-name (S?); lsp-from-the-meta-layer (L; claude/editor); heather-eval (M; k1-cli); check-one-declaration, check-a-snippet (M, S); limits-flag (M); sentinel-seed-follows-master (S-M; scripts); early-cutoff-registry-and-order-granularity (M; receipt.rs); tree-sitter-grammar-drift (S-M). Quick: command-line-small-gaps, check-worker-threads, semantic-cache-lifecycle (gc).
Question: declarations-in-any-order (only inside one file, theorems first).

## H, audit 06 and X-04
X-04: no hole (spelling settles the type in K1; 9 false theorems, 16 kernel files, 2,300 random pairs, both kernels right). The test for it is on claude/nice-einstein-bw01bs (equal_at_one_type_and_not_at_another). K-03 partly wrong. New: k1-expr-debug-limit, coinductive-tree-types.
Candidates: codata-means-inductive + partial-fn-means-fn (S); axioms-behind-a-theorem (S-M; k1-modules, k1-cli); heather-proof-export (M-L; new crate); partial-functions-coinductive (L); coinductive-tree-types (L; both kernels, lib/k1, lean/k1).
Question: dependent coinductive types in the kernel (yes, after the kernel review).

## J, audit LIB-B (12 findings: 9 part, 3 has; 2 new: data-structures-stored-in-lists, loop-and-invariant-tactics)
Sample of 80 old public theorems, 10 per group: 46 gone, 26 there/renamed/short to prove, 3 for a much simpler structure, 5 internal. Gone per 10: trees 4, maps 6, hash 5, heaps 7, lists 6, union-find 5, store 5, e-graph 8.
Seven structures hold a function instead of a list (ring buffer, bit set, Swiss table, Robin Hood, xor filter, indexed heap, sparse set).
Audit wrong: B05 push laws kept; B07 14 records, not 37; B08 regalloc still proved right; B12; B04 only 15 of 115 users in lib/std; B15 ground does part.
Library work, folders of lib/std/data, order of value; side by side except 1 before 3b, 5a before 5b:
1 vec/ring_buffer, set/bitset, then hash/ (S, then L; data-structures-stored-in-lists) | 2 tree/wbtree, tree/interval_tree (M; search-trees-and-maps-laws) | 3a list/window (S; heaps-sequences-...) | 3b heap/, graph/dijkstra (M; same) | 4 map/ (M; search-trees) | 5a uf/ (M; undo-and-explanation-laws) | 5b egraph/ (L) | 6 tree/bit_tree, eytzinger, static_btree (M; search-trees) | 7 list/skew, heap/deque, vec/trail_array, tree/fenwick (M; heaps-) | 8 store/, vec/view (M; view-class-and-syntax).
Settle first: a map carries the proof that it is well formed (recommend) or each law asks for it.
Candidates: maps you can rely on (L in total); loop-and-invariant-tactics (L, ground); window laws (S); heaps that prove smallest (M); explanations and undo (M).

## G, audit LIB-A, LIB-B09, 05, 12 (44 findings: 32 has, 7 part, 4 new, 1 meant)
New: supremum-of-a-continuous-function, private-instances-reach-importers (bug), refusals-without-a-test, small-kernel-names-what-it-skips.
Audit wrong: X-07 worse than said (private instances and operators leak); X-06, 09, 11, 12, 14: refused rightly today, tests missing; LIB-B09 about 60 lemmas not needed; S-02 mostly found by linarith.
Candidates: CReal in the algebra classes (M; num/creal, analysis/real/complete); x / y (S-M; claude/design-division ready in 5 commits); floats correctly rounded (M; std/float/arith, round/); word bounds for omega (S; data/bitvec); private instances (S; k1-modules); failing blocks (M; 1,428 uses in 375 files); exp/log/sin/cos (L; analysis/real; after CReal); error model and sums (M; after rounding); supremum (S; analysis/closed_interval).
Side by side: CReal, floats, bitvec, analysis. Division merges first.

## E final (101 of 101, 14 new) and audit 01 (18), 03 (12): has 16, part 9, new 4, meant 1
Losses: check-reports-every-error, append-and-other-operators-k1, pure-imperative-statements, question-mark-leaves-early / guarded-to-option-adapter, named-and-partial-patterns (silently wrong field), lint-roadmap, json-diagnostics, k1-math-notation, names-into-namespaces, methods-on-the-vector-type, decimals-suffixes-and-word-patterns / casting-standard / collection-literal-spread.
Question: close pipeline-operator, inline-enum-types, type-declaration-form, instance-shorthand-syntax? (yes)
Least sure: import-order-moves-goal-spelling, upcast-projection-conversion-cost, let-fanout-diagnostic, traits, requires-placement-syntax.
New bug: tests-that-lose-their-fact. Audit wrong: L-02 (built), L-11 (refused), L-18, L-30, L-31, L-05, L-07, M-12.
Candidates: all errors (M); ++ (M; operators, lists, text); early exit and slices (L); decidable_eq gives instance (M; derive_wire.rs, k1-derive); named patterns: refuse (S), build (M; nominal.rs); e? (M); divide (M); Bool in loops (S; condition.rs); name hints (S; files.rs); unused import (M; lazy.rs); record update proves the rest (S); suffixes (S) decimals (M).
First three: all errors, ++, decidable_eq. Refusing named patterns shouldn't wait.

## C, audit 10 and LIB-C (27: 13 has, 10 part, 2 new, 2 meant)
New: utf8-check-and-edit-distance, cache-lines-touched. Audit wrong: C15 constant time has a plan (native-constant-time); N-04 lift-obj "wanted, not soon"; C01, C03 (old x86 model); C02 40 of 43 laid records in tests; C12, C14, C16 overstated.
Candidates: calls (L; lib/native/machine; under way); object file (M; lib/native/object, k1-cli/src/build); tables of constants (M; machine); UTF-8 and edit distance (S-M; lib/std/text; no compiler); SHA-256 (L); programs with main (L); constant time (M; lib/x86/Thread); today's lexer (M; lib/k1/syntax). First 1, 2, 3; 4 and 8 can start now.

## D final (112 of 112, 7 new) and audit 01 (14: 7 has, 5 part, 2 meant)
Losses: match-arm-equation-k1, match-eqbind-generalizes-passed-hypotheses, fn-recursion-means-the-function / recursion-meaning-check, mutual-recursion-measure-synthesis, nested-inductives-container-fields, indexed-families, named-argument-checking-context-loss, definition-branch-equations, measures-found-again (new), decreases-on-theorems (new), have-destructuring, record-update-indexed-records, strict-conditions, proofs-from-the-context, self-on-a-later-parameter (new), unnamed-fields-and-big-records (new), programs-that-build-code (new). Not losses: statement-ifs-in-a-row-run-out-of-fuel, one-arm-for-several-cases.
Questions: arms change the hypotheses (yes); rw(f, h) over f::True; List<Rose> by translation; self on a later parameter: refuse now.
Least sure: unnameable-generated-names, elab-unifier-completeness, equality-orientation-ergonomics, decreases-generalizes-fixed-parameters, proof-bodies-on-the-workers.
Candidates: equations in arms (M; parser.rs, nominal.rs); arms change hypotheses (S-M; same); a recursive call means the function (M); return/break (M; lex.rs, block.rs, core/loop.hthr); named arguments (S; surface.rs); mutual functions (M; parser.rs, nominal.rs, decreases.rs); List<Rose> (M-L); decreases on theorems (S) and pairs (M); within (library is there).
For the report: surface-plan.md links the closed list-literal-left-of-append.

## Tactics in Heather (tried by me): they DO run
`register tactic m;` on a closed `Tac<Expr>` + `by m(p, q)`: S/mine/prog/p3.hthr checks. No parameters; without arguments "out-of-scope handle"; own request type with Snapshot: "expected natural number". Roadmap corrected.
