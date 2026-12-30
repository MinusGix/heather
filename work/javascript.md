---
title: Prove JavaScript rewrites from the language specification
reviewed: 2026-12-30
---
## Done when
A reader can take a real ECMA-262 rule through regeneration, correct a bad step without editing generated code, and prove a law that accounts for both results and side effects.

## Evidence
The [design and feature list](../docs/library/javascript-design.md) follow 140 algorithms. A generated interpreter and congruence proofs support certified simplification of the nine read-only operators. `Host::or_coalesce_iff` characterizes `x || y` versus `x ?? y`. Mutating a rule broke a client proof and a local correction restored it. The two corrections for loose equality below apply to the 2026 release.

`ShortCircuit::write_back_iff` characterizes an unconditional store. `PropertyOps::one_key` and `simple_key` distinguish when a computed key is converted. The [assignment comparison](../docs/library/javascript-assignments.md) found 28 distinct disagreements across 220 inputs per engine. Both Rust kernels replayed the 220 matching equations. The fixture uses the generated key conversion and records the method receiver and arguments. See [[literal-pattern-replay-cost]] for a cost measured during replay.

`ObjectHeap::has_find`, `get_find` and `set_find` reduce delegation to first-descriptor search on finite ordinary prototype chains. `deleted_binding` proves the strict error and sloppy outcomes for a property that disappears from an object environment during the right operand. `bound_logical` preserves the chosen binding across arbitrary getter and right operand effects.

`PropertyOps::comma_unbound` shows why removing `null,` from `typeof (null, x)` can change a throw into a string. `Value::type_undefined` characterizes that string for an already obtained value. The review of the pinned 2025 edition applies TC39's real editorial correction of the test for the internal call method. The 2026 pin remains untouched.

[The web importer](../docs/library/javascript-web.md) checks the HTML and Web IDL contracts. `Browser::logical` accounts for the callable, falsy collection. `DocumentAll::stable` covers two calls to the getter and `shadow` explains how the property can return an image. Web IDL writes use an explicit local hypothesis about a missing return. Firefox matched all 99 observations. Chromium differed on six involving an image named `all`. Both passed the sixteen pinned Annex B runs.

`GetV` passes the original receiver to a getter even after boxing. `Calls::method_found` recovers the callable object and post-read state. The 2025 review now translates the eight rows of the `ToObject` table.

`Calls::computed` uses the generated `ToPropertyKey`. `normal_string` discharges its normal-return assertion and `string_via_key` factors `ToString` through key conversion, preserving effects and failures.

Both conversions between a string's bounded code units and UTF-16 bit vectors round-trip by proof. A positive difference between leading units lets all 2,644 Node and Test262 equations replay in Lean, including lone surrogates.

`Calls::date_hint` shows how an arbitrary object can borrow the Date conversion method. `Draft::date_agrees` proves the refactor through `ValidateStringOption` preserves the value or exception and all final state. The separate draft pin keeps the helper out of the 2026 operation count.

The four shells agreed on all 287 proxy and Date traces. Both Rust kernels accepted every equation. `KeyProbe::text_as_key` relates interpolation to computed keys for arbitrary scripts of replies. It distinguishes a normally returned symbol from a thrown one.

`delete_twice` proves idempotence and `delete_reveals` reduces any successful ordinary deletion to lookup on the original ancestors. `read_after_delete` identifies the inherited getter and its receiver. `DeleteTarget::identifier_agrees` and `computed_agrees` justify the smaller domain after early errors. `delete_null_computed` distinguishes evaluating a key from converting its value.

The pinned Test262 runner now checks global script semantics before scoring a shell. The [delete and with groups](../docs/library/javascript-assignments.md#deleting-a-property-or-a-binding) distinguish early access to the key from early conversion of its value and exercise name resolution through proxies.

`ThisPath::binds` and `skip` characterize the first imported Repeat loop. `SuperContext::logical_at` fixes the receiver before the index, the base after it, and the converted key at GetValue. `delete_computed` explains why delete may evaluate the index but cannot convert its result. The pinned super property group runs 43 Test262 files in 82 modes.

The [moving super comparison](../docs/library/javascript-assignments.md#which-prototype-receives-the-write) proves all 246 predicted traces and 217 inequalities against the four shells. On 21 inputs no engine matched the model. `SuperProbe::saved_base` checks a case where all four produced different traces.

`delete_nullish` and `delete_at` cover a key with side effects. In the [48 computed deletion cases](../docs/library/javascript-assignments.md#can-converting-the-key-change-the-error), QuickJS converted the key in eight nullish cases. All other observations agreed.

`PropertyOps::expand_iff` characterizes expanding a logical assignment into a short circuit and simple assignment, including all right-hand effects. In the [scope experiment](../docs/library/javascript-assignments.md#which-binding-receives-the-write), `same_answer_wrong_object` shows the expressions can return the same symbol while updating different objects. The four shells returned 812 distinct traces for 360 inputs. Both Rust kernels and the checker proved in Lean accepted all 5,401 entries, including the intermediate heaps, 360 final equations and 452 disagreements, at the default per-proof limit.

The [typed call index](../docs/library/javascript-design.md#which-rule-made-this-call) joins 927 steps to 319 tests, 399 calls and their generated definitions. It follows 106 narrowed arguments or receivers and marks seven that use explicit assertions. ESMeta agrees on ordered calls. `MethodScope::base_cases` and the three null-base laws complete the successful-index cases for `super`.

[Private elements](../docs/library/javascript-private.md) have per-object storage and the HTML host check. `Calls::install_during_assignment` proves that the right operand of `=` can install the very field it writes. `missing_before_rhs` rules this out for logical assignment. Both Rust kernels and the checker in Lean replayed 4,497 entries, including accessor, independence, duplicate and host stability laws.

[Property access and membership](../docs/library/javascript-private.md#how-does-a-spelling-become-a-key) cover the six member and call suffixes plus both kinds of `in`. `outer_exists` discharges the non-null recursive call to private lookup. `same_text_different_brand` proves opposite results on the same receiver for two declarations with the same spelling. The four shells passed all 69 Test262 `in` runs, including the async case. Both Rust kernels and Lean accepted the combined property laws, ESMeta proofs and draft review, 4,863 entries.

[Class initialization](../docs/library/javascript-private.md#what-survives-a-failed-constructor) processes the two lists on the constructor. `duplicate_method` stops all field initializers. `duplicate_field` keeps effects of the initializer, including reentrant changes. `partial_install` explains why a failed constructor can leave a private field on a non-extensible object. The 2025 review records the narrower constructor domain. All three checkers accepted 5,467 entries including the draft and structured comparisons.

The [private comparisons](../docs/library/javascript-private.md#what-do-actual-classes-do) cover 369 common cases and 85 browser cases. All three checkers accepted 6,093 entries including 454 predictions and 53 distinct differences. QuickJS disagreed about setter-only membership, SpiderMonkey 128 about setter receivers on proxies, and Chromium about direct installation on WindowProxy and Location. The four shells passed 158 Test262 runs apiece. Two tests for the Stage 3 non-extensibility proposal run separately and failed on all four.

[The extensibility invariant](../docs/library/javascript-private.md#when-does-a-proxy-have-to-tell-the-truth) compares the trap with the saved target queried after the call, including the entire final state. The source map lists the ordinary and proxy implementations independently. Both Rust kernels and Lean accepted all 5,638 entries in the combined review. The engines passed 462 available runs. Two QuickJS runs required a separate realm unavailable in its shell.

[The proposed instance checks](../docs/library/javascript-private.md#what-would-change-under-the-stage-3-proposal) are a separate translation of three edited algorithms and their unchanged caller. A successful proposed run on an ordinary object preserves the entire result of the released initialization. The post-initializer agreement law gives an exact test for a private field.

[Side-by-side comparison](../docs/library/javascript-private.md#can-both-constructors-succeed-and-leave-different-heaps) shows why the ordinary receiver matters. A proxy can revoke itself during trap lookup even when both constructors succeed. All six engines agreed with 2026 in all 257 programs. On 168, the proposed behavior differs. Both Rust kernels and Lean accepted all 5,569 entries including 514 predictions and 336 inequalities.

[Numeric strings](../docs/library/javascript-numbers.md) use 25 productions checked against ESMeta and Unicode 17 space separators. A 24-state scanner proves every successful integer parse is a Number parse with the same exact digits and scale zero. The generator exposed a dependent early-return bug. The elaborator now checks direct exits against the branch type. See the regression in [leave.hthr](../crates/k1-cli/tests/leave.hthr).

[One-unit classification](../docs/library/javascript-numbers.md#what-can-we-check-against-an-engine) holds for both grammars. All six engines gave the same 35 successes and values among 65,536 inputs. They also agreed on Number acceptance and BigInt value in 310 cases covering every scanner transition. Both Rust kernels and Lean accepted all 6,225 entries including 310 separate parse records.

Each generated digit now has a proof of its radix bound. `correct_digits` excludes signs on binary, octal and hex literals. `nondecimal_is_integer` recovers an identical integer parse whenever the Number parser accepts one of those bases. Four invalid mutations fail to check.

[Decimal conversion](../docs/library/javascript-numbers.md#from-digits-to-a-binary64-value) uses all eight StringNumericValue rules and checks 17 ESMeta targets. The proof brackets the exact rational between both permitted candidates for long decimals. `independent_iff` characterizes agreement for all choices. The laws for sign, zero and extreme exponents also replay in both Rust kernels and Lean.

[Three numeric conversions](../docs/library/javascript-numbers.md#converting-a-javascript-value) make the two ParseText goals visible to the type checker. `integer_precludes_nan` holds for every rounding policy. `object_number` and `already_number` establish exactly where ToPrimitive can have effects.

[Bit comparisons](../docs/library/javascript-numbers.md#comparing-the-bits) cover 592 strings per engine. Six engines admitted two distinct shared policies. `jointly_iff` shows why a sign change can expose an inconsistent choice even when both answers pass alone. Both Rust kernels and Lean checked the symbolic laws for this comparison. Closed rounding equations replay in the arena kernel.

[Loose equality](../docs/library/javascript-loose.md) follows all 64 type pairs. Raw ESMeta steps expose both incorrect assertions in the 2026 release. TC39 #4067 supplies exact edits for steps 9 and 10. Both Rust kernels and Lean accepted 5,163 entries, including symmetry after reads, the traced Boolean throws and a failure of transitivity for every large odd integer string. The proof of integer spacing works for any format.

A [second reader](../docs/library/javascript-loose.md#checking-the-recursive-equations) emits the unspecialized clause as a single unfolding. The table is the unique solution after both edits. If any default conversion can throw, both edits are necessary. This includes an actual proxy which throws any chosen value. Both Rust kernels and Lean accepted 5,212 entries.

[Comparison contexts](../docs/library/javascript-loose.md#what-comparisons-can-distinguish) distinguish exactly the Map and Set keys. Both Rust kernels and Lean accepted 5,125 entries, including the precise effect of enabling the web exception. All six engines matched 592 traced equality inputs each. Both browsers matched another 96 with the collection itself, including a throwing getter on the collection. The four shells passed 286 pinned Test262 equality runs each.

[The four relational operators](../docs/library/javascript-order.md) project a single order, preserving reads, user calls, thrown values and final states. The numeric and UTF-16 orders are transitive separately. Heather proves a cycle for the mixed comparison. Both Rust kernels and Lean accepted 5,093 entries. The call checker traces three user-code suppressions to primitive inputs.

[BigInt and a converted string](../docs/library/javascript-order.md#does-a-conversion-hook-change-the-grammar) give four false answers exactly when integer parsing fails. Both Rust kernels and Lean accepted the 5,382-entry proof bundle. Both Rust kernels also checked 960 common cases with 34 distinct inequalities and 124 browser cases with four. The differences all have the BigInt first and a string from a right conversion hook. All four script shells passed 366 separate Test262 runs.

[The tie theorem](../docs/library/javascript-order.md#when-does-a-tie-mean-equality) characterizes exactly when `x <= y && x >= y` has the same result and state as `x == y` for repeatable primitive reads. The proof includes every binary64 value and unbounded BigInts. Both Rust kernels and Lean accepted 5,491 entries.

[Three probes](../docs/library/javascript-order.md#can-any-comparison-distinguish-two-primitives) characterize relational substitution for primitives. The last one depends on the first candidate. A constructive theorem supplies consecutive BigInts escaping any fixed finite list. Both Rust kernels and Lean accepted 5,566 entries.

[Map and Set](../docs/library/javascript-collections.md) share a search for the first live entry. The reader validates each loop separately across the callback. ES2025 lacks the two Map insertion methods. The edition comparison names both additions and checks 135 bodies in full and three with qualifications.

[The collection laws](../docs/library/javascript-collections.md#what-the-callback-can-do) reduce computed insertion to a call followed by the generated Map setter in the resulting state. Throws retain effects. `Keyed::tests_iff` relates all Map presence tests to all strict and loose comparisons. `Rows::Good` connects ordered storage with a function on keys. The two Rust kernels and Lean accepted all 5,279 entries in the collection context module.

[Collection probes](../docs/library/javascript-collections.md#how-to-compare-real-calls) cover 452 common inputs in six runtimes and 409 upsert inputs in three. Every observation agreed. The two Rust kernels accepted all equations. Four shells passed 334 common Test262 runs each and Node 26 also passed 65 upsert runs. A test corrupts a proposed intermediate entry before a clear and checks that its proof fails.

[Live iteration](../docs/library/javascript-iteration.md) covers Map and Set `forEach`. `RepeatKey::forever` proves a Set initialized by `add` can provoke arbitrarily many callbacks while keeping size one. `once` proves that re-adding the key without deleting it returns after one callback. A bound on rows suffices for termination. Preserving the unvisited suffix suffices for agreement with a fold. Both Rust kernels and Lean accepted 5,297 entries for the singleton examples and 4,978 for the bisimulation with a counted loop. All 224 comparisons agreed in six runtimes. Four shells also passed 100 pinned Test262 runs each.

[The string bridge](../docs/library/javascript-strings.md) connects nine generated operations to Web IDL and Infra. `UTF16::advance` proves that the structural scan follows indexed `CodePointAt`. `UTF16::bounded` recovers every JS String, including unpaired surrogates. `UTF16::chunks` characterizes precisely which cuts break repair. `WebIDL::exact` includes the final state of a throwing conversion. `Replacement::unique` and `exhaustive` enumerate all 2,049 inputs for U+FFFD. The 2025 table and both earlier callers agree at the continuation.

[String comparisons with engines](../docs/library/javascript-strings.md#compare-real-strings) cover 114 UTF-16 inputs on six engines and the same 114 conversions through Web APIs on four. Both Rust kernels and Lean checked all 4,758 globals. All six engines passed the full sweep of single units and surrogate pairs. The script shells each passed 108 Test262 runs.

[URLSearchParams](../docs/library/javascript-url.md) uses eight URL operations on a detached list. Web IDL checks the argument count before any conversions. The proof of `replacement_keys` covers the 2,049 names through both calls. `SearchParams::all_tests` proves equality after stable sorting is equivalent to indistinguishability by every finite sequence of converted list operations and size observations. Both Rust kernels and Lean checked 5,938 globals.

The pinned Window runner verified the original WPT harness and nine URLSearchParams files. Chromium 156 and Firefox 153 both passed 49 of 51. The two opaque-path failures already differ on input. Firefox also removes spaces on deletion without a fragment. See [the before and after comparison](../docs/library/javascript-url.md#comparing-browsers-to-web-platform-tests).

`heather wire --only SearchParams::all_tests` exports the observation theorem and its transitive dependencies. The independent checkers accepted all 642 entries with zero axioms, down from 5,938 in the full file. CLI tests cover dependencies that occur only in a proof, cached imports, unknown names and the axiom check on the original graph.

The [TextEncoder translation](../docs/library/javascript-encoding.md) connects Infra conversion to the WHATWG UTF-8 encoder and both scalar loops. `Encoding::minimum` gives the least uniformly sufficient buffer, `grow` proves exact resumption and `sufficient_iff` classifies the single contexts that detect every difference observable through concatenation. Both Rust checkers and the checker in Lean accepted 4,914 entries for the laws, 445 for agreement with the standard encoder and 6,364 for 898 observations agreed by both Nodes, Chromium and Firefox. Four well-typed encoder mutations failed their proofs.

The [URL encoding proof](../docs/library/javascript-url-encoding.md) now connects the WHATWG UTF-8 encoder to the opaque path state and the URLSearchParams form writer. The path can lose one validation error when the last space is pre-escaped, with identical output. Serialization of a converted list is injective. Synchronizing after stable sort captures exactly the observable behavior of detached list programs. Both Rust kernels and Lean accepted all 6,627 entries for the path collision family and all 8,356 entries for the combined observations. Both Nodes matched all 56 pathname cases. Chromium and Firefox each differed on 38, all at the first read. All four agreed on 249 form cases. The small code unit certificates use the shorter comparison for low values. Both Rust kernels and Lean rechecked the two comparison files together with the collision proof in 8,374 entries.

[String indexing](../docs/library/javascript-indices.md) adds `ToIntegerOrInfinity` and four methods. `JSIndex::identify` shows that a string with k code points can be identified with k + 1 calls to `codePointAt`, even in the presence of unpaired surrogates. `JSIndex::optimal` proves this count is minimal except at length 2⁵³ − 1, when k calls suffice and are necessary. `Draft::at_agrees` checks the extraction of `ToAbsoluteIndex` for arbitrary conversion hooks and state.

## Remaining
The caller supplies decimal formatting for numeric keys, function bodies, the private environment chain, non-object environments, and allocation. There is no JavaScript source parser. Iteration can diverge through repeated calls. Divergence inside any one call is still out of scope. Account for any prose left unresolved by a source parser.

## Resume
Run `scripts/ecma-import/opaque_model.py`, `compare-opaque.py` and `compare-form.py` in the same directory for the two path reads and the ordered-list writer. Check encoding with `scripts/ecma-import/text_encoder.py` and `scripts/ecma-import/compare-encoding.py --engine node --replay`. Use `wire --only` for individual cross-library proofs. Run `scripts/ecma-import/url_methods.py` and check `examples/javascript/url_arguments.hthr`. Run `scripts/ecma-import/compare-strings.py --engine node --web --replay`. Run `scripts/ecma-import/web_strings.py` and follow `--uses CodePointAt` to the three cursor loops. Check the effect of removing the indexed bounds test. Run `compare-collections.py --for-each --engine node --replay` and follow `--uses Call` to the live-row guards. Use `--plan ToString` to follow the numeric formatting dependencies. Use `--uses ToString` and `--source-map` to trace the existing dependencies. Use `--uses IsLooselyEqual` to see the repaired assertions. Run `compare-equality.py --engine node --replay`. Use `--uses ToNumeric` to trace both primitive conversions and check `examples/javascript/order_examples.hthr`. Run `compare-order.py --engine node --replay` for the engine differences.

## Handoff
Use the [generated index](../examples/javascript/README.md) to jump between pinned source and generated blocks. Run `scripts/ecma-import/translate.py --show SetMutableBinding`, check `examples/javascript/observations.hthr` and run `python3 scripts/ecma-import/test.py`. ESMeta 0.7.3 matched all 109 operation step trees, 108 normalized signatures, 31 grammar targets and 399 call sites. Its result type for `ToIntegerOrInfinity` omits both infinities. The independent JSON translation of all 31 Evaluation rules agrees by proof. The draft at `db75a09a` agrees on all 140 rules. For 2025 at `84b38ad8`, `=` only agrees on simple targets and patterns because that edition rejects web compatibility targets before execution.

Both Rust kernels and the checker in Lean accepted all 4,503 globals in the super and deletion proofs. They also accepted the 57-rule model together with 2,644 Node and Test262 equations, 220 assignment equations, 99 web observations, ESMeta proofs and draft comparisons. See [[generated-equality-with-a-proof-field]] and [[rw-misses-a-nested-call-in-a-projection]] for two proof-writing limitations.
