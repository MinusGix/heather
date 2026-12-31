---
title: Prove JavaScript rewrites from the language specification
reviewed: 2026-12-31
---
## Done when
A reader can take a real ECMA-262 rule through regeneration, correct a bad step without editing generated code, and prove a law that accounts for both results and side effects.

## Evidence
The [design and feature list](../docs/library/javascript-design.md) follow 575 algorithms. A generated interpreter and congruence proofs support certified simplification of the nine read-only operators. `Host::or_coalesce_iff` characterizes `x || y` versus `x ?? y`. Mutating a rule broke a client proof and a local correction restored it. The two corrections for loose equality below apply to the 2026 release.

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

The [typed call index](../docs/library/javascript-design.md#which-rule-made-this-call) joins 2,395 steps to 733 tests, 974 calls and their generated definitions. It follows 121 narrowed arguments or receivers and marks eight that use explicit assertions. ESMeta agrees on ordered calls outside the BigInt table, which it omits. `MethodScope::base_cases` and the three null-base laws complete the successful-index cases for `super`.

[Private elements](../docs/library/javascript-private.md) have per-object storage and the HTML host check. `Calls::install_during_assignment` proves that the right operand of `=` can install the very field it writes. `missing_before_rhs` rules this out for logical assignment. Both Rust kernels and the checker in Lean replayed 4,497 entries, including accessor, independence, duplicate and host stability laws.

[Property access and membership](../docs/library/javascript-private.md#how-does-a-spelling-become-a-key) cover the six member and call suffixes plus both kinds of `in`. `outer_exists` discharges the non-null recursive call to private lookup. `same_text_different_brand` proves opposite results on the same receiver for two declarations with the same spelling. The four shells passed all 69 Test262 `in` runs, including the async case. Both Rust kernels and Lean accepted the combined property laws, ESMeta proofs and draft review, 4,863 entries.

[Class initialization](../docs/library/javascript-private.md#what-survives-a-failed-constructor) processes the two lists on the constructor. `duplicate_method` stops all field initializers. `duplicate_field` keeps effects of the initializer, including reentrant changes. `partial_install` explains why a failed constructor can leave a private field on a non-extensible object. The 2025 review records the narrower constructor domain. All three checkers accepted 5,467 entries including the draft and structured comparisons.

The [private comparisons](../docs/library/javascript-private.md#what-do-actual-classes-do) cover 369 common cases and 85 browser cases. All three checkers accepted 6,093 entries including 454 predictions and 53 distinct differences. QuickJS disagreed about setter-only membership, SpiderMonkey 128 about setter receivers on proxies, and Chromium about direct installation on WindowProxy and Location. The four shells passed 158 Test262 runs apiece. Two tests for the Stage 3 non-extensibility proposal run separately and failed on all four.

[The extensibility invariant](../docs/library/javascript-private.md#when-does-a-proxy-have-to-tell-the-truth) compares the trap with the saved target queried after the call, including the entire final state. The source map lists the ordinary and proxy implementations independently. Both Rust kernels and Lean accepted all 5,638 entries in the combined review. With the [QuickJS context host](../docs/library/javascript-design.md#testing-across-realms) all four engines passed all 464 runs, including the two that require a separate realm in QuickJS.

[The proposed instance checks](../docs/library/javascript-private.md#what-would-change-under-the-stage-3-proposal) are a separate translation of three edited algorithms and their unchanged caller. A successful proposed run on an ordinary object preserves the entire result of the released initialization. The post-initializer agreement law gives an exact test for a private field.

[Side-by-side comparison](../docs/library/javascript-private.md#can-both-constructors-succeed-and-leave-different-heaps) shows why the ordinary receiver matters. A proxy can revoke itself during trap lookup even when both constructors succeed. All six engines agreed with 2026 in all 257 programs. On 168, the proposed behavior differs. Both Rust kernels and Lean accepted all 5,569 entries including 514 predictions and 336 inequalities.

[Numeric strings](../docs/library/javascript-numbers.md) use 25 productions checked against ESMeta and Unicode 17 space separators. A 24-state scanner proves every successful integer parse is a Number parse with the same exact digits and scale zero. The generator exposed a dependent early-return bug. The elaborator now checks direct exits against the branch type. See the regression in [leave.hthr](../crates/k1-cli/tests/leave.hthr).

[One-unit classification](../docs/library/javascript-numbers.md#what-can-we-check-against-an-engine) holds for both grammars. All six engines gave the same 35 successes and values among 65,536 inputs. They also agreed on Number acceptance and BigInt value in 310 cases covering every scanner transition. Both Rust kernels and Lean accepted all 6,225 entries including 310 separate parse records.

Each generated digit now has a proof of its radix bound. `correct_digits` excludes signs on binary, octal and hex literals. `nondecimal_is_integer` recovers an identical integer parse whenever the Number parser accepts one of those bases. Four invalid mutations fail to check.

[Decimal conversion](../docs/library/javascript-numbers.md#from-digits-to-a-binary64-value) uses all eight StringNumericValue rules and checks 17 ESMeta targets. The proof brackets the exact rational between both permitted candidates for long decimals. `independent_iff` characterizes agreement for all choices. The laws for sign, zero and extreme exponents also replay in both Rust kernels and Lean.

[Three numeric conversions](../docs/library/javascript-numbers.md#converting-a-javascript-value) make the two ParseText goals visible to the type checker. `integer_precludes_nan` holds for every rounding policy. `object_number` and `already_number` establish exactly where ToPrimitive can have effects.

[Decimal enclosures](../docs/library/javascript-numbers.md#which-results-does-the-mathematics-allow) characterize StringToNumber on every parsed record by rational inequalities, nearest-even rounding and the sign bit. For decimal inputs of equal magnitude, a shared policy gives identical results exactly when the signs agree. The proof covers underflow and overflow.

[Bit comparisons](../docs/library/javascript-numbers.md#comparing-the-bits) cover 640 strings per build. Seven builds admitted two distinct shared policies. `pairwise_iff` gives a simultaneous policy for any finite table if every pair has one. A failed check has a witness of at most two rows. Both Rust kernels and Lean accepted the symbolic proofs. Closed rounding equations replay in the arena kernel.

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

[String indexing](../docs/library/javascript-indices.md) adds `ToIntegerOrInfinity` and four methods. `JSIndex::identify` shows that a string with k code points can be identified with k + 1 calls to `codePointAt`, even in the presence of unpaired surrogates. `JSIndex::optimal` proves this count is minimal except at length 2⁵³ − 1, when k calls suffice and are necessary. `StringReader::optimal` meets the bound with only earlier answers to guide the next call. `Draft::at_agrees` checks the extraction of `ToAbsoluteIndex` for arbitrary conversion hooks and state.

The four [indexed reads](../scripts/ecma-import/compare-access.py) have 586 checked equations, including fractional arguments constructed with `JSIndex::exact_fraction`. All six engines agreed with the results. Each of the four shells also passed 164 pinned Test262 runs. The two Rust checkers and Lean replayed all 6,902 entries with the adaptive reader and the draft comparison.

[Array-like indexing](../docs/library/javascript-arrays.md) connects the two length conversions to `Array.prototype.at`. `JSSize::convert_ok` characterizes rejection by `ToIndex`. `ArrayIndex::reachable` proves that exactly 0 through 2⁵³ − 2 are selectable. `last_after_effects` uses the saved length and the state after conversion. The draft comparison runs the candidate clamp and relative-index helper together.

[Decimal keys](../docs/library/javascript-arrays.md#which-strings-can-be-read) specialize `Number::toString` at radix ten. `DecimalKey::unique` gives a unique shortest choice on positive safe integers. `renders_iff` includes zero. `Calls::array_at_refines` removes the formatter from the full computation. ESMeta leaves choice and padding as prose. Run `scripts/ecma-import/index_format.py` to check the independent excerpt and the generated relation.

[The four Number predicates](../docs/library/javascript-safe-integers.md) agree with an independent symbolic evaluation of the ESMeta trees. `SafeInteger::accepted` proves the forward rounding claim for signed integers and both zeros. The converse fails exactly at ±(2⁵³ + 4i + 2) for i < 2⁵¹. `SafeInteger::count` numbers all 2⁵² disagreements without repetition. `shares_iff` proves the two comparisons with adjacent integer inputs suffice, even at overflow. `safe_result` uses the original integer before rounding. TC39 #4130 corrects the notes. The algorithm is unchanged. `safe_notes.py` checks both pins. `SafeNote::release` refutes the three former claims, `SafeNote::draft` proves the corrected ones, and `SafeNote::examples` checks both signed examples.

[Integer conversion](../docs/library/javascript-safe-integers.md#when-conversion-stops-being-finite) makes `isInteger` and `isFinite` coincide after rounding any signed integer. The first magnitude that overflows is 2¹⁰²⁴ − 2⁹⁷⁰. `IntegerRounding::tail` counts the last 2⁹⁷⁰ finite inputs starting at the largest representable value. Six engines agreed on all 319 comparisons with the model at both signs of the boundaries.

[Primitive receiver checks](../docs/library/javascript-design.md#when-does-boxing-preserve-valueof) cover five data slots and eight methods. `Brand::after_object` proves that each valueOf behaves identically on the original and boxed receiver from the state after boxing, even on a mismatched receiver. `SlotLog::stores` discharges its allocator premise. Two pairs of methods have identical bodies, so the ESMeta reader identifies them by structured path and signature as well.

[Constructor prototype lookup](../docs/library/javascript-design.md#how-a-constructor-finds-its-prototype) queries the realm in the state after reading the prototype. `Realms::direct` and `revoked` explain why the same self-revoking proxy can either supply a prototype or cause a TypeError. Both the original and early-returning draft algorithms translate to the same function.

[Number and Boolean](../docs/library/javascript-design.md#constructing-number-and-boolean-objects) share the ordinary allocation path. The proofs connect construction to the getter receiver, slot initialization and both `valueOf` operations. `IntegerRounding::bridge` relates calls of `Number` on any three adjacent BigInts to the proved classification.

[BigInt conversion](../docs/library/javascript-safe-integers.md#which-integers-survive-a-round-trip) preserves exactly 973 × 2⁵³ − 1 distinct integers. The proof gives an index and its inverse for both signs. It also shows why an effectful conversion to a primitive runs once and why BigInt and ToBigInt treat integral Numbers differently.

[Width conversion](../docs/library/javascript-bigint.md) agrees with Heather's bit vectors, including width zero. The proofs characterize the minimum signed width and eliminate an inner cast when its width covers the outer one. The draft helper preserves every bit of the residue. All four shells passed 100 Test262 runs each.

[BigInt expressions](../docs/library/javascript-bigint.md#how-many-bits-must-each-intermediate-keep) compile to the final width with reads, throws and state preserved. Nine arithmetic methods have a second translation from ESMeta. Two constant inputs are indistinguishable in this fragment exactly when they agree on the low bits. For a multiply-add, the multiplier determines how many bits can be dropped.

[Number widths](../docs/library/javascript-words.md) agree with the direct BigInt route exactly for representable integers and multiples of a whole period. The largest input for a nonzero residue depends on its trailing zeroes. Seven builds agreed on all 1,850 pairs in typed arrays and DataView. The draft note check includes the quantifier correction proposed in TC39 #4058.

[Rounding a byte](../docs/library/javascript-rounding.md) gives exactly 128 inputs where rounding first changes the answer. The count includes a construction of each binary64 and an inverse on the exceptions. The comparison of 1,557 inputs proved a disagreement on SpiderMonkey 128 just above one half. Six other builds agreed throughout.

[BigInt formatting](../docs/library/javascript-radix.md) gives a unique shortest spelling in every radix from 2 to 36. The readback theorem connects decimal output to the generated grammar. The String length limit gives a precise first unrepresentable magnitude for each sign and base. Six builds agreed with all 2,651 samples. QuickJS 2025-04-26 inserted one leading zero in 113 of them.

[Decimal conversion](../docs/library/javascript-decimal.md) agrees with direct Number conversion below magnitude 100000000000000008191. Nine magnitudes in the first 21-digit binary64 interval admit either endpoint. One permitted policy can even reverse adjacent integers. All seven builds agreed on all 32,770 signed inputs.

[Bitwise loops](../docs/library/javascript-bigint.md#can-a-bitwise-loop-run-forever) give an exact stopping criterion. Repeatedly applying `x &= x - 1n` reaches zero precisely for nonnegative BigInts, in one update per set bit. For negatives the proof gives the eventual sequence of negative powers of two. All seven builds agreed on AND, OR and XOR for 932 operand pairs. Both Rust checkers and Lean accepted the certificates.

[BigInt shifts](../docs/library/javascript-bigint.md#how-many-bits-does-a-shift-need) extend this compiler with exact input widths. One example uses 21 bits and 5 bits to produce a byte while preserving the effects of both calls. Seven builds agreed on 1,576 inputs, including counts larger than 2²⁵⁶. The certificates passed both Rust checkers and Lean.

[Division and remainder](../docs/library/javascript-bigint.md#can-a-compiler-truncate-the-dividend-first) have an exact precision classification. For a fixed divisor of magnitude greater than one, no bounded number of dividend bits determines the parity of the quotient. For the low n remainder bits the divisor must be a multiple of 2ⁿ. Fixed natural exponents preserve low bits, while even one output bit of a variable power may need the whole exponent.

[Division probes](../docs/library/javascript-bigint.md#how-does-bigint-division-round) compare both operators on 1,119 signed operand pairs. All seven builds agreed with the certificates in both Rust checkers and Lean.

[Test262 operators](../docs/library/javascript-bigint.md#reproduce-the-checks) cover 75 files in 14 folders. Five shell builds passed all 150 strict and default runs each.

[Width coercion](../docs/library/javascript-bigint.md#which-widths-reach-the-value-hook) reaches the second hook after a successful Number conversion exactly for NaN and the open interval (−1, 2⁵³). The theorem tracks the state after that first conversion. All 640 traces agreed across seven builds and replayed in both Rust checkers and Lean.

[Width probes](../docs/library/javascript-bigint.md#can-an-unsigned-result-be-negative) compare 1,075 inputs across seven builds. QuickJS 2025-04-26 returned a negative unsigned result in 160 cases. Upstream f0fd61a8d passed every case. All three kernels checked the equalities and differences.

[Constructor tests](../docs/library/javascript-design.md#can-reporting-a-typeerror-run-a-method) compare 470 inputs on six engines and eight extra browser cases. Both Rust kernels verify the six extra SpiderMonkey 128 diagnostic traces as differences. The other five engines match the model on all shared inputs. All four shells pass 290 Test262 runs each.

[Web IDL integers](../docs/library/javascript-web-integers.md) adds eight integer types in both directions, `IntegerPart` and `ConvertToInt`. `IDLSpan::count` enumerates the 10 × 2⁵² + 2⁴² binary64 values where an ordinary unsigned long long changes its returned Number on a second trip. `IDLInteger::loss` characterizes changes to the integer itself. All six narrow conversions and clamped octets agree with the generated ECMA-262 operations through coercion and abrupt completion. The first run after updating master exposed [[partial-check-receipt]], fixed in `c3066e601`.

[The version change constructor](../docs/library/javascript-web-integers.md#which-version-is-read-first) follows the inherited dictionary through Web IDL, DOM and IndexedDB. `VersionEvent::distance` predicts both version getters on both trips. Chromium 156 and Firefox 153 matched all 72 numeric probes and nine conversion traces. Both returned false for `bubbles` and `cancelable` on all eight constructor inputs, differing from `flag_readback` on six. Each passed the separate WPT for events from database operations.

[The TypedArray model](../docs/library/javascript-elements.md) connects all 12 rows to the generated operations. The first six translations include two table lookups and four decisions. `ArrayElement::separates` shows that byte count, unsignedness and no-tear status together determine the element type exactly when the memory order is sequentially consistent. The 2026 and draft tests on order have different wording and provably agree. The new interpreter and classification laws replay in both Rust checkers and Lean with 3,508 globals and no axioms.

[One assignment](../docs/library/javascript-elements.md#one-string-twelve-readings) gives twelve distinct element readings for the string `"-4295033089"`. `ArrayTrial::twelve`, `optimal`, `closest` and `shortest` cover every UTF-16 spelling and decimal policy. `ArrayTrial::unique` singles out that literal at the two minima. The generated scanner checks digits against the consumed code units. Both Rust checkers and Lean accepted the stronger proof with 9,183 globals and zero axioms. A separate byte comparison agreed on 187 strings in five engines with all twelve types and two engines without Float16Array. The original proof is about value conversion at a valid element.

[Byte conversions](../docs/library/javascript-elements.md#through-the-bytes) now connect both generated operations to that proof. `ArrayTrial::unique_bytes` holds for every choice of byte order in each lane and every allowed fixed NaN encoding. The importer resolves the indirect call in the writer against all nine integer conversions. ES2025 needs a normal completion marker at that site. The reader records the edit on that exact pin. The [buffer proofs](../docs/library/javascript-buffers.md) use the exact bytes at arbitrary valid offsets.

[Rounding twice](../docs/library/javascript-rounding.md#rounding-twice) maps `Math.f16round` and `Math.fround` to the same IEEE conversions as the corresponding typed arrays. The midpoint probe compared 444,416 inputs per engine. In five implementations with both operations, 126,976 changed when the binary32 conversion came first.

[Shortening rounding chains](../docs/library/javascript-rounding.md#how-much-of-a-chain-can-we-erase) uses the exact boundary above every finite floating representation. Heather proves exact widening, including subnormals, and identifies the two routes from binary32 to binary16. The optimizer keeps at most two calls and preserves conversion effects, exceptions and signed zero. Every such chain on Numbers is idempotent.

[Counting two-step rounding errors](../docs/library/javascript-rounding.md#how-often-do-the-routes-disagree) gives a constructive bijection between indices below `31 × 2^39` and Numbers on which `Math.fround` changes a subsequent `Math.f16round`. The lookup tool covers either direction. Five implementations agreed on all 126,976 crossing positions per implementation.

[One Number](../docs/library/javascript-rounding.md#can-one-input-distinguish-all-four-forms) distinguishes the four normal forms of any finite chain of the rounding built-ins. Agreement on this input decides equivalence on every input and initial state, including exceptions and observable conversions.

[Recovering bytes](../docs/library/javascript-elements.md#recovering-the-original-memory-image) characterizes all collisions across byte orders at the same element type. The unaligned DataView probe compares every 16-bit word and checks the observed NaN writes separately from the modeled Number identity.

[Counting byte-order matches](../docs/library/javascript-elements.md#how-many-words-hide-a-byte-order-error) gives a constructive enumeration for binary16, binary32 and binary64. The engine comparison covers every predicted binary32 match and checks an unequal control for each. Use `endian_examples.py` for individual words.

[Ordinary and shared buffers](../docs/library/javascript-buffers.md) add nine operations. A local write preserves every disjoint read. `ArrayTrial::unique_buffered` proves both minima through a write and a read of the resulting buffer. A shared read records the event and its chosen bytes. A growable shared length query reads an eight-byte block with a separate identity. The shared round trip requires a read that observes the write.

[The race comparison](../docs/library/javascript-buffers.md#can-two-writes-by-one-agent-be-a-race) follows the prose algorithms across three editions and compares the exact patch from unmerged ecma262 #4021. The published guard admits every ordered conflict on a strict partial order. `RaceCheck::two_writes` derives the classifications from two generated writes at offset zero. Run `scripts/ecma-import/race_model.py` and check `examples/javascript/race_writes.hthr`.

[Shared allocation](../docs/library/javascript-buffers.md#what-happens-when-the-length-block-cannot-be-allocated) reproduces the same ill-typed call in all three editions. With unmerged #4023, `SharedAllocation::growable_success` accounts for the two fresh blocks and all `m + 9` writes. `interrupted` characterizes the partial heap passed to the error allocator. Run `scripts/ecma-import/shared_allocation.py` and check `examples/javascript/allocation_laws.hthr`.

[Counting the new pairs](../docs/library/javascript-buffers.md#how-many-pairs-are-races-during-allocation) combines the two comparisons. With no reads-from edge between plain writes, `SharedAllocation::exactly_eight` classifies all pairs in the generated suffix under a strict order extending the agent's. The release test admits eight pairs for a growable allocation, #4021 admits none, and fixed allocation gives none under either test.

[Single-agent shared reads](../docs/library/javascript-memory.md) check five supplemental operations, the byte-source rules, three validity tests and the memory order across all three pins. `Memory::determined` forces every chosen byte from the events through the read. `Memory::prefix_valid` proves prefix closure. `TwoBlocks::reflects` turns two reads into an existence test for each interpretation of a byte location. Both Rust kernels checked 256 distinct pairs from 1,536 runs on six engines. All runs agree with the block-aware interpretation, one per engine with offsets alone.

[DataView getters](../docs/library/javascript-views.md) cover three getters and three witness operations. `ViewWitness::boundary` gives the least required buffer size. `Views::length_change` and `Views::offset_change` characterize the effects of merged #3972, including shared length reads. Five engine runs match the release on all 205 fixtures. QuickJS supports 31 and agrees on all of them.

[A disappearing key](../docs/library/javascript-arrays.md#a-getter-that-changes-the-answer) is a checked counterexample to matching the two columns unconditionally. The getter deletes `b` and creates `c`. `ChangingKeys::example` reads two names, one value and one entry via `CreateListFromArrayLike`.

[Identifier upgrades](../docs/library/javascript-functions.md#when-is-it-safe-to-drop-the-two-joiners) compare six editions and four Unicode tables. Removing the two explicit terminals preserves every parse exactly when both joiners are in `ID_Continue`. The supported versions form a strictly increasing chain with a distinguishing escape for every upgrade.

[An exhaustive comparison](../docs/library/javascript-functions.md#can-every-code-point-appear-in-a-name) covers both identifier positions and both Unicode properties. Heather checks the entire space in 1,915 ranges. Five engines agree throughout. The two older engines differ at 4,699 and 9,758 points. The observations can be replayed offline.

[Identifier probes](../docs/library/javascript-functions.md#which-identifier-checks-differ-between-engines) cover 2,176 property and function cases plus 858 modules. Node 24 accepts escaped `eval` and `arguments` in nested strict bindings rejected by Node 26. The 375 Test262 files run in 723 modes, including a real module.

[Reserved words](../docs/library/javascript-functions.md#can-escapes-hide-a-reserved-word) connect 38 terminals and ten early errors to three uses of a name. Heather proves that changing escapes preserves the result and that references and labels agree. A checked collision uses different syntax for the two bindings.

[Reading identifier source](../docs/library/javascript-functions.md#reading-a-name-from-source-text) proves exact spelling recovery, unique parsing and idempotence of escape replacement. Heather checks every identifier leaf in the parameter comparison against the original spelling.

[Unicode identifiers](../docs/library/javascript-functions.md#which-characters-can-occur-in-a-name) check the two escape early errors against Unicode 17.0.0. A complete scan of both properties agrees with the emitted tree at every code point. Heather proves the lookup, scalar and subset laws, preservation under concatenation and that a legal name always differs from the default export marker.

[Escape values](../docs/library/javascript-functions.md#which-hex-escapes-are-equivalent) use the same mathematical values as numeric strings. Heather proves that the two hexadecimal escape forms agree on four digits and checks the exact range of the braced form after leading zeroes. The parameter comparison now hands Heather the actual escape digits.

[Identifier decoding](../docs/library/javascript-functions.md#when-do-two-spellings-bind-the-same-name) translates three syntax-directed operations from 12 blocks. `Identifiers::literal_iff` proves equality exactly when replacing the escapes gives identical literal trees, assuming scalar code points. `collision` turns that into a condition for the early error correction with a rest parameter.

[Comparing parameter checks with engines](../docs/library/javascript-functions.md#comparing-parameter-checks-with-engines) covers 1,942 scripts. All seven builds rejected the same 230 examples missed by the published checks. QuickJS 2025 also differed on 273 own lengths. Both Rust checkers and Lean accepted 3,884 equations and 776 distinct disagreements. All five shells passed 657 pinned Test262 runs each.

[Binding list probes](../docs/library/javascript-functions.md#can-a-different-binding-pattern-hide-the-same-error) certify the raw names, their order in `BoundNames` and the three declaration checks. `IdentifierProbe::rearrange` proves when changing the spellings, order and patterns preserves these checks. Both Rust kernels accepted 1,956 function and 798 module predictions plus 180 distinct differences across seven engines. Five shells each passed 558 pinned Test262 runs. The duplicate proofs exhibit both positions even for a literal and an escaped supplementary character.

[Lexical declarations](../docs/library/javascript-functions.md#when-can-let-become-const) check all three early errors with typed references to the binding list and its enclosing declaration. `Lexical::combined` proves the exact disjointness condition for concatenation. `can_change` characterizes the lists on which the keyword can matter. Eight examples realize every combination of failures with certified identifier spellings.

[The conflict comparison](../docs/library/javascript-functions.md#can-declaration-order-change-the-verdict) checks exact source and parsing goals for 1,140 function bodies and 258 modules. `ScopeCheck::module_swap` proves order independence for the two module checks. `ScopeProbe::shared` relates a catch pattern to eleven function forms. Both QuickJS versions accepted 40 module conflicts in only one order.

[Source spelling](../docs/library/javascript-functions.md#how-does-a-tree-keep-its-spelling) adds 218 grammar constructors that assemble source tokens and projections together. `Syntax::conflict` connects decoded equality with a block's overlap diagnostic for two certified identifier spellings. The printer has 22 explicit categories of grammar fragments supplied by callers. Both Rust kernels and Lean accepted all 6,723 entries through `phrase_laws.hthr`.

[Declaration conflicts](../docs/library/javascript-functions.md#which-declarations-conflict) cover 31 tests on 21 production groups. `web_join` gives the exact cross-scope condition in non-strict web blocks. `Parsed::Source::difference` shows when the proposed parameter correction still matters after checking body declarations. Both Rust kernels and Lean accepted all 5,549 entries through `conflict_examples.hthr`. The three editions agree on all 21 predicates, including the older web alternatives.

[Scope queries](../docs/library/javascript-functions.md#what-does-a-scope-bind) follow 147 algorithms. `Scope::accounts` proves name recovery in order, and `Scope::recover` characterizes precisely when module imports and synthetic defaults prevent recovery. Both Rust kernels and the checker in Lean accepted the 4,222 entries through `scope_examples.hthr`. The separate ESMeta witnesses pass for all 222 explicit targets. Three variable export guards use exact prose.

[Declaration parts](../docs/library/javascript-functions.md#what-information-survives-extracting-the-declaration) preserve the binding tree, its ordered names and the constant flag. A [shared registry](../docs/library/javascript-design.md#adding-a-family-of-syntax-operations) brings the grammar, static call audit, dispatch and ESMeta evidence together. The plan lists implicit calls even for an operation without an explicit caller.

[Constant declarations](../docs/library/javascript-functions.md#can-the-bound-names-tell-us-which-declarations-are-constant) share binding trees with `BoundNames`. Six blocks classify 16 alternatives, ten delegate and two have no answer. `Constant::impossible` constructs a counterexample to any classifier using only bound names, on every list. ESMeta now reports structured calls separately from repeated targets and names the ten source calls checked outside its invocation trees.

[BoundNames](../docs/library/javascript-functions.md#what-does-a-pattern-bind) connects 113 grammar alternatives to 51 imported bodies and the implicit chain rule. `BindingOrder::ordered` proves agreement with a traversal that prepends the leaves. `Parsed::independent` constructs arbitrary arity and binding names together. `Parsed::comma` characterizes the effect of a trailing comma on the published checks.

[Parameter early errors](../docs/library/javascript-functions.md) retain the missing alternatives of TC39 issue #4068 in the published model. `Early::repair` identifies exactly the new rejections under the proposed extension. `Early::wrong_test` diagnoses substituting overall strictness for a local directive.

The [directive comparison](../docs/library/javascript-arrays.md#which-token-follows-the-directive) found 90 differences shared by two QuickJS builds. `DirectiveProbe::sufficient` shows why the locked write separates all three parser outcomes. All five shells passed 348 independent Test262 runs each.

[Automatic semicolon insertion](../docs/library/javascript-arrays.md#can-a-semicolon-turn-indexing-into-a-directive) uses the parser's token classification and the raw gap. `ASI::changes` characterizes whitespace and comment edits. `ASI::split` proves when splitting an expression at a string token changes a later property write.

[Directive prologues](../docs/library/javascript-arrays.md#when-does-reprinting-a-string-change-an-assignment) retain the exact token. `Strict::unescape` characterizes the effect of reprinting an escaped directive on a named property write under arbitrary layers of code. `Strict::disagrees` isolates the strict script assumption in ESMeta.

[Edition comparisons](../docs/library/javascript-design.md#reviewing-another-edition) prove each helper equal before rewriting its callers. Both `review.py` and `compare-esmeta.py` accept `--replay` to run both Rust kernels at default limits. Inverting the configurability test in the proxy key partition breaks the helper proof.

[Formal parameters](../docs/library/javascript-arrays.md#which-parameters-count) come from 26 source blocks with 27 explicit grammar targets and 15 implicit delegations. `Parameters::note` proves the prefix rule for all six parameter forms. `identifies` characterizes exactly when the public Number determines that count.

[Arrow function order](../docs/library/javascript-arrays.md#can-a-read-change-the-order) is independent of preliminary reads. `FunctionOrder::correct` proves all four array results for arbitrary reads and enumerability edits to `length` and `name`. The 225-case experiment found differences in both Mozilla builds. The five other builds agreed throughout.

[Function properties](../docs/library/javascript-arrays.md#how-long-can-a-function-name-be) use the ordinary ordered store. `FunctionInfo::complete` proves the public value, slot update and flags together. `separates` distinguishes the two choices for a prefixed name. `symbol_overflow` gives a legal symbol description for which the required bracketed String cannot exist.

[Reading the three arrays together](../docs/library/javascript-arrays.md#when-do-the-columns-agree) gives a precise condition on the source. `Enumeration::bounded` runs the three calls in sequence and reads the matching names, values and two-element pairs from one final heap. `data_iff` explains why hidden and Symbol accessors do not matter.

[Enumerable own properties](../docs/library/javascript-arrays.md#which-keys-get-a-value) now drive `Object.keys`, `Object.values` and `Object.entries`. Given a distinct snapshot, `Enumeration::public_keys` proves that descriptor effects preserve order and cannot invent or repeat names. `late_throw` places a pair allocation before the next failing lookup and rules out the outer allocation on that path.

[Executable proxy traces](../docs/library/javascript-arrays.md#comparing-the-observations) check 337 cases, including 85 differences shared by two QuickJS builds. In one case the exception agrees and a skipped lookup changes the final target. `ProxyKeys::retained` and `disappeared` isolate the effect of deleting a captured key. The five shell builds passed 270 Test262 runs for `Proxy/ownKeys`.

[Proxy own keys](../docs/library/javascript-arrays.md#which-ownkeys-traps-can-succeed) checks all three loops. `ProxyKeys::success` relates the original trap order and final state to a sequence of actual observations. `ProxyKeys::symbol_first` gives a two-key failure of reassembly, even with a non-extensible target. A duplicate in a prefix cannot mask a later getter throwing.

[Converting a list to an array and back](../docs/library/javascript-arrays.md#which-lists-survive-a-round-trip) returns exactly the prefix below the array length limit. `JSArray::preserves` gives the exact criterion. `ArrayLike::key_success` relates the two modes on an effectful source. Both include the final state. `KeyArrays::operational` proves the earlier reconstruction criterion using three calls of the generated list reader.

[Three arrays of keys](../docs/library/javascript-arrays.md#can-the-two-projections-reconstruct-reflectownkeys) share `CreateArrayFromList`. `KeyArrays::identity` characterizes reconstruction of the indexed values from one snapshot. `successive` threads the heap through three public calls on a live object with ordinary key order. `counterexample` constructs a dense array and a symbol for which all three succeed, yet the sequences differ. `KeyArrays::beyond` locates the extra symbol at the decimal name for 2³² − 1 and `recoverable` proves a second reconstruction law by reading own cells through the safe index range. `JSArray::alias` proves two distinct mathematical counters can write the same property.

[Array length changes](../docs/library/javascript-arrays.md#what-survives-a-failed-length-change) have a least-bound specification. `JSArray::after_conversion` identifies every surviving descriptor and its creation order after both conversions, including a partial deletion followed by a lock. `JSArray::checked` excludes failed assertions on valid arrays when returning hooks preserve the array invariant. `ArrayCreate` uses the ordinary allocation pool and selects the exotic method for the fresh object. Seven well-typed changes to the emitted program broke their client proofs.

[The sparse-array experiment](../docs/library/javascript-arrays.md#checking-a-sparse-array-against-an-engine) compares 1,452 forecasts per engine, including 72 near the maximum length. The offset theorem transports the small calculation without a scan of the holes. Run `scripts/ecma-import/compare-shrink.py --engine node --replay`.

[Copying with descriptors](../docs/library/javascript-descriptors.md#when-can-copying-an-object-throw) has a six-bit success criterion for stable ordinary lookups. `Clone::exact` and `Clone::round_trip` prove it from both translated calls. `CloneExample::error` constructs a counterexample even with a null result prototype. Six engines agreed on 1,024 cases each.

[All own descriptors](../docs/library/javascript-descriptors.md#where-do-the-descriptors-go) now follow the generated method through allocation, lookup and installation. `Dictionary::execute` proves normal completion for an ordinary source. `Dictionary::at` identifies the exact allocation and every field at each key position. The dependency planner accepts built-ins and internal methods as roots.

The [key-order experiment](../docs/library/javascript-descriptors.md#checking-the-order-against-engines) compares 538 certified sequences with six engines. The four shells passed 560 own-key and 144 descriptor-list Test262 runs.

[Ordinary key order](../docs/library/javascript-descriptors.md#which-keys-move) comes from numeric array indices and the creation histories of the other strings and symbols. `KeyHistory::indistinguishable` characterizes equal enumerations. `KeyLog::recreate_iff` proves exactly when a delete and recreation has no visible effect on order. `KeyLog::frozen` extends the second-pass result to the creation history of every object.

[A self-definition cycle](../docs/library/javascript-descriptors.md#how-long-can-a-self-definition-cycle-be) uses `Object.defineProperties(o, o)` to walk a finite graph. `SelfDefine::arbitrary_period` proves every initial length and positive period occur. `Graph::necessary` gives the sharp node count in that representation. All six engines agreed with 530 observations each.

[Bulk definition](../docs/library/javascript-descriptors.md#which-writes-survive) reads the descriptors before writing anything itself. `OwnMethods::separate` derives distinct updates from unique keys despite getter effects. `Batch::predict` locates the first failure from the state at the start of the defining pass. `Batch::twice` proves the same key fails on replay and the ordinary heap is unchanged after that replay. All 7,614 supported Test262 runs for `define-properties` passed. QuickJS lacks the two resize runs.

[Public descriptor lookup](../docs/library/javascript-descriptors.md#when-does-a-descriptor-round-trip) reifies exactly the supplied fields. `Display::exact` proves an ordinary round trip succeeds unchanged iff the prototype chain provides none of the omitted fields. `data_success` rules out changing a data descriptor on success. `switch` turns an accessor into data with a getter that deletes two fields. The six engines matched all 128 transfers each. The four shells each passed 646 runs in the `public-lookup` Test262 group.

[Public definition](../docs/library/javascript-descriptors.md#which-getter-wins) reads the descriptor after converting the key. `DescriptorPair::newly_installed` proves that a getter installed by the previous getter runs and throws. Its installation survives. In [eight ordinary cases](../scripts/ecma-import/descriptorpair-cases.js) and [224 proxy cases](../scripts/ecma-import/publicdefine-cases.js) five engines agreed. QuickJS 2025-04-26 read configurable first. The two Rust kernels checked both the predictions and the differences.

[Indexed definition](../docs/library/javascript-views.md#can-a-successful-definition-leave-no-element) can succeed, then refuse the same descriptor after the value hook invalidates the index. `changed_during_definition` identifies the exact heap on both calls. The 156 fixtures include both successful and throwing callbacks, absent fields and seven ways to avoid a conversion.

[Ordinary definition](../docs/library/javascript-descriptors.md) checks all six attributes, omitted fields, locked properties and kind changes. `ObjectHeap::assignment` relates the two assignment edits to the general validator. `ObjectHeap::define_twice` proves the second definition gives the same result and heap observations as the first. The three editions agree on shared inputs. The older classifiers also accept an absent record.

[Own descriptors](../docs/library/javascript-views.md#what-can-a-descriptor-tell-us-about-deletion) cover ordinary cells, indexed TypedArray properties and `Reflect.deleteProperty`. `TypedTarget::same_descriptor` proves a numeric element can resist deletion while its identical copy disappears. The [fixture](../scripts/ecma-import/typedcopy-cases.js) has 108 predictions across all twelve element types. The `typed-own` group adds 64 Test262 files.

[Reflect](../docs/library/javascript-views.md#can-one-write-identify-an-object) preserves omitted and explicit receivers through property key conversion. `TypedTarget::detect` proves that a Symbol write at the String `"-0"` throws exactly for the same receiver, on any buffer. The [fixture](../scripts/ecma-import/reflectid-cases.js) checks 132 predictions and 204 distinct disagreements with older shells. The `reflect` group includes 50 Test262 files.

[Canonical keys](../docs/library/javascript-views.md#which-string-selects-an-element) characterize all UTF-16 strings that can select a given safe index. `TypedTarget::empty_other` proves an invalid write with a distinct receiver preserves the heap on a fixed empty view over local bytes. The [engine fixture](../scripts/ecma-import/typedreceiver-cases.js) gives 16 predictions and 32 proved inequalities against older shells.

[Indexed access](../docs/library/javascript-views.md#which-indices-survive-a-resize) needs at most two index checks to decide agreement over a resize interval. `ViewObjects::same_set` tolerates resizing and detachment inside value conversion. `read_after_set` gives readback and the frame for another view of the same element type at the same address. Four shells ran the typed-index Test262 group with 808 passes, 80 unsupported runs and 24 failures involving a distinct receiver.

[Buffer-backed construction](../docs/library/javascript-views.md#can-a-fixed-view-look-like-a-tracking-view-forever) establishes the slot invariant used by the getter proof. `TypedArrayName::two_sizes` decides agreement of all three size getters over an entire resize interval from at most two observations. `with_validation` removes the one-element exception. Both Rust kernels replayed 522 constructor equations from 2,719 supported engine runs. Lean accepted 8,939 declarations in the combined constructor, ESMeta and engine file. Four shells passed 824 Test262 runs with 24 unsupported.

[TypedArray getters](../docs/library/javascript-views.md#how-many-whole-elements-fit) use the two length slots independently. `TypedWitness::range` characterizes the entire interval of buffer lengths for a reported element count. `ViewObjects::editions` proves 2025 and 2026 byte-length getter agreement under slot coherence. `TypedWitness::incoherent` separates the formulas without it. The engine fixtures also check the two buffer brands and `ArrayBuffer.isView`.

[DataView methods](../docs/library/javascript-views.md#writing-through-a-second-view) add two access helpers and 22 methods. `ViewAccess::through_hooks` proves the write and read through aliases after effectful conversions. `ArrayElement::byte_copy` and `ViewAccess::write_bytes` recover all non-NaN bytes up to the chosen byte order. Both Rust kernels replayed 286 programs with engine observations for completions, hook order and every byte. Six engines agreed across 1,470 supported runs. Four shells passed 3,244 Test262 runs with 436 unsupported.

## Remaining
The caller supplies decimal formatting outside the index specialization, function bodies, the private environment chain, non-object environments, and allocation outside the ordinary creation path. There is no JavaScript source parser. Iteration can diverge through repeated calls. Divergence inside any one call is still out of scope. Account for any prose left unresolved by a source parser.

The memory model covers finite histories of one agent with an empty host order. Extend the validity proof to read-modify-write operations and several agents. Keep the separate membership tests visible until the block condition in the specification is clear.

## Resume
Run `scripts/ecma-import/compare-conflicts.py --engine node --replay`. Repeat with `--modules`. Use `--group scope` in `shell_tests.py` for the independent Test262 run.
Run `scripts/ecma-import/translate.py --show 'CaseBlock[1,1].Source'` and check `examples/javascript/phrase_laws.hthr`.
Run `scripts/ecma-import/translate.py --show ScopeEarlyErrors` and check `examples/javascript/conflict_examples.hthr`. Compare declaration conflicts, including both web exceptions and the effect of changing a parameter list, with engines.

Run `scripts/ecma-import/translate.py --show AutomaticSemicolonInsertion` and check `examples/javascript/directive_split.hthr`. Use `scripts/ecma-import/compare-directive.py --engine node --replay` to check the observations. Extend the parser boundary to other restricted productions.

Run `scripts/ecma-import/compare-identifier.py --engine node --modules --replay`. Compare the whole Unicode domain at the two identifier positions. Separate the engine's Unicode property data from the syntax accepted by its parser.

Run `scripts/ecma-import/translate.py --show ExpectedArgumentCount`. Check `examples/javascript/parameter_note.hthr` and `examples/javascript/parameter_alias.hthr`. Compare inferred lengths and strict directives against engines.

Run `scripts/ecma-import/compare-enumeration.py --engine node --replay`. Check `examples/javascript/function_prediction.hthr`.

Run `scripts/ecma-import/translate.py --show SetFunctionName`. Check `examples/javascript/function_complete.hthr` and `examples/javascript/function_capacity.hthr`.

Run `scripts/ecma-import/compare-ownkey.py --engine node --replay`. Check `examples/javascript/proxy_examples.hthr` and `examples/javascript/proxy_symbol.hthr`. Check `examples/javascript/enum_success.hthr` and `examples/javascript/enum_pair.hthr`. Check `examples/javascript/enum_reload.hthr`. Check `examples/javascript/enum_difference.hthr`. Compare the getter against engines.

Check `examples/javascript/key_counterexample.hthr` and `examples/javascript/key_sequence.hthr`. Compare the three returned arrays on ordinary and interleaved keys, including abrupt lookup. Try `--plan EnumerableOwnProperties` to see the two internal methods.

Check `examples/javascript/array_site.hthr` and `examples/javascript/array_index_value.hthr`. Use `--uses ToUint32` to follow both occurrences of the array-index test in the deletion loop.

Run `scripts/ecma-import/compare-clone.py --engine node --replay` and check `examples/javascript/clone_example.hthr`.

Check `examples/javascript/typed_define_effect.hthr` and run `scripts/ecma-import/compare-typeddefine.py --engine node --replay`. Keep the first validity observation separate from the test after conversion.

Run `scripts/ecma-import/descriptor_editions.py` and check `examples/javascript/define_twice.hthr`. Keep the observation of the getter effects separate from the proof for a fixed record.

Check `examples/javascript/typed_twins.hthr` and `examples/javascript/typed_delete_effect.hthr`. Run `scripts/ecma-import/compare-typedcopy.py --engine node --replay`. Follow indexed own-property definition through the attribute restrictions and the two possible validity tests. Distinguish rejection before value conversion from a successful call that writes no bytes.

Check `examples/javascript/view_refusal.hthr` and `examples/javascript/view_setters.hthr`. Run `scripts/ecma-import/compare-viewcopy.py --engine node --replay`. The `view-access` group in `shell_tests.py` covers all 22 methods. Move the callback resize and detach assumptions into separate translations. Compare Web IDL buffer-source operations on the same witnesses.

Run `scripts/ecma-import/view_editions.py` and `scripts/ecma-import/compare-views.py --engine node --replay`. Use `shell_tests.py target/ecma/test262 --group views` in the importer for Test262 at the newer getter behavior.

Run `scripts/ecma-import/memory_model.py` for the memory pins and `scripts/ecma-import/compare-memory.py --engine node --replay` for the byte test. The results are conditional on the two interpretations in the guide.
Check `examples/javascript/shared_roundtrip.hthr` and `examples/javascript/array_buffer_trial.hthr` for both storage kinds. Run `scripts/ecma-import/compare-elements.py --engine node` for the array and DataView readings. Check both minima and uniqueness with `target/release/heather check examples/javascript/array_unique.hthr`.

Run `scripts/ecma-import/opaque_model.py`, `compare-opaque.py` and `compare-form.py` in the same directory for the two path reads and the ordered-list writer. Check encoding with `scripts/ecma-import/text_encoder.py` and `scripts/ecma-import/compare-encoding.py --engine node --replay`. Use `wire --only` for individual cross-library proofs. Run `scripts/ecma-import/url_methods.py` and check `examples/javascript/url_arguments.hthr`. Run `scripts/ecma-import/compare-strings.py --engine node --web --replay`. Run `scripts/ecma-import/web_strings.py` and follow `--uses CodePointAt` to the three cursor loops. Check the effect of removing the indexed bounds test. Run `compare-collections.py --for-each --engine node --replay` and follow `--uses Call` to the live-row guards. Use `--plan ToString` to follow the numeric formatting dependencies. Use `--uses ToString` and `--source-map` to trace the existing dependencies. Use `--uses IsLooselyEqual` to see the repaired assertions. Run `compare-equality.py --engine node --replay`. Use `--uses ToNumeric` to trace both primitive conversions and check `examples/javascript/order_examples.hthr`. Run `compare-order.py --engine node --replay` for the engine differences.

## Handoff
Use the [generated index](../examples/javascript/README.md) to jump between pinned source and generated blocks. Run `scripts/ecma-import/translate.py --show SetMutableBinding`, check `examples/javascript/observations.hthr` and run `python3 scripts/ecma-import/test.py`. ESMeta 0.7.3 matched all 290 operation step trees, 272 normalized signatures, 31 Evaluation targets, 27 parameter targets, 64 BoundNames targets, 16 declaration classifiers, six declaration parts, 222 scope targets and 17 identifier targets. The 1,066 structured calls include 104 repeats across grammar alternatives. Three identifier calls require exact prose. Two default export guards and three variable export guards require exact prose. Of seven directive targets, four use structured arrow steps, one uses exact prose and two expose the script assumption. The nested conversion table adds one call. Three digit calls and three buffer calls occur in prose. ESMeta broadens the three single-bit signatures. ESMeta uses strings for internal slot names in MakeBasicObject. Eight numerical results, the length inputs to ArrayCreate and SetFunctionLength and three byte indices lack refinements. Its result type for `ToIntegerOrInfinity` omits both infinities. The independent JSON translation of all 31 Evaluation rules agrees by proof. The draft at `db75a09a` agrees directly on 568 surviving rules. SetFunctionName agrees under the same prefix decision per call with a true slot overwrite or no slot. All eleven DataView setters agree after mapping the helper's unused result to undefined. Both changed DataView getters match separate draft definitions. It inlines three digit helpers, with a proof that the two bitwise loops agree at every step. For 2025 at `84b38ad8`, `=` only agrees on simple targets and patterns because that edition rejects web compatibility targets before execution.

Both Rust kernels and the checker in Lean accepted all 4,503 globals in the super and deletion proofs. They also accepted the 57-rule model together with 2,644 Node and Test262 equations, 220 assignment equations, 99 web observations, ESMeta proofs and draft comparisons. See [[generated-equality-with-a-proof-field]] and [[rw-misses-a-nested-call-in-a-projection]] for two proof-writing limitations.
