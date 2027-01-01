# From ECMA-262 to proofs about JavaScript

When is it safe to replace `x || y` with `x ?? y`? Suppose evaluating and
reading `x` succeeds with value `v`. The replacement works **for every
right operand exactly when `v` is nullish or truthy**. If the left side
throws, both expressions stop there.

Here is a counterexample to the unconditional rewrite. Let `probe(i).x`
record the call and the getter separately. The first getter returns `+0`
and the second throws `null`.

| Expression | Completion | Events in order |
|---|---|---|
| `probe(1).x ?? probe(2).x` | returns `+0` | call 1, get 1 |
| `probe(1).x \|\| probe(2).x` | throws `null` | call 1, get 1, call 2, get 2 |

Both rows [check by computation](../../examples/javascript/examples.hthr).
[`Host::or_coalesce_iff`](../../examples/javascript/operators.hthr) proves
both directions of the general claim. For necessity, give the two operators
a right operand that throws. If just one reads it, one result is a value
and the other is a throw.

## What can I use today?

Heather can check laws about **selected JavaScript operations**. The
starting point is a specification rule or a typed piece of syntax.
Running an arbitrary JavaScript file still requires a parser, early
error checks and a runtime that connects all the operations.

| To do this | Start here |
|---|---|
| Follow one rule from ECMA-262 into Heather | [Show `??`](#try-it), then [find its calls](#which-rule-made-this-call) |
| Prove a rewrite that preserves getter effects and exceptions | [Simplifier](#a-simplifier-that-returns-its-proof) and [proofs for arbitrary operands](#proving-a-law-once) |
| Inspect a disputed step and test a correction | [Edit a rule](#correcting-a-rule-without-forking-the-model), [loose equality](javascript-loose.md) and [edition review](#reviewing-another-edition) |
| Decode strings and check escape spellings | [String literal values](#what-does-a-quoted-string-mean), the [checked reader](#can-the-reader-check-an-actual-string-token) and [Test262 projections](#can-we-check-test262-expectations-in-heather) |
| Check module names before linking | [Early errors and diagnostics](#which-module-name-errors-can-heather-catch) |
| Compare a direct re-export with exporting an import | [Check a source rewrite](#can-i-remove-an-intermediate-import) |
| Trace imports and re-exports through a module graph | [From syntax to requests](#which-requests-does-a-module-make) and [the two-path example](#when-do-two-paths-export-the-same-namespace) |
| Follow state through several rules | [Live exports](#why-does-a-writable-export-reject-assignment), [disposal](javascript-disposal.md) and [generators](javascript-iterators.md) |
| Compare a prediction with a real engine | [Module keys and assignments](#can-a-namespace-receive-a-write), [observable effects](#testing-observations-against-an-engine) and [web APIs](javascript-web.md) |
| Add coverage | [Supported forms](#how-far-can-the-automation-go), [missing operations](#finding-missing-operations) and [priorities](#features-to-build-in-dependency-order) |

**What a proof says.** The importer checks the pinned source and turns
recognized steps into definitions. [Handwritten models](#what-we-write-by-hand)
supply data representations and effects. Some operations still take a
callback or a hypothesis. The kernel checks the proof against those
definitions and assumptions. The correspondence to English, the projection
from a real program to the model and the observation harness all need
separate review. A disagreement with an engine is a case to investigate.

## Examples by topic

The [generated index](../../examples/javascript/README.md) links all 819 algorithms to
source lines in the pinned standard and to the definitions and proofs
they generate. The experiment uses the
[2026 edition of ECMA-262](https://github.com/tc39/ecma262/tree/0248456c758431e4bb8e5d26333ff1865123c9cd).
It includes [two reviewed edits to loose equality](javascript-loose.md).
The [Map and Set example](javascript-collections.md) follows a callback
that can insert a key in the middle of the operation that requested it.
[Live iteration](javascript-iteration.md) shows why a Set of size one
can keep calling `forEach` forever.
[Closing iterators](javascript-iterators.md) shows which exception survives
when the body and several close methods all throw. An
[engine comparison](javascript-iterators.md#observable-and-hidden-effects)
tests cached methods and the order of getters for one or two steps.
[Collecting a list](javascript-iterators.md#collecting-a-list) gives
exact conditions for a return, a throw and an infinite sequence of yields.
[The round trip](javascript-iterators.md#from-a-list-and-back) uses this
collector to recover every element of a private list iterator.
[Another yield](javascript-iterators.md#when-return-yields-again) explains
how `return` can leave a generator suspended inside `finally`. The
[generator comparison](javascript-iterators.md#comparing-generator-results)
checks all the returned objects after the last call. A [default
parameter](javascript-iterators.md#which-prototype-does-the-first-call-get)
can replace the prototype before the first call returns. Heather explains
the 162 cases in which Node 24.22.3 and Node 26.15.1 disagree.
The [Unicode example](javascript-strings.md) explains why exactly 2,049
JavaScript strings become a single U+FFFD at a Web IDL boundary.
The [indexing proof](javascript-indices.md) shows which calls to
`codePointAt` uniquely identify the original string. It also checks
the draft rewrite of `String.prototype.at` in the presence of effects.
The [array example](javascript-arrays.md) shows how converting an index
can remove the very property `at` will read.
The [key proof](javascript-views.md#which-string-selects-an-element)
characterizes the unique UTF-16 spelling of each safe index. The
receiver proof explains a three-way split between engines on an
invalid write.
The [index proof](javascript-views.md#which-indices-survive-a-resize)
characterizes when two views accept exactly the same indices. The
criterion preserves reads and writes through value conversion, including
when it resizes the buffer or throws.
The [TypedArray constructor proof](javascript-views.md#can-a-fixed-view-look-like-a-tracking-view-forever)
shows how two buffer sizes settle equality of three getters after every
resize, even when validation can distinguish the views.
The [TypedArray length proof](javascript-views.md#how-many-whole-elements-fit)
recovers the exact interval of possible buffer sizes from a reported
element count, including the case of a zero count.
The [DataView example](javascript-views.md#writing-through-a-second-view)
shows how a value conversion can restore a view that the index
conversion just made unusable.
The [TextEncoder example](javascript-encoding.md) proves which single
experiment detects everything that prefixing and suffixing strings can
reveal, and when a short buffer lets us resume safely.
The [URLSearchParams example](javascript-url.md) follows those values
through Web IDL argument conversion, list updates and stable sorting.
The [URL writers](javascript-url-encoding.md) explain why serializing the
query preserves the list exactly and where opaque paths lose information.
The [integer conversion example](javascript-web-integers.md) counts the
binary64 inputs for which feeding a Web IDL getter's result back changes
the Number. It also detects changes hidden by rounding. The
[IndexedDB constructor](javascript-web-integers.md#which-version-is-read-first)
connects this conversion to property reads, including a case where
reading the versions in declaration order would throw.
Web standards are counted separately from the ECMAScript algorithms.
The [TypedArray example](javascript-elements.md) recovers the element
type from the byte count and two predicates. Which two types can still
look alike depends on the memory order. A second [experiment with one
string](javascript-elements.md#one-string-twelve-readings) distinguishes
all twelve element readings. Heather proves both the shortest input length
and the smallest possible integer magnitude.
The [two-buffer example](javascript-memory.md) shows why a write to
one buffer could appear to affect the other under a literal reading
of two clauses. The importer tracks both conditions separately.
For nine read-only operators the importer also generates an expression
tree, an interpreter and a proof that we can rewrite inside each operator. A small
simplifier returns a proof with each replacement. The leaves stand for
literal values or caller-supplied actions. This lets us quantify over
terminating getters that can change state and then throw. There is no
JavaScript source parser here.

To follow one rule, [try the importer](#try-it) and
[read its proof](#a-simplifier-that-returns-its-proof). For maintenance,
see [how to correct a rule](#correcting-a-rule-without-forking-the-model)
and [how to review another edition](#reviewing-another-edition).
The [feature list](#features-to-build-in-dependency-order) starts with
two main gaps in this experiment, understanding more specification
steps and connecting the remaining calls to concrete models.

## Try it

From the repository root, with Python 3.11 or later and the
[usual build tools](../../book/src/getting-started.md), run

```sh
cargo build --release -p heather-k1-cli --bin heather
scripts/ecma-import/translate.py --show '??'
target/release/heather check examples/javascript/observations.hthr --wire-out target/javascript.k1
target/release/heather replay target/javascript.k1
python3 scripts/ecma-import/test.py
```

The first check regenerates the Heather text in memory from a pinned
[excerpt](../../examples/javascript/spec.html) and compares bytes.
It shows the numbered lines in the excerpt alongside the generated
function and the corresponding theorem about rewriting its operands.
The repeated `1.` markers are literal ecmarkup.
Use `--show '?:'` to see how repeated operands are distinguished,
`--show SameValue` to include the common numeric dispatch, or
`--show OrdinarySetWithOwnDescriptor` to follow a write.
The second checks the model and client proofs. Start reading at
[examples.hthr](../../examples/javascript/examples.hthr).
`observations.hthr` adds lemmas for the optional engine comparison.
Replay checks the proof terms with the small reference kernel.
Neither Python nor the generated text adds a rule to the kernel.
The connection between the English and the definitions still needs review.

To check just the proof of the query result, including all its dependencies,
ask for the theorem by its name in the input file.

```sh
target/release/heather wire examples/javascript/url_context.hthr --only SearchParams::all_tests -o target/query.k1
target/release/heather replay target/query.k1
```

The source checker still checks the full import graph and rejects axioms.
The [selected export](../../crates/k1-cli/README.md#without-a-project)
includes every type, definition and proof used by this theorem. Replay
of this file makes no claim about other results in the same modules.

For another check, use [the checker proved in Lean](../../lean/k1/README.md#a-checker-that-runs)
on the same file. From the repository root with Lean 4.19.0, run

```sh
(cd lean/k1 && lake build check)
(ulimit -s 1000000 && lean/k1/.lake/build/bin/check target/javascript.k1)
```

Both Rust kernels and the checker in Lean accepted the model, proofs and
imports at their default per-declaration limits, with no K1 axioms.

To verify the excerpt against the entire upstream file and count the
algorithm forms in the whole edition, run

```sh
curl -fsSL https://raw.githubusercontent.com/tc39/ecma262/0248456c758431e4bb8e5d26333ff1865123c9cd/spec.html -o target/ecma262.html
scripts/ecma-import/translate.py --source target/ecma262.html --check --inventory
```

The release **tag** `es2026` and the maintenance **branch** of the same
name can differ. [`source.py`](../../scripts/ecma-import/source.py) pins
the release commit, the SHA-256 of the whole file and that of the excerpt.
The ordinary checks need no download of the specification.
`--inventory` also checks the count columns in the [design table](#how-far-can-the-automation-go).
Use `--write --inventory` to refresh them. An offline run preserves
the full-file column. Supply the pinned `--source` to update both.

### Which rule made this call?

Use the checked-in [interface excerpt](../../examples/javascript/contracts.json)
and [step indexer](../../scripts/ecma-import/source_map.py) to trace a
dependency in either direction. These commands work offline.

```sh
scripts/ecma-import/translate.py --uses '[[Get]]'
scripts/ecma-import/translate.py --uses ToString
scripts/ecma-import/translate.py --source-map > target/ecma-source.json
```

For example, in `GetValue` step 3.4 the first argument of `[[Get]]` is
`_V_.[[ReferencedName]]`. Its field type permits both a language value
and a Private Name, but `[[Get]]` requires a property key.

| Step | What we learn on the path to the call |
|---|---|
| 3.2 | A private reference already returned, so the name is a language value. |
| 3.3 | The path that skips conversion already has a String or Symbol. |
| 3.3.1 | On the other path `? ToPropertyKey` either exits abruptly or sets the name to a key. |
| 3.4 | Both paths now supply a key. The receiver comes from the separate, nested call to `GetThisValue`. |

The [interface reader](../../scripts/ecma-import/contracts.py) uses the
selected headers and 59 additional declarations extracted from the same
revision. These include the tables of internal methods and abstract
Environment Record methods. An interface says what callers can rely on.
It does **not** count as a translated body. Use `--source` with the
full pinned input to check the excerpt, its upstream line numbers and
the declarations together.

Try `--uses '[[IsExtensible]]'` for the internal method and
`--uses IsExtensible` for the abstract operation. The first lists callers
and the ordinary and proxy definitions separately. The second shows
why the saved proxy target cannot be null. Validation in step 1 reaches
the local copy in step 2 with no intervening call. Only the local copy
retains this fact through a call into user code. The receiver determines
which definition implements a method. Each implementation's parameters
and result must match the common table signature.

Try `--uses ToUint32` for a refinement inside a loop header.
In `ArraySetLength` step 18, the first half of a conjunction says
the key is an array index. That fact licenses both the conversion in
the second half and the one in step 18.2.1. A change to the guard
invalidates both uses. The guard in the array definition method
supplies the same fact independently.

The [call checker](../../scripts/ecma-import/check_calls.py) visits
the 3,413 numbered steps and indexes 788 conditions and 160 assertions.
It checks the kind of call, receiver, arity including optional arguments,
input types and completion markers at 1,374 sites. Of these calls 500
propagate an abrupt completion with `?`. The 100 `!` sites each require an
individual explanation of normal completion. Twenty calls are saved by
`Completion`. The [iterator index](javascript-iterators.md#follow-one-saved-result)
tracks seventeen reads of saved results, including two `!` reads
justified by an earlier throw test and return. Three `?` reads in the
generator operations use either the incoming parameter or the result
sent back by a resumed context. A fourth takes the throw from either
arm of [`GeneratorStart`](javascript-iterators.md#what-escapes-a-generator-body).
An expression can evaluate to a reference. A `FunctionBody` at this
site produces a completion, including a possible return.
[`UpdateEmpty`](javascript-iterators.md#what-survives-finally) reads
its incoming completion on the branch where it already has a value.
The [block rule](javascript-disposal.md#when-does-a-block-restore-its-caller)
reads the result of `StatementList` after restoring the lexical environment.
The [module rule](#does-a-named-export-change-evaluation) inspects the
saved completion before deciding whether to return `undefined`.

- `CreateIteratorResultObject` makes two normal writes. Both target
  the same freshly allocated object. [`result_built`](../../examples/javascript/iterator_result.hthr)
  proves that the first definition leaves the object ready for the
  second. [Reading it back](javascript-iterators.md#what-next-returns)
  uses ordinary property lookup.
- The five arguments exotic methods have fourteen `!` sites.
  [The private calls](../../examples/javascript/arguments_map.hthr)
  use an ordinary null-prototype table and configurable accessor pairs.
  [Live parameters](../../examples/javascript/arguments_live.hthr)
  justify both calls through the captured binding. [`normal`](../../examples/javascript/arguments_define.hthr)
  uses the dynamic descriptor for ordinary definition, including the case
  where the stored value differs from the current binding.
- Arguments creation uses `!` at twelve sites across two algorithms.
  [The storage proofs](../../examples/javascript/arguments_store.hthr)
  check the three number conversions and ordinary property definitions.
  [`constructed`](../../examples/javascript/arguments_finish.hthr)
  also runs the public writes through the mapped methods, with no
  requirement on the initial parameter bindings. This last proof assumes
  the argument count is at most 2⁵³.
- The two argument accessors each use `!` on a captured environment
  method. [`Arg::read` and `Arg::write`](../../examples/javascript/argument_access.hthr)
  prove that an initialized mutable binding suffices. Trying to call
  either accessor during initialization would violate that precondition.
- The named and anonymous generator and async generator rules each
  define `prototype` on the function. [`Instantiate::generator_write`](../../examples/javascript/instantiation_store.hthr)
  proves that the preceding writes to `length` and `name` leave the key
  free. [`observed`](../../examples/javascript/instantiation_public.hthr)
  recovers all three descriptors after publication.
- `MakeConstructor` defines `constructor` on a new prototype, when it
  creates one. It defines `prototype` on the function in either case.
  [`Promotion::normal`](../../examples/javascript/promotion_laws.hthr)
  uses the explicit assertions for an ECMAScript function. With ordinary
  property storage on a built-in, [`possible`](../../examples/javascript/promotion_store.hthr)
  characterizes when both definitions succeed.
- A bare or initialized identifier contributes two `!` sites each.
  [`Local::found` and `Local::installed`](../../examples/javascript/declaration_ready.hthr)
  discharge lookup at a reserved cell and initialization at a cell
  still waiting in the post-state. The second premise matters because
  an initializer can run user code.
- `InitializeBoundName` asserts a normal write when given an environment.
  [`bound_name`](../../examples/javascript/module_initialize.hthr) discharges
  this assertion on a waiting cell, for either mutability.
- `BlockDeclarationInstantiation` has seven `!` sites. For a statement list
  or switch that passed the declaration checks with its lexical names
  initially vacant, [`BlockInit::total`](../../examples/javascript/block_total.hthr)
  proves that both loops finish. On a repeated name the earlier binding
  already contains an ordinary function and permits reassignment.
  The [function allocator](../../examples/javascript/block_functions.hthr)
  executes the translated declaration rules. [`switch_length`](../../examples/javascript/block_twins.hthr)
  then evaluates `f.length` using the resulting binding and property store.
  The [prototype proofs](javascript-functions.md#following-the-constructor-back-to-its-function)
  use both allocations to evaluate `f.prototype.constructor === g`.
  The [read order experiment](javascript-functions.md#does-reading-a-function-change-its-key-order)
  checks 192 exact source strings and the results of three operation
  orders. It distinguishes early errors from a failed execution.
- `DeclarativeEnvironmentRecord.SetMutableBinding` makes two calls on
  a missing name in sloppy code. The first requires a proof of absence.
  The second requires the exact uninitialized mutable binding created
  by the first. [`recreated`](../../examples/javascript/declarative_laws.hthr)
  proves their composition. Use `--uses InitializeBinding` to see both
  guards and the preceding creation step.
- `SetFunctionLength` and `SetFunctionName` assert the receiver has room
  and lacks the selected property. For ordinary definition,
  [`FunctionInfo::install`](../../examples/javascript/function_store.hthr)
  discharges `!` using exactly those premises. A callable proxy can have
  a different definition method. The assertion alone gives no guarantee
  that such a method succeeds.
- `FromPropertyDescriptor` writes at most six fields on a fresh
  ordinary object. Every write succeeds and leaves it extensible.
  [`ObjectHeap::write_entries`](../../examples/javascript/display_store.hthr)
  proves this by induction using the ordinary definition algorithm.
- `ToPropertyKey` has a primitive by the result type of the translated
  `ToPrimitive`. It returns Symbols directly. The remaining case is
  [`Calls::normal_string`](../../examples/javascript/key_laws.hthr).
- TypedArray definition calls `OrdinaryDefineOwnProperty` at a Symbol or
  a String with no canonical numeric index. For this case
  [`TypedTarget::ordinary_define`](../../examples/javascript/typed_definition.hthr)
  uses [normal completion on a property store](../../examples/javascript/property_store.hthr).
- TypedArray deletion calls `OrdinaryDelete` only for a nonnumeric
  name or a Symbol. At those keys, own lookup reads ordinary storage.
  [`OrdinarySlots::normal_delete`](../../examples/javascript/typed_own_laws.hthr)
  checks the absent case and both configurable flags. No getter runs.
- `CanonicalNumericIndexString` only calls `ToNumber` with a String.
  It passes the resulting Number to `ToString`. Neither call can enter
  user code. [`JSString::index_calls`](../../examples/javascript/canonical_laws.hthr)
  gives both pure results.
- Arrays use [ordinary property storage](../../examples/javascript/key_store.hthr)
  for eight definitions and a deletion. Each completes normally even if
  it returns false. Three `! ToUint32` calls operate on the decimal
  spelling of an array index. [The proof](../../examples/javascript/array_index_value.hthr)
  identifies the result with the key's rank without invoking user code.
- `CreateArrayFromList` starts with [a zero-length array](../../examples/javascript/array_created.hthr).
  [Converting the counter](../../examples/javascript/array_build.hthr) uses a Number.
  Each [element write](../../examples/javascript/array_append.hthr) succeeds
  on the extensible array, including a repeated name above the safe
  integer range. The length stays writable throughout.
- `CreateListFromArrayLike` measures the length once. On each iteration
  [`ArrayLike::numeric_name`](../../examples/javascript/list_read.hthr)
  justifies the conversion of the counter through a Number. The following
  `Get` can throw, even on the first iteration.
- `Array.prototype.at` has an in-range integer when it calls `ToString`.
  [`JSSize::normal_key`](../../examples/javascript/size_laws.hthr)
  justifies the assertion for the corresponding Number.
- `GetSuperBase` assumes an ordinary home object. The
  [method context](../../examples/javascript/super_scope.hthr) models
  its prototype query as a pure function. `MethodScope::base_cases`
  covers the possible results when a method binds `super`.

- In `IsLooselyEqual`, four `ToNumber` calls have a Boolean or String
  argument. Six recursive calls have two primitive arguments after
  any inner `?` calls have returned successfully. The [comparison
  laws](javascript-loose.md) justify these distinctions.

- `NumericToRawBytes` calls a local variable. The checker resolves the
  [conversion column](javascript-elements.md#through-the-bytes), checks
  the signatures of all nine targets and records a single `!` site.
  [Normal completion](../../examples/javascript/element_calls.hthr)
  follows from the numeric kind required by the element type.

Seven calls suppress the user-code effect and retain `?`. Three are in
[the ordering rules](javascript-order.md). The fourth occurs in `BigInt`.
[`Calls::primitive_bigint`](../../examples/javascript/bigint_laws.hthr)
proves that the argument to `ToBigInt` is already a primitive. The table
can still throw an exception. The other three calls resume the
branded String, Map and Set iterators. [`Client::quiet`](../../examples/javascript/generator_quiet.hthr)
proves independence from user methods for the modeled instructions.

The [empty message](javascript-iterators.md#the-empty-message) exposes
a result type discrepancy in `GeneratorYield`. The published normal
result excludes `~empty~`. A later call to `next` can deliver that
marker. Inspect both types with `translate.py --uses GeneratorYield`.
This review changes the type used for checking callers. The numbered
steps remain unchanged.

At 128 arguments or receivers, the declared input is too broad. The
checker follows the true and false edges of type tests, discards paths
that returned or threw, and keeps names bound on every path that reaches
a join. For every narrowing, the index gives the required type and the
steps it used. In the two `forEach` rules it checks the values inside
the callback's argument list against the live-row guard. Eleven rely on an explicit assertion. Three concern
binding access. `ResolveBinding` checks the selected environment.
`InitializeReferencedBinding` follows a local back to `[[Base]]`.
A base known to be an Environment Record also proves that the
corresponding `[[ReferencedName]]` is a String. Four involve
`SameType` in `SameValueNonNumber`, the Function Environment Record in
`MakeSuperPropertyReference` or exclusion of a private reference in
`delete`. The model uses a proof argument, the type of the method scope
and a smaller domain for deletion, respectively. The Proxy branch of `GetFunctionRealm` uses the assertion that
the saved target is callable. Three more concern private environments. The [lookup laws](javascript-private.md#how-does-a-spelling-become-a-key)
prove that a visible declaration implies a nonempty scope chain, including
on a recursive call that steps past a frame without a matching name.
In `DefineField`, either branch of the initializer test must supply a
value. A second test then separates the two kinds of name. The public
branch is already known to have a property key before the assertion.

The index is a review aid. It records the expected Boolean type of each
condition or assertion. The individual readers still recognize the
meaning of the prose and lower it to Heather. The flow analysis relies
on the interpretation of fields and abstract predicates, for example
that an unresolvable reference has a String name. It neither proves the
English specification correct nor resolves a dynamic call to one concrete
implementation.

In the JSON, `rules[].steps[]` gives the original step path, excerpt
line, upstream line and source text. Lines and columns start at one.
Columns count Unicode code points and all end positions are exclusive.
A call span covers the call itself. Its marker is a separate field.
For a corrected step, `columns` on the step spans the original text
and its test and call columns use the replacement with the same base
indentation. `rules[].generated` gives whole definition and shared
helper ranges. Folding several branches into a single pattern match
does not give a one-to-one correspondence between source and output
lines.

## What becomes a definition

Keep the specification reader outside Heather and give proof authors
ordinary Heather definitions with stable names. The HTML, grammar
extraction and spelling of local variables can change between editions.
Functions like `Operand::coalesce` give clients a place to state the law
once. Generating source also makes an edition change visible in a diff.
The cost is a translation to audit. An importer can read the wrong rule
and produce a perfectly well-typed definition.

| Selected rules | Heather interface |
|---|---|
| `Number::equal`, `Number::sameValue`, `Number::sameValueZero`, `BigInt::equal` | Comparisons on the numeric payloads |
| `SameType`, `SameValueNonNumber`, `SameValue`, `SameValueZero`, `IsStrictlyEqual` | Comparisons on all eight language types, with proof arguments for the restricted operation |
| `ToBoolean`, `CanonicalizeKeyedCollectionKey`, `Object.is` | Truthiness for a given host, key normalization and the result of the built-in on two values |
| `ToObject`, `GetV`, `GetMethod` and `Call` | Select a wrapper, preserve the original receiver, retrieve a method and call it with evidence of callability |
| `GetFunctionRealm`, `GetPrototypeFromConstructor` | [Follow bound functions and proxies after the prototype read](#how-a-constructor-finds-its-prototype) |
| `MakeBasicObject`, `OrdinaryObjectCreate`, `OrdinaryCreateFromConstructor` | [Allocate a fresh ordinary object and initialize its internal slots](#constructing-number-and-boolean-objects) |
| `BigInt`, `ToBigInt`, `NumberToBigInt` | [Classify and count the integers that survive a round trip](javascript-safe-integers.md#which-integers-survive-a-round-trip) |
| BigInt unary minus, complement, addition, subtraction and multiplication | [Evaluate typed expressions at their final width](javascript-bigint.md#how-many-bits-must-each-intermediate-keep) |
| BigInt division, remainder, exponentiation and unsigned right shift | [Which dividend bits determine a result](javascript-bigint.md#can-a-compiler-truncate-the-dividend-first) |
| BigInt left shift and signed right shift | [Compute the exact width required at each shift](javascript-bigint.md#how-many-bits-does-a-shift-need) |
| `BinaryAnd`, `BinaryOr`, `BinaryXor`, `BigIntBitwiseOp` and the three BigInt methods | [Prove when a loop clearing low bits reaches zero](javascript-bigint.md#can-a-bitwise-loop-run-forever) |
| `ToInt8`, `ToUint8`, `ToInt16`, `ToUint16`, `ToInt32`, `ToUint32` | [Find the largest Number yielding each word and compare with BigInt](javascript-words.md) |
| `BigInt::toString`, `BigInt.prototype.toString` | [Unique spellings, the String length bound and decimal round trips](javascript-radix.md). The draft `SnapToInteger` refactoring preserves all effects. |
| `RawBytesToNumeric`, `NumericToRawBytes` | [Round trip all twelve kinds through bytes in either order](javascript-elements.md#through-the-bytes) |
| `GetValueFromBuffer`, `SetValueInBuffer` and seven buffer and agent operations | [Prove which reads a write can affect and check shared-memory events](javascript-buffers.md) |
| `Math.f16round`, `Math.fround` | [Compare single and double rounding](javascript-rounding.md#rounding-twice) at every binary16 boundary. |
| `Math.floor`, `Math.ceil`, `Math.trunc`, `Math.round`, `ToUint8Clamp` | [Count exactly when rounding before a byte write changes its value](javascript-rounding.md) |
| `ToBigInt64`, `ToBigUint64`, `BigInt.asIntN`, `BigInt.asUintN` | [Read a fixed-width word and find the minimum signed width](javascript-bigint.md) |
| `Number`, `Boolean` | Call as a function or construct with a supplied new target |
| Five `This…Value` operations, five `valueOf` methods, Boolean and String `toString`, Symbol `[Symbol.toPrimitive]` | [Check primitive data slots and prove a law about boxing](#when-does-boxing-preserve-valueof) |
| `OrdinaryToPrimitive`, `ToPrimitive`, `ToString`, `ToPropertyKey` | Convert through user-defined methods and specialize formatting to the non-Symbol primitive cases |
| `Number.isFinite`, `Number.isNaN`, `Number.isInteger`, `Number.isSafeInteger` | [Non-coercing tests, all exceptions to the rounding notes and a two-neighbor test](javascript-safe-integers.md) |
| `StringToNumber`, `StringToBigInt` and `ToNumber` | Check [the numeric string grammars](javascript-numbers.md), preserve signed zero and use the Number hint for objects |
| `CodePointAt`, `StringToCodePoints`, `CodePointsToString`, both UTF-16 conversions, `IsStringWellFormedUnicode`, `RequireObjectCoercible`, `String.prototype.isWellFormed` and `toWellFormed` | [Scan, encode and repair strings](javascript-strings.md) and compare with Infra and Web IDL |
| `Date.prototype[Symbol.toPrimitive]` | Check the receiver and hint before selecting the ordinary method order |
| `IsDataDescriptor`, `IsAccessorDescriptor`, `IsGenericDescriptor`, `CompletePropertyDescriptor` | Classify partial records and fill omitted attributes |
| `ValidateAndApplyPropertyDescriptor`, `IsCompatiblePropertyDescriptor`, `OrdinaryDefineOwnProperty` | Check the current descriptor and extensibility, then refuse, succeed without a write or install one property |
| `IsStrict`, `ScriptIsStrict` and three body queries | [When reprinting a string changes an assignment](javascript-arrays.md#when-does-reprinting-a-string-change-an-assignment) |
| `LexicalDeclaration` early errors | [Prove when changing the keyword or joining two binding lists changes validity](javascript-functions.md#when-can-let-become-const) |
| Grammar and source spelling | [Assemble tokens and a typed tree and check two spellings for a conflict](javascript-functions.md#how-does-a-tree-keep-its-spelling) |
| Engine comparisons for declaration conflicts | [Prove the test source, parsing goal and answers under three policies](javascript-functions.md#can-declaration-order-change-the-verdict) |
| Declaration conflicts | [Prove when two statement lists can share a scope and when the web exceptions apply](javascript-functions.md#which-declarations-conflict) |
| Lexical and variable names and declarations | [Check eight scope queries, preserve order and account for extra module names](javascript-functions.md#what-does-a-scope-bind) |
| `DeclarationPart` | [Recover the original declaration from its inner node and preserve both static queries](javascript-functions.md#what-information-survives-extracting-the-declaration) |
| `IsConstantDeclaration` | [Classify declarations and check exactly when an export has a result](javascript-functions.md#can-the-bound-names-tell-us-which-declarations-are-constant) |
| `BoundNames` | [Recover names in order and prove a trailing comma law](javascript-functions.md#what-does-a-pattern-bind) |
| `MV` of digits, `HexEscapeSequence` and `Hex4Digits` | [Check braced escapes and prove agreement with the four-digit form](javascript-functions.md#which-hex-escapes-are-equivalent) |
| `IdentifierName` source text | [Read one spelling and prove both directions](javascript-functions.md#reading-a-name-from-source-text) |
| Changes in the identifier language between Unicode 15.0, 15.1, 16 and 17 | [When is it safe to drop the two joiners?](javascript-functions.md#when-is-it-safe-to-drop-the-two-joiners) |
| Identifier syntax and Unicode property escapes across all 1,114,112 code points | [Replay the seven-engine comparison](javascript-functions.md#can-every-code-point-appear-in-a-name) |
| Identifier spellings, grammar flags and module code | [Compare parsing and UTF-16 property keys with engines](javascript-functions.md#which-identifier-checks-differ-between-engines) |
| `ReservedWord` and the ten syntactic identifier errors | [Distinguish grammar choices from final acceptance](javascript-functions.md#can-escapes-hide-a-reserved-word) |
| `IdentifierStartChar`, `IdentifierPartChar` and the two escape early errors | [Which characters can occur in a name?](javascript-functions.md#which-characters-can-occur-in-a-name) |
| `StringValue` | [When do two spellings bind the same name?](javascript-functions.md#when-do-two-spellings-bind-the-same-name) |
| `ContainsExpression` and `IsComputedPropertyKey` | [Find every computed key and default and classify the four possible parameter profiles](javascript-functions.md#which-parameters-contain-an-expression) |
| `ExpectedArgumentCount`, `HasInitializer` and `IsSimpleParameterList` | [Count a prefix and recover it from the public Number](javascript-arrays.md#which-parameters-count) |
| `SetFunctionName` and `SetFunctionLength` | [Prove the public descriptor and find an unrepresentable name](javascript-arrays.md#how-long-can-a-function-name-be) |
| `EnumerableOwnProperties`, `Object.keys`, `Object.values`, `Object.entries` | [Follow effects from the first lookup to the final array](javascript-arrays.md#which-keys-get-a-value) |
| Proxy `[[GetOwnProperty]]` | [Which attributes must survive a stack of traps?](javascript-descriptors.md#what-can-a-descriptor-trap-change) |
| Proxy `[[OwnPropertyKeys]]` | [Characterize acceptance and which exception wins](javascript-arrays.md#which-ownkeys-traps-can-succeed) |
| `CreateListFromArrayLike` | [Prove which lists survive conversion to an array and back](javascript-arrays.md#which-lists-survive-a-round-trip) |
| `Reflect.ownKeys`, `Object.getOwnPropertyNames`, `Object.getOwnPropertySymbols`, `GetOwnPropertyKeys`, `CreateArrayFromList` | [Determine when joining the two sequences recovers all the visible keys](javascript-arrays.md#can-the-two-projections-reconstruct-reflectownkeys) |
| `ArrayCreate`, `ArraySetLength`, Array `[[DefineOwnProperty]]` | [Predict exactly which keys survive a failed length change](javascript-arrays.md#what-survives-a-failed-length-change) |
| `Object.getOwnPropertyDescriptors` | [Recover every field and the allocation order, including hidden properties](javascript-descriptors.md#where-do-the-descriptors-go) |
| `OrdinaryOwnPropertyKeys`, ordinary `[[OwnPropertyKeys]]` | [Prove when deleting and recreating a property changes key order](javascript-descriptors.md#which-keys-move) |
| `ObjectDefineProperties`, `Object.defineProperties`, `Object.create` | [Collect descriptors, then find the first rejected key and the state left behind](javascript-descriptors.md#which-writes-survive) |
| `HasOwnProperty`, `Object.hasOwn`, `hasOwnProperty` and `propertyIsEnumerable` | [Which conversion can throw first?](javascript-descriptors.md#can-two-ownership-tests-disagree) |
| `FromPropertyDescriptor`, `Object.getOwnPropertyDescriptor`, `Reflect.getOwnPropertyDescriptor` | [Recover the exact criterion for converting a descriptor to an object and back](javascript-descriptors.md#when-does-a-descriptor-round-trip) |
| `CreateNonEnumerableDataPropertyOrThrow` | [Find the precise condition for installing a hidden property](javascript-descriptors.md#when-can-we-hide-a-property) |
| `ToPropertyDescriptor`, `DefinePropertyOrThrow`, `Object.defineProperty`, `Reflect.defineProperty` | [Follow six effectful field reads and prove which getter runs first](javascript-descriptors.md#which-getter-wins) |
| TypedArray `[[DefineOwnProperty]]` | [Prove when conversion can erase an element during a successful definition](javascript-views.md#can-a-successful-definition-leave-no-element) |
| `OrdinaryDelete` and Evaluation of `delete` | Check configurability, remove one own property and turn a strict refusal into a throw |
| `IsCallable` and Evaluation of `typeof` | Test for a `[[Call]]` internal method, distinguish an unresolvable reference and apply the optional web rule |
| `IsLooselyEqual`, `==`, `!=` | [Loose equality](javascript-loose.md), with user code, web compatibility and exact mixed numeric comparisons |
| `ToNumeric`, `Number::lessThan`, `BigInt::lessThan`, `IsLessThan`, `<`, `>`, `<=`, `>=` | [Relational comparison](javascript-order.md) with a common order of effects, integer parsing and UTF-16 lexicographic order |
| Evaluation of `void`, `!`, `===`, `!==`, `&&`, `\|\|`, `??`, `?:` and `,` | An action on an arbitrary state type `S` |
| Evaluation of `&&=`, `\|\|=` and `??=` | A read that returns the reference to use on a possible write, and a branch for named evaluation |
| Evaluation of `=` | A single target or assignment pattern, including the optional web case |
| `OrdinaryHasProperty`, `OrdinaryGet`, `OrdinarySet`, `OrdinarySetWithOwnDescriptor`, `CreateDataProperty` | Look up, read and write data or accessor properties, including inherited ones |
| `IsPropertyReference`, `IsUnresolvableReference`, `IsPrivateReference`, `IsSuperReference`, `GetThisValue` | Classify a Reference Record and select the receiver |
| `PrivateElementFind`, `PrivateFieldAdd`, `PrivateMethodOrAccessorAdd`, `PrivateGet`, `PrivateSet` | [Install, read and update private elements](javascript-private.md), including the HTML host check |
| `GetValue`, `PutValue`, `HasProperty`, `Get`, `Set` | Operations on references and objects, including the key update, strict errors and sloppy global writes |
| `EvaluatePropertyAccessWithExpressionKey`, `EvaluatePropertyAccessWithIdentifierKey` | Form the reference for `a[b]` or `a.b` |
| `InitializeInstanceElements`, `DefineField`, `CreateDataPropertyOrThrow` | [Install methods then fields](javascript-private.md#what-survives-a-failed-constructor), preserving effects up to the first failure |
| `IsExtensible`, `OrdinaryIsExtensible`, `ValidateNonRevokedProxy`, two `[[IsExtensible]]` methods, `Object.isExtensible`, `Reflect.isExtensible` | [Check a proxy trap against the saved target](javascript-private.md#when-does-a-proxy-have-to-tell-the-truth), including revocation and the effects of the trap |
| `ResolvePrivateIdentifier` and `MakePrivateReference` | Search for the nearest private declaration and form a strict reference |
| Evaluation of `[i]`, `.x` and `.#x` after a member or call expression | Read the base before evaluating the index or choosing a private key |
| Evaluation of `in` and `#x in` | Convert a public key after checking the right operand, or test the private list directly |
| `GetThisEnvironment`, `HasThisBinding`, `GetThisBinding`, `HasSuperBinding` | Search for the active `this` binding and read it in a Function Environment Record |
| `GetSuperBase`, `MakeSuperPropertyReference`, Evaluation of `super.x` and `super[i]` | Capture the original receiver and look up the home object's current prototype |
| `ResolveBinding`, `GetIdentifierReference`, `InitializeReferencedBinding` | [Prove where lookup stops and when the selected name becomes readable](#why-can-lookup-succeed-before-a-read-throws) |
| `InstantiateFunctionObject` and the four specific operations | [Which declarations get a prototype, and which allow `new`?](javascript-functions.md#which-functions-can-you-call-with-new) |
| The five arguments exotic methods | [Follow one position from creation through assignment, locking or deletion](javascript-functions.md#when-does-an-index-stop-following-the-parameter) and [compare 1,680 calls](javascript-functions.md#can-two-descriptor-changes-be-combined) |
| `CreateMappedArgumentsObject` and `CreateUnmappedArgumentsObject` | [Explain why `f(a, a)` has no mapped indices in `f(7)`](javascript-functions.md#which-arguments-share-a-parameter) |
| `CreateBuiltinFunction`, `MakeArgGetter`, `MakeArgSetter` and `NormalCompletion` | [Follow a write into the captured parameter and prove which other bindings survive](javascript-functions.md#what-do-the-hidden-argument-accessors-capture) |
| `IsConstructor` and `MakeConstructor` | [Prove which prototype links exist and how their flags differ](javascript-functions.md#when-does-a-prototype-point-back-to-its-constructor) |
| `GetActiveScriptOrModule` and `OrdinaryFunctionCreate` | [Identify which caller supplies the script, which code sets strictness and how the parameter list determines the length](javascript-functions.md#what-does-a-new-function-capture) |
| Nonempty `Block` | [Follow a function out of a block and locate the exact moment disposal can suspend](javascript-disposal.md#when-does-a-block-restore-its-caller) |
| Module items, exports and `InitializeBoundName` | [Follow a default name](#which-name-does-a-default-export-initialize) and [insert a named export](#does-a-named-export-change-evaluation) |
| `IdentifierReference` and lexical declarations | [Prove when an initializer can read a neighbouring binding](#when-can-a-declaration-read-its-neighbour) |
| `BlockDeclarationInstantiation` | [Prove which function is visible on entry and evaluate its public properties](javascript-functions.md#which-function-is-visible-before-the-first-statement) and the cells that still throw |
| `ModuleRequests`, `WithClauseToAttributes` and the four entry operations | [Trace dependencies, import names and export edges](#which-requests-does-a-module-make) |
| `ExportedNames`, `ExportedBindings` and `ReferencedBindings` | [Determine which exported names need local bindings](#which-names-need-a-binding) |
| `ParseModule` | [Partition exports and compare namespace conflicts across editions](#when-do-two-paths-export-the-same-namespace) |
| `PropName` | [Distinguish a literal key from a computed name and track class and attribute names](#when-does-syntax-determine-a-property-name) |
| Namespace internal methods and `SetImmutablePrototype` | [Change a binding while keeping the same object](#why-does-a-writable-export-reject-assignment) |
| `GetModuleNamespace` and `ModuleNamespaceCreate` | [Prove exact keys, identity and preservation of cached objects](#which-names-does-a-namespace-expose) |
| `GetExportedNames` on source text and synthetic modules | [Every resolved or ambiguous name appears in a terminating enumeration](#can-resolution-find-a-name-missing-from-the-list) |
| `ResolveExport` on source text and synthetic modules | [Prove termination on loaded graphs, detect conflicts and trace the direct target](#can-a-module-re-export-a-name-from-itself) |
| `ImportedLocalNames`, `ModuleRequestsEqual` and `GetImportedModule` | [Compare import attributes and recover the unique loaded record](#when-do-two-module-requests-name-the-same-dependency) |
| `CreateImportBinding`, `GetBindingValue`, `HasThisBinding` and `GetThisBinding` on Module Environment Records | [Prove a bound on recursive reads and follow a live import across a write](#how-many-links-can-an-import-read-follow) |
| `NewDeclarativeEnvironment` and ten concrete methods on Declarative Environment Records | [Resolve a name before initialization, handle strict writes and delete a local](javascript-functions.md#when-can-a-successful-assignment-leave-the-old-value) |
| `HasBinding`, `InitializeBinding`, `GetBindingValue`, `SetMutableBinding`, `DeleteBinding` on Object Environment Records | Resolve names in `with`, including `Symbol.unscopables`, and access the selected binding |

The importer selects a clause by its ID and checks the heading.
`OrdinaryToPrimitive` is nested inside `ToPrimitive`. The reader keeps
one copy of the source, masks the child while reading the parent, and
checks both bodies separately. An unexpected child stops the import.
Value parameters are bound by position. A change to a type or the
number of arguments stops the import. Several rules are called
*Evaluation*. Within such a clause the
key includes the whole grammar production, so reordering alternatives
leaves names and corrections intact. The two occurrences of
`AssignmentExpression` in a conditional have distinct positions. The
equality clause contains both strict and loose comparisons. `==` and
`!=` need a [different result type for the comparison](javascript-loose.md)
since coercion can invoke user code and throw.

[The reader](../../scripts/ecma-import/source.py) turns numbered lines
into steps with nested branches. [The translator](../../scripts/ecma-import/translate.py)
recognizes a small set of tests, calls and recurring control flows. It
checks variable scope and distinguishes Booleans, values and references
or values. For Evaluation, [the intermediate form](../../scripts/ecma-import/read_rules.py)
records each binding, return and branch with its step number. It
distinguishes pure computations, evaluation of a particular operand
and reading a particular reference. This gives us two ways to use the
same steps, one for running an operator and one for reasoning about
rewrites. Unknown selected steps, unrecognized signatures, missing
productions and unhandled effects stop generation. This is a deliberately
small reader for the pinned ecmarkup conventions.

For example, the [coalescing rule](https://github.com/tc39/ecma262/blob/0248456c758431e4bb8e5d26333ff1865123c9cd/spec.html#L20652-L20660)
evaluates the left expression, reads its value, and returns it if it is
neither `undefined` nor `null`. Only the other path evaluates the right.
The [generated file](../../examples/javascript/algorithms.hthr) contains

```heather
fn Operand::coalesce<S>(left, right: Operand<S>) → Eval<S, Value> {
    let l_ref <- left;
    let l_val <- l_ref.get_value();
    if ! (l_val == Undefined || l_val == Null) {
        Eval::pure(l_val)
    } else {
        let r_ref <- right;
        r_ref.get_value()
    }
}
```

The specification's `?` propagates an abrupt completion. Heather's `<-`
uses [`Eval::bind`](../../examples/javascript/evaluation.hthr), which
threads the state and stops on a throw, retaining the state reached so
far. A tail call can return its action directly. `Perform ? GetValue`
still runs the read even when its value is discarded.

An `Assert` has a different role. `SameValueNonNumber` requires two
non-numbers and asserts that their types agree. Its Heather signature
requires evidence of all three facts. The three callers share a dispatch
that tests `SameType`, handles the Number case and supplies the proofs.
The mixed Number branches close by contradiction. A test deliberately
makes a Number match an Object. Heather then rejects the purported
contradiction.

### Following a property through a prototype

Run `scripts/ecma-import/translate.py --show OrdinaryGet`. The
[generated method](../../examples/javascript/ordinary.hthr) checks the
object's own descriptor. A missing property forces a suspended prototype
lookup and passes the **original receiver** to the parent's getter.
An accessor without a getter returns `undefined` immediately, even if the
parent has a getter. These two ways of reading `undefined` can have
different effects.

On a write, a writable data property on a parent leads to a second
descriptor lookup on the receiver. A present writable data property
there gets a value-only edit, preserving its attributes. A missing one
leads to `CreateDataProperty` with all three flags set. A setter instead
runs with the receiver as `this`. Every `?` can stop the operation.

The [translator](../../scripts/ecma-import/objects.py) gives each
binding a type. An absent descriptor, a present descriptor, and its
data and accessor cases allow different projections. A field access
before the necessary test stops generation. For the assertion that a
property is missing, it checks that the preceding lookup returned
`undefined` on this very object and key with no intervening effect.
The assertion depends on the contract of that lookup. These are checks
in the translator. Heather also checks the resulting pattern matches.

The [interface](../../examples/javascript/descriptors.hthr) represents a
property key by a String or Symbol and a complete descriptor by one of
two constructors. It gives `[[DefineOwnProperty]]` exactly the two
shapes of update used here. The caller supplies own lookup, definition,
the prototype computation and invocation of user code. It can run the
generated rules against different implementations of those operations.

### What changes in the store?

The [ordinary store](../../examples/javascript/store.hthr) indexes
descriptors by object identity and property key. An object has an
extensibility flag and a finite path through its prototypes. The path
must be consistent. If the path for `a` is `[b, c]`, then the path for
`b` must be `[c]`, and the path for `c` must be empty. This rules out
cycles without an arbitrary cutoff. Each new operation takes its path
from the current heap. A getter can change the path before the next
operation.

[The public entry points](javascript-descriptors.md#which-getter-wins)
convert the key and then read the attributes object, including inherited
fields. A getter can install the next getter. If the second one throws,
the new getter survives but the target receives no property in
[this example](../../examples/javascript/descriptor_install.hthr).

[Ordinary own-key enumeration](javascript-descriptors.md#which-keys-move)
uses two definitions in the Object type and three loops in the algorithm.
The key list comes from actual descriptor installations and removals.
The proofs distinguish an index in numeric order from a decimal string
that stays in creation order.

[Array length changes](javascript-arrays.md#what-survives-a-failed-length-change)
use the same descriptor validator, deletion and creation log. The
[generated methods](../../examples/javascript/array_operations.hthr) sort
and filter live keys, so a high index on a sparse array needs no traversal
of the holes. The proof covers two independent conversions, failure partway
through a shrink, and the delayed change to writability.

[The three key arrays](javascript-arrays.md#can-the-two-projections-reconstruct-reflectownkeys)
share a builder. The [step reader](../../scripts/ecma-import/entries_model.py)
checks the counter, the order of the loop and the two independent
filter tags. A [second reader](../../scripts/ecma-import/entries_tree.py)
derives equations from the complete ESMeta trees. The proofs cover
the actual result arrays, including properties beyond their lengths.

[Strictness](../../examples/javascript/README.md#directives-and-strict-mode)
depends on raw source. The [reader](../../scripts/ecma-import/strict_schema.py)
checks two definitions in prose, all six kinds of code and the grammar
flags of seven nonterminals. The [compiler](../../scripts/ecma-import/strict_model.py)
extracts the exact token spellings and the conditions on direct eval and
enclosing code. The generated member, call and `super` property references
invoke `Strict::is_strict` on the enclosing code. Private name references
retain their unconditional strict flag. The [write theorem](../../examples/javascript/directive_write.hthr)
accounts for a refused write, a throw and the state after the right operand.
It assumes both executions use the same operand and property operations.

The [semicolon reader](../../scripts/ecma-import/asi_schema.py) checks
the line terminator table, the comment and expression statement grammars,
and all three insertion rules with both overrides. It compiles prose,
so the algorithm count stays the same. The parser still supplies the
current goal's token classification. [Splitting a continuation](javascript-arrays.md#can-a-semicolon-turn-indexing-into-a-directive)
can change a later assignment even across a newline. The
[directive comparison](javascript-arrays.md#which-token-follows-the-directive)
checks 1,288 outcomes. Both QuickJS builds missed a directive before
four different tokens in this selection.

[Parameter grammar](../../examples/javascript/README.md#parameter-grammar)
links 21 expanded alternatives to definitions and generated dispatch.
The [reader](../../scripts/ecma-import/parameter_grammar.py) checks the
parameter flags and both rules for chain productions. A production
with one nonterminal can delegate through punctuation. Explicit cases
always take precedence. The [compiler](../../scripts/ecma-import/parameter_model.py)
type-checks syntax-directed calls against the children and any refinement
of a cover, then computes the demanded results together in one fold.
The fold works on [projections of valid parse nodes](../../examples/javascript/parameter_inputs.hthr).
It needs no initializer expressions or contents of binding patterns.
The [prefix theorem](javascript-arrays.md#which-parameters-count) checks
its behavior independently of the parser for specification steps.

The [binding grammar](javascript-functions.md#what-does-a-pattern-bind)
gives 113 typed alternatives. The compiler generates the recursive
types and the fold together. The proofs compare the fold with a second
traversal and show why a function's arity gives no general bound on
the number of bindings.

The [parameter-expression fold](javascript-functions.md#which-parameters-contain-an-expression)
uses those binding trees. A keyed property retains both its key form
and its element. `BoundNames` ignores the first child, while
`ContainsExpression` asks `IsComputedPropertyKey` about it before
deciding whether to ask the second child. The generated source printer
uses both children. The proof checks these choices against the list
of expression sites and binders in a second traversal.

[Parameter early errors](javascript-functions.md) combine the generated
body and parameter operations. The two checked versions keep the
published grammar separate from a proposed correction to
[TC39 issue #4068](https://github.com/tc39/ecma262/issues/4068).
The [repair theorem](../../examples/javascript/early_coverage.hthr)
gives necessary and sufficient conditions for a new rejection.
The [engine comparison](javascript-functions.md#comparing-parameter-checks-with-engines)
uses one grammar tree to produce the JavaScript and the input to
both versions of the model. All seven engines rejected every one
of the 230 examples singled out by the theorem.

The [spelling constructors](javascript-functions.md#how-does-a-tree-keep-its-spelling)
build the typed tree and its source tokens together. Use
`--show 'IfStatement[0,0].Source'` to see input positions. The test
expression is supplied as a fragment. The two statements are retained
in source order. Both the grammar and projection are checked during
generation.

[Name conflicts](javascript-functions.md#which-declarations-conflict)
combine the scope and binding folds on 21 production groups. The
[reader](../../scripts/ecma-import/conflict_schema.py) checks all three
ES2025 web alternatives against the rules they modify. The 2026 and
draft text includes the optional conditions in the main clauses.
The [function projection](../../examples/javascript/conflict_head.hthr)
reuses one statement list to check strictness and body declarations.
It distinguishes a new rejection under the parameter repair from one
already explained by a lexical name in the body.

[Function properties](javascript-arrays.md#how-long-can-a-function-name-be)
use the same ordinary write and creation log. The
[reader](../../scripts/ecma-import/function_model.py) binds locals in
the symbol and prefix branches. The [independent tree projection](../../scripts/ecma-import/function_tree.py)
checks both assertions and the optional assignment as exact prose, then
projects the four fields of each descriptor in order.

[Enumerable own properties](javascript-arrays.md#which-keys-get-a-value)
are a second pass over the keys. The
[reader](../../scripts/ecma-import/enumeration_model.py) checks the
order of the operands inside a two-element List. Swapping them still
produces a well-typed procedure and breaks the pair proof. The
[ESMeta projection](../../scripts/ecma-import/enumeration_tree.py)
independently checks the dispatch on the three modes, both kinds of
List expression and the order in which the key and value are stored.

[Proxy descriptor validation](javascript-descriptors.md#what-can-a-descriptor-trap-change)
reads the target descriptor after the trap. It inspects the returned
object after checking extensibility. The [step reader](../../scripts/ecma-import/proxy_get_model.py)
separates the scopes of two identically named query results. The
[ESMeta pattern](../../scripts/ecma-import/proxy_get_tree.py) checks
the call arguments, conditional returns, assertion and six error sites.
[`writable_assertion`](../../examples/javascript/proxy_get_laws.hthr)
derives the field assertion from compatibility with a locked property.
[Five public APIs](javascript-descriptors.md#can-the-trap-change-a-frozen-value)
use the same target and trap in 541 checked cases. The separate
[constant-trap theorem](javascript-descriptors.md#how-many-traps-can-distinguish-two-targets)
constructs a distinguishing reply for any two distinguishable subjects.
[An effectful getter](javascript-descriptors.md#can-a-getter-invalidate-the-answer)
shows why this guarantee is about the observation made during the call.

[Proxy key validation](javascript-arrays.md#which-ownkeys-traps-can-succeed)
tests the result of that read before inspecting the target. The
[reader](../../scripts/ecma-import/proxy_model.py) checks each loop
variable in its own scope and requires removal immediately after
the membership guard. The [ESMeta projection](../../scripts/ecma-import/proxy_tree.py)
checks the three loops, including every test and effect marker.
Try `--uses GetMethod`. The index now shows a narrower argument
even when the declared parameter accepts a wider type. The proxy
handler is an Object by its slot read and the following assertion.
The 128 counted refinements are those needed by callee signatures.

[Reading the arrays back](javascript-arrays.md#which-lists-survive-a-round-trip)
uses a second generated operation. The [loop reader](../../scripts/ecma-import/list_model.py)
requires an initial zero, a strict upper bound captured once, a single
access at the current index and an unconditional unit increment on
success. These checks allow finite iteration via [`Eval::tabulate`](../../examples/javascript/eval_tabulate.hthr).
The reusable proof describes both the successful trace and the
prefix that stops at the first throw.

[Collecting all property descriptors](javascript-descriptors.md#where-do-the-descriptors-go)
uses those same keys. The generated loop reads each descriptor when
it reaches the key. The ordinary case preserves the original object
and allocates one descriptor per key. A separate proof covers absent
and throwing lookups on exotic objects.

[Composing the two public calls](javascript-descriptors.md#when-can-copying-an-object-throw)
gives an exact criterion for copying an ordinary object when inherited
field lookups are stable. Even a null result prototype leaves the
intermediate descriptors exposed to fields on `Object.prototype`.

[Defining several properties](javascript-descriptors.md#which-writes-survive)
takes one snapshot of the keys and reads each descriptor when its
turn comes. A getter can hide a later key. After the reads finish,
a rejection can leave earlier writes on the target. On ordinary
objects the collected list alone and the state after reading suffice
to predict the first rejected key. Repeating the public call can
change the list. With a single Symbol property it can [cycle with
any positive period](javascript-descriptors.md#how-long-can-a-self-definition-cycle-be).

[Testing for an own property](javascript-descriptors.md#can-two-ownership-tests-disagree)
can fail before any descriptor lookup. `Object.hasOwn` boxes first. The
prototype methods convert the key first. The proof compares return
values, exceptions and final states for an arbitrary lookup method.
It also gives a concrete key whose getter throws.

[Reading a property back](javascript-descriptors.md#when-does-a-descriptor-round-trip)
allocates a new object and copies only present fields. Converting
that object back tests inherited fields too. For a complete accessor,
an inherited `value` getter can turn the result into a data property.
For complete data, any successful conversion recovers the original.

[Property definition](javascript-descriptors.md) takes an arbitrary
partial descriptor. The generated validator consults the current
attributes and the default column in the property table. Its two
callers interpret the resulting command with or without a writer.
[`ObjectHeap::assignment`](../../examples/javascript/define_cells.hthr)
proves that `ObjectHeap::define` agrees with this translation on both
edits issued by `OrdinarySet`. [`ObjectHeap::define_twice`](../../examples/javascript/define_twice.hthr)
shows why repeating any one descriptor preserves the Boolean result
and every lookup in the heap. An [indexed element](javascript-views.md#can-a-successful-definition-leave-no-element)
can give a different answer on the second request.

The optional `extra` state belongs to
the caller. An accessor can update both the store and that state, and
it can throw. This instance assumes ordinary objects throughout the
path. It does not implement proxies or exotic array definitions.

The [store proofs](../../examples/javascript/store_laws.hthr) compare two
algorithms on arbitrary finite paths. `get_find` and `set_find` relate
delegation through internal methods to searching for the first matching
descriptor and interpreting it once. They preserve the answer, including
a throw, and the entire resulting heap. Three consequences are useful.

* `read_after_write` covers a missing or writable data property. A
  successful write with an object receiver makes the value readable
  on that receiver. A setter can ignore its argument, so the hypothesis
  matters.
* `data_frame` shows every other own property cell is unchanged, including
  the inherited one when the receiver differs from the parent.
* `refused` says `[[Set]]` returning false leaves the heap unchanged.
  A setter that throws can leave arbitrary effects. A setter that
  returns false normally still counts as a successful write.

The [examples](../../examples/javascript/store_examples.hthr) distinguish
redefining from assigning a frozen property. Defining the same `NaN`
again succeeds. Assignment fails. Changing frozen `+0` to `-0` by
definition fails as well. `DataChange::frozen` proves the general law
for a value-only descriptor using the imported `SameValue`.

## What we write by hand

[Values](../../examples/javascript/values.hthr) provide the meaning of
the specification's primitive nouns and its identity test.

- `JSNumber` uses [`Float(binary64)`](../../lib/std/float/float.hthr)
  with one NaN, two infinities and distinct signed zeros. BigInts use `ℤ`.
  The spec's “is” compares identities. JavaScript `===` has its own rule.
- A string is a list of 16-bit code units of length below 2⁵³. A lone
  surrogate is valid. Heather's [`Char`](../../lib/std/text/char.hthr)
  excludes surrogates. No Unicode normalization takes place. Each
  `CodeUnit` is a `Word(16)`, a natural number with an erased bound.
  `JSString::bits_back` and `string_back` prove exact round trips with
  lists of 16-bit vectors, including lone surrogates. Comparing fixed
  strings now avoids building and decoding 16 bits per character.
  The [numeric string scanner](javascript-numbers.md) operates directly
  on these units. Its transition proofs relate the two numeric grammars.
  The [value rules](javascript-numbers.md#from-digits-to-a-binary64-value)
  expose the two choices allowed for long decimals and prove when they
  give identical Numbers. [The decimal proof](javascript-decimal.md)
  finds the first BigInt for which a decimal detour can change the
  resulting Number. The scanner and its value rules are counted
  separately from the algorithms in the source map.
- Object and Symbol identities are separate tags carrying natural numbers.
  An identity says nothing about allocation, properties or a symbol's
  description. `Standard` declines the optional web rule. `Web(has_slot)`
  says which object identities have the `[[IsHTMLDDA]]` slot. A marked
  object is falsy and still distinct from `null` and `undefined`. The
  predicate stays fixed during a run.

[Evaluation](../../examples/javascript/evaluation.hthr) gives an operand
two observable phases. Evaluation can return a direct value or a reference.
A direct read is pure. A reference carries the action of reading it. Either
phase can throw. Runs are deterministic for a fixed input and initial
state. A state can include a supply of inputs as well as an event log.
This models what these nine operators can observe through
`GetValue`. The [concrete Reference Record](#following-a-computed-key)
projects to that simpler interface. `Object.is` here
is the result of the specified built-in, independent of any lookup or
replacement of the global property.

### Why does `typeof` need a different operand?

Consider removing the pure left side of `typeof (null, x)`. For an
unbound `x`, the original throws a ReferenceError and `typeof x` returns
`"undefined"`. The comma forces a read. The [proof of `comma_unbound`](../../examples/javascript/type_laws.hthr)
is by reduction through the generated algorithms. A generic value rewrite
cannot cross this boundary. `PropertyOps::type_of` receives a target so
it can test `IsUnresolvableReference` **before** calling `GetValue`.
A reference to a binding whose read throws still propagates the throw.
This covers the effect of a temporal dead zone when supplied by the
environment.

For an already obtained value, `type_of_value` relates the generated
algorithm to a table. `Value::type_undefined` says that the answer is
`"undefined"` exactly for `undefined` and host objects marked with
`[[IsHTMLDDA]]`. It uses a discriminator on the actual strings. Only
`"undefined"` has nine code units. `JSString::ascii_codes` proves that
constructing the result literals preserves every code unit. A separate
predicate on object identities tells both algorithms about `[[Call]]`.
A marked object can be callable. The [web comparison](javascript-web.md)
imports the HTML and Web IDL contracts for `document.all`, where that
combination occurs. It distinguishes the getter from the property that
can be hidden by an image with the name `all`.

## A simplifier that returns its proof

Each Evaluation production contributes a constructor to `JSExpr<A>`,
an arm of `JSExpr::operand` and an equation such as
`JSExpr::strict_eq_operand`. Subtrees produce suspended actions. Building
the tree does not run a getter. `Input(key)` looks up an action using the
function supplied by the caller. `Literal(v)` denotes a value already
available, even when there is no JavaScript literal spelling for it.

[`fold_root`](../../examples/javascript/simplify.hthr) simplifies the
outermost operator. A known left value can select the result of `&&`,
`||` or `??`. A known condition selects an arm. `!(a === b)` becomes
`a !== b`. In other cases the expression stays as it is. Its return type
`ValueRewrite(e, host)` ties the result to the original expression and
the chosen host. Here is a [client](../../examples/javascript/examples.hthr)
in the `Probe` namespace.

```heather
fn expr → JSExpr<ℕ> { LogicalAnd(Literal(Boolean(true)), Input(1)) }

theorem simplified: expr.fold_root(Standard).result = Input(1) { Refl() }

theorem read_unchanged(input: ℕ → Operand<Trace>, s: Trace):
    expr.eval(Standard, input).run(s) = input(1).read().run(s)
{
    expr.fold_root(Standard).sound(Trace, input, s)
}
```

**Why does the theorem say `eval`?** It includes the final read.
Consider `true && obj.p`. The operator reads the property and returns
the resulting value. After simplification, `obj.p` alone can produce a
reference. `Probe::raw_traces` shows the difference before a surrounding
read. In a callee position that distinction could even change `this`.
Applying a rewrite in such a context would require a stronger contract.

**Can we rewrite inside a larger expression?** All nine operators use
each operand they inspect through an evaluation followed by a read.
The [proof for contexts](../../examples/javascript/contexts.hthr)
uses a small tree called `ReadRule<A>`. A node can read an operand,
continue with the resulting value, branch on a Boolean or return a
value. For example, the following tree expresses `left ?? right`.

```heather
Take(left, λ v => Branch(! v.nullish(), Yield(v), Read(right)))
```

`ReadRule::congr` proves by induction that if corresponding operands
agree after being read from every starting state, the two runs of this
tree agree. The proof follows the continuation at the state left by the
read. A throw ends the run on both sides. `Operand::ReadEq` names
this pointwise agreement. Each operator has to agree with the
interpretation of its tree for both the original and the replacement
inputs. The two `Refl()` arguments to `ReadRule::respects` check
these equations by reduction before projecting either run.

The importer derives [the traversal](../../examples/javascript/traversal.hthr)
from the same steps as the operator. It looks for a `? Evaluation`
immediately followed by `? GetValue` of **that** result. The pair becomes
`Read` for a tail call and `Take` for a read followed by more work.
`Perform` ignores the result and still runs the read. The generated
`ReadPair::coalesce` theorem applies the general proof to the tree
above. `ValueRewrite::coalesce` lifts it to expressions. For a new
production within this fragment these proofs come with the operator.

Two mistakes illustrate what each check buys us. A reference to the
previous operand can be in scope and have the right type. Reading it
again in place of the latest reference fails the pairing check.
Swapping the two arms in the proof tree for `?:` passes the shape check.
Heather rejects that proof because the direct definition chooses the
other operand.

`JSExpr::everywhere` applies any local rewrite with a `ValueRewrite`
proof, visiting the children first. `JSExpr::simplify` uses `fold_root`
as that local rule. `Probe::nested_result` checks the resulting **syntax**
and `Probe::nested_law` proves equal **behaviour** for all inputs and
states. Here the conditional disappears, which exposes the comparison to
the outer negation after the `&&` disappears.

```js
!(true && (a === (null ? b : c)))  // simplifies to a !== c
```

The argument would break down for an operator that writes through a
reference. Logical assignment instead has a separate rule for its
right operand. See [how the write is checked](#keeping-the-reference-through-a-write).

## Keeping the reference through a write

Run `scripts/ecma-import/translate.py --show '??='`. Follow `_lRef_`
from `Evaluation` to `GetValue` and then `PutValue`. A read can update
the Reference Record. In `obj[key] ??= rhs()` the conversion of `key`
to a property key can call user code. Reading a second time or converting
the key again after `rhs()` could pick a different property.

[`AssignmentOps<S, R, K>`](../../examples/javascript/places.hthr) gives
`GetValue` an input reference of type `R`. It returns the value and the
updated reference of type `K`. Only `K` can be passed to the write. A
thrown exception still ends execution at the state where it occurred.
The same left expression can supply a read to the earlier interpreter.
`AssignmentOps::read` proves that this projection preserves the value,
throw and final state.

The [assignment reader](../../scripts/ecma-import/assignment.py) checks
that both arms of the specification's `If` bind the same local. For
`f ??= function() {}` the anonymous function receives the name `f`
during creation. For `obj.f ??= function() {}` this rule supplies no
name. The caller supplies the syntax classification and the action of
creating the function. `RightHand::identifier` and `RightHand::property`
check how that action is used. Simple assignment uses the same name
rule for single targets. Arithmetic assignments remain outside the
selection.

The [assignment laws](../../examples/javascript/assignment_laws.hthr)
give two tests for an optimization.

- `assign_step` compares each generated operator with the decision
  already used by the corresponding read-only operator. `write_step`
  accounts for the remaining effects. Changing `||=` to `??=` is valid for
  all right sides under exactly the same condition as for `||` and `??`.
- Suppose we keep the original reference and the correct name inference
  but always write back the selected value. `write_back_iff` says exactly
  what must hold. When the old value is kept, writing that value must
  succeed and leave the state unchanged. A setter can invalidate either
  condition. A source expansion such as `obj.p = obj.p ?? rhs()` has
  additional obligations because it evaluates the target twice.

`ValueRewrite::in_assignment` applies the certified simplifier to
an ordinary right operand, including one that changes the state or
throws. `Probe::nested_assignment` uses it. The theorem leaves the target
and the syntax-dependent named evaluation intact.

### When can we expand a logical assignment?

Consider `x ??= rhs()` and `x ?? (x = rhs())`. If the read throws,
[`expand_throw`](../../examples/javascript/expansion.hthr) proves that
both expressions propagate the same exception and effects. If the value
is kept, neither spelling writes. The interesting case is a successful
read that selects the right operand.

`PropertyOps::expand_iff` gives a necessary and sufficient condition for
agreement on **every** right operand. It applies to `&&=` and `||=` too,
including named evaluation of an anonymous definition. The target is a
single reference expression for which ordinary simple assignment applies.

1. Evaluating the target again after the read must succeed and leave
   that state unchanged.
2. For every value and possible state after the right operand, putting
   that value through the second target must agree with putting it
   through the saved reference. Equality compares both completion and
   state. Different references may agree on every write.

The necessity proof uses two throwing right operands to rule out an
exception during the second lookup. A throw also exposes any change of
state before the right operand. Finally, `write_probe` supplies a chosen
value and state, then recovers the entire `PutValue` result from the
assignment completion. This last argument quantifies over denotations
of operands, including ones that can set the whole state. It does not
assume that a JavaScript source program can construct every such operand.

A stable lookup that returns the saved target with its resolved key
suffices by `expand_stable`. The [counterexample with two scopes](javascript-assignments.md#which-binding-receives-the-write)
uses plain objects. Both expressions return the same symbol, yet one
changes the inner object and the other changes the outer one.

### Following a computed key

Try `--show GetValue` followed by `--show PutValue`. Both have a step
that assigns to `[[ReferencedName]]`. The
[reader](../../scripts/ecma-import/references.py) recognizes these
control flows, checks the local bindings, the target of the assignment
and the completion markers. It turns the tests on reference kinds into
matches on [four cases](../../examples/javascript/records.hthr). The
[generated code](../../examples/javascript/references.hthr) dispatches
directly on those tags. `RefRecord::classify` checks this partition
against the four separately translated predicates.

In `base()[key()] ??= rhs()` the following steps matter.

1. Read the base and the key expression, in order. A String or Symbol
   gives a property key immediately. For any other value, store the
   action of converting it. Constructing the reference runs no conversion.
2. `GetValue` performs `ToObject` on the base. A nullish base throws
   before the conversion. For a public property, resolve the key,
   call `[[Get]]` and return the value together with the updated target.
3. Keep a non-nullish result. Otherwise evaluate the right side. On
   success, use the saved location with `PutValue`. `[[Set]]` sees the
   same key and the current heap, including changes made by `rhs()`.
   A false result throws a TypeError only in strict mode. A throw
   from the setter propagates in either mode.

In the [link between the layers](../../examples/javascript/locations.hthr)
`R` is `Target<S, PropertyName<S>>` and `K` is `Target<S, PropertyKey>`.
The latter has no pending conversion. `PropertyOps::one_key` in
[reference_laws.hthr](../../examples/javascript/reference_laws.hthr)
proves the sequence for all three logical assignments on an object,
including an explicit receiver. `computed_key` starts with the two
operand reads. `read_object` and `put_object` relate the result on
ordinary object references to the independent algorithms `Get` and `Set`.
One mutation test saves Symbol 0 instead of the key used for the read.
The library still type-checks up to the proof of `one_key`, which fails.

The general theorem quantifies over the conversion action. The
[concrete key theorem](#what-can-go-wrong-during-key-conversion)
instantiates it with the generated `ToPropertyKey`. The application
supplies allocation of a wrapper or error, any other environment
methods and the current global object. The [private heap](javascript-private.md)
supplies the read and write actions for each resolved private name.
`ObjectHeap::properties` supplies concrete ordinary `[[Get]]` and
`[[Set]]`. A fresh error identity is the allocator's responsibility.

### Which object receives a call?

`GetV` looks up the key on the result of `ToObject`. The receiver passed
to `[[Get]]` is still the **original value**. If the property is an
inherited getter on a Boolean wrapper, a strict getter sees the Boolean.
[The proofs](../../examples/javascript/call_laws.hthr) cover arbitrary
wrapper allocations, including their effects. The model gives the
allocator a request such as `WrapBoolean(b)`. Correctly creating an object
with that internal slot is an obligation on the allocator.

`Calls::get_method` treats null and undefined as absence. It throws on a
different non-callable value. `method_found` proves that returning an
identity implies there was a read of exactly that callable object, with
the same final state. The [internal call interface](../../examples/javascript/coercion.hthr)
requires evidence that this object has a call method. The generated
`Call` gets that proof from `IsCallable`. The caller supplies the
behaviour of function bodies. An absent argument list has the same
effect as an explicit empty list.

### When does boxing preserve valueOf?

A wrapper can inherit a method without possessing the slot it reads.
For example, `Number.prototype.valueOf.call(Object.create(new Number(7)))`
throws a TypeError. Even a Proxy with no traps around the Number object
fails this check. The [generated receiver operations](../../examples/javascript/unbox.hthr)
accept a Number directly or read the receiver's own Number data slot.
Neither case performs a property lookup. The
[five slots](../../examples/javascript/primitive_slots.hthr) are independent
and type the payloads of the five assertions in ECMA-262. The
[reader](../../scripts/ecma-import/receiver_model.py) checks both the
local binding and the direct slot read used for BigInt.

[`Brand::after_object`](../../examples/javascript/unbox_laws.hthr)
takes any of the five methods, any value v and a successful
`ToObject(v)` giving object o and state t. Applying the method to
o in t has the same result **and final state** as applying it to v
in t. The proof covers a wrong method too. Both calls allocate the
same TypeError starting in t. It would be unsound to erase the effects
of boxing. `Receiver::number_roundtrip` recovers the original payload,
preserving NaN and the sign of zero. The Symbol method ignores its
hint, even when that hint is an object with effectful coercion hooks.

The allocator must install the requested data slots when it succeeds.
[`SlotLog::stores`](../../examples/javascript/receiver_examples.hthr)
proves this condition for a concrete log in the ordinary object store.
The log reserves lower identities for existing objects and preserves
older entries. The proof only needs internal slots. Public String
index properties and wrapper prototype initialization remain separate.

### How a constructor finds its prototype

What happens when reading the prototype revokes the very Proxy
used as `newTarget`? Try these two calls.

```js
function example(returnObject) {
  const proto = {};
  const t = Proxy.revocable(function () {}, {
    get(target, key) {
      if (key !== "prototype") throw new Error("unexpected key");
      t.revoke();
      return returnObject ? proto : undefined;
    }
  });
  const box = Reflect.construct(Number, [7], t.proxy);
  return Object.getPrototypeOf(box) === proto && Number.prototype.valueOf.call(box) === 7;
}

example(true)   // true
example(false)  // throws TypeError
```

The two calls differed in exactly this way on QuickJS, SpiderMonkey
and both versions of Node. [The translated operations](../../examples/javascript/realms.hthr)
explain why. The `Get` reads `"prototype"` with the constructor
as receiver. It can throw, return an object, or return a primitive.

* [`Realms::abrupt` and `direct`](../../examples/javascript/realm_laws.hthr)
  show that the first two cases end the search. They preserve all the
  changes made by the getter. Neither requires a live proxy afterward.
* A primitive result requires the fallback prototype from the constructor's
  realm. `Realms::inherited` and `revoked` describe both outcomes.
  The lookup starts in the state **after** `Get`. A revoked proxy
  anywhere along that path causes allocation of a TypeError in that state.

[`FunctionPath`](../../examples/javascript/realm_data.hthr) represents
the finite chain of bound functions and proxies ending at a function
with a realm or an object using the current realm. Each wrapper is made
after its target. The runtime supplies this projection of its function
objects and the intrinsic identities in each realm. `FunctionPath::lookup`
proves agreement with a pure search that stops at the first revoked link.
It uses the same `ValidateNonRevokedProxy` as the extensibility check.

The draft returns an object immediately and uses an intrinsic-table
lookup in the remaining case. The [reader](../../scripts/ecma-import/realm_model.py)
accepts both control flows. ESMeta leaves the intrinsic name assertion
as prose. The importer checks it against the source and uses
`IntrinsicProto` for a name known to designate a prototype.

### Constructing Number and Boolean objects

A call to `Number()` returns positive zero. Passing `undefined` instead
returns NaN. The [translation](../../examples/javascript/constructors.hthr)
keeps the distinction in an `Option<Value>`. With a BigInt argument it
uses [binary64 rounding](javascript-safe-integers.md#when-conversion-stops-being-finite).
A conversion method can throw or change the constructor before its
`prototype` is read. `Calls::numeric_abrupt` and `prototype_abrupt`
preserve the state at the exact point of failure. Neither path
allocates the final wrapper.

A normal call ends with the primitive result. Construction takes three
more [steps](../../examples/javascript/creation.hthr).

1. `OrdinaryCreateFromConstructor` looks up the prototype using the
   new target. The two constructors specify different fallback intrinsics.
2. `OrdinaryObjectCreate` combines the prototype and extensibility slots
   with the caller's additional slots. `MakeBasicObject` adds the private
   elements list. A declared slot whose value is `undefined` can be
   distinguished from an absent slot. Every object in this specialization
   uses ordinary methods. `OrdinaryLayout` requires both slot names in
   the conditional assertions. [Namespace creation](#which-names-does-a-namespace-expose)
   overrides all four relevant methods, so neither assertion requires
   a slot in that case.
3. The [creation heap](../../examples/javascript/creation_laws.hthr)
   reserves one identity in the state **after** the lookup. The constructor
   immediately writes its data slot. `written`, `preserve` and `still_fresh`
   prove the update, preservation of earlier entries and the freshness
   invariant. The initial counter must reserve the ambient identities.
   Hooks that allocate also have to maintain this invariant.

The [property view](../../examples/javascript/creation_store.hthr)
projects the prototype and extensibility from the new object's slots.
It requires an unused identity distinct from the parent, outside
all old prototype paths. Other identities retain their descriptors and
paths. On a fresh object, `Published::inherited_get` proves the first
read behaves exactly like a read on the parent with the child as
receiver, even when the getter can change the heap. A null parent gives
`undefined`. This view uses the existing ordinary store for properties.
The creation log alone does not model subsequent descriptor changes.

[Two round trips](../../examples/javascript/constructor_laws.hthr)
connect the constructors to the translated prototype methods.
`Number.prototype.valueOf.call(box)` recovers the converted Number,
including the sign of zero. `Boolean.prototype.valueOf.call(box)`
recovers the Boolean for the chosen host. Under the standard host
`Boolean(new Boolean(false))` is true. The outer call tests the object,
so it never reads the false inside.

The [ESMeta reader](../../scripts/ecma-import/creation_tree.py)
reconstructs nested and inline branches separately. It checks five
fragments left as prose, four for object setup and one for the
intrinsic-name assertion. The [call checker](../../scripts/ecma-import/check_calls.py)
joins the two local bindings for a Number, narrows `NewTarget` at the
early return and checks that initialization targets the allocated slot.

### Can reporting a TypeError run a method?

The [wrapper tests](../../scripts/ecma-import/wrapper-cases.js) record
property reads and method calls during conversion, the new target's
prototype trap, and the eventual value or error. They also check the
wrapper's prototype, extensibility, truthiness and unboxed payload.
The prototype need not have a `valueOf` property. We borrow the
appropriate method directly. Try a proxy whose `get` trap revokes
itself. Returning an object succeeds. Returning `undefined` needs a
realm lookup and throws. Revoking the same proxy during argument
conversion can prevent that trap from running at all.

[Heather checks](../../examples/javascript/wrapper_observations.hthr)
the trace equations for arbitrary ambient property operations and
numeric rounding policy. The argument and proxy behavior are the
test fixture. In particular the harness supplies the arguments and
new target at entry to the built-in. The tests compare different JS
ways of reaching that entry. They do not model the full evaluation of
spread, `Reflect.apply` or `Reflect.construct`.

```js
function trace(call) {
  const log = [];
  const x = new Proxy(Object.create(null), {
    get(_, key) {
      log.push(String(key));
      if (key === Symbol.toPrimitive) return true;
      if (key === "toSource") return () => { log.push("called"); return "probe"; };
    }
  });
  try { call(x); } catch (e) { log.push(e.name); }
  return log;
}
const direct = trace(x => Number(x));
const spread = trace(x => Number(...[x]));
const apply = trace(x => Reflect.apply(Number, undefined, [x]));
```

The proxy supplies a present, non-callable method.
[`Calls::bad_number_method`](../../examples/javascript/conversion_failures.hthr)
proves the resulting state is exactly the one after the first read
and allocation of the TypeError. Its hypotheses allow arbitrary
effects from both. The fixture records no events for allocation.

In the SpiderMonkey 128 shell, `direct` contains the symbol read and
`"TypeError"`. Both `spread` and `apply` insert `"toSource"` and
`"called"` before the same error. The distinction matters even when
no one examines the error message. It also occurs for an exotic method
returning an object, and for ordinary conversion when both methods
return objects. This was specific to that shell in these tests.

```sh
scripts/ecma-import/compare-wrappers.py --engine node --engine qjs --engine js128 --replay
scripts/ecma-import/compare-wrappers.py --chromium /path/to/chromium --firefox /path/to/firefox --replay
python3 scripts/ecma-import/shell_tests.py "$TEST262" --engine node --group wrapper-constructors
```

The [decoder](../../scripts/ecma-import/wrapper_probes.py) keeps the
diagnostic events. It can propose the shorter trace if only the longer
one is available. Heather must prove the proposed equality and a
disequality for the observed alternative. The command exits nonzero
on a disagreement.

| Engine | Shared inputs agreeing | Extra `document.all` inputs agreeing |
|---|---:|---:|
| Node 24.22.3 and 26.15.1 | 470/470 each | |
| QuickJS 2025-04-26 | 470/470 | |
| SpiderMonkey 128 | 464/470 | |
| Chromium 156 | 470/470 | 8/8 |
| Firefox 153 | 470/470 | 8/8 |

The four shells also passed all 290 Test262 runs each from the 145
Number and Boolean constructor files. These are the files immediately
under each built-in directory. They include tests of function metadata
and other behavior outside the formalized operations.

### Testing across realms

In Test262 the method can come from one realm while its receiver was
created in another. A check against a local constructor would reject
the foreign wrapper. The eight built-ins pass all 140 runs from 70
pinned files on SpiderMonkey 128, both Node versions and QuickJS.
The [runner](../../scripts/ecma-import/shell_tests.py) checks for
distinct globals and distinct intrinsic constructors before it runs a
cross-realm file. A shell without a realm factory reports those runs as
unsupported and exits nonzero.

QuickJS 2025-04-26 exposes the required operation in its C API. The
[optional Script host](../../scripts/ecma-import/qjs-realms.c) creates
a fresh context inside the same runtime for each `newGlobal()` and
retains it through the end of the script. With Debian's `libquickjs`
2025.04.26-1 installed, the following commands build the host and
run both groups. Set `TEST262` to the pinned [Test262 checkout](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7).

```sh
mkdir -p target
cc -std=c11 -O2 -I/usr/include/quickjs scripts/ecma-import/qjs-realms.c \
  -L/usr/lib/$(cc -print-multiarch)/quickjs -lquickjs -lm -ldl -lpthread -o target/qjs-realms
python3 scripts/ecma-import/shell_tests.py "$TEST262" --engine target/qjs-realms --group primitive-receivers
python3 scripts/ecma-import/shell_tests.py "$TEST262" --engine target/qjs-realms --group extensible
```

### What can go wrong during key conversion?

Run `scripts/ecma-import/translate.py --show ToPropertyKey`. The algorithm
calls `ToPrimitive` with a String hint. The caller supplies the identity
of the well-known symbol `Symbol.toPrimitive`. Three cases matter.

- A primitive already has the right type. A String or Symbol skips
  conversion in the reference model. `Calls::shortcut` proves this agrees
  with running the whole algorithm.
- A present exotic method receives the object and the hint `"string"`.
  If it returns an object, conversion throws a TypeError immediately.
  A throwing getter or method preserves the state reached before the throw.
- A missing method leads to `OrdinaryToPrimitive`. The generated loop
  traverses the literal list of names in the source. For the String hint
  it reads `toString` before `valueOf`. A non-callable value is skipped.
  An object result continues the search in the state **after** that call.
  A primitive result stops the search. Exhausting the list throws.

[The proofs](../../examples/javascript/key_laws.hthr) treat the two
object-result cases separately. `Calls::computed` connects these steps to
all three logical assignments, including effects in the base and index.

`Primitive` excludes objects. When `ToPropertyKey` returns a Symbol early,
the remaining values have type `Stringable`. `normal_string` proves that
the spec's `! ToString` applies to exactly such a value and returns
normally with no effects. `string_via_key` gives another way to compute
the abstract operation `ToString`. Run `ToPropertyKey` once and reject a
Symbol key with a TypeError. The equality covers failures and
state changes as well as strings from successful conversions. The `String` constructor has its
own special handling of Symbols.

The general conversion laws take `DecimalFormat` as an explicit parameter.
They hold for any two pure functions at radix ten.
[`DecimalKey::with_bigints`](../../examples/javascript/radix_index.hthr)
supplies the exact BigInt result whenever it fits in a String. It
leaves the caller's choice intact outside this domain. The
[capacity proof](javascript-radix.md#how-many-digits-fit)
shows why no total choice can meet the specification everywhere.
General binary64 formatting still needs an implementation.

[Array index formatting](javascript-arrays.md#which-strings-can-be-read)
is a useful exception. The input is known to be a nonnegative safe
integer Number. The [specification reader](../../scripts/ecma-import/index_format.py)
generates a relation allowing every shortest decimal choice, including
fractional alternatives. The proofs show existence and uniqueness and
then eliminate this parameter from `Array.prototype.at`. This is one
way to close a particular call site before tackling all radices and all
binary64 inputs.

### Why is Date different?

The Date conversion method works on borrowed receivers. Its only receiver
test is for an object. It does not inspect `[[DateValue]]`. For example,

```js
const convert = Date.prototype[Symbol.toPrimitive];
const x = { toString() { return "first" }, valueOf() { return 2 } };
convert.call(x, "default");  // "first"
convert.call(x, "number");   // 2
convert.call(x, { toString() { return "string" } });  // TypeError
```

Run `scripts/ecma-import/translate.py --show 'Date.prototype[Symbol.toPrimitive]'`.
The receiver and each argument are ordinary ECMAScript values. The
[proofs](../../examples/javascript/date_laws.hthr) make the connection
to the calling convention in `ToPrimitive`. For every object and
every preferred type, `date_hint` gives the corresponding
`OrdinaryToPrimitive` action. With no preference the Date method tries
`toString` first. The ordinary fallback tries `valueOf` first. Both
`date_invalid` and `date_receiver` give the error action directly.
In the last example even a throwing `toString` on the hint cannot run.

### Watch each conversion step

The [JavaScript fixture](../../scripts/ecma-import/key-cases.js) uses a
proxy over an empty object with no prototype. Its get trap consumes one
reply per property read and logs the *actual* key and receiver. A reply
can return a value, throw, or install the next completion for a callable
that logs its receiver and arguments. The order of the replies does not
choose the names of the properties. The engine has to do that.

For 83 reply lists the driver compares a computed property name and
template interpolation. For example, let the first lookup return
`undefined`, the next method return an object, and the last one return
a symbol. Both operations read `Symbol.toPrimitive`, `"toString"` and
`"valueOf"` in order, calling the latter two methods without arguments.
The computed name is the symbol. Interpolation throws a TypeError.

[`KeyProbe::text_as_key`](../../examples/javascript/key_observations.hthr)
proves the general relationship for **any** list of replies. Keep the
trace unchanged. Only a normally returned symbol becomes a TypeError.
In particular, a symbol thrown by a method remains the thrown value.
The proof reuses `string_via_key`. It covers the two conversions, leaving
the outer syntax of object literals and templates to the engine.

A further 121 inputs exercise the Date method directly, including a
proxy as an invalid hint. All four [shells](javascript-assignments.md)
agreed on all 287 inputs. Both Rust kernels replayed all 287 equations.
Each shell also passed 36 Test262 runs for the Date method and 42 for
property accessors at the [same Test262 pin](javascript-assignments.md#observations-on-four-shells).
That suite also checks things outside this model, such as the built-in's
name and length.

```sh
scripts/ecma-import/compare-keys.py --engine node --replay
scripts/ecma-import/compare-keys.py --engine qjs --engine js128 --engine node --test262 /path/to/test262
```

Inspect `target/ecma/keys.hthr` for accepted equations and
`target/ecma/key-disagreements.hthr` for any rejected traces. The inputs
are [generated separately](../../scripts/ecma-import/key_probes.py)
from the answers. These are tests of method lookup and invocation with
an explicit host trap. Implementing the proxy internal methods and proving
their invariants is further work.

### When does syntax determine a property name?

A literal and a bracketed string can select the same runtime key while
giving different answers to the static question. For example, in
`{ "": 1, [""]: 2 }` the first definition has the static name `""`.
The second has no static name. This is the difference between
`Some(JSString::ascii(""))` and `None`.

[`bracketed`](../../examples/javascript/static_key_laws.hthr) proves
the distinction for **every** string. [`as_key`](../../examples/javascript/static_key_laws.hthr)
also covers literal identifiers and numeric names. It relates the
static result to `ToPropertyKey` on the corresponding primitive, with no
effects. The literal supplies a String value or a numeric value. For
Number and BigInt we use a supplied decimal formatter. `normal_number`
proves the `! ToString` call returns normally under this assumption. The
[BigInt length limit](javascript-radix.md) matters when instantiating
the formatter.

* In a class, `class_iff` characterizes every reported name by a public
  literal. The result holds for static and instance fields and every
  kind of method, including accessors. Computed names, private names,
  static blocks and semicolons contribute no string.
* In `with { type: "json" }` the attribute key uses exactly the same
  rule as an identifier in an object literal. Quoting the key uses the
  shared string rule. `attribute_total` eliminates the empty result on
  this domain. `escape_unchanged` explains why writing `t\u0079pe`
  gives the same key as `type`.
* The [dispatcher](../../examples/javascript/static_keys.hthr) follows
  eleven implicit chains. The alternative `CoverInitializedName` has
  no applicable operation. The public type for object properties omits
  it. Resolving cover grammars and checking early errors are separate
  obligations.

```sh
scripts/ecma-import/translate.py --show 'AttributeKey[0,0].PropName'
scripts/ecma-import/translate.py --show 'PropertyDefinition[1,0].PropName'
target/release/heather check examples/javascript/static_key_laws.hthr
```

### Why does `=` convert later?

Simple assignment never calls `GetValue` on its left reference. Its
first chance to convert the name is `PutValue`, after evaluating the
right operand. Compare the two statements of
[`simple_key`](../../examples/javascript/simple_laws.hthr) and
[`one_key`](../../examples/javascript/reference_laws.hthr). The order
of two actions is reversed. This matters even on a null base.

```js
function fail() { throw null }
null[key()] = fail()    // throws null, assuming key() returns normally
null[key()] ??= fail()  // throws a TypeError before fail() can run
```

`null_order` proves both results. `web_compat` shows that a
web-compatibility target is evaluated before the ReferenceError.
`destructuring` shows that the right operand is read before the
destructuring action. The caller supplies syntax classification and the
action for the covered assignment pattern. Its internal steps are
outside the selection.

[Which setter runs?](javascript-assignments.md) follows a key that
changes during the right operand. It compares the resulting traces,
exceptions and descriptors against four JavaScript shells.

### Why can lookup succeed before a read throws?

```js
let x = "outer"
{
  const read = () => x
  try { read() } catch (e) { console.log(e.name) } // ReferenceError
  let x = "inner"
  console.log(read())                             // inner
}
```

The name `x` already belongs to the block when `read` is created.
Each call searches from the captured scope. The first lookup succeeds
on the inner binding, so it never reaches the outer string. The read
of that binding is what throws.

[`ResolveBinding`](../../examples/javascript/binding_access.hthr)
starts at the running context's lexical environment when its second
argument is omitted or explicitly `undefined`. An environment supplied
by the caller takes precedence. The strict bit comes from the current
production. [`Binding::resolve_iff`](../../examples/javascript/binding_selection.hthr)
characterizes the complete result and state. A prefix of `HasBinding`
calls returns false, each starting in the previous call's final state.
Then one call succeeds or throws, or the chain ends and the reference
is unresolvable. The proof works in both directions for arbitrary
environment methods. The chain itself is a finite input.

For a declarative record, [`pending` and `initialized`](../../examples/javascript/binding_tdz.hthr)
prove the two reads even if the caller keeps the very same reference.
They cover mutable and immutable bindings. Initialization uses the
state after the initializer, requires that the entry is still waiting
and preserves every other name. The proofs quantify over every choice
of behavior outside the methods' specified domains. On an object
environment, `initialize_reference` proves exactly which object and
receiver reach `[[Set]]`, even if `HasProperty` returned false. The
Set flag is false even for a strict reference. A throw from either
operation is still observable. These are laws of the environment
operations used by the example. They leave the initializer and its
control flow to the caller.

### When can a declaration read its neighbour?

```js
{
  let a = 1, b = a           // both are 1
}
{
  let a = b, b = 1           // ReferenceError
}
```

The block reserves both names before either initializer runs. The
[left-to-right rule](../../examples/javascript/declaration_list.hthr)
evaluates each binding in the state left by its predecessor. A throw
skips the suffix, including any side effects its initializers might
have had. The normal path returns an empty completion.

[`copy_value` and `too_early`](../../examples/javascript/declaration_pair.hthr)
generalize the examples to `let` or `const` and an arbitrary first value.
For the copy, the first initializer must finish with both cells still
waiting. The proof gets distinct spellings from the early-error check,
shows that the first write preserves the second cell, and reads the
first value through the actual reference. For the premature read it
computes the `ReferenceError` and the allocator's final state, with no
hypothesis on the skipped expression. [`self_initialization`](../../examples/javascript/declaration_self.hthr)
also covers `let x = x`. The spelling lemma connects the parsed binding
and reference forms, including `yield` and `await` where permitted.

For the examples above, [block entry](../../examples/javascript/live_entry.hthr)
derives those waiting cells. Its input is a single declaration with a
valid binding list. `reserved` follows `BlockDeclarationInstantiation`
to the freshly installed record. [The live methods](../../examples/javascript/live_record.hthr)
keep its handle. When the next expression uses a reference, the method
looks up the record in the state of that call. This lets a closure see a
later write through an earlier reference. [`retained`](../../examples/javascript/live_lookup.hthr)
also proves that the write leaves other names, handles and disposal
stacks alone.

[`copied`](../../examples/javascript/live_copy.hthr) runs the whole
first block with a supplied first value. Both bindings hold it when the
caller regains control. The block record is still in the store and the
outer lexical environment is current again. [`forward_read` and
`self_read`](../../examples/javascript/live_tdz.hthr) follow the
premature read through exception allocation and the same restoration.
An outer binding of the same name cannot change the result. For an
observable use of that timing, see [a disposer getter](javascript-disposal.md#can-a-getter-read-the-new-binding).

Trace `scripts/ecma-import/translate.py --show value_binding`.
The [reader](../../scripts/ecma-import/declaration_model.py) checks
that both branches define the same local. An anonymous function receives
the resolved name in `NamedEvaluation`. Otherwise the initializer can
return a reference, so the generated code performs `GetValue`. The
[effect lemmas](../../examples/javascript/declaration_effects.hthr)
retain the original destination through either path. A binding pattern
uses the environment current **after** the read. The model accepts a
parsed tree and the actions for its children. Evaluating an arbitrary
expression, naming a function object and unpacking a binding pattern
remain separate tasks. A missing proof of a `!` assertion must never
turn into a JavaScript exception. The executable model returns `None`
on a failed assertion and calls the enclosing continuation on a throw.

The [draft comparison](../../examples/javascript/declaration_versions.hthr)
follows the same tree across the split into `Evaluation` and
`BindingEvaluation`. The declaration ignores its success token.
Every reached initialized identifier must admit the write that the
release asserts is normal. [`different_markers`](../../examples/javascript/declaration_markers.hthr)
shows why this matters if an environment method can instead throw.
[Registration](javascript-disposal.md#which-binding-gets-the-resource)
is specific to the two new declaration forms.

### Which name does a default export initialize?

```js
// Each line is a separate module.
export default function () {}   // anonymous declaration
export default (function () {}) // expression
export default class Widget {}  // named declaration
```

The first two can both give the function the name `"default"`.
They take different paths. The hoistable declaration delegates to
its child. The expression takes `NamedEvaluation` with the public
string `"default"` and initializes the internal cell `"*default*"`.
The [proof](../../examples/javascript/module_default.hthr) treats
the function builder as an input and checks the name it receives.
For an ordinary expression the code uses `GetValue`. A throw reaches
the caller before any initialization. If a getter succeeds,
[`default_ready`](../../examples/javascript/module_publish.hthr)
uses the lexical environment current **after** the read. The new cell
returns that value. All resource stacks and the final object store
survive.

For a named class, `BoundNames` on the export includes both the
class name and `"*default*"`. Its lexically scoped declaration
contributes only the class binding. [`class_binding`](../../examples/javascript/module_class.hthr)
uses the identifier parser and its Unicode checks to exclude the
synthetic name, including through escapes. Once the class evaluator
returns, the export does no second initialization. An anonymous class
does require the synthetic binding. Class evaluation itself is a child
operation in this model.

[`InitializeBoundName`](../../examples/javascript/module_initialize.hthr)
explains why an environment argument matters. Supplying a reserved
local initializes it directly. Passing `undefined` resolves the name
and uses `PutValue`. A write to a waiting cell then throws a
`ReferenceError` even in sloppy code. With an initialized mutable cell,
the write replaces the value.

```sh
scripts/ecma-import/translate.py --show export_default
scripts/ecma-import/translate.py --show InitializeBoundName
scripts/capped target/release/heather check --root examples/javascript examples/javascript/module_class.hthr
scripts/capped target/release/heather check --root examples/javascript examples/javascript/module_exports.hthr
```

### Does a named export change evaluation?

Consider a linked module containing `using r = resource` and `export { r }`.
[`Scope::export_named`](../../examples/javascript/module_exports.hthr)
shows that appending the export preserves both declaration lists and
both local name lists. At runtime it contributes a normal empty result,
just like an import. The [module rules](../../examples/javascript/statements.hthr)
use `UpdateEmpty` to retain the previous item’s value. At the module
boundary only a **normal** empty result becomes `undefined`. An earlier
exception skips all subsequent items.

`Statement::before_last` inserts the export between two actions.
`trailing` handles an export at the end. Both work for a chosen
observation relation, including observations of suspensions, when
the prefix preserves related continuations. The second law assumes
the observer ignores a label on a normal completion. These laws hold
after linking, with the same input state and child actions. The export
can still affect what another module can import. The
[resource experiment](javascript-disposal.md#does-exporting-a-binding-change-disposal)
follows these actions through module exit. In a pair of linked modules
it also checks what [a consumer reads](javascript-disposal.md#what-does-the-importer-see-after-cleanup).

### Which requests does a module make?

```js
import { x as n } from "./p.mjs" with { type: "json", mode: "demo" }
export { n as z }
export * as ns from "./p.mjs" with { "mode": "demo", "type": "json" }
import "./q.mjs"
```

This example concerns static semantics. A host can reject these attributes,
and a JSON module need not export `x`. Before any loading, the
[generated operations](../../examples/javascript/module_text.hthr)
give four different views of this syntax.

| Operation | Result |
|---|---|
| `WithClauseToAttributes` | Both clauses give `mode` then `type`, with each value still attached to its key. |
| `ModuleRequests` | Two requests in order. First `./p.mjs` with the two attributes, then `./q.mjs` with none. |
| `ImportEntries` | One entry importing `x` under the local name `n`. The bare import creates no binding. |
| `ExportEntries` | A local entry for `n` exposed as `z` and an indirect entry for the namespace exposed as `ns`. |

`ParseModule` then rewrites the first export to point at `x` in the
first dependency. A host that fulfills the two requests has supplied
a target for every import and re-export, even the rewritten one.

#### Following a proof through the importer

* The [grammar](../../scripts/ecma-import/entry_grammar.py) checks
  19 nonterminals with 50 alternatives and the two `SV` chains through
  `FromClause` and `ModuleSpecifier`. Nine operations share one projection
  of the parse tree. `ImportEntriesForModule` takes a request.
  `ExportEntriesForModule` can also take `null`. That is how `export { n as z }`
  creates a local entry. A star clause is only called with a real request.
* [`as_written` and `decoded`](../../examples/javascript/module_attributes.hthr)
  track every attribute through `PropName`. `same_request` shows that
  when the first clause has distinct keys, two requests are identical
  exactly when the specifiers agree and the source attributes are
  permutations. `repeated_key` rejects two spellings related by escape
  erasure, regardless of their values.
* [`at_first`](../../examples/javascript/module_dependencies.hthr) gives
  the exact output prefix up to a new request. `no_repeat` and `represented`
  hold even before checking duplicate keys. The latter uses
  [transitivity](../../examples/javascript/module_selection.hthr).
  Every source request matches a retained one in the direction used by
  the loop. With distinct keys in each clause, `requested` proves exact
  list membership in both directions.
* [`bindings`](../../examples/javascript/module_text_imports.hthr)
  reconstructs the `BoundNames` tree and proves that the local names
  of the entries agree in order, including repetitions.
  [`export_routes`](../../examples/javascript/module_text_exports.hthr)
  identifies the request or its absence for each emitted export.
  [`edges`](../../examples/javascript/module_text_edges.hthr) follows
  all these requests through the partition.
* [`after_loading` and `resolves`](../../examples/javascript/module_text_graph.hthr)
  apply the result to successfully parsed records. In a finite graph,
  assume valid keys and exactly one loaded target inside the graph per
  requested dependency. Then `resolve_loaded` finishes, including on
  cycles. Its result may still be missing or ambiguous.
  The proof supplies no parser, host policy or bound on source length.
* [`same_edges`](../../examples/javascript/module_forwarding.hthr)
  covers both a named alias and a namespace, with or without an attribute
  clause. Exporting an import and re-exporting directly give the same
  ES2026 resolution record. The import lists still differ.
  `prior_namespace` proves that the ES2025 namespace records differ.

```sh
scripts/ecma-import/translate.py --show 'ModuleItemList[1,0].ModuleRequests'
scripts/ecma-import/translate.py --show ExportEntriesForModule
scripts/capped target/release/heather check examples/javascript/module_text_graph.hthr
```

### What does a quoted string mean?

`"\377"` and `"\xff"` both denote one code unit with value 255 in
non-strict script code. A module rejects the first spelling. In
`"\400"` the octal escape stops after two digits. The result is a
space followed by the digit `0`. The [checked examples](../../examples/javascript/string_literal_examples.hthr)
illustrate the value and the separate strict-mode check.

The [reader](../../scripts/ecma-import/sv_schema.py) follows 22 grammar
definitions, all 22 list items for `SV`, nine rows of the escape table
and the early error on legacy octal and non-octal decimal escapes.
The octal calculation uses 12 mathematical value rules. One of them,
the zero before `8` or `9`, comes from the numeric literal clause.
The [index](../../examples/javascript/README.md#string-literal-values)
links each row to the original standard and the generated definitions.
These rules sit outside the numbered algorithm blocks. The template
entry here covers only the zero escape.

| Question | Checked result |
|---|---|
| Can the octal conversion overflow? | [`legacy_bound`](../../examples/javascript/string_bounds.hthr) proves the value is below 256. [`aliases`](../../examples/javascript/string_literal_octal.hthr) characterizes equality by removing leading zeroes. |
| Can I change the quotes? | [`quotes`](../../examples/javascript/string_literal_laws.hthr) preserves the value for the same sequence of parts. A delimiter in the body may need escaping. |
| Does `\uHHHH` always agree with `\u{HHHH}`? | [`fixed_modern`](../../examples/javascript/string_literal_laws.hthr) proves this for all four hexadecimal digits, including surrogate values. |
| Is any String too awkward to quote? | [`recover` and `legal`](../../examples/javascript/string_literal_quote.hthr) construct a braced escape per code point for **every** bounded JavaScript string. The result preserves lone surrogates and passes the literal early error in every strictness context. |

`joined` covers a surprise for module names. A line continuation
between a leading and trailing surrogate contributes no code units.
The two escapes together give a well-formed UTF-16 name even when
each surrogate would fail the name check on its own.

These results start with [literal parts](../../examples/javascript/string_literal_inputs.hthr).
`SV` returns a list of units. Constructing a `JSString` requires its
length bound. The literal check depends on the strictness of the
**whole** enclosing code. In a directive prologue a later `"use strict"`
can make an earlier octal escape a syntax error.

```sh
scripts/ecma-import/translate.py --show StringValues
scripts/ecma-import/translate.py --uses 'MV[OctalDigit]'
scripts/ecma-import/translate.py --uses SV
scripts/capped target/release/heather check examples/javascript/string_literal_examples.hthr
```

### Can the reader check an actual string token?

Yes. [`parse_text`](../../examples/javascript/string_reader.hthr) accepts
one complete quoted literal. [`decode`](../../examples/javascript/string_codec.hthr)
also checks the surrounding strictness and the String length bound.
The underlying `parse` takes a list of ECMAScript code points, so it
can also describe source containing unpaired surrogates.

```js
'\7'
'use strict'
```

The second statement makes the first one a syntax error. Replace
`'use strict'` with `'use\x20strict'`. The **decoded values are
equal**, but the new spelling does not enable strict mode and the
script yields code unit 7 for the first literal. The [example](../../examples/javascript/string_reader_examples.hthr)
checks both source strings. [`later`](../../examples/javascript/string_directive.hthr)
proves that for a first literal containing a restricted escape,
the error occurs exactly when the rest of the prologue enables
strict mode. `preserved_iff` gives the precise condition for replacing
a literal in the prologue by a spelling made of braced escapes.

| What the proofs check | Where to look |
|---|---|
| The grammar and one-character lookahead characterize the first part and the entire unconsumed suffix. | [`first_iff`](../../examples/javascript/string_prefix_complete.hthr) |
| A token is accepted exactly when all its parts satisfy those conditions and print back to the entire input. The tree is unique. | [`exact` and `unique`](../../examples/javascript/string_reader_laws.hthr) |
| The input length suffices to parse every grammatical spelling, with no fixed cutoff on leading zeroes. | [`enough`](../../examples/javascript/string_reader_laws.hthr) and [`read_iff`](../../examples/javascript/string_braced.hthr) |
| For any bounded JavaScript String, either delimiter and any enclosing code, `decode(code, encode(q, s)) = Some(s)`. The source is all ASCII. | [`round_trip` and `source_ascii`](../../examples/javascript/string_codec.hthr) |

The importer builds recognizers from the escape and digit tables.
Heather's [prefix reader](../../examples/javascript/string_prefix.hthr)
and [lookahead conditions](../../examples/javascript/string_spelling.hthr)
are handwritten. They share the generated tables, the line terminator
test with automatic semicolon insertion and the hex spelling with
identifiers. The theorem checks correspondence between the reader
and those conditions. Reviewing the projection from the standard is
still necessary.

For a [module token](../../examples/javascript/module_literals.hthr),
a proposed value must equal the strict reader's result. The
[name examples](../../examples/javascript/module_literal_examples.hthr)
read `"\uD800"` and a leading and trailing surrogate separated by a
line continuation. Both literals parse. Only the latter is a legal
quoted export name.

```sh
scripts/capped target/release/heather check examples/javascript/string_reader_examples.hthr
scripts/capped target/release/heather check examples/javascript/module_literal_examples.hthr
```

### Can we check Test262 expectations in Heather?

```js
'\377' === '\xff'       // true in non-strict code
'\400' === ' 0'         // true in non-strict code
'\u{10ffff}'.length     // 2
```

The first digit decides how many octal digits the reader can consume.
The last example has a single escape and two UTF-16 units. All three
results follow from reading the tokens. The [certificates](../../examples/javascript/literal_certificates.hthr)
prove large braced escapes by splitting the digits and checking the two
surrogate values. This keeps even the last code point within the usual
replay budget.

For raw source, [`verbatim`](../../examples/javascript/string_verbatim.hthr)
proves a general law. Take **any sequence of UTF-16 units** containing
no CR, LF, backslash or matching quote. Put the chosen quotes around it.
The reader accepts the result in any strictness context and returns
the original sequence. This includes lone surrogates and both line
and paragraph separators. The [fixture](../../scripts/ecma-import/literal-cases.js)
constructs raw source from units so those distinctions survive transport.

```sh
scripts/ecma-import/compare-literals.py --engine node --replay
scripts/ecma-import/compare-literals.py --engine node --test262 target/ecma/test262 --replay
```

The first command checks 340 boundary cases. The second also verifies
the [pin](../../scripts/ecma-import/shell_tests.py) and reads **all 73**
files under `test/language/literals/string` at Test262 `3bdf15a6`.
The [projection](../../scripts/ecma-import/literal_test262.py) extracts
1,270 expectations in 128 runs. It preserves strictness, expands the
fixed array loops, distinguishes CR, LF and CRLF and keeps both levels
of source in the three `eval` tests. The [reader](../../examples/javascript/literal_probe.hthr)
checks a token comparison, a particular sequence of units or an early
error including a later strict directive. Each distinct input gets one
theorem. Search `target/ecma/literal_observations.hthr` for the file,
mode and assertion number, including every duplicate.

The projection supplies the loop indices and expected units of the
fixed `String.fromCharCode` expressions. It recognizes only these
statement shapes. The proofs cover the projected literal operations.
Each shell also runs the original programs with their loops, conversions,
function bodies and assertions. Five shells and two browsers agreed on
all 1,485 distinct inputs. The shells also passed all 640 original runs.
Both Rust checkers and Lean replayed the engine equations.

### Can I remove an intermediate import?

Consider these two **complete** modules.

```js
import { "a b" as x } from "p"
export { x as y }
```

```js
export { "a b" as y } from "p"
```

[`Concrete::rewrite`](../../examples/javascript/module_concrete.hthr)
compares the two shapes for any requested name and output label, any
specifier and optional import attributes. It covers a namespace too,
replacing `import * as x` plus a local export with `export * as y`.
The local comes with evidence for `BindingIdentifier` in module code.

| Preserved under ES2026 | Why |
|---|---|
| Result of `name_errors` | The imported local passes the reference check. Both forms test the same external names and attribute keys. |
| `ModuleRequests` | Both mention the same dependency once. |
| Export-resolution record with that dependency loaded | `ParseModule` routes an export of this imported local to the same indirect entry. |

The import lists differ. The theorem leaves out other statements that
could observe the removed binding, and makes no claim about equivalence
of execution. [`prior_namespace`](../../examples/javascript/module_forwarding.hthr)
shows why the record result for namespaces is edition-specific.

**From source to tree.** The [module grammar printer](../../scripts/ecma-import/module_forms.py)
produces [50 constructors](../../examples/javascript/module_forms.hthr) for
both tokens and trees. The optional trailing comma in `with` changes the
tokens while leaving the attributes unchanged. `ModuleSource` retains
both names of an import rename. `Source` retains just the local binding
in the tree. Both print every token.

[34 generated equations](../../examples/javascript/module_form_laws.hthr)
check that projecting each overlapping module constructor gives the
corresponding binding or scope constructor, including its tokens.
The [worked example](../../examples/javascript/module_concrete_examples.hthr)
checks the two printed strings with spaces between tokens and proves
both diagnostics lists empty. All four leaves now come from readers. `IdentifierText` checks the
local and output identifiers. The strict literal reader decodes the
requested name and module specifier from the quoted tokens.
The larger module shapes are grammar constructors. These examples
still stop short of parsing arbitrary JavaScript text.

```sh
scripts/ecma-import/translate.py --show 'ImportSpecifier[1,0].ModuleSource'
scripts/ecma-import/translate.py --show 'ImportSpecifier[1,0].Source'
scripts/capped target/release/heather check examples/javascript/module_concrete_examples.hthr
```

### Which names need a binding?

In `export { x as y }`, the local binding is `x` and the name visible
outside the module is `y`. In `export { x as y } from "./p.mjs"`,
the other module supplies `x`. Only the first statement has to find
a declaration or import of `x` here.

| Syntax | `ExportedNames` | `ExportedBindings` |
|---|---|---|
| `export { x as y }` | `y` | `x` |
| `export { x as y } from "./p.mjs"` | `y` | empty |
| `export * from "./p.mjs"` | empty | empty |
| `export * as ns from "./p.mjs"` | `ns` | empty |
| `export default class C {}` | `default` | `C` and `*default*` |
| `export default 42` | `default` | `*default*` |

The [two folds](../../examples/javascript/module_text.hthr) and
`ReferencedBindings` use the same syntax as the entry operations.
The importer [matches grammar alternatives](../../scripts/ecma-import/entry_model.py)
to project imports and exports into the existing `BoundNames` grammar.
It checks the retained children, even when a dropped source name shifts
the position of a local binding.

**A counterexample to skipping a check.** This is invalid JavaScript.

```js
export default class C {}
export { "*default*" as alias }
```

The internal marker occurs among the lexical names. All three entries in
`ExportedBindings` occur in that list and the external names are distinct. Yet
the default declaration supplies a class binding named `C` and no cell
named `*default*`. The [counterexample](../../examples/javascript/module_marker.hthr)
proves all those claims. The rule against string literals in local
references excludes the second statement. The check applies to the
first position in a rename. A quoted name is allowed after `as` and as the source name
when forwarding from another module.

[`not_marker`](../../examples/javascript/module_text_references.hthr)
uses `ReferencedBindings` to require identifiers with legal characters.
An escape cannot make such an identifier spell the marker.
The [scope projection](../../examples/javascript/module_text_scope.hthr)
separates names introduced by imports, names with actual declarations
and the possible extra marker.
[`explained_iff`](../../examples/javascript/module_explained.hthr)
then proves an equivalence for every tree satisfying that identifier
condition. All exported bindings occur among the lexical or variable
names exactly when every local export entry refers to an import or
an actual declaration. With the lexical conflict checks,
`local_exactly` characterizes which entries stay local after `ParseModule`.
[`lookup`](../../examples/javascript/module_text_hygiene.hthr)
justifies the unique import lookup. Even the duplicate-name check on an
individual import follows from the whole module's lexical name check.

There is an order distinction, too. [`reported`](../../examples/javascript/module_text_names.hthr)
reads the external names from `ExportEntries` in source order. The
explicit prefix of `GetExportedNames` starts with locals, then indirect
exports. [`different_order`](../../examples/javascript/module_text_partition.hthr)
uses a namespace re-export followed by a default export. The lists
reverse for distinct names. `same_labels` proves they are always
permutations, so the duplicate test is unaffected.

The [name checker](#which-module-name-errors-can-heather-catch) discharges
the declaration and reference hypotheses on successful parses.

```sh
scripts/ecma-import/translate.py --show 'ExportSpecifier[1,0].ExportedBindings'
scripts/ecma-import/translate.py --show 'ExportSpecifier[1,0].ReferencedBindings'
scripts/capped target/release/heather check examples/javascript/module_marker.hthr
```

### Which module name errors can Heather catch?

```js
export { x as "public name" }
import x from "p"
```

This passes the name checks. The later import supplies `x`. Moving the
quotes to the first position, `export { "x" as y }`, causes a syntax
error even when `x` exists. Add `from "p"` and the quoted name is legal
again. Linking can still fail if `p` does not supply the requested name.

The [importer](../../scripts/ecma-import/module_error_schema.py)
reads seven list items alongside the two existing declaration checks.
[Generated predicates](../../examples/javascript/module_errors.hthr)
keep the tests separate. The same file visits every `ModuleExportName`
in the module grammar, including imports, namespace exports and both
positions in a rename.

| Where | What can fail |
|---|---|
| Whole body | A lexical name repeats or overlaps a variable name. An external name repeats. A required local binding is absent. |
| One import | Two bindings introduce the same name. |
| One `with` clause | Two keys decode to the same string, even if the values are identical. |
| Any `ModuleExportName` | A string literal contains an unpaired surrogate. Identifier characters are checked by the existing identifier grammar. |
| Local `export { … }` | A reference is a string literal, a reserved word or one of eight additional strict words. |

The [identifier proof](../../examples/javascript/module_reference_words.hthr)
compares the export rule with parsing a reference in module code. The strict
identifier list also includes `yield`, already a reserved word. The two
answers coincide even for escapes. For instance `a\u{77}ait` decodes to
`await`. It can name an export in another module. It cannot reference a
local binding here.

[`name_errors`](../../examples/javascript/module_name_check.hthr) is a
Boolean check on a typed `Program`. [`faults`](../../examples/javascript/module_diagnostics.hthr)
collects the failed checks, retaining the offending labels, import
declarations, attribute clauses or named export lists. `reported_errors`
proves that an empty list agrees with the Boolean check. Order and
grouping of diagnostics are choices in this model.

[`checking(parse, tag)`](../../examples/javascript/module_checked_parse.hthr)
wraps a parser. It propagates existing errors unchanged. `checked_record`
proves that it yields exactly the original successful `ParseModule`
records whose bodies pass the checks. `checked_entries` obtains unique
external names, import bindings and requests, all dependency edges, and
the characterization of remaining local exports. `checked_loading` only
needs the host to fulfill the requests in the returned record.
`checked_cells` still requires the runtime environment to supply its
declaration cells.

The checker takes a projected syntax tree. Its inputs include already
decoded string values and preprocessed declarations. Six further
`ModuleBody` conditions concern `super`, `new.target`, duplicate labels,
break and continue targets, and private identifiers. Other grammar and
early error checks, loading and linking remain separate.

```sh
scripts/ecma-import/translate.py --show ModuleEarlyErrors
scripts/ecma-import/translate.py --uses ReferencedBindings
scripts/capped target/release/heather check examples/javascript/module_error_examples.hthr
```

### When do two paths export the same namespace?

The following modules all use the same `leaf.mjs`. Does `root.z` exist?

```js
// a.mjs
import * as n from "./leaf.mjs"
export { n as z }

// b.mjs
export * as z from "./leaf.mjs"

// root.mjs
export * from "./a.mjs"
export * from "./b.mjs"
```

**In ES2026, yes.** [`ParseModule`](../../examples/javascript/module_parse.hthr)
rewrites the export in `a.mjs`. Both paths now point to the namespace
of `leaf.mjs`. In ES2025 the first path points to the local cell `n`
in `a.mjs`. The two paths disagree and `ResolveExport` returns
`~ambiguous~`. With two explicit namespace re-exports the paths agree
in both editions. These results concern the identity of the binding,
before reading any of its values.

The [reader](../../scripts/ecma-import/parse_module_model.py) checks all
29 steps and the 22 fields of the returned record. It passes nonempty
lists of syntax errors through unchanged. On success, all syntax-directed
operations use the same parsed body. [`ModuleText::grammar`](../../examples/javascript/module_text_graph.hthr)
installs `ModuleRequests`, `ImportEntries` and `ExportEntries`.
`ParseText` with goal `Module` and `Contains` for the terminal `await`
remain inputs. The host supplies the loaded requests later. The initial
list is empty.

* [`as_appended`](../../examples/javascript/module_partitions.hthr)
  proves that building the three lists by recursion preserves the
  source order of the specification's append steps. `only_import` uses
  distinct imported local names to justify selecting a particular entry.
* [`stays_local`](../../examples/javascript/module_classification.hthr)
  gives both directions. A local entry survives exactly when its local
  name is absent from the imports. `becomes_indirect` accounts for the
  request and both names of each rewritten entry. `stays_star` accounts
  for the remaining requests.
* [`loaded_exports`](../../examples/javascript/module_construction.hthr)
  connects a successful parse to the graph consumed by `ResolveExport`.
  `realizes_declarations` derives the premise for one-hop reads given
  two facts about source text modules. [`explained_iff`](#which-names-need-a-binding)
  supplies the first under the name checks. The instantiated environment
  must provide direct cells for the declarations. Synthetic modules
  need direct cells for their exported names.
* [`same_source`](../../examples/javascript/module_namespace.hthr)
  covers both named and namespace imports in ES2026. The
  [two-path proof](../../examples/javascript/module_diamond.hthr)
  follows the visited pairs through the star loop for both editions,
  for any non-default export name and any two loaded routes to the leaf.

#### Comparing five-module graphs

Each branch either forwards `x`, `y` or a namespace, directly or through
a local import. The branches can point to the same leaf or to distinct
leaves with identical source. Each leaf exports separate bindings
`const x = 42, y = 42`. The requested name is `z` or `default`.
That gives 6 × 6 × 2 × 2 = 144 graphs. The root uses two star exports,
so an explicit `default` in either branch still cannot reach the root.

| Engine | Matches ES2025 | Matches ES2026 |
| --- | ---: | ---: |
| Node 24.22.3 | 143 | 140 |
| Node 26.15.1 | 141 | 144 |
| QuickJS 2025-04-26 | 137 | 134 |
| QuickJS 2026-06-04 | 141 | 144 |
| SpiderMonkey 128.14.0 | 144 | 141 |
| Chromium 156.0.8078.79 | 141 | 144 |
| Firefox 153.5.1 | 141 | 144 |

The editions predict different results on exactly three graphs. At
least one of the two namespace exports goes through a local import.
Node 24 and QuickJS 2025 also omitted the name with two explicit
namespace re-exports. QuickJS 2025 omitted six more names when two
paths to the same named binding used at least one local import.

The [fixture](../../scripts/ecma-import/module_probes.py) uses local
files in shells and blob URLs in offline browsers. It checks presence,
the value `42` and object identity against the original namespace.
[Heather](../../examples/javascript/module_probe.hthr) builds the five
typed syntax trees, computes the entries, partitions the exports and
runs the resolver with a depth of two. The trees use the shell paths.
The browser harness substitutes blob URLs for those paths.
The observation projects a unique binding to its expected value kind
and a missing or ambiguous answer to absence. It rejects an incomplete
search. Source parsing, host loading, execution and namespace construction
are outside this comparison. Both Rust kernels and Lean checked the
144 predictions and ten distinct differences for each edition.

```sh
scripts/ecma-import/translate.py --show ParseModule
scripts/ecma-import/compare-modules.py --engine node --replay
scripts/ecma-import/compare-modules.py --edition 2025 --engine js128 --replay
```

The command exits unsuccessfully on an engine difference and retains
the equations and inequalities in `target/ecma/module-exports-2026.hthr`
or `module-exports-2025.hthr`. Use `--chromium /path/to/chromium`
or `--firefox /path/to/firefox` with the same browser setup as the
other engine comparisons.

### Which names does a namespace expose?

`import * as ns` observes a single object for the module. The next
request for that namespace returns the same object. Two modules can
export precisely the same names and still have distinct namespaces.

[`GetModuleNamespace` and `ModuleNamespaceCreate`](../../examples/javascript/module_object.hthr)
take a [network and a namespace heap](../../examples/javascript/module_object_inputs.hthr).
Module identities and object identities are separate. The heap records
the next available object identity, the namespace slot on each module
and the namespace objects themselves. Its initial counter must reserve
all ambient identities. JavaScript exceptions are distinct from model
diagnostics, including a missing module, a status assertion failure or
an insufficient recursion bound.

For a [loaded graph](#can-a-module-re-export-a-name-from-itself),
start from an empty cache. Each lookup uses a listed record. A source
text module must have advanced past `new` and `unlinked`. The graph
stays fixed while its cache is in use.

1. [`namespace_complete`](../../examples/javascript/module_visible.hthr)
   proves that the list passed to creation contains a name **if and
   only if** it resolves to a binding. Each candidate starts with a
   fresh resolution path. The reverse implication uses
   [completeness of enumeration](#can-resolution-find-a-name-missing-from-the-list).
   Distinct explicit names on the starting module suffice for distinct
   results.
2. Creation calls [`MakeBasicObject`](../../examples/javascript/creation.hthr)
   with the two entries in the namespace slot table. The
   [reader](../../scripts/ecma-import/namespace_schema.py) checks
   the list of method overrides and reads the tag and all three flags
   from the additional own property definition. The
   [object laws](../../examples/javascript/module_object_laws.hthr)
   check the private list, module identity, sorted names and
   `Symbol.toStringTag` descriptor. The namespace object type selects
   the exotic methods. Creation leaves out both the prototype and
   extensibility slots.
3. [`namespace_identity`](../../examples/javascript/module_cache.hthr)
   gives a heap object with exactly the successful names and proves
   that a second lookup leaves the entire heap unchanged.
   `lookup_total` preserves every earlier cache entry and object.
   `unique_owner` rules out one namespace identity for two modules.
4. [`canonical_keys`](../../examples/javascript/module_canonical.hthr)
   compares any two such objects, even on different graphs. For
   duplicate-free keys the two ordered lists coincide exactly when
   the same names resolve. The comparison uses the raw
   [UTF-16 code units](../../examples/javascript/unit_order.hthr),
   including lone surrogates. For example, `"10"` sorts before `"2"`.

The cache fixes the names and identity. Each [property read](#why-does-a-writable-export-reject-assignment)
consults the current environment.

```sh
scripts/ecma-import/translate.py --show GetModuleNamespace
scripts/ecma-import/translate.py --show ModuleNamespaceCreate
scripts/capped target/release/heather check --root examples/javascript examples/javascript/module_canonical.hthr
```

### Why does a writable export reject assignment?

Suppose one module runs `export let x = 1` and later executes `x = 2`.
Another imports both `{x}` and `* as ns` from it.

| Observation | Before the write | After the write |
|---|---|---|
| Named import `x` and property `ns.x` | `1` | `2` |
| Value in a fresh descriptor for `ns.x` | `1` | `2` |
| Descriptor's writable flag | `true` | `true` |
| `Reflect.set(ns, "x", 2)` | `false` | `false` |
| `Reflect.defineProperty(ns, "x", {value: 2})` | `false` | `true` |

[`same_binding`](../../examples/javascript/module_live_exports.hthr)
proves this for arbitrary old and new values. It uses a resolved direct
export, an initialized mutable cell, a read-only alias in another record
and the actual `PutValue` on the producer. The namespace keeps its
identity and retrieves the new value from that cell. The assignment
through the alias throws a `TypeError`. [`edit_iff`](../../examples/javascript/module_edit.hthr)
characterizes all requests, including generic descriptors and explicit
`undefined` accessors. A definition succeeds precisely when the current
descriptor already supplies every field. Value equality is `SameValue`,
so repeating `NaN` succeeds and switching the sign of zero fails.

Before initialization, the key still occurs in `Reflect.ownKeys(ns)`.
The `in` test succeeds and deletion fails. Reading the property, asking
for its descriptor and attempting to define it all throw a
`ReferenceError`. [`temporal_dead_zone`](../../examples/javascript/module_live_exports.hthr)
shows why even a definition that would otherwise fail must do the read
first. A missing name [behaves differently](../../examples/javascript/module_access_laws.hthr).
Its value is `undefined` and deletion succeeds.

The [translation](../../examples/javascript/module_access.hthr) covers
all eleven namespace internal methods. Its proofs use three boundaries.

* [`access_total`](../../examples/javascript/module_access_total.hthr)
  requires a loaded graph, modules at an accessible status, a sound
  cache, the exact export list and environments that realize direct
  declarations. Under those conditions reads, descriptor lookups and
  definition attempts return normally or throw a `ReferenceError`.
  None reaches a graph, environment or depth diagnostic. Entries can
  still have no environment or an uninitialized cell.
* [Resolution stays within the loaded graph](../../examples/javascript/module_targets.hthr)
  even for `export * as other`. A [nested lookup](../../examples/javascript/module_target_reads.hthr)
  can allocate a namespace and preserves all earlier cache entries.
  A second lookup reuses that object. A self-reference returns the
  original namespace. The allocation also survives descriptor lookup
  and a refused edit, since both use the state left by the read.
* The realm supplies the identity of `Symbol.toStringTag`. The
  [symbol proofs](../../examples/javascript/module_symbols.hthr)
  specialize ordinary property operations to a frozen tag and a null
  prototype. [A frozen data property](../../examples/javascript/descriptor_frozen.hthr)
  can only be reinstalled unchanged. The store must preserve state on
  such a write. The [prototype proofs](../../examples/javascript/module_prototype.hthr)
  also cover the general throwing case.

```sh
scripts/ecma-import/translate.py --show 'ModuleNamespaceExoticObject.[[Get]]'
scripts/ecma-import/translate.py --uses GetModuleNamespace
target/release/heather check --root examples/javascript examples/javascript/module_live_exports.hthr
```

### Can a namespace receive a write?

A namespace can serve as the receiver of an ordinary write. Suppose
`ns` exports `x` and the ordinary object has no `x` anywhere on its
prototype chain. Try the same value in two different positions.

```js
Reflect.set(ns, "x", -0, {})  // false
Reflect.set({}, "x", -0, ns)  // depends on the live binding
```

| Binding of `x` | First call | Second call | Strict `super.x = -0` with `this` equal to `ns` |
|---|---|---|---|
| Before initialization | `false` | throws `ReferenceError` | throws `ReferenceError` |
| Holds `-0` | `false` | `true` | returns `-0` |
| Holds `+0` | `false` | `false` | throws `TypeError` |

The first call goes straight to the namespace's set method. The second
starts an ordinary prototype walk. After the last miss it asks `ns` for
a descriptor. A writable data descriptor leads to a definition request
with only the value field. [`receiver_value`](../../examples/javascript/namespace_super.hthr)
proves that for an exported name whose read leaves the heap unchanged,
this request succeeds precisely for the current value. No cell changes.
[`uninitialized_receiver`](../../examples/javascript/namespace_super.hthr)
shows why a premature read throws before strict assignment can turn a
refusal into a `TypeError`.

For the last column, a base constructor returns the namespace and a
derived constructor executes the assignment after `super()`. The proof
`super_receiver` follows the saved receiver, the ordinary prototype
walk and the read and definition at its end. It requires the indicated
chain, effect-free misses and agreement between the runtime's methods
and the namespace model at the states they actually reach. With a
setter on the base, `super_setter` goes directly to a call with `ns`
as receiver. Even an uninitialized export leaves this path open.

The [fixture](../../scripts/ecma-import/namespaces-cases.js) imports
its own namespace. A fresh module instance per action observes an
uninitialized binding, `-0`, `+0`, `NaN` or `undefined`. The [model](../../examples/javascript/namespace_trial.hthr)
starts from the corresponding binding table. It checks creation, reuse
and the self-reference. The fixture supplies the timing of initialization,
the constructor setup and the effects of the logging setter.

A second family of fixtures tries string literal export names in both
declaration orders. For `export { x as "2", x as "10" }` the namespace
must list `"10"`, then `"2"`, then `Symbol.toStringTag`. This follows
from the UTF-16 order of the **strings**. The model starts from distinct
resolvable names. `certify_keys` checks a permutation and adjacent
comparisons. `order_independent` proves the result for every permutation,
including names with a common prefix or a surrogate pair.

| Engine | Matches | Set on namespace | Ordinary receiver or super | Definitions | Key order |
|---|---:|---:|---:|---:|---:|
| Node 24.22.3 | 504/543 | 8 | 17 | 0 | 14 |
| Node 26.15.1 | 512/543 | 0 | 17 | 0 | 14 |
| QuickJS 2025-04-26 | 432/514 | 9 | 17 | 56 | unsupported |
| QuickJS 2026-06-04 | 455/543 | 9 | 9 | 56 | 14 |
| SpiderMonkey 128.14.0 | 543/543 | 0 | 0 | 0 | 0 |
| Chromium 156.0.8078.79 | 529/543 | 0 | 0 | 0 | 14 |
| Firefox 153.5.1 | 543/543 | 0 | 0 | 0 | 0 |

The last four columns count differences. QuickJS 2025 rejected all
29 quoted-name modules, including the one-name control. The two QuickJS
versions disagreed on all 42 attempts to define `x` before initialization
and on 14 attempts to define the self-reference. The [comparison](../../scripts/ecma-import/compare-namespaces.py)
checks an equality for every prediction and an inequality for every
distinct alternative, including 96 in this run. It exits unsuccessfully
on differences. Use `--details` for each input.

```sh
scripts/ecma-import/compare-namespaces.py --engine node --replay
scripts/ecma-import/shell_tests.py target/ecma/test262 --group namespaces --engine node
```

The second command takes a [pinned Test262 checkout](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7).
It preserves the entry module's filename so that self-imports see the
same instance. Both Node versions and the older QuickJS passed 37 of
38 tests. Each threw `TypeError` where
[`super-access-to-tdz-binding.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/module-code/namespace/internals/super-access-to-tdz-binding.js)
requires `ReferenceError`. The newer QuickJS and SpiderMonkey passed all
38. The optional `--test262` argument to the comparison runs this group
on each selected shell.

### Can resolution find a name missing from the list?

**No.** Suppose `a.mjs` and `b.mjs` both export a different binding
called `x`. Consider this third module.

```js
export * from "./a.mjs"
export * from "./b.mjs"
```

`GetExportedNames` lists `x` once. `ResolveExport` returns
`~ambiguous~`, so `x` is absent from the namespace. This is why the
list provides candidates. Even an explicit indirect export may point
at a missing binding before linking.

- [`enumeration_order` and `enumeration_unique`](../../examples/javascript/module_inherited.hthr)
  prove the list starts with local names followed by explicit indirect
  names, in order. Each star contributes only fresh names other than
  `default`. Distinct explicit names at the starting module suffice for
  a duplicate-free result. A synthetic module returns its declared list.
- [`names_self_star`](../../examples/javascript/module_name_paths.hthr)
  shows what happens when a module exports everything from itself.
  The recursive call contributes nothing. The module keeps its explicit
  names and appears just once in the visited list.
- [`enumeration_terminates`](../../examples/javascript/module_name_bound.hthr)
  counts module identities. It needs loaded targets only for stars.
  [One finite traversal proof](../../examples/javascript/module_visits.hthr)
  also covers resolution, where the items are pairs of module and name.
  In each case increasing a sufficient limit preserves both the answer
  and the order of visits.

The harder direction is [`answer_is_listed`](../../examples/javascript/module_unlisted.hthr).
Any search that returns a binding **or reports ambiguity** must have
asked for a name in the completed list. The two traversals may have
different depths. The resolver can even start with a nonempty path.

Why does sharing a list across siblings work? A repeat can report an
empty list for a module that exports `x`. Instead of reasoning from
that empty list, [`recorded_depth`](../../examples/javascript/module_absence.hthr)
collects evidence about the **whole** visit list. For an omitted
non-default key, every newly visited source module lacks an explicit
entry. Its star targets are visited too or are synthetic modules that
lack the key. The resolver can only follow more such edges. For
`default` the proof needs only the starting module. Missing records
and the depth limit stay outside the specification answers.

```sh
scripts/ecma-import/translate.py --uses GetExportedNames
scripts/ecma-import/translate.py --show SourceTextModuleRecord.GetExportedNames
scripts/capped target/release/heather check examples/javascript/module_unlisted.hthr
```

### Can a module re-export a name from itself?

This file can export `x`. Resolving it visits the same module twice.

```js
// self.mjs
export { y as x } from "./self.mjs"
const local = 42
export { local as y }
```

[`self_rename`](../../examples/javascript/module_paths.hthr) proves this
for any two unequal export names and any local key. The visited list
contains **pairs of module and name**. The second visit asks for `y`,
so the answer points to `local`. Changing the first line to
`export { x } from "./self.mjs"` repeats the pair. `self_cycle` proves
the recursive search then returns `null`. Reporting a syntax error when
linking that indirect export is a separate step.

The [two methods](../../examples/javascript/module_resolution.hthr)
run on [module records](../../examples/javascript/module_graph.hthr).
The host supplies the identities and the loaded requests. A source text
module checks the visited list, tries local and indirect exports, rules
out an inherited `default` and then scans star exports. Each recursive
call hands its updated list to the next search, including the next
sibling. A synthetic module checks its own export names and leaves the
list alone. The model distinguishes a missing record or failed lookup
assertion (`InvalidGraph`) and a recursion limit (`NoDepth`) from all
three answers in the specification.

**A finite loaded graph gives a sufficient limit.** In
[`LoadedGraph`](../../examples/javascript/module_inventory.hthr) each
listed module is available. Each indirect or star export request has
exactly one loaded match and the target is also listed. Count the initial
name and every string import name in the indirect entries. Multiply that
count by the length of the module list. This counts a list of possible
queries, with duplicates allowed.

* A star call retains the name. An indirect call uses one of the counted
  strings or returns a namespace binding immediately.
* A fresh source text call removes its pair from the
  [remaining queries](../../examples/javascript/module_frontier.hthr)
  before recurring. Earlier visits survive even if a sibling discovers
  more pairs. Synthetic modules and repeat visits need no recursive call.
* [`bounded`](../../examples/javascript/module_bound.hthr) proves that
  the answer and final visited list stabilize. `terminates` rules out both
  failure cases for a starting module in the list. `list_independent`
  lets two callers use different closed lists of module identities.

**Two star paths can agree even through different modules.** For two
successful calls, [`diamond`](../../examples/javascript/module_star.hthr)
proves that the answer is unique exactly when the target module and
binding name agree. Two separate cells holding `42` still conflict.
`revisit_leaf` covers a second path that reaches an already visited
pair and contributes no answer. The [combination of answers](../../examples/javascript/module_conflicts.hthr)
is associative, commutative and idempotent. This result concerns the
answers being combined. Reordering the search can change which pairs
are visited before a conflict.

[`owner_of_resolution`](../../examples/javascript/module_origin.hthr)
traces each successful string binding to a local export's key or a
synthetic export name. If the instantiated environments give those keys
direct cells, [`resolve_and_read`](../../examples/javascript/module_direct.hthr)
proves that installing the import makes an alias and that every later
read needs at most one link. This assumption about the environments
still needs to follow from module initialization. A namespace result
has a separate tag and uses [namespace creation](#which-names-does-a-namespace-expose).

```sh
scripts/ecma-import/translate.py --uses ResolveExport
scripts/ecma-import/translate.py --show SourceTextModuleRecord.ResolveExport
scripts/capped target/release/heather check --root examples/javascript examples/javascript/module_inventory.hthr
```

### When do two module requests name the same dependency?

A request contains a specifier and a list of key-value pairs. Both the
keys and the values are Strings. The chosen Module Record belongs to
a particular referrer's list of *loaded* requests. The host can load
a different module for the same request from a different referrer.

[`ModuleRequestsEqual`](../../examples/javascript/module_requests.hthr)
checks the specifier and the number of attributes. Then it checks
whether **each pair on the left occurs on the right**. A successful
search doesn't consume the pair. Here's what follows from that detail.

| Left attributes | Right attributes | Left matches right | Right matches left |
| --- | --- | --- | --- |
| `[a, b]` | `[b, a]` | yes | yes |
| `[a]` | `[b]` | no | no |
| `[a, a]` | `[a, b]` | yes | no |

Here `a` and `b` are different pairs and the specifiers agree. The
last row is a counterexample on malformed records. JavaScript rejects
a repeated key in a `with` clause as an early error. The
[proof](../../examples/javascript/module_match.hthr) separates
the exact test from the uniqueness condition.

* `match_iff` gives the three necessary and sufficient conditions
  for any lists. `duplicate_pair` proves the last row.
* `permutation` needs distinct pairs on the left alone. The length
  check and inclusion force a permutation of the entire right side.
  `unique_keys` specializes this result to requests with unique keys.
* `reorder` proves that permuting the query preserves both success and
  failure for every loaded request, even without uniqueness.

[`GetImportedModule`](../../examples/javascript/module_loaded.hthr)
searches the referrer's list with the loaded record on the **left**.
The `exactly_one` theorem characterizes its success. Zero or multiple
matches violate the successful-loading assertion. Even two identical
copies of a single loaded record give `None`. The `shuffled` theorem
proves invariance of each successful result under reordering the list
of loaded modules. `identifies` recovers an actual record with the
selected module identity and equivalent attributes.

#### Trace a request

```sh
scripts/ecma-import/translate.py --show ModuleRequestRecords
scripts/ecma-import/translate.py --show GetImportedModule
scripts/ecma-import/translate.py --uses ModuleRequestsEqual
scripts/capped target/release/heather check --root examples/javascript examples/javascript/module_loaded.hthr
```

The [record reader](../../scripts/ecma-import/module_schema.py)
checks ten fields from four tables. The `module_requests` section of
`--source-map` includes a line in the excerpt, the matching line in
the full source and the generated member for each field. The draft
pin uses `~namespace~` in the ImportEntry table where the releases
use `~namespace-object~`. Both become `NamespaceImport`. The
[step reader](../../scripts/ecma-import/request_model.py) tracks
local names through the loops, checks the declared variable of the
filter and translates the four Boolean exits. `ImportedLocalNames`
preserves order and duplicates. It takes the local name even if the
import uses an alias.

### How many links can an import read follow?

Even if two modules import each other, a single valid import read
needs **at most one recursive call** to `GetBindingValue`. The key is
step 2 of [`CreateImportBinding`](https://github.com/tc39/ecma262/blob/0248456c758431e4bb8e5d26333ff1865123c9cd/spec.html#L11398-L11401).
When the target module has an environment, the target name must have
a *direct* binding there. The name can differ from the local alias.

The [generated methods](../../examples/javascript/module_bindings.hthr)
store a module identity and target name. The
[input types](../../examples/javascript/module_record_inputs.hthr)
separate these initialized immutable links from local cells. A recursive
call consumes one unit of depth. `SuspendedRead` reports insufficient
depth and `Outside` reports an invalid invocation, such as a missing
local name. Neither outcome is a JavaScript exception.

[`import_terminates`](../../examples/javascript/module_read.hthr)
takes the instantiation assertion as a proof over all allowed future
tables. For every such table, every positive depth returns the same
answer. `need_one` shows why depth zero can fail even in the simplest
linked pair. [Installing an import](../../examples/javascript/module_attach.hthr)
in a different record preserves the exporter's table entry. The
[store](../../examples/javascript/module_live.hthr) uses separate
identities for modules and their records.

| Target at read time | Reading the import | Assigning to the import |
| --- | --- | --- |
| Environment still empty | `ReferenceError` | `TypeError` |
| Uninitialized direct cell | `ReferenceError` | `TypeError` |
| Cell containing `undefined` | `undefined` | `TypeError` |
| Cell containing `v` | `v` | `TypeError` |

[`read_and_write`](../../examples/javascript/module_import.hthr)
proves resolution can succeed even in the first row. Both errors
include the allocator's returned object and state. The write rule
treats the import as an initialized immutable binding. The module
is strict. No access to the target cell is necessary for the failure.
[`live_import`](../../examples/javascript/module_update.hthr) keeps
a single resolved reference across a write through a mutable export
and observes the new value on the next read. The two writes in that
theorem are alternatives starting in the same state.

```sh
scripts/ecma-import/translate.py --show CreateImportBinding
scripts/ecma-import/translate.py --show ModuleEnvironmentRecord.GetBindingValue
scripts/ecma-import/translate.py --uses GetBindingValue
scripts/capped target/release/heather check --root examples/javascript examples/javascript/module_attach.hthr
scripts/capped target/release/heather check --root examples/javascript examples/javascript/module_consumer.hthr
```

The [step reader](../../scripts/ecma-import/module_model.py) accepts
all three placements of the call annotation in our pins. In 2025 it
covers just the method name and receiver. In 2026 it also includes the
arguments. In the draft the annotation is absent. The [tree reader](../../scripts/ecma-import/module_tree.py)
checks the 2026 recursion, including the module field, the guard
against `~empty~`, the target name, the strict flag and the `?` marker.
Four unparsed fragments of the read and two of creation have exact
prose checks. The 15 steps also cover `HasThisBinding` and
`GetThisBinding`. A module supplies `this` with the value `undefined`.

### What if the binding disappears?

```js
function f() {
  var x = 0;
  var scope = {x: 1};
  with (scope) {
    x = (delete scope.x, 2);
  }
  return [x, scope.x];
}
```

The specified result in this non-strict script is `[0, 2]`. Looking up
`x` again after the deletion would give `[2, undefined]`. You can follow
the three decisions in the [generated rules](../../examples/javascript/bindings.hthr).

1. `GetIdentifierReference` stops at the first environment whose
   `HasBinding` returns true. For an object, `HasProperty` sees inherited
   properties without reading them. In a `with` environment the subsequent
   `Symbol.unscopables` check can still hide a name or run user code.
2. The assignment keeps that environment and name across its right
   operand. The [proofs](../../examples/javascript/binding_laws.hthr)
   `bound` and `bound_logical` quantify over arbitrary intervening effects,
   including the addition of a nearer binding. They also preserve the name
   passed to an anonymous definition.
3. `SetMutableBinding` checks the property again. If it is absent along
   the entire prototype chain, `deleted_binding` proves the result. A
   sloppy assignment recreates the property on the same extensible object.
   A non-extensible object stays unchanged and the expression still returns
   the right value. A strict assignment throws a ReferenceError. The latter
   case can arise inside a strict function defined within `with`.

Run `scripts/ecma-import/translate.py --show SetMutableBinding`. There
are several methods with this name in the standard. Both readers check
the receiver type and bind its name independently of the parameters.
The proof starts with the result of name resolution and the state reached
by the right operand. We supply the chain explicitly. The [shell
comparisons](javascript-assignments.md#which-binding-receives-the-write)
include traces of these decisions and the corresponding Test262 scripts.

### What survives deletion?

`delete obj.x` can return `true` even when `"x" in obj` remains true.
For example, suppose the prototype has a non-configurable getter and
the child has a configurable data property with the same name. Removing
the child's property reveals that getter. A second deletion succeeds too.
Neither deletion calls the getter. A later read invokes it with the child
as its receiver.

The [ordinary object proofs](../../examples/javascript/ordinary_delete_laws.hthr)
cover arbitrary finite prototype paths. `delete_own` describes the status
and the complete resulting heap. `delete_twice` proves idempotence, including
the refusal case. After success, `delete_reveals` and `has_after_delete`
reduce lookup to a search of the original ancestors. To see why, each
parent's own path is strictly shorter than its child's. The deleted cell
can never appear on the ancestor path. `read_after_delete` tells us which
receiver and heap the exposed getter sees.

The [operator proofs](../../examples/javascript/delete_laws.hthr) start
after early errors. `DeleteTarget` has no private names or strict identifier
targets. Its embeddings for identifiers and computed members preserve
the result and final state of ordinary target evaluation. A `super` member
can still reach evaluation. Its deletion throws a ReferenceError before
ToObject or key conversion. In `delete null[key()]`, the call to `key`
can throw first. If it succeeds, the null base throws a TypeError before
any conversion of that result. A refused property deletion returns `false`
in sloppy code and throws a TypeError in strict code, preserving all prior
effects. `delete x` on a resolved name delegates directly to the chosen
environment, without reading `x`.

Run `scripts/ecma-import/translate.py --show delete` to see the steps.
The input for `[[Delete]]` is a typed action, so an exotic object can
throw or run user code. `ObjectHeap::delete` instantiates that action with
the generated `OrdinaryDelete` and a single-cell heap edit. `delete_at`
uses the heap after the conversion hook. `delete_nullish` proves that on
either nullish base the key is read but never converted. This produces
[a difference even on a shell that passed the pinned Test262 group](javascript-assignments.md#can-converting-the-key-change-the-error).

### When does super choose its prototype?

Consider `super[index()] ??= rhs()`. A method can be invoked with a
receiver different from the object where it was defined. The latter
is the *home object*. The [generated super operations](../../examples/javascript/super_access.hthr)
keep the two distinct.

| Stage | Choice made here | What can still change |
|---|---|---|
| Read `this` | Receiver | An uninitialized binding throws before the index runs |
| Evaluate and read `index()` | Raw property name | This code may change the home object's prototype |
| Make the reference | Lookup base, which is the prototype at this moment | Converting the key may change that prototype again |
| GetValue | String or Symbol key | The getter and `rhs()` can change the heap |
| PutValue, if reached | Reuse base, key and receiver | The current property on the saved base can be different |

[`SuperContext::logical_at`](../../examples/javascript/super_laws.hthr)
proves precisely that schedule for all three logical assignments under
arbitrary effects, given a successful index read and an object base.
`read_at` and `assign_at` cover a read and simple assignment. The latter
resolves the key **after** the RHS but still saves the base **before** it.

`MethodScope::base_cases` proves that any property of `null` and of all
objects holds of the chosen base. The selected method has a home even
when `this` is still uninitialized. If the index read succeeds and the
prototype is now `null`, `read_null` and `logical_null` prove that a
TypeError occurs without converting the key or evaluating a right
operand. By `assign_null`, simple assignment still evaluates its right
operand. A throw there takes precedence over the TypeError.

`delete_computed` proves a different schedule for `delete super[index()]`.
It propagates an abrupt `this` or index read and otherwise throws a
ReferenceError before conversion. The two failing Test262 deletion cases
[exercise different steps](javascript-assignments.md#deleting-a-property-or-a-binding).

The [environment loop](../../examples/javascript/bindings.hthr) is the
first translation of `Repeat` in this selection. We give `GetThisEnvironment`
a finite path and evidence that its last record has a `this` binding.
Traversing the list makes the non-null outer environment assertion
explicit. `ThisPath::binds` proves the selected record passes the test
and `skip` permits any prefix that lacks such bindings. A
[method scope](../../examples/javascript/super_scope.hthr) retains the
function records on this path and requires the selected one to bind
`super`. A lexical arrow function cannot supply it. An ordinary home
object has a total prototype read, so `! GetPrototypeOf` needs no
exception handler. The caller supplies the surrounding execution context
and strictness. The separate construct call `super()` is outside this
translation.

Trace a rule with `scripts/ecma-import/translate.py --show 'super[]'`
or `--show GetThisEnvironment`. The [moving prototype experiment](javascript-assignments.md#which-prototype-receives-the-write)
checks that schedule against four shells. Even the inputs for which
none of them agree have a checked model trace.

## Proving a law once

The [operator proofs](../../examples/javascript/operators.hthr) compare
`run(s)` on both sides. That compares the result **and** the final state,
pointwise. A state can include an event log, so changing the order of
observable reads can invalidate a law.

- `ShortCircuit::step` describes all three operators by the decision to keep
  the left value. `assoc` then proves that a chain of the same operator can
  be regrouped. `same_rights` gives the general criterion behind the
  `||` and `??` rewrite.
- `Host::truth_table` classifies every value by tag. `double_not` reads
  once. `same_arms` shows why `c ? e : e` can become `(c, e)`. Dropping
  `c` altogether can lose an exception. `discard_comma` and `not_strict_eq`
  account for `void` and `!(x === y)`.
- [`Value::object_is_iff`](../../examples/javascript/equality.hthr)
  turns `Object.is(x, y)` into Heather equality, suitable for rewriting.
  `strict_self` identifies NaN as the sole failure of `x === x` for a
  fixed value. `strict_keys` connects `===` with `SameValueZero`. The two
  tests differ precisely when both arguments are NaN.
  `keys_iff` turns `SameValueZero` into equality after key
  normalization. `strict_iff` gives the same criterion for `===` with one
  more premise, that the left value is not NaN. `canonical_idempotent`
  shows a second pass has no effect.
- [`Calls::same_key_iff`](javascript-loose.md#what-comparisons-can-distinguish)
  characterizes key equality by agreement in every strict and loose
  comparison, including the state after a throwing conversion. Two
  strict probes suffice to distinguish any pair of different keys.
- [`Calls::probes_iff`](javascript-order.md#can-any-comparison-distinguish-two-primitives)
  classifies which primitives are interchangeable in all relational
  comparisons. Three right operands suffice when one can depend on
  the first candidate. Every fixed finite list fails for some pair.

### When does `x !== x` detect NaN?

The specification reads the operands from left to right and then passes
their values to `IsStrictlyEqual` in **reverse** order. The importer keeps
both orders. `strict_symm` and `strict_trans` follow from `strict_iff`.
Using symmetry, `Operand::strict_eq_of_reads` gives the answer in the
order familiar to callers, while threading the state through both reads.

`Operand::nan_test` proves that `x !== x` detects NaN if both reads
succeed with the same value. The state may change each time. To see why
that premise matters, consider

```js
let flag = false;
const obj = { get x() { flag = !flag; return !flag; } };
obj.x !== obj.x  // true, from false !== true
```

The [toggling getter](../../examples/javascript/examples.hthr) returns
the old flag and flips it. `Probe::toggle_twice` proves the comparison
is true and the final state equals the starting state for **either**
initial flag.

These laws apply after the corresponding productions have been chosen.
An unrestricted textual substitution also has to preserve parsing, early
errors and context. For example, mixing `??` with `&&` or `||` can require
parentheses.

## Correcting a rule without forking the model

Keep the upstream text intact. If a translation is wrong, fix the
translation rule and test every use of it. If the specification permits a
host choice, expose the choice to clients. For an actual error in a
particular edition, keep a regression theorem and a small, reviewed edit
in `CORRECTIONS`. This release needs [two such edits](javascript-loose.md).
Steps 9 and 10 of `IsLooselyEqual` assert normal completion even when
the other operand is an object whose conversion throws. Both edits are
from [TC39 #4067](https://github.com/tc39/ecma262/pull/4067).
The [two translations and a proof](javascript-loose.md#checking-the-recursive-equations)
check the optimization against the recursive equations. With even one
throwing object conversion, those equations have a solution exactly
when both edits are in place.

[The regression test](../../scripts/ecma-import/test.py) exercises the
whole process on a synthetic error. It changes `null` to `+0` in step 3
of `??`. The new program and its generated traversal still check together.
The independent proof that zero suppresses a throwing right operand
fails. A `Correction` names the clause, the
production and one exact before-and-after step. The test puts `null`
back and checks the same proof, unchanged.

The [draft resource reader](javascript-disposal.md#following-and-correcting-a-draft-step)
uses the same correction format. It has a separate list of edits for its
own revision and links each step to the excerpt, full draft and generated
function. Its regression changes the fallback symbol in `GetDisposeMethod`.

A [conversion table](../../scripts/ecma-import/bigint_model.py) can
have its own numbered steps. In `ToBigInt`, path `2.6.1` identifies
the first step in the String row, which is row six of the table used
in step two. The call to `StringToBigInt` uses both the primitive result
from step one and the row's type as evidence. A numbered correction
uses that path. A single-line result uses `row="Symbol"` or another
type name to distinguish several identical throw instructions. The
reader checks coverage of the seven primitive types and rejects
duplicate or unexpected rows. Both kinds of corrections appear in
the source map and the `--show` trace.

The importer matches each edit against the original steps, including
indentation. It requires a reason, rejects stale, ambiguous or conflicting
edits, and parses the replacement with the ordinary reader. Generated
comments record the reason. In particular the test correction fails on
the actual edition. Use `--show` to see the original and changed steps
with the reason. For a real change, cite the erratum or upstream issue
in the reason. Drop the edit when upgrading to a fixed revision and keep
the theorem.

When identical lines repeat, add `path=(5, 2)` to the correction. This
selects the second child of the fifth source step, before splitting
inline conditionals. For instance, `SameValueNonNumber` has identical
`Return *false*.` steps at 4.2 and 5.2. The importer requires the exact
text **and** the address, rejects two edits of the same occurrence and
reports each reason beside the corresponding original step. The address
alone can never authorize an edit.

### Reviewing proposed edits

The [private element experiment](javascript-private.md#what-would-change-under-the-stage-3-proposal)
adds an alternative set of rules from a Stage 3 proposal. Run
`scripts/ecma-import/nonextensible.py --edits` to see the deletions
and insertions next to their generated definitions. Its separate
namespace lets a theorem quantify over both versions at once. The
819-rule count covers the released algorithms only.

The [first async suspension](javascript-disposal.md#what-does-the-first-await-send-back)
needs a change to a parameter type as well as a numbered step. The
draft reader keeps both versions in the same Heather namespace.
Run `scripts/ecma-import/async_context.py --amended --show Await` to
see exactly which transfer changes. The `--source-map` view includes
the original signature and the proposed type of `RunCallerContext`.

The same [module exit translation](javascript-disposal.md#which-corrections-does-an-empty-resource-need)
runs with both protocols. It reads the draft and applies the exact
`spec.html` change from [#4007](https://github.com/tc39/ecma262/pull/4007)
for comparison. Run `scripts/ecma-import/module_exit.py --proposal --show ExecuteModule`
to locate the extra call. The pull request was closed without merging.

### Reviewing another edition

To test a candidate before changing the pin, run

```sh
scripts/ecma-import/review.py /path/to/candidate/spec.html --diff --replay
```

The [review tool](../../scripts/ecma-import/review.py) shows changes in
the selected clauses, including notes and excluded productions.
It leaves the release files untouched. It writes each candidate body
under a fresh name in `target/ecma/review.hthr` and asks Heather to prove
agreement with the release. Calls refer to the same released operations
on each side. Each translated operation has its own comparison.
Usually the two functions are equal by reduction. A failed proof is a
prompt to investigate. Equivalent algorithms can use different control
flow.

With `--replay` both Rust kernels also check `target/ecma/review.k1`
at their default limits. The [proof generator](../../scripts/ecma-import/proof_groups.py)
for arrays, enumeration, proxy keys, typed array creation and descriptor
reads compares every helper as a function. It then rewrites the caller
using those equalities. The candidate still calls its own helpers,
including repeated calls and calls under a bind. This keeps the proof
about the entire computation while avoiding repeated reduction of the
same dependency. Changing the test for a non-configurable proxy key
breaks the comparison at `classify`.

Comparing the selected clauses caught several changes in [a later draft](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html).
Of 467 shared clauses, 330 changed. Several variables were renamed,
including the parameter of `ToBoolean`. In `CreateListFromArrayLike`,
`~all~` became `~any~`. The heading determines the accepted spelling
in the body. The comparison checks the default and the mode that
requires property keys independently. `SameValueNonNumber` split its
Boolean test into two cases. The reader verifies that exactly the two
equal pairs return true before translating this table to Boolean equality.
The reader accepts `[[Getter]]` and `[[Setter]]` as the new spellings of
the accessor fields. For private elements these names must agree with
the field table of that edition. The draft already uses both corrected
steps of loose equality and folds the finiteness check into the mixed
numeric guard. Of the 816 surviving rules, 805 agreed directly, including the additional
definitions for loop iteration, hint strings and the pure part of
`ToString`. Changing `null` to `+0` in the test above breaks the
agreement proof for `??`.

The comparison of `ParseModule` covers the shared code-point sequence
input. The draft also accepts a String and uses one namespace marker
in both record types. The entry reader checks that marker in each
construction and compares the expansions of the optional comma in
`NamedImports` and `NamedExports`. Nine comparisons have restrictions in total.

The draft moves the context switch of `GeneratorResume` and
`GeneratorResumeAbrupt` into `RunSuspendedContext`. The
[reader](../../scripts/ecma-import/generator_resume.py) checks the
helper on the candidate text before inlining it in both cases. The
[yield reader](../../scripts/ecma-import/generator_yield.py) checks
`RunCallerContext` at the reverse boundary as well. The
[`GeneratorStart` reader](../../scripts/ecma-import/generator_start.py)
checks the explicit transfer to the restored caller in the draft. An
equation for the transition is lifted through receiver validation.
This avoids unfolding the entire heap interpreter under both branches.

The draft narrows the callee of `CreateMappedArgumentsObject` to an
ECMAScript function object. The comparison uses the same callee in that
domain and checks the field spellings against each edition's own table.
The unmapped algorithm still agrees directly.

The [declaration comparison](#when-can-a-declaration-read-its-neighbour)
follows five shared rules into the new operation. The bare and initialized
identifier comparisons ignore a token discarded by the caller. The latter
also needs normal initialization on each reached write. All seven draft
rules, including both new wrappers, have separate equations.

The draft inserts a step in `NewDeclarativeEnvironment`. The
[comparison](../../scripts/ecma-import/declarative.py) requires the same
empty binding map and outer handle, plus an empty `[[DisposableResourceStack]]`.
The proof works for every element type. The draft's
[block comparison](javascript-disposal.md#when-does-a-block-restore-its-caller)
agrees for shared bodies leaving this stack empty at exit. An asynchronous
registration of `null` suffices to observe a pause. The separate [disposal loop](javascript-disposal.md)
checks the draft's record table and all 33 steps of `DisposeResources`.
It proves reverse call order and [when an await is required](javascript-disposal.md#a-throw-before-await).
[Registration](javascript-disposal.md#how-does-a-method-get-onto-the-stack)
connects the stack to `GetMethod`. A fallback to a synchronous method
always contributes a method-result await, even when that method throws.
The [engine comparison](javascript-disposal.md#checking-whole-traces)
checks registration, method calls and the final exception chain on 315
inputs. A [second comparison](javascript-disposal.md#what-does-the-closure-see-after-cleanup)
runs 74 more with live bindings. It checks the values seen by the getter,
the methods, the caller and a closure that escaped the block.
`compose_tests` lifts tests of individual synchronous registrations
to a theorem about an arbitrary mixed stack.
[Reading the final heap](javascript-disposal.md#which-order-do-the-errors-come-back-in)
recovers the errors of a sequence of throwing callbacks in registration
order, even though the callbacks ran in reverse. The
[Test262 checks](javascript-disposal.md#test262-checks) also exercise
module evaluation, including an exported resource.

The `[[HomeObject]]` row in the draft's function slot table permits
`undefined`. Both editions of `OrdinaryFunctionCreate` set it to that
value. The [comparison](../../scripts/ecma-import/closure_model.py)
proves agreement on the created object and the difference between
the two listed types at that object.

For `BlockDeclarationInstantiation` the draft calls `InstantiateFunctionDeclaration`.
The [comparison](../../scripts/ecma-import/block_model.py) assumes the
same object creation action at this boundary. It checks that both versions
pass the declaring node, current lexical environment and private environment
to it, and use the returned objects in the same order.
The [declaration grammar](../../scripts/ecma-import/instantiation_grammar.py)
checks all five new operation names against links to the former clause
IDs. The review displays the original differences and then compares all
twelve bodies on the shared declaration trees.

All 147 scope rules agree on the shared projection. The draft shortens
some local names for declarations. Its extra `Using` and `Pattern`
flags and lookahead change which loops and exports parse. The scope
comparison checks the changed productions separately and takes already
parsed trees as inputs.

The [binding comparison](../../scripts/ecma-import/bound_draft.py)
checks the draft's new flags and the changed placement of two optional
commas. It identifies common cases by the concrete grammar, since an
alternative can change index. It checks six additional alternatives for
`using` and `await using`. Their names come from the binding list or
the single for-loop binding. The separate `IsConstantDeclaration` group
must classify both new declarations as constant. Dropping either group
or changing either result fails the comparison. Both new name lists must
have the same restrictions as the release. The `await using` case must
also retain its cover requirement. The model makes no claim
about resource disposal.

The draft factors most of `ValidateTypedArray` into `ValidateTypedArrayBounds`.
The [constructor comparison](javascript-views.md#where-the-slots-come-from)
checks that the caller forwards both the object and the memory order,
then compares the helper steps with the release.

The two [DataView getters](javascript-views.md) now return positive
zero for an out-of-bounds view. The comparison checks their new bodies
against the separately generated draft definitions and reports both
changes. The 2025 and 2026 bounds checks agree on every witness.
One restricted comparison covers `SetViewValue`. The draft returns
`~unused~` and moves the `undefined` result to the public methods.
The [caller proofs](../../examples/javascript/view_setters.hthr)
preserve the full evaluation of all eleven setters through this change.

Another restricted comparison concerns `SetFunctionName`. For a
[matching choice of internal name](javascript-arrays.md#how-long-can-a-function-name-be),
the two procedures give the same result on the same heap. A second write
to the internal slot must replace the first, or the slot must be absent.
The draft's default corresponds to choosing the prefixed name.

The draft inlines the three single-bit helpers. The [bitwise proof](javascript-bigint.md#how-does-the-specification-extend-the-sign)
compares their truth tables to the new operations in both dispatches,
then shows that the released and draft loops agree at every iteration.

The draft moves six Number conversions and both fixed-width BigInt conversions through
`ToFixedSizeInteger`. The [comparison of the notes](javascript-words.md#what-changed-in-the-draft)
checks the quantifier change proposed in TC39 #4058 and separates the
mathematical argument from the JavaScript input to the caller. The [agreement proof](javascript-bigint.md#two-translations-and-one-draft-change)
also proves the note about preserving the two's-complement representation
for every positive width. The prior edition uses an inline alternative
for both signed conversions.

The draft extracts negative-index handling into `ToAbsoluteIndex`.
The [indexing proof](javascript-indices.md) checks the new helper,
including its use in `String.prototype.at`. The [array proof](javascript-arrays.md)
checks it together with the new clamp in `ToLength` and the call through
`LengthOfArrayLike` in `Array.prototype.at`.

The draft Date method now calls `ValidateStringOption`. The release
does not define it. We keep the [two draft clauses](../../examples/javascript/draft.html)
and their [translation](../../examples/javascript/draft.hthr) separate.
To check them offline, run

```sh
scripts/ecma-import/draft.py
target/release/heather check examples/javascript/draft_laws.hthr
```

With `--source /path/to/draft/spec.html` the [draft importer](../../scripts/ecma-import/draft.py)
also checks the whole-file pin and re-extracts both clauses.
[`Draft::date_agrees`](../../examples/javascript/draft_laws.hthr) proves
the same result and final state for all receivers, hints, and method bodies,
including throws. The key point is that `~reject~` with `~required~`
rejects missing and non-string hints before the call to `ToString`.
The other mode can execute user code. `coerced_out_of_range` proves that
a disallowed result allocates a RangeError **after** that code runs.

The review command reads both the method and its helper from the
candidate when the call is present. It compares the entire helper with
the pinned draft and the method, calling that candidate helper, with
the released method. The tests mutate the allowed strings, the validation
mode and the error class on the coercing path. That last change leaves
the Date call unaffected and still fails the helper comparison.

Going back to [ECMAScript 2025](https://github.com/tc39/ecma262/blob/84b38ad852ff426795fa29cebc06949027336c64/spec.html)
changed 213 of the 466 clauses present in both editions. The two Map
insertion methods, `IteratorCloseAll` and `IsGrowableSharedArrayBuffer`
have no earlier body. The review tool reports their
absence only for this exact digest. The following changes deserve particular care.

- `ToBoolean`, `typeof` and `IsLooselyEqual` refer to replacements in Annex B. The review tool checks
  that the insertion point and the replacement refer to one another
  and that the host condition applies. It translates the linked step
  under the web guard. Omitting the annex is an error.
- `InitializeBoundName` puts the fallback under `Else` in 2025. The
  preceding arm returns. The comparison checks the nesting in that
  edition and proves the same function as the 2026 fallthrough.
- ES2025 omits the `Async` slot of a built-in. The candidate creation
  agrees with the new result after dropping just this field. Its argument
  getter returns the method result directly, which agrees on initialized
  bindings. Its setter agrees after wrapping the successful result with
  `NormalCompletion`. Compare the closure bodies at fixed operations
  separately from the call to create the built-in.
- The 2025 `GetActiveScriptOrModule` combines the missing-context test
  and the successful return. The reader requires both parts, including
  the context variable bound in the preceding step.
- `BlockDeclarationInstantiation` replaces two labeled steps. One tests
  for a prior binding before creation. The other can change initialization
  into assignment. The reader expands both replacements under the host
  condition and retains the original steps as the other branches.
- Both Boolean branches of loose equality need the same two corrections.
  The older text of `!=` writes the negation on one line, as does the
  mixed numeric equality test. Both return values are checked.
- The 2025 `typeof` calls `[[Call]]` an internal slot.
  [TC39 corrected this to “internal method”](https://github.com/tc39/ecma262/commit/3881d95ddf96b719cd9ad9d7d606cb21f17d3f00).
  The comparison applies that one-step correction only for the full
  SHA-256 of the pinned 2025 candidate. It prints the reason and records
  the old and new lines in the comparison file. The same wording on an
  unreviewed candidate stops translation. The 2026 reader requires an
  internal method.
- `??` tests for a nullish value and puts the right operand in the first
  branch. The 2026 rule tests for a non-nullish value and returns the
  left value first. The comparison proves equal runs for arbitrary
  operands and initial states. It splits on the left read and then on
  whether the value is nullish. Both Rust kernels and the checker
  in Lean accepted the original 21 comparisons. The assignment rules
  also agree by reduction.
- `OrdinarySetWithOwnDescriptor` reverses the receiver presence test and
  uses an explicit `Else`. Both spellings produce the same match on an
  optional descriptor. The importer tests also change a setter argument
  to `undefined` and check that Heather rejects the agreement proof.
- `#x in obj` returns true on presence in 2025. In 2026 it returns false
  on absence instead. Reading the polarity and both results gives the
  same match on the optional element. Changing only the last return
  breaks the proof.
- `PrivateSet` tests for a field before checking for a read-only
  method. In 2026 the method test comes first. The reader accepts both
  orders. Neither test can run user code and the two tags are disjoint.
  Changing which exception the method branch throws fails comparison.
- `ToObject` is a table. [The reader](../../scripts/ecma-import/conversions.py)
  checks the argument and result columns, all eight rows, the five wrapper
  constructors and their internal slot names before comparing them with
  the 2026 steps. Row order has no significance.
- `RequireObjectCoercible` returned its argument in 2025. Now it returns
  `~unused~`. The reader checks all eight rows of the earlier table.
  [The comparison](javascript-strings.md#the-changing-receiver-check)
  proves that passing the original argument to the continuation preserves
  both string methods, including effects and exceptions.
- `InitializeInstanceElements` takes only an ECMAScript function object.
  The 2026 edition also accepts a built-in function object. The proof
  compares the two lists projected from the common domain. The review
  reports the narrower signature and checks the types of the slots.
- `=` has a different domain. The 2025 early error rejects non-simple
  targets other than patterns. In 2026 a non-strict call expression can
  have target type `~web-compat~` and fail at runtime. The review tool
  checks the older classification and early-error rule before accepting
  the older body. It generates separate proofs for simple targets and
  patterns.
- The 2025 byte rules have an extra `Otherwise` following a return and
  a different spelling of the same column reference. At step 4.b of
  `NumericToRawBytes` the operation comes from that column. Step 4.c
  omits the normal completion marker. The [edition reader](../../scripts/ecma-import/review.py)
  adds `!` at that exact step on the 2025 pin and prints all three edits.
  The normal completion proof covers the required domain in both editions.
- `IsSharedArrayBuffer` in 2025 returns early for a detached or ordinary
  block. `ArrayBufferByteLength` tests for shared storage and a length
  block inline. Both agree with the 2026 predicates. The five agent
  record lookups in the draft use a new local name.

- For [TypedArrays](javascript-views.md#how-many-whole-elements-fit), the
  2025 byte-length helper returns zero outside the bounds. The 2026
  helper requires an in-bounds witness. Both helpers agree on that
  domain if the two length slots are consistent. The public getters
  agree under the slot condition alone.

- The three [descriptor classifiers](javascript-descriptors.md#reviewing-another-edition)
  in ES2025 also accept an absent descriptor. Each returns false for
  that case. On present records all three agree with the release.

- In the [String iterator](javascript-iterators.md#comparing-the-editions),
  the closure ends with `undefined` in ES2025 and `~unused~` in ES2026.
  On strings, the observed sequence of result objects agrees through
  completion. Conversion agrees for arbitrary receivers before storage
  of the different closures.

The review reports 800 direct comparisons after corrections and fourteen
qualified ones. ES2025 spells out the namespace and string cases when
comparing two star bindings. Its synthetic `ResolveExport` takes only
the name. The comparison supplies that input and preserves the caller's
visited list in the newer interface. Its synthetic `GetExportedNames`
takes no arguments. Both editions return the declared names without
changing that list. One body differs. The earlier
[`ParseModule`](#when-do-two-paths-export-the-same-namespace) keeps an
imported namespace local and initializes an additional `DFSIndex` field.
The review checks both differences.

The result compares **translations**. It cannot validate the translator
or detect a change to the meaning of a term defined elsewhere in the
standard. The review still needs a reader.

To extend the selection or update the edition, work in this order.

1. Review the upstream diff, including surrounding prose, grammar and
   normative options. For a new edition update the commit, full-file hash
   and notices. Add the exact operation header to `HEADERS` or the complete
   production list for a clause to `PRODUCTIONS`.
2. Check the called operations. Add each needed representation, translation
   rule and proof obligation or leave the caller out. The current reader
   has no general dependency resolver. An unfamiliar line in a selected
   body is an error, even if an earlier line appears to make it unreachable.
3. Run `scripts/ecma-import/translate.py --source target/ecma262.html --write`.
   Review the excerpt, algorithms and traversal, then record
   `sha256sum examples/javascript/spec.html`
   in `SNAPSHOT_SHA256`. For a translator-only change use `--write` without
   `--source`. Keep proofs in separate files.
4. Rerun the checks above. Add a client law and an example that would
   distinguish a plausible misreading. Reversing two effectful reads is a
   better test of sequencing than evaluating two constants.

The [memory-model comparison](javascript-buffers.md#can-two-writes-by-one-agent-be-a-race)
checks two prose algorithms separately from this inventory. All three
editions agree. A one-step change in the unmerged ecma262 proposal
[#4021](https://github.com/tc39/ecma262/pull/4021) removes exactly the
ordered conflicts from the race predicate. The proof starts from the
strict partial order required of valid executions.

[Shared allocation](javascript-buffers.md#what-happens-when-the-length-block-cannot-be-allocated)
uses the same edition pins and a separate count. The call checker
requires the published type mismatch at `AllocateSharedArrayBuffer`
step 9.3. It rechecks the caller after applying the unmerged
[#4023](https://github.com/tc39/ecma262/pull/4023) patch in memory.
The proof includes the state presented to the error allocator when
only the data block could be created.

The [single-agent model](javascript-memory.md) checks five more operations
and three validity tests separately. Given a fixed interpretation of a
byte location, any two valid histories with the same events through a
read agree on every source byte. Another proof shows that all prefixes
stay valid. The host supplies an empty order, using the relation named
by merged [#3806](https://github.com/tc39/ecma262/pull/3806).

## How far can the automation go?

The full-file inventory counts 2,218 `emu-alg` blocks after omitting
blocks marked `example`, and 14,170 numbered lines. The selection covers
820 blocks and 3,413 lines. The extra block is inside the String row
of `ToBigInt`. Block, line, production and operation counts
differ. A single line can contain an entire conditional return. These
counts describe the input syntax and say nothing about conformance.

| Leading word after a step annotation | Selected | Full file | What still needs work |
|---|---:|---:|---|
| Let | 1,010 | 4,836 | Type inference for records, closures and more result kinds |
| If | 760 | 2,935 | Generalize the refinements and branch joins |
| Return | 916 | 2,599 | Completion Records, including empty values |
| Set | 167 | 947 | Generalize local updates and Reference Record edits to internal slots |
| Append | 38 | 146 | Model list identity across aliased references |
| Remove | 7 | 32 | Extend own-property removal to list and record operations |
| Store | 1 | 3 | Generalize the checked byte-window update |
| Perform | 135 | 822 | Operations that can call back into user code |
| Assert | 160 | 595 | Derive preconditions and show the undischarged ones at their call sites |
| Else | 86 | 533 | Generalize the branch join from named evaluation |
| Suspend | 2 | 12 | Generalize the generator context stack to nested calls |
| For and Repeat | 67 | 390 | Generalize [the callback loop](javascript-iteration.md) to more loop shapes |

**How much can an existing specification parser do?**
[TC39's workflow for this edition](https://github.com/tc39/ecma262/blob/0248456c758431e4bb8e5d26333ff1865123c9cd/.github/workflows/esmeta-installer/action.yml)
pins [ESMeta 0.7.3](https://github.com/es-meta/esmeta/tree/9066adf1edefd5d7e8dbc6eaa878242bb591cc2b).
On the same source its extractor reported 2,510 complete algorithms out of
2,909, and 22,075 complete steps out of 22,845. It expands syntax-directed
rules and counts internal steps. Those totals use different units from the
source inventory.

The [comparison](../../scripts/ecma-import/compare-esmeta.py) matched
the primary source body for each of our 819 rules. ESMeta 0.7.3
covers 1,360 source calls with structured nodes. Expanding the grammar
alternatives adds 125 comparisons, giving 1,485 across all targets.
The [call reader](../../scripts/ecma-import/call_sites.py) computes these counts
before inserting any recovered calls. It lists the fourteen calls absent
from the invocation trees and checks that grammar alternatives sharing
a body have identical sequences of structured calls.
The [static property reader](../../scripts/ecma-import/prop_tree.py)
checks twenty receivers for fifteen `PropName` rules. It verifies both
targets of each shared rule and the normal completion marker on `ToString`.
The [module entry reader](../../scripts/ecma-import/entry_tree.py)
checks 92 targets for 74 blocks, including the two `ModuleExportName`
positions in a rename and the `this` receiver of `BoundNames` for
default exports. It checks the `WithClause` sorting step as
exact prose. The caller of `ModuleRequestsEqual` supplies the later
request first.
The [module reader](../../scripts/ecma-import/parse_module_tree.py)
checks the record construction and the search by local name. ESMeta
keeps that search as prose and structures all six calls.
The [namespace method reader](../../scripts/ecma-import/namespace_access_tree.py)
checks 13 trees. ESMeta supplies `this` for the four methods whose
headers omit the receiver variable. The two versions of `[[SetPrototypeOf]]`
call the same operation. A namespace can assert normal completion. The
immutable prototype exotic object passes through any throw from its
own prototype lookup.
The [namespace reader](../../scripts/ecma-import/namespace_tree.py)
checks the two method calls and the cache branch. It also checks the
instructions to install methods, sort the names and create the own
properties as exact prose. Both result signatures use ESMeta's name
for a module namespace exotic object.
The [enumeration reader](../../scripts/ecma-import/module_names_tree.py)
checks the order of the three loops, both calls and three assertions
that ESMeta keeps as prose.
The [export reader](../../scripts/ecma-import/resolve_tree.py) checks
both `ResolveExport` trees, including the four calls and the six source
text assertions that ESMeta represents as prose.
The [request reader](../../scripts/ecma-import/request_tree.py) checks
the search in `GetImportedModule` and its assertion as prose. The
call to `ModuleRequestsEqual` is inside the search. All nine steps
of the comparison itself have structured nodes.
The [binding reader](../../scripts/ecma-import/binding_access_tree.py) checks
the entire `IsStrict` step in `ResolveBinding` as prose. It compares the
order of both calls while counting only `GetIdentifierReference` as
structured. ESMeta omits the table referenced
by `ToBigInt`, so the call to `StringToBigInt` comes from ecmarkup alone.
The [bitwise reader](../../scripts/ecma-import/bitwise_tree.py)
requires exact prose for the loop guard and three single-bit calls
at their original positions in the tree. The ecmarkup reader checks
their arguments separately.
The [buffer reader](../../scripts/ecma-import/buffer_tree.py)
checks three more calls in prose, two `AgentSignifier` lookups and the
`IsBigIntElementType` assertion. It compares all 60 reconstructed steps
and proves agreement with a second description of the nine operations
by storage kind. The ordered call check counts each lookup once.
The [element reader](../../scripts/ecma-import/element_tree.py) interprets
four JSON decision trees. Two lookups are entirely prose nodes in the
JSON. Only the ecmarkup side reads the constructor table itself.
The [radix reader](../../scripts/ecma-import/radix_tree.py)
follows the recursive call and checks the receiver, the optional argument
and the inclusive bound. Its final positional instruction is prose.
[Digit proofs](javascript-radix.md) discharge that obligation.
The [rounding reader](../../scripts/ecma-import/rounding_tree.py) checks
both zero signs and the open and closed endpoints. It names the six
instructions left in prose and checks the rounding directions against
[a second computation](javascript-rounding.md#two-paths-from-the-source).

The [descriptor classifiers and completion](../../scripts/ecma-import/descriptor_tree.py)
have structured field tests, defaults and assignments. In
[validation](../../scripts/ecma-import/define_tree.py), six steps need
exact prose checks. They are the empty-record test, two kinds of
creation, two replacements and the field loop. The structured guards
include the `SameValue` return for a frozen data property.

The [own-key reader](../../scripts/ecma-import/key_order_tree.py) inspects
ESMeta's `ForEachOwnPropertyKeyStep`. It checks the object, binding,
condition, traversal order and appended key in each loop. The generated
agreement proof compares all three segments in sequence. The bounds on
integer and array indices come separately from [two paragraphs of the
Object type](../../scripts/ecma-import/key_schema.py). These definitions
are outside ESMeta's algorithm trees.

For [the two passes of ObjectDefineProperties](../../scripts/ecma-import/batch_tree.py),
the JSON reader checks the direction and input of each loop, the
first loop's filter and the fields of the appended record. The
second loop must read that record and apply it to the target. The
agreement theorem compares the complete effectful procedure, including
the state at each call. The draft replaces the local `Let` for the
boxed descriptor map by a `Set` on the parameter.

For [public descriptor lookup](../../scripts/ecma-import/display_tree.py),
the ESMeta reader reconstructs both method calls and all six conditional
writes. It checks the exact freshness assertion left as prose and the
reference to `%Object.prototype%`. Each presence test, String key and
source field must agree. The resulting list retains creation order.

The [independent projection of public definitions](../../scripts/ecma-import/write_tree.py)
checks the two caller paths and the order of the tests, reads and
assignments in `ToPropertyDescriptor`. A property name in a String
literal and the attribute written into the record come from different
nodes. The agreement proof compares the read actions first, then their
composition. This avoids unfolding all six calls inside a final test.

For `OrdinaryGetOwnProperty`, ESMeta leaves the existence test and
the selection of the property in prose. The [descriptor reader](../../scripts/ecma-import/typed_key_tree.py)
compares those two lines in place. It checks the empty descriptor,
the two property kinds, and all six paired source and destination
attributes in the tree. [Two equal descriptors](javascript-views.md#what-can-a-descriptor-tell-us-about-deletion)
can yield different deletion results on one object.

The [Reflect tree reader](../../scripts/ecma-import/reflect_tree.py)
checks the presence predicate, its polarity, the effect on the call,
the receiver and the ordered arguments of the selected internal method.

Two pairs of built-ins
have identical bodies. The [receiver reader](../../scripts/ecma-import/receiver_tree.py)
also requires the full method path and signature, including the Symbol
key and the hint parameter. It emits independent Heather equations
for the five slot checks and eight methods on arbitrary receivers.

For six Number conversions the [structured reader](../../scripts/ecma-import/number_width_tree.py)
checks the zero signs, the nonfinite guard, truncation and the identity
of the residue before selecting a word read. The [proof](javascript-words.md#how-do-calls-compose)
retains thrown values and state changes.

For the four BigInt width conversions the [structured reader](../../scripts/ecma-import/width_tree.py)
interprets the modulo and conditional subtraction as fixed-width word
reads. The [bit-vector proof](javascript-bigint.md) checks those reads
against the integer arithmetic generated from ecmarkup.

The [BigInt expression reader](../../scripts/ecma-import/arithmetic_tree.py)
uses explicit integer applications for the five arithmetic trees. Its
equations check variable binding, grouping, signs and operand order
against a separate precedence parser over ecmarkup.

Four more [arithmetic trees](../../scripts/ecma-import/partial_tree.py)
have exceptional exits. The ecmarkup [reader](../../scripts/ecma-import/partial_arithmetic.py)
keeps local bindings. The second reader substitutes expressions at
each use. Both require a nonzero divisor before taking a rational
quotient and a nonnegative exponent before using a natural power.
A failing conjunction establishes neither of these facts on its own.
The contract reader records a throw-only result as `Never`, and
both paths reject a normal return under that signature. Several bodies
just throw a TypeError. The numeric base type and operation name
disambiguate them before signature comparison.

For negative counts the [shift translator](../../scripts/ecma-import/shift_model.py)
uses integer division by a positive power of two. The [tree reader](../../scripts/ecma-import/shift_tree.py)
instead uses arithmetic right shift. The [floor proof](../../examples/javascript/bigint_shift_floor.hthr)
shows that the resulting value lies in the unique Euclidean quotient
interval for both positive and negative inputs. Both readers check
that the sign guard and exponent refer to the same parameter.

The [value reader](../../scripts/ecma-import/value_steps.py)
walks the JSON expressions and conditions directly, retaining the two
signs of zero even though Python compares them equal. All thirteen signatures
and step trees match the ecmarkup reader, down to branch structure,
argument order and line numbers. The two readers share a Heather code
generator. This checks the parsing of those rules, leaving their
translation into Heather for separate review.

In the value and expression rules, five `YetStep` nodes encode the optional web conditions in `ToBoolean`,
`IsLooselyEqual` and `typeof` and the String and Boolean predicates in
`SameValueNonNumber`. A pretty-printer can reproduce text that the parser
didn't understand. The structured reader accepts only the exact reviewed
sentences in their own operations and reports which interpretations it
used. It still walks the parsed block under the web condition. In
`Number::lessThan` an unparsed `YetExpression` asserts that the remaining
values are finite. The [ordering reader](../../scripts/ecma-import/order_tree.py)
checks the exact words, and the translator checks which cases reach it.

The [Unicode reader](../../scripts/ecma-import/unicode_tree.py) reconstructs
surrogate arithmetic, record fields and cursor updates. Eight fragments
are still prose in ESMeta, including three surrogate tests. The reader
requires those exact fragments and descends into the parsed loop under
the unparsed `For each code point` heading. It checks the non-negative
index in `CodePointAt` against the ECMA-262 signature, since ESMeta gives
it the broader type of mathematical value.

The [Number predicate reader](../../scripts/ecma-import/predicate_tree.py)
uses a second route. It evaluates the JSON directly on five disjoint
input classes and keeps the integer symbolic. The generated proof
checks the result against the ecmarkup translation on **every** Value.
This comparison shares the representation of an integer and its range
test, which have [their own proofs](javascript-safe-integers.md).
The [reader for informative notes](../../scripts/ecma-import/safe_notes.py)
translates the rounding claims separately. A change in quantifier can
change a theorem even when the algorithm has no edits. See the
[edition comparison](javascript-safe-integers.md#checking-the-notes-as-claims).

The [signature reader](../../scripts/ecma-import/dependencies.py)
reconstructs the optional suffix of abstract operation parameters
from the tree. It rejects a required parameter after an optional one.
A change to optionality is then visible in the comparison with the
source heading.

The [declarative record comparison](../../scripts/ecma-import/declarative_tree.py)
uses the receiver type and method name to distinguish two identical
`Return *false*.` bodies. It checks the binding lookup and the strict
and initialized fields, both `!` calls and their arguments. Eleven
fragments remain prose. The reader requires their exact text and
position, including the update and its immutable alternative. All eleven
equations replay against the generated definitions.

The [block comparison](../../scripts/ecma-import/block_tree.py) checks
both forward loops, the four kinds of hoistable declaration, seven
normal method calls and five syntax queries. Five fragments remain
unparsed. The reader checks both host guards, the test for an uninitialized
binding and both fallback arms in place. The equations compare the
binding operations and the state passed to the next declaration.

The [function creation tree](../../scripts/ecma-import/closure_tree.py)
has structured nodes for every step. The independent reader checks
the slot table reference, the flag tests and each write to the new
function. The table itself is read from ECMA-262. The active context
search has three unparsed steps and a structured return. The reader
matches the three texts in order and checks which record supplies
the last component.

The [function declaration reader](../../scripts/ecma-import/instantiation_tree.py)
checks 16 runtime targets for 12 blocks, including their parameters and
the order of the environment handles. It matches each source text,
body nonterminal, intrinsic, property descriptor and completion marker.
Each of the four calls shared by a named and an anonymous declaration
gets two proofs. The implicit delegation from `HoistableDeclaration`
comes from the grammar.

The [constructor comparison](../../scripts/ecma-import/promotion_tree.py)
reads the two method definitions, the optional arguments and the
descriptors independently. It checks the unparsed extensibility and
fresh-key assertion on the ECMAScript branch.

All 384 operation step trees matched. Of the 384 normalized signatures,
362 matched. ESMeta 0.7.3 reports an integer result for `ToIntegerOrInfinity`,
omitting the two infinities. Both branches are present in its tree.
It gives a Number for the non-negative integral Number in `ToLength`
and a math value for the non-negative integer in `ToIndex`,
`LengthOfArrayLike`, `TypedArrayElementSize`, `ArrayBufferByteLength`,
`GetViewByteLength`, `TypedArrayLength` and `TypedArrayByteLength`.
Both `IsViewOutOfBounds` and `IsTypedArrayOutOfBounds` also have a
weaker assertion about the cached length in their trees. The
[DataView reader](../../scripts/ecma-import/view_tree.py) checks this
specific discrepancy for both kinds of view and keeps the source requirement.
It verifies the prose lookup of the element width in both byte access
helpers against the typed array table. ESMeta also widens the byte index of `GetRawBytesFromSharedBlock`,
`GetValueFromBuffer` and `SetValueInBuffer`.
For `MakeBasicObject` it reports a List of Strings
where the source requires internal slot names. For `ArrayCreate` it
widens the non-negative integer input to a mathematical value.
For `SetFunctionLength` and `CreateBuiltinFunction`, ESMeta's mathematical
value is broader than the source union of non-negative integers and
positive infinity. Its `NormalCompletion` result concatenates several
type descriptions. The [reader](../../scripts/ecma-import/builtin_tree.py)
checks all three fields of the returned record. It checks the three
unparsed allocation steps of `CreateBuiltinFunction` as prose in order,
then follows that same variable through the structured writes and calls.
The [arguments reader](../../scripts/ecma-import/arguments_tree.py)
checks the simple-parameter assertion as prose, then matches both loop
directions, the nesting of the guards and the private and public
descriptor fields in the trees. Its [method counterpart](../../scripts/ecma-import/arguments_method_tree.py)
checks the copy step and three assertions as prose. It rechecks the
receiver, descriptor identity and sequencing of the calls using the
structured nodes. Seven equations compare the methods with Heather,
separating the changes before and after the ordinary definition.
The [array tree reader](../../scripts/ecma-import/array_tree.py) checks
the copy of the descriptor as one exact line of prose. It accepts a Number
assertion on the old length in the tree. The source reader checks that
it is a non-negative integral Number and the array invariant proves it.
For `BinaryAnd`, `BinaryOr`
and `BinaryXor` it widens both inputs and the output from single digits
to general mathematical values. The model represents the two digits
as Booleans. For `CreateIteratorFromClosure`, ESMeta drops the empty
parameter list from the closure type and reverses the alternatives for
the brand. The signature reader normalizes that union and the three
alternatives in `GetGeneratorKind`. The [tree reader](../../scripts/ecma-import/generator_tree.py)
checks the empty parameter list on the actual closure and requires the
suspension step as exact prose. It also checks the missing Generator
component test and the assertions about the caller after both kinds
of resumption as prose. The two context assertions of `GeneratorYield`
are also checked as prose. In `GeneratorStart` the tree omits the
arity constraint on the closure argument and treats one assertion
about the body's exit as prose. The importer checks the nullary
call, both branches and the exact assertion. The [String iterator comparison](../../scripts/ecma-import/string_iteration_tree.py)
matches the captured variable, loop guard, half-open substring and exact
suspension point in the tree. The comparison reports 22 signature differences
and retains the ECMA-262 domains and results. Use
`--strict-signatures` to reject these differences. The [indexing example](javascript-indices.md) explains
how an infinite input reaches a bounds check.

The [strictness reader](../../scripts/ecma-import/strict_tree.py)
checks four arrow targets from structured trees. ESMeta leaves the
function body test as prose and assumes the directive test in
`ScriptIsStrict` succeeds. This makes a nonempty script like `0;` strict.
[`Strict::disagrees`](../../examples/javascript/strict_assumption.hthr)
characterizes the discrepancy. Both presence cases get separate proofs
against the assumption. The translated ECMAScript test uses the prologue.

The [parameter reader](../../scripts/ecma-import/parameter_tree.py)
checks the static flag, nullary signature, target and child references
of 27 additional trees. Eighteen return a Boolean. For each of the nine
`ExpectedArgumentCount` targets ESMeta reports a general math value.
The source requires a non-negative integer, represented by `ℕ` in the
model. Strict signature checking also rejects that widening.
A single source block handles both empty and rest-only lists. Each
gets its own proof against the corresponding JSON tree.

The [binding reader](../../scripts/ecma-import/bound_tree.py) gives a
separate witness for each of 64 explicit `BoundNames` targets. It checks
child references, concatenation order, optional parts and refinements.
ESMeta leaves the two `export default` membership guards as prose. The
reader checks their exact text and compares a direct membership split
against the generated operation on any list of strings.

The [expression reader](../../scripts/ecma-import/expression_tree.py)
checks 27 `ContainsExpression` targets and both `IsComputedPropertyKey`
targets. The two cases of each optional elision share one source body
but have separate JSON witnesses. The witnesses compare the test and
both returns on arbitrary child answers.

The [declaration reader](../../scripts/ecma-import/constant_tree.py)
checks 16 explicit `IsConstantDeclaration` targets, including the
child of `LexicalDeclaration`. It checks the optional `WithClause`
index before comparing results. The index also records ten implicit
delegations and leaves two export alternatives without a rule.

The [node reader](../../scripts/ecma-import/part_tree.py) checks the six
explicit `DeclarationPart` projections. The remaining production
delegates to `HoistableDeclaration`. Its call has no numbered step.

The [scope reader](../../scripts/ecma-import/scope_tree.py) checks
222 targets. It interprets the JSON references independently, including
the original first and second child positions in a switch. Each
Heather equation specializes the generated step to the optional children
present on that target. ESMeta leaves three `export var` tests as prose.
The reader checks the complete sentence at each exact target and reads
the fallback structurally. Two calls, to `BoundNames` and
`VarScopedDeclarations`, occur in those sentences.

The [identifier reader](../../scripts/ecma-import/identifier_tree.py)
checks 17 explicit targets of `IdentifierCodePoint`, `IdentifierCodePoints`
and `StringValue`. ESMeta leaves two matched characters, two mathematical
values of escapes and the recursive call on the derived name as prose.
The reader requires those five sentences in place and accounts for the
three calls separately. The two structured calls in the `IdentifierName`
case of `StringValue` occur under both alternatives.

The independent call audit compares each [source call](../../scripts/ecma-import/call_sites.py)
to ESMeta in order, visiting a call before its arguments. Reordering two
different calls now fails even when their totals agree. The structured
readers compare the actual arguments and surrounding control flow.

The [object reader](../../scripts/ecma-import/object_tree.py) compares
six more signatures and step trees. ESMeta expands `a property key`
to `a Symbol or a String`. It leaves the assertion of absence in
`OrdinarySetWithOwnDescriptor` and the mutation in `OrdinaryDelete` as
prose. We require the exact sentences in the correct contexts. The first
needs evidence from the earlier lookup. The second names the object and
key for a state update. Dynamic method calls retain the base,
effect annotation, arguments and completion marker.

The [reference reader](../../scripts/ecma-import/reference_tree.py)
recovers the numbered lines of forty-nine more algorithms from structured
nodes. It compares the field being updated, error kinds, inline
conditions and the record literal including `[[ThisValue]]`. ESMeta
orders the union of Reference Record and language value differently
and drops the trailing cross reference to Environment Records. These
two presentation details are normalized in the comparison. Five wrapper
allocations in `ToObject` are unparsed prose in ESMeta. The comparison
requires the exact sentences checked by the source reader and reports
that dependency. The conditions testing for a web browser in both
private additions are also unparsed. The reader checks the exact test
and walks the parsed block containing the host call. It provides no
second reading of the prose. Both class initialization loops are
structured. The comparison checks their direction, element type,
list, variables, calls and completion markers.

For all nine read-only Evaluation rules there is also an independent way to
derive the read trees.
[The structured reader](../../scripts/ecma-import/structured.py) walks
ESMeta's JSON nodes directly. It looks up each numbered alternative
in the grammar from the same extraction and checks its terminals and
nonterminals against the ecmarkup production. This comparison omits the
grammar parameters. The reader combines `Evaluation` and `GetValue`
only when they occur in sequence, both have `?` and the latter reads
the reference just bound. It takes the branch tests, calls and operand
positions from the tree. The original source lines identify which rule
to compare. They do not supply this second translation's control flow.

The comparison writes `target/ecma/esmeta.hthr` and checks 58 Evaluation
theorems for 56 source blocks alongside the proofs for operations and
methods. [Four](../../scripts/ecma-import/statement_tree.py) cover module
evaluation. [Eight](../../scripts/ecma-import/export_tree.py) cover
exports. The two forms of re-export, with and without `WithClause`,
share a source block with `NamedExports`. The comparison requires
all three grammar targets. [Eight](../../scripts/ecma-import/declaration_tree.py)
cover references, lexical declarations and their lists. The target check
resolves the optional initializer and validates both keyword guards.
Three compare
the continuations for [`try` statements](javascript-iterators.md#when-is-nesting-equivalent).
[Four](../../scripts/ecma-import/order_tree.py) check the relational operators,
including operand order, the conversion flag and what to do with `undefined`.
[Two](../../scripts/ecma-import/loose_tree.py) follow `==` and `!=` through
both reads, a possibly throwing comparison and optional negation.
Nine say that interpreting the corresponding `ReadRule` yields the same
action as the direct translation, for arbitrary operands. The [four
assignment proofs](../../scripts/ecma-import/assignment_tree.py) construct the
branches of simple and logical assignment directly from the parsed nodes.
They check the target name, the write, and the result after the branches
rejoin. The [`typeof` comparison](../../scripts/ecma-import/type_tree.py)
checks the exceptional reference case, the type table, the host step
and the callability test. The [`delete` reader](../../scripts/ecma-import/delete_tree.py)
checks the operand, two assertions about early errors, the order of object
and key conversion, both error classes and both dynamic calls.
The [two `super` proofs](../../scripts/ecma-import/super_tree.py) also
check when the receiver is obtained and which value becomes the raw
name. They read `IsStrict` from the current SuperProperty node.
The [property and membership reader](../../scripts/ecma-import/property_tree.py)
checks six access productions and the two forms of `in`. These last two
require the grammar guard `[+In]`. Public membership nests `ToPropertyKey`
in the last argument of `HasProperty`. The private form queries the list
on the object itself. The proofs are for effectful operands and arbitrary
initial states.
As a deliberate error, swapping just the two `AssignmentExpression`
ordinals in a copy of ESMeta's conditional tree made the `?:` agreement
proof fail. The original source text was unchanged.
The paths share the selected productions, operation names and definitions
of primitive values and effects. They could still share a mistake. A real
local correction to an Evaluation step could also make these comparisons
fail. Keep the upstream interpretation available for that review.

To repeat the comparison, build that revision of ESMeta with `sbt assembly`,
set `ESMETA_HOME` to its checkout, and check out the pinned ECMA-262
release in `$ESMETA_HOME/ecma262`. After building Heather, run

```sh
"$ESMETA_HOME/bin/esmeta" extract -extract:log
scripts/ecma-import/compare-esmeta.py "$ESMETA_HOME/logs/extract" --plan IsLooselyEqual --plan GetValue --replay
```

### Adding a family of syntax operations

The [registry](../../scripts/ecma-import/syntax_families.py) selects a
grammar, an index key and the Heather module needed by the generated
rules. A single entry supplies the selection to extraction, interface
capture, call checking, dispatch generation, source links, the catalogue,
edition review and ESMeta comparison. Use `DeclarationPart` as a small
example.

1. [State the domain](../../scripts/ecma-import/part_grammar.py).
   Read the complete defining productions. Map every explicit block
   to its concrete alternatives, preserving the optional child indices.
2. [Read the steps](../../scripts/ecma-import/part_model.py). Check the
   receiver, which immediate child is returned and whether the rule
   supplies a definition or inherits one. Emit a typed function per
   source rule and the dispatch on the actual tree. The shared checker
   rejects missing alternatives, overlapping explicit targets and
   delegations with the wrong child.
3. [Read the independent tree](../../scripts/ecma-import/part_tree.py).
   Check the ESMeta result type, grammar index and returned nonterminal.
   The [comparison](../../scripts/ecma-import/syntax_trees.py) requires
   a separate witness for every explicit target. For an operation with
   prose gaps, the reader has to account for those gaps explicitly.
4. Regenerate and prove laws over the public dispatch. A change can
   leave all the individual branches well typed while wiring them to
   the wrong children. The inverse laws for [declaration parts](javascript-functions.md#what-information-survives-extracting-the-declaration)
   detect such changes.

With ESMeta extraction logs, `--plan` also accepts a selected static
operation. It lists direct calls by alternative, including implicit
delegations. An uncovered alternative is reported separately from a
body with no calls. The three outcomes are visible together for
`IsConstantDeclaration`.

```sh
scripts/ecma-import/compare-esmeta.py "$EXTRACT" --plan DeclarationPart --plan IsConstantDeclaration
```

### Finding missing operations

The [call audit](../../scripts/ecma-import/dependencies.py) found 1,374 call
sites in the selected algorithms, including the conversion table. Each `forEach` rule adds a brand check,
a callability check and a callback invocation. The earlier selection included 21 calls to
modeled value algorithms.
The read-only and logical rules contain 23 pairs of `? Evaluation` and
`? GetValue`, three writes and four syntax and name operations per
logical assignment. Simple assignment adds 12 sites. The object rules
add 22 sites including thirteen dynamic method calls. The reference rules
add 28, including seven dynamic calls. The binding rules add nineteen,
including calls to `IsStrict`, `HasBinding`, `[[Delete]]`, `CreateMutableBinding`,
`InitializeBinding`, `SetMutableBinding` and the recursive import read
in `GetBindingValue`. `GetImportedModule` adds the call that compares
requests. Source text `ResolveExport` adds two loaded-module lookups
and two recursive method calls. Its `GetExportedNames` adds one
lookup and one recursive call. `GetModuleNamespace` calls both methods
and `ModuleNamespaceCreate`, which calls `MakeBasicObject`.
The namespace methods and the two immutable prototype rules add 17
sites including five `!` calls and five propagating calls.
`PropName` adds eleven call sites, including `NumericValue` followed by
`! ToString`.
The nine module syntax operations add 74 calls including the comparison
of requests, the `BoundNames` projections and the explicit `null` argument.
`ParseModule` adds `ParseText`, four
syntax-directed calls and `ImportedLocalNames`. Reading an identifier contributes four
sites across three productions. Lexical declarations add sixteen, including
the separate `NamedEvaluation` and `GetValue` arms of the initializer.
Module evaluation adds six calls, export evaluation eleven and
`InitializeBoundName` three.
Block instantiation adds twelve, including two
calls to `BoundNames` for different purposes. Ordinary function creation
adds five, ending with `ExpectedArgumentCount` and `SetFunctionLength`.
`MakeConstructor` adds four, including two calls to `DefinePropertyOrThrow`.
Built-in creation adds three, including both arities of `SetFunctionName`.
Each argument accessor adds another three. These are a call to create the
built-in, the captured method call and its enclosing `NormalCompletion`.
The two arguments object rules add 18. These include three `ToString`
calls, a dispatch on `BoundNames` and a method on the private map.
The five mapped methods add 21. All five ask `HasOwnProperty` about the
private map. Three branches delete a private property, one after a
successful public deletion and two after a successful definition.
The [statement list](javascript-iterators.md#why-does-an-empty-block-keep-a-value)
adds four calls. It propagates abrupt evaluation of the prefix and
captures evaluation of the item before applying `UpdateEmpty`.
The nonempty block adds four calls, including `BlockDeclarationInstantiation`
and a single captured evaluation of its statement list.
The three `try` forms add 17 calls. Each of seven child evaluations is
wrapped in `Completion` and each path ends in `? UpdateEmpty`.
The [iterator operations](javascript-iterators.md) add 66 calls. They
include both arities of `Call` in `IteratorNext` and the nine captured
operations. `GeneratorStart` encloses each body call in `Completion`
and supplies the result object to `NormalCompletion`.
[`EvaluateGeneratorBody`](javascript-iterators.md#when-does-a-generator-call-throw)
checks `FunctionDeclarationInstantiation` and `OrdinaryCreateFromConstructor`
before supplying the initialized generator and `FunctionBody` to `GeneratorStart`.
The final call wraps the generator in `ReturnCompletion`. `CreateListIteratorRecord` captures the list in a nullary
closure. Its body nests `CreateIteratorResultObject` inside `? GeneratorYield`.
`GeneratorValidate` checks two distinct internal slots before comparing
the brand. `GeneratorResume` passes `NormalCompletion` to the saved
context. Both abrupt methods construct an exit before calling
`GeneratorResumeAbrupt`. Three branded next methods send `~empty~`.
`GeneratorYield` checks the generator kind and passes a normal result
to the caller. The [String iterator](javascript-iterators.md#iterating-a-string)
adds coercion and conversion, `CodePointAt`, the nested yield and result
calls, `NormalCompletion` and `CreateIteratorFromClosure`. The comparison
checks each nested call marker.
The five function declaration operations add 34 calls. Four dispatch
on syntax, four take a `StringValue`, eight create a function and eight
name it. The two ordinary forms call `MakeConstructor`. The four generator
forms each allocate a prototype and define the public property.
The own property tests add ten calls. Six convert inputs, two invoke
`HasOwnProperty` and two invoke the internal `[[GetOwnProperty]]`
method with the original object and converted key.
`typeof` adds three,
including the reference test. `delete` adds nine, including the two
conversions and the calls to `[[Delete]]` and `DeleteBinding`. `GetV`, `GetMethod` and `Call` add six sites, including
two dynamic calls. Primitive, string and key conversion account for the
next twelve, including one `! ToString`. Date adds one more call to
`OrdinaryToPrimitive`. The `super` and `this` rules add 16 sites,
including `! GetPrototypeOf` and two `IsStrict` calls. The five private
element operations add four lookups, two host checks and two calls to
accessor functions. Private reference formation and recursive resolution
add two calls. The property access productions add 24, and the two kinds
of membership add eleven. Instance initialization and its helpers add six.
The extensibility rules add ten, including the two dispatches to the
internal method and the trap call inside a conversion to Boolean.
The two string parsers and `ToNumber` add seven sites, including the two
`ParseText` goals, each followed by its own syntax-directed operation.
Loose equality adds 17 calls in the comparison itself and five in each
of its two Evaluation rules. The structured audit inspects all twelve
`!` markers in the unedited text before comparing the two corrected sites.
The ordering rules add 35 sites, including four comparisons after
the eight pairs of evaluation and read actions. Map and Set add 37
sites including thirteen checks for internal slots and the callback
after an unsuccessful lookup. The string rules add eleven sites,
including three reads by `CodePointAt`, two encodings and the four
calls that can throw before the string methods start scanning.
Indexing adds fourteen more calls. Each of the four methods checks
the receiver, converts it to a String and converts the index. There
is one call to `CodePointAt` and one to `ToNumber`. Array-like lengths,
`ToIndex` and `Array.prototype.at` add nine calls including the
nested `! ToString` in the last `Get`. Eight prototype methods each
call their corresponding receiver operation with `?`. Constructor
prototype lookup adds five calls, including two recursive realm queries.
`BigInt` and `ToBigInt` add five sites including the lookup in the
String row of the table. The fixed-width conversions add six calls.
Two check a width with `ToIndex` and four obtain a BigInt. The three
bitwise methods call `BigIntBitwiseOp`, which has three digit calls.
Each of the six Number width operations calls `ToNumber` once.
`IsNoTearConfiguration` calls both integer classification operations.
`RawBytesToNumeric` checks unsignedness and the BigInt kind.
`NumericToRawBytes` adds one indirect call to the conversion column.
The [buffer operations](javascript-buffers.md) add 17 calls.
The [DataView getters and witness operations](javascript-views.md) add 13.
The 22 public methods each call one of the two byte access helpers.
Those helpers add another 17 calls.
The [TypedArray and buffer reader](../../scripts/ecma-import/typed_views.py)
adds 32 sites. Six propagate abrupt completions from `RequireInternalSlot`.
The reader refines `IsArrayBufferViewOutOfBounds` to a DataView in the
first arm and a TypedArray after that arm returns.
[Construction and validation](../../scripts/ecma-import/typed_create.py)
add nine calls. Both `ToIndex` calls and the brand check propagate errors.
[Indexed access](../../scripts/ecma-import/typed_index.py) adds fourteen
calls. The write converts the value with `? ToNumber` or `? ToBigInt`
before checking the index on the resulting heap.
[Canonical keys, membership, reads and writes](../../scripts/ecma-import/typed_key.py)
add thirteen calls. Own descriptor lookup and deletion on that path
add six, including the assertion of normal completion on ordinary
deletion. [TypedArray definition](javascript-views.md#can-a-successful-definition-leave-no-element)
adds five calls, including the asserted ordinary fallback and the
guarded, potentially throwing write of a supplied value.
Classification, completion and ordinary property definition
add twenty sites, including both ways into `ValidateAndApplyPropertyDescriptor`.
Public definition adds 24 sites. They include six `HasProperty`/`Get`
pairs, three Boolean conversions and two callability tests.
[Public lookup](../../scripts/ecma-import/display_model.py) adds fourteen
sites. The two entry points use seven, while reification allocates once
and contains six `! CreateDataPropertyOrThrow` calls.
[Batch definition](../../scripts/ecma-import/batch_model.py) adds nine.
The helper calls six operations, including the two internal methods
for listing keys and looking up a descriptor. Both entry points can
call this helper. `Object.create` also calls `OrdinaryObjectCreate`.
The ordinary `[[OwnPropertyKeys]]` method adds one call to
`OrdinaryOwnPropertyKeys`.
`Object.getOwnPropertyDescriptors` adds six calls. The two internal
methods use `?`. The final `!` is a write to the fresh dictionary,
[proved to succeed](../../examples/javascript/dictionary_store.hthr).
The three array algorithms add 22 calls, including a dynamic deletion
on the array itself. Both conversions of a proposed length can invoke
user code. The model uses the heap after the second call when it looks
up the old length.
The five operations for [returning keys](../../examples/javascript/key_arrays.hthr)
add eleven calls. The three `!` sites are inside `CreateArrayFromList`.
The two dispatches to `[[OwnPropertyKeys]]` can execute user code.
`CreateListFromArrayLike` adds `? LengthOfArrayLike`, `! ToString` and
`? Get`. The proxy's `[[OwnPropertyKeys]]` adds eight sites. Five are
named operations. Two dispatch to the target's `[[OwnPropertyKeys]]` on
different paths and one dispatches to its `[[GetOwnProperty]]` in a loop.
The proxy's own `[[GetOwnProperty]]` adds ten sites. Two delegate to
that same method on the target, two query its extensibility, and six
invoke other named operations.
Each public enumeration API adds a conversion, a call to the common
loop and a final array construction. The loop adds two effectful method
calls, `? Get` and the pair construction, for thirteen new sites in all.
Both function setters add one `! DefinePropertyOrThrow`. The
[hidden property rule](javascript-descriptors.md#when-can-we-hide-a-property)
has the same call with a different justification. Its first step requires
an extensible ordinary receiver with every own property configurable.
[`Hidden::ordinary`](../../examples/javascript/hidden_property.hthr)
proves that assertion sufficient. The [ESMeta reader](../../scripts/ecma-import/write_tree.py)
checks the assertion as exact prose and projects all four descriptor
fields from structured nodes. Use
`--uses DefinePropertyOrThrow` to compare them with callers which must
propagate failure.
The [scope queries](javascript-functions.md#what-does-a-scope-bind)
add 139 explicit calls. The [grammar](../../scripts/ecma-import/scope_grammar.py)
also identifies 107 implicit delegations among the eight operations.
These edges have no numbered step. Use `--uses LexicallyDeclaredNames`
to see both kinds of caller.
The [scope early errors](../../examples/javascript/README.md#declaration-conflicts)
contain another 55 calls in 31 list items outside numbered steps.
The importer checks 25 lexical and nine variable name queries, 19
`BoundNames` calls and two `IsStrict(this production)` calls. Use
`--show ScopeEarlyErrors` for the generated predicates. The source
map records the type of the enclosing production and the exact columns
of each call.
The [module name checks](../../examples/javascript/README.md#module-names-and-attribute-keys)
add 12 calls outside the numbered steps, including `SV` nested inside
`IsStringWellFormedUnicode` and both reads of `StringValue` in the last
rule. `--uses ReferencedBindings` locates both local reference tests.
The binding grammar adds 47 explicit calls to `BoundNames` and one to
`StringValue`. The 49 implicit chain calls have no source step.
`--uses IsConstantDeclaration` shows the call on `LetOrConst` and ten
implicit delegations through declaration and export productions.
The [lexical early errors](../../examples/javascript/README.md#lexical-declaration-early-errors)
have three more references. The importer checks their receivers and
return types and shows them under `--uses BoundNames` and
`--uses IsConstantDeclaration`. They are list items outside the count
of calls inside algorithms. Use `--show LexicalEarlyErrors` to see
the generated tests.
The [binding list proofs](javascript-functions.md#can-a-different-binding-pattern-hide-the-same-error)
connect these tests to the raw identifier reader and permit regrouping and
reordering under an explicit initializer condition.
The identifier operations add ten explicit calls and six implicit
delegations. Use `--uses 'MV[Hex4Digits]'` or `--uses 'MV[CodePoint]'`
to see the receiver-specific mathematical value interfaces. `--uses MV`
still selects the conversion of a StringIntegerLiteral.
The [digit reader](../../scripts/ecma-import/digit_schema.py) extracts
the 16 digit rows, eight positional steps and two weighted sums from
lists in the specification. These have [separate source links](../../examples/javascript/README.md#mathematical-values-of-digits)
and do not contribute to the count of numbered algorithm steps.
`--show DigitValues` prints the resulting definitions. A candidate
edition must account for both occurrences of every multiplier, with
and without a separator. The draft writes the two factors in the
opposite order in the byte escape rule.
The [string literal reader](#what-does-a-quoted-string-mean) adds
16 named references outside numbered steps. Four invoke `SV`, 11
invoke receiver-specific `MV` operations and one invokes `IsStrict`.
The four prose instructions to perform `UTF16EncodeCodePoint` are
checked separately when reading the `SV` expressions.

Use `--show IdentifierCharacters` for the literal grammar and the two
[escape early errors](../../examples/javascript/README.md#identifier-characters).
Each predicate applies `IdentifierCodePoint` before checking a Unicode
property or a literal character. These two references are separate
from the 1,374 calls inside algorithm blocks. Source comparisons check
the predicates with the Unicode version held fixed. Run
`scripts/ecma-import/unicode_id.py --point U+2118` to see the
property interval containing a code point and a Heather proof term.

The [identifier reader in Heather](../../examples/javascript/identifier_parse.hthr)
takes raw source characters. The importer emits the hex character
table and the escape punctuation. The scanner and the parser are
handwritten. A [two-way theorem](../../examples/javascript/identifier_source.hthr)
relates the executable parser to a grammar using the two source
forms, the mathematical bound on braced escapes and the tests on
decoded characters. The parameter experiment checks each proposed
leaf against this parser before using its name in a proof.

Use `--show IdentifierRestrictions` for the three roles of a name.
The [reader](../../scripts/ecma-import/reserved_schema.py) retains
the individual terminals of `ReservedWord` and checks seven groups
of productions against the ten early errors. The [index](../../examples/javascript/README.md#identifier-restrictions)
gives a line for each condition. The source map also records a line
for each word. These are grammar and prose inputs, counted separately
from the algorithm steps above. The edition review compares the
generated predicates as functions. ESMeta checks the grammar,
including the order and spelling of the 38 terminals. The early
errors come from ecmarkup.

The arity, simplicity and initializer blocks have fourteen explicit
syntax-directed calls. The parameter-expression rules add eighteen,
including one to `IsComputedPropertyKey`. The fifteen and twenty
implicit delegations in these two groups appear separately in `--uses`.
The call count still measures the sites in the source text.
The reader checks the TypedArray receiver separately
from the method arguments. In `Set`, the target and the receiver can be
different objects, even if both view the same bytes.
The [Reflect reader](../../scripts/ecma-import/reflect_model.py) checks
which target the method runs on, how the argument list is filled, and
when user code can run. Each rule contributes two calls. The generated
procedure takes the final method as an argument so the same body works
with ordinary objects and with the [TypedArray model](javascript-views.md#can-one-write-identify-an-object).
A specialized method can record an unavailable memory observation
without introducing a new JavaScript value.
The read order excludes initialization and the write order admits it.
The readers check argument counts and completion markers.
An unknown dependency fails the audit.

Use `--plan NAME` for an abstract operation, built-in or method.
Include the receiver for a concrete or internal method. For example,
`--plan DeclarativeEnvironmentRecord.SetMutableBinding`,
`--plan ObjectEnvironmentRecord.HasBinding` and
`--plan 'OrdinaryObject.[[OwnPropertyKeys]]'` select specific bodies.
`--plan Object.getOwnPropertyDescriptors` reports both dynamic calls,
`?[[OwnPropertyKeys]]` and `?[[GetOwnProperty]]`. To explore their
implementations, select a receiver explicitly. Compare `--plan Reflect.ownKeys`
with `--plan Object.keys`. The latter stops at the translated
`EnumerableOwnProperties`. Use `--plan EnumerableOwnProperties` to see
the descriptor lookup and key snapshot, or `--uses Get` to find the
value read inside that loop.

When names coincide, `--plan Set` selects the abstract operation
and `--plan INTRINSICS.Set` selects the constructor. The planner follows
named calls, stops at operations we have already modeled and visits
recursive callers once. It reports unparsed text, syntax-directed calls,
method calls and `!` assertions at the operation that uses them.
Only the initial root can select a built-in or internal method.

| Starting point | Names reached, including the starting point | Some work outside this count |
|---|---:|---|
| `Object.getOwnPropertyDescriptors` | 1 | Supply the two internal methods and preserve freshness across lookup effects. |
| `IsLooselyEqual` | 1 | Check [the host guard and completion assertions](javascript-loose.md) and instantiate the VM and rounding policy. |
| `GetValue` | 1 | Supply a concrete environment or the visible private scopes. Instantiate numeric formatting. |
| `PutValue` | 2 | Connect `GetGlobalObject` to the current realm. |

For example, `IsLooselyEqual` reuses `SameType`, `IsStrictlyEqual` and
`ToPrimitive` along with both numeric conversions. These do not add to the count. It calls itself
with converted arguments. Following `ToString` as the root exposes
the remaining `Number::toString` boundary. A plan starting at `GetValue`
stops at `ToPropertyKey` before reaching them.
An operation can also use an implicit construct or contain opaque prose.
Treat these counts as a way to explore the work, never a claim of closure.

### Testing observations against an engine

For an independent behavioural check, run
`node scripts/ecma-import/compare.mjs` after building Heather. The
[driver](../../scripts/ecma-import/compare.mjs) turns real Node results
into 2,472 equations. It uses `===`, `Object.is`,
`Array.prototype.includes` and keys observed in `Set`. For each operator
it runs the generated tree interpreter against calls and getter reads
with a throw at each possible site in turn over 32 values. The `typeof`
and `IsCallable` checks add eight object cases including a class and
a revoked callable proxy. A throwing `length` getter on the argument
list of `Reflect.apply` makes the callability test observable without
calling the target. Node exercises the standard host.

The [observation proofs](../../examples/javascript/observations.hthr)
avoid expanding a large number one successor at a time. They establish
the bounds for a power of two and its next representable neighbour
symbolically. The driver emits strings as lists of bounded code units
using `charCodeAt`. A positive difference between two first code units
proves the strings unequal. Checking that difference avoids comparing
surrogates one successor at a time in Lean. For a successful `===` or `!==` the driver reuses the
proof of the comparison on the corresponding values. An incorrect
witness still has to prove the equation with the engine's result.

To add value comparisons from [Test262 at `3bdf15a`](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Object/is),
use a checkout at that revision.

```sh
node scripts/ecma-import/compare.mjs --test262 /path/to/test262
```

The [adapter](../../scripts/ecma-import/test262.mjs) checks the hashes of
the harness and 17 `Object.is` test files together before running them.
Node runs the harness and prepares the two arguments for each assertion.
Heather checks the result against the expected Boolean. The 86 assertions
in each of strict and non-strict mode add 172 equations, for 2,644 in
total. The four files about `length`, `name`, property attributes and
construction are outside this model. These checks sample engine behaviour.
They leave the JavaScript source to Node and the translation itself subject
to review.

To run the 16 `typeof` files directly on a shell, use

```sh
python3 scripts/ecma-import/shell_tests.py /path/to/test262 --group typeof --engine node
```

All four [tested shells](javascript-assignments.md) passed 32 runs each.
Use `--engine js128 --annex-b` to include the two additional runs with
SpiderMonkey's `createIsHTMLDDA()`. Both passed.

The optional tools keep their generated theorems in `target/ecma`. To
inspect or replay a comparison, use the same commands as for the model.
For example, after the Node run

```sh
target/release/heather check --root examples/javascript target/ecma/node.hthr --wire-out target/ecma/node.k1
target/release/heather replay target/ecma/node.k1
```

Use `esmeta.hthr` or `review.hthr` for the other comparisons. The latter
records the hash of its input. Each run replaces the output of that tool.

## Features to build, in dependency order

**1. A checked path from step to definition.** Use ESMeta's structured
[algorithm output](https://github.com/es-meta/esmeta/blob/9066adf1edefd5d7e8dbc6eaa878242bb591cc2b/src/main/scala/esmeta/phase/Extract.scala)
to replace the remaining recognition of text inside tests and calls.
Start with the [typed call index](#which-rule-made-this-call) and extend
its source locations to subexpressions inside tests and assignments.
Turn the flow checker's evidence into proofs against the Heather types.
For example, require an explicit witness that a successful call returning
a key supplies a String or Symbol, then carry it through an update to a
Reference Record. The signature checks now cover `[[IsExtensible]]` and
the TypedArray `[[Get]]`, `[[HasProperty]]` and `[[Set]]` methods.
Cover the internal methods of Proxies as well. Prove which attributes
survive a round trip through the public API when a prototype can
supply extra fields. Require an interpretation for every unknown
node. Keep the existing proofs and mutation tests as acceptance tests.

Extend the generated one-step lemmas beyond expression evaluation.
Generalize the `ReadRule` experiment to give each new kind of step an
interpreter in Heather and require each emitted function to agree with it.
That narrows the translation question to the mapping from prose to steps.
[JSCert and JSRef](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v)
are a useful precedent for relating an interpreter to rules.

**2. Concrete instances of logical assignment.** The ordinary store,
reference operations and conversion proofs cover the order of effects.
Finish Number formatting, including signed zeros and the shortest
round-trip decimal. Propagate the [BigInt String bound](javascript-radix.md)
through the general conversion interface.
[Logical assignment to a local](javascript-functions.md#where-does-the-write-go-if-the-variable-disappears)
now covers deletion and a second write by the right operand. Derive the
initial record chain from function and direct eval instantiation.
Bind private names during class evaluation. Extend the declarative
and object methods to Global Environment Records. Connect
[block entry](javascript-functions.md#which-function-is-visible-before-the-first-statement)
to function instantiation. Model Annex B's deferred copy into the
variable environment at evaluation time. Extend the remaining exotic objects. Prove that allocation preserves existing identities.

**3. Calls, iteration and control flow.** Extend the execution context
stack beyond the active script and current realm. Maintain fresh
identities for the linked lexical environments. Model normal, throw, return, break and
continue with their targets. [Iterator closing](javascript-iterators.md#several-iterators)
already preserves arbitrary non-throw payloads. Connect it to the loop
body and the decision whether to close. Distinguish an empty completion from a value
of `undefined`. Test a `finally` that replaces a pending return. Use
structural recursion or a measure for total algorithms. The
[interaction trees for live iteration](javascript-iteration.md) permit an
unbounded number of calls and retain resumable state at finite bounds.
[IteratorToList](javascript-iterators.md#collecting-a-list) now lowers
`Repeat` to a poll that can resume after any successful read. Its
[round trip](javascript-iterators.md#from-a-list-and-back) with
`CreateListIteratorRecord` uses a synchronous interpreter for a closure
with no arguments. The [validation proof](javascript-iterators.md#when-next-can-run)
characterizes legal resumes and rejects reentry into the running body.
[Normal and abrupt resumption](javascript-iterators.md#when-return-yields-again)
now come from the generator prototype and abstract operations.
[`GeneratorStart`](javascript-iterators.md#what-escapes-a-generator-body)
installs both forms of code and restores the caller on exit.
[`EvaluateGeneratorBody`](javascript-iterators.md#when-does-a-generator-call-throw)
now uses real prototype lookup and allocation after an explicit
instantiation effect. The [prototype experiment](javascript-iterators.md#which-prototype-does-the-first-call-get)
executes one default parameter with an ordinary property write.
Translate `FunctionDeclarationInstantiation`, including
its split environments and the arguments object. Connect the
outer `[[Call]]` to the saved context. The [generator compiler](javascript-iterators.md#compiling-a-yielding-finally)
connects the translated `try` rule to a yielding cleanup. Translate the
child statements and implement catch binding and restoration. Connect
the [module name checks](#which-module-name-errors-can-heather-catch)
to parsing and derive `DirectCells` from `InitializeEnvironment`. Connect the
[cleanup example](javascript-disposal.md#what-does-the-importer-see-after-cleanup)
to dependency evaluation, the computation of `[[HasTLA]]` and reads
through namespace objects. Extend `PerformPromiseThen` through reaction registration and enqueueing.
Extend the [block rule](javascript-disposal.md#when-does-a-block-restore-its-caller) to a
callback that can itself diverge and relate the result to a small-step
semantics for nested JavaScript calls.

**4. Coercion, numerics and text.** The [comparison proof](javascript-order.md#when-does-a-tie-mean-equality)
classifies when `x <= y && x >= y` agrees with `x == y` on primitives.
Extend the result to useful classes of objects with explicit contracts
on their conversion hooks. Extend the [decimal conversion proof](javascript-decimal.md)
to rounded arithmetic on the resulting binary64 values. [Indexed reads](javascript-indices.md)
now establish the stride of the [String iterator](javascript-iterators.md#iterating-a-string),
including the single-unit step at a lone surrogate. Connect the public
iterator lookup and the spread syntax to this traversal. Carry effects
from a user-defined override of `Symbol.iterator`.

**5. Programs and conformance.** Connect a source parser to the tree
generated from grammar productions. Check grammar parameters,
lookahead, the inputs to the [insertion decision](../../examples/javascript/semicolon_rules.hthr)
and early errors. Start by
distinguishing `a ?? b || c` from `(a ?? b) || c`. Run selected [Test262](https://github.com/tc39/test262)
cases with their harness, strictness, feature metadata and expected error
phase. Report unsupported cases separately. Expand to realms, jobs,
promises, host hooks and shared-memory agents only with a stated model of
observable events and permitted scheduling choices.

### What this asks of Heather

The translation uses Heather's existing typing and conversion rules.
Four concrete costs showed up.

- [Deriving equality for proof-carrying records](../../issues/generated-equality-with-a-proof-field.md)
  still needs a general solution. `Finite` carries a proof of canonical
  representation. The standard library now supplies `Float::dec_eq`
  through `DecEq::along`, so `JSNumber` uses that instance directly.
  The rounding probes still expose the sign, magnitude and exponent.
- [Rewriting a nested call](../../issues/rw-misses-a-nested-call-in-a-projection.md)
  can require the proof author to repeat the entire operand. In
  `double_not` the rule `Host::not_step` matches once we supply its
  arguments explicitly. Inferring them would make proofs less sensitive
  to the shape of the generated code.
- A single `by ground` proof expanding a chain of effectful calls checked
  with the fast kernel and exhausted the reference kernel's default
  reduction budget. `Operand::bind_read` and `Operand::both_step` isolate
  the sequencing facts. Both kernels replay the resulting proofs at their
  defaults. Reuse those equations before generating larger proofs, and
  measure both checkers as the selection grows.
- Comparing UTF-8 encoders exposed a cost in the reference checker.
  Expanding a function that branches on a word can leave a lambda
  application on one side and the very same conditional on the other.
  The checker now also compares the constant, universe arguments and
  every argument after the head beta reductions it already performs.
  This can establish reflexivity before evaluating the condition. The
  [regression](../../crates/k1/src/tests.rs) tests a changed branch
  whose numeral has the same hash.
