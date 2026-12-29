# What is JavaScript comparing?

These three comparisons are all true.

```js
3n < "10"   // 3 < 10
"10" < "2"  // 0x31 < 0x32
"2" < 3n    // 2 < 3
```

[`Calls::cycle`](../../examples/javascript/order_examples.hthr) proves a
cycle through the generated `<` operator for every execution environment
and every permitted decimal rounding policy. [The three primitive
comparisons](../../examples/javascript/primitive_order.hthr) show why.
Two strings select lexicographic order. A BigInt and a string select
exact integer parsing. None of these three comparisons goes through
binary64.

Each order in isolation is transitive. The choice of order depends on
the pair. A sort comparator built from JavaScript `<` needs a separate
argument that its input domain admits a consistent order.

## One computation for four operators

Try the [source reader](javascript-design.md#try-it) on
[`IsLessThan`](https://tc39.es/ecma262/2026/#sec-islessthan) and its callers.

```sh
scripts/ecma-import/translate.py --show IsLessThan
scripts/ecma-import/translate.py --uses ToNumeric
target/release/heather check examples/javascript/order_examples.hthr
```

The [generated operators](../../examples/javascript/order.hthr) read
both operands in source order. `>` and `<=` pass the arguments in reverse
order and set `LeftFirst` to false. This puts the primitive conversions
back in source order. Desugaring `x > y` to `y < x` in the source language
would reorder both reads and conversions.

[`Calls::one_order`](../../examples/javascript/order_operators.hthr)
factors each operator into the same computation followed by a Boolean
projection. Start each run in the same state. Read the left value, read
the right value, convert the left to a primitive with hint `"number"`,
then convert the right. If any of those actions throws, keep the error
and the state it reached. On success, the projections are as follows.

| Order | `<` | `>` | `<=` | `>=` |
|---|---|---|---|---|
| Less | true | false | true | false |
| Equal | false | false | true | true |
| Greater | false | true | false | true |
| Unordered | false | false | false | false |

`Relation::all_false_iff` characterizes the last row, including the final
state. `Relation::not_iff` says precisely when `!(x < y)` and `x >= y`
are interchangeable, and likewise for the other three complements.
Both sides agree exactly when the computation does **not** return
`Ok(Unordered)`. They agree on throws. These are alternative executions,
not permission to evaluate effectful expressions twice in a row.

There are three different kinds of failure here.

- Comparing a Symbol with another primitive throws a `TypeError`. The
  model calls the supplied allocator for the error.
- Comparing a Number and `NaN` returns normally, as unordered.
- Comparing `1n` and `"1.0"` also returns normally, as unordered.
  [`Calls::unordered_integer`](../../examples/javascript/order_examples.hthr)
  proves this for **every** BigInt and every string that fails
  `StringToBigInt`. Parsing the same text with `StringToNumber` instead
  would lose this distinction.

In [`Primitive::order`](../../examples/javascript/primitive_order.hthr),
`None` means a conversion error. `Some(Unordered)` projects to the
specification's `undefined` result of `IsLessThan`, represented by
`None` at the *different* type `Option<Bool>`.

## From the specification to the proof

The [translator](../../scripts/ecma-import/order.py) reads the two
numeric `lessThan` methods, `ToNumeric`, `IsLessThan` and the four
Evaluation algorithms. There are two interesting places where the
generated code looks quite different from the text.

- **Numeric guards.** Specialize the guards in source order on the
  possible tags for both numbers and on the two directions of a mixed
  Number and BigInt pair. Keep the finite identity and signed-zero
  tests. Reject any path taking the mathematical value of an infinity
  or `NaN`. [`Numeric::as_result`](../../examples/javascript/numeric_order.hthr)
  proves that the result is the projection of a comparison on exact
  rationals extended with infinities and an unordered case.
  `Numeric::undefined_iff` identifies exactly the inputs with `NaN`.
  `Numeric::trans` includes arbitrary mixtures of Numbers and BigInts.
  It would be unsound to round the BigInt to a Number first.
- **String loop.** The [call checker](../../scripts/ecma-import/check_calls.py)
  remembers which string each length belongs to and which two lengths
  bound the loop index. The translator checks an ascending loop from zero
  up to the smaller length, consumes one unit from each list per step,
  and compiles the length tie-break into the list exhaustion cases.
  [`JSString::less_iff`](../../examples/javascript/string_order.hthr)
  exhibits a common prefix followed by a shorter left string or a
  smaller left code unit, and proves the converse. `tie_iff` and `trans`
  hold for all lists of 16-bit units, including unpaired surrogates.
  U+10000 precedes U+E000 because its first code unit is 0xD800.

The specification marks three calls with `suppress-effects="user-code"`.
The [source map](javascript-design.md#which-rule-made-this-call)
records the steps that establish primitive arguments on both paths.
[`Calls::primitive_numeric`](../../examples/javascript/order_laws.hthr)
and [`Calls::primitive_number`](../../examples/javascript/number_laws.hthr)
show that these calls can no longer invoke user methods.
`Calls::numeric_order_irrelevant` even permits swapping the two numeric
conversions *after* the primitive conversions, including the case of
two Symbols and a single error allocation.

The [structured reader](../../scripts/ecma-import/order_tree.py)
also reads ESMeta's loop bounds, tests and calls. One finite-number
assertion still arrives as unparsed prose. The reader accepts its exact
wording in that operation. For the four expressions it independently
generates actions and Heather proves agreement with the ecmarkup
translation. The two readers share the lowering of the abstract
operations. Their agreement alone cannot establish that lowering.
For example, the [mutation tests](../../scripts/ecma-import/test.py)
change the conversion flag in `>` or the result of comparing the two
zeros. Both variants typecheck. The projection and numeric proofs,
respectively, fail.

## Does a conversion hook change the grammar?

Try this in a script shell. The method has no side effects.

```js
const obj = { valueOf() { return "1.0"; } };
const answers = [1n <= "1.0", 1n <= obj, obj >= 1n];
(typeof print === "function" ? print : console.log)(JSON.stringify(answers));
```

QuickJS and SpiderMonkey 128 printed `[false,false,false]`. Node 24 and
26 printed `[false,true,false]`. Changing the string to `"1.5"` and
testing `1n < obj` produces a difference on a strict comparison too.

[`IsLessThan` steps 4 and 5](../../examples/javascript/spec.html)
inspect the two **converted** primitive values. If one is a BigInt
and the other a string, the algorithm uses `StringToBigInt` regardless
of how that string was obtained. `"1.0"` and `"1.5"` both fail that
grammar. [`Calls::converted_integer_iff` and
`converted_integer_right_iff`](../../examples/javascript/order_examples.hthr)
prove that, for either placement of the BigInt and any four successful
read and conversion actions, **all four answers are false exactly when
the integer parse fails**. Each action starts where the previous one
finished. The last state is preserved.

[`KeyProbe::hook_returns_text`](../../examples/javascript/order_observations.hthr)
specializes the proof to a traced hook. `boxed_decimal` packages the
`"1.0"` example. `delayed_error` shows why the order matters even on
throws. If the first hook returns a Symbol and the second throws, the
throw from the second hook wins over numeric conversion of the Symbol.

```sh
target/release/heather check examples/javascript/order_observations.hthr
scripts/ecma-import/compare-order.py --engine node --replay
scripts/ecma-import/compare-order.py --engine node --engine js128 \
    --test262 target/ecma/test262 --chromium /usr/bin/chromium --firefox /usr/bin/firefox --replay
```

The [corpus](../../scripts/ecma-import/order_probes.py) runs
[JavaScript expressions](../../scripts/ecma-import/key-cases.js) in
each requested shell and the [offline browser runner](javascript-web.md).
It covers every ordered pair of language types, distinct object
identities, failures during operand evaluation and retrieval, receivers,
hints, UTF-16 prefixes and surrogate pairs. For the grammar check it
varies one feature at a time. Put the string on either side, supply it
directly, return it through `Symbol.toPrimitive`, or let ordinary
conversion find `valueOf` or fall back to `toString`. Some inputs also
get the BigInt through a hook.

The script exits unsuccessfully on engine disagreements, even if it
proved each difference. It writes checked equations and inequalities
to `target/ecma/orderings.hthr` and `target/ecma/web_orderings.hthr`.
If the only proposed result is a wrong Boolean, the
[checker](../../scripts/ecma-import/probe_results.py) tries the opposite
Boolean **with the identical trace**. Heather must prove the replacement
and its inequality to the engine answer. Any remaining differences
without a proof are reported separately.

| Engine | Common inputs agreeing | Additional `document.all` inputs agreeing |
|---|---:|---:|
| QuickJS, SpiderMonkey 128 | 960/960 each | — |
| Node 24 and Node 26 | 926/960 each | — |
| Chromium 156.0.8078.79 | 926/960 | 120/124 |
| Firefox 153.5.1 | 960/960 | 124/124 |

The 34 common differences have a short description. A BigInt on the
left meets a string **returned by the right object**. Five strings
(`"1.0"`, `"1.5"`, `"-1.0"`, `"1e0"`, `"Infinity"`) through three
method paths give two differing answers each. Four more differences
use two proxy operands with a shared sequence of replies. In the
browser experiment the right operand can be the collection itself
with its own conversion hook. Two strings give two differences each.
The events match in all these cases. The final Boolean differs.
These results describe the tested releases. No inference about a
specific implementation mechanism is needed for the proof.

Separately, every script shell passed 366 runs across the 185
[Test262 files](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions)
in `less-than`, `greater-than`, `less-than-or-equal`,
`greater-than-or-equal` and `relational`. Run these independently with
`scripts/ecma-import/shell_tests.py target/ecma/test262 --group order --engine node`.
Passing these files did not rule out the object conversion difference.

## When does a tie mean equality?

For stable primitive values, compare the following two expressions.

```js
x <= y && x >= y
x == y
```

[`Calls::literal_iff`](../../examples/javascript/tie_laws.hthr)
proves that they have the same completion and final state exactly
when **none** of the following cases applies. Either operand can
play the role in the first column.

| One operand | Other operand | Conjunction | Loose equality |
|---|---|---|---|
| A Symbol | Anything primitive | Throws | A Boolean |
| `undefined` | `undefined` or `null` | false | true |
| `null` | A primitive loosely equal to `0` | true | false |

The first row takes priority. The last row includes `false`, `0n`,
`-0` and the empty string. Two `null` values agree. `NaN` compared
with itself gives false on both sides. These statements quantify over
the same [rounding policy](javascript-numbers.md) throughout a run.

The proof has three layers.

1. [`Finite::identity`](../../examples/javascript/number_identity.hthr)
   works for every floating-point format in the library. Equal rational
   values give the same signed integer on a common grid. Changing the
   exponent of a canonical nonzero significand would strictly change
   the magnitude. Cancel the common scale to recover the significand.
   Only zero admits both signs. This connects the generated
   `Number::equal` to the exact comparison, without rounding a BigInt.
2. [`Primitive::loose_from_order`](../../examples/javascript/primitive_tie.hthr)
   computes loose equality from a comparison. For a nullish input
   check whether both are nullish. If a Symbol precludes ordering,
   compare identities. Otherwise check for a tie. The proof also uses
   the exact integer comparison and UTF-16 sequence equality.
3. [`Calls::rewrite_iff`](../../examples/javascript/tie_laws.hthr)
   follows the generated `<=`, `>=`, `&&` and `==`. The first two reads
   can change state. Only when `<=` succeeds with true do we require
   the second pair of reads to return the same values and restore
   the state after the first pair. Without that hypothesis,
   `bounds_of_reads` keeps the second comparison in the conclusion.

Here is the getter in `Tie::reread`. Run each expression with a fresh
`box`. Both executions set `again` to true. They return different Booleans.

```js
function box() {
  let again = false;
  return { get key() {
    if (again) return 2n;
    again = true;
    return 1n;
  }};
}
const a = box(), b = box();
a.key <= 2n && a.key >= 2n; // true
b.key == 2n;                // false
```

## Can any comparison distinguish two primitives?

Consider replacing one **value** in a relational comparison. The
other operand may run arbitrary terminating JavaScript. For example,
`false` is interchangeable with `null` here, even when the other
operand is an object with a throwing conversion hook. The same
substitution would change `false == 0` to `null == 0`.

[`Comparison::key`](../../examples/javascript/order_key.hthr) gives a
complete classification.

| Input | Key for the four relational operators |
|---|---|
| Any Symbol | One common Symbol |
| String | Its exact sequence of UTF-16 units |
| BigInt | Its integer value, still a BigInt |
| `undefined` | Number NaN |
| `null`, `false`, either sign of zero | Number +0 |
| `true` | Number 1 |
| Remaining Numbers | Their value, including infinities and NaN |

Two primitive values have the same key if and only if they pass three
probes. [`Calls::probes_iff`](../../examples/javascript/order_context.hthr)
uses the generated `<=` and `>=` operators for each probe. Compare each
candidate with the **same** right operand. Record the two Booleans,
or that a comparison threw. Run each test from the same initial state.

1. Compare with `"!"`. Symbols throw. Strings have an ordinary order.
   The other cases are unordered because neither numeric grammar
   accepts this text.
2. Compare with `"0.0"`. A non-NaN Number has an ordinary order.
   A BigInt and NaN are both unordered.
3. Compare with the first candidate itself, except when that candidate
   is NaN or `undefined`. Then compare with `0n` instead. The normal
   self-comparison detects an exact tie. A self-comparison with NaN
   would leave an arbitrary BigInt indistinguishable, while `0n`
   gives an ordered result for every BigInt.

[`Calls::transfer`](../../examples/javascript/order_context.hthr)
lifts a successful test to either side of any of the four operators,
with any other operand, state type, host calls and rounding policy.
A failing test already supplies a distinguishing expression. This
does not license dropping effects that produced the candidate value.

**Why use the candidate in the last probe?** For any fixed finite
list of primitive probes and any rounding policy,
[`Calls::no_fixed_list`](../../examples/javascript/order_tail.hthr)
constructs consecutive BigInts `n` and `n + 1n` with identical
observations against every listed probe, in both directions. But
`n <= n` is true and `n + 1n <= n` is false. The construction takes
a maximum of strict upper bounds on finite comparison values.
Infinities, invalid parses, NaN and Symbols require no bound.
This rules out every fixed finite list. It leaves open what other
strategies could achieve with input-dependent probes.

```sh
target/release/heather check examples/javascript/order_tail.hthr
```
