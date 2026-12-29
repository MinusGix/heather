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
