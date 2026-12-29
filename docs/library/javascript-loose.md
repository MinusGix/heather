# Loose equality in Heather

Consider these three values.

```js
const s = "0x20000000000001";
const x = Number(s);
const z = BigInt(s);
x == s;  // true
s == z;  // true
x == z;  // false
```

The middle value is a string. Which number system reads it depends on
the other operand. The integer is 2⁵³ + 1. No Number can equal it.
[The proof](../../examples/javascript/loose_integer.hthr) works even
without computing the rounded Number.

From the repository root, after building the release checker, run

```sh
scripts/ecma-import/translate.py --show IsLooselyEqual
scripts/ecma-import/translate.py --uses IsLooselyEqual
scripts/ecma-import/translate.py --show '!='
target/release/heather check examples/javascript/loose_observations.hthr
```

## A correction that changes what we can prove

```js
const sentinel = {};
const obj = { [Symbol.toPrimitive](hint) { throw sentinel; } };
false == obj; // throws sentinel
```

Swapping the operands also throws. In the
[2026 text](https://github.com/tc39/ecma262/blob/0248456c758431e4bb8e5d26333ff1865123c9cd/spec.html#L6077-L6078)
both Boolean cases assert that a recursive call returns normally.
The `!` on `ToNumber` is fine for a Boolean. The `!` on
`IsLooselyEqual` fails if the other operand is an object that throws
during conversion. An invalid assertion leaves us without a justified
result. Interpreting it as an instruction to swallow the exception would
also be wrong.

| Step | Source | [TC39 #4067](https://github.com/tc39/ecma262/pull/4067) |
| --- | --- | --- |
| 9 | `! IsLooselyEqual(! ToNumber(_x_), _y_)` | `? IsLooselyEqual(! ToNumber(_x_), _y_)` |
| 10 | `! IsLooselyEqual(_x_, ! ToNumber(_y_))` | `? IsLooselyEqual(_x_, ! ToNumber(_y_))` |

1. The [two edits](../../scripts/ecma-import/source.py) each name a
   clause, step path, original line, replacement line and reason. Both
   cite [the upstream change](https://github.com/tc39/ecma262/commit/8a3e4aae7c5026df76d278a265b5a8c524e18ca1).
   The checked-in excerpt retains the original lines.
2. [ESMeta's tree](../../scripts/ecma-import/loose_tree.py) supplies
   the original 23 numbered lines, including all twelve assertions of
   normal completion. One sentence for the optional host test survives
   as prose. The reader requires that sentence verbatim and checks
   both nested slot tests from structured nodes.
3. The [call checker](../../scripts/ecma-import/check_calls.py) records
   which branch justifies each remaining `!`. Four `ToNumber` calls
   have [Boolean or String arguments](../../examples/javascript/number_laws.hthr).
   Six recursive comparisons take two primitives. When an argument is
   `? ToPrimitive(obj)`, its potential throw happens **before** the
   assertion about the recursive result. `Calls::normal_pair` proves
   the result on those successful paths.
4. [The tests](../../scripts/ecma-import/test.py) omit each edit in
   turn. Both the call checker and the translator independently reject
   the remaining bad assertion. With the edits, `Calls::boolean_throw`
   proves propagation for arbitrary initial and final states.
   [`KeyProbe::tc39_4067`](../../examples/javascript/loose_observations.hthr)
   supplies an actual conversion that throws. In either order, for
   either Boolean, the trace is one lookup of `Symbol.toPrimitive` and
   one call on the object with `"default"`. No new error is allocated.

Ordinary regeneration rejects a stale correction. During an
[edition review](javascript-design.md#reviewing-another-edition), the
reviewer recognizes each exact replacement at its original path.
The 2025 edition still needs both edits, plus the linked Annex B
block for the two web cases. The later draft needs neither edit and
puts the finite Number check in the mixed numeric guard.

## Eliminating recursion by input type

The [specializer](../../scripts/ecma-import/loose.py) starts with
8 × 8 ordered pairs of language types. It applies the source tests
in order. A cell already claimed by an earlier test stays there.
For example Boolean against Boolean uses strict equality at step 1.
The later conversion of Booleans cannot intercept this case.

For each cell it follows the return expression, recording the types
and terms of recursive arguments. Revisiting a pair on that path
stops translation. A nested `? ToPrimitive` is special. Its result
can be any primitive. The continuation uses the entire primitive table.
Here is how to read [the generated result](../../examples/javascript/loose.hthr).

| Pairs | Generated behavior |
| ---: | --- |
| 49 | `Primitive::loose` returns a Boolean without performing effects. |
| 1 | Two objects compare by strict identity. |
| 4 | Object against null or undefined tests the optional web slot. |
| 10 | The remaining mixed pairs convert the object once and resume on two primitives. |

The generator checks that both operand orders need the same preparation
of the primitive. A Boolean becomes a Number there. A String compared
to a BigInt goes through the [integer grammar](javascript-numbers.md),
and a parse error gives false. A Number compared to a BigInt goes
through [exact rational comparison](../../examples/javascript/loose_data.hthr).
Infinities and NaN cannot match any integer.

The [comparison laws](../../examples/javascript/loose_laws.hthr) separate
properties of values from properties of expressions.

* `Calls::loose_comm` allows a swap **after** the reads. It preserves
  the completion and all final state. `Calls::loose_effects` erases
  only the successful Boolean result. Exactly the ten conversion
  cases have the effects of `ToPrimitive` without a preferred hint.
  That operation can make several calls internally.
* `Calls::loose_self` characterizes the one failure of reflexivity,
  NaN. Comparing an object with itself never calls it.
* [`Calls::loose_eq_of_reads`](../../examples/javascript/loose_operators.hthr)
  needs the second operand to be read in the state after the first.
  ECMA-262 passes the values in reverse order. Symmetry lets the
  theorem put them back. There is no permission to reorder the reads.
  `Calls::not_loose_eq` justifies `!(a == b)` as a replacement for
  `a != b` even with throwing reads and conversions.
* `Calls::null_test` reduces `a == null` to one read and a test for
  null, undefined or an object with `[[IsHTMLDDA]]`.
  `Browser::equal_null` specializes this to the
  [HTML collection getter](javascript-web.md). Its result compares
  equal to null and undefined while `??` keeps it.

## Checking the recursive equations

There are two translations of the same clause. Follow them with
`translate.py --show IsLooselyEqual`. The [second reader](../../scripts/ecma-import/loose_unfold.py)
keeps the tests in source order. It emits [one unfolding](../../examples/javascript/loose_unfold.hthr)
with explicit conversion and recursive calls, including the `!` or `?`
on each. The two Boolean markers are parameters. Regeneration takes
the original pair from the excerpt and the corrected pair from the
reviewed edits. Both readings must produce the same remaining body.

[`LooseSpec::Satisfies`](../../examples/javascript/loose_spec.hthr)
asks whether a candidate function can answer the recursive calls.
For **every** pair of values and initial state, one unfolding using
those answers must produce the candidate's own completion and final
state. A throw under `?` is a valid completion. A throw under `!`
breaks the assertion. A recursive call must also decrease a rank,
the sum of two small weights.

| Input | Left weight | Right weight |
| --- | ---: | ---: |
| Object | 4 | 4 |
| Boolean | 3 | 3 |
| String | 2 | 1 |
| All others | 0 | 0 |

The asymmetric weights make even the String/BigInt swap decrease.
[`implements`](../../examples/javascript/loose_equations.hthr) proves
that the table satisfies the corrected equations, including every
decrease and every normal-completion assertion. Induction on the rank
gives `unique`. Thus `determines` lets a client replace *any* solution
by the compiled code, pointwise, including effects.

A sharper check is `edits_iff`. Suppose a single object can throw
during default primitive conversion in some state. Among the four
choices of Boolean markers, **a solution exists exactly when both
propagate**. First compare zero with the object. The equations force
a throw. Now compare false with the same object from the same state.
The recursive call must give that throw, so its marker has to be `?`.
Repeat in the opposite order. `KeyProbe::source_impossible` supplies
the premise with a scripted method and proves there is no solution
for the published markers on that machine.

This distinguishes two kinds of mistakes. In one [negative test](../../scripts/ecma-import/test.py)
a failed BigInt parse returns true in both operand orders. The table
still typechecks and satisfies the symmetry and effect laws. The
equations reject it. A second test drops just one edit in the
unfolding. That program typechecks too, but the implementation proof
fails. Both readers still rely on the same source extraction, value
operations and interpretation of mathematical equality. Neither
theorem proves that the readers capture all of the surrounding prose.

## Why the three comparisons disagree

[`JSNumber::integer_spacing`](../../examples/javascript/loose_integer.hthr)
proves that if a Number equals a BigInt `k` and |`k`| ≥ 2⁵³⁺ʲ, then
2ʲ⁺¹ divides |`k`|. The proof works first for any finite value in a
Heather floating-point format. Its significand has magnitude below
two to the power of the precision. Exact rational equality forces a
large enough integer to use a positive binary exponent of at least
`j + 1`. For binary64 and `j = 0`, this means the integer must be even.

`Calls::lost_integer` takes any successful parse of an odd integer
of magnitude at least 2⁵³. The [grammar inclusion proof](javascript-numbers.md)
rules out NaN on the Number path. Each conversion therefore compares
equal to the original string. The spacing theorem rules out equality
of the two conversions. `Calls::non_transitive` instantiates this with
the string at the top of the page. The proof scans its code units and
uses a recurrence on hexadecimal digits to avoid expanding 2⁵³ successors.

## What comparisons can distinguish

Take any two **values** `x` and `y` after evaluating both expressions.
[`Calls::same_key_iff`](../../examples/javascript/comparison_context.hthr)
characterizes the key equality used by Map and Set (`SameValueZero`).
These conditions are equivalent.

* The two values have the same collection key.
* For every third value `z`, `x === z` and `y === z` agree, and
  `x == z` and `y == z` give the same completion and final state
  from every common starting state.

The third value can have a throwing or state-changing conversion.
The result holds for every host and every rounding policy. Negating
either comparison preserves the agreement. Symmetry puts the value
on the other side once the operands have been read.

Here is why the converse has such a short proof. If `x` is not NaN,
use `z = x`. Then `x === x` is true, so `y` has to share the key.
If `x` is NaN, try `z = y`. Since `x === y` is false, `y === y`
must be false too. This forces `y` to be NaN. The two strict probes
alone distinguish any unequal keys.

For the forward direction the only distinct values with one key are
`-0` and `+0`. The proof follows what happens to the sign through
integer comparison, numeric conversion of strings and the continuation
after an object returns a primitive. The object can also throw.
`Object.is` and division can still distinguish the signs. Replacing a
value in a comparison says nothing about dropping a getter that
produced it.

## Checking real comparison traces

```sh
scripts/ecma-import/compare-equality.py --engine node --replay
scripts/ecma-import/compare-equality.py --engine node --engine js128 \
    --test262 target/ecma/test262 --chromium /usr/bin/chromium --firefox /usr/bin/firefox --replay
```

The browser flags use the [offline runner](javascript-web.md).
Every input in [the comparison corpus](../../scripts/ecma-import/equality_probes.py)
runs a real JavaScript operator in [the shared conversion fixture](../../scripts/ecma-import/key-cases.js).
A script of replies says what the next lookup or call should **return**.
It supplies neither the names the engine reads nor the answer to the
comparison. [Heather](../../examples/javascript/loose_observations.hthr)
checks the receiver, key, argument list, order, returned Boolean or
thrown value, and any TypeError allocation. All 688 equations quantify
over the rounding policy. The proofs for `1` reuse symbolic equality
lemmas to avoid expanding its binary64 significand.

| Inputs per engine | Coverage | Observed agreement |
| ---: | --- | --- |
| 256 | All 64 ordered type pairs, once for each of `==`, `!=`, `===`, `!==` | Six engines |
| 192 | Signed zero, NaN, infinities, BigInt parses, symbol and object identities | Six engines |
| 144 | Scripted exotic and ordinary conversion, including both Boolean throws | Six engines |
| 96 | `document.all` with an own conversion hook in fresh documents | Both browsers |

QuickJS, SpiderMonkey 128, Node 24 and 26, Chromium 156 and Firefox
153 agreed on all common inputs. For `document.all` we install the
getter on the collection itself. Wrapping it in a proxy would lose
the special slot. `Calls::web_difference_iff` proves the web rule
changes the result exactly for a marked object paired with `null`
or `undefined`, in either order. `web_delta` pins that change to
`false` becoming `true`, with the state untouched. The other cases
include throwing lookups and calls to show when the getter matters.

Independently, each shell passed 286 strict and sloppy runs of the
145 [Test262 equality files](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions).
`shell_tests.py target/ecma/test262 --engine js128 --group equality --annex-b`
adds eight runs with SpiderMonkey's own `createIsHTMLDDA`. The
[web runner](javascript-web.md) runs them with the actual collection.
These are checks of the engines. The Heather equations cover the
separate comparison corpus above.

The [main design](javascript-design.md) describes the trust boundary.
These are theorems of the emitted model. Checking the tag table and
cross-checking the two parsers do not prove that the Python specializer
preserves arbitrary ecmarkup. The machine models terminating calls with
caller-supplied effects. Its string-to-Number policy remains a parameter.
