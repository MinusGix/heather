# Which element does Array.prototype.at read?

An index can remove the element it is about to read.

```js
const a = ["first", "last"];
Object.setPrototypeOf(a, { get 1() { return this.length; } });
const i = { valueOf() { a.length = 0; return -1; } };
Array.prototype.at.call(a, i);  // 0
```

The method reads `length` while it is 2. Converting `i` shrinks the
array, which removes its own property `"1"`. The saved length and −1
still select `"1"`. A property read now finds the inherited getter.
It runs with `a` as its receiver, so it sees the new length 0.

The [generated method](../../examples/javascript/lengths.hthr) works on
arbitrary array-like objects. [`ArrayIndex::trace`](../../examples/javascript/array_laws.hthr)
unfolds the whole method to a sequence of operations on the current state.

1. Convert the receiver to an object.
2. Get `"length"` with that object as receiver.
3. Convert the returned value to an integer or infinity and bound the length.
4. Convert the index. This can call back into JavaScript even if the length is zero.
5. Adjust the index relative to the saved length. On a miss return `undefined`.
   On a hit perform a new `Get` at the converted key, using the same receiver.

`snapshot` states exactly which state reaches the last step.
`last_after_effects` specializes the result to −1 and any nonempty saved
length. The [error laws](../../examples/javascript/array_laws.hthr)
preserve the thrown value and the state reached at failure. The theorems
quantify over the property operations. They do not require conversion
hooks to be pure. The deletion and prototype behavior in the example
explain one instance of these operations. This proof alone does not
implement the array exotic object's length setter.

## The largest valid index that at can never select

`ToLength` and `ToIndex` first call `ToIntegerOrInfinity`. Let M be
2⁵³ − 1. Here are some normal conversions and one exceptional one.

| Input | Converted integer or infinity | `ToLength` | `ToIndex` |
|---|---:|---:|---:|
| `NaN` or −0.5 | 0 | +0 | 0 |
| −1.5 | −1 | +0 | RangeError |
| 1.75 | 1 | 1 | 1 |
| M | M | M | M |
| +∞ | +∞ | M | RangeError |
| Symbol | TypeError | TypeError | TypeError |

[`JSSize::convert_ok`](../../examples/javascript/size_laws.hthr)
proves that `ToIndex` rejects exactly when clamping would change the
converted integer or infinity. On rejection the allocation of a fresh
RangeError runs in the state left by the conversion. `convert_error`
accounts for a conversion that already threw.

[`JSSize`](../../examples/javascript/size_data.hthr) carries a natural
number and a proof that it is smaller than 2⁵³. The emitter uses this
representation for the exact magnitude of the Number in `ToLength`
and the mathematical integer in `ToIndex`. `JSSize::exact` and
`recover` justify the binary64 round trip. `array_length` relates
the fused magnitude read in `LengthOfArrayLike` to running the actual
`ToLength` and returning its Number. `recover_length` even allows
applying `ToIndex` to that Number with no further state change.

A successful `at` access requires an index strictly below the length.
[`ArrayIndex::reachable`](../../examples/javascript/array_laws.hthr)
proves that the possible indices are **exactly 0 through M − 1**.
The witness for k uses length M and the binary64 Number representing
k. The theorem concerns the index selected before formatting the key.
`top` shows that the Number representing M itself passes `ToIndex` and
is unreachable by this selection. An ordinary Array has a smaller
length limit. A generic array-like object need not.

## Which strings can be read?

`Array.prototype.at` converts a nonnegative integral Number below 2⁵³
to a String in radix ten. That domain is enough to remove the formatter
parameter from the whole computation. In
[`Calls::array_at_refines`](../../examples/javascript/index_format.hthr)
the generated method with `DecimalKey::extend(d)` and the concrete
`array_at_exact` have the same result and final state for **every** d,
receiver, index, numeric input policy and initial state. The extension
leaves the fallback alone on all other Numbers, including −0.

For example, a length of 1201 and a relative index of −1 select
the key `"1200"`. The specification chooses s = 12, k = 2 and n = 4.
The significand has two digits, then the algorithm appends n − k
copies of U+0030. The model computes the four digits directly. Why
can this never produce a different string from an allowed choice?

1. The [reader](../../scripts/ecma-import/index_format.py) takes
   [the rounding rule and the first six steps](../../examples/javascript/index-format.html)
   through the padding return. It checks the radix at the `ToString`
   call. The [generated relation](../../examples/javascript/decimal_contract.hthr)
   uses e = n − k. `Candidate` allows **any signed exponent** and
   requires the exact rational s × 10ᵉ to round to the input under
   binary64 nearest, ties to even. `Shortest` compares k with every
   such candidate. The witness q allows equivalent, unreduced
   representations of a rational.
2. [`integer_unique`](../../examples/javascript/integer_round.hthr)
   rules out a different integral value rounding to the input. If one
   were smaller or larger, there would be a representable value
   between it and the input, possibly the competitor itself. This
   argument includes 2⁵³ as the upper neighbor of M.
3. [`fractional_impossible`](../../examples/javascript/decimal_shortest.hthr)
   excludes negative exponents for a shortest choice. The input's
   exact digits bound k. For x > 1, a competing fractional value lies
   at or below 10ᵏ⁻¹. That power is strictly below x, since the power
   itself has a one-digit representation. At x = 1 the only possible
   fractional competitors are at most 9/10. The exact binary fraction
   15/16 separates them from 1.
4. [`shortest` and `unique`](../../examples/javascript/decimal_choice.hthr)
   construct a witness by removing trailing zeros and prove uniqueness
   of all three intermediate values. The general clause permits a
   choice of last digit, but the extra tie breaker in its informative
   note is unnecessary here.
5. [`renders_iff`](../../examples/javascript/decimal_render.hthr)
   includes +0 and proves that every input yields exactly the code
   units of its decimal digits. A positive input has n between 1 and 16,
   with n ≥ k. No fraction or exponential return is reachable. The
   padding proof uses integer division and the library byte digits.

[`emits_iff`](../../examples/javascript/index_format.hthr) lifts
`reachable` to these actual strings. Different indices cannot give the
same key. In particular the string for M is unreachable even through
an alternative shortest spelling. This concerns the final indexed
`Get`. Code called while coercing arguments can access any property.

The [ESMeta comparison](../../scripts/ecma-import/format_tree.py)
reconstructs the guards, including the signs of the two zeros.
The choice and the concatenation remain prose in ESMeta 0.7.3.
The comparison checks the prose and its position. Its mathematical
interpretation is still a review point in the Python reader. The
specialization counts separately from the complete algorithm bodies.
The 2025 release and the pinned draft have the same covered behavior.
The draft rewords the set used for rounding and renames a parameter.

## Repeat the translation and comparison

```sh
scripts/ecma-import/translate.py --show Array.prototype.at
scripts/ecma-import/translate.py --uses ToLength
scripts/ecma-import/draft.py
scripts/ecma-import/index_format.py
target/release/heather check examples/javascript/index_format.hthr
target/release/heather check examples/javascript/array_laws.hthr
target/release/heather check examples/javascript/draft_size_laws.hthr
```

The [reader](../../scripts/ecma-import/size_model.py) extracts the exponent
from each bound independently. A change from 53 to 52 produces a smaller
well-typed model. The [mutation tests](../../scripts/ecma-import/test.py)
check that this breaks the proof. An exponent above 53 stops translation
because the exact embedding into binary64 no longer covers the range.
The call checker requires evidence for `! ToString(𝔽(k))` on the
successful edge of the bounds check. `normal_key` justifies removing
the possibility of a throw. The specialization then determines the
actual string. Altering the zero literal, padding unit or upper bound
on n produces a well-typed relation and breaks the rendering proof.

The [draft](../../examples/javascript/draft-index.html) uses a clamp
in `ToLength` and factors relative indexing through `ToAbsoluteIndex`.
[`Draft::array_at_agrees`](../../examples/javascript/draft_size_laws.hthr)
compares the complete computations for every receiver, index and
initial state. The candidate runs its own clamp, `LengthOfArrayLike`
and `ToAbsoluteIndex`. A change in a helper is therefore visible to the
proof of the caller.
