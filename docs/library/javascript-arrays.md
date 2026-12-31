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

## What survives a failed length change?

A failed definition can remove elements and lock the length.

```js
const a = ["a", , "c", , "e", , "g"];
Object.defineProperty(a, "2", { configurable: false });
const ok = Reflect.defineProperty(a, "length", { value: 1, writable: false });

ok;                                                // false
Reflect.ownKeys(a);                                // ["0", "2", "length"]
a.length;                                          // 3
Object.getOwnPropertyDescriptor(a, "length").writable; // false
```

Indices 6 and 4 disappear before deletion reaches 2. The repair sets
the length to 3, one past the blocking index. Locking the provisional
length of 1 would make that repair impossible. This is why the algorithm
delays the lock. The example uses `Reflect` to show the Boolean returned
by the internal method. `Object.defineProperty` would throw a TypeError
after the same changes.

The [translated array methods](../../examples/javascript/array_operations.hthr)
use the ordinary descriptor validator, deletion and live creation log.
[Valid](../../examples/javascript/array_valid.hthr) requires a non-enumerable,
non-configurable data property named `length`, a size in 0 through
2³² − 1, and every live array index strictly below that size. There can
be arbitrarily many holes. A symbol and the string `"4294967295"`
are ordinary keys. Neither can hold up a shrink.

### Two calls to the same hook

```js
const b = ["a", , "c", , "e", , "g"];
let calls = 0;
const length = {
  valueOf() {
    if (++calls === 1) {
      Object.defineProperty(b, "5", { value: "f", configurable: false });
      return 4294967297;
    }
    return 1;
  }
};
Reflect.defineProperty(b, "length", { value: length, writable: false }); // false
[calls, b.length, Reflect.ownKeys(b)]; // [2, 6, ["0", "2", "4", "5", "length"]]
```

`ToUint32` first runs `ToNumber` and narrows the answer to 1.
The algorithm then calls `ToNumber` again on the original value.
`SameValueZero` accepts these two results. Returning 0 on the second
call instead raises a RangeError before deletion. In both runs the
new property at index 5 is already present when conversion ends.

[`JSArray::trace`](../../examples/javascript/array_conversion.hthr)
allows different results and different heaps at each call. The two
throw laws keep the state at the throw. The comparison treats both
signs of zero alike. After acceptance the stored zero is positive.
A descriptor without `value` [skips both calls](../../examples/javascript/array_attributes.hthr).

### A rule for predicting the result

Work from the heap left by conversion and call the requested size *n*.
A forbidden change to a fixed attribute, or an attempt to change a
locked size, fails before any write. Otherwise let *b* be the least
integer at least *n* and greater than every non-configurable array
index of this object. For a request that passes the initial validation,
[`JSArray::after_conversion`](../../examples/javascript/array_resize.hthr)
gives the following [postcondition](../../examples/javascript/array_result.hthr).

- The resulting length is *b*. The method returns true exactly when
  *b* equals *n*. Equivalently every protected index was below *n*.
- The requested writability takes effect even if the method returns
  false. Omission preserves the previous attribute.
- Every array index at or above *b* is gone. Every other own property
  except `length` keeps its descriptor. The creation log is the old
  log filtered to the survivors.
- The heap outside this object, the prototype paths, the extensibility
  flags and the ambient state are preserved from the end of conversion.

[The loop proof](../../examples/javascript/array_order.hthr) first
identifies the live keys and proves strict descending order. No walk
over all the holes is needed. The spelling of an array index
[determines its `ToUint32` result](../../examples/javascript/array_index_value.hthr).
The [least bound](../../examples/javascript/array_limit.hthr) is
characterized without mentioning the loop. A blocked deletion provides
the witness that no smaller bound works.

### Can an index extend the array?

For a key other than `length`, [`ordinary_case` and `high_case`](../../examples/javascript/array_side.hthr)
give the complete transition. An index at or above the old length is
absent. Defining it succeeds exactly when the length is writable and
the object is extensible. A successful write raises the length to
one past the index. A smaller index uses the ordinary rules, even
when the length is locked. Thus filling a hole and replacing an existing
value can have different results on a non-extensible array.

[`ArrayCreate`](../../examples/javascript/array_created.hthr) uses
`MakeBasicObject`, records the chosen prototype, and installs just
the length property. The [allocation site](../../examples/javascript/array_site.hthr)
reserves prototype paths for fresh identities. Older paths and allocation
records are preserved. [`dispatch`](../../examples/javascript/array_dispatch.hthr)
chooses the array definition method on the new identity.

The evaluator exposes `None` for an absent or malformed length header
or a failed internal assertion. [`JSArray::checked`](../../examples/javascript/array_total.hthr)
rules this out for valid arrays, including refusals. If user code runs
during a conversion, a normal return must leave a valid array. Primitive
inputs satisfy this hypothesis by proof. This model uses ordinary own
property storage, so a proxy with arbitrary traps needs a separate argument.

```sh
scripts/ecma-import/translate.py --show ArraySetLength
scripts/ecma-import/translate.py --uses ToUint32
scripts/capped target/release/heather check examples/javascript/array_site.hthr
```

### Checking a sparse array against an engine

[`JSArray::calculated`](../../examples/javascript/array_cutoff.hthr)
derives an executable formula. Read the protected indices from the creation
log and fold `max` over the successor of each one, starting with the
requested length. [`forecast_after_conversion`](../../examples/javascript/array_prediction.hthr)
relates the forecast of success, size and writability to the actual
array definition method. Its inputs are the descriptors after conversion,
so adding a protected property in either call can change the answer.

A second law makes the upper boundary practical to test. Prepend *k*
holes to the array, move every protected index by *k*, and increase
both the old and requested lengths by *k*. The [offset theorem](../../examples/javascript/array_offset.hthr)
proves that the forecast keeps the Boolean result and the writable
flag and increases the final size by precisely *k*. To apply it to
real arrays, all lengths must still fit in 32 bits. The test moves a
seven-slot example up by 4,294,967,288 positions. The kernel checks
the small computation and an addition.

```sh
scripts/ecma-import/compare-shrink.py --engine node --replay
```

The [fixture](../../scripts/ecma-import/shrink-cases.js) creates real
arrays with sparse indices, inherited accessors, a symbol, `"-0"`,
`"01"`, `"1e0"` and `"4294967295"`. Variants change extensibility,
lock the length or edit the array during either conversion. It checks
the call count, prototype, extensibility, surviving key order and every
surviving descriptor separately. The [driver](../../scripts/ecma-import/shrink_probes.py)
proposes the three forecast fields in Heather. Every proposal requires
a proof and a disagreeing engine value requires a proof of inequality.
The tests use values that pass the two-call numeric check. Error exits
are covered separately by the conversion lemmas.

## Can the two projections reconstruct Reflect.ownKeys?

For a small ordinary object, yes. Both Object methods include
non-enumerable properties and neither invokes the getter.

```js
const s = Symbol("s");
const o = { [s]: 1, get x() { throw 42; } };
Object.defineProperty(o, "2", { value: true });
Reflect.ownKeys(o);                  // ["2", "x", s]
Object.getOwnPropertyNames(o);       // ["2", "x"]
Object.getOwnPropertySymbols(o);     // [s]
```

A proxy can change the order without changing the set of keys.

```js
const p = new Proxy(o, { ownKeys: () => [s, "x", "2"] });
Reflect.ownKeys(p);                  // [s, "x", "2"]
Object.getOwnPropertyNames(p);       // ["x", "2"]
Object.getOwnPropertySymbols(p);     // [s]
```

The [three algorithms](../../examples/javascript/key_arrays.hthr) take
one snapshot apiece. The Object methods call `ToObject` first, so
`Object.getOwnPropertyNames("𝄞")` sees two UTF-16 positions and
`"length"`. `Reflect.ownKeys` rejects the primitive. The
[abrupt completion laws](../../examples/javascript/key_abrupt.hthr)
keep the heap left by a failed conversion or key query. On success
the [filter](../../examples/javascript/key_methods.hthr) keeps the
relative order of each kind without consulting a descriptor. For
exotic objects the key query, including any trap validation, is an
input to these proofs.

### Two conditions

Suppose all three calls see the same list of keys. Read each result
at indices from zero up to, but excluding, its `length`. Join the
sequence for names to the sequence for symbols, in that order.
[`KeyArrays::identity`](../../examples/javascript/key_identity.hthr)
proves that this gives exactly the sequence for `Reflect.ownKeys` if
and only if both conditions hold.

1. No Symbol precedes a String in the snapshot.
2. There are at most 2³² − 1 keys, or all keys have the same kind.

The first condition suffices [for the internal lists](../../examples/javascript/key_reconstruct.hthr).
The second comes from the [three separate array lengths](../../examples/javascript/key_capacity.hthr).
If the total exceeds the limit and both parts are nonempty, the two
parts together always show more entries than the combined array.
This comparison joins mathematical sequences. No JavaScript `concat`,
spread operation or fourth array is involved.

[`successive`](../../examples/javascript/key_sequence.hthr) runs
`Reflect.ownKeys`, then the names method, then the symbols method.
Each uses the heap left by its predecessor. On a live object with
ordinary key order, allocation preserves the receiver's keys, and
the first condition always holds. Only the second remains to check.
With arbitrary traps, [`parallel`](../../examples/javascript/key_api.hthr)
starts the three calls from the same state. The theorem makes no claim
that a stateful trap returns the same keys on repeated calls.

### A counterexample without a proxy

[`counterexample`](../../examples/javascript/key_counterexample.hthr)
builds a dense array with 2³² − 2 elements and defines one Symbol on it.
The array already has its own `"length"` property. The key list now
contains 2³² − 1 Strings followed by one Symbol. All three calls succeed.
The visible sequences have lengths 2³² − 1, 2³² − 1 and 1 respectively.

The algorithm still writes the last value. The name `"4294967295"`
is an ordinary String key, so writing it cannot increase the length.
[`KeyArrays::beyond`](../../examples/javascript/key_hidden.hthr)
pins down the missing symbol. At that name the combined array has a
writable, enumerable, configurable data property containing exactly
the symbol at index 0 of the symbols array. The names array has no
own property at that name. The proof needs no allocation of billions
of elements on a particular machine.

### Reading beyond length

Compare the own descriptors at all decimal names from `"0"` through
`"9007199254740991"`. Distinguish absence from a data property whose
value is `undefined`. For any input list of at most 2⁵³ elements these
observations [uniquely determine the list](../../examples/javascript/array_recover.hthr)
without knowing its length. If one candidate is shorter, the first
missing property separates the two.

With this observation, [`KeyArrays::recoverable`](../../examples/javascript/key_recovery.hthr)
proves that only the order condition remains. On an ordinary object
the two groups always reconstruct the original list up to this bound,
including the counterexample above. This argument uses own property
descriptors. A plain read at an absent key might find an inherited value.

### What CreateArrayFromList guarantees

The [builder](../../examples/javascript/array_build.hthr) allocates
one array via `ArrayCreate(0)`. For each element it converts the
mathematical counter to a Number, converts that Number to a String
and writes a writable, enumerable, configurable data property through
[the array definition method](../../examples/javascript/array_factory.hthr).
The [postcondition](../../examples/javascript/array_list.hthr) gives
every own descriptor and the exact length, the lesser of the list size
and 2³² − 1. [Reading a written element](../../examples/javascript/array_access.hthr)
returns its value without invoking any inherited getter. A fresh allocation
requires free identities and the prototype path specified by the
[allocation site](../../examples/javascript/array_site.hthr) when
reasoning about inherited properties.

The [name proof](../../examples/javascript/array_names.hthr) covers
every list of up to 2⁵³ elements without a formatting hypothesis.
For longer lists [`large_names`](../../examples/javascript/array_alias.hthr)
requires the decimal printer to round-trip through the chosen parser
for the remaining counters. Even then the names need not be distinct.
The counters 2⁵³ and 2⁵³ + 1 round to the same Number. The
[last write](../../examples/javascript/array_latest.hthr) to that name wins.

```sh
scripts/ecma-import/translate.py --show GetOwnPropertyKeys
scripts/ecma-import/translate.py --uses CreateDataPropertyOrThrow
scripts/capped target/release/heather check examples/javascript/key_counterexample.hthr
```

## Which lists survive a round trip?

First build an array with `CreateArrayFromList`. Then give that
object to [`CreateListFromArrayLike`](../../examples/javascript/array_like.hthr)
with its default argument. The [round-trip proof](../../examples/javascript/list_roundtrip.hthr)
gives the exact outcome for a list of *n* values.

- The returned list contains the first min(*n*, 2³² − 1) values.
- Reading leaves the heap exactly as it was after construction.
- The returned list equals the original if and only if *n* ≤ 2³² − 1.

The theorem allows any values, including `undefined`, objects and
repeated symbols. It uses the allocation and decimal naming conditions
above. [`JSArray::roundtrip`](../../examples/javascript/list_roundtrip.hthr)
needs only allocation space and the length bound for a lossless trip.
The [storage proof](../../examples/javascript/list_storage.hthr) goes
through `LengthOfArrayLike`, the Number conversion of the header,
and ordinary `Get` on each element.

### One length, many effects

A different array-like object can change while it is being read.
`Reflect.apply` uses the same list operation to read its last argument.

```js
const calls = [];
const input = {
  length: 3,
  get 0() {
    calls.push(0);
    this.length = 1;
    delete this[1];
    return "first";
  },
  1: "gone",
  get 2() { calls.push(2); return "last"; }
};
Reflect.apply((...args) => args, null, input);  // ["first", undefined, "last"]
calls;                                          // [0, 2]
```

The [loop](../../examples/javascript/eval_tabulate.hthr) captures the
count once. A getter can change the value of a later read. It cannot
shorten this loop by changing `length`. An absent element still gets
a read, which can find an inherited property. A throw stops the loop
and leaves the state reached by the throwing operation.
[`ArrayLike::failure`](../../examples/javascript/list_trace.hthr)
needs evidence only up to that index.

### Which values count as keys?

The `~property-key~` mode accepts only Strings and Symbols. It never
coerces a number or invokes `toString` on an object. It throws a
TypeError at the first invalid element, after the effects of retrieving it.

Take any proposed list of property keys. Starting in the same state,
the checked read succeeds with those keys and a given final state
if and only if the unrestricted read succeeds with the corresponding
values and that final state. [`key_success`](../../examples/javascript/list_keys.hthr)
proves this even with getters. The two modes can have different failure
paths. A later getter might throw in unrestricted mode after the
key-only mode has already stopped.

[`KeyArrays::operational`](../../examples/javascript/list_observe.hthr)
uses the key-only reader on the three result arrays from the previous
section. It recovers the same two conditions on order and length,
this time by running an ECMA-262 algorithm on each result.

```sh
scripts/ecma-import/translate.py --show CreateListFromArrayLike
scripts/capped target/release/heather check examples/javascript/list_observe.hthr
```

## Which ownKeys traps can succeed?

A proxy can report a different order even if no property can be
deleted or reconfigured. Two keys suffice to distinguish the methods.

```js
const tag = Symbol("tag");
const target = Object.freeze({ a: 1, [tag]: 2 });
const p = new Proxy(target, { ownKeys() { return [tag, "a"]; } });

Reflect.ownKeys(p); // [tag, "a"]
Object.getOwnPropertyNames(p).concat(Object.getOwnPropertySymbols(p)); // ["a", tag]
```

[`ProxyKeys::symbol_first`](../../examples/javascript/proxy_symbol.hthr)
derives this difference for an arbitrary String and Symbol. The
hypotheses give the handler lookup, call and array-like read, the
target's two keys in the resulting heap, and space for fresh objects.
The theorem derives acceptance by the proxy and reads back the three
returned arrays. Each public method starts from the same input state.
Three successive calls can observe three different trap results.

### Reading the trap result

A duplicate can coexist with a more urgent error.

```js
const sentinel = {};
const result = { length: 3, 0: "a", 1: "a", get 2() { throw sentinel; } };
const p = new Proxy({}, { ownKeys: () => result });
try { Reflect.ownKeys(p); } catch (e) { console.log(e === sentinel); } // true

result[1] = 42;
try { Reflect.ownKeys(p); } catch (e) { console.log(e instanceof TypeError); } // true
```

[`ProxyKeys::thrown_getter` and `non_key`](../../examples/javascript/proxy_priority.hthr)
allow an arbitrary prefix of keys, including duplicates. The first
execution propagates the identity of the thrown object and the getter's
final state. The second allocates a TypeError immediately after reading
`42`. No later element or target method runs. If every element is a
key, `duplicate_list` places duplicate rejection after the last read and
before the first target query. Key equality compares UTF-16 sequences
and Symbol identities. Two different Symbols with the same description
are allowed.

### Inspecting the target

[The generated method](../../examples/javascript/proxy_keys.hthr)
validates the proxy and saves its target and handler before consulting
the handler. With no trap it delegates directly from the state left by
the getter. With a trap, after the list tests it queries extensibility,
requests one key snapshot and looks up each descriptor in that order.

* On an extensible target, the list must include every key observed
  with a non-configurable descriptor. Other keys may be omitted or added.
* On a non-extensible target, the list must be a permutation of the
  captured keys. A later lookup that returns `undefined` still leaves
  that key in the required set.
* A later descriptor lookup can throw even if an earlier observation
  already implies that the trap result will be rejected. The
  [first throw](../../examples/javascript/proxy_check.hthr) preserves
  its exact exception and state.

[`ProxyKeys::success`](../../examples/javascript/proxy_path.hthr)
characterizes the returned list and final state in both directions.
Each [observation](../../examples/javascript/proxy_trace.hthr) is tied
to its own lookup. The resulting descriptors need never have coexisted.
The two passes over unchecked keys [cancel occurrences](../../examples/javascript/proxy_consume.hthr).
Exhausting the entire list is equivalent to permutation, including on
lists with repeated elements. The separate duplicate guard rules those
out for successful trap results.

The specification asserts that the target itself returns distinct keys.
[`ProxyKeys::admitted`](../../examples/javascript/proxy_decision.hthr)
uses this invariant to discharge uniqueness of the fixed group. For
[ordinary targets](../../examples/javascript/proxy_target.hthr) the
invariant follows from validity of the creation log. The entire
validation then either returns the proposed order without changing
the heap or allocates TypeError in the heap left by the array-like read.
[`ProxyKeys::layer`](../../examples/javascript/proxy_layer.hthr)
installs one proxy dispatch with a state-dependent status. Descriptor
lookup remains a separate method supplied by the object table.

### Four observable consequences

The [short proofs](../../examples/javascript/proxy_examples.hthr)
start from explicit successful lookups, calls and element reads.
These examples exercise the remaining validation.

```js
function dropped(keys) {
  const raw = Object.preventExtensions({ a: 1 });
  const inner = new Proxy(raw, {
    getOwnPropertyDescriptor(t, k) {
      delete t[k];
      return undefined;
    }
  });
  return Reflect.ownKeys(new Proxy(inner, { ownKeys() { return keys; } }));
}

dropped(["a"]); // ["a"]
dropped([]);    // throws TypeError
```

1. `retained` and `disappeared` distinguish those two results.
   The target had a key when its list was captured. Deleting the
   property during inspection leaves the list intact.
2. `last_lookup` propagates a later thrown value. Try a frozen `{a: 1, b: 2}`
   with an inner descriptor trap that forwards the first lookup and
   throws a sentinel for `"b"`. An outer trap returning `[]` propagates
   that sentinel despite already omitting a fixed key.
3. `revoke` distinguishes an operation already in progress from the
   next dispatch. Have the outer `ownKeys` trap revoke its own proxy
   and return `[]` for an empty target. The first `Reflect.ownKeys`
   returns `[]`. The second throws TypeError.
4. Even if two runs throw the same kind of exception, a skipped lookup
   can change the final heap. The [`invalid` theorem](../../examples/javascript/proxy_check.hthr)
   places
   the TypeError allocation **after** the deletion.

```js
const t = Object.preventExtensions({ a: 1, b: 2 });
const inner = new Proxy(t, {
  getOwnPropertyDescriptor(t, k) {
    if (k === "b") delete t.a;
    return Reflect.getOwnPropertyDescriptor(t, k);
  }
});
const p = new Proxy(inner, { ownKeys() { return ["b"]; } });
try { Reflect.ownKeys(p); }
catch (e) { console.log(e instanceof TypeError, Object.hasOwn(t, "a")); } // true false
```

### Comparing the observations

Run from the repository root. To compare with browsers as well,
pass `--chromium` and `--firefox` with the executable paths.

```sh
scripts/ecma-import/compare-ownkey.py --engine node --replay
python3 scripts/ecma-import/shell_tests.py "$TEST262" --engine node --group proxy-keys
```

The [337 cases](../../scripts/ecma-import/ownkey_probes.py) use two
keys, one data descriptor and one accessor descriptor. The
[JavaScript fixture](../../scripts/ecma-import/ownkey-cases.js)
records receiver and argument identities, array-like accesses, target
queries, the result or thrown value, and final target and revocation
flags. The [Heather fixture](../../examples/javascript/ownkey_probe.hthr)
runs the translated proxy method with scripted callbacks. It records
events in reverse order. A caught TypeError is represented as an
allocation of that kind. The sentinel has a separate identity.

Each proposed outcome is an equation. The checker also checks
[intermediate states](../../examples/javascript/ownkey_checkpoint.hthr)
when a read completes. A [bounded loop proof](../../examples/javascript/list_indexed.hthr)
justifies using decimal property names directly after the length getter.
The measured length must be an exact index-sized Number. The fixture
uses at most four entries. A differing engine observation produces a
separate inequality, and the comparison command exits unsuccessfully.

| Build | Agreements | Differences |
| --- | ---: | ---: |
| Node 24 and 26, SpiderMonkey 128, Chromium 156, Firefox 153.5.1 | 337 each | 0 |
| QuickJS 2025-04-26 and 2026-06-04 | 252 each | 85 each |

Both QuickJS builds showed the same differences. In 23 cases revocation
during the call changed success to TypeError. Two cases reversed the
expected outcomes for a disappearing property. Two returned TypeError
instead of the later sentinel. One more skipped a deletion while
reporting the expected TypeError. The other 57 differed only in lookup
events. The short examples above use fewer properties or replace a
Symbol with a String to isolate the behavior.

The 27 pinned Test262 files in `Proxy/ownKeys` produced 54 runs per
shell. All passed with both Node versions, SpiderMonkey and both QuickJS
builds using the [realm host](../../scripts/ecma-import/qjs-realms.c).
These exercise the engines. The generated Heather equations cover
only the scripted callbacks and observations described here.

## Which keys get a value?

Run each call on a fresh object. The getter removes `b` and adds `c`.
The key list is already fixed by then. The descriptor for `b` will be
read *after* the getter has returned, and `c` is absent from the list.

```js
function make() {
  return {
    get a() { delete this.b; this.c = 3; return 1; },
    b: 2
  };
}
Object.keys(make());    // ["a", "b"]
Object.values(make());  // [1]
Object.entries(make()); // [["a", 1]]
```

The [three built-ins](../../examples/javascript/enumeration.hthr)
convert the argument to an object, call `EnumerableOwnProperties`,
then return a fresh array. The shared operation first takes a snapshot
of the keys. For each String it looks up the current own descriptor.
A missing or non-enumerable property contributes nothing. A Symbol
does not even cause a descriptor lookup.

The following results hold with arbitrary effects and exceptions.

- [`no_get`](../../examples/javascript/enum_simple.hthr) eliminates
  the value read entirely in key mode. A proxy can still execute
  user code during its key and descriptor traps. The resulting
  computation depends only on those two methods once the argument
  has been converted.
- [`public_keys`](../../examples/javascript/enum_success.hthr)
  starts from a successful `Object.keys` call. It recovers the
  snapshot and the actual list handed to `CreateArrayFromList`.
  Each element is a String from that snapshot, in order. A
  duplicate-free snapshot guarantees distinct results, even when
  descriptor traps change the source object.
- [`got`](../../examples/javascript/enum_pair.hthr) separates the
  value and entry cases. Both run `Get` with the original object as
  receiver. Only the latter constructs a two-element array. Its
  elements come from the key and the result of that read. The value
  need not agree with a field of the earlier descriptor.
- [`no_outer`](../../examples/javascript/enum_pair.hthr) allows any
  completed prefix. If the next visit throws, the caller receives
  the very same exception and heap. For `late_throw` the heap passed
  to the second descriptor lookup already contains the first pair.
  That allocation is internal. The theorem makes no claim that user
  code can obtain the abandoned pair.

[`success`](../../examples/javascript/enum_success.hthr) gives both
directions of the successful path, including the final heap. The
[`returns` theorem](../../examples/javascript/enum_api.hthr) gives the
array cells under the allocation-space and decimal-printing hypotheses
of `CreateArrayFromList`. A failed internal assertion in a malformed heap
has its own [outcome](../../examples/javascript/enum_inputs.hthr).
It cannot silently drop a key or become a JavaScript exception.

Try `scripts/ecma-import/translate.py --show EnumerableOwnProperties`.
Change `« _key_, _value_ »` to `« _value_, _key_ »` in a candidate.
Both lists pass the call interface. Only the first satisfies the
[entry proof](../../examples/javascript/enum_pair.hthr).

### When do the columns agree?

Suppose all the **enumerable own String properties** of an ordinary
object are data properties. It may also have hidden accessors, Symbol accessors, non-writable properties and
an arbitrary prototype. Run these three calls in order
without any intervening user code.

```js
const names = Object.keys(source);
const values = Object.values(source);
const pairs = Object.entries(source);
```

For every position below their common length, `pairs[i][0]` is
`names[i]` and `pairs[i][1]` is `values[i]`. These are the same
ECMAScript values, including object identity, signed zeros and NaN.
Use `Object.is` to observe that correspondence in JavaScript.

- [`ordinary_keys`](../../examples/javascript/enum_names.hthr)
  describes key mode alone. It filters the ordinary key order using
  the String and enumerability tests, including enumerable accessors.
- [`data_iff`](../../examples/javascript/enum_rows.hthr)
  characterizes when a list of key and value rows can be extracted
  without calling any accessor. The condition is sufficient for the
  comparison. A well-behaved getter can also happen to give equal
  results. An enumerable String accessor makes this extraction fail
  explicitly, leaving the general effectful operation available.
- [`simulate`](../../examples/javascript/enum_scan.hthr) carries the
  initial property map through the real loop. Every new pair consumes
  one identity. It preserves the live source cells needed for the next
  lookup. [`sequential`](../../examples/javascript/enum_sequence.hthr)
  threads the heap from one public call to the next.
- [`aligned`](../../examples/javascript/enum_aligned.hthr)
  brings all three arrays into the final heap. Starting at the first
  free identity `n`, the names array occupies `n` and the values array
  occupies `n + 1`. The pairs start at `n + 2`, one per row in order.
  Their containing array comes last. Each pair still has its array
  mark, recorded creation slots, length two and both data cells.
- [`bounded`](../../examples/javascript/enum_reload.hthr) checks
  [the five reads](../../examples/javascript/enum_columns.hthr) at
  each index and calls `CreateListFromArrayLike` on the three arrays
  after the last call. These reads leave the final heap unchanged.
  The reloaded Lists have length `min(row count, 2³² − 1)` even
  when more named properties were written.

The theorem assumes a live source, a valid log with fresh space for
allocation, ordinary reads of own data properties and at most 2⁵³
rows. [`reads`](../../examples/javascript/enum_picked.hthr) discharges
the read condition for the ordered store with arbitrary call and
allocation hooks. The row bound keeps generated decimal names within
the exact range. The more general `columns` theorem takes the evidence
for printing those names directly.

### A getter that changes the answer

[`ChangingKeys::example`](../../examples/javascript/enum_difference.hthr)
checks the three different results in the [example above](#which-keys-get-a-value).
Each call starts with the same [two-property object](../../examples/javascript/enum_sample.hthr).
The first property has getter 2. The second is a configurable data
property. The proof establishes the original order from the creation
log, including the fact that neither String is an array index.

The getter body is a [Heather callback](../../examples/javascript/enum_getter.hthr).
It acts on its actual receiver. It uses the translated ordinary
[deletion and data creation](../../examples/javascript/enum_edit.hthr)
operations for `b` and `c`. This models the effects on this particular
object. It does not parse the JavaScript body or implement general
function creation.

[`replaced`](../../examples/javascript/enum_sample.hthr)
shows the new cell really exists and the old one is gone. The
[remaining lookup](../../examples/javascript/enum_changed.hthr)
still asks for `b`. Even the allocation of `["a", 1]` before that
lookup cannot change the missing result. Reading the three output
arrays with `CreateListFromArrayLike` gives two names, one value and
one entry. `different_lengths` rules out *any* equal-length reading
of the first two arrays by that operation.

## How long can a function name be?

An empty description is different from a missing one.

```js
const missing = Symbol()
const blank = Symbol("")
const obj = { [missing]() {}, [blank]() {} }
obj[missing].name   // ""
obj[blank].name     // "[]"
```

[`SetFunctionName`](https://tc39.es/ecma262/2026/#sec-setfunctionname)
surrounds a defined Symbol description with brackets. A String passes
through unchanged. A Private Name contributes its description, independently
of the identity that distinguishes two private declarations. A prefix,
even an empty one, contributes its code units and a single SPACE.
No surrogate repair occurs.

The [String type](https://tc39.es/ecma262/2026/#sec-ecmascript-language-types-string-type)
has at most 2⁵³−1 code units. Take a Symbol with a description of
length 2⁵³−2. The description fits. The two brackets bring the length
to 2⁵³, which is impossible. A maximal String and any present prefix
also exceed the bound. [Both proofs](../../examples/javascript/function_capacity.hthr)
construct witnesses from a symbolic repetition count, without assuming
that an engine can allocate them.

[`FunctionInfo::gap`](../../examples/javascript/function_text.hthr) gives
the exact boundary. The required name has no representation if and only
if the spelling length plus the prefix cost reaches 2⁵³. In this case
the partial translation supplies no action. The specification gives
no exception or truncation rule here. [BigInt formatting](../../examples/javascript/radix_capacity.hthr)
uses the same [bounded String construction](../../examples/javascript/string_capacity.hthr).

When the name fits, [`complete`](../../examples/javascript/function_complete.hthr)
proves what the generated call does on an extensible ordinary function
with no own `name`. It stores the internal name when that slot exists,
defines the public property and completes normally. The proof assumes
that internal writes overwrite the previous contents and leave the
property map alone. The public descriptor has just one true attribute,
`configurable`. [`SetFunctionLength`](../../examples/javascript/function_store.hthr)
installs the same flags on `length`. It accepts positive infinity and
every natural arity, with the actual rounding to binary64.

### What changes in the draft?

The 2026 operation can write the internal `[[InitialName]]` twice.
For a prefixed name it can keep the first write or replace it with the
full spelling, independently on each call. [`separates`](../../examples/javascript/function_choice.hthr)
proves the two internal names differ whenever the prefix is present
and the result fits. The public name is identical. On a function without
that slot neither write has an effect.

The [draft](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html#L13927-L13961)
computes the internal name before writing the slot once. It chooses the
prefixed spelling by default and allows an implementation-defined legacy
choice. The [edition comparison](../../scripts/ecma-import/function_emit.py)
checks the result and final state for an arbitrary definition method,
under the same per-call choice and the overwrite law. This compares the
outcome of one invocation. It leaves cross-call policy and rendering
the name in `Function.prototype.toString` open.

### Can a read change the order?

```js
const fn = () => {}
// Try reading fn.length here before adding a.
Object.defineProperty(fn, "a", {
  value: 1, writable: true, enumerable: true, configurable: true
})
Object.defineProperty(fn, "length", { enumerable: true })
Object.keys(fn)       // ["length", "a"]
Object.values(fn)     // [0, 1]
Object.entries(fn)    // [["length", 0], ["a", 1]]
Reflect.ownKeys(fn)   // ["length", "name", "a"]
```

[OrdinaryFunctionCreate](https://tc39.es/ecma262/2026/#sec-ordinaryfunctioncreate)
sets the length. [InstantiateArrowFunctionExpression](https://tc39.es/ecma262/2026/#sec-runtime-semantics-instantiatearrowfunctionexpression)
then sets the name. Both keys exist when the arrow first becomes
available. Making one enumerable preserves its creation position.
[Reading it](../../examples/javascript/function_reads.hthr) leaves
the whole heap unchanged.

[`FunctionOrder::correct`](../../examples/javascript/function_observation.hthr)
starts with the ordinary property map of a fresh function. It runs
[the two setters](../../examples/javascript/function_order.hthr),
any sequence of reads of `length` and `name`, the addition of `a`,
and any sequence of [enumerability edits](../../examples/javascript/function_reveal.hthr).
It proves the read results and the contents of the four public arrays
in call order, including each nested pair. It also proves a later
`Reflect.ownKeys` reads the same source after the first three calls.
The experiment supplies the inferred name `fn` and arity 0. It passes
descriptors directly to the definition operation. General expression
evaluation and conversion of the descriptor literals are outside this proof.

```sh
scripts/ecma-import/compare-enumeration.py --engine node --replay
python3 scripts/ecma-import/shell_tests.py "$TEST262" --engine node --group enumeration
```

For both [lists](../../scripts/ecma-import/enumeration_probes.py) take
all words of length zero through three. The [JavaScript fixture](../../scripts/ecma-import/enumeration-cases.js)
keeps the preliminary read values as part of each observation.
[`agrees_iff`](../../examples/javascript/function_prediction.hthr)
proves that comparing the short records used for replay is equivalent
to comparing all five lists of language values. The checked bundle
contains 225 equations and 373 distinct inequalities. The command exits
unsuccessfully for disagreements, even when every proof checks.

| Build | Complete matches | Different own keys | Different enumerable keys | Different values | Different entries |
| --- | ---: | ---: | ---: | ---: | ---: |
| Node 24 and 26, QuickJS 2025-04-26 and 2026-06-04, Chromium 156 | 225 each | 0 | 0 | 0 | 0 |
| SpiderMonkey 128 | 0 | 225 | 210 | 210 | 210 |
| Firefox 153.5.1 | 60 | 165 | 112 | 112 | 112 |

The read values agreed everywhere. Without the preliminary read in
the example above, both Mozilla builds returned `["a", "length"]` for
`Object.keys` and `["a", "length", "name"]` for `Reflect.ownKeys`.
The 100 pinned Test262 files for the three `Object` methods gave 200
runs per shell. SpiderMonkey 128 failed the strict and sloppy runs of
`order-after-define-property-with-function.js` for both `keys` and
`entries`. Both Node and both QuickJS builds passed all 200.

### Which parameters count?

```js
(({x = 1}, y) => {}).length      // 2
(({x} = {}, y) => {}).length     // 0
((x, [y], ...tail) => {}).length // 2
((x, y = 1, z) => {}).length     // 1
```

The first default belongs to a binding inside a pattern. In the second
line the whole parameter has a default. A rest parameter never
contributes to the count. A trailing comma has no effect.
The [parameter comparison](javascript-functions.md#comparing-parameter-checks-with-engines)
found a difference on `(function (...[x]) {}).length` in QuickJS 2025.

The [specification](https://tc39.es/ecma262/2026/#sec-static-semantics-expectedargumentcount)
works with a left-recursive grammar. A list grows by adding a parameter
on the right. Each step reads `HasInitializer` on the previous list and
the new parameter. [`Parameters::fold`](../../examples/javascript/parameter_fold.hthr)
proves that the three computed attributes agree with independent tests on a
flat list. The [prefix scan](../../examples/javascript/parameter_prefix.hthr)
starts on the left and stops at the first outer default.

[`note`](../../examples/javascript/parameter_note.hthr) covers ordinary and
unique formals, a setter, both shapes of synchronous arrows, and both
forms used in creating async arrows. A covered grammar is supplied
already refined. The [parameter early errors](javascript-functions.md)
check local directives and duplicate bindings separately. [`includes_all`](../../examples/javascript/parameter_bound.hthr)
shows when the count equals the number of syntactic parameters, including
a possible rest parameter in the latter. Exactly those lists without
rest or outer defaults qualify. Simplicity also forbids patterns, so the
converse of `simple_full` fails even for a setter with just one parameter.

[`stopping`](../../examples/javascript/parameter_display.hthr) gives the
same `SetFunctionLength` action for any suffix after the first default.
[`length`](../../examples/javascript/parameter_display.hthr) proves the
resulting heap write, including the binary64 conversion and descriptor
flags, for an extensible ordinary function with no own `length`.

### Can the public Number recover the count?

The [answer](../../examples/javascript/parameter_alias.hthr) holds among
all abstract parameter shapes. Every natural count can be realized with
plain parameters. Two shapes may have very different syntax and still
return the same Number. The count `n` is uniquely determined by that
Number exactly when

- `n < 2^53`, or
- `n = 2^53 + 4i + 2` for some natural `i < 2^51`.

For example, 2⁵³ and 2⁵³ + 1 round to the same Number, yet 2⁵³ + 2
has no other integer mapping to it. The [rounding classification](../../examples/javascript/safe_roundtrip.hthr)
uses both neighbors before rounding. The reverse direction of
`identifies` realizes neighboring counts with simple parameter lists.
These are symbolic trees. The proof assumes no particular engine
limit on source size or parameter count.

### Trace the rules

```sh
scripts/ecma-import/translate.py --show ExpectedArgumentCount
scripts/ecma-import/translate.py --show 'FormalParameters[3,0].ExpectedArgumentCount'
scripts/ecma-import/translate.py --uses HasInitializer
target/release/heather check examples/javascript/parameter_alias.hthr
```

The [generated index](../../examples/javascript/README.md#parameter-grammar)
shows how the 26 blocks cover 27 explicit cases. Empty and rest-only
lists share a step. Fifteen more cases use the chain production rule,
including the trailing comma in the second command. The [mutation test](../../scripts/ecma-import/test.py)
changes `or` to `and` in the recursive count step. The regenerated
code type-checks but the prefix proof fails. A correction scoped to
the production and step restores the proof without editing generated code.

## When does reprinting a string change an assignment?

Try each of these as the first statement of a separate script.

```js
"\x75se strict";
Object.freeze({}).x = 7;
```

```js
"use strict";
Object.freeze({}).x = 7;
```

The two literals have the same String value. In the first script the
write is refused and the expression evaluates to `7`. The second script
throws a `TypeError`. A printer that decodes escapes before choosing a
spelling can introduce a directive.

The [input](../../examples/javascript/directive_inputs.hthr) is a
projection of parsed statements after automatic semicolon insertion.
A bare StringLiteral statement retains both quotes and every code point.
A parenthesized expression, a template literal or a string participating
in a larger expression ends the prologue. Comments and whitespace
between statements contribute no items. The [boundary model](#can-a-semicolon-turn-indexing-into-a-directive)
calculates this projection from classified expressions and raw gaps.
Evaluation of the expressions is separate.

The [generated test](../../examples/javascript/strict_code.hthr) reads
the longest initial run of these literal statements.
[`Strict::spelling`](../../examples/javascript/directive_exact.hthr)
identifies both accepted code point sequences.
[`split` and `longest`](../../examples/javascript/directive_prefix.hthr)
characterize the factorization into prologue and remainder. `contains_iff`
proves that at least one of the raw tokens in this prefix must match.

[`reaches`](../../examples/javascript/directive_scope.hthr) follows
strictness through any finite nesting of functions, eval calls, classes
and dynamically constructed code. An enclosing change reaches a site
exactly when the two outer modes differ and each intervening layer is
a function or direct eval without a directive of its own. An indirect
eval starts afresh. A class is always strict.

[`unescape`](../../examples/javascript/directive_write.hthr) gives the
precise condition for a difference in the result or final state of the
named write `obj.key = rhs`. Keep the object, initial state, right operand
action and property operations fixed. All three conditions must hold.

1. The rest of the prologue contains no use strict directive.
2. Every intervening layer passes along the change in strictness.
3. The right operand returns normally and the write returns `false`.

The proof uses the generated member, assignment and `PutValue` rules.
Effects before the refusal survive both outcomes. If the right operand
or the write itself throws, its exception wins in both runs. These
claims concern that write, with the same behavior for the supplied
actions. They do not justify changing the rest of the program.

```sh
scripts/ecma-import/translate.py --show IsStrict
scripts/ecma-import/translate.py --show 'AsyncFunctionBody[0,0].FunctionBodyContainsUseStrict'
scripts/ecma-import/translate.py --uses FunctionBodyContainsUseStrict
target/release/heather check examples/javascript/directive_write.hthr
```

The [index](../../examples/javascript/README.md#directives-and-strict-mode)
links the prose and the seven explicit directive targets. The same three
chain productions that carry ordinary function bodies through generator,
async and async generator syntax delegate their query to `FunctionBody`.
The [ESMeta comparison](../../examples/javascript/strict_assumption.hthr)
records a separate issue. In [ESMeta 0.7.3](https://github.com/es-meta/esmeta/blob/9066adf1edefd5d7e8dbc6eaa878242bb591cc2b/src/main/scala/esmeta/lang/util/Parser.scala#L1113)
the script predicate assumes a directive whenever a ScriptBody is
present. `disagrees` proves that the two tests differ exactly on present
bodies without a directive. An empty script is represented by absence.

## Can a semicolon turn indexing into a directive?

```js
"use strict"
[0];
Object.freeze({}).x = 7;
```

This script completes with `7`. The first two lines form one expression.
A newline before `[` lets indexing continue. Adding a semicolon after
the string makes it a directive. The next line now constructs an array
and the final write throws a `TypeError`.

The [boundary input](../../examples/javascript/semicolon_inputs.hthr)
comes from a parser. It supplies the token classification under the current
lexical goal, the exact intervening code points, and whether insertion
would create an empty statement or a separator in a `for` header.
The [generated decision](../../examples/javascript/semicolon_rules.hthr)
covers offending tokens, end of input, restricted tokens and both overrides.
A closing brace and the end of a `do`–`while` loop have special rules.

[`ASI::exact` and `changes`](../../examples/javascript/semicolon_laws.hthr)
characterize the effect of editing the gap while holding those parser facts
fixed. Only LF, CR, U+2028 and U+2029 break a line. A break inside a block
comment counts. A line continuation inside a string belongs to the token,
outside the gap. The main comment grammar is checked separately from
the web legacy alternatives in Annex B.

[`ASI::project`](../../examples/javascript/directive_asi.hthr) handles
the literal statements of a possible directive prologue. A following
statement that needs a separator on the same line gives `None`. A legal
continuation gives an ordinary expression statement, even after a line
break. At the end, the decision uses either a closing brace or end of input.
[`ASI::agrees`](../../examples/javascript/directive_terminators.hthr)
proves that supplying every missing terminator preserves the projection
exactly when the original boundaries are valid. This transformation leaves
legal continuations alone.

[`ASI::split`](../../examples/javascript/directive_split.hthr) instead
cuts a continuation into two statements. It covers any number of preceding
literal statements and any nesting of the write site. The outcome changes
exactly when the remaining boundaries are valid, the new literal has the
exact directive spelling, no earlier literal has it, every intervening layer
inherits strictness and the write is refused. The suffix must already be a
valid nonliteral statement on its own. The theorem compares the write with
fixed operands, operations and input state. It assumes no change to those
inputs from evaluating the preceding expressions.

```sh
scripts/ecma-import/translate.py --show AutomaticSemicolonInsertion
scripts/capped target/release/heather check examples/javascript/directive_split.hthr
```

### Which token follows the directive?

```js
"use strict"
void (Object.freeze({}).x = true);
```

Both QuickJS builds below finished this script normally. Adding a
semicolon after the literal made them throw `TypeError`. Removing
`void (` and the matching parenthesis so that the next line begins
with `Object.freeze` also made them throw. Both Node builds and
SpiderMonkey threw in all three scripts.

The [directive scan in the newer QuickJS build](https://github.com/bellard/quickjs/blob/f0fd61a8dcbd85ab6cacd6fb48bef919c0bb6930/quickjs.c#L37864-L37949)
tests a list of tokens after the literal. It includes identifiers and
`typeof`, and omits `void`, `!`, `~` and `{`. All four omissions
distinguish the builds in this comparison. An expression may start
with `void` but a string literal cannot continue with that token.
A line break therefore triggers the offending-token rule.

```sh
scripts/ecma-import/compare-directive.py --engine node --replay
python3 scripts/ecma-import/shell_tests.py "$TEST262" --engine node --group directives
```

The [fixture](../../scripts/ecma-import/directive-cases.js) uses
indirect eval for the outer text. It tests normal and arrow functions,
direct and indirect eval, the Function constructor and a class method.
The [fragments](../../scripts/ecma-import/directive_probes.py) emit both
JavaScript and the raw tokens, gaps and continuation facts for Heather.
The engines parse the text independently. Many cases put `void 0;`
after a fragment to prevent the next expression continuing the string.
The comparison also varies that next statement and tests a write
immediately after the literal.

The [model](../../examples/javascript/directive_context.hthr) checks the
insertion decision, the syntax rejection or mode in each context, and
the [write](../../examples/javascript/directive_observation.hthr).
It represents the missing separator by a SyntaxError before the right
operand. It assumes the other expression statements run normally without
affecting the probe. Each observation includes the completion, events,
receiver and argument list for any accessor call and the final descriptor.
[`predict`](../../examples/javascript/directive_context.hthr) proves
the result for an arbitrary caller of the outer indirect eval.
[`sufficient`](../../examples/javascript/directive_detection.hthr)
proves that two such sources agree on a locked data property exactly
when they agree in all seven scenarios. A writable property, a working
setter, a throwing setter and a throwing right operand supply controls.
Only a locked property, a lock installed by the right operand and a
getter without a setter distinguish successful parses by mode.

| Build | Matched | Different |
| --- | ---: | ---: |
| Node 24 and 26, SpiderMonkey 128, Chromium 156, Firefox 153.5.1 | 1,288 each | 0 |
| QuickJS 2025-04-26 and 2026-06-04 | 1,198 each | 90 each |

The 184 contexts cover 117 strict writes, 47 sloppy writes and 20 parse
failures per scenario. The two QuickJS builds returned `true` where the
model threw `TypeError` in the same 30 contexts under each of the three
sensitive scenarios. All cases with explicit semicolons agreed. The
bundle proves 1,288 equations and 90 distinct inequalities. A disagreement
gives a failing exit status even when the proof checks.

All five shells passed the selected Test262 runs. The 62 directive
prologue files run once each, including five raw parse negatives whose
source receives no prefix. The 102 automatic insertion and 41 line
terminator files run in both modes, giving 348 runs per shell. Parse
negatives must raise a SyntaxError before their sentinel runs. Seven
comment tests instead require the harness's Test262Error at runtime.
These runs check the engines independently of the Heather proofs.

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
