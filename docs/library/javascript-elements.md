# What distinguishes a TypedArray element?

Suppose we can ask how many bytes the element occupies, whether
ECMAScript considers it unsigned, and whether its type qualifies for
a no-tear access at a given memory order. Can we recover the type?

**Yes, exactly at `seq-cst`.** At `init` and `unordered`, only
`BigInt64` and `Float64` have identical answers. Both occupy eight bytes,
both fail the unsigned test, and neither passes the no-tear test at
these orders. At `seq-cst` the BigInt passes.

| Element types | Bytes | Unsigned | No tear at `seq-cst` | No tear at `init` or `unordered` |
|---|---:|---|---|---|
| Int8, Int16, Int32 | 1, 2, 4 | No | Yes | Yes |
| Uint8, Uint16, Uint32 | 1, 2, 4 | Yes | Yes | Yes |
| Uint8Clamped | 1 | Yes | No | No |
| BigInt64 | 8 | No | Yes | No |
| BigUint64 | 8 | Yes | Yes | No |
| Float16, Float32, Float64 | 2, 4, 8 | No | No | No |

[`ArrayElement::identify`](../../examples/javascript/element_identity.hthr)
is an executable decoder. The theorem `found` proves what it returns
for every real input. Theorem `same_key` gives the exact equivalence
classes. At either weaker order, replace `BigInt64` by `Float64`.
Two types have equal answers if and only if the resulting types are
equal. Theorem `separates` states the result about the memory order.

These are questions about specification records. JavaScript has no
getter for the no-tear flag. The claim concerns
[`IsNoTearConfiguration`](https://tc39.es/ecma262/2026/#sec-isnotearconfiguration).
Whether a memory event gets that flag also depends on how the access
is performed. There is no claim about scheduling, synchronization or
the traces of concurrent agents.

## Three ways to check the translation

1. The [table reader](../../scripts/ecma-import/element_table.py)
   visits every row, checks the name and intrinsic, and records the
   element type, byte count and optional integer conversion. Width and
   conversion must agree with the description. The [index](../../examples/javascript/README.md#typedarray-constructors)
   links each row to the pinned standard. The model of `TypedArrayElementType`
   and `TypedArrayElementSize` takes the value of the object's
   `[[TypedArrayName]]` slot, the only part of the object they inspect.
2. The [step reader](../../scripts/ecma-import/element_model.py)
   produces both a [decision tree](../../examples/javascript/choice_rule.hthr)
   and specialized [Heather functions](../../examples/javascript/typed_array.hthr).
   For example, `IsUnsignedElementType` searches a list of tags in one
   and matches directly on the element type in the other. The generated
   proof relates the two for every input. The no-tear rule calls the
   interpreted classifiers on one side and their compiled versions on
   the other. A [separate reader](../../scripts/ecma-import/element_tree.py)
   translates ESMeta's four structured decisions. ESMeta leaves both
   table lookups as text. Only the ecmarkup reader extracts the rows.
3. The [classification laws](../../examples/javascript/element_laws.hthr)
   independently calculate the three predicates from the conversion
   column. A wrong tag can survive a compiler check if both the tree
   and its compiled form use it. It still has to agree with the
   conversion column. The [mutation tests](../../scripts/ecma-import/test.py)
   change both sides, as well as changing just the compiled function.

## Comparing editions

The [release](https://tc39.es/ecma262/2026/#sec-isnotearconfiguration)
permits the BigInt case when the order is neither `init` nor `unordered`.
The [reviewed draft](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html#L45512-L45525)
requires `seq-cst`. The [review tool](../../scripts/ecma-import/review.py)
generates separate definitions and checks their agreement for all
element types and all orders. Adding an order would require revisiting
the proof. The comparison also checks the constructor table in both
directions even if the text of the lookup steps is unchanged.

```sh
scripts/ecma-import/translate.py --show IsNoTearConfiguration
scripts/ecma-import/translate.py --uses IsBigIntElementType
target/release/heather check examples/javascript/element_identity.hthr
python3 scripts/ecma-import/test.py -k element
```
