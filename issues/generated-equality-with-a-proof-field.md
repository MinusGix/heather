---
title: Generate equality for a struct that carries a proof about its fields
status: open
labels: [elaboration,metaprogramming]
area: language
created: 2026-12-24
updated: 2026-12-29
---

```heather
struct Percent { value: Nat, small: value <= 100 }
generate decidable_eq(Percent);
```

> `decidable_eq` can't be generated for this type: the type of the field `small` of `Percent` mentions another field

Two such values are equal if their numbers are, provided that any two proofs of `value <= 100` are equal. That holds for `<=` on numbers, for equations between
values that can be compared, and for whatever stands in `Squash`. `Restricted` in `lib/std/num/sub_repr.hthr` is such a type and has its instance written by hand,
with `DecEq::along`.

Without an answer for this one writes the same by hand:

```heather
inst fn equal → DecEq<Percent> { DecEq::along(λ p => p.value, λ x y h => …) }
```

## Wanted

- A field that is a proof, where any two are equal, is left out of the test.
- The class for "any two values are equal" exists already or is made for this. The message names it if the instance is missing.
- `generate ext(Percent);` leaves the field out too: `a.value = b.value → a = b`.

A field that is data and whose type depends on an earlier one, such as `{ n: Nat, xs: Vec(n) }`, is another matter and can stay refused.

## Done when

`Percent` above checks with both generators.

## Log

- 2026-12-29: The JavaScript model in `examples/javascript/values.hthr` needs the specification's identity on binary64 Numbers, including signed zero and a single NaN. With `import std::float::float;` and `import std::tactic::ground;`, `generate decidable_eq(Finite);` stops because `ok` mentions another field. `generate decidable_eq(Float);` also refuses a format value as a parameter. For now `JSNumber::fields_inj` uses `finite_ext` and `ftruth_unique` and gives the projection to `DecEq::along`. Deriving the instance for this family would let the example drop the separate `Fields` type and proof.
- 2026-12-29: Confirmed both refusals on clean master `318cda327d7ef09b6e28eb423b968cdfd4d9985e`.
