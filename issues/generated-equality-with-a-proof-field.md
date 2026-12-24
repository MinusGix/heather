---
title: Generate equality for a struct that carries a proof about its fields
status: open
labels: [elaboration,metaprogramming]
area: language
created: 2026-12-24
updated: 2026-12-24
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
