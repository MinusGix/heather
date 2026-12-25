---
title: DecEq becomes Decidable(=), and Prime::by_test(Refl()) becomes by decide
status: open
labels: [library, classes]
area: language
milestone: [none]
created: 2026-12-25
updated: 2026-12-25
---

`<A: DecEq>` and `<A: Decidable(=)>` both say that one can test `x = y`. Minus agreed on 2026-12-25 that the second one stays, as for every other relation.

`scripts/respell` can't do it, since it only changes what stays the same term. `DecEq` is a class with three fields, `eq_dec`, `eq_bit` and `eq_reflects`, and `Decidable(=)` is a function that gives a `Decide<x = y>`. So another bound is another statement, and a function that uses `A.eq_bit(x, y)` needs another body, which is `if x = y { true } else { false }` or `decided(x = y)`.

It is little work by hand, after the pass over all files. `DecEq` is a bound in six files: `std/num/sub_repr`, `std/text/regex/bytes`, `line_search` and `search`, and `std/data/list/equal` and `mem`. Its fields are used in all but `line_search`, and in `std/core/equality`, which declares it.

- An instance `DecEq<T>` becomes `inst fn T::eq_test({ x, y: T }) → Decide<x = y>`. `DecEq::decides` does that for all of them today.
- `DataDecEq` is another class, for derived code, and stays.

The second one is small, too: `Prime::by_test(Refl())` is in `std/number/prime`, `rsa` and `README.md`, and in `examples/mathematics/matrices`. `by decide` finds the same test. Look first whether it takes longer for the primes in `rsa.hthr`, since it then has to compute the test and not only to compare its result.

## Done when

`class DecEq` is gone, and no proof says `Prime::by_test(Refl())`, or the reason is written here.
