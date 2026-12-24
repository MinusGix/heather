---
title: A class can prove a law of its parent
status: open
labels: [traits,classes,ergonomics,design]
area: language
milestone: [none]
created: 2026-10-23
updated: 2026-12-24
---

A class can give a field a default from its own other fields. A class that extends it can't yet say how
a field of the *parent* follows from the new ones:

```heather
import std::core;
class S<A> { zero: A, add: A → A → A, zl: (x: A) → add(zero, x) = x }
class R<A> extends S<A> { neg: A → A, zl := λ x => ?g }
```

```
error: expected :, found `:=`
```

The example that pays: in a ring, `0 * x ≈ 0` follows from subtraction and the distributive law. `Semiring` needs
it as a field, because a semiring has no subtraction. So today every instance of `Ring` proves it again for its
type, for `Int`, `Rat` and words, and `CReal` will too. The class could prove it once.

## Wanted

- `extends S<A>` and then `zl := …` in the body. The proof may use the other fields of the instance, old
  and new, by their short names.
- An instance may leave the field out, or give its own.
- For a field that is a law, two proofs never need to agree. For a field that is data, the second value would have to be
  equal to the first, so allow only laws at first.
- Arend also lets two laws default to each other, so that an instance proves the easier one. That can wait.

The question to settle is what happens when `Semiring<Int>` is declared first and `Ring<Int>` later: the parent already has its
value, and nothing needs to be filled.

Where the idea comes from: `docs/surveys/arend-survey.md`, section 4.

## Done when

`Ring` gives `zero_mul` and `mul_zero`, and the instances for `Int`, `Rat` and words no longer do.

The text before the move to K1: `git show legacy-final-2026-12:issues/class-inherited-field-implementations.md`.
