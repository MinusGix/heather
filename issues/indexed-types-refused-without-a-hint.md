---
title: An indexed type written with Type or with an implicit field is refused without a hint
status: open
labels: [diagnostics,elaborator]
area: language
created: 2026-12-24
updated: 2026-12-24
---

Three ways to write an indexed type that a newcomer tries first are refused, and no message says what to write instead:

```heather
inductive Vect<A>: ℕ → Type { … }                          // expected small family
inductive Vect<A>: ℕ → Sort { VCons({ n: ℕ }, x: A, …) … } // unsupported constructor, at the whole declaration
inductive Vect<A>: ℕ → Sort { VNil: Vect(0) }              // the parameter has to be written: Vect(A, 0)
```

This is accepted:

```heather
inductive Vect(A: Type): ℕ → Sort {
    VNil: Vect(A, 0),
    VCons(n: ℕ, x: A, rest: Vect(A, n)): Vect(A, Succ(n))
}
```

The checks are in `crates/elab-v2-arena/src/nominal.rs`. `Type` after the colon is what goals print, so it should be read there, as `Sort` is.

## Done when

`: ℕ → Type` is accepted, and the message for `{ n: ℕ }` stands at the field and says that a constructor's fields are written without braces. Whether braces should be allowed there is a question of its own.
