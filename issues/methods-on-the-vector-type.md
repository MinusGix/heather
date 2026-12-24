---
title: "Vec: a list of known length, with [A; n], literals and methods"
status: open
labels: [surface, methods, vectors, lost-in-cutover]
area: language
created: 2026-11-13
updated: 2026-12-24
milestone: [none]
---

A list of a known length is `Vector<A>(n)`, in `lib/std/data/vec/vector.hthr`. Its functions are free, and most
take the length by hand: `vector_index(n, v, i, h)`, `snoc(n, v, x)`. The old language had a type `[A; n]` for it, with
literals and methods: `v.at(i)`, and `[1, 2, 3]` where a `[Nat; 3]` was wanted. Today:

```heather
import std::core; import std::num; import std::data;
def a: [Nat; 3] = [1, 2, 3];
```

```
error: define Vec in scope to use [T; n]
```

**Decided by Minus, 2026-11-13:** the type is called `Vec`, though Rust uses the word for something else.
`vector_at`, `vector_put` and `vector_get` "should obviously be on the type".

## Wanted

- `Vec<A, n>` in the library, so that `[A; n]` works. The parser and the elaborator already look for that name.
- The functions as its methods, with the length found: `v.at(i)`, where `i < n` is proved from the scope, `v.put(i, x)`,
  `v.push(x)`.
- `[1, 2, 3]` as a `[Nat; 3]`, with an error if the length is wrong ([[collection-literal-spread]]).
- `v[i]` as for lists.

Structs of fixed arrays in the native compiler want the same type. See `docs/native/compiler-design.md` before
choosing how it is represented.

## From the audit of 2026-12-24

- 69 files of the old library used `[T; n]`, so this is one of the forms that is missed most. In the old kernel it was a type of its own. That isn't wanted again (`docs/kernel/minimal-core-redesign.md`): a type of the library is enough.

## Done when

The example checks, and `lib/std/data/vec/vector.hthr` has no function that asks for the length it could find.

The text before the move to K1: `git show legacy-final-2026-12:issues/methods-on-the-vector-type.md`.
