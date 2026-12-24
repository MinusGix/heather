---
title: "[1, 2, 3] where an array [ℕ; 3] is wanted"
status: open
labels: [surface, methods, vectors, lost-in-cutover]
area: language
created: 2026-11-13
updated: 2026-12-24
milestone: [none]
---

`Array<A, n>`, or `[A; n]` as in Rust, is a list of exactly `n` items ([array.hthr](../lib/std/data/vec/array.hthr)). It has `v[i]`, `v[i] := x`,
`v.at(i)`, `v.put(i, x)`, `v.push(x)` and `v.rev()`, and nobody writes the length at a call. One thing is left. A list doesn't become an array where one is wanted:

```heather
import std::core; import std::num; import std::data;
def a: [Nat; 3] = [1, 2, 3];              // refused: type mismatch, expected: [Nat; 3]
def b: [Nat; 3] = Array::of([1, 2, 3]);   // checks, and with [Nat; 4] it says what is wrong
```

The class that lets `{1, 2, 3}` be a set should do it for this too, with an error if the length is wrong ([[collection-literal-spread]]).

**Decided by Minus:** the name is `Array<A, n>`, with Rust's short form. `Vector` gets a type of its own for linear algebra (2026-12-24, question 409).
`at`, `put` and `get` "should obviously be on the type" (2026-11-13). `Vec<A>` is the list that grows, in `lib/std/memory/vec.hthr`.

Structs of fixed arrays in the native compiler want the same type. See `docs/native/compiler-design.md` before choosing how it is represented.

**Other types in the old form,** a type in `<…>` and a size in round brackets. `Buffer<A>(n)` is being changed. Next to it are `Slots<A>(n)` (18 times), `Marked<A>(n)` (84),
`Table<K, V>(homes, room)` (100) in `lib/std/memory`, and `Counted<A>(count)` (8) in `parse/repetition.hthr`.

## Done when

The definition of `a` checks. Done on 2026-12-24: the type, `[A; n]` in source and in goals, and the methods.

The text before the move to K1: `git show legacy-final-2026-12:issues/methods-on-the-vector-type.md`.
