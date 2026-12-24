---
title: "Vector<A, n>: a list of known length, with [A; n], literals and methods"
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

**Decided by Minus:** it is written `Vector<A, n>` (2026-12-24, like `Matrix<K, m, n>`). `vector_at`, `vector_put` and `vector_get` "should obviously be on
the type" (2026-11-13). The name was to be `Vec` then. Since then, `Vec<A>` is the list that grows, in `lib/std/memory/vec.hthr`.

## Wanted

- `Vector<A, n>` in the library, so that `[A; n]` works. The parser (`parser.rs`) and the elaborator (`primitive.rs`) look for the name `Vec` and have to look for `Vector`.
- The functions as its methods, with the length found: `v.at(i)`, where `i < n` is proved from the scope, `v.put(i, x)`,
  `v.push(x)`.
- `[1, 2, 3]` as a `[Nat; 3]`, with an error if the length is wrong ([[collection-literal-spread]]).
- `v[i]` as for lists.

Structs of fixed arrays in the native compiler want the same type. See `docs/native/compiler-design.md` before
choosing how it is represented.

## Who uses `Vector<A>(n)`

Read from the text on 2026-12-24. Nothing has changed yet. The type is written 188 times in 14 files, all in `lib/std`. `lib/x86`, `lib/native`, `lib/k1`, `lib/c0`,
the examples and the Rust tests don't write it.

| File in `lib/std` | `Vector<A>(n)` | Uses of the functions in `vector.hthr` | What for |
|---|---|---|---|
| `data/vec/vector.hthr` | 38 | | The type and 49 functions and theorems |
| `sys/machine/list_path.hthr` | 38 | 17 | A piece of a list as something to read and write |
| `sys/machine/memory.hthr` | 29 | 8 | `k` cells read from memory or written to it |
| `data/bitvec/bytes.hthr` | 21 | 41 | A word as its bytes |
| `sys/machine/part.hthr` | 21 | 13 | One element of an array in memory |
| `sys/machine/vector_path.hthr` | 17 | 18 | One element of a vector as something to read and write |
| `sys/machine/stored.hthr` | 10 | 39 | How an array lies in memory |
| `sys/machine/footprint_frame.hthr`, `access_frame.hthr`, `part_path.hthr`, `laid.hthr` | 4, 3, 2, 1 | 8, all in `part_path` | Theorems about writes, and one instance |
| `crypto/sha2_stream.hthr` | 2 | 10 | The bytes of a word |
| `data/bitvec/core.hthr` | 1 | 2 | `from_bits` |
| `algebra.hthr` | 1 | 0 | One theorem about sorting |

- **The type can change by itself.** Each of the 188 has its size, so there is no `Vector<A>` that stands for a function of the size. A script can write `Vector<A, n>` for each, and
  the functions keep their arguments. The declaration becomes `fn Vector<A, n: ℕ> → Sort`, as the one in `linear/matrix.hthr` is written.
- **The functions are the larger part:** 156 uses outside of the file, most with the length written by hand. That is the rest of this issue.
- No open branch changes the type or these lines. `claude/matrices` has another line of `algebra.hthr`.

**There are two types called `Vector`.** The other one is in `lib/std/linear/matrix.hthr`, a matrix with one column. Today they look different, `Vector<A>(n)` and `Vector<n, K>`. With the
new order both are `Vector<K, n>`:

```heather
import std::data::bitvec;      // brings the list of n items along, as 1,019 modules have it
import std::linear::matrix;    // the matrix with one column
def x: Vector<ℕ, 3> = …;       // which one? An error: the name is ambiguous
```

No module has both in reach now, so nothing breaks. The first that computes with words and matrices will meet it. To decide: may both keep the name, or does one get another?

**Other types in the old form,** a type in `<…>` and a size in round brackets. `Buffer<A>(n)` is being changed. Next to it are `Slots<A>(n)` (18 times), `Marked<A>(n)` (84),
`Table<K, V>(homes, room)` (100) in `lib/std/memory`, `Counted<A>(count)` (8) in `parse/repetition.hthr`, and `ListVector<A>(n)` (2) in `data/list/list.hthr`, a second type for a list of known length.

## From the audit of 2026-12-24

- 69 files of the old library used `[T; n]`, so this is one of the forms that is missed most. In the old kernel it was a type of its own. That isn't wanted again (`docs/kernel/minimal-core-redesign.md`): a type of the library is enough.

## Done when

The example checks, and `lib/std/data/vec/vector.hthr` has no function that asks for the length it could find.

The text before the move to K1: `git show legacy-final-2026-12:issues/methods-on-the-vector-type.md`.
