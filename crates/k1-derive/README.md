# What `generate` makes

`generate decidable_eq(T);` makes an instance of `DecEq<T>`, and `generate ext(S);` a theorem that two
values of a struct are equal if their fields are. This crate writes both as terms of the kernel, which
checks them like everything else. Nothing here is trusted.

```heather
inductive Color { Red, Green }
generate decidable_eq(Color);                     // Color::decidable_eq: DecEq<Color>
fn same(a, b: Color) → Bool { a == b }

struct Point { x: Nat, y: Nat }
generate ext(Point);
theorem moved(a, b: Point, h: a.x = b.x, k: a.y = b.y): a = b { Point::ext(a, b, h, k) }
```

## Equality

The instance has two parts, for `List` they are

```text
test  : List A → List A → Bool
cases : (x y : List A) → (R : Bool → Sort) → (x = y → R true) → (¬(x = y) → R false) → R (test x y)
```

`test` is the program that one would write by hand: the same constructor, and then field by field, joined
by `&&`. So it can be compiled, and the kernel evaluates it without looking at a proof. `cases` says that it
is right. It has the same shape, and after each field it goes on with the proof that this field is equal or
isn't. `DecEq::of` in `lib/std/core/equality.hthr` makes the instance from both.

- **A field** is compared by the `DecEq` instance of its type, which the caller finds and hands over
  (`Compared`). [derive_wire.rs](../elab-v2-arena/src/derive_wire.rs) does that with the search that
  every other instance goes through.
- **A type with parameters** gets an instance that asks for one of each parameter:
  `DecEq<A> → DecEq<List<A>>`.
- **The type itself** as a field is compared by recursion.
- `DecEq` is about types in the lowest universe, so the instance is too (`small`).

| Refused | Why |
|---|---|
| a field that is a function, or recursion through one | nothing can compare these |
| a field whose type mentions an earlier field | the two types can differ ([issue](../../issues/generated-equality-with-a-proof-field.md)) |
| types with an index, types declared together | not written yet |
| more than 64 constructors, 16 fields or 8 parameters | the proof has a case for each *pair* of constructors ([issue](../../issues/generated-equality-for-many-constructors.md)) |

`Error` says which field it is, and the elaborator puts its name into the message.

## Extensionality

`S::ext : (a b : S) → a.f₁ = b.f₁ → … → a = b`, after the parameters of `S`. It is a theorem, so nothing
unfolds it. A field can have any type that isn't a function and doesn't mention another field. Where the
type has to be computed to see that, `derive_ext_arena` needs the declarations before it (`prefix`).

## A text

`generate show(T);` isn't made here. [derive_show.rs](../elab-v2-arena/src/derive_show.rs) writes the instance as text, and
it is read like any other declaration.

## Using the crate

`derive_decidable_eq_arena` and `derive_ext_arena` take an arena with the checked declarations, and the
block of the type (`ArenaTarget`). They check what they made, publish it, and give back its slot and its roots.
If something fails, nothing is left in the arena. `derive_ext` does the same with the reference kernel. The tests in
[replay.rs](tests/replay.rs) have both kernels check what was made.

A stored module has a row for each request, in the table `derive::decidable_eq`, `derive::ext` or `derive::show`, with
`target_type_hash` of the block. The elaborator compares the two when it opens the module.
