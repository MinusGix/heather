---
title: Records and choices in buffers, as parameters and in loops
status: open
labels: [ownership, native, bytes-level, ergonomics, lost-in-cutover]
area: heather-in-heather
milestone: [nc-reader, nc-ownership]
created: 2026-12-05
updated: 2026-12-24
---

Real programs hold lists of records and pass choices around: a list of tokens, an
array of points, a parser state. The new compiler can't store or pass them yet.

```heather
struct Point { x: u64, y: u64 }
fn first_x(ps: List<Point>, h: 0 < len(ps)) → u64 { ps[0].x }

inductive Color { Red, Green, Blue }
fn code(c: Color) → u64 { match c { Red => 1, Green => 2, Blue => 3 } }
```

`by read` refuses both: "`read` can't make code for `arg1`: this is matched on, but it is
not there at run time. A choice between constructors can't be passed or stored, only
matched on where it is made."

What works: a record of words as a parameter and as a result, also with fields of
different sizes, and a choice as a *result* (`→ Color`, `→ Option<u64>`).

## What should happen

- `Color`, `Option<u64>` and other choices are parameters, loop variables, and fields
  of records. A choice without data is a tag in one word.
- `List<Point>` is one block. `ps[i].x` is one load, and `ps[i].x := v` one store.
- Fields of different sizes work, packed without gaps or laid out as C does.
  [[layout-first-order-description]] says how one chooses.
- A `match` on a choice is a chain of tests at first. For many constructors it is a jump
  table. A `Bool` function written with `match` gives a condition, and no 0 or 1 in between.
- When a value of the field's type is impossible (a null pointer, a word above a bound),
  the choice needs no extra word for its tag.

A caller that waits for it: the roads of [Kruskal's algorithm](../bench/programs/kruskal/kruskal.hthr) are a `List<Road>` with `struct Road { cost: u32, a: u32, b: u32 }`. The program has this form first, and a second one with
three lists, which compiles ([[spanning-forest-as-machine-code]]). `List<Pair<u32, u32>>` is refused in the same way.

## Things that went wrong before

- C packs two narrow fields of a small record into one register, and gives back more
  than two words through an address. Our own calls use a register for each field. An
  exported function has to follow C.
- Reading a tag from memory gives any number. A number that names no constructor
  must not reach the `match`, so a choice from outside is tested or comes with a proof.
- The number of elements is the length in bytes divided by the size of a record. For a
  size such as 12 that is a division, so pass the number of elements.
- An `if` with a store in one arm has to work in the middle of a function.

## From the audit of 2026-12-24

- The old library asked for the layout of a struct with one word before it, `laid record P { … }`, in 22 places. `laid` is still read and means nothing ([[forms-that-are-read-and-ignored]]).

## Done when

The two functions above compile, and so does a loop that counts the red points in a
list of records with a colour, an 8-bit field and a 64-bit field.

The old toolchain had this for `owned fn`:
`git show legacy-final-2026-12:lib/_tests/lang/ownership/owned_mixed_record_list_tests.hthr`.

The text before the move to K1: `git show legacy-final-2026-12:issues/owned-packed-records-followups.md`.

## From merged issues

- [[runtime-record-function-limits]]: A record that is held in memory and changed there: a store in an arm of an `if` in the middle of a function, a function of the record called from a loop that only reads it, a field that is an array, and the old value of a field read after a call that changes the record.
- [[span-function-several-words]]: A compiled caller of a function that returns a choice or several words, and a loop that ends with several words.
- [[runtime-reflect-list-match]]: A `match xs { Nil => …, Cons(h, t) => … }` is refused for a buffer with "this takes a buffer or word apart one piece at a time. Use a loop over its places", which is a good message. For a list that is stored as cells it would be the natural code ([[datarepr-separation]]).
