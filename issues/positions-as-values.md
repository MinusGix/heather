---
title: Positions as values: a struct that refers into itself, and tokens
status: open
labels: [design,language]
area: language
created: 2026-12-24
updated: 2026-12-25
---

In the ownership check a place is a path: a field, an element, and so on inwards. Paths are plain data. Two questions from Minus (2026-12-24) ask for the same thing, a position *without* ownership:

- A struct with a reference into itself, "which Rust can't neatly do".
- "Whether we should be able to use places as things-in-of-themselves for other types that aren't ownership-based", as with ghost tokens.

None of this is tried yet.

## A struct with a reference into itself

```heather
struct Document { text: List<u8>, title: &{text} [u8] }
```

Rust refuses it, since a reference is an address there, and an address may be wrong once the struct has moved. A path isn't: "bytes 3 to 9 of `text`" stays right wherever `text` lies. So the struct could mean what one can write today:

```heather
struct Document {
    text: List<u8>,
    start, length: u32,
    inside: start + length ≤ len(text)
}
```

Reading `title` is an addition, with no test when the program runs, since `inside` is proved. Moving or copying the struct needs nothing.

**What one can do with it:**

- *Change a byte of `text`:* fine. `title` then shows the new byte, as the value says.
- *Shorten `text`:* `inside` has to be proved again, or `title` gets a new value in the same step.
- *Lend `title` for writing:* `&mut d.title` is `&mut d.text[start..][..length]`, for which the check has everything.

**Open:** whether `&{text} [u8]` in a struct should be a short way to write this, or whether a type `Within(text)` in the library is enough. The second needs nothing new in the language.

## Positions for other things

`Within(xs)` is a position in `xs` as an ordinary value: a number, and a proof that it is in range. Others of this kind stand in the designs already:

| | What it says | Where |
| --- | --- | --- |
| `Index(ring)` | this number is a node of *this* ring and not of another | [§4 of the ownership design](../docs/language/ownership-k1-design.md#4-things-that-arent-trees) |
| `Spot(table)` | place `at` of the table is still free | §9 there |
| `Reading(buf)` | Linux may still write into `buf`, so it can't go away | §9 there |

The last two are tokens: they must be used once, and one of them has no value when the program runs. Ownership can do "used once" already, for a type that owns something. What isn't clear is whether a token that owns *nothing* and exists only for the proof needs a rule of its own.

## Done when

`Document` and one token (`Spot`) are written as ordinary library types in a sketch, with a function that changes `text`. Then it shows whether the language lacks anything.

## Log

- 2026-12-25: `Within(xs)` is called `Index(xs)` (Minus). A trial with three programs, and what happens to a place when the list changes: [the design](../docs/library/index-design.md), [the files](../examples/index-sketch/index.hthr). `Document` above would be two gaps of `text`, and after each operation on `text` both `follow`. That isn't tried, and neither is a token.
