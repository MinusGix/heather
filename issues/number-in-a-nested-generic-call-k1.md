---
title: Let a number in a nested generic call wait for its type
status: open
labels: [k1,elaborator,ergonomics]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-22
---

A number passed to a generic function waits for its type (`argument` and
`is_open_number` in `crates/elab-v2-arena/src/lib.rs`). That works for one call.
When the call is itself inside something generic, or is the operand that tells
an operator's type, the number becomes a `Nat` too early. With `import
std::word;` and

```heather
fn same<A>(x: A) → A { x }
fn pick<A>(x: A, y: A) → A { x }
struct Box<A> { item: A }
fn box<A>(x: A) → Box<A> { Box::mk(x) }
fn needs<A>(x: A, y: A, h: y == x) → A { x }
```

each of these is refused with "type mismatch":

```heather
fn nested → u8 { same(same(1)) }
fn nested_box → Box<u8> { box(same(1)) }
fn added(y: u8) → u8 { same(1) + y }
fn sum_of → u8 { pick(1, 2) + 3 }
fn boxed(y: u8) → u8 { box(1).item + y }
fn stated(x: u8, h: x == 1) → u8 { needs(1, x, h) }
```

`same(1)`, `y + same(1)` and `Some(same(1))` work. In `stated`, a later argument's
type mentions the number, so it isn't left open. Writing the type helps:
`same((1: u8))`.

The encoder session is making one mechanism out of the ways in which arguments
wait. Do this after that. `docs/native/compiler-design.md` §5 describes numbers.
