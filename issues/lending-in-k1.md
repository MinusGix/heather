---
title: Lend a place to a function with &mut in K1
status: open
labels: [elaborator,syntax]
area: heather-in-heather
created: 2026-12-22
updated: 2026-12-24
milestone: [nc-ownership]
---

`&mut` works in K1: in parameters, at calls, in methods and in class fields.
[The proof guide](../docs/proof-guide.md#lending-with-mut) says how to use it, and
[lending.hthr](../crates/k1-cli/tests/lending.hthr) shows what each form computes. The issue stays open for elements of a list.

[Programs and the outside world](../docs/language/outside-world-design.md) (§6 and §8) depends on it: it is how a
function writes to a file without returning it by hand.

## Meaning

A function that takes `x: &mut A` takes an `A`. It returns its answer and then the new value, as a `Pair`. The call puts the new value back in
its place. There are no references, and the kernel has nothing new.

- Places are a `let mut`, a parameter that was lent or is `mut`, and their fields, at any depth.
- Overlapping places in one call are refused, with a message that names both.
- `self: &mut T` works with `x.f.method()`.
- A lent parameter can be used in loops, `match` arms and recursion.
- A theorem can lend in its statement and in its proof. Both go through the same code as programs
  ([lend.rs](../crates/elab-v2-arena/src/lend.rs)).
- A callback that lends what it captures is a record that one writes (`Closure` in
  [world.hthr](../examples/compiler-sketch/world.hthr)). There is no inference for it.

`greet`, `cat` and `buffered` in `world.hthr` are written with `&mut`, and all its proofs hold.

## What is left: `&mut xs[i]`

It is refused today, and the message says to copy the element. It needs three things:

1. **A target in the library**: "`xs` with another element at `i`", for each type that has `xs[i]`. For a record that is its constructor.
2. **A reason that two places are apart.** For fields, different names are enough. For `f(&mut xs[i], &mut xs[j])` it is a proof of `i ≠ j`,
   found by `omega` from the hypotheses in scope, or given.
3. **A bound.** Without `i < len(xs)` there is no element to lend. So the call has to find that proof as well.

The first is small. The other two make a call depend on a proof search, which fields never do.

## Done when

`&mut xs[i]` works, or is given up with a reason. Everything else that this issue asked for is done.

## From merged issues

- [[parameter-modes-later]]: two elements at once, which is point 2 above. Its other wishes work today: a condition may
  lend (`if next(&mut t) { t } else { … }`), and a statement that would lose an answer is refused with "`next` also gives
  an answer, which would be lost here". The index of `f(&mut xs[i], &mut i)` has to be read once, before the call
  ([the design](../docs/language/ownership-k1-design.md), §8).
