---
title: Lend a place to a function with &mut in K1
status: open
labels: [elaborator,syntax]
area: heather-in-heather
created: 2026-12-22
updated: 2026-12-22
---

`&mut` parameters and lending at calls (`swap(&mut p, &mut u.left)`) worked before the
K1 cutover and don't now. A parameter `x: &mut Nat` is refused with "unknown name
`RefMut`", and `bump(&mut n)` with "expected if without a capture", which names
neither the construct nor what to write instead. `mut x` in a parameter is accepted
and stays local to the function.

[Programs and the outside world](../docs/language/outside-world-design.md) (§6 and §8) depends on it: it is how a
function writes to a file without returning it by hand.

## Meaning

As in section 24 of [the sequencing design](../docs/language/sequencing-surface-design.md):
the parameter's new value comes out next to the answer, and the call puts it back in its
place. No references exist in the kernel.

- Places are a `let mut`, a parameter that was lent, and their fields.
- Overlapping places in one call are refused, with a message that names both.
- `self: &mut T` works with `x.f.method()`.
- A lent parameter can be used in loops, `match` arms and early returns.
- A callback that lends what it captures (`map(xs, |x| w.write(x))`) passes that
  as state. It can be a second step.

## Done when

`greet`, `cat` and `buffered` in `examples/compiler-sketch/world.hthr` are written
with `&mut` and their proofs still hold.
