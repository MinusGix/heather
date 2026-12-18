---
title: An equality test between two comparisons is not read as a Bool
status: open
labels: [frontend,elaboration,ergonomics]
area: language
created: 2026-12-18
updated: 2026-12-18
---

An equality test between two comparisons is refused, though each side has
a decision and the test is in a `Bool` position.

```heather
import bool;
import nat;

fn f(a: Nat, b: Nat, c: Nat, d: Nat) → Bool { (a == b) == (c == d) }
```

```
error[elab/unclassified]: this is a proposition, but a `Bool` is expected here, and it has no `Decide` instance to read its decision as one
```

(`heather check --limits dev -L lib`, 2026-12-18.) Each operand is read as
the proposition `a = b`, so the outer test is an equation between two
types, which nothing decides. With either side already a `Bool` it is
accepted: `(a == b) == flag`, `flag == (a == b)`, and
`(a == b: Bool) == (c == d)`.

The reading wanted: where an operand of `==` or `!=` is itself a comparison
with a decision, it is that decision, as it is as an operand of `&&`.

## Why it matters

"These two conditions hold together or not at all" is written this way.
Rattle's x86-64 model ([[rattle-x86-model-adoption]]) has it in
`Tile.fits`, `(t.rowCount == 0#8) == (t.rowBytes == 0#16)`; the copy
ascribes the left side (`lib/x86/state/tiles.hthr`, marked), and the
importer does so wherever both sides are comparisons.

## Acceptance

- The example is accepted, and reduces as `Bool.eq_bit` of the two
  decisions does.
- The same for `!=`, and for `<`, `<=` operands.
- The marked sites drop `: Bool`.

## Log

- 2026-12-18: Filed while copying `X86/State` for [[rattle-x86-model-adoption]], which is degraded by this one.
