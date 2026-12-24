---
title: With underscores, a theorem about the wrong kind of number is refused without a place
status: open
labels: [k1,elaboration,diagnostics]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

`lt_of_le_of_lt` is a theorem about `Int`. Used for `Nat`, the message is good if the arguments come first, and says nothing if there are `_`:

```heather
import std::num;

theorem small(a, b, c: Nat, h: a <= b, g: b < c): a < c { lt_of_le_of_lt(_, _, _, h, g) }
```

```text
error: type mismatch
theorem small(a, b, c: Nat, h: a <= b, g: b < c): a < c { lt_of_le_of_lt(_, _, _, h, g) }
^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
```

The elaborator puts `a: Nat` where the theorem has an `Int`, and only the kernel notices. So there is no expected and found type, and no place inside the proof. `lt_of_lt_of_le` and `le_trans` are about `Nat`, so the mistake is easy to make.

**Done when** the message points at `h` or at a `_`, and says that `Int` was expected and `Nat` found. When a hole gets a value, the types of both should be compared too, as for an argument that is written out.
