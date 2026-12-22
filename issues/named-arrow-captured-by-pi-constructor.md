---
title: A constructor named Pi captures (x: A) -> B
status: open
labels: [frontend,elaboration,naming]
area: language
created: 2026-12-22
updated: 2026-12-22
---

A constructor named `Pi` captures the arrow with a named variable:

```heather
inductive Term { Var(n: Nat), Pi(a: Term, b: Term) }
theorem f: (n: Nat) -> n == n { |n| Refl() }
```

```
error: type mismatch
theorem f: (n: Nat) -> n == n { |n| Refl() }
           ^^^^^^^^^^^^^^^^^^
expected: Term
   found: Nat -> Type
```

The parser writes `(n: Nat) -> B` as a call to the *name* `Pi` (`self.head(span, "Pi")` in `crates/syntax-v2/src/parser.rs`), and the elaborator finds the constructor first.
`Nat -> B` without a name works in the same file, and so do parameters in a header: `theorem f(n: Nat): n == n`.

`lib/k1` has such a constructor (`lib/k1/kernel/expr.hthr`), so none of its importers can write the named arrow. Found by the test that reads printed statements back.
That test prints statements with a header, so it no longer runs into this. But a goal can still show `(n: Nat) -> …` there, and that text can't be pasted back.

Source syntax shouldn't go through a name that a file can define. Possible fix: a separate expression for the arrow, or a head name that no source can spell. The parser makes
`Exists` and `Not` the same way, and those are meant to be found by name.
