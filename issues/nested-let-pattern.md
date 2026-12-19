---
title: A let cannot take a nested tuple pattern apart
status: open
labels: [frontend,syntax,ergonomics]
area: language
created: 2026-12-19
updated: 2026-12-19
---

A `let` takes a flat tuple pattern apart (`let (a, b) = p;`, also with `<-`),
but not a nested one:

```heather
fn a2(p: Pair<Nat, Pair<Bool, Nat>>) → Nat {
    let (a, (b, c)) = p;
    // error[parse/syntax]: expected pattern binder, found LParen
    if b { a } else { c }
}
```

Lean's `(a, b, c)` is `(a, (b, c))`, and the x86-64 model binds such tuples
in 8 places, most where an instruction reads several registers at once:
`let ((rip, cs), rflags, rsp, ss) ← par (par (word 1 rip) (word 2 cs)) (par flags stack)`.

What the copy does now (`scripts/lean-import/translate.py`, `tuple_stmts`):
the inner tuple, or the rest of a longer one, is named and taken apart by a
`let` of its own, `let (a, v) <- e; let (b, c) = v;`. The same, one line per
level.

Wanted: a pattern inside a `let`'s tuple pattern, as in a `match` arm.

## Log
