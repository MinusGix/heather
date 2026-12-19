---
title: `_` cannot stand for an argument the elaborator could infer
status: open
labels: [frontend,elaboration,ergonomics]
area: language
created: 2026-12-19
updated: 2026-12-19
---

`_` cannot stand for an argument the elaborator could work out. Lean writes
it wherever the value follows from the types around it, and the x86-64 model
does so throughout, mostly for a width:

```lean
def rmw (who : RmwKind) (loc : Loc) (f : Bits n → Bits n) : Prog (Bits n) := do
  pure (Bits.zext n (← request (.rmw who loc fun old => Bits.zext _ (f (Bits.zext n old)))))
```

Here `_` is `8 * loc.length`, the width of the bytes the request returns. In
Heather the same argument is refused:

```heather
fn mk32() → Reg(B32) { Low(_, Rax) }
// error[resolve/unbound]: unbound name `_`
```

What the copy does now (`lib/x86/README.md` §2): the importer writes the term
Lean found (`old.zext(8 * loc.len())`). That is correct, but it puts in the
copy a computation the source left to the reader's types, and where Lean
found a long term the copy carries all of it.

Wanted: `_` as an argument, solved by unification like an implicit one, and
refused with the usual unsolved-variable message when nothing determines it.

## Log
