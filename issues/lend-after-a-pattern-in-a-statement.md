---
title: "In a theorem's statement, a variable can't be lent after a `let` with a pattern"
status: open
labels: [elaborator, syntax]
area: language
created: 2026-12-24
updated: 2026-12-24
---

```heather
fn f(x: &mut Nat) → Nat { x := x + 1; x }
theorem a(x: Nat): { let was := x; let (p, _) := (1, 2); let y := f(&mut x); y = was + p } { Refl() }
```

```
error: `x` can't be changed here, since this may run later, more than once or not at all. Make the call a
statement of the block, or of an `if`, `match` or loop in it
```

The same block is fine as the body of a function: `fn g(x: &mut Nat) → Nat { let (p, _) := (1, 2); let y := f(&mut x); y + p }`.
The message is wrong too, since the call is a statement of the block.

Seen in the theorems of `std::world` about programs that give back a pair, as `Buffered::close` does.

## Workaround

Bring the pattern behind the last call that lends, or write `let p := (…).fst;`.

## Done when

`a` checks as written.
