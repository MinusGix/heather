# termination/unproved

A recursive call, or a pass of a loop, must decrease a measure, and the
elaborator could not show that it does; or a `while` has no measure, so it
may go round forever.

## What to do

- Structural recursion needs no measure, and one is inferred for common
  shapes (a `Nat` parameter, a `List`'s `len()`, a word's `toNat()`, with
  `omega` imported). For anything else write `decreases e`, or
  `decreases (m, n)` for a lexicographic measure; each call's obligation is
  closed automatically or left as a goal to discharge with `on`
  (`docs/proof-guide.md` §2,
  `docs/language/recursion/termination-measures-design.md`).
- A recursion that varies another parameter returns a function, with the
  matched parameter first (`docs/proof-patterns.md` §4).
