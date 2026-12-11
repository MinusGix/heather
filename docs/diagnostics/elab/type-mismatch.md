# elab/type-mismatch

A term stands where a type other than its own is expected: "this has type
`Nat`, but `Bool` is expected here". The elaborator checked it before the
kernel saw it, and the message says what each side unfolds to when that
helps.

## Usual causes

- An argument in the wrong position, or a function applied to one argument
  too few or too many.
- A proposition where a `Bool` is expected, or the other way round: a
  `Bool` verdict is used as a proposition through `b = True` or
  `b.IsTrue()`.
- All-numeral relations default to `Nat` (`docs/proof-guide.md` §7): write
  `Rat::Lt(0, 1)` for another carrier.

## What to do

- Annotate the term (`let x: T = …;`) to see which side is wrong.
- When the two types display the same, the message says so: they differ
  in an implicit argument or a universe; spell the implicit out.
