# elab/internal

An elaborator invariant failed. The message (usually starting `internal:`)
names the invariant; the file is not wrong for producing it, even if it is
also wrong in some other way.

## What to do

- File it with `scripts/issue`, with the smallest file that reproduces it
  and the message.
- Meanwhile, rewriting the expression around the reported span (naming an
  intermediate with `let`, annotating a type) usually takes the elaborator
  down another route.
