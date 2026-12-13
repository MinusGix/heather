# kernel: the kernel refused a declaration

The elaborator produced a term and the kernel, which checks everything the
elaborator says, did not accept it.

- `kernel/out-of-fuel`: conversion ran out of its budget before deciding.
- `kernel/universe`: a universe level is wrong or out of scope.
- `kernel/refused`: any other refusal (an unbound or misspelled global, a
  layer, a substitution shape).
- Two types that do not convert are `conv/mismatch`.

A `kernel/refused` or `kernel/universe` on a file that elaborated is almost
always an elaborator bug rather than a mistake in the file: the elaborator
should have refused first, with a better message. File it with
`scripts/issue`, with the file.
