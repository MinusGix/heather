# elab/unsolved-goals

A declaration raised goals (`?name` holes, `decreases` obligations, `calc`
steps) and no `on` statement discharged them. Each goal is listed with its
statement and the context it is proved in: a goal raised in a `match` arm
sees that arm's binders, which is not what is lexically visible at the
`on`.

## What to do

- Discharge each at the end of the block: `on ?name := proof;`
  (`docs/proof-guide.md` §2).
- A `decreases` obligation is discharged the same way; the listing gives
  the `on` line that names it.
- With `heather check --format json`, the diagnostic's `goals` array has
  each goal's name, statement, context and position as data.
