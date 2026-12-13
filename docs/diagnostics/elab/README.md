# elab: elaboration

Codes for what the elaborator refused before anything reached the kernel.

- `elab/type-mismatch`: a term's type is not the one expected where it stands.
- `elab/cannot-infer`: an implicit argument could not be inferred.
- `elab/arity`: a declaration given more or fewer arguments than it takes.
- `elab/unsolved-goals`: a declaration left `?goals` no `on` discharged.
- `elab/duplicate`: a name, clause or arm given twice.
- `elab/out-of-fuel`: elaboration-time evaluation (a tactic, a host query)
  ran out of its budget.
- `elab/internal`: an elaborator invariant failed; a bug in Heather.
- `elab/unclassified`: an error no code describes yet.
