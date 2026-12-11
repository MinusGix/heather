# check: what a check was asked to establish

Errors of the run's own requests rather than of a file's contents.

- `check/only-unmet`: `--only` named a declaration no module of the closure
  declares. `--only` takes `name` for the root module's declarations and
  `module::name` for another module's.
- `check/forbidden-axiom`: under `--deny-axioms`, a declaration depends on a
  user axiom. `heather axioms <decl> <file>` prints the path from the
  declaration to the axiom.
