# check: what a check was asked to establish

Errors of the run's own requests rather than of a file's contents.

- `check/only-unmet`: `--only` named a declaration no module of the closure
  declares. `--only` takes `name` for the root module's declarations and
  `module::name` for another module's.
- `check/only-no-image`: `--only` elaborates the named declarations over
  the module's last stored image, and the store has none over these
  dependencies. Check the file whole with the cache once (`heather check
  -P inner <file>`), then probe again. A declaration target (`heather check
  -P inner list::List::len_append`, `file.hthr:<line>`) does that itself:
  the module is checked whole, with a `cache:` notice saying so, and the
  next probe replays the rest. A module whose image the store refused as
  too large cannot be probed either way; that run said so (`cache: could
  not store module …`).
- `check/forbidden-axiom`: under `--deny-axioms`, a declaration depends on a
  user axiom. `heather axioms <decl> <file>` prints the path from the
  declaration to the axiom.
