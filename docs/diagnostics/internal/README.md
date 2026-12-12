# internal: heather itself failed

- `internal/panic`: heather panicked. This is a bug in heather, not in the
  source it was checking, and the exit code is 4. The panic message and
  where it was raised are printed just above the report. Verdicts printed
  before it stand; nothing after it was checked.

Please file it: the command line, the panic message, and the source if it
can be shared (`scripts/issue new` in this repository). Running it again
with `RUST_BACKTRACE=1` adds the backtrace. The run's record
(`heather show run:last`) keeps what it reported before the panic.

A panic is never a refusal: a refused declaration is an ordinary
diagnostic with exit code 1, and an elaborator error with no better code
is `elab/internal` or `elab/unclassified`.
