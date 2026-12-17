# `.k0` conformance corpus

Certificates that every `.k0` reader must classify the same way. `MANIFEST.tsv`
gives, for each file, the exit status both command-line checkers must return
(0 every declaration verified, 1 a declaration rejected or skipped, 2 not a
well-formed certificate) and the verdict of each declaration in order.

- `cases/ok_*` are accepted, `cases/m_*` are malformed, and `cases/r_*` are
  well-formed certificates of something false or unproved.
- `base/` holds small exports of library theorems
  (`heather export k0 --root <decl> lib/std/data/list.hthr`). The test mutates
  them one token at a time and requires the Rust and Lean checkers to agree on
  every mutant.

`crates/core-kernel/tests/conformance.rs` reads all of it. Its Rust half runs
in every `scripts/test` lane; the Lean half runs when `K0_LEAN_BIN` names a
built `k0_lean`, which `scripts/k0-conformance` arranges.

A new rule in the wire grammar needs a case here, so that a reader which does
not follow it fails a test.
