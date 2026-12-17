# `.k0` conformance corpus

Certificates that every `.k0` reader must classify the same way. `MANIFEST.tsv`
gives, for each file, the exit status both command-line checkers must return
(0 every declaration verified, 1 a declaration rejected or skipped, 2 not a
well-formed certificate), the verdict of each declaration in order, and the
exit status of the K0.5 executable given the file on its standard input.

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

## The K0.5 column

`crates/cli/tests/k0_5_elf.rs` emits the K0.5 executable
(`heather export k0 --emit-k0-5`) and runs it on every file. K0.5 exits 0 when
every declaration verified, 20 when one was rejected, 21 when one was skipped,
30 and up when its text parser refused the input, and 1 to 3 when its binary
reader did: input that does not begin with the four bytes `k0 1` is read as the
binary `.k0b` form, not as text.

The test requires K0.5 to agree with the other two wherever they accept or
reject, with the same count of each verdict in its summary. Where they call a
file malformed K0.5 must refuse it too, except for the files below, which it
accepts today. Each is a gap in K0.5, not a second opinion about the grammar
(`issues/k0-5-input-validation.md`):

| File | What K0.5 does |
|---|---|
| `m_no_bytes` | Empty input is read as a binary certificate of no declarations: exit 0, having checked nothing. |
| `m_empty`, `m_nodes_only` | A certificate that declares nothing: exit 0, having checked nothing. |
| `m_dup_name` | Names are not compared, so two declarations may share one. |
| `m_cr_only_line` | A line holding only carriage returns is skipped. |
| `m_number_u32_overflow` | A variable index of 2^32 is read into a 64-bit field; nothing refers to the node, so nothing is checked against it. |

Until those are closed, exit status 0 from K0.5 means "every declaration
verified" only for input that begins with `k0 1` and whose summary reports at
least one verified declaration; and its theorem
(`k0_5_start_sound::k0_5_start_strict_sound`) is about such input only.
`scripts/k0-5-check <k0_5> <file.k0>` runs it with those conditions checked,
and refuses a repeated name as well; the same test holds the script to the
corpus.
