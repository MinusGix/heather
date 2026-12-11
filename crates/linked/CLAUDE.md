# `crates/linked` — compiled Heather linked into Rust

Paths here are relative to `crates/linked` unless they start at the
repository root.

- **`generated/*.s` is `compile-x86`'s checked-in output** for
  `generated/EXPORTS.tsv`, held to the compiler by
  `crates/cli/tests/native_linked.rs` (a native gate). After changing a linked
  module (`lib/native/crypto/`, `lib/lang/lexer/`), the lowering or the
  emitter, run **`scripts/linked`** to rewrite the files (`--check` compares;
  a row whose binary and import closure are unchanged is not recompiled) and
  the Rust declarations with them (`generated/exports.rs`, never edited:
  `crates/cli/tests/linked_exports.rs`).
- **`compile-x86` runs the optimizer** over a program that is lent spans
  (inline, then tidy: `docs/native/optimizer-design.md` §9.1), so the assembly here
  is the optimised program's. `HEATHER_OPTIMIZE=off` compiles without it, to
  measure a pass or to tell a refusal of the passes from the lowering's;
  never check in what it writes.
- **A new export** is a line in the table (its header states the columns), a
  wrapper in `src/`, and tests against an independent reference. Run `scripts/linked` before writing the wrapper: the compiler
  links this crate, so a wrapper of a symbol not yet generated stops the build
  that would generate it.
- **Target `owned fn` (`generated/OWNED.tsv`) for new linked native code**, not `runtime fn` (`generated/EXPORTS.tsv`): `compile-owned` is the target pipeline for real Heather-in-Heather implementations (typed `&mut List<u64>`, `while`/`break`, verified optimizer + spilling).
- **An `owned fn` export** is one line of `generated/OWNED.tsv`
  (`<module>\t<function>`): `scripts/linked` compiles it with
  `heather compile-owned --asm` (its zero-axiom `EndToEnd` certificate
  checked) and writes its wrapper into `generated/owned.rs` from the
  signature the `.s` states (`heather_cli::linked::owned_rs`); no
  parameter list is written by hand. The wrapper is safe only where the
  source proves `<function>_pres_total` (`SpecTotal`: the precondition at
  every argument a caller can pass, restated by the certificate;
  `lib/lang/ownership/spec_auto.hthr` provides reflected `auto_spec_total`
  automation used by `cc_solve` and `cutsat_solve`, while
  `lib/_tests/lang/ownership/owned_union_find_pres_tests.hthr` is the manual
  worked case), and `unsafe` otherwise. Records, `move`d sequences, view
  answers and guarded programs are refused by name
  (`docs/native/owned-native-cli.md` §7). `src/union_find.rs` is the first
  client.
- **A value the Rust reads the linked code's answers with** is a `def` of the
  module (a numeral), a row of `generated/CONSTANTS.tsv`, and Rust's copy is
  `generated/constants.rs`, written by the same script (`TOKEN_END_BITS`).
- **A generated file that lost a symbol fails every build**: the `heather`
  binary links these files, so one that lost a symbol (a merge conflict taken
  from the wrong side) fails with `undefined symbol: scan_token`. Restore a
  complete copy (`git checkout HEAD -- crates/linked/generated/<file>.s`),
  build, then run `scripts/linked` (`issues/linked-assembly-bootstrap.md`).
- **The scanner** (`src/scanner.rs`) is held to `heather_syntax::lex` by
  `tests/scanner.rs`; after changing its `PROBES` or the automaton, run
  **`scripts/lexer-probes`** to rewrite the evaluated probes in
  `lib/_tests/lang/lexer`.
- **`HEATHER_LEXER=linked`** has the `heather` binary cut every source with
  Heather's own scanner (compiled, linked;
  `heather_syntax::lexer::install_scanner`, `issues/self-lexer-linked.md`);
  values stay the Rust lexer's and a refusal is the scanner's reason and
  offset worded by the Rust lexer's message builders
  (`heather_syntax::lexer::ScanRefusal`), so output is unchanged, and
  `HEATHER_LEXER_REPORT=1` prints who cut what. Off by default. A new reason
  is a `REFUSED_*` and `FAIL_*` in `lexer_scan.hthr` and a `ScanRefusal`
  (`tests/scanner.rs` holds the two numberings to each other).
- **A new token kind** is a row of `TOKEN_KINDS` in
  `lib/lang/lexer/lexer_kinds.hthr` (its code, its `TokKind` name, its
  spellings), its `KIND_*` and states in `lexer_scan.hthr`, and the
  `TokKind` variant the parser reads. Then `scripts/linked` rewrites
  `generated/kinds.rs`: this crate's `scanner::Kind`, the Rust lexer's
  `ScanKind`, the Rust lexer's matching of fixed symbols
  (`ScanKind::spelled_at`) and the `TokKind` ↔ `ScanKind` arms of a spelled
  kind (`spelled_kinds!`). Nothing else numbers or spells a kind; the
  tree-sitter check reads the spellings there. The generator refuses a
  `KIND_*` with no row, and the module proves each spelling is a token of
  its kind to the scanner.
