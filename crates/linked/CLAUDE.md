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
- **`compile-x86` and `compile-owned` share bytes-level optimization**
  after translation. Runtime span programs also run FunctionIR passes
  before translation. See [completion through optimization](../../docs/native/optimizer-design.md#completion-through-optimization).
  Use `HEATHER_OPTIMIZE=off` for runtime comparisons and `--no-optimize`
  for owned comparisons. Never check in those comparison builds.
- **A new export** is a line in the table (its header states the columns), a
  wrapper in `src/`, and tests against an independent reference. Run `scripts/linked` before writing the wrapper: the compiler
  links this crate, so a wrapper of a symbol not yet generated stops the build
  that would generate it.
- **Target `owned fn` (`generated/OWNED.tsv`) for new linked native code**, not `runtime fn` (`generated/EXPORTS.tsv`): `compile-owned` is the target pipeline for real Heather-in-Heather implementations (typed `&mut List<u64>`, `while`/`break`, verified optimizer + spilling).
- **An `owned fn` export** takes one line of `generated/OWNED.tsv`
  (`<module>\t<function>`). `scripts/linked` runs `heather native owned --asm`,
  checks the program and public System V certificates, then generates
  `generated/owned.rs` from the assembly signatures. A safe wrapper also
  requires a closed `SpecTotal` proof (`<function>_pres_total`). An open
  precondition requires an `unsafe` wrapper. Borrowed records, slices of
  records, scalar write-backs and up to nine scalar result words are
  supported. Guarded programs, moved sequences and view answers are refused
  by the Rust generator (see `docs/native/owned-native-cli.md` §7).
  Each linked export also has a separate source pin and a client check
  against a direct source call. See `crates/cli/tests/linked_exports.rs`
  and `lib/_tests/lang/ownership/owned_pin_cutsat_tests.hthr`.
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
  `heather_syntax::lexer::ScannedLexer::install`, `issues/self-lexer-linked.md`).
  Heather reads escapes, numerals, slots, identifiers and holes. Rust
  constructs tokens and formats scanner refusals using the reason and offset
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
