---
title: ASCII `!=` as a spelling of `≠`
status: closed
labels: [language,surface,lexer,ergonomics]
area: language
milestone: [lang-sequencing]
created: 2026-12-04
updated: 2026-12-04
---

`!=` is refused at the lexer ("write `≠` for inequality"), deliberately
([[not-equal-notation]]). With `==` now the equation on the relation rung
([[owned-surface-ergonomics]]), `b != b' '` is the one ASCII spelling of the
pair that imperative code still reaches for and cannot write. `≠` already
sits on the relation rung and is decided under `&&`/`||`/`!` and in a `Bool`
position, so `!=` would be a second spelling of the `Ne` token, nothing new
in the parser or elaborator.

## What it costs

The refusal lives in the lexer and in Heather's own scanner, which is held
to it:

- `lib/lang/lexer/lexer_kinds.hthr`: `"!="` as a second spelling of
  `KIND_NE`.
- `lib/lang/lexer/lexer_scan.hthr`: the `BANG` state on `=` goes to
  `DONE_NE` instead of `FAIL_BANG_EQ`; `REFUSED_BANG_EQ` (code 2) goes.
- `crates/syntax/src/lexer.rs`: `ScanRefusal::BangEq` and the `two == "!="`
  refusal go. `ScanRefusal::ALL` is contiguous and every reason but
  `NotUtf8` must be reached by a probe (`crates/linked/tests/scanner.rs`),
  so the reasons after it renumber (codes 3..=24 and their `FAIL_*` states),
  or code 2 is kept as a retired, exempted reason.
- `scripts/linked` (the scanner's `.s`), `scripts/lexer-probes`
  (`lexer_probe_20` refuses `a != b` today), the tree-sitter grammar's
  relation lists, and the book's syntax index.

## Done when

`a != b` lexes as `Ne` in both lexers, parses as `¬(a = b)`, and the
scanner gates and probes agree.

## Log

- 2026-12-04: Landed: `"!="` is a second spelling of `KIND_NE` in `TOKEN_KINDS`; the scanner's `BANG` state goes to `DONE_NE` on `=`. The refusal reason `BangEq` is gone and the reasons after it renumbered (codes 2..=23, `FAIL_*` states `0x0202..0x1702`) rather than keeping a retired, exempted code. Rust lexer's `two == "!="` refusal removed (the fixed-token table cuts it via the generated `ScanKind::spelled_at`). `scripts/linked` regenerated `kinds.rs`, `scan_token.s`, `scan_tokens.s`; `scripts/lexer-probes` rewrote `lexer_probe_20` (`a != b` is now `Ident Ne Ident`). Tree-sitter relation lists and both highlight queries spell `!=`; the book's syntax index says `!=` is `≠`'s ASCII spelling. Tests: parser (`a != b`/`a!=b` parse as `Not(Eq ..)`), lexer kinds (`!=` and `≠` lex alike, `!x` still `Bang`), `cuts_not_equal` in lexer_kinds_tests. Also fixed in passing: `compile-x86`'s daemon fast path forwarded `--limits` to the daemon, which refused it (so `scripts/linked` failed whenever a daemon was up); it now runs locally as `check` does.
