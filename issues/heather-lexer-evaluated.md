---
title: Heather's lexer as a pure Heather function, checked against the Rust lexer line by line
status: open
labels: [self-hosting,lexer]
area: heather-in-heather
milestone: [self-lexer]
degraded-by: [decreases-nested-tail-receiver]
created: 2026-11-07
updated: 2026-12-16
---

The first slice of [[self-hosted-lexer]] that can start on master today:
Heather's lexer as an ordinary Heather function evaluated by the kernel,
checked against `crates/syntax/src/lexer.rs` line by line, with no native
compilation. Its done-when is not the milestone's (that needs `heather-lex`
compiled natively); it is the reference the native lexer is later proved
against.

## Why this slice, and why now

The readiness assessment of 2026-11-07 (logged in [[self-hosted-lexer]])
found the language and library ready for a pure lexer, and the native path
not ready. A probe (`self-lexer/lex_probe.hthr` in the project folder): a
byte-at-a-time state machine for identifiers, decimal numerals, eight
punctuation marks, `->`, whitespace and `//` comments, written with `for`,
`let mut` and statement `match` over `List<BitVec(8)>`, checked by `refl`
against literal sources at the first attempt. At 1 KB of real `lib/` text it
cost about 400 kernel steps per byte.

## Scope

- `lib/lang/lexer.hthr` (or wherever `lib-layout` puts it): `Tok`, `TokKind`
  and `LexError` mirroring the Rust types, with spans as byte offsets, and
  `lex(bytes: List<BitVec(8)>) → Result<List<Tok>, LexError>`. Numerals hold
  their value as `Nat` (and scaled literals their parts); identifiers,
  strings and characters hold their bytes or `Char`s.
- The step is a state machine over bytes, one byte at a time, with the
  bounded lookahead the Rust lexer uses (`::` before an identifier start,
  `//`, the two-, three- and five-byte Unicode windows, a numeral's fraction
  and exponent) held in its state. That is the shape a streaming `runtime fn`
  needs later, so the native round reuses the step rather than rewriting it.
  Worth weighing: the step as a table-driven DFA generated from token
  regexes, which is [[regex-dfa-compiler]]'s customer too.
- Theorems in the module: the lexer is line-local (lexing `a ++ "\n" ++ b`
  is lexing `a` and `b`, the second's spans shifted), since a literal cannot
  span lines and comments end at the newline; spans are increasing and
  inside the input; an identifier token is maximal.
- A differential gate: for each line of each file under `lib/`, a theorem
  `lex(<line>) = <tokens the Rust lexer gives>` by `refl`, written by a Rust
  test from `heather_syntax::lex`. Line-locality is what makes per-line
  theorems exact, and it keeps every literal under the stack ceiling
  ([[long-string-literal-stack-overflow]]) and the per-declaration fuel. The
  whole library is about 130k lines and 7 MB, so the gate samples files (or
  runs nightly) rather than checking every line on every run.

## Done when

`lex` mirrors the Rust lexer's token set and errors; the line-locality
theorem is proved; the differential test passes on a sample of `lib/` that
covers every `TokKind`, with a negative control (a perturbed expected token
refused).

## What it assumes from elsewhere

- **[[self-hosted-lexer]]** owns the native `heather-lex` and its done-when.
  Assumed here: only that a pure lexer with this step shape is what it
  compiles.

## Log

- 2026-11-10: `docs/native/native-lexer-crypto-roadmap.md` §3 splits the lexer in two: a
  **scanner** (kinds and spans over bytes, state held in words) and
  **values** (numeral and string payloads, built from a span on demand). The
  scanner is the half that is compiled and linked ([[self-lexer-linked]]); the
  values stay evaluated first. Write this slice with that seam: the agreement
  theorem against the Rust lexer is then stated once for the scanner and
  reused by the linked export, and nothing in the scanner's state needs a heap.
- 2026-11-10: The scanner's half landed, as a deterministic automaton rather than a hand-written step: `lib/lang/lexer/lexer_scan.hthr` (states as words, longest match with the last accept remembered, `END` after the last byte, `>>` a shift only where `scan_begin` says) and `lib/lang/lexer/lexer_tokens.hthr` (`Scanned::of`, the loop as an evaluated function: kinds and spans, or the offset refused). What holds it to the Rust lexer is on the compiled side, where it is cheap: `crates/linked/tests/scanner.rs` compares the linked scanner with `heather_syntax::lex` on every Heather source in the repository, on every edge of the automaton, on generated strings and on mutated library lines. The evaluated specification is held to the linked scanner by `refl` probes the test writes (`scripts/lexer-probes`, `lib/_tests/lang/lexer`). Evaluation costs about 13k kernel steps per source byte (64-bit compares, bit by bit), so probes are short sources, not library lines; per-line theorems over `lib/` wait on a cheaper word compare or are simply the linked test's job. Still open from this issue's scope: the values (numerals, escapes) as Heather functions of a span, with the three refusals that are about a value (an exponent, a `\u{…}` scalar, an argument-slot index); line-locality, increasing spans and maximality as theorems. The differential test found one bug in the Rust lexer on the way: a malformed `\u{…}` followed by a multi-byte character sliced inside it and panicked.
- 2026-12-12: [Escape values](../lib/lang/lexer/lexer_values.hthr) now have an executable
  specification over zero-extended bytes after the backslash. `byte_escape`
  and `unicode_escape` establish the value and exact suffix for any two
  hex digits or any nonempty braced hex sequence. The latter compares the
  checked word computation with unbounded arithmetic and `char::is_scalar`.
  `unicode_escape_success` recovers the value, scalar proof and suffix
  from a successful read. The linked step is in [[self-lexer-linked]].
  [Token::literal](../lib/lang/lexer/lexer_literal.hthr) decodes whole
  spans in Heather. Its recursion uses `read_escape_shorter`, which proves
  progress for any successful read. For arbitrary spans,
  `quoted_text_bytes` and `quoted_text_of_bytes` prove both directions
  between a successful string read and its payload being the UTF-8
  encoding of that string. The [examples](../lib/_tests/lang/lexer/lexer_literal_tests.hthr)
  run from source through `Scanned::of` to all four quoted value types.
  In the linked CLI, Rust still copies plain runs and encodes returned
  scalars. Differential tests cover that loop.
- 2026-12-13: [Token::numeral](../lib/lang/lexer/lexer_number.hthr) evaluates the same
  owned reader used by [[self-lexer-linked]]. The [source examples](../lib/_tests/lang/lexer/lexer_number_tests.hthr)
  cover every radix, separator and suffix handling, projections, signed
  scales, values past 64 and 128 bits, and exponent overflow.
  [The arithmetic proofs](../lib/lang/lexer/lexer_numeral_values.hthr) show
  that `numeral_push` computes exact multiply-add across an arbitrary
  valid limb buffer with one spare slot. On decimal digits and separators,
  `exponent_agrees` relates the actual bounded loop to an unbounded Nat
  fold, including overflow. The scanner supplies token shape. The proof
  does not yet compose these invariants across the outer token loop.
- 2026-12-13: [lex_slot](../lib/lang/lexer/lexer_slot.hthr) reads adjacent Unicode
  subscripts from the scanner's span. Its two words preserve the entire
  index range and locate the first overflowing digit. The
  [proof](../lib/lang/lexer/lexer_slot_values.hthr) groups three byte steps
  and checks the resulting loop against a decimal fold in Nat.
  [lex_values](../lib/lang/lexer/lexer_payload.hthr) now pairs every token
  including EOF with a typed payload. `lex_values_iff` splits success into
  the original scan and a local read for every pair, in both directions.
  [Composition proofs](../lib/lang/lexer/lexer_composition.hthr) specialize
  this to slots, names, strings and scaled numerals. The slot proofs assume
  the scanned subscript spelling and a length that fits a machine word.
  [Mixed sources](../lib/_tests/lang/lexer/lexer_payload_tests.hthr)
  exercise the complete path. The pure interface collapses refusals to
  `None`. Recovering the first diagnostic and proving scanner spelling
  invariants for arbitrary input remain open.
- 2026-12-13: [slot_at](../lib/lang/lexer/lexer_slot_source.hthr) starts from the bytes at
  an arbitrary cursor, for any previous token kind. For a well-formed slot
  and a suffix that does not start with a subscript, it proves both the
  longest cut (including the untouched suffix) and the payload computed by
  the decimal specification. This includes suffixes sharing one or two UTF-8
  prefix bytes with a subscript. `slot_source` covers a whole input consisting
  of one slot, through EOF or refusal. The reverse direction, recovering a
  well-formed spelling from an arbitrary slot cut, is still open.
- 2026-12-13: [token_cut](../lib/lang/lexer/lexer_inversion.hthr) now recovers the
  longest cut for any non-EOF token in a successful scan. The
  [slot converse](../lib/lang/lexer/lexer_slot_inversion.hthr) rules out
  other prefixes, splits the subscript run and uses the forward proof to
  identify the end and suffix. Membership in a successful value stream
  and the source length bound suffice for the anonymous or indexed result.
  [Tests](../lib/_tests/lang/lexer/lexer_inversion_tests.hthr) include trivia
  and a truncated suffix. Spelling inversion for numerals remains open.
- 2026-12-13: [integer_spelling and scaled_spelling](../lib/lang/lexer/lexer_numeral_inversion.hthr)
  recover a typed spelling from any numeral token in a successful scan.
  [longest_spelling](../lib/lang/lexer/lexer_spelling.hthr) saves the syntax
  at the last acceptance, so an unconfirmed hex fraction gives the suffix
  back intact. [The transition proof](../lib/lang/lexer/lexer_numeral_steps.hthr)
  takes guard evidence directly from the program via `return_chain`.
  The reader's [radix probe](../lib/lang/lexer/lexer_scanned_radix.hthr)
  agrees with both grammars. The [exponent proof](../lib/lang/lexer/lexer_scanned_exponent.hthr)
  supplies the offset and digit precondition for `exponent_agrees`,
  including overflow. [Value-stream inversion](../lib/lang/lexer/lexer_numeral_composition.hthr)
  now works without a spelling premise. Relating all mantissa pushes, shift
  and output fields to one mathematical fold is still open.
- 2026-12-16: [Scanner agreement](../lib/lang/lexer/lexer_numeral_composition.hthr) now
  connects any integer or scaled token in a successful scan to the value
  of its spelling, given a source length below 2⁶⁴. The [buffer proof](../lib/lang/lexer/lexer_mantissa.hthr)
  handles the last limb. [The reader equations](../lib/lang/lexer/lexer_numeral_agreement.hthr)
  cover suffixes, arbitrary-width mantissas, the signed scale word, exact
  representable exponents and the first exponent digit on overflow.
  [Kernel examples](../lib/_tests/lang/lexer/lexer_scanned_values_tests.hthr)
  include a carry, a negative hexadecimal scale and a rejected magnitude.
- 2026-12-16: [Name inversion](../lib/lang/lexer/lexer_name_inversion.hthr) recovers joins
  and single-segment holes from scanner membership. The [scale bound](../lib/lang/lexer/lexer_scale_bound.hthr)
  derives exact signed interpretation from source length for accepted magnitudes.
  An oversized exponent anywhere rules out a successful stream. The
  [proof guide](../docs/language/lexer-correctness.md) traces the assumptions
  through the linked adapter and distinguishes first-error work still to do.
- 2026-12-16: The [forward
  rules](../docs/language/lexer-correctness.md#from-a-spelling-to-a-token) give cuts from
  the integer, scaled, identifier and hole grammars plus a suffix boundary.
  [lex_detailed](../lib/lang/lexer/lexer_diagnostics.hthr) retains earlier values on scanner
  refusal. Erasure recovers `lex_values`. The [diagnostic
  proofs](../lib/lang/lexer/lexer_diagnostic_spans.hthr) cover the first overflowing slot
  digit, the exponent digits and invalid Unicode escapes through the closing brace. Rendered
  CLI messages remain differential checks.
- 2026-12-16: The [literal grammar](../lib/lang/lexer/lexer_literal_derivation.hthr) derives exact decoding and output bounds via the parser library. The reader uses a proved fuel bound while [[decreases-nested-tail-receiver]] prevents direct unfolding.
