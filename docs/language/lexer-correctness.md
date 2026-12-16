# What the Heather lexer proves

For any byte source and result, [`lex_detailed_iff`](../../lib/lang/lexer/lexer_stream.hthr)
proves that the evaluated reader returns that result exactly when a
[whole-stream derivation](#whole-stream-equivalence) exists. A derivation
records trivia and the successful prefix, even on failure.

Given a successful scan, choose any integer or scaled token. The scanner
determines the exact source bytes, the numeral grammar explains them, and
the owned reader returns the value of that spelling or rejects an oversized
exponent. This works after other tokens and skipped trivia. It does not
assume that decoding every token succeeded.

The shortest route into the proofs is through the
[executable examples](../../lib/_tests/lang/lexer/lexer_scanned_values_tests.hthr)
and the [scanner-to-reader theorems](../../lib/lang/lexer/lexer_numeral_composition.hthr).
The [linked lexer](../../issues/self-lexer-linked.md) is opt-in on x86-64 Linux
with `-Z lexer=linked`. The evaluated reader and the linked reader share the
owned functions. They have different callers and failure interfaces.

## Following a number through the reader

Consider `x 0xA.b_cP-1_0`. The second token occupies bytes `[2, 14)`.
The hexadecimal digits give `0xABC = 2748`. The exponent digits are decimal.
Two hexadecimal fractional digits shift by eight binary places, so the
answer is `Scaled(2748, -18, True)`, representing 2748 × 2⁻¹⁸. The separators
contribute neither digits nor places. No floating-point rounding occurs.

| Question | Where the proof lives |
| --- | --- |
| Which bytes belong to this token? | [`token_cut`](../../lib/lang/lexer/lexer_inversion.hthr) recovers the longest match and untouched suffix for any non-EOF member. |
| Why are these legal digits, separators and markers? | [`integer_spelling` and `scaled_spelling`](../../lib/lang/lexer/lexer_numeral_inversion.hthr) build [grammar witnesses](../../lib/lang/lexer/lexer_numeral_spelling.hthr) from the scan. |
| Can a carry run out of space? | [`Stored` and `stored_push`](../../lib/lang/lexer/lexer_mantissa.hthr) relate used limbs, spare space and the unbounded value. [`Reach`](../../lib/lang/lexer/lexer_numeral_loop.hthr) maintains that relation at the current byte. |
| What do the returned words mean? | [`integer_fields`](../../lib/lang/lexer/lexer_spelled_mantissa.hthr) and [`scaled_fields`](../../lib/lang/lexer/lexer_spelled_scale.hthr) recover the header and mantissa. [Reader agreement](../../lib/lang/lexer/lexer_numeral_agreement.hthr) interprets them as a typed literal. |
| What does the caller learn? | `scanned_integer_agrees` and `scanned_scaled_agrees` require only scan success, membership and a source length below 2⁶⁴ bytes. `scanned_scaled_exact` gives the mathematical exponent under the size bound below. |

For a consumer of `lex_values`, `lex_integer_agrees` and `lex_scaled_exact`
start with membership in the decoded stream. They recover a spelling whose
bytes are exactly the token span and whose mathematical value is the
returned literal. The caller supplies only the corresponding source length
bound. The `mixed_numbers` example uses the same stream to recover
`0b11u8` and `0.0_5e-2`.

### Why the final limb is safe

The [caller](../../lib/lang/lexer/lexer_number.hthr) supplies three header
words and ⌈bytes / 8⌉ more words. Each used word stores one little-endian
base-2³² limb. The exclusive end returned on success includes the header.
A single digit contributes at most four bits, and a multiply-add fits in
36 bits. Those facts solve different problems. The latter protects the
machine operation. The former shows that if the last slot is already in
use, an outgoing nonzero carry would contradict the bound on the whole
mantissa. The proof still allows another digit to be read in that state.

[RadixAccumulator](../../lib/std/num/radix_accumulator.hthr) packages the
second argument as a library result. After `k` charged positions the
value is below `base^k`. A digit charges one position when its radix is
at most the base and the digit is below the base. A separator charges a
position without changing the value. Here the base is 16 and eight
positions fit in one limb. The stronger language condition that a digit
belongs to its particular radix lives in the spelling grammar.

[DigitRules](../../lib/lang/lexer/lexer_numeral_forward.hthr) describes how
a scanner enters a run, reads another digit and resumes after a separator.
The single `digit_path` induction handles integral, fractional and exponent
digits. Only an initial decimal needs a distinct state for a lone zero,
because the next byte may introduce a radix prefix. The [path tactic](../../lib/std/tactic/solver_auto_path.hthr)
computes closed dispatch guards and uses local evidence for the symbolic
digit tests. Its proof terms pass through the ordinary kernel.

[The radix library](../../lib/std/num/radix_read.hthr) separates the
positional value from the spelling rules. `radix_fold` evaluates a
validated sequence from a starting value, with a caller-supplied digit
function and separator predicate. Hexadecimal escapes and decimal
exponents use this same fold. `radix_append` lets a proof split at any
boundary. `radix_grows` explains why a Unicode escape can stop once
its value exceeds the scalar limit, even with more digits to come.

For raw digit sequences, `read_radix` checks the base, nonemptiness and
every digit. Its caller maps invalid symbols to a value at least as large
as the base. `read_radix_bound` proves that the value of a successful
read of `k` digits fits below `base^k`. This reader has no separator
syntax.

### How the digit parser meets the scanner

The [separated-run combinator](../library/parser-library.md#nonempty-runs-with-optional-separators)
recognizes a first item followed by items with optional separators.
The [radix reader](../../lib/std/num/radix_parser.hthr) turns each item
into a digit and returns a value and a place count. For example, reading
`0_Af` in hexadecimal gives 175 in three places. The zero counts and the
underscore does not. The bound uses the three places, so it gives
175 < 16³.

[`digits_iff`](../../lib/lang/lexer/lexer_digit_reader.hthr) connects this
reader to the scanner's `Digits` grammar. For any input bytes and result,
reading succeeds with that result exactly when there is a spelling
whose bytes match the entire input, whose fold from zero gives the value
and whose digit count gives the places. This recovers the original case
and underscore positions. It also explains why `1_` alone fails the run
parser even though `1_e2` can be a scaled numeral. The underscore before
the exponent marker belongs to `ScaleTail::Under`.

`integral_iff` extends this to the entire body, including any radix tag.
It splits the owned reader's `numeral_radix` probe and recovers both
prefix glyphs in each tagged branch. An empty body or a bare tag
cannot supply the first digit. A lone zero is decimal.

Two clients use the connection.

* [`scanned_integer_digits`](../../lib/lang/lexer/lexer_numeral_composition.hthr)
  splits an integer span into its body and width suffix. `read_integral`
  probes the radix and reads the body. The owned reader agrees with using
  that value and the body length as the suffix offset. For `0b1_0u32`
  the body occupies five bytes, contributes two places and has value two.
* [`exponent_fold`](../../lib/lang/lexer/lexer_digit_reader.hthr) proves
  that subtracting ASCII zero on the original decimal bytes and skipping
  underscores agrees with the spelling fold. Both the exponent magnitude
  and the mantissa now use `Digits::fold` in the specification.

The combinator constructs an intermediate digit list. It supplies an
executable specification and induction rules. The linked reader still
updates its limbs in place.

### Two distinct exponent limits

The [reader](../../lib/lang/lexer/lexer_numeral.hthr) checks the magnitude
against 2³¹ − 1 before applying the sign or fractional shift. Thus
`0e-2147483648` scans as one numeral and fails at value reading. On failure
the return word is zero and header word zero points to the **start of the
exponent digits**, after the sign. This differs from the argument-slot
reader's exclusive end of the first overflowing digit.
`lex_scaled_refused` lifts the local failure to the entire value stream.

The adjusted exponent is stored modulo 2⁶⁴ and read as signed. For a
source of length *L* bytes, the sufficient condition

    4 × L + (2³¹ − 1) ≤ 2⁶³

makes the signed reading exact for every accepted magnitude.
[The bound](../../lib/lang/lexer/lexer_scale_bound.hthr) counts fractional
digits, charges at most four places each, and uses the negative endpoint
−2⁶³ inclusively. It is deliberately conservative. The unrestricted word
equation still applies to longer sources below 2⁶⁴ bytes.

## Identifiers and holes

The scanner may tentatively consume both colons of `a::2`. A digit cannot
start the next segment, so it returns the earlier identifier `a`, leaving
`::2` for subsequent tokens. The same
[last-acceptance argument](../../lib/lang/lexer/lexer_spelling.hthr) saves a
numeral before a speculative hexadecimal fraction. The actual transition
guards supply the evidence via `return_chain`.

[`identifier_spelling` and `hole_spelling`](../../lib/lang/lexer/lexer_name_inversion.hthr)
use one grammar parameterized by whether joins are permitted. A join
requires evidence that the flag is true. A named hole has the flag set to
false. [`lex_name`](../../lib/lang/lexer/lexer_name.hthr) only needs the
first byte and the span length once the scanner has decided the kind.

| Span | Start, anonymous | Payload |
| --- | --- | --- |
| `a::b` | `(0, 0)` | `Name("a::b")` |
| `?x` | `(1, 0)` | `Hole(Some("x"))` |
| `?` | `(1, 1)` | `Hole(None)` |

[`lex_name_bytes`](../../lib/lang/lexer/lexer_composition.hthr) recovers the
original identifier bytes from a successful value stream.
[`lex_hole_bytes`](../../lib/lang/lexer/lexer_name_composition.hthr) recovers
the hole span by restoring the question mark, assuming the source length
fits a word. In the forward direction, `identifier_agrees` shows that a
scanned identifier selects the whole span for decoding. A proof that the
first byte cannot be `?` rules out both hole results. The same grammar
ensures that a named hole has a nonempty suffix for `named_hole_agrees`.

## From a spelling to a token

A spelling can be valid on its own and still be only a prefix. The
[forward proof](../../lib/lang/lexer/lexer_forward.hthr) separates two
questions. Does the spelling follow live transitions to an accepting
state? Does the suffix leave that acceptance in force? The predicate
`boundary` follows every speculative step until the scanner stops or
reaches EOF. A later acceptance or a refusal disqualifies the boundary.
In particular, the EOF transition can refuse an unfinished token.

`forward_cut` gives the kind, absolute end and **original suffix**.
`forward_record` also gives the continuation for a kept token, even if
a later record is a refusal. The following rules construct paths directly
from the grammar, for any previous token kind and starting byte offset.

| Spelling | Rule | What the final state remembers |
| --- | --- | --- |
| [Integer](../../lib/lang/lexer/lexer_numeral_forward.hthr) | `integer_cut` | A lone zero can introduce a radix. A zero width cannot take another digit. |
| [Scaled](../../lib/lang/lexer/lexer_scaled_forward.hthr) | `scaled_cut` | A hexadecimal fraction needs an exponent digit before it can win. |
| [Name or hole](../../lib/lang/lexer/lexer_name_forward.hthr) | `identifier_cut`, `hole_cut`, `anonymous_cut` | A lone `b` can start a byte literal. Only identifiers admit joins. |
| [Slot](../../lib/lang/lexer/lexer_slot_source.hthr) | `slot_at` | Only a complete UTF-8 subscript extends the slot. |

The [examples](../../lib/_tests/lang/lexer/lexer_forward_tests.hthr)
contrast `0xff.f(`, which leaves `.f(`, with `0xff.fP-1(`, which leaves
only `(`. Looking at the first byte after the integral cannot tell them apart.

## Which error wins?

[lex_detailed](../../lib/lang/lexer/lexer_diagnostics.hthr) walks
`Record::of`. These records keep the tokens before a scanner refusal.
Checking the final `Scanned` result first would lose those tokens and
could hide an earlier invalid value.

- `first_fault_iff` characterizes the reported error by a prefix of
  successfully decoded records followed by one failing record.
- `diagnostics_agree` proves that erasing the error recovers exactly
  `lex_values` on every source, including the EOF token on success.
- [exponent_fault_at and slot_fault_at](../../lib/lang/lexer/lexer_diagnostic_spans.hthr)
  start at a reached cursor after a resolved prefix. Given a spelling
  with a legal boundary and a length that fits a word, they locate the
  offending digits in absolute byte coordinates, independently of what
  follows. For `a 0e-2147483648`, the exponent digits occupy `[5, 15)`.
  A slot error starts at the middle dot and ends immediately after the
  first overflowing digit, even if more subscripts follow.

The order also matters **inside one token**. In `0e2147483648_a`,
`refused_exponent` gives priority to the overflowing magnitude before
the trailing underscore. In a text literal, a complete invalid Unicode
escape can precede a missing closing quote. `scalar_diagnostic` proves
that a nonempty hexadecimal spelling of a non-scalar fails the escape
reader and that its highlight extends from the backslash through the
closing brace, even if the reader detected overflow earlier.

Other scanner refusals retain the token start, reason and refusal offset.
Other payload failures retain the token. The linked adapter renders these in Rust.
[Examples](../../lib/_tests/lang/lexer/lexer_diagnostics_tests.hthr)
exercise both orders of scanner and value failure.

## Quoted values

[lex_quoted](../../lib/lang/lexer/lexer_quoted.hthr) takes the interior
of an already delimited literal. It copies ordinary bytes, drives
`lex_escape_step` and emits bytes or UTF-8 into the same buffer. Zero
means refusal. A successful return is one plus the output length, so
an empty string returns one. An incomplete escape at EOF fails.

The [adapter](../../crates/linked/src/scanner.rs) checks the delimiters
and converts between bytes and a scratch buffer of one 64-bit word per
input byte. The [source client](../../lib/_tests/lang/ownership/owned_pin_quoted_tests.hthr)
checks both the return word and the entire mutated buffer. Regenerate
the source proof with `python3 scripts/owned-pin/quoted.py` and the
native entry with `scripts/linked --owned=lex_quoted`. The
[kernel examples](../../lib/_tests/lang/lexer/lexer_quoted_tests.hthr)
compare the owned loop with the functional reader on mixed text and bytes.

### What counts as a decoding?

[LiteralUnit](../../lib/lang/lexer/lexer_literal.hthr) has two constructors.
An ordinary byte emits itself and leaves the tail untouched. An escape
reads through its final byte and emits a byte or the UTF-8 encoding of
a scalar. The escape rule shares `read_escape` and `escaped_bytes` with
the reader. An error in either shared definition could satisfy this
specification. The [escape value proofs](../../lib/lang/lexer/lexer_values.hthr)
give separate arithmetic meaning to hexadecimal and Unicode escapes.

The [parser library](../../lib/std/parser/chunks.hthr) chains units by
a finite sequence of steps on pairs of remaining input and output. A
complete derivation ends with both lists empty. The lexer proves one
unit agrees with the rule. The library supplies the induction on runs.
The resulting [literal theorems](../../lib/lang/lexer/lexer_literal_derivation.hthr)
apply to arbitrary interiors, before delimiter checks, UTF-8 validation
of the complete result or the single-character check.

- `literal_iff` equates a successful `literal_bytes` result with a
  `DecodesLiteral` derivation for exactly that output.
- `literal_refused` characterizes failure as the absence of any derivation.
  `literal_deterministic` equates the outputs of two derivations.
- `literal_nonexpanding` pays for the output of each unit. A simple
  text escape emits one ASCII byte. A Unicode escape must consume at
  least the backslash, `u`, opening brace and another byte, enough for
  even a four-byte encoding. `chunks_prefix_fit` lifts the bound to every
  unit boundary and `literal_fits` gives the whole-input bound.

### Representation of partial escapes

[EscapeState](../../lib/lang/lexer/lexer_escape_state.hthr) names the
continuations and bounds their payloads. Its `pending` theorem separates
every encoding from both quote states, the error and completed values.
The owned routines still use words at the machine boundary.

| Word | Meaning |
| --- | --- |
| 0 or 1 as an initial argument | Text or byte mode immediately after the backslash |
| Below `0x110000` as a result | Completed value |
| `0x110000` | Refusal |
| `0x110001`, `0x110010 + h` | Waiting for the high hex digit, or for the low digit with `h < 16` |
| `0x110002`, `0x110003` | Waiting for the opening brace, or for the first Unicode digit |
| `0x200000 + n` | At least one digit read, with `n < 0x110000`. Scalar validity is checked on closing the brace. |
| `0x110004`, `0x110005` | Ordinary quoted input, or just after a backslash |

Distinguishing the first digit from an accumulated zero explains why
`\u{}` fails and `\u{0}` succeeds.

### From a grammar derivation to a mutable buffer

[The entry theorem](../../lib/lang/lexer/lexer_quoted_pin.hthr) starts
with the reflected call on one word per interior byte. It gives one
result containing both the return word and the mutated buffer. For any
interior with `input.len() + 1 < 2^64`, either mode and any delimiter,
the [agreement theorems](../../lib/lang/lexer/lexer_quoted_agreement.hthr)
give three views of the same result.

| Theorem | Guarantee |
| --- | --- |
| `quoted_iff` | Returning `out.len() + 1` and writing the exact zero-extended bytes of `out` into the prefix is equivalent to a derivation of `out`. |
| `quoted_zero_iff` | The return word is zero exactly when no output can be derived. |
| `quoted_agrees` | Reading the result back as optional bytes gives `literal_bytes` on the original input. |

The extra position matters. If a buffer had exactly 2⁶⁴ − 1 ordinary
bytes, adding one to the output count would wrap to zero. The loop
invariant itself needs only a representable input length. The stronger
bound enters when interpreting the success tag. No theorem constrains
the scratch contents on failure.

For example, start with the interior `a\u{3bb}z`. After copying `a`,
both cursors are at 1. The escape consumes seven bytes and emits two.
At the next unit boundary the write cursor is at 3, the read cursor is
at 8 and the unread byte is still `z`. The five intervening words can
contain anything. After copying `z` the function returns 5.

The proof has four reusable parts.

1. [Compact](../../lib/std/data/list_compact.hthr) records the emitted
   prefix, the unread suffix and the order of the cursors. Its write
   lemma reduces adjacent updates to one list-window replacement.
2. [UTF-8 word lemmas](../../lib/std/text/utf8_words.hthr) connect
   arithmetic on words to the payload slices of the UTF-8 encoder.
   [Emitter agreement](../../lib/lang/lexer/lexer_quoted_emit.hthr)
   handles the actual stores at an arbitrary offset.
3. [Escape preservation](../../lib/lang/lexer/lexer_escape_preservation.hthr)
   shows that a completed value is legal for its mode and that a pending
   result can continue. [The escape simulation](../../lib/lang/lexer/lexer_quoted_escape.hthr)
   advances without writing until the last transition. At that point
   [unit agreement](../../lib/lang/lexer/lexer_quoted_unit.hthr) uses
   `escaped_fits` to justify the entire write.
4. [ChunkSimulation](../../lib/std/parser/chunk_simulation.hthr) lifts
   the single-unit and EOF cases to the whole parser. Its induction
   handles both rejection and success, including a refusal after an
   arbitrary successful prefix.

### Which proofs can disappear?

The arithmetic of a cursor, the effect of consecutive stores and the
recursion over earlier units are common to many decoders. The library
lemmas above let a client supply a local rule and reuse those arguments.
The lexer still chooses the meaning of a backslash, a delimiter and an
invalid scalar.

The [literal parser](../../lib/lang/lexer/lexer_literal.hthr) assembles
a [ChunkParser](../../lib/std/parser/chunk_choice.hthr) once. A backslash
commits to reading an escape and encoding its value. Ordinary bytes take
the copy branch. If the escape lacks its closing brace, the parser has
no path back to copying the backslash. The parser carries its grammar
and exactness proof. The lexer connects that grammar to the two
constructors of `LiteralUnit` and supplies `escaped_fits` when it needs
the in-place bound.

The [escape proof](../../lib/lang/lexer/lexer_escape_preservation.hthr)
uses [split_path](../tactics/algorithm-proofs.md#splitting-a-selected-call)
to expose only the return branches of a selected function. For example,
the entire proof of `finish_range` is now

```heather
by split_path(escape_finish(n), path_rules([safe_error, safe_scalar]))
```

Each branch supplies its test equations to the relevant contract. The
dispatcher passes `wait_hex` and `safe_small` directly. A failed match
against the Unicode continuation leaves the goal for the next rule.
The [unifier](../../issues/split-path-contract-stack.md) now distinguishes
an exhausted reduction budget from a case stuck on a variable.

The [emitter](../../lib/lang/lexer/lexer_quoted_emit.hthr) uses one
proof for all four UTF-8 widths.

```heather
by split_path(quoted_emit(buf, w, x, mode), on_path(emission(x, mode), intro(window_writes())))
```

The first tactic selects the machine branches. The second follows those
equations through the reference encoder. After introducing the width
bound, [window_writes](../../lib/std/tactic/solver_window.hthr) proves
the store indices do not wrap and checks the entire result by conversion.
The caller still proves the write ends before the unread suffix.
[Compact](../../lib/std/data/list_compact.hthr) then preserves that suffix.
All three tactics produce ordinary proof terms.

## Whole-stream equivalence

```heather
lex_detailed(source) = result ↔ Lexes(source, result)
```

A [`LexTrace`](../../lib/lang/lexer/lexer_stream.hthr) starts at byte zero
with previous kind zero. The validity rules check the input suffix, byte
offset and previous kind at each step. The resulting specification has
no fuel parameter and makes no reference to the record buffer.

| Rule | Evidence | Continuation |
| --- | --- | --- |
| `SkipTrivia` | A maximal space or comment | Advance and update the previous kind without emitting a value |
| `EmitValue` | A maximal kept token with a successful payload | Advance and prepend the token and payload on success |
| `EndOfInput` | The suffix is empty | Emit one zero-width EOF with a fixed payload |
| `RefuseCut` | A nonempty suffix with a scanner refusal | Stop with the corresponding scanner fault |
| `RefuseValue` | A maximal kept token whose payload fails | Stop with the corresponding payload fault |

[`token_iff`](../../lib/lang/lexer/lexer_maximal.hthr) connects one
`Accepted::longest` call to evidence about the automaton. A nonempty path
can reach an acceptance that survives all lookahead. A live path can
instead reach a failing transition on a byte or on END. If neither
occurs, the boundary preserves the initial unexpected-byte refusal.
The nonempty path gives `token_shorter`, including for skipped trivia.

`trace_exists` uses that decrease to build a valid trace for every input.
`trace_agrees` goes the other way by induction on any valid trace, with
enough fuel for the remaining bytes. Thus the public theorem needs no
size assumption. `lexes_unique` gives uniqueness of the outcome.
`lexes_values` erases the diagnostic and recovers the value reader.
`lexes_fault_iff` identifies the first failing retained record.

The local rules use `Token::payload`, `scanner_fault` and `payload_fault`.
Their individual specifications can be applied at the corresponding
step. For example, [`quoted_payload_iff`](../../lib/lang/lexer/lexer_literal_derivation.hthr)
requires distinct opening and closing delimiters, the initial b in byte
modes and a derivation of the interior bytes. `lexes_text_span` recovers
those checks and the exact UTF-8 bytes of a string from membership in a
successful result.

The [stream tests](../../lib/_tests/lang/lexer/lexer_stream_tests.hthr)
construct a name followed by a refused backtick directly from transitions.
They also check that whitespace changes how `>>` is read in `x>> >>//z`.
The comment contributes no token, but EOF still lands at byte nine.

## Rendering the first fault

[`lex_report`](../../lib/lang/lexer/lexer_render.hthr) keeps a successful
stream intact. On failure it gives a message and a half-open byte span,
or `Err(None)` if the renderer has no answer. The latter includes the
scanner's invalid UTF-8 code, which cannot occur on a Rust `&str`.
The caller supplies the debug spelling of an unexpected character so the
proof does not assume a particular version of Rust's Unicode tables.

`report_iff` characterizes an error by a resolved prefix, the first
failing record and the rendering of its fault. `report_of_trace` starts
from an arbitrary failing whole-stream derivation. Both use the same
priority rules as `lex_detailed`. The renderer never chooses between two
competing errors.

| Theorem | What fixes the highlight or message |
| --- | --- |
| `signed_exponent_report` | A failed signed exponent after a fractional part points two bytes back to its marker. |
| `width_report` | Given the split at the last width letter, the highlight covers the letter and its digits. |
| `malformed_hex` | Given a final backslash followed by a backslash-free suffix before refusal, both kinds of hex escape start their highlight at that backslash. |
| `next_offset_char` and `next_offset_eof` | The right edge includes one complete offending UTF-8 scalar when present and stays at EOF otherwise. |
| `count_decoded` | Given a derivation for a character literal's interior, the count in the message is the decoded scalar count. |

For example, in `x "\n\u{4∀"` the earlier escape is irrelevant. The last
backslash is at byte 5, the scanner stops at byte 9 and `∀` ends at byte
12. The message quotes the bytes in `[5, 12)`. At EOF after `"\u{` the
same rule gives `[1, 4)`.

The [executable cases](../../lib/_tests/lang/lexer/lexer_render_tests.hthr)
are equations checked by conversion. The [integration test](../../crates/linked/tests/scanner.rs)
reads those same arguments and requires identical message text and offsets
from Rust and the linked lexer, with no restart. It checks coverage of all
22 scanner reasons reachable on UTF-8 input. Additional cases cover slot,
exponent and scalar overflow and competing failures. The renderer models
resolved faults from a scan. Rust also guards against invalid answers from
a misbehaving scanner. Agreement with Rust is tested on these cases and
remains outside the universal Heather theorems.

## Where the guarantees meet

- [`lex_values_iff`](../../lib/lang/lexer/lexer_payload.hthr) characterizes a
  successful evaluated stream by the original scanner tokens, including
  EOF, and a successful local payload equation at every position. Failure
  yields `None`. This result alone says nothing about diagnostic text.
- A source pin such as `lex_numeral::pin` or `lex_name::pin` connects a
  typed source call to the reflected program. The
  [name client](../../lib/_tests/lang/ownership/owned_pin_lexer_tests.hthr) and
  [numeral client](../../lib/_tests/lang/ownership/owned_pin_numeral_tests.hthr)
  spell out the arguments and returned words independently. The numeral
  client includes the mutated buffer. `SpecTotal` discharges the program's
  precondition on well-coded inputs. The [System V certificate](../native/owned-native-cli.md#agreement-with-the-heather-source)
  still has machine entry and memory assumptions.
- The [Rust adapter](../../crates/syntax/src/lexer.rs) allocates strings,
  repacks limbs, builds parser tokens and formats diagnostics. It also checks
  character counts and diagnoses rejected literals. [Differential tests](../../crates/linked/tests/scanner.rs)
  compare complete streams, early stops and refusals with the Rust lexer.
  These tests cover the integration outside the Heather theorems.

## Remaining checks

Derive the local rendering hypotheses, including the last marker and
decoded interior, directly from each refusal path. This would establish
that every reachable fault on valid UTF-8 has a rendered message and a
span on character boundaries. The Rust integration still needs differential
coverage as the messages evolve.

Keep linked lexing opt-in while the [scanner loop](../../issues/linked-scanner-loop-guard.md)
is optimized. The [paired measurements](../../perf/bench/lexer.md) cover
full reads and eight-token prefixes, including fallbacks and scratch space.
