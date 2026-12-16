# What the Heather lexer proves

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
Other payload failures retain the token. Rust still renders the messages.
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
[recursive reader](../../lib/lang/lexer/lexer_literal.hthr) remains
an independent specification for the loop, sharing the escape step.
[Kernel examples](../../lib/_tests/lang/lexer/lexer_quoted_tests.hthr)
compare the two on mixed text and bytes.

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

1. Prove that in-place writes preserve the unread suffix and that every
   successful output prefix agrees with `literal_bytes`. The source pin
   alone relates native code to the owned loop.
2. Relate each scanner refusal code and offset to the rendered span
   and message, including malformed and incomplete escapes.
3. Before changing the default, measure linked and Rust lexing on the
   same corpus, including scratch space, fallback counts and early stops.
