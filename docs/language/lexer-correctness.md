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
  repacks limbs, builds parser tokens and formats diagnostics. The
  [quoted literal loop](../../crates/linked/src/scanner.rs) copies plain
  runs and drives the compiled escape step. [Differential tests](../../crates/linked/tests/scanner.rs)
  compare complete streams, early stops and refusals with the Rust lexer.
  These tests cover the integration outside the Heather theorems.

## Useful next proofs

1. Prove a forward cut theorem for a spelling followed by a legal boundary,
   following [`slot_at`](../../lib/lang/lexer/lexer_slot_source.hthr).
   Inversion starts from an emitted token. The converse must say exactly
   when a longer token could win.
2. Give the value reader a structured first error and prove its source
   position, including precedence between scanner and payload errors.
3. Move the quoted-span loop into Heather and relate its output bytes to
   [`quoted_payload`](../../lib/lang/lexer/lexer_literal.hthr). Compose those
   local results with a whole-stream specification covering skipped trivia,
   EOF and refusal.
4. Before changing the default, measure linked and Rust lexing on the same
   corpus, check fallback counts and compare diagnostics and early stops.
