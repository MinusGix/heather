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
syntax. Each language that accepts separators must supply its own grammar.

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

One place to push this further is choice between units. For example,
[the literal reader](../../lib/lang/lexer/lexer_literal.hthr) dispatches
on whether the first byte is a backslash. A reusable guarded choice
could take a predicate on the first input and two readers with their
`Implements` proofs. Define the combined rule by the same two disjoint
cases. One split on the predicate then transfers progress, exactness and,
when both branches have it, `Nonexpanding`. This preserves a useful
distinction from backtracking choice. Once a backslash selects the
escape branch, an incomplete escape must fail. It cannot be retried as
ordinary text. A client could use the combined proofs directly and
keep its own inductive rule for describing the language.

The path tactic now accepts several matching facts when they give the
same Boolean verdict. This occurs after matching a word comparison and
deriving a numeric bound from it. Conflicting witnesses still produce a
diagnostic. The [tests](../../lib/_tests/std/tactic/solver_path_tests.hthr)
include two agreeing witnesses followed by a contradiction.

Two improvements would remove much of the remaining case analysis.

- Have an opt-in variant of [auto_path](../../lib/std/tactic/solver_auto_path.hthr)
  expose one undecided guard as a pair of subgoals
  and resume with the corresponding equations. Stop at a helper with an
  applicable contract. This would shorten the escape-state proof without
  asking a bit-vector solver to check the entire machine in one term.
- Teach the [frame automation](../../lib/std/tactic/solver_frame.hthr) to recognize consecutive stores at
  `w`, `w + 1`, … and apply the list-window and compaction laws. Emit
  explicit obligations for non-wrapping offsets and cursor order. The
  client should only need to identify the emitted bytes and prove that
  they fit.

Both changes can produce ordinary terms for the kernel to check. Neither
requires a lexer-specific generator.

### Whole-stream target

For the full lexer, the analogous target is one relation for a source
and its outcome. Its success case should derive a maximal token and
payload at each step through EOF. Its error case should derive the
successful prefix and the first failing boundary or payload. Both
directions matter because soundness alone permits a lexer that always
refuses. This target remains open.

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

1. Compose the token, payload and first-failure theorems into the
   whole-stream relation above. Include trivia, EOF and the delimiter
   checks around quoted interiors.
2. Relate each scanner refusal code and offset to the rendered span
   and message, including malformed and incomplete escapes.
3. Before changing the default, measure linked and Rust lexing on the
   same corpus, including scratch space, fallback counts and early stops.
