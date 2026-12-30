# Reading JavaScript numbers from text

The [two string grammars](../../examples/javascript/numeric-grammar.json)
disagree about more than the decimal point. Reading a string as a BigInt
uses `StringIntegerLiteral`. Reading one as a Number uses
`StringNumericLiteral`. Neither accepts the separators in JavaScript
source literals.

| Input string | Integer grammar | Number grammar |
| --- | --- | --- |
| `""`, `"  "` | zero | zero |
| `" -0 "` | zero | negative zero |
| `"0xFe"` | 254 | 254 |
| `"-0x1"`, `"0b"`, `"1_000"` | rejected | rejected |
| `"1e0"`, `"1."`, `".25"`, `"+Infinity"` | rejected | accepted |
| `"1e+"`, `"1n"`, `"NaN"` | rejected | rejected |

Even the spelling `"NaN"` fails to parse. The caller of the Number grammar
maps failure to NaN. The grammar for BigInt allows a sign on a decimal
integer only. Surrounding whitespace can include a line separator or
U+FEFF. U+0085, U+180E and U+200B all fail.

## From two productions to a scanner

```sh
scripts/ecma-import/numeric_grammar.py
target/release/heather check examples/javascript/numeric_text.hthr
```

The offline command verifies the checked-in excerpt and generated
[transition table](../../examples/javascript/numeric_grammar.hthr).
Use [the same ECMA-262 revision](javascript-design.md) as the algorithm
importer and the Unicode 17.0.0
[General Category data](https://github.com/unicode-org/unicodetools/blob/243a758f24ad7d9a900235c580d3ac97de8668e8/unicodetools/data/ucd/17.0.0/extracted/DerivedGeneralCategory.txt)
to verify the excerpt too. The ESMeta argument is optional.

```sh
scripts/ecma-import/numeric_grammar.py --source target/ecma262.html \
  --unicode target/DerivedGeneralCategory.txt --esmeta "$ESMETA_HOME/logs/extract"
```

1. The [reader](../../scripts/ecma-import/numeric_grammar.py) follows
   both goals through 25 productions. `~Sep` disables separators. A
   recursive `?Sep` passes that choice along. A trailing `?` on a
   symbol means optional. The two uses are distinct.
2. The white space and line terminator tables give eight explicit code
   points and a reference to Unicode category `Zs`. The pinned Unicode
   ranges supply another 17. The generator checks that every terminal is
   a non-surrogate code point in the Basic Multilingual Plane. Thus a
   UTF-16 scanner can reject a pair of surrogates at its first unit.
3. The [compiler](../../scripts/ecma-import/numeric_automaton.py) turns
   alternatives, optional symbols and positive repetitions into a graph.
   It records a digit's mathematical value from the MV clauses. It must
   know which action to take from the prefix alone. For example the first
   `0` in `0xFe` first counts as a decimal digit. The `x` selects radix
   16 and clears the initial zero. The `e` supplies a hex digit instead
   of starting an exponent.
4. Determinization gives 110 reachable states. Partition refinement
   reduces them to 24. A separate traversal of pairs of states checks both
   accepting goals and every outgoing symbol, action and successor pair.
   Rebuilding from ESMeta's grammar uses the same MV and Unicode data and
   produces byte-identical Heather.

## What is proved?

[`NumericText::integer_is_numeric`](../../examples/javascript/numeric_text.hthr)
quantifies over every bounded UTF-16 string. Whenever the integer parser
returns a record, the Number parser returns the **same record** with no
infinity, fraction or exponent. Its sign and least-significant-first list
of digits survive the parse, including the sign of `"-0"`. The result
says nothing about whether binary64 can represent that integer.

The proof uses a fact about each transition. A state is live when some
continuation, possibly empty, can still reach an integer. Each
`Arc(q)` must prove that a live destination had a live source and an
integer-compatible action. The checker verifies the witness even though
the generator proposed both the transition and the liveness annotation.
`scan_preserves` lifts this to arbitrary input by induction.
`no_surrogate` handles all 2,048 surrogate values at any position.
`invalid_unit` applies to any character rejected in every state, including
the underscore and U+0085.

The [radix proofs](../../examples/javascript/numeric_invariants.hthr)
check two more claims about every transition. The base associated with a
state must agree with the prefix, and a signed prefix can only reach a
state that allows a sign. A state shared across multiple bases has a
bound of zero. It cannot emit a digit. The generator supplies evidence
that a whole digit or fraction digit is below the current base, and an
exponent digit is below ten. For a range of digit characters the proof
uses the bounds from the branch condition.

* `correct_digits` applies to **every** successful parse. It gives the
  possible bases, rules out signs outside decimal, and bounds every
  stored digit. `magnitude_bound` puts the value of a list of `n`
  such digits strictly below its base to the power `n`.
* `nondecimal_is_integer` gives a partial converse to
  `integer_is_numeric`. For binary, octal and hexadecimal, recognition
  by the Number grammar suffices for recovery of the identical unsigned
  integer record. The decimal string `"1e0"` shows why the base matters.

The automaton compiler, its interpretation of grammar notation and
its mapping from productions to actions are outside the proof. The
independent grammar comparison and tests which deliberately change
individual transitions exercise that boundary.

## What can we check against an engine?

[`NumericText::single`](../../examples/javascript/numeric_laws.hthr)
gives both parsers' results for an arbitrary one-unit string. Each
ASCII decimal digit supplies its digit. The 25 whitespace characters
supply the initial empty record. Every other code unit fails, including
any surrogate. `scale_zero` supplies the mathematical scale of a
whole record even when its sign is negative.

```sh
scripts/ecma-import/compare-numeric.py --engine node --replay
```

Use more `--engine` flags to include another shell or pass
`--chromium` and `--firefox` paths after the
[browser setup](javascript-web.md). The comparison has three parts.

* [The script](../../scripts/ecma-import/numeric-cases.js) runs both
  conversions on **every** single UTF-16 code unit. It distinguishes
  negative zero, NaN and BigInt syntax errors. The runner checks the
  entire ordered list of successes, with both values. This sweep is
  external. The universal proof is about the Heather parsers.
* [The generator](../../scripts/ecma-import/numeric_probes.py) finds
  shortest paths from the start and back from accepting states. This
  gives a successful path for each of 193 labelled transitions. It adds
  incomplete prefixes, illegal suffixes, every space around a signed
  digit, surrogate pairs, lone surrogates and malformed numbers.
  A separate regular expression proposes the full Number parse record,
  down to the order of the digits and the sign of a zero exponent.
  Heather checks each proposal in `target/ecma/numeric_records.hthr`.
* [The observation](../../examples/javascript/numeric_observations.hthr)
  in `target/ecma/numeric.hthr` checks Number **acceptance** and the
  **exact integer** or failure for BigInt. For these inputs Number
  acceptance is observable as a non-NaN result. This comparison does
  not test binary64 rounding.

QuickJS, SpiderMonkey 128, Node 24 and 26, Chromium 156 and Firefox
153 each returned the same 35 values for both one-unit conversions
and agreed with all 310 targeted observations. The observations
include short inputs shared with the sweep.

## From digits to a binary64 value

The [value reader](../../scripts/ecma-import/numeric_semantics.py) checks
the eight `StringNumericValue` bodies, the integer and exponent MV rules
and the five steps of `RoundMVResult`. It works on the same pinned excerpt
as the scanner. The optional [ESMeta reader](../../scripts/ecma-import/numeric_tree.py)
reconstructs the expressions, signs, ordinals and presence checks of all
17 targets after expanding optional symbols. ESMeta leaves the first
four rounding steps in prose. The reader checks the text of each of
those steps. The final conversion is a structured expression.

[`string_numeric_value`](../../examples/javascript/numeric_value.hthr)
takes the record from a successful Number parse. The scanner has
already concatenated the whole and fractional digits. If the two
parts have values `a` and `b` and there are `n` fractional digits,
their concatenation has value `a × 10ⁿ + b`. Applying exponent
`e − n` implements the formula in the rule with a decimal point.
The other two decimal forms omit one part. Binary, octal and hex
integers go directly to binary64. They have no decimal digit cutoff.

For a decimal, [normalization](../../examples/javascript/rounding.hthr)
removes leading and trailing zeros and adds the number of trailing zeros
to the exponent. This gives `"002.300"` and `"23e-1"` the same coefficient
and exponent. A zero coefficient always yields positive zero before the
outer sign is applied. The negative production negates the rounded
value, including zero and infinity.

### Where an implementation has a choice

[RoundMVResult](https://tc39.es/ecma262/2026/#sec-roundmvresult)
requires one conversion for at most 20 significant digits. For longer
inputs it permits **two candidates**. Keep the first 20 significant
digits, shifting the exponent to compensate. The second candidate adds
one to the retained integer, so it carries through any final nines.

For example the decimal `1.00000000000000011102` lies between the two
candidates `1.0000000000000001110` and `1.0000000000000001111`.
They straddle the binary64 midpoint `1 + 2⁻⁵³`. Rounding the lower one
gives 1. Rounding the upper gives the next larger binary64 number.
A single expected engine answer would impose an extra requirement.

The policy has type `Coefficient → Direction`. It sees only the
normalized unsigned value, before the minus sign. It can select
`Truncate` or `Increment`. It cannot supply an arbitrary float.
The reader checks the cutoff against both instructions for replacing
digits and the position at which to carry.

### What survives rounding?

* [`normalize_value` and `idempotent`](../../examples/javascript/rounding_laws.hthr)
  show that normalization preserves the exact rational and that
  normalizing again changes neither digits nor exponent.
  `bracket` proves that the two candidates for a long parsed decimal
  strictly enclose its exact magnitude before rounding.
* [`independent_iff`](../../examples/javascript/numeric_value_laws.hthr)
  characterizes agreement for **all** policies. Either the normalized
  coefficient has at most 20 digits or both candidates round to
  identical Numbers. `ordinary_nondecimal` proves policy independence
  for any other radix. `value_sign` and `no_nan` hold for every policy.
* Even a short string can ask for a vast power of ten. `classify`
  must prove an early overflow has magnitude at least 2¹⁰²⁴ or an
  early underflow has magnitude below 2⁻¹⁰⁷⁵. These conservative tests
  avoid constructing a power such as `10^99999999`. The usual cases
  use the standard library's [rounding functions](../../lib/std/float/literal.hthr)
  with ties to even. [`binary_correct`](../../examples/javascript/binary_decimal.hthr)
  proves the rounding relation for every selected decimal, including
  the shortcuts. [The BigInt application](javascript-decimal.md)
  shows how early the extra choice can affect the result.

```sh
scripts/ecma-import/numeric_grammar.py
target/release/heather check examples/javascript/numeric_value_laws.hthr
```

The symbolic laws replay in both Rust kernels and Lean. Direct
normalization of a closed binary64 quotient can cost much more.
For instance on the conversion of 1, the arena checker finishes the
finiteness test by reduction while the reference kernel reaches its
ordinary per-declaration limit. That calculation is excluded from
the portable proof files above.

### Which results does the mathematics allow?

[`NumericText::Allowed`](../../examples/javascript/numeric_parsing.hthr)
starts from the imported parser. Failure gives the one JavaScript NaN.
An explicit infinity keeps its sign. A binary, octal or hexadecimal
integer rounds once to nearest-even binary64. A finite decimal first
chooses a point on a decimal grid.

To construct that grid, read the digit sequence as an integer after
removing the point. Let `w` count digits after dropping the leading
zeroes, including any trailing zeroes. Let `e` be the written exponent
minus the number of fractional digits. The grid spacing is
`10^(e + max(w − 20, 0))`. The magnitude is the integer times `10^e`.

A candidate must be a grid point in **every closed grid interval
containing the magnitude**. If the input is a grid point, only that
point works. Otherwise exactly its two neighbors work. This definition
uses rational inequalities. It never invokes the importer's truncation
or increment operation. [The enclosure proof](../../examples/javascript/decimal_enclosure.hthr)
and [the place calculation](../../examples/javascript/decimal_places.hthr)
cover trailing zeroes, negative exponents and carry across a power of ten.

[Soundness and completeness](../../examples/javascript/numeric_parsing.hthr)
relate this rule to `StringToNumber` on every JSString. Every policy
gives a permitted answer. For a single input each permitted answer can
be produced by a constant policy. The [rounding proof](../../examples/javascript/signed_rounding.hthr)
fixes the exact bits with the sign included, so `-0` and `+0` are distinct.
The result depends on the scanner's parse. The grammar checks above
supply separate evidence about the scanner.

For example, `1.00000000000000011102` and
`00010000000000000001110200e-22` represent the same positive rational.
[`NumericText::spellings`](../../examples/javascript/numeric_aliases.hthr)
proves that equally valued decimal magnitudes under one policy give
identical Number data exactly when their signs agree. The
[uniqueness argument](../../examples/javascript/normalized_value.hthr)
shows why the policy cannot exploit a different spelling. The normalized
coefficients coincide except at zero, where no choice is consulted.
This also explains why a nondecimal integer and its long decimal
spelling can [behave differently](javascript-decimal.md).

```sh
target/release/heather check examples/javascript/numeric_aliases.hthr
target/release/heather check examples/javascript/policy_conflicts.hthr
```

## Converting a JavaScript value

[The three callers](../../examples/javascript/numbers.hthr) come from
the main algorithm importer. The [call index](javascript-design.md#which-rule-made-this-call)
distinguishes the two `ParseText` goals. In `StringToBigInt`, for example,
the result is a `StringIntegerLiteral` or a list of syntax errors.
The return at step 2 excludes the errors. Only then can step 3 call
`MV`. The same steps for `StringToNumber` lead to a different syntax
tree and a different operation. These are the only goals modeled here.

```sh
scripts/ecma-import/translate.py --show ToNumber
scripts/ecma-import/translate.py --uses MV
target/release/heather check examples/javascript/number_laws.hthr
```

The [conversion laws](../../examples/javascript/number_laws.hthr) include
the effects of user code. `object_number` factors conversion of an object
through a single `ToPrimitive` call with the Number hint. If it returns a
BigInt, `bigint_after_get` places the allocation of the TypeError in the
state **after** that call. This is the abstract operation `ToNumber`,
which rejects BigInt. Calling the built-in `Number` directly has
separate handling of BigInt. Similarly, `StringToBigInt` returns
`undefined` on invalid syntax. The BigInt constructor throws instead.

* `already_number` lets a client eliminate a second conversion of the
  **result**. Converting the original object twice might call a method
  twice.
* `nan_iff` characterizes NaN for strings, and
  `integer_precludes_nan` applies it to every successful BigInt parse.
  `same_bigint_opposite_zeros` gives a counterexample to recovering
  the Number from the BigInt alone. The sign disappears in the integer.
* `NumericProbe::conversions` justifies testing the parser's acceptance
  instead of evaluating the quotient in each of the 310 portable proofs.
  It works for every rounding policy.

The edition review also checks dependencies below the top-level
callers. It compares the 25 reachable productions, both whitespace
tables, the integer and digit rules, the eight value actions and
the cutoff for rounding. This comparison fixes Unicode data to the same
pin. It recognizes the older spelling of an inline else, typographic
quotes in the definition of significance, and `+` in place of
`plus` in the draft's digit recurrence.

## Comparing the bits

```sh
scripts/ecma-import/compare-round.py --engine node
```

This checks 640 strings, including the scanner cases, powers at either
end of binary64, alternate radices, ties near 2⁵³ and both sides of
the exact midpoints 1 + 2⁻⁵³ and 1 + 3 × 2⁻⁵³. At each midpoint and
its two neighboring decimals we test five spellings per sign, moving
the decimal point, padding with zeroes and adjusting the exponent.
Repeat `--engine` or add
`--chromium /path/to/chromium` and `--firefox /path/to/firefox`.
[The probe](../../scripts/ecma-import/round-cases.js) returns two
unsigned words. It preserves negative zero, and the reader maps all NaN
encodings to JavaScript's one NaN.

[The Python program](../../scripts/ecma-import/round_probes.py) proposes
two results using integer division with ties to even. For every input,
Heather must reduce **both** conversions to the proposed fields. A
match needs [a mathematical witness](../../examples/javascript/numeric_parsing.hthr)
for the observed fields. A disagreement must exclude every permitted
result.
The command writes `target/ecma/round.hthr` and always replays this
table in the arena kernel. It uses the separate replay path for closed
binary64 computations described above.

[The general proofs](../../examples/javascript/round_observations.hthr)
make two different checks possible.

* `possible_iff` reduces the question for a single string to two constant
  policies, even if an engine chooses differently on different inputs.
  When they agree, `single_answer` proves that result for every policy.
* A whole run must also admit one policy shared by all inputs.
  `jointly_iff` illustrates the distinction. If two parses differ only
  in sign, a pair of answers is possible exactly when the positive
  answer is possible and the other answer flips its sign. A test feeds
  individually permitted but inconsistent answers to the checker.
  For each distinct successful result table, the program constructs a
  policy that selects increment for a list of normalized coefficients
  and truncates elsewhere. Every ambiguous row is then proved again
  with that same policy.

[`pairwise_iff`](../../examples/javascript/policy_consistency.hthr)
proves that a single policy exists for an arbitrary finite table **if
and only if every pair has a policy**. Pairs include a row with itself.
The proof constructs one policy by collecting the coefficients that
require increment. [`failure`](../../examples/javascript/policy_conflicts.hthr)
shows that an unsuccessful check has a witness of at most two rows.
The probe uses this to certify a conflicting pair even when all rows
pass separately. A regression test checks a positive input and a
negative, padded spelling of the same magnitude. Replacing the bad
answer with an allowed one breaks the proposed conflict proof.

Two QuickJS builds, SpiderMonkey 128, Node 24 and 26, Chromium 156
and Firefox 153 all matched on 640 of 640 inputs. The two candidates
gave different results on 64 inputs representing eight distinct
magnitudes. Each QuickJS build picked 62 truncations and two increments.
Each other engine picked 32 of each. In particular,
on the exact halfway case 1 + 3 × 2⁻⁵³, QuickJS chose the lower float
while the others chose the upper one. Both are allowed for conversion
of the long decimal string. These witnesses explain the finite tables.
They do not identify an engine's algorithm on untested strings.
