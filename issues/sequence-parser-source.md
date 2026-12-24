---
title: "Use the parser library: a calculator and a length-prefixed format"
status: open
labels: [stdlib, parser, showcase, design, elaboration, lost-in-cutover]
area: heather-in-heather
created: 2026-09-18
updated: 2026-12-24
---

`lib/std/parse` has a parser library whose parsers are proved to go forward and
can carry a proof of what they read. It works on text today:

```heather
import std::parse; import std::text; import std::data;
fn digit() → Parser<Char, Nat> { recognize(digit_of, 0) }
fn number() → Parser<Char, Nat> {
    Parser::map(some(digit(), recognize_consumes(digit_of, 0)), λ ds => foldl(ds, λ n d => mul(10, n) + d, 0))
}
fn read(s: String) → Result<Nat, ErrorView> { Parser::run_start(number(), s.chars) }
theorem ok(): read("407") = Ok(407) { Refl() }
```

(`mul(10, n)` and not `10 * n`, because `Refl()` doesn't compute `*` on `Nat` today.)

Nothing uses it. The two calculators that showed how to write a grammar and
prove the parser right (`docs/showcase/calc_parser.hthr`, `calc_text.hthr`) stopped
checking with the move to the new checker. Both parsers in the repository that
matter, the ones for Heather itself in `lib/k1/syntax` and for regular
expressions, are written without the library.

## What is needed

**Two programs that use it.**

- The calculator on text, with its theorem: an accepted input is spelled
  exactly by the tree that comes back, spaces included.
- A format where a number in front says how many items follow (`bindD` and
  `Counted` are there for it). Cover length zero, input that is cut off, extra
  input and nested records, and prove the length for any input.

**What the calculators showed to be missing in the library.**

- `many` and `some` say only that they go forward. They should say what they
  read: a chain of pieces, each read by the inner parser. Every other
  combinator has such a theorem (`bind_post`, `map_post`, …). The calculator
  wrote its own for a run of digits.
- From "this function picks exactly one kind of token" to "then the token was
  that one" took the same four-line proof for each kind of token.
- A parser that is given a proof about another parser must keep being refused,
  with a message that names the missing law.
- The argument `recognize_consumes(digit_of, 0)` above repeats the parser. It
  could be found by itself.

**The source.** Parsers read a `List<T>`. A class over the source would let the
same grammar run on a `String` or on bytes directly.
`docs/library/sequence-parser-source-design.md` has the shape that worked:
operations as an argument of the class, and the token type as a second one.

## Done when

Both programs check in the test suite and read well enough to be copied.

Related: speed is [[parser-cached-cursor-cost]], messages are
[[parser-contextual-diagnostics]], printing is [[parser-canonical-printers]].

The text before the move to K1: `git show legacy-final-2026-12:issues/sequence-parser-source.md`.

## From merged issues

- [[parser-certified-repetition]]: The statement for `many`, given `Sound(p, R)`: for an empty result begin and end are the same place; for `x` followed by `ys` there is a middle place with `R` from begin to middle and the same chain from there. The proof goes by the length of the rest, as the parser does. An empty run is a run, so `many` always has it, and `some` can fail.
