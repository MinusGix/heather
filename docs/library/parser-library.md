# Checked parser combinators

The public [parser module](../../lib/std/parser.hthr) is a facade that reexports the focused
components in [`lib/std/parser/`](../../lib/std/parser/README.md). Use
`import parser;` for the entire library. Each operation, type and
certificate below is available as `parser::name`. You can also import
individual components. Both paths refer to the same declarations.
Examples and tests: `crates/elab/tests/parser_library.rs` and
`docs/showcase/calc_parser.hthr`.

## Core interface

`Parser<T,A>` holds a dependent `run` operation. On a particular source list
and starting cursor it returns either `Success<T,A>(source,begin)` or
`Failure<T>(source)`. A success contains a value, an ending cursor over the
same source, and a proof that the cursor did not move backwards.

`Cursor<T>(source)` contains an offset, its bound, and `source = source`.
That last field preserves actual source endpoints in the type: offset bounds
alone allowed equal-length sources to interchange in the prototype. It is
ordinary checked equality, not allocation identity or an axiom. The remaining
input is `drop(source,offset)`.

Use `p.run_start(source)` to return just the value or a diagnostic. Use
`p.run(source,begin)` for a dependent reply, or `parser::observe` to compare
values, ending offsets, and diagnostics without comparing cursor/forward
witnesses. `complete(p, expected)` additionally requires end-of-input.

The library works over an open token type. Token recognition takes
`T -> Option<A>`, so it can simultaneously recognize and produce a value
without requiring a global token equality instance.

## Combinators

| Operation | Meaning |
|---|---|
| `pure(value)` / `fail(expected)` | Empty success / retryable failure |
| `token(expected)` | Accept one arbitrary token |
| `recognize(pick, expected)` | Accept a token when `pick` returns `Some` |
| `p.map(f)` | Transform a successful value |
| `p.bind(next)` | Value-dependent sequencing |
| `bindD(B, p, next)` | Return `Dep<A>(B)`, with a second value in `B(first)` |
| `p.then(q)` / `p.before(q)` | Sequence, retaining right / left value |
| `p.choice(q)` | Committed, ordered choice |
| `p.attempt()` / `p.commit()` | Permit retry / force commitment on failure |
| `p.optional()` | Absence on retryable failure |
| `p.lookahead()` | Restore cursor on success; preserve failures |
| `p.many(progress)` / `p.some(progress)` | Checked unbounded repetition |
| `chunks(reader, expected)` | Decode the entire remainder with a variable-width unit reader |
| `repeatN(n, p)` | Finite repetition returning `Counted<A>(n)` |
| `eof(expected)` / `p.complete(expected)` | End-of-input checking |

The associated top-level function spellings remain available. `Counted<A>(n)`
contains a list and a proof that its length is exactly `n`; finite repetition
also works for empty-success parsers. This representation uses the existing
list laws rather than introducing a second vector implementation.

For example, the acceptance suite checks these ordinary compositions:

```heather
parser::token<Nat>(1).map(Succ).before(parser::eof<Nat>(99))
parser::many(parser::token<Nat>(1), parser::token_consumes<Nat>(1))
parser::repeatN(3, parser::pure<Nat,Nat>(7))
```

## Progress certificates

`Consumes<T,A>(p,k)` is an operation-indexed class proving that every successful
run advances by at least `k`. Certificates are first-class values supplied
explicitly to repetition; the interface does not depend on speculative global
instance search.

- `recognize_consumes` and `token_consumes` establish one-token progress.
- `map_consumes`, `attempt_consumes`, and `commit_consumes` preserve a bound.
- `bind_consumes` adds the first bound to a uniform continuation bound.
- `weaken_consumes` lowers a bound using checked natural-number ordering.
- `choice_consumes` preserves a bound shared by both alternatives.
- `consumes_zero` uses the intrinsic forward witness for any parser.
- `some_consumes` proves positive progress for one-or-more repetition.
- `fail_consumes` establishes any bound vacuously for an always-failing parser.

`many` requires the one-token certificate. A custom operation can supply its
own proof; a nullable parser cannot merely borrow another operation's proof.
The suite rejects both `many(pure(...), token_consumes(...))` and the analogous
attempt to repeat lookahead. Internally the certificate supplies the strict
offset increase, a checked list lemma converts it to a decrease in remaining
input, and ordinary well-founded lowering validates the recursion.

## Failure and diagnostics

`Failure(source)` retains a valid source cursor, expected-item identifiers,
and `Retryable` or `Committed`. Public `ErrorView` replaces the cursor by its
token offset. Expected identifiers are `Nat`; a grammar owns their meanings
and any presentation adapter. No string lexer, character-position mapping,
or implicit context-label stack is included.

- A mismatch and end-of-input are retryable at the attempted position.
- Sequencing commits a later failure if its prefix consumed input.
- Choice runs its right alternative at the original cursor only when the
  left failure was retryable.
- If both tried alternatives fail, the farther diagnostic wins. On ties,
  expected identifiers merge in stable left-to-right order, suppressing newly
  introduced duplicates. The final retry status comes from the right branch,
  independently of which diagnostic is retained.
- `attempt` restores retry permission while retaining the farther error.
- `commit` upgrades failures; it creates no persistent hidden success flag.
- `optional` and `many` propagate committed failures. They do not hide a
  malformed consumed construct.
- Lookahead restores the cursor on success and preserves failure commitment.
  Use `attempt(lookahead(p))` for retryable lookahead failure.

These are executable semantics, covered by positive and negative controls.
The calculator maps diagnostic identifiers back to its existing `ParseError`
constructors, preserving all prior error examples.

## Behavioral proofs

`Sound<T,A>(p,R)` proves a source-span postcondition for every success:
`R(source, begin, end, value)`. It makes no promise that the parser succeeds.

- `pure_sound` proves empty-span identity and the returned value.
- `recognize_sound` proves exactly one-token movement and that recognition of
  the actual input head selected the returned value.
- `map_sound` transports a postcondition through a proved value transformation.
- `bind_sound` composes two postconditions through an intermediate cursor and
  a value-dependent continuation.
- `choice_sound` preserves a postcondition shared by both alternatives.
- `certify_at` returns successful data together with the postcondition witness;
  `Certified` exposes `value`, `end`, `forward`, and `evidence` directly.
- `recognize_certified` packages token recognition with its certificate.
- `recognized_head` supplies the selected head token and exact suffix boundary.
- `forget_post` exposes internally constructed evidence as a `Sound` law;
  `certified_map_at` and `certified_finish_at` compose such replies with checked
  laws relating their projections to ordinary map/rebase.
- `complete_sound` preserves a postcondition and adds an empty final remainder.

The library also proves observational map identity/composition, bind units and
associativity **including commitment**, attempt idempotence, lookahead's zero
movement, identity remainder, and suffix composition (`drop_add`). Bind's laws
are for parser-valued continuations; they do not assert equivalence of arbitrary
low-level callbacks that inspect relevant movement witnesses.

Observation omits internal cursor and forward proofs. A value type `A` can
itself contain proofs, as `Counted` and `Dep` do: choose a value projection when
comparing their data if equality of those relevant proofs is not intended.
No general proof irrelevance or function extensionality is assumed.

The calculator additionally instantiates these tools with an independent
production grammar and an open-input success theorem. See
[Calculator grammar soundness](../showcase/calculator-grammar-soundness.md). No general
completeness theorem for ordered choice is claimed.

## Exact parsing of a sequence of units

The [chunk combinator](../../lib/std/parser/chunks.hthr) accepts a head and
tail, emits a list and may consume additional input from the tail. A
successful step leaves at most as many tokens as the tail contained.
The grammar specifies the returned remainder and the emitted list.

Given a proof that the reader implements one grammar unit, `chunks_at`
proves success at an arbitrary cursor if and only if the remaining input
derives the requested output. An empty input derives the empty list.
A bad unit rejects the entire parse at the initial cursor. This is useful
when failure should leave the whole input available for another parser.

The [lexer](../../lib/lang/lexer/lexer_literal.hthr) uses the same operation
on lists through `decode_chunks`. Its escape rules can emit several bytes
per unit. See the [contracts](../../lib/std/parser/README.md) for inversion,
determinism, refusal and the conditional output bound. For a second
implementation, [simulate_chunks](../../lib/std/parser/chunk_simulation.hthr)
lifts an invariant over the emitted prefix and unconsumed input to a
postcondition on the complete result. The [in-place lexer proof](../language/lexer-correctness.md#from-a-grammar-derivation-to-a-mutable-buffer)
uses this to connect a word loop to the grammar.

### Committed choice within a unit

A [`ChunkParser`](../../lib/std/parser/chunk_choice.hthr) packages the
reader, its rule and an exactness proof. Build it once. For example,
the [instruction parser](../../lib/_tests/std/parser_chunks_tests.hthr)
uses

```heather
ChunkParser::choose(marker, ChunkParser::read_then(argument, emit_twice, argument_bound()),
    ChunkParser::copy<Nat, Nat>(λ _ => False, λ n => n))
```

For the resulting `p`, use `p.reader` to run it, `p.rule` to describe a
derivation, and `p.exact` for the two-way correctness theorem. Only
clients that need nonexpansion must supply `p.room`. For this choice
that is the emission bound paired with `trivial` for the copy branch.
Then `p.fits` applied to the pair establishes nonexpansion. This keeps
expanding readers usable in contexts with a separate output buffer.

The underlying `choose_chunk(guard, yes, no)` runs `yes` if the guard
holds and `no` otherwise. If that branch fails, the unit fails.
This commitment is local to the unit. An enclosing `chunks` parser still
reports a retryable failure at the initial cursor.

Each branch already carries a progress proof through `ChunkReader`.
The grammar `BranchRule(guard, left, right)` records both the guard
equation and the selected rule. Given exact implementations of `left`
and `right`, `choose_chunk_exact` proves both directions for the choice.
If each rule satisfies `part.len() + rest.len() <= tail.len() + 1`,
`choose_chunk_fits` proves the same inequality for the choice. The
extra token on the right is the head. The same laws work for nested
choices.

| Branch | What success establishes | How to show the output fits |
|---|---|---|
| `copy_unless(bad, convert)` | The head passes the check. The reader emits `[convert(head)]` and leaves the tail intact | `copy_unless_fits` needs no premise |
| `read_emit(read, emit, bound)` | The value from `read` produces the piece through `emit`. The remainder comes from `read` | Give `read_emit_fits` the inequality above for each successful pair of calls |

`copy_unless_exact` and `read_emit_exact` prove agreement with `CopyRule`
and `EmitRule`, respectively. The `TailBound` argument of `read_emit`
ensures the remainder is at most as long as the original tail. Even a
read that leaves the entire tail intact has consumed the head. The
`EmitRule` witness connects the read and emission through the same
intermediate value.

The [instruction example](../../lib/_tests/std/parser_chunks_tests.hthr)
copies nonzero tokens. A zero instructs the reader to take a positive
argument and emit two copies of its predecessor. Thus `[2, 0, 4, 1]`
decodes to `[2, 3, 3, 1]`.
A trailing zero lacks an argument, and `[0, 0]` fails during emission.
Both must fail even though the copy branch would accept a zero.

The [literal reader](../../lib/lang/lexer/lexer_literal.hthr) makes the
same decision on a backslash. `literal_branch_iff` translates the branch
evidence to and from the independent `LiteralUnit` constructors.
This lets the [output bound](../../lib/lang/lexer/lexer_literal_derivation.hthr)
reuse the same branch rules. The only encoding-specific arithmetic is
the space needed by a successful escape. For a choice with a copy
fallback, `choose_or_copy` exposes both guards in a single step theorem.
The in-place simulation uses this equation to avoid reducing an entire
parser record during kernel conversion.

## Nonempty runs with optional separators

[`read_separated(sep, good, convert, xs)`](../../lib/std/parser/separated.hthr)
recognizes `item (item | separator item)*` over a whole list. An item must
satisfy `good` and fail `sep`. Each item emits one converted value.
A separator commits to the two-token branch, so a leading, trailing or
doubled separator fails even when `good` accepts the separator itself.
For example, with zero as the separator, the following returns
`Some([False, True, False])`.

```heather
read_separated(marker, λ n => n.leb(2), λ n => n.same(1), [2, 0, 1, 2])
```

[`separated_iff`](../../lib/std/parser/separated.hthr) connects a successful
read to `SeparatedRun`. Its proof uses the tail parser's exactness. To
connect a new grammar, work in the direction that suits the goal.

* Build a run with `separated_first`, then append items with
  `separated_more` or `separated_gap`. The underlying
  [`decodes_append`](../../lib/std/parser/chunks.hthr) requires `SuffixStable`.
  A unit must still work when the same suffix is appended to its input and
  remainder. For example, a rule requiring EOF after a token would fail
  this test.
* Recover a property of every run with `separated_induct`. Its three
  premises correspond to those same operations on the consumed input
  and emitted output. The library tracks both prefixes through the chunk
  path, so the client never reasons about fuel.

The [radix reader](../../lib/std/num/radix_parser.hthr) uses this interface
with natural numbers as outputs. `RadixReader<T>(base)` takes the two
predicates, a digit function and a proof that every good digit is below
the base. `read_run` returns a value and place count. `run_induct` exposes
the arithmetic update directly, `run_bound` bounds both fields and
`run_fold` transfers the result to a fold over the original tokens.
[Tests](../../lib/_tests/std/num/radix_parser_tests.hthr) use natural-number
tokens, and the [lexer](../../lib/lang/lexer/lexer_digit_reader.hthr) uses
bytes.

## Recursive grammars and the calculator

`guarded` provides a recursive capability callable only at a strictly later
cursor. It is an ordinary library function checked through well-founded
recursion, not an unrestricted fixed point or a public fuel parameter.

`after_at` exposes the decrease supplied by a consuming prefix. `extend_at`
handles an optional consuming operator and its recursive right-hand parser.
Both own the cursor-rebasing arithmetic. `bind_at` and `or_at` compose replies
at a fixed source/cursor, including deferred alternatives.

The calculator constructs independent grammar evidence in nonrecursive
production bodies, with three adjacent checked recursive functions supplying
the recursive capabilities. Same-position calls go forward through the mutual
group's ranks; back edges require library-proved decrease in remaining input.
`parse_expr`, `parse_factor`, and `parse_atom` project ordinary replies from
those certified results. The public `parse` entry point completes `grammar()`.
Its precedence, right association, parentheses, error cases, and open-input
compilation agreement are preserved. `parse_sound` proves that every success
has a well-formed derivation spelling exactly the supplied tokens.

The production proofs currently need explicit cursor/certificate composition.
[Certificate ergonomics](../../issues/parser-certificate-ergonomics.md) owns the
follow-up improvement, using this proof as its client.

## Representation and cost evidence

The first implementation uses derived suffixes. It can rescan prefixes, and
it is not advertised as linear time on long linked-list input. Source checking
and future extracted execution must be measured separately; proof erasure has
not been assumed. `CachedCursor` remains an explicitly checked alternative
representation for subsequent optimization, tracked in
`issues/parser-cached-cursor-cost.md`.

The reproducible smoke sweep is:

```
scripts/test --fast -p heather-elab --test showcase_calculator -- --nocapture
```

`check_nested_parser_costs` reuses the checked calculator image, checks each
generated result, then reports
single-worker evaluator steps and serialized checked-delta bytes. Delta bytes
include syntax and registry metadata as well as proofs: this is a growth proxy,
not a claim to count proof nodes exactly. The measurements exclude loading the
library/calculator and cover depths 1, 2, 4 and 8, not just flat token counts.

The following measurements are the **2026-09-14 initial parser**, before the
proof-carrying calculator migration. They are retained as historical evidence;
the sweep runs against the current source when invoked.

| Depth | Nested composition bytes | Eval steps | Parentheses bytes | Eval steps |
|---:|---:|---:|---:|---:|
| 1 | 26,377 | 827 | 8,766 | 2,562 |
| 2 | 52,918 | 1,009 | 10,995 | 4,006 |
| 4 | 105,896 | 1,446 | 15,453 | 7,785 |
| 8 | 211,852 | 2,644 | 24,369 | 18,907 |

Observed checked-delta growth is approximately linear in this sweep.
Parenthesis evaluator work is superlinear, consistent with repeated list
traversal. This is bounded evidence for the selected initial implementation,
not a universal complexity proof or a long-input performance guarantee.

## Validation

Current focused library/calculator acceptance: **5 passed, 0 failed**. The
source module contains the open-input laws; Rust acceptance adds generic
clients, error-policy cases, false-certificate and source-forgery controls,
independent grammar witnesses/refusals, axiom audits, and the depth sweep.
The depth sweep now shares the calculator fixture's checked image: all depth
cases remain, with one fewer Rust test function than the initial library run.
The initial prototype remains a separately checked artifact.

Full `scripts/test`: **2672 passed, 0 failed, 5 ignored** (2026-09-15).
Tracker and whitespace checks pass.
