# Parser components

[`../parser.hthr`](../parser.hthr) is the public interface: a package-root facade that
reexports every operation, type, and certificate below. The implementation
and proofs live as package submodules in `parser/`:

| Module | Responsibility |
|---|---|
| `parser` (facade) | Reexports the components; declares nothing of its own |
| `parser::core` | Source-indexed cursors, replies, execution, observations, cursor laws |
| `parser::contracts` | `Post`, `Sound`, `Bound`, `Consumes`, `Certified`, evidence projection, and `CompleteSpec` |
| `parser::diagnostics` | Commitment, retry, expected-token merging, and their laws |
| `parser::combinators` | Pure values, mapping, dependent sequencing, choice, lookahead, and composition laws |
| `parser::primitives` | Recognition, tokens, end-of-input, complete parsing, and recognition/span proofs |
| `parser::recursion` | Guarded recursion and proofs for recursive continuations |
| `parser::repetition` | Consuming repetition and exact-count repetition, with progress evidence |
| `parser::chunks` | Variable-width units, derivations, exact whole-input parsing, and output bounds |
| `parser::chunk_choice` | Choosing a reader by the head token, copying one token and encoding a parsed value |
| `parser::chunk_simulation` | Agreement of another implementation with a chunk parser |

## Imports

`lib/std/parser.hthr` beside `lib/std/parser/` forms a package root
(`docs/language/module-paths-design.md`): `import parser;` finds the facade and
its `self::*` export edges load the submodules with no `-L` of their own.
`import parser;` is the whole library. For example:

```heather
import parser;
import list;
import result;

fn next_number() → Parser<Nat, Nat> {
    parser::token<Nat>(1).map(Succ)
}

theorem example(): next_number().run_start([2]) = Ok<Nat, ErrorView>(3) {
    refl
}
```

`heather check lib/std` checks every module in the library's folders, the
parser's included.

A reexport is the original declaration under a second visible path
(`docs/language/modules-design.md` §3.4): `parser::token` and
`parser::primitives::token` are one function, `parser::Consumes` and
`parser::contracts::Consumes` one class, and a certificate built through
either spelling is accepted by the other. A client may import a component
directly, alone or beside the facade, without ambiguity or conversions;
qualified use through the component still works. Axiom audits report the
component that owns a proof, not the facade.

## Dependency and proof boundaries

The core has no dependency on another parser component. Contracts depend only
on the core. Diagnostics depend on contracts and the core; combinators also
use diagnostics. Primitives, recursion, and repetition build on combinators
and the lower layers, without depending on one another.

General contract definitions belong in `parser::contracts`; rules establishing
those contracts for a particular operation belong beside that operation.
Recognition-specific relations and exact head/suffix witnesses live with
recognition. Cursor arithmetic and suffix laws stay with the cursor model.

`CompleteSpec` strengthens a successful parse with an empty remainder. It is
not a completeness theorem saying that every valid input is accepted.
The [chunk parser](chunks.hthr) proves completeness for a specific pattern.
A client supplies a rule for a head and tail, the piece emitted, and the
remaining input. `decodes_nil` and `decodes_cons` build derivations.
`decodes_uncons` exposes the first piece and the derivation for the rest.

A `ChunkReader` consumes the head and returns at most the length of the tail
as remaining input. Progress bounds recursion. Each rule is responsible
for the actual contents of that remainder. `Implements` establishes the
two directions for a single unit. From this, `chunks_iff` gives both
directions for a complete input, `chunks_unique` gives determinism and
`chunks_refused` rules out every output on failure. With a local
`Nonexpanding` proof, `chunks_prefix_fit` bounds every partial derivation
without reference to an executable reader.

[`ChunkParser`](chunk_choice.hthr) carries a reader, its grammar and the
proof that they agree. Combine `ChunkParser::copy` and
`ChunkParser::read_then` with `ChunkParser::choose` to dispatch on the
head token. Failure of the selected branch fails the unit. For in-place
use, prove the remaining width condition `p.room` and pass it to `p.fits`.
See [the guide](../../../docs/library/parser-library.md#committed-choice-within-a-unit)
for a worked example.

Use `chunks(reader, expected)` for an atomic parse of the remaining input.
`chunks_at` works at any valid cursor. Success ends at EOF. Failure is
retryable at the original cursor, even after a valid prefix. A client that
needs an error location within a unit must track that information separately.
See the [small client](../../_tests/std/parser_chunks_tests.hthr) and the
[literal grammar](../../lang/lexer/lexer_literal.hthr).

To verify a second implementation, fix its final observation and supply
a `ChunkSimulation`. Its invariant `at(pre, rest)` relates the output
already produced and the input still to read to that observation.
At EOF prove `post(Some(pre))`. On a refused unit prove `post(None)`.
On a successful unit reestablish the invariant for the extended prefix
and returned remainder. `simulate_chunks` then proves the postcondition
of `decode_chunks` from the initial invariant. See
[the quoted loop](../../lang/lexer/lexer_quoted_agreement.hthr) for an
instance with a mutable buffer and two cursors.

The shared fixture in `crates/elab/tests/support/parser.rs` loads these modules
in dependency order for the parser and calculator acceptance tests. The parser
tests check this fixture once per process, then fork independent clients from
its checked semantic image. Every client proof and refusal is still checked.
CLI users get the module order through ordinary imports.
