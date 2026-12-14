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

## Imports

`lib/std/parser.hthr` beside `lib/std/parser/` forms a package root
(`docs/language/module-paths-design.md`): `import parser;` finds the facade and
its `self::*` export edges load the submodules with no `-L` of their own.
`import parser;` is the whole library. For example:

```heather
import parser;
import list;
import result;

fn next_number() -> Parser<Nat,Nat> {
    parser::token<Nat>(1).map(Succ)
}
theorem example(): parser::run(next_number(),[2]) = Ok<Nat,ErrorView>(3) {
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
General completeness, boundary-preservation contracts, and printer round-trip
contracts remain future work; this split adds no new semantic guarantees.

The shared fixture in `crates/elab/tests/support/parser.rs` loads these modules
in dependency order for the parser and calculator acceptance tests. The parser
tests check this fixture once per process, then fork independent clients from
its checked semantic image. Every client proof and refusal is still checked.
CLI users get the module order through ordinary imports.
