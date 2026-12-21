# K1 in Heather

This library implements a small executable fragment of Heather in Heather.
Use the unified import root. From the repository root run

```sh
cargo build --release --bin heather
target/release/heather check --root lib --deny-axioms --cache /tmp/k1-kv-cache --json lib/k1/entry.hthr
cargo test -p heather-k1-corpus --test k1_in_k1 --test selfcheck
```

## Try a program

Import `k1::entry` from a file checked under the same root. The source
API accepts lists of scalar codes, so a closed theorem can run the entire
compiler fragment by reduction. For a validated `std::text` string use
`lexString` or `checkString`.

```heather
import k1::entry;

// fn id(x:Nat)->Nat{x}
theorem accepts_id():
    accepts([102, 110, 32, 105, 100, 40, 120, 58, 78, 97, 116, 41, 45, 62, 78, 97, 116, 123, 120, 125]) == True { Refl() }
```

`parse_file` returns an optional list of declarations. `pipeline` returns
the checked environment or `None`. Only successful declarations extend the
environment. For instance, `inductive I{A}fn f()->I{A}` introduces the
family, constructor and recursor before checking the function. The tests
distinguish a syntax error from a well-formed program rejected by elaboration.

## Layers

| Directory | Declarations | Theorems | Responsibilities |
| --- | ---: | ---: | --- |
| kernel | 253 | 60 | Levels, expressions, judgments, K1 v2 decoding and laws |
| syntax | 115 | 32 | Tokens, scanner, surface trees, parser and printer |
| elab | 77 | 17 | Name lookup, term lowering and checked declaration sequences |
| entry.hthr | 3 | 0 | Standard string adapters |

The 448 source declarations include 109 theorems. Counts exclude imports,
namespace wrappers, generated kernel slots and the standard library.

* `kernel/check.hthr` provides the shared admission function `check_decl`.
  The decoder reads the `K1\0\x02` format supported by the original corpus
  checker. `decode_and_check` takes byte values and `check_bytes` takes
  width-eight bit vectors. Both return 1 for acceptance and 0 for rejection.
  Definitions, inductive blocks, records and coinductive signatures share
  the same table. There is no axiom declaration constructor.
* `kernel/laws.hthr` proves order and maximum laws under arbitrary level
  valuations, reflexivity of the executable comparison, specialization
  laws, and structural `shift_zero`, `shift_add` and `subst_closed`.
  `Kernel::check_sound` relates success to inference and conversion.
  `Kernel::decoder_sound` bounds the depth of accepted DAG nodes. These
  lemmas leave full semantic soundness and wire equivalence open.
* `syntax/parser.hthr` dispatches declarations by keyword and uses Pratt
  binding powers for applications, arithmetic, comparisons, equality and
  arrows. Recursion budgets derive from token counts. `parse` requires a
  single declaration with no trailing tokens. `fmtDecl` prints a tree and
  `fmtFile` joins declarations. The formatter examples check both parses
  directly or pair a canonical layout equality with a successful parse.
* `elab/env.hthr` separates a declaration's local telescope from the global
  signature. Locals become De Bruijn variables and globals use absolute
  slots. `elab/elab.hthr` uses expected types for reflexivity and match
  motives. `elab/pipeline.hthr` lowers plain and directly recursive fields,
  validates signatures, and publishes constructor and projection names.

## Boundaries and tests

The lexer recognizes ASCII names, decimal numerals, line comments and core
punctuation. The surface language includes one declaration per namespace.
Imports, namespaces, codata and infix arithmetic/comparison operators are
syntax only. Elaboration supports annotated functions, theorems, unindexed
monomorphic inductives and structs, typed lambdas, Pi, Sigma, equality,
Refl, J and Nat literals. Matches use a constant motive and either Zero
then Succ or nullary enum cases in declaration order. Term lowering has
a depth budget of 128. The implementation omits implicit solving, tactics,
module loading and diagnostic recovery. It cannot yet compile its own sources.

The source proofs cover identity, polymorphic identity, a typed lambda,
dependent reflexivity, Sigma formation, constructor use, a recursive
inductive, a record and its builder. They reject `fn f()->Nat{Nat}` and
`theorem t():0 == 1{Refl()}`. The Nat match example checks source-to-token
and token-to-admission equalities separately to stay within reduction
limits. The recursive fold and dependent J examples begin at the AST.

The Rust test discovers imports from `lib`, rejects axioms in exported
batches and compares source outcomes against syntax-v2, the arena elaborator
and reference K1. It checks declaration counts, single-declaration kinds
and names, signature sizes and final definition types. Reference replay
covers the entire checker and decoder. The larger graphs reach the
reference kernel's depth limit in the elaborator and standard character
library. The test pins those boundaries and continues checking all
declarations in the arena. A useful next step is to extend the same
differential fixtures to parameterized inductives and general motives.
