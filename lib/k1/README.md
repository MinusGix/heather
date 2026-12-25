# K1 in Heather

This library implements the Rung 1 frontend and an executable K1 checker in Heather.
Use the unified import root. From the repository root run

```sh
cargo build --release --bin heather
target/release/heather check --root lib --deny-axioms --cache /tmp/k1-lg-cache --json lib/k1/entry.hthr
scripts/test -p heather-k1-corpus --test k1_in_k1 --test selfcheck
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
    accepts([102, 110, 32, 105, 100, 40, 120, 58, 78, 97, 116, 41, 45, 62, 78, 97, 116, 123, 120, 125]) == true { Refl() }
```

`parse_file` returns an optional list of declarations. `pipeline` returns
the checked environment or `None`. Only successful declarations extend the
environment. For instance, `inductive I{A}fn f()->I{A}` introduces the
family, constructor and recursor before checking the function. The tests
distinguish a syntax error from a well-formed program rejected by elaboration.

## Layers

| Directory | Declarations | Theorems | Responsibilities |
| --- | ---: | ---: | --- |
| kernel | 305 | 70 | Levels, expressions, judgments, K1 v2 decoding, encoding and laws |
| syntax | 181 | 47 | Tokens, scanner, surface trees, parser and printer |
| elab | 172 | 37 | Name lookup, inference, match lowering, checked declaration sequences and examples |
| entry.hthr | 8 | 2 | String and wire adapters, namespace checks |

The 23 files contain 670 source declarations including 157 theorems,
up from 448 and 109 in 14 files. Counts exclude imports, namespace
wrappers, generated kernel slots and the standard library.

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
* `kernel/encoder.hthr` interns exact node records in child-first order.
  `encode` accepts declarations in source order at universe arity zero.
  `encode_wire` takes explicit declaration arities. Recursors and
  projections are reconstructed by replay. The proofs exercise empty,
  linked, identity, recursive and parameterized list batches, sparse
  level normalization, and definition reading and admission for arbitrary
  roots already in a DAG. A proof for arbitrary interning remains open.
* `syntax/parser.hthr` uses bounded lookahead for adjacent angle
  arguments. It also accepts explicit `::<...>`, grouped binders, arrows
  in ASCII or Unicode, let blocks, qualified names and headers, namespaces, and match
  arms with constructor fields, `with` and `generalizing`. Lists and
  conditionals lower to constructor applications and matches. The
  printer emits a canonical spelling. Proofs cover direct round trips
  and separate layout and parse equalities for larger terms.
* `elab/env.hthr` resolves locals before globals and searches nested
  namespaces from the inside out. Global slots carry implicit arities.
  `elab/inference.hthr` solves fresh first-order variables at each call
  using the result goal and argument types in the declaration's local
  context. The kernel checks the resulting application. A block adds
  one history entry and several slots, only after admission succeeds.
* `elab/cases.hthr` specializes the recursor signature to obtain the
  branch telescopes and induction hypotheses. A local scrutinee can
  occur in the motive. Generalized locals are abstracted in telescope
  order. Record matches apply a branch to the projections. The rewrite
  helper uses J to transport a reflexivity proof along equalities.

## Real source coverage

Use `compile_source(src)` for the complete single-input path. It returns
`None` on failure or `Some(bytes)` containing a K1 v2 batch. For example,
`encode_env` can also export a successful `pipeline` result directly.

The Rust corpus exercises the arena-checked Heather functions with a
test-only lazy evaluator. It takes unmodified declaration spans from
`syntax-v2`. The `core_in_order` test carries one checked environment
through the five files below. It parses imports and supplies the
dependencies in order. It encodes each declaration separately with
absolute global indices, compares the bytes with Rust re-encoding, then
uses Rust to repack and replay the accumulated stream at each file
boundary. This bounds the size of each Heather DAG.

All 258 non-import declarations pass. The final signature contains
294 slots, including constructors, recursors and projections.

| Core file | Declarations excluding imports | Cumulative slots after replay |
| --- | ---: | ---: |
| logic | 67 | 83 |
| bool | 149 | 243 |
| option | 29 | 275 |
| pair | 3 | 281 |
| result | 10 | 294 |

The other differential test also runs complete multi-declaration batches
through the Heather encoder. It compares declaration kinds and names,
slot counts, signature kinds and types, and checks canonical K1 bytes and
Rust replay. The reference elaborator generalizes universes. The test
specializes those parameters to zero for generic signature comparisons
and retains the recursor motive level.

| Input batch | Declarations | Slots | Encoded bytes |
| --- | ---: | ---: | ---: |
| logic through `or_resolve` | 15 | 21 | 2097 |
| bool through `Bool::and_comm` | 10 | 13 | 1375 |
| option through `Option::unwrap_or_of_none` | 7 | 10 | 1273 |
| pair including `Pair::ext` | 3 | 6 | 1053 |
| `Bind`, `Pointed` and all result definitions | 12 | 19 | 2291 |
| List with len, map, append, four equations, rev_acc and rev_fast | 10 | 13 | 1751 |
| level with Digits, wire_digit, LevelExpr, Levels, map_levels and arity | 6 | 17 | 885 |
| preceding level batch plus Expr and walk | 8 | 47 | 3694 |

Every declaration of `level.hthr` and `expr.hthr` is parsed separately.
Only the listed fragments are checked and encoded. Both fragment batches
and seven small programs require byte equality against independently
elaborated Rust output. Generic batches require byte equality after Rust
decoding and re-encoding. Additional tests cover inferred constructor
arguments, lists, let, if, if-let, namespaces and rejected programs.

The Rust reference checker replays all 2,245 slots of the decoder graph.
Its depth limit is reached at parser slot 2,456 of 2,582 for the
pipeline and standard character slot 871 of 2,933 for the entry graph. The arena checks the
complete graphs. These limits apply to replaying the implementation
itself, independently of replaying the emitted programs.

## Boundaries

Whole-file parsing can be memory-intensive in the lazy evaluator.
The core test uses Rust for source boundaries and import order. It
does not load dependencies from the filesystem inside Heather.

Generic arguments default to Sort(0). The current solver does not
delay higher-order constraints or synthesize instances. Families are
unindexed with uniform, direct recursive fields. Match lowering needs
an expected type and supports flat constructor patterns. Explicit
self-calls, nested patterns, arbitrary tactics, infix arithmetic,
codata lowering, and diagnostic recovery remain outside the checked
fragment. Term elaboration has a depth budget of 128.

Rung 2 still needs a dependency driver for imports, scalable lookup
and interning, a native host and a stage-to-stage wire fixpoint. These
tests do not establish that the compiler can rebuild itself.
