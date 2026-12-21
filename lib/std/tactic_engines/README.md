# Tactic engines in K1

Check the engine entry and its imports with
`heather check --root lib --deny-axioms lib/std/tactic_engines/entry.hthr`.
The ten engine files contribute 1,281 declarations, including 516 theorems.
They share the tactic support module, the core types, data lists and numeric
integers. The engine-specific integer operations use structural addition and
multiplication for certificate evaluation. Their names are `engine_iadd` and
`engine_imul`.

> The port coverage below records the pre-cutover audit. See
> `legacy-final-2026-12:crates/k1-corpus/tests/full_tactic_engines.rs` for the
> original mappings. Current tests check the promoted sources directly.

Wave 6 maps **717/717 declarations (100.00%)**, including **244 theorems**,
against `cb8ce340a`. All seven files have a counterpart for every
declaration. The ten K1 modules export **1,857 globals**. The fixtures run closed decisions and reject invalid candidates.
Live tactic registration remains separate.

## Coverage

The archived audit parsed column-zero declaration headers in each entire
legacy file, including declarations inside the ring section. It counted a
`register def` once for its definition. Imports, registration actions,
constructors and generated slots are excluded. For each legacy header it
consumed one same-category declaration from the parsed K1 AST for that file,
using the explicit rename map in `tests/full_tactic_engines.rs`. An unmatched
helper cannot fill a gap. The audit pinned mapped, total and mapped theorem
counts separately. This measures source correspondence only.

LOC counts comments and blanks. K1 counts include helpers. Only the last
two columns count legacy counterparts.

| File | Legacy LOC | K1 LOC | K1 decls | K1 thms | Mapped thms | Mapped |
|---|---:|---:|---:|---:|---:|---:|
| hgrind_core | 2434 | 1987 | 231 | 38 | 37 | 191/191 |
| cutsat_cert | 2705 | 3052 | 470 | 331 | 148 | 230/230 |
| cutsat_solver | 2575 | 2499 | 158 | 1 | 0 | 140/140 |
| cutsat_diag | 552 | 433 | 101 | 1 | 0 | 31/31 |
| ring | 1072 | 874 | 114 | 68 | 53 | 92/92 |
| simp_laws | 104 | 73 | 9 | 1 | 0 | 8/8 |
| simp | 239 | 190 | 36 | 7 | 6 | 25/25 |
| **Total** | 9681 | 9108 | 1119 | 447 | 244 | 717/717 |

`support`, `arithmetic` and `entry` add 815 lines and 166 declarations.
The test rejects proof gaps and axioms, checks every global after wire
replay and verifies the project with both kernels. The cache driver also
reloads each registry delta.

## Port boundaries and cutover work

Line references below are in `lib/std/tactic/` at the base commit.

- **simp_laws and simp.** The five sets preserve the order of all 35 laws.
  IDs 0–3 denote types, 4–8 denote sets and 10–44 denote laws. The comments
  give the symbol table. The caller supplies the registry, target, interned
  handles, view, lookup, resolution and simplifier callbacks. Reasons and
  refusal notes are structured values. Traversal retains the 256-step
  budget and visits match bodies after the pending work. At simp lines
  184–225 the host must actually rewrite goals and check law termination
  and joinability. The six theorems at 229–239 check the exact law lists
  for any renumbering of resolved handles and preserve the host's proof,
  refusal with attempted sets, or resolution error. They do not establish
  that a live checker accepts the laws. A live adapter must resolve names
  in the goal's world and submit the returned proof.
- **cutsat_diag.** The snapshot adapter tags recognized globals (table in
  the file), collapsing ripple aliases. Text is a list of Unicode scalars.
  The port renders terms and models, classifies wrap hypotheses, drops
  bounds, checks a proposed native certificate, and selects the diagnosis.
  Lines 453–462 still require a native callback and a stage-0 fallback
  solver. The wrap test supplies a candidate equality leaf for the relaxed
  constant row. No external solver ran.
- **ring.** The evaluators and normalizer run over structural integers.
  Relative proofs take a ring dictionary with a cast-of-one law.
  `arithmetic` proves the concrete integer laws using pairs of natural
  numbers and equality of differences. The instantiated normalizer proves
  evaluation of sums, products and negations, then soundness over integers
  and naturals, including certificates with an auxiliary zero expression.
- **cutsat_cert.** The checker handles all 16 steps and eight proof cases.
  Database validity uses shadowing functions in place of a trie. Evaluation
  proofs cover linear combinations, conversion of expressions to polynomials
  and division of coefficients. The division proofs reconstruct signed
  dividends and derive both GCD cuts. Unsigned words use natural values
  with explicit range hypotheses where needed. The subtraction proof covers
  both borrowing and exact cancellation. The bitwise bridges use
  little-endian Boolean lists. A mask of k set bits has value 2^k − 1.
  AND stops at the shorter operand, and its value is the remainder modulo
  2^k. For shifted OR in an e+k bit word, the proof masks the input to
  e bits before prepending k zero bits. The result holds for every e and k.
  Neither bridge requires a fixed-width primitive.
  `stepValid` proves that every successful result of `eval_step` denotes
  a true atom. Induction over `CProof` rules out acceptance in a valid
  database, including all three split rules. Both list and tree refutations
  instantiate this induction with the corresponding database builders.
- **cutsat_solver.** The fallback driver recurses on search fuel. Its helpers
  take the smaller search as a callback and thread the split budget, rows
  and next identifier. It derives bounds, eliminates variables, reduces
  divisibility constraints, splits cases and validates candidate models.
  `fallbackClash` checks the returned proof against the original two rows.
  The same input with zero fuel produces no proof. Native serialization
  represents 2^64 as the successor of the maximum word. These small inputs
  give no performance guarantee for large signed words.
- **hgrind_core.** Graph construction, reference caching, snapshot merging,
  opaque application expansion and proof replay use interned handles.
  A blank represents an unresolved expression. Host callbacks provide
  inference, scoped locals, definitional equality, case analysis, field
  lookup and native solving. Equality probes discard tentative state.
  Natural order lemmas use `leb`, with a successor for strict order.
  Tests cover shared applications, duplicate opaque handles, a path with a
  reversed edge and the zero-depth refusal. The path fixture inspects the
  constructed proof expression. A live adapter must still elaborate and
  check such expressions in the target context.

## Missing declaration lines

None. Wave 6 closes lines 913, 1392, 1628, 1639, 1973 and 2600 of
`lib/std/tactic/cutsat_cert.hthr`.

## Verification and release measurements

```sh
cargo test -p heather-k1-corpus --test full_c0 --test full_tactic_engines -- --test-threads=4
cargo clippy --no-deps --all-targets -p heather-k1-corpus -- -D warnings
cargo test --release -p heather-k1-corpus --test full_tactic_engines -- --ignored --nocapture
```

### Wave 4 measurements

Linux x86-64, AMD EPYC 9V74, five visible CPUs, rustc 1.100.1. C0 checks
ran concurrently. Medians of five runs after one warm-up. Each sample starts with an empty
module cache. Each phase runs in a fresh process. The timer covers
`build_file` or `wire::replay` on bytes already read. VmHWM is the process
high-water mark immediately after that call, before further verification.
Build bytes are newly stored segment and registry bytes. Replay bytes are
the full wire input. Warmth refers to the module cache only.

| Phase | Modules checked | Wall ms | Bytes | VmHWM KiB |
|---|---:|---:|---:|---:|
| Cold | 10 | 360.154684 | 835084 | 21008 |
| Warm | 0 | 31.418976 | 0 | 9636 |
| Opaque edit in cutsat_cert | 1 | 61.806761 | 92790 | 11280 |
| Independent replay | — | 60.196041 | 302585 | 4952 |

The verification pass changes a theorem body in each of the seven ports,
requires a different proof and identical interface, and checks that the
rebuilt set contains exactly its owner. The timed certificate edit is
already cached in both forms, so verification uses a third proof there.

Closed `Env::whnf` calls use the replayed environment and a 100,000,000
step budget per call. Each result is compared with the expected Boolean
constructor. All times below are median milliseconds.

| Workload | Expected | Wave 4 ms |
|---|---|---:|
| default_selected | true | 2.328064 |
| sharedApplications | true | 84.468673 |
| reversedEdge | true | 0.323519 |
| noReplayDepth | false | 0.018408 |
| scanSpines | true | 1.534883 |
| distribute | true | 0.317591 |
| diagnose_wrap | true | 31.223213 |
| resolution_error | true | 0.404332 |
| native_valid | true | 0.540628 |
| native_forged | false | 1.010069 |
| decoded | true | 0.664035 |
| bad_decode | false | 0.306203 |
| path_found | true | 0.330030 |
| render_model | true | 0.982107 |
| disabled | true | 0.076486 |
| ring_commutes | true | 0.116046 |
| ring_differs | false | 0.037857 |
| cert_valid | true | 0.240204 |
| cert_bad_weight | false | 0.140703 |
| split_valid | true | 0.061273 |
| split_invalid | false | 0.063616 |
| solver_clash | true | 0.086761 |
| eliminate_clash | true | 10.427975 |
| fallbackClash | true | 42.929634 |
| exhaustedSearch | false | 0.014332 |
| unit_priority | true | 0.142376 |
| residue_found | true | 0.782725 |
| residue_excluded | false | 0.261657 |
| merge_literals | true | 0.561741 |
| fits | true | 0.027722 |
| overflows | false | 0.029114 |
| relaxed | true | 1.655937 |
