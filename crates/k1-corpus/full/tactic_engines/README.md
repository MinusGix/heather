# Tactic engines in K1

Base commit `a41506bcb`. Two of seven legacy files have a counterpart for
every declaration. Five are partial. The project exercises closed decisions,
including rejected candidate proofs. It does not install tactics in Heather.

## Coverage

The integration test parses column-zero declaration headers in each entire
legacy file, including declarations inside the ring section. It counts a
`register def` once for its definition. Imports, registration actions,
constructors and generated slots are excluded. For each legacy header it
consumes one same-category declaration from the parsed K1 AST for that file,
using the explicit rename map in `tests/full_tactic_engines.rs`. An unmatched
helper cannot fill a gap. The test pins mapped, total and mapped theorem
counts separately. This measures source correspondence only.

LOC includes comments and blanks. K1 declarations and theorems include
helpers. The last two columns count only legacy counterparts.

| Legacy file | Legacy LOC | K1 LOC | K1 decls | K1 thms | Mapped thms | Mapped decls |
|---|---:|---:|---:|---:|---:|---:|
| simp_laws.hthr | 104 | 73 | 9 | 1 | 0 | 8/8 |
| simp.hthr | 239 | 158 | 28 | 1 | 0 | 19/25 |
| cutsat_diag.hthr | 552 | 433 | 101 | 1 | 0 | 31/31 |
| ring.hthr | 1,072 | 375 | 56 | 15 | 11 | 50/92 |
| cutsat_cert.hthr | 2,705 | 680 | 99 | 9 | 6 | 87/230 |
| cutsat_solver.hthr | 2,575 | 646 | 60 | 1 | 0 | 53/140 |
| hgrind_core.hthr | 2,434 | 426 | 69 | 23 | 23 | 69/191 |
| **Total** | **9,681** | **2,791** | **422** | **51** | **40** | **317/717** |

Support adds 401 lines in three files. The shared structural data, map
invariants and equality lemmas are adapted from the existing tactic corpus.
The project exports and independently replays 700 globals. The test rejects
assumptions and proof gaps in source, inspects every exported declaration
and checks every global after wire replay. It generates artifacts in a
temporary directory. The cache driver also verifies the project in K1 and
arena and reloads each registry delta.

## Port boundaries and cutover work

Line references below are in `lib/std/tactic/` at the base commit.

- **simp_laws and simp.** The five sets preserve the order of all 35 laws.
  IDs 0–3 denote types, 4–8 denote sets and 10–44 denote laws. The comments
  give the symbol table. The caller supplies the registry, target, interned
  handles, view, lookup, resolution and simplifier callbacks. Reasons and
  refusal notes are structured values. Traversal retains the 256-step
  budget and visits match bodies after the pending work. At simp lines
  184–225 the host must actually rewrite goals and check law termination
  and joinability. An arena probe with `by simp_check([simp_nat_arith()])`
  reported that the tactic was unknown. The six proofs at 229–239
  remain absent. Counting resolved laws in the fixture does not prove
  those properties. A live adapter must resolve the symbols in the goal's
  world and submit the returned proof.
- **cutsat_diag.** The snapshot adapter tags recognized globals (table in
  the file), collapsing ripple aliases. Text is a list of Unicode scalars.
  The port renders terms and models, classifies wrap hypotheses, drops
  bounds, checks a proposed native certificate, and selects the diagnosis.
  Lines 453–462 still require a native callback and a stage-0 fallback
  solver. The wrap test supplies a candidate equality leaf for the relaxed
  constant row. No external solver ran.
- **ring.** All expression, polynomial, natural and relative evaluators and
  the normalizer are present. The relative interpreter passes an operation
  dictionary explicitly. Comparison, term elimination, monomial basis,
  hypothesis and natural lifting proofs replay. The integer algebra used
  at 210–249 and 311–457 needs associativity, distributivity, inverse and
  power proofs for the structural integer operations. Missing results
  include normalization soundness at 466–529 and natural certificates at
  633–648. The relative proofs at 689–1072 require the equivalence and
  congruence laws of the ring in the section at 665. Equality of computed
  normal forms alone cannot close a live goal.
- **cutsat_cert.** All 16 step cases (570–754), all eight proof cases
  (816–875), hypothesis loading, linearization and the constructor API
  are present. Functional shadowing writes replace the trie at 758–815.
  Database validity is proved for empty maps, writes, lists and trees.
  Polynomial and Euclidean arithmetic proofs at 153–519 still need the
  ordered integer library, including division reconstruction at 375–393.
  The missing step and tree soundness proofs at 913 and 1392 block
  refutation at 1628–1653. The linearization theorem at 1689 and most
  reflection bridges through 2659 also remain open. Never treat the Boolean
  checker result as a kernel proof of a contradiction.
- **cutsat_solver.** Includes arithmetic and immediate clash search
  (21–337), disjunction and disequality lookup (1642, 1688), and the
  native path (2242–2575) with serialization, decoding, certificate
  validation and split retries. Arena reports `Nat literal overflow` for
  18446744073709551616 at 2243. The port uses the successor of the maximum
  unsigned word. Small fixtures do not establish practical evaluation of
  large signed words. The remaining stage-0 pipeline at 339–2241 includes
  row normalization, cuts, elimination, model reconstruction and recursive
  search at 1982. These stages are unported. The fallback callback exposes
  that gap. The literal error was worked around and does not explain the
  missing search.
- **hgrind_core.** Includes 23 logic lemmas, head lookup and interning
  utilities (625–768), graph access (1069–1089), serialization, proof-edge
  parsing and bounded path search (1414–1545), and list utilities
  (2396–2434). Expressions are optional interned handles. Missing portions
  include squash and order lemmas (75–160), host references (179–624),
  snapshot construction and merging (769–1068, 1097–1413), and dependent
  proof reconstruction and host interaction (1547–2395). A found path
  still needs its edge proofs checked in the current local context.

## Release measurements

Linux x86-64, Xeon Platinum 8573C, five visible CPUs, rustc 1.100.1.
Medians of five runs after one warm-up. Each sample starts with an empty
module cache. Each phase runs in a fresh process. The timer covers
`build_file` or `wire::replay` on bytes already read. VmHWM is the process
high-water mark immediately after that call, before further verification.
Build bytes are newly stored segment and registry bytes. Replay bytes are
the full wire input. Warmth refers to the module cache only.

| Phase | Modules checked | Wall ms | Bytes | VmHWM KiB |
|---|---:|---:|---:|---:|
| Cold | 10 | 501.348524 | 488705 | 23836 |
| Warm | 0 | 26.371735 | 0 | 6080 |
| Opaque edit in cutsat_cert | 1 | 231.549647 | 88873 | 20584 |
| Independent replay | — | 54.356033 | 244986 | 4388 |

The verification pass changes a theorem body in each of the seven ports,
requires a different proof and identical interface, and checks that the
rebuilt set contains exactly its owner. The timed certificate edit is
already cached in both forms, so verification uses a third proof there.

Closed `Env::whnf` calls use the replayed environment and a 100,000,000
step budget per call. Each result is compared with the expected Boolean
constructor. All times below are median milliseconds.

| Workload | Expected | ms |
|---|---|---:|
| default_selected | true | 3.263474 |
| disabled | true | 0.087778 |
| resolution_error | true | 0.592305 |
| distribute | true | 0.428612 |
| ring_commutes | true | 0.159829 |
| ring_differs | false | 0.044767 |
| cert_valid | true | 0.308649 |
| cert_bad_weight | false | 0.385037 |
| split_valid | true | 0.085302 |
| split_invalid | false | 0.087425 |
| native_valid | true | 0.885712 |
| native_forged | false | 1.443120 |
| decoded | true | 1.510664 |
| bad_decode | false | 0.434408 |
| solver_clash | true | 0.109652 |
| fits | true | 0.038290 |
| overflows | false | 0.039191 |
| relaxed | true | 1.982808 |
| render_model | true | 1.252707 |
| diagnose_wrap | true | 45.940468 |
| path_found | true | 0.788228 |

The differential diagnostic dominates these small fixtures. It combines
row relaxation, native-response validation and traversal of generated
text. The width-only checks take about 0.04 ms. Structural arithmetic,
list-based text and linear shadowing lookups are scaling risks. These
timings do not isolate their individual costs or measure host latency.
