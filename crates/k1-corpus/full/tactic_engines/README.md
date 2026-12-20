# Tactic engines in K1

Wave 2 at `32d2b1270`. Two of seven legacy files have a counterpart for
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
helpers. The last three columns count only legacy counterparts. The mapped theorem
column is for Wave 2.

| Legacy file | Legacy LOC | K1 LOC | K1 decls | K1 thms | Mapped thms | HM | Wave 2 |
|---|---:|---:|---:|---:|---:|---:|---:|
| simp_laws.hthr | 104 | 73 | 9 | 1 | 0 | 8/8 | 8/8 |
| simp.hthr | 239 | 158 | 28 | 1 | 0 | 19/25 | 19/25 |
| cutsat_diag.hthr | 552 | 433 | 101 | 1 | 0 | 31/31 | 31/31 |
| ring.hthr | 1,072 | 491 | 70 | 26 | 21 | 50/92 | 60/92 |
| cutsat_cert.hthr | 2,705 | 729 | 118 | 28 | 25 | 87/230 | 106/230 |
| cutsat_solver.hthr | 2,575 | 1,546 | 121 | 1 | 0 | 53/140 | 114/140 |
| hgrind_core.hthr | 2,434 | 760 | 109 | 28 | 28 | 69/191 | 106/191 |
| **Total** | **9,681** | **4,190** | **556** | **86** | **74** | **317/717** | **444/717** |

Support adds 447 lines in three files. The shared structural data, map
invariants and equality lemmas are adapted from the existing tactic corpus.
The project exports and independently replays 1,072 globals. HM had 700.
This wave adds 127 mapped declarations and 372 globals. The test rejects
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
  633–643. Natural hypothesis lifting at 644 now replays. Relative proofs
  take the caller's relation and laws explicitly. They cover left
  commutation, powers, basis, hypotheses and natural casts. The remaining
  relative normalization proofs need the inverse and distributive laws. Equality of computed
  normal forms alone cannot close a live goal.
- **cutsat_cert.** All 16 step cases (570–754), all eight proof cases
  (816–875), hypothesis loading, linearization and the constructor API
  are present. Functional shadowing writes replace the trie at 758–815.
  Database validity is proved for empty maps, writes, lists and trees.
  Polynomial and Euclidean arithmetic proofs at 153–519 still need the
  ordered integer library, including division reconstruction at 375–393.
  The missing step and tree soundness proofs at 913 and 1392 block
  refutation at 1628–1653. The linearization theorem at 1689 and most
  reflection bridges through 2659 also remain open. Natural equality at
  2400–2415 and Boolean and propositional bridges at 2468–2504 replay. The checker
  returns a Boolean. Refutation still needs the soundness proofs.
- **cutsat_solver.** Includes arithmetic and immediate clash search
  (21–337), disjunction and disequality lookup (1642, 1688), and the
  native path (2242–2575) with serialization, decoding, certificate
  validation and split retries. Arena reports `Nat literal overflow` for
  18446744073709551616 at 2243. The port uses the successor of the maximum
  unsigned word. Small fixtures do not establish practical evaluation of
  large signed words. The port now normalizes rows, selects and substitutes
  unit equations, partitions bounds, generates Fourier–Motzkin combinations
  and searches residue classes under a partial model. The elimination
  fixture produces a constant conflict and validates its generated proof.
  Separate fixtures check variable priority and an inclusive upper bound
  with a negative control. Divisibility cuts, upper-bound derivations and
  the recursive driver at 1982 still block end-to-end fallback search.
- **hgrind_core.** Includes 28 logic lemmas, reference records and raw
  proof-expression builders, interning utilities, graph access, snapshot
  remapping and structural merging, serialization, edge parsing and bounded
  path search. The merge fixture coalesces equal literal heads with distinct
  handles. A reference is an interned ID and a raw expression can contain
  blanks. These builders do not submit proofs to the host. Missing pieces
  include squash and order proofs, reference loading, graph construction
  and dependent reconstruction of paths in the local context.

## Missing declaration lines

Each number is the first line of one unmapped legacy declaration at
`32d2b1270`. The table covers the partial files in the coverage table.

| File | Lines |
|---|---|
| `simp` | 229, 231, 233, 235, 237, 239 |
| `ring` | 210, 219, 228, 237, 311, 349, 367, 377, 392, 418, 440, 466, 502, 511, 524, 633, 637, 698, 718, 721, 760, 777, 820, 840, 850, 866, 894, 922, 958, 1003, 1012, 1023 |
| `cutsat_cert` | 153, 161, 171, 195, 207, 213, 249, 261, 272, 278, 297, 350, 352, 354, 356, 360, 369, 375, 424, 461, 758, 765, 790, 897, 906, 913, 1392, 1628, 1639, 1689, 1710, 1718, 1725, 1732, 1740, 1747, 1754, 1761, 1768, 1778, 1782, 1790, 1798, 1816, 1819, 1821, 1822, 1823, 1826, 1827, 1828, 1831, 1841, 1848, 1873, 1877, 1888, 1901, 1911, 1920, 1924, 1936, 1941, 1947, 1953, 1973, 1981, 1988, 2000, 2006, 2065, 2104, 2112, 2120, 2131, 2139, 2154, 2191, 2195, 2209, 2228, 2235, 2242, 2250, 2263, 2271, 2279, 2287, 2303, 2310, 2317, 2336, 2355, 2374, 2394, 2397, 2416, 2419, 2422, 2428, 2434, 2437, 2440, 2443, 2449, 2452, 2455, 2461, 2505, 2509, 2513, 2520, 2539, 2560, 2579, 2600, 2610, 2618, 2626, 2630, 2634, 2638, 2642, 2650 |
| `cutsat_solver` | 551, 595, 608, 626, 660, 699, 737, 759, 794, 878, 896, 912, 935, 984, 1700, 1713, 1730, 1763, 1789, 1807, 1852, 1898, 1911, 1928, 1965, 1982 |
| `hgrind_core` | 75, 79, 81, 89, 93, 100, 108, 116, 124, 265, 269, 281, 335, 364, 417, 425, 429, 433, 437, 466, 498, 545, 555, 565, 572, 769, 776, 794, 823, 862, 903, 910, 917, 931, 935, 1058, 1062, 1215, 1222, 1235, 1252, 1268, 1336, 1346, 1362, 1367, 1394, 1547, 1557, 1561, 1572, 1588, 1600, 1608, 1657, 1698, 1726, 1845, 1885, 1910, 1935, 1939, 1955, 1962, 1969, 1979, 1989, 2002, 2012, 2053, 2063, 2095, 2109, 2126, 2136, 2188, 2198, 2215, 2223, 2232, 2247, 2271, 2355, 2372, 2386 |

## Release measurements

Linux x86-64 with five visible CPUs and rustc 1.100.1. HM figures are
from the previous README on a Xeon Platinum 8573C. Wave 2 used an AMD EPYC
9V74 while c0 verification ran concurrently. Hardware, load and compiler
changes limit performance comparisons across these runs.
Medians of five runs after one warm-up. Each sample starts with an empty
module cache. Each phase runs in a fresh process. The timer covers
`build_file` or `wire::replay` on bytes already read. VmHWM is the process
high-water mark immediately after that call, before further verification.
Build bytes are newly stored segment and registry bytes. Replay bytes are
the full wire input. Warmth refers to the module cache only.

| Run | Phase | Modules checked | Wall ms | Bytes | VmHWM KiB |
|---|---|---:|---:|---:|---:|
| HM | Cold | 10 | 501.348524 | 488705 | 23836 |
| HM | Warm | 0 | 26.371735 | 0 | 6080 |
| HM | Opaque edit in cutsat_cert | 1 | 231.549647 | 88873 | 20584 |
| HM | Independent replay | — | 54.356033 | 244986 | 4388 |
| Wave 2 | Cold | 10 | 247.562442 | 545782 | 16084 |
| Wave 2 | Warm | 0 | 19.366237 | 0 | 6836 |
| Wave 2 | Opaque edit in cutsat_cert | 1 | 45.774008 | 79595 | 8728 |
| Wave 2 | Independent replay | — | 32.061416 | 174423 | 3656 |

The verification pass changes a theorem body in each of the seven ports,
requires a different proof and identical interface, and checks that the
rebuilt set contains exactly its owner. The timed certificate edit is
already cached in both forms, so verification uses a third proof there.

Closed `Env::whnf` calls use the replayed environment and a 100,000,000
step budget per call. Each result is compared with the expected Boolean
constructor. All times below are median milliseconds.

| Workload | Expected | HM ms | Wave 2 ms |
|---|---|---:|---:|
| default_selected | true | 3.263474 | 2.265813 |
| distribute | true | 0.428612 | 0.306213 |
| diagnose_wrap | true | 45.940468 | 31.936378 |
| resolution_error | true | 0.592305 | 0.357460 |
| native_valid | true | 0.885712 | 0.467336 |
| native_forged | false | 1.443120 | 0.901091 |
| decoded | true | 1.510664 | 0.603251 |
| bad_decode | false | 0.434408 | 0.286973 |
| path_found | true | 0.788228 | 0.308566 |
| render_model | true | 1.252707 | 0.939510 |
| disabled | true | 0.087778 | 0.064858 |
| ring_commutes | true | 0.159829 | 0.113462 |
| ring_differs | false | 0.044767 | 0.031758 |
| cert_valid | true | 0.308649 | 0.228996 |
| cert_bad_weight | false | 0.385037 | 0.132130 |
| split_valid | true | 0.085302 | 0.060111 |
| split_invalid | false | 0.087425 | 0.059500 |
| solver_clash | true | 0.109652 | 0.076966 |
| eliminate_clash | true | — | 10.457128 |
| unit_priority | true | — | 0.131299 |
| residue_found | true | — | 0.815032 |
| residue_excluded | false | — | 0.287354 |
| merge_literals | true | — | 0.543651 |
| fits | true | 0.038290 | 0.026971 |
| overflows | false | 0.039191 | 0.026750 |
| relaxed | true | 1.982808 | 2.241076 |

The diagnostic takes the longest time in these fixtures. It combines row
relaxation, native-response validation and traversal of generated text.
Elimination includes checking the generated proof. These timings do not
measure host latency.
