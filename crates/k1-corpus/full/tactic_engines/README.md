# Tactic engines in K1

Wave 4 maps **582/717 declarations (81.2%)**, including **110 theorems**,
against `16f389999`. That adds 138 mappings to the previous 444. Four
files now have a counterpart for every declaration. The ten K1 modules
export **1,356 globals** (+284). The fixtures run closed decisions and
reject invalid candidates. Live tactic registration remains separate.

## Coverage

The integration test parses column-zero declaration headers in each entire
legacy file, including declarations inside the ring section. It counts a
`register def` once for its definition. Imports, registration actions,
constructors and generated slots are excluded. For each legacy header it
consumes one same-category declaration from the parsed K1 AST for that file,
using the explicit rename map in `tests/full_tactic_engines.rs`. An unmatched
helper cannot fill a gap. The test pins mapped, total and mapped theorem
counts separately. This measures source correspondence only.

LOC counts comments and blanks. K1 counts include helpers. Only the last
two columns count legacy counterparts.

| File | Legacy LOC | K1 LOC | K1 decls | K1 thms | Mapped thms | Mapped |
|---|---:|---:|---:|---:|---:|---:|
| hgrind_core | 2434 | 1987 | 231 | 38 | 37 | 191/191 |
| cutsat_cert | 2705 | 802 | 142 | 51 | 46 | 127/230 |
| cutsat_solver | 2575 | 2499 | 158 | 1 | 0 | 140/140 |
| cutsat_diag | 552 | 433 | 101 | 1 | 0 | 31/31 |
| ring | 1072 | 598 | 78 | 34 | 27 | 66/92 |
| simp_laws | 104 | 73 | 9 | 1 | 0 | 8/8 |
| simp | 239 | 158 | 28 | 1 | 0 | 19/25 |
| **Total** | 9681 | 6550 | 747 | 127 | 110 | 582/717 |

`support`, `arithmetic` and `entry` add 506 lines and 112 declarations.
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
- **ring.** The evaluators and normalizer run over structural integers.
  Relative proofs take an explicit ring dictionary. Wave 4 uses right
  distributivity and inverse uniqueness to prove negation of casts, products,
  sums and polynomial evaluations. Term evaluation and cancellation of a
  zero difference also replay. Multiplication and addition of polynomials,
  normalization soundness and the final certificates still need proofs.
- **cutsat_cert.** The checker handles all 16 steps and eight proof cases.
  Database validity uses shadowing functions in place of a trie. This
  wave proves equality, sign, squash and decidability lemmas. Integer
  `same` and `eq_bit` share one structural Boolean comparison. A successful
  Boolean check still needs step and tree soundness to derive refutation.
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

Each number starts one of the 135 unmapped declarations in `lib/std/tactic`
at `16f389999`.

| File | Lines |
|---|---|
| simp | 229, 231, 233, 235, 237, 239 |
| ring | 210, 219, 228, 237, 311, 349, 367, 377, 392, 418, 440, 466, 502, 511, 524, 633, 637, 777, 820, 840, 866, 894, 922, 958, 1003, 1023 |
| cutsat_cert | 153, 161, 171, 195, 207, 213, 249, 261, 272, 278, 297, 360, 369, 375, 424, 461, 758, 765, 790, 897, 906, 913, 1392, 1628, 1639, 1689, 1710, 1718, 1725, 1732, 1740, 1747, 1754, 1761, 1768, 1782, 1790, 1798, 1831, 1841, 1848, 1873, 1877, 1888, 1901, 1911, 1920, 1924, 1936, 1941, 1947, 1953, 1973, 1981, 1988, 2000, 2006, 2065, 2104, 2112, 2120, 2131, 2139, 2154, 2191, 2195, 2209, 2228, 2235, 2242, 2250, 2263, 2271, 2279, 2287, 2303, 2310, 2317, 2336, 2355, 2374, 2394, 2397, 2416, 2419, 2422, 2428, 2505, 2509, 2513, 2520, 2539, 2560, 2579, 2600, 2610, 2618, 2626, 2630, 2634, 2638, 2642, 2650 |

## Verification and release measurements

```sh
cargo test -p heather-k1-corpus --test full_c0 --test full_tactic_engines -- --test-threads=4
cargo clippy --no-deps --all-targets -p heather-k1-corpus -- -D warnings
cargo test --release -p heather-k1-corpus --test full_tactic_engines -- --ignored --nocapture
```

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
