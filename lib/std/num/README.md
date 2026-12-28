# Numeric library in K1

Check this library with `heather check --root lib lib/std/num.hthr`.
Import `std::num::numbers` for Nat, Int and Rat. The nine numeric files
declare 1,429 items including 1,116 theorems. They share Bool, Option, Pair, And, Or and
Iff with core. The numeric helpers `Nat::choose`, `Nat::twice`, `Nat::isqrt`,
`Nat::fact`, etc. live under `Nat::*`, while `nat_cong` and `nat_add_eq` remain
`int_neg` distinguish arithmetic operations from other library helpers.

> The port coverage below records the pre-cutover audit. See
> `legacy-final-2026-12:crates/k1-corpus/tests/full_num.rs` for the
> original mappings. Current tests check the promoted sources directly.

Lane IS maps **1,012/1,012** named legacy declarations across eight
targets, up from 906. The 106 additions cover the remaining Nat proof,
97 Rat declarations and eight CReal Lipschitz declarations. The numbers
facade has imports only.

| Module | Legacy LOC | K1 LOC | K1 decls | K1 thms | HK | Current | Coverage |
|---|---:|---:|---:|---:|---:|---:|---:|
| numbers | 7 | 5 | 0 | 0 | 0 | 0/0 | — |
| sub_repr | 34 | 55 | 16 | 7 | 3 | 3/3 | 100% |
| bounded | 460 | 200 | 51 | 22 | 30 | 30/30 | 100% |
| bounded_int | 548 | 221 | 56 | 18 | 28 | 28/28 | 100% |
| nat | 2904 | 1359 | 468 | 385 | 217 | 341/341 | 100% |
| int | 2192 | 932 | 273 | 220 | 162 | 220/220 | 100% |
| creal_lipschitz | 279 | 438 | 90 | 63 | 4 | 13/13 | 100% |
| rat | 2752 | 1650 | 462 | 397 | 121 | 377/377 | 100% |
| Total | 9176 | 4860 | 1416 | 1112 | 565 | 1012/1012 | 100% |

Physical lines include comments and blanks. The archived audit parsed
column-zero legacy headers, including evidence theorems, and consumed
distinct K1 AST declarations by category. The rename table handles
collisions after removing qualifiers. Classes and records count as data,
theorems are a subset, and helpers add no matches. Instances, designations,
registrations, constructors and generated slots are excluded. The three
exports in numbers are checked as imports. The DivMod types have distinct
names here. Coverage measures source correspondence only.

The entry module (now `lib/std/num.hthr`) had 29 lines, 14 declarations and four theorems.
Before unification the nine modules exported 1,619 globals. Tests check for axioms in the source,
export and replayed environment, scan for proof placeholders and verify
cached builds in both kernels. All serialized artifacts are temporary.

## Representations

* SubRepr takes the model injection and fit predicate explicitly. It keeps
  squashed witnesses, the section law and injectivity. The bounded
  dictionaries carry operation laws and use model comparisons. Increment
  can reconstruct its result through the section. The proofs cover
  decreasing distance, wraparound and both clamp bounds.
* Fin and Word use a value with a squashed range proof. SignedWord(k)
  represents the interval from −2^k inclusive to 2^k exclusive. Explicit
  dictionary builders cover these models and lift unsigned ranges to Int.
  Native bit-vector operations, casts and automatic instance registration
  remain integration work at bounded 47–95 and 319–460 and bounded_int
  49–145 and 302–548. This project has no registry sidecars.
* Nat uses transparent recursion for multiplication. Its modulo transport,
  rounding, division digits, fuel bounds, checked estimates, powers by
  squaring, square root and bit-width estimates have proofs. Long division
  returns immediately for a dividend below the divisor. The port uses
  a single-constructor inductive with explicit quotient and remainder
  projections. Linear side conditions use `omega`. Nat 407 calls
  the installed `le_unique()` proof for the sealed order. The arena hook
  and 59-helper cache loader are available together in upstream
  `4e77ab13b`, included in this branch's base `21e108a75`.
* Int uses OfNat and NegSucc. For a negative dividend −(n+1) and positive
  divisor d, write n = qd + r. The quotient is −(q+1) and the remainder
  is d−1−r. A negative divisor changes the quotient sign.
  `divmod_reconstruct` proves reconstruction for the computed pair and
  `divmod_bounds` proves both bounds for a nonzero divisor.
  `idiv_mul_add_mod`, `mod_nonneg` and `mod_lt_abs` expose those laws
  with an explicit equation identifying the pair. `ofNat_hom` packages
  the embedding laws in a specialized record. These adaptations count
  toward source coverage. They change how callers supply arguments.
* Rat stores a signed numerator and the predecessor of a positive
  denominator. The cross-product proofs use the laws of the port's
  transparent arithmetic. The built-in polynomial tactics do not directly
  normalize `rSame` over this representation. The port proves ordered
  products, cancellation, reciprocal and division laws. Evidence wrappers
  at 2282–2416 take explicit premises, including the wrappers named after
  arithmetic tactics. They provide no automatic premise search.
  For the square-root grid, division by the denominator and the natural
  square-root bounds enclose the absolute value between consecutive
  squared grid points. `root_floor_regular` applies this enclosure twice
  to bound the distance at different precisions.
* CReal uses regular rational sequences. RatLip expresses two-sided
  bounds through absence of an eventual strict gap. `cscaled` uses
  the bit width of a ceiling to bound the scaled error. The extension uses
  a regular diagonal. Sample bounds relate the gap order to estimates at
  finite precision. These estimates give proximity, deviation, agreement
  on rationals and preservation of real equality. The parity laws accept
  any sequence `y` with a pointwise `Negates(x, y)` witness. Use
  `real_neg(x)` and `real_neg_at(x)` for the canonical negation. Keeping
  that witness explicit avoids exhausting kernel fuel during conversion.
* The two Rat homomorphisms package the operation and order laws in
  `RatHom`. The total reciprocal handles zero separately from the
  apartness-based inverse. Bounds for products and reciprocals feed
  the distance estimates. The one-sided root arguments use the shrinking
  interval between consecutive grid points. `Rat::le_div_of_mul_le`
  maps to `rle_div_of_mul_le` to avoid the Nat name.

## Unmapped declaration starts

None. All named starts in the eight files under `lib/std/num` on
`21e108a75` have distinct matches in their respective modules.

## Verification and benchmark

```sh
scripts/test -p heather-k1-corpus --test full_num --test full_data -- --test-threads=4
cargo clippy --no-deps --all-targets -p heather-k1-corpus -- -D warnings
scripts/test --release -p heather-k1-corpus --test full_num full_num_bench -- --ignored --exact --nocapture
```

The ordinary test checks ten closed evaluations, including the midpoint
of zero and one and the total reciprocal of zero. It also checks wire replay.
The shared `std_facade_opaque_edits` project test checks cold and warm
caches and proof edits across the full library. The pre-cutover
revision exported 571,547 wire bytes. The ignored benchmark is separate.

### Historical measurements at 906 mappings

The Linux release benchmark takes one warm-up and five samples. Each
timed build and independent wire replay runs in a fresh process.
VmHWM is captured before separate verification. Wall time excludes
compilation of the harness, verification after building and reading
the wire file before replay. Cold means an empty module cache. Bytes
measure new segments for builds and input size for replay.

| Phase | Checked modules | HK ms | 906-port ms | Bytes | 906-port VmHWM KiB |
|---|---:|---:|---:|---:|---:|
| Cold | 9 | 3230.136576 | 13249.258875 | 1331111 | 178404 |
| Warm | 0 | 38.345954 | 45.645265 | 0 | 11276 |
| Nat sub_zero proof edit | 1 | 483.123835 | 3821.155272 | 707674 | 96188 |
| Independent replay | — | 389.275365 | 1470.357094 | 465387 | 6832 |

The warm-up edits a theorem body in each of the eight theorem-bearing
modules in turn. Each edit changes a proof, preserves the interface and
rebuilds exactly its owner. The import-only numbers module has no proof.

Closed Env::whnf calls force a Boolean result in the replayed environment.
Each workload has its own warm-up and five measured runs.

| Workload | HK ms | 906-port ms |
|---|---:|---:|
| nat_product | 0.115066 | 0.108745 |
| nat_root | 81.856095 | 33.837538 |
| int_product | 0.068773 | 0.065188 |
| int_remainder | 9.886488 | 4.236939 |
| bounded_sum | 0.103833 | 0.034322 |
| word_wrap | 3.688621 | 0.458714 |
| bounded_clamp | 0.109894 | 0.076856 |
| rational_sum | 0.346673 | 0.138429 |

HK timings are historical. Hardware and kernel versions may differ.
The expanded numeric project takes longer to build and replay. The
opaque edit checks the entire natural-number module, which grew from
253 to 467 declarations. The closed evaluations measure separate
operations on small inputs, including the square root of nine and the
Euclidean remainder of −5 divided by three.
