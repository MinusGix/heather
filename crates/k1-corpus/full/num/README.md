# Numeric library in K1

The eight legacy targets at `63434460a` have 906 of 1,012 named
declarations mapped, up from HK's 565. The import facade has no named
declarations. Five of the seven remaining files are at 99% or higher.

| Module | Legacy LOC | K1 LOC | K1 decls | K1 thms | HK | Current | Coverage |
|---|---:|---:|---:|---:|---:|---:|---:|
| numbers | 7 | 5 | 0 | 0 | 0 | 0/0 | — |
| sub_repr | 34 | 55 | 16 | 7 | 3 | 3/3 | 100% |
| bounded | 460 | 200 | 51 | 22 | 30 | 30/30 | 100% |
| bounded_int | 548 | 221 | 56 | 18 | 28 | 28/28 | 100% |
| nat | 2904 | 1358 | 467 | 384 | 217 | 340/341 | 99.71% |
| int | 2192 | 932 | 273 | 220 | 162 | 220/220 | 100% |
| creal_lipschitz | 279 | 39 | 11 | 2 | 4 | 5/13 | 38.46% |
| rat | 2752 | 773 | 325 | 270 | 121 | 280/377 | 74.27% |
| Total | 9176 | 3583 | 1199 | 923 | 565 | 906/1012 | 89.53% |

Physical lines include comments and blanks. tests/full_num.rs parses
column-zero legacy headers, including evidence theorems, and consumes
distinct K1 AST declarations by category. The rename table handles
collisions after removing qualifiers. Classes and records count as data,
theorems are a subset, and helpers add no matches. Instances, designations,
registrations, constructors and generated slots are excluded. The three
exports in numbers are checked as imports. The DivMod types have distinct
names here. Coverage measures source correspondence only.

The extra entry.hthr has 26 lines, 12 declarations and four theorems.
The nine modules export 1,378 globals. Tests check for axioms in the source,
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
  projections. Linear side conditions use `omega`.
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
  the bit width of a ceiling to bound the scaled error. The candidate
  diagonal is a helper and earns no credit for the extension.

## Remaining work

* Nat 407 needs uniqueness of proofs of the installed order. Reduction
  of successor inequalities to the induction hypothesis stops at the
  sealed order in `crates/k1-omega/src/laws.rs:603`.
* Rat 361–459 needs transport and signs for the total reciprocal,
  including zero. Lines 503 and 528 need ordered homomorphisms.
  Lines 869–1505 need reciprocal inequalities, Archimedean estimates
  and metric bounds. Lines 1618–1837 need apartness under products and
  powers. Lines 2000–2271 need midpoint, shift and quotient laws.
  Lines 2422–2690 include ranges, one-sided root estimates and separation.
* CReal Lipschitz 67 needs diagonal regularity from the sequence bounds
  and the Lipschitz hypothesis. Lines 86–244 depend on construction of
  the extension and the associated limit and order arguments.

### Unmapped declaration starts

One-based lines in `lib/std/num` at the pinned revision. The list includes
unwritten proofs as well as the sealed-order issue.

**nat.hthr** (1)

```text
407 le_unique
```

**rat.hthr** (97)

```text
361 num_pos_of_same
366 num_neg_of_same
372 same_recip
379 recip_parts_respects
406 recip_respects
429 recip_parts_nonneg
442 recip_parts_nonpos
455 recip_nonneg
459 recip_nonpos
503 ofInt_hom
528 id_hom
869 le_recip_of_mul_le
877 recip_le_of_one_le_mul
886 recip_le_recip
896 recip_neg
915 inv_succ_cancel
930 inv_succ_half
938 inv_succ_half_lt
942 quarters_le
956 sandwich_le
985 scale_inv_succ_half
994 inv_succ_mul
1009 le_of_mul_le_bounded
1039 inv_pow2_half
1070 archimedean
1079 archimedean_inv
1087 archimedean_inv_pow2
1120 two_add_ofNat
1162 dist_three
1192 add_add_add_comm
1202 add_add_add_comm3
1209 add_sub_add
1217 dist_add_le
1229 mul_sub_mul
1234 dist_mul_le
1247 mul_add_twice
1273 scale_inv_succ_le
1289 le_abs_of_add_le_zero
1299 le_abs_of_zero_add_le
1308 nonzero_of_gap
1318 recip_abs_le
1337 sub_of_inverses
1356 mul_sub_one_of_inverse
1365 dist_recip_le
1396 mul_nonneg_approx
1454 abs_sub_abs_le
1472 le_of_close_gap
1486 same_of_close
1505 le_of_le_add_inv_succ
1618 apart_mul
1720 mul_npow
1742 npow_apart
1749 apart_npow
1776 apart_inv
1810 apart_pow_parts
1817 apart_pow
1837 pow_negSucc_inv
2000 dist_le_of_below
2007 dist_le_of_above
2015 same_of_dist_below
2022 same_of_dist_above
2033 mid_twice
2040 lt_of_twice
2046 lt_mid
2048 mid_lt
2052 sub_shift
2056 sub_le_sub_of_le_mid
2062 sub_le_sub_of_mid_le
2068 sub_lt_sub_of_lt_mid
2074 sub_lt_sub_of_mid_lt
2081 mid_le_of_sub_le
2086 le_mid_of_sub_le
2092 le_of_double_le
2098 mid_le_of_dist
2117 le_mid_of_dist
2138 le_div_of_mul_le
2154 rel_of_abs_le
2178 neg_gap
2180 le_add_shift
2182 sub_le_shift
2251 inv_mul_distrib
2261 div_mul_div
2271 apart_div
2422 sum_abs_le
2430 range_le
2434 range_nonneg
2439 half_pow
2521 root_above
2536 root_below
2551 sides_of_abs
2557 sides_of_abs_nonpos
2580 inv_pow2_mul_lt
2600 root_floor_up
2621 root_floor_down
2649 lt_root_floor_add
2660 le_add_of_sq_le
2690 far_of_int
```

**creal_lipschitz.hthr** (8)

```text
67 term_regular
86 ext
93 ext_near
125 ext_dev
153 ext_ofRat
170 ext_respects
207 ext_odd
244 ext_even
```

## Verification and benchmark

```sh
cargo test -p heather-k1-corpus --test full_num --test full_data -- --test-threads=4
cargo clippy --no-deps --all-targets -p heather-k1-corpus -- -D warnings
cargo test --release -p heather-k1-corpus --test full_num full_num_bench -- --ignored --exact --nocapture
```

The Linux release benchmark takes one warm-up and five samples. Each
timed build and independent wire replay runs in a fresh process.
VmHWM is captured before separate verification. Wall time excludes
compilation of the harness, verification after building and reading
the wire file before replay. Cold means an empty module cache. Bytes
measure new segments for builds and input size for replay.

| Phase | Checked modules | HK ms | Current ms | Bytes | Current VmHWM KiB |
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

| Workload | HK ms | Current ms |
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
