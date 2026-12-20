# Numeric library in K1

Eight targets from lib/std/num at f93e77015. The arithmetic and analysis
files remain partial. The first four targets have all their named
declarations or imports accounted for.

| Module | Legacy LOC | K1 LOC | K1 decls | K1 thms | Mapped | Coverage |
|---|---:|---:|---:|---:|---:|---:|
| numbers | 7 | 5 | 0 | 0 | 0/0 | — |
| sub_repr | 34 | 55 | 16 | 7 | 3/3 | 100.00% |
| bounded | 460 | 200 | 51 | 22 | 30/30 | 100.00% |
| bounded_int | 548 | 221 | 56 | 18 | 28/28 | 100.00% |
| nat | 2904 | 710 | 253 | 180 | 217/341 | 63.64% |
| int | 2192 | 636 | 186 | 141 | 162/220 | 73.64% |
| creal_lipschitz | 279 | 33 | 10 | 1 | 4/13 | 30.77% |
| rat | 2752 | 228 | 129 | 80 | 121/377 | 32.10% |
| Total | 9176 | 2088 | 701 | 449 | 565/1012 | 55.83% |

Physical lines include comments and blanks. tests/full_num.rs parses
column-zero legacy headers, including evidence theorems, and consumes
distinct K1 AST declarations by category. The rename table handles
collisions after removing qualifiers. Classes and records count as data,
theorems are a subset, and helpers add no matches. Instances, designations,
registrations, constructors and generated slots are excluded. The three
exports in numbers are checked as imports. The DivMod types have distinct
names here. Coverage measures source correspondence only.

The extra entry.hthr has 26 lines, 12 declarations and four theorems.
The nine modules export 827 globals. Tests check for axioms in the source,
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
* Nat adapts the initial linear laws and decisions from wave3. Addition
  and transparent multiplication recurse on the first argument. The port
  proves division reconstruction, remainder bounds and uniqueness.
  Halving and parity use division by two. Long division, checked guesses,
  exponentiation by squaring and square root are executable.
* Int uses OfNat and NegSucc, with signed Euclidean division. Addition
  and multiplication have associativity proofs. Rat stores an integer
  numerator and the predecessor of a positive denominator. Its equality
  is cross multiplication. Transitivity cancels the positive middle
  denominator, and multiplication respects this equality.
* CReal uses regular rational sequences in place of the Dyadic carrier.
  RatLip expresses two-sided bounds through absence of an eventual strict
  gap. The candidate diagonal lacks its regularity proof and does not
  count as ext.

## Reproduced blockers and remaining work

* **syntax-v2** requires a plain declaration name and rejects the scope
  separator in legacy headers. First failures occur at sub_repr 25,
  bounded 45, bounded_int 45, nat 13, int 15, rat 43 and creal_lipschitz
  54. The port flattens names. A direct cutover needs qualification and
  collision handling.
* **elab-v2-arena** parsed `class X<C> extends ToNat<C> { Y: C -> Sort }`
  and reported `K1 rejected block` at elaboration. Passing the family as
  a parameter works for sub_repr 17–23, bounded 100–108 and bounded_int
  149–157. Full integration also needs inherited fields and default evidence.
* **Nat and Int** probes for `pred(n) <= n`, `mul(a,b) == mul(b,a)` and
  `iLe(x,x)` each returned `omega: unsupported goal or hypothesis (expected linear Nat arithmetic)`.
  Those three laws are proved manually. At nat 407, le_unique needs proof
  uniqueness for the installed order. Modulo transport at 1271–1413,
  long division at 2477–2526, powers at 2571–2593 and square root at
  2765–2803 still need proofs over the new recursors. Int 705–793 needs
  successor and distributivity laws, 1174–1253 needs signed monotonicity,
  and 1640–1943 depends on the long division laws for reconstruction and
  bounds. The ordered homomorphism API is missing at int 1387 and rat
  503 and 528.
* **Rat and CReal** probes using `by ring` and `by linarith` returned
  unknown tactic errors. Rat 170–171, 198–199 and 210 need polynomial
  proofs modulo cross multiplication. Rat 243–298 needs ordered products
  and cancellation, 2178–2182 uses linear combinations, and 2473 needs
  the square-root specification. The scaling estimate at creal_lipschitz
  62–83 needs nat 2856 and rational order laws. Lines 79–83 use arithmetic
  tactics on the bound. The extension at 86 and later theorems depend on
  this estimate and the CReal limit library.

### Unmapped legacy declaration start lines

These are one-based lines at the pinned commit. The lists include manual
proof work alongside the specific frontend blockers above.

**nat.hthr** (124)

```text
258 322 335 341 354 363 378 384 396 407 492 566 576 920
977 1012 1029 1207 1218 1232 1253 1258 1264 1271 1292 1316 1326 1331
1337 1350 1355 1361 1388 1400 1413 1564 1571 1577 1596 1617 1627 1636
1646 1672 1687 1697 1702 1707 1711 1739 1762 1780 1789 1801 1807 1809
1833 1844 1876 1889 1894 1899 1905 1909 1957 1970 1997 2012 2052 2059
2069 2073 2085 2095 2099 2113 2126 2193 2228 2235 2252 2254 2261 2275
2314 2324 2330 2338 2363 2426 2433 2450 2461 2477 2506 2521 2526 2561
2571 2593 2595 2599 2605 2609 2631 2644 2680 2686 2731 2741 2749 2765
2785 2803 2806 2807 2815 2832 2837 2842 2856 2868 2889 2893
```

**int.hthr** (58)

```text
373 705 716 746 758 793 894 1143 1174 1191 1195 1201 1220 1224
1231 1243 1249 1253 1290 1387 1491 1517 1576 1580 1599 1611 1640 1661
1740 1751 1778 1794 1808 1828 1870 1879 1896 1914 1927 1995 2005 2010
2024 2035 2043 2047 2051 2056 2068 2073 2083 2098 2109 2122 2136 2153
2164 2171
```

**rat.hthr** (256)

```text
170 198 210 243 264 272 278 280 284 298 340 355 361 366
372 379 406 411 417 423 429 442 455 459 503 528 549 557
559 561 565 569 573 578 640 646 656 660 664 673 680 684
689 693 697 701 705 709 713 717 743 745 755 764 771 775
792 805 819 823 827 832 841 847 853 858 869 877 886 896
915 930 938 942 956 973 985 994 1009 1033 1039 1048 1057 1070
1079 1087 1095 1104 1120 1128 1136 1143 1154 1162 1176 1183 1185 1192
1196 1202 1209 1217 1229 1234 1247 1254 1256 1258 1266 1268 1273 1289
1299 1308 1318 1337 1356 1365 1384 1396 1429 1437 1444 1454 1472 1486
1505 1584 1606 1608 1614 1618 1666 1670 1674 1681 1709 1720 1735 1742
1749 1753 1760 1768 1776 1810 1817 1825 1837 1857 1859 1911 1918 1956
1960 1962 1964 1966 1968 1972 1979 1986 1993 2000 2007 2015 2022 2033
2040 2046 2048 2052 2056 2062 2068 2074 2081 2086 2092 2098 2117 2138
2154 2178 2180 2182 2206 2209 2211 2219 2227 2229 2231 2235 2241 2243
2248 2251 2261 2271 2282 2286 2293 2300 2304 2313 2317 2323 2327 2334
2338 2344 2350 2357 2364 2371 2375 2379 2383 2385 2405 2406 2407 2408
2409 2415 2416 2422 2430 2434 2439 2451 2453 2464 2466 2473 2502 2505
2512 2521 2536 2551 2557 2563 2566 2568 2570 2580 2600 2621 2642 2649
2660 2675 2678 2690
```

**creal_lipschitz.hthr** (9)

```text
62 67 86 93 125 153 170 207 244
```

## Verification and benchmark

```sh
cargo test -p heather-k1-corpus --test full_num -- --test-threads=4
cargo clippy --no-deps --all-targets -p heather-k1-corpus -- -D warnings
cargo test --release -p heather-k1-corpus --test full_num full_num_bench -- --ignored --exact --nocapture
```

The Linux release benchmark takes one warm-up and five samples. Each
timed build and independent wire replay runs in a fresh process.
VmHWM is captured before separate verification. Wall time excludes
compilation of the harness, verification after building and reading
the wire file before replay. Cold means an empty module cache. Bytes
measure new segments for builds and input size for replay.

| Phase | Checked modules | Median ms | Bytes | Median VmHWM KiB |
|---|---:|---:|---:|---:|
| Cold | 9 | 3230.136576 | 909749 | 28996 |
| Warm | 0 | 38.345954 | 0 | 7028 |
| Nat sub_zero proof edit | 1 | 483.123835 | 438534 | 12236 |
| Independent replay | — | 389.275365 | 523866 | 7560 |

The warm-up edits a theorem body in each of the eight theorem-bearing
modules in turn. Each edit changes a proof, preserves the interface and
rebuilds exactly its owner. The import-only numbers module has no proof.

Closed Env::whnf calls force a Boolean result in the replayed environment.
Each workload has its own warm-up and five measured runs.

| Workload | Median ms |
|---|---:|
| nat_product | 0.115066 |
| nat_root | 81.856095 |
| int_product | 0.068773 |
| int_remainder | 9.886488 |
| bounded_sum | 0.103833 |
| word_wrap | 3.688621 |
| bounded_clamp | 0.109894 |
| rational_sum | 0.346673 |

The installed arithmetic package seals multiplication in
crates/k1-omega/src/laws.rs. The port supplies a transparent recursor
for computation. Square root of nine and the signed remainder of −5 by
3 are the slowest examples. Both repeatedly reduce division and halving
on unary naturals. A direct Boolean choice in divmod_step with a separate
reflection proof reduced the square-root median from 144.23 ms on an
earlier run. These timings expose a scaling concern for larger inputs.
No kernel correctness failure was observed.
