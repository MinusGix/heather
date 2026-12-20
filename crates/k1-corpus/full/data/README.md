# Data structures in K1

The HU baseline covered nine files and 127 declarations. This wave
adds 224 mappings from seven larger files at `63434460a`. The same
16-file denominator gives **127/772 → 351/772**. The project has 19
modules, 2,421 physical lines, 686 declarations, 369 theorems and
887 replayed globals.

## Coverage

| File | Legacy LOC | K1 LOC | K1 decls | K1 thms | Mapped | Coverage |
|---|---:|---:|---:|---:|---:|---:|
| array_dense | 99 | 177 | 33 | 18 | 7/7 | 100% |
| certified_lookup | 66 | 49 | 10 | 4 | 7/7 | 100% |
| fintype | 183 | 346 | 87 | 47 | 23/23 | 100% |
| list_annotate | 78 | 107 | 19 | 12 | 6/6 | 100% |
| list_pointwise | 167 | 173 | 27 | 20 | 20/20 | 100% |
| list_words | 86 | 147 | 38 | 27 | 12/12 | 100% |
| store_copy | 92 | 135 | 52 | 18 | 11/11 | 100% |
| store_graph | 118 | 96 | 27 | 10 | 17/17 | 100% |
| tree | 195 | 172 | 32 | 13 | 24/24 | 100% |
| list | 2136 | 241 | 73 | 55 | 59/231 | 25.54% |
| fintype_card | 109 | 41 | 10 | 8 | 6/14 | 42.86% |
| bitset | 629 | 83 | 42 | 25 | 31/59 | 52.54% |
| ring_buffer | 494 | 62 | 35 | 24 | 27/39 | 69.23% |
| sorted_vec | 566 | 156 | 45 | 19 | 28/51 | 54.90% |
| slot_map | 890 | 133 | 44 | 25 | 33/68 | 48.53% |
| swiss_table | 2403 | 114 | 47 | 33 | 40/183 | 21.86% |
| **Named ports** | 8311 | 2232 | 621 | 358 | 351/772 | 45.47% |
| data | 36 | 12 | 0 | 0 | 0/0 | — |

Lines include comments and blanks. The test reads column-zero legacy
headers, including `owned fn`, `spec fn`, `csimp theorem` and evidence theorems. It applies an explicit rename map
and consumes a distinct parsed K1 declaration of the same category for
each name. Classes and records count as data. Instances, registrations,
imports, constructors and generated slots are excluded. Helpers add no
matches. The extra modules are `support` (92 lines, 28 declarations, 10
theorems) and `entry` (85 lines, 37 declarations, one theorem).

The facade imports **6/19** legacy module names from `data.hthr:18–36`
directly (list, fintype, bitset, sorted_vec, ring_buffer and tree).
It does not reproduce selective exports. `entry` imports the store, slot
and SwissTable examples separately.

The exact mapping is executable in `tests/full_data.rs`. For the nine
complete files `port_name` lists every rename with identity as the default.
For the seven new files `target` lists every accepted pair, including
unchanged names. Only a declaration in the matching file can earn credit.
For example `support.List`, `fintype.NoDup` and `list_words.sum_map`
do not fill list slots. The owned function `swiss_has` at line 150 earns
no match for the port of `SwissTable::has` at 1832.

## Representations and limits

Coverage measures source correspondence. The tests do not establish
equivalence to the legacy compiler, runtime, or tactic registrations.

* List pointwise evidence is expanded into quantified equalities. Annotation
  success recovers both the original inputs and the certificate for each
  member. Certified lookup retains the dependent per-row predicate.
* Word lengths compute the natural value of a modulo-2^64 counter. Its
  maximum follows the recurrence m(0) = 0, m(n+1) = 2m(n)+1. The proof
  covers the bound and exactness below the modulus. Updates carry an
  explicit bound. Native words and the frame registration at
  `list_words.hthr:80–86` are outside this model.
* Finite domains use explicit dictionaries. Builders cover Bool, Unit,
  Empty, finite ordinals (iterated Option), Option, products and sums.
  Search implements existential tests and universal tests via complement.
  The decision functions are callable directly. Automatic instance
  selection and registration are omitted.
* Trees retain dependent elimination, fusion and certified passes. The
  mirror proof uses a structural sum with proved commutativity. Dense
  traversal splits alternating lists and indexes a binary trie using
  structural doubling and quotient/remainder pairs. Its hypothesis covers
  every natural index, including missing entries after the last element.
* Graphs use generation and value functions indexed by slot. A vacant
  generation hides the corresponding value. The checked write tests the
  generation, and a valid static write takes its proof explicitly. Copying
  uses a separate list of live/free slots so capacity remains observable.
  These two views have no proved refinement between them. The key table
  specializes to a single named record. Fixed-size encodings are modeled
  by bounded natural codes with a left inverse. The impossibility proof
  bounds the sum of all decoded capacities and constructs a larger store.
  Native layout, compiler ownership and byte serialization remain external.

## New ports and remaining work

* List has dependent elimination, append, map, reverse, membership,
  search and collision soundness. Pairwise monotonicity and exclusion
  of duplicates are proved. Traversal at 247, duplicate extraction
  at 1939–1967 and indexed pairwise reasoning at 2043 onward remain.
* Finite enumeration proves the cardinalities of options, sums, products
  and finite ordinals. Product size uses repeated addition. Collision
  soundness uses the list search proof. Lines 29–60 need sublist bounds
  and permutation arguments, 66 needs duplicate extraction and 96
  needs the chain bound.
* Bit sets are Boolean functions with single-coordinate overrides.
  The model proves insert, remove and Boolean combination laws and
  bounded counting. Packed words and division by 64 at 32–221, 284
  and 301 and count changes at 437–523 remain.
* Sorted vectors store strict ordering evidence. Insert and remove
  preserve it. The executable binary search still needs the interval
  proof at 207, the public lower-bound proof at 374 and membership laws.
* Ring buffers store a read function indexed relative to the front.
  Pop shifts that function. The proofs cover capacity, size and reads
  across operations. Physical wraparound at 33–79, squashed list access
  and the head invariant through 160 are outside the model.
* Slot maps scan for the first vacancy and recompute occupancy. Allocation
  proves the new key reads the supplied value. Stale keys cannot be live.
  The free-list invariant at 152, other-key preservation at 526 and 551,
  removal making a
  key stale at 719 and stale persistence at 755, 792 and 797 remain.
* SwissTable uses a natural-key lookup function, size and reserved capacity.
  Set takes an update or space witness. The model proves lookup, frame,
  size and capacity laws. The bound does not establish that arbitrary
  constructed tables have a size equal to the number of keys. Physical
  control bytes, empty counts, the invariant at 559, scans at 1002 and
  1228, insertion at 1545 and deletion at 1660 need a refinement proof.
  No native ownership or constant-time performance claim follows.

### Unmapped legacy declaration start lines

One-based at `63434460a`. The test compares the complete sequence for
each file. These include definitions supplied elsewhere in the project
and proof work left open as well as representation gaps.

**list.hthr** (172)

```text
11 92 113 229 236 247 251 256 271 280 289 293 304 309
316 318 322 336 351 360 369 381 398 411 420 430 440 450
462 472 474 477 487 495 510 520 534 541 545 555 567 586
600 611 618 620 645 651 658 665 685 692 702 709 720 727
734 744 756 768 783 800 831 846 864 881 892 905 918 928
951 958 972 979 989 1002 1014 1024 1044 1054 1065 1076 1089 1094
1106 1133 1140 1150 1161 1175 1186 1197 1209 1220 1229 1246 1248 1252
1271 1277 1281 1288 1292 1318 1328 1367 1375 1392 1395 1406 1416 1428
1444 1446 1450 1461 1467 1471 1476 1488 1503 1517 1532 1538 1543 1548
1563 1575 1586 1613 1629 1634 1648 1666 1670 1674 1689 1703 1717 1735
1742 1752 1754 1765 1769 1775 1779 1786 1790 1794 1798 1804 1810 1818
1824 1832 1864 1868 1881 1895 1914 1918 1926 1939 1954 1968 2043 2062
2079 2096 2111 2125
```

**fintype_card.hthr** (8)

```text
29 34 39 46 52 59 66 96
```

**bitset.hthr** (28)

```text
32 42 46 57 68 79 89 100 120 124 137 142 152 164
169 179 189 199 205 210 215 284 301 437 473 484 490 523
```

**ring_buffer.hthr** (12)

```text
33 40 43 46 54 74 79 116 128 139 148 160
```

**sorted_vec.hthr** (23)

```text
66 77 95 118 129 157 197 207 251 264 295 309 374 381
389 398 407 417 478 489 493 498 505
```

**slot_map.hthr** (35)

```text
91 98 114 138 152 194 271 316 352 381 404 417 447 464
469 526 532 551 567 584 592 596 633 643 649 663 691 710
719 724 755 760 783 792 797
```

**swiss_table.hthr** (143)

```text
63 70 91 124 150 157 171 215 245 267 279 280 281 284
290 296 302 327 333 339 349 354 359 378 379 383 384 385
386 388 395 400 404 409 410 412 419 420 422 423 425 429
433 437 441 443 452 456 463 500 507 514 523 527 532 549
559 583 598 603 609 618 631 645 669 689 754 763 802 812
837 843 855 867 883 890 924 953 972 988 1002 1025 1053 1083
1101 1110 1115 1123 1201 1213 1228 1254 1272 1282 1291 1297 1304 1310
1316 1328 1335 1339 1345 1369 1386 1393 1409 1425 1437 1491 1492 1494
1506 1513 1517 1545 1585 1586 1588 1600 1609 1660 1689 1693 1705 1741
1747 1778 1810 1835 1839 1847 1915 1925 1937 1948 1985 1996 2084 2122
2250 2313 2335
```

## Verification and release measurements

The ordinary test scans source, exported declarations and replayed globals,
checks closed observations in the replayed environment and verifies cached
projects with both kernels. Temporary directories hold all serialized data.
Each of the 18 theorem-bearing modules receives an opaque proof edit. The test requires a
changed proof digest, unchanged interface and exactly the owner in the
checked set.

Run from the repository root with the workspace Rust toolchain active.

```sh
cargo test -p heather-k1-corpus --test full_data -- --test-threads=4
cargo clippy --no-deps --all-targets -p heather-k1-corpus -- -D warnings
cargo test --release -p heather-k1-corpus --test full_data full_data_bench -- --ignored --exact --nocapture
```

Medians of five samples after one warm-up on the cloud worker. Cold means
an empty project cache. Warm uses the same sources and cache. The timed
edit changes the proof of `fintype.complete_of`. Build timers exclude Rust
compilation, copying, verification and the edit itself. A fresh process
reads the wire image before timing `wire::replay` and reports its Linux
VmHWM. The image is 250,564 bytes. Cold cache segments occupy 751,549
bytes plus zero registry bytes.

| Operation | HU median ns | Current median ns |
|---|---:|---:|
| Cold build | 812,697,277 | 1,980,235,733 |
| Warm build | 13,163,874 | 23,309,105 |
| Opaque edit | 141,785,661 | 152,618,974 |
| Independent replay | 271,158,484 | 414,129,281 |

Replay peak rose from 3,324 to 4,360 KiB. HU is the previously recorded
run. The project, worker and compiler may differ. The timed edit remains
in fintype. Only the import-only facade lacks a proof.

Each closed `Env::whnf` workload checks a Boolean observation. The
new runs include a constant-image collision, a removed bit, a binary
search after deletion, a push, generation reuse and table write/delete.

| Workload | Median ns |
|---|---:|
| lookup_hit | 480056 |
| insert_hit | 142656 |
| update_hit | 122445 |
| membership | 135635 |
| cardinality | 91559 |
| combined_card | 412714 |
| agreement | 108183 |
| count_matches | 145350 |
| finite_search | 29515 |
| finite_all | 62364 |
| shared_write | 221906 |
| stale_write | 163036 |
| mirror_size | 123857 |
| annotation | 373765 |
| word_length | 3763902 |
| small_wrap | 1803287 |
| dense_read | 88854 |
| cloned | 66480 |
| list_reverse | 31798 |
| duplicate_image | 83115 |
| bit_count | 276478 |
| vector_search | 712908 |
| ring_read | 36826 |
| slot_reuse | 124939 |
| table_set | 27432 |
| table_delete | 22644 |
