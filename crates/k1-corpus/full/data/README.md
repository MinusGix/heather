# Data structures in K1

Nine named-declaration ports from `lib/std/data` at `e4e43cdef`, plus a
partial import facade. The project includes 12 modules, 1,567 physical
source lines, 381 declarations, 180 theorems and 541 replayed globals.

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
| **Named ports** | **1,084** | **1,402** | **325** | **169** | **127/127** | **100%** |
| data | 36 | 7 | 0 | 0 | 0/0 | — |

Lines include comments and blanks. The test reads column-zero legacy
headers, including evidence theorems. It applies an explicit rename map
and consumes a distinct parsed K1 declaration of the same category for
each name. Classes and records count as data. Instances, registrations,
imports, constructors and generated slots are excluded. Helpers add no
matches. The extra modules are `support` (92 lines, 28 declarations, 10
theorems) and `entry` (66 lines, 28 declarations, one theorem).

The facade check finds **2/19** directly matching module names from
`data.hthr:18–36`, namely `fintype` and `tree`. Five additional imports
expose the list, lookup and array work. K1 imports here do not implement
the original selective exports. In particular the presence of a list
carrier in support earns no coverage for `list.hthr`.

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

## Remaining work

These are dependencies and missing proofs in this project, without a
claim that the K1 kernel cannot express them. Line numbers refer to the
legacy files at the revision above.

| File | Specific gaps |
|---|---|
| list | The 2,136-line file still needs the dependent eliminator (20), early-return traversal (247), membership transport (812–928), duplicate and collision machinery (1939–2007) and pairwise laws (2021–2136). |
| fintype_card | Lines 29–46 use the sublist bound and permutation construction from perm:568 and 606. Lines 66–76 need duplicate extraction from list:1939–1967. The chain proof needs sorting:478. |
| bitset | Lines 32, 223–232, 257 and 319 need bit-vector indexing, division and remainder by 64 and the packed insert/read law. A wrapping length counter supplies none of these laws. |
| sorted_vec | The fuelled binary search and its interval specification at 173–207 precede the squashed sortedness invariant at 317 and insertion at 354. |
| slot_map | The free list and count invariant at 158–163 must survive allocation (437, 526) and removal (719). Graph writes preserve the generation and cannot discharge those obligations. |
| ring_buffer | Wraparound injectivity and stepping at 54–79 and squashed indexed access at 116–159 feed the capacity invariant at 160–169 and push proofs at 281–295. |
| swiss_table | Missing word and SWAR dependencies at 20–25 and 45 feed the control-byte invariant at 559, mask/group scans at 609 and 754, probing at 837–1110 and insertion commit at 1494. Read-after-write and deletion laws extend through 2335. |

## Verification and release measurements

The ordinary test scans source, exported declarations and replayed globals,
checks closed observations in the replayed environment and verifies cached
projects with both kernels. Temporary directories hold all serialized data.
Each of the nine ports receives an opaque proof edit. The test requires a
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
VmHWM. The image is 152,065 bytes. Cold cache segments occupy 433,481
bytes plus zero registry bytes.

| Operation | Median ns |
|---|---:|
| Cold build | 812,697,277 |
| Warm build | 13,163,874 |
| Opaque edit | 141,785,661 |
| Independent replay (3,324 KiB peak) | 271,158,484 |

Each closed `Env::whnf` workload forces a Boolean observation and checks it.
Insertion prepends a certified row and reads its key. Membership scans an
eight-element list for a missing key. Cardinality counts a nested Option
domain and a product of finite ordinals with a sum.

| Workload | Median ns | Workload | Median ns |
|---|---:|---|---:|
| lookup_hit | 634,030 | insert_hit | 134,593 |
| update_hit | 112,621 | membership | 115,134 |
| cardinality | 84,889 | combined_card | 409,680 |
| agreement | 101,633 | count_matches | 148,224 |
| finite_search | 29,564 | finite_all | 57,487 |
| shared_write | 204,860 | stale_write | 154,634 |
| mirror_size | 103,667 | annotation | 355,078 |
| word_length | 3,451,621 | small_wrap | 1,565,559 |
| dense_read | 89,816 | cloned | 63,215 |
