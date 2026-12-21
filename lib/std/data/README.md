# Data structures in K1

Check the data entry with `heather check --root lib --deny-axioms lib/std/data/entry.hthr`.
The 20 data files contribute 1,524 declarations, including 952 theorems.
`std::data::list_core` defines the shared list type. Data operations use
core's `Bool`, `Option` and `Pair` and numeric comparisons from `std::num::nat`.

> The port coverage below records the pre-cutover audit. See
> `legacy-final-2026-12:crates/k1-corpus/tests/full_data.rs` for the
> original mappings. Current tests check the promoted sources directly.

Lane JF completes all 16 legacy files at **772/772 (100.00%)**, up
from 763/772. The 20 K1 modules contain 6,367 physical lines, 1,527
declarations and 952 theorems. The project replays 1,908 globals.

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
| list | 2136 | 1262 | 299 | 216 | 231/231 | 100% |
| fintype_card | 109 | 173 | 42 | 32 | 14/14 | 100% |
| bitset | 629 | 367 | 108 | 69 | 59/59 | 100% |
| ring_buffer | 494 | 206 | 77 | 59 | 39/39 | 100% |
| sorted_vec | 566 | 425 | 116 | 82 | 51/51 | 100% |
| slot_map | 890 | 488 | 112 | 82 | 68/68 | 100% |
| swiss_table | 2403 | 1817 | 373 | 229 | 183/183 | 100% |
| **Named ports** | 8311 | 6140 | 1452 | 938 | 772/772 | 100.00% |
| data | 36 | 12 | 0 | 0 | 0/0 | — |

Lines include comments and blanks. The archived audit read column-zero legacy
headers, including `owned fn`, `spec fn`, `csimp theorem` and evidence theorems. It applied an explicit rename map
and consumed a distinct parsed K1 declaration of the same category for
each name. Classes and records count as data. Instances, registrations,
imports, constructors and generated slots are excluded. Helpers add no
matches. The extra modules are `support` (93 lines, 27 declarations, 10
theorems) and `entry` (122 lines, 48 declarations, four theorems).

The facade imports **6/19** legacy module names from `data.hthr:18–36`
directly (list, fintype, bitset, sorted_vec, ring_buffer and tree).
It does not reproduce selective exports. `entry` imports the store, slot
and SwissTable examples separately.

The archived mapping ran in `tests/full_data.rs`. For the nine
original files `port_name` lists every rename with identity as the default.
For the seven new files `target` lists every accepted pair, including
unchanged names. Each header has one owning module. The list row combines
`list_core.hthr` (the single inductive `List` at legacy line 11) with
`list.hthr` (the other 230 mappings). The split lets `support` use the
constructors before the list laws import their prerequisites. The test
checks the entire declaration set of `list_core` and excludes that header
from the second pass. No declarations in `support` earn credit. The owned
function `swiss_has` at 150 maps to `owned_swiss_has`. The public
`SwissTable::has` at 1832 independently maps to `SwissTable::has`.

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

## Wave 3 proofs and representations

* List covers traversal, slicing, indexed reads, zip, filter, sums,
  duplicate extraction, pairwise reasoning, Boolean reflection and
  products. Fold-based operations have agreement proofs with the shared
  operations. Indexed membership and pairwise distinctness have proofs
  in both directions. A vector is a function on bounded indices.
* Finite cardinalities use removal witnesses and inductive permutations.
  The proofs include the bounds for injections and surjections, the
  pigeonhole principle and the length bound for a strict transitive chain.
* Bit sets expose a Boolean function. The packed view uses masked words
  and proves index reconstruction with an offset below 64. A countdown
  carries the remaining lanes so crossing a word boundary takes one
  successor step. Counts track fresh insertions and present removals.
  General extensional bit sets need no finite storage witness.
* Ring buffers retain a front-relative read function. The physical laws
  describe wrapped indices, movement of the head and access with an
  explicit `IndexBound`. The public record does not store a backing array
  or a physical head. `RingValid` records the head and capacity conditions.
* Sorted vectors use a strictly increasing list of naturals. The search
  proves the interval invariant for `bsearch_fuel`, the public lower
  bound and membership reflection. Updates preserve sortedness.
* Slot maps compute occupancy and search linearly for a vacancy. The
  alternative `slot_alloc_go` consumes an explicit free list and returns
  a certified `PoolStep` with the remaining free indices and count.
  Both strategies satisfy the same allocation laws. Removal updates
  only the matching generation. The entry and option specializations
  share that update. Stale keys stay stale across allocation, removal
  and clearing.
* The public Swiss table models a natural-key partial map with no
  tombstones. The physical model represents a control word by its eight
  lane observations and takes the low byte of a write as input. It proves
  control and slot reads, counter changes, probe coverage, lookup results,
  first available lane selection and clearing. `Probe` supplies the hash
  tag and a bounded, surjective group traversal. The group scan checks
  tags and keys. The certified table search checks full lanes and keys
  over the whole permutation. It can visit groups beyond an empty stop.
  `InsertProbe` distinguishes updates from fresh indices directly.
  The model omits native SWAR instructions and mutable storage. The
  public and physical representations have separate semantics. No
  end-to-end refinement between them is claimed.

### Physical SwissTable proofs

The remaining eight SwissTable headers at `43cf31a07` now have checked
theorems of the same names. The archived coverage test rejected any unmapped header.

* At 953, `probe_advance_next` proves that the word step increments without
  overflow and the next group follows the triangular recurrence. The
  initial hash is already reduced. For a power-of-two group count, the
  model uses circular addition in place of a native bit mask. The proof
  does not construct the permutation from a machine hash.
* At 988 and 1213, the run specifications accept a certificate that
  earlier groups missed. The key scan skips those reads. An insertion
  keeps a certified vacancy if one was saved and otherwise searches the
  traversal for a vacancy. An existing key takes priority in both cases.
* At 1425, 1437 and 1545, the update, fresh insert and commit proofs
  establish `SwissValid`, the new binding and both directions of the
  mapping law for every other key. Fresh writes require `ProbeLaws`.
  Tags must fit below 128, and two in-range steps visiting the same group
  for a key must coincide. This lets the proof reuse the vacancy's
  no-earlier-empty guarantee. The one-group example supplies both laws.
* At 1609 and 1660, removal leaves a tombstone unless the group already
  contains an empty lane. This preserves probe reachability. The proofs
  cover the counters, absence of the removed key and preservation of
  other bindings, including the unchanged table on a miss.

## Verification and release measurements

The corpus test checks closed observations in the replayed environment.
The shared project test edits proofs in all theorem-bearing modules and
checks that the edited modules alone are rebuilt.

Run from the repository root with the workspace Rust toolchain active.

```sh
cargo test -p heather-k1-corpus --test full_data -- --test-threads=4
cargo test -p heather-k1-modules --test project std_facade_opaque_edits
cargo clippy --no-deps --all-targets -p heather-k1-corpus -- -D warnings
cargo test --release -p heather-k1-corpus --test full_data full_data_bench -- --ignored --exact --nocapture
```

The ordinary suite checks 33 closed evaluations. The two new observations
exercise triangular wraparound and a fresh physical insert into an empty
group. The latter checks the return code, control tag and stored value.
The pre-unification wire image was 942,630 bytes. Replay uses the default fuel limit.
`flat_maps` eliminates the lookup decision once so that the index and
binding proofs reuse the same witness.

### Lane JF measurements at 772 mappings

One ordinary release test on the cloud worker took 690.35 s, including
verification with both kernels after each of 18 opaque edits. The debug
test ran concurrently and produced an identical wire image. The cache
contained 2,462,264 bytes of module segments and zero registry bytes.
Independent replay peaked at 12,160 KiB.

| Operation | Single observation (ns) |
|---|---:|
| Cold build | 17,363,176,289 |
| Warm build | 178,801,896 |
| Opaque edit to `fintype.complete_of` | 318,276,920 |
| Independent wire replay | 12,237,404,758 |

Cold starts with an empty project cache. Warm reuses it unchanged.
Build timers exclude verification. The separate five-sample benchmark
was not run. Worker load and compiler versions can affect these timings.

### Historical measurements at 763 mappings

One release test run on the cloud worker measured a 3.26 s cold build,
87.6 ms warm build, 194.7 ms edit to `fintype.complete_of` and 6.69 s
independent wire replay. The module cache occupied 2,260,754 bytes.
These are single observations taken while another suite was running.
Build timings exclude verification. The entire release test took 292 s
because it also verifies the project with both kernels after each edit.

### Historical measurements at 351 mappings

Medians of five samples after one warm-up on the cloud worker. Cold means
an empty project cache. Warm uses the same sources and cache. The timed
edit changes the proof of `fintype.complete_of`. Build timers exclude Rust
compilation, copying, verification and the edit itself. A fresh process
reads the wire image before timing `wire::replay` and reports its Linux
VmHWM. The image is 250,564 bytes. Cold cache segments occupy 751,549
bytes plus zero registry bytes.

| Operation | HU median ns | 351-port median ns |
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
