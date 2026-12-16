# Verified High-Performance & Esoteric Data Structures for Heather

Status: **research survey**, 2026-12-05 (against `master` `fbebae4a7`).
Complements [`docs/surveys/data-oriented-survey.md`](data-oriented-survey.md)
(profiling of `crates/kernel` and `crates/elab`) and
[`docs/surveys/segmap-survey.md`](segmap-survey.md) (Pottier's segment maps).

---

## 0. The Thesis: Why Verification Unlocks "Too-Clever" Performance

In ordinary C and Rust codebases, many of the fastest known data structures are
avoided in production — not because they are slow, but because their invariants
are razor-thin:
- SWAR bit-hacks inside 64-bit hash-table control words (`((w - 0x0101...) & ~w & 0x8080...)`),
- uninitialized/dirty sparse arrays whose validity depends on a cross-index bijection (Briggs–Torczon),
- branchless heap-indexed binary search with bit-trick rank recovery (`i >> (ctz(~i) + 1)`, Eytzinger),
- imperative rerooting behind a pure persistent interface (Conchon–Filliâtre shallow binding),
- proof-forest compression and colored/acyclic e-graphs sharing nodes across speculative branches.

One off-by-one bug in any of those turns into silent memory corruption or wrong
compiler output. In Heather, once `Fresh` Stage 5 (`issues/owned-io-fresh-buffers.md`)
and the `bytes_level` proved optimizer (`bytes_level_replay.hthr`, PR #930) are
wired into `compile-owned`:
1. **`bv_decide` + `bv_omega` + `induct_grind` crush bit-level & index invariants**
   with zero axioms (as already demonstrated on `uf_find`/`uf_union`,
   `bitvec_zero_mask.hthr`, and x86 `borrow_sub_bit`).
2. **Zero-axiom `EndToEnd` + `SpecTotal`** lets `crates/linked` drop compiled
   Heather data structures straight into the kernel, elaborator, cache, and
   tactics behind safe Rust wrappers — dogfooding Heather's own compiler and
   optimizer on real high-throughput workloads.

Every structure below is evaluated on **(a) the core trick**, **(b) its exact
customer in Heather**, **(c) its proof shape & x86/owned prerequisites**, and
**(d) why it beats naive standard containers**.

---

## 1. Hash Tables, Memo Tables & Static Perfect Hashing

Heather's kernel, elaborator, and cache are saturated with small-to-medium
hash/memo tables: `DigestMemo`, `PairMemo`, `conv_ity` memo, `NameMap`,
`SnapBuild::intern`, layered module registries (`names.rs`, `types.rs`), and
E-graph hash-consing.

### 1.1 64-bit SWAR SwissTable (No SSE/AVX Needed)
- **The trick:** Google's SwissTable (`absl::flat_hash_map`, also adopted in
  Go's SWAR runtime map) splits slots into groups of 8 (or 16) with a 1-byte
  metadata tag per slot: `0x80` = empty, `0xFE` = deleted, `0x00..0x7F` = 7-bit
  hash fingerprint (`h2`). Without SSE2/AVX2, **8 control bytes pack into one
  `u64` control word**, and SWAR (SIMD Within A Register, Mycroft's zero-byte
  trick) probes all 8 slots in ~4 scalar ALU instructions:
  ```text
  match_byte(ctrl, h2):
      x = ctrl ^ (h2 * 0x0101_0101_0101_0101)
      return (x - 0x0101_0101_0101_0101) & (~x) & 0x8080_8080_8080_8080
  ```
  Every matching byte sets its top bit (`0x80`), letting a loop extract candidate
  slots by shifting or `tzcnt` (`mask &= mask - 1`).
- **Heather customers:** Universal `owned fn` hash map (`lib/std/data`),
  `SnapBuild::intern`, `PairMemo`, `DigestMemo`, E-graph hashcons table.
- **Why it fits Heather *right now*:** Uses **only** Heather's existing 64-bit
  ALU (`XOR`, `MUL`, `SUB`, `AND`, `NOT`, shifts) — zero SIMD instructions
  required! And the SWAR byte-match equivalence (`match_byte(ctrl, h2)` has bit
  `8k + 7` set iff byte `k` of `ctrl` equals `h2`) is a **1-line `by bv_decide()`**
  theorem!
- **References:** Abseil SwissTable design; Go runtime SWAR SwissTable notes.

### 1.2 Robin-Hood Hashing with Backward-Shift Deletion
- **The trick:** On insert, if the newcomer's probe distance (PSL) exceeds the
  occupant's, swap them and continue; on lookup, stop early as soon as the
  slot's PSL is strictly smaller than the search's PSL. On deletion, shift
  subsequent entries with `PSL > 0` back by one instead of leaving tombstones.
- **Heather customers:** High-churn temporary memos (`NodeMemo`, `ShiftMemo`,
  unifier caches) that insert and delete heavily without resizing.
- **Proof shape:** One clean probe-distance invariant (`∀ i, occupied(i) ⇒
  dist(home(k_i), i) = psl(i)` and no empty slot lies between `home(k)` and
  `pos(k)`). Backward-shift deletion preserves the invariant locally in one loop.

### 1.3 Funnel Hashing (2025) & Iceberg Hashing (2023)
- **The trick:**
  - **Funnel Hashing** (Farach-Colton, Krapivin, Kuszmaul, *Optimal Bounds for
    Open Addressing Without Reordering*, 2025, `docs/papers/2501.02305.pdf`):
    disproved Yao's 1985 conjecture by partitioning the table into geometrically
    shrinking levels `A_1, A_2, ..., A_k` plus a small fallback region,
    achieving `O(log^2(1/δ))` worst-case expected probes at load `1 - δ`
    **without ever moving an element once inserted**.
  - **Iceberg Hashing** (Bender, Conway, Farach-Colton, Kuszmaul, Tagliavini,
    2023; Pandey et al., *IcebergHT*, `arXiv:2210.04068`): 3-tier layout
    (large 1-choice front table, small 2-choice "backyard" cuckoo/power-of-two
    tier, tiny overflow) giving **address stability**, high load (`1 - o(1)`),
    and 1-cache-line lookups.
- **Heather customers:** **Hash-consing arenas** (`Term`/`Type`/`Val` interning,
  `GlobalBindings` deduplication) where entries must keep **stable indices** so
  handles never invalidate without indirection tables!
- **Proof shape:** Correctness (lookup finds every inserted key) is surprisingly
  simple — it is just membership across a fixed hierarchy of probe sequences;
  the hard part in the papers is the probabilistic load-factor bound, which is
  an *untrusted* performance property, not needed for functional soundness!

### 1.4 Minimal Perfect Hashing: PtrHash (2025) & PTHash (2021)
- **The trick:** For a **static** set of `n` keys, a Minimal Perfect Hash
  Function (MPHF) maps keys bijectively to `0..n-1` with **zero collisions and
  zero key storage in the index**.
  - **PTHash** (Pibiri & Trani, SIGIR 2021, `arXiv:2104.10402`) hashes keys to
    buckets and searches for a per-bucket "pilot" seed that places all bucket
    keys without collision.
  - **PtrHash** (Ragnar Groot Koerkamp, SEA 2025, `docs/papers/2502.15539.pdf`)
    uses fixed 8-bit pilots, cuckoo-style pilot displacement during build, and a
    single per-cacheline Elias-Fano remap table (~2.1–2.4 bits/key, saturating
    RAM bandwidth with streaming prefetch).
- **Heather customers:**
  - **Frozen module symbol tables & `registered(T)` tables** (loaded from
    semantic images, queried thousands of times, never mutated!).
  - **Lexer keyword & operator dispatch** (`lib/lang/lexer/`) and **x86 opcode
    lookup tables** (`lift-obj`).
- **Why Heather loves this:** Construction (cuckoo pilot search) is completely
  **untrusted**! The kernel/verifier only needs to check the tiny static pilot
  array + injective lookup table (or verify bijection over the `n` keys once at
  module-image build time), and the runtime query is ~6 instructions (`hash →
  load 8-bit pilot → mix → remap`)!

### 1.5 Static Membership Rejectors: XOR Filters & Ribbon Filters
- **The trick:**
  - **XOR Filters** (Graf & Lemire, 2020) store an array `B` of `k`-bit
    fingerprints (~1.23× keys) built by hypergraph peeling so `B[h1(x)] ^
    B[h2(x)] ^ B[h3(x)] == fp(x)` for every key in the set (~9.8 bits/key for
    0.4% false positives, 3 array reads + 2 XORs, zero branches!).
  - **Ribbon Filters** (Dillinger & Walzer, 2021) replace 3 random probes with a
    contiguous band of width `w` (1 cache line!) solved by banded Gaussian
    elimination over GF(2) (~8.2 bits/key).
- **Heather customers:** Directly attacks finding #6 of
  `docs/surveys/data-oriented-survey.md` (**layered module registries** in
  `names.rs`, `types.rs`, `gendefs.rs` scanning every module layer on a miss!).
  Attaching a tiny Ribbon/XOR filter per module image rejects 99.6% of misses in
  1 cache line without touching the module's hash table!
- **Proof shape:** Soundness of a negative answer (`filter(x) = False ⇒ x ∉ S`)
  follows directly from verifying `∀ x ∈ S, eval_filter(x) = fp(x)` at build
  time — the peeling / Gaussian elimination builder is 100% untrusted!

---

## 2. Cache-Line & Branchless Ordered Search (Zero-Pointer Flat Arrays)

### 2.1 Eytzinger (BFS Heap-Indexed) Sorted Arrays
- **The trick** (Khuong & Morin, *Array Layouts for Comparison-Based Searching*,
  2015, `docs/papers/1509.05053.pdf`): Store a sorted array in breadth-first
  binary-tree order (1-indexed: root at `1`, children of `i` at `2i` and
  `2i + 1`). Searching for `x` is a **100% branchless loop**:
  ```text
  i := 1
  while i <= n {
      i := 2 * i + (if a[i] < x { 1 } else { 0 })
  }
  ans := i >> (ctz(~i) + 1)
  ```
  Hardware prefetchers fetch grandchildren ahead of time, branch mispredictions
  drop to zero, and the first ~4 tree levels stay pinned in L1 cache.
- **Heather customers:** Static sorted lookup tables (`Span` tables, ELF symbol
  address tables in `lift-obj`/`audit-obj`, numeric constant tables, `NatMap`
  frozen snapshots, `Decl` offset indices in `LazyDecl` module images).
- **Proof shape:** Remarkably clean! The in-order traversal of indices `1..n`
  defines the bijection `eytzinger_pos(k)`; loop invariant tracks the narrowed
  interval `(lo, hi]` as the last right-turn ancestor (`i >> (ctz(~i) + 1)`),
  discharged cleanly by `induct_grind` + `bv_decide`. Needs only `CMOV` (already
  in `x86_64.hthr`!) and optionally `TZCNT`/`BSF` (or a De Bruijn multiply
  lookup in existing 64-bit ALU!).

### 2.2 Implicit Static B-Trees / S-Trees (*Algorithmica*)
- **The trick** (Sergey Slotin, *Algorithms for Modern Hardware* /
  `en.algorithmica.org/hpc`): Pack a `B`-ary search tree (e.g. `B = 8` or `16`
  keys = 1 cache line) into a flat array with zero pointers (`child(k, j) =
  k * (B + 1) + j + 1`). Each node fits one 64-byte cache line, cutting cache
  misses by `log_2(B) ≈ 3–4×` over Eytzinger on large arrays. With SWAR
  comparison or 8 branchless `cmp + adc` instructions, intra-node rank needs no
  branches either.
- **Heather customers:** Large static symbol/lemma/offset indices (`LazyDecl`,
  cross-module registries, interval maps for ELF/memory layouts).

### 2.3 Adaptive Radix Trees (ART) & Height-Optimized Tries (HOT)
- **The trick:**
  - **ART** (Leis, Kemper, Neumann, ICDE 2013): 256-way byte radix tree whose
    nodes adaptively resize across 4 layouts (`Node4`, `Node16`, `Node48`,
    `Node256`) with path compression — matching hash-table point lookups while
    supporting ordered range scans and prefix queries.
  - **HOT** (Binna, Zangerle, Pichl, Specht, Leis, SIGMOD 2018): dynamically
    chooses the discriminative bit-span per node (like a multi-bit PATRICIA
    trie) to keep fanout high and height minimal even on skewed string keys
    (like Heather's qualified names `lib::std::bitvec::...`!).
- **Heather customers:** Ordered string/qualified-name registries (`Names`,
  module paths, `u64`-keyed sparse ordered maps) where prefixes share huge
  common stems (`lib/lang/ownership/placement_...`).

---

## 3. Compiler & Solver Workhorse Sets: O(1) Clear, Bit-Trees, & Compressed Bitmaps

### 3.1 Briggs–Torczon Sparse Sets (1993) — *Immediate High-Impact Win*
- **The trick** (Preston Briggs & Linda Torczon, *An Efficient Representation
  for Sparse Sets*, ACM LOPLAS 1993): Maintain two `u64` arrays `dense[U]` and
  `sparse[U]` plus one counter `n`:
  - `contains(x)`: `idx = sparse[x]; idx < n && dense[idx] == x` (**O(1)**)
  - `insert(x)`: if `!contains(x)`, `dense[n] := x; sparse[x] := n; n += 1` (**O(1)**)
  - `remove(x)`: swap `dense[idx]` with `dense[n - 1]`, update `sparse`, `n -= 1` (**O(1)**)
  - `clear()`: **`n := 0` (O(1) — zero memory touched!)**
  - `iter()`: scan `dense[0..n]` (**O(k)**, perfectly linear in cache!)
  - Even better: `sparse[]` **never needs initialization** (in C/Rust this is
    notorious UB without `MaybeUninit`/freeze; in Heather's zero-initialized
    `.bss`/arena buffers, `sparse` starts clean *and* `clear()` stays O(1) for
    all subsequent passes!).
- **Heather customers:**
  - **Every single hot scratch set in the kernel, elaborator, and compiler:**
    `bytes_level_search` liveness fixpoints (`Live`), register-allocation live
    sets (`bytes_level_plan`), conversion visited sets, `NodeMemo` / `WalkScratch`
    (`merkle.rs`), `omega`/`CutSat` active variable sets!
- **Proof shape:** **Trivially provable in Heather today!** One 2-line invariant:
  `∀ i < n, dense[i] < U ∧ sparse[dense[i]] = i` (plus `n <= U` and injectivity
  of `dense[0..n]`, which *follows* from `sparse[dense[i]] = i`!). Can be
  written in `owned fn` + proved with `induct_grind` + `bv_omega` in ~150 lines!

### 3.2 64-ary Bitmask Trees (Flat van Emde Boas Lite)
- **The trick:** Represent a set of integers in `[0, 64^d)` as a `d`-level
  64-ary bitmask hierarchy (`d = 3` covers `262,144` keys in ~4.1 KB; `d = 4`
  covers `16.7M` keys!). A bit at level `l` is `1` iff its child 64-bit word is
  non-zero.
  - `insert` / `remove`: 3–4 bit ops.
  - `min` / `max` / `next_after(x)` (successor) / `prev_before(x)`: **3–4
    `tzcnt`/`lzcnt` instructions, zero pointers, zero heap allocations!**
- **Heather customers:** Register-allocator free-slot/interval priority sets,
  SAT/CutSat variable decision heaps, `Span` free-list & disjointness checks,
  `Live` view sets in `bytes_level_search.hthr`.
- **Proof shape:** Pure `BitVec(64)` hierarchy (`parent_bit(k) = (child_word(k) != 0)`);
  `bv_decide` discharges every single word-level successor/mask lemma automatically!

### 3.3 Roaring Bitmaps & Succinct Rank/Select (Elias-Fano / Kurpicz)
- **The trick:**
  - **Roaring Bitmaps** (Lemire et al.): partition 32-bit integers by high 16
    bits into chunks stored dynamically as sorted `u16` arrays (< 4096 elems),
    8 KB bitmaps (dense), or run-length intervals — giving fast SIMD/wordwise
    set intersection/union with tiny memory.
  - **Elias-Fano + Rank/Select** (Elias 1974; Fano 1971; Vigna; Kurpicz,
    *Engineering Compact Data Structures for Rank and Select Queries on Bit
    Vectors*, SPIRE 2022): encodes monotone integer sequences in ~`2 + log2(U/n)`
    bits/element with O(1) random access and predecessor queries using small
    popcount summary blocks (`popcnt` + `pdep` or SWAR select).
- **Heather customers:** Compressed `LazyDecl` offset tables in semantic module
  images, `PtrHash` remap tables, dependency-closure bitsets in `scripts/test`
  and incremental cache invalidation.

---

## 4. Persistent, Semi-Persistent & Backtrackable Structures (Elaborator & Speculative Probes)

Finding #1 and #2 in `docs/surveys/data-oriented-survey.md` showed **20–30%**
of elaborator wall time was spent cloning `Cx` and `DeclAttempt` across
speculative probes (operator dispatch, instance resolution, unification, tactic
branching).

### 4.1 Trail-Based Undo Logs & Conchon–Filliâtre Semi-Persistent Arrays / Union-Find
- **The trick:**
  - **Trail-Based Undo Log** (MiniSat, Z3, Egglog): keep mutable flat arrays +
    an append-only undo stack `trail: Vec<(slot, old_val)>` and a checkpoint
    stack `marks: Vec<usize>`. Speculative probe = `push_mark()` (O(1)!);
    rollback = pop & restore `trail` back to mark (O(mutations only!), zero
    cloning!).
  - **Semi-Persistent Arrays & Union-Find** (Baker 1978 shallow binding;
    Conchon & Filliâtre, *A Persistent Union-Find Data Structure*, ML 2007;
    *Semi-Persistent Data Structures*, ESOP 2008): imperative array backed by a
    version tree of `Diff(idx, old_val, parent)` nodes that **reroots** on
    access to an older version. Gives O(1) reads/writes on the active branch and
    cleanly supports **backtracking** (semi-persistence: only ancestors of the
    current branch are ever revisited, which is *exactly* what elaborator probes
    and SMT/tactic search do!).
- **Heather customers:**
  - **Elaborator `Cx`, `DeclAttempt`, unification metavariable assignments**, and
    **`blackboard.rs` / `grind.hthr` branching E-graphs**!
  - Directly replaces `self.clone()` on speculative probes with O(1) checkpoint
    + O(edits) rollback.
- **Proof shape:** Trail rollback is one of the cleanest proofs imaginable:
  `apply_trail(restore_trail(arr, t), arr') = arr` by 10-line induction on `t`!
  Conchon–Filliâtre themselves formalized persistent union-find in Coq/Why3 — an
  ideal showcase for Heather's `owned fn` + `Fresh` arena!

**Verified library implementation.** [`BacktrackUnionFind<J>`](../../lib/std/data/backtrack_union_find.hthr)
uses three [`TrailArray`](../../lib/std/data/trail_array.hthr) columns for parents,
ranks and proof trees. It uses the rank-linking laws from [`UnionFind`](../../lib/std/data/union_find.hthr)
and keeps `find` read-only. Each successful union changes one parent and one
proof tree, plus one rank on a tie. A redundant assertion leaves the entire
state unchanged. These are counts of writes in the pure list-backed model.

As with `UnionFind`, `let p = u.push();` gives the extended forest in `p.fst`
and the fresh id `u.len()` in `p.snd`. The new element starts as a rank-zero
root with a singleton proof tree. A checkpoint covers allocations and
unions together. Rollback restores the saved length and removes the new
entries from all three columns. Discard ids from the abandoned branch,
since a later `push()` can reuse their numbers with fresh proof trees.

For example, after `union(0, 1, p)` and `union(2, 3, q)`, a speculative
`checkpoint().union(0, 2, r)` links representatives 1 and 3. Calling
`explain(1, 3)` returns the original assertions in order, with `p` reversed,
then `r` and `q` forward. Both `snapshot_at(1).explain(1, 3)` and
`rollback().explain(1, 3)` return `None`. An inner `commit()` keeps the
merge subject to the outer checkpoint. The [client tests](../../lib/_tests/std/data/backtrack_union_find_tests.hthr)
also show how to label a congruence step and recover its premise.

[`AnnotatedUnionFind<J, V>`](../../lib/std/data/annotated_union_find.hthr)
adds a fourth trailed column for class values. A successful link writes
one combined value at the winning root. A duplicate or policy failure
preserves the full state. The [design and milestones](../library/annotated-union-find-design.md)
follow an actual `EGraph` constructor clash through congruence closure
and explanation, with Grind proof replay as the next integration target.

[`DiseqUnionFind<J, D>`](../../lib/std/data/diseq_union_find.hthr)
stores incident disequalities at both endpoint classes. Before merging it
scans one row, checking both orientations. A rejected equality leaves
the state intact and returns the violated disequality plus an oriented
proof path through the proposed edge. The [EGraph adapter](../../lib/std/data/egraph_diseq.hthr)
checks a full merge log or a speculative suffix against these constraints.

The optional [Kruskal path index](../../lib/std/algo/kruskal_paths.hthr)
uses the unannotated proof forest with edge weights as reasons. It agrees
with `UnionFind.connected_total` on all ids and returns oriented paths
made of selected edges. This adds a pass over the chosen forest only
when the caller requests explanations.

### 4.2 Okasaki Skew Binary Random-Access Lists (RAL)
- **The trick** (Okasaki 1999 §9.3.1; used by Pierre-Marie Pédrot for Rocq's
  kernel explicit substitutions, noted in `docs/surveys/segmap-survey.md` §0.4):
  A list of complete binary trees whose sizes follow the skew-binary number
  system (`2^k - 1`, at most two smallest equal).
  - `cons` / `head` / `tail`: **O(1) worst-case** (just like a linked list!).
  - `lookup(i)` / `update(i, v)`: **O(min(i, log n)) worst-case!**
  - Persistent structural sharing of tails is identical to linked lists.
- **Heather customers:** Directly solves `issues/env-lookup-depth.md` for
  `crates/kernel/src/value.rs`'s `value::Env` and `crates/elab/src/context.rs`'s
  `Cx` binder stack (O(1) push on entering binders, O(log d) lookup even under
  hundreds of `let` binders!).
- **Proof shape:** Purely functional inductive data structure with a tiny size
  invariant — zero-axiom provable in Heather's `lib/std/data/` today!

### 4.3 CHAMP (Compressed Hash-Array Mapped Prefix-Trees) & Okasaki–Gill Patricia `IntMap`
- **The trick:**
  - **Okasaki–Gill Big-Endian Patricia Trees** (*Fast Mergeable Integer Maps*,
    ML 1998): radix-2 trie branching on the highest differing bit (`highest_bit(p1 ^ p2)`).
    Key killer feature: **O(min(m, n)) union, intersection, and difference**,
    with canonical tree shape (same keys ⇒ structurally identical tree ⇒ O(1)
    equality via `Rc`/pointer sharing!).
  - **CHAMP** (Steindorfer & Vinju, OOPSLA 2015): refines HAMT by packing two
    32-bit bitmaps (`dataMap`, `nodeMap`) per node and storing inline entries
    separately from child pointers in one compact array — cutting memory ~50%,
    making iteration cache-linear, and giving canonical representation for fast
    equality checks (`GlobalBindings::eq`!).
- **Heather customers:** Persistent `NatMap` (`lib/std/data/nat_map.hthr`, used
  everywhere in `function_ir_replay`, `bytes_level`, `blackboard`), `NameMap`,
  and `GlobalBindings` / layered registries.

### 4.4 Perceus / Counting Immutable Beans (FBIP: Functional But In-Place)
- **The trick** (Ullrich & de Moura, IFL 2019, `arXiv:1908.05647`; Reinking,
  Xie, de Moura, Leijen, PLDI 2021): Combine borrowed-parameter inference with
  reference-count reuse analysis: when a pure functional function consumes a
  constructor whose RC == 1, it **mutates the allocation in place** instead of
  allocating a fresh node.
- **Heather relevance:** Heather already has *static* ownership (`owned fn`:
  `move`, `&mut`, read-only borrows with zero runtime RC overhead!). Adding
  optional RC/reuse later for shared-DAG functional code (`Term`/`Expr`/trees)
  bridges the gap between pure functional Heather and zero-allocation `owned fn`
  code — while keeping the mathematical meaning 100% pure!

---

## 5. Term Indexing, Hash-Consing & Proof-Assistant-Specific Structures

### 5.1 Packed 64-bit Term Metadata Headers + Flattened Arena DAGs (SoA)
- **The trick:**
  - **Lean 4 `Expr` header:** Packs a 32-bit cached hash, 8-bit approximate
    depth, 20-bit loose-bound-variable upper bound (`looseBVarRange`), and flags
    (`hasFVar`, `hasExprMVar`, `hasLevelMVar`, `hasLevelParam`) into **one `u64`
    scalar** inside every node. That turns "is this term closed?", "does it
    contain metavariables?", and "can it possibly match?" into a **single
    bitwise `AND` / compare** — eliminating whole-subterm walks!
  - **Flattened Arena DAGs / SoA** (Zig `MultiArrayList`, Andrew Kelley DOD;
    Cranelift `EntityRef`/`SecondaryMap`; Heather's `issues/kernel-arena-terms-frozen-prefix.md`):
    Store `tags: [u8]`, `headers: [u64]`, `payloads: [u64]` in parallel dense
    arrays indexed by `u32` `TermId`. Cuts node size 2–3×, eliminates pointer
    chasing, makes `Rc` refcount churn disappear, and turns `ShiftMemo` /
    `DigestMemo` / `bounds` into flat `u32`-indexed arrays (or Briggs–Torczon
    sparse sets!).
- **Heather customers:** Directly builds on your recent perf wave (`Type` shrunk
  48 B → 32 B, `Level` packed to `NonZeroU32`, `Mark::MERKLE_BIG`, `LazyDecl`).
  Even before touching the kernel's `Term`, the **elaborator's `SnapInfo`**
  (PR #926) and **Heather-native tactics** can use dense `u32`-indexed SoA DAGs
  compiled via `owned fn`!

### 5.2 Type-Safe Modular Hash-Consing (Conchon & Filliâtre, 2006)
- **The trick:** Intern every immutable DAG node through a weak/arena hash table
  assigning a unique dense `id: u32` (`hcons`). Structural equality becomes
  **`a.id == b.id` (1 CPU cycle)**, hashing a node is `a.id` (no recursive hash),
  and memoization tables key directly by `(a.id, b.id)`!
- **Heather customers:** `SnapBuild::intern` (PR #926), `blackboard.rs` /
  `grind.hthr` term DAGs, `conv_ity` / `PairMemo`, and `bytes_level` IR nodes
  during optimizer saturation.

### 5.3 Term Indexing: Discrimination Trees, Fingerprint Indexing & Substitution Trees
When `simp`, `grind`, `registered(T)` (`RuleEntry`, `GrindRule`, `FrameRule`),
or instance resolution has hundreds/thousands of rules, linear scanning dies:
- **Discrimination Trees (`Lean.Meta.DiscrTree`):** Flatten a term's preorder
  skeleton into keys (`Const(g, arity)`, `Lit(n)`, `Star` for variables/holes)
  inside a trie. Returns all candidate matching/unifiable rules in **O(query
  skeleton size)** regardless of how many thousands of lemmas are registered!
- **Fingerprint Indexing** (Stephan Schulz, *Fingerprint Indexing for
  Paramodulation and Rewriting*, IJCAR 2012 — Vampire / E Prover): Sample only a
  small fixed tuple of term positions (e.g. root, arg0, arg1, arg0.0 — 4 to 16
  positions) into a compact trie. Tiny memory footprint, O(1) insert/delete,
  blazingly fast pre-filter before full unification!
- **Substitution Trees** (Peter Graf, 1995): Store chains of partial
  substitutions sharing common subterm structure across rules (even non-linear
  patterns like `f(x, x)`).
- **Why Heather loves this:** Term indexing is **100% untrusted retrieval**!
  Even an imperfect index (like Fingerprint Indexing or a `DiscrTree`) only
  proposes candidate lemmas/rules whose actual application is kernel-checked (or
  checked by `bytes_level_replay`). Proving *completeness* (every matching rule
  is returned) is a clean inductive proof on trie paths!

### 5.4 Co-de-Bruijn Syntax (McBride, MSFP 2018)
- **The trick** (Conor McBride, *Everybody's Got to Be Somewhere*, MSFP 2018):
  Complement to Pottier's segment maps (`docs/surveys/segmap-survey.md`).
  Instead of carrying unused ambient variables all the way down to the leaves
  (where de Bruijn indices force shifts and `bounds` walks), every node carries
  an exact **thinning** discarding unused variables as close to the root as
  possible. Checking whether a binder is used, strengthening, and closedness
  checks become O(1) bit-checks at the root; pairing with bitmask thinnings for
  contexts ≤ 64 binders makes weakening/strengthening a single `u64` mask op!

---

## 6. Congruence Closure, E-Graphs & SAT/SMT Core Structures

### 6.1 Nieuwenhuis–Oliveras Proof-Producing Congruence Closure (RTA 2005 / I&C 2007)
- **The trick:** Maintain (1) a compressed Union-Find for O(α(n)) equivalence
  queries, (2) a **separate uncompressed Proof Forest** (edge orientation
  reversed on smaller tree during merge, `O(log n)` depth!) recording the exact
  reason (`Hyp(h)` or `Cong(a, b)`) for each merge, and (3) a `pending` queue +
  signature lookup table (`lookup[(rep(a), rep(b))]`) + per-class `use_list`.
  `explain(u, v)` finds the lowest common ancestor in the proof forest and
  recursively explains congruence edges — producing **minimal, cycle-free proof
  terms** in O(proof size)!
- **Heather customers:** `crates/elab/src/blackboard.rs` and
  `lib/std/tactic/grind.hthr`! Heather already proved `EGraph::add_den` &
  `ematch_at` zero-axiom (PR #908) and already linked `uf_find`/`uf_union` into
  `crates/linked` (PR #910) — turning this into a **proved, natively-linked
  Heather congruence-closure core** is a direct, realistic dogfood milestone!

### 6.2 Acyclic E-Graphs (`aegraphs`, Cranelift, PLDI 2023)
- **The trick** (Chris Fallin, Cranelift): Traditional equality saturation builds
  cyclic e-graphs that can explode in memory and require expensive extraction.
  **Acyclic e-graphs** enforce acyclicity by using a persistent/scoped
  union-find with **eager rewriting during one single pass** over the IR in
  dominator/topological order (sharing pure expressions via scoped hash-consing
  and keeping alternative representations as union-nodes, then extracting in one
  bottom-up cost pass).
- **Heather customers:** **The #1 ideal untrusted searcher for `bytes_level_replay.hthr`!**
  Because `bytes_level` leaves are already topological DAGs and `bytes_level_replay`
  checks every rewrite step against `Refines`, an `aegraph` searcher written in
  Heather (and compiled natively!) gives pass-order-independent algebraic
  optimization + CSE + GVN in linear time with zero cyclic blowup!

### 6.3 Relational E-Matching (POPL 2022)
- **The trick** (Zhang, Wang, Willsey, Tatlock, *Relational E-Matching*, POPL
  2022, `docs/papers/2108.02290.pdf`): Represent each e-graph operator `f` as a
  sorted relational table `(eclass_id, arg0_id, arg1_id, ...)` indexed as a
  trie, and compile a multi-pattern rewrite query (including non-linear patterns
  like `f(x, g(x, y))`) into a **Worst-Case Optimal Generic Join** (leapfrog
  triejoin). Eliminates exponential backtracking on large e-graphs and speeds up
  e-matching by 10–100×.
- **Heather customers:** Scaling `grind.hthr` and the `bytes_level` optimizer
  searcher once hundreds of `registered(RuleEntry)` / `GrindRule` patterns exist.

### 6.4 Colored E-Graphs (2023)
- **The trick** (Singher & Itzhaky, *Colored E-Graph: Equality Reasoning with
  Conditions*, 2023, `docs/papers/2305.19203.pdf`): Represent conditional
  assumptions ("in the `True` arm of `c`, `x = y`") as **colors** layered over a
  single shared base e-graph (each colored equivalence class inherits all base
  equalities plus its color's merges). Avoids cloning the entire e-graph when
  case-splitting!
- **Heather customers:**
  - **`cs_grind` / `blackboard.hthr`** splitting on `match` arms (currently
    rebuilds the E-graph from scratch on every branch!).
  - **`bytes_level_search.hthr`** carrying branch-condition equalities across
    `Branch` arms inside a single shared e-graph!

### 6.5 Two-Watched Literals (Chaff / CaDiCaL) & Binary Implication Graphs
- **The trick:** In a CDCL SAT solver, every clause watches only **two**
  unassigned/true literals; unit propagation only inspects clauses watching the
  newly falsified literal (O(1) amortized, zero work on backtracking!). Binary
  clauses (`a ∨ b`) live inline in a flat implication graph for cache-local
  hyper-binary resolution.
- **Heather customers:** An eventual pure-Heather, natively-linked CDCL solver
  replacing `crates/elab/src/host/sat.rs` — still emitting LRAT certificates
  checked by `lib/std/tactic/lrat.hthr`, so soundness stays 100% kernel-checked!

---

## 7. Concrete Heather Roadmap: Top 8 Targets Ranked by (Payoff × Proof Tractability)

Once `Fresh` Stage 5 and `bytes_level` optimizer wiring land, here is the
recommended order to build, prove (zero axioms), and link (`crates/linked`)
these structures in Heather:

| Rank | Data Structure | Immediate Heather Customer | Proof Tractability | Extra x86 / `owned` Prereqs |
|---|---|---|---|---|
| **1** | **Briggs–Torczon Sparse Set** | `bytes_level_search` liveness, `merkle.rs` scratch, conversion visited sets | **Very high** (~150 LOC proof, `bv_omega` + `induct_grind`) | **None** (works today on `&mut List<u64>`) |
| **2** | **64-bit SWAR SwissTable** | Universal `owned fn` hash map, `SnapBuild::intern`, `PairMemo`, E-graph hashcons | **High** (SWAR byte-match is 1 line `by bv_decide()`, probe invariant clean) | **None** (pure existing 64-bit ALU; `TZCNT` optional speedup) |
| **3** | **Eytzinger Branchless Search** | Static sorted tables (`Span`, ELF symbols, `LazyDecl` offsets) | **High** (clean interval invariant + `bv_decide` on bit-rank recovery) | **None** (`CMOV` already in `x86_64.hthr`; `TZCNT` optional) |
| **4** | **Trail-Based Backtrackable UF + Nieuwenhuis–Oliveras Proof Forest** | `blackboard.rs` / `grind.hthr` (zero-copy rollback + minimal proof terms!) | **High** (extends already-linked `uf_find`/`uf_union` + `EGraph::add_den`) | Packed records (done!) + `Fresh` Stage 5 for dynamic growth |
| **5** | **Okasaki Skew Binary RAL & Okasaki–Gill Patricia `IntMap`** | `value::Env` (`issues/env-lookup-depth.md`), `Cx`, persistent `NatMap` | **High** (purely functional induction + `bv_decide` on `highest_bit`) | `Fresh` Stage 5 (arena nodes) for native linking |
| **6** | **PtrHash / XOR-Ribbon Static Tables** | Frozen module registries (`names.rs`, `types.rs`), lexer keywords, `registered(T)` | **Very high** (builder is untrusted! Only static check + 6-inst query proved) | **None** for query (pure ALU + loads) |
| **7** | **Fingerprint / Discrimination Tree** | `simp`, `grind`, `registered(RuleEntry)` / `GrindRule` matching, instance search | **Medium–High** (soundness trivial since retrieval is untrusted; completeness clean) | `Fresh` Stage 5 + packed records |
| **8** | **Acyclic / Colored E-Graph (`aegraph`)** | `bytes_level_replay` optimizer searcher & `cs_grind` branch-sharing | **Medium** (soundness free via `bytes_level_replay` / proof forest; searcher properties incremental) | Targets #2 + #4 + `Fresh` Stage 5 |

### Small Hardware Instructions Worth Adding to `x86_64.hthr` When Needed
Most of the top 8 work with **zero new x86 instructions**, using Heather's
existing 64-bit ALU and `CMOV`. Three tiny scalar instructions unlock the last
bit of hardware speed across SWAR, Eytzinger, 64-ary bit-trees, Patricia tries,
and Rank/Select:
1. **`TZCNT` / `BSF`** (count trailing zeros — SWAR match iteration, Eytzinger rank, 64-ary bit-tree `min`/`next`).
2. **`LZCNT` / `BSR`** (count leading zeros — Patricia `highest_bit(p1 ^ p2)`, 64-ary bit-tree `max`/`prev`).
3. **`POPCNT`** (bit population count — CHAMP bitmap indexing, Elias-Fano / succinct Rank-Select).

---

## 8. Papers Added to `docs/papers/` & Key External References

Added to `docs/papers/` (and indexed in [`docs/papers/README.md`](../papers/README.md)):
- `docs/papers/1509.05053.pdf` — Khuong & Morin: *Array Layouts for Comparison-Based Searching* (2015).
- `docs/papers/2108.02290.pdf` — Zhang, Wang, Willsey, Tatlock: *Relational E-Matching* (POPL 2022).
- `docs/papers/2305.19203.pdf` — Singher & Itzhaky: *Colored E-Graph: Equality Reasoning with Conditions* (2023).
- `docs/papers/2501.02305.pdf` — Farach-Colton, Krapivin, Kuszmaul: *Optimal Bounds for Open Addressing Without Reordering* (Funnel Hashing, 2025).
- `docs/papers/2502.15539.pdf` — Groot Koerkamp: *PtrHash: Minimal Perfect Hashing at RAM Throughput* (SEA 2025).

Additional landmark references cited above:
- Briggs & Torczon (1993), *An Efficient Representation for Sparse Sets* (ACM LOPLAS).
- Okasaki & Gill (1998), *Fast Mergeable Integer Maps* (ML Workshop); Okasaki (1999), *Purely Functional Data Structures*.
- Nieuwenhuis & Oliveras (2005/2007), *Proof-Producing Congruence Closure* (RTA 2005 / I&C 2007).
- Conchon & Filliâtre (2006/2007/2008), *Type-Safe Modular Hash-Consing* (ML 2006), *A Persistent Union-Find Data Structure* (ML 2007), *Semi-Persistent Data Structures* (ESOP 2008).
- Schulz (2012), *Fingerprint Indexing for Paramodulation and Rewriting* (IJCAR 2012); Graf (1995), *Substitution Tree Indexing*.
- Leis, Kemper, Neumann (2013), *The Adaptive Radix Tree* (ICDE 2013); Binna et al. (2018), *HOT: A Height Optimized Trie* (SIGMOD 2018).
- Steindorfer & Vinju (2015), *Optimizing Hash-Array Mapped Tries for Fast and Lean Immutable JVM Collections* (CHAMP, OOPSLA 2015).
- McBride (2018), *Everybody's Got to Be Somewhere* (Co-de-Bruijn, MSFP 2018).
- Ullrich & de Moura (2019), *Counting Immutable Beans* (`arXiv:1908.05647`); Reinking et al. (2021), *Perceus* (PLDI 2021).
- Graf & Lemire (2020), *Xor Filters*; Dillinger & Walzer (2021), *Ribbon Filter*; Kurpicz (2022), *Engineering Compact Data Structures for Rank and Select* (SPIRE 2022).
- Fallin (2023), *Acyclic E-graphs for Efficient Optimization in a Production Compiler* (Cranelift `aegraphs`, PLDI 2023).
- Sergey Slotin, *Algorithmica: Algorithms for Modern Hardware* (`https://en.algorithmica.org/hpc/` — Eytzinger, S-trees, branchless search).
