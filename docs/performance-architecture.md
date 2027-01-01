# Checker Scale and Speed: Data-Design Architecture (100×–1000×)

At the start of this workstream (`5fcd8dd7`), checking Heather's full library (`lib/`: **1,866 files, 593,512 lines, 28.32 MB**) took **733.62 CPU-seconds** (~188 s wall on 4 cores; ~126 s along the longest import chain), while parsing the exact same 28.32 MB took **1.68 CPU-seconds** (16.8 MB/s, 28 µs/declaration). After **Phases 0–4** (`perf/cliff-sweep-and-elab-simplify`, 1,860 files / 58,747 decls + 70 tests), full cold checking is down to **356.80 CPU-seconds** (**91.73 s** wall, **34.36 s** longest chain, **512 ms** warm across all 1,860 files — **-376.8 CPU-s / -51.4% / 2.06× vs baseline**, and **3.67×** along the critical path): **Pillar 1** dropped **159.7 s → 60.5 s (2.64×)** (`write cache` **60.9 s → 14.6 s, 4.16×**), `copy for tactics` dropped **27.0 s → 0.0 s (-100%)**, `kernel:declarations` dropped **152.9 s → 92.1 s (1.66×)**, `kernel:questions` dropped **35.6 s → 15.6 s (2.28×)**, `elaborate` dropped **113.2 s → 87.0 s (-23.2%; -25.3% vs Phase 3)**, `tactic:omega` dropped **126.9 s → 23.0 s (5.53×)**, `tactic:ground` dropped **44.0 s → 27.5 s (1.60×)**, and `tactic:read` dropped **18.7 s → 8.8 s (2.12×)**. Declarations taking `>= 1 s` dropped from **25 (57.0 s)** in Phase 3 to **8 (11.6 s)**, with the single slowest declaration in the entire library now **1.75 s** (down from **40.91 s** at baseline).

That remaining **~210× gap between parsing and checking** (~6.07 ms/declaration on average) is not caused by algorithmic intractability. Fundamentally nothing the checker does requires 6 ms per declaration: it is paying for the remaining structural data-representation costs—per-module slot renumbering and cache files, the remaining `solve::Arena`/`k1_arena::Arena`/`k1::Expr` boundary, an interpreted thunk/closure NbE evaluator for closed word computations (`kernel` is now the #1 bucket at **107.7 s / 30.0%**), and the remaining elaborator per-declaration floor.

Fixing the data layout across these five pillars puts a **100×–1000× end-to-end speedup** (~1–7 CPU-seconds cold for the entire 28 MB library, sub-millisecond incremental edits, sub-second warm checks) within reach without compromising [the trust base](trust-base.md).

---

## 1. Measured Baseline

### 1.1 Full Library Profile (`lib/`, 2026-12-30)

Measured from `target/library-profile.json` across 1,866 modules (58,492 declarations):

| Bucket | CPU-s | Share | Top-10% concentration | Dominant phases & root causes |
| --- | ---: | ---: | ---: | --- |
| **1. Per-module cache & import churn** | **161.8 s** | **22.1%** | **3.6–6.4%** (flat tax) | `write cache` 60.85 s, `load imports` 48.10 s (+2.59 s later), `plan imports` 16.45 s, `kernel imports` 12.32 s, `compare imports` 9.75 s, `index imports` 9.60 s |
| **2. Three-world representation boundary** | **52.2 s** | **7.1%** | **22–38%** | `copy for tactics` 26.98 s (14,449 calls, 1.87 ms/call), `export` 25.23 s (102,628 calls, 246 µs/call); plus indirect cost of duplicate evaluators & `Arc` trees |
| **3. Concentrated tactic blowups** | **204.8 s** | **27.9%** | **61–100%** (spiky cliffs) | `tactic omega` 126.91 s (~63 s from unary `ElimNat` countdown alone; `Automaton::number_of_sign` = 40.91 s), `tactic ground` 43.98 s (`SysCall::no_trap_flag` = 7.76 s), `tactic read` 18.73 s, `tactic rule` 3.88 s |
| **4. Kernel checking & evaluation** | **188.5 s** | **25.7%** | **25–67%** | `kernel declarations` 152.91 s (2.91 ms/decl), `kernel questions` 35.58 s (`native::owning::fixed_code` = 10.85 s) |
| **5. Elaborator per-decl floor** | **126.3 s** | **17.2%** | **14.1%** (flat floor) | `elaborate` 113.20 s (58,011 decls, **1.95 ms/decl** — 70× parsing), `parse` 1.68 s (0.2%) |
| **Total** | **733.6 s** | **100%** | — | ~12.5 ms/decl average; `target/k1-cache` ~415 MB / ~4,500 files per checker version |

Two shapes jump out immediately:

- **Flat taxes (Buckets 1, 2, 5 — ~340 CPU-s, 46%)** hit every single module and declaration regardless of difficulty. Only a structural change to how modules, terms, and elaboration state are represented moves them by 10×–100×.
- **Concentrated cliffs (Buckets 3, 4 — ~393 CPU-s, 54%)** come from a handful of pathological patterns (unary `Nat` countdowns, unmemoized `let`-chain walks, proof-certificate bloat, and NbE thunk overhead on closed word loops).

### 1.2 Fast Microbenchmark Scoreboard (`heather-k1-bench`, ~8.4 s total)

To iterate rapidly without waiting on slow library checks, `heather-k1-bench` now provides three time-capped suites (`micro`, `scale`, `projects`; see [crates/k1-bench/README.md](../crates/k1-bench/README.md)) that run end-to-end in **~8.4 s** (loading 94 cached stdlib modules in **0.12 s** via `Opened::extend` against `target/k1-cache`):

```sh
cargo build --release -p heather-k1-bench
MEMORY_GIB=16 CPU_SECONDS=120 scripts/capped \
  target/release/heather-k1-bench --suite micro,scale,projects --table --limit 150
```

Baseline captured at `5fcd8dd7` (2026-12-30, release build, `--limit 150`):

#### Subsystem microbenchmarks (pure Rust, zero stdlib startup)

| Benchmark | `max_n` | Time | `µs/unit` | `B/unit` | `MB/s` | Slope | Flags |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `micro/k1-arena decode+check` | 1600 | 1.7 ms | 1.07 | 39 | 34.7 | 1.08 | OK |
| `micro/k1-arena fact transfer` | 1600 | 617.7 µs | 0.39 | — | — | 1.21 | OK |
| `micro/k1-arena closed Nat add` | 16384 | 1.5 µs | 0.00 | — | — | — | OK |
| `micro/k1-arena unary ElimNat` | 4096 | 6.5 ms | **1.59** | — | — | 1.23 | **HIGH_US** |
| `micro/k1-arena List::rec spine` | 256 | 352.9 µs | 1.38 | — | — | 0.96 | OK |
| `micro/k1-arena import+export` | 1600 | 340.9 µs | 0.21 | — | — | 0.99 | OK |
| `micro/k1-omega shared DAG` | 16 | 435.4 µs | 27.21 | 729 | 25.5 | 0.97 | **CLIFF** (`n=32: Fuel`) |
| `micro/k1-omega linear chain` | 32 | 1.0 ms | 31.85 | **1469** | 44.0 | 1.12 | **CLIFF** (`n=64: Fuel`) |
| `micro/wire encode+remap+decode` | 1600 | 1.1 ms | 0.67 | 39 | 55.3 | 1.10 | OK |

#### End-to-end scaling & cost-per-unit

| Case | `max_n` | Work | Import | `µs/n` | `steps/n` | `B/n` | Top phase | Slope | Flags |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | --- |
| `dag/omega let-chain` | 14 | 237.2 ms | 16.6 ms | **16,939.7** | 3,602 | 801 | tactic 93% | **7.51** | **EXP, HIGH_US** |
| `dag/rw let-chain` | 48 | 2.0 ms | 0.0 ms | 41.0 | 716 | 117 | elab 93% | **1.42** | **SUPERLIN** |
| `dag/elab let-chain with proofs` | 128 | 16.6 ms | 0.0 ms | 129.7 | 1,589 | 1,265 | kernel 41% | **2.23** | **QUAD** |
| `omega/nat literal magnitude` | 16384 | 21.6 ms | 14.3 ms | 1.3 | 3 | 1 | **copy 44%** | 0.15 | OK |
| `omega/bv resize unary cliff` | 8 | 200.1 ms | 19.4 ms | **25,015.2** | 43,334 | 6,890 | tactic 86% | **1.87** | **QUAD, HIGH_US** |
| `omega/irrelevant hyps` | 60 | 16.9 ms | 13.7 ms | 281.2 | 1,357 | 264 | elab 46% | 0.18 | OK |
| `omega/after sequential loops` | 16 | 39.8 ms | 17.0 ms | 2,490.3 | 17,439 | 2,911 | elab 48% | 0.40 | OK |
| `omega/instance fn hyps` | 60 | 27.6 ms | 12.5 ms | 459.5 | 7,287 | 320 | elab 73% | 0.73 | OK |
| `ground/struct field updates` | 64 | 8.5 ms | 11.7 ms | 133.6 | 360 | 363 | **copy 60%** | 0.05 | OK |
| `ground/bitvec equalities` | 60 | 13.0 ms | 14.3 ms | 216.7 | 900 | 307 | **copy 45%** | 0.15 | OK |
| `tactics/positivity quotients` | 32 | 110.0 ms | 8.1 ms | **3,436.3** | 36,108 | 349 | tactic 88% | 0.93 | **HIGH_US** |
| `tactics/rw below binder` | 32 | 128.6 ms | 5.1 ms | **4,017.6** | 46,814 | 426 | elab 97% | 1.16 | **HIGH_US** |
| `tactics/bv_decide carries` | 64 | 288.1 ms | 16.6 ms | **4,501.9** | 121,090 | **4,703** | kernel 84% | 1.30 | **HIGH_US, HIGH_B** |
| `elab/plain defs` | 800 | 7.4 ms | 0.0 ms | 9.2 | 33 | 39 | elab 74% | 1.01 | OK |
| `elab/method chain with implicits` | 128 | 9.0 ms | 2.0 ms | 70.6 | 1,466 | 28 | elab 88% | 0.65 | OK |
| `elab/ifs with mut + word` | 128 | 98.9 ms | 14.5 ms | **772.3** | 10,922 | 170 | elab 93% | 1.10 | **HIGH_US** |
| `elab/instances of one class` | 320 | 7.9 ms | 0.0 ms | 24.7 | 172 | 107 | elab 61% | 0.92 | OK |
| `kernel/closed bitvec loop` | 16384 | 63.8 ms | 10.2 ms | 3.9 | 96 | 0 | kernel 85% | 0.82 | OK |
| `kernel/deep struct proj chain` | 64 | 904.0 µs | 0.0 ms | 14.1 | 77 | 92 | elab 67% | 0.48 | OK |

#### Multi-module architecture & cache scaling

| Project | `max_M` | Cold | Warm | Root edit | `plan%` | `load%` | `wrt%` | `KB/M` | Slope |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `proj/chain` | 128 | 190.6 ms | 69.5 ms | 109.9 ms | **20.3%** | **18.7%** | **29.3%** | 3.9 | 1.26 |
| `proj/fan-in` | 128 | 53.5 ms | 22.6 ms | 33.1 ms | 6.6% | 4.1% | **36.0%** | 2.3 | 0.89 |
| `proj/instances-across-modules` | 64 | 102.9 ms | 40.7 ms | 56.6 ms | **16.9%** | 7.4% | **38.5%** | 3.0 | 1.15 |
| `proj/tactic-in-leaf` | 64 | 87.5 ms | 28.1 ms | 38.3 ms | 14.4% | 13.6% | **31.5%** | 3.6 | 0.98 |

Even on tiny 3-declaration modules (`proj/chain`), **68.3% of cold CPU** is pure module plumbing (`plan 20.3% + load 18.7% + write 29.3%`), warm checks cost **543 µs/module**, and an unoptimized `u64` kernel loop (`kernel/closed bitvec loop`) takes **3.9 µs/iteration** (~250K iters/sec vs >100M iters/sec in compiled bytecode).

---

## 2. Pillar 1 — Global `(ModId, LocalId)` Identity, Shared Read-Only Slab, and Zero-Copy Cache

**Current cost:** **161.8 CPU-s (22.1%)** + ~415 MB / ~4,500 files on disk per checker version.

### 2.1 Why the current layout scales poorly

Today (`crates/k1-modules/src/lib.rs:1382`, `lazy.rs:629`, `storage.rs:1141`, `content.rs:62`) every module owns a **private, locally-numbered flat slot table `0..N`** of its transitive closure:

1. **`plan imports` (16.45 s)** and **`index imports` (9.60 s)** recompute local slot indices, symbol maps, instance tries, and rewrite/grind rule tables for every one of the 1,865 modules.
2. **`load imports` (48.10 s)** and **`kernel imports` (12.32 s)** instantiate 1,865 fresh `Module` + `k1_arena::Arena` instances and decode + transfer **2,719,444 imported declarations** across module boundaries (an average of ~1,460 imported declarations re-decoded per module!).
3. **`compare imports` (9.75 s)** re-spells arena nodes back to canonical bytes to verify content hashes on load, even when the exact same module was just verified in the same process.
4. **`write cache` (60.85 s)** spells `contents.own()`, exports `k1::Decl` `Arc`s, remaps constant IDs to per-segment compacted slots, zstd-compresses, re-reads `seen.again()`, writes separate `.k1s` + `.k1r` + `.k1t` files per module (~5,600 files for 1,866 modules).

### 2.2 Target data design

Eliminate per-module renumbering entirely. Give every declaration a **session-global, immutable handle**:

```rust
/// Stable within a build session (and within a persistent snapshot/pack).
/// Fits in a single `u32` (4 bytes): up to 65,536 modules × 65,536 decls/module,
/// or packed variable-bit `(ModId(u16), LocalId(u16))` with overflow table if needed.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct GlobalId(u32); // (mod_id << 16) | local_id

/// Read-only checked module slab, shared via `Arc` across all importers with zero copying.
pub struct CheckedModule {
    pub id: ModId,
    pub interface_hash: [u8; 32],
    /// Contiguous flat arrays of `Node`, `LevelExpr`, `args: Vec<u32>` using `GlobalId` directly.
    /// Zero remapping when imported!
    pub terms: TermSlab,
    /// Dense array indexed by `LocalId`: type, optional unfolding body, kind, content hash,
    /// and pre-verified `fast::Op` / `words::WordType` tags.
    pub decls: Box<[DeclEntry]>,
    /// Exported symbol table (sorted slice of `(SymbolId, LocalId)` for binary/hash lookup),
    /// plus ONLY this module's own `RegistryDelta` (instances, coercions, notation, rules).
    pub exports: ExportIndex,
    pub delta: RegistryDelta,
}

/// Process-wide (and cross-thread) read-only universe of checked modules.
/// Indexed directly by `ModId` (dense `Vec<Option<Arc<CheckedModule>>>` behind `OnceLock` per slot).
pub struct World {
    modules: Box<[OnceLock<Arc<CheckedModule>>]>,
    /// Interned string/symbol table shared across the entire build.
    symbols: SymbolInterner,
}
```

#### What disappears immediately

| Current phase | Current cost | Under `GlobalId` + `World` |
| --- | ---: | --- |
| `plan imports` | 16.45 s | **~0.2 s**: topological sort gives each module a `ModId`; no per-module slot numbering |
| `load imports` | 48.10 s | **~0 s**: importing module `B` from `A` is borrowing `&World` (an `Arc<CheckedModule>` pointer + bitset of visible `ModId`s) — **zero declaration decoding, zero arena copying** |
| `kernel imports` | 12.32 s | **~0 s**: `k1-arena` looks up `GlobalId` directly in `&World` (`world.decl(gid)` is two array loads: `modules[gid.mod_id].decls[gid.local_id]`)! Pre-verified `fast::Op` / `words::WordType` tags live on `DeclEntry` |
| `compare imports` | 9.75 s | **~0 s in-process**: an immutable `Arc<CheckedModule>` produced in the same run carries its verified `content_hash` directly; cross-process cache loads verify a single Merkle hash per module header |
| `index imports` | 9.60 s | **~0.5 s**: persistent / layered `RegistryView` (immutable delta chain or small-vector bloom-filtered trie per `ModId`) instead of rebuilding flat hash tables per module |
| `write cache` | 60.85 s | **~2–4 s**: append-only raw slab format (zero `k1::Decl` export, zero slot remapping, optional fast LZ4/zstd only for proof bodies, single memory-mappable pack/shard per library directory instead of 4,500 individual files) |

#### Cache persistence & soundness invariants

- **On-disk `GlobalId` stability**: On disk, a module stores a tiny `deps: [(ModNameHash, InterfaceHash)]` table and encodes references as `(dep_idx: u16, local_id: u16)` (where `dep_idx == 0` is self). On load into `World`, a module's `dep_map: [ModId; K]` translates `dep_idx -> ModId` in `O(1)` during lookup (or via a single linear SIMD-friendly pass over `Const` nodes on mmap-load — `O(|own nodes|)`, never `O(|transitive imports|)`!).
- **Soundness parity with [trust-base.md §5](trust-base.md#5-what-modules-take-from-each-other)**: Each `DeclEntry` stores its exact structural `content_hash` (computed directly over canonical `TermSlab` bytes without allocating `k1::Expr`). Importers record `(ModNameHash, InterfaceHash)` of every actually referenced `ModId` (and the exact `DeclEntry.content_hash` of referenced declarations for fine-grained skip). Changing an unused declaration in `m0` keeps its downstream importers' `content_hash` unchanged and skips re-elaboration without even opening their bodies.
- **No `--wire-out` regression**: `heather wire` simply walks reachable `GlobalId`s in topological order and emits a single flat `K1\0\x02` stream for independent `heather replay` auditing.

**Projected savings:** **161.8 s → ~3–5 CPU-s** (~35×–50× faster), on-disk cache **~415 MB / 4,500 files → ~40–60 MB / ~10 pack files**.

---

## 3. Pillar 2 — Unified `u32`-Indexed Term Store, Intrinsic DAG Sharing, and Unary-Number Guards

**Current cost:** **52.2 CPU-s direct** (`copy for tactics` 26.98 s + `export` 25.23 s) + **~100+ CPU-s indirect** (duplicate non-fast evaluator in `facts.rs` & `k1::Draft`, `Arc` allocation churn, unmemoized `let`-chain walks).

### 3.1 The three-world tax today

Heather currently maintains **three separate term representations and evaluators** in the same process:

| World | Representation | Owners | Cost & pathology |
| --- | --- | --- | --- |
| **1. Elaborator (`elab-v2-arena/src/solve/`)** | `u32`-indexed `solve::Arena` (`solve::Node`, already `#[repr(u32)]` aligned with `k1_arena::Tag` plus `Meta` and `Rec`) | Elaborator, `ground`, `read`, `bv`, `step`, `positivity`, `ordered`, `relation` | Copies out via `bridge.rs::export` (25.23 s) and copies back via `bridge.rs::import_raw` (even calling `db.export(x)` to allocate a `k1::Expr` just to read universe levels!) |
| **2. Fast Kernel (`k1-arena`)** | `u32`-indexed `k1_arena::Arena` (32-byte `Node`, `free: u64`, `loose_bvars: u32`, NbE `Val::Lit`/`Val::Word`) | Kernel checker (`heather check`) | Separate `Arena` per module; cannot share read-only nodes with `solve::Arena` or tactics |
| **3. Small Kernel (`k1::Expr` + `k1::Draft`)** | Heap-allocated `Arc<k1::Node>` trees + naive unary evaluator (no `fast.rs` / `words.rs`) | `k1-tactics` (`simp`, `rw`, `ring`, `abel`, `decide`, `grind`, `expose`, `order`, `live`), `k1-omega`, `k1-nat`, `elab-v2-arena/src/omega.rs`, `tactics.rs`, `facts.rs` | `omega.rs:225` spends **26.98 s** (`copy for tactics`, 44–60% of `ground`/`omega` microbench time!) copying checked declarations into `k1::Draft`; pointer-keyed memo maps carry ABA hazards; `k1::Draft::whnf_in` has **no fast arithmetic** and triggers unary `ElimNat` countdowns |

### 3.2 Target data design: One `TermStore` for elaborator, tactics, and fast kernel

Keep `crates/k1` untouched as the **standalone, tiny (~2.7 KLOC) offline auditor** for `heather replay` (preserving Rule 5 of [trust-base.md](trust-base.md#shortcuts-in-the-fast-kernel)). Remove `k1::Expr` and `k1::Draft` completely from the live `heather check` hot path (`elab-v2-arena`, `k1-tactics`, `k1-omega`, `k1-modules`).

Unify Worlds 1, 2, and 3 onto **one shared `u32`-indexed `TermStore` layout**:

```rust
/// Tagged 32-bit handle: high bit distinguishes read-only `World` slab terms
/// from mutable per-module/per-declaration scratch terms.
/// - Bit 31 == 0: `LocalTerm(u32)` in the current declaration/module arena.
/// - Bit 31 == 1: `GlobalTerm` (either `(ModId, TermIdx)` via indirection or
///   direct flat index into an append-only session slab).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct TermId(u32);

/// Unified 32-byte interned node (matching `k1_arena::Node` directly):
/// - Core kernel tags (`0..31`) are identical across elaborator, tactics, and fast kernel.
/// - Elaborator-only tag `Meta(u32)` sets a sticky `HAS_META` flag bit in `flags`.
/// - A `TermId` with `HAS_META == 0` is ALREADY a valid kernel term — ZERO export copy!
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct TermNode {
    pub tag: u8,         // 0..31 kernel tags; 32 = Meta; 33 = Let (explicit sharing!)
    pub flags: u8,       // bit 0: has_meta, bit 1: has_let, bit 2: has_proof_bar, bit 3: closed
    pub arity: u16,
    pub loose_bvars: u32,
    pub free: u64,       // bitmask of free de Bruijn vars 0..62 + bit 63 for >=63
    pub operands: [u32; 4],
}
```

#### Why this eliminates both `copy for tactics` (26.98 s) AND `export` (25.23 s)

1. **Zero-copy elaborator → kernel handoff**: When a declaration finishes elaborating and zonking (replacing `Meta` nodes; subtrees with `flags & HAS_META == 0` are untouched in `O(1)`!), the exact `TermId`s live in the same `TermStore` layout that `k1-arena` checks. No `bridge.rs::export` tree copy, no `bridge.rs::import_raw` copy back!
2. **Zero-copy elaborator → tactics handoff**: `omega`, `facts`, `simp`, `rw`, `ring`, `grind`, `decide`, and `bv_decide` all read and construct `TermId`s directly in the same `TermStore` and query the **same `k1-arena` fast evaluator** (with `Val::Lit` and `Val::Word`!) instead of copying 1,400+ declarations into a `k1::Draft`!
3. **Zero pointer-keyed ABA bugs**: `TermId` is a dense monotonic `u32` inside an arena transaction. You never drop/reallocate an `Arc` and reuse its address, so pointer-ABA bugs (like the `def_eq_dag` failure fixed in `45166a90`) become **structurally impossible**.

### 3.3 Making `O(2^n)` `let`-chain walks structurally impossible (Intrinsic DAG Sharing)

Today, `dag/omega let-chain` exploded at baseline with **slope 7.51** (`237 ms` at `n = 14`, `>31 s` at `n = 20`) because `crates/elab-v2-arena/src/omega.rs:685-721` (`predecessors`) walked `k1::Expr` recursively without memoization (fixed in Phase 1: `n = 20` now runs in `10.7 ms`). Meanwhile `dag/elab let-chain with proofs` remains **quadratic (slope ~2.12)** because `let x_i` is inlined while `have p_i: x_i = x_i := Refl()` introduces `n` nested de Bruijn lambda binders, forcing `O(n²)` shifted copies of the `x_k` DAG across `n` depths (106,227 arena nodes at `n = 128`)—inherent to de Bruijn terms without a kernel `Let` node while `crates/k1` remains frozen. Any developer writing a new tactic pass over `Expr` has to remember to manually maintain a pointer-keyed `HashMap<*const Node, ...>` (and remember to pin keys against ABA!).

With dense `u32` `TermId`s, we make DAG safety **intrinsic to the API**:

1. **No raw recursive `Node` match helpers in tactic/elaborator crates**: Provide a small set of standard, arena-indexed traversal combinators on `TermStore`:
   - `store.visit_dag(roots, |id, node| ...)` — backed by a reusable dense `BitSet` (1 bit per `TermId`, ~4 KB for 32K nodes — zero hashing, L1-resident!).
   - `store.rewrite_dag(root, |id, node, child_results| ...)` — iterative postorder with a dense `Vec<Option<TermId>>` (or epoch-stamped `Vec<(u32, T)>` so clearing between calls is **`O(1)`**, just `epoch += 1`!).
   - `store.rewrite_dag_under_binders(root, ...)` — memoizes `(TermId, depth)` ONLY for nodes where `node.loose_bvars > depth` (closed subterms are visited **exactly once** regardless of binder depth!).
   - `store.strip_proofs(root)` — `O(|DAG|)` using `flags & HAS_PROOF_BAR == 0` early exit in `O(1)`!
2. **Dense `TermMap<T>` with generation counter**: Instead of `HashMap<*const Node, T>` (~40 ns/probe + heap alloc), every pass uses `EpochMap<T>` (`Vec<(u32, T)>`, ~1.5 ns/lookup, zero allocation, zero ABA, `O(1)` reset!).
3. **Preserve `Let` sharing explicitly where helpful**: Keeping a non-kernel `Tag::Let(ty, val, body)` (or interned beta-redex) in `TermStore` lets `omega` and `rw` treat `let x = rhs; body` as an abstract opaque variable first (`a10 < 100` in `dag/omega let-chain` needs **zero** inspection of `a10`'s definition!) and only unfold `x`'s definition on demand if the proof fails without it.

### 3.4 Intrinsic Unary-Number Guard & Loud Diagnostic System

Today, **~63 CPU-s (~50% of all `omega` time!)** is wasted on a single bug class: an evaluator without fast arithmetic (`facts.rs:573-579`, `facts.rs:727-733`, `k1-omega/src/lower.rs:54`, and `k1::Draft::whnf_in`) silently executing:

```rust
NatLit(k) => {
    let prev = NatLit(k - 1).expr();
    let rec = ElimNat(m.clone(), base.clone(), step.clone(), prev.clone()).expr();
    ...
}
```

When `k` is `2^64` (from `BitVec::resize(64)` in `Automaton::number_of_sign`: **40.91 s**), or `Space::first = 0x10_0000_0000` (in `std::memory::memory::growing::right`: **7.43 s / 90M steps** and **6.03 s / 80M steps**), or `main_reserve::Native::ok_limit_to_nat` (**4.61 s / 60M steps**), the tactic burns 10M–90M steps silently peeling `NatLit(k)` down by 1 until hitting `GAS`, then tries another path and burns another 10M steps!

**Two-layer intrinsic fix:**

1. **Structural elimination (Route every tactic through `k1-arena`'s fast evaluator)**:
   - Once tactics share `TermStore` and query `k1-arena`'s evaluator directly, `ElimNat` on `NatLit`/`NatBig` automatically dispatches through `fast.rs` (binary `add`, `sub`, `mul`, `pow`, `div`, `mod`, `half`, comparisons) and `words.rs` (packed `BitVec` `of_nat`, `to_nat`, `resize`, `add`, `mul`, `xor`, shifts).
   - Delete the ad-hoc `whnf_dag_mode` / `step_elim` unary `NatLit(k) => NatLit(k - 1)` code paths in `facts.rs` and `k1-omega/src/lower.rs`.
   - For any `ElimNat` whose step is **not** recognized by `fast.rs`, hard-cap single-step unary `NatLit(k)` unfolding at a small constant (e.g. `UNARY_NAT_THRESHOLD = 256` inside tactics; configurable/tracked inside `k1-arena`).
2. **Very visible unary-countdown warning & tripwire system**:
   - Track a per-declaration counter `unary_nat_steps: u64` (incremented whenever `ElimNat` peels `NatLit(k)` by `k - 1` or builds >64 nested `Succ`s, in **both** `k1-arena` and every tactic evaluator).
   - **Loud diagnostic warning**: Whenever any declaration or tactic crosses a configurable threshold (e.g., `> 1,000` unary `ElimNat` steps on a `NatLit(k >= 64)`), emit a structured `Warning::UnaryNatReduction { decl, tactic, literal, steps, head_const }` printed visibly during `heather check` (and recorded in `trace::Declaration` and `--profile` JSON!).
   - **Strict CI / test tripwire**: Add an env/CLI mode (`--deny-unary-nat` / `HEATHER_WARN_UNARY=1`, enabled in `heather-k1-bench` and `scripts/test` for `lib/std`) so accidental regressions into unary `Nat` reduction scream immediately with the exact declaration name, tactic name, and constant head (`BitVec::of_nat`, `Nat::pow`, etc.) instead of silently turning a 4-line theorem into a 41-second timeout.

---

## 4. Pillar 3 — Tactic Pathologies & Proof-Certificate Compaction

**Current cost:** **204.8 CPU-s (27.9%)** across `omega` (126.9 s), `ground` (44.0 s), `read` (18.7 s), and `rule` (3.9 s).

### 4.1 `omega` & `facts.rs` (126.91 s → target < 2 s)

| Pathology | Current cost / evidence | Concrete fix |
| --- | --- | --- |
| **Unary `ElimNat` countdown in `facts.rs` / `Draft`** | **~63 s** (~50% of all `omega`!; `Automaton::number_of_sign` = 40.91 s, `growing::right` = 17.8 s, `main_reserve` = 4.6 s; `omega/bv resize unary cliff` = 200 ms at `w=8`, 30.4 s at `w=64`) | Unify on `k1-arena`'s `Val::Lit`/`Val::Word` evaluator (Pillar 2) + unary-threshold guard. Even before full Pillar 2, adding binary `add`/`sub`/`mul`/`pow`/`div`/`mod` + `BitVec::of_nat`/`to_nat` shortcuts (or delegating closed `ElimNat` to `k1-arena`) eliminates this entire ~63 s cliff immediately. |
| **Unmemoized `omega::predecessors`** (`omega.rs:685`) | `dag/omega let-chain` **slope 7.51** (`237 ms` at `n=14`, `>31 s` at `n=20`; `lz4::part` = 16 s) | Memoize with `EpochMap` / `TermId` DAG pass; treat `let`-bound terms as opaque atoms in the first `omega` attempt and only unfold on demand. |
| **Relevance filtering before fact harvesting** | `omega/instance fn hyps` (`558 µs/hyp`, `EditRow` = 250–400 ms/call), `omega/after sequential loops` (`merge` = 26 s) | Build a linear-time variable/atom connectivity graph over goal + hypothesis *heads* (ignoring proof terms and class-instance arguments!), run `omega` first on the **connected component of the goal** (typically 2–6 hypotheses instead of 60+), and only widen to the full context if the slice is satisfiable. |
| **Proof-certificate bloat in `k1-omega`** | `micro/k1-omega linear chain`: **1,469 B/bound** (`47 KB` for 32 steps), hits `ctx.len() > 128` cliff at `n=64`; `lower.rs:33` hits `depth > 64` cliff at `depth=32` | (a) Lift iterative `lower`/`normalize` off the Rust call stack and remove the arbitrary `depth > 64` cliff; (b) compact linear-chain replay using a small proved **reflection checker in `lib/std`** (Farkas certificate: list of `(hyp_idx, weight)` checked by one proved linear-combination verifier theorem) instead of emitting `O(n²)` `assoc`/`swap`/`add_cong`/`distrib` term trees! |

### 4.2 `ground` (43.98 s → target < 2 s) & `read` (18.73 s)

- **`SysCall::no_trap_flag` (7.76 s / 5.55B kernel steps)** and `ground/*` (`copy 45–60%`):
  1. `ground.rs` already operates on `solve::Arena`, yet our microbench (`ground/struct field updates`: **copy 60%**, `ground/bitvec equalities`: **copy 45%**) proves that invoking `by ground(...)` still pays the full `copy for tactics` tax when falling back or setting up tactic context! Eliminating `copy for tactics` cuts simple `ground` calls in half immediately.
  2. For large struct/state-update proofs (`x86::Thread`, 20+ fields), replace full E-graph saturation over all struct fields with **demand-driven projection congruence** (only expand `Struct::mk(...).f_k` for the field projections actually mentioned in the goal/hypotheses) and hash-indexed trigger matching instead of linear scans over ground terms.

### 4.3 `bv_decide` & `positivity` & `rw`

- **`tactics/bv_decide carries`** (`4.5 ms/bit`, `121K steps/bit`, **`4,703 B/bit`**, `kernel 84%` — `1.14 MB` at 128 bits):
  - Proof-term size and kernel checking dominate (`kernel 84%`) because the LRAT/AIG certificate encodes bit-level literals verbosely and the Heather checker evaluates bit-by-bit in the NbE interpreter.
  - Compacting the certificate representation (packed `u64` clause/word arrays instead of nested `Cons`/unary lists) + Pillar 4 (bytecode VM evaluation of the proved Heather checker) reduces both certificate size and checking time by **50×–200×**.
- **`tactics/positivity quotients`** (`3.4 ms/div`, `36K steps/div`, `tactic 88%`) and **`tactics/rw below binder`** (`4.0 ms/conj`, `47K steps/conj`, `elab 97%`):
  - Both show enormous **constant-factor blowup** (`36K–47K` steps per single operator!) caused by repeatedly re-elaborating and re-inferring class instances (`OrderedField`, `OrderedRing`, `Mem`) at every sub-step and re-traversing untouched subterms under binders. Caching resolved instances per `(class, type TermId)` within a declaration and computing the motive in a single bottom-up `TermId` DAG pass removes 95%+ of the steps.

---

## 5. Pillar 4 — Fast Kernel Evaluation: Flat Bytecode / Stack VM

**Current cost:** **188.5 CPU-s (25.7%)** (`kernel declarations` 152.9 s, `kernel questions` 35.6 s; `native::owning::fixed_code` = 10.85 s; `micro/k1-arena unary ElimNat` = **1.59 µs/step**; `kernel/closed bitvec loop` = **3.9 µs/iter**).

### 5.1 Why `k1-arena`'s NbE evaluator hits a ~1–4 µs/step ceiling

Look at `crates/k1-arena/src/value.rs:28-118`: every single reduction step allocates/updates a `Val`, a `Thunk`, a linked `Env` node (`up: N`, `first: N`), and pushes/pops `Frame`s on a software continuation stack, hashing `Key`s and ticking `Fuel`. That design is great for **open terms** (symbolic normalization under binders where neutral heads and lazy call-by-need sharing avoid exponential duplication), but for **closed or mostly-closed computational proofs**—checking `bv_decide` LRAT certificates, running the proved Heather native compiler (`lib/native`), evaluating `x86::Thread` instruction sequences, or executing `kernel/closed bitvec loop`—it runs at **~250K–600K steps/sec** (~3,500 CPU cycles per step), roughly **500×–1,000× slower** than a flat stack/register bytecode VM (~200M–500M ops/sec).

### 5.2 Concrete VM architecture inside `k1-arena`

Keep `k1-arena`'s NbE evaluator for open/symbolic conversion, and add a **compiled bytecode evaluator** as a kernel shortcut (matching `docs/trust-base.md`'s shortcut rules):

1. **Lazy per-definition bytecode compilation (`CompileOnDemand`)**:
   - Triggered only when a `Decl::Def` is called with closed arguments (or exceeds e.g. 64 NbE steps in a single conversion query).
   - Compiles the definition's `TermNode` DAG into a flat `Vec<Op>` (~15 opcodes):
     - `LoadLocal(u16)`, `ConstU64(u64)`, `ConstBig(u32)`, `MakeCtor { tag: u16, arity: u8 }`, `Proj(u8)`
     - `Call(GlobalId, u8)`, `TailCall(GlobalId, u8)` (constant-space tail recursion for loops like `mix`, `List::fold`, LRAT checking!), `MakeClosure(fn_idx, captures)`
     - `SwitchCtor(jump_table)`, `SwitchNat { zero_pc, succ_pc }`
     - Intrinsics verified by existing `fast.rs` / `words.rs` equations: `NatAdd`, `NatSub`, `NatMul`, `NatDivMod`, `WordAdd`, `WordMul`, `WordXor`, `WordShift`, `WordResize`, `WordEq`, `WordLt`
     - `BailToNbE` (if an unexpected neutral/open value or universe-polymorphic stuck term is ever encountered, cleanly reconstruct the `Val` and resume in NbE — **zero risk of divergence or incompleteness**!)
2. **Value representation (`VmVal`, 8 bytes / NaN-or-tag-boxed `u64`)**:
   - Small `Nat` (`< 2^60`), `Bool`, small `u8`/`u16`/`u32` words, and nullary constructors fit **unboxed in 64 bits** (zero heap/arena allocation!).
   - `u64` words, big `Nat`s, and heap constructors (`Cons`, records, closures) index into a contiguous bump-allocated `Vec<u64>` value heap cleared in `O(1)` at transaction end.
3. **Readback boundary**:
   - Used for closed-term `def_eq` (`Refl()` on `f(args) == expected`, `heather build` / `heather run` evaluation questions, `bv_decide` checker returning `true`).
   - Returns either a direct `VmVal` equality verdict (for closed `Bool`/`Nat`/`BitVec`/first-order inductive values) or reads the final normal form back into `Val` if compared against an open term.
4. **Trust-base accounting (`docs/trust-base.md`)**:
   - The bytecode VM is a **pure evaluation shortcut**: it never proves anything new, is verified against the same `fast.rs`/`words.rs` equations, and is cross-checked by:
     - `Arena::doubts` differential mode (running both NbE and VM on every compiled call in CI!),
     - `scripts/kernel-damage --fast` and `scripts/kernel-mutants`,
     - `heather replay` (the small kernel) for non-word proofs.

**Projected speedup on closed/word proofs:** `kernel/closed bitvec loop` from **3.9 µs/iter → ~0.015–0.03 µs/iter (130×–260× faster)**; `bv_decide` checking and `native` compiler evaluation (`kernel questions` 35.6 s + heavy `x86`/`native` `kernel declarations`) **20×–100× faster**.

### 5.3 Feasibility analysis: Implementing (and proving) the bytecode VM in Rust vs. in Heather itself

You asked specifically: *"bytecode VM would be great. Unsure how feasible to implement in Heather itself that is..."*

Here is an honest, grounded assessment based on what Heather already has in [`lib/k1/`](../lib/k1/README.md) (670 declarations, 157 theorems: an executable K1 checker + parser + elaborator in Heather) and `lib/native/` (a proved Heather → x86-64 ELF compiler):

| Dimension | Option A: VM in Rust (`crates/k1-arena/src/vm.rs`) | Option B: VM written & proved in Heather, compiled to native x86-64 via `lib/native` |
| --- | --- | --- |
| **Engineering effort** | **~1–2 weeks** (~800–1,200 lines of safe Rust) | **~2–4 months** (multi-stage research/bootstrap project) |
| **Immediate speedup** | **100×–250×** on closed/word proofs right away | Depends on `lib/native` supporting GC/bump-heap + jump tables + indirect calls for closures |
| **Proof feasibility in Heather** | Not formally proved; validated by differential testing (`doubts`, `kernel-damage`, `kernel-mutants`) | **Genuinely feasible for a first-order / defunctionalized subset!** Heather ALREADY proves semantic soundness of a native x86-64 compiler (`lib/native`) AND proves `Kernel::check_sound` (`lib/k1/kernel/laws.hthr`). Proving a **bytecode compiler + stack VM** sound with respect to K1's big-step/small-step operational semantics (`eval(compile(e)) = eval_k1(e)`) is actually *easier* than proving x86-64 compilation! |
| **What blocks Option B *today*** | Nothing | Three concrete prerequisites in `lib/native`: (1) **Checking speed itself** (bootstrapping a VM proof in Heather while `lib/native` takes minutes to check is painful until Pillars 1–3 land!); (2) **Heap allocation & higher-order closures** in `lib/native` (today `lib/native` compiles words, `Bool`, `List<word>` / `Vec`, not general algebraic data types or closures); (3) **Small-kernel trust boundary** (`heather replay` still cannot finish word-heavy proofs like `lib/native`, though proving the VM in Heather *shrinks* the trusted computing base once `lib/k1` + `lib/native` close that loop). |
| **Recommended two-stage path** | **Stage 1 (Now):** Implement the compact (~1,000 LOC) safe-Rust bytecode VM inside `k1-arena` with differential testing (`doubts`) to unlock 100× kernel speed immediately. | **Stage 2 (After Pillars 1–4 + `lib/native` ADT support):** Write the bytecode compiler + interpreter in Heather (`lib/k1/vm/`), prove `vm_eval_sound` against `lib/k1/kernel/`, and compile it to a verified native `.o` / executable via `lib/native` — turning the fast evaluator from a trusted Rust shortcut into a **proved, self-hosted Heather binary** (directly fulfilling [trust-base.md's plan](trust-base.md#how-fast-arithmetic-is-checked): *"and in the end one written and proved in Heather"*!). |

**Bottom line:** Implementing a bytecode VM *and proving it sound* in Heather is **very feasible**—arguably cleaner than `lib/native`—**once** the checker itself is fast and `lib/native` handles flat bump-allocated ADTs/arrays. Trying to do it *before* a small Rust VM + Pillars 1–3 would be fighting the slow checker the whole way. Building the small Rust VM first gives us the 100× speedup in days *and* gives us the exact opcode/value specification to formalize in Heather in Stage 2.

---

## 6. Pillar 5 — Elaborator Simplification & Per-Declaration Floor

**Baseline cost:** **126.3 CPU-s (17.2%)**, **1.95 ms/declaration** across `lib/` (70× slower than parsing).  
**After Phase 4 (Waves E1–E3):** `elaborate` **116.42 s → 86.99 s (-25.3%)**, `tactic:omega` **50.33 s → 22.97 s (-54.4%)**, `tactic:ground` **40.39 s → 27.50 s (-31.9%)**, `tactic:read` **16.38 s → 8.82 s (-46.2%)**.

Our microbenchmarks isolated the constant-factor cliffs between plain defs and real-world constructs, and Phase 4 (Waves E1–E3) cleared the largest ones:

| Microbenchmark | Baseline (`5fcd8dd7`) | Phase 4 (`perf/cliff-sweep-and-elab-simplify`) | Speedup |
| --- | ---: | ---: | ---: |
| `elab/plain defs` (`n=800`) | `9.2 µs/decl` (`33 steps/n`) | **`7.5 µs/decl`** (`33 steps/n`, `OK`) | **1.23×** |
| `elab/ifs with mut + word` (`n=128`) | `772.3 µs/if` (`10,922 steps/n`, `HIGH_US`) | **`66.5 µs/if`** (`591 steps/n`, `OK`) | **11.6×** (18.5× steps) |
| `tactics/rw below binder` (`n=32`) | `4,017.6 µs/conj` (`46,814 steps/n`, `HIGH_US`) | **`379.6 µs/conj`** (`4,823 steps/n`, `OK`) | **10.6×** (9.7× steps) |
| `tactics/positivity quotients` (`n=32`) | `3,436.3 µs/div` (`36,108 steps/n`, `HIGH_US`) | **`658.9 µs/div`** (`7,604 steps/n`, `OK`) | **5.2×** (4.7× steps) |
| `elab/deep ctx bind_some` (`n=128`) | `64.3 ms` (slope `1.92 QUAD`) | **`10.5 ms`** (`82.3 µs/n`, slope `1.10 OK`) | **6.1×** |
| `dag/rw let-chain` (`n=48`) | `2.0 ms` (slope `1.42 SUPERLIN`) | **`1.2 ms`** (`24.8 µs/n`, slope `1.29 OK`) | **1.67×** |
| `omega/instance fn hyps` (`n=60`) | `27.6 ms` (`7,287 steps/n`) | **`2.5 ms`** (`230 steps/n`, `OK`) | **11.0×** (31.7× steps) |
| `omega/distinct bitvec atoms` (`n=12`) | `236.3 ms` (slope `2.80`) | **`11.8 ms`** (slope `0.87 OK`) | **20.0×** |

What landed in Phase 4 and what remains for Pillar 5:

1. **Plain `if` + uniform `Decide` relation cache (`condition.rs`, `block.rs`, `surface.rs`, `values.rs`) — Done in Wave E1**:
   - Plain `if` statements without branch-bound witnesses skip unnecessary witness/continuation machinery, `have` chains batch elaboration, zonking elaborated types (`ty_inner`) prevents dead outer variables from leaking through solved meta spines into `::loop` signatures, `values::written_out` is DAG-memoized, and `(Implicit, Inst, Explicit)` synthesizing calls infer the explicit argument first. Cut `elab/ifs with mut + word` **11.6×** (`10,922 → 591 steps/if`).
   - *Remaining:* Full SSA-style lowering for nested `let mut` updates across complex `if`/`match` arms (target `< 30 µs/if`).
2. **Closed & trimmed-context instance / operator memoization (`ask.rs`, `instance.rs`, `declared.rs`, `tactics/read/forms.rs`) — Done in Waves E1–E3**:
   - Cached closed instance resolutions in `Questions::instances`, polymorphic `OpCache::local_declared` / `inverse_proofs` guarded by `ArenaStamp`, and canonical trimmed-context `Reader::instances` / `Reader::decides` in `tactic:read` (plus lazy `Missing` / `MissedWhy` formatting). Cut `tactic:read` **-46.2%** (`16.38 s → 8.82 s`) and `pass::native` `tactic:read` **10.4×** (`993 ms → 95 ms`).
   - *Remaining:* Replace `Trie`'s per-node `HashMap<Head, u32>` with a flat sorted small-array and reuse a per-declaration scratch `solve::Arena`.
3. **O(1) `About` bitmasks & bottom-up `rw` / `positivity` (`solve/mod.rs`, `solve/reduce.rs`, `tactics/step.rs`, `tactics/positivity.rs`) — Done in Waves E1–E3**:
   - Added O(1) `is_ground` / `unsolved`, `About.free` bitmask shortcuts in `depends_on`/`finds`/`has_free_below`, O(1) `Arena::least_free`, `lacks_import()` retry short-circuit, `rw` `Iff` preload + direct binder traversal (`has_part_at`, `under_binder`, `iff_and_congr`/`iff_or_congr`, `bad_templates`), and `positivity` `SimpleRule` / incremental `can_sum_sign` / `solve_parts`. Cut `rw below binder` **10.6×** and `positivity quotients` **5.2×**.
4. **Bound `let` / `have` context overhead (`dag/elab let-chain with proofs`: slope ~2.12)**:
   - Profiled at `n = 128`, this generates 106,227 arena nodes because `let x_i` is inlined while `have p_i: x_i = x_i := Refl()` creates `n` nested de Bruijn lambda binders, forcing `O(n²)` shifted copies of the `x_k` DAG across `n` depths (inherent to de Bruijn terms without a kernel `Let` node while `crates/k1` stays frozen).

---

## 7. Phased Roadmap & Measured Progress

Each phase is independently verifiable, preserves [the trust base](trust-base.md), and moves the 8-second `heather-k1-bench` scoreboard directly:

### Full Library Progress (`scripts/test --library`, 1,860–1,866 files / ~58,747 declarations / 70 tests)

| Phase / Metric | Baseline (`5fcd8dd7`) | Phase 2 (`654d8eb0`) | Phase 3 (`459bdc4b`) | Phase 4 (Cliff Sweep + Pillar 5) | Change vs Baseline |
| --- | ---: | ---: | ---: | ---: | ---: |
| **Total cold CPU** | **733.62 s** | 632.03 s | 436.66 s | **356.80 s** | **-51.4% (2.06×)** |
| **Cold wall time** | **187.6 s** | 161.4 s | 111.86 s | **91.73 s** | **-51.1% (2.05×)** |
| **Longest import chain** | **~126 s** | 77.35 s | 57.34 s | **34.36 s** | **-72.7% (3.67×)** |
| **Warm check (all hits)** | — | 534 ms | 484 ms | **512 ms** | — |
| `kernel:declarations` | 152.91 s | 160.47 s | 95.13 s | **92.07 s** | **-39.8% (1.66×)** |
| `elaborate` | 113.20 s | 140.89 s | 116.42 s | **86.99 s** | **-23.2% (-25.3% vs P3)** |
| `tactic:ground` | 43.98 s | 48.64 s | 40.39 s | **27.50 s** | **-37.5% (-31.9% vs P3)** |
| `tactic:omega` | 126.91 s | 56.68 s | 50.33 s | **22.97 s** | **-81.9% (5.53×)** |
| `tactic:read` | 18.73 s | — | 16.38 s | **8.82 s** | **-52.9% (2.12×)** |
| `copy for tactics` | 26.98 s | 26.60 s | 0.00 s | **0.00 s** | **-100% (retired)** |
| `export` | 25.23 s | 25.15 s | 16.69 s | **17.14 s** | **-32.1% (1.47×)** |
| `kernel:questions` | 35.58 s | 18.69 s | 15.89 s | **15.62 s** | **-56.1% (2.28×)** |
| `write cache` | 60.85 s | 45.27 s | 14.63 s | **14.61 s** | **-76.0% (4.16×)** |
| `load+later+kernel:imports+compare` | 72.76 s | 42.61 s | 35.79 s | **35.48 s** | **-51.2% (2.05×)** |
| `plan imports` + `index imports` | 26.05 s | 13.61 s | 10.18 s | **10.41 s** | **-60.0% (2.50×)** |
| **Pillar 1 total** | **159.7 s** | **101.5 s** | **60.60 s** | **60.50 s** | **-62.1% (2.64×)** |
| Decls `>= 1,000 ms` (`perf audit`) | — | — | 25 (56.96 s) | **8 (11.60 s)** | **-79.6% vs P3** |
| Slowest single declaration | **40.91 s** | — | 13.72 s | **1.75 s** | **23.4× faster** |
| `target/k1-cache` disk footprint | ~415 MB / ~4,500 files | 379 MB | 360.7 MB / 4,029 files | **369 MB / 4,018 files** | — |

### Roadmap

| Phase | Scope | Measured / Expected `lib/` CPU-s | Key microbenchmarks that turn green |
| --- | --- | ---: | --- |
| **Phase 0 (Done)** | Fast `heather-k1-bench` scaling & cost-per-unit suite (`micro`, `scale`, `projects`) | 733.6 s (baseline) | Establishes 8 s measurement loop & flags every cliff |
| **Phase 1 (Done)** | Intrinsic DAG-safe `omega`/`tactics`/`k1-omega`, unary `ElimNat` guards + `k1-arena::evaluate_nat` + loud `HEATHER_WARN_UNARY`/`HEATHER_DENY_UNARY` tripwire, `variable_cone` relevance slicing + right-to-left `def_eq_dag` | **684.0 s** (`omega` **126.9 s → 54.1 s**, **-72.8 s / 2.35×**; `Automaton::number_of_sign` **38.8 s → 85 ms / 458×**; `growing/right` **7.54 s → 0.91 s / 8.3×**; longest import chain **~126 s → 85.5 s**) | `dag/omega let-chain` (`EXP` slope 7.51 → 0.79), `omega/bv resize unary cliff` (`QUAD` 25 ms/bit → 2.76 ms/bit), `micro/k1-omega shared DAG` (`CLIFF` at 32 → `OK` at 64, slope 0.98), `omega/irrelevant hyps` (`OK`), `omega/after sequential loops` (`OK`); zero `EXP` flags left. |
| **Phase 2 (Waves 2A–2C + unary shortcuts — Done)** | Direct arena-to-wire export & lazy `Signature.ty` (2A); precomputed `SegmentMeta`, single-lock `SymbolTable`, `RegistryView::merge_relocated`, flat CSR `MentionTable` (2B); O(1) cursor `Prefix`, cached `#nat`/`#acc` preludes, deferred `sync_tactics_env` (2C-1); opaque kernel-minted `CheckedEntry` direct cross-arena transfer & `Speller` elision (2C-2); plus `add_step`/`mul_stuck`/`pow2` unary shortcuts in `k1-arena` (`314becc6`) | **632.0 s** cold (**-101.6 s** vs baseline; wall **161.4 s**; longest chain **77.35 s**; warm full `lib/` **534 ms**). Pillar 1 **159.7 s → 101.5 s (1.57×)**; `kernel:questions` **35.6 s → 18.7 s (1.90×)**; all `native::examples::*` & `std::text::utf8` unary warnings cleared | `heather-k1-bench` stdlib startup **0.12 s → 0.08 s**, `imp_ms` across stdlib scale cases **1.8×–3.3×** faster (`12.5–19.4 ms → 4.4–7.9 ms`), `proj/instances-across-modules` warm **40.7 ms → 29.4 ms (1.38×)**. |
| **Phase 3 (Waves 3A–3C — Done)** | **3A (`1ca7723f`)**: retire live `k1::Draft` mirror via `KernelEnv`/`ArenaEnv` + atomic `k1-arena::Arena::add_batch`/`check_batch`. **3B (`79fb3956`)**: optimize `lift.rs` & `bridge.rs`. **3C (`459bdc4b`)**: dense bitsets in `age_pairs_and_brings`, single-pass `WireV2Encoder::encode_def_and_sig`, reused `reads_stamp`, streamed `interface` SHA-256, zero-alloc `Record::asked_strs`, unscoped canonical `asked` lookups | **436.66 s** cold (**-195.4 s / -30.9%** vs Phase 2; **-297.0 s / -40.5%** vs baseline; wall **111.86 s**; longest chain **57.34 s**; warm full `lib/` **484 ms**). `kernel:declarations` **160.5 s → 95.1 s (-40.7%)**, `write cache` **45.3 s → 14.6 s (3.09×)**, `copy for tactics` **26.6 s → 0.0 s (-100%)**, `export` **25.2 s → 16.7 s (-33.6%)** | `ground/struct field updates` **8.5 → 2.5 ms (3.4×)**, `ground/bitvec equalities` **13.0 → 4.6 ms (2.8×)**, `omega/nat literal magnitude` **21.6 → 5.8 ms (3.7×)**, `proj/chain` warm **69.5 → 48.8 ms (1.42×)**, `micro/wire` **55.3 → 72.7 MB/s** |
| **Phase 4 (Cliff Sweep + Pillar 5 Waves E1–E3 — Done)** | **Cliff Sweep (`6f94256e`, `39e4c65b`, `c51828f0`, `1ae0a959`)**: `scripts/perf audit` + `HEATHER_WARN_BURN=1`, capped `fits_goal` trial eliminating silent-`GAS`, unary `ElimNat` guard in `conversion.rs`, O(1) `plainer::settle_names`, shallow-first `ground`, DAG `strip_proofs` + `sound_deep` + distinct bitvec atoms in `omega`. **Pillar 5 Waves E1–E3 (`decc4fb4`, `edf86602`, `600c010c`, `a563f865`)**: zonked `ty_inner`, batched `have`, O(1) `is_ground`/`unsolved`/`About.free`/`least_free`, `Questions::instances` + uniform `Decide` cache, plain `if`, synthesizing-arg fast path, memoized `written_out`, polymorphic `OpCache`, `lacks_import()` retry skip, bottom-up `rw` below binders + `positivity` `SimpleRule`/`solve_parts`, `tactic:read` lazy formatting + trimmed-context instance/Decide memoization, theorem-only `together.rs` helper hiring | **356.80 s** cold (**-79.9 s / -18.3%** vs Phase 3; **-376.8 s / -51.4% / 2.06×** vs baseline; wall **91.73 s**; longest chain **34.36 s / 3.67× vs baseline**; warm **512 ms**; 0 errors). `elaborate` **116.4 s → 87.0 s (-25.3%)**, `tactic:omega` **50.3 s → 23.0 s (-54.4%; 5.53× vs baseline)**, `tactic:ground` **40.4 s → 27.5 s (-31.9%)**, `tactic:read` **16.4 s → 8.8 s (-46.2%)**; decls `>= 1s` **25 (57.0 s) → 8 (11.6 s)**; `SysCall::no_trap_flag` **14.6 s → 73.7 ms (198.6×)**, `Native::Spread::times_words_right` **2.37 s → 42.2 ms (56.1×)**, `Elf::Raw::check_sym_names_u64_iff` **8.31 s → 464.8 ms (17.9×)** | `elab/ifs with mut + word` **98.9 → 8.5 ms (11.6×, OK)**, `tactics/rw below binder` **128.6 → 12.1 ms (10.6×, OK)**, `tactics/positivity quotients` **110.0 → 21.1 ms (5.2×, OK)**, `elab/deep ctx bind_some` **64.3 → 10.5 ms (6.1×, QUAD → OK)**, `dag/rw let-chain` **2.0 → 1.2 ms (SUPERLIN → OK)**, `omega/instance fn hyps` **27.6 → 2.5 ms (11.0×)**, `omega/distinct bitvec atoms` **236.3 → 11.8 ms (20.0×, OK)** |
| **Phase 5A (Pillar 4 — Stage 1)** | Compact safe-Rust stack bytecode VM inside `k1-arena` for closed/word/certificate evaluation, differentially checked by `Arena::doubts` + `bv_decide`/`omega` certificate compaction | **~240–270 s** (attacks the now-#1 **107.7 s** `kernel` budget: `declarations` 92.1 s + `questions` 15.6 s; heavy `x86`, `native`, `utf8`, `bv_decide` proofs **20×–200×** faster) | `kernel/closed bitvec loop` (`3.4 µs/iter` → `<0.03 µs/iter`), `micro/k1-arena unary ElimNat`, `tactics/bv_decide carries` (`kernel 88%`, `4.7 KB/bit` → `<200 B/bit`), and remaining 8 `Aes`/`Gcm` 255-step unary table warnings |
| **Phase 5B (Pillars 1B + 2B)** | Session-global `GlobalId(ModId, LocalId)` + shared read-only `World` (`Arc<CheckedModule>`) + raw slab pack cache; move `k1-tactics` & `k1-omega` off `k1::Expr` onto unified `u32` `TermStore` | **~170–200 s** (eliminates remaining ~60.5 s Pillar 1 copy/cache floor + remaining `export` 17.1 s + tactic `Arc` churn) | `proj/chain` (`plan%+load%+wrt%` → <15%, warm 55 ms → <5 ms), `micro/k1-arena import+export` retired |
| **Phase 5C (Remaining Pillar 5)** | Full SSA `mut`/`if` lowering, compact sorted-array instance `Trie`, demand-driven `ground` struct projection congruence, reusable per-declaration scratch arena | **~30–80 s** cold (~10×–25×), **~8–20 s** wall on 4–8 cores (>100×–1000× on worst cliffs) | `elab/ifs with mut + word` (`66.5 → <30 µs/if`), `lib/` elab floor (`1.48 ms/decl` → `<200 µs/decl`) |
| **Phase 6 (Pillar 4 — Stage 2)** | Formalize and prove the bytecode compiler + VM in Heather (`lib/k1/vm/`), compile via `lib/native` to a verified native evaluator | Same speed, **smaller TCB** | Closes the trust-base loop from [trust-base.md](trust-base.md) |

---

## 8. Broad Narrow-Part Measurement Sweep & Prioritization (2026-12-31, `master`)

Captured on `master` after merging Phase 4 (`45d42694`), landing all five CI fixes (`b80ecba1`..`77cb81b1`, including `Simp` DAG context compaction in `k1-tactics`), adding 9 coarse `elab:*` sub-phase trace probes (`lift`, `instances`, `loops`, `decreases`, `inductive`, `finish`, `retry_forward`, `retry_certain`, `retry_kept`), and expanding `heather-k1-bench` to **21 pure-Rust microbenchmarks, 36 narrow-part end-to-end scaling benchmarks, and 6 multi-module project benchmarks** (`--limit 250`).

### 8.1 Full-Library Phase Breakdown (`lib/`, 1,863 files, 59,134 decls + 70 tests, clean cold)

*Note: `origin/master` commit `5c053af0` added 5,061 lines to `lib/native/elf/{parse,sound_deep}.hthr` (`native::elf::sound_deep` alone is now 11.38 s, #1 slowest module), so total cold CPU is **393.53 s** non-wait (**390.42 s** module CPU, **100.30 s** wall, **36.06 s** longest import chain, **598.8 ms** warm across 1,862 cache hits — `0.44 s` `read receipts` + `0.43 s` `read files` — and **374 MB / 4,025 files** in `target/k1-cache`, **0 errors**).*

| Narrow Phase | Own CPU-s | Share | Total CPU-s | Calls | `µs/call` | Top-10 mod share | Top hotspot modules |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `kernel:declarations` | **97.52 s** | 24.8% | 97.52 s | 59,219 | 1,646.7 | 25.6% | `native::examples::optimized` (3.18 s), `elf_parse` (3.11 s), `recipe_right` (2.98 s) |
| `elaborate` (core expr + proof body)* | **95.59 s** | 24.3% | 322.20 s | 65,074 | 1,468.9 | ~19.5% | `native::elf::sound_deep` (4.11 s), `Map0F` (1.46 s), `Started` (1.21 s) |
| `tactic:ground` | **31.29 s** | 8.0% | 31.48 s | 5,353 | 5,845.6 | **56.5%** | `x86::Proofs::Encode::Sound` (3.41 s), `operations_drawn` (2.37 s), `Complete` (2.29 s) |
| `tactic:omega` | **28.65 s** | 7.3% | 29.46 s | 14,325 | 1,999.7 | 36.4% | `native::elf::sound_deep` (4.87 s), `std::cost::lower_bound` (0.89 s), `elf::parse` (0.71 s) |
| `kernel:questions` | **18.27 s** | 4.6% | 18.27 s | 129,670 | 140.9 | **41.2%** | `native::optimize::standard` (3.53 s), `Insn::Elements` (0.61 s), `sound_deep` (0.60 s) |
| `kernel:imports` | **17.59 s** | 4.5% | 17.59 s | 2,732,148 | 6.4 | 5.2% (flat) | `native::cli::runner` (0.11 s), `native::whole` (0.10 s), `compose` (0.10 s) |
| `write cache` | **14.55 s** | 3.7% | 14.55 s | 1,863 | 7,810.7 | 5.9% (flat) | `native::elf::sound_deep` (0.13 s), `recipe_right` (0.13 s), `native::cli` (0.10 s) |
| `load imports` (+`later`) | **14.30 s** | 3.6% | 32.10 s | 68,861 | 207.7 | 4.8% (flat) | `native::cli::runner` (0.09 s), `compose` (0.08 s), `optimized` (0.07 s) |
| `other` (module setup/teardown) | **11.65 s** | 3.0% | — | 3,789 | 3,074.0 | 11.4% | `main` (0.47 s), `native::optimize::standard` (0.24 s), `sound_deep` (0.14 s) |
| **`elab:lift`** (`lift.rs`) | **10.84 s** | **2.8%** | 10.84 s | 25,238 | **429.6** | 33.6% | `native::examples::lanes` (0.61 s), `examples::loops` (0.55 s), `native::cli` (0.36 s) |
| `tactic:read` | **9.23 s** | 2.3% | 9.37 s | 473 | **19,510.4** | **62.4%** | `native::cli` (1.31 s), `examples::plain_loops` (1.26 s), `lanes` (0.55 s) |
| `export` (`bridge.rs` net of `lift`) | **6.97 s** | 1.8% | 17.82 s | 56,045 | 124.4 | 17.7% | `native::elf::sound_deep` (0.27 s), `recipe_right` (0.17 s), `standard` (0.16 s) |
| `plan imports` | **5.39 s** | 1.4% | 5.39 s | 1,863 | 2,892.2 | 4.1% (flat) | flat across deep import DAGs |
| `tactic:linarith` | **4.57 s** | 1.2% | 5.12 s | 1,753 | 2,609.6 | 41.7% | `std::float::round::real` (0.25 s), `analysis::functions::pi` (0.23 s), `float::eft` (0.22 s) |
| `elab:instances` | **3.97 s** | 1.0% | 4.12 s | 254,937 | **15.6** | 33.3% | `std::memory::table` (0.31 s), `sound_deep` (0.22 s), `object::reloc` (0.20 s) |
| `index imports` | **3.36 s** | 0.9% | 3.36 s | 1,863 | 1,802.9 | 4.2% (flat) | flat across all modules |
| `tactic:rule` | **3.23 s** | 0.8% | 6.81 s | 208 | **15,517.7** | **100.0%** | `native::optimize::standard` (3.18 s), `examples::rules` (0.05 s) |
| `tactic:bv_decide` | **2.79 s** | 0.7% | 2.86 s | 734 | 3,794.8 | **66.8%** | `recipe_right` (0.47 s), `machine::facts` (0.30 s), `machine::ones` (0.25 s) |
| `tactic:ring` | **2.26 s** | 0.6% | 2.36 s | 1,147 | 1,970.2 | 55.3% | `std::linear::determinant` (0.49 s), `algebra::hurwitz` (0.15 s), `sin_cos` (0.12 s) |
| `tactic:rw` | **1.93 s** | 0.5% | 2.19 s | 1,415 | 1,361.7 | 35.4% | `std::linear::determinant` (0.13 s), `heap::right` (0.10 s), `heap::away` (0.07 s) |
| `parse` | **1.62 s** | 0.4% | 1.62 s | 1,863 | 868.2 | 7.6% | 28.8 MB total |
| `elab:loops` | **1.44 s** | 0.4% | 5.71 s | 441 | 3,266.6 | 44.8% | `std::text::edit_row` (0.09 s), `lower_bound` (0.08 s), `examples::loops` (0.08 s) |
| `compare imports` | **1.21 s** | 0.3% | 1.21 s | 1,925 | 631.1 | 12.9% | `native::examples::optimized` (0.06 s) |
| `tactic:positivity` | **1.09 s** | 0.3% | 1.14 s | 362 | 3,009.0 | **80.8%** | `analysis::functions::log` (0.26 s), `sqrt` (0.23 s), `derivative` (0.10 s) |
| `elab:decreases` | **1.06 s** | 0.3% | 2.03 s | 310 | 3,430.3 | **62.4%** | `std::cost::merge_sort` (0.16 s), `syntax::count_right` (0.08 s), `world::write` (0.08 s) |
| `elab:inductive` | **0.62 s** | 0.2% | 0.98 s | 3,356 | 185.2 | 11.6% | `store::rows` (0.01 s), `x86::Machine::Accept` (0.01 s) |
| `elab:retry_forward` / `certain` / `kept` | **0.69 s** | 0.2% | 4.41 s | 368+ | — | 48–64% | `Started` (0.08 s), `MemchrAvx` (0.03 s) |
| `write receipts` / `read cache` / `read receipts` | **0.93 s** | 0.2% | 0.93 s | 5,589 | — | — | cold cache metadata |
| `read files` | **0.44 s** | 0.1% | 0.44 s | 1 | — | — | 1,863 `.hthr` files (dominates warm check alongside `read receipts`) |
| `elab:finish` (generalize + zonk + settled) | **0.31 s** | 0.1% | 0.31 s | 58,166 | **5.4** | 14.5% | negligible |
| `tactic:decide` + `tactic:abel` | **0.08 s** | 0.0% | 0.12 s | 18+ | — | 100% | `std::cost::processor::choices` (0.04 s) |

*\*A temporary `cases_at` probe measured `44.50 s` inside `match` arms vs `51.09 s` outside `match` arms; because `elab/match exhaustiveness` proved pattern-matrix compilation itself takes only `8.6 µs/ctor` (slope `0.94`), almost all of that `44.50 s` is ordinary proof-body elaboration inside `match` arms rather than pattern compilation.*

**By library directory:** `native` **180.05 s (45.8%, 8.68 ms/decl)** (`native::machine` 50.6 s, `native::examples` 35.5 s, `native::owning` 34.5 s, `native::elf` 17.5 s in 5 mods, `native::optimize` 16.3 s), `std` **100.01 s (25.4%, 3.99 ms/decl)** (`std::memory` 20.9 s, `std::text` 13.7 s, `std::data` 13.0 s, `std::cost` 10.8 s), `x86` **97.57 s (24.8%, 5.38 ms/decl)** (`x86::Proofs` 48.3 s, `x86::Thread` 31.2 s), `heather` **12.09 s (3.1%, 31.49 ms/decl — highest per-decl cost)**, `k1` **0.66 s (0.2%, 0.90 ms/decl)**.

### 8.2 Expanded Narrow-Part Microbenchmark Breadth Matrix (`heather-k1-bench --limit 250`)

#### Pure-Rust Subsystem Microbenchmarks (21 cases, zero stdlib startup)

| Subsystem / Benchmark | `max_n` | Time | `µs/unit` | `B/unit` | `MB/s` | Slope | Flags |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `micro/k1-store segment encode+open` | 1600 | 166.0 µs | **0.10** | 132 | **1,213.3** | 0.99 | OK |
| `micro/k1-arena wire_v2 encode+remap` | 1600 | 260.7 µs | **0.16** | 100 | **585.2** | 1.01 | OK |
| `micro/k1-arena Arena::copy` | 1600 | 15.0 µs | **0.01** | — | — | — | OK |
| `micro/k1-arena checkpoint+rewind` | 1600 | 477 ns | **0.00** | — | — | — | OK (true O(1)) |
| `micro/k1-arena check large proof` | 256 | 56.5 µs | **0.22** | — | — | 0.94 | OK |
| `micro/k1-arena import+export` | 1600 | 410.7 µs | **0.26** | — | — | 1.00 | OK |
| `micro/k1-arena checked export+import` | 1600 | 433.2 µs | **0.27** | — | — | 1.01 | OK |
| `micro/k1-arena def_eq delta chain` | 256 | 110.7 µs | **0.43** | — | — | 0.96 | OK |
| `micro/k1-arena fact transfer` | 1600 | 721.0 µs | **0.45** | — | — | 1.19 | OK |
| `micro/wire encode+remap+decode` | 1600 | 1.2 ms | **0.76** | 39 | 48.7 | 1.09 | OK |
| `micro/k1-arena decode+check` | 1600 | 2.1 ms | **1.31** | 39 | 28.4 | 1.05 | OK |
| `micro/syntax-v2 parse` | 800 | 1.2 ms | **1.45** | 63 | **41.2** | 1.02 | OK |
| `micro/k1-arena closed Nat add` | 16384 | 1.8 µs | **0.00** | — | — | — | OK |
| `micro/k1-arena unary ElimNat` | 4096 | 6.8 ms | **1.65** | — | — | 1.18 | **HIGH_US** |
| `micro/k1-arena List::rec spine` | 256 | 433.6 µs | **1.69** | — | — | 0.96 | OK |
| `micro/k1-arena struct proj+eta` | 64 | 112.1 µs | **1.75** | — | — | 0.93 | OK |
| `micro/k1-arena def_eq open DAG` | 64 | 156.7 µs | **2.45** | — | — | 0.97 | OK ($2^{64}$ tree paths!) |
| `micro/k1-tactics Simp rw chain` | 64 | 1.2 ms | **18.41** | — | — | 1.03 | OK |
| `micro/k1-omega shared DAG` | 64 | 1.6 ms | **25.48** | 689 | 25.8 | 0.98 | OK |
| `micro/k1-omega linear chain` | 32 | 986.2 µs | **30.82** | **1,469** | 45.5 | 1.10 | **CLIFF** (`n=64: Fuel`) |
| `micro/k1-tactics Simp grind paths` | 24 | 1.2 ms | **48.31** | — | — | 1.21 | OK (`grind.rs` caps at 32 nodes) |

#### End-to-End Narrow-Part Scaling Cases (36 cases, stdlib load 0.07 s)

| Case | `max_n` | Work | `µs/n` | `steps/n` | `B/n` | Top phase | Slope | Flags |
| --- | ---: | ---: | ---: | ---: | ---: | --- | ---: | --- |
| `elab/decreases wf recursion` | 16 | **328.4 ms** | **20,526.7** | **106,244** | **13,328** | elab 90% | **1.79** | **HIGH_US** (near-QUAD) |
| `tactics/bv_decide carries` | 64 | **206.9 ms** | **3,232.6** | **104,185** | **4,702** | kernel 85% | 1.43 | **HIGH_US, HIGH_B** |
| `elab/while loop state` | 16 | **50.2 ms** | **3,135.2** | **20,423** | **3,755** | elab 58% | 0.36 | **HIGH_US** |
| `tactics/omega div+mod` | 16 | **35.4 ms** | **2,214.4** | **15,580** | **10,617** | tactic 63% | 1.13 | **CLIFF** (`n=32: fuel`), **HIGH_US** |
| `omega/distinct bitvec atoms` | 12 | 15.6 ms | 1,298.4 | 4,790 | 1,237 | tactic 61% | 1.05 | OK |
| `omega/bv resize unary cliff` | 20 | 24.3 ms | 1,213.0 | 22,536 | 3,642 | kernel 54% | 0.50 | **HIGH_US** |
| `omega/after sequential loops` | 16 | 13.5 ms | 846.3 | 11,708 | 2,911 | elab 81% | 0.59 | OK |
| `tactics/positivity quotients` | 32 | 23.6 ms | 738.4 | 7,604 | 349 | tactic 85% | 0.57 | OK |
| `tactics/bv_decide bitwise` | 64 | 46.8 ms | 730.9 | 25,777 | **2,433** | kernel 75% | 1.04 | **HIGH_B** |
| `tactics/linarith chain` | 32 | 16.1 ms | 501.7 | 7,861 | 787 | tactic 67% | 1.21 | OK |
| `tactics/rw below binder` | 32 | 14.3 ms | 446.6 | 4,823 | 410 | elab 96% | 0.72 | OK |
| `dag/omega let-chain` | 20 | 7.4 ms | 367.7 | 1,964 | 592 | elab 62% | 0.17 | OK |
| `tactics/decide closed` | 64 | 13.7 ms | 214.4 | 2,007 | 342 | elab 83% | 0.29 | OK |
| `ground/small fn bitvec eq` | 8 | 1.6 ms | 204.8 | 1,408 | 1,352 | elab 75% | 0.33 | OK |
| `tactics/rw flat chain` | 64 | 11.1 ms | **173.9** | 1,258 | 153 | tactic 94% | **1.56** | **SUPERLIN** (9.4× bare `Simp::rw`!) |
| `tactics/simp rules` | 64 | 9.9 ms | **154.1** | 912 | 53 | tactic 95% | **1.81** | **QUAD** |
| `dag/elab let-chain with proofs` | 128 | 18.9 ms | 147.7 | 1,586 | 1,265 | kernel 48% | **2.19** | **QUAD** (de Bruijn binders) |
| `tactics/ring polynomials` | 32 | 4.2 ms | 132.8 | 7,135 | 299 | tactic 74% | 0.27 | OK |
| `kernel/bitvec arith+bitwise` | 128 | 15.3 ms | 119.3 | 878 | 147 | elab 75% | 0.58 | OK |
| `omega/irrelevant hyps` | 60 | 7.1 ms | 119.2 | 878 | 264 | elab 79% | 0.15 | OK |
| `elab/operator dispatch` | 128 | 13.4 ms | 104.7 | 557 | 80 | elab 91% | 0.42 | OK |
| `elab/deep ctx bind_some` | 128 | 11.3 ms | 88.0 | 966 | 97 | elab 91% | 0.71 | OK |
| `ground/bitvec equalities` | 60 | 5.3 ms | 87.9 | 737 | 307 | tactic 48% | 0.46 | OK |
| `elab/ifs with mut + word` | 128 | 10.7 ms | 83.7 | 553 | 170 | elab 81% | 0.55 | OK |
| `elab/method chain with implicits` | 128 | 9.5 ms | 73.8 | 1,314 | 28 | elab 94% | 1.00 | OK |
| `tactics/grind congruence` | 24 | 1.4 ms | 59.3 | 510 | 172 | tactic 85% | 1.18 | OK (`grind.rs` caps at 32 nodes) |
| `ground/struct field updates` | 64 | 3.5 ms | 54.8 | 354 | 363 | elab 53% | 0.28 | OK |
| `omega/instance fn hyps` | 60 | 2.8 ms | 47.3 | 226 | 319 | elab 67% | 0.50 | OK |
| `kernel/nat div+mod` | 128 | 5.4 ms | 42.1 | 169 | 172 | elab 93% | **1.42** | **SUPERLIN** |
| `tactics/omega case splits` | 60 | 2.5 ms | 40.9 | 316 | 136 | elab 60% | 0.57 | OK |
| `dag/rw let-chain` | 48 | 1.8 ms | 37.5 | 516 | 117 | elab 92% | **1.39** | **SUPERLIN** |
| `elab/conversion unary elimnat` | 24 | 681.5 µs | 28.4 | 31 | 150 | elab 88% | -0.07 | OK |
| `elab/instances of one class` | 320 | 8.8 ms | 27.6 | 172 | 107 | elab 68% | 0.81 | OK |
| `kernel/deep struct proj chain` | 64 | 877.1 µs | 13.7 | 77 | 92 | elab 71% | 0.96 | OK |
| `elab/plain defs` | 800 | 9.1 ms | 11.4 | 33 | 39 | elab 76% | 1.00 | OK |
| `kernel/inductive list rec` | 256 | 2.3 ms | 9.1 | 122 | 15 | elab 79% | 0.69 | OK |
| `elab/match exhaustiveness` | 128 | 1.1 ms | 8.6 | 86 | 23 | elab 72% | 0.94 | OK |
| `elab/struct with update` | 64 | 377.7 µs | 5.9 | 42 | 45 | elab 71% | 0.79 | OK |
| `elab/have chain` | 128 | 445.5 µs | 3.5 | 45 | 45 | elab 70% | 0.99 | OK |
| `kernel/closed bitvec loop` | 16384 | 58.0 ms | **3.5** | 95 | 0 | kernel 94% | 0.94 | OK |
| `omega/nat literal magnitude` | 16384 | 5.1 ms | 0.3 | 2 | 1 | elab 52% | 0.01 | OK |

#### Multi-Module Project Benchmarks (6 cases)

| Project | `max_M` | Cold | Warm | Root edit | `plan%` | `load%` | `wrt%` | `KB/M` | Slope | Flags |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `proj/chain` | 128 | 165.8 ms | 57.2 ms | 85.1 ms | 15.7% | 19.4% | **31.7%** | 3.9 | 1.23 | OK |
| `proj/fan-in` | 128 | 49.0 ms | 20.6 ms | 29.8 ms | 5.3% | 3.3% | **41.6%** | 2.3 | 0.95 | OK |
| `proj/instances-across-modules` | 64 | 90.6 ms | 26.2 ms | 42.5 ms | 11.1% | 9.7% | **37.7%** | 3.0 | 1.08 | OK |
| `proj/tactic-in-leaf` | 64 | 72.4 ms | 22.5 ms | 33.0 ms | 12.0% | 12.9% | **31.5%** | 3.6 | 1.04 | OK |
| `proj/fan-out-unchanged` | 128 | 43.1 ms | 19.4 ms | 26.6 ms | 5.5% | 3.3% | **43.7%** | 2.3 | 0.89 | OK |
| `proj/wide-decls` | 32 | 19.5 ms | 7.6 ms | 8.6 ms | 2.2% | 1.1% | **26.8%** | 6.5 | 0.85 | OK |

### 8.3 Ranked Priority List of Next Highest-Value Targets

Cross-referencing the full-library phase profile with all 63 narrow-part benchmarks reveals **ten sharp, concrete targets** (including several newly exposed bottlenecks):

| Rank | Target | Measured Evidence | Why It Matters & Next Action |
| ---: | --- | --- | --- |
| **1** | **Safe-Rust Bytecode VM in `k1-arena` + `bv_decide` certificate compaction** | **115.8 s (29.4%)** #1 bucket (`kernel:declarations` 97.5 s + `kernel:questions` 18.3 s; 1,022 kernel-dominated decls = 63.7 s); `kernel/closed bitvec loop` **3.5 µs/iter** (`94% kernel`), `bv_decide carries` **207 ms / 4.7 KB/bit / 85% kernel**, 8 `Aes`/`Gcm` unary warnings | Largest remaining macro bucket; flat stack VM (`Arena::doubts` differentially verified) speeds up closed word/LRAT/native-compiler checks 50×–200×. |
| **2** | **Shared `World` Slab (`GlobalId`) + Packed Cache/Receipts** | **57.3 s (14.6%)** flat tax (`kernel:imports` 17.6 s + `write cache` 14.6 s + `load imports` 14.3 s + `plan+index` 8.8 s); `proj/*` spends **27–44%** in `write cache` even though raw `k1-store` runs at **1,213 MB/s** (`0.10 µs/decl`) and `wire_v2` at **585 MB/s** (`0.16 µs/decl`); warm check is **599 ms** (`read receipts` 440 ms + `read files` 430 ms); cache **374 MB / 4,025 files** | Eliminates 2.73M cross-module declaration copies and 4,025 per-module cache/receipt files; cuts cold plumbing 10×+ and warm checks **599 ms → ~50 ms**. |
| **3** | **Clear the 79 Silent Elaborator `[NEAR-GAS!]` Cliffs** | `scripts/perf audit` flags **79 decls `>= 2M` elab steps = 33.25 s** (10+ hitting **10.0M–15.0M** steps with only `4–92 ms` kernel time: `Pattern::looks_alike` 1.41 s, `Spread::half_right` 744 ms, `Aes::cipher_by` 741 ms, `Started::begins_empty` 737 ms, `Bytewise::loaded` 725 ms, `Spread::lies_in` 798 ms, `Sees::copied` 957 ms, `Spread::halves_right` 865 ms, `Native::both_slots` 845 ms) | **Highest-ROI quick win:** 10–25 s recoverable with targeted `scripts/perf why` fixes on a handful of unifying/conversion fuel-burn patterns. |
| **4** | **`tactic:ground` Non-Step Rust Loop & Demand-Driven Projection Congruence** | **31.3 s (8.0%)**, `56.5%` in top 10 modules; `#1` slowest decl in entire repo is `Native::Owning::Outline::step_right` (**2.21 s**, `kern 3.5 ms`, **2.1 µs/step non-step Rust loop**); `x86::Proofs::Encode::Sound` **3.41 s**, `Encode::Complete` **2.29 s** | High concentration + fast ROI: inspect `ground.rs`'s non-step Rust loop (`Outline::step_right`) and replace eager struct saturation with demand-driven field projection congruence. |
| **5** | **`tactic:omega` Remaining Hotspots & `div`/`mod` / Farkas Compaction** | **28.7 s (7.3%)** (`native::elf::sound_deep` **4.87 s** alone!); `tactics/omega div+mod` hits **`CLIFF` at `n=32`** (`10.6 KB/term`), `micro/k1-omega linear chain` hits **`CLIFF` at `n=64`** (`1.47 KB/bound`) | Compact Farkas reflection certificates + iterative `lower.rs` + shared `div`/`mod` quotient bounds remove both cliffs and shrink `sound_deep` proof size. |
| **6** | **`elab:lift` (`crates/elab-v2-arena/src/lift.rs`) — Newly Exposed!** | **10.84 s (2.8%, 60.9% of all `export`!)** across `25,238` calls (`430 µs/call`, vs only `6.97 s` for actual `bridge.rs::export`!); top modules `native::examples::lanes` (0.61 s), `loops` (0.55 s), `native::cli` (0.36 s) | Brand-new finding from sub-phase probes: cache proof-free subtrees (`has_proof` bit) and avoid repeated full-term walks / type re-inference in `lift.rs`. |
| **7** | **Core Elaborator Floor + `decreases` & `while` Narrow Cliffs** | **95.6 s (24.3%)** core `elaborate` (`1.62 ms/decl` vs `11.4 µs/decl` plain defs); `elab/decreases wf recursion` = **328 ms at `n=16` (`20.5 ms/arm`, `13.3 KB/arm`, slope `1.79`)**; `elab/while loop state` = **50.2 ms at `n=16` (`3.1 ms/var`, `3.8 KB/var`)**; `kernel/nat div+mod` is `93% elab` (`slope 1.42`) | Fix the quadratic `decreases` branch explosion and `while` packed-state cost, and add inner `elaborate` sub-probes (`conversion` / `unify` / `call`) to attack the `1.62 ms/decl` floor. |
| **8** | **Retire `k1::Expr` Tactic Wrapper (`rw`/`simp`/`grind`)** | Bare `micro/k1-tactics Simp rw chain` = **18.4 µs/step (slope `1.03`)**, whereas end-to-end `tactics/rw flat chain` = **173.9 µs/step (slope `1.56`, 9.4× slower!)**; `tactics/simp rules` = **slope `1.81 QUAD`**; `Simp::grind` (`grind.rs:56,94`) is linear up to `n=24` (`48.3 µs/eq`, slope `1.21`) but hard-caps BFS at 32 nodes | Unify `k1-tactics` directly onto `TermStore` (removing the 9.4× elaborator wrapper + `6.97 s` `bridge.rs::export`) and make `Simp::grind`'s BFS limit configurable/higher if needed. |
| **9** | **`tactic:read` (`9.23 s`) & `tactic:rule` (`3.23 s` own / `6.81 s` total)** | `tactic:read` averages **19.5 ms/call** (`62.4%` in top 10 modules); `tactic:rule` is **100% in `native::optimize::standard`** (`3.18 s` own + `3.53 s` `kernel:questions` = `6.7 s`!) | Focused optimization of `native::optimize::standard`'s rule-verification loop and remaining `read` checks. |
| **10** | **Untraced `other` Module Job Overhead (`11.65 s`, ~6 ms/module)** | **11.65 s (3.0%)** across 1,863 modules outside all named phases (`10.84 s` inside module jobs + `0.47 s` main + `0.34 s` proofs) | Profile/instrument `Module` construction, drop/deallocation, and declaration loop boilerplate to recover ~5–10 s of flat tax. |

---

## 9. Phase 5 Results (`#3`, `#1`, `#2`, `#8` on `perf/near-gas-and-vm`)

Executed in the approved order `#3 -> #1 -> #2 -> #8` against the `9ced6fcd` (`master`) baseline, keeping `crates/k1` untouched and verifying soundness at every milestone.

### 9.1 Full-Library Cold & Warm Progression (`scripts/test --library`, 1,872 files / 59,602 decls + 70 tests)

| Milestone | Commit | Cold Wall | Worker CPU | Audit CPU (non-wait) | Warm (median) | Cache Files | Key Delta |
| --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| Baseline (`master`, 1,863 files) | `9ced6fcd` | 100.31 s | 390.85 s | 393.53 s | 598.8 ms | 4,025 (374 MB) | Starting point |
| `#3` NEAR-GAS cliffs + `#1` Bytecode VM | `60ac3515`, `a8b6ec3e`, `5e93809f`, `83b03d9c` | 94.67 s | 367.97 s | — | 523.0 ms | 4,025 | `kernel:declarations` **97.52 -> 86.08 s**, `elaborate` **95.59 -> 82.85 s**, `kernel/closed bitvec loop` **58.0 -> 22.6 ms (2.57×)** |
| `#2` Wave A1+A2: Packed receipts + 2-tier packed segment store (`heather gc`) | `23744396`, `9d118338` | 90.55 s | 350.84 s | — | 414.0 ms | **28** (367 MB) | **143× fewer cache files**, warm **-31%**, `write/read receipts` **0.76 -> 0.42 s** |
| `#2` Wave B1+B2: Lazy catalog/trie, flat `InternTable`, `O(1)` `Prefix::occupied`, `CanonNode`, shared `CachedCalling` | `fa78392b`, `4a18fa06` | 91.12 s | 353.00 s | — | 405.5 ms | 28 | `index imports` **3.36 -> 2.12 s**, `export` **6.97 -> 6.11 s**, `Arena::copy` **15.0 -> 9.1 µs**, `checkpoint+rewind` **477 -> 266 ns** |
| `#8` (`#8a`+`#8b`+`#8c`): Native `Local` tactics, arena-generic `k1-omega`, zero-`k1::Expr` `QuestionPool` `ask.rs` | `d6d3475c`, `947ed8c2`, `4c010ffd` | **87.51 s** | **339.42 s** (`338.95 s` mods) | **341.07 s** | **407.8 ms** (398.2 ms best) | **28** (367 MB) | **`-51.4 s` (`-13.2%`) worker CPU & `-12.80 s` (`-12.8%`) wall vs `master`** despite `+9` files / `+468` decls; `tactic:omega` **28.65 -> 16.70 s (`-41.7%`)**, `tactic:ground` **31.29 -> 26.58 s (`-15.1%`)**, `kernel:questions` **18.27 -> 16.22 s (`-11.2%`)**, `tactic:rule` **3.23 -> 2.62 s (`-18.9%`)** |

### 9.2 Key Phase, Declaration, and Microbenchmark Wins (`9ced6fcd` -> `4c010ffd`)

- **Silent elab fuel-burn cliffs (`>= 2M` steps)**: **79 decls (33.25 s) -> 65 decls (23.48 s)** (`-9.77 s` / `-29.4%`); decls `>= 1,000 ms` **11 -> 7 (11.46 s)**; `native::optimize::standard` **16.3 s -> 8.60 s (1.90×)** (`other` drop cost **538 -> 90–100 ms**, 5.4×); `Elf::Raw::eq_bytes_take8_at` (`native::elf::sound_deep`) **731.9 -> 229.0 ms (3.20×)** (`tactic:omega` `687.3 -> 187.7 ms`, `tactic:import` `61.0 -> 0.0 ms`, `omega:domains` `59.4 -> 8.0 ms`).
- **63-benchmark breadth scoreboard (`heather-k1-bench --suite micro,scale,projects --table --limit 250`)**:
  - `kernel/closed bitvec loop` (`n=16384`): **58.0 ms (`3.5 µs/n`, `95 steps/n`) -> 22.6 ms (`1.4 µs/n`, `30 steps/n`) — 2.57× faster**
  - `micro/k1-omega shared DAG` (`n=64`): **1.6 ms (`25.48 µs/u`) -> 693.0 µs (`10.83 µs/u`, slope `0.99`) — 2.35× faster**
  - `tactics/rw flat chain` (`n=64`): **11.1 ms (`173.9 µs/n`, `SUPERLIN`) -> 5.0 ms (`78.2 µs/n`, `OK`) — 2.22× faster**
  - `tactics/simp rules` (`n=64`): **9.9 ms (`154.1 µs/n`, `QUAD`) -> 3.7 ms (`58.3 µs/n`, `SUPERLIN`) — 2.68× faster**
  - `omega/distinct bitvec atoms` (`n=12`): **15.6 ms -> 10.6 ms (`-32%`)**; `tactics/omega div+mod` (`n=16`): **35.4 ms -> 25.2 ms (`-29%`)**
  - `micro/k1-arena checked export+import` (`n=1600`): **433.2 -> 292.2 µs (1.48×)**; `Arena::copy`: **15.0 -> 9.1 µs (1.65×)**; `checkpoint+rewind`: **477 -> 266 ns (1.79×)**; `fact transfer`: **721.0 -> 548.1 µs (1.32×)**; `def_eq delta chain`: **110.7 -> 73.7 µs (1.50×)**
  - `proj/chain` root edit: **85.1 -> 60.9 ms (`-28%`, `wrt%` `31.7% -> 21.3%`)**; `proj/fan-out-unchanged` `wrt%`: **43.7% -> 23.0%**; `proj/fan-in` `wrt%`: **41.6% -> 25.6%**.

### 9.3 Remaining Highest-Value Targets (Post-Phase 5 Audit of `341.07 s` CPU)

1. **`kernel:declarations` (`85.66 s` / 25.1%)**: 710 kernel-dominated decls = `52.69 s` (`Native::bytes_sum` 1.90 s / 50M steps, `compare_recipe_right` 1.70 s / 47M steps, `from_start_is` 1.32 s, `turned_compare` 1.31 s). Next wins: open-term / under-binder VM compilation, `bv_decide` certificate compaction (`bv_decide carries` 226 ms / 4.7 KB/bit), and specializing `compare`/`bytes_sum` hot loops.
2. **Core `elaborate` (`79.92 s` / 23.4%) + `elab:lift` (`9.05 s`)**: 65 remaining `[NEAR-GAS!]` decls (`23.48 s`, led by `Native::product64` 17.9M / 1.09 s, `begins_system_below` 16.9M, `Aes::cipher_by` 11.5M) plus `elab/decreases wf recursion` (`302.7 ms`, `QUAD`) and `elab/while loop state` (`38.8 ms`).
3. **`tactic:ground` (`26.58 s` / 7.8%)**: #1 slowest declaration in the entire repo is `Native::Owning::Outline::step_right` (**2.25 s**, `kern 4.3 ms`, `2.1 µs/step` non-step Rust loop); `x86::Proofs::Encode::Sound` (`2.81 s`) and `Complete` (`2.07 s`).
4. **Cross-module shared `World` (`kernel:imports` `19.04 s` + `write cache` `15.38 s` + `load imports` `13.70 s` + `plan imports` `6.63 s` = `54.75 s` / 16.1%)**: true shared read-only `World` (`GlobalId(ModId, LocalId)`) to eliminate the remaining 2.74M per-module declaration imports and warm `read files` floor (`407.8 ms`).
5. **`tactic:omega` (`16.70 s` / 4.9%) & `kernel:questions` (`16.22 s` / 4.8%)**: `tactics/omega div+mod` (`CLIFF` at `n=32`) and `micro/k1-omega linear chain` (`CLIFF` at `n=64`) Farkas compaction, plus `native::optimize::standard`'s `tactic:rule` + `kernel:questions` loop (`3.37 s` questions + `2.62 s` rule).

---

## 10. Path to 100×–1000×: Four-Pillar Data-Design Architecture (Waves A–D)

After merging Phase 5 onto `master` (`1ab363b1`, `1,877` files / `59,821` decls + `70` tests, ~29 MB source), clean cold checking takes **`372.52 s` worker CPU (`96.34 s` wall, `37.55 s` longest import chain, `~408 ms` warm)** while parsing the entire repository takes **`1.49 CPU-s`** (250× faster).

### 10.1 Amdahl's Law Split (`master` `1ab363b1`)

Because the remaining `~376 CPU-s` is split nearly evenly across four ~20–30% pillars, **100× overall (`~3–6 CPU-s` cold, `~1–2 s` wall, `~15–30 ms` warm) requires 50×–200× data-design shifts in all four pillars**:

| Pillar | Current CPU (`master`) | Share | Measured Bottleneck Physics | Target CPU |
| --- | ---: | ---: | --- | ---: |
| **1. Kernel** (`declarations` 94.92s + `questions` 17.41s) | **112.33 s** | 30.2% | **2.21B kernel steps @ `46.1 ns/step`**; 78.6% in top 2,000 decls; top decls (`bytes_sum` 50M / 1.90s, `compare_recipe_right` 47M / 1.70s, `from_start_is` 33M / 1.32s, `turned_compare` 31M / 1.31s, `Utf8::write_read` 25.5M / 0.75s) are `bv_decide` dense bit-word LRAT (`O(vars)` per hint); closed reflection (`pass_ok` 17M / 751ms) pays `44 ns/step` interpreter dispatch; giant syntax proofs (`push_twice::native` 4M / 726ms) pay **`182 ns/step`** | **~0.5–1.5 s** (75–200×) |
| **2. Elaborator** (`elaborate` 90.40s + `lift` 9.71s + `instances` 3.83s + `retry`/`loops`/`decreases`/`inductive`/`finish` 6.30s) | **110.24 s** | 29.6% | **1.41B elab steps @ `120.2 ns/step`**; copy-on-substitute tree-walking evaluator (`solve/reduce.rs`) re-interns nodes on every beta step; 65 `[NEAR-GAS!]` decls (`23.5s`); `elab:lift` (`9.71s`) re-walks proof-free subtrees; `decreases` (`303ms`, `QUAD` slope `1.93`); `dag/elab let-chain` (`QUAD` slope `2.01` from de Bruijn index shifting); `p50` floor `0.40ms` vs `10.1 µs` plain defs | **~1.0–2.0 s** (55–110×) |
| **3. Cross-Module & Cache** (`kernel:imports` 20.50s + `write cache` 16.70s + `load` 14.82s + `other` 11.87s + `plan` 7.23s + `export` 6.78s + `index` 2.20s + receipts/files 1.22s) | **81.32 s** | 21.8% | **1,877 separate per-module arenas** re-importing **2.74M decls**, remapping module-local `SlotId`s, hydrating per-module `HashMap`s, re-encoding segments, and dropping all 1,877 arenas | **~0.2–0.5 s** (160–400×) |
| **4. Tactics** (`ground` 27.94s + `omega` 17.92s + `read` 10.12s + `linarith` 3.99s + `rule` 2.94s + `bv_decide` 2.83s + `ring` 2.01s + `rw` 1.78s + `positivity` 1.06s) | **70.65 s** | 19.0% | `tactic:ground` non-step Rust loop (`Outline::step_right` **2.25 s**, `kern 4.3ms`, `2.1 µs/step`); `omega`/`linarith`/`ring` building 10k–365k-node explicit proof terms instead of small reflected certificates (`omega div+mod` `CLIFF` at `n=32`, `linear chain` `CLIFF` at `n=64`); `tactic:read`/`rule` calling elaborator unification repeatedly (`21 ms/call`); `k1-tactics` still on `k1::Expr` | **~0.5–1.0 s** (70–140×) |
| **5. Parse** | **1.49 s** | 0.4% | ~20 MB/s single-core (`~0.4 s` wall on 4 cores) | **~0.5–1.5 s** |
| **Total** | **~376 CPU-s** (`96.3 s` wall) | 100% | **408 ms** warm check (`1,877` files) | **~3–6 CPU-s** (`~1–2 s` cold wall, **`~15–30 ms`** warm) |

### 10.2 Execution Plan: Waves A → D

Detailed line-numbered engineering blueprints and live `scripts/perf why` traces for Waves A–B are saved in [`docs/perf/README.md`](perf/README.md).

1. **Wave A — High-ROI Algorithmic Cliffs (`372 s → ~220 s`)**
   - **A1 (`tactic:ground`, 27.9 s)** — [blueprint](perf/wave-a1-ground-blueprint.md): Eliminate the `2.1 µs/step` non-step Rust loop (`Outline::step_right` 2.25 s, `x86::Proofs::Encode::{Sound,Complete}` 4.88 s) via removing discarded `Printer::meanings()` in `aside()`, lazy eta projections, flat union-find + watch-list congruence, and head-indexed rules.
   - **A2 (`bv_decide` sparse/windowed LRAT, ~35–45 s of `kernel:declarations`)** — [starting pointers](perf/README.md#wave-a2-bv_decide-starting-pointers): Replace the dense `O(vars)` bit-vector clause representation in `lib/std/tactic/bv_decide.hthr` + `crates/elab-v2-arena/src/tactics/bv/certificate.rs` with sparse/windowed clauses and/or balanced-tree clause storage (zero TCB change; `crates/k1` untouched) so hints cost `O(clause_len)` instead of `O(vars)`.
   - **A3 (`elab:lift` 9.7 s + `decreases` `QUAD` + top `[NEAR-GAS!]` cliffs)** — [blueprint](perf/wave-a3-lift-decreases-neargas-blueprint.md): Add `Node::flags: u8` (`has_proof` subtree skip) + module-persistent `ConstLiftInfo` in `lift.rs`, hoist `congr` in `decreases/walk.rs`, optimize `loops.rs`, and eliminate the top 6 `[NEAR-GAS!]` cliffs (`product64` 17.9M, `begins_system_below` 16.9M, `Aes::cipher_by` 11.5M, `Sees::copied`, `halves_right`, `PcmProof::step_op_sound` 1.10 s).
   - **A4 (`vm.rs` open-term & hot-loop upgrades)** — [blueprint](perf/wave-a4-vm-and-wave-b-world-slab-blueprint.md): Extend [`vm.rs`](../crates/k1-arena/src/vm.rs) to handle `Src::Node` and neutral local vars under binders (`!ctx.is_empty()`), batch fuel checks at loop/call boundaries, and unbox hot `Nat`/`BitVec`/`Bool` loops (verified by `Arena::doubts`, `remembered`, `kernel-mutants`, `kernel-damage`).
2. **Wave B — True Shared Immutable `World` Slab & Sub-30ms Warm Check (`~220 s → ~145 s`, warm `408 ms → ~20 ms`)** — [blueprint](perf/wave-a4-vm-and-wave-b-world-slab-blueprint.md)
   - Replace per-module `SlotId` remapping with `GlobalId(ModId, LocalId)` backed by immutable `Arc<CheckedModule>` slabs shared directly across all worker arenas (`kernel:imports` `20.5 s → ~0 s`, `load imports` `14.8 s → ~0.1 s`, `export` `6.8 s → ~0.3 s`, `other` `11.9 s → ~0.3 s`).
   - Direct zero-copy mmap slab cache (`k1-store` already runs at `1.42 GB/s`) + single manifest warm stat check (`408 ms → ~15–30 ms`).
3. **Wave C — Unified Closure-NbE Elaborator & De Bruijn Levels (`~145 s → ~55 s`)**
   - Replace `solve/reduce.rs`'s `120 ns/step` copy-on-substitute tree evaluator with a closure/environment NbE evaluator (`Val::Meta(MetaId)`) directly over the shared `World` nodes; retire `ask.rs` (`kernel:questions` `17.4 s → ~0 s`) and `bridge.rs::export` (`6.8 s → 0 s`).
   - Use de Bruijn levels during elaboration (turning `dag/elab let-chain` from `QUAD` $O(n^2)$ to $O(n)$), pre-indexed flat instance arrays, and reusable worker scratch arenas.
4. **Wave D — Reflective Tactics & Native-Compiled Closed Reduction (`~55 s → ~3–8 s`, 100×+ vs baseline)**
   - **Reflective certificates**: dense-array Farkas reflection checker for `omega`/`linarith` (eliminating `omega div+mod` `CLIFF` at `n=32` and `linear chain` `CLIFF` at `n=64`, shrinking proof terms 100×), reflective polynomial checker for `ring`, and arena-native `k1-tactics` (`rw`/`simp`/`grind`).
   - **Native-compiled kernel evaluator**: compile closed kernel `Def`s (`bv_decide`, `omega` checker, `native` compiler checker, `x86` decode/step tests, Heather tactics) to native x86-64 (via `lib/native` or Cranelift, differentially verified against NbE via `Arena::doubts` and keeping `crates/k1` untouched as the offline auditor), dropping closed reduction from `44 ns/step` to `~1–2 ns/op` (**20×–50×** faster than VM, **100×–500×** faster than NbE).

---

## 11. Guardrails for Future Performance Work

1. **Always benchmark before and after** using the ~12-second breadth scoreboard and profile audit:
   ```sh
   cargo build --release -p heather-k1-bench
   MEMORY_GIB=16 CPU_SECONDS=120 scripts/capped \
     target/release/heather-k1-bench --suite micro,scale,projects --table --limit 250
   scripts/perf audit target/library-profile.json
   ```
2. **Surface hidden fuel burns & unary cliffs automatically**: Run with `HEATHER_WARN_BURN=1` to flag elaboration fuel retries/silent-GAS burns and `HEATHER_WARN_UNARY=1` / `HEATHER_DENY_UNARY=1` to catch accidental unary `Nat` countdowns.
3. **Add a microbenchmark for every newly discovered cliff**: Whenever a real library file takes >200 ms on one declaration, distill a parameterized generator into `crates/k1-bench/src/scale.rs` (or `micro.rs`) so its slope and `µs/unit` stay guarded forever.
4. **Never trade soundness for speed**: Every kernel evaluation shortcut (including the bytecode VM and any native-compiled evaluator) must obey the five rules in [trust-base.md](trust-base.md#shortcuts-in-the-fast-kernel), pass `Arena::doubts`, `scripts/kernel-damage --fast`, and `scripts/kernel-mutants`, and keep `crates/k1` untouched as the independent offline auditor.
