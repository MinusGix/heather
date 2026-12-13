//! Data structures and algorithms compiled from `owned fn`s, against Rust
//! baselines, over workloads that pull them in different directions.
//!
//! Every structure is a [`Structure`]: a name, its workloads, and its
//! implementations. A workload is a starting buffer of words and a stream
//! of operation words; an implementation runs the stream over a copy of the
//! buffer and answers a checksum of what the operations answered. Before
//! anything is timed or counted, [`check`] holds every implementation of a
//! structure to the first one on every workload: the same checksum and,
//! where [`Structure::same_buffer`], the same buffer afterwards (the fixture
//! rule, docs/infrastructure/benchmarking.md).
//!
//! Each case (`ds/<structure>/<workload>/<n>/<implementation>`) is
//!
//! - timed, ns per operation (or per element), the buffer's reset included
//!   in every run of every implementation alike;
//! - counted by callgrind inside [`ds_measured`] (the stream and the reset
//!   of one run, glue and all), so a linked row and a Rust row are
//!   comparable; and, for a linked implementation, counted again inside its
//!   own symbols only (`/kernel`): the compiled Heather alone, the same on
//!   every machine and toolchain, which is the optimizer's counter.
//!
//! Adding a structure (docs/native/native-benchmarking.md, "Data
//! structures"): link the `owned fn`s (one line of
//! `crates/linked/generated/OWNED.tsv`), write the Rust baseline as a
//! `fn(&mut [u64], &[u64]) -> u64` over the same buffer and stream, and add
//! a [`Structure`] to [`structures`].

use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap, HashSet, VecDeque};
use std::hint::black_box;

use heather_linked::cc::{CCNode, NONE as CC_NONE};
use heather_linked::owned;

/// One implementation of a structure: what it runs over a buffer and an
/// operation stream, answering a checksum.
pub struct Impl {
    /// The row's name: `linked` for compiled Heather (what `--check`
    /// holds to its time), anything else for a reference.
    pub name: &'static str,
    pub what: &'static str,
    pub run: fn(&mut [u64], &[u64]) -> u64,
    /// The linked symbols this implementation's work is inside (callgrind
    /// counts there alone for the `/kernel` count); empty for Rust.
    pub symbols: &'static [&'static str],
}

/// A starting buffer and the operations over it; `units` is what a time
/// and a count are divided by (operations, or elements sorted).
pub struct Workload {
    pub name: String,
    pub buffer: Vec<u64>,
    pub ops: Vec<u64>,
    pub units: u64,
}

pub struct Structure {
    /// The key's second part (`ds/<key>/…`).
    pub key: &'static str,
    pub title: &'static str,
    /// What a unit is (`op`, `elem`): the time is `ns/<unit>`.
    pub unit: &'static str,
    pub workloads: fn() -> Vec<Workload>,
    /// The first is the reference every other is checked against and
    /// compared with in the table.
    pub impls: &'static [Impl],
    /// Whether every implementation must leave the same buffer (the same
    /// algorithm), and not only the same answers.
    pub same_buffer: bool,
}

/// Every structure the harness measures.
pub fn structures() -> Vec<Structure> {
    vec![
        Structure {
            key: "uf",
            title: "Union-find (path halving, smaller root under larger)",
            unit: "op",
            workloads: uf_workloads,
            impls: &[
                Impl { name: "rust", what: "Rust, the same algorithm", run: uf_rust, symbols: &[] },
                Impl { name: "linked", what: "linked: uf_find, uf_union", run: uf_linked, symbols: &["uf_find", "uf_union"] },
            ],
            same_buffer: true,
        },
        Structure {
            key: "sort",
            title: "Sorting u64 in place",
            unit: "elem",
            workloads: sort_workloads,
            impls: &[
                Impl { name: "rust", what: "Rust insertion sort, the same algorithm", run: sort_insertion_rust, symbols: &[] },
                Impl { name: "std", what: "Rust slice::sort_unstable", run: sort_std, symbols: &[] },
                // `sort_u64` of examples/owned-native/nested.hthr is not
                // linked yet (issues/owned-sort-u64-linking-cost.md); once it
                // is a row of OWNED.tsv, its row here is
                // `Impl { name: "linked", what: "linked: sort_u64", run: sort_linked, symbols: &["sort_u64"] }`
                // with `sort_linked` calling `owned::sort_u64(xs, xs.len() as u64)`.
            ],
            same_buffer: true,
        },
        Structure {
            key: "solver/cc",
            title: "Congruence closure (cc_solve)",
            unit: "solve",
            workloads: cc_workloads,
            impls: &[
                Impl { name: "linked", what: "linked: cc_solve (proof-producing CC over flat u64 buffer)", run: cc_linked, symbols: &["cc_solve"] },
            ],
            same_buffer: true,
        },
        Structure {
            key: "solver/cutsat",
            title: "CutSat linear-integer + divisibility (cutsat_solve)",
            unit: "solve",
            workloads: cutsat_workloads,
            impls: &[
                Impl { name: "linked", what: "linked: cutsat_solve (FM + equality + divisibility over flat u64 buffer)", run: cutsat_linked, symbols: &["cutsat_solve"] },
            ],
            same_buffer: true,
        },
        Structure {
            key: "eytzinger",
            title: "Eytzinger branchless sorted-array lower_bound",
            unit: "op",
            workloads: eytzinger_workloads,
            impls: &[
                Impl { name: "rust", what: "Rust, exact Eytzinger lower_bound", run: eytzinger_rust, symbols: &[] },
                Impl { name: "std", what: "Rust slice::partition_point over sorted array", run: eytzinger_std, symbols: &[] },
                Impl { name: "linked", what: "linked: eytzinger_lower_bound", run: eytzinger_linked, symbols: &["eytzinger_lower_bound"] },
            ],
            same_buffer: true,
        },
        Structure {
            key: "sparse",
            title: "Briggs–Torczon SparseSet (O(1) has/insert/remove/clear)",
            unit: "op",
            workloads: sparse_workloads,
            impls: &[
                Impl { name: "rust", what: "Rust, exact SparseSet", run: sparse_rust, symbols: &[] },
                Impl { name: "linked", what: "linked: sparse_has, sparse_insert, sparse_remove", run: sparse_linked, symbols: &["sparse_has", "sparse_insert", "sparse_remove"] },
            ],
            same_buffer: true,
        },
        Structure {
            key: "swiss",
            title: "SwissTable 8-way SWAR + TZCNT open-addressed u64 map",
            unit: "op",
            workloads: swiss_workloads,
            impls: &[
                Impl { name: "rust", what: "Rust, exact 8-way SWAR SwissTable", run: swiss_rust, symbols: &[] },
                Impl { name: "linked", what: "linked: swiss_flat_get_or, swiss_flat_insert, swiss_flat_remove", run: swiss_linked, symbols: &["swiss_flat_get_or", "swiss_flat_insert", "swiss_flat_remove"] },
            ],
            same_buffer: true,
        },
        Structure {
            key: "fenwick",
            title: "Fenwick Tree (BIT: add, prefix_sum, binary-lifting lower_bound)",
            unit: "op",
            workloads: fenwick_workloads,
            impls: &[
                Impl { name: "rust", what: "Rust, exact Fenwick Tree", run: fenwick_rust, symbols: &[] },
                Impl { name: "linked", what: "linked: fenwick_add, fenwick_prefix_sum, fenwick_lower_bound", run: fenwick_linked, symbols: &["fenwick_add", "fenwick_prefix_sum", "fenwick_lower_bound"] },
            ],
            same_buffer: true,
        },
        Structure {
            key: "bittree",
            title: "64-ary BitTree (2-level L1 vEB-lite: insert/remove/next_ge/prev_le)",
            unit: "op",
            workloads: bittree_workloads,
            impls: &[
                Impl { name: "rust", what: "Rust, exact 65-word BitTree", run: bittree_rust, symbols: &[] },
                Impl { name: "std", what: "Rust BTreeSet<u64>", run: bittree_std, symbols: &[] },
                Impl { name: "linked", what: "linked: bittree_insert, bittree_remove, bittree_next_ge, bittree_prev_le", run: bittree_linked, symbols: &["bittree_insert", "bittree_remove", "bittree_next_ge", "bittree_prev_le"] },
            ],
            same_buffer: false,
        },
        Structure {
            key: "robin_hood",
            title: "Robin-Hood HashMap (early-exit + tombstone-free backward-shift)",
            unit: "op",
            workloads: robin_hood_workloads,
            impls: &[
                Impl { name: "rust", what: "Rust, exact Robin-Hood HashMap", run: robin_hood_rust, symbols: &[] },
                Impl { name: "linked", what: "linked: rh_get_or, rh_insert, rh_remove", run: robin_hood_linked, symbols: &["rh_get_or", "rh_insert", "rh_remove"] },
            ],
            same_buffer: true,
        },
        Structure {
            key: "indexed_heap",
            title: "IndexedMinHeap (Briggs–Torczon addressable binary heap)",
            unit: "op",
            workloads: indexed_heap_workloads,
            impls: &[
                Impl { name: "rust", what: "Rust, exact IndexedMinHeap", run: indexed_heap_rust, symbols: &[] },
                Impl { name: "std", what: "Rust BinaryHeap (lazy-deletion Dijkstra)", run: indexed_heap_std, symbols: &[] },
                Impl { name: "linked", what: "linked: iheap_insert, iheap_decrease_key, iheap_pop_min", run: indexed_heap_linked, symbols: &["iheap_insert", "iheap_decrease_key", "iheap_pop_min"] },
            ],
            same_buffer: false,
        },
        Structure {
            key: "segtree",
            title: "Iterative flat 2n SegTree (point set + [l, r) sum/min query)",
            unit: "op",
            workloads: segtree_workloads,
            impls: &[
                Impl { name: "rust", what: "Rust, exact iterative 2n SegTree", run: segtree_rust, symbols: &[] },
                Impl { name: "linked", what: "linked: segtree_sum_{set,query}, segtree_min_{set,query}", run: segtree_linked, symbols: &["segtree_sum_set", "segtree_sum_query", "segtree_min_set", "segtree_min_query"] },
            ],
            same_buffer: true,
        },
        Structure {
            key: "stree",
            title: "Implicit Static B-Tree / S-Tree (B=8 64B cache-line nodes)",
            unit: "op",
            workloads: stree_workloads,
            impls: &[
                Impl { name: "rust", what: "Rust, exact B=8 S-Tree lower_bound", run: stree_rust, symbols: &[] },
                Impl { name: "std", what: "Rust slice::partition_point over sorted array", run: stree_std, symbols: &[] },
                Impl { name: "linked", what: "linked: stree_lower_bound", run: stree_linked, symbols: &["stree_lower_bound"] },
            ],
            same_buffer: true,
        },
        Structure {
            key: "xor_filter",
            title: "3-Partition Xor8 Filter (branchless 3-read static membership rejector)",
            unit: "op",
            workloads: xor_filter_workloads,
            impls: &[
                Impl { name: "rust", what: "Rust, exact 3-partition Xor8 query", run: xor_filter_rust, symbols: &[] },
                Impl { name: "linked", what: "linked: xor8_has", run: xor_filter_linked, symbols: &["xor8_has"] },
            ],
            same_buffer: true,
        },
        Structure {
            key: "slot_map",
            title: "Generational ABA-Safe SlotMap (intrusive free list)",
            unit: "op",
            workloads: slot_map_workloads,
            impls: &[
                Impl { name: "rust", what: "Rust, exact generational SlotMap", run: slot_map_rust, symbols: &[] },
                Impl { name: "linked", what: "linked: slotmap_insert, slotmap_get_or, slotmap_remove", run: slot_map_linked, symbols: &["slotmap_insert", "slotmap_get_or", "slotmap_remove"] },
            ],
            same_buffer: true,
        },
        Structure {
            key: "ring_buffer",
            title: "Power-of-Two Circular RingBuffer (FIFO push/pop + O(1) peek)",
            unit: "op",
            workloads: ring_buffer_workloads,
            impls: &[
                Impl { name: "rust", what: "Rust, exact circular RingBuffer", run: ring_buffer_rust, symbols: &[] },
                Impl { name: "std", what: "Rust VecDeque<u64>", run: ring_buffer_std, symbols: &[] },
                Impl { name: "linked", what: "linked: ring_push, ring_pop_or, ring_peek_or", run: ring_buffer_linked, symbols: &["ring_push", "ring_pop_or", "ring_peek_or"] },
            ],
            same_buffer: false,
        },
    ]
}

/// One case: a structure's workload under one implementation.
pub struct Case<'a> {
    pub structure: &'a Structure,
    pub workload: &'a Workload,
    pub imp: &'a Impl,
}

impl Case<'_> {
    /// `ds/uf/chain/256/linked`.
    pub fn id(&self) -> String {
        format!("ds/{}/{}/{}", self.structure.key, self.workload.name, self.imp.name)
    }
}

/// Every structure with its workloads generated, for [`cases`].
pub fn generated() -> Vec<(Structure, Vec<Workload>)> {
    structures().into_iter().map(|s| { let w = (s.workloads)(); (s, w) }).collect()
}

/// The cases whose id contains `filter` (all with none).
pub fn cases<'a>(all: &'a [(Structure, Vec<Workload>)], filter: Option<&str>) -> Vec<Case<'a>> {
    let mut out = Vec::new();
    for (structure, workloads) in all {
        for workload in workloads {
            for imp in structure.impls {
                let case = Case { structure, workload, imp };
                if filter.is_none_or(|f| case.id().contains(f)) {
                    out.push(case);
                }
            }
        }
    }
    out
}

/// What callgrind counts: one run, the buffer's reset included. Never
/// inlined, so `--toggle-collect=*ds_measured*` finds it.
#[inline(never)]
pub fn ds_measured(run: fn(&mut [u64], &[u64]) -> u64, buffer: &mut [u64], start: &[u64], ops: &[u64]) -> u64 {
    buffer.copy_from_slice(start);
    run(buffer, ops)
}

/// Every implementation against the structure's first, on every workload
/// (of the cases selected): the same answer, and the same buffer where the
/// algorithm is the same. Panics on a difference: a case that stopped doing
/// its work would get faster.
pub fn check(all: &[(Structure, Vec<Workload>)], filter: Option<&str>) {
    for (structure, workloads) in all {
        for workload in workloads {
            let reference = &structure.impls[0];
            let mut expected = workload.buffer.clone();
            let answer = (reference.run)(&mut expected, &workload.ops);
            for imp in &structure.impls[1..] {
                let case = Case { structure, workload, imp };
                if filter.is_some_and(|f| !case.id().contains(f)) {
                    continue;
                }
                let mut buffer = workload.buffer.clone();
                let got = (imp.run)(&mut buffer, &workload.ops);
                assert_eq!(got, answer, "{}: answers differ from {}", case.id(), reference.name);
                if structure.same_buffer {
                    assert!(buffer == expected, "{}: the buffer afterwards differs from {}'s", case.id(), reference.name);
                }
            }
        }
    }
}

/// A fixed generator, so every run measures the same workload.
struct XorShift(u64);

impl XorShift {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// Folds an answer into a checksum.
fn mix(acc: u64, answer: u64) -> u64 {
    acc.wrapping_mul(0x100_0000_01b3).wrapping_add(answer)
}

// ---------------------------------------------------------------------------
// Union-find: the stream is triples `[tag, a, b]`, tag 0 a find of `a`, 1 a
// union of `a` and `b`; the buffer is the parent array, every element its
// own parent at the start (a valid forest, the premise of `uf_find_spec`).

const FIND: u64 = 0;
const UNION: u64 = 1;

pub const UF_SIZES: [u64; 2] = [256, 4096];

fn uf_workloads() -> Vec<Workload> {
    let mut out = Vec::new();
    for n in UF_SIZES {
        let identity: Vec<u64> = (0..n).collect();
        let workload = |name: &str, ops: Vec<u64>| Workload { name: format!("{name}/{n}"), buffer: identity.clone(), units: ops.len() as u64 / 3, ops };

        // A chain 0 → 1 → … → n-1 by unions whose finds are one step each,
        // then a find of every element from the deepest up: the first walks
        // the whole path, halving it, and each after walks what is left.
        let mut chain = Vec::new();
        for i in 0..n - 1 {
            chain.extend([UNION, i, i + 1]);
        }
        for i in 0..n {
            chain.extend([FIND, i, 0]);
        }
        out.push(workload("chain", chain));

        // Blocks merged pairwise, sizes 1, 2, 4, …: a tree of depth log n,
        // its unions' finds climbing it; then a find of every element in a
        // fixed shuffled order.
        let mut balanced = Vec::new();
        let mut size = 1;
        while size < n {
            for i in (0..n).step_by(2 * size as usize) {
                if i + size < n {
                    balanced.extend([UNION, i, i + size]);
                }
            }
            size *= 2;
        }
        let mut order: Vec<u64> = (0..n).collect();
        let mut rng = XorShift(0x2545_f491_4f6c_dd1d ^ n);
        for i in (1..order.len()).rev() {
            order.swap(i, rng.below(i as u64 + 1) as usize);
        }
        for x in order {
            balanced.extend([FIND, x, 0]);
        }
        out.push(workload("balanced", balanced));

        // 4n operations, a union of a random pair or a find of a random
        // element, even odds.
        let mut rng = XorShift(0x9e37_79b9_7f4a_7c15 ^ n);
        let mut mixed = Vec::new();
        for _ in 0..4 * n {
            let (a, b) = (rng.below(n), rng.below(n));
            mixed.extend([rng.next() & 1, a, b]);
        }
        out.push(workload("mixed", mixed));
    }
    out
}

fn uf_linked(parent: &mut [u64], ops: &[u64]) -> u64 {
    let n = parent.len() as u64;
    let mut acc = 0;
    for op in ops.chunks_exact(3) {
        let answer = if op[0] == UNION { owned::uf_union(parent, n, op[1], op[2]) } else { owned::uf_find(parent, n, op[1]) };
        acc = mix(acc, answer);
    }
    acc
}

/// Path halving: every step points `x` at its grandparent and moves there.
fn uf_find_rust(parent: &mut [u64], mut x: usize) -> usize {
    loop {
        let p = parent[x] as usize;
        if p == x {
            return x;
        }
        let g = parent[p];
        parent[x] = g;
        x = g as usize;
    }
}

fn uf_rust(parent: &mut [u64], ops: &[u64]) -> u64 {
    let mut acc = 0;
    for op in ops.chunks_exact(3) {
        let answer = if op[0] == UNION {
            let ra = uf_find_rust(parent, op[1] as usize);
            let rb = uf_find_rust(parent, op[2] as usize);
            match ra.cmp(&rb) {
                std::cmp::Ordering::Less => {
                    parent[ra] = rb as u64;
                    rb
                }
                std::cmp::Ordering::Greater => {
                    parent[rb] = ra as u64;
                    ra
                }
                std::cmp::Ordering::Equal => ra,
            }
        } else {
            uf_find_rust(parent, op[1] as usize)
        };
        acc = mix(acc, answer as u64);
    }
    acc
}

// ---------------------------------------------------------------------------
// Sorting: the buffer is the input, there are no operations, the answer is
// a checksum of the sorted buffer.

pub const SORT_SIZES: [u64; 2] = [256, 4096];

fn sort_workloads() -> Vec<Workload> {
    let mut out = Vec::new();
    for n in SORT_SIZES {
        let mut rng = XorShift(0xd1b5_4a32_d192_ed03 ^ n);
        let random: Vec<u64> = (0..n).map(|_| rng.next()).collect();
        let mut duplicates: Vec<u64> = (0..n).map(|_| rng.below(8)).collect();
        duplicates[0] = 7;
        let workload = |name: &str, buffer: Vec<u64>| Workload { name: format!("{name}/{n}"), buffer, ops: Vec::new(), units: n };
        out.push(workload("random", random));
        out.push(workload("sorted", (0..n).collect()));
        out.push(workload("reversed", (0..n).rev().collect()));
        out.push(workload("duplicates", duplicates));
    }
    out
}

fn sorted_checksum(xs: &[u64]) -> u64 {
    xs.iter().fold(0, |acc, &x| mix(acc, x))
}

/// The source's algorithm: shift the larger elements up, store the key
/// where the shift stopped.
fn sort_insertion_rust(xs: &mut [u64], _: &[u64]) -> u64 {
    for i in 1..xs.len() {
        let key = xs[i];
        let mut j = i;
        while j > 0 && xs[j - 1] > key {
            xs[j] = xs[j - 1];
            j -= 1;
        }
        xs[j] = key;
    }
    sorted_checksum(xs)
}

fn sort_std(xs: &mut [u64], _: &[u64]) -> u64 {
    xs.sort_unstable();
    sorted_checksum(xs)
}

// ---------------------------------------------------------------------------
// Congruence closure (`cc_solve`): the buffer is a pre-initialized flat `u64`
// solver arena matching `heather_linked::cc`; `ops` carries
// `[mode, expected_status, expected_conflict_kind]`.

fn cc_pack_buffer(nodes: &[CCNode], eqs: &[(u64, u64)], neqs: &[(u64, u64)], target: Option<(u64, u64)>) -> Vec<u64> {
    let n_nodes = nodes.len();
    let n_eqs = eqs.len();
    let n_neqs = neqs.len();
    let sig_cap = (n_nodes * 4).max(16).next_power_of_two();
    let sig_mask = (sig_cap - 1) as u64;
    let max_work = (n_eqs + n_nodes * 4 + 64).min(16384);
    let max_proof = (n_nodes * 4 + 64).min(8192);

    let aux_base = 24 + n_nodes * 12;
    let sig_base = aux_base + n_nodes * 6;
    let work_base = sig_base + sig_cap * 3;
    let proof_base = work_base + max_work * 5;
    let eqs_base = proof_base + max_proof * 6;
    let total_words = eqs_base + n_eqs * 2 + n_neqs * 2;

    let mut words = vec![0u64; total_words];
    words[0] = 0;
    words[1] = n_nodes as u64;
    words[2] = n_eqs as u64;
    words[3] = n_neqs as u64;
    let (tl, tr) = target.unwrap_or((CC_NONE, CC_NONE));
    words[4] = tl;
    words[5] = tr;
    words[10] = sig_mask;
    words[11] = aux_base as u64;
    words[12] = sig_base as u64;
    words[13] = work_base as u64;
    words[14] = proof_base as u64;
    words[15] = eqs_base as u64;
    words[16] = max_work as u64;
    words[17] = max_proof as u64;

    for (i, n) in nodes.iter().enumerate() {
        let b = 24 + i * 12;
        words[b] = n.kind;
        words[b + 1] = n.left;
        words[b + 2] = n.right;
        words[b + 3] = n.ctor_ty;
        words[b + 4] = n.ctor_tag;
        words[b + 5] = i as u64;
        words[b + 6] = 1;
        words[b + 7] = CC_NONE;

        let a = aux_base + i * 6;
        words[a] = CC_NONE;
        words[a + 1] = CC_NONE;
        words[a + 2] = CC_NONE;
        words[a + 3] = CC_NONE;
        words[a + 4] = CC_NONE;
        words[a + 5] = n.ctor_arity;
    }

    for (k, &(l, r)) in eqs.iter().enumerate() {
        let eb = eqs_base + k * 2;
        words[eb] = l;
        words[eb + 1] = r;
    }
    let neqs_base = eqs_base + n_eqs * 2;
    for (k, &(l, r)) in neqs.iter().enumerate() {
        let nb = neqs_base + k * 2;
        words[nb] = l;
        words[nb + 1] = r;
    }
    words
}

fn cc_workloads() -> Vec<Workload> {
    let mut out = Vec::new();

    // Transitive chain + congruence + LCA proof extraction:
    // a_0 = a_1 = ... = a_{n-1} |- f(a_0) = f(a_{n-1}).
    for n in [32usize, 128] {
        let mut nodes = Vec::with_capacity(2 * n + 1);
        nodes.push(CCNode::atom()); // 0: f
        for _ in 0..n {
            nodes.push(CCNode::atom()); // 1..=n: a_i
        }
        for i in 0..n {
            nodes.push(CCNode::app(0, (i + 1) as u64)); // n+1+i: f(a_i)
        }
        let eqs: Vec<(u64, u64)> = (0..n - 1).map(|i| ((i + 1) as u64, (i + 2) as u64)).collect();
        let target = Some(((n + 1) as u64, (2 * n) as u64));
        out.push(Workload {
            name: format!("chain/{n}"),
            buffer: cc_pack_buffer(&nodes, &eqs, &[], target),
            ops: vec![0, 1, 0], // mode=0, expected=Proved(1)
            units: 1,
        });
    }

    // Curried binary congruence diamond + constructor injectivity:
    // Pair(x_i, y_i) = Pair(x_{i+1}, y_{i+1}) for i < k-1 |- g(f(x_0, y_0)) = g(f(x_{k-1}, y_{k-1})).
    for k in [16usize, 64] {
        let mut nodes = Vec::new();
        let f = 0u64;
        let g = 1u64;
        let pair = 2u64;
        nodes.push(CCNode::atom()); // 0: f
        nodes.push(CCNode::atom()); // 1: g
        nodes.push(CCNode::atom()); // 2: Pair
        let mut xs = Vec::with_capacity(k);
        let mut ys = Vec::with_capacity(k);
        let mut pairs = Vec::with_capacity(k);
        let mut gfs = Vec::with_capacity(k);
        for _ in 0..k {
            let x = nodes.len() as u64;
            nodes.push(CCNode::atom());
            let y = nodes.len() as u64;
            nodes.push(CCNode::atom());
            let px = nodes.len() as u64;
            nodes.push(CCNode::app(pair, x));
            let pxy = nodes.len() as u64;
            nodes.push(CCNode::ctor_app(px, y, 0, 0, 2));
            let fx = nodes.len() as u64;
            nodes.push(CCNode::app(f, x));
            let fxy = nodes.len() as u64;
            nodes.push(CCNode::app(fx, y));
            let gfxy = nodes.len() as u64;
            nodes.push(CCNode::app(g, fxy));
            xs.push(x);
            ys.push(y);
            pairs.push(pxy);
            gfs.push(gfxy);
        }
        let eqs: Vec<(u64, u64)> = (0..k - 1).map(|i| (pairs[i], pairs[i + 1])).collect();
        let target = Some((gfs[0], gfs[k - 1]));
        out.push(Workload {
            name: format!("diamond/{k}"),
            buffer: cc_pack_buffer(&nodes, &eqs, &[], target),
            ops: vec![0, 1, 0], // mode=0, expected=Proved(1)
            units: 1,
        });
    }

    // Constructor disjointness conflict through congruence propagation:
    // a_0 = ... = a_{n-1}, f(a_0) = C0, f(a_{n-1}) = C1(a_0) -> CtorDisjoint conflict.
    {
        let n = 32usize;
        let mut nodes = Vec::new();
        nodes.push(CCNode::atom()); // 0: f
        nodes.push(CCNode::ctor_atom(0, 0)); // 1: C0 (ty=0, tag=0)
        nodes.push(CCNode::atom()); // 2: C1 head
        let first_a = nodes.len() as u64;
        for _ in 0..n {
            nodes.push(CCNode::atom());
        }
        let first_fa = nodes.len() as u64;
        for i in 0..n {
            nodes.push(CCNode::app(0, first_a + i as u64));
        }
        let c1_app = nodes.len() as u64;
        nodes.push(CCNode::ctor_app(2, first_a, 0, 1, 1));
        let mut eqs: Vec<(u64, u64)> = (0..n - 1).map(|i| (first_a + i as u64, first_a + i as u64 + 1)).collect();
        eqs.push((first_fa, 1));
        eqs.push((first_fa + (n - 1) as u64, c1_app));
        out.push(Workload {
            name: format!("ctor_conflict/{n}"),
            buffer: cc_pack_buffer(&nodes, &eqs, &[], None),
            ops: vec![0, 2, 2], // mode=0, expected=Conflict(2), conflict_kind=CtorDisjoint(2)
            units: 1,
        });
    }

    // Random satisfiable DAG: full saturation + path compression without early exit.
    {
        let n_atoms = 24usize;
        let n_apps = 40usize;
        let mut rng = XorShift(0x517c_c1b7_2722_0a95);
        let mut nodes = Vec::with_capacity(n_atoms + n_apps);
        for _ in 0..n_atoms {
            nodes.push(CCNode::atom());
        }
        for _ in 0..n_apps {
            let cur = nodes.len() as u64;
            let l = rng.below(cur);
            let r = rng.below(cur);
            nodes.push(CCNode::app(l, r));
        }
        // Merge within two disjoint halves so cross-half disequalities remain SAT.
        let mut eqs = Vec::new();
        for _ in 0..20 {
            let a = rng.below(12);
            let b = rng.below(12);
            if a != b {
                eqs.push((a, b));
            }
        }
        for _ in 0..20 {
            let a = 12 + rng.below(12);
            let b = 12 + rng.below(12);
            if a != b {
                eqs.push((a, b));
            }
        }
        let neqs = vec![(0, 12), (1, 13), (2, 14), (3, 15)];
        out.push(Workload {
            name: format!("sat_dag/{}", n_atoms + n_apps),
            buffer: cc_pack_buffer(&nodes, &eqs, &neqs, None),
            ops: vec![0, 0, 0], // mode=0, expected=Sat(0)
            units: 1,
        });
    }

    out
}

fn cc_linked(buf: &mut [u64], ops: &[u64]) -> u64 {
    let mode = ops[0];
    let expected_status = ops[1];
    let expected_conflict = ops[2];
    let status = owned::cc_solve(buf, mode);
    assert_eq!(status, expected_status, "cc_solve status mismatch");
    if expected_status == 1 {
        assert!(buf[9] > 0, "cc_solve Proved returned empty proof");
    } else if expected_status == 2 {
        assert_eq!(buf[6], expected_conflict, "cc_solve conflict_kind mismatch");
        assert!(buf[9] > 0, "cc_solve Conflict returned empty proof");
    }
    mix(mix(status, buf[6]), buf[9])
}

// ---------------------------------------------------------------------------
// CutSat (`cutsat_solve`): the buffer is a pre-initialized flat `u64` solver
// arena matching `heather_linked::cutsat`; `ops` carries
// `[n_vars, max_rows, max_rounds, expected_status, expected_leaf_kind]`.

fn cutsat_pack_buffer(n_vars: u64, rows: &[(u64, u64, u64, u64, u64, &[i64])]) -> (Vec<u64>, u64) {
    let n_rows = rows.len() as u64;
    let stride = n_vars + 5;
    let max_rows = (n_rows * 4).max(128).min(512);
    let max_steps: u64 = 1024;
    let proof_base = 8 + max_rows * stride;
    let total_words = (proof_base + max_steps * 6) as usize;
    let mut buf = vec![0u64; total_words];
    buf[5] = n_rows; // next_id
    buf[6] = n_rows;
    buf[7] = proof_base;
    let mut off = 8usize;
    for &(kind, pid, dvd_mod, cn, cm, coeffs) in rows {
        assert_eq!(coeffs.len(), n_vars as usize);
        buf[off] = kind;
        buf[off + 1] = pid;
        buf[off + 2] = dvd_mod;
        buf[off + 3] = cn;
        buf[off + 4] = cm;
        for (i, &c) in coeffs.iter().enumerate() {
            buf[off + 5 + i] = c as u64;
        }
        off += stride as usize;
    }
    (buf, max_rows)
}

fn cutsat_workloads() -> Vec<Workload> {
    let mut out = Vec::new();

    // Transitive FM inequality chains: x_0 <= x_1 <= ... <= x_{n-1} and x_{n-1} + 1 <= x_0.
    for n in [4usize, 12] {
        let mut coeff_vecs = Vec::with_capacity(n);
        for i in 0..n {
            let mut c = vec![0i64; n];
            c[i] = 1;
            c[(i + 1) % n] = -1;
            coeff_vecs.push(c);
        }
        let rows: Vec<(u64, u64, u64, u64, u64, &[i64])> = (0..n)
            .map(|i| (1, i as u64, 0, 0, if i + 1 == n { 1 } else { 0 }, coeff_vecs[i].as_slice()))
            .collect();
        let (buf, max_rows) = cutsat_pack_buffer(n as u64, &rows);
        out.push(Workload {
            name: format!("fm_chain/{n}"),
            buffer: buf,
            ops: vec![n as u64, max_rows, 64, 1, 1], // UNSAT, PFalseLe(1)
            units: 1,
        });
    }

    // Linear equality elimination + disequality clash (6 vars):
    // x0+x1=10, x1+x2=12, x2+x3=14, x3+x4=16, x4+x5=18, x0-x5+6=0, x0-4!=0 -> UNSAT (PFalseNe).
    {
        let (buf, max_rows) = cutsat_pack_buffer(6, &[
            (2, 0, 0, 1, 10, &[1, 1, 0, 0, 0, 0]),
            (2, 1, 0, 1, 12, &[0, 1, 1, 0, 0, 0]),
            (2, 2, 0, 1, 14, &[0, 0, 1, 1, 0, 0]),
            (2, 3, 0, 1, 16, &[0, 0, 0, 1, 1, 0]),
            (2, 4, 0, 1, 18, &[0, 0, 0, 0, 1, 1]),
            (2, 5, 0, 0, 6, &[1, 0, 0, 0, 0, -1]),
            (4, 6, 0, 1, 4, &[1, 0, 0, 0, 0, 0]),
        ]);
        out.push(Workload {
            name: "eq_system/6".into(),
            buffer: buf,
            ops: vec![6, max_rows, 64, 1, 4], // UNSAT, PFalseNe(4)
            units: 1,
        });
    }

    // GCD tightening + FM cascade (4 vars):
    // 2x0-2x1-3<=0, 2x1-2x2-3<=0, 2x2-2x3-3<=0, 2x3-2x0+7<=0 -> tightens to sum 1<=0.
    {
        let (buf, max_rows) = cutsat_pack_buffer(4, &[
            (1, 0, 0, 1, 3, &[2, -2, 0, 0]),
            (1, 1, 0, 1, 3, &[0, 2, -2, 0]),
            (1, 2, 0, 1, 3, &[0, 0, 2, -2]),
            (1, 3, 0, 0, 7, &[-2, 0, 0, 2]),
        ]);
        out.push(Workload {
            name: "gcd_tighten/4".into(),
            buffer: buf,
            ops: vec![4, max_rows, 64, 1, 1], // UNSAT, PFalseLe(1)
            units: 1,
        });
    }

    // 2^64 modular wraparound + SDvdCut + FM (4 vars):
    // 2^64 | (a+b-c), a+b-c-(2^64-1)<=0, c-d<=0, d-a-b+1<=0 -> UNSAT.
    {
        let (buf, max_rows) = cutsat_pack_buffer(4, &[
            (3, 0, 0, 0, 0, &[1, 1, -1, 0]),
            (1, 1, 0, 1, u64::MAX, &[1, 1, -1, 0]),
            (1, 2, 0, 0, 0, &[0, 0, 1, -1]),
            (1, 3, 0, 0, 1, &[-1, -1, 0, 1]),
        ]);
        out.push(Workload {
            name: "dvd_u64/4".into(),
            buffer: buf,
            ops: vec![4, max_rows, 64, 1, 1], // UNSAT, PFalseLe(1)
            units: 1,
        });
    }

    // Satisfiable sparse inequality chain (8 vars): full saturation without refutation.
    {
        let n = 8usize;
        let mut coeff_vecs = Vec::new();
        for i in 0..n - 1 {
            let mut c = vec![0i64; n];
            c[i] = 1;
            c[i + 1] = -1;
            coeff_vecs.push((0u64, 0u64, c));
        }
        let mut lo = vec![0i64; n];
        lo[0] = -1;
        coeff_vecs.push((0, 0, lo)); // -x0 <= 0
        let mut hi = vec![0i64; n];
        hi[n - 1] = 1;
        coeff_vecs.push((1, 100, hi)); // x_{n-1} - 100 <= 0
        let rows: Vec<(u64, u64, u64, u64, u64, &[i64])> = coeff_vecs
            .iter()
            .enumerate()
            .map(|(i, (cn, cm, c))| (1, i as u64, 0, *cn, *cm, c.as_slice()))
            .collect();
        let (buf, max_rows) = cutsat_pack_buffer(n as u64, &rows);
        out.push(Workload {
            name: format!("sat_sparse/{n}"),
            buffer: buf,
            ops: vec![n as u64, max_rows, 64, 0, 0], // SAT/unknown (0)
            units: 1,
        });
    }

    out
}

fn cutsat_linked(buf: &mut [u64], ops: &[u64]) -> u64 {
    let n_vars = ops[0];
    let max_rows = ops[1];
    let max_rounds = ops[2];
    let expected_status = ops[3];
    let expected_leaf = ops[4];
    let status = owned::cutsat_solve(buf, n_vars, max_rows, max_rounds);
    assert_eq!(status, expected_status, "cutsat_solve status mismatch");
    if expected_status == 1 {
        assert_eq!(buf[1], expected_leaf, "cutsat_solve leaf_kind mismatch");
        assert!(buf[4] > 0, "cutsat_solve UNSAT returned empty proof");
    }
    mix(mix(status, buf[1]), buf[4])
}

// ---------------------------------------------------------------------------
// Eytzinger sorted array: `buffer` holds `[n, sorted_0..sorted_{n-1}, 0, eytz_1..eytz_n]`
// (length `2 * n + 2`, read-only) so `rust` (Eytzinger), `std` (`partition_point`),
// and `linked` (`owned::eytzinger_lower_bound`) answer the exact same lower-bound
// value (or `u64::MAX` when all elements are `< x`) over the same buffer.

const EYTZ_SIZES: [usize; 3] = [256, 4096, 65536];
const EYTZ_QUERIES: usize = 4096;

fn eytz_fill(sorted: &[u64], eytz: &mut [u64], k: usize, cursor: &mut usize) {
    if k < eytz.len() {
        eytz_fill(sorted, eytz, 2 * k, cursor);
        eytz[k] = sorted[*cursor];
        *cursor += 1;
        eytz_fill(sorted, eytz, 2 * k + 1, cursor);
    }
}

fn eytzinger_pack_buffer(sorted: &[u64]) -> Vec<u64> {
    let n = sorted.len();
    let mut eytz = vec![0u64; n + 1];
    let mut cursor = 0usize;
    eytz_fill(sorted, &mut eytz, 1, &mut cursor);
    let mut buf = Vec::with_capacity(2 * n + 2);
    buf.push(n as u64);
    buf.extend_from_slice(sorted);
    buf.extend_from_slice(&eytz);
    buf
}

fn eytzinger_workloads() -> Vec<Workload> {
    let mut out = Vec::new();
    for n in EYTZ_SIZES {
        let mut rng = XorShift(0x736f_6d65_7073_6575 ^ n as u64);
        let mut sorted: Vec<u64> = (0..n).map(|_| rng.next() & 0x00ff_ffff_ffff_fffe).collect();
        sorted.sort_unstable();
        let buffer = eytzinger_pack_buffer(&sorted);

        // Random mix: ~50% hits, ~50% misses, plus boundary queries.
        let mut random_ops = Vec::with_capacity(EYTZ_QUERIES);
        for i in 0..EYTZ_QUERIES {
            let q = if i == 0 {
                0
            } else if i == 1 {
                u64::MAX
            } else if (rng.next() & 1) == 0 {
                sorted[rng.below(n as u64) as usize]
            } else {
                sorted[rng.below(n as u64) as usize].wrapping_add(1)
            };
            random_ops.push(q);
        }
        out.push(Workload {
            name: format!("random/{n}"),
            buffer: buffer.clone(),
            units: random_ops.len() as u64,
            ops: random_ops,
        });

        // Hot-subset queries (80% in a 16-element hot window, 20% uniform).
        let mut skewed_ops = Vec::with_capacity(EYTZ_QUERIES);
        for _ in 0..EYTZ_QUERIES {
            let idx = if rng.below(5) < 4 {
                rng.below(16.min(n as u64)) as usize
            } else {
                rng.below(n as u64) as usize
            };
            skewed_ops.push(sorted[idx]);
        }
        out.push(Workload {
            name: format!("skewed/{n}"),
            buffer,
            units: skewed_ops.len() as u64,
            ops: skewed_ops,
        });
    }
    out
}

fn eytzinger_rust(buf: &mut [u64], ops: &[u64]) -> u64 {
    let n = buf[0] as usize;
    let eytz = &buf[1 + n..];
    let cap = eytz.len();
    let mut acc = 0u64;
    for &x in ops {
        let mut i = 1usize;
        while i < cap {
            i = (i << 1) + usize::from(eytz[i] < x);
        }
        let sh = (!i).trailing_zeros() + 1;
        let pos = if sh < usize::BITS { i >> sh } else { 0 };
        let val = if pos > 0 { eytz[pos] } else { u64::MAX };
        acc = mix(acc, val);
    }
    acc
}

fn eytzinger_std(buf: &mut [u64], ops: &[u64]) -> u64 {
    let n = buf[0] as usize;
    let sorted = &buf[1..1 + n];
    let mut acc = 0u64;
    for &x in ops {
        let idx = sorted.partition_point(|&v| v < x);
        let val = if idx < n { sorted[idx] } else { u64::MAX };
        acc = mix(acc, val);
    }
    acc
}

fn eytzinger_linked(buf: &mut [u64], ops: &[u64]) -> u64 {
    let n = buf[0] as usize;
    let eytz = &buf[1 + n..];
    let mut acc = 0u64;
    for &x in ops {
        let pos = owned::eytzinger_lower_bound(eytz, x) as usize;
        let val = if pos > 0 { eytz[pos] } else { u64::MAX };
        acc = mix(acc, val);
    }
    acc
}

// ---------------------------------------------------------------------------
// SparseSet: `buffer` has length `2 * cap` (`dense = &mut buffer[0..cap]`,
// `sparse = &mut buffer[cap..2*cap]`, starting with arbitrary garbage and `n = 0`).
// `ops` is pairs `[tag, x]`: 0 = has, 1 = insert, 2 = remove, 3 = clear (`n = 0`).

const SPARSE_HAS: u64 = 0;
const SPARSE_INS: u64 = 1;
const SPARSE_REM: u64 = 2;
const SPARSE_CLR: u64 = 3;
const SPARSE_SIZES: [usize; 2] = [256, 4096];

fn sparse_workloads() -> Vec<Workload> {
    let mut out = Vec::new();
    for cap in SPARSE_SIZES {
        let mut rng = XorShift(0x646f_7261_6e64_6f6d ^ cap as u64);
        // Non-zero garbage backing arrays (exercises Briggs–Torczon O(1) init).
        let start_buf: Vec<u64> = (0..2 * cap).map(|_| rng.next()).collect();

        // Mixed stream: 4 * cap ops mixing insert (40%), has (40%), remove (20%).
        let mut mixed = Vec::with_capacity(8 * cap);
        for _ in 0..4 * cap {
            let r = rng.below(10);
            let tag = if r < 4 { SPARSE_INS } else if r < 8 { SPARSE_HAS } else { SPARSE_REM };
            mixed.extend([tag, rng.below(cap as u64)]);
        }
        out.push(Workload {
            name: format!("mixed/{cap}"),
            buffer: start_buf.clone(),
            units: (mixed.len() / 2) as u64,
            ops: mixed,
        });

        // Clear-churn: 8 epochs of insert cap/4, query cap/4, O(1) clear.
        let mut churn = Vec::new();
        let batch = cap / 4;
        for _ in 0..8 {
            for _ in 0..batch {
                churn.extend([SPARSE_INS, rng.below(cap as u64)]);
            }
            for _ in 0..batch {
                churn.extend([SPARSE_HAS, rng.below(cap as u64)]);
            }
            churn.extend([SPARSE_CLR, 0]);
        }
        out.push(Workload {
            name: format!("churn/{cap}"),
            buffer: start_buf,
            units: (churn.len() / 2) as u64,
            ops: churn,
        });
    }
    out
}

fn sparse_rust(buf: &mut [u64], ops: &[u64]) -> u64 {
    let cap = buf.len() / 2;
    let (dense, sparse) = buf.split_at_mut(cap);
    let mut n = 0usize;
    let mut acc = 0u64;
    for op in ops.chunks_exact(2) {
        let x = op[1] as usize;
        let ans = match op[0] {
            SPARSE_HAS => {
                if x < sparse.len() {
                    let idx = sparse[x] as usize;
                    u64::from(idx < n && idx < dense.len() && dense[idx] == op[1])
                } else {
                    0
                }
            }
            SPARSE_INS => {
                if x < sparse.len() {
                    let idx = sparse[x] as usize;
                    let present = idx < n && idx < dense.len() && dense[idx] == op[1];
                    if !present && n < dense.len() {
                        dense[n] = op[1];
                        sparse[x] = n as u64;
                        n += 1;
                    }
                }
                n as u64
            }
            SPARSE_REM => {
                if x < sparse.len() {
                    let idx = sparse[x] as usize;
                    if idx < n && idx < dense.len() && dense[idx] == op[1] {
                        let last_idx = n - 1;
                        if last_idx < dense.len() {
                            let last = dense[last_idx];
                            dense[idx] = last;
                            if (last as usize) < sparse.len() {
                                sparse[last as usize] = idx as u64;
                            }
                            n = last_idx;
                        }
                    }
                }
                n as u64
            }
            _ => {
                n = 0;
                0
            }
        };
        acc = mix(acc, ans);
    }
    acc
}

fn sparse_linked(buf: &mut [u64], ops: &[u64]) -> u64 {
    let cap = buf.len() / 2;
    let (dense, sparse) = buf.split_at_mut(cap);
    let mut n = 0u64;
    let mut acc = 0u64;
    for op in ops.chunks_exact(2) {
        let ans = match op[0] {
            SPARSE_HAS => owned::sparse_has(dense, sparse, n, op[1]),
            SPARSE_INS => {
                n = owned::sparse_insert(dense, sparse, n, op[1]);
                n
            }
            SPARSE_REM => {
                n = owned::sparse_remove(dense, sparse, n, op[1]);
                n
            }
            _ => {
                n = 0;
                0
            }
        };
        acc = mix(acc, ans);
    }
    acc
}

// ---------------------------------------------------------------------------
// SwissTable: `buffer` has length `ng + 16 * ng` (`ctrl = &mut buffer[0..ng]`,
// initialized to `0x8080_8080_8080_8080` = all EMPTY; `kv = &mut buffer[ng..]`
// interleaved `[k0, v0, ...]`). `ops` is triples `[tag, key, val]`:
//   0 = get_or(key, 0), 1 = insert(key, val), 2 = remove(key).

const SWISS_GET: u64 = 0;
const SWISS_INS: u64 = 1;
const SWISS_REM: u64 = 2;
const SWISS_GROUPS: [usize; 2] = [32, 512]; // 256 and 4096 slots

fn swiss_empty_buffer(ng: usize) -> Vec<u64> {
    let mut buf = vec![0u64; ng + 16 * ng];
    for w in &mut buf[..ng] {
        *w = 0x8080_8080_8080_8080;
    }
    buf
}

fn swiss_workloads() -> Vec<Workload> {
    let mut out = Vec::new();
    for ng in SWISS_GROUPS {
        let cap = ng * 8;
        let load = (cap * 3) / 4; // 75% load factor
        let mut rng = XorShift(0x5377_6973_7354_626c ^ cap as u64);
        let keys: Vec<u64> = (0..load).map(|i| (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x1234_5678).collect();

        // Fill to 75%, then 4 * cap hit lookups.
        let mut hit_ops = Vec::with_capacity(3 * (load + 4 * cap));
        for (i, &k) in keys.iter().enumerate() {
            hit_ops.extend([SWISS_INS, k, (i as u64) + 1]);
        }
        for _ in 0..4 * cap {
            let k = keys[rng.below(load as u64) as usize];
            hit_ops.extend([SWISS_GET, k, 0]);
        }
        out.push(Workload {
            name: format!("lookup_hit/{cap}"),
            buffer: swiss_empty_buffer(ng),
            units: (hit_ops.len() / 3) as u64,
            ops: hit_ops,
        });

        // Fill to 75%, then 4 * cap miss lookups.
        let mut miss_ops = Vec::with_capacity(3 * (load + 4 * cap));
        for (i, &k) in keys.iter().enumerate() {
            miss_ops.extend([SWISS_INS, k, (i as u64) + 1]);
        }
        for i in 0..4 * cap {
            let k = ((i + load + 100) as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9) ^ 0xdead_beef;
            miss_ops.extend([SWISS_GET, k, 0]);
        }
        out.push(Workload {
            name: format!("lookup_miss/{cap}"),
            buffer: swiss_empty_buffer(ng),
            units: (miss_ops.len() / 3) as u64,
            ops: miss_ops,
        });

        // Mixed churn at ~50% occupancy: insert / get / remove over a bounded key pool
        // (exercises tombstone reuse and tombstone-avoiding delete without ever filling empties).
        let pool_sz = cap / 2;
        let pool: Vec<u64> = (0..pool_sz).map(|i| (i as u64).wrapping_mul(0x94d0_49bb_1331_11eb) ^ 0xfeed_face).collect();
        let mut churn_ops = Vec::with_capacity(3 * (pool_sz + 4 * cap));
        for (i, &k) in pool.iter().enumerate() {
            churn_ops.extend([SWISS_INS, k, (i as u64) + 1]);
        }
        for i in 0..4 * cap {
            let k = pool[rng.below(pool_sz as u64) as usize];
            let r = rng.below(10);
            if r < 4 {
                churn_ops.extend([SWISS_GET, k, 0]);
            } else if r < 7 {
                churn_ops.extend([SWISS_INS, k, (i as u64) + 10]);
            } else {
                churn_ops.extend([SWISS_REM, k, 0]);
            }
        }
        out.push(Workload {
            name: format!("churn/{cap}"),
            buffer: swiss_empty_buffer(ng),
            units: (churn_ops.len() / 3) as u64,
            ops: churn_ops,
        });
    }
    out
}

#[inline(always)]
fn swiss_set_ctrl_byte_rust(w: u64, lane: u64, tag: u64) -> u64 {
    let sh = (lane & 7) << 3;
    (w & !(0xffu64 << sh)) | ((tag & 0xff) << sh)
}

#[inline(always)]
fn swiss_scan_group_rust(kv: &[u64], g: u64, w: u64, h2_splat: u64, key: u64, cap: u64) -> u64 {
    let x = w ^ h2_splat;
    let mut m = !(((x & 0x7f7f_7f7f_7f7f_7f7f).wrapping_add(0x7f7f_7f7f_7f7f_7f7f)) | x) & 0x8080_8080_8080_8080;
    while m != 0 {
        let lane = (m.trailing_zeros() >> 3) as u64;
        let slot = (g << 3) + lane;
        if kv[(slot << 1) as usize] == key {
            return slot;
        }
        m &= m - 1;
    }
    cap
}

fn swiss_find_slot_rust(ctrl: &[u64], kv: &[u64], key: u64) -> u64 {
    let ng = ctrl.len() as u64;
    if ng == 0 {
        return 0;
    }
    let hx = key.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let h = hx ^ (hx >> 32);
    let h2 = h & 0x7f;
    let h2_splat = h2.wrapping_mul(0x0101_0101_0101_0101);
    let cap = ng << 3;
    let mut g = (h >> 7) & (ng - 1);
    let mut step = 0u64;
    while step < ng {
        let w = ctrl[g as usize];
        let hit = swiss_scan_group_rust(kv, g, w, h2_splat, key, cap);
        if hit < cap {
            return hit;
        }
        let emp = w & !(w << 1) & 0x8080_8080_8080_8080;
        if emp != 0 {
            break;
        }
        step += 1;
        g = (g + step) & (ng - 1);
    }
    cap
}

fn swiss_rust(buf: &mut [u64], ops: &[u64]) -> u64 {
    let ng = buf.len() / 17;
    let (ctrl, kv) = buf.split_at_mut(ng);
    let cap = (ng as u64) << 3;
    let mut empties = cap;
    let mut acc = 0u64;
    for op in ops.chunks_exact(3) {
        let key = op[1];
        let val = op[2];
        let ans = match op[0] {
            SWISS_GET => {
                let slot = swiss_find_slot_rust(ctrl, kv, key);
                if slot < cap { kv[((slot << 1) + 1) as usize] } else { val }
            }
            SWISS_INS => {
                let ng_u = ng as u64;
                let hx = key.wrapping_mul(0x9e37_79b9_7f4a_7c15);
                let h = hx ^ (hx >> 32);
                let h2 = h & 0x7f;
                let h2_splat = h2.wrapping_mul(0x0101_0101_0101_0101);
                let mut g = (h >> 7) & (ng_u - 1);
                let mut step = 0u64;
                let mut probe = ng_u << 4;
                while step < ng_u {
                    let w = ctrl[g as usize];
                    let hit = swiss_scan_group_rust(kv, g, w, h2_splat, key, cap);
                    if hit < cap {
                        probe = hit;
                        break;
                    }
                    let avail = w & 0x8080_8080_8080_8080;
                    if probe == (ng_u << 4) && avail != 0 {
                        probe = cap + (g << 3) + ((avail.trailing_zeros() >> 3) as u64);
                    }
                    let emp = w & !(w << 1) & 0x8080_8080_8080_8080;
                    if emp != 0 {
                        break;
                    }
                    step += 1;
                    g = (g + step) & (ng_u - 1);
                }
                if probe < cap {
                    let base = (probe << 1) as usize;
                    kv[base] = key;
                    kv[base + 1] = val;
                    0
                } else if probe - cap < cap {
                    let aslot = probe - cap;
                    let ag = (aslot >> 3) as usize;
                    let aw = ctrl[ag];
                    let avail = aw & 0x8080_8080_8080_8080;
                    let is_emp = aw & !(aw << 1) & avail & 0u64.wrapping_sub(avail);
                    let code = if is_emp == 0 { 1 } else if 1 < empties { 2 } else { 3 };
                    if code != 3 {
                        ctrl[ag] = swiss_set_ctrl_byte_rust(aw, aslot & 7, h2);
                        let base = (aslot << 1) as usize;
                        kv[base] = key;
                        kv[base + 1] = val;
                        if code == 2 {
                            empties -= 1;
                        }
                    }
                    code
                } else {
                    3
                }
            }
            _ => {
                let slot = swiss_find_slot_rust(ctrl, kv, key);
                if slot < cap {
                    let g = (slot >> 3) as usize;
                    let lane = slot & 7;
                    let w = ctrl[g];
                    let emp = w & !(w << 1) & 0x8080_8080_8080_8080;
                    let tag = if emp != 0 { 0x80 } else { 0xfe };
                    ctrl[g] = swiss_set_ctrl_byte_rust(w, lane, tag);
                    if emp != 0 {
                        empties += 1;
                        2
                    } else {
                        1
                    }
                } else {
                    0
                }
            }
        };
        acc = mix(acc, ans);
    }
    acc
}

fn swiss_linked(buf: &mut [u64], ops: &[u64]) -> u64 {
    let ng = buf.len() / 17;
    let (ctrl, kv) = buf.split_at_mut(ng);
    let mut empties = (ng as u64) << 3;
    let mut acc = 0u64;
    for op in ops.chunks_exact(3) {
        let ans = match op[0] {
            SWISS_GET => owned::swiss_flat_get_or(ctrl, kv, op[1], op[2]),
            SWISS_INS => {
                let code = owned::swiss_flat_insert(ctrl, kv, empties, op[1], op[2]);
                if code == 2 {
                    empties -= 1;
                }
                code
            }
            _ => {
                let code = owned::swiss_flat_remove(ctrl, kv, op[1]);
                if code == 2 {
                    empties += 1;
                }
                code
            }
        };
        acc = mix(acc, ans);
    }
    acc
}

/// `count ds:<id>`: one run of the case, under [`ds_measured`].
pub fn count(id: &str) {
    let all = generated();
    let cases = cases(&all, None);
    let Some(case) = cases.iter().find(|c| c.id() == id) else {
        eprintln!("count: no data-structure case {id}");
        std::process::exit(2);
    };
    let mut buffer = case.workload.buffer.clone();
    black_box(ds_measured(case.imp.run, black_box(&mut buffer), &case.workload.buffer, black_box(&case.workload.ops)));
}

// ---------------------------------------------------------------------------
// Fenwick Tree (Binary Indexed Tree)

const FENWICK_ADD: u64 = 0;
const FENWICK_SUM: u64 = 1;
const FENWICK_LB: u64 = 2;

fn fenwick_workloads() -> Vec<Workload> {
    let mut out = Vec::new();
    for n in [256usize, 4096, 65536] {
        let mut rng = XorShift(0xfe9a_1c00 ^ n as u64);
        // Mixed add + prefix_sum
        let n_ops = 8192usize;
        let mut mixed = Vec::with_capacity(n_ops * 3);
        for _ in 0..n_ops {
            if rng.below(3) == 0 {
                mixed.extend([FENWICK_ADD, rng.below(n as u64) + 1, rng.below(32) + 1]);
            } else {
                mixed.extend([FENWICK_SUM, rng.below(n as u64) + 1, 0]);
            }
        }
        out.push(Workload {
            name: format!("mixed/{n}"),
            buffer: vec![0u64; n + 1],
            units: n_ops as u64,
            ops: mixed,
        });

        // Pre-populated BIT + binary-lifting lower_bound queries
        let mut init = vec![0u64; n + 1];
        let mut total = 0u64;
        for i in 1..=n {
            let w = rng.below(16) + 1;
            total += w;
            let mut k = i;
            while k <= n {
                init[k] += w;
                k += k & k.wrapping_neg();
            }
        }
        let lb_ops_n = 8192usize;
        let mut lb_ops = Vec::with_capacity(lb_ops_n * 3);
        for _ in 0..lb_ops_n {
            lb_ops.extend([FENWICK_LB, rng.below(total + 4), 0]);
        }
        out.push(Workload {
            name: format!("lower_bound/{n}"),
            buffer: init,
            units: lb_ops_n as u64,
            ops: lb_ops,
        });
    }
    out
}

fn fenwick_rust(buf: &mut [u64], ops: &[u64]) -> u64 {
    let cap = buf.len() as u64;
    let mut acc = 0u64;
    for op in ops.chunks_exact(3) {
        let ans = match op[0] {
            FENWICK_ADD => {
                let mut i = op[1];
                let delta = op[2];
                if i == 0 || i >= cap {
                    0
                } else {
                    while i > 0 && i < cap {
                        buf[i as usize] = buf[i as usize].wrapping_add(delta);
                        let lb = i & i.wrapping_neg();
                        i = if cap - i <= lb { 0 } else { i + lb };
                    }
                    1
                }
            }
            FENWICK_SUM => {
                let mut i = if op[1] < cap { op[1] } else if cap > 0 { cap - 1 } else { 0 };
                let mut s = 0u64;
                while i > 0 {
                    s = s.wrapping_add(buf[i as usize]);
                    i -= i & i.wrapping_neg();
                }
                s
            }
            _ => {
                let target = op[1];
                if target == 0 {
                    0
                } else if cap <= 1 {
                    cap
                } else {
                    let n = cap - 1;
                    let shift = 63 - n.leading_zeros() as u64;
                    let mut step = 1u64 << shift;
                    let mut pos = 0u64;
                    let mut sum = 0u64;
                    while step > 0 {
                        let next = pos + step;
                        if next < cap {
                            let v = buf[next as usize];
                            if v < target - sum {
                                sum += v;
                                pos = next;
                            }
                        }
                        step >>= 1;
                    }
                    pos + 1
                }
            }
        };
        acc = mix(acc, ans);
    }
    acc
}

fn fenwick_linked(buf: &mut [u64], ops: &[u64]) -> u64 {
    let mut acc = 0u64;
    for op in ops.chunks_exact(3) {
        let ans = match op[0] {
            FENWICK_ADD => owned::fenwick_add(buf, op[1], op[2]),
            FENWICK_SUM => owned::fenwick_prefix_sum(buf, op[1]),
            _ => owned::fenwick_lower_bound(buf, op[1]),
        };
        acc = mix(acc, ans);
    }
    acc
}

// ---------------------------------------------------------------------------
// 64-ary BitTree (2-level L1 vEB-lite, universe [0, 4096))

const BT_INS: u64 = 0;
const BT_REM: u64 = 1;
const BT_NEXT: u64 = 2;
const BT_PREV: u64 = 3;

fn bittree_workloads() -> Vec<Workload> {
    let mut out = Vec::new();
    let mut rng = XorShift(0xb177_2ee0);

    // Sparse (~128 keys) predecessor/successor queries
    let mut sparse_ops = Vec::with_capacity(2 * (128 + 8192));
    for _ in 0..128 {
        sparse_ops.extend([BT_INS, rng.below(4096)]);
    }
    for _ in 0..8192 {
        let q = rng.below(4096);
        sparse_ops.extend([if rng.below(2) == 0 { BT_NEXT } else { BT_PREV }, q]);
    }
    out.push(Workload {
        name: "sparse/4096".to_string(),
        buffer: vec![0u64; 65],
        units: (sparse_ops.len() / 2) as u64,
        ops: sparse_ops,
    });

    // Dense (~2048 keys) predecessor/successor queries
    let mut dense_ops = Vec::with_capacity(2 * (2048 + 8192));
    for i in 0..2048 {
        dense_ops.extend([BT_INS, (i * 2) as u64]);
    }
    for _ in 0..8192 {
        let q = rng.below(4096);
        dense_ops.extend([if rng.below(2) == 0 { BT_NEXT } else { BT_PREV }, q]);
    }
    out.push(Workload {
        name: "dense/4096".to_string(),
        buffer: vec![0u64; 65],
        units: (dense_ops.len() / 2) as u64,
        ops: dense_ops,
    });

    // Mixed churn: insert / remove / next_ge / prev_le
    let mut churn_ops = Vec::with_capacity(2 * 8192);
    for _ in 0..8192 {
        let kind = rng.below(4);
        churn_ops.extend([kind, rng.below(4096)]);
    }
    out.push(Workload {
        name: "churn/4096".to_string(),
        buffer: vec![0u64; 65],
        units: 8192,
        ops: churn_ops,
    });

    out
}

fn bittree_rust(buf: &mut [u64], ops: &[u64]) -> u64 {
    let mut acc = 0u64;
    for op in ops.chunks_exact(2) {
        let x = op[1];
        let ans = match op[0] {
            BT_INS => {
                if buf.len() < 65 || x >= 4096 {
                    0
                } else {
                    let w = (x >> 6) as usize;
                    let bit = 1u64 << (x & 63);
                    let old = buf[w + 1];
                    let new = old | bit;
                    if new == old {
                        0
                    } else {
                        buf[w + 1] = new;
                        buf[0] |= 1u64 << w;
                        1
                    }
                }
            }
            BT_REM => {
                if buf.len() < 65 || x >= 4096 {
                    0
                } else {
                    let w = (x >> 6) as usize;
                    let bit = 1u64 << (x & 63);
                    let old = buf[w + 1];
                    if (old & bit) == 0 {
                        0
                    } else {
                        let new = old & !bit;
                        buf[w + 1] = new;
                        if new == 0 {
                            buf[0] &= !(1u64 << w);
                        }
                        1
                    }
                }
            }
            BT_NEXT => {
                if buf.len() < 65 || x >= 4096 {
                    4096
                } else {
                    let w = (x >> 6) as usize;
                    let b = x & 63;
                    let masked = buf[w + 1] & (u64::MAX << b);
                    if masked != 0 {
                        ((w as u64) << 6) + masked.trailing_zeros() as u64
                    } else if w == 63 {
                        4096
                    } else {
                        let sum_hi = buf[0] & (u64::MAX << (w + 1));
                        if sum_hi == 0 {
                            4096
                        } else {
                            let w2 = sum_hi.trailing_zeros() as usize;
                            let leaf2 = buf[w2 + 1];
                            if leaf2 == 0 { 4096 } else { ((w2 as u64) << 6) + leaf2.trailing_zeros() as u64 }
                        }
                    }
                }
            }
            _ => {
                if buf.len() < 65 {
                    4096
                } else {
                    let xc = x.min(4095);
                    let w = (xc >> 6) as usize;
                    let b = xc & 63;
                    let masked = buf[w + 1] & (u64::MAX >> (63 - b));
                    if masked != 0 {
                        ((w as u64) << 6) + (63 - masked.leading_zeros() as u64)
                    } else if w == 0 {
                        4096
                    } else {
                        let sum_lo = buf[0] & (u64::MAX >> (64 - w));
                        if sum_lo == 0 {
                            4096
                        } else {
                            let w2 = (63 - sum_lo.leading_zeros()) as usize;
                            let leaf2 = buf[w2 + 1];
                            if leaf2 == 0 { 4096 } else { ((w2 as u64) << 6) + (63 - leaf2.leading_zeros() as u64) }
                        }
                    }
                }
            }
        };
        acc = mix(acc, ans);
    }
    acc
}

fn bittree_std(_buf: &mut [u64], ops: &[u64]) -> u64 {
    let mut set = BTreeSet::<u64>::new();
    let mut acc = 0u64;
    for op in ops.chunks_exact(2) {
        let x = op[1];
        let ans = match op[0] {
            BT_INS => if x < 4096 { u64::from(set.insert(x)) } else { 0 },
            BT_REM => if x < 4096 { u64::from(set.remove(&x)) } else { 0 },
            BT_NEXT => if x < 4096 { set.range(x..).next().copied().unwrap_or(4096) } else { 4096 },
            _ => set.range(..=x.min(4095)).next_back().copied().unwrap_or(4096),
        };
        acc = mix(acc, ans);
    }
    acc
}

fn bittree_linked(buf: &mut [u64], ops: &[u64]) -> u64 {
    let mut acc = 0u64;
    for op in ops.chunks_exact(2) {
        let ans = match op[0] {
            BT_INS => owned::bittree_insert(buf, op[1]),
            BT_REM => owned::bittree_remove(buf, op[1]),
            BT_NEXT => owned::bittree_next_ge(buf, op[1]),
            _ => owned::bittree_prev_le(buf, op[1]),
        };
        acc = mix(acc, ans);
    }
    acc
}

// ---------------------------------------------------------------------------
// Robin-Hood HashMap (same workload shapes as `ds/swiss` for direct comparison)

const RH_GET: u64 = 0;
const RH_INS: u64 = 1;
const RH_REM: u64 = 2;

fn robin_hood_workloads() -> Vec<Workload> {
    let mut out = Vec::new();
    for cap in [256usize, 4096] {
        let load = (cap * 3) / 4; // 75% load factor (same as ds/swiss)
        let mut rng = XorShift(0x5377_6973_7354_626c ^ cap as u64);
        let keys: Vec<u64> = (0..load).map(|i| (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x1234_5678).collect();

        let mut hit_ops = Vec::with_capacity(3 * (load + 4 * cap));
        for (i, &k) in keys.iter().enumerate() {
            hit_ops.extend([RH_INS, k, (i as u64) + 1]);
        }
        for _ in 0..4 * cap {
            let k = keys[rng.below(load as u64) as usize];
            hit_ops.extend([RH_GET, k, 0]);
        }
        out.push(Workload {
            name: format!("lookup_hit/{cap}"),
            buffer: vec![0u64; cap * 3],
            units: (hit_ops.len() / 3) as u64,
            ops: hit_ops,
        });

        let mut miss_ops = Vec::with_capacity(3 * (load + 4 * cap));
        for (i, &k) in keys.iter().enumerate() {
            miss_ops.extend([RH_INS, k, (i as u64) + 1]);
        }
        for i in 0..4 * cap {
            let k = ((i + load + 100) as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9) ^ 0xdead_beef;
            miss_ops.extend([RH_GET, k, 0]);
        }
        out.push(Workload {
            name: format!("lookup_miss/{cap}"),
            buffer: vec![0u64; cap * 3],
            units: (miss_ops.len() / 3) as u64,
            ops: miss_ops,
        });

        let pool_sz = cap / 2;
        let pool: Vec<u64> = (0..pool_sz).map(|i| (i as u64).wrapping_mul(0x94d0_49bb_1331_11eb) ^ 0xfeed_face).collect();
        let mut churn_ops = Vec::with_capacity(3 * (pool_sz + 4 * cap));
        for (i, &k) in pool.iter().enumerate() {
            churn_ops.extend([RH_INS, k, (i as u64) + 1]);
        }
        for i in 0..4 * cap {
            let k = pool[rng.below(pool_sz as u64) as usize];
            let r = rng.below(10);
            if r < 4 {
                churn_ops.extend([RH_GET, k, 0]);
            } else if r < 7 {
                churn_ops.extend([RH_INS, k, (i as u64) + 10]);
            } else {
                churn_ops.extend([RH_REM, k, 0]);
            }
        }
        out.push(Workload {
            name: format!("churn/{cap}"),
            buffer: vec![0u64; cap * 3],
            units: (churn_ops.len() / 3) as u64,
            ops: churn_ops,
        });
    }
    out
}

#[inline(always)]
fn rh_hash_slot(key: u64, mask: u64) -> u64 {
    let hx = key.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    (hx ^ (hx >> 32)) & mask
}

fn robin_hood_rust(buf: &mut [u64], ops: &[u64]) -> u64 {
    let cap = buf.len() / 3;
    let (meta, kv) = buf.split_at_mut(cap);
    let cap_u = cap as u64;
    let mask = cap_u - 1;
    let mut size = 0u64;
    let mut acc = 0u64;
    for op in ops.chunks_exact(3) {
        let key = op[1];
        let val = op[2];
        let ans = match op[0] {
            RH_GET => {
                let mut idx = rh_hash_slot(key, mask);
                let mut tag = 1u64;
                let mut res = val;
                for _ in 0..cap {
                    let occ = meta[idx as usize];
                    if occ < tag {
                        break;
                    }
                    if occ == tag && kv[(idx << 1) as usize] == key {
                        res = kv[((idx << 1) + 1) as usize];
                        break;
                    }
                    idx = (idx + 1) & mask;
                    tag += 1;
                }
                res
            }
            RH_INS => {
                let mut idx = rh_hash_slot(key, mask);
                if size >= cap_u {
                    let mut tag = 1u64;
                    for _ in 0..cap {
                        let occ = meta[idx as usize];
                        if occ < tag {
                            break;
                        }
                        if occ == tag && kv[(idx << 1) as usize] == key {
                            kv[((idx << 1) + 1) as usize] = val;
                            break;
                        }
                        idx = (idx + 1) & mask;
                        tag += 1;
                    }
                    size
                } else {
                    let mut cur_k = key;
                    let mut cur_v = val;
                    let mut cur_tag = 1u64;
                    let mut inserted = false;
                    for _ in 0..cap {
                        let occ = meta[idx as usize];
                        if occ == 0 {
                            meta[idx as usize] = cur_tag;
                            kv[(idx << 1) as usize] = cur_k;
                            kv[((idx << 1) + 1) as usize] = cur_v;
                            size += 1;
                            break;
                        }
                        if !inserted && occ == cur_tag && kv[(idx << 1) as usize] == cur_k {
                            kv[((idx << 1) + 1) as usize] = cur_v;
                            break;
                        }
                        if occ < cur_tag {
                            let ok = kv[(idx << 1) as usize];
                            let ov = kv[((idx << 1) + 1) as usize];
                            meta[idx as usize] = cur_tag;
                            kv[(idx << 1) as usize] = cur_k;
                            kv[((idx << 1) + 1) as usize] = cur_v;
                            cur_tag = occ;
                            cur_k = ok;
                            cur_v = ov;
                            inserted = true;
                        }
                        idx = (idx + 1) & mask;
                        cur_tag += 1;
                    }
                    size
                }
            }
            _ => {
                let mut idx = rh_hash_slot(key, mask);
                let mut tag = 1u64;
                let mut found = false;
                for _ in 0..cap {
                    let occ = meta[idx as usize];
                    if occ < tag {
                        break;
                    }
                    if occ == tag && kv[(idx << 1) as usize] == key {
                        found = true;
                        break;
                    }
                    idx = (idx + 1) & mask;
                    tag += 1;
                }
                if found {
                    for _ in 0..cap {
                        let next = (idx + 1) & mask;
                        let nt = meta[next as usize];
                        if nt <= 1 {
                            meta[idx as usize] = 0;
                            break;
                        }
                        meta[idx as usize] = nt - 1;
                        kv[(idx << 1) as usize] = kv[(next << 1) as usize];
                        kv[((idx << 1) + 1) as usize] = kv[((next << 1) + 1) as usize];
                        idx = next;
                    }
                    size = size.saturating_sub(1);
                }
                size
            }
        };
        acc = mix(acc, ans);
    }
    acc
}

fn robin_hood_linked(buf: &mut [u64], ops: &[u64]) -> u64 {
    let cap = buf.len() / 3;
    let (meta, kv) = buf.split_at_mut(cap);
    let mut size = 0u64;
    let mut acc = 0u64;
    for op in ops.chunks_exact(3) {
        let ans = match op[0] {
            RH_GET => owned::rh_get_or(meta, kv, op[1], op[2]),
            RH_INS => {
                size = owned::rh_insert(meta, kv, size, op[1], op[2]);
                size
            }
            _ => {
                size = owned::rh_remove(meta, kv, size, op[1]);
                size
            }
        };
        acc = mix(acc, ans);
    }
    acc
}

// ---------------------------------------------------------------------------
// IndexedMinHeap (Briggs–Torczon addressable binary min-heap)

const IH_INS: u64 = 0;
const IH_DEC: u64 = 1;
const IH_POP: u64 = 2;

fn iheap_empty_buffer(cap: usize) -> Vec<u64> {
    let mut buf = vec![0u64; cap * 3];
    for p in &mut buf[2 * cap..3 * cap] {
        *p = cap as u64;
    }
    buf
}

fn indexed_heap_workloads() -> Vec<Workload> {
    let mut out = Vec::new();
    for cap in [256usize, 4096] {
        let mut rng = XorShift(0x14ea_9000 ^ cap as u64);

        // Dijkstra-style workload: insert all nodes with large unique priorities,
        // perform 3*cap decrease_key relaxations, then drain via pop_min.
        let mut dijk_ops = Vec::with_capacity(3 * (cap + 3 * cap + cap));
        for k in 0..cap as u64 {
            let p = ((rng.below(50_000) + 50_000) << 16) | k;
            dijk_ops.extend([IH_INS, k, p]);
        }
        for _ in 0..3 * cap {
            let k = rng.below(cap as u64);
            let p = (rng.below(100_000) << 16) | k;
            dijk_ops.extend([IH_DEC, k, p]);
        }
        for _ in 0..cap {
            dijk_ops.extend([IH_POP, 0, 0]);
        }
        out.push(Workload {
            name: format!("dijkstra/{cap}"),
            buffer: iheap_empty_buffer(cap),
            units: (dijk_ops.len() / 3) as u64,
            ops: dijk_ops,
        });

        // Interleaved churn: insert / decrease_key / pop_min with unique priorities
        let mut churn_ops = Vec::with_capacity(3 * (cap / 2 + 4 * cap));
        for k in 0..(cap / 2) as u64 {
            let p = ((rng.below(50_000) + 50_000) << 16) | k;
            churn_ops.extend([IH_INS, k, p]);
        }
        for _ in 0..4 * cap {
            let r = rng.below(10);
            let k = rng.below(cap as u64);
            if r < 3 {
                let p = ((rng.below(50_000) + 50_000) << 16) | k;
                churn_ops.extend([IH_INS, k, p]);
            } else if r < 7 {
                let p = (rng.below(100_000) << 16) | k;
                churn_ops.extend([IH_DEC, k, p]);
            } else {
                churn_ops.extend([IH_POP, 0, 0]);
            }
        }
        out.push(Workload {
            name: format!("churn/{cap}"),
            buffer: iheap_empty_buffer(cap),
            units: (churn_ops.len() / 3) as u64,
            ops: churn_ops,
        });
    }
    out
}

fn indexed_heap_rust(buf: &mut [u64], ops: &[u64]) -> u64 {
    let cap = buf.len() / 3;
    let two_cap = cap * 2;
    let cap_u = cap as u64;
    let mut size = 0usize;
    let mut acc = 0u64;
    for op in ops.chunks_exact(3) {
        let ans = match op[0] {
            IH_INS => {
                let key = op[1] as usize;
                let prio = op[2];
                if key < cap && size < cap {
                    let cur_pos = buf[two_cap + key] as usize;
                    if !(cur_pos < size && buf[cur_pos] == key as u64) {
                        let mut idx = size;
                        while idx > 0 {
                            let parent = (idx - 1) >> 1;
                            let p_prio = buf[cap + parent];
                            if prio >= p_prio {
                                break;
                            }
                            let p_key = buf[parent] as usize;
                            buf[idx] = p_key as u64;
                            buf[cap + idx] = p_prio;
                            buf[two_cap + p_key] = idx as u64;
                            idx = parent;
                        }
                        buf[idx] = key as u64;
                        buf[cap + idx] = prio;
                        buf[two_cap + key] = idx as u64;
                        size += 1;
                    }
                }
                size as u64
            }
            IH_DEC => {
                let key = op[1] as usize;
                let new_prio = op[2];
                let p = buf[two_cap + key] as usize;
                if p < size && buf[p] == key as u64 && new_prio < buf[cap + p] {
                    let mut idx = p;
                    while idx > 0 {
                        let parent = (idx - 1) >> 1;
                        let p_prio = buf[cap + parent];
                        if new_prio >= p_prio {
                            break;
                        }
                        let p_key = buf[parent] as usize;
                        buf[idx] = p_key as u64;
                        buf[cap + idx] = p_prio;
                        buf[two_cap + p_key] = idx as u64;
                        idx = parent;
                    }
                    buf[idx] = key as u64;
                    buf[cap + idx] = new_prio;
                    buf[two_cap + key] = idx as u64;
                    1
                } else {
                    0
                }
            }
            _ => {
                if size == 0 {
                    0
                } else {
                    let min_key = buf[0];
                    let last = size - 1;
                    buf[two_cap + min_key as usize] = cap_u;
                    if last > 0 {
                        let lk = buf[last];
                        let lp = buf[cap + last];
                        let mut idx = 0usize;
                        loop {
                            let left = (idx << 1) + 1;
                            if left >= last {
                                break;
                            }
                            let mut best = left;
                            let mut best_prio = buf[cap + left];
                            let right = left + 1;
                            if right < last && buf[cap + right] < best_prio {
                                best = right;
                                best_prio = buf[cap + right];
                            }
                            if best_prio >= lp {
                                break;
                            }
                            let bk = buf[best];
                            buf[idx] = bk;
                            buf[cap + idx] = best_prio;
                            buf[two_cap + bk as usize] = idx as u64;
                            idx = best;
                        }
                        buf[idx] = lk;
                        buf[cap + idx] = lp;
                        buf[two_cap + lk as usize] = idx as u64;
                    }
                    size = last;
                    min_key ^ (size as u64)
                }
            }
        };
        acc = mix(acc, ans);
    }
    acc
}

fn indexed_heap_std(buf: &mut [u64], ops: &[u64]) -> u64 {
    let cap = buf.len() / 3;
    let mut cur_prio = vec![u64::MAX; cap];
    let mut heap = BinaryHeap::<Reverse<(u64, u64)>>::with_capacity(cap * 2);
    let mut size = 0u64;
    let mut acc = 0u64;
    for op in ops.chunks_exact(3) {
        let ans = match op[0] {
            IH_INS => {
                let k = op[1] as usize;
                let p = op[2];
                if cur_prio[k] == u64::MAX {
                    cur_prio[k] = p;
                    heap.push(Reverse((p, op[1])));
                    size += 1;
                }
                size
            }
            IH_DEC => {
                let k = op[1] as usize;
                let p = op[2];
                if cur_prio[k] != u64::MAX && p < cur_prio[k] {
                    cur_prio[k] = p;
                    heap.push(Reverse((p, op[1])));
                    1
                } else {
                    0
                }
            }
            _ => {
                if size == 0 {
                    0
                } else {
                    let min_key = loop {
                        let Reverse((p, k)) = heap.pop().unwrap();
                        if cur_prio[k as usize] == p {
                            cur_prio[k as usize] = u64::MAX;
                            break k;
                        }
                    };
                    size -= 1;
                    min_key ^ size
                }
            }
        };
        acc = mix(acc, ans);
    }
    acc
}

fn indexed_heap_linked(buf: &mut [u64], ops: &[u64]) -> u64 {
    let cap = (buf.len() / 3) as u64;
    let mut size = 0u64;
    let mut acc = 0u64;
    for op in ops.chunks_exact(3) {
        let ans = match op[0] {
            IH_INS => {
                size = owned::iheap_insert(buf, cap, size, op[1], op[2]);
                size
            }
            IH_DEC => owned::iheap_decrease_key(buf, cap, size, op[1], op[2]),
            _ => {
                if size == 0 {
                    0
                } else {
                    let min_key = buf[0];
                    size = owned::iheap_pop_min(buf, cap, size);
                    min_key ^ size
                }
            }
        };
        acc = mix(acc, ans);
    }
    acc
}

// ---------------------------------------------------------------------------
// Iterative flat 2n SegTree (sum and min)

const SEG_SUM_SET: u64 = 0;
const SEG_SUM_QRY: u64 = 1;
const SEG_MIN_SET: u64 = 2;
const SEG_MIN_QRY: u64 = 3;

fn segtree_workloads() -> Vec<Workload> {
    let mut out = Vec::new();
    for n in [256usize, 4096, 65536] {
        let mut rng = XorShift(0x5e97_2ee0 ^ n as u64);

        // Sum mixed updates + range queries
        let mut sum_init = vec![0u64; 2 * n];
        for i in 0..n {
            sum_init[n + i] = rng.below(1024) + 1;
        }
        for i in (1..n).rev() {
            sum_init[i] = sum_init[2 * i] + sum_init[2 * i + 1];
        }
        let n_ops = 8192usize;
        let mut sum_ops = Vec::with_capacity(n_ops * 3);
        for _ in 0..n_ops {
            if rng.below(3) == 0 {
                sum_ops.extend([SEG_SUM_SET, rng.below(n as u64), rng.below(1024) + 1]);
            } else {
                let a = rng.below(n as u64);
                let b = rng.below(n as u64);
                let (l, r) = if a <= b { (a, b + 1) } else { (b, a + 1) };
                sum_ops.extend([SEG_SUM_QRY, l, r]);
            }
        }
        out.push(Workload {
            name: format!("sum/{n}"),
            buffer: sum_init,
            units: n_ops as u64,
            ops: sum_ops,
        });

        // Min mixed updates + range queries
        let mut min_init = vec![u64::MAX; 2 * n];
        for i in 0..n {
            min_init[n + i] = rng.below(100_000);
        }
        for i in (1..n).rev() {
            min_init[i] = min_init[2 * i].min(min_init[2 * i + 1]);
        }
        let mut min_ops = Vec::with_capacity(n_ops * 3);
        for _ in 0..n_ops {
            if rng.below(3) == 0 {
                min_ops.extend([SEG_MIN_SET, rng.below(n as u64), rng.below(100_000)]);
            } else {
                let a = rng.below(n as u64);
                let b = rng.below(n as u64);
                let (l, r) = if a <= b { (a, b + 1) } else { (b, a + 1) };
                min_ops.extend([SEG_MIN_QRY, l, r]);
            }
        }
        out.push(Workload {
            name: format!("min/{n}"),
            buffer: min_init,
            units: n_ops as u64,
            ops: min_ops,
        });
    }
    out
}

fn segtree_rust(buf: &mut [u64], ops: &[u64]) -> u64 {
    let n = (buf.len() >> 1) as u64;
    let mut acc = 0u64;
    for op in ops.chunks_exact(3) {
        let ans = match op[0] {
            SEG_SUM_SET => {
                let idx = op[1];
                if idx < n {
                    let mut p = (n + idx) as usize;
                    buf[p] = op[2];
                    while p > 1 {
                        let parent = p >> 1;
                        buf[parent] = buf[p].wrapping_add(buf[p ^ 1]);
                        p = parent;
                    }
                    1
                } else {
                    0
                }
            }
            SEG_SUM_QRY => {
                let hi = op[2].min(n);
                if op[1] < hi {
                    let mut l = (op[1] + n) as usize;
                    let mut r = (hi + n) as usize;
                    let mut res = 0u64;
                    while l < r {
                        if (l & 1) != 0 {
                            res = res.wrapping_add(buf[l]);
                            l += 1;
                        }
                        if (r & 1) != 0 {
                            r -= 1;
                            res = res.wrapping_add(buf[r]);
                        }
                        l >>= 1;
                        r >>= 1;
                    }
                    res
                } else {
                    0
                }
            }
            SEG_MIN_SET => {
                let idx = op[1];
                if idx < n {
                    let mut p = (n + idx) as usize;
                    buf[p] = op[2];
                    while p > 1 {
                        let parent = p >> 1;
                        buf[parent] = buf[p].min(buf[p ^ 1]);
                        p = parent;
                    }
                    1
                } else {
                    0
                }
            }
            _ => {
                let hi = op[2].min(n);
                if op[1] < hi {
                    let mut l = (op[1] + n) as usize;
                    let mut r = (hi + n) as usize;
                    let mut res = u64::MAX;
                    while l < r {
                        if (l & 1) != 0 {
                            res = res.min(buf[l]);
                            l += 1;
                        }
                        if (r & 1) != 0 {
                            r -= 1;
                            res = res.min(buf[r]);
                        }
                        l >>= 1;
                        r >>= 1;
                    }
                    res
                } else {
                    u64::MAX
                }
            }
        };
        acc = mix(acc, ans);
    }
    acc
}

fn segtree_linked(buf: &mut [u64], ops: &[u64]) -> u64 {
    let mut acc = 0u64;
    for op in ops.chunks_exact(3) {
        let ans = match op[0] {
            SEG_SUM_SET => owned::segtree_sum_set(buf, op[1], op[2]),
            SEG_SUM_QRY => owned::segtree_sum_query(buf, op[1], op[2]),
            SEG_MIN_SET => owned::segtree_min_set(buf, op[1], op[2]),
            _ => owned::segtree_min_query(buf, op[1], op[2]),
        };
        acc = mix(acc, ans);
    }
    acc
}

// ---------------------------------------------------------------------------
// Implicit Static B-Tree / S-Tree (B = 8, 64-byte cache-line nodes)
// Uses the exact same RNG, keys, sizes, and queries as `ds/eytzinger`!

fn stree_fill(sorted: &[u64], stree: &mut [u64], num_nodes: usize, node: usize, cursor: &mut usize) {
    if node < num_nodes {
        for j in 0..8 {
            stree_fill(sorted, stree, num_nodes, node * 9 + j + 1, cursor);
            stree[node * 8 + j] = sorted[*cursor];
            *cursor += 1;
        }
        stree_fill(sorted, stree, num_nodes, node * 9 + 9, cursor);
    }
}

fn stree_pack_buffer(sorted: &[u64]) -> Vec<u64> {
    let n = sorted.len();
    debug_assert_eq!(n % 8, 0);
    let num_nodes = n / 8;
    let mut stree = vec![0u64; n];
    let mut cursor = 0usize;
    stree_fill(sorted, &mut stree, num_nodes, 0, &mut cursor);
    let mut buf = Vec::with_capacity(2 * n + 1);
    buf.push(n as u64);
    buf.extend_from_slice(sorted);
    buf.extend_from_slice(&stree);
    buf
}

fn stree_workloads() -> Vec<Workload> {
    let mut out = Vec::new();
    for n in EYTZ_SIZES {
        let mut rng = XorShift(0x736f_6d65_7073_6575 ^ n as u64);
        let mut sorted: Vec<u64> = (0..n).map(|_| rng.next() & 0x00ff_ffff_ffff_fffe).collect();
        sorted.sort_unstable();
        let buffer = stree_pack_buffer(&sorted);

        let mut random_ops = Vec::with_capacity(EYTZ_QUERIES);
        for i in 0..EYTZ_QUERIES {
            let q = if i == 0 {
                0
            } else if i == 1 {
                u64::MAX
            } else if (rng.next() & 1) == 0 {
                sorted[rng.below(n as u64) as usize]
            } else {
                sorted[rng.below(n as u64) as usize].wrapping_add(1)
            };
            random_ops.push(q);
        }
        out.push(Workload {
            name: format!("random/{n}"),
            buffer: buffer.clone(),
            units: random_ops.len() as u64,
            ops: random_ops,
        });

        let mut skewed_ops = Vec::with_capacity(EYTZ_QUERIES);
        for _ in 0..EYTZ_QUERIES {
            let idx = if rng.below(5) < 4 {
                rng.below(16.min(n as u64)) as usize
            } else {
                rng.below(n as u64) as usize
            };
            skewed_ops.push(sorted[idx]);
        }
        out.push(Workload {
            name: format!("skewed/{n}"),
            buffer,
            units: skewed_ops.len() as u64,
            ops: skewed_ops,
        });
    }
    out
}

fn stree_rust(buf: &mut [u64], ops: &[u64]) -> u64 {
    let n = buf[0] as usize;
    let stree = &buf[1 + n..];
    let num_nodes = n >> 3;
    let mut acc = 0u64;
    for &x in ops {
        let mut node = 0usize;
        let mut ans = n;
        while node < num_nodes {
            let base = node << 3;
            let mut j = 0usize;
            j += usize::from(stree[base] < x);
            j += usize::from(stree[base + 1] < x);
            j += usize::from(stree[base + 2] < x);
            j += usize::from(stree[base + 3] < x);
            j += usize::from(stree[base + 4] < x);
            j += usize::from(stree[base + 5] < x);
            j += usize::from(stree[base + 6] < x);
            j += usize::from(stree[base + 7] < x);
            if j < 8 {
                ans = base + j;
            }
            node = (node << 3) + node + j + 1;
        }
        let val = if ans < n { stree[ans] } else { u64::MAX };
        acc = mix(acc, val);
    }
    acc
}

fn stree_std(buf: &mut [u64], ops: &[u64]) -> u64 {
    let n = buf[0] as usize;
    let sorted = &buf[1..1 + n];
    let mut acc = 0u64;
    for &x in ops {
        let idx = sorted.partition_point(|&v| v < x);
        let val = if idx < n { sorted[idx] } else { u64::MAX };
        acc = mix(acc, val);
    }
    acc
}

fn stree_linked(buf: &mut [u64], ops: &[u64]) -> u64 {
    let n = buf[0] as usize;
    let stree = &buf[1 + n..];
    let mut acc = 0u64;
    for &x in ops {
        let pos = owned::stree_lower_bound(stree, x) as usize;
        let val = if pos < n { stree[pos] } else { u64::MAX };
        acc = mix(acc, val);
    }
    acc
}

// ---------------------------------------------------------------------------
// 3-Partition Xor8 Filter (branchless static membership rejector)

#[inline(always)]
fn xor8_mix_bench(seed: u64, x: u64) -> u64 {
    let a = x.wrapping_add(seed).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let b = (a ^ (a >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    b ^ (b >> 27)
}

#[inline(always)]
fn xor8_slots_fp_bench(block_len: usize, seed: u64, x: u64) -> (usize, usize, usize, u8) {
    let mask = (block_len - 1) as u64;
    let h = xor8_mix_bench(seed, x);
    let h0 = (h & mask) as usize;
    let h1 = block_len + (((h >> 16) & mask) as usize);
    let h2 = 2 * block_len + (((h >> 32) & mask) as usize);
    let fp = ((h >> 48) & 0xff) as u8;
    (h0, h1, h2, fp)
}

fn xor8_build_bench(keys: &[u64], block_len: usize) -> (u64, Vec<u8>) {
    let total = 3 * block_len;
    for seed in 0..64u64 {
        let mut deg = vec![0u32; total];
        let mut xork = vec![0u64; total];
        for &k in keys {
            let (h0, h1, h2, _) = xor8_slots_fp_bench(block_len, seed, k);
            deg[h0] += 1;
            xork[h0] ^= k;
            deg[h1] += 1;
            xork[h1] ^= k;
            deg[h2] += 1;
            xork[h2] ^= k;
        }
        let mut queue: Vec<usize> = (0..total).filter(|&s| deg[s] == 1).collect();
        let mut stack: Vec<(u64, usize)> = Vec::with_capacity(keys.len());
        let mut head = 0usize;
        while head < queue.len() {
            let s = queue[head];
            head += 1;
            if deg[s] != 1 {
                continue;
            }
            let k = xork[s];
            stack.push((k, s));
            let (h0, h1, h2, _) = xor8_slots_fp_bench(block_len, seed, k);
            for slot in [h0, h1, h2] {
                deg[slot] -= 1;
                xork[slot] ^= k;
                if deg[slot] == 1 {
                    queue.push(slot);
                }
            }
        }
        if stack.len() == keys.len() {
            let mut fps = vec![0u8; total];
            for &(k, s) in stack.iter().rev() {
                let (h0, h1, h2, fp) = xor8_slots_fp_bench(block_len, seed, k);
                fps[s] = 0;
                fps[s] = fp ^ fps[h0] ^ fps[h1] ^ fps[h2];
            }
            return (seed, fps);
        }
    }
    panic!("xor8_build_bench failed for n={}", keys.len());
}

fn xor8_pack_buffer(block_len: usize, seed: u64, fps: &[u8]) -> Vec<u64> {
    let mut buf = Vec::with_capacity(2 + (fps.len() + 7) / 8);
    buf.push(block_len as u64);
    buf.push(seed);
    for chunk in fps.chunks(8) {
        let mut bytes = [0u8; 8];
        bytes[..chunk.len()].copy_from_slice(chunk);
        buf.push(u64::from_le_bytes(bytes));
    }
    buf
}

fn xor8_unpack_fps(buf: &[u64], block_len: usize) -> Vec<u8> {
    let total = 3 * block_len;
    let mut fps = Vec::with_capacity(total + 8);
    for &w in &buf[2..] {
        fps.extend_from_slice(&w.to_le_bytes());
    }
    fps.truncate(total);
    fps
}

fn xor_filter_workloads() -> Vec<Workload> {
    let mut out = Vec::new();
    for (n, block_len) in [(1024usize, 512usize), (32_768, 16_384)] {
        let mut rng = XorShift(0x2028_f100 ^ n as u64);
        let mut keys = Vec::with_capacity(n);
        let mut seen = HashSet::with_capacity(n);
        while keys.len() < n {
            let k = rng.next();
            if seen.insert(k) {
                keys.push(k);
            }
        }
        let (seed, fps) = xor8_build_bench(&keys, block_len);
        let buffer = xor8_pack_buffer(block_len, seed, &fps);
        let n_queries = 32_768usize;

        let mut hit_ops = Vec::with_capacity(n_queries);
        for _ in 0..n_queries {
            hit_ops.push(keys[rng.below(n as u64) as usize]);
        }
        out.push(Workload {
            name: format!("hit/{n}"),
            buffer: buffer.clone(),
            units: n_queries as u64,
            ops: hit_ops,
        });

        let mut miss_ops = Vec::with_capacity(n_queries);
        for _ in 0..n_queries {
            miss_ops.push(rng.next() ^ 0xa5a5_5a5a_1234_5678);
        }
        out.push(Workload {
            name: format!("miss/{n}"),
            buffer,
            units: n_queries as u64,
            ops: miss_ops,
        });
    }
    out
}

fn xor_filter_rust(buf: &mut [u64], ops: &[u64]) -> u64 {
    let block_len = buf[0] as usize;
    let seed = buf[1];
    let fps = xor8_unpack_fps(buf, block_len);
    let mut acc = 0u64;
    for &x in ops {
        let (h0, h1, h2, fp) = xor8_slots_fp_bench(block_len, seed, x);
        let ans = u64::from((fps[h0] ^ fps[h1] ^ fps[h2]) == fp);
        acc = mix(acc, ans);
    }
    acc
}

fn xor_filter_linked(buf: &mut [u64], ops: &[u64]) -> u64 {
    let block_len = buf[0];
    let seed = buf[1];
    let fps = xor8_unpack_fps(buf, block_len as usize);
    let mut acc = 0u64;
    for &x in ops {
        let ans = owned::xor8_has(&fps, block_len, seed, x);
        acc = mix(acc, ans);
    }
    acc
}

// ---------------------------------------------------------------------------
// Generational ABA-Safe SlotMap

const SM_INS: u64 = 0;
const SM_GET: u64 = 1;
const SM_REM: u64 = 2;

fn slot_map_empty_buffer(cap: usize) -> Vec<u64> {
    let mut buf = vec![0u64; 2 * cap + 2];
    buf[2 * cap + 1] = cap as u64;
    buf
}

fn slot_map_workloads() -> Vec<Workload> {
    let mut out = Vec::new();
    for cap in [256usize, 4096] {
        let mut rng = XorShift(0x5107_9a00 ^ cap as u64);
        // Simulate generation evolution offline so ops encode exact handles for deterministic replay.
        let mut gens = vec![0u64; cap];
        let mut free_stack = Vec::<usize>::new();
        let mut bump = 0usize;
        let mut live = Vec::<(usize, u64)>::new();
        let mut stale = Vec::<u64>::new();

        let n_ops = 4 * cap;
        let mut ops = Vec::with_capacity(3 * (cap / 2 + n_ops));
        for i in 0..cap / 2 {
            let slot = bump;
            bump += 1;
            let h = (gens[slot] << 32) | (slot as u64);
            live.push((slot, h));
            ops.extend([SM_INS, (i as u64) + 1, 0]);
        }
        for i in 0..n_ops {
            let r = rng.below(10);
            if r < 3 && (bump < cap || !free_stack.is_empty()) {
                let slot = free_stack.pop().unwrap_or_else(|| {
                    let s = bump;
                    bump += 1;
                    s
                });
                let h = (gens[slot] << 32) | (slot as u64);
                live.push((slot, h));
                ops.extend([SM_INS, (i as u64) + 100, 0]);
            } else if r < 6 && !live.is_empty() {
                let idx = rng.below(live.len() as u64) as usize;
                let (slot, h) = live.swap_remove(idx);
                gens[slot] = (gens[slot] + 1) & 0x7fff_ffff;
                free_stack.push(slot);
                stale.push(h);
                if stale.len() > 64 {
                    stale.swap_remove(0);
                }
                ops.extend([SM_REM, h, 0]);
            } else if !live.is_empty() && (stale.is_empty() || rng.below(4) != 0) {
                let (_, h) = live[rng.below(live.len() as u64) as usize];
                ops.extend([SM_GET, h, 0]);
            } else if !stale.is_empty() {
                let h = stale[rng.below(stale.len() as u64) as usize];
                ops.extend([SM_GET, h, 999]);
            }
        }
        out.push(Workload {
            name: format!("churn/{cap}"),
            buffer: slot_map_empty_buffer(cap),
            units: (ops.len() / 3) as u64,
            ops,
        });
    }
    out
}

fn slot_map_rust(buf: &mut [u64], ops: &[u64]) -> u64 {
    let cap = (buf.len() - 2) / 2;
    let two_cap = 2 * cap;
    let cap_u = cap as u64;
    let mut acc = 0u64;
    for op in ops.chunks_exact(3) {
        let ans = match op[0] {
            SM_INS => {
                let free_head = buf[two_cap + 1] as usize;
                if free_head < cap {
                    let next_free = buf[cap + free_head];
                    buf[two_cap + 1] = next_free;
                    let g = buf[free_head] >> 1;
                    buf[free_head] = (g << 1) | 1;
                    buf[cap + free_head] = op[1];
                    (g << 32) | (free_head as u64)
                } else {
                    let bump = buf[two_cap] as usize;
                    if bump < cap {
                        buf[two_cap] = (bump + 1) as u64;
                        let g = buf[bump] >> 1;
                        buf[bump] = (g << 1) | 1;
                        buf[cap + bump] = op[1];
                        (g << 32) | (bump as u64)
                    } else {
                        u64::MAX
                    }
                }
            }
            SM_GET => {
                let handle = op[1];
                let slot = (handle & 0xffff_ffff) as usize;
                let g = handle >> 32;
                if slot < cap && buf[slot] == ((g << 1) | 1) {
                    buf[cap + slot]
                } else {
                    op[2]
                }
            }
            _ => {
                let handle = op[1];
                let slot = (handle & 0xffff_ffff) as usize;
                let g = handle >> 32;
                if slot < cap && buf[slot] == ((g << 1) | 1) {
                    let next_gen = (g + 1) & 0x7fff_ffff;
                    buf[slot] = next_gen << 1;
                    let old_head = buf[two_cap + 1];
                    buf[cap + slot] = old_head;
                    buf[two_cap + 1] = slot as u64;
                    let _ = cap_u;
                    1
                } else {
                    0
                }
            }
        };
        acc = mix(acc, ans);
    }
    acc
}

fn slot_map_linked(buf: &mut [u64], ops: &[u64]) -> u64 {
    let cap = ((buf.len() - 2) / 2) as u64;
    let mut acc = 0u64;
    for op in ops.chunks_exact(3) {
        let ans = match op[0] {
            SM_INS => owned::slotmap_insert(buf, cap, op[1]),
            SM_GET => owned::slotmap_get_or(buf, cap, op[1], op[2]),
            _ => owned::slotmap_remove(buf, cap, op[1]),
        };
        acc = mix(acc, ans);
    }
    acc
}

// ---------------------------------------------------------------------------
// Power-of-Two Circular RingBuffer

const RB_PUSH: u64 = 0;
const RB_POP: u64 = 1;
const RB_PEEK: u64 = 2;

fn ring_buffer_workloads() -> Vec<Workload> {
    let mut out = Vec::new();
    for cap in [256usize, 4096] {
        let mut rng = XorShift(0x2196_b000 ^ cap as u64);
        let n_ops = 8192usize;
        let mut ops = Vec::with_capacity(2 * n_ops);
        let mut cur_len = 0usize;
        for i in 0..n_ops {
            let r = rng.below(10);
            if r < 4 {
                ops.extend([RB_PUSH, (i as u64) + 1]);
                if cur_len < cap {
                    cur_len += 1;
                }
            } else if r < 8 {
                ops.extend([RB_POP, 0]);
                if cur_len > 0 {
                    cur_len -= 1;
                }
            } else {
                let idx = if cur_len > 0 { rng.below(cur_len as u64) } else { 0 };
                ops.extend([RB_PEEK, idx]);
            }
        }
        out.push(Workload {
            name: format!("mixed/{cap}"),
            buffer: vec![0u64; cap + 2],
            units: n_ops as u64,
            ops,
        });
    }
    out
}

fn ring_buffer_rust(buf: &mut [u64], ops: &[u64]) -> u64 {
    let cap = buf.len() - 2;
    let mask = cap - 1;
    let mut acc = 0u64;
    for op in ops.chunks_exact(2) {
        let ans = match op[0] {
            RB_PUSH => {
                let len = buf[cap + 1] as usize;
                if len < cap {
                    let head = buf[cap] as usize;
                    buf[(head + len) & mask] = op[1];
                    buf[cap + 1] = (len + 1) as u64;
                    1
                } else {
                    0
                }
            }
            RB_POP => {
                let len = buf[cap + 1] as usize;
                if len > 0 {
                    let head = (buf[cap] as usize) & mask;
                    let v = buf[head];
                    buf[cap] = ((head + 1) & mask) as u64;
                    buf[cap + 1] = (len - 1) as u64;
                    v
                } else {
                    op[1]
                }
            }
            _ => {
                let len = buf[cap + 1] as usize;
                let idx = op[1] as usize;
                if idx < len {
                    let head = buf[cap] as usize;
                    buf[(head + idx) & mask]
                } else {
                    0
                }
            }
        };
        acc = mix(acc, ans);
    }
    acc
}

fn ring_buffer_std(buf: &mut [u64], ops: &[u64]) -> u64 {
    let cap = buf.len() - 2;
    let mut q = VecDeque::<u64>::with_capacity(cap);
    let mut acc = 0u64;
    for op in ops.chunks_exact(2) {
        let ans = match op[0] {
            RB_PUSH => {
                if q.len() < cap {
                    q.push_back(op[1]);
                    1
                } else {
                    0
                }
            }
            RB_POP => q.pop_front().unwrap_or(op[1]),
            _ => q.get(op[1] as usize).copied().unwrap_or(0),
        };
        acc = mix(acc, ans);
    }
    acc
}

fn ring_buffer_linked(buf: &mut [u64], ops: &[u64]) -> u64 {
    let cap = (buf.len() - 2) as u64;
    let mut acc = 0u64;
    for op in ops.chunks_exact(2) {
        let ans = match op[0] {
            RB_PUSH => owned::ring_push(buf, cap, op[1]),
            RB_POP => owned::ring_pop_or(buf, cap, op[1]),
            _ => owned::ring_peek_or(buf, cap, op[1], 0),
        };
        acc = mix(acc, ans);
    }
    acc
}
