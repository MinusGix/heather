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
