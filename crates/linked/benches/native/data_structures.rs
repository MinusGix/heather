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
