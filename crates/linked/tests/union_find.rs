//! The linked `owned fn`s, called directly: `uf_find` and `uf_union` of
//! `lib/_tests/lang/ownership/owned_union_find_tests.hthr`, compiled by
//! `heather compile-owned --asm` (`generated/OWNED.tsv`, `generated/owned.rs`).
//!
//! Their certificate says the code answers the source function's meaning;
//! what it cannot reach is the platform around the call (the System V shim,
//! the assembler and linker, the precondition's closed form:
//! issues/owned-linked-closed-form-precondition.md). These are the checks on
//! that side:
//!
//! - against the source transcribed into Rust, read for read and write for
//!   write (`nth(i).unwrap_or(0)`, a total write), on arrays that are no
//!   forest at all, with indices and fuel past the end: the parent array
//!   after the call and the answer, exactly;
//! - against the module's own evaluated theorems (`uf_find_val`,
//!   `uf_find_halves`, `uf_union_val`, `uf_union_joins`, `uf_union_halves`);
//! - [`UnionFind`] against an independent reference, classes kept as labels,
//!   over random unions: the same partition, and every parent array a valid
//!   forest (`UfValid`), as `uf_union_spec` says;
//! - the empty array (a dangling pointer, read nowhere), and calls made from
//!   a thread with a small stack.
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use heather_linked::owned;
use heather_linked::union_find::UnionFind;

/// `uf_find` as the source reads: each step points `x` at its grandparent
/// and moves there, while fuel lasts.
fn find_source(parent: &mut [u64], n: u64, start: u64) -> u64 {
    let nth = |parent: &[u64], i: u64| usize::try_from(i).ok().and_then(|i| parent.get(i).copied()).unwrap_or(0);
    let (mut x, mut fuel) = (start, n);
    while 0 < fuel {
        let p = nth(parent, x);
        if p == x {
            break;
        }
        let g = nth(parent, p);
        if let Some(slot) = usize::try_from(x).ok().and_then(|x| parent.get_mut(x)) {
            *slot = g;
        }
        x = g;
        fuel -= 1;
    }
    x
}

/// `uf_union` as the source reads.
fn union_source(parent: &mut [u64], n: u64, a: u64, b: u64) -> u64 {
    let ra = find_source(parent, n, a);
    let rb = find_source(parent, n, b);
    let mut put = |i: u64, v: u64| if let Some(slot) = usize::try_from(i).ok().and_then(|i| parent.get_mut(i)) { *slot = v };
    if ra < rb {
        put(ra, rb);
        rb
    } else if rb < ra {
        put(rb, ra);
        ra
    } else {
        ra
    }
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 11
    }

    fn below(&mut self, n: u64) -> u64 {
        if n == 0 { 0 } else { self.next() % n }
    }
}

// The module's evaluated theorems, linked.
#[test]
fn the_modules_theorems_hold_linked() {
    let mut parent = vec![1, 2, 3, 3];
    assert_eq!(owned::uf_find(&mut parent, 4, 0), 3); // uf_find_val
    assert_eq!(parent, [2, 2, 3, 3]); // uf_find_halves
    let mut parent = vec![0, 1, 2, 3, 4];
    assert_eq!(owned::uf_union(&mut parent, 5, 0, 3), 3);
    assert_eq!(parent, [3, 1, 2, 3, 4]); // uf_union_val
    let mut parent = vec![1, 1, 3, 3];
    owned::uf_union(&mut parent, 4, 0, 2);
    assert_eq!(parent, [1, 3, 3, 3]); // uf_union_joins
    let mut parent = vec![1, 2, 3, 3, 4];
    assert_eq!(owned::uf_union(&mut parent, 5, 0, 4), 4);
    assert_eq!(parent, [2, 2, 3, 4, 4]); // uf_union_halves
}

// Any array, any start, any fuel: the code is the source, exactly.
#[test]
fn the_linked_code_is_the_source_on_any_array() {
    let mut rng = Rng(0x5eed);
    for round in 0..20_000 {
        let len = rng.below(12) as usize;
        // Parents mostly in range, some past it, some huge.
        let parent: Vec<u64> = (0..len).map(|_| match rng.below(10) {
            0 => rng.next(),
            1 => len as u64 + rng.below(3),
            _ => rng.below(len.max(1) as u64),
        }).collect();
        let n = match rng.below(4) { 0 => rng.below(64), 1 => 0, _ => len as u64 };
        let (a, b) = (rng.below(len as u64 + 2), rng.below(len as u64 + 2));
        let (mut linked, mut source) = (parent.clone(), parent.clone());
        assert_eq!(owned::uf_find(&mut linked, n, a), find_source(&mut source, n, a), "round {round}: uf_find({parent:?}, {n}, {a})");
        assert_eq!(linked, source, "round {round}: uf_find({parent:?}, {n}, {a}) after");
        let (mut linked, mut source) = (parent.clone(), parent.clone());
        assert_eq!(owned::uf_union(&mut linked, n, a, b), union_source(&mut source, n, a, b), "round {round}: uf_union({parent:?}, {n}, {a}, {b})");
        assert_eq!(linked, source, "round {round}: uf_union({parent:?}, {n}, {a}, {b}) after");
    }
    // Starts and parents at the top of the word.
    for start in [u64::MAX, u64::MAX - 1, 1 << 63] {
        let (mut linked, mut source) = (vec![u64::MAX, 0, 1 << 63], vec![u64::MAX, 0, 1 << 63]);
        assert_eq!(owned::uf_find(&mut linked, 3, start), find_source(&mut source, 3, start));
        assert_eq!(linked, source);
    }
}

// The empty array: its pointer dangles and is read nowhere.
#[test]
fn an_empty_array_is_read_nowhere() {
    let mut parent: Vec<u64> = Vec::new();
    for (n, x) in [(0, 0), (5, 0), (5, 3), (u64::MAX, 7)] {
        // Every read answers 0: from 0 the parent is itself; from elsewhere
        // one step lands there.
        assert_eq!(owned::uf_find(&mut parent, n.min(8), x), if n == 0 { x } else { 0 });
        assert_eq!(owned::uf_union(&mut parent, n.min(8), x, 0), if n == 0 { x.max(0) } else { 0 });
    }
    assert!(parent.is_empty());
}

/// The partition by labels: a union relabels one class wholesale.
struct Labels(Vec<usize>);

impl Labels {
    fn union(&mut self, a: usize, b: usize) {
        let (from, to) = (self.0[a], self.0[b]);
        for label in &mut self.0 {
            if *label == from {
                *label = to;
            }
        }
    }
}

/// `UfValid`: `n` parents, each below `n` and at or above its child.
fn valid(parent: &[u64]) -> bool {
    parent.iter().enumerate().all(|(i, &p)| p < parent.len() as u64 && (p == i as u64 || i as u64 <= p))
}

// The union-find against classes kept as labels: the same partition after
// every union, a valid forest throughout, and each union answering a root
// of the merged class.
#[test]
fn union_find_keeps_the_partition() {
    let mut rng = Rng(7);
    for n in [1usize, 2, 3, 8, 33, 200, 1000] {
        let mut uf = UnionFind::new(n);
        let mut labels = Labels((0..n).collect());
        for _ in 0..3 * n {
            let (a, b) = (rng.below(n as u64), rng.below(n as u64));
            let root = uf.union(a, b);
            labels.union(a as usize, b as usize);
            assert!(valid(uf.parents()), "n = {n}: {:?}", uf.parents());
            assert_eq!(uf.parents()[root as usize], root, "n = {n}: the union's answer is a root");
            assert_eq!((uf.find(a), uf.find(b)), (root, root), "n = {n}");
            for _ in 0..4 {
                let (x, y) = (rng.below(n as u64), rng.below(n as u64));
                assert_eq!(uf.same(x, y), labels.0[x as usize] == labels.0[y as usize], "n = {n}: {x} ~ {y}");
            }
        }
        // Every element's representative is its class's one root.
        let roots: Vec<u64> = (0..n as u64).map(|x| uf.find(x)).collect();
        for x in 0..n {
            for y in [0, x / 2, n - 1] {
                assert_eq!(roots[x] == roots[y], labels.0[x] == labels.0[y]);
            }
        }
    }
}

#[test]
#[should_panic(expected = "union-find element 4 is past 4")]
fn an_element_past_the_end_is_refused() {
    UnionFind::new(4).find(4);
}

// Called from a thread with a small stack: the room is the call's STACK
// bytes, and the program has no guarded call that could exit the process.
#[test]
fn a_small_stack_is_room_enough() {
    std::thread::Builder::new().stack_size(16 * 1024).spawn(|| {
        let mut uf = UnionFind::new(64);
        for i in 0..63 {
            uf.union(i, i + 1);
        }
        assert!((0..64).all(|x| uf.find(x) == 63));
    }).unwrap().join().unwrap();
}
