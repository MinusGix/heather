//! A union-find over `0..n` whose operations are Heather's `owned fn`s.
//!
//! `uf_find` and `uf_union` of
//! `lib/_tests/lang/ownership/owned_union_find_tests.hthr` are path-halving
//! union-find over a parent array, `&mut List<u64>`, compiled by `heather
//! compile-owned --asm` and linked (`generated/owned.rs`, from
//! `generated/OWNED.tsv`). Each file's bytes are certified by its
//! zero-axiom `EndToEnd` (docs/native/owned-native-cli.md §2): entered with
//! its arguments, the code answers the source function's meaning, the
//! parent array after the call included. What the source is proved to
//! mean is in the module itself, with no axioms:
//!
//! - `uf_find_spec`, `uf_find_root`: on a valid forest (`UfValid`: `n`
//!   parents, each below `n` and at or above its child), `uf_find` answers
//!   the start's root and leaves a valid forest with every element's root
//!   kept (path halving, `halve_root`);
//! - `uf_union_spec` (`Merged`): after `uf_union(p, n, a, b)` the roots of
//!   `a` and `b` agree, their two classes are one, and every other class is
//!   untouched.
//!
//! [`UnionFind`] keeps its array a valid forest by construction (the
//! identity, then only `uf_union`), which is the premise those theorems
//! need; the functions themselves are total on any array, as the source is
//! (a read past the end answers 0, a write past it is nothing), and
//! [`crate::owned`] exposes them as they are.

use crate::owned;

/// Disjoint sets of `0..n`, by path-halving union-find, every step of
/// which is the linked Heather code's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnionFind {
    parent: Vec<u64>,
}

impl UnionFind {
    /// `n` singletons: every element its own parent.
    pub fn new(n: usize) -> UnionFind {
        UnionFind { parent: (0..n as u64).collect() }
    }

    /// How many elements there are.
    pub fn len(&self) -> usize {
        self.parent.len()
    }

    pub fn is_empty(&self) -> bool {
        self.parent.is_empty()
    }

    /// The parent array: a root is its own parent, and every parent is at or
    /// above its child.
    pub fn parents(&self) -> &[u64] {
        &self.parent
    }

    fn element(&self, x: u64) -> u64 {
        assert!(x < self.parent.len() as u64, "union-find element {x} is past {}", self.parent.len());
        x
    }

    /// `x`'s representative, halving the path to it on the way. Panics where
    /// `x` is not below [`UnionFind::len`].
    pub fn find(&mut self, x: u64) -> u64 {
        let x = self.element(x);
        let n = self.parent.len() as u64;
        owned::uf_find(&mut self.parent, n, x)
    }

    /// Merge the classes of `a` and `b`, the smaller root under the larger,
    /// and answer the merged class's root. Panics where either is not below
    /// [`UnionFind::len`].
    pub fn union(&mut self, a: u64, b: u64) -> u64 {
        let (a, b) = (self.element(a), self.element(b));
        let n = self.parent.len() as u64;
        owned::uf_union(&mut self.parent, n, a, b)
    }

    /// Whether `a` and `b` are in one class.
    pub fn same(&mut self, a: u64, b: u64) -> bool {
        self.find(a) == self.find(b)
    }
}
