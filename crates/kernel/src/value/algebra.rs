//! Successor-affine algebras, iterated over run programs.
//!
//! A `Nat` fold whose step does nothing to its induction hypothesis but
//! rearrange its components and put successors on them —
//! `λ k ih. su^q ih` (`add`, `twice`), `λ k ih. add(ih, a)` (`mul` by a
//! run), `λ k ih. ⟨su (π₁ ih), π₀ ih⟩` (the course-of-values window of
//! `half`) — is a function on tuples of naturals that can be iterated `c`
//! times without visiting `c` steps: it is an [`AffineTree`], iteration is
//! composition, and composition over a [`ContextProgram`] is one
//! multiplication per run and one composition per composed node.
//!
//! Nothing here knows how a step came to be classified as a tree; that is
//! the evaluator's probe (`eval/probe.rs`). Nothing here evaluates: the
//! tree is a piece of arithmetic with a reference semantics (its tests),
//! which is what makes it the trusted part small.
//!
//! Increments are programs, not integers: a run over `u64::MAX` successors
//! and another merge into one saturated run when they fit and compose
//! otherwise ([`ContextProgram::append`]), so no count overflows and no
//! iteration has to be declined for size.

use heather_numeral::Numeral;

use crate::rc::Rc;

use super::program::{ContextProgram, count_add, count_div_rem_u64, count_mul, count_sub};

/// A successor program: `Succ^{|p|}`. `None` is no successors.
pub type Increment = Option<Rc<ContextProgram<()>>>;

/// One projection out of a pair.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Proj {
    Fst,
    Snd,
}

/// A projection path from the induction hypothesis, outermost first.
pub type Path = Vec<Proj>;

/// What one application of an affine step makes of its induction
/// hypothesis `ih`, as a tree shaped like the fold's motive value.
#[derive(Clone, Debug)]
pub enum AffineTree {
    /// `Succ^{inc}(ih.path)`.
    Leaf { inc: Increment, path: Path },
    /// `Succ^{inc}(Zero)`: a closed literal, the same at every step.
    Lit { inc: Increment },
    Pair(Box<AffineTree>, Box<AffineTree>),
}

/// What the evaluator's probe (`eval/probe.rs`) made of a fold's step.
#[derive(Clone, Debug)]
pub enum FoldClass {
    /// Folds one step at a time.
    Opaque,
    /// `ih` does not occur in the step: one ordinary step is the whole
    /// fold, whatever the run, so the step is not probed
    /// (`eval/probe.rs`).
    Direct,
    /// One application of the step is `tree[ih]`. `uniform` means at every
    /// step; otherwise at every step but the innermost, whose `k` is the
    /// run's tail and was matched on.
    Affine { tree: AffineTree, uniform: bool },
    /// The step is a function that, at `Succ x`, is `Succ^{inc}(ih x)`:
    /// one constructor from each counter reduces to the same fold at both
    /// predecessors, under `inc` successors.
    Sync { inc: Increment },
}

/// `Succ^{a}(Succ^{b}(-))` as one increment.
pub fn add_increments(outer: &Increment, inner: &Increment) -> Increment {
    match (outer, inner) {
        (None, other) | (other, None) => other.clone(),
        (Some(a), Some(b)) => Some(ContextProgram::append(Rc::clone(a), Rc::clone(b))),
    }
}

impl AffineTree {
    /// The identity algebra: `ih` itself.
    pub fn identity() -> AffineTree {
        AffineTree::Leaf { inc: None, path: Vec::new() }
    }

    fn is_identity(&self) -> bool {
        matches!(self, AffineTree::Leaf { inc: None, path } if path.is_empty())
    }

    /// The sub-tree at `path`, with the successors it is under. Descending
    /// *through* a leaf appends the remainder of the path to the leaf's own
    /// path — a copied component projected further — which is only
    /// well-typed when the leaf has no successors (a `Nat` has no
    /// projections). Stopping at a pair under successors is likewise
    /// ill-typed. Both return `None`: ill-typed input is declined, never
    /// guessed at.
    fn at(&self, path: &[Proj]) -> Option<AffineTree> {
        let mut cur = self;
        for (i, step) in path.iter().enumerate() {
            match cur {
                AffineTree::Pair(fst, snd) => {
                    cur = match step {
                        Proj::Fst => fst,
                        Proj::Snd => snd,
                    };
                }
                AffineTree::Leaf { inc: None, path: own } => {
                    let mut extended = own.clone();
                    extended.extend_from_slice(&path[i..]);
                    return Some(AffineTree::Leaf { inc: None, path: extended });
                }
                AffineTree::Leaf { inc: Some(_), .. } | AffineTree::Lit { .. } => return None,
            }
        }
        Some(cur.clone())
    }

    /// The sub-tree at exactly `path`: no descent through a leaf, which
    /// [`AffineTree::at`] allows and a reader of the tree's own shape must
    /// not.
    pub fn at_exact(&self, path: &[Proj]) -> Option<&AffineTree> {
        let mut cur = self;
        for step in path {
            let AffineTree::Pair(fst, snd) = cur else { return None };
            cur = match step {
                Proj::Fst => fst,
                Proj::Snd => snd,
            };
        }
        Some(cur)
    }

    /// `outer ∘ inner`: the tree for two steps, the inner one first —
    /// `outer[ih := inner]`.
    pub fn compose(outer: &AffineTree, inner: &AffineTree) -> Option<AffineTree> {
        if outer.is_identity() {
            return Some(inner.clone());
        }
        if inner.is_identity() {
            return Some(outer.clone());
        }
        Some(match outer {
            AffineTree::Lit { inc } => AffineTree::Lit { inc: inc.clone() },
            AffineTree::Pair(fst, snd) => AffineTree::Pair(
                Box::new(Self::compose(fst, inner)?),
                Box::new(Self::compose(snd, inner)?),
            ),
            AffineTree::Leaf { inc, path } => match inner.at(path)? {
                AffineTree::Leaf { inc: inner_inc, path } => {
                    AffineTree::Leaf { inc: add_increments(inc, &inner_inc), path }
                }
                AffineTree::Lit { inc: inner_inc } => {
                    AffineTree::Lit { inc: add_increments(inc, &inner_inc) }
                }
                pair @ AffineTree::Pair(..) => {
                    if inc.is_some() {
                        return None;
                    }
                    pair
                }
            },
        })
    }

    /// `self^{|program|}`: the tree for as many steps as `program` has
    /// successors. Because a `ContextProgram<()>` denotes only its length
    /// `c = |program|`, iteration works directly over `Numeral` arithmetic —
    /// `O(1)` multiplication for a scalar leaf, `O(leaves)` cycle-skipping on
    /// the functional graph for self-shaped trees, and `O(bits)` `Numeral`
    /// binary exponentiation otherwise — and converts the final leaf counts to
    /// canonical `ContextProgram<()>` nodes once at the end.
    pub fn iterate(&self, program: &Rc<ContextProgram<()>>) -> Option<AffineTree> {
        // One successor per step (`add`) iterated over a program is that
        // program: hand back the same one, so a fold that only re-wraps a
        // run keeps its identity — the cheapest positive conversion case.
        if let AffineTree::Leaf { inc, path } = self {
            if path.is_empty() {
                let Some(inc) = inc else {
                    return Some(AffineTree::identity());
                };
                if matches!(&**inc, ContextProgram::Run { count, .. } if count.get() == 1) {
                    return Some(AffineTree::Leaf { inc: Some(Rc::clone(program)), path: Vec::new() });
                }
                let total = count_mul(&inc.len(), &program.len());
                return Some(AffineTree::Leaf {
                    inc: Some(ContextProgram::of_count((), &total)),
                    path: Vec::new(),
                });
            }
        }
        if let AffineTree::Lit { .. } = self {
            return Some(self.clone());
        }
        let c = program.len();
        if c.as_u64() == Some(1) {
            return Some(self.clone());
        }
        if let Some(done) = self.iterate_functional_graph(&c) {
            return Some(done);
        }
        let num = NumTree::from_affine(self);
        let powered = num.power(&c)?;
        Some(powered.into_affine())
    }

    /// `O(leaves)` cycle-skipping over the functional graph of a self-shaped
    /// `AffineTree`, for arbitrary-precision `c >= 1`. Returns `None` if any
    /// leaf's path does not land on an exact leaf of `self` (e.g. copies a
    /// whole pair or projects deeper), letting the general `NumTree::power`
    /// route decide.
    fn iterate_functional_graph(&self, c: &Numeral) -> Option<AffineTree> {
        enum Src {
            Lit(Numeral),
            From(usize, Numeral),
        }
        fn collect<'a>(tree: &'a AffineTree, prefix: &mut Path, out: &mut Vec<(Path, &'a AffineTree)>) {
            match tree {
                AffineTree::Pair(fst, snd) => {
                    prefix.push(Proj::Fst);
                    collect(fst, prefix, out);
                    prefix.pop();
                    prefix.push(Proj::Snd);
                    collect(snd, prefix, out);
                    prefix.pop();
                }
                _ => out.push((prefix.clone(), tree)),
            }
        }
        fn inc_num(inc: &Increment) -> Numeral {
            inc.as_ref().map_or(Numeral::ZERO, |p| p.len())
        }
        fn num_inc(n: &Numeral) -> Increment {
            if n.is_zero() {
                None
            } else {
                Some(ContextProgram::of_count((), n))
            }
        }
        let mut leaves = Vec::new();
        collect(self, &mut Vec::new(), &mut leaves);
        let mut srcs = Vec::with_capacity(leaves.len());
        for (_, leaf) in &leaves {
            srcs.push(match leaf {
                AffineTree::Lit { inc } => Src::Lit(inc_num(inc)),
                AffineTree::Leaf { inc, path: from } => {
                    let j = leaves.iter().position(|(p, _)| p == from)?;
                    Src::From(j, inc_num(inc))
                }
                AffineTree::Pair(..) => unreachable!(),
            });
        }
        let mut results: Vec<AffineTree> = Vec::with_capacity(leaves.len());
        let mut seen: Vec<Option<(usize, Numeral)>> = vec![None; leaves.len()];
        let c_small = c.as_u64();
        for i in 0..leaves.len() {
            seen.fill(None);
            let mut cur = i;
            let mut steps = 0usize;
            let mut acc = Numeral::ZERO;
            let mut remaining_after_cycle: Option<u64> = None;
            let leaf = loop {
                if let Some(rem) = remaining_after_cycle {
                    if rem == 0 {
                        break AffineTree::Leaf {
                            inc: num_inc(&acc),
                            path: leaves[cur].0.clone(),
                        };
                    }
                    remaining_after_cycle = Some(rem - 1);
                } else if c_small == Some(steps as u64) {
                    break AffineTree::Leaf {
                        inc: num_inc(&acc),
                        path: leaves[cur].0.clone(),
                    };
                }
                match &srcs[cur] {
                    Src::Lit(v) => {
                        let total = count_add(&acc, v);
                        break AffineTree::Lit { inc: num_inc(&total) };
                    }
                    Src::From(next, inc) => {
                        if remaining_after_cycle.is_none() {
                            if let Some((start_step, start_acc)) = &seen[cur] {
                                let period = (steps - *start_step) as u64;
                                let cycle_inc = count_sub(&acc, start_acc);
                                let rem = count_sub(c, &Numeral::from_u64(steps as u64));
                                let (turns, leftover) = count_div_rem_u64(&rem, period);
                                if !cycle_inc.is_zero() && !turns.is_zero() {
                                    acc = count_add(&acc, &count_mul(&cycle_inc, &turns));
                                }
                                remaining_after_cycle = Some(leftover);
                                continue;
                            }
                            seen[cur] = Some((steps, acc.clone()));
                        }
                        if !inc.is_zero() {
                            acc = count_add(&acc, inc);
                        }
                        cur = *next;
                        steps += 1;
                    }
                }
            };
            results.push(leaf);
        }
        fn rebuild(shape: &AffineTree, iter: &mut std::vec::IntoIter<AffineTree>) -> AffineTree {
            match shape {
                AffineTree::Pair(fst, snd) => AffineTree::Pair(
                    Box::new(rebuild(fst, iter)),
                    Box::new(rebuild(snd, iter)),
                ),
                _ => iter.next().expect("leaf count matches"),
            }
        }
        Some(rebuild(self, &mut results.into_iter()))
    }
}

/// [`AffineTree`] carrying plain `Numeral` counts instead of `ContextProgram`
/// DAGs, used as the fallback for non-self-shaped trees during [`AffineTree::iterate`].
#[derive(Clone)]
enum NumTree {
    Leaf { inc: Numeral, path: Path },
    Lit { inc: Numeral },
    Pair(Box<NumTree>, Box<NumTree>),
}

impl NumTree {
    fn from_affine(tree: &AffineTree) -> Self {
        let inc_num = |inc: &Increment| inc.as_ref().map_or(Numeral::ZERO, |p| p.len());
        match tree {
            AffineTree::Leaf { inc, path } => NumTree::Leaf { inc: inc_num(inc), path: path.clone() },
            AffineTree::Lit { inc } => NumTree::Lit { inc: inc_num(inc) },
            AffineTree::Pair(fst, snd) => {
                NumTree::Pair(Box::new(Self::from_affine(fst)), Box::new(Self::from_affine(snd)))
            }
        }
    }

    fn into_affine(self) -> AffineTree {
        let num_inc = |n: Numeral| {
            if n.is_zero() {
                None
            } else {
                Some(ContextProgram::of_count((), &n))
            }
        };
        match self {
            NumTree::Leaf { inc, path } => AffineTree::Leaf { inc: num_inc(inc), path },
            NumTree::Lit { inc } => AffineTree::Lit { inc: num_inc(inc) },
            NumTree::Pair(fst, snd) => {
                AffineTree::Pair(Box::new(fst.into_affine()), Box::new(snd.into_affine()))
            }
        }
    }

    fn identity() -> Self {
        NumTree::Leaf { inc: Numeral::ZERO, path: Vec::new() }
    }

    fn is_identity(&self) -> bool {
        matches!(self, NumTree::Leaf { inc, path } if inc.is_zero() && path.is_empty())
    }

    fn at(&self, path: &[Proj]) -> Option<NumTree> {
        let mut cur = self;
        for (i, step) in path.iter().enumerate() {
            match cur {
                NumTree::Pair(fst, snd) => {
                    cur = match step {
                        Proj::Fst => fst,
                        Proj::Snd => snd,
                    };
                }
                NumTree::Leaf { inc, path: own } if inc.is_zero() => {
                    let mut extended = own.clone();
                    extended.extend_from_slice(&path[i..]);
                    return Some(NumTree::Leaf { inc: Numeral::ZERO, path: extended });
                }
                NumTree::Leaf { .. } | NumTree::Lit { .. } => return None,
            }
        }
        Some(cur.clone())
    }

    fn compose(outer: &NumTree, inner: &NumTree) -> Option<NumTree> {
        if outer.is_identity() {
            return Some(inner.clone());
        }
        if inner.is_identity() {
            return Some(outer.clone());
        }
        Some(match outer {
            NumTree::Lit { inc } => NumTree::Lit { inc: inc.clone() },
            NumTree::Pair(fst, snd) => NumTree::Pair(
                Box::new(Self::compose(fst, inner)?),
                Box::new(Self::compose(snd, inner)?),
            ),
            NumTree::Leaf { inc, path } => match inner.at(path)? {
                NumTree::Leaf { inc: inner_inc, path } => {
                    let total = if inc.is_zero() {
                        inner_inc
                    } else if inner_inc.is_zero() {
                        inc.clone()
                    } else {
                        count_add(inc, &inner_inc)
                    };
                    NumTree::Leaf { inc: total, path }
                }
                NumTree::Lit { inc: inner_inc } => {
                    let total = if inc.is_zero() {
                        inner_inc
                    } else if inner_inc.is_zero() {
                        inc.clone()
                    } else {
                        count_add(inc, &inner_inc)
                    };
                    NumTree::Lit { inc: total }
                }
                pair @ NumTree::Pair(..) => {
                    if !inc.is_zero() {
                        return None;
                    }
                    pair
                }
            },
        })
    }

    fn power(&self, n: &Numeral) -> Option<NumTree> {
        let bits = n.bits();
        if bits == 0 {
            return Some(NumTree::identity());
        }
        let mut acc = NumTree::identity();
        let mut base = self.clone();
        for i in 0..bits {
            if n.bit(i) {
                acc = Self::compose(&base, &acc)?;
            }
            if i + 1 < bits {
                base = Self::compose(&base, &base)?;
            }
        }
        Some(acc)
    }
}

#[cfg(test)]
mod tests {
    //! The reference semantics: a tree is a function on *states*, a state
    //! being a tree of the same shape whose leaves are naturals — either a
    //! closed count or "the `i`-th original component plus a count". Applying
    //! a tree once reads each output leaf's input component and adds its
    //! increment. Iteration by program must agree with that many single
    //! applications, on every random tree, at every small count, across
    //! every program shape.

    use super::{AffineTree, Increment, Path, Proj};
    use crate::value::program::ContextProgram;
    use std::num::NonZeroU64;
    use crate::rc::Rc;

    fn n(v: u64) -> NonZeroU64 {
        NonZeroU64::new(v).unwrap()
    }

    fn succ(v: u64) -> Increment {
        NonZeroU64::new(v).map(|v| ContextProgram::run((), v))
    }

    /// Exact count of a program, unbounded — the test may hold the whole
    /// `u128` where the kernel deliberately keeps a bounded `u64` run.
    /// Shared nodes are counted once: the DAG may denote `2^64`.
    fn count(program: &Rc<ContextProgram<()>>) -> u128 {
        fn go(
            program: &Rc<ContextProgram<()>>,
            memo: &mut std::collections::HashMap<*const ContextProgram<()>, u128>,
        ) -> u128 {
            if let Some(n) = memo.get(&Rc::as_ptr(program)) {
                return *n;
            }
            let n = match &**program {
                ContextProgram::Run { count, .. } => count.get() as u128,
                ContextProgram::Compose { outer, inner, .. } => go(outer, memo) + go(inner, memo),
            };
            memo.insert(Rc::as_ptr(program), n);
            n
        }
        go(program, &mut std::collections::HashMap::new())
    }

    fn inc_count(inc: &Increment) -> u128 {
        inc.as_ref().map_or(0, count)
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    enum State {
        /// `Succ^count(original component `origin`)`; `None` is `Zero`.
        Leaf { origin: Option<Path>, count: u128 },
        Pair(Box<State>, Box<State>),
    }

    impl State {
        /// The initial state: every leaf is its own original component.
        fn initial(shape: &AffineTree, prefix: &mut Path) -> State {
            match shape {
                AffineTree::Pair(fst, snd) => {
                    prefix.push(Proj::Fst);
                    let f = Self::initial(fst, prefix);
                    prefix.pop();
                    prefix.push(Proj::Snd);
                    let s = Self::initial(snd, prefix);
                    prefix.pop();
                    State::Pair(Box::new(f), Box::new(s))
                }
                AffineTree::Leaf { .. } | AffineTree::Lit { .. } => {
                    State::Leaf { origin: Some(prefix.clone()), count: 0 }
                }
            }
        }

        fn at(&self, path: &[Proj]) -> &State {
            let mut cur = self;
            for step in path {
                let State::Pair(fst, snd) = cur else { panic!("projection of a leaf") };
                cur = match step {
                    Proj::Fst => fst,
                    Proj::Snd => snd,
                };
            }
            cur
        }

        fn add(&self, delta: u128) -> State {
            match self {
                State::Leaf { origin, count } => {
                    State::Leaf { origin: origin.clone(), count: count + delta }
                }
                State::Pair(..) => {
                    assert_eq!(delta, 0, "successors on a pair");
                    self.clone()
                }
            }
        }
    }

    fn apply(tree: &AffineTree, state: &State) -> State {
        match tree {
            AffineTree::Leaf { inc, path } => state.at(path).add(inc_count(inc)),
            AffineTree::Lit { inc } => State::Leaf { origin: None, count: inc_count(inc) },
            AffineTree::Pair(fst, snd) => {
                State::Pair(Box::new(apply(fst, state)), Box::new(apply(snd, state)))
            }
        }
    }

    fn apply_n(tree: &AffineTree, state: &State, times: u128) -> State {
        let mut cur = state.clone();
        for _ in 0..times {
            cur = apply(tree, &cur);
        }
        cur
    }

    /// A small deterministic generator; the kernel has no dev-dependencies.
    struct Lcg(u64);

    impl Lcg {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            self.0 >> 33
        }

        fn below(&mut self, bound: u64) -> u64 {
            self.next() % bound
        }
    }

    /// The leaf paths of a shape, so random leaves refer to real components.
    fn leaves(shape: &AffineTree, prefix: &mut Path, out: &mut Vec<Path>) {
        match shape {
            AffineTree::Pair(fst, snd) => {
                prefix.push(Proj::Fst);
                leaves(fst, prefix, out);
                prefix.pop();
                prefix.push(Proj::Snd);
                leaves(snd, prefix, out);
                prefix.pop();
            }
            _ => out.push(prefix.clone()),
        }
    }

    fn random_shape(rng: &mut Lcg, depth: u32) -> AffineTree {
        if depth == 0 || rng.below(3) == 0 {
            AffineTree::Lit { inc: None }
        } else {
            AffineTree::Pair(
                Box::new(random_shape(rng, depth - 1)),
                Box::new(random_shape(rng, depth - 1)),
            )
        }
    }

    /// A random well-typed tree over `shape`: every leaf of the output is a
    /// `Nat` leaf, so every output leaf may carry successors.
    fn random_tree(rng: &mut Lcg, shape: &AffineTree, paths: &[Path]) -> AffineTree {
        match shape {
            AffineTree::Pair(fst, snd) => AffineTree::Pair(
                Box::new(random_tree(rng, fst, paths)),
                Box::new(random_tree(rng, snd, paths)),
            ),
            _ => {
                let increment = succ(rng.below(4));
                if rng.below(5) == 0 {
                    AffineTree::Lit { inc: increment }
                } else {
                    let path = paths[rng.below(paths.len() as u64) as usize].clone();
                    AffineTree::Leaf { inc: increment, path }
                }
            }
        }
    }

    #[test]
    fn iteration_over_a_run_agrees_with_repeated_application() {
        let mut rng = Lcg(7);
        for _ in 0..200 {
            let shape = random_shape(&mut rng, 3);
            let mut paths = Vec::new();
            leaves(&shape, &mut Vec::new(), &mut paths);
            let tree = random_tree(&mut rng, &shape, &paths);
            let initial = State::initial(&shape, &mut Vec::new());
            for times in 0..12u64 {
                let program = match NonZeroU64::new(times) {
                    Some(c) => ContextProgram::run((), c),
                    None => continue,
                };
                let iterated = tree.iterate(&program).expect("well-typed");
                assert_eq!(
                    apply(&iterated, &initial),
                    apply_n(&tree, &initial, times as u128),
                    "tree {tree:?} at {times}",
                );
            }
        }
    }

    #[test]
    fn composition_is_the_two_step_fold() {
        let mut rng = Lcg(11);
        for _ in 0..200 {
            let shape = random_shape(&mut rng, 3);
            let mut paths = Vec::new();
            leaves(&shape, &mut Vec::new(), &mut paths);
            let outer = random_tree(&mut rng, &shape, &paths);
            let inner = random_tree(&mut rng, &shape, &paths);
            let initial = State::initial(&shape, &mut Vec::new());
            let composed = AffineTree::compose(&outer, &inner).expect("well-typed");
            assert_eq!(apply(&composed, &initial), apply(&outer, &apply(&inner, &initial)));
        }
    }

    #[test]
    fn a_composed_program_folds_its_inner_successors_first() {
        // `⟨su (π₁ ih), π₀ ih⟩` — `half`'s window — over 3(2(-)): five steps.
        let tree = AffineTree::Pair(
            Box::new(AffineTree::Leaf { inc: succ(1), path: vec![Proj::Snd] }),
            Box::new(AffineTree::Leaf { inc: None, path: vec![Proj::Fst] }),
        );
        let program = ContextProgram::compose(
            ContextProgram::run((), n(3)),
            ContextProgram::run((), n(2)),
        );
        let shape = AffineTree::Pair(
            Box::new(AffineTree::Lit { inc: None }),
            Box::new(AffineTree::Lit { inc: None }),
        );
        let initial = State::initial(&shape, &mut Vec::new());
        let iterated = tree.iterate(&program).unwrap();
        assert_eq!(apply(&iterated, &initial), apply_n(&tree, &initial, 5));
    }

    #[test]
    fn a_shared_exponential_program_costs_its_depth() {
        // `su ih` over the depth-64 doubling DAG denoting 2^64 successors.
        let mut program = ContextProgram::run((), n(1));
        for _ in 0..64 {
            program = ContextProgram::compose(Rc::clone(&program), program);
        }
        let add = AffineTree::Leaf { inc: succ(1), path: Vec::new() };
        let iterated = add.iterate(&program).unwrap();
        let AffineTree::Leaf { inc, path } = iterated else { panic!("shape changed") };
        assert!(path.is_empty());
        assert_eq!(inc_count(&inc), 1u128 << 64);
        // And the doubled increment: `twice` over the same program.
        let twice = AffineTree::Leaf { inc: succ(2), path: Vec::new() };
        let AffineTree::Leaf { inc, .. } = twice.iterate(&program).unwrap() else { panic!() };
        assert_eq!(inc_count(&inc), 1u128 << 65);
    }

    #[test]
    fn increments_saturate_a_run_then_compose_instead_of_overflowing() {
        let add = AffineTree::Leaf { inc: succ(1), path: Vec::new() };
        let full = ContextProgram::run((), n(u64::MAX));
        let AffineTree::Leaf { inc, .. } = add.iterate(&full).unwrap() else { panic!() };
        assert!(matches!(inc.as_deref(),
            Some(ContextProgram::Run { count, .. }) if count.get() == u64::MAX));

        let twice = AffineTree::Leaf { inc: succ(2), path: Vec::new() };
        let AffineTree::Leaf { inc, .. } = twice.iterate(&full).unwrap() else { panic!() };
        assert!(matches!(inc.as_deref(), Some(ContextProgram::Compose { .. })));
        assert_eq!(inc_count(&inc), 2 * (u64::MAX as u128));
    }

    #[test]
    fn multiplication_of_two_runs_is_one_iteration() {
        // `mul(a, b)` over `b`: the step adds `a` — a leaf with increment
        // `|a|` — and iterating it `|b|` times is the product.
        let by = AffineTree::Leaf { inc: succ(1 << 32), path: Vec::new() };
        let AffineTree::Leaf { inc, .. } =
            by.iterate(&ContextProgram::run((), n(1 << 32))).unwrap()
        else {
            panic!()
        };
        assert_eq!(inc_count(&inc), 1u128 << 64);
        // A product that fits stays one saturated run.
        let AffineTree::Leaf { inc, .. } =
            by.iterate(&ContextProgram::run((), n(1 << 31))).unwrap()
        else {
            panic!()
        };
        assert!(matches!(inc.as_deref(),
            Some(ContextProgram::Run { count, .. }) if count.get() == 1 << 63));
    }

    #[test]
    fn ill_typed_shapes_are_declined_not_guessed() {
        // Successors on a copied pair.
        let pair_copy = AffineTree::Leaf { inc: succ(1), path: Vec::new() };
        let pair = AffineTree::Pair(
            Box::new(AffineTree::Lit { inc: None }),
            Box::new(AffineTree::Lit { inc: None }),
        );
        assert!(AffineTree::compose(&pair_copy, &pair).is_none());
        // A projection through a successor-bearing leaf.
        let deep = AffineTree::Leaf { inc: None, path: vec![Proj::Fst] };
        let nat = AffineTree::Leaf { inc: succ(1), path: Vec::new() };
        assert!(AffineTree::compose(&deep, &nat).is_none());
        // A projection out of a literal.
        assert!(AffineTree::compose(&deep, &AffineTree::Lit { inc: succ(3) }).is_none());
    }

    #[test]
    fn the_identity_is_neutral_for_composition_and_iteration() {
        let tree = AffineTree::Pair(
            Box::new(AffineTree::Leaf { inc: succ(2), path: vec![Proj::Snd] }),
            Box::new(AffineTree::Lit { inc: succ(1) }),
        );
        let id = AffineTree::identity();
        let shape = AffineTree::Pair(
            Box::new(AffineTree::Lit { inc: None }),
            Box::new(AffineTree::Lit { inc: None }),
        );
        let initial = State::initial(&shape, &mut Vec::new());
        let left = AffineTree::compose(&id, &tree).unwrap();
        let right = AffineTree::compose(&tree, &id).unwrap();
        assert_eq!(apply(&left, &initial), apply(&tree, &initial));
        assert_eq!(apply(&right, &initial), apply(&tree, &initial));
        let once = id.iterate(&ContextProgram::run((), n(1 << 40))).unwrap();
        assert_eq!(apply(&once, &initial), initial);
    }

    #[test]
    fn wide_numeral_iteration_over_pairs_and_non_self_shaped_trees() {
        // 200-bit count: 2^199 + 1 (odd).
        let mut two199 = ContextProgram::run((), n(1));
        for _ in 0..199 {
            two199 = ContextProgram::compose(Rc::clone(&two199), two199);
        }
        let odd_wide = ContextProgram::prepend((), n(1), Rc::clone(&two199));

        // `half`'s window `⟨su (π₁ ih), π₀ ih⟩` over 2^199 + 1 steps:
        // fst = π₁ + 2^198 + 1, snd = π₀ + 2^198.
        let half = AffineTree::Pair(
            Box::new(AffineTree::Leaf { inc: succ(1), path: vec![Proj::Snd] }),
            Box::new(AffineTree::Leaf { inc: None, path: vec![Proj::Fst] }),
        );
        let AffineTree::Pair(fst, snd) = half.iterate(&odd_wide).unwrap() else { panic!() };
        let AffineTree::Leaf { inc: fi, path: fp } = &*fst else { panic!() };
        let AffineTree::Leaf { inc: si, path: sp } = &*snd else { panic!() };
        assert_eq!(fp, &vec![Proj::Snd]);
        assert_eq!(sp, &vec![Proj::Fst]);
        let two198 = {
            let mut p = ContextProgram::run((), n(1));
            for _ in 0..198 {
                p = ContextProgram::compose(Rc::clone(&p), p);
            }
            p.len()
        };
        assert_eq!(fi.as_ref().unwrap().len(), two198.succ());
        assert_eq!(si.as_ref().unwrap().len(), two198);

        // Non-self-shaped tree (copies a deeper path) exercises `NumTree::power` fallback.
        let deep = AffineTree::Leaf { inc: None, path: vec![Proj::Fst] };
        let AffineTree::Leaf { inc, path } = deep.iterate(&ContextProgram::run((), n(5))).unwrap() else {
            panic!()
        };
        assert!(inc.is_none());
        assert_eq!(path, vec![Proj::Fst; 5]);

        // Ill-typed non-self-shaped tree is still declined for count >= 2.
        let bad = AffineTree::Leaf { inc: succ(1), path: vec![Proj::Fst] };
        assert!(bad.iterate(&ContextProgram::run((), n(2))).is_none());
    }
}
