mod reduce;
mod unify;
mod invert;
use invert::{Inverse, Op};

use heather_k1::hash::{HashMap, HashSet};
use super::{Module, Result, ensure};
use Node::*;

pub(crate) const UNSOLVED: &str = "unsolved implicit";
/// A term for the kernel has a hole, or a universe that isn't known.
pub(crate) const OPEN: &str = "tactic needs a fully resolved goal and rules";

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct ExprId(u32);
impl ExprId {
    pub const NAT: Self = Self(0);
    pub fn index(self) -> usize {
        self.0 as usize
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct MetaId(u32);
impl MetaId {
    pub fn index(self) -> u32 {
        self.0
    }
}

use k1_arena::Tag;

// Typed patterns for K1 nodes. Each child is annotated with the number
// of binders it crosses. Both directions of the bridge use this same row.
macro_rules! nodes {
    (@id $x:ident) => { ExprId };
    ($($atom:ident),* ; $($level:ident),* ; $($tag:ident($($x:ident:$bind:literal),+)),*) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        #[repr(u32)]
        pub(crate) enum Node {
            Var(u32) = Tag::Var as u32,
            Global(u32, u32) = Tag::Const as u32,
            Lit(u64) = Tag::NatLit as u32,
            /// A number of at least 2^64, as a row of the arena's table.
            Big(u32) = Tag::NatBig as u32,
            $($atom = Tag::$atom as u32,)*
            $($level(u32) = Tag::$level as u32,)*
            $($tag($(nodes!(@id $x)),+) = Tag::$tag as u32,)*
            // Solver-only cases. A recursor exports as a saturated level list on Const.
            Rec(u32, u32) = Tag::ALL.len() as u32,
            Meta(MetaId),
        }
        // Use the same child order as arena import/export. Memoize both
        // directions so shared proof subtrees stay shared.
        impl Arena {
            pub fn kernel_expr(&mut self, x: ExprId, memo: &mut HashMap<ExprId, heather_k1::Expr>, depth: usize) -> Result<heather_k1::Expr> {
                self.tick(depth)?;
                if let Some(t) = memo.get(&x) { return Ok(t.clone()) }
                let alone = self.stands_alone(x);
                if alone && let Some(t) = self.sent.get(x) {
                    memo.insert(x, t.clone());
                    return Ok(t);
                }
                let node = self.get(x);
                for y in node.children() { self.kernel_expr(y, memo, depth + 1)?; }
                let t = self.kernel_node(node, |y, _| memo[&y].clone())?;
                let t = self.questions.only(t);
                if alone && !t.has_univ_params() { self.sent.insert(x, t.clone()); }
                memo.insert(x, t.clone());
                Ok(t)
            }
            /// The kernel's form of a node, given those of its children. `child`
            /// also gets how many variables the node binds in that child.
            pub(crate) fn kernel_node(&mut self, node: Node, mut child: impl FnMut(ExprId, u32) -> heather_k1::Expr) -> Result<heather_k1::Expr> {
                use heather_k1::Node as K;
                Ok(match node {
                    Var(i) => K::Var(i),
                    Lit(n) => K::NatLit(n),
                    Big(i) => K::NatBig(self.big[i as usize].clone()),
                    Global(i, args) | Rec(i, args) => {
                        let mut ls = vec![];
                        for j in 0..self.levels.args(args).len() {
                            ls.push(self.levels.tactic_level(self.levels.args(args)[j])?);
                        }
                        K::Const(i, ls)
                    }
                    Meta(_) => return Err(OPEN.into()),
                    $($atom => K::$atom,)*
                    $($level(l) => K::$level(self.levels.tactic_level(l)?),)*
                    $($tag($($x),+) => K::$tag($(child($x, $bind)),+),)*
                }.expr())
            }
            pub fn proof(&mut self, module: &Module, t: &heather_k1::Expr, memo: &mut HashMap<*const heather_k1::Node, ExprId>, depth: usize) -> Result<ExprId> {
                use heather_k1::Node as K;
                self.tick(depth)?;
                let ptr = std::ptr::from_ref(&**t);
                if let Some(&x) = memo.get(&ptr) { return Ok(x) }
                let node = match &**t {
                    K::Var(i) => Var(*i),
                    K::NatLit(n) => Lit(*n),
                    K::NatBig(n) => self.number(n.clone())?,
                    K::Const(i, ls) => {
                        let args = ls.iter().map(|l| self.levels.proof_level(l)).collect::<Result<_>>()?;
                        let args = self.levels.list(args)?;
                        if module.recursors.contains_key(i) { Rec(*i, args) } else { Global(*i, args) }
                    }
                    $(K::$atom => $atom,)*
                    $(K::$level(l) => $level(self.levels.proof_level(l)?),)*
                    $(K::$tag($($x),+) => $tag($(self.proof(module, $x, memo, depth+1)?),+),)*
                };
                let x = self.put(node)?;
                memo.insert(ptr, x);
                Ok(x)
            }
            pub fn is_ground(&self, root: ExprId) -> bool {
                !self.about[root.index()].holes
            }
            /// How many unsolved variables a term has left.
            pub fn unsolved(&mut self, root: ExprId) -> Result<usize> {
                if !self.about[root.index()].holes { return Ok(0); }
                Ok(self.open_holes(root)?.len())
            }
            /// The holes that nothing filled.
            pub fn open_holes(&mut self, root: ExprId) -> Result<Vec<MetaId>> {
                if !self.about[root.index()].holes { return Ok(vec![]); }
                // A solution can mention more than the term it stands for.
                let mut todo = vec![self.zonk(root)?];
                let mut seen = std::mem::take(&mut self.seen);
                seen.start();
                let mut found = vec![];
                while let Some(x) = todo.pop() {
                    if !self.about[x.index()].holes || !seen.insert(x) { continue; }
                    match self.get(x) {
                        Meta(m) => if !found.contains(&m) { found.push(m) },
                        Var(_) | Lit(_) | Big(_) | Global(..) | Rec(..) $(| $atom)* $(| $level(_))* => {}
                        $($tag($($x),+) => { $(todo.push($x);)+ })*
                    }
                }
                self.seen = seen;
                Ok(found)
            }
            /// Export a closed, hole-free, level-resolved small term as a kernel `Expr` cache key/value.
            pub(super) fn closed_kernel_expr(&mut self, x: ExprId) -> Result<Option<heather_k1::Expr>> {
                let x = if self.stands_alone(x) {
                    if let Some(t) = self.sent.get(x) { return Ok(Some(t)); }
                    x
                } else {
                    let z = self.zonk(x)?;
                    if !self.is_closed(z) || !self.is_ground(z) { return Ok(None); }
                    if let Some(t) = self.sent.get(z) { return Ok(Some(t)); }
                    z
                };
                if let Global(id, 0) = self.get(x) {
                    let t = self.questions.only(heather_k1::Node::Const(id, vec![]).expr());
                    self.sent.insert(x, t.clone());
                    return Ok(Some(t));
                }
                let mut sent: HashMap<ExprId, heather_k1::Expr> = HashMap::default();
                let mut todo = vec![(x, false)];
                let mut visited = 0usize;
                while let Some((cur, ready)) = todo.pop() {
                    if sent.contains_key(&cur) { continue; }
                    let alone = self.stands_alone(cur);
                    if alone && let Some(t) = self.sent.get(cur) {
                        sent.insert(cur, t);
                        continue;
                    }
                    let node = self.get(cur);
                    if ready {
                        let t = match self.kernel_node(node, |y, _| sent[&y].clone()) {
                            Ok(t) => t,
                            Err(e) if e.is_resource_error() => return Err(e),
                            Err(_) => return Ok(None),
                        };
                        let t = self.questions.only(t);
                        if alone && !t.has_univ_params() { self.sent.insert(cur, t.clone()); }
                        sent.insert(cur, t);
                    } else {
                        visited += 1;
                        if visited > 256 { return Ok(None); }
                        self.tick(0)?;
                        todo.push((cur, true));
                        node.map(|y, _| { todo.push((y, false)); Ok(y) })?;
                    }
                }
                Ok(Some(sent[&x].clone()))
            }
            /// A key for a zonked term, with every child node and the resolved
            /// universe levels. Unsolved metas and levels are numbered in order, so
            /// terms that differ only in their choice have the same key. Includes
            /// what is known about the levels. Returns `None` above 4,096 nodes.
            pub fn pattern_key(&mut self, root: ExprId) -> Option<Vec<u64>> {
                let (mut metas, mut open) = (Vec::new(), Vec::new());
                let mut out = Vec::new();
                let mut todo = vec![root];
                let mut steps = 0usize;
                while let Some(x) = todo.pop() {
                    steps += 1;
                    if steps > 4096 { return None; }
                    let node = self.get(x);
                    // Only a meta has no tag.
                    out.push(node.tag().map_or(u64::MAX, |t| t as u64));
                    match node {
                        Meta(m) => out.push(super::levels::number(&mut metas, m.0) as u64),
                        Var(i) => out.push(i as u64),
                        Lit(n) => out.push(n),
                        Big(i) => {
                            out.push(self.big[i as usize].len() as u64);
                            out.extend(&self.big[i as usize]);
                        }
                        Global(i, args) | Rec(i, args) => {
                            out.push(i as u64);
                            let n = self.levels.args(args).len();
                            out.push(n as u64);
                            for j in 0..n {
                                let l = self.levels.args(args)[j];
                                self.levels.pattern(l, &mut open, &mut out)?;
                            }
                        }
                        $($atom => {},)*
                        $($level(l) => self.levels.pattern(l, &mut open, &mut out)?,)*
                        $($tag($($x),+) => { $(todo.push($x);)+ })*
                    }
                }
                self.levels.waiting(&mut open, &mut out)?;
                Some(out)
            }
        }
        impl Node {
            /// What tells it from other nodes: its kind, then up to four parts.
            #[inline]
            fn parts(self) -> (u32, [u32; 4]) {
                let kind = self.tag().map_or(0, |t| t as u32);
                match self {
                    // The kinds that the kernel doesn't have, or not apart.
                    Meta(m) => (Tag::ALL.len() as u32, [m.0, 0, 0, 0]),
                    Rec(i, ls) => (Tag::ALL.len() as u32 + 1, [i, ls, 0, 0]),
                    Global(i, ls) => (kind, [i, ls, 0, 0]),
                    Var(i) | Big(i) => (kind, [i, 0, 0, 0]),
                    Lit(n) => (kind, [n as u32, (n >> 32) as u32, 0, 0]),
                    $($atom => (kind, [0; 4]),)*
                    $($level(l) => (kind, [l, 0, 0, 0]),)*
                    $($tag($($x),+) => {
                        let mut parts = [$($x.0),+].into_iter();
                        (kind, std::array::from_fn(|_| parts.next().unwrap_or(0)))
                    })*
                }
            }
            pub fn tag(self) -> Option<Tag> {
                Some(match self {
                    Meta(_) => return None,
                    Var(_) => Tag::Var, Global(..) | Rec(..) => Tag::Const, Lit(_) => Tag::NatLit,
                    Big(_) => Tag::NatBig,
                    $($atom => Tag::$atom,)* $($level(_) => Tag::$level,)*
                    $($tag(..) => Tag::$tag,)*
                })
            }
            #[inline]
            pub fn from_tag(tag: Tag, level: u32, mut next: impl FnMut() -> Result<ExprId>) -> Result<Self> {
                Ok(match tag {
                    Tag::Var | Tag::Const | Tag::NatLit | Tag::NatBig => unreachable!("payload handled by bridge"),
                    $(Tag::$atom => $atom,)* $(Tag::$level => $level(level),)*
                    $(Tag::$tag => { $(let $x = next()?;)+ $tag($($x),+) },)*
                })
            }
            pub fn at_level(tag: Tag) -> bool {
                matches!(tag, $(Tag::$level)|*)
            }
            pub fn level(self) -> Option<u32> {
                match self { $($level(l) => Some(l),)* _ => None }
            }
            /// The same with another level, if it has one.
            pub fn leveled(self, to: u32) -> Self {
                match self { $($level(_) => $level(to),)* other => other }
            }
            #[inline]
            pub fn map(self, mut f: impl FnMut(ExprId, u32) -> Result<ExprId>) -> Result<Self> {
                Ok(match self {
                    $($tag($($x),+) => $tag($(f($x, $bind)?),+),)*
                    leaf => leaf,
                })
            }
            #[inline]
            pub fn children(self) -> impl ExactSizeIterator<Item = ExprId> {
                let mut ids = [ExprId(0); 4];
                let mut n = 0;
                self.map(|x, _| {
                    ids[n] = x;
                    n += 1;
                    Ok(x)
                }).expect("collecting children cannot fail");
                ids.into_iter().take(n)
            }
        }
    };
}
nodes!(Nat, Zero; Sort, Unit, Triv, Empty, SEmpty;
    Pi(a:0,b:1), Lam(a:0,b:1), Sigma(a:0,b:1), App(a:0,b:0),
    Pair(a:0,b:0,c:0), Fst(a:0), Snd(a:0), ElimEmpty(a:0,b:0),
    Id(a:0,b:0,c:0), Refl(a:0,b:0), J(a:0,b:0,c:0), SEq(a:0,b:0,c:0),
    SRefl(a:0,b:0), ElimSEmpty(a:0,b:0), Squash(a:0), MkSquash(a:0,b:0),
    ElimSquash(a:0,b:0,c:0), UnsquashEmpty(a:0), Succ(a:0), ElimNat(a:0,b:0,c:0,d:0));

/// Every new term is looked up by this, so it takes two parts at a time.
impl std::hash::Hash for Node {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, to: &mut H) {
        let (kind, [a, b, c, d]) = self.parts();
        let pair = |a, b| u64::from(a) << 32 | u64::from(b);
        to.write_u64(pair(kind, a));
        if b | c != 0 { to.write_u64(pair(b, c)) }
        if d != 0 { to.write_u32(d) }
    }
}

/// Indices from here on don't belong to a variable of any context.
pub(crate) const ASIDE: u32 = 1 << 30;

pub(crate) struct Slot {
    pub(crate) site: Option<super::Span>,
    /// The size of the context that it was made in.
    pub(crate) scope: usize,
    pub(crate) ty: ExprId,
    pub(crate) solution: Option<ExprId>,
    pub(crate) watch: Option<usize>,
    /// Whether a class is about it, as in `CommMonoid<u64>(?op)`.
    pub(crate) asked: bool,
}
/// An expression whose type had to wait before it could be compared with the
/// one that was expected.
pub(crate) struct Awaited {
    pub span: super::Span,
    pub expected: ExprId,
    pub found: ExprId,
    pub ctx: Vec<(Option<heather_syntax_v2::SymId>, ExprId)>,
}
/// Which assignment should make us try an equation again. Instances
/// also watch both sides, but can remain pending when trying a guess.
#[derive(Clone, Copy, PartialEq, Eq)]
enum WaitFor {
    Any,
    Instance,
    Heads([Option<MetaId>; 2]),
}

pub(crate) struct Equation {
    /// What it is a part of, for the message if it fails.
    pub(crate) about: Option<std::sync::Arc<Awaited>>,
    /// The kernel compares these sides anyway, so they only matter while they
    /// have holes.
    pub(crate) proof: bool,
    /// The assignments in force when the watches were installed.
    assigned: usize,
    waiting_for: WaitFor,
    pub(crate) scope: Vec<ExprId>,
    pub(crate) lhs: ExprId,
    pub(crate) rhs: ExprId,
    pub(crate) active: bool,
}
pub(crate) struct Watch {
    pub(crate) meta: MetaId,
    pub(crate) equation: usize,
    pub(crate) previous: Option<usize>,
}
/// What a term mentions. Walks and new terms ask for all of it at once.
#[derive(Clone, Copy, Default)]
pub(crate) struct About {
    /// Bit `i` says that variable `i` is free in the term. The top bit stands
    /// for every variable from 63 on.
    pub(crate) free: u64,
    /// A bound on the variables it mentions from outside.
    pub(crate) loose: u32,
    /// Whether a metavariable is written anywhere in it. If not, no solution
    /// can change it.
    pub(crate) holes: bool,
}

impl About {
    /// Whether none of `n` variables occurs, from `cut` on. No if that isn't known.
    pub(crate) fn lacks(self, cut: u32, n: usize) -> bool {
        cut as usize + n <= 63 && self.free >> cut & ((1 << n) - 1) == 0
    }
}

/// What [Arena::aside] keeps.
pub(crate) struct Aside {
    pub(crate) mark: Mark,
    pub(crate) fuel: (usize, usize),
    pub(crate) parts: Vec<(usize, heather_syntax_v2::SymId)>,
    pub(crate) normal: super::side::Filled,
    pub(crate) decided: HashMap<(ExprId, ExprId), Option<usize>>,
    pub(crate) abandoned: HashSet<(ExprId, ExprId)>,
}

/// Results to find again, in the order they were found. Going back to a mark
/// forgets the later ones, so the cost of a declaration only depends on it.
pub(crate) struct Memo<K, V> { found: HashMap<K, V>, order: Vec<K> }
impl<K, V> Default for Memo<K, V> {
    fn default() -> Self { Self { found: HashMap::default(), order: vec![] } }
}
impl<K: Copy + Eq + std::hash::Hash, V: Clone> Memo<K, V> {
    pub(crate) fn get(&self, key: K) -> Option<V> { self.found.get(&key).cloned() }
    pub(crate) fn insert(&mut self, key: K, value: V) {
        if self.found.insert(key, value).is_none() { self.order.push(key); }
    }
    pub(crate) fn truncate(&mut self, len: usize) {
        if len == 0 { self.found.clear(); }
        for key in self.order.drain(len.min(self.order.len())..) { self.found.remove(&key); }
    }
}
/// Terms taken out of the arena, from the node `first` on, with the names of
/// their binders.
pub(crate) struct Steps {
    pub(crate) first: usize,
    pub(crate) nodes: Vec<Node>,
    pub(crate) labels: Vec<(ExprId, heather_syntax_v2::SymId)>,
}
#[derive(Default)]
pub(crate) struct Arena {
    pub(crate) nodes: Vec<Node>,
    /// What is known about each node.
    pub(crate) about: Vec<About>,
    // Kept across declarations. Source and tactics mention few of these.
    pub(crate) big: Vec<Vec<u64>>,
    /// The low half of a node's hash, and its ID.
    pub(crate) shared: Vec<(u32, ExprId)>,
    pub(crate) shared_used: usize,
    pub(crate) hasher: std::hash::BuildHasherDefault<heather_k1::hash::Fixed>,
    // Don't look for finished terms again until this few steps are left.
    pub(crate) next_ask: usize,
    /// The types of the local variables, outermost first. Empty if unknown.
    pub(crate) scope: Vec<ExprId>,
    /// Inside an attempt to compare calls by their arguments.
    pub(crate) trying: bool,
    /// Before unfolding, compare two calls of one function with holes by
    /// their arguments.
    pub(crate) eager: bool,
    /// Inside such a comparison.
    pub(crate) nested: bool,
    /// Comparing two proofs in bars, to fill their holes.
    pub(crate) within_bars: bool,
    /// Keep an equation that a hole blocks until the hole is filled.
    pub(crate) patient: bool,
    /// Comparing parts of two terms without holes.
    pub(crate) finished: bool,
    /// Do so in the next attempt before trying anything else.
    pub(crate) expectant: bool,
    /// The function that is being defined by a measure, and how many arguments
    /// it takes besides the proof that the measure goes down.
    pub(crate) itself: Option<super::print::Itself>,
    /// If a hole sees a variable and also gets it as an argument, take the argument.
    pub(crate) presuming: bool,
    /// Comparing the sides of a proof by evaluation. Its calls are there to be
    /// evaluated, so little is spent on whether their arguments are equal.
    pub(crate) proving: bool,
    /// Answers found in attempts. Without them, terms compared in a failed
    /// one would be compared again after unfolding, at every level. Equal terms
    /// stay equal. For others this has the number of holes filled at the time,
    /// since they can still agree once another one is.
    pub(crate) decided: HashMap<(ExprId, ExprId), Option<usize>>,
    /// Whether equations stay asleep when their holes are filled.
    pub(crate) held: bool,
    /// Terms after a shift or a substitution: which one, and the term with the
    /// binders above it. A value put under a binder is copied, and without
    /// this once for every path to each of its parts.
    pub(crate) moved: Memo<(u64, u64), ExprId>,
    /// A decrease proved before a chain of guards is usually enough for
    /// all the remaining calls. Undo these entries with their expressions.
    pub(crate) decreases: Vec<super::decreases::Decrease>,
    /// The bodies of definitions and the types in signatures, at a list of
    /// universes. They are graphs, and unfolded again and again.
    pub(crate) imported: Memo<(k1_arena::ExprId, u32), ExprId>,
    /// What terms come to when their head is evaluated. The holes in them are open.
    pub(crate) heads: Memo<ExprId, ExprId>,
    /// Closed terms without holes, as the kernel has them.
    pub(crate) sent: Memo<ExprId, heather_k1::Expr>,
    /// Closed level-constant terms without holes, as flat `QuestionPool` IDs.
    pub(crate) sent_q: Memo<ExprId, super::ask::QId>,
    pub(crate) questions: super::ask::Questions,
    /// The instances that were tried in this declaration and don't fit, each with
    /// the type and the instances that were in scope.
    pub(crate) misfits: HashSet<Vec<u64>>,
    /// The same for the current [Arena::rewrite] alone.
    pub(crate) rewritten: super::side::Rewritten,
    pub(crate) seen: super::side::Marks,
    /// Calls whose arguments couldn't be compared.
    pub(crate) abandoned: HashSet<(ExprId, ExprId)>,
    /// What the source called some binders, for printing. In node order.
    pub(crate) labels: Vec<(ExprId, heather_syntax_v2::SymId)>,
    /// The same for the parts that a pattern named, by context position, until
    /// their arm is a function.
    pub(crate) parts: Vec<(usize, heather_syntax_v2::SymId)>,
    pub(crate) slots: Vec<Slot>,
    pub(crate) trail: Vec<MetaId>,
    /// Solutions that got a plainer name since, and what they were.
    pub(crate) renamed: Vec<(MetaId, ExprId)>,
    /// Equal terms with a filled hole on both sides. A new name for one side
    /// is also one for the other.
    pub(crate) links: Vec<(ExprId, ExprId, bool)>,
    /// Holes before this one belong to a finished statement, whose proof must
    /// not change what it says.
    pub(crate) stated: usize,
    /// Universe slots before this one belong to a finished statement, whose
    /// proof must not silently fill them.
    pub(crate) stated_levels: usize,
    pub(crate) normal: super::side::Filled,
    pub(crate) stack: Vec<ExprId>,
    pub(crate) domains: Vec<ExprId>,
    pub levels: super::levels::Levels,
    /// How many steps the kernel may take over this declaration.
    pub fuel: u64,
    pub(crate) waiting: Vec<Equation>,
    /// Leave everything as it is after a failure, to say what failed.
    pub(crate) telling: bool,
    /// The comparison that failed after it had waited.
    pub(crate) failed: Option<std::sync::Arc<Awaited>>,
    pub(crate) watches: Vec<Watch>,
    pub(crate) retired: Vec<usize>,
}

pub(crate) struct Mark(
    usize,
    usize,
    usize,
    super::levels::Mark,
    (usize, usize, usize),
    (usize, usize),
    [usize; 6],
);

impl Arena {
    pub fn mark(&self) -> Mark {
        Mark(
            self.nodes.len(),
            self.slots.len(),
            self.trail.len(),
            self.levels.mark(),
            (self.waiting.len(), self.watches.len(), self.retired.len()),
            (self.renamed.len(), self.links.len()),
            [
                self.moved.order.len(),
                self.imported.order.len(),
                self.heads.order.len(),
                self.sent.order.len(),
                self.sent_q.order.len(),
                self.decreases.len(),
            ],
        )
    }
    /// Snapshot of arena growth/trail counters for pruning rollback-safe declaration-local caches.
    pub(crate) fn arena_stamp(&self) -> (usize, usize, usize, usize, usize, usize) {
        let (le, ls, lt, _, ll) = self.levels.mark();
        (self.nodes.len(), self.trail.len(), le, ls, lt, ll)
    }
    /// Whether any meta or level slot created before `(meta_slots, level_slots)` was assigned.
    pub(crate) fn touched_before(&self, meta_slots: usize, meta_trail: usize, level_slots: usize, level_trail: usize) -> bool {
        self.trail[meta_trail..].iter().any(|m| (m.0 as usize) < meta_slots)
            || self.levels.touched_before(level_slots, level_trail)
    }
    /// Whether the term is still there, after a [Self::rollback].
    pub(crate) fn holds(&self, x: ExprId) -> bool { x.index() < self.nodes.len() }
    pub fn rollback(&mut self, Mark(n, s, t, levels, waiting, (renamed, links), found): Mark) {
        self.links.truncate(links);
        for (m, old) in self.renamed.drain(renamed..).rev() { self.slots[m.0 as usize].solution = Some(old); }
        self.levels.rollback(levels);
        let (eq, edges, done) = waiting;
        for i in self.retired.drain(done..) {
            self.waiting[i].active = true
        }
        for edge in self.watches.drain(edges..).rev() {
            self.slots[edge.meta.0 as usize].watch = edge.previous;
        }
        self.waiting.truncate(eq);
        for id in self.trail.drain(t..).rev() {
            self.slots[id.0 as usize].solution = None;
        }
        self.slots.truncate(s);
        self.unshare(n);
        self.nodes.truncate(n);
        self.about.truncate(n);
        while self.labels.last().is_some_and(|l| l.0.index() >= n) { self.labels.pop(); }
        self.parts.clear();
        self.normal.undone();
        self.forget(found);
        self.questions.operators.prune(n, t, levels.0, levels.1, levels.2, levels.4);
        // These name nodes and depend on solutions.
        self.decided.clear();
        self.abandoned.clear();
    }
    /// What follows leaves no trace after [Self::end_aside]: neither steps, nor terms, nor
    /// answers that would save work later. Writing down what is done must not
    /// change what is done.
    pub(crate) fn aside(&mut self) -> Aside {
        let outer = Aside {
            mark: self.mark(), fuel: (self.levels.fuel, self.next_ask), parts: self.parts.clone(),
            normal: std::mem::take(&mut self.normal), decided: std::mem::take(&mut self.decided), abandoned: std::mem::take(&mut self.abandoned),
        };
        (self.levels.fuel, self.next_ask) = (super::print::FUEL, usize::MAX);
        outer
    }
    pub(crate) fn end_aside(&mut self, Aside { mark, fuel, parts, normal, decided, abandoned }: Aside) {
        self.rollback(mark);
        (self.levels.fuel, self.next_ask) = fuel;
        (self.parts, self.normal, self.decided, self.abandoned) = (parts, normal, decided, abandoned);
    }
    pub(crate) fn forget(&mut self, [moved, imported, heads, sent, sent_q, decreases]: [usize; 6]) {
        self.moved.truncate(moved);
        self.imported.truncate(imported);
        self.heads.truncate(heads);
        self.sent.truncate(sent);
        self.sent_q.truncate(sent_q);
        self.decreases.truncate(decreases);
    }
    pub(crate) fn imported(&self, x: k1_arena::ExprId, args: u32) -> Option<ExprId> { self.imported.get((x, args)) }
    pub(crate) fn remember_import(&mut self, x: k1_arena::ExprId, args: u32, y: ExprId) { self.imported.insert((x, args), y); }
    /// What evaluating the head of `x` gave before. Ask with the filled holes
    /// put in: once another one is filled, that is a different term.
    pub(crate) fn head_found(&self, x: ExprId) -> Option<ExprId> { self.heads.get(x) }
    pub(crate) fn remember_head(&mut self, x: ExprId, y: ExprId) { self.heads.insert(x, y); }
    /// Drop the terms made since `mark` that nothing kept, such as the steps
    /// of evaluating a table. Terms are kept by the holes that were filled and
    /// the equations that wait. The caller must hold no other new ones.
    pub(crate) fn discard_steps(&mut self, mark: &Mark) -> Result<()> {
        let &Mark(n, slots, trail, _, (waiting, ..), (renamed, links), found) = mark;
        if self.nodes.len() - n < 1 << 12 { return Ok(()) }
        self.unshare(n);
        let steps = self.nodes.split_off(n);
        self.about.truncate(n);
        let labels = self.labels.split_off(self.labels.partition_point(|l| l.0.index() < n));
        self.normal.undone();
        self.forget(found);
        self.decided.clear();
        self.abandoned.clear();
        let steps = Steps { first: n, nodes: steps, labels };
        let mut kept = vec![None; steps.nodes.len()];
        // A hole that got a plainer name can have been filled before.
        let mut filled: Vec<_> = self.trail[trail..].iter().chain(self.renamed[renamed..].iter().map(|r| &r.0)).map(|m| m.0 as usize).collect();
        filled.sort_unstable();
        filled.dedup();
        for m in filled {
            let x = self.slots[m].solution.ok_or("missing solution")?;
            self.slots[m].solution = Some(self.keep(x, &steps, &mut kept)?);
        }
        for i in renamed..self.renamed.len() { self.renamed[i].1 = self.keep(self.renamed[i].1, &steps, &mut kept)?; }
        for i in links..self.links.len() {
            let (x, y, same) = self.links[i];
            self.links[i] = (self.keep(x, &steps, &mut kept)?, self.keep(y, &steps, &mut kept)?, same);
        }
        for i in slots..self.slots.len() { self.slots[i].ty = self.keep(self.slots[i].ty, &steps, &mut kept)?; }
        for i in waiting..self.waiting.len() {
            let eq = &self.waiting[i];
            let (lhs, rhs, mut scope) = (eq.lhs, eq.rhs, eq.scope.clone());
            for x in &mut scope { *x = self.keep(*x, &steps, &mut kept)?; }
            let (lhs, rhs) = (self.keep(lhs, &steps, &mut kept)?, self.keep(rhs, &steps, &mut kept)?);
            let eq = &mut self.waiting[i];
            (eq.lhs, eq.rhs, eq.scope) = (lhs, rhs, scope);
        }
        Ok(())
    }
    pub(crate) fn keep(&mut self, x: ExprId, steps: &Steps, kept: &mut [Option<ExprId>]) -> Result<ExprId> {
        let base = steps.first;
        // Children come first, so a stack of what is still missing will do.
        let mut todo = vec![x];
        while let Some(&y) = todo.last() {
            let Some(i) = y.index().checked_sub(base).filter(|&i| kept[i].is_none()) else { todo.pop(); continue };
            let missing = todo.len();
            todo.extend(steps.nodes[i].children().filter(|c| c.index().checked_sub(base).is_some_and(|c| kept[c].is_none())));
            if todo.len() > missing { continue }
            let node = steps.nodes[i].map(|c, _| Ok(c.index().checked_sub(base).map_or(c, |c| kept[c].unwrap())))?;
            let name = steps.labels.binary_search_by_key(&y.0, |l| l.0.0).ok().map(|l| steps.labels[l].1);
            kept[i] = Some(self.binder(node, name)?);
        }
        Ok(x.index().checked_sub(base).map_or(x, |i| kept[i].unwrap()))
    }
    /// Which of the first 63 variables are free. The top bit is for the rest.
    pub(crate) fn free_bits(&self, x: ExprId) -> u64 { self.about[x.index()].free }
    /// Whether what a term is depends on an unsolved variable.
    pub(crate) fn open_head(&self, mut x: ExprId) -> bool {
        loop {
            match self.get(x) {
                App(f, _) => x = f,
                Meta(m) => match self.slots[m.0 as usize].solution {
                    Some(solution) => x = solution,
                    None => return true,
                },
                _ => return false,
            }
        }
    }

    pub fn small(&self) -> bool {
        self.nodes.capacity() <= 1024 && self.watches.capacity() <= 1024
    }
    pub fn reset(&mut self) {
        self.rollback(Mark(0, 0, 0, Default::default(), Default::default(), (0, 0), [0; 6]));
        self.questions.clear();
        self.misfits.clear();
        self.stated = 0;
        self.stated_levels = 0;
        self.itself = None;
        // A declaration's cost must not depend on the ones before it.
        self.shared.clear();
        self.shared.shrink_to(1 << 12);
        self.shared_used = 0;
        self.nodes.reserve(16);
        // Canonical closed atoms share their zonk and export entries.
        self.nodes.extend([Nat, Sort(0)]);
        self.about.extend([About::default(); 2]);
        self.levels.reset();
        self.fuel = super::GAS;
        self.next_ask = usize::MAX;
    }
    /// Keep the names in what is elaborated so far.
    pub(crate) fn finish_statement(&mut self, module: &Module) -> Result<()> {
        self.settle_links(module)?;
        self.stated = self.slots.len();
        self.stated_levels = self.levels.slot_count();
        Ok(())
    }
    pub(crate) fn renames(&self) -> usize { self.renamed.len() }
    pub fn solved_since(&self, mark: &Mark) -> bool {
        self.slots[mark.1..].iter().all(|s| s.solution.is_some())
    }
    pub fn is_solved(&mut self, x: ExprId) -> bool {
        let Ok(z) = self.zonk(x) else { return false };
        self.is_ground(z)
    }
    pub(crate) fn hole_type(&self, m: MetaId) -> ExprId { self.slots[m.0 as usize].ty }
    /// How many of a hole's arguments are its context. More can follow for a
    /// hole that is a function.
    pub(crate) fn hole_scope(&self, m: MetaId) -> usize { self.slots[m.index() as usize].scope }
    pub(crate) fn hole_count(&self) -> usize { self.slots.len() }
    /// The type and the value of a solved type hole whose universe is still open.
    pub(crate) fn open_sort_hole(&mut self, m: usize) -> Result<Option<(ExprId, ExprId)>> {
        let Some(value) = self.slots[m].solution else { return Ok(None) };
        let mut cod = self.slots[m].ty;
        loop {
            cod = self.solved(cod);
            match self.get(cod) {
                Pi(_, b) => cod = b,
                Sort(level) if !self.levels.is_closed(level)? => {
                    return Ok(Some((self.zonk(self.slots[m].ty)?, self.zonk(value)?)));
                }
                _ => return Ok(None),
            }
        }
    }
    /// How many equations wait for a hole.
    pub(crate) fn open_count(&self) -> usize { self.waiting.len() - self.retired.len() }
    /// How many equations wait for something other than an unresolved instance.
    pub(crate) fn open_other(&self) -> usize { self.waiting.iter().filter(|eq| eq.active && eq.waiting_for != WaitFor::Instance).count() }
    /// Whether every universe in a term is known.
    pub(crate) fn knows_levels(&mut self, x: ExprId) -> Result<bool> {
        if self.levels.finish().is_ok() { return Ok(true) }
        let (mut todo, mut seen) = (vec![self.zonk(x)?], HashSet::default());
        while let Some(x) = todo.pop() {
            if !seen.insert(x) { continue }
            self.tick(0)?;
            let node = self.get(x);
            let known = match node {
                Sort(l) | Unit(l) | Triv(l) | Empty(l) => self.levels.is_closed(l)?,
                Global(_, ls) | Rec(_, ls) => {
                    let ls = self.levels.args(ls).to_vec();
                    let mut known = true;
                    for l in ls { known = known && self.levels.is_closed(l)?; }
                    known
                }
                _ => true,
            };
            if !known { return Ok(false) }
            todo.extend(node.children());
        }
        Ok(true)
    }
    /// A proof can mention a universe that nothing in it determines, such as
    /// that of a type it only passes on. Any will do then, but one in the
    /// statement itself has to be known.
    pub(crate) fn settle_proof(&mut self, claim: ExprId) -> Result<()> {
        if self.levels.finish().is_ok() || !self.knows_levels(claim)? { return Ok(()) }
        self.levels.settle_from(self.stated_levels)
    }
    pub fn finish(&self) -> Result<()> {
        self.levels.finish()?;
        ensure(
            self.waiting.len() == self.retired.len(),
            "blocked conversion",
        )?;
        if self.slots.len() != self.trail.len() {
            let e = Box::<super::Error>::from(UNSOLVED);
            let site = self.slots.iter().find(|s| s.solution.is_none()).and_then(|s| s.site);
            return Err(if let Some(span) = site { e.at(span) } else { e });
        }
        Ok(())
    }
    pub fn locate_last_meta(&mut self, span: super::Span) {
        self.slots.last_mut().unwrap().site = Some(span);
    }
    pub fn meta_type(&self, m: MetaId) -> ExprId {
        self.slots[m.0 as usize].ty
    }
    #[inline]
    pub fn get(&self, x: ExprId) -> Node {
        self.nodes[x.0 as usize]
    }
    #[inline]
    /// A literal of any size, from words without trailing zeros.
    pub fn number(&mut self, n: Vec<u64>) -> Result<Node> {
        Ok(match n[..] {
            [] => Lit(0),
            [n] => Lit(n),
            _ => {
                let i = self.big.iter().position(|m| *m == n).unwrap_or_else(|| {
                    self.big.push(n);
                    self.big.len() - 1
                });
                Big(u32::try_from(i).map_err(|_| "expression overflow")?)
            }
        })
    }
    pub fn words(&self, n: Node) -> Option<Vec<u64>> {
        match n {
            Zero | Lit(0) => Some(vec![]),
            Lit(n) => Some(vec![n]),
            Big(i) => Some(self.big[i as usize].clone()),
            _ => None,
        }
    }
    /// One less than a nonzero literal.
    pub fn pred(&mut self, n: Node) -> Result<ExprId> {
        let n = match n {
            Lit(n) if n > 0 => Lit(n - 1),
            Big(i) => {
                let n = k1_arena::nat::sub(&self.big[i as usize], &[1]).ok_or("Nat literal")?;
                self.number(n)?
            }
            _ => return Err("Nat literal".into()),
        };
        self.put(n)
    }
    /// Terms with a lower index than this are there already.
    pub(crate) fn term_count(&self) -> usize { self.nodes.len() }
    /// The ID of a term. Equal terms have equal IDs, from the first one on, so
    /// what is found doesn't depend on how many there are.
    pub fn put(&mut self, node: Node) -> Result<ExprId> {
        match node {
            Nat => return Ok(ExprId::NAT),
            Sort(0) => return Ok(ExprId(1)),
            _ => (),
        }
        let id = ExprId(
            self.nodes
                .len()
                .try_into()
                .map_err(|_| "expression overflow")?,
        );
        let old = self.share(node, id);
        if old != id { return Ok(old); }
        let (loose, free) = if let Var(i) = node { (i.saturating_add(1), 1 << i.min(63)) } else { (0, 0) };
        let mut about = About { free, loose, holes: matches!(node, Meta(_)) };
        node.map(|x, bind| {
            let inner = self.about[x.index()];
            about.loose = about.loose.max(inner.loose.saturating_sub(bind));
            about.free |= inner.free >> bind | inner.free & 1 << 63;
            about.holes |= inner.holes;
            Ok(x)
        })?;
        self.nodes.push(node);
        self.about.push(about);
        Ok(id)
    }
    /// Make a binder that the source gives a name.
    pub fn binder(&mut self, node: Node, name: Option<heather_syntax_v2::SymId>) -> Result<ExprId> {
        let x = self.put(node)?;
        // An older node can be shared, and keeps the name it has, if any.
        if let Some(name) = name {
            if self.labels.last().is_none_or(|l| l.0.0 < x.0) {
                self.labels.push((x, name));
            } else if let Err(at) = self.labels.binary_search_by_key(&x.0, |l| l.0.0) {
                self.labels.insert(at, (x, name));
            }
        }
        Ok(x)
    }
    pub fn labelled(&self, x: ExprId) -> Option<heather_syntax_v2::SymId> {
        self.labels.binary_search_by_key(&x.0, |l| l.0.0).ok().map(|i| self.labels[i].1)
    }
    // Large dependent substitutions rebuild the same spines. This table of IDs
    // finds every earlier copy, so a term's cost doesn't depend on which
    // hashes happen to collide. Zero marks a free slot.
    #[inline(never)]
    pub(crate) fn share(&mut self, node: Node, id: ExprId) -> ExprId {
        if self.shared_used * 2 >= self.shared.len() {
            let size = (self.nodes.len() * 4).next_power_of_two().max(1 << 8);
            self.shared.clear();
            self.shared.resize(size, (0, ExprId(0)));
            self.shared_used = 0;
            for i in 2..self.nodes.len() { self.find(self.nodes[i], ExprId(i as u32)); }
        }
        self.find(node, id)
    }
    /// Take the terms from `n` on out of the table, before they go. The newest
    /// is the first to go, so nothing was put further along because of it, and
    /// its slot is simply free again.
    pub(crate) fn unshare(&mut self, n: usize) {
        if n == 0 {
            self.shared.clear();
            self.shared_used = 0;
            return
        }
        let Some(mask) = self.shared.len().checked_sub(1) else { return };
        for id in (n..self.nodes.len()).rev() {
            let hash = std::hash::BuildHasher::hash_one(&self.hasher, self.nodes[id]);
            let mut slot = (hash >> 32) as usize & mask;
            while self.shared[slot].1 != ExprId(0) {
                if self.shared[slot].1.index() == id {
                    self.shared[slot] = (0, ExprId(0));
                    self.shared_used -= 1;
                    break
                }
                slot = (slot + 1) & mask;
            }
        }
    }
    /// The ID already in the table for this node, or `id` after adding it.
    pub(crate) fn find(&mut self, node: Node, id: ExprId) -> ExprId {
        let mask = self.shared.len() - 1;
        let hash = std::hash::BuildHasher::hash_one(&self.hasher, node);
        let (tag, mut slot) = (hash as u32, (hash >> 32) as usize & mask);
        loop {
            let (found, old) = self.shared[slot];
            if old == ExprId(0) {
                self.shared[slot] = (tag, id);
                self.shared_used += 1;
                return id;
            }
            // Reading the node is what takes long.
            if found == tag && self.nodes[old.index()] == node { return old; }
            slot = (slot + 1) & mask;
        }
    }
    #[inline]
    pub fn tick(&mut self, d: usize) -> Result<()> {
        ensure(d < heather_k1::nesting::limit(), "depth")?;
        self.levels.charge(1)
    }
    // Every slot is closed over its creation context, oldest argument first.
    pub fn fresh(
        &mut self,
        ctx: &[(Option<heather_syntax_v2::SymId>, ExprId)],
        mut ty: ExprId,
    ) -> Result<ExprId> {
        for &(_, a) in ctx.iter().rev() {
            ty = self.put(Pi(a, ty))?;
        }
        let m = MetaId(self.slots.len().try_into().map_err(|_| "meta overflow")?);
        self.slots.push(Slot {
            site: None,
            scope: ctx.len(),
            ty,
            solution: None,
            watch: None,
            asked: false,
        });
        let mut x = self.put(Meta(m))?;
        for i in (0..ctx.len()).rev() {
            let v = self.put(Var(i as u32))?;
            x = self.put(App(x, v))?;
        }
        Ok(x)
    }

    /// A variable that is no binder's, for a search whose terms stay closed.
    /// Bind it in the finished proof, then [Self::retire] it.
    pub fn variable(&mut self, ty: ExprId) -> Result<ExprId> { self.fresh(&[], ty) }
    pub fn retire(&mut self, x: ExprId) -> Result<()> {
        let Meta(m) = self.get(x) else { return Ok(()) };
        if self.slots[m.0 as usize].solution.is_some() { return Ok(()) }
        self.slots[m.0 as usize].solution = Some(self.put(Triv(0))?);
        self.trail.push(m);
        self.normal.more();
        Ok(())
    }
}
