use heather_k1::hash::{HashMap, HashSet};
use super::{Module, Result, ensure};
use Node::*;

pub(crate) const UNSOLVED: &str = "unsolved implicit";
/// A term for the kernel has a hole, or a universe that isn't known.
pub(crate) const OPEN: &str = "tactic needs a fully resolved goal and rules";

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct ExprId(u32);
impl ExprId {
    pub const NAT: Self = Self(0);
    pub fn index(self) -> usize {
        self.0 as usize
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct MetaId(u32);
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
        pub(super) enum Node {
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
                let node = self.get(x);
                for y in node.children() { self.kernel_expr(y, memo, depth + 1)?; }
                let t = self.kernel_node(node, |y, _| memo[&y].clone())?;
                memo.insert(x, t.clone());
                Ok(t)
            }
            /// The kernel's form of a node, given those of its children. `child`
            /// also gets how many variables the node binds in that child.
            pub(super) fn kernel_node(&mut self, node: Node, mut child: impl FnMut(ExprId, u32) -> heather_k1::Expr) -> Result<heather_k1::Expr> {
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
                if self.about[root.index()].holes { return false; }
                let mut todo = vec![root];
                let mut seen = HashSet::default();
                while let Some(x) = todo.pop() {
                    if !seen.insert(x) { continue; }
                    if seen.len() > 4096 { return false; }
                    match self.get(x) {
                        Meta(_) => return false,
                        Var(_) | Lit(_) | Big(_) | Global(..) | Rec(..) $(| $atom)* $(| $level(_))* => {}
                        $($tag($($x),+) => { $(todo.push($x);)+ })*
                    }
                }
                true
            }
            /// How many unsolved variables a term has left.
            pub fn unsolved(&mut self, root: ExprId) -> Result<usize> { Ok(self.open_holes(root)?.len()) }
            /// The holes that nothing filled.
            pub fn open_holes(&mut self, root: ExprId) -> Result<Vec<MetaId>> {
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
const ASIDE: u32 = 1 << 30;

struct Slot {
    site: Option<super::Span>,
    /// The size of the context that it was made in.
    scope: usize,
    ty: ExprId,
    solution: Option<ExprId>,
    watch: Option<usize>,
    /// Whether a class is about it, as in `CommMonoid<u64>(?op)`.
    asked: bool,
}
/// An expression whose type had to wait before it could be compared with the
/// one that was expected.
pub(super) struct Awaited {
    pub span: super::Span,
    pub expected: ExprId,
    pub found: ExprId,
    pub ctx: Vec<(Option<heather_syntax_v2::SymId>, ExprId)>,
}
struct Equation {
    /// What it is a part of, for the message if it fails.
    about: Option<std::sync::Arc<Awaited>>,
    /// The kernel compares these sides anyway, so they only matter while they
    /// have holes.
    proof: bool,
    scope: Vec<ExprId>,
    lhs: ExprId,
    rhs: ExprId,
    active: bool,
}
struct Watch {
    meta: MetaId,
    equation: usize,
    previous: Option<usize>,
}
/// What a term mentions. Walks and new terms ask for all of it at once.
#[derive(Clone, Copy, Default)]
struct About {
    /// Bit `i` says that variable `i` is free in the term. The top bit stands
    /// for every variable from 63 on.
    free: u64,
    /// A bound on the variables it mentions from outside.
    loose: u32,
    /// Whether a metavariable is written anywhere in it. If not, no solution
    /// can change it.
    holes: bool,
}

impl About {
    /// Whether none of `n` variables occurs, from `cut` on. No if that isn't known.
    fn lacks(self, cut: u32, n: usize) -> bool {
        cut as usize + n <= 63 && self.free >> cut & ((1 << n) - 1) == 0
    }
}

/// What [Arena::aside] keeps.
pub(super) struct Aside {
    mark: Mark,
    fuel: (usize, usize),
    parts: Vec<(usize, heather_syntax_v2::SymId)>,
    normal: super::side::Filled,
    decided: HashMap<(ExprId, ExprId), Option<usize>>,
    abandoned: HashSet<(ExprId, ExprId)>,
}

/// Results to find again, in the order they were found. Going back to a mark
/// forgets the later ones, so the cost of a declaration only depends on it.
pub(super) struct Memo<K, V> { found: HashMap<K, V>, order: Vec<K> }
impl<K, V> Default for Memo<K, V> {
    fn default() -> Self { Self { found: HashMap::default(), order: vec![] } }
}
impl<K: Copy + Eq + std::hash::Hash, V: Clone> Memo<K, V> {
    pub(super) fn get(&self, key: K) -> Option<V> { self.found.get(&key).cloned() }
    pub(super) fn insert(&mut self, key: K, value: V) {
        if self.found.insert(key, value).is_none() { self.order.push(key); }
    }
    fn truncate(&mut self, len: usize) {
        if len == 0 { self.found.clear(); }
        for key in self.order.drain(len.min(self.order.len())..) { self.found.remove(&key); }
    }
}
/// Terms taken out of the arena, from the node `first` on, with the names of
/// their binders.
struct Steps {
    first: usize,
    nodes: Vec<Node>,
    labels: Vec<(ExprId, heather_syntax_v2::SymId)>,
}
#[derive(Default)]
pub(super) struct Arena {
    nodes: Vec<Node>,
    /// What is known about each node.
    about: Vec<About>,
    // Kept across declarations. Source and tactics mention few of these.
    big: Vec<Vec<u64>>,
    /// The low half of a node's hash, and its ID.
    shared: Vec<(u32, ExprId)>,
    shared_used: usize,
    hasher: std::hash::BuildHasherDefault<heather_k1::hash::Fixed>,
    // Don't look for finished terms again until this few steps are left.
    pub(super) next_ask: usize,
    /// The types of the local variables, outermost first. Empty if unknown.
    pub(super) scope: Vec<ExprId>,
    /// Inside an attempt to compare calls by their arguments.
    pub(super) trying: bool,
    /// Before unfolding, compare two calls of one function with holes by
    /// their arguments.
    eager: bool,
    /// Inside such a comparison.
    pub(super) nested: bool,
    /// Comparing two proofs in bars, to fill their holes.
    pub(super) within_bars: bool,
    /// Keep an equation that a hole blocks until the hole is filled.
    patient: bool,
    /// Comparing parts of two terms without holes.
    finished: bool,
    /// Do so in the next attempt before trying anything else.
    pub(super) expectant: bool,
    /// The function that is being defined by a measure, and how many arguments
    /// it takes besides the proof that the measure goes down.
    pub(super) itself: Option<super::print::Itself>,
    /// If a hole sees a variable and also gets it as an argument, take the argument.
    presuming: bool,
    /// Comparing the sides of a proof by evaluation. Its calls are there to be
    /// evaluated, so little is spent on whether their arguments are equal.
    pub(super) proving: bool,
    /// Answers found in attempts. Without them, terms compared in a failed
    /// one would be compared again after unfolding, at every level. Equal terms
    /// stay equal. For others this has the number of holes filled at the time,
    /// since they can still agree once another one is.
    decided: HashMap<(ExprId, ExprId), Option<usize>>,
    /// Whether equations stay asleep when their holes are filled.
    held: bool,
    /// Terms after a shift or a substitution: which one, and the term with the
    /// binders above it. A value put under a binder is copied, and without
    /// this once for every path to each of its parts.
    moved: Memo<(u64, u64), ExprId>,
    /// The bodies of definitions and the types in signatures, at a list of
    /// universes. They are graphs, and unfolded again and again.
    imported: Memo<(k1_arena::ExprId, u32), ExprId>,
    /// What terms come to when their head is evaluated. The holes in them are open.
    heads: Memo<ExprId, ExprId>,
    /// Closed terms without holes, as the kernel has them.
    pub(super) sent: Memo<ExprId, heather_k1::Expr>,
    pub(super) questions: super::ask::Questions,
    /// The instances that were tried in this declaration and don't fit, each with
    /// the type and the instances that were in scope.
    pub(super) misfits: HashSet<Vec<u64>>,
    /// The same for the current [Arena::rewrite] alone.
    rewritten: super::side::Rewritten,
    seen: super::side::Marks,
    /// Calls whose arguments couldn't be compared.
    pub(super) abandoned: HashSet<(ExprId, ExprId)>,
    /// What the source called some binders, for printing. In node order.
    labels: Vec<(ExprId, heather_syntax_v2::SymId)>,
    /// The same for the parts that a pattern named, by context position, until
    /// their arm is a function.
    pub(super) parts: Vec<(usize, heather_syntax_v2::SymId)>,
    pub(super) leaves: Vec<(k1_arena::ExprId, heather_k1::Expr)>,
    slots: Vec<Slot>,
    trail: Vec<MetaId>,
    /// Solutions that got a plainer name since, and what they were.
    renamed: Vec<(MetaId, ExprId)>,
    /// Equal terms with a filled hole on both sides. A new name for one side
    /// is also one for the other.
    pub(super) links: Vec<(ExprId, ExprId, bool)>,
    /// Holes before this one belong to a finished statement, whose proof must
    /// not change what it says.
    stated: usize,
    normal: super::side::Filled,
    stack: Vec<ExprId>,
    domains: Vec<ExprId>,
    pub levels: super::levels::Levels,
    /// How many steps the kernel may take over this declaration.
    pub fuel: u64,
    waiting: Vec<Equation>,
    /// Leave everything as it is after a failure, to say what failed.
    telling: bool,
    /// The comparison that failed after it had waited.
    pub(super) failed: Option<std::sync::Arc<Awaited>>,
    watches: Vec<Watch>,
    retired: Vec<usize>,
}

pub(super) struct Mark(
    usize,
    usize,
    usize,
    super::levels::Mark,
    (usize, usize, usize),
    (usize, usize),
    [usize; 4],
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
            [self.moved.order.len(), self.imported.order.len(), self.heads.order.len(), self.sent.order.len()],
        )
    }
    /// Whether the term is still there, after a [Self::rollback].
    pub(super) fn holds(&self, x: ExprId) -> bool { x.index() < self.nodes.len() }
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
        // These name nodes and depend on solutions.
        self.decided.clear();
        self.abandoned.clear();
    }
    /// What follows leaves no trace after [Self::end_aside]: neither steps, nor terms, nor
    /// answers that would save work later. Writing down what is done must not
    /// change what is done.
    pub(super) fn aside(&mut self) -> Aside {
        let outer = Aside {
            mark: self.mark(), fuel: (self.levels.fuel, self.next_ask), parts: self.parts.clone(),
            normal: std::mem::take(&mut self.normal), decided: std::mem::take(&mut self.decided), abandoned: std::mem::take(&mut self.abandoned),
        };
        (self.levels.fuel, self.next_ask) = (super::print::FUEL, usize::MAX);
        outer
    }
    pub(super) fn end_aside(&mut self, Aside { mark, fuel, parts, normal, decided, abandoned }: Aside) {
        self.rollback(mark);
        (self.levels.fuel, self.next_ask) = fuel;
        (self.parts, self.normal, self.decided, self.abandoned) = (parts, normal, decided, abandoned);
    }
    fn forget(&mut self, [moved, imported, heads, sent]: [usize; 4]) {
        self.moved.truncate(moved);
        self.imported.truncate(imported);
        self.heads.truncate(heads);
        self.sent.truncate(sent);
    }
    pub(super) fn imported(&self, x: k1_arena::ExprId, args: u32) -> Option<ExprId> { self.imported.get((x, args)) }
    pub(super) fn remember_import(&mut self, x: k1_arena::ExprId, args: u32, y: ExprId) { self.imported.insert((x, args), y); }
    /// What evaluating the head of `x` gave before. Ask with the filled holes
    /// put in: once another one is filled, that is a different term.
    pub(super) fn head_found(&self, x: ExprId) -> Option<ExprId> { self.heads.get(x) }
    pub(super) fn remember_head(&mut self, x: ExprId, y: ExprId) { self.heads.insert(x, y); }
    /// Drop the terms made since `mark` that nothing kept, such as the steps
    /// of evaluating a table. Terms are kept by the holes that were filled and
    /// the equations that wait. The caller must hold no other new ones.
    pub(super) fn discard_steps(&mut self, mark: &Mark) -> Result<()> {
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
    fn keep(&mut self, x: ExprId, steps: &Steps, kept: &mut [Option<ExprId>]) -> Result<ExprId> {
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
    pub(super) fn free_bits(&self, x: ExprId) -> u64 { self.about[x.index()].free }
    /// Whether what a term is depends on an unsolved variable.
    pub(super) fn open_head(&self, mut x: ExprId) -> bool {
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
        self.rollback(Mark(0, 0, 0, Default::default(), Default::default(), (0, 0), [0; 4]));
        self.leaves.clear();
        self.questions.clear();
        self.misfits.clear();
        self.stated = 0;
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
    pub(super) fn finish_statement(&mut self, module: &Module) -> Result<()> {
        self.settle_links(module)?;
        self.stated = self.slots.len();
        Ok(())
    }
    pub(super) fn renames(&self) -> usize { self.renamed.len() }
    pub fn solved_since(&self, mark: &Mark) -> bool {
        self.slots[mark.1..].iter().all(|s| s.solution.is_some())
    }
    pub fn is_solved(&mut self, x: ExprId) -> bool {
        let Ok(z) = self.zonk(x) else { return false };
        self.is_ground(z)
    }
    pub(super) fn hole_type(&self, m: MetaId) -> ExprId { self.slots[m.0 as usize].ty }
    /// How many of a hole's arguments are its context. More can follow for a
    /// hole that is a function.
    pub(super) fn hole_scope(&self, m: MetaId) -> usize { self.slots[m.index() as usize].scope }
    pub(super) fn hole_count(&self) -> usize { self.slots.len() }
    /// The type and the value of a hole that has one.
    pub(super) fn hole(&mut self, m: usize) -> Result<Option<(ExprId, ExprId)>> {
        let Some(value) = self.slots[m].solution else { return Ok(None) };
        let ty = self.slots[m].ty;
        Ok(Some((self.zonk(ty)?, self.zonk(value)?)))
    }
    /// How many equations wait for a hole.
    pub(super) fn open_count(&self) -> usize { self.waiting.len() - self.retired.len() }
    /// Whether every universe in a term is known.
    pub(super) fn knows_levels(&mut self, x: ExprId) -> Result<bool> {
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
    /// claim itself has to be known.
    pub(super) fn settle_proof(&mut self, claim: ExprId) -> Result<()> {
        if self.levels.finish().is_ok() || !self.knows_levels(claim)? { return Ok(()) }
        self.levels.settle_all()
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
    pub(super) fn term_count(&self) -> usize { self.nodes.len() }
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
        // An older node can be shared, and keeps the name it has.
        if let Some(name) = name && self.labels.last().is_none_or(|l| l.0.0 < x.0) { self.labels.push((x, name)) }
        Ok(x)
    }
    pub fn labelled(&self, x: ExprId) -> Option<heather_syntax_v2::SymId> {
        self.labels.binary_search_by_key(&x.0, |l| l.0.0).ok().map(|i| self.labels[i].1)
    }
    // Large dependent substitutions rebuild the same spines. This table of IDs
    // finds every earlier copy, so a term's cost doesn't depend on which
    // hashes happen to collide. Zero marks a free slot.
    #[inline(never)]
    fn share(&mut self, node: Node, id: ExprId) -> ExprId {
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
    fn unshare(&mut self, n: usize) {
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
    fn find(&mut self, node: Node, id: ExprId) -> ExprId {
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
    /// Put several terms in for variables, or rename variables. What that does
    /// to a part is only remembered until it is done, unlike for a single term.
    fn rewrite(&mut self, x: ExprId, d: usize, op: Op<'_>) -> Result<ExprId> {
        self.rewritten.start();
        self.walk(x, 0, d, op)
    }

    // One traversal for shifting, substitution, pattern inversion and zonking.
    fn walk(&mut self, x: ExprId, cut: u32, d: usize, op: Op<'_>) -> Result<ExprId> {
        // Nothing here can change. Without this, a term with much sharing is
        // copied once for every path to it.
        let about = self.about[x.index()];
        if if matches!(op, Op::Zonk) { !about.holes } else { about.loose <= cut } { return Ok(x) }
        // If the variable isn't here, it doesn't matter what it stands for.
        let op = match op {
            Op::Sub(_) if about.lacks(cut, 1) => Op::Drop(1),
            Op::Apply(args) if about.lacks(cut, args.len()) => Op::Drop(args.len() as u32),
            op => op,
        };
        self.tick(d)?;
        if matches!(op, Op::Zonk)
            && let Some(y) = self.filled_before(x)
        {
            return Ok(y);
        }
        if matches!(op, Op::Zonk) && matches!(self.get(x), App(..) | Meta(_)) {
            return self.spine(x, d);
        }
        let original = self.get(x);
        // Looking up what a variable became takes longer than doing it.
        let sharing = !matches!(original, Var(_));
        let at = |kind: u64, n: u32| Some((kind << 32 | u64::from(n), u64::from(x.0) << 32 | u64::from(cut)));
        let key = match op {
            Op::Shift(n) if sharing => at(0, n),
            Op::Sub(a) if sharing => at(1, a.0),
            Op::Drop(n) if sharing => at(2, n),
            _ => None,
        };
        let once = sharing && matches!(op, Op::Prefix(_) | Op::Apply(_) | Op::Invert(_) | Op::Abstract(_) | Op::Move(..));
        if let Some(y) = if once { self.rewritten.get(x, cut) } else { key.and_then(|k| self.moved.get(k)) } { return Ok(y); }
        let mut go = |y, c| self.walk(y, c, d + 1, op);
        let node = match original {
            Var(i) if i >= cut => match op {
                Op::Shift(n) => Var(i.checked_add(n).ok_or("index overflow")?),
                Op::Sub(a) if i == cut && cut == 0 => return Ok(a),
                Op::Sub(a) if i == cut => return self.walk(a, 0, d + 1, Op::Shift(cut)),
                Op::Sub(_) => Var(i - 1),
                Op::Drop(n) => Var(i - n),
                Op::Prefix(args) => {
                    let value = *args.iter().rev().nth((i - cut) as usize).ok_or("invalid parameter index")?;
                    return if cut == 0 { Ok(value) } else { self.walk(value, 0, d + 1, Op::Shift(cut)) };
                }
                Op::Apply(args) => match args.iter().rev().nth((i - cut) as usize) {
                    Some(&value) if cut == 0 => return Ok(value),
                    Some(&value) => return self.walk(value, 0, d + 1, Op::Shift(cut)),
                    None => Var(i - args.len() as u32),
                },
                Op::Invert(xs) => Var(cut + xs.lookup(i - cut).ok_or("scope escape")?),
                Op::Abstract(vars) => Var(match vars.iter().rev().position(|&v| v == Some(i - cut)) {
                    Some(j) => cut + j as u32,
                    None => i.checked_add(vars.len() as u32).ok_or("index overflow")?,
                }),
                Op::Move(from, to, new) => {
                    let pos = from.checked_sub(i - cut + 1).ok_or("invalid context position")?;
                    match new.get(&(pos as usize)) {
                        Some(&value) if cut == 0 => return Ok(value),
                        Some(&value) => return self.walk(value, 0, d + 1, Op::Shift(cut)),
                        None => Var(cut + to - 1 - pos),
                    }
                }
                Op::Zonk => Var(i),
            },
            n => n.map(|y, bind| go(y, cut + bind))?,
        };
        let y = if original == node { x } else {
            let name = if !self.labels.is_empty() && matches!(node, Pi(..) | Lam(..) | Sigma(..)) { self.labelled(x) } else { None };
            self.binder(node, name)?
        };
        if matches!(op, Op::Zonk) {
            self.remember(x, y)
        }
        if once { self.rewritten.insert(x, cut, y); }
        if let Some(k) = key { self.moved.insert(k, y); }
        Ok(y)
    }
    fn remember(&mut self, x: ExprId, y: ExprId) {
        self.normal.insert(x, y);
        self.normal.insert(y, y);
    }
    fn filled_before(&self, x: ExprId) -> Option<ExprId> { self.normal.get(x, |y| self.about[y.index()].holes) }
    // Follow both kinds of function edge on one explicit stack. Cache a
    // bare solution before consuming any of its caller's arguments.
    fn spine(&mut self, x: ExprId, d: usize) -> Result<ExprId> {
        let start = self.stack.len();
        let result = self.reduce_spine(x, d, start);
        self.stack.truncate(start);
        result
    }
    fn reduce_spine(&mut self, mut x: ExprId, d: usize, start: usize) -> Result<ExprId> {
        let mut y = loop {
            self.tick(d)?;
            if let Some(y) = self.filled_before(x) { break y; }
            let next = match self.get(x) {
                App(f, _) => f,
                Meta(m) => match self.slots[m.0 as usize].solution {
                    Some(v) => v,
                    None => break x,
                },
                _ => break self.walk(x, 0, d, Op::Zonk)?,
            };
            self.stack.push(x);
            x = next;
        };
        self.remember(x, y);
        while self.stack.len() > start {
            let mut id = self.stack.pop().unwrap();
            if let App(f, arg) = self.get(id) {
                let a = self.walk(arg, 0, d + 1, Op::Zonk)?;
                y = if let Lam(_, body) = self.get(y)
                    && !matches!(self.get(f), Lam(..))
                {
                    // A solution takes every name in scope. Give it all of
                    // them at once, or each one rewrites the types of the rest.
                    let (mut body, mut args) = (body, vec![a]);
                    while let Lam(_, rest) = self.get(body) && self.stack.len() > start
                        && let next = self.stack[self.stack.len() - 1] && let App(_, arg) = self.get(next)
                    {
                        self.stack.pop();
                        args.push(self.walk(arg, 0, d + 1, Op::Zonk)?);
                        (id, body) = (next, rest);
                    }
                    let r = self.rewrite(body, d + 1, Op::Apply(&args))?;
                    self.walk(r, 0, d + 1, Op::Zonk)?
                } else if f == y && a == arg {
                    id
                } else {
                    self.put(App(y, a))?
                };
            }
            self.remember(id, y);
        }
        Ok(y)
    }
    /// A bound on the variables a term mentions, except through metavariables.
    pub fn bound(&self, x: ExprId) -> u32 { self.about[x.index()].loose }
    /// Whether a term mentions no variables, except through metavariables.
    pub fn is_closed(&self, x: ExprId) -> bool { self.loose(x) == 0 }
    /// One more than the largest index of a variable that is free in `x`, or 0.
    pub fn loose(&self, x: ExprId) -> u32 { self.about[x.index()].loose }

    pub fn depends_on(&mut self, x: ExprId, index: u32, d: usize) -> Result<bool> {
        self.finds(x, index, d, &mut HashSet::default())
    }

    /// `without` has the terms that don't mention the variable. A term that is
    /// used in many places is looked through once.
    fn finds(&mut self, x: ExprId, index: u32, d: usize, without: &mut HashSet<(ExprId, u32)>) -> Result<bool> {
        if self.about[x.index()].loose <= index { return Ok(false) }
        if let Var(i) = self.get(x) { return Ok(i == index) }
        if without.contains(&(x, index)) { return Ok(false) }
        self.tick(d)?;
        let mut found = false;
        self.get(x).map(|child, bind| {
            found = found || self.finds(child, index + bind, d + 1, without)?;
            Ok(child)
        })?;
        if !found { without.insert((x, index)); }
        Ok(found)
    }

    /// Whether a variable is written in a term. What a hole could mention
    /// doesn't count.
    pub(super) fn mentions(&mut self, x: ExprId, index: u32, d: usize) -> Result<bool> {
        // A term can have the same part many times.
        let mut seen = heather_k1::hash::HashSet::default();
        let mut todo = vec![(x, index)];
        while let Some((x, index)) = todo.pop() {
            if self.about[x.index()].loose <= index { continue }
            self.tick(d)?;
            if self.get(x) == Var(index) { return Ok(true) }
            if matches!(self.head_of(x), Meta(_)) || !seen.insert((x, index)) { continue }
            self.get(x).map(|child, bind| { todo.push((child, index + bind)); Ok(child) })?;
        }
        Ok(false)
    }

    /// Whether the type of a later argument mentions the one before `rest`.
    pub fn arguments_need(&mut self, mut rest: ExprId, d: usize) -> Result<bool> {
        let mut index = 0;
        while let Pi(domain, after) = self.get(rest) {
            if self.depends_on(domain, index, d)? { return Ok(true) }
            (rest, index) = (after, index + 1);
        }
        Ok(false)
    }

    // Abstract indices and the scrutinee simultaneously, respecting inner binders.
    pub fn abstract_vars(&mut self, body: ExprId, targets: &[ExprId]) -> Result<ExprId> {
        let vars: Vec<_> = targets.iter().map(|&t| match self.get(t) {
            Var(i) => Some(i),
            _ => None,
        }).collect();
        self.rewrite(body, 0, Op::Abstract(&vars))
    }

    /// Put a term of a context with `from` entries into one with `to`, which only
    /// adds some. `new` has what the entries at some positions became.
    pub(super) fn transport(&mut self, x: ExprId, from: usize, to: usize, new: &HashMap<usize, ExprId>) -> Result<ExprId> {
        self.rewrite(x, 0, Op::Move(from as u32, to as u32, new))
    }

    pub fn shift(&mut self, x: ExprId, n: u32) -> Result<ExprId> {
        if n == 0 || matches!(self.get(x), Nat | Sort(_) | Lit(_) | Big(_) | Zero | Global(..)) {
            return Ok(x);
        }
        self.walk(x, 0, 0, Op::Shift(n))
    }
    // Parameter domains are open over exactly the preceding telescope.
    pub fn instantiate_domain(&mut self, dom: ExprId, args: &[ExprId]) -> Result<ExprId> {
        self.rewrite(dom, 0, Op::Prefix(args))
    }
    /// The body of a function of several arguments, with those put in. Other
    /// variables move down.
    pub(super) fn instantiate(&mut self, body: ExprId, args: &[ExprId]) -> Result<ExprId> { self.rewrite(body, 0, Op::Apply(args)) }

    pub fn sub(&mut self, x: ExprId, a: ExprId) -> Result<ExprId> {
        match self.get(x) {
            Nat | Sort(_) | Lit(_) | Big(_) | Zero | Global(..) => Ok(x),
            Var(0) => Ok(a),
            _ => self.walk(x, 0, 0, Op::Sub(a)),
        }
    }
    pub fn zonk(&mut self, x: ExprId) -> Result<ExprId> {
        if self.trail.is_empty() || !self.about[x.index()].holes { return Ok(x); }
        self.walk(x, 0, 0, Op::Zonk)
    }

    fn assign(&mut self, module: &Module, mut x: ExprId, mut rhs: ExprId) -> Result<bool> {
        // The outermost argument becomes de Bruijn index zero.
        let mut vars = Inverse::default();
        let mut whole = vec![];
        let mut domains = std::mem::take(&mut self.domains);
        domains.clear();
        while let App(f, a) = self.get(x) {
            self.tick(0)?;
            let i = match self.get(a) {
                Var(i) => i,
                // A field of a variable is as good as a variable, if the rest
                // of it isn't used. The only value of its type can't matter.
                _ => {
                    let own = ASIDE + vars.len;
                    let Some(of) = self.field_of_variable(module, a) else { return Ok(false) };
                    if let Some(of) = of { whole.push(of); rhs = self.set_aside(rhs, a, own, 0, &mut HashMap::default())?; }
                    own
                }
            };
            // The last arguments come first here.
            let i = if self.presuming && vars.lookup(i).is_some() { ASIDE + vars.len } else { i };
            if !vars.push(i) {
                return Ok(false);
            }
            x = f;
        }
        if whole.iter().any(|&i| vars.lookup(i).is_some()) { return Ok(false) }
        let Meta(m) = self.get(x) else {
            return Ok(false);
        };
        let mut ty = self.slots[m.0 as usize].ty;
        for _ in 0..vars.len {
            let t = self.whnf(module, ty, 0)?;
            let Pi(a, b) = self.get(t) else {
                return Err("meta arity".into());
            };
            domains.push(a);
            ty = b;
        }
        let mut body = match self.rewrite(rhs, 0, Op::Invert(&vars)) {
            Err(e) if e.message == "scope escape" && self.prune(module, &vars, rhs)? => {
                let rhs = self.zonk(rhs)?;
                self.rewrite(rhs, 0, Op::Invert(&vars))?
            }
            Err(e) if e.message == "scope escape" && !whole.is_empty() => { self.domains = domains; return Ok(false) }
            body => body?,
        };
        // `f`, and not `λ x => f(x)`. A rewrite looks for what is written. With `g(a)` for
        // `λ x => g(a, x)` too, two proofs in lib/native don't go through.
        if domains.len() == self.slots[m.0 as usize].scope + 1 && let App(f, x) = self.get(body) && matches!(self.get(x), Var(0)) && let Var(i @ 1..) = self.get(f) {
            body = self.put(Var(i - 1))?;
            domains.pop();
        }
        for &a in domains.iter().rev() {
            body = self.put(Lam(a, body))?;
        }
        self.domains = domains;
        // Both the RHS and Pi domains were zonked before abstraction.
        // Check the actual candidate, including every new binder annotation.
        self.occurs(m, body)?;
        self.slots[m.0 as usize].solution = Some(body);
        self.trail.push(m);
        self.normal.more();
        Ok(true)
    }
    /// The variable that `x` is a field of. `Some(None)` for a record without
    /// fields.
    fn field_of_variable(&self, module: &Module, mut x: ExprId) -> Option<Option<u32>> {
        let (mut fields, start) = (0, x);
        loop {
            match self.get(x) {
                Var(i) => return (fields > 0).then_some(Some(i)),
                Fst(y) | Snd(y) => x = y,
                Triv(_) if x == start => return Some(None),
                _ => {
                    let (h, args) = self.head_args(x);
                    let Global(id, _) = h else { return None };
                    if x == start && let Some(family) = module.built_by(id) {
                        let f = &module.families[&family];
                        return (f.eta && f.contents(0).0 == 0).then_some(None)
                    }
                    let &(family, _) = module.observations.get(&id)?;
                    let f = &module.families[&family];
                    if !f.eta || f.class || args.len() != f.params.len() + 1 { return None }
                    x = args[f.params.len()];
                }
            }
            fields += 1;
        }
    }

    /// `x` with the variable `own` in place of `part`.
    fn set_aside(&mut self, x: ExprId, part: ExprId, own: u32, depth: u32, memo: &mut HashMap<(ExprId, u32), ExprId>) -> Result<ExprId> {
        if let Some(&y) = memo.get(&(x, depth)) { return Ok(y) }
        self.tick(0)?;
        let y = if x == self.shift(part, depth)? { self.put(Var(own + depth))? } else {
            let old = self.get(x);
            let node = old.map(|y, under| self.set_aside(y, part, own, depth + under, memo))?;
            if node == old { x } else { self.put(node)? }
        };
        memo.insert((x, depth), y);
        Ok(y)
    }

    /// The hole that a term is, what fills it, and the hole on its variables.
    /// One hole can be filled by another.
    pub(super) fn filled(&self, mut x: ExprId) -> Option<(MetaId, ExprId, ExprId)> {
        loop {
            let m = self.flex(x)?;
            let solution = self.slots[m.0 as usize].solution?;
            if !matches!(self.get(solution), Meta(_)) { return Some((m, solution, x)) }
            x = solution;
        }
    }
    /// Whether a term is the same everywhere: it mentions no variables and has no holes.
    pub(super) fn stands_alone(&self, x: ExprId) -> bool { self.about[x.index()].loose == 0 && !self.about[x.index()].holes }
    /// Whether a term has holes, filled or not.
    pub(super) fn has_holes(&self, x: ExprId) -> bool { self.about[x.index()].holes }
    pub(super) fn is_filled(&self, m: MetaId) -> bool { self.slots[m.0 as usize].solution.is_some() }
    /// Whether a hole belongs to a finished statement.
    pub(super) fn finished_name(&self, m: MetaId) -> bool { (m.0 as usize) < self.stated }
    /// Fill a hole again, with an equal value. `x` is the hole on its variables.
    pub(super) fn rename(&mut self, module: &Module, m: MetaId, old: ExprId, x: ExprId, value: ExprId) -> Result<()> {
        self.slots[m.0 as usize].solution = None;
        let solved = self.trail.len();
        let done = self.assign(module, x, value);
        // It was in the trail before.
        self.trail.truncate(solved);
        if matches!(done, Ok(true)) { self.normal.undone(); self.renamed.push((m, old)); return Ok(()) }
        self.slots[m.0 as usize].solution = Some(old);
        done.map(|_| ())
    }
    /// An unknown made under more binders than `vars` may not depend on the
    /// extra ones if it is to equal something from outside them. Replace each
    /// such unknown in `x` by one that sees less. Tells whether any was.
    fn prune(&mut self, module: &Module, vars: &Inverse, x: ExprId) -> Result<bool> {
        let mut todo = vec![x];
        let mut changed = false;
        while let Some(x) = todo.pop() {
            self.tick(0)?;
            let (mut head, mut args) = (x, vec![]);
            while let App(f, a) = self.get(head) { args.push(a); head = f; }
            if let Meta(m) = self.get(head) && self.slots[m.0 as usize].solution.is_none() {
                args.reverse();
                let keep: Option<Vec<bool>> = args.iter().map(|&a| match self.get(a) {
                    Var(i) => Some(vars.lookup(i).is_some()),
                    _ => None,
                }).collect();
                if let Some(keep) = keep && keep.contains(&false) { changed |= self.restrict(module, m, &keep)?; }
            } else {
                todo.append(&mut args);
            }
        }
        Ok(changed)
    }

    // Solve `m` by a new unknown applied to the arguments in `keep` only.
    fn restrict(&mut self, module: &Module, m: MetaId, keep: &[bool]) -> Result<bool> {
        let mut domains = Vec::with_capacity(keep.len());
        let mut ty = self.slots[m.0 as usize].ty;
        for _ in keep {
            let t = self.whnf(module, ty, 0)?;
            let Pi(a, b) = self.get(t) else { return Err("meta arity".into()) };
            domains.push(a);
            ty = b;
        }
        for (k, &a) in domains.iter().enumerate().rev() {
            if keep[k] { ty = self.put(Pi(a, ty))?; continue }
            // The rest of the type must not mention the dropped argument.
            let mut others = Inverse::default();
            for i in 1..=k as u32 { others.push(i); }
            ty = self.zonk(ty)?;
            ty = match self.rewrite(ty, 0, Op::Invert(&others)) {
                Err(e) if e.message == "scope escape" => return Ok(false),
                ty => ty?,
            };
        }
        let new = MetaId(self.slots.len().try_into().map_err(|_| "meta overflow")?);
        let Slot { site, scope, asked, .. } = self.slots[m.0 as usize];
        let scope = keep.iter().take(scope).filter(|k| **k).count();
        self.slots.push(Slot { site, scope, ty, solution: None, watch: None, asked });
        let mut body = self.put(Meta(new))?;
        for (k, _) in keep.iter().enumerate().filter(|(_, keep)| **keep) {
            let v = self.put(Var((keep.len() - 1 - k) as u32))?;
            body = self.put(App(body, v))?;
        }
        for &a in domains.iter().rev() { body = self.put(Lam(a, body))?; }
        self.slots[m.0 as usize].solution = Some(body);
        self.trail.push(m);
        self.normal.more();
        Ok(true)
    }

    /// A record equals one that is written out if their fields are equal.
    fn record_parts(&mut self, module: &Module, a: ExprId, b: ExprId) -> Result<Option<Vec<(ExprId, ExprId)>>> {
        let written = |s: &Self, x| match s.head_args(x) {
            (Global(ctor, ls), args) => ctor.checked_sub(1).filter(|f| module.families.get(f).is_some_and(|r| r.eta && !r.class
                && r.constructor().is_ok_and(|c| c == ctor) && args.len() == r.params.len() + r.projections.len())).map(|f| (f, ls, args)),
            _ => None,
        };
        let (family, ls, args, other, swapped) = match (written(self, a), written(self, b)) {
            (Some((f, ls, args)), None) => (f, ls, args, b, false),
            (None, Some((f, ls, args))) => (f, ls, args, a, true),
            _ => return Ok(None),
        };
        let params = module.families[&family].params.len();
        let mut parts = vec![];
        for (i, &x) in args[params..].iter().enumerate() {
            let field = self.put(Global(family + 2 + i as u32, ls))?;
            let field = self.apply(field, &args[..params])?;
            let y = self.put(App(field, other))?;
            parts.push(if swapped { (y, x) } else { (x, y) });
        }
        Ok(Some(parts))
    }

    /// The projection at the head of `x`.
    fn observed(&self, module: &Module, x: ExprId) -> Option<u32> {
        let Global(id, _) = self.head_of(x) else { return None };
        module.observations.contains_key(&id).then_some(id)
    }

    /// The hole whose field `x` is, and how many arguments it has there.
    fn unknown_record(&mut self, module: &Module, mut x: ExprId, d: usize) -> Result<Option<(MetaId, usize)>> {
        while let (Global(id, _), args) = self.head_args(x)
            && let Some(f) = module.observations.get(&id).and_then(|(f, _)| module.families.get(f))
            && f.eta && !f.class && let Some(&of) = args.get(f.params.len())
        {
            x = self.whnf(module, of, d)?;
            if let Some(m) = self.flex(x) { return Ok(Some((m, self.head_args(x).1.len()))) }
        }
        Ok(None)
    }

    /// Solve `m` by a record of new holes, once it has `n` arguments.
    fn expand(&mut self, module: &Module, m: MetaId, n: usize) -> Result<bool> {
        let mut ctx = Vec::with_capacity(n);
        let mut ty = self.slots[m.0 as usize].ty;
        for _ in 0..n {
            let t = self.whnf(module, ty, 0)?;
            let Pi(a, b) = self.get(t) else { return Err("meta arity".into()) };
            ctx.push((None, a));
            ty = b;
        }
        let ty = self.whnf(module, ty, 0)?;
        let (Global(id, ls), params) = self.head_args(ty) else { return Ok(false) };
        let Some(ctor) = module.families.get(&id).and_then(|f| f.constructor().ok()) else { return Ok(false) };
        let mut rest = self.fields(module, ctor, ls, &params)?;
        let mut body = self.put(Global(ctor, ls))?;
        body = self.apply(body, &params)?;
        while let Pi(a, b) = self.get(rest) {
            let x = self.fresh(&ctx, a)?;
            body = self.put(App(body, x))?;
            rest = self.sub(b, x)?;
        }
        for &(_, a) in ctx.iter().rev() { body = self.put(Lam(a, body))?; }
        self.slots[m.0 as usize].solution = Some(body);
        self.trail.push(m);
        self.normal.more();
        Ok(true)
    }

    /// Solve `?f(x.fst, x.snd) == t`, where `x` is a local variable, as
    /// `?f(a, b) == t[x := (a, b)]`. Tells whether it did.
    fn split_local(&mut self, module: &Module, hole: ExprId, t: ExprId, d: usize) -> Result<bool> {
        let n = self.scope.len() as u32;
        let (m, args) = self.head_args(hole);
        let Some(i) = args.iter().find_map(|&a| self.observed_local(module, a)).filter(|&i| i < n) else { return Ok(false) };
        let ty = self.shift(self.scope[(n - 1 - i) as usize], i + 1)?;
        let ty = self.whnf(module, ty, d)?;
        let (Global(id, ls), params) = self.head_args(ty) else { return Ok(false) };
        let Some(ctor) = module.families.get(&id).and_then(|f| f.constructor().ok()) else { return Ok(false) };
        let mark = self.mark();
        let made = self.put(Global(ctor, ls))?;
        let made = self.apply(made, &params)?;
        let rest = self.fields(module, ctor, ls, &params)?;
        let result = self.compare_split(module, (m, args), t, i, (made, rest), d);
        self.scope.truncate(n as usize);
        match result {
            Ok(()) => Ok(true),
            Err(e) if ["non-pattern", "scope escape"].contains(&&*e.message) => { self.rollback(mark); Ok(false) }
            Err(e) => Err(e),
        }
    }
    /// Compare `?f(args)` with `t` where the variable `i` is the record `made`,
    /// with new variables for its fields. They stay in scope afterwards.
    fn compare_split(
        &mut self, module: &Module, (m, args): (Node, Vec<ExprId>), t: ExprId, i: u32, (made, mut rest): (ExprId, ExprId), d: usize,
    ) -> Result<()> {
        let n = self.scope.len() as u32;
        while let Pi(a, b) = self.get(rest) { self.scope.push(a); rest = b; }
        let k = self.scope.len() as u32 - n;
        let mut whole = self.shift(made, k)?;
        for j in (0..k).rev() { let x = self.put(Var(j))?; whole = self.put(App(whole, x))?; }
        let mut values = vec![];
        // A search for an instance has more variables than `scope`: those that the
        // class is about.
        let all = args.iter().map(|&a| self.loose(a)).fold(n.max(self.loose(t)), u32::max);
        for j in (0..all).rev() { values.push(if j == i { whole } else { self.put(Var(j + k))? }); }
        let mut hole = self.put(m)?;
        for a in args {
            let a = self.instantiate_domain(a, &values)?;
            let a = self.projected(module, a)?;
            hole = self.put(App(hole, a))?;
        }
        let t = self.instantiate_domain(t, &values)?;
        // `(a, b).fst + k` still mentions `b`, and then `?f(a)` can't be it.
        let t = self.projected_inside(module, t, &mut HashMap::default(), d)?;
        self.compare(module, hole, t, d + 1, false)
    }
    /// [Self::projected] everywhere in a term.
    fn projected_inside(&mut self, module: &Module, x: ExprId, memo: &mut HashMap<ExprId, ExprId>, d: usize) -> Result<ExprId> {
        self.tick(d)?;
        if let Some(&y) = memo.get(&x) { return Ok(y) }
        let node = self.get(x);
        let new = node.map(|y, _| self.projected_inside(module, y, memo, d + 1))?;
        let y = if new == node { x } else { self.put(new)? };
        let y = if matches!(new, App(..)) { self.projected(module, y)? } else { y };
        memo.insert(x, y);
        Ok(y)
    }
    /// The variable that `x` is a field of, or a field of a field.
    fn observed_local(&self, module: &Module, mut x: ExprId) -> Option<u32> {
        let mut inside = false;
        while let (Global(id, _), args) = self.head_args(x)
            && let Some(f) = module.observations.get(&id).and_then(|(f, _)| module.families.get(f))
            && f.eta && !f.class && args.len() == f.params.len() + 1
        {
            x = args[f.params.len()];
            inside = true;
        }
        if let Var(i) = self.get(x) && inside { Some(i) } else { None }
    }
    /// Take fields of written-out records.
    fn projected(&mut self, module: &Module, x: ExprId) -> Result<ExprId> {
        let (head, args) = self.head_args(x);
        let Global(id, _) = head else { return Ok(x) };
        let Some(&(family, _)) = module.observations.get(&id) else { return Ok(x) };
        let Some(f) = module.families.get(&family) else { return Ok(x) };
        if !f.eta || args.len() != f.params.len() + 1 { return Ok(x) }
        let of = self.projected(module, args[f.params.len()])?;
        if let (Global(ctor, _), parts) = self.head_args(of) && f.constructor().is_ok_and(|c| c == ctor) {
            return parts.get(f.params.len() + (id - family - 2) as usize).copied().ok_or_else(|| "missing field".into());
        }
        let mut args = args;
        *args.last_mut().unwrap() = of;
        let head = self.put(head)?;
        self.apply(head, &args)
    }

    fn occurs(&mut self, m: MetaId, x: ExprId) -> Result<()> {
        if matches!(
            self.get(x),
            Nat | Sort(_) | Var(_) | Global(..) | Lit(_) | Big(_) | Zero
        ) {
            return Ok(());
        }
        let start = self.stack.len();
        self.stack.push(x);
        let result = self.check_occurs(m, start);
        self.stack.truncate(start);
        result
    }
    fn check_occurs(&mut self, m: MetaId, start: usize) -> Result<()> {
        while self.stack.len() > start {
            self.tick(0)?;
            let e = self.stack.pop().unwrap();
            if !self.about[e.index()].holes { continue }
            if let Meta(id) = self.get(e) {
                ensure(id != m, "occurs check")?;
                self.stack.extend(self.slots[id.0 as usize].solution);
            } else {
                self.stack.extend(self.get(e).children());
            }
        }
        Ok(())
    }
    pub(super) fn same(&mut self, a: ExprId, b: ExprId) -> Result<bool> {
        let mut todo = vec![(a, b)];
        while let Some((x, y)) = todo.pop() {
            self.tick(0)?;
            let (x, y) = (self.get(x), self.get(y));
            if x == y {
                continue;
            }
            if std::mem::discriminant(&x) != std::mem::discriminant(&y)
                || x.children().next().is_none()
            {
                return Ok(false);
            }
            todo.extend(x.children().zip(y.children()));
        }
        Ok(true)
    }
    /// `x`, or `y` if `x` is large and `y` has fewer distinct parts.
    pub(super) fn shorter(&mut self, x: ExprId, y: ExprId) -> Result<ExprId> {
        if self.parts(x, 256)?.is_some() { return Ok(x); }
        let Some(n) = self.parts(y, 4096)? else { return Ok(x) };
        Ok(if self.parts(x, n)?.is_some() { x } else { y })
    }
    /// How many distinct parts a term has, if at most `limit`.
    fn parts(&mut self, x: ExprId, limit: usize) -> Result<Option<usize>> {
        let (mut todo, mut seen) = (vec![x], HashSet::default());
        while let Some(e) = todo.pop() {
            self.tick(0)?;
            let e = self.solved(e);
            if !seen.insert(e) { continue; }
            if seen.len() > limit { return Ok(None); }
            todo.extend(self.get(e).children());
        }
        Ok(Some(seen.len()))
    }
    /// Whether two terms are written the same, seeing through solved
    /// metavariables. Those give one term several IDs, and so do universes,
    /// which each use of a name finds by itself. Unfolding both can cost
    /// millions of steps. Gives up on very large terms.
    pub(super) fn alike(&mut self, a: ExprId, b: ExprId) -> Result<bool> {
        const VISITS: usize = 4096;
        if self.get(a) == self.get(b) { return Ok(true); }
        let mut todo = vec![(a, b)];
        let mut lists = vec![];
        let mut seen = HashSet::default();
        while let Some((x, y)) = todo.pop() {
            // A solved hole is a function of its whole context, whose types
            // can be much larger than what the hole stands for.
            let (x, y) = (self.filled_head(x)?, self.filled_head(y)?);
            let (l, r) = (self.get(x), self.get(y));
            if l == r || !seen.insert((x, y)) { continue; }
            self.tick(0)?;
            if seen.len() > VISITS || std::mem::discriminant(&l) != std::mem::discriminant(&r) { return Ok(false) }
            let levels = match (l, r) {
                (Global(i, a), Global(j, b)) | (Rec(i, a), Rec(j, b)) if i == j => { if !lists.contains(&(a, b)) { lists.push((a, b)); } Ok(()) }
                _ if l.level().is_some() => self.levels.agree_one(l.level().unwrap(), r.level().unwrap()),
                _ if l.children().len() == 0 => return Ok(false),
                _ => Ok(()),
            };
            match levels {
                Ok(()) => {}
                Err(e) if e.is_resource_error() => return Err(e),
                Err(_) => return Ok(false),
            }
            // Any two proofs in bars are the same. A hole in one still has to be filled.
            if let (MkSquash(p, x), MkSquash(q, y)) = (l, r) && self.unsolved(x)? + self.unsolved(y)? == 0 { todo.push((p, q)); continue }
            // The last child is usually what differs, so look there first.
            todo.extend(l.children().zip(r.children()));
        }
        // Few terms differ in their universes alone, so this comes last.
        for (a, b) in lists {
            match self.levels.agree(a, b) {
                Ok(()) => {}
                Err(e) if e.is_resource_error() => return Err(e),
                Err(_) => return Ok(false),
            }
        }
        Ok(true)
    }
    /// The words of a number of 2^64 or more, from the lowest.
    pub(super) fn big_number(&self, i: u32) -> &[u64] { &self.big[i as usize] }
    fn filled_head(&mut self, x: ExprId) -> Result<ExprId> {
        let x = self.solved(x);
        let mut head = x;
        while let App(f, _) = self.get(head) { head = f; }
        if head != x && self.solved(head) != head { self.beta(x) } else { Ok(x) }
    }
    pub fn solved(&self, mut x: ExprId) -> ExprId {
        while let Meta(m) = self.get(x) && let Some(y) = self.slots[m.0 as usize].solution { x = y; }
        x
    }
    /// Drop the last arguments that a call of a hole has in common with the
    /// other side, so that the hole is `f` and not `|x| f(x)`.
    pub(super) fn without_last(&mut self, mut x: ExprId, mut y: ExprId) -> Result<(ExprId, ExprId)> {
        let Some(m) = self.flex(x).or(self.flex(y)) else { return Ok((x, y)) };
        let own = self.hole_scope(m);
        while let (App(f, a), App(g, b)) = (self.get(x), self.get(y))
            && self.head_args(if self.flex(x) == Some(m) { x } else { y }).1.len() > own && self.alike(a, b)?
        {
            (x, y) = (f, g);
        }
        Ok((x, y))
    }
    /// Whether a term is a hole or a call of one.
    pub(super) fn is_flex(&self, x: ExprId) -> bool { self.flex(x).is_some() }
    fn flex(&self, mut e: ExprId) -> Option<MetaId> {
        while let App(f, _) = self.get(e) {
            e = f
        }
        if let Meta(m) = self.get(e) {
            Some(m)
        } else {
            None
        }
    }
    #[cfg(test)]
    pub fn constrain(&mut self, a: ExprId, b: ExprId) -> Result<()> {
        self.attempt(&Module::default(), a, b, true)
    }
    #[cfg(test)]
    pub fn unify(&mut self, a: ExprId, b: ExprId) -> Result<()> {
        self.attempt(&Module::default(), a, b, false)
    }
    pub fn attempt(&mut self, module: &Module, a: ExprId, b: ExprId, defer: bool) -> Result<()> {
        if module.certain.get() || self.eager || self.trying || self.slots.len() == self.trail.len() { return self.attempt_once(module, a, b, defer) }
        if self.unsolved(a)? + self.unsolved(b)? == 0 { return self.attempt_once(module, a, b, defer) }
        // `f(?x)` and `f(a)` can unfold to terms that no longer show `?x`, so
        // first try taking the arguments of such calls as equal. If that
        // leaves something open, unfolding may leave less.
        let open = self.open_count();
        if self.expectant {
            (self.patient, self.eager, self.expectant, self.proving) = (true, true, false, true);
            let result = self.attempt_once(module, a, b, defer);
            (self.patient, self.eager, self.proving) = (false, false, false);
            return result
        }
        let mark = self.mark();
        self.eager = true;
        let guess = self.attempt_within(module, a, b, defer);
        self.eager = false;
        let left = if guess.is_ok() { self.open_count() } else { usize::MAX };
        if left <= open { return guess }
        let mark = if guess.is_ok() { self.rollback(mark); self.mark() } else { mark };
        let long = guess.as_ref().is_err_and(|e| e.message == "fuel");
        let plain = if long { self.attempt_once(module, a, b, defer) } else { self.attempt_within(module, a, b, defer) };
        match &plain {
            Ok(()) if self.open_count() < left => return plain,
            Ok(()) => self.rollback(mark),
            Err(e) if guess.is_err() && e.message != "type mismatch" && e.message != "fuel" => return plain,
            Err(_) => {}
        }
        if guess.is_ok() {
            self.eager = true;
            let guess = self.attempt_once(module, a, b, defer);
            self.eager = false;
            return guess
        }
        if !defer || self.patient { return if long { guess } else { plain } }
        (self.patient, self.eager) = (true, true);
        let later = self.attempt_once(module, a, b, defer);
        (self.patient, self.eager) = (false, false);
        if later.is_ok() { later } else { plain }
    }

    /// Give up early, for terms that can be compared in another way.
    fn attempt_within(&mut self, module: &Module, a: ExprId, b: ExprId, defer: bool) -> Result<()> {
        self.within(|this| this.attempt_once(module, a, b, defer))
    }

    /// Whether two terms are equal, as far as a few steps tell. Fills nothing.
    pub(super) fn equal_within(&mut self, module: &Module, a: ExprId, b: ExprId) -> bool {
        let mark = self.mark();
        let equal = self.within(|this| this.compare(module, a, b, 0, false)).is_ok();
        self.rollback(mark);
        equal
    }

    /// Leave an eighth of the steps to a search that may find nothing, and keep
    /// the rest for what comes after it. [Self::give_back] gives them back.
    pub(super) fn hold_back(&mut self) -> usize {
        self.allot(self.levels.fuel / 8)
    }

    pub(super) fn within(&mut self, f: impl FnOnce(&mut Self) -> Result<()>) -> Result<()> {
        let rest = self.allot(super::calls::TRIAL);
        let result = f(self);
        self.give_back(rest);
        result
    }

    /// Leave only so many steps for what comes next, and say how many there are besides.
    pub(super) fn allot(&mut self, steps: usize) -> usize {
        let rest = self.levels.fuel.saturating_sub(steps);
        self.levels.fuel -= rest;
        self.next_ask = self.next_ask.saturating_sub(rest);
        rest
    }

    pub(super) fn give_back(&mut self, rest: usize) {
        self.levels.fuel += rest;
        self.next_ask = self.next_ask.saturating_add(rest);
    }

    /// The hole that keeps `x` from reducing.
    fn blocker(&mut self, module: &Module, x: ExprId, d: usize) -> Result<Option<MetaId>> {
        if let Some(m) = self.flex(x) { return Ok(Some(m)) }
        // Each step down computes, which can take long for a word of 64 bits.
        if self.unsolved(x)? == 0 { return Ok(None) }
        match self.needs_first(module, x, d)? { Some(on) => self.blocker(module, on, d + 1), None => Ok(None) }
    }

    /// The innermost part that keeps `x` from reducing.
    pub(super) fn blocking(&mut self, module: &Module, x: ExprId, d: usize) -> Result<ExprId> {
        match self.needs_first(module, x, d)? { Some(on) => self.blocking(module, on, d + 1), None => Ok(x) }
    }

    /// The part of `x` that has to be known before `x` can reduce.
    fn needs_first(&mut self, module: &Module, x: ExprId, d: usize) -> Result<Option<ExprId>> {
        let (head, args) = self.head_args(x);
        let on = match head {
            Fst(p) | Snd(p) => Some(p),
            J(_, _, p) => Some(p),
            ElimNat(_, _, _, n) => Some(n),
            Rec(id, _) => Self::major(module, id).and_then(|k| args.get(k).copied()),
            Global(id, _) => module.observations.get(&id).and_then(|(f, _)| module.families.get(f))
                .and_then(|f| args.get(f.params.len() + f.indices).copied()),
            _ => None,
        };
        let Some(on) = on else { return Ok(None) };
        let on = self.whnf(module, on, d + 1)?;
        Ok((on != x).then_some(on))
    }
    /// Retry the equations that waited for the holes filled since `from`.
    fn wake(&mut self, module: &Module, from: usize) -> Result<()> {
        // The assignment trail doubles as a FIFO wake queue. Retiring
        // before retry prevents duplicate delivery through other edges.
        let mut cursor = from;
        while cursor < self.trail.len() && self.waiting.len() != self.retired.len() {
            let mut edge = self.slots[self.trail[cursor].0 as usize].watch;
            cursor += 1;
            while let Some(i) = edge {
                self.tick(0)?;
                edge = self.watches[i].previous;
                let j = self.watches[i].equation;
                let eq = &mut self.waiting[j];
                if eq.active {
                    eq.active = false;
                    self.retired.push(j);
                    let (a, b, proof) = (eq.lhs, eq.rhs, eq.proof);
                    if proof && self.unsolved(a)? + self.unsolved(b)? == 0 {
                        // As in `compare`, the kernel has the last word.
                        module.presumed.set(true);
                        continue
                    }
                    let eq = &mut self.waiting[j];
                    let scope = std::mem::take(&mut eq.scope);
                    let scope = std::mem::replace(&mut self.scope, scope);
                    let before = (self.patient, self.proving);
                    (self.patient, self.proving) = (true, proof);
                    let mark = self.mark();
                    let about = self.waiting[j].about.clone();
                    let first = self.waiting.len();
                    let mut result = self.compare(module, a, b, 0, true).and_then(|()| self.settle_names(module, a, b));
                    if result.as_ref().is_err_and(|e| e.message == "type mismatch") {
                        // It can look like this while another hole is open, such
                        // as the instance of an inner operation.
                        self.rollback(mark);
                        let (a, b) = (self.zonk(a)?, self.zonk(b)?);
                        if self.about[a.index()].holes || self.about[b.index()].holes { result = self.wait(a, b, [None; 2]); }
                    }
                    (self.patient, self.proving) = before;
                    self.waiting[j].scope = std::mem::replace(&mut self.scope, scope);
                    if about.is_some() {
                        for eq in &mut self.waiting[first..] { eq.about = about.clone(); }
                        if result.is_err() { self.failed = about; }
                    }
                    result?;
                }
            }
        }
        Ok(())
    }
    /// A function that an instance is about, so that [Self::names_function] may guess it.
    pub(super) fn is_asked(&mut self, hole: ExprId) { if let Some(m) = self.flex(hole) { self.slots[m.0 as usize].asked = true; } }
    /// The class of an instance that is still to be found.
    pub(super) fn asked_about(&mut self, class: ExprId) -> Result<()> {
        let class = self.zonk(class)?;
        for arg in self.head_args(class).1 {
            if let Some(m) = self.flex(arg) { self.slots[m.0 as usize].asked = true; }
        }
        Ok(())
    }
    /// If `?op(t, ?f(x))` is `xor(t, count(x))`, take `xor` for `?op` and `count(x)` for `?f(x)`. This is a
    /// guess, and only for a function that a class is about. Without it, the first instance for the
    /// type would say what the function is.
    ///
    /// The function takes what it can't see, and if it takes more, the last ones of the others. So with
    /// `x` out of sight, `?f(?a)` is `resize(x, 64)` for `?f = λ a. resize(a, 64)`.
    fn names_function(&mut self, module: &Module, call: ExprId, value: ExprId, d: usize) -> Result<bool> {
        let Some(m) = self.flex(call) else { return Ok(false) };
        let Slot { asked: true, scope, ty, .. } = self.slots[m.0 as usize] else { return Ok(false) };
        let (call, value) = (self.zonk(call)?, self.beta(value)?);
        // The first arguments of a hole are what it can see where it was made.
        let (hole, mut sees) = self.head_args(call);
        let takes = sees.split_off(scope.min(sees.len()));
        let (Global(id, ls), args) = self.head_args(value) else { return Ok(false) };
        if takes.is_empty() || args.len() < takes.len() { return Ok(false) }
        let mut given = vec![];
        for &arg in &args { given.push(!self.sees(&sees, arg)?); }
        let hidden = given.iter().filter(|&&x| x).count();
        if hidden > takes.len() { return Ok(false) }
        let mut more = takes.len() - hidden;
        for x in given.iter_mut().rev() { if !*x && more > 0 { *x = true; more -= 1; } }
        let mark = self.mark();
        let made = (|| -> Result<bool> {
            // The type of the hole, and with it those of what it takes.
            let mut t = ty;
            for &x in &sees { let u = self.whnf(module, t, d)?; let Pi(_, b) = self.get(u) else { return Ok(false) }; t = self.sub(b, x)?; }
            let decl = module.db.borrow().decl_type(id).map_err(|_| "invalid function")?;
            let mut u = self.import(module, decl, ls, 0)?;
            let (mut same, mut domains) = (vec![], vec![]);
            let k = takes.len() as u32;
            let mut body = self.put(Global(id, ls))?;
            for (&arg, &is) in args.iter().zip(&given) {
                let v = self.whnf(module, u, d)?;
                let Pi(a, b) = self.get(v) else { return Ok(false) };
                u = self.sub(b, arg)?;
                body = if is {
                    // `resize(x, n)` has a type that depends on `n`.
                    if self.depends_on(b, 0, d)? { return Ok(false) }
                    let at = domains.len();
                    let v = self.whnf(module, t, d)?;
                    let Pi(dom, rest) = self.get(v) else { return Ok(false) };
                    t = self.sub(rest, takes[at])?;
                    same.push((dom, a));
                    same.push((takes[at], arg));
                    domains.push(self.shift(dom, at as u32)?);
                    let x = self.put(Var(k - 1 - at as u32))?;
                    self.put(App(body, x))?
                } else { let x = self.shift(arg, k)?; self.put(App(body, x))? };
            }
            same.push((t, u));
            // `λ a. count(a)` is `count`.
            let last = given.iter().rev().take_while(|&&x| x).count();
            let f = if last >= takes.len() {
                let mut f = value;
                for _ in 0..takes.len() { let App(g, _) = self.get(f) else { return Ok(false) }; f = g; }
                f
            } else {
                for dom in domains.into_iter().rev() { body = self.put(Lam(dom, body))?; }
                body
            };
            let hole = self.put(hole)?;
            let hole = self.apply(hole, &sees)?;
            ensure(self.assign(module, hole, f)?, "non-pattern")?;
            for (x, y) in same { self.compare(module, x, y, d + 1, false)?; }
            Ok(true)
        })();
        match made {
            Ok(true) => { module.presumed.set(true); return Ok(true) }
            Err(e) if e.is_resource_error() => return Err(e),
            _ => self.rollback(mark),
        }
        Ok(false)
    }
    /// Whether every variable in `x` is one of `vars`.
    fn sees(&mut self, vars: &[ExprId], x: ExprId) -> Result<bool> {
        let (mut todo, mut seen) = (vec![(x, 0)], HashSet::default());
        while let Some((x, depth)) = todo.pop() {
            if self.loose(x) <= depth || !seen.insert((x, depth)) { continue }
            self.tick(0)?;
            match self.get(x) {
                Var(i) if i >= depth => if !vars.iter().any(|&v| self.get(v) == Var(i - depth)) { return Ok(false) },
                node => { node.map(|y, under| -> Result<ExprId> { todo.push((y, depth + under)); Ok(y) })?; }
            }
        }
        Ok(true)
    }
    /// Fill holes such as `?k` in `?k(x) = read(x, y)`, where `x` is a variable
    /// that `?k` can also see. This takes `λ x. read(x, y)`. It is a guess, since
    /// `λ _. read(x, y)` fits too. Tells whether it filled any.
    pub(super) fn presume_functions(&mut self, module: &Module) -> Result<bool> {
        let from = self.trail.len();
        for j in 0..self.waiting.len() {
            if !self.waiting[j].active { continue }
            let mark = self.mark();
            let (x, y) = (self.zonk(self.waiting[j].lhs)?, self.zonk(self.waiting[j].rhs)?);
            let (x, y) = if self.is_flex(x) { (x, y) } else { (y, x) };
            if !self.is_flex(x) || self.is_flex(y) { continue }
            self.presuming = true;
            let filled = self.assign(module, x, y);
            self.presuming = false;
            match filled {
                Ok(true) => { self.waiting[j].active = false; self.retired.push(j) }
                Err(e) if e.is_resource_error() => return Err(e),
                _ => self.rollback(mark),
            }
        }
        if self.trail.len() == from { return Ok(false) }
        self.wake(module, from).map(|()| true)
    }

    /// `?x ≈ ?y` for `a = b` waits for the instance of a type that isn't known.
    /// It is the type of `a`. Tells whether there was one.
    pub(super) fn types_from_equations(&mut self, module: &Module) -> Result<bool> {
        let mut any = false;
        for j in 0..self.waiting.len() {
            if !self.waiting[j].active { continue }
            let (lhs, rhs) = (self.waiting[j].lhs, self.waiting[j].rhs);
            for (x, y) in [(lhs, rhs), (rhs, lhs)] {
                let (x, y) = (self.zonk(x)?, self.zonk(y)?);
                let (Global(field, _), args) = self.head_args(x) else { continue };
                let Id(ty, ..) = self.get(y) else { continue };
                let Some(&(class, _)) = module.observations.get(&field) else { continue };
                let family = &module.families[&class];
                let similar = family.operators.iter().any(|(sign, i)| sign == "≈" && field == class + 2 + *i as u32);
                if !similar || args.len() != 4 || !self.open_head(args[0]) { continue }
                let outer = std::mem::replace(&mut self.scope, self.waiting[j].scope.clone());
                let found = self.attempt(module, args[0], ty, false);
                self.scope = outer;
                found?;
                any = true;
            }
        }
        Ok(any)
    }

    /// Nothing else will fill the holes that equations still wait for, so
    /// compare each one now.
    pub(super) fn match_waiting(&mut self, module: &Module) -> Result<()> {
        for j in 0..self.waiting.len() {
            let eq = &mut self.waiting[j];
            if !eq.active { continue }
            eq.active = false;
            self.retired.push(j);
            self.scope = eq.scope.clone();
            let (a, b) = (eq.lhs, eq.rhs);
            self.eager = !module.certain.get();
            let guess = self.attempt_once(module, a, b, true);
            self.eager = false;
            if guess.is_err() && let Err(e) = self.attempt_once(module, a, b, true) {
                self.scope.clear();
                self.failed = self.waiting[j].about.clone();
                return Err(e)
            }
        }
        self.scope.clear();
        Ok(())
    }
    /// Fill holes, and only then look at the equations that waited for them.
    /// One that waits for several could otherwise fail for lack of the rest.
    pub fn fill(&mut self, module: &Module, holes: &[(ExprId, ExprId)]) -> Result<()> {
        let mark = self.mark();
        let from = mark.2;
        self.held = true;
        let filled = holes.iter().try_for_each(|&(hole, value)| self.attempt(module, hole, value, false));
        self.held = false;
        let result = filled.and_then(|()| self.wake(module, from));
        if result.is_err() { self.rollback(mark) }
        result
    }
    fn attempt_once(&mut self, module: &Module, a: ExprId, b: ExprId, defer: bool) -> Result<()> {
        if self.get(a) == self.get(b) {
            return Ok(());
        }
        let mark = self.mark();
        let mut result = self.compare(module, a, b, 0, defer).and_then(|()| self.settle_names(module, a, b));
        if result.is_ok() && !self.held { result = self.wake(module, mark.2); }
        if result.is_err() && !self.telling {
            self.rollback(mark)
        }
        result
    }

    /// Compare two terms that differ once more. If that is because of a
    /// comparison that had waited, say which, and leave the holes filled that
    /// show it. The caller has to undo that.
    #[cold]
    pub(super) fn tell(&mut self, module: &Module, a: ExprId, b: ExprId) -> Option<std::sync::Arc<Awaited>> {
        (self.telling, self.failed) = (true, None);
        let result = self.attempt_once(module, a, b, true);
        self.telling = false;
        result.err().filter(|e| e.message == "type mismatch").and_then(|_| self.failed.take())
    }

    /// The equations that wait since there were `first` of them come from this comparison.
    pub(super) fn note_waiting(&mut self, first: usize, about: impl FnOnce() -> Awaited) {
        if self.waiting.len() <= first { return }
        let about = std::sync::Arc::new(about());
        for eq in &mut self.waiting[first..] { eq.about.get_or_insert_with(|| about.clone()); }
    }
    pub(super) fn waiting_count(&self) -> usize { self.waiting.len() }

    /// Whether two finished terms are equal is for the kernel to say, which has more
    /// rules and more patience. It is asked before they count as different, once and
    /// about the whole of them.
    pub(super) fn compare(&mut self, module: &Module, a: ExprId, b: ExprId, d: usize, defer: bool) -> Result<()> {
        if self.trying || self.finished || self.about[a.index()].holes || self.about[b.index()].holes {
            return self.compare_here(module, a, b, d, defer)
        }
        let mark = self.mark();
        self.finished = true;
        let result = self.compare_here(module, a, b, d, defer);
        self.finished = false;
        match result {
            Err(e) if e.message == "type mismatch" => {
                self.rollback(mark);
                if self.ask_same(module, a, b)? == Some(true) { Ok(()) } else { Err(e) }
            }
            result => result,
        }
    }
    fn compare_here(&mut self, module: &Module, mut a: ExprId, mut b: ExprId, d: usize, defer: bool) -> Result<()> {
        // Matching the sides of a proof is to fill its holes. The kernel compares
        // the parts without any, and if they differ, `retry_certain` does too.
        if self.proving && !self.trying && !module.certain.get() && !module.explaining {
            (a, b) = (self.zonk(a)?, self.zonk(b)?);
            if !self.about[a.index()].holes && !self.about[b.index()].holes {
                module.presumed.set(true);
                return Ok(())
            }
        }
        // Many cheap steps in a row are expensive too.
        let start = self.levels.fuel;
        loop {
            if self.alike(a, b)? { return Ok(()); }
            match self.decided.get(&(a, b)) {
                Some(None) => return Ok(()),
                Some(&Some(filled)) if filled == self.trail.len() => return ensure(false, "type mismatch"),
                _ => {}
            }
            match self.compare_heads(module, a, b, start, d, defer) {
                Ok(None) => {
                    if self.trying { self.decided.insert((a, b), None); }
                    return Ok(());
                }
                Ok(Some(next)) => (a, b) = next,
                Err(e) if e.message == "depth" => {
                    let same = self.ask_same(module, a, b)?.ok_or(e)?;
                    return ensure(same, "type mismatch");
                }
                Err(e) => {
                    if self.trying && e.message == "type mismatch" { self.decided.insert((a, b), Some(self.trail.len())); }
                    return Err(e);
                }
            }
        }
    }
    /// Compare under a binder of type `ty`.
    fn beneath<T>(&mut self, ty: ExprId, run: impl FnOnce(&mut Self) -> T) -> T {
        self.scope.push(ty);
        let result = run(self);
        self.scope.pop();
        result
    }
    /// The comparisons that still wait for a hole, each with its scope.
    pub(super) fn still_open(&self) -> Vec<(Vec<ExprId>, [ExprId; 2])> {
        self.waiting.iter().filter(|eq| eq.active).map(|eq| (eq.scope.clone(), [eq.lhs, eq.rhs])).collect()
    }

    /// Compare these once one of their holes is filled, or once one of the
    /// `blockers` is, if there are any.
    fn wait(&mut self, a: ExprId, b: ExprId, blockers: [Option<MetaId>; 2]) -> Result<()> {
        let equation = self.waiting.len();
        self.waiting.push(Equation {
            about: None,
            scope: self.scope.clone(),
            proof: self.proving,
            lhs: a,
            rhs: b,
            active: true,
        });
        // An argument can become a pattern variable before the head
        // itself is assigned, so watch the whole zonked equation.
        let mut todo = vec![];
        for m in blockers.into_iter().flatten() { todo.push(self.put(Meta(m))?); }
        if todo.is_empty() { todo.extend([a, b]); }
        while let Some(x) = todo.pop() {
            self.tick(0)?;
            if !self.about[x.index()].holes { continue }
            let x = self.solved(x);
            if let Meta(meta) = self.get(x) {
                let previous = self.slots[meta.0 as usize]
                    .watch
                    .replace(self.watches.len());
                self.watches.push(Watch {
                    meta,
                    equation,
                    previous,
                });
            } else {
                todo.extend(self.get(x).children())
            }
        }
        Ok(())
    }
    /// Whether a term in head normal form waits for a variable, and so doesn't
    /// show which value it is.
    fn stuck(&self, module: &Module, x: ExprId) -> bool {
        match self.head_of(x) {
            Var(_) | Fst(_) | Snd(_) | Rec(..) | J(..) | ElimNat(..) => true,
            Global(id, _) => module.built_by(id).is_none() && !module.families.contains_key(&id),
            _ => false,
        }
    }
    /// Type of a stuck term, if `self.scope` and `module` give it.
    fn stuck_type(&mut self, module: &Module, x: ExprId, d: usize) -> Result<Option<ExprId>> {
        self.tick(d)?;
        let x = self.solved(x);
        Ok(match self.get(x) {
            Var(i) => {
                let n = self.scope.len() as u32;
                if i >= n { return Ok(None) }
                Some(self.shift(self.scope[(n - 1 - i) as usize], i + 1)?)
            }
            Global(id, ls) | Rec(id, ls) => {
                let Ok(ty) = module.db.borrow().decl_type(id) else { return Ok(None) };
                Some(self.import(module, ty, ls, d)?)
            }
            App(f, arg) => {
                let Some(ty) = self.stuck_type(module, f, d + 1)? else { return Ok(None) };
                let ty = self.whnf(module, ty, d)?;
                let Pi(_, cod) = self.get(ty) else { return Ok(None) };
                Some(self.sub(cod, arg)?)
            }
            Fst(p) | Snd(p) => {
                let Some(ty) = self.stuck_type(module, p, d + 1)? else { return Ok(None) };
                let ty = self.whnf(module, ty, d)?;
                let Sigma(a, b) = self.get(ty) else { return Ok(None) };
                Some(if matches!(self.get(x), Fst(_)) { a } else { let fst = self.put(Fst(p))?; self.sub(b, fst)? })
            }
            ElimNat(motive, _, _, target) => Some(self.put(App(motive, target))?),
            J(m, _, p) => {
                let Some(pty) = self.stuck_type(module, p, d + 1)? else { return Ok(None) };
                let pty = self.whnf(module, pty, d)?;
                let Id(_, _, rhs) = self.get(pty) else { return Ok(None) };
                let applied = self.put(App(m, rhs))?;
                Some(self.put(App(applied, p))?)
            }
            _ => None,
        })
    }
    /// Whether a stuck term is known to have type `Unit` at level `l`.
    fn is_unit(&mut self, module: &Module, x: ExprId, l: u32, d: usize) -> Result<bool> {
        let Some(ty) = self.stuck_type(module, x, d)? else { return Ok(false) };
        let ty = self.whnf(module, ty, d)?;
        let Unit(u) = self.get(ty) else { return Ok(false) };
        let mark = self.levels.mark();
        let res = if self.trying { self.levels.agree_one(l, u) } else { self.levels.unify(l, u) };
        match res {
            Ok(()) => Ok(true),
            Err(e) if e.is_resource_error() => Err(e),
            Err(_) => { self.levels.rollback(mark); Ok(false) }
        }
    }
    // Two successors leave their predecessors to compare. Those come back to
    // the loop above, since a number can have thousands of them.
    fn compare_heads(&mut self, module: &Module, a: ExprId, b: ExprId, start: usize, d: usize, defer: bool) -> Result<Option<(ExprId, ExprId)>> {
        self.tick(d)?;
        // As written, which is what a hole takes below.
        let original = (a,b);
        // `|x| f(?a, x)` against `f(b)`: apply the call as it is written, so
        // that it can still be compared by its arguments.
        if self.eager && !self.trying {
            for (function, call) in [(a, b), (b, a)] {
                let Lam(ty, body) = self.get(function) else { continue };
                if matches!(self.get(call), Lam(..)) || self.flex(call).is_some() || self.unsolved(function)? == 0 { continue }
                let (f, x) = (self.shift(call, 1)?, self.put(Var(0))?);
                let applied = self.put(App(f, x))?;
                let (a, b) = if function == a { (body, applied) } else { (applied, body) };
                self.beneath(ty, |s| s.compare(module, a, b, d + 1, defer))?;
                return Ok(None)
            }
        }
        let (a, wait_a) = self.settle(module, a, d)?;
        let (b, wait_b) = self.settle(module, b, d)?;
        if self.alike(a, b)? { return Ok(None) }
        if !self.within_bars && (self.in_bars(module, a) || self.in_bars(module, b)) {
            return self.compare_proofs(module, a, b, d, defer).map(|()| None)
        }
        // The other side may be the function that the instance will name, so
        // don't unfold it before the instance is found.
        let differ = |x: Node, y: Node| !matches!((x, y), (Global(i, _), Global(j, _)) if i == j);
        if (defer || self.trying) && wait_a.is_some() != wait_b.is_some() && self.flex(a).is_none() && self.flex(b).is_none()
            && differ(self.head_of(a), self.head_of(b))
        {
            ensure(!self.trying, super::calls::UNDECIDED)?;
            self.wait(a, b, [None; 2])?;
            return Ok(None);
        }
        // A hole takes a call as written below, so don't compute it first.
        let mut early = false;
        if !self.trying && self.flex(a).is_some() != self.flex(b).is_some() {
            let (hole, value) = if self.flex(a).is_some() { (a, original.1) } else { (b, original.0) };
            // `(λ x. f(x))(a)` is the call `f(a)`.
            let value = self.beta(value)?;
            if matches!(self.head_of(value), Global(..)) {
                let mark = self.mark();
                let hole = self.zonk(hole)?;
                match self.assign(module, hole, value) {
                    Ok(true) => return Ok(None),
                    Err(e) if e.is_resource_error() => return Err(e),
                    // What `?f(?x)` is depends on `?x`, however the value is written.
                    Ok(false) => { early = self.flex(hole).is_some() && self.unsolved(value)? == 0; self.rollback(mark) }
                    _ => self.rollback(mark),
                }
            }
        }
        if self.eager && !self.trying && self.agree_by_arguments(module, a, b, d, defer)? { return Ok(None) }
        // The hole here can be one that was filled by another hole.
        let (a, b) = if early { (self.zonk(a)?, self.zonk(b)?) } else {
            let Some((a, b)) = self.unlike(module, a, b, d)? else { return Ok(None) };
            (self.whnf(module, a, d)?, self.whnf(module, b, d)?)
        };
        // Parts of an expensive value are often expensive too.
        if self.impatient(start, d) && let Some(same) = self.ask_same(module, original.0, original.1)? {
            return ensure(same, "type mismatch").map(|()| None);
        }
        let pair = (self.get(a), self.get(b));
        if pair.0 == pair.1 {
            return Ok(None);
        }
        let left = self.flex(a);
        let right = self.flex(b);
        if left.is_some() && left == right {
            // Different spines can coincide after the head ignores an argument.
            if self.same(a, b)? {
                return Ok(None);
            }
        } else if !self.trying && (left.is_some() || right.is_some()) {
            // A hole takes the value as it was written. The name of a type
            // says which methods it has, and simp matches rules by their heads.
            for (hole, value, written) in [(a, b, original.1), (b, a, original.0)] {
                if self.flex(hole).is_none() { continue }
                let written = self.beta(written)?;
                let named = matches!(self.head_of(written), Global(..));
                match self.assign(module, hole, if named { written } else { value }) {
                    // Unfolding can drop a variable that the hole must not use.
                    Err(e) if named && e.message == "scope escape" => if self.assign(module, hole, value)? { return Ok(None) },
                    x => if x? { return Ok(None) },
                }
            }
        }
        if !self.trying {
            for (hole, value) in [(a, b), (b, a)] {
                if self.flex(hole).is_some() && self.split_local(module, hole, value, d)? { return Ok(None) }
            }
        }
        // `?x.fst == t` says that `?x` is a pair whose first part is `t`.
        if left.or(right).is_none() && !self.trying && self.observed(module, a) != self.observed(module, b) {
            for x in [a, b] {
                if let Some((m, n)) = self.unknown_record(module, x, d)? && self.expand(module, m, n)? { return Ok(Some((a, b))) }
            }
        }
        if self.eager && !self.trying && left.is_some() != right.is_some() {
            let (hole, value) = if left.is_some() { (a, original.1) } else { (b, original.0) };
            if self.names_function(module, hole, value, d)? { return Ok(None) }
        }
        let blockers = if self.trying || !self.patient || left.or(right).is_some() { [None; 2] } else {
            [self.blocker(module, a, d)?, self.blocker(module, b, d)?]
        };
        let blocked = blockers != [None; 2];
        if left.or(right).is_some() || blocked {
            ensure(!self.trying, super::calls::UNDECIDED)?;
            ensure(defer, "non-pattern")?;
            // Calls are easiest to compare as they were written.
            let (a, b) = (self.zonk(original.0)?, self.zonk(original.1)?);
            self.wait(a, b, blockers)?;
            return Ok(None);
        }
        // Comparing the arguments of a recursion with those of a value can't help.
        if self.stands_still(module, a) != self.stands_still(module, b) {
            let of = if self.stands_still(module, a) { a } else { b };
            if self.is_measured(module, of, d)? {
                if self.patient && self.unsolved(of)? != 0 {
                    ensure(!self.trying, super::calls::UNDECIDED)?;
                    ensure(defer, "non-pattern")?;
                    let (a, b) = (self.zonk(original.0)?, self.zonk(original.1)?);
                    self.wait(a, b, [None; 2])?;
                    return Ok(None);
                }
                // Nothing else fills the holes, so compute as far as it goes without them.
                if let Some(x) = self.ask_head(module, of)? && !self.stands_still(module, x) { return Ok(Some(if of == a { (x, b) } else { (a, x) })) }
            }
        }
        match pair {
            // Compare a function with a lambda under the same fresh binder.
            (Lam(_, body), _) | (_, Lam(_, body)) if !matches!(pair, (Lam(..), Lam(..))) => {
                let neutral = if matches!(pair.0, Lam(..)) { b } else { a };
                let f = self.shift(neutral, 1)?;
                let arg = self.put(Var(0))?;
                let applied = self.put(App(f, arg))?;
                let ((Lam(ty, _), _) | (_, Lam(ty, _))) = pair else { unreachable!() };
                self.beneath(ty, |a| a.compare(module, body, applied, d + 1, defer))?;
                Ok(None)
            }
            _ if let Some(parts) = self.record_parts(module, a, b)? => {
                for (x, y) in parts { self.compare(module, x, y, d + 1, defer)?; }
                Ok(None)
            }
            (Succ(x), n @ (Lit(_) | Big(_))) | (n @ (Lit(_) | Big(_)), Succ(x)) if n != Lit(0) => {
                Ok(Some((x, self.pred(n)?)))
            }
            (Succ(x), Succ(y)) => Ok(Some((x, y))),
            (Global(i, l), Global(j, r)) | (Rec(i, l), Rec(j, r)) if i == j =>
                if self.trying { self.levels.agree(l, r) } else { self.levels.unify_args(l, r) }.map(|()| None),
            (x, y) if x.tag() == y.tag() && x.level().is_some() =>
{
                let (x, y) = (x.level().unwrap(), y.level().unwrap());
                if self.trying { self.levels.agree_one(x, y) } else { self.levels.unify(x, y) }.map(|()| None)
            }
            (Pi(a, x), Pi(b, y)) | (Lam(a, x), Lam(b, y)) | (Sigma(a, x), Sigma(b, y)) => {
                self.compare(module, a, b, d + 1, defer)?;
                self.beneath(a, |s| s.compare(module, x, y, d + 1, defer))?;
                Ok(None)
            }
            (App(f, x), App(g, y)) => {
                self.compare(module, f, g, d + 1, defer)?;
                let (head, before) = self.head_args(f);
                self.compare_argument(module, head, before.len(), (x, y), d, defer).map(|()| None)
            }
            (x, y) if x.tag() == y.tag() && x.children().len() != 0 => {
                for (a, b) in x.children().zip(y.children()) { self.compare(module, a, b, d + 1, defer)?; }
                Ok(None)
            }
            (Zero, Lit(0)) | (Lit(0), Zero) => Ok(None),
            // `()` is the only value of `Unit`.
            (Triv(l), _) if self.stuck(module, b) && self.is_unit(module, b, l, d)? => Ok(None),
            (_, Triv(l)) if self.stuck(module, a) && self.is_unit(module, a, l, d)? => Ok(None),
            _ => Err("type mismatch".into()),
        }
    }
}

// Fresh holes applied to their creation context have the identity
// permutation. Allocate a map only when an argument actually moves.
#[derive(Default)]
struct Inverse {
    len: u32,
    moved: Option<HashMap<u32, u32>>,
}
impl Inverse {
    fn push(&mut self, index: u32) -> bool {
        if index != self.len || self.moved.is_some() {
            let map = self.moved.get_or_insert_with(|| (0..self.len).map(|i| (i, i)).collect());
            if map.insert(index, self.len).is_some() { return false }
        }
        self.len += 1;
        true
    }
    fn lookup(&self, index: u32) -> Option<u32> {
        match &self.moved {
            Some(map) => map.get(&index).copied(),
            None => (index < self.len).then_some(index),
        }
    }
}

#[derive(Clone, Copy)]
enum Op<'a> {
    Shift(u32),
    Sub(ExprId),
    /// Lower the variables past so many that don't occur.
    Drop(u32),
    Prefix(&'a [ExprId]),
    /// Several arguments at once, the last one for the innermost variable.
    Apply(&'a [ExprId]),
    Invert(&'a Inverse),
    Abstract(&'a [Option<u32>]),
    /// Out of a context with so many entries into one with so many. Some of the
    /// entries, by position, stand for something else there.
    Move(u32, u32, &'a HashMap<usize, ExprId>),
    Zonk,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn occurs_in_abstracted_domain_rolls_back() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let sort = a.put(Sort(0))?;
        let nat = a.put(Nat)?;
        let zero = a.put(Zero)?;
        let ty = a.fresh(&[], sort)?;
        let arrow = a.put(Pi(ty, nat))?;
        let f = a.fresh(&[], arrow)?;
        let g = a.fresh(&[], ty)?;
        let fg = a.put(App(f, g))?;
        let domain = a.put(Id(nat, fg, zero))?;
        a.unify(ty, domain)?;
        let x = a.put(Var(0))?;
        let fx = a.put(App(f, x))?;
        let before = a.nodes.len();
        assert_eq!(a.unify(fx, zero), Err("occurs check".into()));
        assert_eq!(before, a.nodes.len());
        assert_eq!(a.zonk(f)?, f);
        assert_eq!(a.zonk(ty)?, domain);
        assert_eq!(a.zonk(fx)?, fx);
        Ok(())
    }

    // Each step of a long computation applies a function whose body has the
    // result so far. Renumbering that result again each time is quadratic.
    #[test]
    fn arguments_go_past_a_big_term_once() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let zero = a.put(Zero)?;
        let mut big = |v: u32| {
            let f = a.put(Var(v))?;
            (0..90).try_fold(zero, |x, _| a.put(App(f, x)))
        };
        let (high, by_one, by_two) = (big(70)?, big(69)?, big(68)?);
        let x = a.put(Var(0))?;
        let y = a.put(Var(1))?;
        for (args, lowered) in [(vec![zero], by_one), (vec![zero, zero], by_two)] {
            let mut spent = vec![];
            for head in [x, y] {
                let body = a.put(App(head, high))?;
                let before = a.levels.steps();
                let out = a.instantiate(body, &args)?;
                spent.push(a.levels.steps() - before);
                assert!(matches!(a.get(out), App(_, x) if x == lowered));
                // A body that hasn't been seen.
                let again = a.put(Succ(body))?;
                let before = a.levels.steps();
                a.instantiate(again, &args)?;
                spent.push(a.levels.steps() - before);
            }
            assert!(spent[0] > 90 && spent[1..].iter().all(|&n| n < 10), "{spent:?}");
        }
        Ok(())
    }

    #[test]
    fn reflexive_flex_spines_with_distinct_ids() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let nat = a.put(Nat)?;
        let ty = a.put(Pi(nat, nat))?;
        let f = a.fresh(&[], ty)?;
        let x = a.put(Zero)?;
        assert_eq!(x, a.put(Zero)?);
        // Only a filled hole gives the same term another ID.
        let y = a.fresh(&[], nat)?;
        a.unify(y, x)?;
        let lhs = a.put(App(f, x))?;
        let rhs = a.put(App(f, y))?;
        assert_ne!(lhs, rhs);
        a.unify(lhs, rhs)?;
        assert_eq!(a.zonk(f)?, f);
        Ok(())
    }

    #[test]
    fn same_head_distinct_spines_wake_on_assignment() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let sort = a.put(Sort(0))?;
        let ty = a.put(Pi(sort, sort))?;
        let f = a.fresh(&[], ty)?;
        let x = a.put(Var(0))?;
        let y = a.put(Var(1))?;
        let fx = a.put(App(f, x))?;
        let fy = a.put(App(f, y))?;
        a.constrain(fx, fy)?;
        assert_eq!(a.finish(), Err("blocked conversion".into()));
        let identity = a.put(Lam(sort, x))?;
        assert_eq!(a.unify(f, identity), Err("type mismatch".into()));
        let nat = a.put(Nat)?;
        let constant = a.put(Lam(sort, nat))?;
        a.unify(f, constant)?;
        a.finish()
    }

    #[test]
    fn wake_failure_and_backtracking_restore_watches() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let n = a.put(Nat)?;
        let ty = a.put(Pi(n, n))?;
        let f = a.fresh(&[], ty)?;
        let z = a.put(Zero)?;
        let one = a.put(Lit(1))?;
        let fz = a.put(App(f, z))?;
        let wrong = a.put(Lam(n, one))?;
        let right = a.put(Lam(n, z))?;
        a.constrain(fz, z)?;
        assert_eq!(a.finish(), Err("blocked conversion".into()));
        let mark = a.mark();
        a.unify(f, right)?;
        a.finish()?;
        a.rollback(mark);
        assert_eq!(a.unify(f, wrong), Err("type mismatch".into()));
        assert_eq!(a.zonk(f)?, f);
        a.unify(f, right)?;
        a.finish()
    }

    #[test]
    fn permutation_alias_and_saturation() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let n = a.put(Nat)?;
        let unary = a.put(Pi(n, n))?;
        let binary = a.put(Pi(n, unary))?;
        let m = a.fresh(&[], binary)?;
        let alias = a.fresh(&[], binary)?;
        a.unify(alias, m)?;
        let x = a.put(Var(0))?;
        let y = a.put(Var(1))?;
        let mx = a.put(App(m, x))?;
        let mxy = a.put(App(mx, y))?;
        a.unify(mxy, x)?;
        let zero = a.put(Zero)?;
        let partial = a.put(App(alias, zero))?;
        let p = a.zonk(partial)?;
        assert!(matches!(a.get(p), Lam(..)));
        let one = a.put(Succ(zero))?;
        let full = a.put(App(partial, one))?;
        assert_eq!(a.zonk(full)?, zero);
        a.finish()
    }

    #[test]
    fn what_is_done_aside_leaves_no_trace() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let n = a.put(Nat)?;
        let (m, zero) = (a.fresh(&[], n)?, a.put(Zero)?);
        let term = a.put(Succ(m))?;
        a.unify(m, zero)?;
        a.decided.insert((m, zero), None);
        a.abandoned.insert((term, zero));
        a.parts.push((3, heather_syntax_v2::SymId(0)));
        a.levels.fuel = 5;
        a.next_ask = 4;
        let state = |a: &Arena| (a.nodes.len(), a.normal.clone(), a.decided.clone(), a.abandoned.clone(), a.parts.clone(), a.levels.fuel, a.next_ask, a.levels.steps());
        let before = state(&a);
        let outer = a.aside();
        // More than the five steps that are left.
        let mut x = a.zonk(term)?;
        for _ in 0..10 { x = a.put(Succ(x))?; a.tick(0)?; }
        assert!(!a.alike(x, term)?);
        a.end_aside(outer);
        assert_eq!(state(&a), before);
        // The hole is still filled.
        let filled = a.zonk(term)?;
        assert_eq!(a.get(filled), Succ(zero));
        Ok(())
    }
    #[test]
    fn rollback_and_id_reuse() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let n = a.put(Nat)?;
        let m = a.fresh(&[], n)?;
        let z = a.put(Zero)?;
        let one = a.put(Succ(z))?;
        let left = a.put(Id(n, m, z))?;
        let right = a.put(Id(n, z, one))?;
        assert!(a.unify(left, right).is_err());
        assert_eq!(a.zonk(m)?, m);
        let mark = a.mark();
        let alias = a.fresh(&[], n)?;
        a.unify(alias, m)?;
        a.unify(m, z)?;
        assert_eq!(a.zonk(alias)?, z);
        a.rollback(mark);
        assert_eq!(a.fresh(&[], n)?, alias);
        a.unify(m, one)?;
        assert_eq!(a.zonk(m)?, one);
        assert!(a.finish().is_err());
        Ok(())
    }

    #[test]
    fn alias_after_first_domain_rolls_back() -> Result<()> {
        let mut module = Module::default();
        let ast = heather_syntax_v2::parse_file("fn Endo -> Sort { Nat -> Nat }");
        module.extend_with(&ast, drop)?;
        let mut a = Arena::default();
        a.reset();
        let nat = a.put(Nat)?;
        let endo = a.put(Global(0, 0))?;
        let ty = a.put(Pi(nat, endo))?;
        let f = a.fresh(&[], ty)?;
        let x = a.put(Var(1))?;
        let y = a.put(Var(0))?;
        let fx = a.put(App(f, x))?;
        let fxy = a.put(App(fx, y))?;
        let lhs = a.put(Id(nat, fxy, x))?;
        let rhs = a.put(Id(nat, y, y))?;
        let before = a.nodes.len();
        assert_eq!(a.attempt(&module, lhs, rhs, false), Err("type mismatch".into()));
        assert_eq!(a.nodes.len(), before);
        assert_eq!(a.zonk(f)?, f);
        a.attempt(&module, fxy, x, false)?;
        let result = a.whnf(&module, fxy, 0)?;
        assert_eq!(a.get(result), Var(1));
        Ok(())
    }

    #[test]
    fn pattern_spine_charges_each_argument() -> Result<()> {
        let module = Module::default();
        let mut a = Arena::default();
        a.reset();
        let n = a.put(Nat)?;
        let m = a.fresh(&[], n)?;
        let v = a.put(Var(4095))?;
        let mut spine = a.put(App(m, v))?;
        for i in 0..4096 {
            let x = a.put(Var(i))?;
            spine = a.put(App(spine, x))?;
        }
        // The duplicate is the last argument visited, next to the head.
        a.levels.fuel = 4096;
        assert_eq!(a.assign(&module, spine, v), Err("fuel".into()));
        a.levels.fuel = 4097;
        assert!(!a.assign(&module, spine, v)?);
        assert_eq!(a.levels.fuel, 0);
        assert_eq!(a.zonk(m)?, m);
        Ok(())
    }

    #[test]
    fn rejects_cycles_escape_and_nonpatterns() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let n = a.put(Nat)?;
        let m = a.fresh(&[], n)?;
        let alias = a.fresh(&[], n)?;
        a.unify(alias, m)?;
        let bad = a.put(Succ(alias))?;
        assert_eq!(a.unify(m, bad), Err("occurs check".into()));
        let v = a.put(Var(0))?;
        assert_eq!(a.unify(m, v), Err("scope escape".into()));
        let applied = a.fresh(&[(None, n), (None, n)], n)?;
        let repeated = a.sub(applied, v)?;
        assert!(a.unify(repeated, v).is_err());
        Ok(())
    }
}

#[cfg(test)]
mod scaling {
    use super::*;

    fn prefixes(n: usize, kind: u8) -> Result<(usize, usize)> {
        let mut a = Arena::default();
        a.reset();
        let nat = a.put(Nat)?;
        let f = a.put(Global(0, 0))?;
        let arg = a.put(Lit(8))?;
        let m = a.fresh(&[], nat)?;
        let other = a.fresh(&[], nat)?;
        let v = a.put(Var(0))?;
        let identity = a.put(Lam(nat, v))?;
        let mut p = match kind {
            0 | 3 => f,
            1 => {
                a.unify(m, f)?;
                m
            }
            2 => {
                // m := other 7, other := λx y. f
                let seven = a.put(Lit(7))?;
                let partial = a.put(App(other, seven))?;
                a.unify(m, partial)?;
                let inner = a.put(Lam(nat, f))?;
                let outer = a.put(Lam(nat, inner))?;
                a.unify(other, outer)?;
                m
            }
            _ => unreachable!(),
        };
        if kind == 3 {
            a.unify(m, identity)?
        }
        let mut inputs = Vec::new();
        for _ in 0..n {
            p = a.put(App(p, arg))?;
            inputs.push(if kind == 3 { a.put(App(m, p))? } else { p });
        }
        let before = a.levels.fuel;
        let mut previous = None;
        for (i, &x) in inputs.iter().enumerate().rev() {
            let z = a.zonk(x)?;
            if let Some(parent) = previous {
                assert_eq!(a.get(parent), App(z, arg))
            }
            if i == 0 {
                if kind == 2 {
                    assert_eq!(z, f)
                } else {
                    assert_eq!(a.get(z), App(f, arg))
                }
            }
            previous = Some(z);
        }
        Ok((before - a.levels.fuel, a.nodes.len() + a.normal.len()))
    }
    #[test]
    fn copies_are_equal_without_unfolding() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let count = |a: &mut Arena, n| {
            let nat = a.put(Nat)?;
            let motive = a.put(Lam(nat, nat))?;
            let zero = a.put(Zero)?;
            let ih = a.put(Var(0))?;
            let step = a.put(Lam(nat, ih))?;
            let step = a.put(Lam(nat, step))?;
            a.put(ElimNat(motive, zero, step, n))
        };
        // Evaluating either would take a million steps. A filled hole makes
        // the second a copy with another ID.
        let (nat, n) = (a.put(Nat)?, a.put(Lit(1_000_000))?);
        let hole = a.fresh(&[], nat)?;
        a.unify(hole, n)?;
        let (x, y) = (count(&mut a, n)?, count(&mut a, hole)?);
        assert_eq!(x, count(&mut a, n)?);
        assert_ne!(x, y);
        a.levels.fuel = 100;
        a.unify(x, y)?;
        // Terms written differently are still evaluated.
        let (three, four) = (a.put(Lit(3))?, a.put(Lit(4))?);
        let (x, y) = (count(&mut a, three)?, count(&mut a, four)?);
        a.levels.fuel = 1000;
        a.unify(x, y)
    }
    /// A term with 60 nodes and 2^60 paths to its variable.
    #[test]
    fn rewrites_visit_a_shared_part_once() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let f = a.put(Global(0, 0))?;
        let build = |a: &mut Arena, leaf| (0..60).try_fold(leaf, |x, _| {
            let half = a.put(App(f, x))?;
            a.put(App(half, x))
        });
        let (v0, v1, nat) = (a.put(Var(0))?, a.put(Var(1))?, a.put(Nat)?);
        let (x, up, at) = (build(&mut a, v0)?, build(&mut a, v1)?, build(&mut a, nat)?);
        let before = a.levels.fuel;
        assert_eq!(a.shift(x, 1)?, up);
        assert_eq!(a.sub(x, nat)?, at);
        // Under a binder, the shift of what is put in depends on the depth.
        let inner = a.put(Lam(nat, up))?;
        assert_eq!(a.sub(inner, v0)?, inner);
        assert!(before - a.levels.fuel < 10_000);
        Ok(())
    }
    #[test]
    fn descending_shared_spines_are_linear() -> Result<()> {
        for kind in 0..4 {
            let (work, space) = prefixes(10000, kind)?;
            let (twice, larger) = prefixes(20000, kind)?;
            assert!(
                work < 100_000 && twice * 10 <= work * 22,
                "kind {kind}: {work}/{twice}"
            );
            assert!(larger * 10 <= space * 22);
        }
        Ok(())
    }
    #[test]
    fn bare_aliases_do_not_capture_arguments() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let n = a.put(Nat)?;
        let ty = a.put(Pi(n, n))?;
        let chain = (0..=200)
            .map(|_| a.fresh(&[], ty))
            .collect::<Result<Vec<_>>>()?;
        for pair in chain.windows(2) {
            a.unify(pair[0], pair[1])?
        }
        let v = a.put(Var(0))?;
        let lam = a.put(Lam(n, v))?;
        a.unify(chain[200], lam)?;
        a.levels.fuel = 1000;
        for i in [7, 8] {
            let arg = a.put(Lit(i))?;
            let app = a.put(App(chain[0], arg))?;
            assert_eq!(a.zonk(app)?, arg);
            for &m in &chain {
                assert_eq!(a.zonk(m)?, lam)
            }
        }
        a.finish()
    }
}

/// What `?f(?x)` is depends on `?x`, so the other side isn't computed before
/// `?x` is known.
#[test]
fn a_hole_that_must_wait_does_not_compute_the_other_side() -> Result<()> {
    let mut module = Module::default();
    module.extend_with(&heather_syntax_v2::parse_file("fn down(n: Nat) -> Nat { match n { 0 => 0, Succ(k) => down(k) } }"), drop)?;
    let down = module.names.get("down").unwrap();
    let mut a = Arena::default();
    a.reset();
    a.levels.raise(super::GAS as usize);
    let nat = a.put(Nat)?;
    let function = a.put(Pi(nat, nat))?;
    let (f, x) = (a.fresh(&[], function)?, a.fresh(&[], nat)?);
    let left = a.put(App(f, x))?;
    let (down, many) = (a.put(Global(down, 0))?, a.put(Lit(200))?);
    let right = a.put(App(down, many))?;
    let before = a.levels.steps();
    a.attempt(&module, left, right, true)?;
    let steps = a.levels.steps() - before;
    assert!(steps < 100, "{steps} steps");
    // Once `?f` is known, the two are compared.
    let zero = a.put(Zero)?;
    let nothing = a.put(Lam(nat, zero))?;
    a.attempt(&module, f, nothing, true)?;
    assert!(a.levels.steps() - before > 200);
    assert!(a.waiting.iter().all(|w| !w.active));
    Ok(())
}

/// `(λ x. down(x))(200)` is a call too, and a hole takes it without computing it.
#[test]
fn a_hole_takes_the_call_that_a_lambda_gives() -> Result<()> {
    let mut module = Module::default();
    module.extend_with(&heather_syntax_v2::parse_file("fn down(n: Nat) -> Nat { match n { 0 => 0, Succ(k) => down(k) } }"), drop)?;
    let down = module.names.get("down").unwrap();
    let mut a = Arena::default();
    a.reset();
    a.levels.raise(super::GAS as usize);
    let (nat, x) = (a.put(Nat)?, a.put(Var(0))?);
    let hole = a.fresh(&[], nat)?;
    let (down, many) = (a.put(Global(down, 0))?, a.put(Lit(200))?);
    let (inner, call) = (a.put(App(down, x))?, a.put(App(down, many))?);
    let function = a.put(Lam(nat, inner))?;
    let right = a.put(App(function, many))?;
    let before = a.levels.steps();
    a.attempt(&module, hole, right, true)?;
    let steps = a.levels.steps() - before;
    assert!(steps < 100, "{steps} steps");
    assert_eq!(a.zonk(hole)?, call);
    Ok(())
}

/// Finding out what keeps a term from reducing computes it, which can take long.
#[test]
fn a_term_without_holes_is_not_searched_for_one() {
    let mut a = Arena::default();
    a.reset();
    let (n, x) = (a.put(Nat).unwrap(), a.put(Var(0)).unwrap());
    let motive = a.put(Lam(n, n)).unwrap();
    let id = a.put(Lam(n, x)).unwrap();
    let step = a.put(Lam(n, id)).unwrap();
    // Each of these waits for the one inside it, and the last for a variable.
    let stuck = (0..50).fold(x, |inner, _| {
        let inner = a.put(App(id, inner)).unwrap();
        a.put(ElimNat(motive, x, step, inner)).unwrap()
    });
    let before = a.levels.steps();
    assert_eq!(a.blocker(&Module::default(), stuck, 0), Ok(None));
    assert_eq!(a.levels.steps(), before);
}
