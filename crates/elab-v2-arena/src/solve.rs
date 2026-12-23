use heather_k1::hash::{HashMap, HashSet};
use super::{Module, Result, ensure};
use Node::*;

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
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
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
                use heather_k1::Node as K;
                self.tick(depth)?;
                if let Some(t) = memo.get(&x) { return Ok(t.clone()) }
                let t = match self.get(x) {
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
                    Meta(_) => return Err("tactic needs a fully resolved goal and rules".into()),
                    $($atom => K::$atom,)*
                    $($level(l) => K::$level(self.levels.tactic_level(l)?),)*
                    $($tag($($x),+) => K::$tag($(self.kernel_expr($x, memo, depth+1)?),+),)*
                }.expr();
                memo.insert(x, t.clone());
                Ok(t)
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
                if self.holes[root.index()] { return false; }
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
            pub fn unsolved(&mut self, root: ExprId) -> Result<usize> {
                // A solution can mention more than the term it stands for.
                let mut todo = vec![self.zonk(root)?];
                let mut seen = HashSet::default();
                let mut found = vec![];
                while let Some(x) = todo.pop() {
                    if !self.holes[x.index()] || !seen.insert(x) { continue; }
                    match self.get(x) {
                        Meta(m) => if !found.contains(&m) { found.push(m) },
                        Var(_) | Lit(_) | Big(_) | Global(..) | Rec(..) $(| $atom)* $(| $level(_))* => {}
                        $($tag($($x),+) => { $(todo.push($x);)+ })*
                    }
                }
                Ok(found.len())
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

struct Slot {
    site: Option<super::Span>,
    ty: ExprId,
    solution: Option<ExprId>,
    watch: Option<usize>,
}
struct Equation {
    lhs: ExprId,
    rhs: ExprId,
    active: bool,
}
struct Watch {
    meta: MetaId,
    equation: usize,
    previous: Option<usize>,
}
#[derive(Default)]
pub(super) struct Arena {
    nodes: Vec<Node>,
    /// For each node, a bound on the variables it mentions from outside.
    loose: Vec<u32>,
    /// Bit `i` says that variable `i` is free in the term. The top bit stands
    /// for every variable from 63 on.
    free: Vec<u64>,
    /// For each node, whether a metavariable is written anywhere in it. If
    /// not, no solution can change it.
    holes: Vec<bool>,
    // Kept across declarations. Source and tactics mention few of these.
    big: Vec<Vec<u64>>,
    shared: Vec<ExprId>,
    shared_used: usize,
    hasher: std::hash::BuildHasherDefault<heather_k1::hash::Fixed>,
    // Don't look for finished terms again until this few steps are left.
    pub(super) next_ask: usize,
    /// Inside an attempt to compare calls by their arguments.
    pub(super) trying: bool,
    /// Answers found in attempts. Without them, terms compared in a failed
    /// one would be compared again after unfolding, at every level.
    decided: HashMap<(ExprId, ExprId), bool>,
    /// Terms after a shift or a substitution: which one, the term, and the
    /// binders above it. A value put under a binder is copied, and without
    /// this once for every path to each of its parts.
    moved: HashMap<(u8, u32, ExprId, u32), ExprId>,
    /// The number of the last [Arena::rewrite].
    rewrites: u32,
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
    pub(super) links: Vec<(ExprId, ExprId)>,
    /// Holes before this one belong to a finished statement, whose proof must
    /// not change what it says.
    stated: usize,
    normal: Vec<Option<ExprId>>,
    stack: Vec<ExprId>,
    domains: Vec<ExprId>,
    pub levels: super::levels::Levels,
    /// How many steps the kernel may take over this declaration.
    pub fuel: u64,
    waiting: Vec<Equation>,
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
        )
    }
    pub fn rollback(&mut self, Mark(n, s, t, levels, waiting, (renamed, links)): Mark) {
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
        self.nodes.truncate(n);
        self.loose.truncate(n);
        self.free.truncate(n);
        self.holes.truncate(n);
        while self.labels.last().is_some_and(|l| l.0.index() >= n) { self.labels.pop(); }
        self.parts.clear();
        self.normal.clear();
        self.moved.clear();
        // These name nodes and depend on solutions.
        self.decided.clear();
        self.abandoned.clear();
    }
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

    #[inline]
    pub(super) fn sharing(&self) -> bool {
        self.nodes.len() >= 128
    }
    pub fn small(&self) -> bool {
        self.nodes.capacity() <= 1024 && self.watches.capacity() <= 1024
    }
    pub fn reset(&mut self) {
        self.rollback(Mark(0, 0, 0, Default::default(), Default::default(), (0, 0)));
        self.leaves.clear();
        self.stated = 0;
        self.rewrites = 0;
        // A declaration's cost must not depend on the ones before it.
        self.shared.clear();
        self.shared.shrink_to(1 << 12);
        self.shared_used = 0;
        self.nodes.reserve(16);
        // Canonical closed atoms share their zonk and export entries.
        self.nodes.extend([Nat, Sort(0)]);
        self.loose.extend([0, 0]);
        self.free.extend([0, 0]);
        self.holes.extend([false, false]);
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
    pub fn finish(&self) -> Result<()> {
        self.levels.finish()?;
        ensure(
            self.waiting.len() == self.retired.len(),
            "blocked conversion",
        )?;
        if self.slots.len() != self.trail.len() {
            let e = Box::<super::Error>::from("unsolved implicit");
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
        if self.sharing() {
            let old = self.share(node, id);
            if old != id { return Ok(old); }
        }
        let (mut loose, mut free) = if let Var(i) = node { (i.saturating_add(1), 1 << i.min(63)) } else { (0, 0) };
        let mut holes = matches!(node, Meta(_));
        node.map(|x, bind| {
            loose = loose.max(self.loose[x.index()].saturating_sub(bind));
            let inner = self.free[x.index()];
            free |= inner >> bind | inner & 1 << 63;
            holes |= self.holes[x.index()];
            Ok(x)
        })?;
        self.nodes.push(node);
        self.loose.push(loose);
        self.free.push(free);
        self.holes.push(holes);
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
    // hashes happen to collide. Rolling back leaves entries behind, which then
    // name no node or a different one. Zero marks a free slot.
    #[inline(never)]
    fn share(&mut self, node: Node, id: ExprId) -> ExprId {
        if self.shared_used * 2 >= self.shared.len() {
            let size = (self.nodes.len() * 4).next_power_of_two().max(1 << 10);
            self.shared.clear();
            self.shared.resize(size, ExprId(0));
            self.shared_used = 0;
            for i in 2..self.nodes.len() { self.find(self.nodes[i], ExprId(i as u32)); }
        }
        self.find(node, id)
    }
    /// The ID already in the table for this node, or `id` after adding it.
    fn find(&mut self, node: Node, id: ExprId) -> ExprId {
        let mask = self.shared.len() - 1;
        let mut slot = std::hash::BuildHasher::hash_one(&self.hasher, node) as usize & mask;
        loop {
            let old = self.shared[slot];
            if old == ExprId(0) {
                self.shared[slot] = id;
                self.shared_used += 1;
                return id;
            }
            if self.nodes.get(old.index()) == Some(&node) { return old; }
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
            ty,
            solution: None,
            watch: None,
        });
        let mut x = self.put(Meta(m))?;
        for i in (0..ctx.len()).rev() {
            let v = self.put(Var(i as u32))?;
            x = self.put(App(x, v))?;
        }
        Ok(x)
    }

    /// Put several terms in for variables, or rename variables. What that does
    /// to a part is remembered under a number, unlike for a single term.
    fn rewrite(&mut self, x: ExprId, d: usize, op: Op<'_>) -> Result<ExprId> {
        self.rewrites += 1;
        self.walk(x, 0, d, op)
    }

    // One traversal for shifting, substitution, pattern inversion and zonking.
    fn walk(&mut self, x: ExprId, cut: u32, d: usize, op: Op<'_>) -> Result<ExprId> {
        // Nothing here can change. Without this, a term with much sharing is
        // copied once for every path to it.
        if if matches!(op, Op::Zonk) { !self.holes[x.index()] } else { self.loose[x.index()] <= cut } { return Ok(x) }
        // If the variable isn't here, it doesn't matter what it stands for.
        let op = match op {
            Op::Sub(_) if cut < 63 && self.free[x.index()] >> cut & 1 == 0 => Op::Drop,
            op => op,
        };
        self.tick(d)?;
        if matches!(op, Op::Zonk)
            && let Some(Some(y)) = self.normal.get(x.0 as usize)
        {
            return Ok(*y);
        }
        if matches!(op, Op::Zonk) && matches!(self.get(x), App(..) | Meta(_)) {
            return self.spine(x, d);
        }
        let key = match op {
            Op::Shift(n) if self.sharing() => Some((0, n, x, cut)),
            Op::Sub(a) if self.sharing() => Some((1, a.0, x, cut)),
            Op::Drop if self.sharing() => Some((2, 0, x, cut)),
            Op::Prefix(_) | Op::Apply(_) | Op::Invert(_) | Op::Abstract(_) if self.sharing() => Some((3, self.rewrites, x, cut)),
            _ => None,
        };
        if let Some(&y) = key.and_then(|k| self.moved.get(&k)) { return Ok(y); }
        let original = self.get(x);
        let mut go = |y, c| self.walk(y, c, d + 1, op);
        let node = match original {
            Var(i) if i >= cut => match op {
                Op::Shift(n) => Var(i.checked_add(n).ok_or("index overflow")?),
                Op::Sub(a) if i == cut && cut == 0 => return Ok(a),
                Op::Sub(a) if i == cut => return self.walk(a, 0, d + 1, Op::Shift(cut)),
                Op::Sub(_) | Op::Drop => Var(i - 1),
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
        if let Some(k) = key { self.moved.insert(k, y); }
        Ok(y)
    }
    fn remember(&mut self, x: ExprId, y: ExprId) {
        self.normal.resize(self.nodes.len(), None);
        self.normal[x.index()] = Some(y);
        self.normal[y.index()] = Some(y);
    }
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
            if let Some(Some(y)) = self.normal.get(x.index()) {
                break *y;
            }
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
    pub fn bound(&self, x: ExprId) -> u32 { self.loose[x.index()] }
    /// Whether a term mentions no variables, except through metavariables.
    pub fn is_closed(&self, x: ExprId) -> bool { self.loose[x.index()] == 0 }

    pub fn depends_on(&mut self, x: ExprId, index: u32, d: usize) -> Result<bool> {
        if self.loose[x.index()] <= index { return Ok(false) }
        self.tick(d)?;
        let mut found = self.get(x) == Var(index);
        self.get(x).map(|child, bind| {
            found = found || self.depends_on(child, index + bind, d + 1)?;
            Ok(child)
        })?;
        Ok(found)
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

    pub fn sub(&mut self, x: ExprId, a: ExprId) -> Result<ExprId> {
        match self.get(x) {
            Nat | Sort(_) | Lit(_) | Big(_) | Zero | Global(..) => Ok(x),
            Var(0) => Ok(a),
            _ => self.walk(x, 0, 0, Op::Sub(a)),
        }
    }
    pub fn zonk(&mut self, x: ExprId) -> Result<ExprId> {
        if self.trail.is_empty() || !self.holes[x.index()] { return Ok(x); }
        self.walk(x, 0, 0, Op::Zonk)
    }

    fn assign(&mut self, module: &Module, mut x: ExprId, rhs: ExprId) -> Result<bool> {
        // The outermost argument becomes de Bruijn index zero.
        let mut vars = Inverse::default();
        let mut domains = std::mem::take(&mut self.domains);
        domains.clear();
        while let App(f, a) = self.get(x) {
            self.tick(0)?;
            let Var(i) = self.get(a) else {
                return Ok(false);
            };
            if !vars.push(i) {
                return Ok(false);
            }
            x = f;
        }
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
            body => body?,
        };
        for &a in domains.iter().rev() {
            body = self.put(Lam(a, body))?;
        }
        self.domains = domains;
        // Both the RHS and Pi domains were zonked before abstraction.
        // Check the actual candidate, including every new binder annotation.
        self.occurs(m, body)?;
        self.slots[m.0 as usize].solution = Some(body);
        self.trail.push(m);
        self.normal.clear();
        Ok(true)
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
    /// Whether a hole belongs to a finished statement.
    pub(super) fn finished_name(&self, m: MetaId) -> bool { (m.0 as usize) < self.stated }
    /// Fill a hole again, with an equal value. `x` is the hole on its variables.
    pub(super) fn rename(&mut self, module: &Module, m: MetaId, old: ExprId, x: ExprId, value: ExprId) -> Result<()> {
        self.slots[m.0 as usize].solution = None;
        let solved = self.trail.len();
        let done = self.assign(module, x, value);
        // It was in the trail before.
        self.trail.truncate(solved);
        if matches!(done, Ok(true)) { self.renamed.push((m, old)); return Ok(()) }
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
        let site = self.slots[m.0 as usize].site;
        self.slots.push(Slot { site, ty, solution: None, watch: None });
        let mut body = self.put(Meta(new))?;
        for (k, _) in keep.iter().enumerate().filter(|(_, keep)| **keep) {
            let v = self.put(Var((keep.len() - 1 - k) as u32))?;
            body = self.put(App(body, v))?;
        }
        for &a in domains.iter().rev() { body = self.put(Lam(a, body))?; }
        self.slots[m.0 as usize].solution = Some(body);
        self.trail.push(m);
        self.normal.clear();
        Ok(true)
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
            if !self.holes[e.index()] { continue }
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
    /// metavariables. Copies of a term needn't share an ID, and unfolding
    /// both can cost millions of steps. Gives up on very large terms.
    pub(super) fn alike(&mut self, a: ExprId, b: ExprId) -> Result<bool> {
        const VISITS: usize = 4096;
        if self.get(a) == self.get(b) { return Ok(true); }
        let mut todo = vec![(a, b)];
        let mut seen = HashSet::default();
        while let Some((x, y)) = todo.pop() {
            let (x, y) = (self.solved(x), self.solved(y));
            let (l, r) = (self.get(x), self.get(y));
            if l == r || !seen.insert((x, y)) { continue; }
            self.tick(0)?;
            if seen.len() > VISITS || l.children().len() == 0
                || std::mem::discriminant(&l) != std::mem::discriminant(&r)
            {
                return Ok(false);
            }
            // The last child is usually what differs, so look there first.
            todo.extend(l.children().zip(r.children()));
        }
        Ok(true)
    }
    pub fn solved(&self, mut x: ExprId) -> ExprId {
        while let Meta(m) = self.get(x) && let Some(y) = self.slots[m.0 as usize].solution { x = y; }
        x
    }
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
        if self.get(a) == self.get(b) {
            return Ok(());
        }
        let mark = self.mark();
        let result = self.compare(module, a, b, 0, defer).and_then(|_| {
            self.settle_names(module, a, b)?;
            // The assignment trail doubles as a FIFO wake queue. Retiring
            // before retry prevents duplicate delivery through other edges.
            let mut cursor = mark.2;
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
                        let (a, b) = (eq.lhs, eq.rhs);
                        let before = self.mark();
                        match self.compare(module, a, b, 0, true) {
                            // It can look like this while another hole is open,
                            // such as the instance of an inner operation.
                            Err(e) if e.message == "type mismatch" => {
                                self.rollback(before);
                                let (a, b) = (self.zonk(a)?, self.zonk(b)?);
                                if !self.holes[a.index()] && !self.holes[b.index()] { return Err(e) }
                                self.wait(a, b)?;
                            }
                            result => { result?; self.settle_names(module, a, b)?; }
                        }
                    }
                }
            }
            Ok(())
        });
        if result.is_err() {
            self.rollback(mark)
        }
        result
    }
    pub(super) fn compare(&mut self, module: &Module, mut a: ExprId, mut b: ExprId, d: usize, defer: bool) -> Result<()> {
        // Many cheap steps in a row are expensive too.
        let start = self.levels.fuel;
        loop {
            if self.alike(a, b)? { return Ok(()); }
            if let Some(&same) = self.decided.get(&(a, b)) { return ensure(same, "type mismatch"); }
            match self.compare_heads(module, a, b, start, d, defer) {
                Ok(None) => {
                    if self.trying { self.decided.insert((a, b), true); }
                    return Ok(());
                }
                Ok(Some(next)) => (a, b) = next,
                Err(e) if e.message == "depth" => {
                    let same = self.ask_same(module, a, b)?.ok_or(e)?;
                    return ensure(same, "type mismatch");
                }
                Err(e) => {
                    // Attempts fill nothing in, so answers hold until a rollback.
                    if self.trying && e.message == "type mismatch" { self.decided.insert((a, b), false); }
                    return Err(e);
                }
            }
        }
    }
    /// Compare these once one of their holes is filled.
    fn wait(&mut self, a: ExprId, b: ExprId) -> Result<()> {
        let equation = self.waiting.len();
        self.waiting.push(Equation {
            lhs: a,
            rhs: b,
            active: true,
        });
        // An argument can become a pattern variable before the head
        // itself is assigned, so watch the whole zonked equation.
        let mut todo = vec![a, b];
        while let Some(x) = todo.pop() {
            self.tick(0)?;
            if !self.holes[x.index()] { continue }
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
    // Two successors leave their predecessors to compare. Those come back to
    // the loop above, since a number can have thousands of them.
    fn compare_heads(&mut self, module: &Module, a: ExprId, b: ExprId, start: usize, d: usize, defer: bool) -> Result<Option<(ExprId, ExprId)>> {
        self.tick(d)?;
        // As written, which is what a hole takes below.
        let original = (a,b);
        let (a, wait_a) = self.settle(module, a, d)?;
        let (b, wait_b) = self.settle(module, b, d)?;
        if self.alike(a, b)? { return Ok(None) }
        // The other side may be the function that the instance will name, so
        // don't unfold it before the instance is found.
        let differ = |x: Node, y: Node| !matches!((x, y), (Global(i, _), Global(j, _)) if i == j);
        if (defer || self.trying) && wait_a.is_some() != wait_b.is_some() && self.flex(a).is_none() && self.flex(b).is_none()
            && differ(self.head_args(a).0, self.head_args(b).0)
        {
            ensure(!self.trying, super::calls::UNDECIDED)?;
            self.wait(a, b)?;
            return Ok(None);
        }
        // A hole takes a call as written below, so don't compute it first.
        if !self.trying && self.flex(a).is_some() != self.flex(b).is_some() {
            let (hole, value) = if self.flex(a).is_some() { (a, original.1) } else { (b, original.0) };
            let value = self.zonk(value)?;
            if matches!(self.head_args(value).0, Global(..)) {
                let mark = self.mark();
                let hole = self.zonk(hole)?;
                match self.assign(module, hole, value) {
                    Ok(true) => return Ok(None),
                    Err(e) if e.is_resource_error() => return Err(e),
                    _ => self.rollback(mark),
                }
            }
        }
        let Some((a, b)) = self.unlike(module, a, b, d)? else { return Ok(None) };
        let a = self.whnf(module, a, d)?;
        let b = self.whnf(module, b, d)?;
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
                let written = self.zonk(written)?;
                let named = matches!(self.head_args(written).0, Global(..));
                match self.assign(module, hole, if named { written } else { value }) {
                    // Unfolding can drop a variable that the hole must not use.
                    Err(e) if named && e.message == "scope escape" => if self.assign(module, hole, value)? { return Ok(None) },
                    x => if x? { return Ok(None) },
                }
            }
        }
        if left.or(right).is_some() {
            ensure(!self.trying, super::calls::UNDECIDED)?;
            ensure(defer, "non-pattern")?;
            self.wait(a, b)?;
            return Ok(None);
        }
        let mut eq = |x, y| self.compare(module, x, y, d + 1, defer);
        match pair {
            // Compare a function with a lambda under the same fresh binder.
            (Lam(_, body), _) | (_, Lam(_, body)) if !matches!(pair, (Lam(..), Lam(..))) => {
                let neutral = if matches!(pair.0, Lam(..)) { b } else { a };
                let f = self.shift(neutral, 1)?;
                let arg = self.put(Var(0))?;
                let applied = self.put(App(f, arg))?;
                self.compare(module, body, applied, d + 1, defer)?;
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
            (x, y) if x.tag() == y.tag() && x.children().len() != 0 => {
                for (a, b) in x.children().zip(y.children()) { eq(a, b)?; }
                Ok(None)
            }
            (Zero, Lit(0)) | (Lit(0), Zero) => Ok(None),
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
    /// Lower the variables past one that doesn't occur.
    Drop,
    Prefix(&'a [ExprId]),
    /// Several arguments at once, the last one for the innermost variable.
    Apply(&'a [ExprId]),
    Invert(&'a Inverse),
    Abstract(&'a [Option<u32>]),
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

    #[test]
    fn reflexive_flex_spines_with_distinct_ids() -> Result<()> {
        let mut a = Arena::default();
        a.reset();
        let nat = a.put(Nat)?;
        let ty = a.put(Pi(nat, nat))?;
        let f = a.fresh(&[], ty)?;
        let x = a.put(Var(0))?;
        let y = a.put(Var(0))?;
        let lhs = a.put(App(f, x))?;
        let rhs = a.put(App(f, y))?;
        assert_ne!(x, y);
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
        let copy = |a: &mut Arena, n| {
            let nat = a.put(Nat)?;
            let motive = a.put(Lam(nat, nat))?;
            let zero = a.put(Zero)?;
            let ih = a.put(Var(0))?;
            let step = a.put(Lam(nat, ih))?;
            let step = a.put(Lam(nat, step))?;
            let n = a.put(Lit(n))?;
            a.put(ElimNat(motive, zero, step, n))
        };
        // Evaluating either would take a million steps.
        let (x, y) = (copy(&mut a, 1_000_000)?, copy(&mut a, 1_000_000)?);
        assert_ne!(x, y);
        a.levels.fuel = 100;
        a.unify(x, y)?;
        // Terms written differently are still evaluated.
        let (x, y) = (copy(&mut a, 3)?, copy(&mut a, 4)?);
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
