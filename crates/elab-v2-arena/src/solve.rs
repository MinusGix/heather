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
                    if !seen.insert(x) { continue; }
                    match self.get(x) {
                        Meta(m) => if !found.contains(&m) { found.push(m) },
                        Var(_) | Lit(_) | Big(_) | Global(..) | Rec(..) $(| $atom)* $(| $level(_))* => {}
                        $($tag($($x),+) => { $(todo.push($x);)+ })*
                    }
                }
                Ok(found.len())
            }
            /// Canonical ground term key including resolved universe levels and every
            /// child node. Returns `None` on metas, unresolved levels, or >4,096 nodes.
            pub fn ground_term_key(&mut self, root: ExprId) -> Option<Vec<u64>> {
                fn push_level(levels: &mut super::levels::Levels, l: u32, out: &mut Vec<u64>) -> Option<()> {
                    let v = levels.tactic_level(l).ok()?;
                    out.push(v.floor());
                    out.push(v.offsets().len() as u64);
                    for &(p, o) in v.offsets() {
                        out.push(p as u64);
                        out.push(o);
                    }
                    Some(())
                }
                let mut out = Vec::new();
                let mut todo = vec![root];
                let mut steps = 0usize;
                while let Some(x) = todo.pop() {
                    steps += 1;
                    if steps > 4096 { return None; }
                    let node = self.get(x);
                    out.push(node.tag()? as u64);
                    match node {
                        Meta(_) => return None,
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
                                push_level(&mut self.levels, l, &mut out)?;
                            }
                        }
                        $($atom => {},)*
                        $($level(l) => push_level(&mut self.levels, l, &mut out)?,)*
                        $($tag($($x),+) => { $(todo.push($x);)+ })*
                    }
                }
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

/// Indices from here on don't belong to a variable of any context.
const ASIDE: u32 = 1 << 30;

struct Slot {
    site: Option<super::Span>,
    /// The size of the context that it was made in.
    scope: usize,
    ty: ExprId,
    solution: Option<ExprId>,
    watch: Option<usize>,
}
struct Equation {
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
#[derive(Default)]
pub(super) struct Arena {
    nodes: Vec<Node>,
    /// For each node, a bound on the variables it mentions from outside.
    loose: Vec<u32>,
    // Kept across declarations. Source and tactics mention few of these.
    big: Vec<Vec<u64>>,
    shared: Vec<ExprId>,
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
    /// Keep an equation that a hole blocks until the hole is filled.
    patient: bool,
    /// Do so in the next attempt before trying anything else.
    pub(super) expectant: bool,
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
    /// Calls whose arguments couldn't be compared.
    pub(super) abandoned: HashSet<(ExprId, ExprId)>,
    pub(super) leaves: Vec<(k1_arena::ExprId, heather_k1::Expr)>,
    slots: Vec<Slot>,
    trail: Vec<MetaId>,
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
);

impl Arena {
    pub fn mark(&self) -> Mark {
        Mark(
            self.nodes.len(),
            self.slots.len(),
            self.trail.len(),
            self.levels.mark(),
            (self.waiting.len(), self.watches.len(), self.retired.len()),
        )
    }
    pub fn rollback(&mut self, Mark(n, s, t, levels, waiting): Mark) {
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
        self.normal.clear();
        // These name nodes and depend on solutions.
        self.decided.clear();
        self.abandoned.clear();
    }
    /// Drop the terms made since `mark` that nothing kept, such as the steps
    /// of evaluating a table. Terms are kept by the holes that were filled and
    /// the equations that wait. The caller must hold no other new ones.
    pub(super) fn discard_steps(&mut self, mark: &Mark) -> Result<()> {
        let &Mark(n, slots, trail, _, (waiting, ..)) = mark;
        if self.nodes.len() - n < 1 << 12 { return Ok(()) }
        let steps = self.nodes.split_off(n);
        self.loose.truncate(n);
        self.normal.clear();
        self.decided.clear();
        self.abandoned.clear();
        // The table of shared terms names the ones that are gone.
        self.shared.clear();
        self.shared_used = 0;
        let mut kept = vec![None; steps.len()];
        for i in trail..self.trail.len() {
            let m = self.trail[i].0 as usize;
            let x = self.slots[m].solution.ok_or("missing solution")?;
            self.slots[m].solution = Some(self.keep(x, n, &steps, &mut kept)?);
        }
        for i in slots..self.slots.len() { self.slots[i].ty = self.keep(self.slots[i].ty, n, &steps, &mut kept)?; }
        for i in waiting..self.waiting.len() {
            let eq = &self.waiting[i];
            let (lhs, rhs, mut scope) = (eq.lhs, eq.rhs, eq.scope.clone());
            for x in &mut scope { *x = self.keep(*x, n, &steps, &mut kept)?; }
            let (lhs, rhs) = (self.keep(lhs, n, &steps, &mut kept)?, self.keep(rhs, n, &steps, &mut kept)?);
            let eq = &mut self.waiting[i];
            (eq.lhs, eq.rhs, eq.scope) = (lhs, rhs, scope);
        }
        Ok(())
    }
    fn keep(&mut self, x: ExprId, base: usize, steps: &[Node], kept: &mut [Option<ExprId>]) -> Result<ExprId> {
        // Children come first, so a stack of what is still missing will do.
        let mut todo = vec![x];
        while let Some(&y) = todo.last() {
            let Some(i) = y.index().checked_sub(base).filter(|&i| kept[i].is_none()) else { todo.pop(); continue };
            let missing = todo.len();
            todo.extend(steps[i].children().filter(|c| c.index().checked_sub(base).is_some_and(|c| kept[c].is_none())));
            if todo.len() > missing { continue }
            let node = steps[i].map(|c, _| Ok(c.index().checked_sub(base).map_or(c, |c| kept[c].unwrap())))?;
            kept[i] = Some(self.put(node)?);
        }
        Ok(x.index().checked_sub(base).map_or(x, |i| kept[i].unwrap()))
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
        self.rollback(Mark(0, 0, 0, Default::default(), Default::default()));
        self.leaves.clear();
        // A declaration's cost must not depend on the ones before it.
        self.shared.clear();
        self.shared.shrink_to(1 << 12);
        self.shared_used = 0;
        self.nodes.reserve(16);
        // Canonical closed atoms share their zonk and export entries.
        self.nodes.extend([Nat, Sort(0)]);
        self.loose.extend([0, 0]);
        self.levels.reset();
        self.fuel = super::GAS;
        self.next_ask = usize::MAX;
    }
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
    /// A proof can mention a universe that nothing in it determines, such as
    /// that of a type it only passes on. Any will do then, but one in the
    /// claim itself has to be known.
    pub(super) fn settle_proof(&mut self, claim: ExprId) -> Result<()> {
        if self.levels.finish().is_ok() { return Ok(()) }
        let (mut todo, mut seen) = (vec![self.zonk(claim)?], HashSet::default());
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
            if !known { return Ok(()) }
            todo.extend(node.children());
        }
        self.levels.settle_all()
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
        let mut loose = if let Var(i) = node { i.saturating_add(1) } else { 0 };
        node.map(|x, bind| {
            loose = loose.max(self.loose[x.index()].saturating_sub(bind));
            Ok(x)
        })?;
        self.nodes.push(node);
        self.loose.push(loose);
        Ok(id)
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
            scope: ctx.len(),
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

    /// A variable that is no binder's, for a search whose terms stay closed.
    /// Bind it in the finished proof, then [Self::retire] it.
    pub fn variable(&mut self, ty: ExprId) -> Result<ExprId> { self.fresh(&[], ty) }
    pub fn retire(&mut self, x: ExprId) -> Result<()> {
        let Meta(m) = self.get(x) else { return Ok(()) };
        if self.slots[m.0 as usize].solution.is_some() { return Ok(()) }
        self.slots[m.0 as usize].solution = Some(self.put(Triv(0))?);
        self.trail.push(m);
        self.normal.clear();
        Ok(())
    }
    /// From here on, equal terms made by [Self::put] have equal IDs.
    pub fn share_from_here(&mut self) {
        while !self.sharing() {
            self.nodes.push(Nat);
            self.loose.push(0);
        }
    }

    // One traversal for shifting, substitution, pattern inversion and zonking.
    fn walk(&mut self, x: ExprId, cut: u32, d: usize, op: Op<'_>) -> Result<ExprId> {
        // Nothing here can change. Without this, a term with much sharing is
        // copied once for every path to it.
        if !matches!(op, Op::Zonk) && self.loose[x.index()] <= cut { return Ok(x) }
        self.tick(d)?;
        if matches!(op, Op::Zonk)
            && let Some(Some(y)) = self.normal.get(x.0 as usize)
        {
            return Ok(*y);
        }
        if matches!(op, Op::Zonk) && matches!(self.get(x), App(..) | Meta(_)) {
            return self.spine(x, d);
        }
        let original = self.get(x);
        let mut go = |y, c| self.walk(y, c, d + 1, op);
        let node = match original {
            Var(i) if i >= cut => match op {
                Op::Shift(n) => Var(i.checked_add(n).ok_or("index overflow")?),
                Op::Sub(a) if i == cut && cut == 0 => return Ok(a),
                Op::Sub(a) if i == cut => return self.walk(a, 0, d + 1, Op::Shift(cut)),
                Op::Sub(_) => Var(i - 1),
                Op::Prefix(args) => {
                    let value = args.iter().rev().nth((i - cut) as usize).ok_or("invalid parameter index")?;
                    return self.shift(*value, cut);
                }
                Op::Invert(xs) => Var(cut + xs.lookup(i - cut).ok_or("scope escape")?),
                Op::Abstract(vars) => Var(match vars.iter().rev().position(|&v| v == Some(i - cut)) {
                    Some(j) => cut + j as u32,
                    None => i.checked_add(vars.len() as u32).ok_or("index overflow")?,
                }),
                Op::Zonk => Var(i),
            },
            n => n.map(|y, bind| go(y, cut + bind))?,
        };
        let y = if original == node { x } else { self.put(node)? };
        if matches!(op, Op::Zonk) {
            self.remember(x, y)
        }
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
            let id = self.stack.pop().unwrap();
            if let App(f, arg) = self.get(id) {
                let a = self.walk(arg, 0, d + 1, Op::Zonk)?;
                y = if let Lam(_, body) = self.get(y)
                    && !matches!(self.get(f), Lam(..))
                {
                    let r = self.walk(body, 0, d + 1, Op::Sub(a))?;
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

    // Abstract indices and the scrutinee simultaneously, respecting inner binders.
    pub fn abstract_vars(&mut self, body: ExprId, targets: &[ExprId]) -> Result<ExprId> {
        let vars: Vec<_> = targets.iter().map(|&t| match self.get(t) {
            Var(i) => Some(i),
            _ => None,
        }).collect();
        self.walk(body, 0, 0, Op::Abstract(&vars))
    }

    pub fn shift(&mut self, x: ExprId, n: u32) -> Result<ExprId> {
        if n == 0 || matches!(self.get(x), Nat | Sort(_) | Lit(_) | Big(_) | Zero | Global(..)) {
            return Ok(x);
        }
        self.walk(x, 0, 0, Op::Shift(n))
    }
    // Parameter domains are open over exactly the preceding telescope.
    pub fn instantiate_domain(&mut self, dom: ExprId, args: &[ExprId]) -> Result<ExprId> {
        self.walk(dom, 0, 0, Op::Prefix(args))
    }

    pub fn sub(&mut self, x: ExprId, a: ExprId) -> Result<ExprId> {
        match self.get(x) {
            Nat | Sort(_) | Lit(_) | Big(_) | Zero | Global(..) => Ok(x),
            Var(0) => Ok(a),
            _ => self.walk(x, 0, 0, Op::Sub(a)),
        }
    }
    pub fn zonk(&mut self, x: ExprId) -> Result<ExprId> {
        if self.trail.is_empty() || matches!(self.get(x), Var(_) | Nat | Sort(_) | Global(..) | Lit(_) | Big(_) | Zero) {
            return Ok(x);
        }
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
        let mut body = match self.walk(rhs, 0, 0, Op::Invert(&vars)) {
            Err(e) if e.message == "scope escape" && self.prune(module, &vars, rhs)? => {
                let rhs = self.zonk(rhs)?;
                self.walk(rhs, 0, 0, Op::Invert(&vars))?
            }
            Err(e) if e.message == "scope escape" && !whole.is_empty() => { self.domains = domains; return Ok(false) }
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
            ty = match self.walk(ty, 0, 0, Op::Invert(&others)) {
                Err(e) if e.message == "scope escape" => return Ok(false),
                ty => ty?,
            };
        }
        let new = MetaId(self.slots.len().try_into().map_err(|_| "meta overflow")?);
        let Slot { site, scope, .. } = self.slots[m.0 as usize];
        let scope = keep.iter().take(scope).filter(|k| **k).count();
        self.slots.push(Slot { site, scope, ty, solution: None, watch: None });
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
        let Global(id, _) = self.head_args(x).0 else { return None };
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
        self.normal.clear();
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
        for j in (0..n).rev() { values.push(if j == i { whole } else { self.put(Var(j + k))? }); }
        let mut hole = self.put(m)?;
        for a in args {
            let a = self.instantiate_domain(a, &values)?;
            let a = self.projected(module, a)?;
            hole = self.put(App(hole, a))?;
        }
        let t = self.instantiate_domain(t, &values)?;
        self.compare(module, hole, t, d + 1, false)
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
            if let Meta(id) = self.get(e) {
                ensure(id != m, "occurs check")?;
                self.stack.extend(self.slots[id.0 as usize].solution);
            } else {
                self.stack.extend(self.get(e).children());
            }
        }
        Ok(())
    }
    fn same(&mut self, a: ExprId, b: ExprId) -> Result<bool> {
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
    /// Whether two terms are written the same, seeing through solved
    /// metavariables. Copies of a term needn't share an ID, and unfolding
    /// both can cost millions of steps. Gives up on very large terms.
    pub(super) fn alike(&mut self, a: ExprId, b: ExprId) -> Result<bool> {
        const VISITS: usize = 4096;
        if self.get(a) == self.get(b) { return Ok(true); }
        let mut todo = vec![(a, b)];
        let mut seen = HashSet::default();
        while let Some((x, y)) = todo.pop() {
            // A solved hole is a function of its whole context, whose types
            // can be much larger than what the hole stands for.
            let (x, y) = (self.filled_head(x)?, self.filled_head(y)?);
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
        if module.certain || self.eager || self.trying || self.slots.len() == self.trail.len() { return self.attempt_once(module, a, b, defer) }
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
        let rest = self.levels.fuel.saturating_sub(super::calls::TRIAL);
        self.levels.fuel -= rest;
        self.next_ask = self.next_ask.saturating_sub(rest);
        let result = self.attempt_once(module, a, b, defer);
        self.levels.fuel += rest;
        self.next_ask = self.next_ask.saturating_add(rest);
        result
    }

    /// The hole that keeps `x` from reducing.
    fn blocker(&mut self, module: &Module, x: ExprId, d: usize) -> Result<Option<MetaId>> {
        if let Some(m) = self.flex(x) { return Ok(Some(m)) }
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
        if on == x { return Ok(None) }
        self.blocker(module, on, d + 1)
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
                    if proof && self.unsolved(a)? + self.unsolved(b)? == 0 { continue }
                    let eq = &mut self.waiting[j];
                    let scope = std::mem::take(&mut eq.scope);
                    let scope = std::mem::replace(&mut self.scope, scope);
                    let before = (self.patient, self.proving);
                    (self.patient, self.proving) = (true, proof);
                    let result = self.compare(module, a, b, 0, true);
                    (self.patient, self.proving) = before;
                    self.waiting[j].scope = std::mem::replace(&mut self.scope, scope);
                    result?;
                }
            }
        }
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
        let mut result = self.compare(module, a, b, 0, defer);
        if result.is_ok() && !self.held { result = self.wake(module, mark.2); }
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
    // Two successors leave their predecessors to compare. Those come back to
    // the loop above, since a number can have thousands of them.
    fn compare_heads(&mut self, module: &Module, a: ExprId, b: ExprId, start: usize, d: usize, defer: bool) -> Result<Option<(ExprId, ExprId)>> {
        self.tick(d)?;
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
        if self.eager && !self.trying && self.agree_by_arguments(module, a, b, d, defer)? { return Ok(None) }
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
        let blockers = if self.trying || !self.patient || left.or(right).is_some() { [None; 2] } else {
            [self.blocker(module, a, d)?, self.blocker(module, b, d)?]
        };
        let blocked = blockers != [None; 2];
        if left.or(right).is_some() || blocked {
            ensure(!self.trying, super::calls::UNDECIDED)?;
            ensure(defer, "non-pattern")?;
            // Calls are easiest to compare as they were written.
            let (a, b) = (self.zonk(original.0)?, self.zonk(original.1)?);
            let equation = self.waiting.len();
            self.waiting.push(Equation {
                scope: self.scope.clone(),
                proof: self.proving,
                lhs: a,
                rhs: b,
                active: true,
            });
            // An argument can become a pattern variable before the head
            // itself is assigned, so watch the whole zonked equation. A
            // blocked one can only go on once what blocks it is known.
            let mut todo = vec![];
            for m in blockers.into_iter().flatten() { todo.push(self.put(Meta(m))?); }
            if !blocked { todo = vec![a, b]; }
            while let Some(x) = todo.pop() {
                self.tick(0)?;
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
            return Ok(None);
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
            (x, y) if x.tag() == y.tag() && x.children().len() != 0 => {
                for (a, b) in x.children().zip(y.children()) { self.compare(module, a, b, d + 1, defer)?; }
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
    Prefix(&'a [ExprId]),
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

