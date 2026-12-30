//! Proofs in bars. Any two proofs of `∥P∥` are the same, and so are any two of
//! `¬P`: the kernel has this as a rule for every type with at most one value.
//! So two terms can be equal though each has a proof of its own inside, such as
//! that of `i < n` in an entry of a matrix.
use super::*;
use super::condition::BOOL;

/// What the type of a declaration says about proofs in bars.
#[derive(Clone, Copy, Default)]
pub(super) struct Bars {
    /// Which of the first 64 arguments is such a proof.
    takes: u64,
    /// Whether the declaration is one, given the arguments that it takes.
    proves: bool,
}

/// The same for each declaration that was asked about.
#[derive(Clone, Default)]
pub(super) struct Known(std::cell::RefCell<Vec<Option<Bars>>>);

fn first(node: &k1_arena::Node) -> k1_arena::ExprId { node.children().next().expect("a node with parts") }
fn second(node: &k1_arena::Node) -> k1_arena::ExprId { node.children().nth(1).expect("a node with two parts") }

impl Module {
    pub(super) fn bars(&self, id: u32) -> Bars {
        let at = id as usize;
        if let Some(&Some(known)) = self.bars.0.borrow().get(at) { return known }
        let found = self.read_bars(id).unwrap_or_default();
        let mut all = self.bars.0.borrow_mut();
        if all.len() <= at { all.resize(at + 1, None); }
        all[at] = Some(found);
        found
    }

    /// Whether argument number `i` of a declaration is a proof in bars.
    fn takes_bars(&self, id: u32, i: usize) -> bool { i < 64 && self.bars(id).takes >> i & 1 == 1 }

    fn read_bars(&self, id: u32) -> Option<Bars> {
        use k1_arena::Tag;
        let mut ty = self.db.borrow().decl_type(id).ok()?;
        let mut takes = 0;
        for i in 0.. {
            let node = self.db.borrow().view(ty)?;
            if node.tag != Tag::Pi { break }
            if i < 64 && self.has_one_value(first(&node)) { takes |= 1 << i; }
            ty = second(&node);
        }
        Some(Bars { takes, proves: self.has_one_value(ty) })
    }

    /// Whether a type has at most one value, as far as its form shows. The
    /// names of types count as what they stand for.
    fn has_one_value(&self, mut ty: k1_arena::ExprId) -> bool {
        use k1_arena::Tag;
        loop {
            let Some(node) = self.db.borrow().view(ty) else { return false };
            ty = match node.tag {
                Tag::Squash | Tag::SEq | Tag::SEmpty | Tag::Empty | Tag::Unit => return true,
                // Functions are equal if their values are.
                Tag::Pi | Tag::Lam => second(&node),
                Tag::App => first(&node),
                Tag::Const => match self.definitions.get(node.operands[0] as usize) {
                    Some(&Some(body)) => body,
                    _ => return false,
                },
                _ => return false,
            }
        }
    }
}

impl Arena {
    /// The same for a type here.
    pub(super) fn one_value(&self, module: &Module, mut ty: E) -> bool {
        loop {
            ty = match self.get(ty) {
                Squash(_) | SEq(..) | SEmpty(_) | Empty(_) | Unit(_) => return true,
                Pi(_, b) | Lam(_, b) => b,
                App(f, _) => f,
                Meta(_) => { let to = self.solved(ty); if to == ty { return false } to }
                Global(id, _) => return matches!(module.definitions.get(id as usize), Some(&Some(body)) if module.has_one_value(body)),
                _ => return false,
            }
        }
    }

    /// Whether `x` is seen to be a proof in bars. A variable is one if
    /// [Arena::scope] says so.
    pub(super) fn in_bars(&self, module: &Module, x: E) -> bool {
        let (mut x, mut inside) = (self.solved(x), 0);
        loop {
            x = match self.get(x) {
                MkSquash(..) | ElimSquash(..) | UnsquashEmpty(_) | SRefl(..) => return true,
                Global(id, _) | Rec(id, _) => return module.bars(id).proves,
                Var(i) => return i >= inside && self.scope.len().checked_sub((i - inside) as usize + 1)
                    .is_some_and(|at| self.one_value(module, self.scope[at])),
                App(f, _) => self.solved(f),
                Lam(_, body) => { inside += 1; self.solved(body) }
                _ => return false,
            }
        }
    }

    /// Compare the arguments number `i` of two calls of `head`.
    pub(super) fn compare_argument(&mut self, module: &Module, head: solve::Node, i: usize, (x, y): (E, E), d: usize, defer: bool) -> Result<()> {
        let barred = !self.within_bars && matches!(head, Global(id, _) | Rec(id, _) if module.takes_bars(id, i));
        if barred && !self.alike(x, y)? { self.compare_proofs(module, x, y, d, defer) } else { self.compare(module, x, y, d + 1, defer) }
    }

    /// Two proofs in bars of the same thing. They are equal. If one has holes
    /// or open universes, the other can still tell what they are.
    pub(super) fn compare_proofs(&mut self, module: &Module, a: E, b: E, d: usize, defer: bool) -> Result<()> {
        let holes = self.unsolved(a)? + self.unsolved(b)?;
        if holes == 0 && self.knows_levels(a)? && self.knows_levels(b)? { return Ok(()) }
        let outer = std::mem::replace(&mut self.within_bars, true);
        let mark = self.mark();
        let result = self.compare(module, a, b, d + 1, defer);
        self.within_bars = outer;
        match result {
            Err(e) if e.is_resource_error() => Err(e),
            // Something else has to fill them. If only a universe is open and the proofs
            // differ, the other one says nothing about it.
            Err(e) if self.trying && (holes != 0 || e.message == calls::UNDECIDED) => Err(calls::UNDECIDED.into()),
            Err(_) => { self.rollback(mark); Ok(()) }
            Ok(()) => Ok(()),
        }
    }
}

/// For each call that takes a proof in bars, the first one that it was seen
/// with. A tactic that looks for equal terms then sees only that one.
#[derive(Default)]
pub(super) struct First {
    /// How long the context is that the entries are about.
    base: usize,
    /// For the context, then for each binder around the current place: the calls
    /// up to the proof, and the proof. Both are at the binder that they mention.
    levels: Vec<Level>,
    /// The number that the next binder gets.
    next: usize,
    levels_gen: u64,
    done: heather_k1::hash::HashMap<(E, usize), E>,
}
#[derive(Default)]
struct Level { id: usize, ty: Option<E>, found: heather_k1::hash::HashMap<E, E> }

impl Elab<'_, '_> {
    /// Run a tactic on a goal and hypotheses in which `f(i, p)` and `f(i, q)`
    /// are one term, for proofs `p` and `q` in bars, and so are `(x: T)` and `x`.
    /// The kernel sees no difference.
    pub(super) fn with_first_proofs<T>(&mut self, goal: E, run: impl FnOnce(&mut Self, E) -> Result<T>) -> Result<T> {
        if self.first.is_some() { return run(self, goal) }
        self.first = Some(First {
            base: self.ctx.len(),
            levels: vec![Level::default()],
            levels_gen: self.a.levels.generation(),
            ..First::default()
        });
        let types: Vec<E> = self.ctx.iter().map(|&(_, ty)| ty).collect();
        let lets: Vec<E> = self.lets.iter().map(|l| l.3).collect();
        let result = self.put_first_proofs(goal).and_then(|goal| run(self, goal));
        // The tactic leaves the context as it was.
        for ((_, ty), old) in self.ctx.iter_mut().zip(types) { *ty = old; }
        for (l, old) in self.lets.iter_mut().zip(lets) { l.3 = old; }
        self.first = None;
        result
    }

    fn put_first_proofs(&mut self, goal: E) -> Result<E> {
        let goal = self.first_proofs(goal)?;
        let n = self.ctx.len();
        for i in 0..n {
            let ty = self.first_proofs_at(self.ctx[i].1, i)?;
            self.ctx[i].1 = ty;
        }
        for i in 0..self.lets.len() {
            let (_, depth, _, ty) = self.lets[i];
            self.lets[i].3 = self.first_proofs_at(ty, depth)?;
        }
        Ok(goal)
    }

    /// A term of the context with the proofs that were seen first.
    pub(super) fn first_proofs(&mut self, x: E) -> Result<E> { self.first_proofs_at(x, self.ctx.len()) }

    /// The same in the first `depth` entries of the context.
    pub(super) fn first_proofs_at(&mut self, x: E, depth: usize) -> Result<E> {
        let Some(mut first) = self.first.take() else { return Ok(x) };
        let level_gen = self.a.levels.generation();
        if first.levels_gen != level_gen {
            first.done.clear();
            first.levels_gen = level_gen;
        }
        let result = (|| {
            let x = self.a.zonk(x)?;
            // What a tactic adds to the context is like a binder.
            for &(_, ty) in self.ctx.iter().take(depth).skip(first.base) { first.enter(Some(ty)); }
            let by = first.base.saturating_sub(depth) as u32;
            let there = self.a.shift(x, by)?;
            let y = self.with_first(there, &mut first)?;
            first.levels.truncate(1);
            if y == there { return Ok(x) }
            if by == 0 { return Ok(y) }
            // A proof can be about a later entry.
            Ok(if self.a.lowest(y) < by { x } else { self.a.lower(y, by)? })
        })();
        first.levels.truncate(1);
        self.first = Some(first);
        result
    }

    fn with_first(&mut self, x: E, first: &mut First) -> Result<E> {
        self.a.tick(0)?;
        let node = self.a.get(x);
        if node.children().len() == 0 {
            return match node {
                Global(id, ls) if ls != 0 => {
                    let cs = self.a.levels.canonical_args(ls)?;
                    if cs == ls { Ok(x) } else { self.a.put(Global(id, cs)) }
                }
                Rec(id, ls) if ls != 0 => {
                    let cs = self.a.levels.canonical_args(ls)?;
                    if cs == ls { Ok(x) } else { self.a.put(Rec(id, cs)) }
                }
                Sort(l) | Unit(l) | Triv(l) | Empty(l) | SEmpty(l) => {
                    let c = self.a.levels.canonical(l)?;
                    if c == l { Ok(x) } else {
                        self.a.put(match node {
                            Sort(_) => Sort(c),
                            Unit(_) => Unit(c),
                            Triv(_) => Triv(c),
                            Empty(_) => Empty(c),
                            SEmpty(_) => SEmpty(c),
                            _ => unreachable!(),
                        })
                    }
                }
                _ => Ok(x),
            }
        }
        let key = (x, first.levels.last().expect("the context").id);
        if let Some(&y) = first.done.get(&key) { return Ok(y) }
        let y = match node {
            // `(p: T)`. A fact about `p` is about this, too.
            App(f, p) if matches!(self.a.get(f), Lam(_, b) if self.a.get(b) == Var(0)) => self.with_first(p, first)?,
            App(f, p) => {
                let g = self.with_first(f, first)?;
                let q = if self.takes_bars(g, first) { self.first_proof(g, p, first)? } else { self.with_first(p, first)? };
                if (f, p) == (g, q) { x } else { self.a.put(App(g, q))? }
            }
            Pi(a, b) | Lam(a, b) | Sigma(a, b) => {
                let c = self.with_first(a, first)?;
                first.enter(Some(c));
                let e = self.with_first(b, first);
                first.levels.pop();
                let e = e?;
                if (a, b) == (c, e) { x } else {
                    self.a.put(match node { Pi(..) => Pi(c, e), Lam(..) => Lam(c, e), _ => Sigma(c, e) })?
                }
            }
            node => {
                let new = node.map(|y, binds| {
                    debug_assert_eq!(binds, 0);
                    self.with_first(y, first)
                })?;
                if new == node { x } else { self.a.put(new)? }
            }
        };
        first.done.insert(key, y);
        Ok(y)
    }

    /// A call under a binder may depend on that binder only through a proof
    /// in bars. Use the rule's proof for the same call in the goal. Then the
    /// call is visible even to a rule from outside the binder.
    pub(super) fn proofs_of_rule(&mut self, from: E, goal: E) -> Result<(E, E)> {
        let mut first = First { base: self.ctx.len(), levels: vec![Level::default()], ..First::default() };
        let aligned = self.with_first(from, &mut first)?;
        if first.levels[0].found.is_empty() { return Ok((from, goal)) }
        Ok((aligned, self.with_first(goal, &mut first)?))
    }

    /// The proof that `f` was seen with first, or `p`.
    fn first_proof(&mut self, f: E, p: E, first: &mut First) -> Result<E> {
        let inside = first.levels.len() as u32 - 1;
        let low = self.a.lowest(f).min(inside);
        let at = (inside - low) as usize;
        let call = self.a.lower(f, low)?;
        if let Some(&known) = first.levels[at].found.get(&call) { return self.a.shift(known, low) }
        if self.a.unsolved(p)? != 0 || self.a.lowest(p) < low { return Ok(p) }
        let own = self.a.lower(p, low)?;
        first.levels[at].found.insert(call, own);
        Ok(p)
    }

    /// Whether the next argument of `f` is a proof in bars.
    fn takes_bars(&self, f: E, first: &First) -> bool {
        let (mut head, mut n) = (f, 0);
        while let App(f, _) = self.a.get(head) { (head, n) = (f, n + 1) }
        match self.a.get(head) {
            Global(id, _) | Rec(id, _) => self.module.takes_bars(id, n),
            Var(i) => {
                let inside = first.levels.len() - 1;
                let ty = if (i as usize) < inside { first.levels[inside - i as usize].ty }
                    else { (first.base + inside).checked_sub(i as usize + 1).map(|at| self.ctx[at].1) };
                ty.is_some_and(|ty| self.a.type_takes_bars(self.module, ty, n))
            }
            _ => false,
        }
    }
}

impl First {
    fn enter(&mut self, ty: Option<E>) {
        self.next += 1;
        self.levels.push(Level { id: self.next, ty, found: Default::default() });
    }
}

impl Arena {
    /// The innermost variable that a term may mention.
    fn lowest(&self, x: E) -> u32 { self.free_bits(x).trailing_zeros() }

    /// A term that mentions none of the innermost `by` variables, without them.
    fn lower(&mut self, x: E, by: u32) -> Result<E> {
        if by == 0 || self.is_closed(x) { return Ok(x) }
        let zero = self.put(Zero)?;
        self.instantiate(x, &vec![zero; by as usize])
    }

    /// Whether the next argument of `f` is a proof in bars, for a call of a
    /// declaration or of an unsolved variable.
    pub(super) fn call_takes_bars(&self, module: &Module, f: E) -> bool {
        let (mut head, mut n) = (self.solved(f), 0);
        while let App(f, _) = self.get(head) { (head, n) = (self.solved(f), n + 1) }
        match self.get(head) {
            Global(id, _) | Rec(id, _) => module.takes_bars(id, n),
            Meta(m) => self.type_takes_bars(module, self.meta_type(m), n),
            _ => false,
        }
    }

    fn type_takes_bars(&self, module: &Module, ty: E, n: usize) -> bool {
        let mut ty = self.solved(ty);
        for _ in 0..n { let Pi(_, b) = self.get(ty) else { return false }; ty = self.solved(b); }
        matches!(self.get(ty), Pi(a, _) if self.one_value(module, a))
    }
}

/// These prove a claim and leave nothing over, so they can prove it without its bars.
const CLOSERS: &[&str] = &["omega", "ground", "ring", "field", "linarith", "positivity", "decide", "bv_decide", "compute"];

/// Between `P` and `∥P∥`.
impl Elab<'_, '_> {
    /// `x: from` as a proof of `to`, if one of the two is the other in bars. To
    /// get out of them, the claim needs a test.
    pub(super) fn across_bars(&mut self, (x, from): (E, E), to: E, d: usize) -> Result<Option<E>> {
        let (from, to) = (self.a.zonk(from)?, self.a.zonk(to)?);
        let [a, b] = [from, to].map(|ty| self.a.whnf(self.module, ty, d));
        match (self.a.get(a?), self.a.get(b?)) {
            (Squash(_), Squash(_)) => Ok(None),
            (_, Squash(claim)) if self.tried(|el| el.equate(from, claim))?.is_ok() =>
                self.a.put(MkSquash(claim, x)).map(Some),
            (Squash(claim), _) if self.tried(|el| el.equate(claim, to))?.is_ok() =>
                Ok(self.recover(x, claim, d)?.map(|r| r.0)),
            _ => Ok(None),
        }
    }

    /// `x.field` for `x: ∥claim∥`. What was in bars stays in them, so that
    /// `h.left` is a proof of `∥P∥` if `h` is one of `∥P ∧ Q∥`.
    pub(super) fn field_in_bars(&mut self, x: E, claim: E, field: &str, d: usize) -> Result<Option<(E, E)>> {
        let ty = self.a.whnf(self.module, claim, d)?;
        let (inner, over) = (self.a.put(Var(0))?, self.a.shift(ty, 1)?);
        let has = |f: &Family| f.projections.iter().any(|p| p == field);
        let (inner, over) = match self.a.head_of(over) {
            Global(id, _) if self.module.families.get(&id).is_some_and(has) => (inner, over),
            Global(id, _) if self.module.families.contains_key(&id) => match self.a.inherited(self.module, inner, over, |_, f| has(f))? {
                Some(parent) => parent,
                None => return Ok(None),
            },
            _ => return Ok(None),
        };
        let (mut part, mut of) = self.project(inner, over, field)?;
        of = self.a.beta(of)?;
        if self.a.mentions(of, 0, d)? {
            return Err(tactics::err(format!("the type of `{field}` mentions the value that is in bars, so it can't be taken out of them alone")))
        }
        match self.a.get(of) {
            Squash(claim) => of = claim,
            _ => part = self.a.put(MkSquash(of, part))?,
        }
        let barred = self.a.put(Squash(claim))?;
        let (motive, step) = (self.a.put(Lam(barred, of))?, self.a.put(Lam(claim, part))?);
        let of = self.a.sub(of, x)?;
        Ok(Some((self.a.put(ElimSquash(motive, step, x))?, self.a.put(Squash(of))?)))
    }

    /// Run a tactic for the claim itself where the goal has it in bars, and with
    /// the claims in scope that a test gets out of theirs.
    pub(super) fn without_bars(&mut self, name: &str, goal: E, d: usize, run: impl Fn(&mut Self, E) -> Result<E>) -> Result<E> {
        if !CLOSERS.contains(&name) { return run(self, goal) }
        let facts = self.recovered(d)?;
        let shown = self.a.whnf(self.module, goal, d)?;
        if let Squash(claim) = self.a.get(shown) {
            let by = facts.len() as u32;
            let inner = self.a.shift(claim, by)?;
            let proof = self.assuming(&facts, None, |el| run(el, inner))?;
            return self.a.put(MkSquash(claim, proof))
        }
        if facts.is_empty() { return run(self, goal) }
        let goal = self.a.shift(goal, facts.len() as u32)?;
        self.assuming(&facts, None, |el| run(el, goal))
    }

    /// The claims in scope that are in bars and have a test, without them.
    fn recovered(&mut self, d: usize) -> Result<Vec<(E, E)>> {
        let mut facts = vec![];
        let n = self.ctx.len();
        let mut found = vec![];
        for i in 0..n {
            let ty = self.a.solved(self.ctx[i].1);
            if !matches!(self.a.get(ty), Squash(_)) { continue }
            let by = (n - i) as u32;
            found.push((self.a.put(Var(by - 1))?, self.a.shift(ty, by)?));
        }
        for i in 0..self.lets.len() {
            let (Some(name), depth, x, ty) = self.lets[i] else { continue };
            let ty = self.a.solved(ty);
            if !matches!(self.a.get(ty), Squash(_)) || self.visible(name) != Some(i) { continue }
            let by = (n - depth) as u32;
            found.push((self.a.shift(x, by)?, self.a.shift(ty, by)?));
        }
        for (x, ty) in found {
            let Squash(claim) = self.a.get(ty) else { continue };
            if let Some(fact) = self.recover(x, claim, d)? { facts.push(fact); }
        }
        Ok(facts)
    }

    /// A proof of `claim` from one with bars, if `claim` has a test.
    pub(super) fn recover(&mut self, x: E, claim: E, d: usize) -> Result<Option<(E, E)>> {
        let claim = self.a.zonk(claim)?;
        let ty = self.a.put(Squash(claim))?;
        if self.a.unsolved(claim)? != 0 || !self.is_claim(claim, d)? || self.module.library(BOOL, "Squash::recover").is_none() { return Ok(None) }
        self.tried(|el| {
            let level = el.carrier_level(claim, d)?;
            let sort = el.a.put(Sort(level))?;
            let test = el.tested(claim, sort, d)?;
            let claim = el.claim(&test)?;
            let decision = el.decided(claim)?;
            Ok((el.known_call(BOOL, "Squash::recover", &[decision, (x, ty)])?.0, claim.0))
        }).map(Result::ok)
    }
}
