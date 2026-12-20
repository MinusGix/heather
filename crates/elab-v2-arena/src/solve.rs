use super::{Module, Result, ensure};
use Node::*;
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct ExprId(u32);
impl ExprId {
    pub fn index(self) -> usize {
        self.0 as usize
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct MetaId(u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Node {
    Var(u32),
    Global(u32),
    Rec(u32, u32),
    Meta(MetaId),
    Sort(u32),
    Empty,
    Unit,
    Triv,
    Squash(ExprId),
    UnsquashEmpty(ExprId),
    MkSquash(ExprId, ExprId),
    ElimEmpty(ExprId, ExprId),
    J(ExprId, ExprId, ExprId),
    ElimSquash(ExprId, ExprId, ExprId),
    Nat,
    Zero,
    Lit(u64),
    Succ(ExprId),
    Pi(ExprId, ExprId),
    Lam(ExprId, ExprId),
    App(ExprId, ExprId),
    Id(ExprId, ExprId, ExprId),
    Refl(ExprId, ExprId),
    Elim(ExprId, ExprId, ExprId, ExprId),
}

impl Node {
    fn children(self) -> impl Iterator<Item = ExprId> {
        let (xs, n) = match self {
            Squash(x) | UnsquashEmpty(x) | Succ(x) => ([x; 4], 1),
            Pi(x, y) | Lam(x, y) | App(x, y) | MkSquash(x, y) | ElimEmpty(x, y) | Refl(x, y) => ([x, y, y, y], 2),
            J(x, y, z) | ElimSquash(x, y, z) | Id(x, y, z) => ([x, y, z, z], 3),
            Elim(x, y, z, w) => ([x, y, z, w], 4),
            Var(_) | Global(_) | Rec(..) | Meta(_) | Sort(_) | Empty | Unit | Triv | Nat | Zero | Lit(_) => {
                ([ExprId(0); 4], 0)
            }
        };
        xs.into_iter().take(n)
    }
}
struct Slot {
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
    slots: Vec<Slot>,
    trail: Vec<MetaId>,
    normal: Vec<Option<ExprId>>,
    stack: Vec<ExprId>,
    domains: Vec<ExprId>,
    pub levels: super::levels::Levels,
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
        self.normal.clear();
    }
    pub fn small(&self) -> bool {
        self.nodes.capacity() <= 1024 && self.watches.capacity() <= 1024
    }
    pub fn reset(&mut self) {
        self.rollback(Mark(0, 0, 0, Default::default(), Default::default()));
        self.nodes.reserve(16);
        // Canonical closed atoms share their zonk and export entries.
        self.nodes.extend([Nat, Sort(0)]);
        self.levels.reset();
    }
    pub fn solved_since(&self, mark: &Mark) -> bool {
        self.slots[mark.1..].iter().all(|s| s.solution.is_some())
    }
    pub fn finish(&self) -> Result<()> {
        self.levels.finish()?;
        ensure(
            self.waiting.len() == self.retired.len(),
            "blocked conversion",
        )?;
        ensure(self.slots.len() == self.trail.len(), "unsolved implicit")
    }
    pub fn meta_type(&self, m: MetaId) -> ExprId {
        self.slots[m.0 as usize].ty
    }
    pub fn get(&self, x: ExprId) -> Node {
        self.nodes[x.0 as usize]
    }
    #[inline]
    pub fn put(&mut self, node: Node) -> Result<ExprId> {
        match node {
            Nat => return Ok(ExprId(0)),
            Sort(0) => return Ok(ExprId(1)),
            _ => (),
        }
        let id = ExprId(
            self.nodes
                .len()
                .try_into()
                .map_err(|_| "expression overflow")?,
        );
        self.nodes.push(node);
        Ok(id)
    }
    pub fn tick(&mut self, d: usize) -> Result<()> {
        ensure(d < 96, "depth")?;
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

    // One traversal for shifting, substitution, pattern inversion and zonking.
    fn walk(&mut self, x: ExprId, cut: u32, d: usize, op: Op<'_>) -> Result<ExprId> {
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
                Op::Invert(xs) => Var(cut + xs.lookup(i - cut).ok_or("scope escape")?),
                Op::Abstract(vars) => Var(match vars.iter().rev().position(|&v| v == Some(i - cut)) {
                    Some(j) => cut + j as u32,
                    None => i.checked_add(vars.len() as u32).ok_or("index overflow")?,
                }),
                Op::Zonk => Var(i),
            },
            Pi(a, b) => Pi(go(a, cut)?, go(b, cut + 1)?),
            Lam(a, b) => Lam(go(a, cut)?, go(b, cut + 1)?),
            Squash(a) => Squash(go(a, cut)?),
            UnsquashEmpty(a) => UnsquashEmpty(go(a, cut)?),
            MkSquash(a, b) => MkSquash(go(a, cut)?, go(b, cut)?),
            ElimEmpty(a, b) => ElimEmpty(go(a, cut)?, go(b, cut)?),
            J(a, b, c) => J(go(a, cut)?, go(b, cut)?, go(c, cut)?),
            ElimSquash(a, b, c) => ElimSquash(go(a, cut)?, go(b, cut)?, go(c, cut)?),
            Succ(a) => Succ(go(a, cut)?),
            App(a, b) => App(go(a, cut)?, go(b, cut)?),
            Refl(a, b) => Refl(go(a, cut)?, go(b, cut)?),
            Id(a, b, c) => Id(go(a, cut)?, go(b, cut)?, go(c, cut)?),
            Elim(a, b, c, e) => Elim(go(a, cut)?, go(b, cut)?, go(c, cut)?, go(e, cut)?),
            n => n,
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
    // Abstract indices and the scrutinee simultaneously, respecting inner binders.
    pub fn abstract_vars(&mut self, body: ExprId, targets: &[ExprId]) -> Result<ExprId> {
        let vars: Vec<_> = targets.iter().map(|&t| match self.get(t) {
            Var(i) => Some(i),
            _ => None,
        }).collect();
        self.walk(body, 0, 0, Op::Abstract(&vars))
    }

    pub fn shift(&mut self, x: ExprId, n: u32) -> Result<ExprId> {
        if n == 0 || matches!(self.get(x), Nat | Sort(_) | Lit(_) | Zero | Global(_)) {
            return Ok(x);
        }
        self.walk(x, 0, 0, Op::Shift(n))
    }
    pub fn sub(&mut self, x: ExprId, a: ExprId) -> Result<ExprId> {
        match self.get(x) {
            Nat | Sort(_) | Lit(_) | Zero | Global(_) => Ok(x),
            Var(0) => Ok(a),
            _ => self.walk(x, 0, 0, Op::Sub(a)),
        }
    }
    pub fn zonk(&mut self, x: ExprId) -> Result<ExprId> {
        if self.trail.is_empty() || matches!(self.get(x), Var(_) | Nat | Sort(_) | Global(_) | Lit(_) | Zero) {
            return Ok(x);
        }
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
                return Err("meta arity");
            };
            domains.push(a);
            ty = b;
        }
        let mut body = self.walk(rhs, 0, 0, Op::Invert(&vars))?;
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
    fn occurs(&mut self, m: MetaId, x: ExprId) -> Result<()> {
        if matches!(
            self.get(x),
            Nat | Sort(_) | Var(_) | Global(_) | Lit(_) | Zero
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
                        self.compare(module, a, b, 0, true)?;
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
    fn compare(&mut self, module: &Module, a: ExprId, b: ExprId, d: usize, defer: bool) -> Result<()> {
        self.tick(d)?;
        if self.get(a) == self.get(b) {
            return Ok(());
        }
        let a = self.whnf(module, a, d)?;
        let b = self.whnf(module, b, d)?;
        let pair = (self.get(a), self.get(b));
        if pair.0 == pair.1 {
            return Ok(());
        }
        let left = self.flex(a);
        let right = self.flex(b);
        if left.is_some() && left == right {
            // Different spines can coincide after the head ignores an argument.
            if self.same(a, b)? {
                return Ok(());
            }
        } else if (left.is_some() && self.assign(module, a, b)?)
            || (right.is_some() && self.assign(module, b, a)?)
        {
            return Ok(());
        }
        if left.or(right).is_some() {
            ensure(defer, "non-pattern")?;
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
            return Ok(());
        }
        let mut eq = |x, y| self.compare(module, x, y, d + 1, defer);
        match pair {
            (Sort(l), Sort(r)) => self.levels.unify(l, r),
            (Succ(x), Lit(i)) | (Lit(i), Succ(x)) if i > 0 => {
                let y = self.put(Lit(i - 1))?;
                self.compare(module, x, y, d + 1, defer)
            }
            (Pi(a, b), Pi(x, y))
            | (Lam(a, b), Lam(x, y))
            | (App(a, b), App(x, y))
            | (MkSquash(a, b), MkSquash(x, y))
            | (ElimEmpty(a, b), ElimEmpty(x, y))
            | (Refl(a, b), Refl(x, y)) => {
                eq(a, x)?;
                eq(b, y)
            }
            (Elim(a, b, c, e), Elim(w, x, y, z)) => {
                eq(a, w)?;
                eq(b, x)?;
                eq(c, y)?;
                eq(e, z)
            }
            (Squash(a), Squash(x))
            | (UnsquashEmpty(a), UnsquashEmpty(x))
            | (Succ(a), Succ(x)) => eq(a, x),
            (J(a, b, c), J(x, y, z))
            | (ElimSquash(a, b, c), ElimSquash(x, y, z))
            | (Id(a, b, c), Id(x, y, z)) => {
                eq(a, x)?;
                eq(b, y)?;
                eq(c, z)
            }
            (Zero, Lit(0)) | (Lit(0), Zero) => Ok(()),
            _ => Err("type mismatch"),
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
        assert_eq!(a.unify(fx, zero), Err("occurs check"));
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
        assert_eq!(a.finish(), Err("blocked conversion"));
        let identity = a.put(Lam(sort, x))?;
        assert_eq!(a.unify(f, identity), Err("type mismatch"));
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
        assert_eq!(a.finish(), Err("blocked conversion"));
        let mark = a.mark();
        a.unify(f, right)?;
        a.finish()?;
        a.rollback(mark);
        assert_eq!(a.unify(f, wrong), Err("type mismatch"));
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
        let endo = a.put(Global(0))?;
        let ty = a.put(Pi(nat, endo))?;
        let f = a.fresh(&[], ty)?;
        let x = a.put(Var(1))?;
        let y = a.put(Var(0))?;
        let fx = a.put(App(f, x))?;
        let fxy = a.put(App(fx, y))?;
        let lhs = a.put(Id(nat, fxy, x))?;
        let rhs = a.put(Id(nat, y, y))?;
        let before = a.nodes.len();
        assert_eq!(a.attempt(&module, lhs, rhs, false), Err("type mismatch"));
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
        assert_eq!(a.assign(&module, spine, v), Err("fuel"));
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
        assert_eq!(a.unify(m, bad), Err("occurs check"));
        let v = a.put(Var(0))?;
        assert_eq!(a.unify(m, v), Err("scope escape"));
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
        let f = a.put(Global(0))?;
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
