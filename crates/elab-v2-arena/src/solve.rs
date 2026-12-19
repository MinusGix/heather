use super::{Result, ensure};
use Node::*;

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
    Rec(u32),
    Meta(MetaId),
    Sort(u64),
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

struct Slot {
    ty: ExprId,
    solution: Option<ExprId>,
}
#[derive(Default)]
pub(super) struct Arena {
    nodes: Vec<Node>,
    slots: Vec<Slot>,
    trail: Vec<MetaId>,
    normal: Vec<Option<ExprId>>,
    fuel: usize,
}

pub(super) struct Mark(usize, usize, usize);

impl Arena {
    pub fn mark(&self) -> Mark {
        Mark(self.nodes.len(), self.slots.len(), self.trail.len())
    }
    pub fn rollback(&mut self, Mark(n, s, t): Mark) {
        for id in self.trail.drain(t..).rev() {
            self.slots[id.0 as usize].solution = None;
        }
        self.slots.truncate(s);
        self.nodes.truncate(n);
        self.normal.clear();
    }
    pub fn reset(&mut self) {
        self.rollback(Mark(0, 0, 0));
        self.fuel = 1_000_000;
    }
    pub fn solved_since(&self, mark: &Mark) -> bool {
        self.slots[mark.1..].iter().all(|s| s.solution.is_some())
    }
    pub fn finish(&self) -> Result<()> {
        ensure(self.slots.len() == self.trail.len(), "unsolved implicit")
    }
    pub fn get(&self, x: ExprId) -> Node {
        self.nodes[x.0 as usize]
    }
    pub fn put(&mut self, node: Node) -> Result<ExprId> {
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
        self.fuel = self.fuel.checked_sub(1).ok_or("fuel")?;
        Ok(())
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
        self.slots.push(Slot { ty, solution: None });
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
                Op::Invert(_, xs) => Var(cut
                    + xs.iter()
                        .position(|&j| j == i - cut)
                        .ok_or("scope escape")? as u32),
                Op::Zonk => Var(i),
            },
            Meta(m) => match op {
                Op::Invert(id, _) if id == m => return Err("occurs check"),
                _ => Meta(m),
            },
            Pi(a, b) => Pi(go(a, cut)?, go(b, cut + 1)?),
            Lam(a, b) => Lam(go(a, cut)?, go(b, cut + 1)?),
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
    fn spine(&mut self, mut x: ExprId, d: usize) -> Result<ExprId> {
        let mut stack = vec![];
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
            stack.push(x);
            x = next;
        };
        self.remember(x, y);
        while let Some(id) = stack.pop() {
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
    pub fn shift(&mut self, x: ExprId, n: u32) -> Result<ExprId> {
        if n == 0 {
            return Ok(x);
        }
        self.walk(x, 0, 0, Op::Shift(n))
    }
    pub fn sub(&mut self, x: ExprId, a: ExprId) -> Result<ExprId> {
        self.walk(x, 0, 0, Op::Sub(a))
    }
    pub fn zonk(&mut self, x: ExprId) -> Result<ExprId> {
        self.walk(x, 0, 0, Op::Zonk)
    }

    fn assign(&mut self, mut x: ExprId, rhs: ExprId) -> Result<bool> {
        let mut vars = vec![];
        while let App(f, a) = self.get(x) {
            let Var(i) = self.get(a) else {
                return Ok(false);
            };
            if vars.contains(&i) {
                return Ok(false);
            }
            vars.push(i);
            x = f;
        }
        let Meta(m) = self.get(x) else {
            return Ok(false);
        };
        let mut ty = self.slots[m.0 as usize].ty;
        let mut domains = vec![];
        for _ in &vars {
            let t = self.zonk(ty)?;
            let Pi(a, b) = self.get(t) else {
                return Err("meta arity");
            };
            domains.push(a);
            ty = b;
        }
        let mut body = self.walk(rhs, 0, 0, Op::Invert(m, &vars))?;
        for a in domains.into_iter().rev() {
            body = self.put(Lam(a, body))?;
        }
        self.slots[m.0 as usize].solution = Some(body);
        self.trail.push(m);
        self.normal.clear();
        Ok(true)
    }
    pub fn unify(&mut self, a: ExprId, b: ExprId) -> Result<()> {
        let mark = self.mark();
        let result = self.compare(a, b, 0);
        if result.is_err() {
            self.rollback(mark)
        }
        result
    }
    fn compare(&mut self, a: ExprId, b: ExprId, d: usize) -> Result<()> {
        self.tick(d)?;
        let a = self.zonk(a)?;
        let b = self.zonk(b)?;
        let pair = (self.get(a), self.get(b));
        if pair.0 == pair.1 || self.assign(a, b)? || self.assign(b, a)? {
            return Ok(());
        }
        let mut eq = |x, y| self.compare(x, y, d + 1);
        match pair {
            (Pi(a, b), Pi(x, y))
            | (Lam(a, b), Lam(x, y))
            | (App(a, b), App(x, y))
            | (Refl(a, b), Refl(x, y)) => {
                eq(a, x)?;
                eq(b, y)
            }
            (Succ(a), Succ(x)) => eq(a, x),
            (Id(a, b, c), Id(x, y, z)) => {
                eq(a, x)?;
                eq(b, y)?;
                eq(c, z)
            }
            (Zero, Lit(0)) | (Lit(0), Zero) => Ok(()),
            _ => Err("type mismatch"),
        }
    }
}

#[derive(Clone, Copy)]
enum Op<'a> {
    Shift(u32),
    Sub(ExprId),
    Invert(MetaId, &'a [u32]),
    Zonk,
}

#[cfg(test)]
mod tests {
    use super::*;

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
        let before = a.fuel;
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
        Ok((before - a.fuel, a.nodes.len() + a.normal.len()))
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
        a.fuel = 1000;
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
