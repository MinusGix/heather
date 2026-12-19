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
        let original = self.get(x);
        let mut go = |y, c| self.walk(y, c, d + 1, op);
        let node = match original {
            Var(i) if i >= cut => match op {
                Op::Shift(n) => Var(i.checked_add(n).ok_or("index overflow")?),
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
                Op::Zonk if let Some(y) = self.slots[m.0 as usize].solution => {
                    return self.walk(y, 0, d + 1, op);
                }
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
        let zonk = matches!(op, Op::Zonk);
        let y = if zonk
            && let App(f, a) = node
            // Preserve source redexes. Contract lambdas exposed by solving.
            && let App(head, _) = original
            && !matches!(self.get(head), Lam(..))
            && let Lam(_, body) = self.get(f)
        {
            let r = self.walk(body, 0, d + 1, Op::Sub(a))?;
            self.walk(r, 0, d + 1, op)?
        } else if self.get(x) == node {
            x
        } else {
            self.put(node)?
        };
        if zonk {
            self.normal.resize(self.nodes.len(), None);
            self.normal[x.0 as usize] = Some(y);
        }
        Ok(y)
    }
    pub fn shift(&mut self, x: ExprId, n: u32) -> Result<ExprId> {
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
