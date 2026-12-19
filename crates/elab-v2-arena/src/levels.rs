//! Declaration-local level expressions. K1's sorted offsets represent holes
//! here. Only closed constants cross the kernel boundary.
use super::*;
use k::LevelExpr as L;

#[derive(Default)]
pub(super) struct Levels {
    exprs: Vec<L>,
    slots: Vec<(Option<SymId>, Option<L>)>,
    trail: Vec<u16>,
}
pub(super) type Mark = (usize, usize, usize);
impl Levels {
    pub fn reset(&mut self) {
        self.exprs.extend([L::zero(), L::constant(1)]);
    }
    pub fn mark(&self) -> Mark {
        (self.exprs.len(), self.slots.len(), self.trail.len())
    }
    pub fn rollback(&mut self, (n, s, t): Mark) {
        for m in self.trail.drain(t..) {
            self.slots[m as usize].1 = None
        }
        self.slots.truncate(s);
        self.exprs.truncate(n);
    }
    pub fn finish(&self) -> Result<()> {
        ensure(self.slots.len() == self.trail.len(), "unsolved universe")
    }
    pub fn put(&mut self, l: L) -> Result<u32> {
        if l.const_only() && l.floor() < 2 {
            return Ok(l.floor() as u32);
        }
        let i = self.exprs.len().try_into().map_err(|_| "level overflow")?;
        self.exprs.push(l);
        Ok(i)
    }
    fn fresh(&mut self, name: Option<SymId>) -> Result<u32> {
        let i = if name.is_some()
            && let Some(i) = self.slots.iter().position(|x| x.0 == name)
        {
            i
        } else {
            self.slots.push((name, None));
            self.slots.len() - 1
        };
        self.put(L::param(i.try_into().map_err(|_| "too many universes")?))
    }
    pub fn max(&mut self, a: u32, b: u32) -> Result<u32> {
        if a == b || b == 0 {
            return Ok(a);
        }
        if a == 0 {
            return Ok(b);
        }
        self.put(self.exprs[a as usize].max(&self.exprs[b as usize]))
    }
    pub fn add(&mut self, a: u32, k: u64) -> Result<u32> {
        self.put(
            self.exprs[a as usize]
                .add(k)
                .map_err(|_| "level overflow")?,
        )
    }
    fn resolve(&self, a: u32) -> Result<L> {
        let mut l = self.exprs[a as usize].clone();
        // Assignments only mention holes still open at assignment time.
        for &m in &self.trail {
            if !l.offsets().iter().any(|x| x.0 == m) {
                continue;
            }
            let mut out = L::constant(l.floor());
            for &(p, k) in l.offsets() {
                let base = if p == m {
                    self.slots[p as usize].1.clone().unwrap()
                } else {
                    L::param(p)
                };
                out = out.max(&base.add(k).map_err(|_| "level overflow")?);
            }
            l = out;
        }
        Ok(l)
    }
    pub fn closed(&self, a: u32) -> Result<L> {
        let l = self.resolve(a)?;
        ensure(l.const_only(), "unsolved universe")?;
        Ok(l)
    }
    pub fn unify(&mut self, a: u32, b: u32) -> Result<()> {
        let (a, b) = (self.resolve(a)?, self.resolve(b)?);
        if a == b {
            return Ok(());
        }
        for (lhs, rhs) in [(&a, &b), (&b, &a)] {
            let &[(m, k)] = lhs.offsets() else { continue };
            if lhs.floor() != k || rhs.floor() < k || rhs.offsets().iter().any(|x| x.1 < k) {
                continue;
            }
            ensure(!rhs.offsets().iter().any(|x| x.0 == m), "universe cycle")?;
            let mut value = L::constant(rhs.floor() - k);
            for &(p, j) in rhs.offsets() {
                value = value.max(&L::param(p).add(j - k).map_err(|_| "level overflow")?);
            }
            self.slots[m as usize].1 = Some(value);
            self.trail.push(m);
            return Ok(());
        }
        Err("universe mismatch")
    }
}
impl Elab<'_, '_> {
    pub(super) fn level(&mut self, i: Index, d: usize) -> Result<u32> {
        self.a.tick(d)?;
        let number = |x: Index| match self.ast[x].kind {
            X::Nat(n) => self.ast[n].parse().map_err(|_| "bad universe"),
            _ => Err("expected level offset"),
        };
        match &self.ast[i].kind {
            X::Hole(name) => self.a.levels.fresh(name.as_ref().map(|n| n.kind)),
            X::Nat(_) => self.a.levels.put(L::constant(number(i)?)),
            X::Group(x) => self.level(*x, d + 1),
            X::Binary(Binary::Add, x, y) => {
                let l = self.level(*x, d + 1)?;
                self.a.levels.add(l, number(*y)?)
            }
            X::Call(f, args) if self.name(*f) == Some("max") && args.len() == 2 => {
                let x = self.level(args[0].kind.value, d + 1)?;
                let y = self.level(args[1].kind.value, d + 1)?;
                self.a.levels.max(x, y)
            }
            _ => Err("unsupported level"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_offsets_indirect_cycle_and_rollback() -> Result<()> {
        let mut l = Levels::default();
        l.reset();
        let u = l.fresh(None)?;
        let v = l.fresh(None)?;
        let u1 = l.add(u, 1)?;
        let u2 = l.add(u1, 1)?;
        let combined = l.max(u1, u2)?;
        assert_eq!(l.resolve(combined)?.offsets(), &[(0, 2)]);
        let mark = l.mark();
        l.unify(v, u1)?;
        assert_eq!(l.unify(u, v), Err("universe cycle"));
        l.rollback(mark);
        l.unify(u, 1)?;
        l.unify(v, combined)?;
        assert_eq!(l.closed(v)?, L::constant(3));
        l.finish()
    }
}
