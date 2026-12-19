//! Declaration-local level expressions. K1's sorted offsets represent holes
//! here. Only closed constants cross the kernel boundary.
use super::*;
use k::LevelExpr as L;

#[derive(Default)]
pub(super) struct Levels {
    exprs: Vec<L>,
    slots: Vec<Slot>,
    names: HashMap<SymId, u16>,
    generation: u64,
    pending: Vec<(u32, u32)>,
    // Shared declaration budget, including term traversal in Arena::tick.
    pub fuel: usize,
    trail: Vec<u16>,
}
struct Slot {
    name: Option<SymId>,
    value: Option<L>,
    cache: Option<(u64, L)>,
}
pub(super) type Mark = (usize, usize, usize, usize);
impl Levels {
    pub fn reset(&mut self) {
        self.fuel = 1_000_000;
        self.exprs.extend([L::zero(), L::constant(1)]);
    }
    pub fn mark(&self) -> Mark {
        (self.exprs.len(), self.slots.len(), self.trail.len(), self.pending.len())
    }
    pub fn rollback(&mut self, (n, s, t, q): Mark) {
        self.pending.truncate(q);
        if t != self.trail.len() {
            self.generation += 1;
        }
        for m in self.trail.drain(t..) {
            self.slots[m as usize].value = None;
        }
        for slot in self.slots.drain(s..) {
            if let Some(name) = slot.name {
                self.names.remove(&name);
            }
        }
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
        if let Some(i) = name.and_then(|n| self.names.get(&n)) {
            return self.put(L::param(*i));
        }
        let i = self.slots.len().try_into().map_err(|_| "too many universes")?;
        if let Some(n) = name {
            self.names.insert(n, i);
        }
        self.slots.push(Slot { name, value: None, cache: None });
        self.put(L::param(i))
    }
    pub fn charge(&mut self, n: usize) -> Result<()> {
        self.fuel = self.fuel.checked_sub(n).ok_or("fuel")?;
        Ok(())
    }
    fn width(&self, a: u32) -> usize {
        self.exprs[a as usize].offsets().len()
    }
    pub fn max(&mut self, a: u32, b: u32) -> Result<u32> {
        if a == b || b == 0 {
            return Ok(a);
        }
        if a == 0 {
            return Ok(b);
        }
        self.charge(self.width(a) + self.width(b))?;
        self.put(self.exprs[a as usize].max(&self.exprs[b as usize]))
    }
    pub fn add(&mut self, a: u32, k: u64) -> Result<u32> {
        self.charge(self.width(a))?;
        self.put(
            self.exprs[a as usize]
                .add(k)
                .map_err(|_| "level overflow")?,
        )
    }
    // Expand only reachable assignments, in iterative postorder. Assignment
    // and rollback both invalidate cached expansions, even at equal trail lengths.
    fn resolve(&mut self, a: u32) -> Result<L> {
        self.charge(1 + self.width(a))?;
        let l = self.exprs[a as usize].clone();
        if l.const_only() || self.trail.is_empty() {
            return Ok(l);
        }
        let mut stack: Vec<_> = l.offsets().iter().map(|&(p, _)| (p, false)).collect();
        while let Some((p, ready)) = stack.pop() {
            self.charge(1)?;
            let slot = &self.slots[p as usize];
            let Some(value) = &slot.value else { continue };
            if matches!(slot.cache, Some((g, _)) if g == self.generation) {
                continue;
            }
            let n = value.offsets().len();
            self.fuel = self.fuel.checked_sub(n).ok_or("fuel")?;
            if ready || n == 0 {
                let out = Self::expand(value, &self.slots, self.generation, &mut self.fuel)?;
                self.slots[p as usize].cache = Some((self.generation, out));
            } else {
                stack.push((p, true));
                stack.extend(value.offsets().iter().map(|&(q, _)| (q, false)));
            }
        }
        Self::expand(&l, &self.slots, self.generation, &mut self.fuel)
    }
    fn expand(l: &L, slots: &[Slot], generation: u64, fuel: &mut usize) -> Result<L> {
        let mut out = L::constant(l.floor());
        for &(p, k) in l.offsets() {
            let base = slots[p as usize].cache.as_ref()
                .filter(|(g, _)| *g == generation)
                .map(|(_, value)| value);
            // Account for both the shifted copy and the sorted merge.
            let cost = 1 + out.offsets().len() + 2 * base.map_or(1, |b| b.offsets().len());
            *fuel = fuel.checked_sub(cost).ok_or("fuel")?;
            let shifted = match base {
                Some(value) => value.add(k),
                None => L::param(p).add(k),
            }.map_err(|_| "level overflow")?;
            out = out.max(&shifted);
        }
        Ok(out)
    }
    pub fn closed(&mut self, a: u32) -> Result<L> {
        let l = self.resolve(a)?;
        ensure(l.const_only(), "unsolved universe")?;
        Ok(l)
    }
    fn assign(&mut self, m: u16, value: L) {
        self.slots[m as usize].value = Some(value);
        self.trail.push(m);
        self.generation += 1;
    }
    pub fn unify(&mut self, a: u32, b: u32) -> Result<()> {
        let mut before = self.trail.len();
        if !self.solve(a, b)? {
            self.pending.push((a, b));
        }
        // Retain original IDs for backtracking. The last assignment must
        // validate every pending equation at closed levels before finish.
        while before != self.trail.len() && !self.pending.is_empty() {
            before = self.trail.len();
            for i in 0..self.pending.len() {
                let (x, y) = self.pending[i];
                self.solve(x, y)?;
            }
        }
        Ok(())
    }
    // False means blocked. Never choose an arbitrary branch of a maximum.
    fn solve(&mut self, a: u32, b: u32) -> Result<bool> {
        let (a, b) = (self.resolve(a)?, self.resolve(b)?);
        self.charge(a.offsets().len() + b.offsets().len())?;
        if a == b {
            return Ok(true);
        }
        for (lhs, rhs) in [(&a, &b), (&b, &a)] {
            if lhs.const_only() {
                ensure(rhs.floor() <= lhs.floor(), "universe mismatch")?;
                // Each summand must fit the bound. Tight offsets force
                // zero even when other, looser summands remain blocked.
                let mut tight = 0;
                for &(m, k) in rhs.offsets() {
                    if k == lhs.floor() {
                        self.assign(m, L::zero());
                        tight += 1;
                    }
                }
                if tight != 0 {
                    return Ok(tight == rhs.offsets().len());
                }
            }
            let &[(m, k)] = lhs.offsets() else { continue };
            if lhs.floor() != k {
                continue;
            }
            if let Some(&(_, j)) = rhs.offsets().iter().find(|x| x.0 == m) {
                ensure(j <= k, "universe cycle")?;
                continue;
            }
            if rhs.floor() < k || rhs.offsets().iter().any(|x| x.1 < k) {
                continue;
            }
            let mut value = L::constant(rhs.floor() - k);
            for &(p, j) in rhs.offsets() {
                self.charge(1 + value.offsets().len())?;
                value = value.max(&L::param(p).add(j - k).map_err(|_| "level overflow")?);
            }
            self.assign(m, value);
            return Ok(true);
        }
        Ok(false)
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
    fn self_bound_retries_after_assignment() -> Result<()> {
        let mut l = Levels::default();
        l.reset();
        let u = l.fresh(None)?;
        let bound = l.max(u, 1)?;
        l.unify(bound, u)?;
        assert_eq!(l.finish(), Err("unsolved universe"));
        let mark = l.mark();
        assert_eq!(l.unify(u, 0), Err("universe mismatch"));
        l.rollback(mark);
        let two = l.add(1, 1)?;
        l.unify(u, two)?;
        assert_eq!(l.closed(bound)?, L::constant(2));
        l.finish()
    }

    #[test]
    fn zero_max_and_strict_cycle() -> Result<()> {
        let mut l = Levels::default();
        l.reset();
        let u = l.fresh(None)?;
        let v = l.fresh(None)?;
        let sum = l.add(u, 1)?;
        let strict = l.max(sum, v)?;
        assert_eq!(l.unify(strict, u), Err("universe cycle"));
        let both = l.max(u, v)?;
        l.unify(both, 0)?;
        assert_eq!(l.closed(u)?, L::zero());
        assert_eq!(l.closed(v)?, L::zero());
        l.finish()
    }

    #[test]
    fn long_chain_is_metered_and_cached() -> Result<()> {
        let mut l = Levels::default();
        l.reset();
        let first = l.fresh(None)?;
        let mut last = first;
        for _ in 0..10_000 {
            let next = l.fresh(None)?;
            l.unify(last, next)?;
            last = next;
        }
        let mark = l.mark();
        l.unify(last, 1)?;
        l.fuel = 100;
        assert_eq!(l.closed(first), Err("fuel"));
        l.fuel = 100_000;
        assert_eq!(l.closed(first)?, L::constant(1));
        l.fuel = 8;
        assert_eq!(l.closed(first)?, L::constant(1));
        l.rollback(mark);
        l.fuel = 100_000;
        l.unify(last, 0)?;
        assert_eq!(l.closed(first)?, L::zero());
        l.finish()
    }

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
