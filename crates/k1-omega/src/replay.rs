//! Replay weighted sums using checked scaling and distributivity.
//! Only the number of distinct variables limits a normal form's depth.
use super::*;

const MAX_TERMS: usize = 64;
// A single rewrite can allocate several paths and dozens of applications.
const REWRITE_COST: usize = 128;
#[derive(Clone)]
pub(super) struct Path {
    from: Expr,
    to: Expr,
    p: Expr,
}
impl Path {
    fn same(t: Expr) -> Self {
        Self {
            from: t.clone(),
            to: t.clone(),
            p: refl(t),
        }
    }
    /// Whether both ends are the same by computation. Such a step needs no
    /// law, since whatever uses the path compares its ends.
    fn computes(&self) -> bool { matches!(*self.p, Refl(..)) }
    fn then(self, l: &Within, next: Self) -> Self {
        if next.computes() { return Self { to: next.to, ..self } }
        if self.computes() { return Self { from: self.from, ..next } }
        let p = c(l.trans).apps([self.from.clone(), self.to, next.to.clone(), self.p, next.p]);
        Self {
            from: self.from,
            to: next.to,
            p,
        }
    }
    fn back(self, l: &Within) -> Expr {
        if self.computes() { return self.p }
        c(l.sym).apps([self.from, self.to, self.p])
    }
    fn reverse(self, l: &Within) -> Self {
        Self { from: self.to.clone(), to: self.from.clone(), p: self.back(l) }
    }
    fn succ(self, l: &Within) -> Self {
        if self.computes() { return Self { from: s(self.from), ..Self::same(s(self.to)) } }
        let p = c(l.succ_cong).apps([self.from.clone(), self.to.clone(), self.p]);
        Self {
            from: s(self.from),
            to: s(self.to),
            p,
        }
    }
    fn binary(id: u32, law: u32, x: Self, y: Self) -> Self {
        let from = c(id).apps([x.from.clone(), y.from.clone()]);
        let to = c(id).apps([x.to.clone(), y.to.clone()]);
        if x.computes() && y.computes() { return Self { from, ..Self::same(to) } }
        Self {
            from,
            to,
            p: c(law).apps([x.from, y.from, x.to, y.to, x.p, y.p]),
        }
    }
}
fn head(t: &Expr) -> Result<(i128, u32)> {
    let (_, k, x) = split(t).ok_or(Unsupported)?;
    let Var(i) = **x else { return Err(Unsupported) };
    Ok((number(k).ok_or(Unsupported)?, i))
}
impl Work<'_> {
    fn add(&self, x: &Expr, y: &Expr) -> Expr {
        c(self.l.add).apps([x.clone(), y.clone()])
    }
    fn mul(&self, x: &Expr, y: &Expr) -> Expr {
        c(self.l.mul).apps([x.clone(), y.clone()])
    }
    // Normal forms are sorted sums k*x + (... + constant). Closed
    // arithmetic on NatLit is checked by conversion, never trusted.
    fn merge(&mut self, x: &Expr, y: &Expr, d: usize) -> Result<Path> {
        self.f.charge(REWRITE_COST)?;
        if d > MAX_TERMS {
            return Err(Fuel);
        }
        let l = self.l;
        let from = self.add(x, y);
        if number(x) == Some(0) {
            return Ok(Path { from, ..Path::same(y.clone()) });
        }
        if number(y) == Some(0) {
            return Ok(Path { from, to: x.clone(), p: c(l.add_zero).app(x.clone()) });
        }
        if let (Some(i), Some(j)) = (number(x), number(y)) {
            return Ok(Path { from, ..Path::same(self.literal(i.checked_add(j).ok_or(Overflow)?)?) });
        }
        let first = |t: &Expr| split(t).map(|(_, h, _)| head(h)).transpose();
        let left = first(x)?;
        let right = first(y)?;
        // (k*x + b) + (w*x + t) = (k+w)*x + (b+t).
        if let (Some((k, i)), Some((w, j))) = (left, right)
            && i == j
        {
            let (_, a, b) = split(x).ok_or(Unsupported)?;
            let (_, h, t) = split(y).ok_or(Unsupported)?;
            let tail = self.merge(b, t, d + 1)?;
            let pair = self.add(a, h);
            let rest = self.add(b, t);
            let step = Path {
                from, to: self.add(a, &self.add(b, y)),
                p: c(l.assoc).apps([b.clone(), y.clone(), a.clone()]),
            };
            let swap = Path {
                from: self.add(b, y), to: self.add(h, &rest),
                p: c(l.swap).apps([b.clone(), h.clone(), t.clone()]),
            };
            let step = step.then(l, Path::binary(l.add, l.add_cong, Path::same(a.clone()), swap));
            let join = Path {
                from: self.add(&pair, &rest), to: step.to.clone(),
                p: c(l.assoc).apps([h.clone(), rest, a.clone()]),
            };
            let step = step.then(l, join.reverse(l));
            let combine = Path {
                from: self.mul(&self.add(&self.literal(k)?, &self.literal(w)?), &v(i)), to: pair,
                p: l.aux(Aux::Distrib)?.apps([self.literal(w)?, v(i), self.literal(k)?]),
            };
            let closed = Path { from: self.add(&self.literal(k)?, &self.literal(w)?), ..Path::same(self.literal(k.checked_add(w).ok_or(Overflow)?)?) };
            let reduced = Path::binary(l.mul, l.mul_cong, closed, Path::same(v(i)));
            let sum = combine.reverse(l).then(l, reduced);
            return Ok(step.then(l, Path::binary(l.add, l.add_cong, sum, tail)));
        }
        let take_left = right.is_none()
            || matches!((left, right), (Some((_, i)), Some((_, j))) if i < j);
        let (h, tail, p) = if take_left {
            let (_, a, b) = split(x).ok_or(Unsupported)?;
            (a, self.merge(b, y, d + 1)?, c(l.assoc).apps([b.clone(), y.clone(), a.clone()]))
        } else {
            let (_, h, t) = split(y).ok_or(Unsupported)?;
            (h, self.merge(x, t, d + 1)?, c(l.swap).apps([x.clone(), h.clone(), t.clone()]))
        };
        let step = Path { from, to: self.add(h, &tail.from), p };
        Ok(step.then(l, Path::binary(l.add, l.add_cong, Path::same(h.clone()), tail)))
    }
    fn scale(&mut self, k: i128, x: &Expr, d: usize) -> Result<Path> {
        self.f.charge(REWRITE_COST)?;
        if d > MAX_TERMS {
            return Err(Fuel);
        }
        let l = self.l;
        let f = self.literal(k)?;
        let from = self.mul(&f, x);
        if k == 0 {
            return Ok(Path { from, to: z(), p: l.aux(Aux::EvalMul)?.apps([f, x.clone()]) });
        }
        if k == 1 {
            return Ok(Path { from, to: x.clone(), p: l.aux(Aux::MulOne)?.app(x.clone()) });
        }
        if let Some(w) = number(x) {
            if w == 1 {
                let commute = Path {
                    from, to: self.mul(x, &f),
                    p: c(l.mul_comm).apps([x.clone(), f.clone()]),
                };
                let one = Path { from: commute.to.clone(), to: f.clone(), p: l.aux(Aux::MulOne)?.app(f) };
                return Ok(commute.then(l, one));
            }
            if w == 0 {
                return Ok(Path { from, to: z(), p: l.aux(Aux::MulZero)?.app(f) });
            }
            return Ok(Path { from, to: self.literal(k.checked_mul(w).ok_or(Overflow)?)?, p: l.aux(Aux::EvalMul)?.apps([f, x.clone()]) });
        }
        let (_, h, t) = split(x).ok_or(Unsupported)?;
        let (w, i) = head(h)?;
        let factor = Path {
            from: self.mul(&self.mul(&f, &self.literal(w)?), &v(i)), to: self.mul(&f, h),
            p: l.aux(Aux::Product)?.apps([self.literal(w)?, v(i), f.clone()]),
        };
        let closed = self.scale(k, &self.literal(w)?, d + 1)?;
        let reduced = Path::binary(l.mul, l.mul_cong, closed, Path::same(v(i)));
        let step = Path {
            from, to: self.add(&factor.to, &self.mul(&f, t)),
            p: l.aux(Aux::Spread)?.apps([f, h.clone(), t.clone()]),
        };
        Ok(step.then(l, Path::binary(l.add, l.add_cong, factor.reverse(l).then(l, reduced), self.scale(k, t, d + 1)?)))
    }
    fn normalize(&mut self, t: &Expr, d: usize, memo: &mut HashMap<usize, Path>) -> Result<Path> {
        let leaf = matches!(&**t, Zero | NatLit(_) | NatBig(_) | Var(_));
        let key = dag::ptr(t);
        if !leaf && let Some(path) = memo.get(&key) {
            return Ok(path.clone());
        }
        self.f.charge(REWRITE_COST)?;
        if d > 512 {
            return Err(Fuel);
        }
        let l = self.l;
        let out = match &**t {
            Zero => Path::same(z()),
            NatLit(_) | NatBig(_) => Path::same(self.literal(number(t).ok_or(Overflow)?)?),
            Var(i) => {
                if let Some(path) = self.variables.get(i) { return Ok(path.clone()) }
                let h = self.mul(&self.literal(1)?, t);
                let p = Path { from: h.clone(), to: t.clone(), p: l.aux(Aux::MulOne)?.app(t.clone()) };
                let q = Path { from: self.add(&h, &z()), to: h.clone(), p: c(l.add_zero).app(h) };
                let path = q.then(l, p).reverse(l);
                self.variables.insert(*i, path.clone());
                return Ok(path);
            }
            Succ(x) => {
                let a = self.normalize(x, d + 1, memo)?;
                let end = self.merge(&self.literal(1)?, &a.to, 0)?;
                a.succ(l).then(l, end)
            }
            _ => {
                let (id, x, y) = split(t).ok_or(Unsupported)?;
                let a = self.normalize(x, d + 1, memo)?;
                let b = self.normalize(y, d + 1, memo)?;
                if id == l.add {
                    let end = self.merge(&a.to, &b.to, 0)?;
                    Path::binary(id, l.add_cong, a, b).then(l, end)
                } else {
                    let mut path = Path::binary(id, l.mul_cong, a, b);
                    let (_, left, right) = split(&path.to).ok_or(Unsupported)?;
                    let end = if let Some(k) = number(left) {
                        self.scale(k, right, 0)?
                    } else {
                        let k = number(right).ok_or(Nonlinear)?;
                        let end = self.scale(k, left, 0)?;
                        let swap = Path {
                            from: path.to.clone(), to: end.from.clone(),
                            p: c(l.mul_comm).apps([right.clone(), left.clone()]),
                        };
                        path = path.then(l, swap);
                        end
                    };
                    path.then(l, end)
                }
            }
        };
        if !leaf {
            memo.insert(key, out.clone());
        }
        Ok(out)
    }
    pub(super) fn replay(
        &mut self,
        inputs: &[Bound],
        weights: &solver::Map,
        gap: i128,
    ) -> Result<Expr> {
        let l = self.l;
        let mut level = Vec::new();
        for (i, k) in weights.iter() {
            self.f.tick()?;
            let x = &inputs[i as usize];
            level.push(if k == 1 {
                x.clone()
            } else {
                let f = self.literal(k)?;
                Bound {
                    a: self.mul(&f, &x.a), b: self.mul(&f, &x.b),
                    p: l.aux(Aux::Scale)?.apps([x.a.clone(), x.b.clone(), f, x.p.clone()]),
                }
            });
        }
        // Balanced sums keep kernel recursion shallow even on long chains.
        while level.len() > 1 {
            let mut next = Vec::new();
            let mut it = level.into_iter();
            while let Some(x) = it.next() {
                if let Some(y) = it.next() {
                    next.push(Bound {
                        a: self.add(&x.a, &y.a),
                        b: self.add(&x.b, &y.b),
                        p: c(l.sum).apps([y.a, y.b, x.a, x.b, x.p, y.p]),
                    });
                } else {
                    next.push(x)
                }
            }
            level = next;
        }
        let b = level.pop().ok_or(Unsupported)?;
        let (rhs, p) = if gap == 1 {
            (b.b, b.p)
        } else {
            let extra = self.literal(gap.checked_sub(1).ok_or(Overflow)?)?;
            (self.add(&extra, &b.b), l.aux(Aux::Pad)?.apps([b.a.clone(), b.b, extra, b.p]))
        };
        let s_rhs = s(rhs.clone());
        let mut norm_memo = HashMap::default();
        let left = self.normalize(&b.a, 0, &mut norm_memo)?;
        let right = self.normalize(&s_rhs, 0, &mut norm_memo)?;

        let equality = right.then(l, left.reverse(l));
        let bad = c(l.cast).apps([s_rhs, rhs.clone(), b.a, rhs.clone(),
            equality.p, refl(rhs.clone()), p]);
        Ok(c(l.absurd).apps([rhs, bad]))
    }
}
