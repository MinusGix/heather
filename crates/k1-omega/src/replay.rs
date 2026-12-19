//! Replay a Farkas vector by summing inequalities and normalizing both
//! endpoints to successors of a sorted, right-associated sum of variables.
//! Unary expansion is bounded independently of the search budget.
use super::*;

const LIMIT: usize = 64;
struct Path {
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
    fn then(self, l: &NatArithLemmas, next: Self) -> Self {
        let p = c(l.trans).apps([self.from.clone(), self.to, next.to.clone(), self.p, next.p]);
        Self {
            from: self.from,
            to: next.to,
            p,
        }
    }
    fn back(self, l: &NatArithLemmas) -> Expr {
        c(l.sym).apps([self.from, self.to, self.p])
    }
    fn succ(self, l: &NatArithLemmas) -> Self {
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
        Self {
            from,
            to,
            p: c(law).apps([x.from, y.from, x.to, y.to, x.p, y.p]),
        }
    }
}
fn numeral(t: &Expr) -> Option<usize> {
    let mut u = t;
    let mut count = 0;
    while let Succ(x) = &**u {
        count += 1;
        u = x;
    }
    matches!(**u, Zero).then_some(count)
}
impl Work<'_> {
    fn add(&self, x: &Expr, y: &Expr) -> Expr {
        c(self.l.add).apps([x.clone(), y.clone()])
    }
    fn merge(&mut self, x: &Expr, y: &Expr, d: usize) -> Result<Path> {
        self.f.tick()?;
        if d > LIMIT {
            return Err(Fuel);
        }
        let l = self.l;
        let from = self.add(x, y);
        match (&**x, &**y) {
            (Zero, _) => {
                return Ok(Path {
                    from,
                    ..Path::same(y.clone())
                });
            }
            (_, Zero) => {
                return Ok(Path {
                    from,
                    to: x.clone(),
                    p: c(l.add_zero).app(x.clone()),
                });
            }
            (Succ(a), _) => {
                return Ok(Path {
                    from,
                    ..self.merge(a, y, d + 1)?.succ(l)
                });
            }
            (_, Succ(b)) => {
                let step = Path {
                    from,
                    to: s(self.add(x, b)),
                    p: c(l.add_succ).apps([b.clone(), x.clone()]),
                };
                return Ok(step.then(l, self.merge(x, b, d + 1)?.succ(l)));
            }
            _ => {}
        }
        let (_, a, b) = split(x).ok_or(Unsupported)?;
        let (_, h, t) = split(y).ok_or(Unsupported)?;
        let (Var(i), Var(j)) = (&**a, &**h) else {
            return Err(Unsupported);
        };
        let (head, tail, p) = if i <= j {
            (
                a,
                self.merge(b, y, d + 1)?,
                c(l.assoc).apps([b.clone(), y.clone(), a.clone()]),
            )
        } else {
            (
                h,
                self.merge(x, t, d + 1)?,
                c(l.swap).apps([x.clone(), h.clone(), t.clone()]),
            )
        };
        let step = Path {
            from,
            to: self.add(head, &tail.from),
            p,
        };
        Ok(step.then(
            l,
            Path::binary(l.add, l.add_cong, Path::same(head.clone()), tail),
        ))
    }
    fn normalize(&mut self, t: &Expr, d: usize) -> Result<(Path, usize)> {
        self.f.tick()?;
        if d > 80 {
            return Err(Fuel);
        }
        let l = self.l;
        let from = t.clone();
        match &**t {
            Zero => Ok((Path::same(z()), 0)),
            NatLit(k) => {
                if *k > LIMIT as u64 {
                    return Err(Fuel);
                }
                self.f.charge(*k as usize)?;
                let to = (0..*k).fold(z(), |x, _| s(x));
                Ok((
                    Path {
                        from,
                        ..Path::same(to)
                    },
                    *k as usize,
                ))
            }
            Var(_) => {
                let to = self.add(t, &z());
                let p = c(l.sym).apps([to.clone(), from.clone(), c(l.add_zero).app(from.clone())]);
                Ok((Path { from, to, p }, 1))
            }
            Succ(x) => {
                let (a, size) = self.normalize(x, d + 1)?;
                if size >= LIMIT {
                    return Err(Fuel);
                }
                Ok((a.succ(l), size + 1))
            }
            _ => {
                let (id, x, y) = split(t).ok_or(Unsupported)?;
                let (a, u) = self.normalize(x, d + 1)?;
                let (b, w) = self.normalize(y, d + 1)?;
                if id == l.add {
                    if u + w > LIMIT {
                        return Err(Fuel);
                    }
                    let end = self.merge(&a.to, &b.to, 0)?;
                    return Ok((Path::binary(id, l.add_cong, a, b).then(l, end), u + w));
                }
                if u * w > LIMIT {
                    return Err(Fuel);
                }
                let mut path = Path::binary(id, l.mul_cong, a, b);
                let (_, left, right) = split(&path.to).ok_or(Unsupported)?;
                let (count, term) = if let Some(k) = numeral(left) {
                    (k, right.clone())
                } else {
                    let k = numeral(right).ok_or(Nonlinear)?;
                    let term = left.clone();
                    let swap = Path {
                        from: path.to.clone(),
                        to: c(id).apps([right.clone(), left.clone()]),
                        p: c(l.mul_comm).apps([right.clone(), left.clone()]),
                    };
                    path = path.then(l, swap);
                    (k, term)
                };
                // Definitional reduction of k * term exposes k copies of term.
                let mut acc = Path::same(z());
                for _ in 0..count {
                    let tail = self.merge(&term, &acc.to, 0)?;
                    acc = Path::binary(l.add, l.add_cong, Path::same(term.clone()), acc)
                        .then(l, tail);
                }
                Ok((path.then(l, acc), u * w))
            }
        }
    }
    pub(super) fn replay(
        &mut self,
        inputs: &[Bound],
        weights: &BTreeMap<u32, i128>,
        gap: i128,
    ) -> Result<Expr> {
        let l = self.l;
        let mut level = Vec::new();
        for (&i, &k) in weights {
            if k > (LIMIT - level.len()) as i128 {
                return Err(Fuel);
            }
            self.f.charge(k as usize)?;
            level.extend(std::iter::repeat_n(inputs[i as usize].clone(), k as usize));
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
        let (left, _) = self.normalize(&b.a, 0)?;
        let (right, _) = self.normalize(&b.b, 0)?;
        let mut rhs = right.to.clone();
        let lhs = left.to.clone();
        let mut p = c(l.cast).apps([
            lhs.clone(),
            rhs.clone(),
            b.a,
            b.b,
            left.back(l),
            right.back(l),
            b.p,
        ]);
        for _ in 1..gap {
            self.f.tick()?;
            p = c(l.weaken).apps([lhs.clone(), rhs.clone(), p]);
            rhs = s(rhs);
        }
        Ok(c(l.absurd).apps([rhs, p]))
    }
}
