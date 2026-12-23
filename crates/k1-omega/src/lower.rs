//! Computational lowering. No new global declarations are needed.
use super::*;
use laws::rec;

/// Truncated Nat subtraction in core syntax. Recurse on b, returning
/// the function a ↦ a - b. Both successors cancel by conversion.
pub fn nat_sub(a: Expr, b: Expr) -> Expr {
    let step = lam(n(), rec(n(), z(), v(3).app(v(1)), v(0)));
    rec(pi(n(), n()), lam(n(), v(0)), step, b).app(a)
}

impl Work<'_> {
    // Reduce only computational redexes, preserving the installed arithmetic
    // heads. The final declaration retains the original goal and telescope.
    pub(super) fn lower(&mut self, t: &Expr, depth: usize) -> Result<Expr> {
        self.f.tick()?;
        if depth > 64 {
            return Err(Fuel);
        }
        let next = depth + 1;
        let redex = match &**t {
            Fst(p) | Snd(p) => {
                let pair = self.lower(p, next)?;
                let Pair(_, a, b) = &*pair else { return Err(Unsupported) };
                if matches!(**t, Fst(_)) { a.clone() } else { b.clone() }
            }
            ElimNat(m, base, step, x) => {
                let x = self.lower(x, next)?;
                let pred = match &*x {
                    Zero | NatLit(0) => return self.lower(base, next),
                    Succ(p) => p.clone(),
                    NatLit(i) => NatLit(i - 1).expr(),
                    _ => return Err(Unsupported),
                };
                let ih = ElimNat(m.clone(), base.clone(), step.clone(), pred.clone()).expr();
                step.apps([pred, ih])
            }
            Succ(x) => return Ok(s(self.lower(x, next)?)),
            Id(k, a, b) if matches!(**k, Nat) => {
                return Ok(eq(self.lower(a, next)?, self.lower(b, next)?));
            }
            Pi(d, e) if *e == bot() && (matches!(**d, Id(..)) || split(d).is_some()) => {
                return Ok(pi(self.lower(d, next)?, bot()));
            }
            App(h, x) => {
                if let ElimNat(_, _, _, b) = &**h
                    && nat_sub(x.clone(), b.clone()) == *t
                {
                    let a = self.lower(x, next)?;
                    let b = self.lower(b, next)?;
                    let d = nat_sub(a.clone(), b.clone());
                    if !self.diffs.iter().any(|(old, _, _)| *old == d) {
                        if self.diffs.len() == 4 { return Err(Unsupported) }
                        self.diffs.push((d.clone(), a, b));
                    }
                    return Ok(d);
                }
                let head = self.lower(h, next)?;
                if let Lam(_, body) = &*head {
                    self.f.sub(body, x)?
                } else {
                    return Ok(head.app(self.lower(x, next)?));
                }
            }
            _ => return Ok(t.clone()),
        };
        self.lower(&redex, next)
    }
}

// For d = a - b, one of b + d = a or (a + k = b and d = 0)
// suffices. Encode the alternatives as continuations into Empty.
// The proof is closed except for the installed add and succ_cong IDs.
fn difference_cases(l: &NatArithLemmas, f: &mut k1::Fuel) -> Result<Expr> {
    let add = |x, y| c(l.add).apps([x, y]);
    let property = |f: &mut k1::Fuel, b: Expr, a: Expr| -> Result<Expr> {
        let d = nat_sub(a.clone(), b.clone());
        let first = pi(eq(add(b.clone(), d.clone()), a.clone()), bot());
        let gap = eq(add(f.shift(&a, 2, 0)?, v(0)), f.shift(&b, 2, 0)?);
        let second = pi(n(), pi(gap, pi(eq(f.shift(&d, 3, 0)?, z()), bot())));
        Ok(pi(first, pi(second, bot())))
    };
    let branches = |f: &mut k1::Fuel, b, a, body| -> Result<Expr> {
        let ty = property(f, b, a)?;
        let Pi(first, rest) = &*ty else { unreachable!() };
        let Pi(second, _) = &**rest else { unreachable!() };
        Ok(lam(first.clone(), lam(second.clone(), body)))
    };
    let base = lam(n(), branches(f, z(), v(0), v(1).app(refl(v(2))))?);
    // b, ih, first, second
    let zero = branches(f, s(v(1)), z(),
        v(0).apps([s(v(3)), refl(s(v(3))), refl(z())]))?;
    // b, ih, a, unused inner ih, first, second. Lift each equality
    // through Succ, carrying the same gap and zero proof unchanged.
    let lift = |x, y| c(l.succ_cong).apps([x, y, v(0)]);
    let sum = |b, a| add(v(b), nat_sub(v(a), v(b)));
    let first = lam(eq(sum(5, 3), v(3)), v(2).app(lift(sum(6, 4), v(4))));
    let second = lam(n(), lam(eq(add(v(4), v(0)), v(6)),
        v(2).apps([v(1), lift(add(v(5), v(1)), v(7))])));
    let step = branches(f, s(v(3)), s(v(1)), v(4).apps([v(3), first, second]))?;
    // b, ih, a. Inner induction only inspects a's constructor.
    let next = lam(n(), rec(property(f, s(v(3)), v(0))?,
        f.shift(&zero, 1, 0)?,
        f.shift(&step, 1, 2)?, v(0)));
    let motive = pi(n(), property(f, v(1), v(0))?);
    Ok(lam(n(), rec(motive, base, next, v(0))))
}

impl Work<'_> {
    // Abstract the difference only in arithmetic endpoints. After replay,
    // substitute the actual expression back before leaving this split.
    fn abstract_diff(&mut self, t: &Expr, d: &Expr) -> Result<Expr> {
        self.f.tick()?;
        if t == d {
            return Ok(v(0));
        }
        Ok(match &**t {
            Succ(x) => s(self.abstract_diff(x, d)?),
            App(h, x) => self.abstract_diff(h, d)?.app(self.abstract_diff(x, d)?),
            _ => t.clone(),
        })
    }

    pub(super) fn cases(&mut self, bs: &[Bound], ne: &[Bound], depth: u32,
                        d: &Expr, a: &Expr, b: &Expr) -> Result<Expr> {
        // Charge the fixed recursor template as well as all substitutions.
        self.f.charge(1024)?;
        let add = |x, y| c(self.l.add).apps([x, y]);
        let mut bounds = self.under(bs)?;
        let mut rest = self.under(ne)?;
        let shifted = self.f.shift(d, 1, 0)?;
        for h in bounds.iter_mut().chain(&mut rest) {
            h.a = self.abstract_diff(&h.a, &shifted)?;
            h.b = self.abstract_diff(&h.b, &shifted)?;
        }
        // d, b+d=a
        let outer = self.local_nats.len();
        self.local_nats.push(depth + 1);
        let sum = add(self.f.shift(b, 1, 0)?, v(0));
        let exact = eq(sum.clone(), self.f.shift(a, 1, 0)?);
        let mut left = self.under(&bounds)?;
        let other = self.under(&rest)?;
        let lhs = self.f.shift(&sum, 1, 0)?;
        let rhs = self.f.shift(a, 2, 0)?;
        left.extend(self.equality(lhs, rhs, v(0)));
        let first = lam(exact, self.refute(&left, &other, depth + 2)?);

        // d, k, a+k=b, d=0
        self.local_nats.truncate(outer + 1);
        self.local_nats.push(depth + 2);
        let gap = eq(add(self.f.shift(a, 2, 0)?, v(0)), self.f.shift(b, 2, 0)?);
        for _ in 0..3 {
            bounds = self.under(&bounds)?;
            rest = self.under(&rest)?;
        }
        let lhs = add(self.f.shift(a, 4, 0)?, v(2));
        let rhs = self.f.shift(b, 4, 0)?;
        bounds.extend(self.equality(lhs, rhs, v(1)));
        bounds.extend(self.equality(v(3), z(), v(0)));
        let second = lam(n(), lam(gap, lam(eq(v(2), z()),
            self.refute(&bounds, &rest, depth + 4)?)));
        self.local_nats.truncate(outer);
        Ok(difference_cases(self.l, &mut self.f)?.apps([b.clone(), a.clone(),
            self.f.sub(&first, d)?, self.f.sub(&second, d)?]))
    }
}
