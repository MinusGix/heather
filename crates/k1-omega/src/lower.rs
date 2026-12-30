//! Computational lowering. No new global declarations are needed.
use super::*;
use std::sync::OnceLock;

fn nat_sub_template() -> &'static (Expr, Expr, Expr) {
    static TEMPLATE: OnceLock<(Expr, Expr, Expr)> = OnceLock::new();
    TEMPLATE.get_or_init(|| {
        let sample = nat_sub(z(), z());
        let App(h, _) = &*sample else { unreachable!() };
        let ElimNat(m, base, step, _) = &**h else { unreachable!() };
        (m.clone(), base.clone(), step.clone())
    })
}

fn is_nat_sub_elim(m: &Expr, base: &Expr, step: &Expr) -> bool {
    let (tm, tb, ts) = nat_sub_template();
    m == tm && base == tb && step == ts
}

impl Work<'_> {
    fn is_arith_op(&self, id: u32) -> bool {
        id == self.l.add || id == self.l.mul || id == self.l.le || id == self.l.lt
    }

    // Reduce only computational redexes, preserving the installed arithmetic
    // heads. The final declaration retains the original goal and telescope.
    pub(super) fn lower(&mut self, t: &Expr, depth: usize) -> Result<Expr> {
        let key = dag::ptr(t);
        if let Some((_, hit)) = self.lowered.get(&key) {
            return Ok(hit.clone());
        }
        self.f.tick()?;
        if depth > 512 {
            return Err(Fuel);
        }
        let next = depth + 1;
        let out = match &**t {
            Const(i, _) if self.raw_mul == Some(*i) => c(self.l.mul),
            Fst(p) | Snd(p) => {
                let pair = self.lower(p, next)?;
                let Pair(_, a, b) = &*pair else { return Err(Unsupported) };
                let redex = if matches!(**t, Fst(_)) { a.clone() } else { b.clone() };
                self.lower(&redex, next)?
            }
            ElimNat(m, base, step, x) => {
                let x = self.lower(x, next)?;
                let pred = match &*x {
                    Zero | NatLit(0) => {
                        let out = self.lower(base, next)?;
                        self.lowered.insert(key, (t.clone(), out.clone()));
                        return Ok(out);
                    }
                    Succ(p) => p.clone(),
                    NatLit(i) if *i <= 64 => NatLit(i - 1).expr(),
                    // Fast O(1) predecessor (`λ p _ => p`) without unary unfolding.
                    NatLit(i) if matches!(&**step, Lam(_, b) if matches!(&**b, Lam(_, b) if matches!(**b, Var(1)))) => {
                        let out = NatLit(i - 1).expr();
                        self.lowered.insert(key, (t.clone(), out.clone()));
                        return Ok(out);
                    }
                    // Refuse to peel large Nat literals one-by-one in unary.
                    NatLit(_) | NatBig(_) => return Err(Unsupported),
                    _ => return Err(Unsupported),
                };
                let ih = ElimNat(m.clone(), base.clone(), step.clone(), pred.clone()).expr();
                let redex = step.apps([pred, ih]);
                self.lower(&redex, next)?
            }
            Succ(x) => {
                let x2 = self.lower(x, next)?;
                if dag::ptr_eq(&x2, x) { t.clone() } else { s(x2) }
            }
            Id(k, a, b) if matches!(**k, Nat) => {
                let a2 = self.lower(a, next)?;
                let b2 = self.lower(b, next)?;
                if dag::ptr_eq(&a2, a) && dag::ptr_eq(&b2, b) {
                    t.clone()
                } else {
                    eq(a2, b2)
                }
            }
            Pi(d, e)
                if *e == bot()
                    && (matches!(&**d, Id(k, _, _) if matches!(**k, Nat))
                        || split(d).is_some_and(|(i, _, _)| i == self.l.le || i == self.l.lt)) =>
            {
                let d2 = self.lower(d, next)?;
                if dag::ptr_eq(&d2, d) { t.clone() } else { pi(d2, bot()) }
            }
            App(h, x) => {
                if let ElimNat(m, base, step, b) = &**h
                    && is_nat_sub_elim(m, base, step)
                {
                    let a = self.lower(x, next)?;
                    let b2 = self.lower(b, next)?;
                    let d = if dag::ptr_eq(&a, x) && dag::ptr_eq(&b2, b) {
                        t.clone()
                    } else {
                        nat_sub(a.clone(), b2.clone())
                    };
                    if !self.diffs.iter().any(|(old, _, _)| dag::expr_eq(old, &d)) {
                        if self.diffs.len() == 4 { return Err(Unsupported) }
                        self.diffs.push((d.clone(), a, b2));
                    }
                    d
                } else {
                    let head = self.lower(h, next)?;
                    if let Lam(_, body) = &*head {
                        let redex = dag::sub(&mut self.f, body, x)?;
                        self.lower(&redex, next)?
                    } else {
                        let arith_head = match &*head {
                            Const(i, u) if u.is_empty() => self.is_arith_op(*i),
                            App(g, _) => matches!(
                                &**g,
                                Const(i, u) if u.is_empty() && self.is_arith_op(*i)
                            ),
                            _ => false,
                        };
                        if !arith_head {
                            return Err(Unsupported);
                        }
                        let x2 = self.lower(x, next)?;
                        if dag::ptr_eq(&head, h) && dag::ptr_eq(&x2, x) {
                            t.clone()
                        } else {
                            head.app(x2)
                        }
                    }
                }
            }
            _ => t.clone(),
        };
        self.lowered.insert(key, (t.clone(), out.clone()));
        Ok(out)
    }
}

// For d = a - b, one of b + d = a or (a + k = b and d = 0)
// suffices. Encode the alternatives as continuations into Empty.
// The proof is closed except for the installed add and succ_cong IDs.
fn difference_cases(l: &Within, f: &mut k1::Fuel) -> Result<Expr> {
    let add = |x, y| c(l.add).apps([x, y]);
    let property = |f: &mut k1::Fuel, b: Expr, a: Expr| -> Result<Expr> {
        let d = nat_sub(a.clone(), b.clone());
        let first = pi(eq(add(b.clone(), d.clone()), a.clone()), bot());
        let gap = eq(add(dag::shift(f, &a, 2, 0)?, v(0)), dag::shift(f, &b, 2, 0)?);
        let second = pi(n(), pi(gap, pi(eq(dag::shift(f, &d, 3, 0)?, z()), bot())));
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
        dag::shift(f, &zero, 1, 0)?,
        dag::shift(f, &step, 1, 2)?, v(0)));
    let motive = pi(n(), property(f, v(1), v(0))?);
    Ok(lam(n(), rec(motive, base, next, v(0))))
}

impl Work<'_> {
    // Abstract the difference only in arithmetic endpoints. After replay,
    // substitute the actual expression back before leaving this split.
    fn abstract_diff(
        &mut self,
        t: &Expr,
        d: &Expr,
        memo: &mut HashMap<usize, Expr>,
    ) -> Result<Expr> {
        let key = dag::ptr(t);
        if let Some(hit) = memo.get(&key) {
            return Ok(hit.clone());
        }
        self.f.tick()?;
        let out = if dag::expr_eq(t, d) {
            v(0)
        } else {
            match &**t {
                Succ(x) => {
                    let x2 = self.abstract_diff(x, d, memo)?;
                    if dag::ptr_eq(&x2, x) { t.clone() } else { s(x2) }
                }
                App(h, x) => {
                    let h2 = self.abstract_diff(h, d, memo)?;
                    let x2 = self.abstract_diff(x, d, memo)?;
                    if dag::ptr_eq(&h2, h) && dag::ptr_eq(&x2, x) {
                        t.clone()
                    } else {
                        h2.app(x2)
                    }
                }
                _ => t.clone(),
            }
        };
        memo.insert(key, out.clone());
        Ok(out)
    }

    pub(super) fn cases(&mut self, bs: &[Bound], ne: &[Bound], depth: u32,
                        d: &Expr, a: &Expr, b: &Expr) -> Result<Expr> {
        // Charge the fixed recursor template as well as all substitutions.
        self.f.charge(1024)?;
        let add = |x, y| c(self.l.add).apps([x, y]);
        let mut bounds = self.under(bs)?;
        let mut rest = self.under(ne)?;
        let shifted = dag::shift(&mut self.f, d, 1, 0)?;
        for h in bounds.iter_mut().chain(&mut rest) {
            let mut memo = HashMap::default();
            h.a = self.abstract_diff(&h.a, &shifted, &mut memo)?;
            h.b = self.abstract_diff(&h.b, &shifted, &mut memo)?;
        }
        // d, b+d=a
        let outer = self.local_nats.len();
        self.local_nats.push(depth + 1);
        let sum = add(dag::shift(&mut self.f, b, 1, 0)?, v(0));
        let exact = eq(sum.clone(), dag::shift(&mut self.f, a, 1, 0)?);
        let mut left = self.under(&bounds)?;
        let other = self.under(&rest)?;
        let lhs = dag::shift(&mut self.f, &sum, 1, 0)?;
        let rhs = dag::shift(&mut self.f, a, 2, 0)?;
        left.extend(self.equality(lhs, rhs, v(0)));
        let first = lam(exact, self.refute(&left, &other, depth + 2)?);

        // d, k, a+k=b, d=0
        self.local_nats.truncate(outer + 1);
        self.local_nats.push(depth + 2);
        let gap = eq(add(dag::shift(&mut self.f, a, 2, 0)?, v(0)), dag::shift(&mut self.f, b, 2, 0)?);
        for _ in 0..3 {
            bounds = self.under(&bounds)?;
            rest = self.under(&rest)?;
        }
        let lhs = add(dag::shift(&mut self.f, a, 4, 0)?, v(2));
        let rhs = dag::shift(&mut self.f, b, 4, 0)?;
        bounds.extend(self.equality(lhs, rhs, v(1)));
        bounds.extend(self.equality(v(3), z(), v(0)));
        let second = lam(n(), lam(gap, lam(eq(v(2), z()),
            self.refute(&bounds, &rest, depth + 4)?)));
        self.local_nats.truncate(outer);
        Ok(difference_cases(self.l, &mut self.f)?.apps([b.clone(), a.clone(),
            dag::sub(&mut self.f, &first, d)?, dag::sub(&mut self.f, &second, d)?]))
    }
}
