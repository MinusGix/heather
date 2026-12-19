//! Each row means sum(coeff[i]*x[i]) + constant <= 0. We carry
//! nonnegative integral multipliers of the original inequalities.
use super::*;
use std::collections::BTreeSet;
type Map = BTreeMap<u32, i128>;
#[derive(Default)]
struct Linear {
    coeff: Map,
    constant: i128,
}
struct Row {
    lin: Linear,
    weights: Map,
}

fn plus(x: i128, y: i128) -> Result<i128> {
    x.checked_add(y).ok_or(Overflow)
}
fn times(x: i128, y: i128) -> Result<i128> {
    x.checked_mul(y).ok_or(Overflow)
}
fn merge(dst: &mut Map, src: &Map, k: i128) -> Result<()> {
    for (&i, &x) in src {
        let y = plus(*dst.get(&i).unwrap_or(&0), times(x, k)?)?;
        if y == 0 {
            dst.remove(&i);
        } else {
            dst.insert(i, y);
        }
    }
    Ok(())
}
impl Linear {
    fn accumulate(&mut self, other: &Self, k: i128) -> Result<()> {
        self.constant = plus(self.constant, times(other.constant, k)?)?;
        merge(&mut self.coeff, &other.coeff, k)
    }
    fn at(&self, i: u32) -> i128 {
        self.coeff.get(&i).copied().unwrap_or(0)
    }
}
fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        (a, b) = (b, a % b)
    }
    a
}

impl Work<'_> {
    fn extract(&mut self, e: &Expr, vars: &mut BTreeSet<u32>, depth: usize) -> Result<Linear> {
        self.f.tick()?;
        if depth > 64 {
            return Err(Fuel);
        }
        let mut out = Linear::default();
        match &**e {
            Var(i) => {
                vars.insert(*i);
                out.coeff.insert(*i, 1);
            }
            Zero => {}
            NatLit(k) => out.constant = (*k).into(),
            Succ(t) => {
                out = self.extract(t, vars, depth + 1)?;
                out.constant = plus(out.constant, 1)?;
            }
            _ => {
                let (id, a, b) = split(e).ok_or(Unsupported)?;
                let x = self.extract(a, vars, depth + 1)?;
                let y = self.extract(b, vars, depth + 1)?;
                self.f.charge(x.coeff.len() + y.coeff.len())?;
                if id == self.l.add {
                    out = x;
                    out.accumulate(&y, 1)?;
                } else if id != self.l.mul {
                    return Err(Unsupported);
                } else if x.coeff.is_empty() {
                    out.accumulate(&y, x.constant)?;
                } else if y.coeff.is_empty() {
                    out.accumulate(&x, y.constant)?;
                } else {
                    return Err(Nonlinear);
                }
            }
        }
        Ok(out)
    }
    pub(super) fn solve(&mut self, bs: &[Bound], depth: u32) -> Result<Expr> {
        let mut vars = BTreeSet::new();
        let mut inputs = bs.to_vec();
        let mut rows = Vec::new();
        for b in bs {
            let mut lin = self.extract(&b.a, &mut vars, 0)?;
            lin.accumulate(&self.extract(&b.b, &mut vars, 0)?, -1)?;
            rows.push(Row {
                lin,
                weights: Map::from([(rows.len() as u32, 1)]),
            });
        }
        // Additional binders introduced while splitting are proofs, not Nats.
        for &i in &vars {
            let index = i.checked_sub(depth).ok_or(Unsupported)?;
            if !matches!(
                self.ctx.iter().rev().nth(index as usize).map(|e| &**e),
                Some(Nat)
            ) {
                return Err(Unsupported);
            }
            rows.push(Row {
                lin: Linear {
                    constant: 0,
                    coeff: Map::from([(i, -1)]),
                },
                weights: Map::from([(inputs.len() as u32, 1)]),
            });
            inputs.push(Bound {
                a: z(),
                b: v(i),
                p: c(self.l.nonneg).app(v(i)),
            });
        }
        let mut history = Vec::new();
        loop {
            self.f.charge(rows.len())?;
            if let Some(r) = rows
                .iter()
                .find(|r| r.lin.coeff.is_empty() && r.lin.constant > 0)
            {
                return self.replay(&inputs, &r.weights, r.lin.constant);
            }
            let Some(i) = vars.pop_first() else { break };
            let (mut pos, mut neg, mut keep) = (vec![], vec![], vec![]);
            for r in rows {
                match r.lin.at(i).cmp(&0) {
                    std::cmp::Ordering::Greater => pos.push(r),
                    std::cmp::Ordering::Less => neg.push(r),
                    _ if !r.lin.coeff.is_empty() => keep.push(r),
                    _ => {}
                }
            }
            for p in &pos {
                for q in &neg {
                    self.f.charge(
                        1 + p.lin.coeff.len()
                            + q.lin.coeff.len()
                            + p.weights.len()
                            + q.weights.len(),
                    )?;
                    let a = p.lin.at(i);
                    let b = q.lin.at(i).checked_neg().ok_or(Overflow)?;
                    let d = gcd(a, b);
                    let mut lin = Linear::default();
                    let mut weights = Map::new();
                    for (r, k) in [(p, b / d), (q, a / d)] {
                        lin.accumulate(&r.lin, k)?;
                        merge(&mut weights, &r.weights, k)?;
                    }
                    if lin.coeff.is_empty() {
                        if lin.constant > 0 {
                            return self.replay(&inputs, &weights, lin.constant);
                        }
                    } else {
                        if keep.len() >= 8192 {
                            return Err(Fuel);
                        }
                        keep.push(Row { lin, weights });
                    }
                }
            }
            history.push((
                i,
                pos.into_iter()
                    .chain(neg)
                    .map(|r| r.lin)
                    .collect::<Vec<_>>(),
            ));
            rows = keep;
        }
        // Choose the least integral lower bound in reverse elimination order.
        // Recheck upper bounds too: a rational solution need not be a Nat model.
        let mut model = Map::new();
        for (i, rows) in history.into_iter().rev() {
            let mut lower = 0;
            let mut upper = i128::MAX;
            for r in rows {
                self.f.charge(1 + r.coeff.len())?;
                let mut rest = r.constant;
                for (&j, &k) in &r.coeff {
                    if i != j {
                        rest = plus(rest, times(k, model[&j])?)?;
                    }
                }
                let k = r.at(i);
                if k < 0 {
                    let d = k.checked_neg().ok_or(Overflow)?;
                    lower = lower.max(plus(
                        rest.div_euclid(d),
                        i128::from(rest.rem_euclid(d) != 0),
                    )?);
                } else {
                    upper = upper.min(rest.checked_neg().ok_or(Overflow)?.div_euclid(k));
                }
            }
            if lower > upper {
                return Err(Unproved(None));
            }
            model.insert(i, lower);
        }
        Err(Unproved(Some(
            model.into_iter().map(|(i, x)| (i - depth, x)).collect(),
        )))
    }
}
