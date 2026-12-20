use super::*;
use CalcRel::*;
use order::empty;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CalcRel {
    Eq,
    Le,
    Lt,
}

/// The left endpoint is the start or the preceding right endpoint.
#[derive(Clone, Debug)]
pub struct CalcStep {
    pub rel: CalcRel,
    pub rhs: Expr,
    pub proof: Expr,
}

type Proof = std::result::Result<Expr, ProofError>;

fn succ(x: &Expr) -> Expr {
    Succ(x.clone()).expr()
}

impl CalcRel {
    fn goal(self, o: &NatOrder, ty: &Expr, x: &Expr, y: &Expr) -> Expr {
        match self {
            Eq => Id(ty.clone(), x.clone(), y.clone()).expr(),
            Le => o.le(x.clone(), y.clone()),
            Lt => o.lt(x.clone(), y.clone()),
        }
    }
}

// Keep strictness as a successor on the lower bound throughout replay.
#[derive(Clone)]
struct Bound {
    x: Expr,
    y: Expr,
    strict: bool,
    proof: Expr,
}

impl Bound {
    fn new(o: &NatOrder, x: Expr, y: Expr, rel: CalcRel, p: Expr) -> Result<Self> {
        let proof = if rel == Eq {
            eliminate(
                Nat.expr(),
                x.clone(),
                o.le(lift(&x, 1)?, Var(0).expr()),
                o.refl.app(x.clone()),
                p,
            )?
        } else {
            p
        };
        Ok(Self {
            x,
            y,
            strict: rel == Lt,
            proof,
        })
    }

    fn lower(&self) -> Expr {
        if self.strict {
            succ(&self.x)
        } else {
            self.x.clone()
        }
    }

    fn weak(&self, o: &NatOrder) -> Expr {
        if self.strict {
            // S x <= S y computes to x <= y.
            o.weaken
                .apps([succ(&self.x), self.y.clone(), self.proof.clone()])
        } else {
            self.proof.clone()
        }
    }

    fn then(self, o: &NatOrder, next: Self) -> Self {
        let strict = self.strict || next.strict;
        let proof = if !self.strict && next.strict {
            // Lift both ends of the first inequality by one successor.
            o.trans.apps([
                succ(&self.x),
                succ(&self.y),
                self.proof,
                next.y.clone(),
                next.proof,
            ])
        } else {
            o.trans.apps([
                self.lower(),
                self.y,
                self.proof,
                next.y.clone(),
                next.weak(o),
            ])
        };
        Self {
            x: self.x,
            y: next.y,
            strict,
            proof,
        }
    }

    // For positive w, reserve one strict copy and scale the weak remainder
    // by w-1. Multiplication unfolds to exactly that sum.
    fn scale(self, o: &NatOrder, w: u64) -> Self {
        if w == 1 {
            return self;
        }
        let k = NatLit(w - u64::from(self.strict)).expr();
        let scaled = o
            .scale
            .apps([self.x.clone(), self.y.clone(), k.clone(), self.weak(o)]);
        let proof = if self.strict {
            o.sum.apps([
                o.mul(k.clone(), self.x.clone()),
                o.mul(k, self.y.clone()),
                succ(&self.x),
                self.y.clone(),
                self.proof,
                scaled,
            ])
        } else {
            scaled
        };
        let times = |x| o.mul(NatLit(w).expr(), x);
        Self {
            x: times(self.x),
            y: times(self.y),
            strict: self.strict,
            proof,
        }
    }

    fn plus(self, o: &NatOrder, b: Self) -> Result<Self> {
        let x = o.add(self.x.clone(), b.x.clone());
        let y = o.add(self.y.clone(), b.y.clone());
        let proof = if !self.strict && b.strict {
            // Move the successor in a + S c to the outside by path induction.
            let left = o.add(self.x.clone(), succ(&b.x));
            let path = o.add_succ.apps([b.x.clone(), self.x.clone()]);
            let sum = o
                .sum
                .apps([succ(&b.x), b.y, self.x, self.y, self.proof, b.proof]);
            eliminate(
                Nat.expr(),
                left,
                o.le(Var(0).expr(), lift(&y, 1)?),
                sum,
                path,
            )?
        } else {
            o.sum.apps([
                b.x.clone(),
                b.y.clone(),
                self.lower(),
                self.y,
                self.proof,
                b.weak(o),
            ])
        };
        Ok(Self {
            x,
            y,
            strict: self.strict || b.strict,
            proof,
        })
    }
}

// Split only after validating edges in source order. Each subtree proves
// the relation between its original endpoints, including across Eq runs.
fn compose(o: &NatOrder, ty: &Expr, start: &Expr, steps: &[CalcStep]) -> Result<(CalcRel, Expr)> {
    match steps {
        [] => return Ok((Eq, refl(ty.clone(), start.clone()))),
        [s] => return Ok((s.rel, s.proof.clone())),
        _ => {}
    }
    let (left, right) = steps.split_at(steps.len() / 2);
    let mid = &left.last().unwrap().rhs;
    let end = &right.last().unwrap().rhs;
    let (a, p) = compose(o, ty, start, left)?;
    let (b, q) = compose(o, ty, mid, right)?;
    if a == Eq && b == Eq {
        let proof = trans(ty.clone(), start.clone(), mid.clone(), end.clone(), p, q)?;
        return Ok((Eq, proof));
    }
    let lhs = Bound::new(o, start.clone(), mid.clone(), a, p)?;
    let rhs = Bound::new(o, mid.clone(), end.clone(), b, q)?;
    let result = lhs.then(o, rhs);
    Ok((if result.strict { Lt } else { Le }, result.proof))
}

impl Simp<'_> {
    // Preserve the syntactic relation on inference, even if the proof's
    // original type computes to Unit or to a successor-shifted Le.
    fn ascribed(&self, goal: Expr, p: Expr) -> Proof {
        let proof = Lam(goal.clone(), Var(0).expr()).expr().app(p);
        self.check(goal, proof.clone())?;
        Ok(proof)
    }

    // Read named order heads before reduction loses the endpoints.
    fn relation(&self, o: &NatOrder, ty: &Expr) -> Result<Option<(CalcRel, Expr, Expr, Expr)>> {
        let (head, args) = ty.spine();
        if let [x, y] = args.as_slice()
            && let Some(rel) = o.relation(head)
        {
            return Ok(Some((rel, Nat.expr(), x.clone(), y.clone())));
        }
        if let Id(t, x, y) = &*self.whnf(ty)? {
            return Ok(Some((Eq, t.clone(), x.clone(), y.clone())));
        }
        Ok(None)
    }

    /// Compose a calculation, returning reflexivity for an empty slice.
    /// Eq is polymorphic. Order steps require Nat and the named Le/Lt types
    /// from the supplied installation. Mismatch indices start at zero.
    pub fn calc(&self, o: &NatOrder, start: &Expr, steps: &[CalcStep]) -> Proof {
        o.verify(self.env)?;
        let ty = self.infer(start)?;
        let mut current = start;
        // Inferring start checks the telescope once. A hypothesis already
        // has a checked domain, in the scope preceding its own binder.
        let same = |x: &Expr, y: &Expr| {
            if x == y {
                Ok(true)
            } else if x.loose_bvars() == 0 && y.loose_bvars() == 0 {
                self.env.def_eq(self.universes, x, y, FUEL)
            } else {
                self.convertible(x, y)
            }
        };
        for (step, s) in steps.iter().enumerate() {
            let actual = if let Var(i) = *s.proof {
                let offset = i as usize;
                let domain = self.ctx.iter().rev().nth(offset).ok_or(Error::Unbound(i))?;
                lift(domain, offset + 1)?
            } else {
                self.infer(&s.proof)?
            };
            let mismatch = || ProofError::Endpoint {
                step,
                expected: s.rel.goal(o, &ty, current, &s.rhs),
                actual: actual.clone(),
            };
            let (kind, t, x, y) = self.relation(o, &actual)?.ok_or_else(mismatch)?;
            if kind != s.rel || !same(&ty, &t)? {
                return Err(mismatch());
            }
            if !same(current, &x)? {
                return Err(ProofError::Gap {
                    step,
                    expected: current.clone(),
                    actual: x,
                });
            }
            if !same(&s.rhs, &y)? {
                return Err(ProofError::Endpoint {
                    step,
                    expected: s.rhs.clone(),
                    actual: y,
                });
            }
            current = &s.rhs;
        }
        let (rel, proof) = compose(o, &ty, start, steps)?;
        self.ascribed(rel.goal(o, &ty, start, current), proof)
    }

    /// Left-associated sum of explicit Nat hypotheses. Zero weights are
    /// checked but omitted, unit coefficients omit multiplication, and an
    /// empty sum proves 0 <= 0. A positive strict summand makes the sum strict.
    /// Returns Empty 0 for a definitionally false bound, a strict self-bound,
    /// or a strict cycle in the given order of scaled terms. Does no search
    /// for coefficients or permutations. Large numerals can exhaust kernel fuel.
    ///
    /// ```
    /// use heather_k1_tactics::{NatOrder, Simp};
    /// use k1::{Env, Node::*};
    /// let mut env = Env::default();
    /// let order = NatOrder::install(&mut env).unwrap();
    /// // x y (x < y)
    /// let ctx = [Nat.expr(), Nat.expr(), order.lt(Var(1).expr(), Var(0).expr())];
    /// let simp = Simp::in_context(&env, 0, &ctx);
    /// // 3*x < 3*y
    /// let proof = simp.linarith_chain(&order, vec![(3, Var(0).expr())]).unwrap();
    /// ```
    pub fn linarith_chain(&self, o: &NatOrder, terms: impl AsRef<[(u64, Expr)]>) -> Proof {
        o.verify(self.env)?;
        let mut total: Option<Bound> = None;
        let mut chain: Option<Bound> = None;
        for (step, (w, p)) in terms.as_ref().iter().enumerate() {
            let actual = self.infer(p)?;
            let Some((rel, ty, x, y)) = self.relation(o, &actual)? else {
                return Err(ProofError::NotEquality(step));
            };
            if !self.convertible(&ty, &Nat.expr())? {
                return Err(ProofError::Endpoint {
                    step,
                    expected: Nat.expr(),
                    actual: ty,
                });
            }
            if *w == 0 {
                continue;
            }
            let b = Bound::new(o, x, y, rel, p.clone())?.scale(o, *w);
            // For x < y <= x the summed sides x+y and y+x need not be
            // convertible. Keep a transitivity proof while endpoints join.
            chain = match chain {
                None if total.is_none() => Some(b.clone()),
                Some(a) if self.convertible(&a.y, &b.x)? => Some(a.then(o, b.clone())),
                _ => None,
            };
            total = Some(match total {
                None => b,
                Some(a) => a.plus(o, b)?,
            });
        }
        let Some(b) = total else {
            return self.ascribed(o.le(Zero.expr(), Zero.expr()), o.refl.app(Zero.expr()));
        };
        if let Some(path) = chain
            && path.strict
            && self.convertible(&path.x, &path.y)?
        {
            return self.ascribed(empty(), o.absurd.apps([path.y, path.proof]));
        }
        let goal = if b.strict {
            o.lt(b.x.clone(), b.y.clone())
        } else {
            o.le(b.x.clone(), b.y.clone())
        };
        if self.convertible(&goal, &empty())? {
            self.ascribed(empty(), b.proof)
        } else if self.convertible(&b.lower(), &succ(&b.y))? {
            self.ascribed(empty(), o.absurd.apps([b.y, b.proof]))
        } else {
            self.ascribed(goal, b.proof)
        }
    }
}
