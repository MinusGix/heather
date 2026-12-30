//! Signed linear forms over a nominal two-constructor Int. A form denotes
//! pos - neg. Comparison moves negative summands across the inequality.
//! No subtraction on Nat, sign guesses, or trusted translations are needed.
use super::*;

#[derive(Clone, Debug)]
pub enum Linear {
    /// De Bruijn index among Int variables only (0 is innermost).
    Var(u32),
    OfNat(u64),
    NegSucc(u64),
    Add(Box<Self>, Box<Self>),
    Sub(Box<Self>, Box<Self>),
    Scale(i64, Box<Self>),
}

#[derive(Clone, Debug)]
pub enum Constraint {
    Le(Linear, Linear),
    Lt(Linear, Linear),
    Eq(Linear, Linear),
    Ne(Linear, Linear),
    False,
}

/// The first ID is the Int family, followed by OfNat, NegSucc and its recursor.
#[derive(Clone, Debug)]
pub struct IntOrder {
    first: u32,
    laws: NatPrelude,
}

impl IntOrder {
    /// Install after the Nat laws. Include the returned declaration in replay.
    pub fn install(env: &mut Draft, laws: &NatPrelude) -> Result<(Self, Decl)> {
        laws.verify_draft(env)?;
        let ctor = k1::CtorDecl {
            fields: vec![k1::FieldDecl::Plain(n())],
            result_indices: vec![],
        };
        let decl = Decl::IndBlock(k1::IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![],
            members: vec![k1::IndDecl {
                indices: vec![],
                sort: LevelExpr::zero(),
                ctors: vec![ctor.clone(), ctor],
            }],
        });
        let first = env.add(&decl, 1_000_000)?.start;
        Ok((
            Self {
                first,
                laws: laws.clone(),
            },
            decl,
        ))
    }
    pub fn int(&self) -> Expr {
        c(self.first)
    }
    pub fn of_nat(&self, x: Expr) -> Expr {
        c(self.first + 1).app(x)
    }
    pub fn neg_succ(&self, x: Expr) -> Expr {
        c(self.first + 2).app(x)
    }

    fn parts(&self, x: Expr) -> (Expr, Expr) {
        let rec = Const(self.first + 3, vec![LevelExpr::zero()])
            .expr()
            .app(lam(self.int(), n()));
        let part = |a, b| rec.apps([lam(n(), a), lam(n(), b), x.clone()]);
        (part(v(0), z()), part(z(), s(v(0))))
    }
    fn plus(&self, x: Expr, y: Expr) -> Expr {
        c(self.laws.add).apps([x, y])
    }
    pub fn i_le(&self, x: Expr, y: Expr) -> Expr {
        let (a, b) = self.parts(x);
        let (d, e) = self.parts(y);
        c(self.laws.le).apps([self.plus(a, e), self.plus(d, b)])
    }

    fn lower(
        &self,
        t: &Linear,
        vars: u32,
        depth: u32,
        fuel: &mut k1::Fuel,
    ) -> Result<(Expr, Expr)> {
        fuel.tick()?;
        let next = depth.checked_sub(1).ok_or(Fuel)?;
        use Linear::*;
        Ok(match t {
            Var(i) if *i < vars => (v(2 * i + 1), v(2 * i)),
            Var(_) => return Err(Unsupported),
            OfNat(i) => (literal((*i).into())?, z()),
            NegSucc(i) => (z(), literal(i128::from(*i) + 1)?),
            Add(x, y) | Sub(x, y) => {
                let (a, b) = self.lower(x, vars, next, fuel)?;
                let (mut d, mut e) = self.lower(y, vars, next, fuel)?;
                if matches!(t, Sub(..)) {
                    std::mem::swap(&mut d, &mut e);
                }
                (self.plus(a, d), self.plus(b, e))
            }
            Scale(k, x) => {
                let (a, b) = self.lower(x, vars, next, fuel)?;
                let m = c(self.laws.mul).app(literal(k.unsigned_abs().into())?);
                if *k < 0 {
                    (m.app(b), m.app(a))
                } else {
                    (m.app(a), m.app(b))
                }
            }
        })
    }

    fn relation(&self, t: &Constraint, vars: u32, fuel: &mut k1::Fuel) -> Result<Expr> {
        use Constraint::*;
        let (x, y) = match t {
            Le(x, y) | Lt(x, y) | Eq(x, y) | Ne(x, y) => (x, y),
            False => return Ok(bot()),
        };
        let (a, b) = self.lower(x, vars, 64, fuel)?;
        let (d, e) = self.lower(y, vars, 64, fuel)?;
        let (l, r) = (self.plus(a, e), self.plus(d, b));
        Ok(match t {
            Le(..) => c(self.laws.le).apps([l, r]),
            Lt(..) => c(self.laws.lt).apps([l, r]),
            Eq(..) => eq(l, r),
            Ne(..) => pi(eq(l, r), bot()),
            False => unreachable!(),
        })
    }

    /// Prove a signed sequent. Eq and Ne compare values by cross sums.
    /// The stronger Nat theorem quantifies over independent parts. Its
    /// countermodels need not be canonical so do not expose their indices.
    pub fn int_omega(
        &self,
        env: &dyn k1_tactics::KernelEnv,
        vars: u32,
        hypotheses: &[Constraint],
        goal: &Constraint,
        fuel: u64,
    ) -> Result<Decl> {
        self.laws.verify_with(|id| env.decl(id))?;
        if !matches!(env.decl(self.first)?.kind, k1::Kind::Ind)
            || !matches!(env.decl(self.first + 3)?.kind, k1::Kind::Rec { .. })
            || !(1..=2).all(|i| {
                env.decl(self.first + i).is_ok_and(|d| {
                    matches!(
                        &d.kind,
                        k1::Kind::Ctor { rec, fields, .. }
                            if *rec == self.first + 3
                                && fields.as_slice() == [k1::FieldDecl::Plain(n())]
                    )
                })
            })
        {
            return Err(Unsupported);
        }
        if vars > 64 || hypotheses.len() + 2 * vars as usize > 128 {
            return Err(Fuel);
        }
        let mut f = k1::Fuel::new(fuel);
        let params = vec![n(); 2 * vars as usize];
        let mut ctx = params.clone();
        for (i, h) in hypotheses.iter().enumerate() {
            let r = self.relation(h, vars, &mut f)?;
            ctx.push(f.shift(&r, i, 0)?);
        }
        let r = self.relation(goal, vars, &mut f)?;
        let target = f.shift(&r, hypotheses.len(), 0)?;
        let theorem = prove(&self.laws, &ctx, &target, fuel).map_err(|e| match e {
            Unproved(_) => Unproved(None),
            e => e,
        })?;
        let Decl::Def { body, .. } = theorem else {
            return Err(Unsupported);
        };
        let mut ty = bind(&ctx[params.len()..], target, pi);
        // Replace each pair of Nat binders with its Int projections.
        let mut args = Vec::new();
        for i in (0..vars).rev() {
            let (a, b) = self.parts(v(i));
            args.extend([a, b]);
        }
        ty = f.replace(&ty, &args, vars as usize, 0)?;
        // Preserve actual constructor endpoints in atomic comparisons.
        let atom = |t: &Linear| match t {
            Linear::Var(i) => Some(v(*i)),
            Linear::OfNat(k) => Some(self.of_nat(NatLit(*k).expr())),
            Linear::NegSucc(k) => Some(self.neg_succ(NatLit(*k).expr())),
            _ => None,
        };
        if hypotheses.is_empty()
            && let Constraint::Le(x, y) = goal
            && let (Some(x), Some(y)) = (atom(x), atom(y))
        {
            ty = self.i_le(x, y);
        }
        let ints = vec![self.int(); vars as usize];
        let d = Decl::Def {
            univ_params: 0,
            reducible: false,
            ty: bind(&ints, ty, pi),
            body: bind(&ints, body.apps(args), lam),
        };
        env.check_decl(&d, fuel)?;
        Ok(d)
    }
}

#[cfg(test)]
mod tests {
    use super::{Constraint, IntOrder, Linear, NatPrelude};
    use Constraint::*;
    use Linear::{Add, NegSucc, OfNat, Scale, Sub, Var};
    const F: u64 = 10_000_000;

    #[test]
    fn signed_replay() {
        let mut env = k1::Draft::default();
        let (l, mut ds) = NatPrelude::install_with_decls(&mut env).unwrap();
        let (o, d) = IntOrder::install(&mut env, &l).unwrap();
        ds.push(d);
        let plus = |x, y| Add(Box::new(x), Box::new(y));
        let sub = |x, y| Sub(Box::new(x), Box::new(y));
        let zero = OfNat(0);
        let (a, b, c) = (Var(2), Var(1), Var(0));
        for (vars, hs, g) in [
            (0, vec![], Le(NegSucc(4), OfNat(3))),
            (1, vec![], Le(c.clone(), c.clone())),
            (
                2,
                vec![Le(zero.clone(), b.clone()), Le(zero.clone(), c.clone())],
                Le(zero.clone(), plus(b.clone(), c.clone())),
            ),
            (
                3,
                vec![Le(a.clone(), plus(b.clone(), c.clone()))],
                Le(sub(a, b), c.clone()),
            ),
            (1, vec![Eq(Scale(2, Box::new(c.clone())), OfNat(3))], False),
        ] {
            let d = o.int_omega(&env, vars, &hs, &g, F).unwrap();
            env.add(&d, F).unwrap();
            ds.push(d);
        }
        assert!(o.int_omega(&env, 1, &[], &Le(zero, c), F).is_err());
        assert!(
            o.int_omega(&env, 0, &[], &Le(OfNat(0), NegSucc(0)), F)
                .is_err()
        );
        let bytes = k1::wire::encode(&ds).unwrap();
        let checked = k1::wire::replay(&bytes, Default::default()).unwrap();
        assert_eq!(env.len(), checked.len());
        for i in 0..env.len() {
            assert!(!matches!(
                checked.decl(i as u32).unwrap().kind,
                k1::Kind::Axiom
            ));
        }
    }
}
