use super::*;
use k1::Kind;

/// Positions are zero-based. Assignments pair de Bruijn indices with constructors.
#[derive(Debug, PartialEq, Eq)]
pub enum ProofError {
    Kernel(Error),
    NotEquality(usize),
    NotBinary(u32),
    Duplicate(u32),
    Counterexample(Vec<(u32, Expr)>),
    Gap {
        step: usize,
        expected: Expr,
        actual: Expr,
    },
    Endpoint {
        step: usize,
        expected: Expr,
        actual: Expr,
    },
    Rewrite {
        step: usize,
        residual: Expr,
        occurrence: usize,
    },
    NoMatch {
        step: usize,
        lhs: Expr,
    },
}

impl From<Error> for ProofError {
    fn from(e: Error) -> Self {
        Self::Kernel(e)
    }
}

type Proof = std::result::Result<Expr, ProofError>;

impl Simp<'_> {
    /// Compare open endpoints under the same telescope used to check proofs.
    pub fn convertible(&self, x: &Expr, y: &Expr) -> Result<bool> {
        if x == y { return Ok(true) }
        if let Some(compact) = CompactCtx::for_terms(self.ctx, &[x, y]) {
            let x = compact.remap(x);
            let y = compact.remap(y);
            return self.env.def_eq_in(self.universes, &compact.ctx, &x, &y, FUEL);
        }
        self.env.def_eq_in(self.universes, self.ctx, x, y, FUEL)
    }

    pub(super) fn whnf(&self, e: &Expr) -> Result<Expr> {
        if let Some(compact) = CompactCtx::for_terms(self.ctx, &[e]) {
            let e = compact.remap(e);
            let out = self.env.whnf_in(self.universes, &compact.ctx, &e, FUEL)?;
            return Ok(compact.unmap(&out));
        }
        self.env.whnf_in(self.universes, self.ctx, e, FUEL)
    }

    /// Split unparameterized two-point inductives in order, first constructor first.
    /// The telescope stays fixed even at leaves, so indices never need renumbering.
    pub fn finite_cases(&self, goal: &Expr, vars: &[u32]) -> Proof {
        let Id(..) = &**goal else {
            return Err(Error::Expected("Id").into());
        };
        let sort = self.infer(goal)?;
        let Sort(level) = &*sort else {
            return Err(Error::Expected("Sort").into());
        };
        let mut splits = vec![];
        for (pos, &i) in vars.iter().enumerate() {
            if vars[..pos].contains(&i) {
                return Err(ProofError::Duplicate(i));
            }
            let ty = self.whnf(&self.infer(&Var(i).expr())?)?;
            let Const(id, ls) = &*ty else {
                return Err(ProofError::NotBinary(i));
            };
            // A singleton block lays out the type, both constructors, then Rec.
            let rec = id.checked_add(3).ok_or(Error::Overflow)?;
            let binary = self.env.decl(rec).is_ok_and(|d| {
                matches!(
                    d.kind,
                    Kind::Rec {
                        params: 0,
                        indices: 0,
                        prefix: 3,
                        ..
                    }
                )
            });
            let nullary = |j| {
                self.env.decl(id + j).is_ok_and(|d| {
                    matches!(&d.kind, Kind::Ctor { rec: r, fields, .. } if *r == rec && fields.is_empty())
                })
            };
            if !matches!(self.env.decl(*id)?.kind, Kind::Ind)
                || !binary
                || !nullary(1)
                || !nullary(2)
            {
                return Err(ProofError::NotBinary(i));
            }
            let mut levels = ls.clone();
            levels.push(level.clone());
            splits.push((i, ty, Const(rec, levels).expr()));
        }
        let proof = self.split(goal, &splits, &mut vec![], &mut Fuel::new(FUEL))?;
        self.check(goal.clone(), proof.clone())?;
        Ok(proof)
    }

    fn split(
        &self,
        goal: &Expr,
        splits: &[(u32, Expr, Expr)],
        assignment: &mut Vec<(u32, Expr)>,
        fuel: &mut Fuel,
    ) -> Proof {
        fuel.tick()?;
        let Some(((i, ty, rec), rest)) = splits.split_first() else {
            let Id(t, x, y) = &**goal else {
                return Err(Error::Expected("Id").into());
            };
            if !self.convertible(x, y)? {
                return Err(ProofError::Counterexample(assignment.clone()));
            }
            return Ok(refl(t.clone(), x.clone()));
        };
        let Const(id, ls) = &**ty else { unreachable!() };
        // Abstract i, shifting all other free variables past the new binder.
        let mut args = vec![Var(0).expr()];
        args.extend((1..=*i).rev().map(|j| Var(j).expr()));
        let body = fuel.replace(goal, &args, args.len() + 1, 0)?;
        let mut tree = rec.app(Lam(ty.clone(), body).expr());
        fuel.enter()?;
        for j in 1..=2 {
            let value = Const(id + j, ls.clone()).expr();
            assignment.push((*i, value.clone()));
            let branch = fuel.replace(goal, &[value], 1, *i as usize)?;
            tree = tree.app(self.split(&branch, rest, assignment, fuel)?);
            assignment.pop();
        }
        fuel.leave();
        Ok(tree.app(Var(*i).expr()))
    }

    /// Use each local path once, in order, at the first exact occurrence on
    /// the left of the goal. Shares simp's nondependent congruence traversal.
    pub fn rewrite_exact(&mut self, goal: &Expr, proofs: &[Expr]) -> Proof {
        self.infer(goal)?;
        let Id(t, start, end) = &**goal else {
            return Err(Error::Expected("Id").into());
        };
        let mut x = start.clone();
        let mut path = refl(t.clone(), x.clone());
        let mut work = Fuel::new(FUEL);
        for (step, p) in proofs.iter().enumerate() {
            let law = self.whnf(&self.infer(p)?)?;
            let Id(_, lhs, rhs) = &*law else {
                return Err(Error::Expected("local equality").into());
            };
            let rule = Exact {
                lhs: lhs.clone(),
                rhs: rhs.clone(),
                proof: p.clone(),
            };
            let Some((y, q)) = self.step(&x, &mut work, Some(&rule))? else {
                return Err(ProofError::NoMatch {
                    step,
                    lhs: lhs.clone(),
                });
            };
            path = trans(t.clone(), start.clone(), x, y.clone(), path, q)?;
            x = y;
        }
        if !self.convertible(end, &x)? {
            return Err(ProofError::Endpoint {
                step: proofs.len(),
                expected: end.clone(),
                actual: x,
            });
        }
        self.check(goal.clone(), path.clone())?;
        Ok(path)
    }
}

impl Simp<'_> {
    /// Given Result proofs in increasing destination order, prove an equality
    /// reading each destination once from the final state. Result's first
    /// projection proves s(d) = value, its second proves s(j) = r(j) given
    /// lower(d,j). Supply previous(d) and weaken(d,j,lt) as core functions.
    /// For a Pi goal with bound lower(d,j), compose the second projections
    /// for all j below the start. Direct preservation proofs also work here.
    pub fn frame(
        &mut self,
        goal: &Expr,
        results: &[Expr],
        previous: &Expr,
        weaken: &Expr,
    ) -> Proof {
        self.infer(goal)?;
        if results.is_empty() {
            return Err(Error::Expected("nonempty Result chain").into());
        }
        let target = self.whnf(goal)?;
        if let Pi(dom, rest) = &*target {
            return self.preserve(goal, dom, rest, results, weaken);
        }
        let mut reads = Vec::new();
        let mut destinations: Vec<Expr> = Vec::new();
        for (step, p) in results.iter().enumerate() {
            let value = Fst(p.clone()).expr();
            let law = self.whnf(&self.infer(&value)?)?;
            let Id(_, read, _) = &*law else {
                return Err(Error::Expected("Result value equality").into());
            };
            let App(_, d) = &**read else {
                return Err(Error::Expected("register read").into());
            };
            if let Some(last) = destinations.last() {
                let expected = Succ(last.clone()).expr();
                if !self.convertible(&expected, d)? {
                    return Err(ProofError::Gap {
                        step,
                        expected,
                        actual: d.clone(),
                    });
                }
            }
            destinations.push(d.clone());
            reads.push((read.clone(), value));
        }
        let mut paths = vec![];
        for (i, (read, value)) in reads.into_iter().enumerate() {
            let d = &destinations[i];
            let mut lt = previous.app(d.clone());
            let mut expected = read;
            let mut steps = vec![value];
            for j in i + 1..results.len() {
                let p = Snd(results[j].clone()).expr().apps([d.clone(), lt.clone()]);
                let law = self.whnf(&self.infer(&p)?)?;
                let Id(_, lhs, rhs) = &*law else {
                    return Err(Error::Expected("preservation equality").into());
                };
                if !self.convertible(&expected, rhs)? {
                    return Err(ProofError::Endpoint {
                        step: j,
                        expected,
                        actual: rhs.clone(),
                    });
                }
                expected = lhs.clone();
                steps.push(p);
                lt = weaken.apps([destinations[j].clone(), d.clone(), lt]);
            }
            paths.extend(steps.into_iter().rev());
        }
        self.rewrite_exact(&target, &paths)
    }

    // Under j and lt, compose newest-to-oldest while weakening lt forwards.
    fn preserve(
        &self,
        goal: &Expr,
        dom: &Expr,
        rest: &Expr,
        results: &[Expr],
        weaken: &Expr,
    ) -> Proof {
        let mut ctx = self.ctx.to_vec();
        ctx.push(dom.clone());
        let rest = Simp::in_context(self.env, self.universes, &ctx).whnf(rest)?;
        let Pi(bound, body) = &*rest else {
            return Err(Error::Expected("lower bound").into());
        };
        let App(lower, index) = &**bound else {
            return Err(Error::Expected("lower(d,j)").into());
        };
        let App(_, start) = &**lower else {
            return Err(Error::Expected("lower(d,j)").into());
        };
        if index != &Var(0).expr() {
            return Err(Error::Expected("lower(d,j)").into());
        }
        ctx.push(bound.clone());
        let inner = Simp::in_context(self.env, self.universes, &ctx);
        let target = inner.whnf(body)?;
        let Id(t, final_read, initial_read) = &*target else {
            return Err(Error::Expected("preservation equality").into());
        };
        let j = Var(1).expr();
        let mut d = lift(start, 1)?;
        let mut lt = Var(0).expr();
        let mut current = initial_read.clone();
        let mut proof = refl(t.clone(), current.clone());
        for (step, p) in results.iter().enumerate() {
            let path = match &*self.whnf(&self.infer(p)?)? {
                Sigma(..) => Snd(p.clone()).expr(),
                Pi(..) => p.clone(),
                _ => return Err(Error::Expected("Result or preservation").into()),
            };
            let at_j = lift(&path, 2)?.app(j.clone());
            let ty = inner.whnf(&inner.infer(&at_j)?)?;
            let Pi(actual, _) = &*ty else {
                return Err(Error::Expected("lower bound").into());
            };
            let expected = inner.infer(&lt)?;
            if !inner.convertible(&expected, actual)? {
                return Err(ProofError::Gap {
                    step,
                    expected,
                    actual: actual.clone(),
                });
            }
            let next = at_j.app(lt.clone());
            let law = inner.whnf(&inner.infer(&next)?)?;
            let Id(_, lhs, rhs) = &*law else {
                return Err(Error::Expected("preservation equality").into());
            };
            if !inner.convertible(&current, rhs)? {
                return Err(ProofError::Endpoint {
                    step,
                    expected: current,
                    actual: rhs.clone(),
                });
            }
            proof = trans(
                t.clone(),
                lhs.clone(),
                current,
                initial_read.clone(),
                next,
                proof,
            )?;
            current = lhs.clone();
            lt = lift(weaken, 2)?.apps([d.clone(), j.clone(), lt]);
            d = Succ(d).expr();
        }
        if !inner.convertible(final_read, &current)? {
            return Err(ProofError::Endpoint {
                step: results.len(),
                expected: final_read.clone(),
                actual: current,
            });
        }
        let proof = Lam(dom.clone(), Lam(bound.clone(), proof).expr()).expr();
        self.check(goal.clone(), proof.clone())?;
        Ok(proof)
    }
}

impl Simp<'_> {
    fn check_step(
        &self,
        step: usize,
        from: &Expr,
        to: &Expr,
        p: &Expr,
    ) -> std::result::Result<(), ProofError> {
        let ty = self.whnf(&self.infer(p)?)?;
        let Id(_, x, y) = &*ty else {
            return Err(ProofError::NotEquality(step));
        };
        if !self.convertible(from, x)? {
            return Err(ProofError::Gap {
                step,
                expected: from.clone(),
                actual: x.clone(),
            });
        }
        if !self.convertible(to, y)? {
            return Err(ProofError::Endpoint {
                step,
                expected: to.clone(),
                actual: y.clone(),
            });
        }
        Ok(())
    }

    /// Compose (next endpoint, proof) pairs in order, checking both ends
    /// up to kernel conversion. An empty calculation proves reflexivity.
    pub fn chain_eq(&self, start: &Expr, steps: &[(Expr, Expr)]) -> Proof {
        let ty = self.infer(start)?;
        let mut current = start;
        let mut path = None;
        for (i, (next, p)) in steps.iter().enumerate() {
            self.infer(next)?;
            self.check_step(i, current, next, p)?;
            path = Some(match path {
                None => p.clone(),
                Some(q) => trans(
                    ty.clone(),
                    start.clone(),
                    current.clone(),
                    next.clone(),
                    q,
                    p.clone(),
                )?,
            });
            current = next;
        }
        let proof = path.unwrap_or_else(|| refl(ty.clone(), start.clone()));
        self.check(Id(ty, start.clone(), current.clone()).expr(), proof.clone())?;
        Ok(proof)
    }

    /// For equal heads, supply one path per syntactically differing argument,
    /// left to right. Each changed position must admit a nondependent context.
    /// Errors use argument indices, including unchanged positions.
    pub fn congr_args(&self, goal: &Expr, proofs: &[Expr]) -> Proof {
        self.infer(goal)?;
        let Id(ty, lhs, rhs) = &**goal else {
            return Err(Error::Expected("Id").into());
        };
        let (head, mut args) = lhs.spine();
        let (other, targets) = rhs.spine();
        if head != other || args.len() != targets.len() {
            return Err(Error::Expected("same head and arity").into());
        }
        let mut paths = proofs.iter();
        let mut proof = refl(ty.clone(), lhs.clone());
        for (i, y) in targets.into_iter().enumerate() {
            let x = &args[i];
            if x == &y {
                continue;
            }
            let p = paths.next().ok_or(Error::Expected("argument proof"))?;
            self.check_step(i, x, &y, p)?;
            // J extends the existing path directly, with one hole at i.
            let mut call = lift(head, 1)?;
            for (j, a) in args.iter().enumerate() {
                call = call.app(if i == j { Var(0).expr() } else { lift(a, 1)? });
            }
            let end = Id(lift(ty, 1)?, lift(lhs, 1)?, call).expr();
            proof = eliminate(self.infer(x)?, x.clone(), end, proof, p.clone())?;
            args[i] = y;
        }
        if paths.next().is_some() {
            return Err(Error::Expected("no extra argument proofs").into());
        }
        self.check(goal.clone(), proof.clone())?;
        Ok(proof)
    }
}

impl Simp<'_> {
    /// Close function equality by kernel conversion (including eta) alone.
    pub fn ext_pi(&self, goal: &Expr) -> Result<Expr> {
        let Id(ty, f, _) = &**goal else {
            return Err(Error::Expected("Id"));
        };
        if !matches!(*self.whnf(ty)?, Pi(..)) {
            return Err(Error::Expected("Pi"));
        }
        let proof = refl(ty.clone(), f.clone());
        self.check(goal.clone(), proof.clone())?;
        Ok(proof)
    }

    /// For p, q : Sigma A B, supply h : p.1 = q.1 and a path from
    /// transport B h p.2 to q.2 (transport as in [rewrite_eq]).
    pub fn ext_sigma(&self, goal: &Expr, first: &Expr, second: &Expr) -> Result<Expr> {
        self.infer(goal)?;
        let Id(ty, p, q) = &**goal else {
            return Err(Error::Expected("Id"));
        };
        let Sigma(a, b) = &*self.whnf(ty)? else {
            return Err(Error::Expected("Sigma"));
        };
        let x = Fst(p.clone()).expr();
        let y = Fst(q.clone()).expr();
        let family = Lam(a.clone(), b.clone()).expr();
        let transport = |depth, end, path| {
            rewrite_eq(
                lift(a, depth)?,
                lift(&x, depth)?,
                end,
                path,
                lift(&family, depth)?,
                lift(&Snd(p.clone()).expr(), depth)?,
            )
        };

        // Induct on h with motive (y, h) ↦ p = (y, transport B h p.2).
        // At reflexivity the pair contracts to p by Sigma eta.
        let path_ty = Id(lift(a, 1)?, lift(&x, 1)?, Var(0).expr()).expr();
        let pair = Pair(
            lift(ty, 2)?,
            Var(1).expr(),
            transport(2, Var(1).expr(), Var(0).expr())?,
        )
        .expr();
        let conclusion = Id(lift(ty, 2)?, lift(p, 2)?, pair).expr();
        let motive = Lam(a.clone(), Lam(path_ty, conclusion).expr()).expr();
        let base = refl(ty.clone(), p.clone());
        let along = J(motive, base, first.clone()).expr();

        // Now vary only the second component in the fixed fiber B(q.1).
        let moved = transport(0, y.clone(), first.clone())?;
        let pair = Pair(lift(ty, 1)?, lift(&y, 1)?, Var(0).expr()).expr();
        let end = Id(lift(ty, 1)?, lift(p, 1)?, pair).expr();
        let proof = eliminate(family.app(y), moved, end, along, second.clone())?;
        self.check(goal.clone(), proof.clone())?;
        Ok(proof)
    }
}
