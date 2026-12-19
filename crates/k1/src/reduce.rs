use super::*;

impl Checker<'_> {
    pub(super) fn whnf(&mut self, e: &Expr) -> Result<Expr> {
        self.f.enter()?;
        let result = self.whnf_inner(e);
        self.f.leave();
        result
    }
    fn whnf_inner(&mut self, e: &Expr) -> Result<Expr> {
        let mut cur = e.clone();
        let mut stack = vec![];
        loop {
            self.f.tick()?;
            cur = match &*cur {
                App(f, a) => {
                    stack.push(a.clone());
                    f.clone()
                }
                Lam(_, body) if !stack.is_empty() => self.f.sub(body, &stack.pop().unwrap())?,
                Const(i, ls) => {
                    let kind = &self.env.lookup(&self.pending, *i)?.kind;
                    if let Kind::Def(body) = kind {
                        self.f.levels(body, ls)?
                    } else if !matches!(kind, Kind::Rec { .. } | Kind::Proj { .. }) {
                        break;
                    } else {
                        // Prepay the reversals and drain, including retained arguments.
                        self.f.charge(stack.len())?;
                        stack.reverse();
                        let Some((v, used)) = self.iota(*i, ls, &stack)? else {
                            return Ok(cur.apps(stack));
                        };
                        stack.drain(..used);
                        stack.reverse();
                        v
                    }
                }
                Fst(p) | Snd(p) => {
                    let pair = self.whnf(p)?;
                    let Pair(_, a, b) = &*pair else { break };
                    if matches!(&*cur, Fst(_)) {
                        a.clone()
                    } else {
                        b.clone()
                    }
                }
                J(_, b, t) => {
                    if !matches!(&*self.whnf(t)?, Refl(..)) {
                        break;
                    }
                    b.clone()
                }
                ElimSquash(_, b, t) => {
                    let packed = self.whnf(t)?;
                    let MkSquash(_, x) = &*packed else { break };
                    b.app(x.clone())
                }
                UnsquashEmpty(t) => {
                    let packed = self.whnf(t)?;
                    let MkSquash(_, x) = &*packed else { break };
                    x.clone()
                }
                ElimNat(m, b, s, t) => {
                    let scrut = self.whnf(t)?;
                    let pred = match &*scrut {
                        Zero | NatLit(0) => {
                            cur = b.clone();
                            continue;
                        }
                        Succ(x) => x.clone(),
                        NatLit(n) => NatLit(n - 1).expr(),
                        _ => break,
                    };
                    s.app(pred.clone())
                        .app(ElimNat(m.clone(), b.clone(), s.clone(), pred).expr())
                }
                _ => break,
            }
        }
        Ok(cur.apps(stack.into_iter().rev()))
    }

    /// Only saturated eliminators can fire. No rule for a bare Corec.
    fn iota(&mut self, id: u32, ls: &[L], args: &[Expr]) -> Result<Option<(Expr, usize)>> {
        let (pos, projection) = match self.env.lookup(&self.pending, id)?.kind {
            Kind::Rec {
                prefix, indices, ..
            } => (prefix + indices, false),
            Kind::Proj { target, .. } => (target, true),
            _ => return Ok(None),
        };
        let Some(t) = args.get(pos) else {
            return Ok(None);
        };
        let scrut = self.whnf(t)?;
        let (h, values) = scrut.spine();
        let Const(i, levels) = &**h else {
            return Ok(None);
        };
        let value = if projection {
            let Kind::Proj {
                corec,
                field,
                ref shape,
                ..
            } = self.env.lookup(&self.pending, id)?.kind
            else {
                unreachable!()
            };
            let Kind::Corec { params, fields } = self.env.lookup(&self.pending, *i)?.kind else {
                return Ok(None);
            };
            if corec != *i {
                return Ok(None);
            }
            let prefix = params + 1 + fields;
            let step = values[params + 1 + field].apps(values[prefix..].iter().cloned());
            if let FieldDecl::Rec { tele, indices, .. } = shape {
                let mut actual = values[..params].to_vec();
                actual.extend_from_slice(&values[prefix..values.len() - 1]);
                let builder = h.apps(values[..prefix].iter().cloned());
                self.f
                    .recursive(tele, indices, &actual, ls, &builder, &step)?
            } else {
                step
            }
        } else {
            let Kind::Rec {
                first,
                params,
                prefix,
                ..
            } = self.env.lookup(&self.pending, id)?.kind
            else {
                unreachable!()
            };
            let Kind::Ctor {
                rec,
                minor,
                ref fields,
            } = self.env.lookup(&self.pending, *i)?.kind
            else {
                return Ok(None);
            };
            if rec != id {
                return Ok(None);
            }
            let mut result = args[minor].apps(values[params..].iter().cloned());
            for (j, field) in fields.iter().enumerate() {
                if let FieldDecl::Rec {
                    member,
                    tele,
                    indices,
                } = field
                {
                    let rec = Const(first + u32::from(*member), ls.to_vec())
                        .expr()
                        .apps(args[..prefix].iter().cloned());
                    let before = params + j;
                    let ih = self.f.recursive(
                        tele,
                        indices,
                        &values[..before],
                        levels,
                        &rec,
                        &values[before],
                    )?;
                    result = result.app(ih)
                }
            }
            result
        };
        Ok(Some((value, pos + 1)))
    }
}
impl Fuel {
    // For both IHs and recursive observations, build
    // λ xs. builder (indices xs) (child xs), preserving dependent domains.
    fn recursive(
        &mut self,
        tele: &[Expr],
        indices: &[Expr],
        actual: &[Expr],
        levels: &[L],
        builder: &Expr,
        child: &Expr,
    ) -> Result<Expr> {
        let n = tele.len();
        let mut domains = vec![];
        for (j, t) in tele.iter().enumerate() {
            let t = self.levels(t, levels)?;
            domains.push(self.replace(&t, actual, 0, j)?)
        }
        let mut body = self.shift(builder, n, 0)?;
        for t in indices {
            let t = self.levels(t, levels)?;
            body = body.app(self.replace(&t, actual, 0, n)?)
        }
        let value = self.shift(child, n, 0)?.apps((0..n).rev().map(var));
        Ok(nominal::bind(&domains, body.app(value), true))
    }
}

#[test]
fn repeated_iota_pays_for_retained_arguments() {
    let mut env = Env::default();
    let block = Decl::IndBlock(IndBlock {
        univ_params: 0,
        params: vec![],
        members: vec![IndDecl {
            indices: vec![],
            sort: L::zero(),
            ctors: vec![CtorDecl {
                fields: vec![],
                result_indices: vec![],
            }],
        }],
    });
    env.add(&block, 100_000).unwrap();
    // Exercise reduction directly so type inference cannot exhaust the budget first.
    let head = (0..16).fold(Zero.expr(), |minor, _| {
        Const(2, vec![L::zero()])
            .expr()
            .apps([Nat.expr(), minor, Const(1, vec![]).expr()])
    });
    let term = head.apps(vec![Zero.expr(); 64]);
    assert_eq!(env.checker(0, 400).whnf(&term), Err(Error::Fuel));
    assert_eq!(
        env.checker(0, 10_000).whnf(&term),
        Ok(Zero.expr().apps(vec![Zero.expr(); 64]))
    );
}
