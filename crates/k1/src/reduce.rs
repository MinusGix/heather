use super::*;

const MAX_PENDING: usize = 1 << 18;

impl Checker<'_> {
    /// Call by name. Demand only the head and saturated eliminator targets.
    /// Arithmetic shortcuts must preserve discarded arguments' laziness.
    pub(super) fn whnf(&mut self, e: &Expr) -> Result<Expr> {
        self.f.enter()?;
        let result = self.whnf_inner(e);
        self.f.leave();
        result
    }
    fn whnf_inner(&mut self, e: &Expr) -> Result<Expr> {
        let mut cur = e.clone();
        let mut stack = vec![];
        // Each suspended eliminator owns its unapplied arguments. Descent
        // costs a head tick and each frame resumes at most once. Bound heap
        // nesting separately from the 160 recursive Rust calls.
        let mut pending = Vec::new();
        'reduce: loop {
            self.f.tick()?;
            let target = match &*cur {
                App(f, a) => {
                    stack.push(a.clone());
                    cur = f.clone();
                    continue;
                }
                Lam(_, body) if !stack.is_empty() => {
                    cur = self.f.sub(body, &stack.pop().unwrap())?;
                    continue;
                }
                Const(i, ls) => match &self.env.lookup(&self.pending, *i)?.kind {
                    Kind::Def(body) => {
                        cur = self.f.levels(body, ls)?;
                        continue;
                    }
                    Kind::Rec {
                        prefix, indices, ..
                    } => stack.iter().rev().nth(prefix + indices),
                    Kind::StructProj { params: target, .. } | Kind::Proj { target, .. } => stack.iter().rev().nth(*target),
                    _ => None,
                },
                Fst(t)
                | Snd(t)
                | UnsquashEmpty(t)
                | J(_, _, t)
                | ElimSquash(_, _, t)
                | ElimNat(_, _, _, t) => Some(t),
                _ => None,
            };
            if let Some(t) = target {
                if pending.len() >= MAX_PENDING {
                    return Err(Error::Depth);
                }
                let t = t.clone();
                pending.push((cur, stack));
                cur = t;
                stack = vec![];
                continue;
            }
            loop {
                let scrut = cur.apps(stack.into_iter().rev());
                let Some(frame) = pending.pop() else {
                    return Ok(scrut);
                };
                (cur, stack) = frame;
                if let Some(next) = self.resume(&cur, &mut stack, &scrut)? {
                    cur = next;
                    continue 'reduce;
                }
                // Stuck: retain the original operand, as for neutral spines.
            }
        }
    }

    fn resume(&mut self, head: &Expr, stack: &mut Vec<Expr>, scrut: &Expr) -> Result<Option<Expr>> {
        Ok(Some(match (&**head, &**scrut) {
            (Const(id, ls), _) => {
                self.f.charge(stack.len())?;
                stack.reverse();
                let step = self.iota(*id, ls, stack, scrut)?;
                stack.reverse();
                let Some((value, used)) = step else {
                    return Ok(None);
                };
                stack.truncate(stack.len() - used);
                value
            }
            (Fst(_), Pair(_, x, _))
            | (Snd(_), Pair(_, _, x))
            | (UnsquashEmpty(_), MkSquash(_, x)) => x.clone(),
            (J(_, b, _), Refl(..)) => b.clone(),
            (ElimSquash(_, b, _), MkSquash(_, x)) => b.app(x.clone()),
            (ElimNat(_, b, _, _), Zero | NatLit(0)) => b.clone(),
            (ElimNat(m, b, s, _), t) => {
                self.f.charge(t.bulk())?;
                let pred = match t {
                    Succ(x) => x.clone(),
                    _ => match t.pred() {
                        Some(x) => x,
                        None => return Ok(None),
                    },
                };
                s.app(pred.clone())
                    .app(ElimNat(m.clone(), b.clone(), s.clone(), pred).expr())
            }
            _ => return Ok(None),
        }))
    }

    /// Only saturated eliminators can fire. No rule for a bare Corec.
    pub(super) fn iota(
        &mut self,
        id: u32,
        ls: &[L],
        args: &[Expr],
        scrut: &Expr,
    ) -> Result<Option<(Expr, usize)>> {
        let (pos, projection) = match self.env.lookup(&self.pending, id)?.kind {
            Kind::Rec {
                prefix, indices, ..
            } => (prefix + indices, false),
            Kind::StructProj { params: target, .. } | Kind::Proj { target, .. } => (target, true),
            _ => return Ok(None),
        };
        let (h, values) = scrut.spine();
        let Const(i, levels) = &**h else {
            return Ok(None);
        };
        let value = if let Kind::StructProj { ctor, params, field } = self.env.lookup(&self.pending, id)?.kind {
            if ctor != *i { return Ok(None); }
            values[params + field].clone()
        } else if projection {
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
                // The levels of the producer, like its parameters. The last one is the state's.
                let (_, levels) = levels.split_last().ok_or(Error::Level)?;
                self.f
                    .recursive(tele, indices, &actual, levels, &builder, &step)?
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
        eta: false,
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
