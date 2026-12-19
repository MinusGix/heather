//! Weak-head computation for elaborated terms, including unresolved holes.
//! Keep the computation rules in sync with K1 reduce.rs. Only declaration
//! metadata and metered substitutions are needed here.
use super::*;
use k::FieldDecl;

impl Elab<'_> {
    fn scrutinee(&self, t: &E) -> Result<E> {
        self.enter()?;
        let result = self.whnf(t);
        self.depth.set(self.depth.get() - 1);
        result
    }

    // Arguments are in stack order, with the first argument at the end.
    pub(super) fn iota(&self, head: &E, args: &[E]) -> Result<Option<(E, usize)>> {
        let v = match &**head {
            Fst(t) | Snd(t) => {
                let pair = self.scrutinee(t)?;
                let Pair(_, a, b) = &*pair else {
                    return Ok(None);
                };
                if matches!(**head, Fst(_)) {
                    a.clone()
                } else {
                    b.clone()
                }
            }
            J(_, b, t) if matches!(*self.scrutinee(t)?, Refl(..)) => b.clone(),
            ElimSquash(_, _, t) | UnsquashEmpty(t) => {
                let packed = self.scrutinee(t)?;
                let MkSquash(_, x) = &*packed else {
                    return Ok(None);
                };
                if let ElimSquash(_, b, _) = &**head {
                    b.app(x.clone())
                } else {
                    x.clone()
                }
            }
            ElimNat(m, b, s, t) => {
                let pred = match &*self.scrutinee(t)? {
                    Zero | NatLit(0) => return Ok(Some((b.clone(), 0))),
                    Succ(x) => x.clone(),
                    NatLit(n) => NatLit(n - 1).expr(),
                    _ => return Ok(None),
                };
                s.app(pred.clone())
                    .app(ElimNat(m.clone(), b.clone(), s.clone(), pred).expr())
            }
            Const(id, ls) => return self.nominal_iota(*id, ls, args),
            _ => return Ok(None),
        };
        Ok(Some((v, 0)))
    }

    fn nominal_iota(&self, id: u32, ls: &[L], args: &[E]) -> Result<Option<(E, usize)>> {
        let Ok(entry) = self.module.env.decl(id) else {
            return Ok(None);
        };
        let (pos, projection) = match entry.kind {
            Kind::Rec {
                prefix, indices, ..
            } => (prefix + indices, false),
            Kind::Proj { target, .. } => (target, true),
            _ => return Ok(None),
        };
        let Some(t) = args.iter().rev().nth(pos) else {
            return Ok(None);
        };
        let scrut = self.scrutinee(t)?;
        let (h, values) = scrut.spine();
        let Const(i, levels) = &**h else {
            return Ok(None);
        };
        let Ok(value_entry) = self.module.env.decl(*i) else {
            return Ok(None);
        };
        let mut fuel = self.work.borrow_mut();
        fuel.charge(1 + values.len() + pos)?;
        let value = if projection {
            let Kind::Proj {
                corec,
                field,
                ref shape,
                ..
            } = entry.kind
            else {
                unreachable!()
            };
            let Kind::Corec { params, fields } = value_entry.kind else {
                return Ok(None);
            };
            if corec != *i || values.len() < params + fields + 2 {
                return Ok(None);
            }
            let prefix = params + 1 + fields;
            let step = values[params + 1 + field].apps(values[prefix..].iter().cloned());
            if let FieldDecl::Rec { tele, indices, .. } = shape {
                let mut actual = values[..params].to_vec();
                actual.extend_from_slice(&values[prefix..values.len() - 1]);
                let builder = h.apps(values[..prefix].iter().cloned());
                recursive(&mut fuel, tele, indices, &actual, ls, &builder, &step)?
            } else {
                step
            }
        } else {
            let Kind::Rec {
                first,
                params,
                prefix,
                ..
            } = entry.kind
            else {
                unreachable!()
            };
            let Kind::Ctor {
                rec,
                minor,
                ref fields,
            } = value_entry.kind
            else {
                return Ok(None);
            };
            if rec != id || values.len() != params + fields.len() {
                return Ok(None);
            }
            let mut result = args[args.len() - 1 - minor].apps(values[params..].iter().cloned());
            for (j, field) in fields.iter().enumerate() {
                if let FieldDecl::Rec {
                    member,
                    tele,
                    indices,
                } = field
                {
                    fuel.charge(prefix + ls.len())?;
                    let rec = Const(first + u32::from(*member), ls.to_vec())
                        .expr()
                        .apps(args.iter().rev().take(prefix).cloned());
                    let before = params + j;
                    let ih = recursive(
                        &mut fuel,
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

// For both IHs and recursive observations, build
// λ xs. builder (indices xs) (child xs), preserving dependent domains.
fn recursive(
    fuel: &mut Fuel,
    tele: &[E],
    indices: &[E],
    actual: &[E],
    levels: &[L],
    builder: &E,
    child: &E,
) -> Result<E> {
    let n = tele.len();
    let mut domains = vec![];
    for (j, t) in tele.iter().enumerate() {
        let t = fuel.levels(t, levels)?;
        domains.push(fuel.replace(&t, actual, 0, j)?)
    }
    let mut body = fuel.shift(builder, n, 0)?;
    for t in indices {
        let t = fuel.levels(t, levels)?;
        body = body.app(fuel.replace(&t, actual, 0, n)?)
    }
    let value = fuel.shift(child, n, 0)?.apps((0..n).rev().map(var));
    Ok(bind(&domains, body.app(value), true))
}
