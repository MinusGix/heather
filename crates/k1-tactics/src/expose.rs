use super::*;
use k1::{FieldDecl, Kind};

// Contract only head lambdas. In particular, do not whnf the selected
// minor: its head may be the next fold, or a named function simp needs.
pub(super) fn beta(mut e: Expr, fuel: &mut Fuel) -> Result<Expr> {
    loop {
        fuel.tick()?;
        let (h, args) = e.spine();
        let (Lam(_, body), Some((a, rest))) = (&**h, args.split_first()) else {
            return Ok(e);
        };
        fuel.charge(args.len())?;
        e = fuel.sub(body, a)?.apps(rest.iter().cloned());
    }
}

impl Simp<'_> {
    /// Unfold exactly `steps` reducible heads from `names`, contracting head
    /// lambdas after each step. Returns the endpoint and a proof from `start`.
    pub fn unfold_eq(&self, start: &Expr, names: &[u32], steps: usize) -> Result<(Expr, Expr)> {
        let ty = self.infer(start)?;
        let mut fuel = Fuel::new(FUEL);
        for id in names {
            fuel.tick()?;
            if !matches!(self.env.decl(*id)?.kind, Kind::Def(_)) {
                return Err(Error::Expected("reducible definition"));
            }
        }
        let mut end = start.clone();
        for _ in 0..steps {
            fuel.tick()?;
            let (head, args) = end.spine();
            fuel.charge(names.len())?;
            let Const(id, levels) = &**head else {
                return Err(Error::Expected("definition at head"));
            };
            if !names.contains(id) {
                return Err(Error::Expected("selected definition at head"));
            }
            let Kind::Def(body) = &self.env.decl(*id)?.kind else {
                unreachable!()
            };
            end = beta(fuel.levels(body, levels)?.apps(args), &mut fuel)?;
        }
        let proof = refl(ty.clone(), start.clone());
        self.check(Id(ty, start.clone(), end.clone()).expr(), proof.clone())?;
        Ok((end, proof))
    }

    /// Expose one layer of named reducible definitions at existing application
    /// sites, inside out. Supports Nat and indexed first-order inductive folds.
    /// Newly generated terms (including recursive calls) are never revisited.
    /// The budget counts simp rewrites. Expansion has its own shared kernel Fuel.
    pub fn expose(&mut self, goal: &Expr, names: &[u32], budget: usize) -> Result<Expr> {
        self.residual = None;
        self.infer(goal)?;
        let Id(t, l, r) = &**goal else {
            return Err(Error::Expected("Id"));
        };
        for id in names {
            if !matches!(self.env.decl(*id)?.kind, Kind::Def(_)) {
                return Err(Error::Expected("reducible definition"));
            }
        }
        let mut fuel = Fuel::new(FUEL);
        let left = self.expand(l, names, &mut fuel)?;
        let right = self.expand(r, names, &mut fuel)?;
        let proof = self.simp_eq(&Id(t.clone(), left, right).expr(), budget)?;
        self.check(goal.clone(), proof.clone())?;
        Ok(proof)
    }

    fn expand(&self, e: &Expr, names: &[u32], fuel: &mut Fuel) -> Result<Expr> {
        fuel.enter()?;
        fuel.tick()?;
        let (h, mut args) = e.spine();
        for arg in &mut args {
            *arg = self.expand(arg, names, fuel)?;
        }
        fuel.leave();
        if let Succ(a) = &**h {
            fuel.enter()?;
            let a = self.expand(a, names, fuel)?;
            fuel.leave();
            return Ok(Succ(a).expr());
        }
        let call = h.apps(args.iter().cloned());
        let Const(id, ls) = &**h else { return Ok(call) };
        fuel.charge(names.len())?;
        if !names.contains(id) {
            return Ok(call);
        }
        let Kind::Def(body) = &self.env.decl(*id)?.kind else {
            unreachable!()
        };
        let def = fuel.levels(body, ls)?;
        let unfolded = beta(def.apps(args.iter().cloned()), fuel)?;
        // Keep the surface name on recursive tails only if re-expansion gives
        // exactly the IH. Exclude arguments applied to the fold result.
        let tail = |x: &Expr,
                    t: &Expr,
                    indices: &[Expr],
                    suffix: usize,
                    ih: Expr,
                    fuel: &mut Fuel|
         -> Result<Expr> {
            if let Some(n) = args.len().checked_sub(suffix)
                && let Some((last, front)) = args[..n].split_last()
                && last == t
                && front.len() >= indices.len()
            {
                let sub = front[..front.len() - indices.len()]
                    .iter()
                    .chain(indices)
                    .cloned()
                    .chain([x.clone()]);
                if beta(def.apps(sub.clone()), fuel)? == ih {
                    return Ok(h.apps(sub));
                }
            }
            Ok(ih)
        };
        let (head, spine) = unfolded.spine();
        if let ElimNat(m, z, s, t) = &**head {
            let branch = match &**t {
                Zero | NatLit(0) => z.clone(),
                Succ(_) | NatLit(_) => {
                    let x = match &**t {
                        Succ(x) => x.clone(),
                        NatLit(i) => NatLit(i - 1).expr(),
                        _ => unreachable!(),
                    };
                    let ih = ElimNat(m.clone(), z.clone(), s.clone(), x.clone()).expr();
                    s.apps([x.clone(), tail(&x, t, &[], spine.len(), ih, fuel)?])
                }
                _ => return Ok(call),
            };
            return beta(branch.apps(spine), fuel);
        }
        let Const(rec, _) = &**head else {
            return Ok(unfolded);
        };
        let Kind::Rec {
            params,
            prefix,
            indices,
            ..
        } = self.env.decl(*rec)?.kind
        else {
            return Ok(unfolded);
        };
        let major = prefix + indices;
        let Some(t) = spine.get(major) else {
            return Ok(call);
        };
        let (ctor, values) = t.spine();
        let Const(id, levels) = &**ctor else {
            return Ok(call);
        };
        let Kind::Ctor {
            rec: r,
            minor,
            fields,
        } = &self.env.decl(*id)?.kind
        else {
            return Ok(call);
        };
        if r != rec || values.len() != params + fields.len() {
            return Ok(call);
        }
        let mut branch = spine[*minor].apps(values[params..].iter().cloned());
        for (j, field) in fields.iter().enumerate() {
            if let FieldDecl::Rec {
                tele,
                indices,
                member,
            } = field
            {
                if !tele.is_empty() || *member != 0 {
                    return Ok(call);
                }
                // Recursive field indices see parameters and earlier fields.
                let before = params + j;
                let x = &values[before];
                let mut child = Vec::new();
                for index in indices {
                    let index = fuel.levels(index, levels)?;
                    child.push(fuel.replace(&index, &values[..before], 0, 0)?);
                }
                let ih = head
                    .apps(spine[..prefix].iter().chain(&child).cloned())
                    .app(x.clone());
                branch = branch.app(tail(x, t, &child, spine.len() - major - 1, ih, fuel)?);
            }
        }
        beta(branch.apps(spine[major + 1..].iter().cloned()), fuel)
    }
}
