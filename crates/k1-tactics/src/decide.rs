//! Bounded proof search. Split only singleton, non-indexed blocks with
//! nonrecursive fields. The recursor signature supplies each minor goal.
use super::*;
use k1::{Kind, LevelExpr as L};

fn var(i: usize) -> Expr {
    Var(i as u32).expr()
}

fn abstract_term(e: &Expr, needle: &Expr, depth: u32, fuel: &mut Fuel) -> Result<Expr> {
    fuel.tick()?;
    if e == &fuel.shift(needle, depth as usize, 0)? {
        return Ok(Var(depth).expr());
    }
    if e.loose_bvars() <= depth as u64 {
        return Ok(e.clone());
    }
    if let Var(i) = **e {
        return Ok(Var(i.checked_add(1).ok_or(Error::Overflow)?).expr());
    }
    fuel.enter()?;
    let node = e.map(
        fuel,
        |f, x, n| abstract_term(x, needle, depth + n, f),
        |_, l| Ok(l.clone()),
    )?;
    fuel.leave();
    Ok(node.expr())
}

// A type-valued test on Nat, true exactly below the threshold.
fn below(n: usize, x: Expr) -> Expr {
    let sort = Sort(L::zero()).expr();
    let step = if n == 1 {
        Empty(L::zero()).expr()
    } else {
        below(n - 1, var(1))
    };
    ElimNat(
        Lam(Nat.expr(), sort.clone()).expr(),
        Unit(L::zero()).expr(),
        Lam(Nat.expr(), Lam(sort, step).expr()).expr(),
        x,
    )
    .expr()
}

impl Simp<'_> {
    fn recursor(&self, ty: &Expr, level: L, motive: Expr) -> Result<(Expr, usize)> {
        let (head, args) = ty.spine();
        let Const(id, ls) = &**head else {
            return Err(Error::Mismatch);
        };
        if !matches!(self.env.decl(*id)?.kind, Kind::Ind) {
            return Err(Error::Mismatch);
        }
        let Kind::Ctor { rec, .. } = self.env.decl(id + 1)?.kind else {
            return Err(Error::Mismatch);
        };
        let Kind::Rec {
            params,
            prefix,
            indices: 0,
            ..
        } = self.env.decl(rec)?.kind
        else {
            return Err(Error::Mismatch);
        };
        let count = prefix.checked_sub(params + 1).ok_or(Error::Mismatch)?;
        if count > 32 || params != args.len() || rec != id + 1 + count as u32 {
            return Err(Error::Mismatch);
        }
        for j in 1..=count {
            let Kind::Ctor {
                rec: r, ref fields, ..
            } = self.env.decl(id + j as u32)?.kind
            else {
                return Err(Error::Mismatch);
            };
            if r != rec
                || fields
                    .iter()
                    .any(|f| matches!(f, k1::FieldDecl::Rec { .. }))
            {
                return Err(Error::Mismatch);
            }
        }
        let mut levels = ls.clone();
        levels.push(level);
        Ok((
            Const(rec, levels)
                .expr()
                .apps(args)
                .app(Lam(ty.clone(), motive).expr()),
            count,
        ))
    }

    fn absurd(&self, ty: &Expr, x: &Expr, y: &Expr, h: Expr) -> Result<Expr> {
        let ty = self.whnf(ty)?;
        let (x, y) = (self.whnf(x)?, self.whnf(y)?);
        if *ty == Nat {
            let number = |mut v: Expr| -> Result<usize> {
                for i in 0..=48 {
                    match &*v {
                        Zero => return Ok(i),
                        NatLit(n) => return Ok(i + (*n).min(49) as usize),
                        Succ(p) => v = self.whnf(p)?,
                        _ => return Err(Error::Mismatch),
                    }
                }
                Ok(49)
            };
            let (a, b) = (number(x.clone())?, number(y.clone())?);
            if a == b || a.min(b) >= 48 {
                return Err(Error::Mismatch);
            }
            let test = below(a.min(b) + 1, var(0));
            let (start, path) = if a < b {
                (x, h)
            } else {
                (y.clone(), sym(ty.clone(), x, y, h)?)
            };
            return eliminate(ty, start, test, Triv(L::zero()).expr(), path);
        }
        let a = head(&x).ok_or(Error::Mismatch)?;
        let b = head(&y).ok_or(Error::Mismatch)?;
        if a == b {
            return Err(Error::Mismatch);
        }
        let (mut test, count) = self.recursor(&ty, L::constant(1), Sort(L::zero()).expr())?;
        let base = head(&ty).ok_or(Error::Mismatch)?;
        if ![a, b].iter().all(|&i| i > base && i <= base + count as u32) {
            return Err(Error::Mismatch);
        }
        for i in 1..=count {
            let signature = self.infer(&test)?;
            let Pi(dom, _) = &*signature else {
                return Err(Error::Mismatch);
            };
            let mut dom = dom.clone();
            let mut fields = vec![];
            while let Pi(t, body) = &*dom {
                fields.push(t.clone());
                dom = body.clone();
            }
            let result = if base + i as u32 == a {
                Unit(L::zero())
            } else {
                Empty(L::zero())
            };
            test = test.app(bind(&fields, Lam, result.expr()));
        }
        eliminate(
            ty,
            x,
            lift(&test, 1)?.app(var(0)),
            Triv(L::zero()).expr(),
            h,
        )
    }

    /// Construct a proof without adding declarations to the kernel prefix.
    pub fn decide(&self, goal: &Expr) -> Result<Expr> {
        // Generalize equality hypotheses so a case split specializes their
        // endpoints as well as the conclusion. Keep all other indices fixed.
        let mut target = goal.clone();
        let mut paths = vec![];
        for (i, dom) in self.ctx.iter().rev().enumerate() {
            if matches!(**dom, Id(..)) && paths.len() < 8 {
                target = Pi(lift(dom, i + 1)?, lift(&target, 1)?).expr();
                paths.push(var(i));
            }
        }
        let proof = self
            .search(&target, 0, &mut 256)?
            .apps(paths.into_iter().rev());
        self.check(goal.clone(), proof.clone())?;
        Ok(proof)
    }

    fn search(&self, goal: &Expr, depth: usize, budget: &mut usize) -> Result<Expr> {
        if depth >= 24 || *budget == 0 {
            return Err(Error::Expected("decision budget exceeded"));
        }
        *budget -= 1;
        let goal = self.whnf(goal)?;
        if let Id(t, x, y) = &*goal
            && self.convertible(x, y)?
        {
            return Ok(refl(t.clone(), x.clone()));
        }
        if let Unit(l) = &*goal {
            return Ok(Triv(l.clone()).expr());
        }
        for (i, dom) in self.ctx.iter().rev().enumerate() {
            let t = lift(dom, i + 1)?;
            if t == goal || (matches!(*t, Id(..)) && self.convertible(&t, &goal)?) {
                return Ok(var(i));
            }
            if let Empty(l) = &*t {
                return Ok(
                    ElimEmpty(Lam(Empty(l.clone()).expr(), lift(&goal, 1)?).expr(), var(i)).expr(),
                );
            }
            if let Id(ty, x, y) = &*t
                && let Ok(empty) = self.absurd(ty, x, y, var(i))
            {
                return Ok(
                    ElimEmpty(Lam(Empty(L::zero()).expr(), lift(&goal, 1)?).expr(), empty).expr(),
                );
            }
        }

        // Expose a stuck match, then abstract a neutral scrutinee. This also
        // covers projections of finite products and calls returning Bool.
        let target = if let Id(t, x, y) = &*goal {
            Id(t.clone(), self.whnf(x)?, self.whnf(y)?).expr()
        } else {
            goal.clone()
        };
        let mut work = vec![target.clone()];
        let mut fuel = Fuel::new(16384);
        let mut candidates = vec![];
        while let Some(e) = work.pop() {
            fuel.tick()?;
            if matches!(*e, Var(_) | App(..) | Fst(_) | Snd(_)) && e.loose_bvars() != 0 {
                candidates.push(e.clone());
            }
            e.map(
                &mut work,
                |w, x, n| {
                    if n == 0 {
                        w.push(x.clone())
                    }
                    Ok(x.clone())
                },
                |_, l| Ok(l.clone()),
            )?;
        }
        candidates.sort_by_key(|e| !matches!(**e, Var(_)));
        let Sort(level) = &*self.whnf(&self.infer(&target)?)? else {
            return Err(Error::Mismatch);
        };
        for e in candidates.into_iter().take(128) {
            let ty = self.whnf(&self.infer(&e)?)?;
            if !matches!(head(&ty), Some(i) if matches!(self.env.decl(i)?.kind, Kind::Ind)) {
                continue;
            }
            let v = self.whnf(&e)?;
            if head(&v)
                .is_some_and(|i| self.env.decl(i).is_ok_and(|d| matches!(d.kind, Kind::Ctor { .. })))
            {
                continue;
            }
            if matches!(&**v.spine().0,Const(i,_) if matches!(self.env.decl(*i)?.kind,Kind::Rec { .. }))
            {
                continue;
            }
            let motive = abstract_term(&target, &e, 0, &mut fuel)?;
            let Ok((mut tree, count)) = self.recursor(&ty, level.clone(), motive) else {
                continue;
            };
            for _ in 0..count {
                let signature = self.infer(&tree)?;
                let Pi(branch, _) = &*signature else {
                    return Err(Error::Mismatch);
                };
                tree = tree.app(self.search(branch, depth + 1, budget)?);
            }
            return Ok(tree.app(e));
        }
        if let Pi(dom, body) = &*goal {
            let mut ctx = self.ctx.to_vec();
            ctx.push(dom.clone());
            let next = Simp::in_context(self.env, self.universes, &ctx);
            return Ok(Lam(dom.clone(), next.search(body, depth + 1, budget)?).expr());
        }
        Err(Error::Mismatch)
    }
}
