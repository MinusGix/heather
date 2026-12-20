use super::*;

impl<H: Host> Run<'_, H> {
    pub(super) fn infer_in(&self, t: &Expr, extra: &[(usize, Expr)]) -> Result<Expr> {
        let (env, levels, ctx) = self.host.context();
        let closed = extra
            .iter()
            .rev()
            .fold(t.clone(), |body, (_, ty)| Lam(ty.clone(), body).expr());
        let mut ty = env
            .infer(levels, &bind(ctx, closed, true), self.fuel)
            .map_err(kernel)?;
        for _ in 0..ctx.len() + extra.len() {
            let Pi(_, b) = &*ty else {
                return Err("invalid telescope".into());
            };
            ty = b.clone();
        }
        Ok(ty)
    }

    pub(super) fn elaborate(
        &mut self,
        s: &Session,
        q: &Expr,
        locals: &mut Vec<(usize, Expr)>,
        depth: usize,
    ) -> Result<Expr> {
        let depth = depth.checked_sub(1).ok_or("quote too deep")?;
        let q = self.whnf(q)?;
        let (op, fields) = q.spine();
        match fields.as_slice() {
            [id] if self.is(op, "Global") => {
                let i = u32::try_from(self.number(id)?).map_err(|_| "global overflow")?;
                let arity = self.host.context().0.decl(i).map_err(kernel)?.univ_params;
                Ok(Const(i, vec![LevelExpr::zero(); arity.into()]).expr())
            }
            [id] if self.is(op, "Hd") => {
                let i = self.number(id)?;
                if let Some(j) = locals.iter().rev().position(|p| p.0 == i) {
                    return Ok(Var(j as u32).expr());
                }
                let (e, n) = if let Some((binder, body)) = s.state.bodies.get(&i) {
                    if locals.first().map(|p| p.0) != Some(*binder) {
                        return Err("out-of-scope body".into());
                    }
                    (body.clone(), locals.len() - 1)
                } else {
                    (s.get(i)?, locals.len())
                };
                k1::Fuel::new(self.fuel).shift(&e, n, 0).map_err(kernel)
            }
            [n] if self.is(op, "NatLit") => Ok(num(self.number(n)?)),
            [f, x] if self.is(op, "App") => {
                let x = self.elaborate(s, x, locals, depth)?;
                // Infer the common implicit type parameter in f<Blank>(x).
                let fun = self.whnf(f)?;
                let (h, args) = fun.spine();
                if self.is(h, "App")
                    && let [g, hole] = args.as_slice()
                {
                    let hole = self.whnf(hole)?;
                    if self.is(&hole, "Blank") {
                        let ty = self.infer_in(&x, locals)?;
                        return Ok(self.elaborate(s, g, locals, depth)?.apps([ty, x]));
                    }
                }
                Ok(self.elaborate(s, &fun, locals, depth)?.app(x))
            }
            [id, body] if self.is(op, "PiExpr") || self.is(op, "LamExpr") => {
                let id = self.number(id)?;
                if locals.iter().any(|p| p.0 == id) {
                    return Err("duplicate binder".into());
                }
                let ty = s.state.binders.get(&id).ok_or("unknown binder")?;
                let ty = k1::Fuel::new(self.fuel)
                    .shift(ty, locals.len(), 0)
                    .map_err(kernel)?;
                locals.push((id, ty.clone()));
                let body = self.elaborate(s, body, locals, depth)?;
                locals.pop();
                let ctor = if self.is(op, "PiExpr") { Pi } else { Lam };
                Ok(ctor(ty, body).expr())
            }
            [x, y] if self.is(op, "Equation") => {
                let x = self.elaborate(s, x, locals, depth)?;
                let ty = self.infer_in(&x, locals)?;
                Ok(Id(ty, x, self.elaborate(s, y, locals, depth)?).expr())
            }
            _ => Err("invalid or incomplete quotation".into()),
        }
    }
}
