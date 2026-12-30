use super::*;

struct Constructor {
    term: Expr,
    fields: Vec<Option<Expr>>,
}

// K1 numbers mutual families first, then their constructors. Inspect the
// result family rather than assuming all constructors belong to one member.
fn enumerate(env: &dyn KernelEnv, ty: &Expr, fuel: u64) -> k1::Result<Vec<Constructor>> {
    let (head, args) = ty.spine();
    let Const(family, ls) = &**head else {
        return Ok(vec![]);
    };
    if !matches!(
        env.decl(*family)?.kind,
        k1::Kind::Ind | k1::Kind::Struct { .. }
    ) {
        return Ok(vec![]);
    }
    let mut f = k1::Fuel::new(fuel);
    let mut out = vec![];
    for id in *family as usize + 1..env.len() {
        f.tick()?;
        let entry = env.decl(id as u32)?;
        let count = match &entry.kind {
            k1::Kind::Ind => continue,
            k1::Kind::Ctor { fields, .. } => fields.len(),
            _ => break,
        };
        let mut result = &entry.ty;
        let mut arity = 0usize;
        while let Pi(_, b) = &**result {
            arity += 1;
            result = b;
        }
        if !matches!(**result.spine().0,Const(i,_) if i==*family) {
            continue;
        }
        let p = arity.checked_sub(count).ok_or(k1::Error::Mismatch)?;
        let params = args.get(..p).ok_or(k1::Error::Mismatch)?;
        let term = Const(id as u32, ls.clone())
            .expr()
            .apps(params.iter().cloned());
        let mut ty = f.levels(&entry.ty, ls)?;
        for arg in params {
            let Pi(_, b) = &*ty else {
                return Err(k1::Error::Mismatch);
            };
            ty = f.sub(b, arg)?;
        }
        let mut fields = vec![];
        let mut rest = &ty;
        for i in 0..count {
            let Pi(a, b) = &**rest else {
                return Err(k1::Error::Mismatch);
            };
            // A reference to an earlier field cannot escape as an ambient
            // handle. Independent fields may still mention outer locals.
            let independent = f.shift(a, 1, 0)? == f.shift(a, 1, i)?;
            fields.push(if independent {
                Some(f.replace(a, &vec![Zero.expr(); i], 0, 0)?)
            } else {
                None
            });
            rest = b;
        }
        out.push(Constructor { term, fields });
    }
    Ok(out)
}

// Only bind first-order variables. Never bring a target subterm out of
// a binder. Unconstrained arguments remain open for CompleteSlots.
fn matches_conclusion(
    pattern: &Expr,
    target: &Expr,
    slots: &mut [Option<Expr>],
    fuel: &mut k1::Fuel,
) -> k1::Result<bool> {
    fuel.tick()?;
    let mut visit = |p, t| matches_conclusion(p, t, slots, fuel);
    Ok(match (&**pattern, &**target) {
        (App(f, a), App(g, b)) => visit(f, g)? && visit(a, b)?,
        (Id(a, b, c), Id(x, y, z)) => visit(a, x)? && visit(b, y)? && visit(c, z)?,
        (Succ(a), Succ(b)) => visit(a, b)?,
        (Var(i), _) if (*i as usize) < slots.len() => {
            let index = slots.len() - 1 - *i as usize;
            slots[index].get_or_insert_with(|| target.clone()) == target
        }
        (Var(i), Var(j)) => i.checked_sub(slots.len() as u32) == Some(*j),
        _ => pattern.loose_bvars() == 0 && pattern == target,
    })
}

impl<H: Host> Run<'_, H> {
    pub(super) fn constructors(&mut self, s: &mut Session, ty: &Expr) -> Result<Expr> {
        let ty = self.whnf(ty)?;
        let mut results = vec![];
        for ctor in enumerate(self.host.context().0, &ty, self.fuel).map_err(kernel)? {
            self.step()?;
            let mut fields = vec![];
            for t in ctor.fields {
                self.step()?;
                let h = t.map(|e| s.intern(e)).transpose()?;
                fields.push(self.sym("FieldInfo::mk")?.app(self.option(Nat.expr(), h)?));
            }
            let head = self.option(Nat.expr(), Some(s.intern(ctor.term)?))?;
            results.push(
                self.sym("Constructor::mk")?
                    .apps([head, self.list(self.sym("FieldInfo")?, fields)?]),
            );
        }
        self.list(self.sym("Constructor")?, results)
    }

    pub(super) fn match_conclusion(
        &mut self,
        s: &mut Session,
        mut ty: &Expr,
        target: &Expr,
    ) -> Result<Expr> {
        let mut slots = vec![];
        while let Pi(_, tail) = &**ty {
            if slots.len() >= 32 {
                return Err("slot budget exhausted".into());
            }
            slots.push(None);
            ty = tail;
        }
        let slot_ty = self.sym("TypedSlots")?;
        if !matches_conclusion(ty, target, &mut slots, &mut k1::Fuel::new(self.fuel))
            .map_err(kernel)?
        {
            return self.option(slot_ty, None);
        }
        let expr = self.sym("Expr")?;
        let mut quoted = vec![];
        for slot in slots {
            let q = match slot {
                Some(e) => Some(self.sym("Hd")?.app(s.intern(e)?)),
                None => None,
            };
            quoted.push(self.option(expr.clone(), q)?);
        }
        let list = self.list(self.sym("Option")?.app(expr), quoted)?;
        self.option(slot_ty, Some(self.sym("TypedSlots::mk")?.app(list)))
    }

    pub(super) fn complete(
        &mut self,
        s: &mut Session,
        slots: &Expr,
        proof: &Expr,
        ty: &Expr,
        goal: &Expr,
    ) -> Result<Expr> {
        let goal = self.whnf(goal)?;
        let (op, fs) = goal.spine();
        let [target, _] = fs.as_slice() else {
            return Err("invalid goal".into());
        };
        if !self.is(op, "GoalInfo::mk") {
            return Err("invalid goal".into());
        }
        let target = s.get(self.number(target)?)?;
        let ty = s.get(self.number(ty)?)?;
        let p = self.elaborate(s, proof, &mut vec![], 64)?;
        let slots = self.whnf(slots)?;
        let (op, fs) = slots.spine();
        let [list] = fs.as_slice() else {
            return Err("invalid slots".into());
        };
        if !self.is(op, "TypedSlots::mk") {
            return Err("invalid slots".into());
        }
        let mut tail = list.clone();
        let mut args = vec![];
        loop {
            let list = self.whnf(&tail)?;
            let (op, fs) = list.spine();
            match fs.as_slice() {
                [_] if self.is(op, "Nil") => break,
                [_, slot, next] if self.is(op, "Cons") && args.len() < 32 => {
                    let slot = self.whnf(slot)?;
                    let (op, fs) = slot.spine();
                    args.push(match fs.as_slice() {
                        [_] if self.is(op, "None") => None,
                        [_, q] if self.is(op, "Some") => {
                            Some(self.elaborate(s, q, &mut vec![], 64)?)
                        }
                        _ => return Err("invalid slot".into()),
                    });
                    tail = next.clone();
                }
                _ => return Err("invalid slot list".into()),
            }
        }
        let (env, levels, ctx) = self.host.context();
        let simp = Simp::in_context(env, levels, ctx);
        let result = match simp.check(ty, p.clone()) {
            Ok(()) => fill(&simp, p, &args, &target, &mut self.left).map_err(kernel)?,
            Err(k1::Error::Mismatch) => None,
            Err(e) => return Err(kernel(e)),
        };
        let q = result
            .map(|e| Ok::<_, String>(self.sym("Hd")?.app(s.intern(e)?)))
            .transpose()?;
        self.option(self.sym("Expr")?, q)
    }
}

// Re-infer every prefix so later slots see the instantiated dependent
// domain. Missing arguments search innermost-first with bounded backtracking.
fn fill(
    simp: &Simp<'_>,
    p: Expr,
    args: &[Option<Expr>],
    target: &Expr,
    left: &mut usize,
) -> k1::Result<Option<Expr>> {
    *left = left.checked_sub(1).ok_or(k1::Error::Fuel)?;
    let Some((arg, rest)) = args.split_first() else {
        return match simp.check(target.clone(), p.clone()) {
            Ok(()) => Ok(Some(p)),
            Err(k1::Error::Mismatch) => Ok(None),
            Err(e) => Err(e),
        };
    };
    let ty = simp.infer(&p)?;
    let ty = simp
        .env
        .whnf_in(simp.universes, simp.ctx, &ty, crate::FUEL)?;
    let Pi(domain, _) = &*ty else { return Ok(None) };
    let count = if arg.is_some() { 1 } else { simp.ctx.len() };
    for i in 0..count {
        *left = left.checked_sub(1).ok_or(k1::Error::Fuel)?;
        let x = arg.clone().unwrap_or_else(|| Var(i as u32).expr());
        match simp.check(domain.clone(), x.clone()) {
            Ok(()) => {
                if let Some(result) = fill(simp, p.app(x), rest, target, left)? {
                    return Ok(Some(result));
                }
            }
            Err(k1::Error::Mismatch) => continue,
            Err(e) => return Err(e),
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use k1::{Decl, FieldDecl::Plain};
    fn v(i: u32) -> Expr {
        Var(i).expr()
    }

    #[test]
    fn repeated_slots_and_outer_variables() {
        let ty = Id(Nat.expr(), v(1), v(1)).expr();
        let mut slots = [None, None];
        let mut fuel = k1::Fuel::new(100);
        let goal = Id(Nat.expr(), v(0), v(0)).expr();
        assert!(matches_conclusion(&ty, &goal, &mut slots, &mut fuel).unwrap());
        assert_eq!(slots, [Some(v(0)), None]);
        let bad = Id(Nat.expr(), v(0), v(1)).expr();
        assert!(!matches_conclusion(&ty, &bad, &mut slots, &mut fuel).unwrap());
        assert!(matches_conclusion(&v(2), &v(0), &mut slots, &mut fuel).unwrap());
    }

    #[test]
    fn parameterized_constructor_and_dependent_slots() {
        let mut env = k1::Draft::default();
        let n = Nat.expr();
        let d = Decl::IndBlock(k1::IndBlock {
            eta: true,
            univ_params: 0,
            params: vec![Sort(LevelExpr::zero()).expr()],
            members: vec![k1::IndDecl {
                indices: vec![],
                sort: LevelExpr::zero(),
                ctors: vec![k1::CtorDecl {
                    fields: vec![Plain(v(0)), Plain(Id(v(1), v(0), v(0)).expr()), Plain(v(2))],
                    result_indices: vec![],
                }],
            }],
        });
        env.add(&d, crate::FUEL).unwrap();
        let target = Const(0, vec![]).expr().app(n.clone());
        let cs = enumerate(&env, &target, crate::FUEL).unwrap();
        assert_eq!(cs.len(), 1);
        assert_eq!(cs[0].fields, [Some(n.clone()), None, Some(n.clone())]);
        let ctx = [n.clone(), Id(n.clone(), v(0), v(0)).expr(), n.clone()];
        let simp = Simp::in_context(&env, 0, &ctx);
        // First try the innermost Nat. Only the outer one has a local path.
        let args = [None, None, Some(v(0))];
        let p = fill(&simp, cs[0].term.clone(), &args, &target, &mut 128)
            .unwrap()
            .unwrap();
        assert_eq!(p, cs[0].term.apps([v(2), v(1), v(0)]));
        assert!(fill(&simp, cs[0].term.clone(), &args, &target, &mut 1).is_err());
        let proof = Decl::Def {
            univ_params: 0,
            reducible: false,
            ty: bind(&ctx, target, false),
            body: bind(&ctx, p, true),
        };
        k1::wire::replay(&k1::wire::encode(&[d, proof]).unwrap(), Default::default()).unwrap();
    }
}
