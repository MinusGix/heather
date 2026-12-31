use super::*;

impl Simp<'_> {
    // Instantiate conclusion variables first, then discharge remaining
    // premise binders from the local context, in telescope order.
    fn apply_fact(&self, goal: &Expr, proof: &Expr) -> Result<Expr> {
        let mut ty = self.infer_known(proof)?;
        let mut result = &ty;
        let mut n = 0;
        while let Pi(_, body) = &**result {
            result = body;
            n += 1;
        }
        let mut slots = vec![None; n];
        let matched = match (&**result, &**goal) {
            (Id(t, x, y), Id(u, a, b)) => {
                matches_term(Names(self.env), t, u, &mut slots)
                    && matches_term(Names(self.env), x, a, &mut slots)
                    && matches_term(Names(self.env), y, b, &mut slots)
            }
            _ => matches_term(Names(self.env), result, goal, &mut slots),
        };
        if !matched {
            return Err(Error::Mismatch);
        }
        let mut p = proof.clone();
        let mut fuel = Fuel::new(FUEL);
        for slot in slots.into_iter().rev() {
            let Pi(dom, body) = &*ty else {
                return Err(Error::Mismatch);
            };
            let mut arg = slot;
            if arg.is_none() {
                for (i, t) in self.ctx.iter().rev().enumerate() {
                    if lift(t, i + 1)? == *dom {
                        arg = Some(Var(i as u32).expr());
                        break;
                    }
                }
            }
            let a = arg.ok_or(Error::Mismatch)?;
            ty = fuel.sub(body, &a)?;
            p = p.app(a);
        }
        self.check(goal.clone(), p.clone())?;
        Ok(p)
    }

    // Explore both orientations of local equalities. Each edge carries a
    // congruence proof for one occurrence. The visited set bounds cycles.
    fn local_paths(&mut self, goal: &Expr) -> Result<Expr> {
        let Id(ty, left, right) = &**goal else {
            return Err(Error::Mismatch);
        };
        let mut edges = vec![];
        for (i, dom) in self.ctx.iter().rev().enumerate().take(32) {
            if !matches!(**dom, Id(..)) {
                continue;
            }
            let path = Var(i as u32).expr();
            let lifted = lift(dom, i + 1)?;
            let Id(t, x, y) = &*lifted else {
                return Err(Error::Mismatch);
            };
            let back = sym(t.clone(), x.clone(), y.clone(), path.clone())?;
            edges.push(Exact {
                lhs: x.clone(),
                rhs: y.clone(),
                proof: path,
            });
            edges.push(Exact {
                lhs: y.clone(),
                rhs: x.clone(),
                proof: back,
            });
        }
        let mut seen = k1::hash::HashSet::from_iter([left.clone()]);
        let mut todo =
            std::collections::VecDeque::from([(left.clone(), refl(ty.clone(), left.clone()))]);
        let mut fuel = Fuel::new(32768);
        while let Some((x, p)) = todo.pop_front() {
            for rule in &edges {
                let Some((y, q)) = self.step(&x, &mut fuel, Some(rule))? else {
                    continue;
                };
                if !seen.insert(y.clone()) {
                    continue;
                }
                let next = trans(ty.clone(), left.clone(), x.clone(), y.clone(), p.clone(), q)?;
                if self.convertible(&y, right)? {
                    self.check(goal.clone(), next.clone())?;
                    return Ok(next);
                }
                if seen.len() >= 32 {
                    return Err(Error::Mismatch);
                }
                todo.push_back((y, next));
            }
        }
        Err(Error::Mismatch)
    }

    /// Combine indexed rewrites, local paths and bounded case analysis.
    pub fn grind(&mut self, goal: &Expr, facts: &[Expr], defs: &[u32]) -> Result<Expr> {
        for fact in facts {
            if let Ok(proof) = self.apply_fact(goal, fact) {
                return Ok(proof);
            }
            // Not every implication is an oriented first-order rule.
            let _ = self.insert_proof(fact.clone());
        }
        if !self.rules.is_empty()
            && let Ok(p) = self.simp_eq(goal, 64)
        {
            return Ok(p);
        }
        if !defs.is_empty() && !self.rules.is_empty() {
            let wrappers: Vec<_> = defs
                .iter()
                .copied()
                .filter(|id| !self.rules.contains_key(id))
                .collect();
            if !wrappers.is_empty()
                && let Ok(p) = self.expose(goal, &wrappers, 64)
            {
                return Ok(p);
            }
        }
        if let Ok(p) = self.local_paths(goal) {
            return Ok(p);
        }
        // rw also sees through transparent wrappers and can transport
        // along a local path whose left side is a variable.
        for fact in facts.iter().take(64) {
            for reverse in [false, true] {
                let step = RwStep {
                    proof: fact.clone(),
                    reverse,
                    occ: None,
                };
                if let Ok(p) = self.rw(goal, &[step]) {
                    return Ok(p);
                }
            }
        }
        self.decide(goal)
    }
}
