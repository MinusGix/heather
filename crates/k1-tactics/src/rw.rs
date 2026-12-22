use super::*;

/// Apply a proof of a (possibly Pi-quantified) equality once.
#[derive(Clone, Debug)]
pub struct RwStep {
    pub proof: Expr,
    /// Match the right side of the rule and replace it with the left.
    pub reverse: bool,
    /// Zero-based preorder across left then right endpoints of Id,
    /// or across the whole goal for other types.
    /// None selects the first. Only when neither endpoint (or the whole
    /// non-Id goal) has any visible matches, retry in preorder with up to
    /// 32 transparent head expansions. A matched call stays folded.
    pub occ: Option<usize>,
}

// A goal with a fresh hole, and the path needed to transport a solution
// of the rewritten goal back to the original one.
struct Back {
    ty: Expr,
    from: Expr,
    to: Expr,
    path: Expr,
    motive: Expr,
}

enum Hit {
    Conversion,
    Path(Exact),
}

struct Search<'a> {
    step: &'a RwStep,
    params: usize,
    pattern: Expr,
    carrier: Expr,
    skip: usize,
    found: Option<Hit>,
    expansions: usize,
}

fn same_literal(a: &Expr, b: &Expr) -> bool {
    // Compare shared subterms once, without recursing on the Rust stack.
    let mut pending = vec![(a, b)];
    let mut seen = k1::hash::HashSet::default();
    while let Some((a, b)) = pending.pop() {
        let (a, b) = (&**a, &**b);
        if std::ptr::eq(a, b) || matches!((a, b), (Zero, NatLit(0)) | (NatLit(0), Zero)) {
            continue;
        }
        if std::mem::discriminant(a) != std::mem::discriminant(b) {
            return false;
        }
        if !seen.insert((std::ptr::from_ref(a), std::ptr::from_ref(b))) {
            continue;
        }
        match (a, b) {
            (Fst(x), Fst(y)) | (Snd(x), Snd(y)) | (Succ(x), Succ(y))
            | (Squash(x), Squash(y)) | (UnsquashEmpty(x), UnsquashEmpty(y)) =>
                pending.push((x, y)),
            (Pi(f, x), Pi(g, y)) | (Lam(f, x), Lam(g, y)) | (App(f, x), App(g, y))
            | (Sigma(f, x), Sigma(g, y)) | (ElimEmpty(f, x), ElimEmpty(g, y))
            | (ElimSEmpty(f, x), ElimSEmpty(g, y)) | (Refl(f, x), Refl(g, y))
            | (SRefl(f, x), SRefl(g, y)) | (MkSquash(f, x), MkSquash(g, y)) =>
                pending.extend([(f, g), (x, y)]),
            (Pair(t, f, x), Pair(u, g, y)) | (Id(t, f, x), Id(u, g, y))
            | (SEq(t, f, x), SEq(u, g, y)) | (J(t, f, x), J(u, g, y))
            | (ElimSquash(t, f, x), ElimSquash(u, g, y)) =>
                pending.extend([(t, u), (f, g), (x, y)]),
            (ElimNat(m, z, f, x), ElimNat(n, w, g, y)) =>
                pending.extend([(m, n), (z, w), (f, g), (x, y)]),
            _ if a != b => return false,
            _ => (),
        }
    }
    true
}

// Only telescope variables are flexible. Variables from the caller's
// context are rigid even when they head an application.
fn matches(p: &Expr, e: &Expr, slots: &mut [Option<Expr>]) -> bool {
    match (&**p, &**e) {
        (Var(i), _) if (*i as usize) < slots.len() => {
            same_literal(slots[*i as usize].get_or_insert_with(|| e.clone()), e)
        }
        (Var(i), Var(j)) => *i as usize - slots.len() == *j as usize,
        (App(f, a), App(g, b)) => matches(f, g, slots) && matches(a, b, slots),
        (Succ(a), Succ(b)) | (Fst(a), Fst(b)) | (Snd(a), Snd(b)) => matches(a, b, slots),
        (Pair(t, a, b), Pair(u, x, y)) => {
            matches(t, u, slots) && matches(a, x, slots) && matches(b, y, slots)
        }
        _ => same_literal(p, e),
    }
}

impl Search<'_> {
    fn candidate(
        &self,
        local: &Simp<'_>,
        e: &Expr,
        depth: usize,
        fuel: &mut Fuel,
    ) -> Result<Option<Exact>> {
        fuel.charge(self.params)?;
        let mut slots = vec![None; self.params];
        let pat = fuel.shift(&self.pattern, depth, self.params)?;
        if !matches(&pat, e, &mut slots) {
            return Ok(None);
        }
        // A type argument can occur only in the equality carrier.
        if slots.contains(&None) {
            let ty = fuel.shift(&self.carrier, depth, self.params)?;
            if !matches(&ty, &local.infer(e)?, &mut slots) || slots.contains(&None) {
                return Ok(None);
            }
        }
        let proof = fuel
            .shift(&self.step.proof, depth, 0)?
            .apps(slots.into_iter().rev().flatten());
        let law = match local.stated(&proof, fuel) {
            Ok(t) => local.whnf(&t)?,
            Err(Error::Mismatch | Error::Expected(_)) => return Ok(None),
            Err(err) => return Err(err),
        };
        let Id(_, x, y) = &*law else { return Ok(None) };
        let (lhs, rhs) = if self.step.reverse { (y, x) } else { (x, y) };
        if lhs != e && !local.convertible(lhs, e)? {
            return Ok(None);
        }
        Ok(Some(Exact {
            lhs: lhs.clone(),
            rhs: rhs.clone(),
            proof,
        }))
    }

    // Build the entire context under one new outer binder. Node::map tells
    // us exactly which children introduce another de Bruijn variable.
    fn visit(
        &mut self,
        root: &Simp<'_>,
        ctx: &mut Vec<Expr>,
        e: &Expr,
        fuel: &mut Fuel,
    ) -> Result<Expr> {
        let depth = ctx.len() - root.ctx.len();
        if self.found.is_some() {
            return fuel.shift(e, 1, depth);
        }
        fuel.tick()?;
        let local = Simp::in_context(root.env, root.universes, ctx);
        if let Some(hit) = self.candidate(&local, e, depth, fuel)? {
            if self.skip == 0 {
                // A path depending on a crossed binder cannot be hoisted.
                // In that case conversion alone can still justify the edit.
                let dummy = vec![Zero.expr(); depth];
                let lower = |t: &Expr, f: &mut Fuel| f.replace(t, &dummy, 0, 0);
                let proof = lower(&hit.proof, fuel)?;
                if fuel.shift(&proof, depth, 0)? != hit.proof {
                    if !local.convertible(e, &hit.rhs)? {
                        return Err(Error::Expected("binder-independent path or conversion"));
                    }
                    self.found = Some(Hit::Conversion);
                    return fuel.shift(&hit.rhs, 1, depth);
                }
                self.found = Some(Hit::Path(Exact {
                    lhs: lower(e, fuel)?,
                    rhs: lower(&hit.rhs, fuel)?,
                    proof,
                }));
                return Ok(Var(depth.try_into().map_err(|_| Error::Overflow)?).expr());
            }
            self.skip -= 1;
        } else if self.expansions > 0 && matches!(**e, App(..) | Const(..)) {
            // Unfold one head at a time. Full whnf can erase the very
            // discriminant the rule names (e.g. slot_key -> key(get_slot …)).
            let (head, args) = e.spine();
            fuel.charge(args.len())?;
            if let Const(id, levels) = &**head
                && let k1::Kind::Def(body) = &root.env.decl(*id)?.kind
            {
                self.expansions -= 1;
                let expanded = expose::beta(fuel.levels(body, levels)?.apps(args), fuel)?;
                fuel.enter()?;
                let result = self.visit(root, ctx, &expanded, fuel);
                fuel.leave();
                return if self.found.is_some() { result } else {
                    result?;
                    fuel.shift(e, 1, depth)
                };
            }
        }
        if matches!(**e, Var(_)) {
            return fuel.shift(e, 1, depth);
        }
        fuel.enter()?;
        let node = e.map(
            fuel,
            |f, child, d| {
                if d == 0 {
                    return self.visit(root, ctx, child, f);
                }
                let (Pi(a, _) | Lam(a, _) | Sigma(a, _)) = &**e else {
                    unreachable!()
                };
                ctx.push(a.clone());
                let result = self.visit(root, ctx, child, f);
                ctx.pop();
                result
            },
            |_, l| Ok(l.clone()),
        );
        fuel.leave();
        Ok(node?.expr())
    }
}

impl Simp<'_> {
    /// What a rule proves. In `(λ h: T. h)(p)` that is `T`, as the caller
    /// states and has checked, which `p` may only prove by computing.
    fn stated(&self, proof: &Expr, fuel: &mut Fuel) -> Result<Expr> {
        let (head, args) = proof.spine();
        let (Lam(ty, h), Some((_, args))) = (&**head, args.split_first()) else { return self.infer(proof) };
        if !matches!(**h, Var(0)) { return self.infer(proof) }
        let mut ty = ty.clone();
        for arg in args {
            let Pi(_, rest) = &*self.whnf(&ty)? else { return Err(Error::Expected("Pi")) };
            ty = fuel.sub(rest, arg)?;
        }
        Ok(ty)
    }

    /// Rewrite one occurrence per step, then close the residual Id by
    /// conversion. Under binders the instantiated proof must be independent
    /// of the crossed binders unless the edit itself computes.
    /// Patterns bind parameters in applications, successors and projections.
    /// Supply universe levels on constants and pre-apply any
    /// parameters not determined by the oriented pattern or its carrier.
    pub fn rw(&self, goal: &Expr, steps: &[RwStep]) -> std::result::Result<Expr, ProofError> {
        self.rewrite(goal, steps, None)
    }

    /// Rewrite as in [Self::rw], then transport a proof of the residual
    /// goal back through the steps. For non-Id goals search the whole type,
    /// including predicate arguments. Each intermediate goal must typecheck.
    /// A continuation type mismatch reports [ProofError::Endpoint] at
    /// `steps.len()` with the residual goal and inferred body type.
    pub fn rw_then(
        &self,
        goal: &Expr,
        steps: &[RwStep],
        body: &Expr,
    ) -> std::result::Result<Expr, ProofError> {
        self.rewrite(goal, steps, Some(body))
    }

    fn rewrite(
        &self,
        goal: &Expr,
        steps: &[RwStep],
        body: Option<&Expr>,
    ) -> std::result::Result<Expr, ProofError> {
        self.infer(goal)?;
        if body.is_none() && !matches!(&**goal, Id(..)) {
            return Err(Error::Expected("Id").into());
        }
        let mut residual = goal.clone();
        let mut back = Vec::new();
        let mut fuel = Fuel::new(FUEL);
        let mut ctx = self.ctx.to_vec();
        for (step, s) in steps.iter().enumerate() {
            fuel.tick()?;
            let mut law = self.whnf(&self.stated(&s.proof, &mut fuel)?)?;
            while let Pi(a, b) = &*law {
                ctx.push(a.clone());
                law = Simp::in_context(self.env, self.universes, &ctx).whnf(b)?;
            }
            let Id(carrier, x, y) = &*law else {
                return Err(ProofError::NotEquality(step));
            };
            let mut search = Search {
                step: s,
                params: ctx.len() - self.ctx.len(),
                carrier: carrier.clone(),
                pattern: if s.reverse { y.clone() } else { x.clone() },
                skip: s.occ.unwrap_or(0),
                found: None,
                expansions: 0,
            };
            ctx.truncate(self.ctx.len());
            // Preserve rw's endpoint numbering, even if the carrier matches.
            let mut visit = |search: &mut Search<'_>| -> Result<Expr> {
                if let Id(ty, lhs, rhs) = &*residual {
                    let l = search.visit(self, &mut ctx, lhs, &mut fuel)?;
                    let r = search.visit(self, &mut ctx, rhs, &mut fuel)?;
                    Ok(Id(fuel.shift(ty, 1, 0)?, l, r).expr())
                } else {
                    search.visit(self, &mut ctx, &residual, &mut fuel)
                }
            };
            let mut context = visit(&mut search)?;
            if search.found.is_none() && search.skip == s.occ.unwrap_or(0) {
                search.expansions = 32;
                context = visit(&mut search)?;
            }
            let Some(hit) = search.found else {
                return Err(ProofError::Rewrite {
                    step,
                    residual,
                    occurrence: s.occ.unwrap_or(0),
                });
            };
            let value = if let Hit::Path(hit) = hit {
                let dom = self.infer(&hit.lhs)?;
                let motive = Lam(dom.clone(), context.clone()).expr();
                // Transport goes against the requested rewrite direction.
                let path = if s.reverse {
                    hit.proof
                } else {
                    sym(dom.clone(), hit.lhs.clone(), hit.rhs.clone(), hit.proof)?
                };
                back.push(Back {
                    ty: dom,
                    from: hit.rhs.clone(),
                    to: hit.lhs,
                    path,
                    motive,
                });
                hit.rhs
            } else {
                Zero.expr()
            };
            residual = fuel.sub(&context, &value)?;
            self.infer(&residual)?;
        }
        let mut proof = if let Some(body) = body {
            let actual = self.infer(body)?;
            if !self.convertible(&residual, &actual)? {
                return Err(ProofError::Endpoint {
                    step: steps.len(),
                    expected: residual,
                    actual,
                });
            }
            body.clone()
        } else {
            let Id(ty, lhs, rhs) = &*residual else {
                return Err(Error::Expected("Id").into());
            };
            if !self.convertible(lhs, rhs)? {
                return Err(ProofError::Endpoint {
                    step: steps.len(),
                    expected: rhs.clone(),
                    actual: lhs.clone(),
                });
            }
            refl(ty.clone(), lhs.clone())
        };
        for b in back.into_iter().rev() {
            proof = rewrite_eq(b.ty, b.from, b.to, b.path, b.motive, proof)?;
        }
        self.check(goal.clone(), proof.clone())?;
        Ok(proof)
    }
}

#[test]
fn repeated_variable_accepts_both_zero_spellings() {
    let fst = |a, b| Fst(Pair(Sigma(Nat.expr(), Nat.expr()).expr(), a, b).expr()).expr();
    let eq = |a, b| Id(Nat.expr(), a, b).expr();
    let x = Var(0).expr();
    let rule = Pi(Nat.expr(), eq(fst(x.clone(), x.clone()), x)).expr();
    let goal = eq(fst(Zero.expr(), NatLit(0).expr()), Zero.expr());
    let step = RwStep { proof: Var(0).expr(), reverse: false, occ: None };
    Simp::in_context(&Env::default(), 0, &[rule]).rw(&goal, &[step]).unwrap();
}

#[test]
fn repeated_pattern_variable_compares_nested_zero_literals() {
    let ty = Sigma(Nat.expr(), Nat.expr()).expr();
    let pair = |x, y| Pair(ty.clone(), x, y).expr();
    let pattern = pair(Var(0).expr(), Var(0).expr());
    let target = |n| pair(Succ(Zero.expr()).expr(), Succ(NatLit(n).expr()).expr());
    assert!(matches(&pattern, &target(0), &mut [None]));
    assert!(!matches(&pattern, &target(1), &mut [None]));
}
