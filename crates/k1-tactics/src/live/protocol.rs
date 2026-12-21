//! Dependent replies are ordinary K1 terms. The next checked WHNF checks
//! the continuation application, including the response's dependent type.
use super::*;
use std::collections::HashMap;

mod quote;
mod replies;
mod snapshot;

#[derive(Clone)]
struct Goal {
    target: usize,
    proof: Option<Expr>,
}

#[derive(Clone, Default)]
struct State {
    goals: HashMap<usize, Goal>,
    focus: usize,
    found: Option<Expr>,
    handles: HashMap<usize, Expr>,
    ids: HashMap<Expr, usize>,
    // Binder tokens and bodies are not ordinary ambient handles.
    binders: HashMap<usize, Expr>,
    bodies: HashMap<usize, (usize, Expr)>,
}

#[derive(Default)]
struct Session {
    state: State,
    marks: Vec<(usize, State)>,
    next: usize,
}

fn num(n: usize) -> Expr {
    NatLit(n as u64).expr()
}

impl Session {
    fn fresh(&mut self) -> Result<usize> {
        if self.next >= 8192 {
            return Err("handle budget exhausted".into());
        }
        self.next += 1;
        Ok(self.next - 1)
    }

    fn register(&mut self, t: Expr) -> Result<usize> {
        let i = self.fresh()?;
        self.state.ids.entry(t.clone()).or_insert(i);
        self.state.handles.insert(i, t);
        Ok(i)
    }

    fn intern(&mut self, t: Expr) -> Result<Expr> {
        if let Some(&i) = self.state.ids.get(&t) {
            return Ok(num(i));
        }
        self.register(t).map(num)
    }

    fn get(&self, i: usize) -> Result<Expr> {
        self.state
            .handles
            .get(&i)
            .cloned()
            .ok_or_else(|| "out-of-scope handle".into())
    }

    fn target(&self) -> usize {
        self.state.goals[&self.state.focus].target
    }
}

fn bind(ctx: &[Expr], e: Expr, lambda: bool) -> Expr {
    let ctor = if lambda { Lam } else { Pi };
    ctx.iter()
        .rev()
        .fold(e, |body, t| ctor(t.clone(), body).expr())
}

impl<H: Host> Run<'_, H> {
    fn is(&self, term: &Expr, name: &str) -> bool {
        matches!(&**term, Const(i, _) if self.host.global(name) == Some(*i))
    }

    fn number(&mut self, t: &Expr) -> Result<usize> {
        let mut v = self.whnf(t)?;
        let mut n = 0usize;
        while let Succ(x) = &*v {
            n = n.checked_add(1).ok_or("index overflow")?;
            v = self.whnf(x)?;
        }
        match *v {
            Zero => Ok(n),
            NatLit(k) => n
                .checked_add(usize::try_from(k).map_err(|_| "index overflow")?)
                .ok_or("index overflow".into()),
            _ => Err("expected natural number".into()),
        }
    }

    pub(super) fn list(&self, ty: Expr, xs: Vec<Expr>) -> Result<Expr> {
        let cons = self.sym("Cons")?.app(ty.clone());
        let nil = self.sym("Nil")?.app(ty);
        Ok(xs
            .into_iter()
            .rev()
            .fold(nil, |tail, h| cons.apps([h, tail])))
    }

    fn option(&self, ty: Expr, x: Option<Expr>) -> Result<Expr> {
        match x {
            Some(x) => Ok(self.sym("Some")?.apps([ty, x])),
            None => Ok(self.sym("None")?.app(ty)),
        }
    }

    pub(super) fn program(&mut self, program: &str, goal: &Expr, args: &[Expr], search: bool) -> Result<Expr> {
        let mut s = Session::default();
        s.register(goal.clone())?;
        for arg in args {
            s.register(arg.clone())?;
        }
        s.state.goals.insert(
            0,
            Goal {
                target: 0,
                proof: None,
            },
        );
        let mut t = self.sym(program)?;

        loop {
            let action = self.whnf(&t)?;
            let (head, fields) = action.spine();
            match fields.as_slice() {
                [ty, value] if self.is(head, "Pure") => {
                    if s.state
                        .goals
                        .iter()
                        .any(|(&i, g)| i != 0 && g.proof.is_none())
                    {
                        return Err("unsolved subgoal".into());
                    }
                    if self.is(ty, "Expr") {
                        return self.elaborate(&s, value, &mut vec![], 64);
                    }
                    if !self.is(ty, "Bool") || self.whnf(value)? != self.bool_ctors()?.0 {
                        return Err("candidate search failed".into());
                    }
                    return s.state.goals[&0]
                        .proof
                        .clone()
                        .or(s.state.found)
                        .ok_or("no checked candidate".into());
                }
                [_, req, k] if self.is(head, "Ask") => {
                    let request = self.whnf(req)?;
                    let (op, fields) = request.spine();
                    let reply = if search && self.is(op, "MatchConclusion") && s.state.focus == 0 {
                        self.candidate(&fields, args, &mut s.state.found)?
                    } else {
                        self.respond(&mut s, op, &fields)?
                    };
                    t = k.app(reply);
                }
                _ => return Err("expected Tac action".into()),
            }
        }
    }

    fn respond(&mut self, s: &mut Session, op: &Expr, fields: &[Expr]) -> Result<Expr> {
        let yes = self.bool_ctors()?.0;
        match fields {
            [ty, target] if self.is(op, "MatchConclusion") => {
                let ty = s.get(self.number(ty)?)?;
                let target = s.get(self.number(target)?)?;
                self.match_conclusion(s, &ty, &target)
            }
            [h] if self.is(op, "Constructors") => {
                let ty = s.get(self.number(h)?)?;
                self.constructors(s, &ty)
            }
            [slots, proof, ty, goal] if self.is(op, "CompleteSlots") => {
                self.complete(s, slots, proof, ty, goal)
            }
            [roots, depth, budget] if self.is(op, "Snapshot") => {
                let depth = self.number(depth)?;
                let budget = self.number(budget)?;
                self.snapshot(s, roots, depth, budget)
            }
            [] if self.is(op, "Mark") => {
                let mark = s.fresh()?;
                s.marks.push((mark, s.state.clone()));
                Ok(num(mark))
            }
            [m] if self.is(op, "Restore") => {
                let id = self.number(m)?;
                let i = s
                    .marks
                    .iter()
                    .position(|p| p.0 == id)
                    .ok_or("invalid mark")?;
                s.marks.truncate(i + 1);
                s.state = s.marks.pop().unwrap().1;
                Ok(yes)
            }
            [h] if self.is(op, "Open") => {
                let target = self.number(h)?;
                let ty = s.get(target)?;
                if !matches!(*self.whnf(&self.infer_in(&ty, &[])?)?, Sort(_)) {
                    return Err("invalid target".into());
                }
                let id = s.fresh()?;
                s.state.goals.insert(
                    id,
                    Goal {
                        target,
                        proof: None,
                    },
                );
                Ok(num(id))
            }
            [g] if self.is(op, "Focus") => {
                let id = self.number(g)?;
                if !s.state.goals.contains_key(&id) {
                    return Err("unknown subgoal".into());
                }
                s.state.focus = id;
                Ok(num(s.target()))
            }
            [g] if self.is(op, "Solution") => {
                let id = self.number(g)?;
                let p = s
                    .state
                    .goals
                    .get(&id)
                    .and_then(|g| g.proof.clone())
                    .ok_or("missing solution")?;
                Ok(self.sym("Hd")?.app(s.intern(p)?))
            }
            [q] if self.is(op, "Assign") => {
                let proof = self.elaborate(s, q, &mut vec![], 64)?;
                let target = s.get(s.target())?;
                let (env, levels, ctx) = self.host.context();
                let d = k1::Decl::Def {
                    univ_params: levels,
                    reducible: false,
                    ty: bind(ctx, target, false),
                    body: bind(ctx, proof.clone(), true),
                };
                let g = s.state.goals.get_mut(&s.state.focus).unwrap();
                if g.proof.is_some() {
                    return Err("already assigned".into());
                }
                match env.check_decl(&d, self.fuel) {
                    Ok(_) => {
                        g.proof = Some(proof);
                        Ok(yes)
                    }
                    Err(k1::Error::Mismatch) => Ok(self.bool_ctors()?.1),
                    Err(e) => Err(kernel(e)),
                }
            }
            [a, b] if self.is(op, "Defeq") => {
                let a = self.elaborate(s, a, &mut vec![], 64)?;
                let b = self.elaborate(s, b, &mut vec![], 64)?;
                let (env, levels, ctx) = self.host.context();
                match env.def_eq(levels, &bind(ctx, a, true), &bind(ctx, b, true), self.fuel) {
                    Ok(true) => Ok(yes),
                    Ok(false) | Err(k1::Error::Mismatch) => Ok(self.bool_ctors()?.1),
                    Err(e) => Err(kernel(e)),
                }
            }
            [q] if self.is(op, "Infer") || self.is(op, "AsType") => {
                let e = self.elaborate(s, q, &mut vec![], 64)?;
                let ty = self.infer_in(&e, &[])?;
                let result = if self.is(op, "Infer") {
                    Some(s.intern(ty)?)
                } else if matches!(*self.whnf(&ty)?, Sort(_)) {
                    Some(s.intern(e)?)
                } else {
                    None
                };
                self.option(Nat.expr(), result)
            }
            [h] => {
                let t = s.get(self.number(h)?)?;
                self.inspect(s, op, t)
            }
            _ => Err("unsupported request".into()),
        }
    }

    fn inspect(&mut self, s: &mut Session, op: &Expr, t: Expr) -> Result<Expr> {
        let (head, args) = t.spine();
        if self.is(op, "Whnf") {
            let reduced = self.whnf(&t)?;
            return self.option(Nat.expr(), Some(s.intern(reduced)?));
        }
        if self.is(op, "Unfold") {
            let mut result = None;
            if let Const(id, ls) = &**head
                && let k1::Kind::Def(body) = &self.host.context().0.decl(*id).map_err(kernel)?.kind
            {
                let e = k1::Fuel::new(self.fuel)
                    .levels(body, ls)
                    .map_err(kernel)?
                    .apps(args);
                result = Some(s.intern(e)?);
            }
            return self.option(Nat.expr(), result);
        }
        if self.is(op, "OpenBinder") {
            let opened = if let Pi(a, b) | Lam(a, b) | Sigma(a, b) = &*t {
                let i = s.fresh()?;
                let j = s.fresh()?;
                s.state.binders.insert(i, a.clone());
                s.state.bodies.insert(j, (i, b.clone()));
                let local = self
                    .sym("MkLocalInfo")?
                    .apps([num(i), s.intern(a.clone())?]);
                Some(self.sym("MkOpened")?.apps([local, num(j)]))
            } else {
                None
            };
            return self.option(self.sym("Opened")?, opened);
        }
        let args = self.list(
            Nat.expr(),
            args.into_iter()
                .map(|x| s.intern(x))
                .collect::<Result<_>>()?,
        )?;
        if self.is(op, "Spine") {
            return Ok(self
                .sym("MkSpineInfo")?
                .apps([s.intern(head.clone())?, args]));
        }
        if self.is(op, "View") {
            return match &**head {
                Pi(..) => self.sym("HPi"),
                Const(i, _) => Ok(self.sym("HGlobal")?.apps([num(*i as usize), args])),
                _ => self.sym("HOther"),
            };
        }
        Err("unsupported request".into())
    }
}
