use super::*;

struct Dag {
    nodes: Vec<Expr>,
    ids: HashMap<Expr, usize>,
    left: usize,
}

impl<H: Host> Run<'_, H> {
    pub(super) fn snapshot(
        &mut self,
        s: &mut Session,
        roots: &Expr,
        depth: usize,
        budget: usize,
    ) -> Result<Expr> {
        if budget > 4096 || depth > 64 {
            return Err("snapshot budget exceeded".into());
        }
        let mut dag = Dag {
            nodes: vec![],
            ids: HashMap::default(),
            left: budget,
        };
        let goal = self.visit(s, &mut dag, s.get(s.target())?, depth)?;
        let mut locals = vec![];
        let ctx = self.host.context().2.to_vec();
        for (i, domain) in ctx.iter().enumerate() {
            let ty = k1::Fuel::new(self.fuel)
                .shift(domain, ctx.len() - i, 0)
                .map_err(kernel)?;
            let ty = self.visit(s, &mut dag, ty, depth)?;
            let handle = s.intern(Var((ctx.len() - 1 - i) as u32).expr())?;
            locals.push(self.sym("LocalInfo::mk")?.apps([handle, ty]));
        }
        let mut roots = roots.clone();
        loop {
            let list = self.whnf(&roots)?;
            let (op, args) = list.spine();
            match args.as_slice() {
                [_] if self.is(op, "Nil") => break,
                [_, x, tail] if self.is(op, "Cons") => {
                    let term = s.get(self.number(x)?)?;
                    self.visit(s, &mut dag, term, depth)?;
                    roots = tail.clone();
                }
                _ => return Err("invalid snapshot roots".into()),
            }
        }
        let nodes = self.list(self.sym("SNode")?, dag.nodes)?;
        let locals = self.list(self.sym("LocalInfo")?, locals)?;
        Ok(self.sym("SnapInfo::mk")?.apps([nodes, locals, goal]))
    }

    fn snapshot_global(&mut self, id: u32) -> Result<Expr> {
        let decl = self.host.context().0.decl(id).map_err(kernel)?;
        let k1::Kind::Ctor { rec, .. } = decl.kind else {
            return Ok(self.sym("SGlobal")?.app(num(id as usize)));
        };
        let mut ty = &decl.ty;
        while let Pi(_, body) = &**ty {
            ty = body;
        }
        let Const(owner, _) = **ty.spine().0 else {
            return Err("invalid constructor".into());
        };
        // Constructors of each mutual member are contiguous and share
        // a recursor. Count within this member, excluding preceding ones.
        let mut first = id;
        while first > 0
            && matches!(self.host.context().0.decl(first-1).map_err(kernel)?.kind,
            k1::Kind::Ctor { rec: r, .. } if r == rec)
        {
            self.step()?;
            first -= 1;
        }
        Ok(self
            .sym("SCtor")?
            .apps([num(owner as usize), num((id - first) as usize)]))
    }

    fn visit(&mut self, s: &mut Session, dag: &mut Dag, t: Expr, depth: usize) -> Result<Expr> {
        if let Some(&i) = dag.ids.get(&t) {
            return Ok(num(i));
        }
        let depth = depth.checked_sub(1).ok_or("snapshot depth exceeded")?;
        dag.left = dag.left.checked_sub(1).ok_or("snapshot budget exceeded")?;
        self.step()?;
        let handle = s.intern(t.clone())?;
        let (h, mut args) = t.spine();
        let head = match &**h {
            Const(id, _) => self.snapshot_global(*id)?,

            Var(_) => self.sym("SLocal")?.app(s.intern(h.clone())?),
            NatLit(n) => self.sym("SLit")?.app(NatLit(*n).expr()),
            Zero => self.sym("SLit")?.app(num(0)),
            Id(_, a, b) => {
                args.extend([a.clone(), b.clone()]);
                self.sym("SEq")?
            }
            _ => self.sym("SOpaque")?,
        };
        let mut ids = vec![];
        for arg in args {
            ids.push(self.visit(s, dag, arg, depth)?);
        }
        let node = self
            .sym("SNode::mk")?
            .apps([head, self.list(Nat.expr(), ids)?, handle]);
        let i = dag.nodes.len();
        dag.nodes.push(node);
        dag.ids.insert(t, i);
        Ok(num(i))
    }
}
