use super::*;
use heather_k1_omega::OmegaError;

impl Module {
    // Env has no clone or rollback. Construct a disposable checking context
    // on demand, without retaining any earlier proof bodies. Opaque entries
    // expose just a signature here. This copy is never published or exported.
    fn preflight(&self) -> k::Result<k::Env> {
        let mut staged = k::Env::default();
        while staged.len() < self.env.len() {
            let id = staged.len() as u32;
            let entry = self.env.decl(id)?;
            let univ_params = entry.univ_params;
            let ty = entry.ty.clone();
            let d = match &entry.kind {
                Kind::Axiom | Kind::Opaque => Decl::Axiom { univ_params,ty },
                Kind::Def(body) => Decl::Def { univ_params,ty,body:body.clone(),reducible:true },
                Kind::Ind | Kind::CoInd => self.nominal_block(id)?,
                _ => return Err(k::Error::InvalidBlock),
            };
            staged.add(&d,WORK)?;
        }
        Ok(staged)
    }

    pub(super) fn commit_omega(&mut self, ast: &s::Ast<'_>, root: s::DeclId, scope: &str,
                               accept: &mut impl FnMut(Decl)) -> Result<Decl> {
        let mut staged = self.preflight()?;
        let (laws, decls) = heather_k1_omega::NatArithLemmas::install_with_decls(&mut staged).map_err(|e| {
            let mut error = Error::from(e);
            error.message = format!("omega failed to install Nat arithmetic: {}",error.message);
            error
        })?;
        let mut old = std::mem::replace(&mut self.env, staged);
        self.omega = Some(laws);
        let result = self.commit(ast,root,scope,Some((&mut old,&decls)));
        self.env = old;
        if result.is_err() { self.omega = None }
        let decl = result?;
        decls.into_iter().for_each(accept);
        Ok(decl)
    }
}

fn omega_kernel_error(k: k::Error) -> Error {
    let mut e = Error::from(k);
    e.message = format!("omega proof failed: {}",e.message);
    e
}

impl Elab<'_> {
    pub(super) fn omega(&mut self, goal: &E) -> Result<E> {
        let laws = self.module.omega.as_ref().ok_or_else(||err("omega needs Nat arithmetic"))?;
        // Expose applied match motives and aliases without unfolding the
        // arithmetic constants that the producer recognizes syntactically.
        let unfold = |id| ![laws.le,laws.lt,laws.add,laws.mul].contains(&id);
        let reduce = |t:&E,level| -> Result<E> {
            let t = self.reduce(t,level,unfold)?;
            // Equality also requires a syntactic Nat carrier.
            if let Id(a,x,y) = &*t && !matches!(**a,Nat)
                && matches!(*self.reduce(a,level,unfold)?,Nat) {
                return Ok(Id(Nat.expr(),x.clone(),y.clone()).expr())
            }
            Ok(t)
        };
        let goal = &reduce(goal,self.ctx.len())?;
        // Include arithmetic assumptions even when their proofs are absent
        // from the goal. tactic_ctx retains their dependencies at stable indices.
        let mut hyps = Vec::new();
        let mut domains = Vec::new();
        for (level,t) in self.ctx.types.iter().enumerate() {
            let t = reduce(t,level)?;
            let arithmetic = match &*t {
                Id(a,..) => matches!(**a,Nat),
                Pi(d,b) => matches!(&**d,Id(a,..) if matches!(**a,Nat)) && **b==Empty(L::zero()),
                App(..) => constant(&t).is_some_and(|id|id==laws.lt || id==laws.le),
                _ => false,
            };
            if arithmetic { hyps.push(var(self.ctx.len()-1-level)) }
            domains.push(t);
        }
        let (mut ctx,_) = self.tactic_ctx(goal,&hyps)?;
        for (ty,reduced) in ctx.iter_mut().zip(domains) {
            // Keep Nat placeholders for unused slots.
            if !matches!(**ty,Nat) { *ty = reduced }
        }
        let decl = laws.prove(&ctx,goal,WORK).map_err(|e| match e {
            OmegaError::Unsupported => err("omega: unsupported goal or hypothesis (expected linear Nat arithmetic)"),
            OmegaError::Nonlinear => err("omega: nonlinear Nat multiplication"),
            OmegaError::Overflow => Error { kernel: Some(k::Error::Overflow), ..err("omega: arithmetic overflow") },
            OmegaError::Fuel => Error { kernel: Some(k::Error::Fuel), ..err("omega: exhausted fuel or structural limit") },
            OmegaError::Kernel(k) => omega_kernel_error(k),
            OmegaError::Unproved(None) => err("omega: unproved (possible integer gap)"),
            OmegaError::Unproved(Some(xs)) => {
                let values = xs.into_iter().map(|(i,x)|format!("{} = {x}",self.tactic_term(&Var(i).expr())))
                    .collect::<Vec<_>>().join(", ");
                let goal = self.tactic_term(goal);
                if values.is_empty() { err(format!("omega: counterexample to {goal}")) }
                else { err(format!("omega: counterexample to {goal} [{values}]")) }
            }
        })?;
        // Check the closed producer result before opening its telescope in
        // the enclosing declaration, which is itself checked by Env::add.
        self.module.env.check_decl(&decl,WORK).map_err(omega_kernel_error)?;
        let Decl::Def { mut body,.. } = decl else { return Err(err("omega expected a proof")) };
        for _ in ctx {
            let Lam(_,p) = &*body else { return Err(err("omega expected a lambda")) };
            body = p.clone();
        }
        Ok(body)
    }
}

// Parser nodes are emitted in closing-token order. Inspect only this
// declaration, including nested proofs, before elaborating its signature.
pub(super) fn requested(ast: &s::Ast<'_>, span: Span) -> bool {
    let start = ast.exprs.partition_point(|n| n.span.end <= span.start);
    ast.exprs[start..].iter().take_while(|n| n.span.end <= span.end).any(|n| {
        let X::By(mut i) = n.kind else { return false };
        if let X::Block(_,Some(b)) = ast[i].kind { i = b }
        if let X::Call(f,_) = ast[i].kind { i = f }
        matches!(&ast[i].kind,X::Path(p) if p.len()==1 && ast[p[0].kind]=="omega")
    })
}
