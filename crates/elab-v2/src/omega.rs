use super::*;
use heather_k1_omega::OmegaError;
use heather_k1_tactics::NatOrder;

pub(super) struct Order {
    pub start: u32,
    pub laws: NatOrder,
    pub ops: [u32; 4],
}

impl std::fmt::Debug for Order {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("NatOrder").field(&self.start).finish()
    }
}

impl Module {
    // Env has no clone or rollback. Construct a disposable checking context
    // on demand, without retaining any earlier proof bodies. Opaque entries
    // expose just a signature here. This copy is never published or exported.
    fn preflight(&self) -> k::Result<k::Env> {
        let mut staged = k::Env::default();
        while staged.len() < self.env.len() {
            let id = staged.len() as u32;
            if self.order.as_ref().is_some_and(|o|o.start==id) {
                NatOrder::install(&mut staged)?;
                continue
            }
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

    pub(super) fn commit_arithmetic(&mut self, ast: &s::Ast<'_>, root: s::DeclId, scope: &str,
                                    accept: &mut impl FnMut(Decl), omega: bool, order: bool) -> Result<Decl> {
        let mut staged = self.preflight()?;
        let mut decls = vec![];
        let new_omega = omega && self.omega.is_none();
        let new_order = order && self.order.is_none();
        let arithmetic = if new_omega {
            let (laws,block) = heather_k1_omega::NatArithLemmas::install_with_decls(&mut staged)?;
            decls.extend(block);
            Some(laws)
        } else { None };
        if new_order {
            let start = staged.len() as u32;
            let (laws,block) = NatOrder::install_with_decls(&mut staged)?;
            // Read the public operation heads without assuming a block layout.
            let z = Zero.expr();
            let [add,mul,le,lt] = [laws.add(z.clone(),z.clone()), laws.mul(z.clone(),z.clone()),
                       laws.le(z.clone(),z.clone()), laws.lt(z.clone(),z)]
                .map(|t|constant(&t).ok_or(k::Error::Mismatch));
            decls.extend(block);
            self.order = Some(Order { start,laws,ops:[add?,mul?,le?,lt?] });
        }
        if new_omega { self.omega = arithmetic }
        let mut old = std::mem::replace(&mut self.env, staged);
        let result = self.commit(ast,root,scope,Some((&mut old,&decls)));
        self.env = old;
        if result.is_err() {
            if new_omega { self.omega = None }
            if new_order { self.order = None }
        }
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

fn incompatible_order() -> Error {
    err("incompatible Nat order: calc/linarith_chain use computational <= and <, omega expects sealed order relations. Use one tactic family for the bounds and their proofs or split the declaration")
}

impl Elab<'_> {
    pub(super) fn check_calc_order(&self, ty: &E) -> Result<()> {
        if let Some(laws) = &self.module.omega
            && constant(&self.reduce(ty,self.ctx.len(),solve::Reduction::Omega(laws))?).is_some_and(|id|id==laws.le || id==laws.lt) {
            return Err(incompatible_order())
        }
        Ok(())
    }

    pub(super) fn omega(&mut self, goal: &E) -> Result<E> {
        let laws = self.module.omega.as_ref().ok_or_else(||err("omega needs Nat arithmetic"))?;
        // Expose applied match motives and aliases without unfolding the
        // arithmetic constants that the producer recognizes syntactically.
        let mode = solve::Reduction::Omega(laws);
        let reduce = |t:&E,level| -> Result<E> {
            let t = self.reduce(t,level,mode)?;
            // Equality also requires a syntactic Nat carrier.
            if let Id(a,x,y) = &*t && !matches!(**a,Nat)
                && matches!(*self.reduce(a,level,mode)?,Nat) {
                return Ok(Id(Nat.expr(),x.clone(),y.clone()).expr())
            }
            Ok(t)
        };
        let goal = &reduce(goal,self.ctx.len())?;
        let computational = |t:&E| self.module.order.as_ref().is_some_and(|order|
            constant(t).is_some_and(|id|order.ops[2..].contains(&id)));
        if computational(goal) { return Err(incompatible_order()) }
        // Include arithmetic assumptions even when their proofs are absent
        // from the goal. Close over the same reduced domains the producer sees.
        let mut skipped_order = false;
        let mut hyps = Vec::new();
        let mut domains = Vec::new();
        for (level,t) in self.ctx.types.iter().enumerate() {
            let t = reduce(t,level)?;
            // An unrelated computational hypothesis need not prevent a proof.
            skipped_order |= computational(&t);
            let arithmetic = match &*t {
                Id(a,..) => matches!(**a,Nat),
                Pi(d,b) => matches!(&**d,Id(a,..) if matches!(**a,Nat)) && **b==Empty(L::zero()),
                App(..) => constant(&t).is_some_and(|id|id==laws.lt || id==laws.le),
                _ => false,
            };
            if arithmetic { hyps.push(var(self.ctx.len()-1-level)) }
            domains.push(t);
        }
        let (ctx,_) = self.tactic_ctx_in(goal,&hyps,&domains)?;
        let decl = laws.prove(&ctx,goal,WORK).map_err(|e| match e {
            OmegaError::Unsupported | OmegaError::Unproved(_) if skipped_order => incompatible_order(),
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
pub(super) fn requested(ast: &s::Ast<'_>, span: Span, cold: bool) -> (bool,bool) {
    let mut rewrite = false;
    let mut requested = (false,false);
    let start = ast.exprs.partition_point(|n| n.span.end <= span.start);
    ast.exprs[start..].iter().take_while(|n| n.span.end <= span.end).for_each(|n| {
        let X::By(mut i) = n.kind else { return };
        if let X::Block(_,Some(b)) = ast[i].kind { i = b }
        if let X::Call(f,_) = ast[i].kind { i = f }
        if let X::Path(p) = &ast[i].kind && p.len()==1 {
            match ast[p[0].kind] {
                "omega" => requested.0 = true,
                "rw_then" | "rewrite" => rewrite = true,
                "calc" | "linarith_chain" => requested.1 = true,
                _ => {}
            }
        }
    });
    // Rewriting accepts either representation. Only bootstrap arithmetic
    // on a failed first pass when neither producer has supplied it.
    if cold && rewrite && !requested.0 { requested.1 = true }
    requested
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn omega_protects_stuck_add_but_reduces_nat_matches() -> Result<()> {
        let mut module = Module::default();
        let laws = heather_k1_omega::NatArithLemmas::install(&mut module.env)?;
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        el.ctx.push(None,Nat.expr());
        let add = |x,y| Const(laws.add,vec![]).expr().apps([x,y]);
        let case = |t| ElimNat(Lam(Nat.expr(),Nat.expr()).expr(),Zero.expr(),
            Lam(Nat.expr(),Lam(Nat.expr(),NatLit(7).expr()).expr()).expr(),t).expr();
        let mut expensive = var(0);
        for _ in 0..128 { expensive = Succ(expensive).expr() }
        let stuck = case(add(var(0),expensive));
        let mode = solve::Reduction::Omega(&laws);
        *el.work.get_mut() = Fuel::new(12);
        assert_eq!(el.reduce(&stuck,1,mode)?,stuck);
        *el.work.get_mut() = Fuel::new(1000);
        assert_eq!(el.reduce(&case(add(Zero.expr(),NatLit(1).expr())),1,mode)?,NatLit(7).expr());
        let mut nested = Zero.expr();
        for _ in 0..65 { nested = add(nested,Zero.expr()); }
        *el.work.get_mut() = Fuel::new(100_000);
        assert!(el.reduce(&case(nested),1,mode).unwrap_err().is_resource_error());
        Ok(())
    }
}
