mod block;
use super::*;
use s::{Binary, Arg};
use heather_k1_tactics::{CalcRel, CalcStep, NatLemmas, ProofError, RwStep, Simp};

// syntax-v2 preserves the source spelling, including separators.
pub(super) fn natural(text: &str) -> Result<u64> {
    let (base,digits) = match text.as_bytes() {
        [b'0',b'x' | b'X',..] => (16,&text[2..]),
        [b'0',b'o' | b'O',..] => (8,&text[2..]),
        [b'0',b'b' | b'B',..] => (2,&text[2..]),
        _ => (10,text),
    };
    let invalid = || err(format!("invalid base-{base} Nat literal `{text}`"));
    let mut value = 0u64;
    let mut digit = false;
    for c in digits.chars() {
        if c=='_' && digit { digit = false; continue }
        let d = c.to_digit(base).ok_or_else(invalid)?;
        value = value.checked_mul(base.into()).and_then(|n|n.checked_add(d.into()))
            .ok_or_else(||err(format!("Nat literal overflow: `{text}` exceeds {}",u64::MAX)))?;
        digit = true;
    }
    if !digit { return Err(invalid()) }
    Ok(value)
}

impl<'a> Elab<'a> {
    fn hole_name(&self, name: Option<s::Name>) -> Option<Arc<str>> {
        name.map(|n| format!("?{}",self.ast[n.kind]).into())
    }
    pub(super) fn level(&mut self, i: Idx) -> Result<L> {
        let n = &self.ast[i];
        match &n.kind {
            X::Group(x) => self.level(*x),
            X::Hole(name) => self.named_level(n.span,self.hole_name(*name)),
            X::Nat(x) => Ok(L::constant(natural(self.ast[*x]).map_err(|e|e.at(n.span))?)),
            X::Path(p) if p.len()==1 => self.univs.get(&p[0].kind).copied()
                .map(L::param).ok_or_else(||err("unknown level").at(n.span)),
            X::Binary(Binary::Add,a,b) => {
                let x = self.level(*a)?;
                let y = self.level(*b)?;
                if y.const_only() { Ok(x.add(y.floor())?) } else { Err(err("expected constant offset")) }
            }
            X::Call(f,args) if self.ident(*f)==Some("max") && args.len()==2 =>
                Ok(self.level(args[0].kind.value)?.max(&self.level(args[1].kind.value)?)),
            _ => Err(err("invalid universe level").at(n.span)),
        }
    }
    fn ident(&self, i: Idx) -> Option<&'a str> {
        if let X::Path(p) = &self.ast[i].kind && p.len()==1 { Some(self.ast[p[0].kind]) }
        else { None }
    }
    pub(super) fn ty(&mut self, i: Idx) -> Result<(E,L)> {
        if let X::Hole(name) = self.ast[i].kind {
            let span = self.ast[i].span;
            let l = self.fresh_level(span)?;
            return Ok((self.named_term(span,Sort(l.clone()).expr(),self.hole_name(name))?,l))
        }
        let (t,u) = self.infer(i)?;
        Ok((t,self.as_sort(&u).map_err(|e|e.at(self.ast[i].span))?))
    }
    pub(super) fn check(&mut self, i: Idx, expected: &E) -> Result<E> {
        self.elaborate(i,Some(expected)).map(|p|p.0)
    }
    pub(super) fn infer(&mut self, i: Idx) -> Result<(E,E)> { self.elaborate(i,None) }
    fn elaborate(&mut self, i: Idx, expected: Option<&E>) -> Result<(E,E)> {
        let n = self.ctx.len();
        let result = self.inner(i, expected);
        self.ctx.pop_to(n);
        result.map_err(|e|e.at(self.ast[i].span))
    }
    fn inner(&mut self, i: Idx, expected: Option<&E>) -> Result<(E,E)> {
        let span = self.ast[i].span;
        let checked = |t:E| Ok((t,expected.unwrap().clone()));
        let pair = match &self.ast[i].kind {
            X::By(block) => {
                let goal = expected.ok_or_else(||err("tactic needs an expected type"))?;
                let call = match &self.ast[*block].kind {
                    X::Block(stmts,Some(call)) if stmts.is_empty() => *call,
                    _ => *block,
                };
                let (h,args) = match &self.ast[call].kind {
                    X::Call(h,args) => (*h,args.as_slice()),
                    X::Path(_) => (call,&[][..]),
                    _ => return Err(err("expected one tactic call in by block")),
                };
                if let Some(name) = self.ident(h) {
                    return checked(self.tactic(name,goal,args)?)
                }
                return Err(err("expected one tactic call in by block"))
            }
            X::Group(t) => return self.elaborate(*t,expected),
            X::Block(stmts,body) => return self.block(stmts,*body,expected,vec![]),
            X::Hole(name) => {
                let Some(t) = expected else { return Err(err("hole needs an expected type")) };
                return checked(self.named_term(span,t.clone(),self.hole_name(*name))?)
            }
            X::Match(x,names,motive,arms) => {
                return self.match_term(*x,names,*motive,arms,expected,span)
            }
            X::Corec { target, init, fields } => {
                let t = expected.ok_or_else(||err("corec needs an expected type"))?;
                return checked(self.corec(target,*init,fields,t,span)?)
            }
            X::Tuple(xs) if xs.len()==2 => {
                let Some(t) = expected else {
                    let (x,a) = self.infer(xs[0])?;
                    let (y,b) = self.infer(xs[1])?;
                    let t = Sigma(a,self.up(&b,1)?).expr();
                    return Ok((Pair(t.clone(),x,y).expr(),t))
                };
                let Sigma(a,b) = &*self.whnf(t)? else { return Err(err("expected Sigma")) };
                let x = self.check(xs[0],a)?;
                let y = self.check(xs[1],&self.sub(b,&x)?)?;
                return checked(Pair(t.clone(),x,y).expr())
            }
            X::Tuple(xs) if xs.is_empty() => {
                let l = match expected {
                    Some(t) => match &*self.whnf(t)? { Unit(l) => l.clone(), _ => L::zero() },
                    None => L::zero(),
                };
                (Triv(l.clone()).expr(), Unit(l).expr())
            }
            X::Lambda(ps,body) => {
                let mut dom = vec![];
                let mut want = expected.cloned();
                for p in ps {
                    let pi = want.as_ref().map(|t| self.pi(t)).transpose()?;
                    let a = if let Some((a,b)) = pi {
                        // An omitted annotation already has a domain. Creating
                        // a hole here loses information under dependent binders.
                        if !matches!(self.ast[p.kind.ty].kind,X::Hole(None)) {
                            let level = self.sort_of(&a)?;
                            let ann = self.check(p.kind.ty,&Sort(level).expr())?;
                            self.unify(&ann,&a,p.span)?;
                        }
                        want = Some(b);
                        a
                    } else { self.ty(p.kind.ty)?.0 };
                    self.push_param(&p.kind,a.clone())?;
                    dom.push(a);
                }
                let (b,u) = self.elaborate(*body,want.as_ref())?;
                return Ok((bind(&dom,b,true),bind(&dom,u,false)))
            }
            X::Sort(x) => {
                let l = x.map(|x|self.level(x)).transpose()?.unwrap_or_default();
                (Sort(l.clone()).expr(),Sort(l.succ()?).expr())
            }
            X::Nat(x) => (NatLit(natural(self.ast[*x])?).expr(),Nat.expr()),
            X::Binary(Binary::Arrow,a,b) => {
                let (a,l) = self.ty(*a)?;
                let (b,r) = self.ty(*b)?;
                (Pi(a,self.up(&b,1)?).expr(),Sort(l.max(&r)).expr())
            }
            X::Binary(Binary::Eq,a,b) => {
                let (x,t) = self.infer(*a)?;
                let y = self.check(*b,&t)?;
                (Id(t.clone(),x,y).expr(),Sort(self.sort_of(&t)?).expr())
            }
            X::Binary(Binary::Ne,a,b) => {
                let x = self.check(*a,&Nat.expr())?;
                let y = self.check(*b,&Nat.expr())?;
                (Pi(Id(Nat.expr(),x,y).expr(),Empty(L::zero()).expr()).expr(),Sort(L::zero()).expr())
            }
            X::Binary(op @ (Binary::Add|Binary::Mul|Binary::Lt|Binary::Le),a,b) => {
                let name = match op {
                    Binary::Add => "Add", Binary::Mul => "Mul", Binary::Lt => "Lt", _ => "Le",
                };
                self.nat_operation(name,*a,*b)?
            }
            X::Project(x,name) => {
                let (x,t) = self.infer(*x)?;
                self.project(x,&t,self.ast[name.kind])?
            }
            X::Call(h,args) => self.call(*h,args,span,expected,true)?,
            X::Generic(..) | X::Path(_) | X::Unary(s::Unary::Explicit,_) | X::Universes(..) =>
                self.call(i,&[],span,expected,false)?,
            _ => return Err(err("unsupported expression")),
        };
        if let Some(t) = expected { self.unify(&pair.1,t,span)? }
        Ok(pair)
    }
    fn tactic(&mut self, name: &str, expected: &E, args: &[Node<Arg>]) -> Result<E> {
        if let Some(a) = args.iter().find(|a|a.kind.name.is_some()) {
            return Err(err("expected positional argument").at(a.span))
        }
        if matches!(name,"calc"|"linarith_chain") {
            return self.calculation(name,expected,args)
        }
        // Fold names denote declarations, without implicit argument insertion.
        let mut folds = vec![];
        let args = match name {
            "expose"|"unfold_eq" => {
                let Some((first,rest)) = args.split_first() else { return Err(err("expected fold names")) };
                let xs = match &self.ast[first.kind.value].kind {
                    X::Tuple(xs) if !xs.is_empty() => xs.as_slice(),
                    _ => std::slice::from_ref(&first.kind.value),
                };
                for &x in xs {
                    let id = if let X::Path(p) = &self.ast[x].kind { self.path(p)?.map(|g|g.id) } else { None }
                        .filter(|&id|matches!(self.module.env().decl(id).map(|d|&d.kind),Ok(Kind::Def(_))))
                        .ok_or_else(||err("expected reducible definition").at(self.ast[x].span))?;
                    folds.push(id);
                }
                if name=="unfold_eq" && !rest.is_empty() {
                    return Err(err("expected unfold_eq(name) or unfold_eq((names...))").at(rest[0].span))
                }
                rest
            }
            "ext_pi"|"omega" if !args.is_empty() =>
                return Err(err(format!("{name} takes no arguments")).at(args[0].span)),
            "ext_pi"|"ext_sigma"|"omega"|"rw"|"rw_then"|"rewrite"|
            "simp"|"finite_cases"|"rewrite_exact"|"frame"|"chain_eq"|"congr_args"|"nat_ring" => args,
            _ => return Err(err(format!("unknown tactic `{name}`"))),
        };
        let mut options = Vec::new();
        let continuation = matches!(name,"rw_then"|"rewrite");
        let mut proofs = if name=="rw" || continuation {
            let (rules,body) = if continuation {
                let Some((body,rules)) = args.split_last().filter(|(_,rules)|!rules.is_empty()) else {
                    return Err(err(format!("expected {name}(rule, ..., body)")))
                };
                (rules,Some(body))
            } else { (args,None) };
            let mut proofs = Vec::new();
            for a in rules {
                let (mut rule,occ) = match &self.ast[a.kind.value].kind {
                    X::Tuple(xs) if xs.len()==2 => {
                        let n = &self.ast[xs[1]];
                        let X::Nat(i) = n.kind else { return Err(err("expected occurrence index").at(n.span)) };
                        (xs[0],Some(natural(self.ast[i]).map_err(|e|e.at(n.span))?.try_into().map_err(|_|err("bad occurrence index").at(n.span))?))
                    }
                    _ => (a.kind.value,None),
                };
                let reverse = if let X::Unary(s::Unary::Neg,p) = self.ast[rule].kind {
                    rule = p;
                    true
                } else { false };
                options.push((reverse,occ));
                proofs.push(self.infer(rule)?.0);
            }
            if let Some(body) = body { proofs.push(self.infer(body.kind.value)?.0) }
            proofs
        } else if name=="nat_ring" {
            self.ring_arguments(args)?
        } else {
            args.iter().map(|a|self.infer(a.kind.value).map(|p|p.0)).collect::<Result<Vec<_>>>()?
        };
        if !self.generic_levels.is_empty() { self.drain()? }
        if name=="omega" { return self.omega(expected) }
        let goal = self.zonk(expected)?;
        // Match branches can leave the motive applied to a constructor.
        // Keep predicate applications intact for occurrence selection.
        let goal = if continuation { self.beta(&goal)? }
            else if name!="frame" && !matches!(*goal,Id(..)) { self.whnf(&goal)? } else { goal };
        for p in &mut proofs { *p = self.zonk(p)? }
        let (ctx,levels) = self.tactic_ctx(&goal,&proofs)?;
        let mut simp = Simp::in_context(self.module.env(),levels,&ctx);
        let mut steps = args;
        let result = match name {
            "chain_eq" => {
                let Some((start, pairs)) = proofs.split_first() else {
                    return Err(err("expected chain_eq(start, (next, proof), ...)"))
                };
                let Id(_,left,right) = &*goal else { return Err(err("chain_eq needs an equality")) };
                if !simp.convertible(left,start)? {
                    return Err(err(format!("chain_eq start expected {}, got {}",
                        self.tactic_term(left),self.tactic_term(start))).at(args[0].span))
                }
                steps = &args[1..];
                let mut paths = Vec::new();
                for (pair,arg) in pairs.iter().zip(steps) {
                    let Pair(_,x,p) = &**pair else {
                        return Err(err("expected (next, proof)").at(arg.span))
                    };
                    paths.push((x.clone(),p.clone()));
                }
                let proof = simp.chain_eq(start,&paths);
                let end = paths.last().map_or(start,|pair|&pair.0);
                if proof.is_ok() && !simp.convertible(right,end)? {
                    return Err(err(format!("chain_eq endpoint mismatch after step {}, expected {}, got {}",
                        paths.len(),self.tactic_term(right),self.tactic_term(end))).at(args[paths.len()].span))
                }
                proof
            }
            "congr_args" => {
                let Some((head,paths)) = proofs.split_first() else {
                    return Err(err("expected congr_args(head, proofs...)"))
                };
                let Id(_,x,y) = &*goal else { return Err(err("congr_args needs an equality")) };
                let (f,left) = x.spine();
                let (g,right) = y.spine();
                if head!=f || head!=g || left.len()!=right.len() {
                    return Err(err(format!("congr_args expected matching heads and arity, goal {} == {}",
                        self.tactic_term(x),self.tactic_term(y))).at(args[0].span))
                }
                let count = left.iter().zip(right).filter(|(a,b)| *a!=b).count();
                if paths.len()!=count {
                    let e = err(format!("congr_args expected {count} argument proofs, got {}",paths.len()));
                    return Err(if let Some(extra) = args.get(count+1) { e.at(extra.span) } else { e })
                }
                steps = &args[1..];
                simp.congr_args(&goal,paths)
            }
            "nat_ring" => {
                let [add,mul,add_zero,zero_add,add_succ,add_assoc,add_comm,
                    mul_zero,mul_succ,mul_assoc,mul_comm,left_distrib] = proofs.as_slice() else {
                    unreachable!()
                };
                let laws = NatLemmas {
                    add: constant(add).unwrap(), mul: constant(mul).unwrap(),
                    add_zero: add_zero.clone(), zero_add: zero_add.clone(), add_succ: add_succ.clone(),
                    add_assoc: add_assoc.clone(), add_comm: add_comm.clone(), mul_zero: mul_zero.clone(),
                    mul_succ: mul_succ.clone(), mul_assoc: mul_assoc.clone(), mul_comm: mul_comm.clone(),
                    left_distrib: left_distrib.clone(),
                };
                simp.nat_ring(&goal,&laws).map_err(ProofError::from)
            }
            "finite_cases" => {
                let mut vars = vec![];
                for (p,a) in proofs.iter().zip(args) {
                    let Var(i) = **p else { return Err(err("expected local variable").at(a.span)) };
                    vars.push(i);
                }
                simp.finite_cases(&goal,&vars)
            }
            "frame" => {
                if proofs.len() < 3 {
                    return Err(err("expected frame(previous, weaken, results...)"))
                };
                steps = &args[2..];
                simp.frame(&goal,&proofs[2..],&proofs[0],&proofs[1])
            }
            "rw"|"rw_then"|"rewrite" => {
                let rules = proofs.iter().zip(options).map(|(proof,(reverse,occ))|
                    RwStep { proof:proof.clone(),reverse,occ }).collect::<Vec<_>>();
                if continuation { simp.rw_then(&goal,&rules,&proofs[rules.len()]) }
                else { simp.rw(&goal,&rules) }
            }
            "ext_pi" => simp.ext_pi(&goal).map_err(ProofError::from),
            "ext_sigma" => {
                let [first,second] = proofs.as_slice() else {
                    return Err(err("expected ext_sigma(first, second)"))
                };
                simp.ext_sigma(&goal,first,second).map_err(ProofError::from)
            }
            "unfold_eq" => {
                let Id(_,left,right) = &*goal else { return Err(err("unfold_eq needs an equality")) };
                simp.unfold_eq(left,&folds,folds.len()).map_err(ProofError::from).and_then(|(end,p)| {
                    if simp.convertible(&end,right)? { Ok(p) }
                    else { Err(ProofError::Endpoint { step:steps.len(),expected:end,actual:right.clone() }) }
                })
            }
            "rewrite_exact" => simp.rewrite_exact(&goal,&proofs),
            _ => {
                for (proof,arg) in proofs.iter().zip(args) {
                    simp.insert_proof(proof.clone()).map_err(|e|Error::from(e).at(arg.span))?;
                }
                if name=="simp" { simp.simp_eq(&goal,64) }
                else { simp.expose(&goal,&folds,64) }.map_err(ProofError::from)
            }
        };
        result.map_err(|e| {
            let mut error = self.tactic_error(name,steps,&proofs,&goal,e);
            if matches!(name,"simp"|"expose"|"nat_ring") && let Id(_,x,y) = &*goal {
                let (a,b) = simp.residual().map_or((x,y),|(a,b)|(a,b));
                error.message.push_str(&format!(" ({} == {})",self.tactic_term(a),self.tactic_term(b)));
            }
            error
        })
    }
    fn calculation(&mut self, name: &str, expected: &E, args: &[Node<Arg>]) -> Result<E> {
        let order = &self.module.order.as_ref().ok_or_else(||err("missing Nat order"))?.laws;
        let mut terms = vec![];
        let mut relations = vec![];
        let mut weights = vec![];
        let steps = if name=="calc" {
            let (first,rest) = args.split_first().ok_or_else(||err("expected calc(start, steps...)"))?;
            terms.push(self.infer(first.kind.value)?.0);
            rest
        } else { args };
        for step in steps {
            let parts = match &self.ast[step.kind.value].kind {
                X::Tuple(xs) => xs.as_slice(),
                _ => &[],
            };
            let proof = match (name,parts) {
                ("calc",[rel,rhs,p]) => {
                    relations.push(match self.ident(*rel) {
                        Some("Eq") => CalcRel::Eq,
                        Some("Le") => CalcRel::Le,
                        Some("Lt") => CalcRel::Lt,
                        _ => return Err(err("expected Eq, Le or Lt").at(self.ast[*rel].span)),
                    });
                    terms.push(self.infer(*rhs)?.0);
                    *p
                }
                ("calc",_) => return Err(err("expected (relation, next, proof)").at(step.span)),
                (_,[weight,p]) => {
                    let w = &self.ast[*weight];
                    let X::Nat(i) = w.kind else { return Err(err("expected Nat weight").at(w.span)) };
                    weights.push(natural(self.ast[i]).map_err(|e|e.at(w.span))?);
                    *p
                }
                _ => return Err(err("expected (weight, proof)").at(step.span)),
            };
            let (term,ty) = self.infer(proof)?;
            self.check_calc_order(&ty).map_err(|e|e.at(step.span))?;
            terms.push(term);
        }
        if !self.generic_levels.is_empty() { self.drain()? }
        let goal = self.zonk(expected)?;
        self.check_calc_order(&goal)?;
        for t in &mut terms { *t = self.zonk(t)? }
        let (ctx,levels) = self.tactic_ctx(&goal,&terms)?;
        let simp = Simp::in_context(self.module.env(),levels,&ctx);
        let proof = if name=="calc" {
            let path: Vec<_> = relations.into_iter().zip(terms[1..].as_chunks::<2>().0)
                .map(|(rel,[rhs,proof])|CalcStep { rel,rhs:rhs.clone(),proof:proof.clone() }).collect();
            simp.calc(order,&terms[0],&path)
        } else {
            let bounds: Vec<_> = weights.into_iter().zip(terms.iter().cloned()).collect();
            simp.linarith_chain(order,&bounds)
        }.map_err(|e|self.tactic_error(name,steps,&terms,&goal,e))?;
        // The producer checks its computed conclusion. Also check it against
        // the caller's goal, even when this proof is an unused local binding.
        let actual = self.type_of(&proof)?;
        if !simp.convertible(&goal,&actual)? {
            let step = steps.len().saturating_sub(1);
            return Err(self.tactic_error(name,steps,&terms,&goal,
                ProofError::Endpoint { step,expected:goal.clone(),actual }))
        }
        Ok(proof)
    }
    // Check even unused laws at their source spans. Operations are closed
    // constants, so their applications can be built directly under Nat binders.
    fn ring_arguments(&mut self, args:&[Node<Arg>]) -> Result<Vec<E>> {
        if args.len()!=12 { return Err(err("expected nat_ring(add, mul, ten laws)")) }
        let mut terms = vec![];
        let binary = bind(&[Nat.expr(),Nat.expr()],Nat.expr(),false);
        for arg in &args[..2] {
            let (op,ty) = self.infer(arg.kind.value)?;
            if !matches!(&*op,Const(_,ls) if ls.is_empty()) {
                return Err(err("expected monomorphic operation name").at(arg.span))
            }
            self.unify(&ty,&binary,arg.span)?;
            terms.push(op);
        }
        if terms[0]==terms[1] {
            return Err(err("nat_ring needs distinct operations").at(args[1].span))
        }
        let add = |x,y| terms[0].apps([x,y]);
        let mul = |x,y| terms[1].apps([x,y]);
        let (x,y,z) = (||var(2),||var(1),||var(0));
        let succ = |t| Succ(t).expr();
        let laws = [
            (1,add(z(),Zero.expr()),z()),
            (1,add(Zero.expr(),z()),z()),
            (2,add(y(),succ(z())),succ(add(y(),z()))),
            (3,add(add(x(),y()),z()),add(x(),add(y(),z()))),
            (2,add(y(),z()),add(z(),y())),
            (1,mul(z(),Zero.expr()),Zero.expr()),
            (2,mul(y(),succ(z())),add(mul(y(),z()),y())),
            (3,mul(mul(x(),y()),z()),mul(x(),mul(y(),z()))),
            (2,mul(y(),z()),mul(z(),y())),
            (3,mul(x(),add(y(),z())),add(mul(x(),y()),mul(x(),z()))),
        ];
        for (arg,(arity,l,r)) in args[2..].iter().zip(laws) {
            let ty = bind(&vec![Nat.expr();arity],Id(Nat.expr(),l,r).expr(),false);
            let proof = self.check(arg.kind.value,&ty).map_err(|mut e| {
                e.message = format!("nat_ring law {} failed: {}",terms.len()-1,e.message);
                e
            })?;
            terms.push(proof);
        }
        Ok(terms)
    }
    pub(super) fn tactic_term(&self, t:&E) -> String {
        fn render(el:&Elab<'_>, t:&E, budget:&mut usize) -> String {
            if *budget==0 { return "…".into() }
            *budget-=1;
            match &**t {
                Var(i) if (*i as usize)<el.ctx.len() =>
                    el.ctx.names[el.ctx.len()-1-*i as usize].map_or_else(
                        ||solve::brief(el.module,t),|n|el.ast[n].to_string()),
                NatLit(n) => n.to_string(),
                Id(_,x,y) => format!("{} == {}",render(el,x,budget),render(el,y,budget)),
                Lam(..) => "λ…".into(),
                ElimNat(..) => "ElimNat(…)".into(),
                Const(i,_) if matches!(el.module.env.decl(*i).map(|d|&d.kind),Ok(Kind::Rec { .. })) =>
                    format!("rec#{i}"),
                Succ(x) => format!("Succ({})",render(el,x,budget)),
                App(..) => {
                    let (h,args) = t.spine();
                    if let [x,y] = args.as_slice() && let Const(id,_) = &**h
                        && let Some(order) = &el.module.order
                        && let Some(i) = order.ops.iter().position(|op|op==id) {
                        return format!("{} {} {}",render(el,x,budget),["+","*","<=","<"][i],render(el,y,budget))
                    }
                    let head = render(el,h,budget);
                    let mut parts = vec![];
                    for a in args {
                        if *budget==0 { parts.push("…".into()); break }
                        parts.push(render(el,&a,budget));
                    }
                    format!("{head}({})",parts.join(", "))
                }
                _ => solve::brief(el.module,t),
            }
        }
        let mut out = render(self,t,&mut 16);
        if out.len()>96 {
            out.truncate(out.floor_char_boundary(96));
            out.push('…');
        }
        out
    }
    fn tactic_error(&self, name: &str, steps: &[Node<Arg>], proofs: &[E], goal: &E, e: ProofError) -> Error {
        let show = |t:&E| self.tactic_term(t);
        let at = |step:usize, msg:String| {
            let (step,label) = if name=="congr_args" && let Id(_,x,y) = &**goal {
                // Producer indices include unchanged arguments.
                let n = x.spine().1.iter().zip(y.spine().1).take(step).filter(|(a,b)| *a!=b).count();
                (n,format!("argument {} ",step+1))
            } else if matches!(name,"chain_eq"|"calc"|"linarith_chain") { (step,format!("step {} ",step+1)) }
            else { (step,String::new()) };
            let mut e = err(format!("{name} {label}{msg}"));
            if let Some(a) = steps.get(step) { e = e.at(a.span) }
            e
        };
        match e {
            ProofError::NotEquality(step) if name=="linarith_chain" =>
                at(step,"expected Nat equality or order".into()),
            ProofError::NotEquality(step) => at(step,"expected equality proof".into()),
            ProofError::Kernel(k) => {
                let mut e = Error::from(k);
                e.message = match e.kernel {
                    Some(k::Error::Mismatch) => format!("{name} could not prove the equality"),
                    Some(k::Error::Fuel) => format!("{name} exhausted its rewrite or kernel budget"),
                    _ => format!("{name} failed: {}",e.message),
                };
                e
            }
            ProofError::NotBinary(i) | ProofError::Duplicate(i) => {
                let step = proofs.iter().rposition(|p|matches!(**p,Var(j) if i==j))
                    .unwrap_or(steps.len());
                at(step,if matches!(e,ProofError::Duplicate(_)) { "duplicate variable" }
                    else { "expected a two-constructor enumeration" }.into())
            }
            ProofError::Counterexample(xs) if xs.is_empty() => err("finite_cases needs a split to prove this goal"),
            ProofError::Counterexample(xs) => {
                let values = xs.iter().map(|(i,x)| {
                    let local = self.ctx.names[self.ctx.len()-1-*i as usize];
                    format!("{} = {}",local.map_or("_",|n|self.ast[n]),show(x))
                }).collect::<Vec<_>>().join(", ");
                err(format!("finite_cases failed for {values}"))
            }
            ProofError::Gap { step,expected,actual } if name!="frame" =>
                at(step,format!("expected {}, got {}",show(&expected),show(&actual))),
            ProofError::Gap { step,expected,actual } =>
                at(step,format!("destination gap, expected {}, got {}",show(&expected),show(&actual))),
            ProofError::Endpoint { step,expected,actual } =>
                at(step,format!("endpoint mismatch, expected {}, got {}",show(&expected),show(&actual))),
            // Frame rewrite indices count generated paths, not Result arguments.
            ProofError::NoMatch { lhs,.. } if name=="frame" =>
                err(format!("frame could not find register read {}",show(&lhs))),
            ProofError::NoMatch { step,lhs } =>
                at(step,format!("no match for {} at rewrite {}",show(&lhs),step+1)),
            ProofError::Rewrite { step,residual,occurrence } =>
                at(step,format!("rewrite step {} left residual {} (occurrence {})",step+1,show(&residual),occurrence)),
        }
    }

    fn call(&mut self, mut h: Idx, args: &[Node<Arg>], span: Span, expected: Option<&E>, call: bool) -> Result<(E,E)> {
        // Explicit type arguments occupy just the leading slots. Later
        // implicit parameters and instances still use ordinary insertion.
        let combined;
        let (angle_count,args) = if let X::Generic(f,types,_) = &self.ast[h].kind {
            h = *f;
            let all = if args.is_empty() { types.as_slice() } else {
                combined = types.iter().chain(args).cloned().collect::<Vec<_>>();
                combined.as_slice()
            };
            (types.len(),all)
        } else { (0,args) };
        let mut ls = None;
        if let X::Universes(f,us) = &self.ast[h].kind {
            ls = Some(us.iter().map(|i|self.level(*i)).collect::<Result<Vec<_>>>()?);
            h = *f;
        }
        let explicit = if let X::Unary(s::Unary::Explicit,f) = self.ast[h].kind {
            h=f; true
        } else { false };
        let mut uniform = vec![];
        let mut field_start = 0;
        let mut params = Arc::default();
        let mut receiver = None;
        let (mut term,mut ty) = if let X::Project(x,n) = self.ast[h].kind {
            let (v,t) = self.infer(x)?;
            let t = self.whnf(&t)?;
            let name = self.ast[n.kind];
            let family = constant(&t).and_then(|id| self.module.families.get(&id));
            // Fields always win, including fields whose values are functions.
            if matches!(*t,Sigma(..)) || family.is_some_and(|f|f.fields.iter().any(|s|s==name)) {
                if ls.is_some() || explicit { return Err(err("expected global")) }
                self.project(v,&t,name)?
            } else {
                let owner = match (&*t,family) {
                    (_,Some(f)) => f.owner.as_str(),
                    (Nat,_) => "Nat",
                    _ => return Err(err(format!("unknown observation or method `{name}`")).at(n.span)),
                };
                let key = format!("{owner}::{name}");
                let g = self.global(&key).ok_or_else(||
                    err(format!("unknown observation or method `{key}`")).at(n.span))?;
                let id = g.id;
                params = g.params.clone();
                let us = self.arguments(self.module.env.decl(id)?.univ_params,ls,span)?;
                receiver = Some((v,t,self.ast[x].span));
                (Const(id,us.clone()).expr(),self.signature(id,&us)?)
            }
        } else if let X::Path(p) = &self.ast[h].kind {
            let sym = p.last().unwrap().kind;
            let name = self.ast[sym];
            if p.len() == 1 && let Some(i) = self.ctx.local(sym) {
                if ls.is_some() { return Err(err("local cannot take universes")) }
                let (mut v,mut t) = self.local(i)?;
                // A named IH still denotes the result at the current arguments.
                if let Some(initial) = self.recursion.iter().find(|c| c.ih==i).and_then(|c|c.initial) {
                    for j in 0..self.varied.len() {
                        self.apply_known(&mut v,&mut t,self.local(initial+j)?.0)?;
                    }
                }
                (v,t)
            } else if p.len()==1 && self.function.is_some_and(|h| h.name.kind == sym) {
                if ls.is_some() { return Err(err("recursive calls inherit universes")) }
                return self.recursive_call(args,explicit,span,expected)
            } else if let Some(g) = self.path(p)? {
                // A named field disambiguates a record value from its type.
                // Reuse the generated constructor's complete telescope.
                let g = if call && let Some(f) = self.module.families.get(&g.id)
                    && let [(ctor,_)] = f.ctors.as_slice()
                    && args.iter().any(|a|a.kind.name.is_some_and(|n|
                        f.fields.iter().any(|s|s==self.ast[n.kind])
                        && !g.params.iter().skip(angle_count).any(|p|p.name.as_ref()==self.ast[n.kind]))) {
                    self.exact(&format!("{}::{ctor}",f.owner)).ok_or_else(||err("missing record constructor"))?
                } else { g };
                let id = g.id;
                params = g.params.clone();
                let us = if let Ok(entry) = self.module.env.decl(id) {
                    if let Kind::Ctor { fields,.. } = &entry.kind {
                        field_start = params.len().saturating_sub(fields.len());
                    }
                    if !explicit && !args.is_empty() && matches!(entry.kind,Kind::Ctor { .. })
                        && let Some(goal) = expected {
                        uniform = self.constructor_parameters(id,goal)?;
                    }
                    self.arguments(entry.univ_params,ls,span)?
                } else {
                    let us: Vec<_> = (0..self.univs.len() as u16).map(L::param).collect();
                    if ls.is_some_and(|x|x!=us) { return Err(err("nonuniform recursive universes")) }
                    us
                };
                (Const(id,us.clone()).expr(),self.signature(id,&us)?)
            } else {
                let syntax = match name {
                    "Concat" => Some("++"), "Vec" => Some("[T; n]"), "AnonCtor" => Some("⟨…⟩"),
                    "Same" => Some("≈"), "Not" => Some("¬"), _ => None,
                };
                if let Some(form) = syntax {
                    return Err(err(format!("unknown name `{name}`: define `{name}` in scope to use `{form}`")).at(self.ast[h].span))
                }
                if args.iter().any(|x|x.kind.name.is_some()) { return Err(err("unexpected named argument")) }
                return self.primitive(name,ls,args,span,expected).map_err(|e|e.at(self.ast[h].span))
            }
        } else {
            if ls.is_some() || explicit { return Err(err("expected global")) }
            self.infer(h)?
        };
        let mut named = HashMap::new();
        let mut positional = vec![];
        for arg in args {
            if let Some(n) = arg.kind.name {
                if named.insert(self.ast[n.kind],arg.kind.value).is_some() {
                    return Err(err("duplicate argument").at(n.span))
                }
            } else { positional.push(arg.kind.value) }
        }
        let mut pos = positional.into_iter();
        let mut obligations = vec![];
        for (i,p) in params.iter().enumerate() {
            // Named fields take precedence over a uniform parameter of the
            // same name. Angle arguments still fill the parameter position.
            let shadowed = i < field_start && named.contains_key(p.name.as_ref())
                && params[field_start..].iter().any(|f|f.name==p.name);
            if !shadowed && i < angle_count && named.contains_key(p.name.as_ref()) {
                return Err(err("duplicate argument").at(span))
            }
            let explicit = explicit || i < angle_count;
            if i >= angle_count && explicit_param(p.mode)
                && let Some((v,t,site)) = receiver.take() {
                if named.contains_key(p.name.as_ref()) { return Err(err("duplicate receiver").at(span)) }
                let (a,b) = self.pi(&ty)?;
                self.unify(&t,&a,site)?;
                term = term.app(v.clone());
                ty = self.sub(&b,&v)?;
                continue
            }
            let input = if shadowed { None } else { named.remove(p.name.as_ref()) };
            let input = input.or_else(|| {
                if explicit || explicit_param(p.mode) { pos.next() } else { None }
            });
            let default = p.default.as_ref().filter(|_|call);
            if input.is_none() && default.is_none() && (explicit || explicit_param(p.mode)) { break }
            let (a,b) = self.pi(&ty)?;
            let x = if let Some(i) = input { self.check(i,&a)? }
            else if let Some(value) = default {
                let (head,prior) = term.spine();
                let Const(_,levels) = &**head else { return Err(err("default requires a global function")) };
                let fuel = self.work.get_mut();
                let value = fuel.levels(value,levels)?;
                fuel.replace(&value,&prior,0,0)?
            } else {
                let m = self.named_term(self.ast[h].span,a.clone(),Some(p.name.clone()))?;
                if let Some(value) = uniform.get(i) { self.unify(&m,value,span)? }
                if p.mode==Mode::Inst { obligations.push((m.clone(),a)); }
                m
            };
            term = term.app(x.clone());
            ty = self.sub(&b,&x)?;
        }
        if receiver.is_some() { return Err(err("method needs an explicit receiver").at(span)) }
        if !named.is_empty() { return Err(err("unknown or unreachable named argument")) }
        (term,ty) = self.positional(term,ty,pos)?;
        if !obligations.is_empty() {
            if let Some(t) = expected { self.unify(&ty,t,span)? }
            for (m,t) in obligations { self.solve_instance(&m,&t,span)? }
        }
        Ok((term,ty))
    }
    fn positional(&mut self, mut term: E, mut ty: E, args: impl Iterator<Item=Idx>) -> Result<(E,E)> {
        for i in args {
            let (a,b) = self.pi(&ty)?;
            let x = self.check(i,&a)?;
            term = term.app(x.clone());
            ty = self.sub(&b,&x)?;
        }
        Ok((term,ty))
    }
    pub(super) fn arguments(&mut self, n: u16, supplied: Option<Vec<L>>, span: Span) -> Result<Vec<L>> {
        if let Some(ls) = supplied {
            if ls.len()!=n as usize { return Err(err("universe arity mismatch")) }
            Ok(ls)
        } else { (0..n).map(|_|self.fresh_level(span)).collect() }
    }
    fn recursive_call(&mut self, args: &[Node<Arg>], explicit: bool, span: Span, expected: Option<&E>) -> Result<(E,E)> {
        let header = self.function.unwrap();
        let params = &header.params;
        // Preserve full calls spelling out the fixed implicit locals. Argument
        // count alone cannot distinguish them from arguments to the result.
        let all = explicit || (args.len() >= params.len() && params.iter().zip(args).enumerate().all(|(i,(p,a))| {
            if explicit_param(p.kind.mode) { return true }
            let mut arg = a.kind.value;
            while let X::Group(inner) = self.ast[arg].kind { arg = inner }
            matches!(&self.ast[arg].kind, X::Path(path)
                if path.len()==1 && self.ctx.local(path[0].kind)==Some(i))
        }));
        if all && !explicit && params.iter().any(|p| !explicit_param(p.kind.mode)) {
            let mark = self.metas.mark();
            let recursive = self.recursive;
            let children = self.recursion.len();
            let ctx = self.ctx.clone();
            // Commit the full spelling only after checking the suffix and
            // result. Never roll back work or retry a resource failure.
            let attempt = |el: &mut Self, all| -> Result<_> {
                let pair = el.recursive_application(args,all,span)?;
                if let Some(t) = expected { el.unify(&pair.1,t,span)? }
                Ok(pair)
            };
            match attempt(self,true) {
                Err(e) if !e.is_resource_error() => {
                    self.metas.rollback(mark);
                    self.recursive = recursive;
                    self.recursion.truncate(children);
                    self.ctx = ctx;
                    return attempt(self,false).map_err(|retry| {
                        if retry.is_resource_error() { return retry }
                        let mut original = e;
                        original.message.push_str(&format!(" (omitting implicit arguments: {})",retry.message));
                        original
                    })
                }
                result => return result,
            }
        }
        self.recursive_application(args,all,span)
    }
    fn recursive_application(&mut self, args: &[Node<Arg>], all: bool, span: Span) -> Result<(E,E)> {
        let header = self.function.unwrap();
        let params = &header.params;
        let invalid = || {
            let names = params.iter().filter(|p| all || explicit_param(p.kind.mode))
                .map(|p| self.ast[p.kind.name.kind]).collect::<Vec<_>>().join(", ");
            err(format!("recursive call must use a direct child and preserve fixed parameters. \
                Expected recursive telescope {}({names}) before result arguments",
                self.ast[header.name.kind])).at(span)
        };
        let parent = self.recursion.first().ok_or_else(invalid)?.parent;
        let mut named = HashMap::new();
        let mut actual = args.iter().filter(|a|a.kind.name.is_none());
        for a in args {
            if let Some(n) = a.kind.name && named.insert(n.kind,a.kind.value).is_some() {
                return Err(err("duplicate argument").at(n.span))
            }
        }
        let mut values = Vec::new();
        for (i,p) in params.iter().enumerate() {
            let want = self.work.borrow_mut().replace(&self.ctx.types[i],&values,0,0)?;
            let arg = if let Some(value) = named.remove(&p.kind.name.kind) {
                self.check(value,&want)?
            } else if all || explicit_param(p.kind.mode) {
                if let Some(a) = actual.next() {
                    self.check(a.kind.value,&want)?
                } else if let Some(value) = self.defaults.get(&p.kind.ty) {
                    self.work.get_mut().replace(value,&values,0,0)?
                } else { return Err(invalid()) }
            } else {
                let (a,t) = self.local(i)?;
                self.unify(&t,&want,p.span)?;
                a
            };
            if i!=parent && self.varied.binary_search(&i).is_err()
                && !matches!(*arg,Var(j) if j as usize==self.ctx.len()-1-i) {
                return Err(invalid())
            }
            values.push(arg);
        }
        let Var(j) = *values[parent] else { return Err(invalid()) };
        let child = self.recursion.iter().find(|c| c.field==self.ctx.len()-1-j as usize)
            .ok_or_else(invalid)?;
        let (mut v,mut ty) = self.local(child.ih)?;
        for &i in &self.varied { self.apply_known(&mut v,&mut ty,values[i].clone())? }
        self.recursive = true;
        if !named.is_empty() { return Err(err("unexpected named argument").at(span)) }
        self.positional(v,ty,actual.map(|a|a.kind.value))
    }
    fn nat_operator(&self, name: &str) -> Result<E> {
        let [add,mul,le,lt] = if self.use_order {
            self.module.order.as_ref().unwrap().ops
        } else {
            let laws = self.module.omega.as_ref()
                .ok_or_else(||err(format!("Nat {name} requires omega arithmetic")))?;
            [laws.add,laws.mul,laws.le,laws.lt]
        };
        let id = match name {
            "Add" => add, "Mul" => mul, "Le" => le, "Lt" => lt, _ => unreachable!(),
        };
        Ok(Const(id,vec![]).expr())
    }
    fn nat_operation(&mut self, name: &str, a: Idx, b: Idx) -> Result<(E,E)> {
        let op = self.nat_operator(name)?;
        let ty = if matches!(name,"Add"|"Mul") { Nat.expr() } else { Sort(L::zero()).expr() };
        let x = self.check(a,&Nat.expr())?;
        let y = self.check(b,&Nat.expr())?;
        Ok((op.apps([x,y]),ty))
    }
    fn primitive(&mut self, name: &str, ls: Option<Vec<L>>, args: &[Node<Arg>],
                 span: Span, expected: Option<&E>) -> Result<(E,E)> {
        let xs: Vec<_> = args.iter().map(|a|a.kind.value).collect();
        let level = match (name,ls.as_deref()) {
            (_,None) => L::zero(),
            ("Unit"|"Empty"|"SEmpty"|"Triv",Some([l])) => l.clone(),
            _ => return Err(err("unexpected universe arguments")),
        };
        let term = match (name,xs.as_slice()) {
            ("Type",[]) => Sort(level),
            // A nested call with the same bare head has already passed
            // lexical lookup in this context. Keep deep arithmetic trees
            // off the recursive call elaborator's stack.
            ("Add"|"Mul",[a,b]) => {
                let op = self.nat_operator(name)?;
                let mut pending = vec![None,Some(*b),Some(*a)];
                let mut values = vec![];
                while let Some(next) = pending.pop() {
                    if let Some(i) = next {
                        if let X::Call(f,args) = &self.ast[i].kind
                            && self.ident(*f)==Some(name)
                            && let [a,b] = args.as_slice()
                            && a.kind.name.is_none() && b.kind.name.is_none() {
                            self.work.get_mut().tick()?;
                            pending.extend([None,Some(b.kind.value),Some(a.kind.value)]);
                        } else {
                            values.push(self.check(i,&Nat.expr())?);
                        }
                    } else {
                        let y = values.pop().unwrap();
                        let x = values.pop().unwrap();
                        values.push(op.app(x).app(y));
                    }
                }
                return Ok((values.pop().unwrap(),Nat.expr()))
            }
            ("Lt"|"Le",[a,b]) => return self.nat_operation(name,*a,*b),
            ("Nat",[]) => Nat,
            ("Zero",[]) => Zero,
            ("Succ",[i]) => Succ(self.check(*i,&Nat.expr())?),
            ("Unit",[]) => Unit(level),
            ("Triv",[]) => Triv(level),
            ("Empty",[]) => Empty(level),
            ("SEmpty",[]) => SEmpty(level),
            ("Squash",[i]) => Squash(self.ty(*i)?.0),
            ("Pi"|"Sigma",[i]) => {
                let X::Lambda(ps,b) = &self.ast[*i].kind else { return Err(err("expected family lambda")) };
                let dom = self.telescope(ps,false)?;
                let (mut t,mut l) = self.ty(*b)?;
                for a in dom.into_iter().rev() {
                    self.ctx.pop_to(self.ctx.len()-1);
                    l = l.max(&self.sort_of(&a)?);
                    t = if name=="Pi" { Pi(a,t) } else { Sigma(a,t) }.expr();
                }
                return Ok((t,Sort(l).expr()))
            }
            ("Id"|"SEq",[t,x,y]) => {
                let t = self.ty(*t)?.0;
                let a = self.check(*x,&t)?;
                let b = self.check(*y,&t)?;
                if name=="Id" { Id(t,a,b) } else { SEq(t,a,b) }
            }
            ("Refl"|"SRefl"|"MkSquash",_) => {
                let (a,t) = match xs.as_slice() {
                    [t,x] => {
                        let t = self.ty(*t)?.0;
                        (self.check(*x,&t)?,t)
                    }
                    [x] => self.infer(*x)?,
                    [] => {
                        let t = expected.ok_or_else(||err("missing equality type"))?;
                        match (&*self.whnf(t)?,name) {
                            (Id(t,x,_),"Refl") | (SEq(t,x,_),"SRefl") => (x.clone(),t.clone()),
                            _ => return Err(err("expected equality")),
                        }
                    }
                    _ => return Err(err("wrong constructor arity")),
                };
                match name { "Refl"=>Refl(t,a), "SRefl"=>SRefl(t,a), _=>MkSquash(t,a) }
            }
            ("J",[m,b,p]) | ("j",[p,m,b]) => {
                let (p,pt) = self.infer(*p)?;
                let Id(t,x,_) = &*self.whnf(&pt)? else { return Err(err("expected Id proof")) };
                let path = Id(self.up(t,1)?,self.up(x,1)?,var(0)).expr();
                let sort = Sort(self.fresh_level(span)?).expr();
                let family = Pi(t.clone(),Pi(path,sort).expr()).expr();
                let m = self.check(*m,&family)?;
                let base = m.app(x.clone()).app(Refl(t.clone(),x.clone()).expr());
                J(m,self.check(*b,&base)?,p)
            }
            ("ElimEmpty"|"ElimSEmpty",[m,x]) => {
                let (x,t) = self.infer(*x)?;
                if !matches!((name,&*self.whnf(&t)?),("ElimEmpty",Empty(_))|("ElimSEmpty",SEmpty(_))) {
                    return Err(err("expected empty type"))
                }
                let ty = Pi(t,Sort(self.fresh_level(span)?).expr()).expr();
                let m = self.check(*m,&ty)?;
                if name=="ElimEmpty" { ElimEmpty(m,x) } else { ElimSEmpty(m,x) }
            }
            ("ElimSquash",[m,b,p]) => {
                let (p,t) = self.infer(*p)?;
                let Squash(a) = &*self.whnf(&t)? else { return Err(err("expected Squash")) };
                let ty = Pi(t,Sort(self.fresh_level(span)?).expr()).expr();
                let m = self.check(*m,&ty)?;
                let out = Squash(self.up(&m,1)?.app(MkSquash(self.up(a,1)?,var(0)).expr())).expr();
                ElimSquash(m,self.check(*b,&Pi(a.clone(),out).expr())?,p)
            }
            ("UnsquashEmpty",[p]) => {
                let (p,t) = self.infer(*p)?;
                if let Squash(a) = &*self.whnf(&t)? && matches!(&*self.whnf(a)?,Empty(_)) {
                    UnsquashEmpty(p)
                } else { return Err(err("expected Squash(Empty)")) }
            }
            ("Nat"|"Zero"|"Succ"|"Unit"|"Triv"|"Empty"|"SEmpty"|"Squash"|"Pi"|"Sigma"|
             "Id"|"SEq"|"J"|"j"|"Type"|"ElimEmpty"|"ElimSEmpty"|"ElimSquash"|"UnsquashEmpty",_) =>
                return Err(err(format!("wrong number of arguments for `{name}`"))),
            _ => return Err(err(format!("unknown name `{name}`"))),
        }.expr();
        let ty = self.type_of(&term)?;
        Ok((term,ty))
    }
}
