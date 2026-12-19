use super::*;
use k::{FieldDecl, IndDecl, CtorDecl};
use s::{Pattern, Arm, Field};

#[derive(Debug)]
pub(super) struct Family {
    first: u32,
    count: usize,
    params: usize,
    elim: u32,
    pub(super) ctors: Vec<(String, u32)>,
    fields: Vec<String>,
}

fn header(item: &Item) -> (&s::Header,Option<Idx>) {
    match item {
        Item::Inductive(h,t,_) | Item::Coinductive(h,t,_) => (h,*t),
        _ => unreachable!(),
    }
}
fn strip_pi(mut t: E) -> (Vec<E>,E) {
    let mut dom = vec![];
    while let Pi(a,b) = &*t {
        dom.push(a.clone());
        t = b.clone();
    }
    (dom,t)
}
impl Elab<'_> {
    pub(super) fn nominal(&mut self, roots: &[s::DeclId]) -> Result<Decl> {
        let first = self.module.env.len() as u32;
        let count = roots.len();
        let (h,_) = header(&self.ast[roots[0]].kind.item);
        let univ_params = self.universes(h)?;
        let params = self.telescope(&h.params)?;
        let p = params.len();
        let mut members = vec![];
        let mut next = first + count as u32;
        let mut rec = next;
        for (i,&r) in roots.iter().enumerate() {
            let item = &self.ast[r].kind.item;
            let (hd,annotation) = header(item);
            if !hd.universes.iter().map(|n|n.kind).eq(h.universes.iter().map(|n|n.kind))
                || !hd.params.iter().map(|x|(x.kind.name.kind,x.kind.mode))
                    .eq(h.params.iter().map(|x|(x.kind.name.kind,x.kind.mode))) {
                return Err(err("mutual headers must share parameters and universes").at(hd.name.span))
            }
            if i!=0 {
                self.ctx.pop_to(0);
                let other = self.telescope(&hd.params)?;
                for (a,b) in other.iter().zip(&params) {
                    if !self.same(a,b)? { return Err(err("different mutual parameters")) }
                }
            }
            let result = if let Some(t) = annotation { self.ty(t)?.0 } else { Sort(L::zero()).expr() };
            let (indices,sort) = strip_pi(result.clone());
            let Sort(l) = &*sort else { return Err(err("family must end in Sort")) };
            members.push(IndDecl { indices, sort:l.clone(), ctors: vec![] });
            self.pending.signatures.push(bind(&params,result,false));
            if let Item::Inductive(_,_,cs) = item { rec += cs.len() as u32 }
        }
        for (i,&r) in roots.iter().enumerate() {
            let (hd,_) = header(&self.ast[r].kind.item);
            // Header modes describe constructor arguments. Family applications
            // always spell their uniform parameters, as in List(A).
            let mut ps = self.parameters(&hd.params);
            for param in &mut ps { param.mode = Mode::Explicit; }
            self.publish(hd.name, first + i as u32, ps)?;
        }
        for (i,&r) in roots.iter().enumerate() {
            let id = first+i as u32;
            let mut family = Family {first,count,params:p,elim:rec+i as u32,ctors:vec![],fields:vec![]};
            match &self.ast[r].kind.item {
                Item::Inductive(_,_,cs) => {
                    for c in cs {
                        let mut fields = vec![];
                        let mut seen = HashSet::new();
                        for f in &c.kind.params {
                            if !seen.insert(f.kind.name.kind) { return Err(err("duplicate field").at(f.span)) }
                            let t = self.ty(f.kind.ty)?.0;
                            fields.push(self.field(&t,p).map_err(|e|e.at(f.span))?);
                            self.push_param(&f.kind,t)?;
                        }
                        let result_indices = if let Some(t) = c.kind.result {
                            let ty = self.ty(t)?.0;
                            self.indices(&self.zonk(&ty)?,id,p,0)?
                        } else if members[i].indices.is_empty() { vec![] }
                        else { return Err(err("indexed constructor needs a result").at(c.span)) };
                        self.ctx.pop_to(p);
                        members[i].ctors.push(CtorDecl {fields,result_indices});
                        let mut ps = self.parameters(&h.params);
                        for a in &mut ps { a.mode = Mode::Implicit }
                        ps.extend(self.parameters(&c.kind.params));
                        self.publish(c.kind.name,next,ps)?;
                        family.ctors.push((self.ast[c.kind.name.kind].to_owned(),next));
                        next += 1;
                    }
                }
                Item::Coinductive(_,_,fs) => {
                    // K1 checks observations under both parameters and indices.
                    for t in &members[i].indices { self.ctx.push(None,t.clone()); }
                    let mut fields = vec![];
                    let mut seen = HashSet::new();
                    for f in fs {
                        if !seen.insert(f.kind.name.kind) { return Err(err("duplicate observation").at(f.span)) }
                        let t = self.ty(f.kind.value)?.0;
                        fields.push(self.field(&t,p).map_err(|e|e.at(f.span))?);
                        family.fields.push(self.ast[f.kind.name.kind].to_owned());
                    }
                    family.elim = first+1+fs.len() as u32;
                    self.pending.families.push((id,family));
                    self.finish()?;
                    let member = members.pop().unwrap();
                    return Ok(Decl::CoInd(k::CoIndDecl { univ_params,params:self.zonks(&params)?,
                        indices:self.zonks(&member.indices)?,sort:self.level_zonk(&member.sort)?,
                        fields:self.zonk_fields(fields)? }))
                }
                _ => unreachable!(),
            }
            self.pending.families.push((id,family));
        }
        self.finish()?;
        for m in &mut members {
            m.indices = self.zonks(&m.indices)?;
            m.sort = self.level_zonk(&m.sort)?;
            for c in &mut m.ctors {
                c.fields = self.zonk_fields(std::mem::take(&mut c.fields))?;
                c.result_indices = self.zonks(&c.result_indices)?;
            }
        }
        Ok(Decl::IndBlock(k::IndBlock {univ_params, params:self.zonks(&params)?,members}))
    }
    fn zonks(&self, ts: &[E]) -> Result<Vec<E>> { ts.iter().map(|t|self.zonk(t)).collect() }
    fn zonk_fields(&self, fields: Vec<FieldDecl>) -> Result<Vec<FieldDecl>> {
        fields.into_iter().map(|f| Ok(match f {
            FieldDecl::Plain(t) => FieldDecl::Plain(self.zonk(&t)?),
            FieldDecl::Rec {member,tele,indices} =>
                FieldDecl::Rec {member,tele:self.zonks(&tele)?,indices:self.zonks(&indices)?},
        })).collect()
    }
    fn indices(&self, t: &E, family: u32, p: usize, extra: usize) -> Result<Vec<E>> {
        let (h,args) = t.spine();
        let n = self.ctx.len()+extra;
        if !matches!(&**h,Const(id,_) if *id==family) || args.len()<p ||
            (0..p).any(|i| !matches!(*args[i],Var(j) if j as usize==n-1-i)) {
            return Err(err("wrong family or nonuniform parameters"))
        }
        Ok(args[p..].to_vec())
    }
    fn field(&self, t: &E, p: usize) -> Result<FieldDecl> {
        let (tele,end) = strip_pi(self.zonk(t)?);
        let first = self.module.env.len() as u32;
        if let Some(id) = constant(&end) && id>=first && (id-first) < self.pending.signatures.len() as u32 {
            let indices = self.indices(&end,id,p,tele.len())?;
            return Ok(FieldDecl::Rec {member:(id-first).try_into().map_err(|_|err("too many members"))?,
                tele,indices})
        }
        Ok(FieldDecl::Plain(t.clone()))
    }
    fn apply_known(&self, term: &mut E, ty: &mut E, arg: E) -> Result<()> {
        *ty = self.sub(&self.pi(ty)?.1,&arg)?;
        *term = term.app(arg);
        Ok(())
    }
    pub(super) fn project(&mut self, x: E, t: &E, field: &str) -> Result<(E,E)> {
        let t = self.whnf(t)?;
        if let Sigma(a,b) = &*t {
            return match field {
                "0"|"fst" => Ok((Fst(x).expr(),a.clone())),
                "1"|"snd" => Ok((Snd(x.clone()).expr(),self.sub(b,&Fst(x).expr())?)),
                _ => Err(err("unknown Sigma projection")),
            }
        }
        let (h,args) = t.spine();
        let Const(id,us) = &**h else { return Err(err("expected record or codata")) };
        let f = self.module.families.get(id).ok_or_else(||err("unknown codata"))?;
        let j = f.fields.iter().position(|s|s==field).ok_or_else(||err("unknown observation"))?;
        let v = Const(id+1+j as u32,us.clone()).expr().apps(args).app(x);
        let ty = self.type_of(&v)?;
        Ok((v,ty))
    }
    pub(super) fn corec(&mut self, target: &[s::Name], init: Idx, fields: &[Node<Field>],
                        expected: &E, span: Span) -> Result<E> {
        let t = self.whnf(expected)?;
        let (h,args) = t.spine();
        let Const(id,us) = &**h else { return Err(err("expected codata")) };
        if target.len()!=1 || self.module.lookup(self.ast[target[0].kind])!=Some(*id) ||
            !matches!(self.module.env.decl(*id)?.kind,Kind::CoInd) {
            return Err(err("wrong corec target"))
        }
        let f = &self.module.families[id];
        let (params,indices) = args.split_at_checked(f.params).ok_or_else(||err("missing codata parameters"))?;
        let (init,state) = self.infer(init)?;
        let mut ls = us.clone();
        ls.push(self.sort_of(&state)?);
        let mut ty = self.signature(f.elim,&ls)?;
        let mut term = Const(f.elim,ls).expr();
        for a in params { self.apply_known(&mut term,&mut ty,a.clone())? }
        // Lift the inferred seed type to a constant family over the index telescope.
        let (dom,_) = strip_pi(self.pi(&ty)?.0);
        let state = bind(&dom,self.up(&state,dom.len())?,true);
        self.apply_known(&mut term,&mut ty,state)?;
        if fields.len()!=f.fields.len() { return Err(err("wrong number of corec steps")) }
        let steps: HashMap<_,_> = fields.iter().map(|s| (self.ast[s.kind.name.kind],s)).collect();
        for name in &f.fields {
            let step = steps.get(name.as_str())
                .ok_or_else(||err(format!("missing step {name}")))?;
            let v = self.check(step.kind.value,&self.pi(&ty)?.0)?;
            self.apply_known(&mut term,&mut ty,v)?;
        }
        for a in indices { self.apply_known(&mut term,&mut ty,a.clone())? }
        self.apply_known(&mut term,&mut ty,init)?;
        self.unify(&ty,expected,span)?;
        Ok(term)
    }
    pub(super) fn match_term(&mut self, scrut: Idx, annotation: Option<Idx>,
                            arms: &[Node<Arm>], expected: &E, span: Span) -> Result<E> {
        let (x,ty) = self.infer(scrut)?;
        let ty = self.whnf(&ty)?;
        let defining = (self.defining == Some(scrut)).then_some(&x);
        let mut cases = HashMap::new();
        for arm in arms {
            let (name,ps) = match &self.ast[arm.kind.pat].kind {
                Pattern::Path(p, ps) =>
                    (self.ast[self.path(p)?], ps.as_deref().unwrap_or_default()),
                Pattern::Nat(n) if self.ast[*n]=="0" => ("Zero",&[][..]),
                _ => return Err(err("expected constructor pattern").at(arm.span)),
            };
            if cases.insert(name,(ps,arm.kind.body)).is_some() {
                return Err(err("duplicate arm").at(arm.span))
            }
        }
        let take = |cases: &mut HashMap<_,_>, name: &str| cases.remove(name)
            .ok_or_else(||err(format!("missing arm {name}")));
        if matches!(&*ty,Nat) {
            let m = if let Some(i) = annotation {
                let sort = Sort(self.sort_of(expected)?).expr();
                self.check(i,&Pi(Nat.expr(),sort).expr())?
            } else { motive(self.work.get_mut(),&[Nat.expr()],std::slice::from_ref(&x),expected)? };
            let (ps,z) = take(&mut cases,"Zero")?;
            if !ps.is_empty() { return Err(err("Zero takes no arguments")) }
            let base = self.check(z,&m.app(Zero.expr()))?;
            let (ps,s) = take(&mut cases,"Succ")?;
            if !cases.is_empty() { return Err(err("unexpected arm")) }
            let step_ty = Pi(Nat.expr(),Pi(self.up(&m,1)?.app(var(0)),
                self.up(&m,2)?.app(Succ(var(1)).expr())).expr()).expr();
            let step = self.minor(defining, ps, s, step_ty, 1, &[Some(0)])?;
            if defining.is_some() { self.check_fold(&x,&[base.clone(),step.clone()])? }
            self.unify(&m.app(x.clone()),expected,span)?;
            return Ok(ElimNat(m,base,step,x).expr())
        }
        let (h,args) = ty.spine();
        let Const(id,us) = &**h else { return Err(err("expected inductive scrutinee")) };
        if !matches!(self.module.env.decl(*id)?.kind,Kind::Ind) { return Err(err("expected inductive")) }
        let family = &self.module.families[id];
        let mut ls = us.clone();
        ls.push(self.sort_of(expected)?);
        let mut ty = self.signature(family.elim,&ls)?;
        let mut term = Const(family.elim,ls).expr();
        for a in &args[..family.params] { self.apply_known(&mut term,&mut ty,a.clone())? }
        let mut targets = args[family.params..].to_vec();
        targets.push(x.clone());
        let members = family.first..family.first+family.count as u32;
        let motives = match &annotation {
            Some(i) => match &self.ast[*i].kind {
                X::Tuple(ms) if ms.len()==family.count => ms.as_slice(),
                _ if family.count==1 => std::slice::from_ref(i),
                _ => return Err(err("expected one motive per mutual member").at(self.ast[*i].span)),
            },
            None => &[],
        };
        for (index,j) in members.clone().enumerate() {
            let goal = self.pi(&ty)?.0;
            let m = if let Some(&i) = motives.get(index) {
                self.check(i,&goal)?
            } else {
                let (dom,_) = strip_pi(goal);
                if j==*id { motive(self.work.get_mut(),&dom,&targets,expected)? }
                else { bind(&dom,self.up(expected,dom.len())?,true) }
            };
            self.apply_known(&mut term,&mut ty,m)?;
        }
        let mut branches = vec![];
        for j in members {
            for (name,cid) in &self.module.families[&j].ctors {
                let (ps,b) = take(&mut cases,name)?;
                let Kind::Ctor {fields,..} = &self.module.env.decl(*cid)?.kind else { unreachable!() };
                // Every recursive field gets an IH. Only a direct child of
                // the matched family can also stand for a recursive self call.
                let children: Vec<_> = fields.iter().enumerate().filter_map(|(i, field)| {
                    let FieldDecl::Rec { member, tele, .. } = field else { return None };
                    let direct = tele.is_empty() && family.first + u32::from(*member) == *id;
                    Some(direct.then_some(i))
                }).collect();
                let minor = self.minor(defining, ps, b, self.pi(&ty)?.0, fields.len(), &children)?;
                if defining.is_some() { branches.push(minor.clone()) }
                self.apply_known(&mut term,&mut ty,minor)?;
            }
        }
        if !cases.is_empty() { return Err(err("unexpected arm")) }
        if defining.is_some() { self.check_fold(&x,&branches)? }
        for t in targets { self.apply_known(&mut term,&mut ty,t)? }
        self.unify(&ty,expected,span)?;
        Ok(term)
    }
    // An IH computes the fold with the original environment. Once a self
    // call uses one, no branch may close over the original scrutinee.
    fn check_fold(&self, x: &E, branches: &[E]) -> Result<()> {
        if !self.recursive { return Ok(()) }
        let Var(i) = **x else { unreachable!() };
        let mut used = vec![false;self.ctx.len()];
        for b in branches { self.mark_locals(&self.zonk(b)?,&mut used)? }
        if used[used.len()-1-i as usize] { return Err(err("recursive fold captures parent parameter")) }
        Ok(())
    }
    fn minor(&mut self, x: Option<&E>, ps: &[s::PatId], body: Idx, mut ty: E, fields: usize,
             children: &[Option<usize>]) -> Result<E> {
        let n = self.ctx.len();
        let width = fields+children.len();
        if ps.len()!=fields && ps.len()!=width { return Err(err("wrong pattern arity")) }
        let mut seen = HashSet::new();
        for i in 0..width {
            let sym = match ps.get(i).map(|p|&self.ast[*p].kind) {
                None | Some(Pattern::Wild) => None,
                Some(Pattern::Path(p,None)) if p.len()==1 && seen.insert(p[0].kind) => Some(p[0].kind),
                _ => return Err(err("expected distinct field and IH names")),
            };
            let (a,b) = self.pi(&ty)?;
            self.ctx.push(sym,a);
            ty=b;
        }
        let mark = self.recursion.len();
        if let Some(Var(i)) = x.map(|t| &**t) {
            for (j,&child) in children.iter().enumerate() {
                if let Some(child) = child {
                    self.recursion.push((n - 1 - *i as usize, n + child, n + fields + j));
                }
            }
        }
        let b = self.check(body,&ty)?;
        self.recursion.truncate(mark);
        let result = bind(&self.ctx.types[n..],b,true);
        self.ctx.pop_to(n);
        Ok(result)
    }
}

// Abstract variable indices and the target simultaneously. Non-variable
// scrutinees use a constant motive, avoiding guesses about occurrences.
pub(super) fn motive(fuel: &mut Fuel, dom: &[E], targets: &[E], expected: &E) -> Result<E> {
    fuel.charge(targets.len())?;
    let mut positions = HashMap::new();
    for (j,t) in targets.iter().rev().enumerate() {
        if let Var(i) = **t { positions.entry(i).or_insert(j as u32); }
    }
    let body = Walk::new(fuel).map(expected,0,&mut |t,d| {
        if t.loose_bvars() <= u64::from(d) { return Ok(Some(t.clone())) }
        if let Var(i) = **t {
            let j = positions.get(&(i-d));
            return Ok(Some(Var(j.map_or(i+targets.len() as u32,|j| d+j)).expr()))
        }
        Ok(None)
    })?;
    Ok(bind(dom,body,true))
}
