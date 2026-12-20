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
    pub(super) owner: String,
    pub(super) fields: Vec<String>,
    direct_fold: bool,
}

fn header(item: &Item) -> (&s::Header,Option<Idx>) {
    match item {
        Item::Struct(h,t,_) | Item::Inductive(h,t,_) | Item::Coinductive(h,t,_) => (h,*t),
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
impl Module {
    // Recover a block only for the first omega preflight. The checked family
    // signatures contain the telescope, and K1 retains the field shapes.
    pub(super) fn nominal_block(&self, first: u32) -> k::Result<Decl> {
        let family = &self.families[&first];
        let entry = self.env.decl(first)?;
        let univ_params = entry.univ_params;
        let p = family.params;
        let (mut params, _) = strip_pi(entry.ty.clone());
        params.truncate(p);
        let mut members = Vec::new();
        for id in first..first+family.count as u32 {
            let f = &self.families[&id];
            let (mut domains, result) = strip_pi(self.env.decl(id)?.ty.clone());
            let indices = domains.split_off(p);
            let Sort(sort) = &*result else { return Err(k::Error::InvalidBlock) };
            let sort = sort.clone();
            if matches!(entry.kind,Kind::CoInd) {
                let mut fields = Vec::new();
                for proj in first+1..f.elim {
                    let Kind::Proj { shape,.. } = &self.env.decl(proj)?.kind else {
                        return Err(k::Error::InvalidBlock)
                    };
                    fields.push(shape.clone());
                }
                return Ok(Decl::CoInd(k::CoIndDecl { univ_params,params,indices,sort,fields }))
            }
            let mut ctors = Vec::new();
            for &(_,ctor) in &f.ctors {
                let c = self.env.decl(ctor)?;
                let Kind::Ctor { fields,.. } = &c.kind else { return Err(k::Error::InvalidBlock) };
                let (_,target) = strip_pi(c.ty.clone());
                let result_indices = target.spine().1.split_off(p);
                ctors.push(CtorDecl { fields:fields.clone(),result_indices });
            }
            members.push(IndDecl { indices,sort,ctors });
        }
        Ok(Decl::IndBlock(k::IndBlock { univ_params,params,members }))
    }
}

impl Elab<'_> {
    // A minor premise often presents the expected family behind an
    // applied motive. Only uniform parameters are known before checking
    // constructor fields. Indices still have to agree after application.
    pub(super) fn constructor_parameters(&self, ctor: u32, goal: &E) -> Result<Vec<E>> {
        let goal = self.beta(goal)?;
        let (head,mut args) = goal.spine();
        if let Const(id,_) = &**head && let Some(f) = self.module.families.get(id)
            && f.ctors.iter().any(|(_,c)|*c==ctor) {
            args.truncate(f.params);
            return Ok(args)
        }
        Ok(vec![])
    }
    pub(super) fn nominal(&mut self, roots: &[s::DeclId]) -> Result<Decl> {
        let first = self.module.env.len() as u32;
        let count = roots.len();
        let (h,_) = header(&self.ast[roots[0]].kind.item);
        self.universes(h)?;
        let params = self.telescope(&h.params,false)?;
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
                let other = self.telescope(&hd.params,false)?;
                for (a,b) in other.iter().zip(&params) {
                    if !self.same(a,b)? { return Err(err("different mutual parameters")) }
                }
            }
            let result = if let Some(t) = annotation { self.ty(t)?.0 } else {
                let mut sort = L::zero();
                for (param, domain) in hd.params.iter().zip(&params) {
                    if param.kind.generic && let Sort(u) = &**domain { sort = sort.max(u); }
                }
                Sort(sort).expr()
            };
            let (indices,sort) = strip_pi(result.clone());
            let Sort(l) = &*sort else { return Err(err("family must end in Sort")) };
            members.push(IndDecl { indices, sort:l.clone(), ctors: vec![] });
            self.pending.signatures.push(bind(&params,result,false));
            rec += match item {
                Item::Struct(..) => 1,
                Item::Inductive(_,_,cs) => cs.len() as u32,
                _ => 0,
            };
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
            let owner = format!("{}{}",self.scope,self.ast[header(&self.ast[r].kind.item).0.name.kind]);
            let mut family = Family {owner,first,count,params:p,elim:rec+i as u32,ctors:vec![],fields:vec![],direct_fold:false};
            match &self.ast[r].kind.item {
                item @ (Item::Inductive(..) | Item::Struct(..)) => {
                    let generated;
                    let cs = if let Item::Struct(h,_,fs) = item {
                        if !members[i].indices.is_empty() { return Err(err("struct needs a sort")) }
                        family.fields = fs.iter().map(|f|self.ast[f.kind.name.kind].to_owned()).collect();
                        let params = fs.iter().map(|f| Node { span:f.span, kind:Param {
                            generic:false, braced:false, name:f.kind.name, mode:Mode::Explicit, ty:f.kind.value,
                        }}).collect();
                        generated = Node { span:h.name.span, kind:s::Ctor { name:h.name, params, result:None }};
                        std::slice::from_ref(&generated)
                    } else if let Item::Inductive(_,_,cs) = item { cs.as_slice() } else { unreachable!() };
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
                        for a in &mut ps { a.mode = Mode::Implicit; a.default = None; }
                        ps.extend(self.parameters(&c.kind.params));
                        let name = self.ast[c.kind.name.kind];
                        let name = if matches!(item,Item::Struct(..)) { format!("Mk{name}") } else { name.to_owned() };
                        let owner = self.ast[header(item).0.name.kind];
                        if self.exact(&format!("{}{owner}::{name}",self.scope)).is_some() {
                            return Err(err("duplicate global").at(c.kind.name.span))
                        }
                        self.publish_as(name.clone(),c.kind.name.span,next,ps)?;
                        family.ctors.push((name,next));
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
                    let univ_params = self.finish_header(h)?;
                    let member = members.pop().unwrap();
                    return Ok(Decl::CoInd(k::CoIndDecl { univ_params,params:self.zonks(&params)?,
                        indices:self.zonks(&member.indices)?,sort:self.level_zonk(&member.sort)?,
                        fields:self.zonk_fields(fields)? }))
                }
                _ => unreachable!(),
            }
            let member = &members[i];
            let mut rec = member.ctors.iter().flat_map(|c| &c.fields).filter_map(|f| match f {
                FieldDecl::Rec {tele,..} => Some(tele),
                _ => None,
            }).peekable();
            family.direct_fold = count==1 && member.indices.is_empty()
                && rec.peek().is_some() && rec.all(Vec::is_empty);
            self.pending.families.push((id,family));
        }
        let univ_params = self.finish_header(h)?;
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
    pub(super) fn apply_known(&self, term: &mut E, ty: &mut E, arg: E) -> Result<()> {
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
        if let [(_,ctor)] = f.ctors.as_slice() {
            // Build projections under a fresh receiver. A later field's
            // motive substitutes earlier projections into its domain.
            let n = self.ctx.len();
            self.ctx.push(None,t.clone());
            let mut fields = self.signature(*ctor,us)?;
            let mut params = Vec::new();
            for a in args {
                fields = self.sub(&self.pi(&fields)?.1,&a)?;
                params.push(self.up(&a,1)?);
            }
            fields = self.up(&fields,1)?;
            for i in 0..=j {
                let (domain,rest) = self.pi(&fields)?;
                let mut levels = us.clone();
                levels.push(self.sort_of(&domain)?);
                let mut ty = self.up(&self.signature(f.elim,&levels)?,1)?;
                let mut rec = Const(f.elim,levels).expr();
                for p in &params { self.apply_known(&mut rec,&mut ty,p.clone())? }
                let motive = Lam(t.clone(),domain.clone()).expr();
                self.apply_known(&mut rec,&mut ty,self.up(&motive,1)?)?;
                let (dom,_) = strip_pi(self.pi(&ty)?.0);
                let minor = bind(&dom,var(dom.len()-1-i),true);
                let projection = rec.app(minor).app(var(0));
                if i==j {
                    self.ctx.pop_to(n);
                    return Ok((self.sub(&projection,&x)?,self.sub(&domain,&x)?))
                }
                fields = self.sub(&rest,&projection)?;
            }
            unreachable!()
        }
        let v = Const(id+1+j as u32,us.clone()).expr().apps(args).app(x);
        let ty = self.type_of(&v)?;
        Ok((v,ty))
    }
    pub(super) fn corec(&mut self, target: &[s::Name], init: Idx, fields: &[Node<Field>],
                        expected: &E, span: Span) -> Result<E> {
        let t = self.whnf(expected)?;
        let (h,args) = t.spine();
        let Const(id,us) = &**h else { return Err(err("expected codata")) };
        if self.path(target)?.map(|g|g.id)!=Some(*id) ||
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
    // Generalize explicit leaves of the parameter telescope. No fixed
    // argument (including the major premise) may depend on a varied one.
    fn fold_goal(&mut self, x: &E, expected: &E) -> Result<(E,Vec<E>)> {
        let Var(i) = **x else { return Ok((expected.clone(),vec![])) };
        let n = self.ctx.len();
        let parent = n-1-i as usize;
        let mut fixed = vec![false;n];
        fixed[parent] = true;
        for (j,t) in self.ctx.types.iter().enumerate() {
            self.mark_locals(t,&mut fixed[..j])?;
        }
        let mut args = vec![];
        let mut used = vec![false;n];
        let mut dom = vec![];
        for (j,p) in self.function.unwrap().params.iter().enumerate() {
            if fixed[j] || !explicit_param(p.kind.mode) { continue }
            let (v,t) = self.local(j)?;
            used[parent] = false;
            self.mark_locals(&t,&mut used)?;
            if used[parent] { continue }
            self.varied.push(j);
            args.push(v);
            dom.push(self.up(&t,dom.len())?);
        }
        let body = abstract_vars(self.work.get_mut(),&args,expected)?;
        Ok((bind(&dom,body,false),args))
    }
    // For Succ(n), abstract n over the predecessor before introducing
    // the unused Nat IH. The outer motive binds the index and scrutinee.
    fn split_motive(&mut self, case: &NatCase, dom: &[E], expected: &E, level: &L) -> Result<E> {
        let sort = Sort(level.clone()).expr();
        let unit = Unit(level.clone()).expr();
        let (base,step) = match case {
            NatCase::Succ(k) => (unit,abstract_vars(self.work.get_mut(),std::slice::from_ref(k),expected)?),
            NatCase::Zero => (expected.clone(),unit),
        };
        let family = Lam(Nat.expr(),sort.clone()).expr();
        let step = Lam(Nat.expr(),Lam(sort,self.up(&step,1)?).expr()).expr();
        let body = ElimNat(family,self.up(&base,2)?,self.up(&step,2)?,var(1)).expr();
        Ok(bind(dom,body,true))
    }
}

// Rows carry absolute local levels. Specializing a column adds fresh
// field columns without renumbering tests or bindings from earlier splits.
#[derive(Clone)]
struct Row<'a> {
    arm: &'a Node<Arm>,
    used: &'a std::cell::Cell<bool>,
    tests: Vec<(usize,s::PatId)>,
    bindings: Vec<(SymId,usize)>,
}

struct Branch<'a> {
    name: &'a str,
    fields: usize,
    children: Vec<Option<usize>>,
    rows: Vec<Row<'a>>,
}

struct Column<'a> {
    level: usize,
    rows: Vec<Row<'a>>,
    annotation: Option<Idx>,
    defining: bool,
    infer: bool,
    general: Vec<usize>,
    automatic: bool,
}

impl<'m> Elab<'m> {
    fn branches<'a>(&self, ty: &E, column: &Column<'a>) -> Result<Vec<Branch<'a>>> where 'm: 'a {
        let mut branches = Vec::new();
        if matches!(**ty,Nat) {
            branches.push(Branch { name:"Zero",fields:0,children:vec![],rows:vec![] });
            branches.push(Branch { name:"Succ",fields:1,children:vec![Some(0)],rows:vec![] });
        } else {
            let id = constant(ty).ok_or_else(||err("expected inductive scrutinee"))?;
            if !matches!(self.module.env.decl(id)?.kind,Kind::Ind) { return Err(err("expected inductive")) }
            let family = &self.module.families[&id];
            for j in family.first..family.first+family.count as u32 {
                for (name,cid) in &self.module.families[&j].ctors {
                    let Kind::Ctor {fields,..} = &self.module.env.decl(*cid)?.kind else { unreachable!() };
                    let children = fields.iter().enumerate().filter_map(|(i, field)| {
                        let FieldDecl::Rec { member, tele, .. } = field else { return None };
                        let direct = tele.is_empty() && family.first + u32::from(*member) == id;
                        Some(direct.then_some(i))
                    }).collect();
                    branches.push(Branch { name,fields:fields.len(),children,rows:vec![] });
                }
            }
        }
        let n = self.ctx.len();
        let positions: HashMap<_,_> = branches.iter().enumerate().map(|(i,b)|(b.name,i)).collect();
        for row in &column.rows {
            let cost = 1 + row.tests.len() + row.bindings.len();
            self.work.borrow_mut().charge(cost)?;
            let Some(pos) = row.tests.iter().position(|(i,_)| *i==column.level) else {
                self.work.borrow_mut().charge(cost.saturating_mul(branches.len()))?;
                for branch in &mut branches { branch.rows.push(row.clone()) }
                continue
            };
            let mut row = row.clone();
            let (_,pat) = row.tests.remove(pos);
            let node = &self.ast[pat];
            let (name,ps) = match &node.kind {
                Pattern::Path(p,ps) => {
                    let name = self.ast[p.last().unwrap().kind];
                    if p.len()>1 {
                        let id = self.path(p)?.unwrap().id;
                        if !constant(ty).and_then(|i|self.module.families.get(&i))
                            .is_some_and(|f| (f.first..f.first+f.count as u32).any(|i|
                                self.module.families[&i].ctors.iter().any(|(_,c)|*c==id))) {
                            return Err(err("unexpected qualified constructor").at(node.span))
                        }
                    }
                    (name,ps.as_deref().unwrap_or_default())
                }
                Pattern::Nat(_) if !matches!(**ty,Nat) =>
                    return Err(err("numeric pattern requires Nat").at(node.span)),
                Pattern::Nat(n) if term::natural(self.ast[*n]).map_err(|e|e.at(node.span))?==0 => ("Zero",&[][..]),
                _ => return Err(err("expected constructor pattern").at(node.span)),
            };
            let index = positions.get(name).ok_or_else(||err(format!("unexpected arm {name}")).at(node.span))?;
            let branch = &mut branches[*index];
            let fields = branch.fields;
            let ih = branch.children.len();
            let separate = row.arm.kind.ih.as_deref().filter(|_| pat==row.arm.kind.pat);
            if ps.len()!=fields && (separate.is_some() || ps.len()!=fields+ih) {
                return Err(err(format!("{name} field pattern arity: expected {fields}, found {}",ps.len())).at(node.span))
            }
            if let Some(xs) = separate && xs.len()!=ih {
                return Err(err(format!("{name} IH arity: expected {ih}, found {}",xs.len())).at(row.arm.span))
            }
            for (i,&p) in ps.iter().chain(separate.unwrap_or_default()).enumerate() {
                if matches!(self.ast[p].kind,Pattern::Wild) { continue }
                if i>=fields && !matches!(&self.ast[p].kind,Pattern::Path(path,None) if path.len()==1) {
                    return Err(err("expected IH name or _").at(self.ast[p].span))
                }
                row.tests.push((n+i,p));
            }
            branch.rows.push(row);
        }
        Ok(branches)
    }

    // Abstract in context order. An omitted intermediate would leave its
    // old type referring to an index that changes in the branch.
    fn generalize(&mut self, names: &[s::Name], targets: &[E], goal: &E) -> Result<Vec<usize>> {
        let n = self.ctx.len();
        let mut changing = vec![false;n];
        for target in targets {
            if let Var(i) = **target { changing[n-1-i as usize] = true }
        }
        let mut selected = vec![false;n];
        for name in names {
            let i = self.ctx.local(name.kind).ok_or_else(||
                err(format!("unknown generalizing local {}",self.ast[name.kind])).at(name.span))?;
            if selected[i] || changing[i] {
                return Err(err("duplicate generalizing local or match target").at(name.span))
            }
            selected[i] = true;
        }
        let mut missing = vec![false;n];
        let mut levels = vec![];
        for i in 0..=n {
            let mut deps = vec![false;i];
            self.mark_locals(if i==n { goal } else { &self.ctx.types[i] },&mut deps)?;
            if i==n || selected[i] {
                if let Some(j) = (0..i).find(|&j| deps[j] && missing[j]) {
                    let name = self.ctx.names[j].map_or("_",|s|self.ast[s]);
                    return Err(err(format!("missing dependency {name} in generalizing")))
                }
                if i==n { break }
                levels.push(i);
                changing[i] = true;
            } else if !changing[i] && (0..i).any(|j| deps[j] && changing[j]) {
                missing[i] = true;
                changing[i] = true;
            }
        }
        Ok(levels)
    }

    pub(super) fn match_term(&mut self, scrut: Idx, names: &[s::Name], annotation: Option<Idx>,
                            arms: &[Node<Arm>], expected: Option<&E>, span: Span) -> Result<(E,E)> {
        let infer = expected.is_none();
        let result = if let Some(t) = expected { t.clone() } else {
            let level = self.fresh_level(span)?;
            self.fresh(span,Sort(level).expr())?
        };
        let (x,ty) = self.infer(scrut)?;
        let level = self.ctx.len();
        let used = vec![std::cell::Cell::new(false);arms.len()];
        let mut rows = vec![];
        for (i,arm) in arms.iter().enumerate() {
            let pat = arm.kind.pat;
            let tests = if matches!(self.ast[pat].kind,Pattern::Wild) {
                if i+1!=arms.len() || arm.kind.ih.is_some() {
                    return Err(err("wildcard must be final and cannot bind IHs").at(arm.span))
                }
                vec![]
            } else { vec![(level,pat)] };
            rows.push(Row { arm,used:&used[i],tests,bindings:vec![] });
        }
        let mut general = vec![];
        let defining = self.defining==Some(scrut);
        if !names.is_empty() {
            let ty = self.whnf(&ty)?;
            let mut targets = vec![];
            if let Some(id) = constant(&ty) && let Some(f) = self.module.families.get(&id) {
                targets.extend(ty.spine().1.into_iter().skip(f.params));
            }
            targets.push(x.clone());
            general = self.generalize(names,&targets,&result)?;
            if defining { self.varied.clone_from(&general) }
        }
        let column = Column { level,rows,annotation,defining,infer,general,automatic:names.is_empty() };
        let value = self.column(column,x,ty,&result,span)?;
        for (arm,used) in arms.iter().zip(used) {
            if !used.get() { return Err(err("duplicate arm or unreachable pattern").at(arm.span)) }
        }
        Ok((value,if infer { self.zonk(&result)? } else { result }))
    }

    // Inspect the minor premises before choosing a motive. Keep the
    // ordinary motive when no constructor is ruled out (in particular
    // when an index is a neutral field of the constructor).
    fn impossible_minors(&mut self, ty: &E, case: &NatCase, impossible: &mut [bool]) -> Result<()> {
        let n = self.ctx.len();
        let (motive,mut rest) = self.pi(ty)?;
        self.ctx.push(None,motive);
        let result = impossible.iter_mut().try_for_each(|skip| {
            let (minor,next) = self.pi(&rest)?;
            let (dom,result) = strip_pi(minor.clone());
            let base = self.ctx.len();
            for t in dom { self.ctx.push(None,t) }
            let other = nat_case(&self.whnf(&result.spine().1[0])?);
            *skip = matches!((case,other), (NatCase::Zero,Some(NatCase::Succ(_)))
                | (NatCase::Succ(_),Some(NatCase::Zero)));
            self.ctx.pop_to(base);
            self.ctx.push(None,minor);
            rest = next;
            Ok(())
        });
        self.ctx.pop_to(n);
        result
    }

    fn column(&mut self, mut column: Column<'_>, x: E, ty: E, expected: &E, span: Span) -> Result<E> {
        let ty = self.whnf(&ty)?;
        let mut branches = self.branches(&ty,&column)?;
        let annotation = column.annotation;
        let infer = column.infer;
        let defining = column.defining.then_some(&x);
        let fold = matches!(*ty,Nat) || constant(&ty).is_some_and(|id| self.module.families[&id].direct_fold);
        let (goal,initial) = if !column.general.is_empty() {
            let mut dom = vec![];
            let mut args = vec![];
            for &level in &column.general {
                let (v,t) = self.local(level)?;
                dom.push(abstract_vars(self.work.get_mut(),&args,&t)?);
                args.push(v);
            }
            let body = abstract_vars(self.work.get_mut(),&args,expected)?;
            (bind(&dom,body,false),args)
        } else if column.defining && fold {
            let goal = self.fold_goal(&x,expected)?;
            column.general.clone_from(&self.varied);
            goal
        } else { (expected.clone(),vec![]) };
        let expected = &goal;
        if matches!(&*ty,Nat) {
            let m = if let Some(i) = annotation {
                let sort = Sort(self.sort_of(expected)?).expr();
                self.check(i,&Pi(Nat.expr(),sort).expr())?
            } else if infer {
                Lam(Nat.expr(),self.up(expected,1)?).expr()
            } else { motive(self.work.get_mut(),&[Nat.expr()],std::slice::from_ref(&x),expected)? };
            let base = self.minor(defining,&column,&mut branches[0],m.app(Zero.expr()))?;
            let step_ty = Pi(Nat.expr(),Pi(self.up(&m,1)?.app(var(0)),
                self.up(&m,2)?.app(Succ(var(1)).expr())).expr()).expr();
            let step = self.minor(defining,&column,&mut branches[1],step_ty)?;
            if defining.is_some() { self.check_fold(&x,&[base.clone(),step.clone()])? }
            self.unify(&m.app(x.clone()),expected,span)?;
            return Ok(ElimNat(m,base,step,x).expr().apps(initial))
        }
        let (h,args) = ty.spine();
        let Const(id,us) = &**h else { return Err(err("expected inductive scrutinee")) };
        if !matches!(self.module.env.decl(*id)?.kind,Kind::Ind) { return Err(err("expected inductive")) }
        let family = &self.module.families[id];
        let level = self.sort_of(expected)?;
        let mut ls = us.clone();
        ls.push(level.clone());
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
        // Feasibility depends on this column's index alone. A row without
        // a test here was copied to every branch, even under a named outer
        // pattern. Discard impossible branches before any row can be used.
        let mut impossible = vec![false;branches.len()];
        let split = if annotation.is_none() && family.count==1 && targets.len()==2
            && let Some(case) = nat_case(&self.whnf(&targets[0])?) {
            self.impossible_minors(&ty,&case,&mut impossible)?;
            impossible.contains(&true).then_some(case)
        } else { None };
        for (index,j) in members.clone().enumerate() {
            let goal = self.pi(&ty)?.0;
            let m = if let Some(&i) = motives.get(index) {
                self.check(i,&goal)?
            } else {
                let (dom,_) = strip_pi(goal);
                if let Some(case) = &split {
                    self.split_motive(case,&dom,expected,&level)?
                } else if j==*id && !infer { motive(self.work.get_mut(),&dom,&targets,expected)? }
                else { bind(&dom,self.up(expected,dom.len())?,true) }
            };
            self.apply_known(&mut term,&mut ty,m)?;
        }
        let mut minors = vec![];
        for (branch,impossible) in branches.iter_mut().zip(impossible) {
            let minor_ty = self.pi(&ty)?.0;
            let minor = if impossible {
                bind(&strip_pi(minor_ty).0,Triv(level.clone()).expr(),true)
            } else {
                self.minor(defining,&column,branch,minor_ty)?
            };
            if defining.is_some() { minors.push(minor.clone()) }
            self.apply_known(&mut term,&mut ty,minor)?;
        }
        if defining.is_some() { self.check_fold(&x,&minors)? }
        for t in targets { self.apply_known(&mut term,&mut ty,t)? }
        self.unify(&ty,expected,span)?;
        Ok(term.apps(initial))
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
    fn minor(&mut self, x: Option<&E>, column: &Column<'_>, branch: &mut Branch<'_>, mut ty: E) -> Result<E> {
        let n = self.ctx.len();
        let fields = branch.fields;
        let children = &branch.children;
        let width = fields+children.len();
        let mut rows = std::mem::take(&mut branch.rows);
        if rows.is_empty() { return Err(err(format!("missing arm {}",branch.name))) }
        for _ in 0..width {
            let (a,b) = self.pi(&ty)?;
            self.ctx.push(None,a);
            ty=b;
        }
        // A bare field name denotes a binder unless its known carrier
        // supplies that nullary constructor. IHs are always binders.
        for row in &mut rows {
            let tests = std::mem::take(&mut row.tests);
            for (level,p) in tests {
                if level>=n && let Pattern::Path(path,None) = &self.ast[p].kind && let [name] = path.as_slice() {
                    let label = self.ast[name.kind];
                    let ctor = if level>=n+fields { false } else if label=="Zero" || self.resolve(label).is_some() {
                        let t = self.whnf(&self.local(level)?.1)?;
                        matches!(*t,Nat) && label=="Zero" ||
                            constant(&t).and_then(|id|self.module.families.get(&id))
                                .is_some_and(|f| f.ctors.iter().any(|(s,_)|s==label))
                    } else { false };
                    if !ctor {
                        if row.bindings.iter().any(|&(s,_)|s==name.kind) {
                            return Err(err("expected distinct field and IH names").at(name.span))
                        }
                        row.bindings.push((name.kind,level));
                        continue
                    }
                }
                row.tests.push((level,p));
            }
        }
        let mark = self.recursion.len();
        if let Some(Var(i)) = x.map(|t| &**t) {
            for (j,&child) in children.iter().enumerate() {
                if let Some(child) = child {
                    self.recursion.push(Child { parent:n-1-*i as usize, field:n+child,
                        ih:n+fields+j, initial:column.automatic.then_some(n+width) });
                }
            }
        }
        for &level in &column.general {
            let (a,b) = self.pi(&ty)?;
            let name = self.ctx.names[level].filter(|&s| self.ctx.local(s)==Some(level));
            self.ctx.push(name,a);
            ty = b;
        }
        let row = &rows[0];
        let b = if let Some(&(level,p)) = row.tests.first() {
            let (v,t) = self.local(level)?;
            let column = Column { level,rows,annotation:None,defining:false,infer:false,general:vec![],automatic:false };
            let goal = self.beta(&ty)?;
            self.enter()?;
            let b = self.column(column,v,t,&goal,self.ast[p].span);
            self.depth.set(self.depth.get()-1);
            b.map_err(|mut e| {
                if e.message.starts_with("missing arm") { e.message.push_str(&format!(" inside {}",branch.name)) }
                e.at(self.ast[p].span)
            })?
        } else {
            row.used.set(true);
            // Different rows can name the same column differently.
            for &(s,i) in &row.bindings {
                self.ctx.names[i] = Some(s);
                self.ctx.index.entry(s).or_default().push(i);
            }
            let b = self.check(row.arm.kind.body,&ty);
            for &(s,i) in &row.bindings {
                self.ctx.index.get_mut(&s).unwrap().pop();
                self.ctx.names[i] = None;
            }
            b?
        };
        self.recursion.truncate(mark);
        let result = bind(&self.ctx.types[n..],b,true);
        self.ctx.pop_to(n);
        Ok(result)
    }
}

enum NatCase { Zero, Succ(E) }
fn nat_case(t: &E) -> Option<NatCase> {
    match &**t {
        Zero | NatLit(0) => Some(NatCase::Zero),
        Succ(k) => Some(NatCase::Succ(k.clone())),
        NatLit(n) => Some(NatCase::Succ(NatLit(n-1).expr())),
        _ => None,
    }
}

// Abstract variable indices and the target simultaneously. Non-variable
// scrutinees use a constant motive, avoiding guesses about occurrences.
pub(super) fn motive(fuel: &mut Fuel, dom: &[E], targets: &[E], expected: &E) -> Result<E> {
    Ok(bind(dom,abstract_vars(fuel,targets,expected)?,true))
}
fn abstract_vars(fuel: &mut Fuel, targets: &[E], expected: &E) -> Result<E> {
    if targets.is_empty() { return Ok(expected.clone()) }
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
    Ok(body)
}

// Specialize a user-declared Bool, Option or List eliminator to a constant motive.
// Check constructor shapes before assuming the order of the step binders.
impl Elab<'_> {
    pub(super) fn state_elim(&mut self, ty: &E, result: &E, sequence: bool) -> Result<(E,bool,Option<E>,bool)> {
        let option = sequence && constant(ty).and_then(|id|self.module.families.get(&id))
            .is_some_and(|f|f.owner.rsplit("::").next()==Some("Option"));
        let (name,base,step) = if option { ("Option","None","Some") }
            else if sequence { ("List","Nil","Cons") }
            else { ("Bool","False","True") };
        let invalid = || err(format!("expected {name} with constructors {base} and {step}"));
        let (h,args) = ty.spine();
        let Const(id,us) = &**h else { return Err(invalid()) };
        let f = self.module.families.get(id).ok_or_else(invalid)?;
        if f.owner.rsplit("::").next()!=Some(name) || f.count!=1 || args.len()!=f.params
            || f.ctors.len()!=2 { return Err(invalid()) }
        if !f.ctors.iter().any(|(ctor,_)|ctor==base) || !f.ctors.iter().any(|(ctor,_)|ctor==step) {
            return Err(invalid())
        }
        let mut element = None;
        for (ctor,cid) in &f.ctors {
            let Kind::Ctor { fields,.. } = &self.module.env.decl(*cid)?.kind else { return Err(invalid()) };
            if sequence && ctor==step {
                if option {
                    if !matches!(fields.as_slice(),[FieldDecl::Plain(_)]) { return Err(invalid()) }
                } else if !matches!(fields.as_slice(),[FieldDecl::Plain(_),FieldDecl::Rec { .. }])
                    || !f.direct_fold { return Err(invalid()) }
                let mut signature = self.signature(*cid,us)?;
                for a in &args { signature = self.sub(&self.pi(&signature)?.1,a)? }
                element = Some(self.pi(&signature)?.0);
            } else if !fields.is_empty() { return Err(invalid()) }
        }
        let mut levels = us.clone();
        levels.push(self.sort_of(result)?);
        let motive = Lam(ty.clone(),self.up(result,1)?).expr();
        Ok((Const(f.elim,levels).expr().apps(args).app(motive),f.ctors[0].0==base,element,option))
    }
}
