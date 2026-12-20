#![doc = include_str!("../README.md")]
use heather_k1::{self as k, Expr as E, Node::*, LevelExpr as L, Decl, Kind, Fuel};
use heather_syntax_v2::{self as s, Expr as X, ExprId as Idx, SymId, Span, Mode, Node, Param, Item};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
mod solve;
mod reduce;
mod term;
mod omega;
mod nominal;
mod instance;

const WORK: u64 = 10_000_000;
const MAX_DEPTH: usize = 64;
type Result<T> = std::result::Result<T, Error>;

#[derive(Debug)]
pub struct Error {
    pub span: Span,
    pub message: String,
    kernel: Option<k::Error>,
}
impl Error {
    pub fn is_resource_error(&self) -> bool {
        matches!(self.kernel, Some(k::Error::Fuel | k::Error::Depth | k::Error::Overflow))
    }
    fn at(mut self, span: Span) -> Self {
        if self.span.end == 0 { self.span = span }
        self
    }
}
fn err(message: impl Into<String>) -> Error {
    Error { span: Span { start: 0, end: 0 }, kernel: None, message: message.into() }
}
impl From<k::Error> for Error {
    fn from(e: k::Error) -> Self {
        let error = err(format!("K1 {e:?}"));
        Self { kernel: Some(e), ..error }
    }
}

// Keys live only for a walk over borrowed roots. Node addresses distinguish
// sharing without recursively comparing separately allocated, equal DAGs.
struct Walk<'a, T> {
    fuel: &'a mut Fuel,
    memo: HashMap<(*const k::Node,u32),T>,
}
impl<'a,T: Clone> Walk<'a,T> {
    fn new(fuel: &'a mut Fuel) -> Self { Self { fuel, memo: HashMap::new() } }
    fn visit(&mut self, t: &E, depth: u32, f: impl FnOnce(&mut Self) -> k::Result<T>) -> k::Result<T> {
        let key = (std::ptr::from_ref(&**t),depth);
        if let Some(v) = self.memo.get(&key) { return Ok(v.clone()) }
        self.fuel.tick()?;
        self.fuel.enter()?;
        let result = f(self);
        self.fuel.leave();
        let v = result?;
        self.memo.insert(key,v.clone());
        Ok(v)
    }
}
impl Walk<'_,E> {
    // Returning a replacement also prunes the subtree.
    fn map(&mut self, t: &E, depth: u32,
           f: &mut impl FnMut(&E,u32) -> k::Result<Option<E>>) -> k::Result<E> {
        let depth = if t.loose_bvars() == 0 { 0 } else { depth };
        self.visit(t,depth,|walk| {
            if let Some(v) = f(t,depth)? { return Ok(v) }
            let mut changed = false;
            let node = t.map(walk, |w,x,n| {
                let y = w.map(x,depth+n,f)?;
                changed |= !std::ptr::eq(&**x,&*y);
                Ok(y)
            }, |w,l| { w.fuel.charge(l.offsets().len())?; Ok(l.clone()) })?;
            Ok(if changed { node.expr() } else { t.clone() })
        })
    }
}

// A mut parameter is passed by value like any other explicit argument.
fn explicit_param(mode: Mode) -> bool { matches!(mode, Mode::Explicit | Mode::Mut) }

fn var(i: usize) -> E { Var(i as u32).expr() }
fn bind(dom: &[E], body: E, lambda: bool) -> E {
    let ctor = if lambda { Lam } else { Pi };
    dom.iter().rev().fold(body, |b, a| ctor(a.clone(), b).expr())
}
fn constant(e: &E) -> Option<u32> {
    if let Const(i, _) = **e.spine().0 { Some(i) } else { None }
}

#[derive(Clone, Debug)]
struct Parameter {
    name: Arc<str>,
    mode: Mode,
    // Open only over earlier parameters, in declaration order.
    default: Option<E>,
}
#[derive(Debug)]
struct Global { id: u32, params: Arc<[Parameter]> }

/// The checked prefix and its surface metadata. Failed declarations publish neither.
#[derive(Debug, Default)]
pub struct Module {
    env: k::Env,
    order: Option<omega::Order>,
    omega: Option<heather_k1_omega::NatArithLemmas>,
    names: HashMap<String, Global>,
    families: HashMap<u32, nominal::Family>,
    instances: HashMap<u32, instance::Bucket>,
}
pub fn elaborate(src: &str) -> Result<Module> {
    let mut module = Module::default();
    module.extend(&s::parse_file(src))?;
    Ok(module)
}
impl Module {
    pub fn env(&self) -> &k::Env { &self.env }
    pub fn lookup(&self, name: &str) -> Option<u32> { Some(self.names.get(name)?.id) }
    pub fn extend(&mut self, ast: &s::Ast<'_>) -> Result<()> {
        self.extend_with(ast, drop)
    }
    /// Like `extend`, yielding each accepted declaration in order across
    /// namespace boundaries, including opaque
    /// proof bodies and whole mutual blocks. On error the accepted prefix
    /// remains committed and has already been passed to `accept`.
    pub fn extend_with(&mut self, ast: &s::Ast<'_>, mut accept: impl FnMut(Decl)) -> Result<()> {
        if let Some(e) = ast.errors.first() {
            if e.found==s::Kind::Invalid {
                return Err(err(format!("invalid token (check literal digits and separators), expected {}",e.expected)).at(e.span))
            }
            return Err(err(format!("expected {}, found {:?}", e.expected, e.found)).at(e.span))
        }
        self.items(ast, &ast.roots, "", &mut accept)
    }
    fn items(&mut self, ast: &s::Ast<'_>, roots: &[s::DeclId], scope: &str,
             accept: &mut impl FnMut(Decl)) -> Result<()> {
        for &root in roots {
            if let Item::Namespace(name, members) = &ast[root].kind.item {
                self.items(ast, members, &format!("{scope}{}::", ast[name.kind]), accept)?;
            } else {
                let span = ast[root].span;
                let result = self.commit(ast,root,scope,None);
                let decl = if result.is_err() && (self.omega.is_none() || self.order.is_none()) {
                    let (omega,order) = omega::requested(ast,span,self.omega.is_none() && self.order.is_none());
                    if (omega && self.omega.is_none()) || (order && self.order.is_none()) {
                        self.commit_arithmetic(ast,root,scope,accept,omega,order)
                    } else { result }
                } else { result }.map_err(|e|e.at(span))?;
                accept(decl);
            }
        }
        Ok(())
    }
    fn commit(&mut self, ast: &s::Ast<'_>, root: s::DeclId, scope: &str,
              installation: Option<(&mut k::Env, &[Decl])>) -> Result<Decl> {
        let mut el = Elab::new(self, ast);
        el.scope = scope;
        // Omega seals multiplication and order. Calc needs the computational
        // definitions from its own installation, including in the header.
        el.use_order = self.order.is_some() &&
            (self.omega.is_none() || omega::requested(ast,ast[root].span,false).1);
        let decl = el.declaration(root).map_err(|e| el.metas.diagnostic(e, self, el.work.get_mut()))?;
        let Pending { names, families, .. } = el.pending;
        let instance = if ast[root].kind.instance {
            let name = match &ast[root].kind.item {
                Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, ..) => ast[h.name.kind],
                _ => return Err(err("invalid instance")),
            };
            let mut ty = match &decl {
                Decl::Axiom { ty, .. } | Decl::Def { ty, .. } => ty,
                _ => return Err(err("invalid instance")),
            };
            while let Pi(_, b) = &**ty { ty = b }
            Some((constant(ty).ok_or_else(|| err("instance needs a nominal head"))?,
                format!("{scope}{name}"), instance::key(&self.env, ty)))
        } else { None };
        if let Some((original,laws)) = installation {
            // Preflight the complete declaration before changing the original
            // prefix. K1 sees identical IDs, types and computation rules there.
            self.env.check_decl(&decl,WORK)?;
            for d in laws { original.add(d,WORK)?; }
            original.add(&decl,WORK)?;
        } else {
            self.env.add(&decl,WORK)?;
        }
        self.names.extend(names);
        self.families.extend(families);
        if let Some((head, name, key)) = instance {
            self.instances.entry(head).or_default().insert(name,key);
        }
        Ok(decl)
    }
}

#[derive(Default)]
struct Pending {
    names: HashMap<String, Global>,
    signatures: Vec<E>,
    families: Vec<(u32, nominal::Family)>,
}
#[derive(Clone)]
struct LocalDef {
    value: E,
    // Cache the weakening, never a zonked result that could go stale on rollback.
    lifted: std::cell::RefCell<Option<(usize,E)>>,
    used: std::cell::Cell<bool>,
}

#[derive(Default, Clone)]
struct Context {
    types: Vec<E>,
    names: Vec<Option<SymId>>,
    index: HashMap<SymId, Vec<usize>>,
    instances: Vec<usize>,
    // Values live in the prefix before their binder. Track conversion use
    // because K1 checks a lambda body with an opaque parameter.
    definitions: HashMap<usize, LocalDef>,
}
impl Context {
    fn len(&self) -> usize { self.types.len() }
    fn push(&mut self, sym: Option<SymId>, ty: E) {
        let i = self.len();
        if let Some(s) = sym { self.index.entry(s).or_default().push(i) }
        self.names.push(sym);
        self.types.push(ty);
    }
    fn pop_to(&mut self, n: usize) {
        while self.len() > n {
            self.types.pop();
            self.definitions.remove(&self.len());
            if let Some(s) = self.names.pop().unwrap() { self.index.get_mut(&s).unwrap().pop(); }
            if self.instances.last() == Some(&self.len()) { self.instances.pop(); }
        }
    }
    fn local(&self, sym: SymId) -> Option<usize> { self.index.get(&sym)?.last().copied() }
}

struct Child {
    parent: usize,
    field: usize,
    ih: usize,
    initial: Option<usize>,
}

struct Elab<'a> {
    ast: &'a s::Ast<'a>,
    module: &'a Module,
    use_order: bool,
    pending: Pending,
    ctx: Context,
    scope: &'a str,
    univs: HashMap<SymId, u16>,
    generic_levels: HashMap<SymId,L>,
    reserved: usize,
    metas: solve::MetaStore,
    defaults: HashMap<Idx,E>,
    function: Option<&'a s::Header>,
    recursion: Vec<Child>,
    varied: Vec<usize>, // independent parameter levels, in telescope order
    defining: Option<Idx>,
    recursive: bool,
    searching: HashMap<Option<u32>, E>,
    work: std::cell::RefCell<Fuel>,
    depth: std::cell::Cell<usize>,
}
impl<'a> Elab<'a> {
    fn new(module: &'a Module, ast: &'a s::Ast<'a>) -> Self {
        Self { module, ast, use_order: false, pending: Pending::default(), ctx: Context::default(),
            scope: "", generic_levels: HashMap::new(), reserved: 0,
            univs: HashMap::new(), metas: solve::MetaStore::default(),
            work: std::cell::RefCell::new(Fuel::new(WORK)), depth: Default::default(),
            defining: None, recursive: false, defaults: HashMap::new(), varied: vec![], function: None, recursion: vec![], searching: HashMap::new() }
    }
    fn sub(&self, body: &E, arg: &E) -> Result<E> {
        Ok(self.work.borrow_mut().sub(body,arg)?)
    }
    fn up(&self, t: &E, n: usize) -> Result<E> {
        Ok(self.work.borrow_mut().shift(t,n,0)?)
    }
    fn local(&self, level: usize) -> Result<(E,E)> {
        let i = self.ctx.len() - 1 - level;
        Ok((var(i), self.up(&self.ctx.types[level], i+1)?))
    }
    fn global(&self, name: &str) -> Option<&Global> {
        self.pending.names.get(name).or_else(|| self.module.names.get(name))
    }
    // Check only this exact path, including family-qualified constructors.
    // Publication must not reject a name merely visible in an outer scope.
    fn exact(&self, name: &str) -> Option<&Global> {
        if let Some(g) = self.global(name) { return Some(g) }
        let (owner,ctor) = name.rsplit_once("::")?;
        let f = self.module.families.get(&self.global(owner)?.id)?;
        let (_,id) = f.ctors.iter().find(|(n,_)| n == ctor)?;
        let key = owner.rsplit_once("::").map_or_else(||ctor.to_owned(),
            |(parent,_)|format!("{parent}::{ctor}"));
        self.global(&key).filter(|g| g.id == *id)
    }
    // Try each lexical prefix, then the root.
    fn resolve(&self, name: &str) -> Option<&Global> {
        let mut scope = self.scope;
        loop {
            let full = if scope.is_empty() { std::borrow::Cow::Borrowed(name) }
                else { std::borrow::Cow::Owned(format!("{scope}{name}")) };
            if let Some(g) = self.exact(&full) { return Some(g) }
            if scope.is_empty() { return None }
            scope = scope[..scope.len()-2].rfind("::").map_or("",|i|&scope[..i+2]);
        }
    }
    fn path(&self, path: &[s::Name]) -> Result<Option<&Global>> {
        if let [n] = path { return Ok(self.resolve(self.ast[n.kind])) }
        let name = path.iter().map(|n|self.ast[n.kind]).collect::<Vec<_>>().join("::");
        self.resolve(&name).map(Some).ok_or_else(||err("unknown qualified name").at(path[0].span))
    }
    fn rigid(&self) -> usize { self.univs.len() + self.reserved }
    fn universes(&mut self, h: &s::Header) -> Result<()> {
        self.univs.clear();
        self.reserved = h.params.iter().filter(|p| matches!(self.ast[p.kind.ty].kind,X::InferredSort)).count();
        u16::try_from(h.universes.len() + self.reserved).map_err(|_| err("too many universes"))?;
        for (i, u) in h.universes.iter().enumerate() {
            if self.univs.insert(u.kind, i as u16).is_some() {
                return Err(err("duplicate universe").at(u.span))
            }
        }
        for p in &h.params {
            if matches!(self.ast[p.kind.ty].kind,X::InferredSort) {
                let level = self.fresh_level(p.span)?;
                self.generic_levels.insert(p.kind.name.kind,level);
            }
        }
        Ok(())
    }
    // Only generalize still-open header levels. Explicit holes elsewhere
    // remain errors. Reserved rigid slots keep meta IDs disjoint throughout.
    fn finish_header(&mut self, h: &s::Header) -> Result<u16> {
        let mut count = self.univs.len() as u16;
        if !self.generic_levels.is_empty() { self.drain()? }
        for p in &h.params {
            if let Some(l) = self.generic_levels.get(&p.kind.name.kind) {
                let l = self.level_zonk(l)?;
                if let [(id,0)] = l.offsets() && usize::from(*id) >= self.rigid() {
                    self.unify_level(&l,&L::param(count),p.span)?;
                    count += 1;
                }
            }
        }
        self.finish()?;
        if !self.defaults.is_empty() {
            // Mutual members share the same prefix. Constructors infer their
            // uniform arguments and have no explicit defaults of their own.
            let mut names = std::mem::take(&mut self.pending.names);
            for g in names.values_mut() {
                for (i,p) in Arc::make_mut(&mut g.params).iter_mut().enumerate() {
                    if let Some(value) = &mut p.default {
                        *value = self.zonk(value)?;
                        // Check unused defaults too, without installing helper declarations.
                        let prefix = &self.ctx.types[..i];
                        self.module.env.check_decl(&Decl::Def {
                            univ_params: count, reducible:true,
                            ty: self.zonk(&bind(prefix,self.ctx.types[i].clone(),false))?,
                            body: self.zonk(&bind(prefix,value.clone(),true))?,
                        },WORK).map_err(|e|Error::from(e).at(h.params[i].span))?;
                    }
                }
            }
            self.pending.names = names;
        }
        Ok(count)
    }
    fn parameters(&self, params: &[Node<Param>]) -> Vec<Parameter> {
        params.iter().map(|p| Parameter {
            name: self.ast[p.kind.name.kind].into(), mode: p.kind.mode,
            default: self.defaults.get(&p.kind.ty).cloned()
        }).collect()
    }
    fn publish(&mut self, name: s::Name, id: u32, params: Vec<Parameter>) -> Result<()> {
        self.publish_as(self.ast[name.kind].to_owned(),name.span,id,params)
    }
    fn publish_as(&mut self, name: String, span: Span, id: u32, params: Vec<Parameter>) -> Result<()> {
        let name = format!("{}{name}",self.scope);
        if self.exact(&name).is_some() {
            return Err(err("duplicate global").at(span))
        }
        self.pending.names.insert(name, Global { id, params: params.into() });
        Ok(())
    }
    fn push_param(&mut self, p: &Param, ty: E) -> Result<()> {
        if p.mode == Mode::Mut { return Err(err("mut parameters are only supported on fn declarations").at(p.name.span)) }
        if p.mode == Mode::Inst { self.ctx.instances.push(self.ctx.len()); }
        self.ctx.push(Some(p.name.kind), ty);
        Ok(())
    }
    fn telescope(&mut self, params: &[Node<Param>], is_fn: bool) -> Result<Vec<E>> {
        let start = self.ctx.len();
        let mut seen = HashSet::new();
        for p in params {
            if !seen.insert(p.kind.name.kind) { return Err(err("duplicate parameter").at(p.span)) }
            let t = if matches!(self.ast[p.kind.ty].kind,X::InferredSort) {
                Sort(self.generic_levels.get(&p.kind.name.kind)
                    .ok_or_else(||err("different mutual parameters"))?.clone()).expr()
            } else { self.ty(p.kind.ty)?.0 };
            // The parser appends defaults in increasing type-expression ID order.
            // Check before introducing this binder or publishing the function.
            if let Ok(j) = self.ast.defaults.binary_search_by_key(&p.kind.ty.0, |(ty,_)|ty.0) {
                let value = self.ast.defaults[j].1;
                let checked = self.check(value,&t)?;
                self.defaults.insert(p.kind.ty,checked);
            }
            if is_fn && p.kind.mode==Mode::Mut { self.ctx.push(Some(p.kind.name.kind),t) }
            else { self.push_param(&p.kind,t)? }
        }
        Ok(self.ctx.types[start..].to_vec())
    }
    fn finish(&mut self) -> Result<()> {
        self.drain()?;
        self.metas.finish(self.module, &mut self.work.borrow_mut())
    }
    fn declaration(&mut self, root: s::DeclId) -> Result<Decl> {
        let item = &self.ast[root].kind.item;
        let (h, result, body) = match item {
            Item::Fn(h,t,b) | Item::Theorem(h,t,b) => (h,*t,Some(*b)),
            Item::Axiom(h,t) => (h,*t,None),
            Item::Struct(..) | Item::Inductive(..) | Item::Coinductive(..) => return self.nominal(&[root]),
            Item::Mutual(ds) => return self.nominal(ds),
            Item::Namespace(..) => unreachable!(),
            Item::Import(_) => return Err(err("load imported prefixes before elaboration")),
        };
        self.universes(h)?;
        let params = self.telescope(&h.params,matches!(item,Item::Fn(..)))?;
        let result = self.ty(result)?.0;
        self.function = Some(h);
        // Only the whole body defines the recursive fold.
        self.defining = body.and_then(|mut i| loop {
            match &self.ast[i].kind {
                X::Group(b) => i = *b,
                X::Block(ss, Some(b)) if ss.is_empty() => i = *b,
                X::Match(x, _, None, _) => break Some(*x),
                _ => break None,
            }
        });
        let body = body.map(|b| self.check_body(b,&result,&h.params)).transpose()?;
        self.publish(h.name, self.module.env.len() as u32, self.parameters(&h.params))?;
        let univ_params = self.finish_header(h)?;
        let ty = self.zonk(&bind(&params, result, false))?;
        Ok(if let Some(b) = body {
            Decl::Def { univ_params, ty, body: self.zonk(&bind(&params,b,true))?,
                reducible: matches!(item, Item::Fn(..)) }
        } else { Decl::Axiom { univ_params, ty } })
    }
}
