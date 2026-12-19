#![doc = include_str!("../README.md")]
use heather_k1::{self as k, Expr as E, Node::*, LevelExpr as L, Decl, Kind, Fuel};
use heather_syntax_v2::{self as s, Expr as X, ExprId as Idx, SymId, Span, Mode, Node, Param, Item};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
mod solve;
mod reduce;
mod term;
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

fn var(i: usize) -> E { Var(i as u32).expr() }
fn bind(dom: &[E], body: E, lambda: bool) -> E {
    let ctor = if lambda { Lam } else { Pi };
    dom.iter().rev().fold(body, |b, a| ctor(a.clone(), b).expr())
}
fn constant(e: &E) -> Option<u32> {
    if let Const(i, _) = **e.spine().0 { Some(i) } else { None }
}

#[derive(Clone, Debug)]
struct Parameter { name: Arc<str>, mode: Mode }
#[derive(Debug)]
struct Global { id: u32, params: Arc<[Parameter]> }

/// The checked prefix and its surface metadata. Failed declarations publish neither.
#[derive(Debug, Default)]
pub struct Module {
    env: k::Env,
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
    /// Like `extend`, yielding each accepted root in order, including opaque
    /// proof bodies and whole mutual blocks. On error the accepted prefix
    /// remains committed and has already been passed to `accept`.
    pub fn extend_with(&mut self, ast: &s::Ast<'_>, mut accept: impl FnMut(Decl)) -> Result<()> {
        if let Some(e) = ast.errors.first() {
            return Err(err(format!("expected {}, found {:?}", e.expected, e.found)).at(e.span))
        }
        for &root in &ast.roots {
            accept(self.commit(ast, root).map_err(|e| e.at(ast[root].span))?);
        }
        Ok(())
    }
    fn commit(&mut self, ast: &s::Ast<'_>, root: s::DeclId) -> Result<Decl> {
        let mut el = Elab::new(self, ast);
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
                name.to_owned(), instance::key(&self.env, ty)))
        } else { None };
        // Env::add invokes check_decl once, then publishes the entire range.
        self.env.add(&decl, WORK)?;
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
    pending: Pending,
    ctx: Context,
    univs: HashMap<SymId, u16>,
    metas: solve::MetaStore,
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
        Self { module, ast, pending: Pending::default(), ctx: Context::default(),
            univs: HashMap::new(), metas: solve::MetaStore::default(),
            work: std::cell::RefCell::new(Fuel::new(WORK)), depth: Default::default(),
            defining: None, recursive: false, varied: vec![], function: None, recursion: vec![], searching: HashMap::new() }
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
    // Constructors have a short name in this flat module. A qualifier
    // additionally asserts which family the checked constructor returns.
    fn path(&self, path: &[s::Name]) -> Result<SymId> {
        match path {
            [name] => Ok(name.kind),
            [family, name] => {
                let owner = self.module.lookup(self.ast[family.kind])
                    .and_then(|id| self.module.families.get(&id));
                if owner.is_some_and(|f| f.ctors.iter().any(|(n, _)| n == self.ast[name.kind])) {
                    Ok(name.kind)
                } else { Err(err("unknown qualified constructor").at(name.span)) }
            }
            _ => Err(err("expected a local, global or constructor")),
        }
    }
    fn universes(&mut self, h: &s::Header) -> Result<u16> {
        self.univs.clear();
        let n = u16::try_from(h.universes.len()).map_err(|_| err("too many universes"))?;
        for (i, u) in h.universes.iter().enumerate() {
            if self.univs.insert(u.kind, i as u16).is_some() {
                return Err(err("duplicate universe").at(u.span))
            }
        }
        Ok(n)
    }
    fn parameters(&self, params: &[Node<Param>]) -> Vec<Parameter> {
        params.iter().map(|p| Parameter {
            name: self.ast[p.kind.name.kind].into(), mode: p.kind.mode
        }).collect()
    }
    fn publish(&mut self, name: s::Name, id: u32, params: Vec<Parameter>) -> Result<()> {
        self.publish_as(self.ast[name.kind].to_owned(),name.span,id,params)
    }
    fn publish_as(&mut self, name: String, span: Span, id: u32, params: Vec<Parameter>) -> Result<()> {
        if self.module.names.contains_key(&name) || self.pending.names.contains_key(&name) {
            return Err(err("duplicate global").at(span))
        }
        self.pending.names.insert(name, Global { id, params: params.into() });
        Ok(())
    }
    fn push_param(&mut self, p: &Param, ty: E) -> Result<()> {
        if p.mode == Mode::Mut { return Err(err("mutable parameters unsupported").at(p.name.span)) }
        if p.mode == Mode::Inst { self.ctx.instances.push(self.ctx.len()); }
        self.ctx.push(Some(p.name.kind), ty);
        Ok(())
    }
    fn telescope(&mut self, params: &[Node<Param>]) -> Result<Vec<E>> {
        let start = self.ctx.len();
        let mut seen = HashSet::new();
        for p in params {
            if !seen.insert(p.kind.name.kind) { return Err(err("duplicate parameter").at(p.span)) }
            let t = self.ty(p.kind.ty)?.0;
            self.push_param(&p.kind, t)?;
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
            Item::Import(_) => return Err(err("load imported prefixes before elaboration")),
        };
        let univ_params = self.universes(h)?;
        let params = self.telescope(&h.params)?;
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
        let body = body.map(|b| self.check(b, &result)).transpose()?;
        self.publish(h.name, self.module.env.len() as u32, self.parameters(&h.params))?;
        self.finish()?;
        let ty = self.zonk(&bind(&params, result, false))?;
        Ok(if let Some(b) = body {
            Decl::Def { univ_params, ty, body: self.zonk(&bind(&params,b,true))?,
                reducible: matches!(item, Item::Fn(..)) }
        } else { Decl::Axiom { univ_params, ty } })
    }
}
