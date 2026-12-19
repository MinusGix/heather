#![forbid(unsafe_code)]
//! Declaration-local, monomorphic elaboration experiment.
mod bridge;
mod instance;
mod levels;
mod nominal;
mod solve;
use heather_k1 as k;
use heather_syntax_v2::{
    self as s, Binary, Expr as X, ExprId as Index, Item, Mode, Pattern, SymId,
};
use instance::Trie;
use k1_arena::check::{CoIndDecl, Decl, IndBlock};
use nominal::Family;
use solve::{Arena, ExprId as E, Node::*};
use std::collections::HashMap;

type Result<T> = std::result::Result<T, &'static str>;
fn ensure(ok: bool, error: &'static str) -> Result<()> {
    if ok { Ok(()) } else { Err(error) }
}

const GAS: u64 = 10_000_000;
#[derive(Debug, Clone)]
pub enum Checked {
    Term(Decl),
    Block(IndBlock),
    Coind(Box<CoIndDecl>),
}
pub struct Module {
    db: k1_arena::Arena,
    names: HashMap<Box<str>, u32>,
    modes: HashMap<u32, Vec<Mode>>,
    // Higher constant Sort inputs in allocation order (level ID, value).
    // Generated recursor levels may leave gaps in the kernel ID space.
    levels: Vec<(u32, u64)>,
    count: usize,
    families: HashMap<u32, Family>,
    instances: Trie,
}
impl Default for Module {
    fn default() -> Self {
        let mut db = k1_arena::Arena::new(true);
        for i in 0..2 {
            db.intern_level(&k::LevelExpr::constant(i)).unwrap();
        }
        Self {
            db,
            names: HashMap::new(),
            modes: HashMap::new(),
            levels: vec![],
            count: 0,
            families: HashMap::new(),
            instances: Trie::default(),
        }
    }
}
impl Module {
    pub fn arena(&self) -> &k1_arena::Arena {
        &self.db
    }
    pub fn len(&self) -> usize {
        self.count
    }
    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }
    /// Optional reference representation for differential tests.
    pub fn reference(&self, decl: Decl) -> k::Decl {
        let export = |x| self.db.export(x).expect("checked root");
        match decl {
            Decl::Def(t, b) | Decl::Theorem(t, b) => k::Decl::Def {
                univ_params: 0,
                ty: export(t),
                body: export(b),
                reducible: matches!(decl, Decl::Def(..)),
            },
            Decl::Axiom(t) => k::Decl::Axiom {
                univ_params: 0,
                ty: export(t),
            },
        }
    }
    fn register(&mut self, name: &str, id: u32, modes: Vec<Mode>) {
        self.names.insert(name.into(), id);
        if !modes.is_empty() {
            self.modes.insert(id, modes);
        }
    }
    pub fn extend_with(&mut self, ast: &s::Ast<'_>, mut accept: impl FnMut(Checked)) -> Result<()> {
        ensure(ast.errors.is_empty(), "parse error")?;
        self.names.reserve(ast.roots.len());
        let mut arena = Arena::default();
        let mut ctx = vec![];
        let mut memo = vec![];
        for &root in &ast.roots {
            arena.reset();
            ctx.clear();
            memo.clear();
            let item = &ast[root].kind.item;
            if matches!(
                item,
                Item::Inductive(..) | Item::Struct(..) | Item::Coinductive(..)
            ) {
                ensure(!ast[root].kind.instance, "instance block")?;
                let levels = self.levels.len();
                let cp = self.db.checkpoint();
                let block = self.block(ast, item, &mut arena, &mut ctx).inspect_err(|_| {
                    self.db.rewind(cp).expect("unpublished block");
                    self.levels.truncate(levels);
                })?;
                accept(block);
                continue;
            }
            let (h, t, b) = match item {
                Item::Fn(h, t, b) | Item::Theorem(h, t, b) => (h, *t, Some(*b)),
                Item::Axiom(h, t) => (h, *t, None),
                _ => return Err("unsupported declaration"),
            };
            let name = ast[h.name.kind];
            ensure(!self.names.contains_key(name), "duplicate global")?;
            ensure(h.universes.is_empty(), "unsupported header")?;
            let mut el = Elab {
                ast,
                module: self,
                a: &mut arena,
                ctx: &mut ctx,
                lets: vec![],
                pending: vec![],
                locals: vec![],
            };
            el.params(&h.params, 0)?;
            let (mut ty, _) = el.ty(t, 0)?;
            let instance = ast[root].kind.instance;
            let mut body = b.map(|i| el.check(i, ty, 0)).transpose()?;
            el.resolve()?;
            let key = if instance {
                ensure(
                    h.params.iter().all(|p| p.kind.mode != Mode::Explicit),
                    "explicit instance argument",
                )?;
                let t = el.a.zonk(ty)?;
                Some(el.a.key(t)?)
            } else {
                None
            };
            for &(_, dom) in ctx.iter().rev() {
                ty = arena.put(Pi(dom, ty))?;
                if let Some(x) = body {
                    body = Some(arena.put(Lam(dom, x))?)
                }
            }
            arena.finish()?;
            let ty = arena.zonk(ty)?;
            let body = body.map(|x| arena.zonk(x)).transpose()?;
            let levels = self.levels.len();
            let cp = self.db.checkpoint();
            let mut export = |x| arena.export(self, x, &mut memo, 0);
            let inputs = export(ty).and_then(|t| Ok((t, body.map(export).transpose()?)));
            let (ty, body) = match inputs {
                Ok(pair) => pair,
                Err(e) => {
                    self.db.rewind(cp).expect("unpublished inputs");
                    self.levels.truncate(levels);
                    return Err(e);
                }
            };
            let decl = match body {
                Some(b) if matches!(item, Item::Fn(..)) => Decl::Def(ty, b),
                Some(b) => Decl::Theorem(ty, b),
                None => Decl::Axiom(ty),
            };
            let id = self.db.add_checked(cp, 0, decl, GAS).map_err(|_| {
                self.levels.truncate(levels);
                "K1 rejected declaration"
            })?;
            self.count = id as usize + 1;
            let modes: Vec<_> =
                if instance || h.params.iter().any(|p| p.kind.mode != Mode::Explicit) {
                    h.params.iter().map(|p| p.kind.mode).collect()
                } else {
                    vec![]
                };
            if let Some(key) = key {
                self.instances.insert(key, id, modes.clone())
            }
            self.register(name, id, modes);
            accept(Checked::Term(decl));
        }
        Ok(())
    }
}

struct Elab<'a, 'b> {
    ast: &'a s::Ast<'a>,
    module: &'b Module,
    a: &'b mut Arena,
    lets: Vec<(SymId, usize, E, E)>,
    pending: Vec<instance::Goal>,
    locals: Vec<usize>,
    ctx: &'b mut Vec<(Option<SymId>, E)>,
}
impl Elab<'_, '_> {
    fn params(&mut self, ps: &[s::Node<s::Param>], d: usize) -> Result<u32> {
        let start = self.ctx.len();
        ensure(start + ps.len() < 64, "telescope too long")?;
        let mut level = 0;
        for p in ps {
            let name = Some(p.kind.name.kind);
            ensure(
                matches!(p.kind.mode, Mode::Explicit | Mode::Implicit | Mode::Inst)
                    && !self.ctx[start..].iter().any(|x| x.0 == name),
                "bad parameter",
            )?;
            let (a, l) = self.ty(p.kind.ty, d + 1)?;
            if p.kind.mode == Mode::Inst {
                self.locals.push(self.ctx.len())
            }
            self.ctx.push((name, a));
            level = self.a.levels.max(level, l)?;
        }
        Ok(level)
    }
    fn ty(&mut self, i: Index, d: usize) -> Result<(E, u32)> {
        let (x, t) = self.infer(i, d + 1)?;
        let t = self.a.zonk(t)?;
        let Sort(l) = self.a.get(t) else {
            return Err("expected type");
        };
        Ok((x, l))
    }
    fn check(&mut self, i: Index, t: E, d: usize) -> Result<E> {
        self.a.tick(d)?;
        match &self.ast[i].kind {
            X::Group(x) => return self.check(*x, t, d + 1),
            X::Block(ss, Some(x)) => return Ok(self.local_block(ss, *x, Some(t), d + 1)?.0),
            X::Call(h, args) if args.is_empty() && self.name(*h) == Some("Refl") => {
                let goal = self.a.zonk(t)?;
                let Id(a, x, _) = self.a.get(goal) else {
                    return Err("expected equality");
                };
                // K1 decides endpoint conversion, including transparent global unfolding.
                return self.a.put(Refl(a, x));
            }
            X::Corec {
                target,
                init,
                fields,
            } => return self.corec(target, *init, fields, t, d + 1),
            X::Match(x, n, None, arms) if n.is_empty() => return self.nat_case(*x, arms, t, d + 1),
            _ => (),
        }
        let (x, u) = self.infer(i, d + 1)?;
        // An explicit reflexivity proof can have convertible endpoints
        // (e.g. a projection of a constructed record). Check its carrier
        // here and leave endpoint reduction to the kernel.
        let comparison = self.a.constrain(u, t);
        if let Refl(carrier, _) = self.a.get(x)
            && let Id(expected, _, _) = self.a.get(t)
            && let Err("type mismatch") = comparison
        {
            self.a.constrain(carrier, expected)?;
        } else {
            comparison?;
        }
        Ok(x)
    }

    fn local_block(
        &mut self,
        ss: &[s::StmtId],
        tail: Index,
        goal: Option<E>,
        d: usize,
    ) -> Result<(E, E)> {
        let start = self.lets.len();
        for &stmt in ss {
            let s::Stmt::Bind {
                binding: s::Binding::Let,
                ref name,
                ty,
                value,
            } = self.ast[stmt].kind
            else {
                return Err("expected let");
            };
            let (v, t) = if let Some(ty) = ty {
                let t = self.ty(ty, d)?.0;
                (self.check(value, t, d)?, t)
            } else {
                self.infer(value, d)?
            };
            self.lets.push((name.kind, self.ctx.len(), v, t));
        }
        let (mut x, t) = if let Some(t) = goal {
            (self.check(tail, t, d)?, t)
        } else {
            self.infer(tail, d)?
        };
        // References share the value directly. Keep every binding checkable,
        // including unused annotations and proofs whose conversion is deferred.
        for (_, _, v, ty) in self.lets.drain(start..).rev() {
            let body = self.a.shift(x, 1)?;
            let f = self.a.put(Lam(ty, body))?;
            x = self.a.put(App(f, v))?;
        }
        Ok((x, t))
    }
    fn nat_case(&mut self, x: Index, arms: &[s::Node<s::Arm>], t: E, d: usize) -> Result<E> {
        let (x, ty) = self.infer(x, d)?;
        let nat = self.a.zonk(ty)?;
        if self.a.get(nat) != Nat {
            return self.cases(x, nat, arms, t, d);
        }
        let [z, s] = arms else {
            return Err("expected two arms");
        };
        let Pattern::Path(zp, None) = &self.ast[z.kind.pat].kind else {
            return Err("expected Zero");
        };
        let Pattern::Path(sp, Some(ps)) = &self.ast[s.kind.pat].kind else {
            return Err("expected Succ");
        };
        ensure(
            zp.len() == 1
                && self.ast[zp[0].kind] == "Zero"
                && sp.len() == 1
                && self.ast[sp[0].kind] == "Succ"
                && ps.len() == 1
                && z.kind.ih.is_none()
                && s.kind.ih.is_none(),
            "bad Nat arms",
        )?;
        let Pattern::Path(p, None) = &self.ast[ps[0]].kind else {
            return Err("expected binder");
        };
        ensure(p.len() == 1, "expected binder")?;
        let base = self.check(z.kind.body, t, d)?;
        let lifted = self.a.shift(t, 1)?;
        let motive = self.a.put(Lam(nat, lifted))?;
        let k = self.a.put(Var(0))?;
        let ih = self.a.put(App(motive, k))?;
        self.ctx.push((Some(p[0].kind), nat));
        self.ctx.push((None, ih));
        let goal = self.a.shift(t, 2)?;
        let step = self.check(s.kind.body, goal, d)?;
        self.ctx.truncate(self.ctx.len() - 2);
        let step = self.a.put(Lam(ih, step))?;
        let step = self.a.put(Lam(nat, step))?;
        self.a.put(Elim(motive, base, step, x))
    }
    // Recover the universe of an already elaborated carrier. A neutral
    // carrier gets its sort from the head signature instantiated at its spine.
    fn carrier_level(&mut self, t: E, d: usize) -> Result<u32> {
        self.a.tick(d)?;
        let t = match self.a.get(t) {
            App(..) | Meta(_) => self.a.zonk(t)?,
            _ => t,
        };
        match self.a.get(t) {
            Nat => Ok(0),
            Sort(l) => self.a.levels.add(l, 1),
            Id(a, ..) => self.carrier_level(a, d + 1),
            Pi(a, b) => {
                let l = self.carrier_level(a, d + 1)?;
                self.ctx.push((None, a));
                let r = self.carrier_level(b, d + 1);
                self.ctx.pop();
                self.a.levels.max(l, r?)
            }
            _ => {
                let ty = self.neutral_type(t, d + 1)?;
                let ty = self.a.zonk(ty)?;
                match self.a.get(ty) {
                    Sort(l) => Ok(l),
                    _ => Err("expected type"),
                }
            }
        }
    }
    fn neutral_type(&mut self, t: E, d: usize) -> Result<E> {
        self.a.tick(d)?;
        match self.a.get(t) {
            Var(i) => {
                let (_, ty) = self.ctx.iter().rev().nth(i as usize).ok_or("scope")?;
                self.a.shift(*ty, i + 1)
            }
            Global(id) => {
                let ty = self.module.db.decl_type(id).map_err(|_| "invalid global")?;
                self.a.import(self.module, ty, d)
            }
            Meta(m) => Ok(self.a.meta_type(m)),
            App(f, x) => {
                let ty = self.neutral_type(f, d + 1)?;
                let ty = self.a.zonk(ty)?;
                let Pi(_, b) = self.a.get(ty) else { return Err("expected function") };
                self.a.sub(b, x)
            }
            _ => Err("expected type"),
        }
    }
    fn identity(&mut self, carrier: Option<Index>, x: Index, y: Index, d: usize) -> Result<(E, E)> {
        let (a, x, l) = if let Some(i) = carrier {
            let (a, l) = self.ty(i, d)?;
            (a, self.check(x, a, d)?, l)
        } else {
            let (x, a) = self.infer(x, d)?;
            (a, x, self.carrier_level(a, d)?)
        };
        let y = self.check(y, a, d)?;
        Ok((self.a.put(Id(a, x, y))?, self.a.put(Sort(l))?))
    }
    fn infer(&mut self, i: Index, d: usize) -> Result<(E, E)> {
        self.a.tick(d)?;
        let d = d + 1;
        let (x, t) = match &self.ast[i].kind {
            X::Group(x) => return self.infer(*x, d),
            X::Block(ss, Some(x)) => return self.local_block(ss, *x, None, d),
            X::Project(x, f) => return self.project(*x, self.ast[f.kind], d),
            X::Sort(None) => (Sort(0), Sort(1)),
            X::Sort(Some(i)) => {
                let l = self.level(*i, d)?;
                (Sort(l), Sort(self.a.levels.add(l, 1)?))
            }
            X::Nat(n) => (Lit(self.ast[*n].parse().map_err(|_| "bad natural")?), Nat),
            X::Binary(Binary::Arrow, a, b) => {
                let (a, l) = self.ty(*a, d)?;
                let (b, r) = self.ty(*b, d)?;
                (Pi(a, self.a.shift(b, 1)?), Sort(self.a.levels.max(l, r)?))
            }
            X::Binary(Binary::Eq, a, b) => return self.identity(None, *a, *b, d),
            X::Lambda(ps, b) => {
                let n = self.ctx.len();
                self.params(ps, d)?;
                let (mut x, mut t) = self.infer(*b, d)?;
                for &(_, a) in self.ctx[n..].iter().rev() {
                    x = self.a.put(Lam(a, x))?;
                    t = self.a.put(Pi(a, t))?;
                }
                self.locals.retain(|&i| i < n);
                self.ctx.truncate(n);
                return Ok((x, t));
            }
            X::Path(_) => return self.call(i, &[], d),
            X::Call(h, args) => return self.call(*h, args, d),
            _ => return Err("unsupported expression"),
        };
        Ok((self.a.put(x)?, self.a.put(t)?))
    }
    fn name(&self, i: Index) -> Option<&str> {
        if let X::Path(p) = &self.ast[i].kind
            && p.len() == 1
        {
            Some(self.ast[p[0].kind])
        } else {
            None
        }
    }
    fn call(&mut self, h: Index, args: &[s::Node<s::Arg>], d: usize) -> Result<(E, E)> {
        ensure(
            args.iter().all(|a| a.kind.name.is_none()),
            "positional arguments only",
        )?;
        let (mut x, mut t, modes) = if let X::Path(p) = &self.ast[h].kind {
            let name = self.name(h).ok_or("expected simple path")?;
            let sym = p[0].kind;
            let local = self
                .ctx
                .iter()
                .rev()
                .enumerate()
                .find(|(_, p)| p.0 == Some(sym));
            if let Some(&(_, depth, v, ty)) = self.lets.iter().rev().find(|l| l.0 == sym)
                && local.is_none_or(|(i, _)| self.ctx.len() - i <= depth)
            {
                let lift = (self.ctx.len() - depth) as u32;
                (self.a.shift(v, lift)?, self.a.shift(ty, lift)?, &[][..])
            } else if let Some((i, &(_, a))) = local {
                (
                    self.a.put(Var(i as u32))?,
                    self.a.shift(a, i as u32 + 1)?,
                    &[][..],
                )
            } else if let Some(id) = self.module.names.get(name) {
                let ty = self
                    .module
                    .db
                    .decl_type(*id)
                    .map_err(|_| "invalid global")?;
                (
                    self.a.put(Global(*id))?,
                    self.a.import(self.module, ty, 0)?,
                    self.module.modes.get(id).map_or(&[][..], Vec::as_slice),
                )
            } else {
                let (x, t) = match (name, args) {
                    ("Nat", []) => (Nat, Sort(0)),
                    ("Zero", []) => (Zero, Nat),
                    ("Succ", [a]) => {
                        let n = self.a.put(Nat)?;
                        (Succ(self.check(a.kind.value, n, d)?), Nat)
                    }
                    ("Id", [a, b, c]) => {
                        return self.identity(Some(a.kind.value), b.kind.value, c.kind.value, d);
                    }
                    ("Refl", [a]) => {
                        let (x, t) = self.infer(a.kind.value, d)?;
                        (Refl(t, x), Id(t, x, x))
                    }
                    ("Pi", [a]) => {
                        let X::Lambda(ps, b) = &self.ast[a.kind.value].kind else {
                            return Err("expected family");
                        };
                        let n = self.ctx.len();
                        let l = self.params(ps, d)?;
                        let (mut t, r) = self.ty(*b, d)?;
                        for &(_, a) in self.ctx[n..].iter().rev() {
                            t = self.a.put(Pi(a, t))?;
                        }
                        self.locals.retain(|&i| i < n);
                        self.ctx.truncate(n);
                        let level = self.a.levels.max(l, r)?;
                        return Ok((t, self.a.put(Sort(level))?));
                    }
                    _ => return Err("unknown primitive or wrong arity"),
                };
                return Ok((self.a.put(x)?, self.a.put(t)?));
            }
        } else {
            let (x, t) = self.infer(h, d)?;
            (x, t, &[][..])
        };
        let mut args = args.iter();
        for mode in modes
            .iter()
            .copied()
            .chain(std::iter::repeat(Mode::Explicit))
        {
            if mode == Mode::Explicit && args.len() == 0 {
                break;
            }
            let head = self.a.zonk(t)?;
            let Pi(a, b) = self.a.get(head) else {
                return Err("expected function");
            };
            let arg = if mode == Mode::Inst {
                self.defer(a)?
            } else if mode == Mode::Implicit {
                self.a.fresh(self.ctx, a)?
            } else {
                self.check(args.next().unwrap().kind.value, a, d)?
            };
            x = self.a.put(App(x, arg))?;
            t = self.a.sub(b, arg)?;
        }
        Ok((x, t))
    }
}
