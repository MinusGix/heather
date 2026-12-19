//! Single-member, small, unindexed inductives. Struct projections are
//! applications of the same checked recursor used for constructor matches.
use super::*;
use k1_arena::check::{CtorDecl, FieldDecl, IndDecl};

pub(super) struct Family {
    rec: u32,
    ctors: Vec<(String, usize, usize)>, // name, fields, direct children
    projections: Vec<String>,
}
impl Module {
    pub(super) fn block(
        &mut self,
        ast: &s::Ast<'_>,
        item: &Item,
        a: &mut Arena,
        ctx: &mut Vec<(Option<SymId>, E)>,
    ) -> Result<IndBlock> {
        let (h, sort) = match item {
            Item::Inductive(h, t, _) | Item::Struct(h, t, _) => (h, t),
            _ => unreachable!(),
        };
        ensure(
            h.universes.is_empty() && sort.is_none_or(|i| matches!(ast[i].kind, X::Sort(None))),
            "expected small unindexed family",
        )?;
        let name = ast[h.name.kind];
        let mut seen = std::collections::HashSet::from([name.to_owned()]);
        let mut projections = vec![];
        let mut specs = vec![];
        match item {
            Item::Inductive(_, _, cs) => {
                for c in cs {
                    ensure(
                        c.kind.result.is_none()
                            && c.kind.params.iter().all(|p| p.kind.mode == Mode::Explicit),
                        "unsupported constructor",
                    )?;
                    specs.push((
                        ast[c.kind.name.kind].to_owned(),
                        c.kind
                            .params
                            .iter()
                            .map(|p| (p.kind.name.kind, p.kind.ty))
                            .collect::<Vec<_>>(),
                    ));
                }
            }
            Item::Struct(_, _, fs) => {
                projections = fs
                    .iter()
                    .map(|f| ast[f.kind.name.kind].to_owned())
                    .collect();
                specs.push((
                    format!("Mk{name}"),
                    fs.iter()
                        .map(|f| (f.kind.name.kind, f.kind.value))
                        .collect(),
                ));
            }
            _ => unreachable!(),
        }
        let mut el = Elab {
            ast,
            module: self,
            a,
            ctx,
            lets: vec![],
            locals: vec![],
            pending: vec![],
        };
        el.params(&h.params, 0)?;
        let p = el.ctx.len();
        let mut shapes = vec![];
        let mut ctors = vec![];
        for (ctor, fields) in specs {
            ensure(seen.insert(ctor.clone()), "duplicate constructor")?;
            let mut domains = vec![];
            let mut rec = 0;
            for (sym, i) in fields {
                ensure(
                    el.ctx.len() < 64 && !el.ctx[p..].iter().any(|x| x.0 == Some(sym)),
                    "duplicate or excessive fields",
                )?;
                let recursive = match &ast[i].kind {
                    X::Path(_) => p == 0 && el.name(i) == Some(name),
                    X::Call(f, args) => {
                        el.name(*f) == Some(name)
                            && args.len() == p
                            && args.iter().zip(&h.params).all(|(x, y)| {
                                x.kind.name.is_none()
                                    && el.name(x.kind.value) == Some(ast[y.kind.name.kind])
                            })
                    }
                    _ => false,
                };
                let t = if recursive {
                    ensure(projections.is_empty(), "recursive struct")?;
                    rec += 1;
                    // No field may depend on a recursive child.
                    el.a.put(Nat)?
                } else {
                    el.ty(i, 0)?.0
                };
                el.ctx.push((Some(sym), t));
                domains.push((!recursive).then_some(t));
            }
            shapes.push((ctor, domains.len(), rec));
            ctors.push(domains);
            el.ctx.truncate(p);
        }
        ensure(
            seen.iter().all(|s| !self.names.contains_key(s)),
            "duplicate global",
        )?;
        el.resolve()?;
        a.finish()?;
        let mut memo = vec![];
        let mut export = |x| {
            let x = a.zonk(x)?;
            a.export(&mut self.db, x, &mut memo, 0)
        };
        let params = ctx.iter().map(|&(_, t)| export(t)).collect::<Result<_>>()?;
        let mut out = vec![];
        for fields in ctors {
            let mut fs = vec![];
            for t in fields {
                fs.push(match t {
                    Some(t) => FieldDecl::Plain(export(t)?),
                    None => FieldDecl::Rec {
                        member: 0,
                        tele: vec![],
                        indices: vec![],
                    },
                });
            }
            out.push(CtorDecl {
                fields: fs,
                result_indices: vec![],
            });
        }
        let block = IndBlock {
            univ_params: 0,
            params,
            members: vec![IndDecl {
                indices: vec![],
                sort: k::LevelExpr::constant(0),
                ctors: out,
            }],
        };
        let range = self
            .db
            .add_ind(&block, GAS)
            .map_err(|_| "K1 rejected block")?;
        self.names.insert(
            name.to_owned(),
            (range.start, h.params.iter().map(|x| x.kind.mode).collect()),
        );
        for (id, (ctor, _, _)) in (range.start + 1..).zip(&shapes) {
            self.names
                .insert(ctor.clone(), (id, vec![Mode::Implicit; p]));
        }
        self.families.insert(
            range.start,
            Family {
                ctors: shapes,
                rec: range.end - 1,
                projections,
            },
        );
        Ok(block)
    }
}

impl Arena {
    pub(super) fn head_args(&self, mut e: E) -> (solve::Node, Vec<E>) {
        let mut args = vec![];
        while let App(f, x) = self.get(e) {
            args.push(x);
            e = f
        }
        args.reverse();
        (self.get(e), args)
    }
    fn recursor(&mut self, id: u32, params: &[E], ty: E, body: E) -> Result<E> {
        let mut r = self.put(Rec(id))?;
        for &p in params {
            r = self.put(App(r, p))?
        }
        let motive = self.put(Lam(ty, body))?;
        self.put(App(r, motive))
    }
    fn bind(&mut self, ds: &[(Option<SymId>, E)], mut body: E) -> Result<E> {
        for &(_, t) in ds.iter().rev() {
            body = self.put(Lam(t, body))?
        }
        Ok(body)
    }
    fn fields(&mut self, db: &k1_arena::Arena, id: u32, args: &[E]) -> Result<E> {
        let mut t = self.import(db, db.decl_type(id).map_err(|_| "missing constructor")?, 0)?;
        for &arg in args {
            let Pi(_, b) = self.get(t) else {
                return Err("bad parameters");
            };
            t = self.sub(b, arg)?;
        }
        Ok(t)
    }
}
impl Elab<'_, '_> {
    pub(super) fn cases(
        &mut self,
        x: E,
        ty: E,
        arms: &[s::Node<s::Arm>],
        goal: E,
        d: usize,
    ) -> Result<E> {
        let (Global(id), args) = self.a.head_args(ty) else {
            return Err("expected inductive");
        };
        let family = self.module.families.get(&id).ok_or("unknown family")?;
        ensure(arms.len() == family.ctors.len(), "incomplete match")?;
        let body = self.a.shift(goal, 1)?;
        let mut r = self.a.recursor(family.rec, &args, ty, body)?;
        let mut by_name = HashMap::new();
        for arm in arms {
            let Pattern::Path(path, ps) = &self.ast[arm.kind.pat].kind else {
                return Err("expected constructor");
            };
            ensure(
                path.len() == 1 && arm.kind.ih.is_none(),
                "unsupported pattern",
            )?;
            ensure(
                by_name
                    .insert(
                        self.ast[path[0].kind],
                        (ps.as_deref().unwrap_or_default(), arm.kind.body),
                    )
                    .is_none(),
                "duplicate arm",
            )?;
        }
        for (ctor, (name, n, ih)) in (id + 1..).zip(&family.ctors) {
            let (ps, b) = by_name.remove(name.as_str()).ok_or("missing arm")?;
            ensure(ps.len() == *n, "pattern arity")?;
            let start = self.ctx.len();
            let mut t = self.a.fields(&self.module.db, ctor, &args)?;
            for &pat in ps {
                let binder = match &self.ast[pat].kind {
                    Pattern::Wild => None,
                    Pattern::Path(p, None) if p.len() == 1 => Some(p[0].kind),
                    _ => return Err("expected binder"),
                };
                ensure(
                    binder.is_none() || !self.ctx[start..].iter().any(|x| x.0 == binder),
                    "duplicate binder",
                )?;
                let Pi(dom, cod) = self.a.get(t) else {
                    return Err("missing field");
                };
                self.ctx.push((binder, dom));
                t = cod;
            }
            for i in 0..*ih {
                self.ctx.push((None, self.a.shift(goal, (n + i) as u32)?))
            }
            let expected = self.a.shift(goal, (n + ih) as u32)?;
            let minor = self.check(b, expected, d)?;
            let minor = self.a.bind(&self.ctx[start..], minor)?;
            self.ctx.truncate(start);
            r = self.a.put(App(r, minor))?;
        }
        self.a.put(App(r, x))
    }

    pub(super) fn project(&mut self, i: Index, name: &str, d: usize) -> Result<(E, E)> {
        let (x, ty) = self.infer(i, d)?;
        let ty = self.a.zonk(ty)?;
        let (Global(id), args) = self.a.head_args(ty) else {
            return Err("expected struct");
        };
        let family = self.module.families.get(&id).ok_or("unknown struct")?;
        let pos = family
            .projections
            .iter()
            .position(|f| f == name)
            .ok_or("unknown field")?;
        let mut t = self.a.fields(&self.module.db, id + 1, &args)?;
        let mut domains = vec![];
        let mut tail = self.a.shift(t, 1)?;
        while let Pi(a, b) = self.a.get(t) {
            domains.push((None, a));
            t = b
        }
        // Under a fresh target binder, instantiate each later domain
        // with the preceding projections of that same target.
        let target = self.a.put(Var(0))?;
        for j in 0..=pos {
            let Pi(body, rest) = self.a.get(tail) else {
                return Err("missing field");
            };
            let r = self.a.recursor(family.rec, &args, ty, body)?;
            let v = self.a.put(Var((domains.len() - 1 - j) as u32))?;
            let minor = self.a.bind(&domains, v)?;
            let f = self.a.put(App(r, minor))?;
            if j == pos {
                return Ok((self.a.put(App(f, x))?, self.a.sub(body, x)?));
            }
            let f = self.a.shift(f, 1)?;
            let value = self.a.put(App(f, target))?;
            tail = self.a.sub(rest, value)?;
        }
        unreachable!()
    }
}
