//! Single-member, small, indexed inductives. Struct projections are
//! applications of the same checked recursor used for constructor matches.
use super::*;
use k1_arena::check::{CtorDecl, FieldDecl, IndDecl};

enum Field {
    Plain(E),
    Recursive(Vec<E>),
}

pub(super) struct Family {
    rec: u32,
    indices: usize,
    co: bool,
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
    ) -> Result<Checked> {
        let (h, sort) = match item {
            Item::Inductive(h, t, _) | Item::Struct(h, t, _) | Item::Coinductive(h, t, _) => (h, t),
            _ => unreachable!(),
        };
        let co = matches!(item, Item::Coinductive(..));
        ensure(h.universes.is_empty(), "unsupported universes")?;
        let mut index_syntax = vec![];
        let mut tail = *sort;
        while let Some(i) = tail {
            match ast[i].kind {
                X::Sort(None) => break,
                X::Binary(Binary::Arrow, a, b) if !matches!(item, Item::Struct(..)) => {
                    index_syntax.push(a);
                    tail = Some(b)
                }
                _ => return Err("expected small family"),
            }
        }
        let name = ast[h.name.kind];
        let mut seen = std::collections::HashSet::from([name.to_owned()]);
        let mut projections = vec![];
        let mut specs = vec![];
        match item {
            Item::Inductive(_, _, cs) => {
                for c in cs {
                    ensure(
                        c.kind.params.iter().all(|p| p.kind.mode == Mode::Explicit),
                        "unsupported constructor",
                    )?;
                    specs.push((
                        ast[c.kind.name.kind].to_owned(),
                        c.kind.result,
                        c.kind
                            .params
                            .iter()
                            .map(|p| (p.kind.name.kind, p.kind.ty))
                            .collect::<Vec<_>>(),
                    ));
                }
            }
            Item::Struct(_, _, fs) | Item::Coinductive(_, _, fs) => {
                projections = fs
                    .iter()
                    .map(|f| ast[f.kind.name.kind].to_owned())
                    .collect();
                specs.push((
                    format!("Mk{name}"),
                    None,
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
        ensure(p + index_syntax.len() < 64, "too many indices")?;
        let mut indices = vec![];
        for i in index_syntax {
            let t = el.ty(i, 0)?.0;
            indices.push(t);
            el.ctx.push((None, t));
        }
        let count = indices.len();
        if !co {
            el.ctx.truncate(p)
        }
        let mut shapes = vec![];
        let mut ctors = vec![];
        for (ctor, result, fields) in specs {
            ensure(co || seen.insert(ctor.clone()), "duplicate constructor")?;
            let mut field_names = std::collections::HashSet::new();
            let mut domains = vec![];
            let mut rec = 0;
            for (sym, i) in fields {
                ensure(
                    el.ctx.len() < 64 && field_names.insert(sym),
                    "duplicate or excessive fields",
                )?;
                if let Some(xs) = el.family_indices(i, h, count)? {
                    ensure(co || projections.is_empty(), "recursive struct")?;
                    rec += 1;
                    if !co {
                        // K1 rejects any later dependence on recursive fields.
                        let placeholder = el.a.put(Nat)?;
                        el.ctx.push((Some(sym), placeholder));
                    }
                    domains.push(Field::Recursive(xs));
                } else {
                    let t = el.ty(i, 0)?.0;
                    if !co {
                        el.ctx.push((Some(sym), t))
                    }
                    domains.push(Field::Plain(t));
                }
            }
            let result = match result {
                Some(i) => el
                    .family_indices(i, h, count)?
                    .ok_or("wrong constructor result")?,
                None if count == 0 || co => vec![],
                None => return Err("missing result indices"),
            };
            shapes.push((ctor, domains.len(), rec));
            ctors.push((domains, result));
            el.ctx.truncate(p);
        }
        ensure(
            seen.iter().all(|s| !self.names.contains_key(s.as_str())),
            "duplicate global",
        )?;
        el.resolve()?;
        a.finish()?;
        let mut memo = vec![];
        let mut export = |x| {
            let x = a.zonk(x)?;
            a.export(self, x, &mut memo, 0)
        };
        let params = ctx.iter().map(|&(_, t)| export(t)).collect::<Result<_>>()?;
        let indices = indices
            .into_iter()
            .map(&mut export)
            .collect::<Result<Vec<_>>>()?;
        let mut out = vec![];
        for (fields, result) in ctors {
            let mut fs = vec![];
            for t in fields {
                fs.push(match t {
                    Field::Plain(t) => FieldDecl::Plain(export(t)?),
                    Field::Recursive(xs) => FieldDecl::Rec {
                        member: 0,
                        tele: vec![],
                        indices: xs.into_iter().map(&mut export).collect::<Result<_>>()?,
                    },
                });
            }
            out.push(CtorDecl {
                fields: fs,
                result_indices: result.into_iter().map(&mut export).collect::<Result<_>>()?,
            });
        }
        let end = self.db.nodes().len() as u32;
        if co {
            let block = Box::new(CoIndDecl {
                univ_params: 0,
                params,
                indices,
                sort: k::LevelExpr::zero(),
                fields: out.pop().unwrap().fields,
            });
            let range = self
                .db
                .add_coind(&block, GAS)
                .map_err(|_| "K1 rejected coinductive")?;
            self.record(end, bridge::Entry::Coind(block.clone()), range.end);
            self.register(
                name,
                range.start,
                h.params.iter().map(|x| x.kind.mode).collect(),
            );
            self.families.insert(
                range.start,
                Family {
                    rec: range.end - 1,
                    ctors: vec![],
                    projections,
                    indices: count,
                    co,
                },
            );
            return Ok(Checked::Coind(block));
        }
        let block = IndBlock {
            univ_params: 0,
            params,
            members: vec![IndDecl {
                indices,
                sort: k::LevelExpr::constant(0),
                ctors: out,
            }],
        };
        let range = self
            .db
            .add_ind(&block, GAS)
            .map_err(|_| "K1 rejected block")?;
        self.record(
            end,
            bridge::Entry::Block(Box::new(block.clone())),
            range.end,
        );
        self.register(
            name,
            range.start,
            h.params.iter().map(|x| x.kind.mode).collect(),
        );
        for (id, (ctor, _, _)) in (range.start + 1..).zip(&shapes) {
            self.register(ctor, id, vec![Mode::Implicit; p]);
        }
        self.families.insert(
            range.start,
            Family {
                ctors: shapes,
                indices: count,
                co,
                rec: range.end - 1,
                projections,
            },
        );
        Ok(Checked::Block(block))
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
    fn apply(&mut self, mut f: E, args: &[E]) -> Result<E> {
        for &x in args {
            f = self.put(App(f, x))?
        }
        Ok(f)
    }
    fn index_domains(
        &mut self,
        module: &Module,
        id: u32,
        params: &[E],
        count: usize,
    ) -> Result<Vec<(Option<SymId>, E)>> {
        let mut t = self.fields(module, id, params)?;
        let mut domains = vec![];
        for _ in 0..count {
            let Pi(a, b) = self.get(t) else {
                return Err("index arity");
            };
            domains.push((None, a));
            t = b;
        }
        ensure(matches!(self.get(t), Sort(_)), "family arity")?;
        Ok(domains)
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
    fn fields(&mut self, module: &Module, id: u32, args: &[E]) -> Result<E> {
        let mut t = self.import(
            module,
            module.db.decl_type(id).map_err(|_| "missing constructor")?,
            0,
        )?;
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
    fn family_indices(&mut self, i: Index, h: &s::Header, n: usize) -> Result<Option<Vec<E>>> {
        let (f, args) = match &self.ast[i].kind {
            X::Call(f, args) => (*f, args.as_slice()),
            X::Path(_) => (i, &[][..]),
            _ => return Ok(None),
        };
        if self.name(f) != Some(self.ast[h.name.kind]) {
            return Ok(None);
        }
        ensure(
            args.len() == h.params.len() + n && args.iter().all(|a| a.kind.name.is_none()),
            "family arity",
        )?;
        for (j, (a, p)) in args.iter().zip(&h.params).enumerate() {
            ensure(
                self.name(a.kind.value) == Some(self.ast[p.kind.name.kind])
                    && self.ctx.iter().rposition(|x| x.0 == Some(p.kind.name.kind)) == Some(j),
                "nonuniform parameters",
            )?;
        }
        args[h.params.len()..]
            .iter()
            .map(|a| self.infer(a.kind.value, 0).map(|x| x.0))
            .collect::<Result<_>>()
            .map(Some)
    }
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
        ensure(
            !family.co && args.len() >= family.indices,
            "expected inductive",
        )?;
        ensure(arms.len() == family.ctors.len(), "incomplete match")?;
        let (params, indices) = args.split_at(args.len() - family.indices);
        let n = family.indices as u32;
        let body = self.a.shift(goal, n + 1)?;
        let mut r = if n == 0 {
            self.a.recursor(family.rec, params, ty, body)?
        } else {
            let domains = self
                .a
                .index_domains(self.module, id, params, family.indices)?;
            let f = self.a.put(Global(id))?;
            let target = self.a.apply(f, params)?;
            let mut target = self.a.shift(target, n)?;
            for i in (0..n).rev() {
                let x = self.a.put(Var(i))?;
                target = self.a.put(App(target, x))?;
            }
            let motive = self.a.put(Lam(target, body))?;
            let motive = self.a.bind(&domains, motive)?;
            let rec = self.a.put(Rec(family.rec))?;
            let rec = self.a.apply(rec, params)?;
            self.a.put(App(rec, motive))?
        };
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
            ensure(ps.len() == *n || ps.len() == n + ih, "pattern arity")?;
            let start = self.ctx.len();
            let mut t = self.a.fields(self.module, ctor, params)?;
            for &pat in &ps[..*n] {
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
                let name = match ps.get(n + i).map(|&pat| &self.ast[pat].kind) {
                    None | Some(Pattern::Wild) => None,
                    Some(Pattern::Path(p, None)) if p.len() == 1 => Some(p[0].kind),
                    _ => return Err("expected IH binder"),
                };
                ensure(
                    name.is_none() || !self.ctx[start..].iter().any(|x| x.0 == name),
                    "duplicate binder",
                )?;
                self.ctx.push((name, self.a.shift(goal, (n + i) as u32)?))
            }
            let expected = self.a.shift(goal, (n + ih) as u32)?;
            let minor = self.check(b, expected, d)?;
            let minor = self.a.bind(&self.ctx[start..], minor)?;
            self.ctx.truncate(start);
            r = self.a.put(App(r, minor))?;
        }
        let r = self.a.apply(r, indices)?;
        self.a.put(App(r, x))
    }

    pub(super) fn corec(
        &mut self,
        path: &[s::Name],
        init: Index,
        fields: &[s::Node<s::Field>],
        goal: E,
        d: usize,
    ) -> Result<E> {
        let goal = self.a.zonk(goal)?;
        let (Global(id), args) = self.a.head_args(goal) else {
            return Err("expected coinductive");
        };
        let family = self.module.families.get(&id).ok_or("unknown coinductive")?;
        ensure(
            family.co
                && path.len() == 1
                && self.module.names.get(self.ast[path[0].kind]) == Some(&id)
                && fields.len() == family.projections.len()
                && args.len() >= family.indices,
            "wrong corecursor",
        )?;
        let (params, indices) = args.split_at(args.len() - family.indices);
        let domains = self
            .a
            .index_domains(self.module, id, params, family.indices)?;
        let (init, state) = self.infer(init, d)?;
        let state = self.a.shift(state, family.indices as u32)?;
        let state = self.a.bind(&domains, state)?;
        let r = self.a.put(Rec(family.rec))?;
        let r = self.a.apply(r, params)?;
        let mut r = self.a.put(App(r, state))?;
        // K1 checks the generated step signatures against the chosen state.
        for name in &family.projections {
            let field = fields
                .iter()
                .find(|f| self.ast[f.kind.name.kind] == name)
                .ok_or("missing observation")?;
            let step = self.infer(field.kind.value, d)?.0;
            r = self.a.put(App(r, step))?;
        }
        let r = self.a.apply(r, indices)?;
        self.a.put(App(r, init))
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
        if family.co {
            let proj = id + 1 + pos as u32;
            let t = self.a.fields(self.module, proj, &args)?;
            let Pi(_, cod) = self.a.get(t) else {
                return Err("observation arity");
            };
            let p = self.a.put(Global(proj))?;
            let p = self.a.apply(p, &args)?;
            return Ok((self.a.put(App(p, x))?, self.a.sub(cod, x)?));
        }
        let mut t = self.a.fields(self.module, id + 1, &args)?;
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
