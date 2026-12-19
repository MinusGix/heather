//! Small, indexed inductives. Struct projections are
//! applications of the same checked recursor used for constructor matches.
use super::*;
use k1_arena::check::{CtorDecl, FieldDecl, IndDecl};

enum Field {
    Plain(E),
    Recursive(u16, Vec<E>),
}

pub(super) struct Family {
    rec: u32,
    indices: usize,
    co: bool,
    first: u32,
    members: u32,
    first_ctor: u32,
    ctors: Vec<Shape>,
    projections: Vec<String>,
}
// Keep patterns flat. A column is an absolute context position, so
// introducing another minor never requires lifting the other columns.
struct Row {
    pat: s::PatId,
    body: Index,
    columns: Vec<(usize, s::PatId)>,
}

struct Shape {
    name: String,
    fields: usize,
    // Field position and destination member for each IH.
    children: Vec<(usize, u16)>,
}

struct Header<'a> {
    item: &'a Item,
    h: &'a s::Header,
    indices: Vec<Index>,
}

struct Lowered {
    params: Vec<k1_arena::ExprId>,
    decl: IndDecl,
    shapes: Vec<Shape>,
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
        let items = match item {
            Item::Mutual(ids) => {
                ensure(!ids.is_empty() && ids.len() <= u16::MAX as usize, "block size")?;
                let mut items = vec![];
                for &id in ids {
                    let decl = &ast[id].kind;
                    ensure(!decl.instance && matches!(decl.item, Item::Inductive(..)),
                           "expected mutual inductive")?;
                    items.push(&decl.item);
                }
                items
            }
            _ => vec![item],
        };
        let mut headers = vec![];
        let mut targets = HashMap::new();
        let mut seen = std::collections::HashSet::new();
        for item in items {
            let (h, sort) = match item {
                Item::Inductive(h, t, _) | Item::Struct(h, t, _) | Item::Coinductive(h, t, _) => (h, t),
                _ => unreachable!(),
            };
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
            ensure(seen.insert(name.to_owned()), "duplicate family")?;
            targets.insert(name, (headers.len() as u16, index_syntax.len()));
            headers.push(Header { item, h, indices: index_syntax });
        }
        let mut block = IndBlock { univ_params: 0, params: vec![], members: vec![] };
        let mut metadata = vec![];
        let co = matches!(item, Item::Coinductive(..));
        for header in headers {
            let h = header.h;
            ctx.clear();
            let name = ast[h.name.kind];
            let modes = h.params.iter().map(|x| x.kind.mode).collect::<Vec<_>>();
            let Lowered { params, mut decl, shapes, projections } =
                self.lower_member(ast, header, &targets, a, ctx)?;
            for shape in &shapes {
                ensure(co || seen.insert(shape.name.clone()), "duplicate constructor")?;
            }
            ensure(self.names.get(name).is_none() &&
                   (co || shapes.iter().all(|c| self.names.get(&c.name).is_none())),
                   "duplicate global")?;
            if co {
                let block = Box::new(CoIndDecl {
                    univ_params: 0, params, indices: decl.indices, sort: decl.sort,
                    fields: decl.ctors.pop().unwrap().fields,
                });
                let range = self.db.add_coind(&block, GAS).map_err(|_| "K1 rejected coinductive")?;
                self.count = range.end as usize;
                self.register(name, range.start, modes);
                self.families.insert(range.start, Family {
                    rec: range.end - 1, ctors: vec![], projections, indices: block.indices.len(),
                    co, first: range.start, members: 1, first_ctor: range.start + 1,
                });
                return Ok(Checked::Coind(block));
            }
            if block.members.is_empty() {
                block.params = params;
            } else {
                ensure(block.params == params, "different mutual parameters")?;
            }
            block.members.push(decl);
            metadata.push((name, modes, shapes, projections));
        }
        let range = self.db.add_ind(&block, GAS).map_err(|_| "K1 rejected block")?;
        self.count = range.end as usize;
        // K1 allocates families, then all constructors, then recursors.
        let members = block.members.len() as u32;
        let mut ctor = range.start + members;
        for (i, (name, modes, ctors, projections)) in metadata.into_iter().enumerate() {
            let id = range.start + i as u32;
            let rec = range.end - members + i as u32;
            self.register(name, id, modes);
            let first_ctor = ctor;
            for shape in &ctors {
                self.constructors.insert(shape.name.clone());
                self.register(&shape.name, ctor, vec![Mode::Implicit; block.params.len()]);
                ctor += 1;
            }
            self.recursors.insert(rec, id);
            self.families.insert(id, Family {
                rec, ctors, projections, indices: block.members[i].indices.len(),
                co, first: range.start, members, first_ctor,
            });
        }
        Ok(Checked::Block(block))
    }

    fn lower_member(
        &mut self,
        ast: &s::Ast<'_>,
        Header { item, h, indices: index_syntax }: Header<'_>,
        targets: &HashMap<&str, (u16, usize)>,
        a: &mut Arena,
        ctx: &mut Vec<(Option<SymId>, E)>,
    ) -> Result<Lowered> {
        let name = ast[h.name.kind];
        let co = matches!(item, Item::Coinductive(..));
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
            let mut field_names = std::collections::HashSet::new();
            let mut domains = vec![];
            let mut children = vec![];
            for (sym, i) in fields {
                ensure(
                    el.ctx.len() < 64 && field_names.insert(sym),
                    "duplicate or excessive fields",
                )?;
                let head = match el.ast[i].kind {
                    X::Call(f, _) => f,
                    _ => i,
                };
                if let Some(&(member, arity)) = el.name(head).and_then(|n| targets.get(n)) {
                    let xs = el.family_indices(i, h, arity)?;
                    ensure(co || projections.is_empty(), "recursive struct")?;
                    children.push((domains.len(), member));
                    if !co {
                        // K1 rejects any later dependence on recursive fields.
                        let placeholder = el.a.put(Nat)?;
                        el.ctx.push((Some(sym), placeholder));
                    }
                    domains.push(Field::Recursive(member, xs));
                } else {
                    let t = el.ty(i, 0)?.0;
                    if !co {
                        el.ctx.push((Some(sym), t))
                    }
                    domains.push(Field::Plain(t));
                }
            }
            let result = match result {
                Some(i) => {
                    let head = match el.ast[i].kind {
                        X::Call(f, _) => f,
                        _ => i,
                    };
                    ensure(el.name(head) == Some(name), "wrong constructor result")?;
                    el.family_indices(i, h, count)?
                }
                None if count == 0 || co => vec![],
                None => return Err("missing result indices"),
            };
            shapes.push(Shape { name: ctor, fields: domains.len(), children });
            ctors.push((domains, result));
            el.ctx.truncate(p);
        }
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
                    Field::Recursive(member, xs) => FieldDecl::Rec {
                        member,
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
        Ok(Lowered {
            params, shapes, projections,
            decl: IndDecl { indices, sort: k::LevelExpr::zero(), ctors: out },
        })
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
    pub(super) fn apply(&mut self, mut f: E, args: &[E]) -> Result<E> {
        self.levels.charge(args.len())?;
        for &x in args {
            f = self.put(App(f, x))?
        }
        Ok(f)
    }
    // The argument stack is reversed. Consume the saturated prefix only,
    // leaving applications of the result for the head reduction loop.
    pub(super) fn iota(
        &mut self, module: &Module, rec: u32, stack: &mut Vec<E>, d: usize,
    ) -> Result<Option<E>> {
        let Some(&id) = module.recursors.get(&rec) else { return Ok(None) };
        let family = &module.families[&id];
        let first_rec = module.families[&family.first].rec;
        let first_ctor = family.first + family.members;
        let params = module.modes.get(&id).map_or(0, Vec::len);
        let minors = params + family.members as usize;
        let prefix = minors + (first_rec - first_ctor) as usize;
        let arity = prefix + family.indices + 1;
        let Some(extra) = stack.len().checked_sub(arity) else { return Ok(None) };
        let target = self.whnf(module, stack[extra], d + 1)?;
        let (Global(ctor), args) = self.head_args(target) else { return Ok(None) };
        let Some(shape) = ctor.checked_sub(family.first_ctor)
            .and_then(|i| family.ctors.get(i as usize)) else { return Ok(None) };
        ensure(args.len() == params + shape.fields, "constructor arity")?;
        stack[extra..].reverse();
        let inputs = &stack[extra..];
        let minor = inputs[minors + (ctor - first_ctor) as usize];
        let fields = &args[params..];
        let mut value = self.apply(minor, fields)?;
        for &(pos, member) in &shape.children {
            let child = &module.families[&(family.first + member as u32)];
            let ih = self.put(Rec(child.rec))?;
            let mut ih = self.apply(ih, &inputs[..prefix])?;
            if child.indices != 0 {
                let ty = self.fields(module, ctor, &args[..params + pos])?;
                let Pi(dom, _) = self.get(ty) else { return Err("missing field") };
                let (_, spine) = self.head_args(dom);
                ensure(spine.len() == params + child.indices, "child indices")?;
                ih = self.apply(ih, &spine[params..])?;
            }
            let ih = self.put(App(ih, fields[pos]))?;
            value = self.put(App(value, ih))?;
        }
        stack.truncate(extra);
        Ok(Some(value))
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
    fn family_indices(&mut self, i: Index, h: &s::Header, n: usize) -> Result<Vec<E>> {
        let args = match &self.ast[i].kind {
            X::Call(_, args) => args.as_slice(),
            X::Path(_) => &[][..],
            _ => return Err("expected family"),
        };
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
    }
    pub(super) fn cases(
        &mut self,
        x: E,
        ty: E,
        arms: &[s::Node<s::Arm>],
        goal: E,
        d: usize,
    ) -> Result<E> {
        let mut rows = vec![];
        for arm in arms {
            ensure(arm.kind.ih.is_none(), "unsupported pattern")?;
            rows.push(Row { pat: arm.kind.pat, body: arm.kind.body, columns: vec![] });
        }
        self.split(x, ty, rows, goal, d)
    }

    fn split(&mut self, x: E, ty: E, rows: Vec<Row>, goal: E, d: usize) -> Result<E> {
        self.a.tick(d)?;
        let mut groups = HashMap::<_, Vec<Row>>::new();
        for row in rows {
            self.a.tick(d)?;
            let Pattern::Path(path, _) = &self.ast[row.pat].kind else {
                return Err("expected constructor");
            };
            ensure(path.len() == 1, "unsupported pattern")?;
            groups.entry(self.ast[path[0].kind]).or_default().push(row);
        }
        if self.a.get(ty) == Nat {
            let zero = groups.remove("Zero").ok_or("missing Zero")?;
            let succ = groups.remove("Succ").ok_or("missing Succ")?;
            ensure(groups.is_empty(), "extra arm")?;
            let base = self.branch(zero, 0, 0, goal, d + 1)?;
            let lifted = self.a.shift(goal, 1)?;
            let motive = self.a.put(Lam(ty, lifted))?;
            self.ctx.push((None, ty));
            self.ctx.push((None, lifted));
            let expected = self.a.shift(goal, 2)?;
            let step = self.branch(succ, 1, 1, expected, d + 1)?;
            self.ctx.truncate(self.ctx.len() - 2);
            let step = self.a.put(Lam(lifted, step))?;
            let step = self.a.put(Lam(ty, step))?;
            return self.a.put(Elim(motive, base, step, x));
        }
        let (Global(id), args) = self.a.head_args(ty) else {
            return Err("expected inductive");
        };
        let family = self.module.families.get(&id).ok_or("unknown family")?;
        ensure(
            !family.co && args.len() >= family.indices,
            "expected inductive",
        )?;
        let (params, indices) = args.split_at(args.len() - family.indices);
        let rec = self.a.put(Rec(family.rec))?;
        let mut r = self.a.apply(rec, params)?;
        let members = family.first..family.first + family.members;
        // One constant motive per member, all returning the same goal.
        for member in members.clone() {
            let count = self.module.families[&member].indices;
            let domains = self.a.index_domains(self.module, member, params, count)?;
            let f = self.a.put(Global(member))?;
            let target = self.a.apply(f, params)?;
            let mut target = self.a.shift(target, count as u32)?;
            for i in (0..count as u32).rev() {
                let x = self.a.put(Var(i))?;
                target = self.a.put(App(target, x))?;
            }
            let body = self.a.shift(goal, count as u32 + 1)?;
            let motive = self.a.put(Lam(target, body))?;
            let motive = self.a.bind(&domains, motive)?;
            r = self.a.put(App(r, motive))?;
        }
        let constructors = members.flat_map(|member| {
            let f = &self.module.families[&member];
            (f.first_ctor..).zip(&f.ctors)
        });
        for (ctor, shape) in constructors {
            let (name, n, ih) = (&shape.name, shape.fields, shape.children.len());
            let rows = groups.remove(name.as_str()).ok_or("missing arm")?;
            let start = self.ctx.len();
            let mut t = self.a.fields(self.module, ctor, params)?;
            for _ in 0..n {
                let Pi(dom, cod) = self.a.get(t) else { return Err("missing field") };
                self.ctx.push((None, dom));
                t = cod;
            }
            for i in 0..ih {
                self.ctx.push((None, self.a.shift(goal, (n + i) as u32)?))
            }
            let expected = self.a.shift(goal, (n + ih) as u32)?;
            let minor = self.branch(rows, n, ih, expected, d + 1)?;
            let minor = self.a.bind(&self.ctx[start..], minor)?;
            self.ctx.truncate(start);
            r = self.a.put(App(r, minor))?;
        }
        ensure(groups.is_empty(), "extra arm")?;
        let r = self.a.apply(r, indices)?;
        self.a.put(App(r, x))
    }

    fn branch(&mut self, mut rows: Vec<Row>, fields: usize, ih: usize, goal: E, d: usize) -> Result<E> {
        self.a.tick(d)?;
        let start = self.ctx.len() - fields - ih;
        // Split only a column scrutinized by every row. This makes
        // disjoint matches independent of source order without copying
        // wildcard rows into potentially many branches.
        let mut splits = HashMap::<usize, usize>::new();
        for row in &mut rows {
            let Pattern::Path(_, ps) = &self.ast[row.pat].kind else { return Err("pattern") };
            let ps = ps.as_deref().unwrap_or_default();
            ensure(ps.len() == fields || ps.len() == fields + ih, "pattern arity")?;
            row.columns.extend((start..).zip(ps.iter().copied()));
            for &(pos, pat) in &row.columns {
                self.a.tick(d)?;
                let constructor = match &self.ast[pat].kind {
                    Pattern::Wild => false,
                    Pattern::Path(_, Some(_)) => true,
                    Pattern::Path(path, None) if path.len() == 1 => {
                        let name = self.ast[path[0].kind];
                        name == "Zero" || self.module.constructors.contains(name)
                    }
                    _ => return Err("expected binder or constructor"),
                };
                if constructor {
                    ensure(pos < start + fields, "expected IH binder")?;
                    *splits.entry(pos).or_default() += 1;
                }
            }
        }
        if !splits.is_empty() {
            let pos = splits.into_iter()
                .filter_map(|(pos, count)| (count == rows.len()).then_some(pos))
                .min().ok_or("overlapping or unsupported patterns")?;
            for row in &mut rows {
                let i = row.columns.iter().position(|c| c.0 == pos).ok_or("missing pattern")?;
                row.pat = row.columns.swap_remove(i).1;
            }
            let offset = (self.ctx.len() - pos) as u32;
            let x = self.a.put(Var(offset - 1))?;
            let ty = self.a.shift(self.ctx[pos].1, offset)?;
            let ty = self.a.whnf(self.module, ty, d)?;
            return self.split(x, ty, rows, goal, d);
        }
        ensure(rows.len() == 1, "duplicate arm")?;
        let row = rows.pop().unwrap();
        let mut names = std::collections::HashSet::new();
        for &(pos, pat) in &row.columns {
            if let Pattern::Path(path, _) = &self.ast[pat].kind {
                let name = path[0].kind;
                ensure(names.insert(name), "duplicate binder")?;
                self.ctx[pos].0 = Some(name);
            }
        }
        let value = self.check(row.body, goal, d)?;
        for (pos, _) in row.columns {
            self.ctx[pos].0 = None;
        }
        Ok(value)
    }

    pub(super) fn corec(
        &mut self,
        path: &[s::Name],
        init: Index,
        fields: &[s::Node<s::Field>],
        goal: E,
        d: usize,
    ) -> Result<E> {
        let goal = self.a.whnf(self.module, goal, d)?;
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
        let ty = self.a.whnf(self.module, ty, d)?;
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
