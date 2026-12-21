//! Resolve heads before arranging arguments. Constructor fields start after
//! the entire uniform prefix, including ordinary value parameters.
use super::*;
use std::borrow::Cow;

impl Module {
    pub(super) fn qualified<'a>(&self, name: &'a str) -> Cow<'a, str> {
        if self.scope.is_empty() { Cow::Borrowed(name) } else { Cow::Owned(format!("{}{name}", self.scope)) }
    }

    // Native equality dictionaries take just a carrier. Keep the existing
    // relation-indexed classes for calls with explicit operations and relation.
    pub(super) fn call_head(&self, name: &str, types: usize, args: usize) -> Option<u32> {
        let ordinary = self.lookup(name);
        if types == 1 && args == 0
            && matches!(name, "AddSemigroup" | "AddMonoid" | "AddCommMonoid" | "AddGroup"
                | "AddCommGroup" | "Semiring" | "CommSemiring" | "Ring" | "CommRing"
                | "OrderedAddCommGroup" | "OrderedCommRing")
            && ordinary.is_none_or(|id| self.families.get(&id).is_some_and(|f| f.params.len() > 1))
            && let Some(id) = self.lookup(&format!("Algebra::{name}"))
        {
            return Some(id);
        }
        ordinary.or_else(|| {
            // Compatibility is one-way. In particular, never capture the
            // primitive proposition False in a lowercase Bool environment.
            let ctor = match name { "true" => "True", "false" => "False", _ => return None };
            let boolean = self.families.get(&self.lookup("Bool")?)?;
            boolean.named_constructor(name).or_else(|| boolean.named_constructor(ctor))
        })
    }

    fn lookup_exact(&self, name: &str) -> Option<u32> {
        let mut scope = self.scope.as_str();
        while let Some(parent) = scope.strip_suffix("::") {
            if let Some(id) = self.names.get(&format!("{scope}{name}")) {
                return Some(*id);
            }
            scope = parent.rfind("::").map_or("", |i| &parent[..i + 2]);
        }
        self.names.get(name).copied()
    }

    pub fn lookup(&self, name: &str) -> Option<u32> {
        self.lookup_exact(name).or_else(|| {
            // A real declaration always wins over the synthetic alias.
            let owner = name.strip_suffix("::mk")?;
            let family = self.families.get(&self.lookup_exact(owner)?)?;
            if family.eta { family.constructor().ok() } else { None }
        })
    }
}

impl Elab<'_, '_> {
    // The parser lowers an anonymous instance to named fields. Use the
    // target dictionary's constructor and the usual named argument checker.
    pub(super) fn dictionary(&mut self, goal: E, fields: &[s::Node<s::Arg>]) -> Result<E> {
        let (Global(class, _), _) = self.a.head_args(goal) else { return Err("instance class".into()) };
        let family = self.module.families.get(&class).ok_or("instance dictionary")?;
        let ctor = family.constructor()?;
        let head = self.global(ctor, None)?;
        let (term, ty) = self.arrange(ctor, head, None, (&[], fields), None, 0)?;
        self.a.attempt(self.module, ty, goal, true)?;
        Ok(term)
    }

    pub(super) fn global(&mut self, id: u32, levels: Option<Vec<u32>>) -> Result<(E, E)> {
        let n = self.module.arity(id);
        let ls = if let Some(ls) = levels {
            ensure(ls.len() == n as usize, "universe arity mismatch")?;
            self.a.levels.list(ls)?
        } else {
            self.a.levels.fresh_args(n)?
        };
        let ty = self.module.db.decl_type(id).map_err(|_| "invalid global")?;
        Ok((self.a.put(Global(id, ls))?, self.a.import(self.module, ty, ls, 0)?))
    }

    fn update_record(&mut self, args: &[s::Node<s::Arg>], d: usize) -> Result<(E, E)> {
        let (base, fields) = args.split_first().ok_or("expected record")?;
        let (v, ty) = self.infer(base.kind.value, d)?;
        let ty = self.a.whnf(self.module, ty, d)?;
        let (Global(id, ls), params) = self.a.head_args(ty) else { return Err("expected record".into()) };
        let f = self.module.families.get(&id).filter(|f| f.eta).ok_or("expected record")?;
        let ctor = f.constructor()?;
        let mut values = vec![None; f.projections.len()];
        for arg in fields {
            let key = self.ast[arg.kind.name.ok_or("expected update field")?.kind];
            let i = f.projections.iter().position(|s| s == key).ok_or("unknown update field")?;
            ensure(values[i].replace(arg.kind.value).is_none(), "duplicate update field")?;
        }
        let head = self.a.put(Global(ctor, ls))?;
        let mut x = self.a.apply(head, &params)?;
        let mut t = self.a.fields(self.module, ctor, ls, &params)?;
        for (field, value) in f.projections.iter().zip(values) {
            let Pi(dom, cod) = self.a.get(t) else { return Err("expected field".into()) };
            let arg = if let Some(i) = value {
                self.check(i, dom, d)?
            } else {
                let (old, actual) = self.project(v, ty, field)?;
                self.a.attempt(self.module, actual, dom, true)?;
                old
            };
            x = self.a.put(App(x, arg))?;
            t = self.a.sub(cod, arg)?;
        }
        Ok((x, t))
    }

    pub(super) fn call(
        &mut self,
        h: Index,
        args: &[s::Node<s::Arg>],
        call: bool,
        d: usize,
    ) -> Result<(E, E)> {
        if call && self.unbound(h, "RecordUpdate") {
            return self.update_record(args, d);
        }
        let end = self.ast[h].span.end;
        let (h, types) = match &self.ast[h].kind {
            X::Generic(f, types, _) => (*f, types.as_slice()),
            _ => (h, &[][..]),
        };
        let head_span = self.ast[h].span;
        let (h, levels) = match &self.ast[h].kind {
            X::Universes(f, us) => (*f, Some(us.iter().map(|&u| self.level(u, d)).collect::<Result<Vec<_>>>()?)),
            _ => (h, None),
        };
        let (h, explicit) = match self.ast[h].kind {
            X::Unary(s::Unary::Explicit, f) => (f, true),
            _ => (h, false),
        };
        let decorated = explicit || levels.is_some();
        let mut receiver = None;
        let mut global = None;
        let named = args.iter().any(|a| a.kind.name.is_some());
        let (mut x, mut t) = match &self.ast[h].kind {
            X::Project(obj, f) => {
                let (mut v, ty) = self.infer(*obj, d)?;
                let mut ty = self.a.whnf(self.module, ty, d)?;
                let field = self.ast[f.kind];
                if matches!(self.a.get(ty), Sort(_)) && matches!(self.a.get(v), Var(_))
                    && let Some(pair) = self.bound_receiver(v, field)? {
                    (v, ty) = pair;
                }
                if let Sigma(a, b) = self.a.get(ty) {
                    ensure(!decorated, "expected global")?;
                    let fst = self.a.put(Fst(v))?;
                    let pair = match field {
                        "fst" | "0" => (fst, a),
                        "snd" | "1" => (self.a.put(Snd(v))?, self.a.sub(b, fst)?),
                        _ => return Err("unknown projection".into()),
                    };
                    return self.positional(pair.0, pair.1, args, types, d);
                }
                let owner = match self.a.head_args(ty).0 {
                    Global(id, _) => {
                        let family = self.module.families.get(&id).ok_or("unknown receiver")?;
                        if family.projections.iter().any(|s| s == field) {
                            ensure(!decorated, "expected global")?;
                            let (x, t) = self.project(v, ty, field)?;
                            return self.positional(x, t, args, types, d);
                        }
                        if !family.parents.is_empty()
                            && let Some((parent, ty)) = self.a.inherited(self.module, v, ty,
                                |_, f| f.projections.iter().any(|s| s == field))? {
                            ensure(!decorated, "expected global")?;
                            let (x, t) = self.project(parent, ty, field)?;
                            return self.positional(x, t, args, types, d);
                        }
                        family.owner.as_str()
                    }
                    Nat => "Nat",
                    Squash(_) => "Squash",
                    _ => return Err("unknown observation or method".into()),
                };
                let key = format!("{owner}::{field}");
                let id = self.module.names.get(&key).copied().or_else(|| self.module.lookup(&key)).ok_or("unknown observation or method")?;
                receiver = Some((v, ty));
                global = Some(id);
                self.global(id, levels)?
            }
            X::Path(p) => {
                // The formatter preserves Bind::seq for a binding arrow.
                let sequence = matches!(p.as_slice(), [a, b]
                    if self.ast[a.kind] == "Bind" && self.ast[b.kind] == "seq");
                let lexical = sequence.then(|| self.ctx.iter().filter_map(|l| l.0)
                    .chain(self.lets.iter().filter_map(|l| l.0))
                    .find(|&s| self.ast[s] == "bind")).flatten();
                let sym = lexical.unwrap_or(p[0].kind);
                let simple = p.len() == 1 || lexical.is_some();
                let name = if simple {
                    Cow::Borrowed(self.ast[sym])
                } else if sequence && self.module.lookup("bind").is_some() {
                    Cow::Borrowed("bind")
                } else {
                    Cow::Owned(p.iter().map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::"))
                };
                let local = if simple { self.local(sym) } else { None };
                if simple
                    && let Some(&(_, depth, v, ty)) = self.lets.iter().rev().find(|l| l.0 == Some(sym))
                    && local.is_none_or(|(i, _)| self.ctx.len() - i <= depth)
                {
                    let lift = (self.ctx.len() - depth) as u32;
                    (self.a.shift(v, lift)?, self.a.shift(ty, lift)?)
                } else if let Some((i, ty)) = local {
                    (self.a.put(Var(i as u32))?, self.a.shift(ty, i as u32 + 1)?)
                } else if p.len() == 1
                    && let Some((header, _)) = self.function
                    && header.name.kind == sym
                    && !self.children.is_empty()
                {
                    ensure(!decorated, "recursive calls inherit universes")?;
                    return self.recursive_call(header, args, types, d);
                } else if let Some(mut id) = self.module.call_head(&name, types.len(), args.len()).or_else(|| {
                    let [owner, ctor] = p.as_slice() else { return None };
                    let id = self.module.lookup(self.ast[owner.kind])?;
                    self.module.families.get(&id)?.named_constructor(self.ast[ctor.kind])
                }) {
                    let literal = named && self.ast.tokens.get(self.ast.tokens.partition_point(|t| t.span.start < end))
                        .is_some_and(|t| t.kind == s::Kind::LBrace);
                    if named
                        && let Some(f) = self.module.families.get(&id)
                        && f.eta
                        && args.iter().filter_map(|a| a.kind.name).any(|n| {
                            let key = self.ast[n.kind];
                            f.selects_field(key, types.len())
                                || (literal && !f.params.iter().skip(types.len()).any(|s| s == key))
                        })
                    {
                        id = f.constructor()?;
                        let mut seen = std::collections::HashSet::new();
                        for n in args.iter().filter_map(|a| a.kind.name) {
                            let key = self.ast[n.kind];
                            if f.argument(id, key).is_none() || (literal && !f.projections.iter().any(|p| p == key)) {
                                return Err(tactics::err(format!("unknown field `{key}`")).at(n.span));
                            }
                            if !seen.insert(key) {
                                return Err(tactics::err(format!("duplicate field `{key}`")).at(n.span));
                            }
                        }
                        if args.iter().all(|a| a.kind.name.is_some()) {
                            for (i, field) in f.projections.iter().enumerate().skip(f.parents.len()) {
                                if !seen.contains(field.as_str()) && !self.module.defaults.get(&id)
                                    .and_then(|ps| ps.get(f.params.len() + i)).is_some_and(|p| p.value.is_some())
                                {
                                    return Err(tactics::err(format!("missing required field `{field}`")).at(head_span));
                                }
                            }
                        }
                    }
                    global = Some(id);
                    self.global(id, levels)?
                } else if self.module.hidden.iter().any(|(key, _)| key == name.as_ref()) {
                    return Err(Box::new(Error {
                        message: format!("name `{name}` is private or not exported"),
                        .."hidden name".into()
                    }).at(head_span));
                } else if sequence {
                    if let Some(class) = self.module.lookup("Bind")
                        && let Some(family) = self.module.families.get(&class)
                        && let Some(method) = family.projections.iter().find(|s| matches!(s.as_str(), "seq" | "bind"))
                        && let [value, cont] = args && !named && types.is_empty() && !decorated
                    {
                        return self.linked_call(class, method, [value.kind.value, cont.kind.value], d);
                    }
                    return Err(Box::<Error>::from("missing bind or Bind::seq").at(head_span));
                } else if call && p.len() == 1 && (tactics::is_tactic(&name) || self.module.producers.contains_key(name.as_ref())) {
                    return Err(Box::new(Error {
                        message: format!("tactic `{name}` requires an expected type (e.g. `let h: P = {name}();`)"),
                        .."tactic requires expected type".into()
                    }).at(head_span));
                } else {
                    ensure(!named && types.is_empty(), "unexpected primitive arguments")?;
                    return self.primitive(&name, args, levels, d)
                        .map_err(|e| e.at(head_span));
                }
            }
            _ => self.infer(h, d)?,
        };
        if explicit || global.is_none() {
            ensure(global.is_some() || !decorated, "expected global")?;
            ensure(receiver.is_none(), "explicit method")?;
            return self.positional(x, t, args, types, d);
        }
        let id = global.unwrap();
        let modes = self.module.modes.get(&id).map_or(&[][..], Vec::as_slice);
        let defaults =
            if call && !self.module.defaults.is_empty() { self.module.defaults.get(&id) } else { None };
        if !named && defaults.is_none() && receiver.is_none() && types.is_empty() {
            let mut inputs = args.iter();
            let mut modes = modes;
            // For (implicit A : Sort, x : A), a synthesizing argument
            // supplies A directly. K1 still checks the universe of A.
            if modes.len() >= 2 && modes[0].mode == Mode::Implicit && modes[1].mode == Mode::Explicit
                && let Some(first) = args.first()
                && matches!(self.ast[first.kind.value].kind, X::Path(_) | X::Nat(_) | X::Call(..))
                && let Pi(sort, body) = self.a.get(t)
                && let Sort(level) = self.a.get(sort)
                && let Pi(dom, _) = self.a.get(body)
                && self.a.get(dom) == Var(0)
                && !matches!(&self.ast[first.kind.value].kind, X::Call(h, xs) if xs.is_empty() && self.unbound(*h, "Refl"))
            {
                let (v, ty) = self.infer(first.kind.value, d)?;
                if level != 0 {
                    let actual = self.carrier_level(ty, d)?;
                    self.a.levels.unify(actual, level)?;
                }
                x = self.a.apply(x, &[ty, v])?;
                let tail = self.a.sub(body, ty)?;
                let Pi(_, cod) = self.a.get(tail) else { return Err("expected function".into()) };
                t = self.a.sub(cod, v)?;
                inputs.next();
                modes = &modes[2..];
            }
            for param in modes {
                let mode = param.mode;
                let head = self.a.whnf(self.module, t, d)?;
                let Pi(a, b) = self.a.get(head) else { return Err("expected function".into()) };
                let arg = match mode {
                    Mode::Implicit => {
                        let x = self.implicit(a)?;
                        self.a.locate_last_meta(self.ast[h].span);
                        x
                    }
                    Mode::Inst => self.defer(a)?,
                    _ => {
                        let Some(arg) = inputs.next() else { return Ok((x, t)) };
                        self.check(arg.kind.value, a, d)?
                    }
                };
                x = self.a.put(App(x, arg))?;
                t = self.a.sub(b, arg)?;
            }
            return self.positional(x, t, inputs.as_slice(), &[], d);
        }
        self.arrange(id, (x, t), receiver, (types, args), defaults.map(Vec::as_slice), d)
    }

    // Use the same parameter order for accumulator discovery and checking.
    pub(super) fn recursive_inputs(
        &self, header: &s::Header, args: &[s::Node<s::Arg>],
    ) -> Result<(Vec<Option<Index>>, Vec<Index>)> {
        let mut inputs = vec![None; header.params.len()];
        let mut positions = header.params.iter().enumerate()
            .filter(|(_, p)| matches!(p.kind.mode, Mode::Explicit | Mode::Mut));
        let mut named_explicit = false;
        let mut trailing = Vec::new();
        for arg in args {
            let i = if let Some(name) = arg.kind.name {
                let i = header.params.iter().position(|p| p.kind.name.kind == name.kind)
                    .ok_or("unexpected named argument")?;
                named_explicit |= matches!(header.params[i].kind.mode, Mode::Explicit | Mode::Mut);
                i
            } else {
                ensure(!named_explicit, "positional argument after named argument")?;
                let Some((i, _)) = positions.next() else {
                    trailing.push(arg.kind.value);
                    continue;
                };
                i
            };
            ensure(inputs[i].replace(arg.kind.value).is_none(), "duplicate argument")?;
        }
        Ok((inputs, trailing))
    }

    fn recursive_call(
        &mut self,
        header: &s::Header,
        args: &[s::Node<s::Arg>],
        types: &[s::Node<s::Arg>],
        d: usize,
    ) -> Result<(E, E)> {
        ensure(types.is_empty(), "unexpected recursive type arguments")?;
        let (inputs, trailing) = self.recursive_inputs(header, args)?;
        let mut child = None;
        let mut values = Vec::with_capacity(inputs.len());
        for (i, (param, input)) in header.params.iter().zip(inputs).enumerate() {
            // Fixed arguments disappear when we emit the IH, so their types
            // must already agree with the instantiated recursive telescope.
            let dom = self.a.instantiate_domain(self.ctx[i].1, &values)?;
            let value = if let Some(arg) = input {
                self.check(arg, dom, d)?
            } else if matches!(param.kind.mode, Mode::Explicit | Mode::Mut) {
                let &(_, default) = self.recursive_defaults.iter().find(|(j, _)| *j == i)
                    .ok_or("missing recursive argument")?;
                self.a.apply(default, &values)?
            } else {
                let offset = (self.ctx.len() - i) as u32;
                let ty = self.a.shift(self.ctx[i].1, offset)?;
                self.a.attempt(self.module, ty, dom, true)?;
                self.a.put(Var(offset - 1))?
            };
            values.push(value);
            if i < u64::BITS as usize && self.children[0].varied & (1 << i) != 0 {
                continue;
            }
            let Var(index) = self.a.get(value) else { return Err("expected structural argument".into()) };
            let pos = self.ctx.len() - 1 - index as usize;
            if i == self.children[0].parameter {
                child = Some(pos)
            } else {
                ensure(pos == i, "changed recursive parameter")?
            }
        }

        let ih = self.children.iter().find(|c| Some(c.field) == child)
            .ok_or("expected recursive child")?.ih;
        self.recursive_parent = Some((header.params.len() - 1 - self.children[0].parameter) as u32);
        let offset = (self.ctx.len() - ih) as u32;
        let mut term = self.a.put(Var(offset - 1))?;
        let mut ty = self.a.shift(self.ctx[ih].1, offset)?;
        for (i, x) in values.into_iter().enumerate() {
            if i < u64::BITS as usize && self.children[0].varied & (1 << i) != 0 {
                let head = self.a.whnf(self.module, ty, d)?;
                let Pi(_, cod) = self.a.get(head) else { return Err("expected recursive IH function".into()) };
                term = self.a.put(App(term, x))?;
                ty = self.a.sub(cod, x)?;
            }
        }
        for arg in trailing {
            let head = self.a.whnf(self.module,ty,d)?;
            let Pi(dom,cod) = self.a.get(head) else { return Err("expected function in recursive application".into()) };
            let x = self.check(arg,dom,d)?;
            term = self.a.put(App(term,x))?;
            ty = self.a.sub(cod,x)?;
        }
        Ok((term,ty))
    }

    fn arrange(
        &mut self,
        id: u32,
        (mut x, mut t): (E, E),
        mut receiver: Option<(E, E)>,
        (types, args): (&[s::Node<s::Arg>], &[s::Node<s::Arg>]),
        defaults: Option<&[defaults::DefaultArg]>,
        d: usize,
    ) -> Result<(E, E)> {
        let modes = self.module.modes.get(&id).map_or(&[][..], Vec::as_slice);
        let named = args.iter().any(|a| a.kind.name.is_some());
        let Global(_, ls) = self.a.get(x) else { unreachable!() };
        let mut supplied = Vec::new();
        if named {
            let ranges = &self.module.constructors;
            let end = ranges.partition_point(|&(first, _)| first <= id);
            let owner = ranges[..end].last().map(|&(_, family)| &self.module.families[&family]);
            let family = self.module.families.get(&id);
            let mut named_explicit = false;
            for arg in args {
                let Some(name) = arg.kind.name else {
                    ensure(!named_explicit, "positional argument after named argument")?;
                    continue;
                };
                let name = self.ast[name.kind];
                let pos = if let Some(f) = family {
                    f.params.iter().position(|s| s == name)
                } else {
                    defaults
                        .and_then(|ps| ps.iter().position(|p| p.name == name))
                        .or_else(|| modes.iter().position(|p| p.matches(name)))
                        .or_else(|| owner.and_then(|f| f.argument(id, name)))
                }
                .ok_or("unknown named argument")?;
                ensure(pos >= types.len() && !supplied.iter().any(|&(i, _)| i == pos), "duplicate argument")?;
                named_explicit |= modes.get(pos).is_none_or(|p| p.mode == Mode::Explicit);
                supplied.push((pos, arg.kind.value));
            }
        }
        let mut prefix = vec![];
        let mut args = args.iter().filter(|a| a.kind.name.is_none()).peekable();
        for i in 0.. {
            let mode = modes.get(i).map_or(Mode::Explicit, |p| p.mode);
            let value = defaults.and_then(|ps| ps.get(i)).and_then(|p| p.value);
            let input = if let Some(a) = types.get(i) {
                Some(a.kind.value)
            } else if let Some(j) = supplied.iter().position(|&(pos, _)| pos == i) {
                ensure(
                    mode != Mode::Explicit || (args.peek().is_none() && receiver.is_none()),
                    "duplicate argument",
                )?;
                Some(supplied.swap_remove(j).1)
            } else {
                None
            };
            if input.is_none()
                && mode == Mode::Explicit
                && receiver.is_none()
                && args.peek().is_none()
                && value.is_none()
            {
                break;
            }
            let head = self.a.whnf(self.module, t, d)?;
            let Pi(a, b) = self.a.get(head) else { return Err("expected function".into()) };
            let arg = if let Some(input) = input {
                self.check(input, a, d)?
            } else if mode == Mode::Inst {
                self.defer(a)?
            } else if mode == Mode::Implicit {
                self.implicit(a)?
            } else if let Some((v, ty)) = receiver.take() {
                self.a.attempt(self.module, ty, a, true)?;
                v
            } else if let Some(arg) = args.next() {
                self.check(arg.kind.value, a, d)?
            } else {
                let default = self.a.import(self.module, value.ok_or("missing argument")?, ls, d)?;
                self.a.apply(default, &prefix)?
            };
            if defaults.is_some() {
                prefix.push(arg)
            }
            x = self.a.put(App(x, arg))?;
            t = self.a.sub(b, arg)?;
        }
        ensure(supplied.is_empty(), "unreachable named argument")?;
        Ok((x, t))
    }

    // A saturated positional constructor can take its uniform prefix
    // directly from the goal. In particular a higher-order parameter such
    // as an order relation need not be guessed from its applications.
    pub(super) fn expected_constructor(&mut self, h: Index, args: &[s::Node<s::Arg>],
        goal: E, d: usize) -> Result<Option<E>>
    {
        let X::Path(path) = &self.ast[h].kind else { return Ok(None) };
        let [head] = path.as_slice() else { return Ok(None) };
        let sym = head.kind;
        if self.local(sym).is_some() || self.lets.iter().any(|l| l.0 == Some(sym))
            || self.function.is_some_and(|(f, _)| f.name.kind == sym)
            || args.iter().any(|a| a.kind.name.is_some()) { return Ok(None) }
        let Some(ctor) = self.module.lookup(self.ast[sym]) else { return Ok(None) };
        let (Global(id, ls), params) = self.a.head_args(goal) else { return Ok(None) };
        let Some(f) = self.module.families.get(&id) else { return Ok(None) };
        if !f.saturated_constructor(ctor, params.len(), args.len()) { return Ok(None) }
        let x = self.a.put(Global(ctor, ls))?;
        let x = self.a.apply(x, &params)?;
        let ty = self.a.fields(self.module, ctor, ls, &params)?;
        let (x, result) = self.positional(x, ty, args, &[], d)?;
        self.a.attempt(self.module, result, goal, true)?;
        Ok(Some(x))
    }

    pub(super) fn positional(
        &mut self,
        mut x: E,
        mut t: E,
        args: &[s::Node<s::Arg>],
        types: &[s::Node<s::Arg>],
        d: usize,
    ) -> Result<(E, E)> {
        for arg in types.iter().chain(args) {
            ensure(arg.kind.name.is_none(), "unexpected named argument")?;
            let head = self.a.whnf(self.module, t, d)?;
            let Pi(a, b) = self.a.get(head) else { return Err("expected function".into()) };
            let v = self.check(arg.kind.value, a, d)?;
            x = self.a.put(App(x, v))?;
            t = self.a.sub(b, v)?;
        }
        Ok((x, t))
    }
}
