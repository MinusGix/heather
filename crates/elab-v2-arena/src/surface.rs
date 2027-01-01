//! Resolve heads before arranging arguments. Constructor fields start after
//! the entire uniform prefix, including ordinary value parameters.
use super::*;

impl Module {
    /// The `bind` that an enclosing namespace declares.
    fn bind_here(&self) -> Option<u32> {
        let mut scope = self.scope.as_str();
        while let Some(outer) = scope.strip_suffix("::") {
            if let Some(id) = self.lookup(&format!("{scope}bind")) { return Some(id) }
            scope = &outer[..outer.rfind("::").map_or(0, |i| i + 2)];
        }
        None
    }

    pub(super) fn qualified<'a>(&self, name: &'a str) -> Cow<'a, str> {
        if self.scope.is_empty() { Cow::Borrowed(name) } else { Cow::Owned(format!("{}{name}", self.scope)) }
    }

    pub(super) fn call_head(&self, name: &str) -> Option<u32> {
        self.lookup(name).or_else(|| {
            // Compatibility is one-way. In particular, never capture the
            // primitive proposition False in a lowercase Bool environment.
            let ctor = match name { "true" => "True", "false" => "False", _ => return None };
            let boolean = self.families.get(&self.lookup("Bool")?)?;
            boolean.named_constructor(name).or_else(|| boolean.named_constructor(ctor))
        })
    }
}

impl Elab<'_, '_> {
    /// The parser gives `xs ++ ys`, `∃` and `¬` a name, and something in scope can be called the same, such as a
    /// constructor `Exists`. The sign means the one of the library all the same. Without a library it is that name.
    fn meant_by_sign(&self, name: s::Name) -> Option<u32> {
        let text = self.ast[name.kind];
        if !matches!(text, notation::CONCAT | "Exists" | "Not") { return None }
        let token = self.ast.tokens.get(self.ast.tokens.partition_point(|t| t.span.start < name.span.start))?;
        if !matches!(token.kind, s::Kind::Concat | s::Kind::Exists | s::Kind::Not) { return None }
        if text == notation::CONCAT { return self.module.called_by(text).ok().flatten() }
        self.module.library("std::core::logic", text)
    }

    /// Whether a path is the name of the declaration that is being made, or of
    /// one that is made together with it.
    pub(super) fn is_own(&self, path: &[s::Name]) -> bool {
        let Some(last) = path.last() else { return false };
        if let Some(group) = self.measured.and_then(|m| m.group) {
            return group.members.iter().any(|m| m.header.name.kind == last.kind && self.module.will_mean(&self.spelled(path), &m.name))
        }
        self.naming.is_some_and(|(own, _)| last.kind == own && self.module.will_mean(&self.spelled(path), &self.module.qualified(self.ast[own])))
    }

    /// The declaration's own name stands where no recursion is recognized. It
    /// never means another declaration with that name, which is `other`.
    #[cold]
    pub(super) fn itself(&self, name: &str, other: Option<u32>) -> Box<Error> {
        let (_, what) = self.naming.unwrap();
        let mut text = match what {
            "function" | "theorem" => recursion::unclear(name, what),
            _ => format!("`{name}` is being declared here, so it can't be part of its own type"),
        };
        text.push_str(&self.module.the_one_before(other));
        tactics::err(text)
    }

    /// The parser lowers an anonymous instance to named fields.
    pub(super) fn dictionary(&mut self, goal: E, fields: &[s::Node<s::Arg>]) -> Result<E> {
        let class = match self.a.head_args(goal).0 { Global(id, _) => self.module.families.get(&id), _ => None };
        ensure(class.is_some_and(|f| f.eta), "instance class")?;
        let term = self.fields_of(fields, goal, 0)?;
        self.settle((0, 0), false, 0)?;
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
        let ty = self.module.db.borrow().decl_type(id).map_err(|_| "invalid global")?;
        Ok((self.a.put(Global(id, ls))?, self.a.import(self.module, ty, ls, 0)?))
    }

    /// The constructor that `Type::name` means.
    fn owned_constructor(&self, path: &[s::Name]) -> Option<u32> {
        let id = match path {
            [owner, _] => self.module.lookup(self.ast[owner.kind])?,
            [owner @ .., _] if owner.len() > 1 =>
                self.module.lookup(&owner.iter().map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::"))?,
            _ => return None,
        };
        let ctor = path.last()?;
        self.module.families.get(&id)?.named_constructor(self.ast[ctor.kind])
    }

    /// `T::bind` for an action whose written type is `T(..)`. This reads the
    /// head of the action only, so nested blocks aren't elaborated twice.
    fn own_bind(&mut self, action: Index, d: usize) -> Result<Option<String>> {
        // Only a name comes out.
        self.peeked(|el| el.action_bind(action, d))
    }

    /// Why `let x <- e` can't be read.
    #[cold]
    fn no_bind(&mut self, action: Index, d: usize) -> Result<Box<Error>> {
        let (_, ty) = self.infer(action, d)?;
        let ty = self.a.zonk(ty)?;
        let shown = self.format_local(ty, self.ctx.len());
        let name = if let Global(id, _) = self.a.head_of(ty) { self.module.display_name(id) } else if self.a.get(ty) == Nat { Some("Nat".into()) } else { None };
        let wants = name.map_or("a function `bind` for its type".into(), |name| format!("`{name}::bind`"));
        Ok(tactics::err(format!("`<-` needs {wants}, and there is none. This is a `{shown}`. `let x := …;` names a value as it is")).at(self.ast[action].span))
    }

    /// Whether a `bind` can take an action whose type has this name.
    fn takes_action(&mut self, bind: u32, owner: &str) -> Result<bool> {
        let at = self.module.modes.get(&bind).map_or(0, |m| m.iter().take_while(|p| p.mode != Mode::Explicit).count());
        self.peeked(|el| {
            let mut ty = el.global(bind, None)?.1;
            for _ in 0..at { let Pi(_, rest) = el.a.get(ty) else { return Ok(false) }; ty = rest; }
            let Pi(first, _) = el.a.get(ty) else { return Ok(false) };
            Ok(match el.a.head_of(first) {
                Global(id, _) => el.module.display_name(id).as_deref() == Some(owner),
                Var(_) => true,
                _ => false,
            })
        })
    }

    /// The nearest name for an action's type that has a `bind`. A type that is
    /// still a hole is an error, so that an argument can wait for it.
    fn action_bind(&mut self, action: Index, d: usize) -> Result<Option<String>> {
        let Some(mut ty) = self.action_type(action, d) else { return Ok(None) };
        let mut open = matches!(self.ast[super::strip_wrappers(self.ast, action)].kind, X::Call(..));
        loop {
            self.a.tick(d)?;
            while let Pi(_, cod) = self.a.get(ty) { ty = cod; }
            ty = self.a.zonk(ty)?;
            ty = self.a.beta(ty)?;
            match self.a.head_of(ty) {
                Pi(..) => continue,
                // The type is one of the action's arguments, as in `getD(x, y)`.
                Var(_) if open => {
                    open = false;
                    ty = self.infer(action, d)?.1;
                }
                Global(id, _) => {
                    if let Some(name) = self.module.display_name(id) {
                        let key = format!("{name}::bind");
                        if self.module.method(Some(id), &key).is_some() { return Ok(Some(key)) }
                    }
                    let next = self.a.unfold(self.module, ty)?;
                    if next == ty { return Ok(None) }
                    ty = next;
                }
                Meta(_) => return Err("the type of this action is not known yet".into()),
                _ => return Ok(None),
            }
        }
    }

    fn action_type(&mut self, action: Index, d: usize) -> Option<E> {
        let mut i = action;
        Some(loop {
            i = match &self.ast[i].kind {
                // A block that starts with an action has that action's type.
                X::Call(f, args) if args.len() == 2 && matches!(&self.ast[*f].kind, X::Path(p)
                    if matches!(p.as_slice(), [a, b] if self.ast[a.kind] == "Bind" && self.ast[b.kind] == "seq")) => args[0].kind.value,
                X::Group(x) | X::Call(x, _) | X::Generic(x, ..) => *x,
                X::Block(_, Some(x)) => *x,
                X::If { yes, .. } => *yes,
                X::Match(_, _, _, arms) => arms.first()?.kind.body,
                X::Path(p) => {
                    let local = if let [name] = p.as_slice() {
                        self.lets.iter().rev().find(|l| l.0 == Some(name.kind)).map(|l| l.3)
                            .or_else(|| self.local(name.kind).map(|(_, ty)| ty))
                    } else { None };
                    break match local {
                        Some(ty) => ty,
                        // The function being defined has the type of its hypotheses.
                        None if let [name] = p.as_slice()
                            && self.function.is_some_and(|(h, _)| h.name.kind == name.kind)
                            && let Some((ih, deep)) = self.children.first().map(|c| (c.ih, c.below.is_some())) => {
                            let ty = self.a.shift(self.ctx[ih].1, (self.ctx.len() - ih) as u32).ok()?;
                            if !deep { break ty }
                            let ty = self.a.whnf(self.module, ty, d).ok()?;
                            if let Sigma(first, _) = self.a.get(ty) { first } else { return None }
                        }
                        None => {
                            let name = p.iter().map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::");
                            let id = self.module.lookup(&name).or_else(|| self.owned_constructor(p))?;
                            self.global(id, None).ok()?.1
                        }
                    };
                }
                X::Project(..) => break self.infer(i, d).ok()?.1,
                _ => return None,
            };
        })
    }

    fn update_record(&mut self, args: &[s::Node<s::Arg>], d: usize) -> Result<(E, E)> {
        let (base, fields) = args.split_first().ok_or("expected record")?;
        let (v, ty) = self.infer(base.kind.value, d)?;
        let fields = fields.iter().map(|arg| Ok((arg.kind.name.ok_or("expected update field")?, arg.kind.value)))
            .collect::<Result<Vec<_>>>()?;
        self.update_fields(v, ty, &fields, d)
    }

    // A field that the record only inherits is updated inside the parent that has it.
    fn update_fields(&mut self, v: E, ty: E, fields: &[(s::Name, Index)], d: usize) -> Result<(E, E)> {
        let ty = self.a.whnf(self.module, ty, d)?;
        let (Global(id, ls), params) = self.a.head_args(ty) else { return Err("expected record".into()) };
        let f = self.module.families.get(&id).filter(|f| f.eta).ok_or("expected record")?;
        let ctor = f.constructor()?;
        let mut values = vec![None; f.projections.len()];
        let mut inner = vec![vec![]; f.parents.len()];
        for &(name, value) in fields {
            let key = self.ast[name.kind];
            let fail = |why: &str| tactics::err(format!("{why} update field `{key}`")).at(name.span);
            if let Some(i) = f.projections.iter().position(|s| s == key) {
                if values[i].replace(value).is_some() { return Err(fail("duplicate")) }
            } else {
                inner[self.module.parent_with(f, key).ok_or_else(|| fail("unknown"))?].push((name, value));
            }
        }
        for (i, names) in inner.iter().enumerate() {
            if let Some((name, _)) = names.first() && values[i].is_some() {
                return Err(tactics::err(format!("`{}` is part of `{}`, which this update replaces",
                    self.ast[name.kind], f.projections[i])).at(name.span));
            }
        }
        let head = self.a.put(Global(ctor, ls))?;
        let mut x = self.a.apply(head, &params)?;
        let mut t = self.a.fields(self.module, ctor, ls, &params)?;
        for (i, (field, value)) in f.projections.iter().zip(values).enumerate() {
            let Pi(dom, cod) = self.a.get(t) else { return Err("expected field".into()) };
            let arg = if let Some(i) = value {
                self.check(i, dom, d)?
            } else {
                let (mut old, mut actual) = self.project(v, ty, field)?;
                if inner.get(i).is_some_and(|names| !names.is_empty()) {
                    (old, actual) = self.update_fields(old, actual, &inner[i], d)?;
                }
                self.equate(actual, dom)?;
                old
            };
            x = self.a.put(App(x, arg))?;
            t = self.a.sub(cod, arg)?;
        }
        Ok((x, t))
    }

    pub(super) fn call(&mut self, h: Index, args: &[s::Node<s::Arg>], call: bool, d: usize) -> Result<(E, E)> {
        let outer = self.proving;
        let result = self.call_with(h, args, call, d);
        self.proving = outer;
        result
    }

    fn call_with(
        &mut self,
        h: Index,
        args: &[s::Node<s::Arg>],
        call: bool,
        d: usize,
    ) -> Result<(E, E)> {
        let aim = self.aim.take();
        let lead = aim.filter(|a| a.1).map(|a| a.0);
        let aim = aim.map(|a| a.0);
        if call && self.unbound(h, "RecordUpdate") {
            return self.update_record(args, d);
        }
        let end = self.ast[h].span.end;
        let whole = h;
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
        // Which written parameter the receiver fills.
        let mut slot = 0;
        let mut global = None;
        let (with_carrier, mut types) = (std::cell::OnceCell::new(), types);
        let named = args.iter().any(|a| a.kind.name.is_some());
        let (mut x, mut t) = match &self.ast[h].kind {
            X::Project(obj, f) => {
                let field = self.ast[f.kind];
                let (mut v, written) = self.before_dot(*obj, d)?;
                if let Some((x, ty)) = self.named_part(v, written, field, d)? {
                    ensure(!decorated, "expected global")?;
                    return self.positional((x, ty), args, types, lead, d);
                }
                let found = self.named_method(written, field, d)?;
                let mut ty = if found.is_some() { written } else { self.a.whnf(self.module, written, d)? };
                let mut bound = false;
                if let Some(methods::Method { id, ty, slot: at }) = found {
                    if self.module.record_info { self.note_member(f.span, id); }
                    self.may_change(whole, id, at)?;
                    slot = at;
                    receiver = Some((v, ty));
                    global = Some(id);
                    self.global(id, levels)?
                } else {
                    if matches!(self.a.get(ty), Sort(_)) && let Some(pair) = self.class_receiver(v, field)? {
                        (v, ty) = pair;
                        bound = true;
                    }
                    if let Sigma(a, b) = self.a.get(ty) {
                        ensure(!decorated, "expected global")?;
                        let fst = self.a.put(Fst(v))?;
                        let pair = match field {
                            "fst" | "0" => (fst, a),
                            "snd" | "1" => (self.a.put(Snd(v))?, self.a.sub(b, fst)?),
                            _ => return Err("unknown projection".into()),
                        };
                        return self.positional(pair, args, types, lead, d);
                    }
                    // For a type that is a parameter, its bounds have the methods.
                    if matches!(self.a.get(ty), Var(_)) && let Some(class) = self.bound_receiver(ty, field)?
                        && let Some(op) = self.operation_of(class, (v, ty), (whole, *f), call || !args.is_empty(), d)? {
                        ensure(!decorated, "expected global")?;
                        return self.positional(op, args, types, lead, d);
                    }
                    let head = self.a.head_of(ty);
                    let receiver_type = if let Global(id, _) = head { Some(id) } else { None };
                    let owner = match head {
                        Global(id, _) if let Some(family) = self.module.families.get(&id) => {
                            if family.projections.iter().any(|s| s == field) {
                                ensure(!decorated, "expected global")?;
                                if self.module.record_info { self.note_member(f.span, id); }
                                if call && args.is_empty() { self.warn(Wrong::OnField, whole, f.span) }
                                return self.field_call((v, ty), field, args, types, whole, lead, d);
                            }
                            if !family.parents.is_empty()
                                && let Some((parent, ty)) = self.a.inherited(self.module, v, ty,
                                    |_, f| f.projections.iter().any(|s| s == field))? {
                                ensure(!decorated, "expected global")?;
                                if self.module.record_info && let Global(id, _) = self.a.head_of(ty) { self.note_member(f.span, id); }
                                if call && args.is_empty() { self.warn(Wrong::OnField, whole, f.span) }
                                return self.field_call((parent, ty), field, args, types, whole, lead, d);
                            }
                            Some(family.owner.as_str())
                        }
                        Nat => Some("Nat"),
                        Squash(_) => Some("Squash"),
                        _ => None,
                    };
                    if !field.starts_with(|c: char| c.is_ascii_digit()) && let Some(names) = self.a.part_names(self.module, written)?.map(|n| n.0)
                        && !self.module.method(receiver_type, &format!("Pair::{field}")).is_some_and(|_| owner == Some("Pair")) {
                        let own: Vec<_> = names.iter().filter(|n| *n != "_").map(|n| format!("`{n}`")).collect();
                        return Err(tactics::err(format!("this tuple has no part `{field}`. It has {}", own.join(", "))).at(f.span))
                    }
                    let key = owner.map(|owner| format!("{owner}::{field}"));
                    let found = key.as_ref().and_then(|key| self.module.method(receiver_type, key));
                    // A method that stands beside its type goes before one from elsewhere.
                    let beside = |id| receiver_type.is_some_and(|owner| self.module.origin(owner) == self.module.origin(id));
                    if let Some(key) = &key && let Some(which) = self.being_defined(key) && !found.is_some_and(beside) {
                        self.record_call_head(whole, resource_check::CallTarget::Measured { receiver_slot: Some(0) });
                        return match self.dot_itself((whole, h, *obj), which, head, args, types, explicit, call, d)? {
                            Some(pair) => Ok(pair),
                            None => Err(self.itself(key, found).at(f.span)),
                        }
                    }
                    let Some(id) = found else {
                        if let Squash(claim) = self.a.get(ty) && let Some((x, t)) = self.field_in_bars(v, claim, field, d).map_err(|e| e.at(f.span))? {
                            ensure(!decorated, "expected global")?;
                            return self.positional((x, t), args, types, lead, d);
                        }
                        if let Some((x, t)) = self.linked_by_dot((v, written), field, call.then_some(args), whole, d)? {
                            ensure(!decorated, "expected global")?;
                            return Ok((x, t))
                        }
                        let error = match (owner, &key) {
                            (Some(owner), Some(key)) => self.module.ambiguity(key)
                                .unwrap_or_else(|| {
                                    let mut e = tactics::err(format!("unknown field or method `{field}` on `{owner}`"));
                                    if self.comes_later(key) {
                                        e.message.push_str(&format!(". It is declared further down. If `{key}` stands next to this one and they call each other, write this call as `{key}(…)`"));
                                    }
                                    e
                                }),
                            _ => self.no_method((v, written), field).at(f.span),
                        };
                        // What a type has itself goes before what its classes have.
                        if let Some(class) = self.instance_receiver(written, field)? && let Some(op) = self.operation_of(class, (v, written), (whole, *f), call || !args.is_empty(), d)? {
                            ensure(!decorated, "expected global")?;
                            return self.positional(op, args, types, lead, d);
                        }
                        return Err(error)
                    };
                    if self.module.record_info { self.note_member(f.span, id); }
                    slot = receiver_type.and_then(|owner| self.module.receiver_slot(id, owner)).unwrap_or(0);
                    self.may_change(whole, id, slot)?;
                    // `K.f(x)` is `Class::f<K>(x)` when `f` finds the class itself.
                    if bound && self.module.modes.get(&id).is_some_and(|ps| ps.iter().any(|p| p.mode == Mode::Inst)) {
                        let carrier = s::Arg { name: None, value: *obj };
                        let first = s::Node { span: self.ast[*obj].span, kind: carrier };
                        types = with_carrier.get_or_init(|| [&[first], types].concat());
                    } else {
                        receiver = Some((v, ty));
                    }
                    global = Some(id);
                    self.global(id, levels)?
                }
            }
            &X::Known(id) => {
                global = Some(id);
                self.global(id, levels)?
            }
            X::Path(p) if let [name] = p.as_slice() && let Some(id) = self.meant_by_sign(*name) => {
                if self.module.record_info { self.note_global(name.span, id); }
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
                // An action's own type says which `bind` is meant, unless one is
                // declared nearer that takes such an action.
                let own = if sequence && lexical.is_none() && let Some(action) = args.first() {
                    match self.module.bind_here() {
                        None => self.own_bind(action.kind.value, d)?,
                        Some(near) => match self.own_bind(action.kind.value, d) {
                            Ok(Some(own)) if !self.takes_action(near, own.trim_end_matches("::bind"))? => Some(own),
                            _ => None,
                        },
                    }
                } else { None };
                if lexical.is_none() && let Some(which) = self.called(p) {
                    ensure(call, "recursive reference must be directly called")
                        .map_err(|_| tactics::err(format!("recursive reference to `{}` must be directly called", self.spelled(p))).at(head_span))?;
                    ensure(levels.is_none(), "recursive calls inherit universes")?;
                    if self.module.record_info && p.len() >= 2 {
                        let prefix = &p[..p.len() - 1];
                        let owner_name = prefix.iter().map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::");
                        if let Some(owner_id) = self.module.lookup(&owner_name) {
                            let owner_span = s::Span { start: prefix[0].span.start, end: prefix.last().unwrap().span.end };
                            self.note_global(owner_span, owner_id);
                        }
                    }
                    self.record_call_head(whole, resource_check::CallTarget::Measured { receiver_slot: None });
                    return self.measured_call(which, args, types, explicit, Span { start: self.ast[h].span.start, end: args.last().map_or(end, |a| a.span.end + 1) }, d);
                }
                // `T::f` inside of `fn T::f` is `f` itself.
                let itself = p.len() > 1 && lexical.is_none() && self.is_own(p);
                let sym = if itself { p[p.len() - 1].kind } else { lexical.unwrap_or(p[0].kind) };
                let simple = p.len() == 1 || lexical.is_some();
                let name = if simple {
                    Cow::Borrowed(self.ast[sym])
                } else if let Some(own) = own {
                    Cow::Owned(own)
                } else if sequence && self.module.lookup("bind").is_some() {
                    Cow::Borrowed("bind")
                } else {
                    Cow::Owned(p.iter().map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::"))
                };
                let local = if simple { self.local(sym) } else { None };
                if simple
                    && let Some((let_id, &(_, depth, v, ty))) = self.lets.iter().enumerate().rev().find(|(_, l)| l.0 == Some(sym))
                    && local.is_none_or(|(i, _)| self.ctx.len() - i <= depth)
                {
                    if self.module.record_info && p.len() == 1 {
                        self.note_let_ref(p[0].span, let_id, sym);
                    }
                    let lift = (self.ctx.len() - depth) as u32;
                    (self.a.shift(v, lift)?, self.a.shift(ty, lift)?)
                } else if let Some((i, ty)) = local {
                    if self.module.record_info && p.len() == 1 {
                        self.note_ctx_ref(p[0].span, self.ctx.len() - 1 - i, sym);
                    }
                    (self.a.put(Var(i as u32))?, self.a.shift(ty, i as u32 + 1)?)
                } else if (p.len() == 1 || itself)
                    && let Some((header, _)) = self.function
                    && header.name.kind == sym
                    && !self.children.is_empty()
                {
                    ensure(!decorated, "recursive calls inherit universes")?;
                    if self.module.record_info && p.len() >= 2 {
                        let prefix = &p[..p.len() - 1];
                        let owner_name = prefix.iter().map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::");
                        if let Some(owner_id) = self.module.lookup(&owner_name) {
                            let owner_span = s::Span { start: prefix[0].span.start, end: prefix.last().unwrap().span.end };
                            self.note_global(owner_span, owner_id);
                        }
                    }
                    self.record_call_head(whole, resource_check::CallTarget::SelfCall { receiver_slot: None });
                    return self.recursive_call(h, header, args, types, d);
                } else if lexical.is_none() && self.is_own(p) {
                    return Err(self.itself(&name, self.module.lookup(&name)).at(head_span));
                } else if let Some(mut id) = match self.module.call_head(&name).or_else(|| self.owned_constructor(p)) {
                    None => self.module.called_by(&name).map_err(|e| e.at(head_span))?,
                    id => id,
                } {
                    let written_id = id;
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
                        let mut seen = heather_k1::hash::HashSet::default();
                        for n in args.iter().filter_map(|a| a.kind.name) {
                            let key = self.ast[n.kind];
                            if f.argument(id, key).is_none() || (literal && !f.projections.iter().any(|p| p == key)) {
                                return Err(tactics::err(format!("unknown field `{key}`")).at(n.span));
                            }
                            if !seen.insert(key) {
                                return Err(tactics::err(format!("duplicate field `{key}`")).at(n.span));
                            }
                            if self.module.record_info && f.projections.iter().any(|p| p == key) {
                                self.note_member(n.span, written_id);
                            }
                        }
                        if args.iter().all(|a| a.kind.name.is_some()) {
                            for (i, field) in f.projections.iter().enumerate().skip(if f.class { f.parents.len() } else { 0 }) {
                                if !seen.contains(field.as_str()) && !self.module.defaults.get(&id)
                                    .and_then(|ps| ps.get(f.params.len() + i)).is_some_and(|p| p.value.is_some())
                                {
                                    return Err(tactics::err(format!("missing required field `{field}`")).at(head_span));
                                }
                            }
                        }
                    }
                    if self.module.record_info {
                        self.note_path_global(p, written_id);
                    }
                    global = Some(id);
                    // `mul(a, b)` is `a * b`. Alone, `mul` keeps its name.
                    let operator = if args.len() == 2 && !named { self.module.operator_named(id) } else { None };
                    self.global(operator.unwrap_or(id), levels)?
                } else if let Some(e) = self.module.ambiguity(&name).or_else(|| self.module.withheld(&name)) {
                    return Err(e.at(head_span));
                } else if sequence {
                    if let Some(class) = self.module.lookup("Bind")
                        && let Some(family) = self.module.families.get(&class)
                        && let Some(method) = family.projections.iter().find(|s| matches!(s.as_str(), "seq" | "bind"))
                        && let [value, cont] = args && !named && types.is_empty() && !decorated
                    {
                        let action = self.ast[value.kind.value].span;
                        let result = self.linked_call(class, method, [value.kind.value, cont.kind.value], d);
                        return match result {
                            Err(e) if e.message == "type mismatch" && e.span == action => Err(self.no_bind(value.kind.value, d)?),
                            result => result,
                        }
                    }
                    let action = args.first().map_or(h, |a| a.kind.value);
                    return Err(self.no_bind(action, d)?);
                } else if call && p.len() == 1 && (tactics::is_tactic(&name) || self.module.producers.contains_key(name.as_ref())) {
                    return Err(Box::new(Error {
                        message: format!("tactic `{name}` requires an expected type (e.g. `let h: P = {name}();`)"),
                        .."tactic requires expected type".into()
                    }).at(head_span));
                } else {
                    // For a name that nothing has, as in `Lst<Nat>`, the name is wrong and not what it is given.
                    let known = primitive::is_builtin(&name) || matches!(&*name, "Refl" | "SRefl");
                    ensure(!known || !named && types.is_empty(), "unexpected primitive arguments")?;
                    return self.primitive(&name, args, levels, head_span, d)
                        .map_err(|e| e.at(head_span));
                }
            }
            _ => self.infer(h, d)?,
        };
        if let Some(id) = global {
            self.record_call_head(whole, resource_check::CallTarget::Global {
                id,
                receiver_slot: receiver.is_some().then_some(slot),
            });
        }
        if explicit || global.is_none() {
            ensure(global.is_some() || !decorated, "expected global")?;
            ensure(receiver.is_none(), "explicit method")?;
            return self.positional((x, t), args, types, lead, d);
        }
        let id = global.unwrap();
        if args.is_empty() && let Some(name) = match &self.ast[h].kind {
            X::Project(_, f) => Some(f.span),
            X::Path(p) => p.last().map(|n| n.span),
            _ => None,
        } { self.look_at_brackets(whole, name, id, receiver.is_some(), call) }
        if call && !args.is_empty() && types.is_empty() && !decorated && receiver.is_none() && let X::Path(p) = &self.ast[h].kind
            && brackets::RECEIVERS.load(std::sync::atomic::Ordering::Relaxed) { self.look_for_receiver(h, p, id, args, d) }
        self.proving = self.proves(id);
        let modes = self.module.modes.get(&id).map_or(&[][..], Vec::as_slice);
        let defaults =
            if call && !self.module.defaults.is_empty() { self.module.defaults.get(&id) } else { None };
        if !named && defaults.is_none() && receiver.is_none() && types.is_empty() {
            let mut inputs = args.iter();
            let mut modes = modes;
            let mut failed = None;
            // For `(implicit A : Sort, x : A)` and `(implicit A : Sort, inst d : C<A>, x : A)`,
            // a synthesizing argument supplies `A` directly before instantiating `C<A>`.
            let can_infer_first = |el: &Self, first: Index| {
                matches!(el.ast[first].kind, X::Path(_) | X::Nat(_) | X::Call(..))
                    && !matches!(&el.ast[first].kind, X::Call(h, xs) if xs.is_empty() && el.unbound(*h, "Refl"))
                    && !(el.only_numbers(first) && (el.has_declared() || el.module.library(operators::HOME, "Operator::Literal").is_some()))
            };
            if modes.len() >= 2 && modes[0].mode == Mode::Implicit && modes[1].mode == Mode::Explicit
                && let Some(first) = args.first()
                && can_infer_first(self, first.kind.value)
                && let Pi(sort, body) = self.a.get(t)
                && let Sort(level) = self.a.get(sort)
                && let Pi(dom, cod_raw) = self.a.get(body)
                && self.a.get(dom) == Var(0)
            {
                match self.tried(|el| el.infer(first.kind.value, d))? {
                    Ok((v, ty)) => {
                        if level != 0 || self.a.levels.any() {
                            let actual = self.carrier_level(ty, d)?;
                            self.a.levels.unify(actual, level)?;
                        }
                        // Later arguments may call this type something else if `cod_raw` mentions `A`.
                        let a_arg = if self.a.is_ground(ty) && !self.a.depends_on(cod_raw, 1, d)? {
                            ty
                        } else {
                            let hole = self.a.fresh(self.ctx, sort)?;
                            self.a.attempt(self.module, hole, ty, false)?;
                            hole
                        };
                        x = self.a.apply(x, &[a_arg, v])?;
                        let tail = self.a.sub(body, a_arg)?;
                        let Pi(_, cod) = self.a.get(tail) else { return Err("expected function".into()) };
                        t = self.a.supply(self.module, cod, v)?;
                        inputs.next();
                        modes = &modes[2..];
                    }
                    Err(e) => failed = Some(e),
                }
            } else if modes.len() >= 3 && modes[0].mode == Mode::Implicit && modes[1].mode == Mode::Inst && modes[2].mode == Mode::Explicit
                && let Some(first) = args.first()
                && can_infer_first(self, first.kind.value)
                && let Pi(sort, body1) = self.a.get(t)
                && let Sort(level) = self.a.get(sort)
                && let Pi(_, body2) = self.a.get(body1)
                && let Pi(dom, cod_raw) = self.a.get(body2)
                && self.a.get(dom) == Var(1)
            {
                match self.tried(|el| el.infer(first.kind.value, d))? {
                    Ok((v, ty)) => {
                        if level != 0 || self.a.levels.any() {
                            let actual = self.carrier_level(ty, d)?;
                            self.a.levels.unify(actual, level)?;
                        }
                        let a_arg = if self.a.is_ground(ty) && !self.a.depends_on(cod_raw, 2, d)? {
                            ty
                        } else {
                            let hole = self.a.fresh(self.ctx, sort)?;
                            self.a.attempt(self.module, hole, ty, false)?;
                            hole
                        };
                        let tail1 = self.a.sub(body1, a_arg)?;
                        let Pi(inst_ty, body2) = self.a.get(tail1) else { return Err("expected function".into()) };
                        let inst_arg = self.defer_for(inst_ty, h, args)?;
                        let tail2 = self.a.sub(body2, inst_arg)?;
                        let Pi(_, cod) = self.a.get(tail2) else { return Err("expected function".into()) };
                        x = self.a.apply(x, &[a_arg, inst_arg, v])?;
                        t = self.a.supply(self.module, cod, v)?;
                        inputs.next();
                        modes = &modes[3..];
                    }
                    Err(e) => failed = Some(e),
                }
            }
            let mut left_out = self.left_out((id, t), args, d)?;
            let mut left = Telescope::new(t);
            for param in modes {
                let mut mode = param.mode;
                if left_out > 0 && mode == Mode::Explicit { (mode, left_out) = (Mode::Implicit, left_out - 1) }
                let (a, b) = self.a.next_argument(self.module, &mut left, d)?;
                let arg = match mode {
                    Mode::Implicit => {
                        let x = self.implicit(a)?;
                        self.a.locate_last_meta(self.ast[h].span);
                        x
                    }
                    Mode::Inst => self.defer_for(a, h, args)?,
                    _ => {
                        let Some(arg) = inputs.next() else { break };
                        match failed.take() {
                            Some(e) => self.postpone(arg.kind.value, a, e)?,
                            None if aim.is_some() => self.leave(arg.kind.value, (a, left.after(b)), d)?,
                            None => self.argument(arg.kind.value, (a, left.after(b)), d)?,
                        }
                    }
                };
                x = self.a.put(App(x, arg))?;
                self.a.give(self.module, &mut left, b, arg)?;
            }
            t = self.a.whole(&mut left)?;
            if inputs.len() == 0 { self.aim_at(t, aim)?; return Ok((x, t)) }
            return self.positional((x, t), inputs.as_slice(), &[], lead, d);
        }
        let (x, t) = self.arrange((x, t), receiver.map(|r| (r, slot)), (types, args), defaults.map(Vec::as_slice), aim.is_some(), h, d)?;
        self.aim_at(t, aim)?;
        Ok((x, t))
    }

    /// How many types a call such as `Reciprocal(f, g)` of a struct leaves for
    /// its arguments to say. `Vec(A)` still waits for a length.
    fn left_out(&mut self, (id, mut t): (u32, E), args: &[s::Node<s::Arg>], d: usize) -> Result<usize> {
        let (Some(f), Some(first)) = (self.module.families.get(&id), args.first()) else { return Ok(0) };
        let params = self.module.modes.get(&id).map_or(0, |ps| ps.iter().filter(|p| p.mode == Mode::Explicit).count());
        let whole = params + f.indices;
        if args.len() >= whole { return Ok(0) }
        let mut types = 0;
        while let Pi(a, b) = self.a.get(t) && matches!(self.a.get(a), Sort(_)) { (t, types) = (b, types + 1) }
        // One with a default can be left out too.
        let optional = self.module.defaults.get(&id).map_or(0, |ps| ps.iter().filter(|p| p.value.is_some() || p.tactic.is_some()).count());
        if types == 0 || !(whole - optional.min(whole)..=whole).contains(&(args.len() + types)) { return Ok(0) }
        let named = |a: &s::Node<s::Arg>| a.kind.name.is_some_and(|n| f.params[..types].iter().any(|p| p == self.ast[n.kind]));
        if args.iter().any(named) { return Ok(0) }
        if first.kind.name.is_some() { return Ok(types) }
        let is_type = self.undoing(|_| true, |el| {
            let (_, ty) = el.infer(first.kind.value, d)?;
            let ty = el.a.whnf(el.module, ty, d)?;
            Ok(matches!(el.a.get(ty), Sort(_)))
        })?.unwrap_or(false);
        Ok(if is_type { 0 } else { types })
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
                    .ok_or_else(|| no_parameter(self.ast[name.kind]))?;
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

    /// `x.f(y)` in the definition of `f`: what is before the dot fills the first
    /// parameter that has its type.
    #[allow(clippy::too_many_arguments)]
    fn dot_itself(&mut self, (whole, h, before): (Index, Index, Index), which: usize, head: solve::Node, args: &[s::Node<s::Arg>],
        types: &[s::Node<s::Arg>], explicit: bool, call: bool, d: usize) -> Result<Option<(E, E)>>
    {
        let Some(header) = self.measured.map(|m| m.header_of(which)).or(self.function.map(|f| f.0)) else { return Ok(None) };
        if args.is_empty() && let X::Project(_, f) = &self.ast[h].kind {
            let called = (!self.naming.is_some_and(|n| n.1 == "theorem")).then(|| Called::of(self.ast, header));
            self.warn_brackets(whole, f.span, called, true, call)
        }
        let domains = match self.measured.and_then(|m| m.group) {
            Some(group) => group.members[which].domains(),
            None => self.ctx[..header.params.len()].iter().map(|c| c.1).collect(),
        };
        let given = (0..header.params.len()).filter(|&i| matches!(header.params[i].kind.mode, Mode::Explicit | Mode::Mut) && !header.params[i].kind.generic);
        let slot = given.into_iter().position(|i| match (self.a.head_of(domains[i]), head) {
            (Global(a, _), Global(b, _)) => a == b,
            (a, b) => a == b,
        }).unwrap_or(0).min(args.len());
        let mut args = args.to_vec();
        args.insert(slot, s::Node { span: self.ast[before].span, kind: s::Arg { name: None, value: before } });
        if self.measured.is_some() { return self.measured_call(which, &args, types, explicit, self.ast[whole].span, d).map(Some) }
        if self.children.is_empty() { return Ok(None) }
        self.recursive_call(h, header, &args, types, d).map(Some)
    }

    fn recursive_call(
        &mut self,
        at: Index,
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
                match self.recursive_defaults.iter().find(|(j, _)| *j == i).ok_or("missing recursive argument")?.1.clone() {
                    defaults::Given::Value(default) => self.a.default_after(default, &values)?,
                    defaults::Given::Tactic(name) => {
                        let hole = self.implicit(dom)?;
                        self.leave_open(at, dom, hole, self.proving, Some(name));
                        hole
                    }
                }
            } else if i == self.children[0].parameter {
                // The other arguments tell which part it is.
                self.implicit(dom)?
            } else {
                let (value, ty) = self.at_position(i)?;
                self.equate(ty, dom)?;
                value
            };
            values.push(value);
        }
        for value in &mut values { *value = self.settled(*value)?; }
        for (i, &value) in values.iter().enumerate() {
            if i < u64::BITS as usize && self.children[0].varied & (1 << i) != 0 {
                continue;
            }
            // A field that is a function gives a smaller value at any arguments.
            let (head, applied) = self.a.head_args(value);
            // A parameter that a match inside this one took apart.
            if i != self.children[0].parameter && self.split_at(0, self.now_at(i)).is_some() {
                let (now, _) = self.at_position(i)?;
                if self.a.alike(now, value)? { continue }
            }
            let Var(index) = head else {
                // `Succ(k)`, written out where the part was split into it.
                let field = if i == self.children[0].parameter { self.split_child(value)? } else { None };
                child = Some((field.ok_or_else(|| Box::<Error>::from("expected structural argument"))?, vec![]));
                continue
            };
            let pos = self.ctx.len() - 1 - index as usize;
            if i == self.children[0].parameter {
                child = Some((pos, applied))
            } else {
                if !applied.is_empty() || pos != i && pos != self.now_at(i) { return Err(Box::<Error>::from("changed recursive parameter")) }
            }
        }

        let (field, applied) = child.ok_or_else(|| Box::<Error>::from(super::NOT_A_PART))?;
        let Child { ih, below, .. } = self.children.iter().find(|c| c.field == field && c.arity == applied.len())
            .ok_or_else(|| Box::<Error>::from(super::NOT_A_PART))?.clone();
        self.recursive_parent = Some((header.params.len() - 1 - self.children[0].parameter) as u32);
        let offset = (self.ctx.len() - ih) as u32;
        let mut term = self.a.put(Var(offset - 1))?;
        let mut ty = self.a.shift(self.ctx[ih].1, offset)?;
        let deep = below.is_some();
        for second in below.unwrap_or_default() { (term, ty) = self.component((term, ty), second, d)?; }
        for x in applied {
            let head = self.a.whnf(self.module, ty, d)?;
            let Pi(_, cod) = self.a.get(head) else { return Err("expected recursive IH function".into()) };
            term = self.a.put(App(term, x))?;
            ty = self.a.sub(cod, x)?;
        }
        if deep { (term, ty) = self.component((term, ty), false, d)?; }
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

    /// Where a parameter is now, after the matches that moved it.
    fn now_at(&self, mut pos: usize) -> usize {
        for &(old, new) in &self.moved { if old == pos { pos = new } }
        pos
    }

    /// What a parameter is now, with its type.
    pub(super) fn at_position(&mut self, pos: usize) -> Result<(E, E)> {
        let pos = self.now_at(pos);
        if self.split_at(0, pos).is_some() && let Some(k) = self.standing(0)?.iter().rev().find(|k| k.pos == pos) { return Ok((k.value, k.ty)) }
        let offset = (self.ctx.len() - pos) as u32;
        Ok((self.a.put(Var(offset - 1))?, self.a.shift(self.ctx[pos].1, offset)?))
    }

    fn split_child(&mut self, value: E) -> Result<Option<usize>> {
        if !self.children.iter().any(|c| self.split_at(0, c.field).is_some()) { return Ok(None) }
        let known = self.standing(0)?;
        for i in 0..self.children.len() {
            let field = self.children[i].field;
            let Some(split) = known.iter().rev().find(|k| k.pos == field) else { continue };
            if self.a.alike(split.value, value)? { return Ok(Some(field)) }
        }
        Ok(None)
    }

    fn component(&mut self, (x, ty): (E, E), second: bool, d: usize) -> Result<(E, E)> {
        let ty = self.a.whnf(self.module, ty, d)?;
        let Sigma(a, b) = self.a.get(ty) else { return Err("expected Sigma".into()) };
        let first = self.a.put(Fst(x))?;
        if !second { return Ok((first, a)) }
        Ok((self.a.put(Snd(x))?, self.a.sub(b, first)?))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn arrange(
        &mut self,
        (mut x, t): (E, E),
        mut receiver: Option<((E, E), usize)>,
        (types, args): (&[s::Node<s::Arg>], &[s::Node<s::Arg>]),
        defaults: Option<&[defaults::DefaultArg]>,
        late: bool,
        at: Index,
        d: usize,
    ) -> Result<(E, E)> {
        let Global(id, ls) = self.a.get(x) else { unreachable!() };
        let modes = self.module.modes.get(&id).map_or(&[][..], Vec::as_slice);
        let named = args.iter().any(|a| a.kind.name.is_some());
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
                let (span, name) = (name.span, self.ast[name.kind]);
                let pos = if let Some(f) = family {
                    f.params.iter().position(|s| s == name)
                } else {
                    defaults
                        .and_then(|ps| ps.iter().position(|p| p.name == name))
                        .or_else(|| modes.iter().position(|p| p.matches(name)))
                        .or_else(|| owner.and_then(|f| f.argument(id, name)))
                }
                .ok_or_else(|| no_parameter(name).at(span))?;
                ensure(pos >= types.len() && !supplied.iter().any(|&(i, _)| i == pos), "duplicate argument")?;
                named_explicit |= modes.get(pos).is_none_or(|p| p.mode == Mode::Explicit);
                supplied.push((pos, arg.kind.value));
            }
        }
        let left_out = if types.is_empty() && receiver.is_none() { self.left_out((id, t), args, d)? } else { 0 };
        let mut prefix = vec![];
        let mut left = Telescope::new(t);
        let all = args;
        let mut args = args.iter().filter(|a| a.kind.name.is_none()).peekable();
        let mut written = 0;
        for i in 0.. {
            let mode = if i < left_out { Mode::Implicit } else { modes.get(i).map_or(Mode::Explicit, |p| p.mode) };
            let here = receiver.is_some_and(|r| r.1 == written) && !matches!(mode, Mode::Implicit | Mode::Inst);
            let value = defaults.and_then(|ps| ps.get(i)).and_then(|p| p.value);
            let tactic = defaults.and_then(|ps| ps.get(i)).and_then(|p| p.tactic.as_deref());
            let input = if let Some(a) = types.get(i) {
                Some(a.kind.value)
            } else if let Some(j) = supplied.iter().position(|&(pos, _)| pos == i) {
                ensure(
                    mode != Mode::Explicit || (args.peek().is_none() && !here),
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
                && tactic.is_none()
                && supplied.is_empty()
            {
                break;
            }
            let (a, b) = self.a.next_argument(self.module, &mut left, d)?;
            if !matches!(mode, Mode::Implicit | Mode::Inst) { written += 1; }
            let arg = if let Some(input) = input {
                if late { self.leave(input, (a, left.after(b)), d)? } else { self.argument(input, (a, left.after(b)), d)? }
            } else if mode == Mode::Inst {
                self.defer_for(a, at, all)?
            } else if mode == Mode::Implicit {
                self.implicit(a)?
            } else if here && let Some(((v, ty), _)) = receiver.take() {
                self.equate(ty, a)?;
                v
            } else if let Some(arg) = args.next() {
                if late { self.leave(arg.kind.value, (a, left.after(b)), d)? } else { self.argument(arg.kind.value, (a, left.after(b)), d)? }
            } else if let Some(tactic) = tactic {
                self.proved_later(at, (a, left.after(b)), tactic.into())?
            } else if value.is_none() {
                // A later one is given by its name.
                self.proof_from_scope(at, (a, left.after(b)), modes.get(i).and_then(Parameter::label))?
            } else {
                let default = self.a.import(self.module, value.ok_or("missing argument")?, ls, d)?;
                self.a.default_after(default, &prefix)?
            };
            if defaults.is_some() {
                prefix.push(arg)
            }
            x = self.a.put(App(x, arg))?;
            self.a.give(self.module, &mut left, b, arg)?;
        }
        ensure(supplied.is_empty(), "unreachable named argument")?;
        Ok((x, self.a.whole(&mut left)?))
    }

    // A saturated positional constructor can take its uniform prefix
    // directly from the goal. In particular a higher-order parameter such
    // as an order relation need not be guessed from its applications.
    pub(super) fn expected_constructor(&mut self, h: Index, args: &[s::Node<s::Arg>],
        goal: E, d: usize) -> Result<Option<E>>
    {
        let X::Path(path) = &self.ast[h].kind else { return Ok(None) };
        if args.iter().any(|a| a.kind.name.is_some()) { return Ok(None) }
        if self.is_own(path) { return Ok(None) }
        let [head] = path.as_slice() else { return self.owned_expected(path, args, goal, d) };
        let sym = head.kind;
        if self.local(sym).is_some() || self.lets.iter().any(|l| l.0 == Some(sym)) { return Ok(None) }
        // Several types can share a constructor name. The expected type tells
        // which one is meant, so a constructor of another type gives way.
        let mut known = self.module.lookup(self.ast[sym]);
        let mut goal = goal;
        if known.is_none_or(|id| self.module.built_by(id).is_some_and(|owner| {
            !matches!(self.a.head_of(goal), Global(id, _) if id == owner)
        })) {
            let head = self.a.whnf(self.module, goal, d)?;
            let own = match self.a.head_of(head) {
                Global(id, _) => self.module.families.get(&id).and_then(|f| f.named_constructor(self.ast[sym])),
                _ => None,
            };
            if known.is_none() || own.is_some_and(|own| Some(own) != known) { (known, goal) = (None, head); }
        }
        let (Global(id, ls), params) = self.a.head_args(goal) else { return Ok(None) };
        let Some(f) = self.module.families.get(&id) else { return Ok(None) };
        let shared = if known.is_none() { f.named_constructor(self.ast[sym]) } else { None };
        let Some(ctor) = known.or(shared) else { return Ok(None) };
        if f.indices != 0 || shared.is_none() && !f.saturated_constructor(ctor, params.len(), args.len()) { return Ok(None) }
        if self.module.record_info { self.note_path_global(path, ctor); }
        self.build(ctor, ls, &params, args, goal, d).map(Some)
    }

    // `Type::name(..)` or `Namespace::name(..)` where a `Type` is expected.
    fn owned_expected(&mut self, path: &[s::Name], args: &[s::Node<s::Arg>], goal: E, d: usize) -> Result<Option<E>> {
        let ctor = self.owned_constructor(path).or_else(|| {
            let full: Vec<_> = path.iter().map(|n| self.ast[n.kind]).collect();
            self.module.lookup(&full.join("::")).filter(|&id| self.module.built_by(id).is_some())
        });
        let Some(ctor) = ctor else { return Ok(None) };
        let owner = self.module.built_by(ctor);
        let mut goal = goal;
        if !matches!(self.a.head_of(goal), Global(id, _) if Some(id) == owner) { goal = self.a.built(self.module, goal, d)?; }
        let (Global(id, ls), params) = self.a.head_args(goal) else { return Ok(None) };
        if Some(id) != owner || params.is_empty() || self.module.families[&id].indices != 0
            || !self.module.families[&id].takes(ctor, args.len()) { return Ok(None) }
        if self.module.record_info { self.note_path_global(path, ctor); }
        self.build(ctor, ls, &params, args, goal, d).map(Some)
    }

    fn build(&mut self, ctor: u32, ls: u32, params: &[E], args: &[s::Node<s::Arg>], goal: E, d: usize) -> Result<E> {
        let x = self.a.put(Global(ctor, ls))?;
        let x = self.a.apply(x, params)?;
        let ty = self.a.fields(self.module, ctor, ls, params)?;
        let (x, result) = self.positional((x, ty), args, &[], None, d)?;
        self.equate(result, goal)?;
        Ok(x)
    }

    /// `x.f`, for an operation of a class at the type of `x`. A law isn't one.
    fn operation_of(&mut self, (class, of): (E, E), (x, ty): (E, E), (whole, f): (Index, s::Name), called: bool, d: usize) -> Result<Option<(E, E)>> {
        let field = self.ast[f.kind];
        let Global(id, _) = self.a.head_of(of) else { return Ok(None) };
        let Some(i) = self.module.families[&id].projections.iter().position(|p| p == field) else { return Ok(None) };
        if self.module.record_info { self.note_member(f.span, id); }
        self.may_change(whole, id + 2 + i as u32, 0)?;
        self.record_call_head(whole, resource_check::CallTarget::Global {
            id: id + 2 + i as u32,
            receiver_slot: Some(0),
        });
        let (g, t) = self.project(class, of, field)?;
        let t = self.a.whnf(self.module, t, d)?;
        let Pi(dom, cod) = self.a.get(t) else { return Err(tactics::err(format!("`{field}` is not a method")).at(f.span)) };
        self.a.attempt(self.module, ty, dom, true).map_err(|e| self.mismatch(e, dom, ty))?;
        let ty = self.a.sub(cod, x)?;
        if !called && !matches!(self.a.get(ty), Pi(..)) { self.warn(Wrong::Missing, whole, f.span) }
        Ok(Some((self.a.put(App(g, x))?, ty)))
    }

    /// `x.field(args)`, where the field can have arguments in braces, and names
    /// for some of them.
    #[allow(clippy::too_many_arguments)]
    fn field_call(&mut self, (x, ty): (E, E), field: &str, args: &[s::Node<s::Arg>], types: &[s::Node<s::Arg>], at: Index, lead: Option<E>, d: usize) -> Result<(E, E)> {
        let (mut f, mut t) = self.project(x, ty, field)?;
        let Global(id, _) = self.a.head_of(ty) else { unreachable!() };
        let family = &self.module.families[&id];
        let hidden = family.hidden.iter().find(|h| family.projections[h.0] == field).map_or(&[][..], |h| &h.1);
        let mut named: Vec<_> = args.iter().filter(|a| a.kind.name.is_some()).collect();
        let called = family.called.iter().find(|h| family.projections[h.0] == field).map_or(&[][..], |h| &h.1);
        // The arguments that can be left out, up to the last one.
        let found = called.iter().rposition(|c| c.tactic.is_some()).map_or(0, |i| i + 1);
        if args.is_empty() || hidden.is_empty() && named.is_empty() && found == 0 { return self.positional((f, t), args, types, lead, d) }
        ensure(types.is_empty(), "unexpected type arguments")?;
        for a in &named {
            let name = a.kind.name.unwrap();
            if !called.iter().any(|c| c.name == self.ast[name.kind]) { return Err(no_parameter(self.ast[name.kind]).at(name.span)) }
        }
        let mut args = args.iter().filter(|a| a.kind.name.is_none());
        for i in 0.. {
            if i >= hidden.len().max(found) && named.is_empty() { break }
            let head = self.a.whnf(self.module, t, d)?;
            let Pi(a, b) = self.a.get(head) else { return Err("expected function".into()) };
            let own = named.iter().position(|a| called.get(i).is_some_and(|c| c.name == self.ast[a.kind.name.unwrap().kind]));
            let v = if let Some(j) = own { self.argument(named.remove(j).kind.value, (a, b.into()), d)? }
                else if hidden.get(i) == Some(&true) { self.implicit(a)? }
                else if let Some(arg) = args.next() { self.argument(arg.kind.value, (a, b.into()), d)? }
                else if let Some(tactic) = called.get(i).and_then(|c| c.tactic.as_deref()) { self.proved_later(at, (a, b.into()), tactic.into())? }
                else if named.is_empty() { return Ok((f, t)) }
                else { self.proof_from_scope(at, (a, b.into()), called.get(i).map(|c| &*c.name))? };
            f = self.a.put(App(f, v))?;
            t = self.a.sub(b, v)?;
        }
        let rest: Vec<_> = args.cloned().collect();
        self.positional((f, t), &rest, &[], lead, d)
    }

    /// An argument that a call leaves out, although it gives a later one.
    pub(super) fn proof_from_scope(&mut self, at: Index, (a, rest): (E, Rest<'_>), name: Option<&str>) -> Result<E> {
        let hole = self.implicit(a)?;
        let proof = self.proving && !self.gives_data(rest);
        self.leave_open(at, a, hole, proof, None);
        if let Some(left) = self.unfilled.last_mut().filter(|l| l.hole == hole) { left.name = name.filter(|n| !n.is_empty()).map(str::to_owned); }
        Ok(hole)
    }

    /// A call of something that names no parameters, such as a hypothesis. Its
    /// type is compared with the goal first if that is to `lead`.
    pub(super) fn positional(
        &mut self,
        (mut x, t): (E, E),
        args: &[s::Node<s::Arg>],
        types: &[s::Node<s::Arg>],
        lead: Option<E>,
        d: usize,
    ) -> Result<(E, E)> {
        let mut left = Telescope::new(t);
        for arg in types.iter().chain(args) {
            if let Some(name) = arg.kind.name { return Err(no_parameter(self.ast[name.kind])) }
            let (a, b) = self.a.next_argument(self.module, &mut left, d)?;
            let v = if lead.is_some() { self.leave(arg.kind.value, (a, left.after(b)), d)? } else { self.argument(arg.kind.value, (a, left.after(b)), d)? };
            x = self.a.put(App(x, v))?;
            self.a.give(self.module, &mut left, b, v)?;
        }
        let t = self.a.whole(&mut left)?;
        self.aim_at(t, lead)?;
        Ok((x, t))
    }
}

/// What to say about `f(name = value)` where nothing has that name. It is easy
/// to write that for a statement.
#[cold]
fn no_parameter(name: &str) -> Box<Error> {
    tactics::err(format!("there is no parameter `{name}` here. If this argument is an equation, write it in parentheses: `({name} = …)`"))
}
